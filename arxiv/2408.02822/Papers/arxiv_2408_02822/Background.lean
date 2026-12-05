module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryce Alan Christopherson, Jack Baretz,
   "When do the Kahn-Kalai Bounds Provide Nontrivial Information?", arXiv:2408.02822,
   https://arxiv.org/abs/2408.02822, DOI: https://doi.org/10.1186/s13660-025-03272-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted from Bryce Alan Christopherson and Jack Baretz, "When do the Kahn-Kalai Bounds Provide
Nontrivial Information?", arXiv:2408.02822 (https://arxiv.org/abs/2408.02822), J. Inequal. Appl.
2025, 23 (2025), https://doi.org/10.1186/s13660-025-03272-z. Copyright (c) 2024-2025 Bryce Alan
Christopherson and Jack Baretz. Licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
Disclaimer of Warranties). Modifications: AI-generated Lean 4 formalization adapted from the
source paper; no endorsement by the original authors or licensor is implied.
-/

public import PaperLib.Combinatorics.BooleanFunction.ExpectationThreshold
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold

/-!
# Kahn–Kalai Bounds, Sequential Thresholds, and the Park–Pham Theorem

Formalization of Sections 1 and 2 of Christopherson and Baretz (`arXiv:2408.02822`): the base-$2$
Kahn–Kalai upper bound $K \, q(\mathcal{F}) \, \log_2 \ell(\mathcal{F})$, the asymptotic predicate
`BooleanFunction.ProvidesNontrivialInfo` for sequences of set families on varying finite ground
sets, introductory sufficiency and counterexample witnesses (bounded minimal-element width with
vanishing expectation threshold, constant-width dictator non-decay, and fast-growing
coupon-collector width), sequential powerset thresholds (`BooleanFunction.IsThreshold`) with
uniqueness and Bollobás–Thomason thresholdness of the critical probability $p_c(\mathcal{F}_n)$,
and the base-$2$ Park–Pham theorem together with the universal lower bound $1 < K$ on every
universal Park–Pham constant.

## Main declarations

- `BooleanFunction.kahnKalaiBound`, `BooleanFunction.one_le_logb_two_ellParam`,
  `BooleanFunction.logb_two_ellParam_pos`, `BooleanFunction.kahnKalaiBound_pos`,
  `BooleanFunction.kahnKalaiBound_eq_div_log_two`, `BooleanFunction.le_kahnKalaiBound_of_nonneg`
- `BooleanFunction.ProvidesNontrivialInfo`, `BooleanFunction.providesNontrivialInfo_iff_eventually`,
  `BooleanFunction.tendsto_kahnKalaiBound_zero_of_ellParam_bdd`,
  `BooleanFunction.providesNontrivialInfo_of_tendsto_zero_of_ellParam_bdd`,
  `BooleanFunction.not_providesNontrivialInfo_const_dictator`,
  `BooleanFunction.fastWidthCouponSeq`, `BooleanFunction.isNontrivialUpperSet_fastWidthCouponSeq`,
  `BooleanFunction.ellParam_fastWidthCouponSeq`,
  `BooleanFunction.tendsto_expectationThreshold_fastWidthCouponSeq`,
  `BooleanFunction.not_providesNontrivialInfo_fastWidthCouponSeq`
- `BooleanFunction.IsThreshold`, `BooleanFunction.existsUnique_pBiasedMeasure_eq_half`,
  `BooleanFunction.criticalProb_eq_iff_pBiasedMeasure_eq_half`,
  `BooleanFunction.isThreshold_criticalProb`, `BooleanFunction.exists_isThreshold`,
  `BooleanFunction.tendsto_criticalProb_hittingFamily_univ_zero`,
  `BooleanFunction.exists_subthreshold_hittingFamily_univ`,
  `BooleanFunction.exists_superthreshold_hittingFamily_univ`,
  `BooleanFunction.not_isThreshold_hittingFamily_univ_const_one`
- `BooleanFunction.IsParkPhamConstant`, `BooleanFunction.exists_isParkPhamConstant`,
  `BooleanFunction.park_pham_theorem`, `BooleanFunction.one_lt_of_isParkPhamConstant`,
  `BooleanFunction.pos_of_isParkPhamConstant`

## Source correspondence

- `newmain.tex`, Section 1 (Introduction, lines 105–118):
  `ProvidesNontrivialInfo` (line 107), Remark 1.1 counterexamples
  (`not_providesNontrivialInfo_const_dictator`, `fastWidthCouponSeq`,
  `tendsto_expectationThreshold_fastWidthCouponSeq`,
  `not_providesNontrivialInfo_fastWidthCouponSeq`), and Remark 1.2 bounded-width sufficiency
  (`tendsto_kahnKalaiBound_zero_of_ellParam_bdd`,
  `providesNontrivialInfo_of_tendsto_zero_of_ellParam_bdd`).
- `newmain.tex`, Section 2 (, lines 119–145):
  Definition  (`IsThreshold`), critical probability
  uniqueness and Bollobás–Thomason thresholdness (`existsUnique_pBiasedMeasure_eq_half`,
  `isThreshold_criticalProb`, `exists_isThreshold`), and Theorem
  (`IsParkPhamConstant`, `exists_isParkPhamConstant`, `park_pham_theorem`,
  `one_lt_of_isParkPhamConstant`, `pos_of_isParkPhamConstant`).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

/-! ### Base-2 Kahn–Kalai Upper Bound -/

section KahnKalaiBound
variable {X : Type*} [Fintype X]

/-- The base-$2$ Kahn–Kalai upper bound
$K \, q(\mathcal{F}) \, \log_2 \ell(\mathcal{F})$ on the critical probability of
$\mathcal{F} \subseteq \mathcal{P}(X)$. -/
def kahnKalaiBound (K : ℝ) (ℱ : Set (Finset X)) : ℝ :=
  K * expectationThreshold ℱ * Real.logb 2 (ellParam ℱ : ℝ)

/-- Definitional unfolding of `BooleanFunction.kahnKalaiBound`. -/
lemma kahnKalaiBound_def (K : ℝ) (ℱ : Set (Finset X)) :
    kahnKalaiBound K ℱ = K * expectationThreshold ℱ * Real.logb 2 (ellParam ℱ : ℝ) := rfl

/-- Since $\ell(\mathcal{F}) \ge 2$, its base-$2$ logarithm satisfies
$1 \le \log_2 \ell(\mathcal{F})$. -/
lemma one_le_logb_two_ellParam (ℱ : Set (Finset X)) :
    (1 : ℝ) ≤ Real.logb 2 (ellParam ℱ : ℝ) :=
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
    _ ≤ Real.logb 2 (ellParam ℱ : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast two_le_ellParam ℱ)

/-- The base-$2$ logarithm $\log_2 \ell(\mathcal{F})$ is strictly positive for every family
$\mathcal{F} \subseteq \mathcal{P}(X)$. -/
lemma logb_two_ellParam_pos (ℱ : Set (Finset X)) :
    0 < Real.logb 2 (ellParam ℱ : ℝ) :=
  zero_lt_one.trans_le (one_le_logb_two_ellParam ℱ)

/-- For $K > 0$ and any nontrivial upper set $\mathcal{F}$, the Kahn–Kalai bound
`BooleanFunction.kahnKalaiBound` is strictly positive. -/
lemma kahnKalaiBound_pos {K : ℝ} {ℱ : Set (Finset X)} (hK : 0 < K)
    (hℱ : IsNontrivialUpperSet ℱ) : 0 < kahnKalaiBound K ℱ := by
  rw [kahnKalaiBound_def]
  exact mul_pos (mul_pos hK (expectationThreshold_pos hℱ)) (logb_two_ellParam_pos ℱ)

/-- Expresses `BooleanFunction.kahnKalaiBound` in terms of the natural logarithm via
$\log_2 \ell(\mathcal{F}) = \log \ell(\mathcal{F}) / \log 2$. -/
lemma kahnKalaiBound_eq_div_log_two (K : ℝ) (ℱ : Set (Finset X)) :
    kahnKalaiBound K ℱ =
      (K / Real.log 2) * expectationThreshold ℱ * Real.log (ellParam ℱ : ℝ) := by
  rw [kahnKalaiBound_def, ← Real.log_div_log]
  ring

/-- For $K \ge 0$ and any nontrivial upper set $\mathcal{F}$,
$K \, q(\mathcal{F}) \le K \, q(\mathcal{F}) \, \log_2 \ell(\mathcal{F})$. -/
lemma le_kahnKalaiBound_of_nonneg {K : ℝ} {ℱ : Set (Finset X)} (hK : 0 ≤ K)
    (hℱ : IsNontrivialUpperSet ℱ) : K * expectationThreshold ℱ ≤ kahnKalaiBound K ℱ := by
  rw [kahnKalaiBound_def]
  exact le_mul_of_one_le_right (mul_nonneg hK (expectationThreshold_pos hℱ).le)
    (one_le_logb_two_ellParam ℱ)

end KahnKalaiBound

/-! ### Providing Nontrivial Information and Introductory Observations -/

section NontrivialInfo

/-- The Kahn–Kalai bounds with constant $K$ provide nontrivial information for a sequence of set
families $\mathcal{F}_n \subseteq \mathcal{P}(X_n)$ if there exists $N \in \mathbb{N}$ such that
$K \, q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n) < 1$ for all $n \ge N$. -/
def ProvidesNontrivialInfo.{u} (K : ℝ) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    (ℱ : ∀ n, Set (Finset (X n))) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, kahnKalaiBound K (ℱ n) < 1

/-- Definitional characterization of `BooleanFunction.ProvidesNontrivialInfo`. -/
lemma providesNontrivialInfo_def.{u} (K : ℝ) {X : ℕ → Type u} [∀ n, Fintype (X n)]
    (ℱ : ∀ n, Set (Finset (X n))) :
    ProvidesNontrivialInfo K ℱ ↔ ∃ N : ℕ, ∀ n ≥ N, kahnKalaiBound K (ℱ n) < 1 := Iff.rfl

/-- Simp characterization of `BooleanFunction.ProvidesNontrivialInfo`. -/
@[simp, grind =] lemma providesNontrivialInfo_iff.{u} {K : ℝ} {X : ℕ → Type u}
    [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))} :
    ProvidesNontrivialInfo K ℱ ↔ ∃ N : ℕ, ∀ n ≥ N, kahnKalaiBound K (ℱ n) < 1 := Iff.rfl

/-- Filter formulation of `BooleanFunction.ProvidesNontrivialInfo` along `Filter.atTop`. -/
lemma providesNontrivialInfo_iff_eventually.{u} {K : ℝ} {X : ℕ → Type u}
    [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))} :
    ProvidesNontrivialInfo K ℱ ↔ ∀ᶠ n in Filter.atTop, kahnKalaiBound K (ℱ n) < 1 := by
  rw [providesNontrivialInfo_def, Filter.eventually_atTop]

/-- If $q(\mathcal{F}_n) \to 0$ and $\ell(\mathcal{F}_n)$ is uniformly bounded for a sequence of
nontrivial upper sets, then $K \, q(\mathcal{F}_n) \, \log_2 \ell(\mathcal{F}_n) \to 0$ for every
real constant $K$. -/
theorem tendsto_kahnKalaiBound_zero_of_ellParam_bdd.{u} {X : ℕ → Type u}
    [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hq : Filter.Tendsto (fun n ↦ expectationThreshold (ℱ n)) Filter.atTop (nhds 0))
    (hℓ : ∃ B : ℕ, ∀ n, ellParam (ℱ n) ≤ B) (K : ℝ) :
    Filter.Tendsto (fun n ↦ kahnKalaiBound K (ℱ n)) Filter.atTop (nhds 0) := by
  obtain ⟨B, hB⟩ := hℓ
  have hBound : ∀ n, ‖kahnKalaiBound K (ℱ n)‖ ≤
      (|K| * Real.logb 2 (B : ℝ)) * expectationThreshold (ℱ n) := fun n ↦ by
    have hqPos : 0 < expectationThreshold (ℱ n) := expectationThreshold_pos (hℱ n)
    have hLogPos : 0 < Real.logb 2 (ellParam (ℱ n) : ℝ) := logb_two_ellParam_pos (ℱ n)
    have hEllPos : (0 : ℝ) < (ellParam (ℱ n) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_ellParam (ℱ n))
    have hLogLe : Real.logb 2 (ellParam (ℱ n) : ℝ) ≤ Real.logb 2 (B : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two hEllPos (by exact_mod_cast hB n)
    rw [kahnKalaiBound_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hqPos,
      abs_of_pos hLogPos, mul_right_comm |K|]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLogLe (abs_nonneg K)) hqPos.le
  have hUpper : Filter.Tendsto
      (fun n ↦ (|K| * Real.logb 2 (B : ℝ)) * expectationThreshold (ℱ n))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hq.const_mul (|K| * Real.logb 2 (B : ℝ))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hBound hUpper)

/-- If $q(\mathcal{F}_n) \to 0$ and $\ell(\mathcal{F}_n)$ is uniformly bounded for a sequence of
nontrivial upper sets, then the Kahn–Kalai bounds provide nontrivial information at every real
constant $K$. -/
theorem providesNontrivialInfo_of_tendsto_zero_of_ellParam_bdd.{u} {X : ℕ → Type u}
    [∀ n, Fintype (X n)] {ℱ : ∀ n, Set (Finset (X n))}
    (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n))
    (hq : Filter.Tendsto (fun n ↦ expectationThreshold (ℱ n)) Filter.atTop (nhds 0))
    (hℓ : ∃ B : ℕ, ∀ n, ellParam (ℱ n) ≤ B) (K : ℝ) :
    ProvidesNontrivialInfo K ℱ := by
  rw [providesNontrivialInfo_iff_eventually]
  exact (tendsto_order.mp (tendsto_kahnKalaiBound_zero_of_ellParam_bdd hℱ hq hℓ K)).2
    1 zero_lt_one

/-- Bounded minimal-element width $\ell(\mathcal{F}_n) = 2$ alone does not suffice for the
Kahn–Kalai bounds to provide nontrivial information: on the constant dictator sequence on `Fin 2`,
`ProvidesNontrivialInfo K` fails whenever $K \ge 2$. -/
theorem not_providesNontrivialInfo_const_dictator {K : ℝ} (hK : 2 ≤ K) :
    (∀ n : ℕ,
      ellParam ((fun _ : ℕ ↦ principalUpper ({(0 : Fin 2)} : Finset (Fin 2))) n) = 2) ∧
    ¬ ProvidesNontrivialInfo K
      (fun _ : ℕ ↦ principalUpper ({(0 : Fin 2)} : Finset (Fin 2))) := by
  have hEll : ellParam (principalUpper ({(0 : Fin 2)} : Finset (Fin 2))) = 2 := by
    rw [ellParam_principalUpper, Finset.card_singleton]; norm_num
  refine ⟨fun _ ↦ hEll, ?_⟩
  rw [providesNontrivialInfo_def]
  rintro ⟨N, hN⟩
  have hLt := hN N le_rfl
  rw [kahnKalaiBound_def, expectationThreshold_dictator, hEll, Nat.cast_ofNat,
    Real.logb_self_eq_one one_lt_two] at hLt
  linarith

/-- Sequence of coupon-collector families on $\mathrm{Fin}(2^{(n+2)^2}) \times \mathrm{Fin}(n+2)$
whose expectation threshold tends to $0$ while its minimal-element width grows super-exponentially
as $2^{(n+2)^2}$. -/
def fastWidthCouponSeq (n : ℕ) :
    Set (Finset (Fin (2 ^ ((n + 2) ^ 2)) × Fin (n + 2))) :=
  couponCollectorFamily (2 ^ ((n + 2) ^ 2)) (n + 2)

/-- Definitional unfolding of `BooleanFunction.fastWidthCouponSeq`. -/
lemma fastWidthCouponSeq_def (n : ℕ) :
    fastWidthCouponSeq n = couponCollectorFamily (2 ^ ((n + 2) ^ 2)) (n + 2) := rfl

/-- Every term of `BooleanFunction.fastWidthCouponSeq` is a nontrivial upper set. -/
theorem isNontrivialUpperSet_fastWidthCouponSeq (n : ℕ) :
    IsNontrivialUpperSet (fastWidthCouponSeq n) := by
  rw [fastWidthCouponSeq_def]
  exact isNontrivialUpperSet_couponCollectorFamily Nat.one_le_two_pow (by omega)

/-- Exact minimal-element width of `BooleanFunction.fastWidthCouponSeq`:
$\ell(\mathcal{F}_n) = 2^{(n + 2)^2}$. -/
lemma ellParam_fastWidthCouponSeq (n : ℕ) :
    ellParam (fastWidthCouponSeq n) = 2 ^ ((n + 2) ^ 2) := by
  rw [fastWidthCouponSeq_def, ellParam_couponCollectorFamily (by omega)]
  have hGe : 2 ≤ 2 ^ ((n + 2) ^ 2) :=
    (show 2 = 2 ^ 1 by norm_num).trans_le
      (Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega)))
  exact max_eq_left hGe

private lemma tendsto_one_div_nat_add_two :
    Filter.Tendsto (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ Filter.Eventually.of_forall fun n ↦
    ha.trans_le (by positivity), fun b hb ↦ Filter.eventually_atTop.mpr ?_⟩
  refine ⟨Nat.ceil (1 / b), fun n hn ↦ ?_⟩
  have hnPos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hnPos]
  have hCeil : 1 / b ≤ (n : ℝ) := (Nat.le_ceil (1 / b)).trans (by exact_mod_cast hn)
  have hMul : 1 ≤ (n : ℝ) * b := (div_le_iff₀ hb).mp hCeil
  push_cast
  linarith

/-- The expectation threshold of `BooleanFunction.fastWidthCouponSeq` converges to $0$ as
$n \to \infty$. -/
theorem tendsto_expectationThreshold_fastWidthCouponSeq :
    Filter.Tendsto (fun n ↦ expectationThreshold (fastWidthCouponSeq n))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero
    (fun n ↦ (expectationThreshold_pos (isNontrivialUpperSet_fastWidthCouponSeq n)).le)
    (fun n ↦ ?_) tendsto_one_div_nat_add_two
  rw [fastWidthCouponSeq_def]
  exact expectationThreshold_couponCollectorFamily_le (by omega)

/-- Vanishing expectation threshold $q(\mathcal{F}_n) \to 0$ alone does not suffice for the
Kahn–Kalai bounds to provide nontrivial information when $\ell(\mathcal{F}_n)$ grows rapidly:
`BooleanFunction.fastWidthCouponSeq` fails `ProvidesNontrivialInfo K` for every $K > 0$. -/
theorem not_providesNontrivialInfo_fastWidthCouponSeq {K : ℝ} (hK : 0 < K) :
    ¬ ProvidesNontrivialInfo K fastWidthCouponSeq := by
  rw [providesNontrivialInfo_def]
  rintro ⟨N, hN⟩
  let n : ℕ := max N (Nat.ceil (2 / K))
  have hLt := hN n (le_max_left _ _)
  have hqGe : 1 / (2 * ((n + 2 : ℕ) : ℝ)) ≤ expectationThreshold (fastWidthCouponSeq n) := by
    rw [fastWidthCouponSeq_def]
    exact le_expectationThreshold_couponCollectorFamily Nat.one_le_two_pow (by omega)
  have hLogEq : Real.logb 2 (ellParam (fastWidthCouponSeq n) : ℝ) = (((n + 2) ^ 2 : ℕ) : ℝ) := by
    rw [ellParam_fastWidthCouponSeq, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
  have hnPos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hBoundGe : K * ((n + 2 : ℕ) : ℝ) / 2 ≤ kahnKalaiBound K (fastWidthCouponSeq n) := by
    calc K * ((n + 2 : ℕ) : ℝ) / 2
        = K * (1 / (2 * ((n + 2 : ℕ) : ℝ))) * (((n + 2) ^ 2 : ℕ) : ℝ) := by
          push_cast; field_simp
      _ ≤ K * expectationThreshold (fastWidthCouponSeq n) *
            Real.logb 2 (ellParam (fastWidthCouponSeq n) : ℝ) := by
          rw [hLogEq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqGe hK.le) (by positivity)
      _ = kahnKalaiBound K (fastWidthCouponSeq n) := (kahnKalaiBound_def _ _).symm
  have hCeil : 2 / K ≤ (n : ℝ) :=
    (Nat.le_ceil (2 / K)).trans (by exact_mod_cast le_max_right N (Nat.ceil (2 / K)))
  have hKn : 2 ≤ K * (n : ℝ) := by
    have hMul := (div_le_iff₀ hK).mp hCeil
    linarith
  have hOneLt : 1 < K * ((n + 2 : ℕ) : ℝ) / 2 := by
    push_cast
    nlinarith
  linarith

end NontrivialInfo

/-! ### Sequential Powerset Thresholds and Bollobás–Thomason Theorem -/

section SequentialThreshold

/-- A positive sequence $p^*(n) > 0$ is a threshold for a sequence of set families
$\mathcal{F}_n \subseteq \mathcal{P}(X_n)$ if for every probability sequence
$p : \mathbb{N} \to [0, 1]$, $\mu_{p(n)}(\mathcal{F}_n) \to 0$ whenever $p(n) / p^*(n) \to 0$ and
$\mu_{p(n)}(\mathcal{F}_n) \to 1$ whenever $p(n) / p^*(n) \to \infty$. -/
def IsThreshold.{u} {X : ℕ → Type u} [∀ n, Fintype (X n)]
    (ℱ : ∀ n, Set (Finset (X n))) (pStar : ℕ → ℝ) : Prop :=
  (∀ n, 0 < pStar n) ∧
    (∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
      Filter.Tendsto (fun n ↦ p n / pStar n) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n ↦ pBiasedMeasure (p n) (ℱ n)) Filter.atTop (nhds 0)) ∧
    (∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
      Filter.Tendsto (fun n ↦ p n / pStar n) Filter.atTop Filter.atTop →
      Filter.Tendsto (fun n ↦ pBiasedMeasure (p n) (ℱ n)) Filter.atTop (nhds 1))

/-- Definitional characterization of `BooleanFunction.IsThreshold`. -/
lemma isThreshold_def.{u} {X : ℕ → Type u} [∀ n, Fintype (X n)]
    (ℱ : ∀ n, Set (Finset (X n))) (pStar : ℕ → ℝ) :
    IsThreshold ℱ pStar ↔
      (∀ n, 0 < pStar n) ∧
        (∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
          Filter.Tendsto (fun n ↦ p n / pStar n) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun n ↦ pBiasedMeasure (p n) (ℱ n)) Filter.atTop (nhds 0)) ∧
        (∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
          Filter.Tendsto (fun n ↦ p n / pStar n) Filter.atTop Filter.atTop →
          Filter.Tendsto (fun n ↦ pBiasedMeasure (p n) (ℱ n)) Filter.atTop (nhds 1)) := Iff.rfl

/-- Simp characterization of `BooleanFunction.IsThreshold`. -/
@[simp, grind =] lemma isThreshold_iff.{u} {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} {pStar : ℕ → ℝ} :
    IsThreshold ℱ pStar ↔
      (∀ n, 0 < pStar n) ∧
        (∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
          Filter.Tendsto (fun n ↦ p n / pStar n) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun n ↦ pBiasedMeasure (p n) (ℱ n)) Filter.atTop (nhds 0)) ∧
        (∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
          Filter.Tendsto (fun n ↦ p n / pStar n) Filter.atTop Filter.atTop →
          Filter.Tendsto (fun n ↦ pBiasedMeasure (p n) (ℱ n)) Filter.atTop (nhds 1)) := Iff.rfl

/-- For every nontrivial upper set $\mathcal{F} \subseteq \mathcal{P}(X)$, there exists a unique
$p \in [0, 1]$ with $\mu_p(\mathcal{F}) = 1/2$, namely $p_c(\mathcal{F})$. -/
theorem existsUnique_pBiasedMeasure_eq_half {X : Type*} [Fintype X] {ℱ : Set (Finset X)}
    (hℱ : IsNontrivialUpperSet ℱ) :
    ∃! p : ℝ, p ∈ Set.Icc (0 : ℝ) 1 ∧ pBiasedMeasure p ℱ = 1 / 2 :=
  ⟨criticalProb ℱ,
    ⟨⟨(criticalProb_pos hℱ).le, (criticalProb_lt_one hℱ).le⟩, pBiasedMeasure_criticalProb hℱ⟩,
    fun _ ⟨hp, hEq⟩ ↦ ((criticalProb_eq_iff hℱ hp).mpr hEq).symm⟩

/-- Characterizes $p = p_c(\mathcal{F})$ for a nontrivial upper set $\mathcal{F}$ as the unique
solution to $p \in [0, 1]$ and $\mu_p(\mathcal{F}) = 1/2$. -/
theorem criticalProb_eq_iff_pBiasedMeasure_eq_half {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} {p : ℝ} (hℱ : IsNontrivialUpperSet ℱ) :
    p = criticalProb ℱ ↔ p ∈ Set.Icc (0 : ℝ) 1 ∧ pBiasedMeasure p ℱ = 1 / 2 :=
  ⟨fun h ↦ h ▸ ⟨⟨(criticalProb_pos hℱ).le, (criticalProb_lt_one hℱ).le⟩,
    pBiasedMeasure_criticalProb hℱ⟩,
   fun ⟨hp, hEq⟩ ↦ ((criticalProb_eq_iff hℱ hp).mpr hEq).symm⟩

/-- **Bollobás–Thomason Theorem**: for every sequence of nontrivial upper sets
$\mathcal{F}_n \subseteq \mathcal{P}(X_n)$, the critical probability sequence
$n \mapsto p_c(\mathcal{F}_n)$ is a threshold in the sense of `BooleanFunction.IsThreshold`. -/
theorem isThreshold_criticalProb.{u} {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n)) :
    IsThreshold ℱ (fun n ↦ criticalProb (ℱ n)) := by
  refine ⟨fun n ↦ criticalProb_pos (hℱ n), fun p hp hSub ↦ ?_, fun p hp hSup ↦ ?_⟩
  · refine tendsto_order.mpr ⟨fun a ha ↦ Filter.Eventually.of_forall fun n ↦
      ha.trans_le (pBiasedMeasure_nonneg (hp n) (ℱ n)), fun b hb ↦ ?_⟩
    let δ : ℝ := min b (1 / 2)
    have hδPos : 0 < δ := lt_min hb (by norm_num)
    have hδHalf : δ ≤ 1 / 2 := min_le_right _ _
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (show 1 - δ < 1 by linarith)
    have hkPosNat : 0 < k := by
      by_contra hk0
      have hkEq : k = 0 := Nat.eq_zero_of_not_pos hk0
      rw [hkEq, pow_zero] at hk
      norm_num at hk
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkPosNat
    refine ((tendsto_order.mp hSub).2 (1 / (k : ℝ)) (by positivity)).mono fun n hn ↦ ?_
    have hPcPos : 0 < criticalProb (ℱ n) := criticalProb_pos (hℱ n)
    have hPcLt1 : criticalProb (ℱ n) < 1 := criticalProb_lt_one (hℱ n)
    have hMulLt : (k : ℝ) * p n < criticalProb (ℱ n) := by
      have h1 : p n < (1 / (k : ℝ)) * criticalProb (ℱ n) := (div_lt_iff₀ hPcPos).mp hn
      have h2 := mul_lt_mul_of_pos_left h1 hkPos
      rwa [← mul_assoc, mul_one_div_cancel hkPos.ne', one_mul] at h2
    have hMinEq : min ((k : ℝ) * p n) 1 = (k : ℝ) * p n := min_eq_left (hMulLt.trans hPcLt1).le
    have hkpIcc : (k : ℝ) * p n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hkPos.le (hp n).1, (hMulLt.trans hPcLt1).le⟩
    have hPcIcc : criticalProb (ℱ n) ∈ Set.Icc (0 : ℝ) 1 := ⟨hPcPos.le, hPcLt1.le⟩
    have hMeasLtHalf : pBiasedMeasure (min ((k : ℝ) * p n) 1) (ℱ n) < 1 / 2 := by
      rw [hMinEq, ← pBiasedMeasure_criticalProb (hℱ n)]
      exact strictMonoOn_pBiasedMeasure (hℱ n) hkpIcc hPcIcc hMulLt
    have hAmp := one_sub_pBiasedMeasure_min_mul_le (hℱ n).isUpperSet (hp n) k
    have hPowGt : 1 / 2 < (1 - pBiasedMeasure (p n) (ℱ n)) ^ k := by linarith
    by_contra hGe
    push Not at hGe
    have hδLe : δ ≤ pBiasedMeasure (p n) (ℱ n) := (min_le_left b (1 / 2)).trans hGe
    have hMeasLe1 : pBiasedMeasure (p n) (ℱ n) ≤ 1 := pBiasedMeasure_le_one (hp n) (ℱ n)
    have hPowLe : (1 - pBiasedMeasure (p n) (ℱ n)) ^ k ≤ (1 - δ) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    linarith
  · refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ Filter.Eventually.of_forall fun n ↦
      (pBiasedMeasure_le_one (hp n) (ℱ n)).trans_lt hb⟩
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr ha) (by norm_num : (1 / 2 : ℝ) < 1)
    refine (Filter.tendsto_atTop.mp hSup (k : ℝ)).mono fun n hn ↦ ?_
    have hPcPos : 0 < criticalProb (ℱ n) := criticalProb_pos (hℱ n)
    have hPcLt1 : criticalProb (ℱ n) < 1 := criticalProb_lt_one (hℱ n)
    have hPcIcc : criticalProb (ℱ n) ∈ Set.Icc (0 : ℝ) 1 := ⟨hPcPos.le, hPcLt1.le⟩
    have hMulLe : (k : ℝ) * criticalProb (ℱ n) ≤ p n := (le_div_iff₀ hPcPos).mp hn
    have hMinLe : min ((k : ℝ) * criticalProb (ℱ n)) 1 ≤ p n :=
      (min_le_left _ _).trans hMulLe
    have hMinIcc : min ((k : ℝ) * criticalProb (ℱ n)) 1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min (mul_nonneg (Nat.cast_nonneg k) hPcPos.le) zero_le_one, min_le_right _ _⟩
    have hMono := monotoneOn_pBiasedMeasure (hℱ n).isUpperSet hMinIcc (hp n) hMinLe
    have hAmp := one_sub_pBiasedMeasure_min_mul_le (hℱ n).isUpperSet hPcIcc k
    rw [pBiasedMeasure_criticalProb (hℱ n), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hAmp
    linarith

/-- Every sequence of nontrivial upper sets $\mathcal{F}_n \subseteq \mathcal{P}(X_n)$ admits a
threshold sequence. -/
theorem exists_isThreshold.{u} {X : ℕ → Type u} [∀ n, Fintype (X n)]
    {ℱ : ∀ n, Set (Finset (X n))} (hℱ : ∀ n, IsNontrivialUpperSet (ℱ n)) :
    ∃ pStar : ℕ → ℝ, IsThreshold ℱ pStar :=
  ⟨fun n ↦ criticalProb (ℱ n), isThreshold_criticalProb hℱ⟩

/-- The critical probability of the full-ground hitting family on `Fin (n + 2)` converges to $0$
as $n \to \infty$. -/
lemma tendsto_criticalProb_hittingFamily_univ_zero :
    Filter.Tendsto
      (fun n : ℕ ↦ criticalProb (hittingFamily (Finset.univ : Finset (Fin (n + 2)))))
      Filter.atTop (nhds 0) := by
  have hUpper : Filter.Tendsto (fun n : ℕ ↦ Real.log 2 / ((n + 2 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hMul := tendsto_one_div_nat_add_two.const_mul (Real.log 2)
    rw [mul_zero] at hMul
    exact hMul.congr fun n ↦ mul_one_div (Real.log 2) ((n + 2 : ℕ) : ℝ)
  refine squeeze_zero
    (fun n ↦ (criticalProb_pos (isNontrivialUpperSet_hittingFamily Finset.univ_nonempty)).le)
    (fun n ↦ ?_) hUpper
  simpa only [Finset.card_univ, Fintype.card_fin] using
    criticalProb_hittingFamily_le (T := (Finset.univ : Finset (Fin (n + 2)))) Finset.univ_nonempty

/-- Benchmark non-vacuity check for the subthreshold branch of `BooleanFunction.IsThreshold` on the
full-ground hitting families on `Fin (n + 2)`. -/
theorem exists_subthreshold_hittingFamily_univ :
    ∃ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) ∧
      Filter.Tendsto
        (fun n ↦ p n / criticalProb (hittingFamily (Finset.univ : Finset (Fin (n + 2)))))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n ↦ pBiasedMeasure (p n) (hittingFamily (Finset.univ : Finset (Fin (n + 2)))))
        Filter.atTop (nhds 0) := by
  let p : ℕ → ℝ :=
    fun n ↦ criticalProb (hittingFamily (Finset.univ : Finset (Fin (n + 2)))) ^ 2
  have hpIcc : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    have hPc := criticalProb_mem_Ioo
      (isNontrivialUpperSet_hittingFamily (T := (Finset.univ : Finset (Fin (n + 2))))
        Finset.univ_nonempty)
    exact ⟨sq_nonneg _, pow_le_one₀ hPc.1.le hPc.2.le⟩
  have hRatio : Filter.Tendsto
      (fun n ↦ p n / criticalProb (hittingFamily (Finset.univ : Finset (Fin (n + 2)))))
      Filter.atTop (nhds 0) := by
    refine tendsto_criticalProb_hittingFamily_univ_zero.congr fun n ↦ ?_
    have hPos := criticalProb_pos
      (isNontrivialUpperSet_hittingFamily (T := (Finset.univ : Finset (Fin (n + 2))))
        Finset.univ_nonempty)
    dsimp only [p]
    rw [sq, mul_div_cancel_right₀ _ hPos.ne']
  exact ⟨p, hpIcc, hRatio,
    (isThreshold_criticalProb (fun n ↦ isNontrivialUpperSet_hittingFamily Finset.univ_nonempty)).2.1
      p hpIcc hRatio⟩

/-- Benchmark non-vacuity check for the superthreshold branch of `BooleanFunction.IsThreshold` on
the full-ground hitting families on `Fin (n + 2)`. -/
theorem exists_superthreshold_hittingFamily_univ :
    ∃ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) ∧
      Filter.Tendsto
        (fun n ↦ p n / criticalProb (hittingFamily (Finset.univ : Finset (Fin (n + 2)))))
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun n ↦ pBiasedMeasure (p n) (hittingFamily (Finset.univ : Finset (Fin (n + 2)))))
        Filter.atTop (nhds 1) := by
  let p : ℕ → ℝ :=
    fun n ↦ Real.sqrt (criticalProb (hittingFamily (Finset.univ : Finset (Fin (n + 2)))))
  have hpIcc : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    have hPc := criticalProb_mem_Ioo
      (isNontrivialUpperSet_hittingFamily (T := (Finset.univ : Finset (Fin (n + 2))))
        Finset.univ_nonempty)
    exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hPc.2.le⟩
  have hRatio : Filter.Tendsto
      (fun n ↦ p n / criticalProb (hittingFamily (Finset.univ : Finset (Fin (n + 2)))))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    let M : ℝ := max B 1
    have hMPos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    refine ((tendsto_order.mp tendsto_criticalProb_hittingFamily_univ_zero).2
        (1 / M ^ 2) (by positivity)).mono fun n hn ↦ ?_
    have hPcPos := criticalProb_pos
      (isNontrivialUpperSet_hittingFamily (T := (Finset.univ : Finset (Fin (n + 2))))
        Finset.univ_nonempty)
    have hsPos : 0 < p n := Real.sqrt_pos.mpr hPcPos
    have hsLe : p n ≤ 1 / M := by
      calc p n ≤ Real.sqrt (1 / M ^ 2) := Real.sqrt_le_sqrt hn.le
        _ = 1 / M := by rw [one_div, Real.sqrt_inv, Real.sqrt_sq hMPos.le, one_div]
    have hEq : p n / criticalProb (hittingFamily (Finset.univ : Finset (Fin (n + 2)))) =
        1 / p n := by
      have hSq : p n * p n =
          criticalProb (hittingFamily (Finset.univ : Finset (Fin (n + 2)))) :=
        Real.mul_self_sqrt hPcPos.le
      rw [← hSq, div_mul_eq_div_div, div_self hsPos.ne']
    rw [hEq]
    exact (le_max_left B 1).trans ((le_div_iff₀ hsPos).mpr
      ((mul_le_mul_of_nonneg_left hsLe hMPos.le).trans_eq (mul_one_div_cancel hMPos.ne')))
  exact ⟨p, hpIcc, hRatio,
    (isThreshold_criticalProb (fun n ↦ isNontrivialUpperSet_hittingFamily Finset.univ_nonempty)).2.2
      p hpIcc hRatio⟩

/-- Negative separation witness for `BooleanFunction.IsThreshold`: the constant sequence $p^*(n) =
1$ is not a threshold for the full-ground hitting families on `Fin (n + 2)`. -/
theorem not_isThreshold_hittingFamily_univ_const_one :
    ¬ IsThreshold (fun n ↦ hittingFamily (Finset.univ : Finset (Fin (n + 2)))) (fun _ ↦ 1) := by
  intro hT
  let ℱ : ∀ n, Set (Finset (Fin (n + 2))) :=
    fun n ↦ hittingFamily (Finset.univ : Finset (Fin (n + 2)))
  have hUp : ∀ n, IsNontrivialUpperSet (ℱ n) :=
    fun _ ↦ isNontrivialUpperSet_hittingFamily Finset.univ_nonempty
  have hpIcc : ∀ n, criticalProb (ℱ n) ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨(criticalProb_pos (hUp n)).le, (criticalProb_lt_one (hUp n)).le⟩
  have hDiv : Filter.Tendsto (fun n ↦ criticalProb (ℱ n) / 1) Filter.atTop (nhds 0) := by
    simpa only [div_one] using tendsto_criticalProb_hittingFamily_univ_zero
  have hMeasZero := hT.2.1 (fun n ↦ criticalProb (ℱ n)) hpIcc hDiv
  have hMeasHalf : Filter.Tendsto (fun n ↦ pBiasedMeasure (criticalProb (ℱ n)) (ℱ n))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    simpa only [pBiasedMeasure_criticalProb (hUp _)] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ)) (f := Filter.atTop))
  have hHalfEqZero : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique hMeasHalf hMeasZero
  norm_num at hHalfEqZero

end SequentialThreshold

/-! ### Park–Pham Theorem and Universal Constant Lower Bound -/

section ParkPhamUniversalConstant

/-- A real number $K$ is a universal Park–Pham constant (at universe level `u`) if for every finite
ground type $X : \mathrm{Type}\ u$ and every nontrivial upper set
$\mathcal{F} \subseteq \mathcal{P}(X)$,
$q(\mathcal{F}) \le p_c(\mathcal{F}) \le K \, q(\mathcal{F}) \, \log_2 \ell(\mathcal{F})$. -/
def IsParkPhamConstant.{u} (K : ℝ) : Prop :=
  ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
    expectationThreshold ℱ ≤ criticalProb ℱ ∧ criticalProb ℱ ≤ kahnKalaiBound K ℱ

/-- Definitional characterization of `BooleanFunction.IsParkPhamConstant`. -/
lemma isParkPhamConstant_def.{u} (K : ℝ) :
    IsParkPhamConstant.{u} K ↔
      ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
        expectationThreshold ℱ ≤ criticalProb ℱ ∧ criticalProb ℱ ≤ kahnKalaiBound K ℱ := Iff.rfl

/-- Simp characterization of `BooleanFunction.IsParkPhamConstant`. -/
@[simp, grind =] lemma isParkPhamConstant_iff.{u} {K : ℝ} :
    IsParkPhamConstant.{u} K ↔
      ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
        expectationThreshold ℱ ≤ criticalProb ℱ ∧ criticalProb ℱ ≤ kahnKalaiBound K ℱ := Iff.rfl

/-- **Park–Pham Theorem** (base-$2$ logarithm formulation): there exists a universal constant $K$
such that for every finite ground type $X$ and every nontrivial upper set
$\mathcal{F} \subseteq \mathcal{P}(X)$,
$q(\mathcal{F}) \le p_c(\mathcal{F}) \le K \, q(\mathcal{F}) \, \log_2 \ell(\mathcal{F})$. -/
theorem park_pham_theorem.{u} :
    ∃ K : ℝ, ∀ {X : Type u} [Fintype X] (ℱ : Set (Finset X)), IsNontrivialUpperSet ℱ →
      expectationThreshold ℱ ≤ criticalProb ℱ ∧
        criticalProb ℱ ≤ K * expectationThreshold ℱ * Real.logb 2 (ellParam ℱ : ℝ) := by
  obtain ⟨K₀, _, hPP⟩ := park_pham_kahn_kalai.{u}
  refine ⟨K₀ * Real.log 2, fun ℱ hℱ ↦ ⟨expectationThreshold_le_criticalProb hℱ, ?_⟩⟩
  have hLog2Ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  refine (hPP ℱ hℱ).trans_eq ?_
  rw [← Real.log_div_log]
  field_simp

/-- Existence of a universal Park–Pham constant (`BooleanFunction.IsParkPhamConstant`) in every
universe level `u`. -/
theorem exists_isParkPhamConstant.{u} : ∃ K : ℝ, IsParkPhamConstant.{u} K := by
  obtain ⟨K, hK⟩ := park_pham_theorem.{u}
  exact ⟨K, fun ℱ hℱ ↦ by simpa only [kahnKalaiBound_def] using hK ℱ hℱ⟩

/-- Every universal Park–Pham constant satisfies $1 < K$, witnessed by lifting the two-element
hitting family on `Fin 2` into `Type u`. -/
theorem one_lt_of_isParkPhamConstant.{u} {K : ℝ} (hK : IsParkPhamConstant.{u} K) : 1 < K := by
  let ℱ₀ : Set (Finset (Fin 2)) := hittingFamily (Finset.univ : Finset (Fin 2))
  let e : Fin 2 ≃ ULift.{u} (Fin 2) := Equiv.ulift.symm
  have hNe : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
  have hℱ₀ : IsNontrivialUpperSet ℱ₀ := isNontrivialUpperSet_hittingFamily hNe
  have hBound : criticalProb (mapFamily e ℱ₀) ≤ kahnKalaiBound K (mapFamily e ℱ₀) :=
    (hK (mapFamily e ℱ₀) (isNontrivialUpperSet_mapFamily e hℱ₀)).2
  rw [criticalProb_mapFamily, kahnKalaiBound_def, expectationThreshold_mapFamily,
    ellParam_mapFamily] at hBound
  have hq : expectationThreshold ℱ₀ = 1 / 4 := by
    rw [expectationThreshold_hittingFamily hNe, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hLog : Real.logb 2 (ellParam ℱ₀ : ℝ) = 1 := by
    rw [ellParam_hittingFamily hNe, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
  rw [hq, hLog, mul_one] at hBound
  have hMeasQuarter : pBiasedMeasure (1 / 4 : ℝ) ℱ₀ < pBiasedMeasure (criticalProb ℱ₀) ℱ₀ := by
    rw [pBiasedMeasure_hittingFamily, Finset.card_univ, Fintype.card_fin,
      pBiasedMeasure_criticalProb hℱ₀]
    norm_num
  have hPcIcc : criticalProb ℱ₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(criticalProb_pos hℱ₀).le, (criticalProb_lt_one hℱ₀).le⟩
  have hQuarterLt : (1 / 4 : ℝ) < criticalProb ℱ₀ :=
    ((strictMonoOn_pBiasedMeasure hℱ₀).lt_iff_lt (by constructor <;> norm_num) hPcIcc).mp
      hMeasQuarter
  linarith

/-- Every universal Park–Pham constant is strictly positive. -/
lemma pos_of_isParkPhamConstant.{u} {K : ℝ} (hK : IsParkPhamConstant.{u} K) : 0 < K :=
  zero_lt_one.trans (one_lt_of_isParkPhamConstant hK)

end ParkPhamUniversalConstant

end BooleanFunction
