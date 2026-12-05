module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Artigue, Luis Ferrari, and Jorge
   Groisman, "Nonstandard analysis of asymptotic points of expansive systems", arXiv:2412.10201,
   https://arxiv.org/abs/2412.10201. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10201.AsymptoticNSA
public import Papers.arxiv_2412_10201.ExpansivitySup
public import Papers.arxiv_2412_10201.SelfSimilarMetric

/-!
# Direct Hyperbolic Decay of Nonstandard Expansivity Constants

This module formalizes Theorem `\ref{Directo}` of Section 6 of Alfonso Artigue, Luis Ferrari,
and Jorge Groisman, *Nonstandard analysis of asymptotic points of expansive systems*
(`arXiv:2412.10201`, CC0 1.0): if `dist` is an expansive hyperbolic metric with expanding factor
`lam > 1` for a homeomorphism `f : X ≃ₜ X` and `f` admits doubly asymptotic points `x ≠ y`, then
there exists a standard constant `C > 0` such that
`starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)` for every infinite
nonstandard natural number `N : StarNat`.

## Main declarations

- `Papers.«arxiv-2412.10201».exists_const_forall_starExpansivitySup_lt_of_doublyAsymptotic`:
  exponential decay of `starExpansivitySup f N` for every infinite `N : StarNat` given a distinct
  doubly asymptotic pair `x ≠ y`.
- `Papers.«arxiv-2412.10201».exists_const_forall_starExpansivitySup_lt`:
  the same exponential decay formulated directly from `HasDoublyAsymptoticPts f`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10201v1`):
- §6 Theorem `\ref{Directo}` (lines 821–831):
  `exists_const_forall_starExpansivitySup_lt_of_doublyAsymptotic`,
  `exists_const_forall_starExpansivitySup_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2412_10201

open Filter Dynamics Hyperreal Metric
open scoped Topology

private lemma zpow_dist_le_of_doubly_bounded {X : Type*} [MetricSpace X] {c lam : ℝ}
    {f : X ≃ₜ X} (hhyp : IsExpansiveHyperbolicMetric c lam f) {x y : X} {M₀ : ℕ}
    (hM₀ : ∀ k : ℤ, (M₀ : ℤ) ≤ |k| → dist ((f ^ k) x) ((f ^ k) y) ≤ c)
    {n : ℕ} (hn : 2 * M₀ + 1 < n) (q : ℤ) :
    dist (((f ^ n) ^ q) ((f ^ ((n / 2 : ℕ) : ℤ)) x))
      (((f ^ n) ^ q) ((f ^ ((n / 2 : ℕ) : ℤ)) y)) ≤
        (c * lam ^ (M₀ + 1)) / lam ^ ((n : ℝ) / 2) := by
  have hlam : 1 < lam := (isExpansiveHyperbolicMetric_iff.mp hhyp).1
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hc0 : 0 < c := (isTwoSidedExpansiveWith_iff.mp
    (isExpansiveHyperbolicMetric_iff.mp hhyp).2.1).1
  set r : ℕ := n / 2
  have hr_gt : M₀ < r := by omega
  have hfor_c : ∀ j : ℕ,
      dist ((f ^ (j : ℤ)) ((f ^ (M₀ : ℤ)) x)) ((f ^ (j : ℤ)) ((f ^ (M₀ : ℤ)) y)) ≤ c :=
    fun j ↦ by
      rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply]
      apply hM₀
      rw [abs_of_nonneg (by omega)]
      omega
  have hback_c : ∀ j : ℕ,
      dist ((f ^ (-(j : ℤ))) ((f ^ (-(M₀ : ℤ))) x))
        ((f ^ (-(j : ℤ))) ((f ^ (-(M₀ : ℤ))) y)) ≤ c := fun j ↦ by
    rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply]
    apply hM₀
    have hj_neg : -(j : ℤ) + -(M₀ : ℤ) ≤ 0 := by omega
    rw [abs_of_nonpos hj_neg]
    omega
  have hpow_le : lam ^ ((n : ℝ) / 2) ≤ lam ^ (r + 1) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hlam.le ?_
    have hn_le : n ≤ 2 * r + 1 := by omega
    have hn_real : (n : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast hn_le
    push_cast
    linarith
  have hdiv_bound : c / lam ^ (r - M₀) ≤ (c * lam ^ (M₀ + 1)) / lam ^ ((n : ℝ) / 2) := by
    have hsplit : lam ^ (r + 1) = lam ^ (r - M₀) * lam ^ (M₀ + 1) := by
      rw [← pow_add, show r - M₀ + (M₀ + 1) = r + 1 by omega]
    have hlam_rM : 0 < lam ^ (r - M₀) := pow_pos hlam0 _
    have hlam_M1 : 0 < lam ^ (M₀ + 1) := pow_pos hlam0 _
    have hlam_half : 0 < lam ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hlam0 _
    have hfrac : c / lam ^ (r - M₀) = (c * lam ^ (M₀ + 1)) / lam ^ (r + 1) := by
      rw [hsplit]
      field_simp [hlam_rM.ne', hlam_M1.ne']
    rw [hfrac]
    exact div_le_div_of_nonneg_left (mul_pos hc0 hlam_M1).le hlam_half hpow_le
  have hstep_base : ∀ z : X,
      ((f ^ n) ^ q) ((f ^ (r : ℤ)) z) = (f ^ ((n : ℤ) * q + (r : ℤ))) z := fun z ↦ by
    rw [← zpow_natCast, ← zpow_mul, homeomorph_zpow_add_apply]
  rw [hstep_base x, hstep_base y]
  rcases le_or_gt 0 q with hq | hq
  · set d : ℕ := ((n : ℤ) * q + (r : ℤ) - (M₀ : ℤ)).toNat
    have hd_ge : r - M₀ ≤ d := by
      have hnq : 0 ≤ (n : ℤ) * q := mul_nonneg (Int.natCast_nonneg n) hq
      omega
    have hcast : (n : ℤ) * q + (r : ℤ) = (d : ℤ) + (M₀ : ℤ) := by
      have hnq : 0 ≤ (n : ℤ) * q := mul_nonneg (Int.natCast_nonneg n) hq
      omega
    rw [hcast, homeomorph_zpow_add_apply, homeomorph_zpow_add_apply]
    have hdecay := hhyp.dist_zpow_le_div_nat hfor_c d
    have hM0_le : dist ((f ^ (M₀ : ℤ)) x) ((f ^ (M₀ : ℤ)) y) ≤ c :=
      hM₀ (M₀ : ℤ) (by rw [abs_of_nonneg (Int.natCast_nonneg M₀)])
    have hpow_mono : lam ^ (r - M₀) ≤ lam ^ d :=
      (pow_le_pow_iff_right₀ hlam).mpr hd_ge
    calc dist ((f ^ (d : ℤ)) ((f ^ (M₀ : ℤ)) x)) ((f ^ (d : ℤ)) ((f ^ (M₀ : ℤ)) y))
        ≤ dist ((f ^ (M₀ : ℤ)) x) ((f ^ (M₀ : ℤ)) y) / lam ^ d := hdecay
      _ ≤ c / lam ^ d := div_le_div_of_nonneg_right hM0_le (pow_pos hlam0 d).le
      _ ≤ c / lam ^ (r - M₀) := div_le_div_of_nonneg_left hc0.le (pow_pos hlam0 _) hpow_mono
      _ ≤ (c * lam ^ (M₀ + 1)) / lam ^ ((n : ℝ) / 2) := hdiv_bound
  · set d : ℕ := (-((n : ℤ) * q + (r : ℤ)) - (M₀ : ℤ)).toNat
    have hd_ge : r - M₀ ≤ d := by
      have hq1 : q ≤ -1 := by omega
      have hnq : (n : ℤ) * q ≤ -(n : ℤ) := by nlinarith
      omega
    have hcast : (n : ℤ) * q + (r : ℤ) = -(d : ℤ) + -(M₀ : ℤ) := by
      have hq1 : q ≤ -1 := by omega
      have hnq : (n : ℤ) * q ≤ -(n : ℤ) := by nlinarith
      omega
    rw [hcast, homeomorph_zpow_add_apply, homeomorph_zpow_add_apply]
    have hdecay := hhyp.dist_neg_zpow_le_div_nat hback_c d
    have hM0_le : dist ((f ^ (-(M₀ : ℤ))) x) ((f ^ (-(M₀ : ℤ))) y) ≤ c :=
      hM₀ (-(M₀ : ℤ)) (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg M₀)])
    have hpow_mono : lam ^ (r - M₀) ≤ lam ^ d :=
      (pow_le_pow_iff_right₀ hlam).mpr hd_ge
    calc dist ((f ^ (-(d : ℤ))) ((f ^ (-(M₀ : ℤ))) x))
            ((f ^ (-(d : ℤ))) ((f ^ (-(M₀ : ℤ))) y))
        ≤ dist ((f ^ (-(M₀ : ℤ))) x) ((f ^ (-(M₀ : ℤ))) y) / lam ^ d := hdecay
      _ ≤ c / lam ^ d := div_le_div_of_nonneg_right hM0_le (pow_pos hlam0 d).le
      _ ≤ c / lam ^ (r - M₀) := div_le_div_of_nonneg_left hc0.le (pow_pos hlam0 _) hpow_mono
      _ ≤ (c * lam ^ (M₀ + 1)) / lam ^ ((n : ℝ) / 2) := hdiv_bound

/-- If `dist` is an expansive hyperbolic metric for `f` with expanding factor `lam` and
`x ≠ y` are doubly asymptotic under `f`, then there exists a standard `C > 0` such that
`starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)` for every
infinite nonstandard natural number `N`. -/
theorem exists_const_forall_starExpansivitySup_lt_of_doublyAsymptotic
    {X : Type*} [MetricSpace X] {c lam : ℝ} {f : X ≃ₜ X}
    (hhyp : IsExpansiveHyperbolicMetric c lam f) {x y : X} (hne : x ≠ y)
    (hs : y ∈ stableSet f x) (hu : y ∈ unstableSet f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : StarNat, IsInfiniteNat N →
      starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2) := by
  have hlam : 1 < lam := (isExpansiveHyperbolicMetric_iff.mp hhyp).1
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hc0 : 0 < c := (isTwoSidedExpansiveWith_iff.mp
    (isExpansiveHyperbolicMetric_iff.mp hhyp).2.1).1
  rw [mem_stableSet_iff, Metric.tendsto_atTop] at hs
  rw [mem_unstableSet_iff, Metric.tendsto_atTop] at hu
  obtain ⟨M₁, hM₁⟩ := hs c hc0
  obtain ⟨M₂, hM₂⟩ := hu c hc0
  set M₀ : ℕ := max M₁ M₂
  have hM₁_le : M₁ ≤ M₀ := le_max_left M₁ M₂
  have hM₂_le : M₂ ≤ M₀ := le_max_right M₁ M₂
  have hM₀ : ∀ k : ℤ, (M₀ : ℤ) ≤ |k| → dist ((f ^ k) x) ((f ^ k) y) ≤ c := fun k hk ↦ by
    rcases le_or_gt 0 k with hk_nn | hk_neg
    · have hk_abs : (M₀ : ℤ) ≤ k := by rwa [abs_of_nonneg hk_nn] at hk
      have hk1 := hM₁ k.toNat (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk1
      rw [show k = (k.toNat : ℤ) by omega]
      exact hk1.le
    · have hk_abs : (M₀ : ℤ) ≤ -k := by rwa [abs_of_neg hk_neg] at hk
      have hk2 := hM₂ (-k).toNat (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk2
      rw [show k = -((-k).toNat : ℤ) by omega]
      exact hk2.le
  refine ⟨c * lam ^ (M₀ + 1) + 1, by positivity, fun N hN ↦ ?_⟩
  have hN_gt : ((2 * M₀ + 1 : ℕ) : StarNat) < N := isInfiniteNat_iff.mp hN (2 * M₀ + 1)
  induction N using Germ.inductionOn with | h fn =>
  have hfn_gt : ∀ᶠ i in hyperfilter ℕ, 2 * M₀ + 1 < fn i := Germ.coe_lt.mp hN_gt
  have hdiv : ((c * lam ^ (M₀ + 1) + 1 : ℝ) : ℝ*) /
      starRpow (lam : ℝ*) (starNatToReal (fn : StarNat) / 2) =
      ofSeq (fun i ↦ (c * lam ^ (M₀ + 1) + 1) / lam ^ ((fn i : ℝ) / 2)) := rfl
  rw [starExpansivitySup_coe, hdiv]
  refine ofSeq_lt_ofSeq.mpr (hfn_gt.mono fun i hi ↦ ?_)
  have hlam_half : 0 < lam ^ ((fn i : ℝ) / 2) := Real.rpow_pos_of_pos hlam0 _
  have hnum_pos : 0 < (c * lam ^ (M₀ + 1)) / lam ^ ((fn i : ℝ) / 2) := by positivity
  have hle : expansivitySup (f ^ (fn i)) ≤ (c * lam ^ (M₀ + 1)) / lam ^ ((fn i : ℝ) / 2) := by
    refine expansivitySup_le_of_exists_forall_dist_le hnum_pos ?_
    refine ⟨(f ^ ((fn i / 2 : ℕ) : ℤ)) x, (f ^ ((fn i / 2 : ℕ) : ℤ)) y,
      fun h ↦ hne ((f ^ ((fn i / 2 : ℕ) : ℤ)).injective h),
      fun q ↦ zpow_dist_le_of_doubly_bounded hhyp hM₀ hi q⟩
  have hlt : (c * lam ^ (M₀ + 1)) / lam ^ ((fn i : ℝ) / 2) <
      (c * lam ^ (M₀ + 1) + 1) / lam ^ ((fn i : ℝ) / 2) :=
    div_lt_div_of_pos_right (lt_add_one _) hlam_half
  exact hle.trans_lt hlt

/-- If `dist` is an expansive hyperbolic metric for `f` with expanding factor `lam` and `f`
admits doubly asymptotic points, then there exists a standard `C > 0` such that
`starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)` for every
infinite nonstandard natural number `N`. -/
theorem exists_const_forall_starExpansivitySup_lt
    {X : Type*} [MetricSpace X] {c lam : ℝ} {f : X ≃ₜ X}
    (hhyp : IsExpansiveHyperbolicMetric c lam f) (h : HasDoublyAsymptoticPts f) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : StarNat, IsInfiniteNat N →
      starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2) := by
  obtain ⟨_, _, hne, hs, hu⟩ := hasDoublyAsymptoticPts_iff.mp h
  exact exists_const_forall_starExpansivitySup_lt_of_doublyAsymptotic hhyp hne hs hu

end Papers.arxiv_2412_10201
