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

public import Papers.arxiv_2412_10201.ExpansivitySup
public import Papers.arxiv_2412_10201.SelfSimilarMetric
public import Papers.arxiv_2412_10201.UtzSchwartzman

/-!
# Converse Hyperbolic Decay and `λ = 1` Sharpness Witness

This module formalizes Theorem `\ref{Reciproco}` from Section 6 of Alfonso Artigue, Luis Ferrari,
and Jorge Groisman, *Nonstandard analysis of asymptotic points of expansive systems*
(`arXiv:2412.10201`, CC0 1.0), together with the local-Lipschitz converse engine used by the
self-similar main characterization and the `λ = 1` sharpness counterexample:

1. **Local-Lipschitz and bi-Lipschitz converse decay (`Theorem \ref{Reciproco}`)**:
   on a nontrivial compact metric space, if `f` is two-sided expansive with constant `c`,
   satisfies the local Lipschitz bound `max (dist (f u) (f v)) (dist (f.symm u) (f.symm v)) ≤
   lam * dist u v` on pairs with `dist u v ≤ c` (in particular, if `dist` is globally bi-Lipschitz
   with constant `lam`), `1 < lam`, and `starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*)
   (starNatToReal N / 2)` for some standard `C > 0` and infinite `N : StarNat`, then `f` admits
   doubly asymptotic points (`hasDoublyAsymptoticPts_of_local_lipschitz_of_starExpansivitySup_lt`,
   `hasDoublyAsymptoticPts_of_isBiLipschitzMetric_of_starExpansivitySup_lt`).
2. **Sharpness of `1 < lam`**:
   `exists_counterexample_reciproco_biLipschitz_one` constructs a discrete two-point identity system
   satisfying all unrefined hypotheses of Theorem `\ref{Reciproco}` at `lam = 1` without doubly
   asymptotic points.

## Main declarations

- `hasDoublyAsymptoticPts_of_local_lipschitz_of_starExpansivitySup_lt`:
  converse decay implication under local `lam`-Lipschitz expansion on `dist u v ≤ c`.
- `hasDoublyAsymptoticPts_of_isBiLipschitzMetric_of_starExpansivitySup_lt`:
  existence of doubly asymptotic points from bi-Lipschitz exponential decay (`1 < lam`) at an
  infinite nonstandard natural number `N` (`\ref{Reciproco}`).
- `exists_counterexample_reciproco_biLipschitz_one`:
  sharpness witness on `Fin 2` showing `1 < lam` cannot be weakened to `lam = 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10201v1`):
- §6 Theorem `\ref{Reciproco}` (lines 833–952):
  `hasDoublyAsymptoticPts_of_isBiLipschitzMetric_of_starExpansivitySup_lt` and the `lam = 1`
  counterexample `exists_counterexample_reciproco_biLipschitz_one`.
-/

@[expose] public section

namespace Papers.arxiv_2412_10201

open Filter Dynamics Hyperreal Metric
open scoped Topology

/-! ### 1. Converse exponential decay from local Lipschitz growth (`Theorem \ref{Reciproco}`) -/

section ConverseDecay

private lemma shift_separation_into_unit_interval {X : Type*} [MetricSpace X] {c : ℝ}
    {f : X ≃ₜ X} {N : StarNat} (hN_pos : 0 < N) {x y : StarSpace X}
    {tol : ℝ*} (htol : tol < (c : ℝ*))
    (hNk : ∀ k : StarInt,
      starDist (starZPow f (N.toStarInt * k) x) (starZPow f (N.toStarInt * k) y) ≤ tol)
    {m₀ : StarInt} (hm₀ : (c : ℝ*) < starDist (starZPow f m₀ x) (starZPow f m₀ y)) :
    ∃ x₁ y₁ : StarSpace X, ∃ r₀ : StarInt,
      0 < r₀ ∧ r₀ < N.toStarInt ∧
      (c : ℝ*) < starDist (starZPow f r₀ x₁) (starZPow f r₀ y₁) ∧
      ∀ k : StarInt,
        starDist (starZPow f (N.toStarInt * k) x₁) (starZPow f (N.toStarInt * k) y₁) ≤ tol := by
  induction N using Germ.inductionOn with | h fn =>
  induction m₀ using Germ.inductionOn with | h fm =>
  have hfn_pos : ∀ᶠ i in hyperfilter ℕ, 0 < fn i := Germ.coe_lt.mp hN_pos
  let q : StarInt := ((fun i ↦ fm i / (fn i : ℤ)) : StarInt)
  let r₀ : StarInt := ((fun i ↦ fm i % (fn i : ℤ)) : StarInt)
  have hm_eq : (fm : StarInt) = StarNat.toStarInt (fn : StarNat) * q + r₀ := by
    rw [StarNat.toStarInt_coe]
    refine Germ.coe_eq.mpr (hfn_pos.mono fun i _ ↦ ?_)
    exact (Int.emod_add_mul_ediv (fm i) (fn i)).symm.trans (add_comm _ _)
  have hr₀_nn : 0 ≤ r₀ :=
    Germ.coe_le.mpr (hfn_pos.mono fun i hi ↦ Int.emod_nonneg (fm i) (by omega))
  have hr₀_lt : r₀ < StarNat.toStarInt (fn : StarNat) := by
    rw [StarNat.toStarInt_coe]
    exact Germ.coe_lt.mpr (hfn_pos.mono fun i hi ↦ Int.emod_lt_of_pos (fm i) (by omega))
  let x₁ := starZPow f (StarNat.toStarInt (fn : StarNat) * q) x
  let y₁ := starZPow f (StarNat.toStarInt (fn : StarNat) * q) y
  have hx₁_k : ∀ k : StarInt, starZPow f (StarNat.toStarInt (fn : StarNat) * k) x₁ =
      starZPow f (StarNat.toStarInt (fn : StarNat) * (k + q)) x := fun k ↦ by
    rw [← starZPow_add, mul_add]
  have hy₁_k : ∀ k : StarInt, starZPow f (StarNat.toStarInt (fn : StarNat) * k) y₁ =
      starZPow f (StarNat.toStarInt (fn : StarNat) * (k + q)) y := fun k ↦ by
    rw [← starZPow_add, mul_add]
  have hdist_r₀ : (c : ℝ*) < starDist (starZPow f r₀ x₁) (starZPow f r₀ y₁) := by
    rwa [← starZPow_add, ← starZPow_add, add_comm r₀, ← hm_eq]
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ by
    have h0' : (c : ℝ*) < starDist x₁ y₁ := by
      simpa only [h0, starZPow_zero] using hdist_r₀
    have h1' : starDist x₁ y₁ ≤ tol := by
      simpa only [mul_zero, starZPow_zero] using hNk q
    exact (h0'.trans (h1'.trans_lt htol)).false
  exact ⟨x₁, y₁, r₀, lt_of_le_of_ne hr₀_nn hr₀_ne.symm, hr₀_lt, hdist_r₀,
    fun k ↦ by rw [hx₁_k, hy₁_k]; exact hNk (k + q)⟩

private lemma real_pow_sub_lt_of_endpoint_bounds {c C lam : ℝ} {m₁ m₂ n : ℕ}
    (hc : 0 < c) (hC : 0 < C) (hlam : 1 < lam) (hm12 : m₁ ≤ m₂) (hm2n : m₂ ≤ n)
    (h1 : c < lam ^ m₁ * (C / lam ^ ((n : ℝ) / 2)))
    (h2 : c < lam ^ (n - m₂) * (C / lam ^ ((n : ℝ) / 2))) :
    lam ^ (m₂ - m₁) < (C / c) ^ 2 := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hhalf_pos : 0 < lam ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hlam0 _
  have hsq : lam ^ ((n : ℝ) / 2) * lam ^ ((n : ℝ) / 2) = lam ^ n := by
    rw [← Real.rpow_add hlam0, add_halves, Real.rpow_natCast]
  have hprod : c * c <
      (lam ^ m₁ * (C / lam ^ ((n : ℝ) / 2))) * (lam ^ (n - m₂) * (C / lam ^ ((n : ℝ) / 2))) :=
    mul_lt_mul h1 h2.le hc (by positivity)
  have hpow_split : lam ^ n = lam ^ (m₂ - m₁) * (lam ^ m₁ * lam ^ (n - m₂)) := by
    rw [← pow_add, ← pow_add, show m₂ - m₁ + (m₁ + (n - m₂)) = n by omega]
  have hrhs : (lam ^ m₁ * (C / lam ^ ((n : ℝ) / 2))) *
      (lam ^ (n - m₂) * (C / lam ^ ((n : ℝ) / 2))) = (C * C) / lam ^ (m₂ - m₁) := by
    have hpow_m : 0 < lam ^ m₁ := pow_pos hlam0 m₁
    have hpow_nm : 0 < lam ^ (n - m₂) := pow_pos hlam0 (n - m₂)
    calc (lam ^ m₁ * (C / lam ^ ((n : ℝ) / 2))) * (lam ^ (n - m₂) * (C / lam ^ ((n : ℝ) / 2)))
        = (C * C) * (lam ^ m₁ * lam ^ (n - m₂)) /
            (lam ^ ((n : ℝ) / 2) * lam ^ ((n : ℝ) / 2)) := by ring
      _ = (C * C) * (lam ^ m₁ * lam ^ (n - m₂)) /
            (lam ^ (m₂ - m₁) * (lam ^ m₁ * lam ^ (n - m₂))) := by rw [hsq, hpow_split]
      _ = (C * C) / lam ^ (m₂ - m₁) := by field_simp [hpow_m.ne', hpow_nm.ne']
  rw [hrhs, lt_div_iff₀ (pow_pos hlam0 (m₂ - m₁))] at hprod
  calc lam ^ (m₂ - m₁) = (c * c) * lam ^ (m₂ - m₁) / (c * c) := by field_simp [hc.ne']
    _ < (C * C) / (c * c) := div_lt_div_of_pos_right hprod (mul_pos hc hc)
    _ = (C / c) ^ 2 := by ring

private lemma isInfinitePosInt_of_starInfClose_base {X : Type*} [MetricSpace X] [CompactSpace X]
    {c : ℝ} {f : X ≃ₜ X} (hc : 0 < c) {x y : StarSpace X} {M : StarNat}
    (hclose : starInfClose x y)
    (hgt : (c : ℝ*) < starDist (starZPow f M.toStarInt x) (starZPow f M.toStarInt y)) :
    IsInfinitePosInt M.toStarInt := by
  by_contra hnot
  have hnot_nat : ¬ IsInfiniteNat M := fun h ↦ hnot h.toStarInt_isInfinitePosInt
  obtain ⟨k, rfl⟩ := exists_nat_of_not_isInfiniteNat hnot_nat
  rw [StarNat.toStarInt_const, ← Int.cast_natCast] at hgt
  have hlt := starInfClose_iff_forall_lt.mp (starInfClose_starZPow_const f (k : ℤ) hclose) c hc
  exact (hgt.trans hlt).false

private lemma isInfinitePosInt_sub_of_starInfClose_end {X : Type*} [MetricSpace X] [CompactSpace X]
    {c : ℝ} {f : X ≃ₜ X} (hc : 0 < c) {x y : StarSpace X} {N : StarNat} {m₂ : StarInt}
    (hle : m₂ ≤ N.toStarInt)
    (hcloseN : starInfClose (starZPow f N.toStarInt x) (starZPow f N.toStarInt y))
    (hgt : (c : ℝ*) < starDist (starZPow f m₂ x) (starZPow f m₂ y)) :
    IsInfinitePosInt (N.toStarInt - m₂) := by
  by_contra hnot
  have hnot_inf : ¬ IsInfiniteInt (N.toStarInt - m₂) := by
    intro hinf
    rcases isInfiniteInt_iff_pos_or_neg.mp hinf with hp | hn
    · exact hnot hp
    · exact ((sub_nonneg.mpr hle).trans_lt hn.neg).false
  obtain ⟨k, hk⟩ := exists_nat_of_nonneg_of_not_isInfiniteInt (sub_nonneg.mpr hle) hnot_inf
  have hm₂ : m₂ = ((-(k : ℤ) : ℤ) : StarInt) + N.toStarInt := by
    rw [Int.cast_neg, Int.cast_natCast]
    linarith
  have hclose_m₂ : starInfClose (starZPow f m₂ x) (starZPow f m₂ y) := by
    rw [hm₂, starZPow_add, starZPow_add]
    exact starInfClose_starZPow_const f (-(k : ℤ)) hcloseN
  exact (hgt.trans (starInfClose_iff_forall_lt.mp hclose_m₂ c hc)).false

private lemma mem_stableSet_and_unstableSet_of_window {X : Type*} [MetricSpace X] [CompactSpace X]
    {c : ℝ} {f : X ≃ₜ X} (hf : IsTwoSidedExpansiveWith c f) {x₁ y₁ : StarSpace X}
    {m₁ m₂ : StarInt} {h : ℕ} (hm_eq : m₂ = m₁ + (h : StarInt))
    (hm₁_gt : (c : ℝ*) < starDist (starZPow f m₁ x₁) (starZPow f m₁ y₁))
    (hback : ∀ n : ℕ, 1 ≤ n →
      starDist (starZPow f (m₁ - (n : StarInt)) x₁)
        (starZPow f (m₁ - (n : StarInt)) y₁) ≤ (c : ℝ*))
    (hfor : ∀ n : ℕ, 1 ≤ n →
      starDist (starZPow f (m₂ + (n : StarInt)) x₁)
        (starZPow f (m₂ + (n : StarInt)) y₁) ≤ (c : ℝ*)) :
    ∃ x' y' : X, x' ≠ y' ∧ y' ∈ stableSet f x' ∧ y' ∈ unstableSet f x' := by
  obtain ⟨x', hx'⟩ := robinson_isCompact_iff.mp inferInstance (starZPow f m₁ x₁)
  obtain ⟨y', hy'⟩ := robinson_isCompact_iff.mp inferInstance (starZPow f m₁ y₁)
  have hdist_ge : c ≤ dist x' y' :=
    le_dist_of_starInfClose (starInfClose_symm hx') (starInfClose_symm hy') hm₁_gt.le
  have hne' : x' ≠ y' := fun heq ↦ by
    rw [heq, dist_self] at hdist_ge
    have hc0 : 0 < c := (isTwoSidedExpansiveWith_iff.mp hf).1
    linarith
  have hu : y' ∈ unstableSet f x' := by
    refine mem_unstableSet_of_forall_pos_dist_le hf fun n hn ↦ ?_
    have hadd : m₁ - (n : StarInt) = ((-(n : ℤ) : ℤ) : StarInt) + m₁ := by
      rw [Int.cast_neg, Int.cast_natCast, sub_eq_add_neg, add_comm]
    have hxs : starInfClose (starZPow f (m₁ - (n : StarInt)) x₁)
        (((f ^ (-(n : ℤ))) x') : StarSpace X) := by
      rw [hadd, starZPow_add]
      exact continuous_starZPow_const_infClose f (-(n : ℤ)) (starInfClose_symm hx')
    have hys : starInfClose (starZPow f (m₁ - (n : StarInt)) y₁)
        (((f ^ (-(n : ℤ))) y') : StarSpace X) := by
      rw [hadd, starZPow_add]
      exact continuous_starZPow_const_infClose f (-(n : ℤ)) (starInfClose_symm hy')
    exact dist_le_of_starInfClose hxs hys (hback n hn)
  have hs : y' ∈ stableSet f x' := by
    rw [← zpow_mem_stableSet_zpow_iff (h : ℤ)]
    refine mem_stableSet_of_forall_pos_dist_le hf fun n hn ↦ ?_
    have hadd : m₂ + (n : StarInt) = (((n : ℤ) + (h : ℤ) : ℤ) : StarInt) + m₁ := by
      rw [hm_eq, Int.cast_add, Int.cast_natCast, Int.cast_natCast]
      ring
    have hzpow : ∀ z : X, (f ^ (n : ℤ)) ((f ^ (h : ℤ)) z) = (f ^ ((n : ℤ) + (h : ℤ))) z :=
      fun z ↦ (homeomorph_zpow_add_apply f (n : ℤ) (h : ℤ) z).symm
    have hxs : starInfClose (starZPow f (m₂ + (n : StarInt)) x₁)
        (((f ^ (n : ℤ)) ((f ^ (h : ℤ)) x')) : StarSpace X) := by
      rw [hzpow x', hadd, starZPow_add]
      exact continuous_starZPow_const_infClose f ((n : ℤ) + (h : ℤ)) (starInfClose_symm hx')
    have hys : starInfClose (starZPow f (m₂ + (n : StarInt)) y₁)
        (((f ^ (n : ℤ)) ((f ^ (h : ℤ)) y')) : StarSpace X) := by
      rw [hzpow y', hadd, starZPow_add]
      exact continuous_starZPow_const_infClose f ((n : ℤ) + (h : ℤ)) (starInfClose_symm hy')
    exact dist_le_of_starInfClose hxs hys (hfor n hn)
  exact ⟨x', y', hne', hs, hu⟩

private lemma local_lipschitz_dist_zpow_le_forward {X : Type*} [PseudoMetricSpace X] {c lam : ℝ}
    {f : X ≃ₜ X} (hlam : 0 ≤ lam)
    (hloc : ∀ u v : X, dist u v ≤ c →
      max (dist (f u) (f v)) (dist (f.symm u) (f.symm v)) ≤ lam * dist u v)
    {x y : X} (m : ℕ)
    (hstay : ∀ k : ℕ, k < m → dist ((f ^ (k : ℤ)) x) ((f ^ (k : ℤ)) y) ≤ c) :
    dist ((f ^ (m : ℤ)) x) ((f ^ (m : ℤ)) y) ≤ lam ^ m * dist x y := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih fun k hk ↦ hstay k (hk.trans (Nat.lt_succ_self m))
    have hstep : ∀ z : X, (f ^ ((m + 1 : ℕ) : ℤ)) z = f ((f ^ (m : ℤ)) z) := fun z ↦ by
      rw [Nat.cast_add, Nat.cast_one, add_comm, homeomorph_zpow_add_apply, zpow_one]
    rw [hstep x, hstep y, pow_succ', mul_assoc]
    have hle := (le_max_left _ _).trans (hloc _ _ (hstay m (Nat.lt_succ_self m)))
    exact hle.trans (mul_le_mul_of_nonneg_left ih' hlam)

private lemma local_lipschitz_dist_zpow_le_sub {X : Type*} [PseudoMetricSpace X] {c lam : ℝ}
    {f : X ≃ₜ X} (hlam : 0 ≤ lam)
    (hloc : ∀ u v : X, dist u v ≤ c →
      max (dist (f u) (f v)) (dist (f.symm u) (f.symm v)) ≤ lam * dist u v)
    {x y : X} (n d : ℕ) (hd : d ≤ n)
    (hstay : ∀ j : ℕ, j < d →
      dist ((f ^ ((n - j : ℕ) : ℤ)) x) ((f ^ ((n - j : ℕ) : ℤ)) y) ≤ c) :
    dist ((f ^ ((n - d : ℕ) : ℤ)) x) ((f ^ ((n - d : ℕ) : ℤ)) y) ≤
      lam ^ d * dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (Nat.le_of_succ_le hd) fun j hj ↦ hstay j (hj.trans (Nat.lt_succ_self d))
    have hstep : ∀ z : X,
        (f ^ ((n - (d + 1) : ℕ) : ℤ)) z = f.symm ((f ^ ((n - d : ℕ) : ℤ)) z) := fun z ↦ by
      have hs : f.symm ((f ^ ((n - d : ℕ) : ℤ)) z) =
          (f ^ (-1 : ℤ)) ((f ^ ((n - d : ℕ) : ℤ)) z) := by
        rw [zpow_neg_one]; rfl
      rw [hs, ← homeomorph_zpow_add_apply]
      exact congrArg (fun q : ℤ ↦ (f ^ q) z) (by omega)
    rw [hstep x, hstep y, pow_succ', mul_assoc]
    have hle := (le_max_right _ _).trans (hloc _ _ (hstay d (Nat.lt_succ_self d)))
    exact hle.trans (mul_le_mul_of_nonneg_left ih' hlam)

private lemma exists_nat_diff_of_endpoint_bounds_of_local_lipschitz
    {X : Type*} [MetricSpace X] {lam C c : ℝ} {f : X ≃ₜ X}
    (hloc : ∀ u v : X, dist u v ≤ c →
      max (dist (f u) (f v)) (dist (f.symm u) (f.symm v)) ≤ lam * dist u v)
    (hlam : 1 < lam) (hC : 0 < C) (hc0 : 0 < c)
    {fn fm₁ fm₂ : ℕ → ℕ} {fx₁ fy₁ : ℕ → X}
    (hM₁_le_M₂ : (fm₁ : StarNat) ≤ (fm₂ : StarNat))
    (hM₂_lt_N : (fm₂ : StarNat) < (fn : StarNat))
    (hm₁_gt : (c : ℝ*) < starDist (starZPow f (StarNat.toStarInt (fm₁ : StarNat))
      (fx₁ : StarSpace X)) (starZPow f (StarNat.toStarInt (fm₁ : StarNat)) (fy₁ : StarSpace X)))
    (hm₂_gt : (c : ℝ*) < starDist (starZPow f (StarNat.toStarInt (fm₂ : StarNat))
      (fx₁ : StarSpace X)) (starZPow f (StarNat.toStarInt (fm₂ : StarNat)) (fy₁ : StarSpace X)))
    (hdist0 : starDist (fx₁ : StarSpace X) (fy₁ : StarSpace X) ≤
      ofSeq (fun i ↦ C / lam ^ ((fn i : ℝ) / 2)))
    (hdistN : starDist (starZPow f (StarNat.toStarInt (fn : StarNat)) (fx₁ : StarSpace X))
      (starZPow f (StarNat.toStarInt (fn : StarNat)) (fy₁ : StarSpace X)) ≤
        ofSeq (fun i ↦ C / lam ^ ((fn i : ℝ) / 2)))
    (hCc_lt : ofSeq (fun i ↦ C / lam ^ ((fn i : ℝ) / 2)) < (c : ℝ*))
    (hm₁_min : ∀ᶠ i in hyperfilter ℕ, ∀ k : ℕ, 0 < k → k < fm₁ i →
      dist ((f ^ (k : ℤ)) (fx₁ i)) ((f ^ (k : ℤ)) (fy₁ i)) ≤ c)
    (hm₂_max : ∀ᶠ i in hyperfilter ℕ, ∀ t : ℕ, fm₂ i < t → t < fn i →
      dist ((f ^ (t : ℤ)) (fx₁ i)) ((f ^ (t : ℤ)) (fy₁ i)) ≤ c) :
    ∃ h : ℕ, StarNat.toStarInt (fm₂ : StarNat) =
      StarNat.toStarInt (fm₁ : StarNat) + (h : StarInt) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hdist0_ev : ∀ᶠ i in hyperfilter ℕ, dist (fx₁ i) (fy₁ i) ≤ C / lam ^ ((fn i : ℝ) / 2) := by
    rw [starDist_coe] at hdist0
    exact ofSeq_le_ofSeq.mp hdist0
  have hdistN_ev : ∀ᶠ i in hyperfilter ℕ,
      dist ((f ^ (fn i : ℤ)) (fx₁ i)) ((f ^ (fn i : ℤ)) (fy₁ i)) ≤
        C / lam ^ ((fn i : ℝ) / 2) := by
    rw [StarNat.toStarInt_coe, starZPow_coe, starZPow_coe, starDist_coe] at hdistN
    exact ofSeq_le_ofSeq.mp hdistN
  have hCc_ev : ∀ᶠ i in hyperfilter ℕ, C / lam ^ ((fn i : ℝ) / 2) < c :=
    ofSeq_lt_ofSeq.mp hCc_lt
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (C / c) hlam
  have hdiff_lt : StarNat.toStarInt (fm₂ : StarNat) - StarNat.toStarInt (fm₁ : StarNat) <
      ((2 * K : ℕ) : StarInt) := by
    have hK2 : (C / c) ^ 2 < lam ^ (2 * K) := by
      have hCc_pos : 0 < C / c := div_pos hC hc0
      calc (C / c) ^ 2 = (C / c) * (C / c) := sq (C / c)
        _ < lam ^ K * lam ^ K := mul_lt_mul hK hK.le hCc_pos (pow_pos hlam0 K).le
        _ = lam ^ (2 * K) := by rw [← pow_add, two_mul]
    have hle_ev : ∀ᶠ i in hyperfilter ℕ, fm₁ i ≤ fm₂ i := Germ.coe_le.mp hM₁_le_M₂
    have hltN_ev : ∀ᶠ i in hyperfilter ℕ, fm₂ i < fn i := Germ.coe_lt.mp hM₂_lt_N
    have hm₁_ev : ∀ᶠ i in hyperfilter ℕ, c < dist ((f ^ (fm₁ i : ℤ)) (fx₁ i))
        ((f ^ (fm₁ i : ℤ)) (fy₁ i)) := by
      rw [StarNat.toStarInt_coe, starZPow_coe, starZPow_coe, starDist_coe] at hm₁_gt
      exact ofSeq_lt_ofSeq.mp hm₁_gt
    have hm₂_ev : ∀ᶠ i in hyperfilter ℕ, c < dist ((f ^ (fm₂ i : ℤ)) (fx₁ i))
        ((f ^ (fm₂ i : ℤ)) (fy₁ i)) := by
      rw [StarNat.toStarInt_coe, starZPow_coe, starZPow_coe, starDist_coe] at hm₂_gt
      exact ofSeq_lt_ofSeq.mp hm₂_gt
    have hev : ∀ᶠ i in hyperfilter ℕ, (fm₂ i : ℤ) - (fm₁ i : ℤ) < ((2 * K : ℕ) : ℤ) := by
      refine (hle_ev.and (hltN_ev.and (hm₁_ev.and (hm₂_ev.and
        (hdist0_ev.and (hdistN_ev.and (hCc_ev.and (hm₁_min.and hm₂_max)))))))).mono
          fun i ⟨hm12, hm2n, hc1, hc2, hd0, hdN, hCc, hmin1, hmax2⟩ ↦ ?_
      have hb1 : c < lam ^ (fm₁ i) * (C / lam ^ ((fn i : ℝ) / 2)) := by
        have hbl1 := local_lipschitz_dist_zpow_le_forward hlam0.le hloc (fm₁ i) fun k hk ↦ by
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · simpa only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply] using hd0.trans hCc.le
          · exact hmin1 k hk_pos hk
        exact hc1.trans_le (hbl1.trans (mul_le_mul_of_nonneg_left hd0 (pow_nonneg hlam0.le _)))
      have hb2 : c < lam ^ (fn i - fm₂ i) * (C / lam ^ ((fn i : ℝ) / 2)) := by
        have hbl2 := local_lipschitz_dist_zpow_le_sub hlam0.le hloc (fn i) (fn i - fm₂ i)
          (Nat.sub_le _ _) fun j hj ↦ by
            rcases Nat.eq_zero_or_pos j with rfl | hj_pos
            · simpa only [Nat.sub_zero] using hdN.trans hCc.le
            · exact hmax2 (fn i - j) (by omega) (by omega)
        rw [Nat.sub_sub_self hm2n.le] at hbl2
        exact hc2.trans_le (hbl2.trans (mul_le_mul_of_nonneg_left hdN (pow_nonneg hlam0.le _)))
      have hpow_diff : lam ^ (fm₂ i - fm₁ i) < lam ^ (2 * K) :=
        (real_pow_sub_lt_of_endpoint_bounds hc0 hC hlam hm12 hm2n.le hb1 hb2).trans hK2
      have hnat_lt : fm₂ i - fm₁ i < 2 * K := (pow_lt_pow_iff_right₀ hlam).mp hpow_diff
      omega
    rw [StarNat.toStarInt_coe, StarNat.toStarInt_coe]
    exact Germ.coe_lt.mpr hev
  have hm₁_le_m₂ : StarNat.toStarInt (fm₁ : StarNat) ≤ StarNat.toStarInt (fm₂ : StarNat) :=
    StarNat.toStarInt_le_iff.mpr hM₁_le_M₂
  have hnot_inf : ¬ IsInfiniteInt (StarNat.toStarInt (fm₂ : StarNat) -
      StarNat.toStarInt (fm₁ : StarNat)) := fun hinf ↦ by
    have hlt := hinf (2 * K)
    rw [abs_of_nonneg (sub_nonneg.mpr hm₁_le_m₂)] at hlt
    exact (hlt.trans hdiff_lt).false
  obtain ⟨h, hh⟩ := exists_nat_of_nonneg_of_not_isInfiniteInt (sub_nonneg.mpr hm₁_le_m₂) hnot_inf
  exact ⟨h, by linarith⟩

/-- **Local-Lipschitz converse decay implication**: on a nontrivial compact metric space, if `f`
is two-sided expansive with constant `c`, satisfies
`max (dist (f u) (f v)) (dist (f.symm u) (f.symm v)) ≤ lam * dist u v` whenever `dist u v ≤ c`,
with `1 < lam`, and satisfies
`starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)` for some
standard `C > 0` and infinite `N : StarNat`, then `f` admits doubly asymptotic points. -/
theorem hasDoublyAsymptoticPts_of_local_lipschitz_of_starExpansivitySup_lt
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X] {c lam C : ℝ} {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansiveWith c f)
    (hloc : ∀ u v : X, dist u v ≤ c →
      max (dist (f u) (f v)) (dist (f.symm u) (f.symm v)) ≤ lam * dist u v)
    (hlam : 1 < lam) (hC : 0 < C) {N : StarNat} (hN : IsInfiniteNat N)
    (hgamma : starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)) :
    HasDoublyAsymptoticPts f := by
  classical
  have hc0 : 0 < c := (isTwoSidedExpansiveWith_iff.mp hf).1
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  let eps : ℝ* := (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)
  have heps_inf : Infinitesimal eps := infinitesimal_div_starRpow_half_of_isInfiniteNat hlam hN
  have heps_lt_c : eps < (c : ℝ*) := heps_inf.lt_of_pos hc0
  obtain ⟨x, y, hne, hNk⟩ := exists_forall_starDist_le_of_starExpansivitySup_lt hgamma
  obtain ⟨m₀, hm₀, -⟩ := exists_min_abs_starDist_gt hf hne
  obtain ⟨x₁, y₁, r₀, hr₀_pos, hr₀_lt, hr₀_gt, hNk₁⟩ :=
    shift_separation_into_unit_interval hN.pos heps_lt_c hNk hm₀
  induction N using Germ.inductionOn with | h fn =>
  induction x₁ using Germ.inductionOn with | h fx₁ =>
  induction y₁ using Germ.inductionOn with | h fy₁ =>
  induction r₀ using Germ.inductionOn with | h fr₀ =>
  let S : ℕ → Finset ℕ := fun i ↦ (Finset.range (fn i)).filter fun r : ℕ ↦
    c < dist ((f ^ (r : ℤ)) (fx₁ i)) ((f ^ (r : ℤ)) (fy₁ i))
  have hS_ne : ∀ᶠ i in hyperfilter ℕ, (S i).Nonempty := by
    have h1 : ∀ᶠ i in hyperfilter ℕ, 0 < fr₀ i := Germ.coe_lt.mp hr₀_pos
    have h2 : ∀ᶠ i in hyperfilter ℕ, fr₀ i < (fn i : ℤ) := by
      simpa only [StarNat.toStarInt_coe, Germ.coe_lt] using hr₀_lt
    have h3 : ∀ᶠ i in hyperfilter ℕ, c < dist ((f ^ fr₀ i) (fx₁ i)) ((f ^ fr₀ i) (fy₁ i)) := by
      rw [starZPow_coe, starZPow_coe, starDist_coe] at hr₀_gt
      exact ofSeq_lt_ofSeq.mp hr₀_gt
    refine (h1.and (h2.and h3)).mono fun i ⟨hi1, hi2, hi3⟩ ↦ ⟨(fr₀ i).toNat, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show ((fr₀ i).toNat : ℤ) = fr₀ i by omega]
  let fm₁ : ℕ → ℕ := fun i ↦ if h : (S i).Nonempty then (S i).min' h else 0
  let fm₂ : ℕ → ℕ := fun i ↦ if h : (S i).Nonempty then (S i).max' h else 0
  let M₁ : StarNat := (fm₁ : StarNat)
  let M₂ : StarNat := (fm₂ : StarNat)
  let m₁ : StarInt := M₁.toStarInt
  let m₂ : StarInt := M₂.toStarInt
  have hM₁_le_M₂ : M₁ ≤ M₂ := Germ.coe_le.mpr (hS_ne.mono fun i hi ↦ by
    dsimp only [fm₁, fm₂]
    rw [dite_eq_left hi, dite_eq_left hi]
    exact Finset.min'_le (S i) ((S i).max' hi) (Finset.max'_mem (S i) hi))
  have hM₂_lt_N : M₂ < (fn : StarNat) := Germ.coe_lt.mpr (hS_ne.mono fun i hi ↦ by
    dsimp only [fm₂]
    rw [dite_eq_left hi]
    exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem (S i) hi)).1)
  have hm₂_lt_N : m₂ < StarNat.toStarInt (fn : StarNat) := StarNat.toStarInt_lt_iff.mpr hM₂_lt_N
  have hm₁_gt : (c : ℝ*) < starDist (starZPow f m₁ (fx₁ : StarSpace X))
      (starZPow f m₁ (fy₁ : StarSpace X)) := by
    rw [show m₁ = StarNat.toStarInt (fm₁ : StarNat) from rfl,
      StarNat.toStarInt_coe, starZPow_coe, starZPow_coe, starDist_coe]
    refine ofSeq_lt_ofSeq.mpr (hS_ne.mono fun i hi ↦ ?_)
    dsimp only [fm₁]
    rw [dite_eq_left hi]
    exact (Finset.mem_filter.mp (Finset.min'_mem (S i) hi)).2
  have hm₂_gt : (c : ℝ*) < starDist (starZPow f m₂ (fx₁ : StarSpace X))
      (starZPow f m₂ (fy₁ : StarSpace X)) := by
    rw [show m₂ = StarNat.toStarInt (fm₂ : StarNat) from rfl,
      StarNat.toStarInt_coe, starZPow_coe, starZPow_coe, starDist_coe]
    refine ofSeq_lt_ofSeq.mpr (hS_ne.mono fun i hi ↦ ?_)
    dsimp only [fm₂]
    rw [dite_eq_left hi]
    exact (Finset.mem_filter.mp (Finset.max'_mem (S i) hi)).2
  have hdist0 : starDist (fx₁ : StarSpace X) (fy₁ : StarSpace X) ≤ eps := by
    simpa only [mul_zero, starZPow_zero] using hNk₁ 0
  have hdistN : starDist (starZPow f (StarNat.toStarInt (fn : StarNat)) (fx₁ : StarSpace X))
      (starZPow f (StarNat.toStarInt (fn : StarNat)) (fy₁ : StarSpace X)) ≤ eps := by
    simpa only [mul_one] using hNk₁ 1
  have hclose0 : starInfClose (fx₁ : StarSpace X) (fy₁ : StarSpace X) :=
    Infinitesimal.of_abs_le (by
      rw [abs_of_nonneg (starDist_nonneg _ _), abs_of_nonneg (div_starRpow_half_pos hC hlam0 _).le]
      exact hdist0) heps_inf
  have hcloseN : starInfClose (starZPow f (StarNat.toStarInt (fn : StarNat)) (fx₁ : StarSpace X))
      (starZPow f (StarNat.toStarInt (fn : StarNat)) (fy₁ : StarSpace X)) :=
    Infinitesimal.of_abs_le (by
      rw [abs_of_nonneg (starDist_nonneg _ _), abs_of_nonneg (div_starRpow_half_pos hC hlam0 _).le]
      exact hdistN) heps_inf
  have hm₁_inf : IsInfinitePosInt m₁ := isInfinitePosInt_of_starInfClose_base hc0 hclose0 hm₁_gt
  have hNm₂_inf : IsInfinitePosInt (StarNat.toStarInt (fn : StarNat) - m₂) :=
    isInfinitePosInt_sub_of_starInfClose_end hc0 hm₂_lt_N.le hcloseN hm₂_gt
  have hltN_ev : ∀ᶠ i in hyperfilter ℕ, fm₂ i < fn i := Germ.coe_lt.mp hM₂_lt_N
  have hle12_ev : ∀ᶠ i in hyperfilter ℕ, fm₁ i ≤ fm₂ i := Germ.coe_le.mp hM₁_le_M₂
  have hm₁_min : ∀ᶠ i in hyperfilter ℕ, ∀ k : ℕ, 0 < k → k < fm₁ i →
      dist ((f ^ (k : ℤ)) (fx₁ i)) ((f ^ (k : ℤ)) (fy₁ i)) ≤ c := by
    refine (hS_ne.and (hle12_ev.and hltN_ev)).mono fun i ⟨hi_ne, h12, h2n⟩ k _ hk ↦ ?_
    have hfm₁_eq : fm₁ i = (S i).min' hi_ne := dite_eq_left hi_ne
    have hnot_mem : k ∉ S i := fun hmem ↦ by
      have hmin : (S i).min' hi_ne ≤ k := Finset.min'_le (S i) k hmem
      omega
    rw [Finset.mem_filter, Finset.mem_range] at hnot_mem
    push Not at hnot_mem
    exact hnot_mem (by omega)
  have hm₂_max : ∀ᶠ i in hyperfilter ℕ, ∀ t : ℕ, fm₂ i < t → t < fn i →
      dist ((f ^ (t : ℤ)) (fx₁ i)) ((f ^ (t : ℤ)) (fy₁ i)) ≤ c := by
    refine hS_ne.mono fun i hi_ne t ht_gt ht_lt ↦ ?_
    have hfm₂_eq : fm₂ i = (S i).max' hi_ne := dite_eq_left hi_ne
    have hnot_mem : t ∉ S i := fun hmem ↦ by
      have hmax : t ≤ (S i).max' hi_ne := Finset.le_max' (S i) t hmem
      omega
    rw [Finset.mem_filter, Finset.mem_range] at hnot_mem
    push Not at hnot_mem
    exact hnot_mem ht_lt
  obtain ⟨h, hm_eq⟩ := exists_nat_diff_of_endpoint_bounds_of_local_lipschitz hloc hlam hC hc0
    hM₁_le_M₂ hM₂_lt_N hm₁_gt hm₂_gt hdist0 hdistN heps_lt_c hm₁_min hm₂_max
  have hback : ∀ n : ℕ, 1 ≤ n →
      starDist (starZPow f (m₁ - (n : StarInt)) (fx₁ : StarSpace X))
        (starZPow f (m₁ - (n : StarInt)) (fy₁ : StarSpace X)) ≤ (c : ℝ*) := fun n hn ↦ by
    have hn_lt : (n : StarNat) < M₁ := StarNat.toStarInt_lt_iff.mp (by
      rw [StarNat.toStarInt_const, ← Int.cast_natCast]
      exact isInfinitePosInt_iff.mp hm₁_inf (n : ℤ))
    have hn_ev : ∀ᶠ i in hyperfilter ℕ, n ≤ fm₁ i :=
      (Germ.coe_lt.mp hn_lt).mono fun _ hi ↦ hi.le
    have hsub_ev : ∀ᶠ i in hyperfilter ℕ,
        dist ((f ^ ((fm₁ i : ℤ) - (n : ℤ))) (fx₁ i))
          ((f ^ ((fm₁ i : ℤ) - (n : ℤ))) (fy₁ i)) ≤ c := by
      refine (hS_ne.and hn_ev).mono fun i ⟨hi_ne, hi_le⟩ ↦ ?_
      have hfm₁_eq : fm₁ i = (S i).min' hi_ne := dite_eq_left hi_ne
      have hfm₁_lt : fm₁ i < fn i := by
        rw [hfm₁_eq]
        exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem (S i) hi_ne)).1
      have hnot_mem : fm₁ i - n ∉ S i := fun hmem ↦ by
        have hmin : (S i).min' hi_ne ≤ fm₁ i - n := Finset.min'_le (S i) (fm₁ i - n) hmem
        omega
      rw [Finset.mem_filter, Finset.mem_range] at hnot_mem
      push Not at hnot_mem
      rw [show (fm₁ i : ℤ) - (n : ℤ) = ((fm₁ i - n : ℕ) : ℤ) by omega]
      exact hnot_mem (by omega)
    rw [show m₁ - (n : StarInt) = ((fun i ↦ (fm₁ i : ℤ) - (n : ℤ)) : StarInt) from rfl,
      starZPow_coe, starZPow_coe, starDist_coe]
    exact ofSeq_le_ofSeq.mpr hsub_ev
  have hfor : ∀ n : ℕ, 1 ≤ n →
      starDist (starZPow f (m₂ + (n : StarInt)) (fx₁ : StarSpace X))
        (starZPow f (m₂ + (n : StarInt)) (fy₁ : StarSpace X)) ≤ (c : ℝ*) := fun n hn ↦ by
    have hn_lt : ((fun _ : ℕ ↦ (n : ℤ)) : StarInt) <
        ((fun i ↦ (fn i : ℤ) - (fm₂ i : ℤ)) : StarInt) := by
      have h1 := isInfinitePosInt_iff.mp hNm₂_inf (n : ℤ)
      change ((fun _ : ℕ ↦ (n : ℤ)) : StarInt) <
        StarNat.toStarInt (fn : StarNat) - StarNat.toStarInt (fm₂ : StarNat) at h1
      rwa [StarNat.toStarInt_coe, StarNat.toStarInt_coe] at h1
    have hn_ev : ∀ᶠ i in hyperfilter ℕ, fm₂ i + n < fn i :=
      (Germ.coe_lt.mp hn_lt).mono fun i hi ↦ by omega
    have hadd_ev : ∀ᶠ i in hyperfilter ℕ,
        dist ((f ^ ((fm₂ i : ℤ) + (n : ℤ))) (fx₁ i))
          ((f ^ ((fm₂ i : ℤ) + (n : ℤ))) (fy₁ i)) ≤ c := by
      refine (hS_ne.and hn_ev).mono fun i ⟨hi_ne, hi_lt⟩ ↦ ?_
      have hfm₂_eq : fm₂ i = (S i).max' hi_ne := dite_eq_left hi_ne
      have hnot_mem : fm₂ i + n ∉ S i := fun hmem ↦ by
        have hmax : fm₂ i + n ≤ (S i).max' hi_ne := Finset.le_max' (S i) (fm₂ i + n) hmem
        omega
      rw [Finset.mem_filter, Finset.mem_range] at hnot_mem
      push Not at hnot_mem
      rw [show (fm₂ i : ℤ) + (n : ℤ) = ((fm₂ i + n : ℕ) : ℤ) by omega]
      exact hnot_mem hi_lt
    rw [show m₂ + (n : StarInt) = ((fun i ↦ (fm₂ i : ℤ) + (n : ℤ)) : StarInt) from rfl,
      starZPow_coe, starZPow_coe, starDist_coe]
    exact ofSeq_le_ofSeq.mpr hadd_ev
  obtain ⟨x', y', hne', hs', hu'⟩ :=
    mem_stableSet_and_unstableSet_of_window hf hm_eq hm₁_gt hback hfor
  exact hasDoublyAsymptoticPts_iff.mpr ⟨x', y', hne', hs', hu'⟩

/-- **Converse exponential decay implication (`Theorem \ref{Reciproco}`)**: on a nontrivial
compact metric space, if `f` is two-sided expansive, bi-Lipschitz with constant `lam > 1`, and
satisfies `starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)` for
some standard `C > 0` and infinite `N : StarNat`, then `f` admits doubly asymptotic points. -/
theorem hasDoublyAsymptoticPts_of_isBiLipschitzMetric_of_starExpansivitySup_lt
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X] {lam C : ℝ} {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansive f) (hbl : IsBiLipschitzMetric lam f) (hlam : 1 < lam) (hC : 0 < C)
    {N : StarNat} (hN : IsInfiniteNat N)
    (hgamma : starExpansivitySup f N < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)) :
    HasDoublyAsymptoticPts f := by
  obtain ⟨c, hc_exp⟩ := isTwoSidedExpansive_iff.mp hf
  exact hasDoublyAsymptoticPts_of_local_lipschitz_of_starExpansivitySup_lt hc_exp
    (fun u v _ ↦ hbl u v) hlam hC hN hgamma

/-- **Sharpness of `1 < lam` in the converse theorem**: there exist a nontrivial compact metric
space `(X, m)`, a homeomorphism `f : X ≃ₜ X`, a standard `C > 0`, and an infinite `N : StarNat`
(realized on `Fin 2` with the discrete metric and `Homeomorph.refl`) such that `f` is two-sided
expansive and bi-Lipschitz with constant `lam = 1`, satisfies
`starExpansivitySup f N < (C : ℝ*) / starRpow 1 (starNatToReal N / 2)`, yet admits no doubly
asymptotic points. -/
theorem exists_counterexample_reciproco_biLipschitz_one :
    ∃ (X : Type) (m : MetricSpace X), CompactSpace X ∧ Nontrivial X ∧
      ∃ (f : X ≃ₜ X) (C : ℝ) (N : StarNat),
        @IsTwoSidedExpansive X m.toPseudoMetricSpace f ∧
        @IsBiLipschitzMetric X m.toPseudoMetricSpace 1 f ∧
        0 < C ∧ IsInfiniteNat N ∧
        @starExpansivitySup X m.toPseudoMetricSpace f N <
          (C : ℝ*) / starRpow (1 : ℝ*) (starNatToReal N / 2) ∧
        ¬ @HasDoublyAsymptoticPts X m.toPseudoMetricSpace f := by
  let m : MetricSpace (Fin 2) :=
    MetricSpace.ofDistTopology (fun x y ↦ if x = y then 0 else 1)
      (fun x ↦ ite_eq_left rfl)
      (fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm])
      (fun x y z ↦ by
        by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all)
      (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
        by_cases hxy : x = y
        · rwa [← hxy]
        · rw [ite_eq_right hxy] at hy; linarith⟩,
        fun _ ↦ isOpen_discrete s⟩)
      (fun x y h ↦ by by_contra hne; rw [ite_eq_right hne] at h; norm_num at h)
  let f : Fin 2 ≃ₜ Fin 2 := Homeomorph.refl (Fin 2)
  have hexp : @IsTwoSidedExpansive (Fin 2) m.toPseudoMetricSpace f := by
    refine ⟨1 / 2, ?_⟩
    rw [@isTwoSidedExpansiveWith_iff (Fin 2) m.toPseudoMetricSpace]
    refine ⟨by norm_num, fun x y hxy ↦ ?_⟩
    have h0 := hxy 0
    change (if x = y then (0 : ℝ) else 1) ≤ 1 / 2 at h0
    by_contra hne
    rw [ite_eq_right hne] at h0
    linarith
  have hbl : @IsBiLipschitzMetric (Fin 2) m.toPseudoMetricSpace 1 f := fun x y ↦ by
    change max (@dist (Fin 2) m.toDist (f x) (f y)) (@dist (Fin 2) m.toDist (f.symm x) (f.symm y)) ≤
      1 * @dist (Fin 2) m.toDist x y
    simp [f, one_mul]
  have hle1 : ∀ n : ℕ, @expansivitySup (Fin 2) m.toPseudoMetricSpace (f ^ n) ≤ 1 := fun n ↦ by
    refine @expansivitySup_le_of_exists_forall_dist_le (Fin 2) m.toPseudoMetricSpace (f ^ n) 1
      one_pos ⟨0, 1, by decide, fun k ↦ ?_⟩
    change @dist (Fin 2) m.toDist (((f ^ n) ^ k) 0) (((f ^ n) ^ k) 1) ≤ 1
    have hpow : ∀ z : Fin 2, ((f ^ n) ^ k) z = z := fun z ↦ by
      have hrefl : f = (1 : Fin 2 ≃ₜ Fin 2) := rfl
      rw [hrefl, one_pow, one_zpow]; rfl
    rw [hpow 0, hpow 1]
    change (if (0 : Fin 2) = 1 then (0 : ℝ) else 1) ≤ 1
    rw [ite_eq_right (by decide)]
  have hgamma : @starExpansivitySup (Fin 2) m.toPseudoMetricSpace f StarNat.omega <
      (2 : ℝ*) / starRpow (1 : ℝ*) (starNatToReal StarNat.omega / 2) := by
    rw [starRpow_one_left, div_one]
    have hle_star :
        @starExpansivitySup (Fin 2) m.toPseudoMetricSpace f StarNat.omega ≤ (1 : ℝ*) := by
      rw [StarNat.omega_def, starExpansivitySup_coe]
      exact ofSeq_le_ofSeq.mpr (Eventually.of_forall fun n ↦ hle1 n)
    exact hle_star.trans_lt (by norm_num : (1 : ℝ*) < 2)
  exact ⟨Fin 2, m, inferInstance, inferInstance, f, 2, StarNat.omega, hexp, hbl, by norm_num,
    isInfiniteNat_omega, hgamma, @not_hasDoublyAsymptoticPts_refl (Fin 2) m⟩

end ConverseDecay

end Papers.arxiv_2412_10201
