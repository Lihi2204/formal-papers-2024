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

public import PaperLib.Dynamics.Topological.Expansivity

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bi-Lipschitz, Hyperbolic, and Self-Similar Metrics for Expansive Homeomorphisms

This module formalizes the bi-Lipschitz, expansive hyperbolic, and self-similar metric predicates
from Artigue, Ferrari, and Groisman (*Nonstandard analysis of asymptotic points of expansive
systems*, `arXiv:2412.10201`), together with Lemma `\ref{lemahiper}` on exponential contraction
along bounded semi-orbits.

## Main declarations

- `Papers.«arxiv-2412.10201».IsBiLipschitzMetric`, `isBiLipschitzMetric_def`,
  `isBiLipschitzMetric_iff`, `IsBiLipschitzMetric.symm`, `isBiLipschitzMetric_symm_iff`,
  `IsBiLipschitzMetric.zpow_dist_le`:
  bi-Lipschitz metrics for homeomorphisms and integer-iterate distortion bounds.
- `Papers.«arxiv-2412.10201».IsExpansiveHyperbolicMetric`, `isExpansiveHyperbolicMetric_def`,
  `isExpansiveHyperbolicMetric_iff`, `IsExpansiveHyperbolicMetric.symm`,
  `isExpansiveHyperbolicMetric_symm_iff`:
  expansive hyperbolic metrics and inversion symmetry.
- `Papers.«arxiv-2412.10201».IsSelfSimilarMetric`, `isSelfSimilarMetric_def`,
  `isSelfSimilarMetric_iff`, `IsSelfSimilarMetric.isExpansiveHyperbolicMetric`,
  `IsSelfSimilarMetric.symm`, `isSelfSimilarMetric_symm_iff`,
  `isSelfSimilarMetric_of_forall_dist_le_eq`:
  self-similar metrics, upgrade to expansive hyperbolic metrics, and sufficiency from local
  maximum-distance equality.
- `Papers.«arxiv-2412.10201».IsExpansiveHyperbolicMetric.dist_zpow_le_div_nat`,
  `Papers.«arxiv-2412.10201».IsExpansiveHyperbolicMetric.dist_neg_zpow_le_div_nat`:
  exponential contraction along forward and backward bounded semi-orbits (`\ref{lemahiper}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10201v1`):
- §1 (line 175) and §2 (lines 335–353): `IsBiLipschitzMetric`, `IsExpansiveHyperbolicMetric`,
  `IsSelfSimilarMetric`.
- §6, `\label{lemahiper}` (lines 805–819): `IsExpansiveHyperbolicMetric.dist_zpow_le_div_nat`,
  `IsExpansiveHyperbolicMetric.dist_neg_zpow_le_div_nat`.
-/

@[expose] public section

namespace Papers.arxiv_2412_10201

open Dynamics

/-! ### Bi-Lipschitz, expansive hyperbolic, and self-similar metrics -/

section MetricDefs

/-- A pseudometric is bi-Lipschitz for a homeomorphism `f : X ≃ₜ X` with Lipschitz constant `lam`
if `max (dist (f x) (f y)) (dist (f.symm x) (f.symm y)) ≤ lam * dist x y` for all `x, y : X`. -/
def IsBiLipschitzMetric {X : Type*} [PseudoMetricSpace X] (lam : ℝ) (f : X ≃ₜ X) : Prop :=
  ∀ x y : X, max (dist (f x) (f y)) (dist (f.symm x) (f.symm y)) ≤ lam * dist x y

/-- Definitional unfolding of `IsBiLipschitzMetric`. -/
lemma isBiLipschitzMetric_def {X : Type*} [PseudoMetricSpace X] (lam : ℝ) (f : X ≃ₜ X) :
    IsBiLipschitzMetric lam f =
      (∀ x y : X, max (dist (f x) (f y)) (dist (f.symm x) (f.symm y)) ≤ lam * dist x y) := rfl

/-- Characterization of `IsBiLipschitzMetric`. -/
@[simp, grind =]
lemma isBiLipschitzMetric_iff {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {f : X ≃ₜ X} :
    IsBiLipschitzMetric lam f ↔
      ∀ x y : X, max (dist (f x) (f y)) (dist (f.symm x) (f.symm y)) ≤ lam * dist x y := Iff.rfl

/-- Inversion symmetry of `IsBiLipschitzMetric`. -/
theorem IsBiLipschitzMetric.symm {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {f : X ≃ₜ X}
    (h : IsBiLipschitzMetric lam f) : IsBiLipschitzMetric lam f.symm := fun x y ↦ by
  simpa only [Homeomorph.symm_symm, max_comm] using h x y

/-- A homeomorphism is bi-Lipschitz with constant `lam` iff its inverse is. -/
theorem isBiLipschitzMetric_symm_iff {X : Type*} [PseudoMetricSpace X] {lam : ℝ}
    {f : X ≃ₜ X} :
    IsBiLipschitzMetric lam f.symm ↔ IsBiLipschitzMetric lam f :=
  ⟨fun h ↦ h.symm, IsBiLipschitzMetric.symm⟩

private lemma isBiLipschitzMetric_natCast_dist_le {X : Type*} [PseudoMetricSpace X]
    {lam : ℝ} {f : X ≃ₜ X} (h : IsBiLipschitzMetric lam f) (hlam : 0 ≤ lam)
    (k : ℕ) (x y : X) :
    dist ((f ^ (k : ℤ)) x) ((f ^ (k : ℤ)) y) ≤ lam ^ k * dist x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ∀ z : X, (f ^ ((k + 1 : ℕ) : ℤ)) z = f ((f ^ (k : ℤ)) z) := fun z ↦ by
      rw [Nat.cast_add, Nat.cast_one, add_comm, homeomorph_zpow_add_apply, zpow_one]
    rw [hstep x, hstep y, pow_succ', mul_assoc]
    exact ((le_max_left _ _).trans (h ((f ^ (k : ℤ)) x) ((f ^ (k : ℤ)) y))).trans
      (mul_le_mul_of_nonneg_left ih hlam)

/-- Integer-iterate distance bound for a bi-Lipschitz metric with nonnegative constant `lam`. -/
theorem IsBiLipschitzMetric.zpow_dist_le {X : Type*} [PseudoMetricSpace X]
    {lam : ℝ} {f : X ≃ₜ X} (h : IsBiLipschitzMetric lam f) (hlam : 0 ≤ lam)
    (n : ℤ) (x y : X) :
    dist ((f ^ n) x) ((f ^ n) y) ≤ lam ^ n.natAbs * dist x y := by
  cases n with
  | ofNat k => exact isBiLipschitzMetric_natCast_dist_le h hlam k x y
  | negSucc k =>
    have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
    rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]
    simpa only [homeomorph_symm_zpow_apply] using
      isBiLipschitzMetric_natCast_dist_le h.symm hlam (k + 1) x y

/-- A metric on `X` is an expansive hyperbolic metric for `f : X ≃ₜ X` with expansivity constant
`c` and expanding factor `lam` if `1 < lam`, `IsTwoSidedExpansiveWith c f`, and every pair at
distance `≤ c` satisfies `lam * dist x y ≤ max (dist (f x) (f y)) (dist (f.symm x) (f.symm y))`.
-/
def IsExpansiveHyperbolicMetric {X : Type*} [MetricSpace X] (c lam : ℝ) (f : X ≃ₜ X) : Prop :=
  1 < lam ∧ IsTwoSidedExpansiveWith c f ∧
    ∀ x y : X, dist x y ≤ c → lam * dist x y ≤ max (dist (f x) (f y)) (dist (f.symm x) (f.symm y))

/-- Definitional unfolding of `IsExpansiveHyperbolicMetric`. -/
lemma isExpansiveHyperbolicMetric_def {X : Type*} [MetricSpace X] (c lam : ℝ) (f : X ≃ₜ X) :
    IsExpansiveHyperbolicMetric c lam f =
      (1 < lam ∧ IsTwoSidedExpansiveWith c f ∧
        ∀ x y : X, dist x y ≤ c →
          lam * dist x y ≤ max (dist (f x) (f y)) (dist (f.symm x) (f.symm y))) := rfl

/-- Characterization of `IsExpansiveHyperbolicMetric`. -/
@[simp, grind =]
lemma isExpansiveHyperbolicMetric_iff {X : Type*} [MetricSpace X] {c lam : ℝ} {f : X ≃ₜ X} :
    IsExpansiveHyperbolicMetric c lam f ↔
      1 < lam ∧ IsTwoSidedExpansiveWith c f ∧
        ∀ x y : X, dist x y ≤ c →
          lam * dist x y ≤ max (dist (f x) (f y)) (dist (f.symm x) (f.symm y)) := Iff.rfl

/-- Inversion symmetry of `IsExpansiveHyperbolicMetric`. -/
theorem IsExpansiveHyperbolicMetric.symm {X : Type*} [MetricSpace X] {c lam : ℝ} {f : X ≃ₜ X}
    (h : IsExpansiveHyperbolicMetric c lam f) : IsExpansiveHyperbolicMetric c lam f.symm := by
  refine ⟨h.1, isTwoSidedExpansiveWith_symm_iff.mpr h.2.1, fun x y hxy ↦ ?_⟩
  simpa only [Homeomorph.symm_symm, max_comm] using h.2.2 x y hxy

/-- A metric is an expansive hyperbolic metric for `f.symm` iff it is for `f`. -/
theorem isExpansiveHyperbolicMetric_symm_iff {X : Type*} [MetricSpace X] {c lam : ℝ}
    {f : X ≃ₜ X} :
    IsExpansiveHyperbolicMetric c lam f.symm ↔ IsExpansiveHyperbolicMetric c lam f :=
  ⟨fun h ↦ h.symm, IsExpansiveHyperbolicMetric.symm⟩

/-- A metric on `X` is self-similar for `f : X ≃ₜ X` with expansivity constant `c` and expanding
factor `lam` if `1 < lam`, `IsTwoSidedExpansiveWith c f`, and every pair with `dist x y ≤ c`
satisfies `max (dist (f x) (f y)) (dist (f.symm x) (f.symm y)) = lam * dist x y`. -/
def IsSelfSimilarMetric {X : Type*} [MetricSpace X] (c lam : ℝ) (f : X ≃ₜ X) : Prop :=
  1 < lam ∧ IsTwoSidedExpansiveWith c f ∧
    ∀ x y : X, dist x y ≤ c → max (dist (f x) (f y)) (dist (f.symm x) (f.symm y)) = lam * dist x y

/-- Definitional unfolding of `IsSelfSimilarMetric`. -/
lemma isSelfSimilarMetric_def {X : Type*} [MetricSpace X] (c lam : ℝ) (f : X ≃ₜ X) :
    IsSelfSimilarMetric c lam f =
      (1 < lam ∧ IsTwoSidedExpansiveWith c f ∧
        ∀ x y : X, dist x y ≤ c →
          max (dist (f x) (f y)) (dist (f.symm x) (f.symm y)) = lam * dist x y) := rfl

/-- Characterization of `IsSelfSimilarMetric`. -/
@[simp, grind =]
lemma isSelfSimilarMetric_iff {X : Type*} [MetricSpace X] {c lam : ℝ} {f : X ≃ₜ X} :
    IsSelfSimilarMetric c lam f ↔
      1 < lam ∧ IsTwoSidedExpansiveWith c f ∧
        ∀ x y : X, dist x y ≤ c →
          max (dist (f x) (f y)) (dist (f.symm x) (f.symm y)) = lam * dist x y := Iff.rfl

/-- Every self-similar metric is an expansive hyperbolic metric with the same constants. -/
theorem IsSelfSimilarMetric.isExpansiveHyperbolicMetric {X : Type*} [MetricSpace X]
    {c lam : ℝ} {f : X ≃ₜ X} (h : IsSelfSimilarMetric c lam f) :
    IsExpansiveHyperbolicMetric c lam f :=
  ⟨h.1, h.2.1, fun x y hxy ↦ (h.2.2 x y hxy).ge⟩

/-- Inversion symmetry of `IsSelfSimilarMetric`. -/
theorem IsSelfSimilarMetric.symm {X : Type*} [MetricSpace X] {c lam : ℝ} {f : X ≃ₜ X}
    (h : IsSelfSimilarMetric c lam f) : IsSelfSimilarMetric c lam f.symm := by
  refine ⟨h.1, isTwoSidedExpansiveWith_symm_iff.mpr h.2.1, fun x y hxy ↦ ?_⟩
  simpa only [Homeomorph.symm_symm, max_comm] using h.2.2 x y hxy

/-- A metric is self-similar for `f.symm` iff it is for `f`. -/
theorem isSelfSimilarMetric_symm_iff {X : Type*} [MetricSpace X] {c lam : ℝ} {f : X ≃ₜ X} :
    IsSelfSimilarMetric c lam f.symm ↔ IsSelfSimilarMetric c lam f :=
  ⟨fun h ↦ h.symm, IsSelfSimilarMetric.symm⟩

end MetricDefs

/-! ### Forward and backward contraction on bounded semi-orbits -/

section SemiOrbitContraction

private lemma seq_mul_le_of_bounded_expansion {lam C : ℝ} (hlam : 1 < lam)
    {d : ℕ → ℝ} (hd_nn : ∀ n, 0 ≤ d n) (hd_le : ∀ n, d n ≤ C)
    (hexp : ∀ n : ℕ, 1 ≤ n → lam * d n ≤ max (d (n + 1)) (d (n - 1))) : lam * d 1 ≤ d 0 := by
  by_contra! hgt
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hd1_pos : 0 < d 1 := by
    by_contra! hle
    have h0 : lam * d 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam0.le hle
    linarith [hd_nn 0]
  have hstep : ∀ n : ℕ, d n < lam * d (n + 1) ∧ lam ^ n * d 1 ≤ d (n + 1) := fun n ↦ by
    induction n with
    | zero => exact ⟨hgt, by simp⟩
    | succ n ih =>
      have hd_pos : 0 < d (n + 1) :=
        lt_of_lt_of_le (mul_pos (pow_pos hlam0 n) hd1_pos) ih.2
      have hge : lam * d (n + 1) ≤ d (n + 2) :=
        (le_max_iff.mp (by simpa using hexp (n + 1) (Nat.succ_pos n))).elim id
          fun h ↦ by linarith [ih.1]
      exact ⟨lt_trans ((lt_mul_of_one_lt_left hd_pos hlam).trans_le hge)
        (lt_mul_of_one_lt_left (lt_of_lt_of_le (mul_pos hlam0 hd_pos) hge) hlam), by
          rw [pow_succ', mul_assoc]
          exact (mul_le_mul_of_nonneg_left ih.2 hlam0.le).trans hge⟩
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const hd1_pos).eventually
    (Filter.eventually_gt_atTop C) |>.exists
  linarith [(hstep n).2, hd_le (n + 1)]

private lemma isExpansiveHyperbolicMetric_of_forall_dist_le_mul_le {X : Type*} [MetricSpace X]
    {c lam : ℝ} {f : X ≃ₜ X} (hlam : 1 < lam) (hc : 0 < c)
    (hle : ∀ x y : X, dist x y ≤ c →
      lam * dist x y ≤ max (dist (f x) (f y)) (dist (f.symm x) (f.symm y))) :
    IsExpansiveHyperbolicMetric c lam f := by
  refine ⟨hlam, isTwoSidedExpansiveWith_iff.mpr ⟨hc, fun x y hall ↦ ?_⟩, hle⟩
  have hbound : ∀ (g : X ≃ₜ X),
      (∀ u v : X, dist u v ≤ c →
        lam * dist u v ≤ max (dist (g u) (g v)) (dist (g.symm u) (g.symm v))) →
      (∀ n : ℤ, dist ((g ^ n) x) ((g ^ n) y) ≤ c) →
      lam * dist (g x) (g y) ≤ dist x y := fun g hgle hgall ↦ by
    simpa only [Nat.cast_one, zpow_one, Nat.cast_zero, zpow_zero, Homeomorph.one_apply] using
      seq_mul_le_of_bounded_expansion hlam (C := c)
        (d := fun n : ℕ ↦ dist ((g ^ (n : ℤ)) x) ((g ^ (n : ℤ)) y))
        (fun _ ↦ dist_nonneg) (fun n ↦ hgall n) fun n hn ↦ by
          have h1 : ∀ z : X, g ((g ^ (n : ℤ)) z) = (g ^ ((n + 1 : ℕ) : ℤ)) z := fun z ↦ by
            rw [Nat.cast_add, Nat.cast_one, add_comm, homeomorph_zpow_add_apply, zpow_one]
          have h2 : ∀ z : X, g.symm ((g ^ (n : ℤ)) z) = (g ^ ((n - 1 : ℕ) : ℤ)) z := fun z ↦ by
            have hs : g.symm ((g ^ (n : ℤ)) z) = (g ^ (-1 : ℤ)) ((g ^ (n : ℤ)) z) := by
              rw [zpow_neg_one]; rfl
            rw [hs, ← homeomorph_zpow_add_apply]
            exact congrArg (fun q : ℤ ↦ (g ^ q) z) (by omega)
          simpa only [h1, h2] using hgle ((g ^ (n : ℤ)) x) ((g ^ (n : ℤ)) y) (hgall n)
  have hf1 : lam * dist (f x) (f y) ≤ dist x y := hbound f hle hall
  have hsym1 : lam * dist (f.symm x) (f.symm y) ≤ dist x y :=
    hbound f.symm (fun u v huv ↦ by simpa only [Homeomorph.symm_symm, max_comm] using hle u v huv)
      fun n ↦ by simpa only [homeomorph_symm_zpow_apply] using hall (-n)
  have hmax : lam * max (dist (f x) (f y)) (dist (f.symm x) (f.symm y)) ≤ dist x y := by
    rw [mul_max_of_nonneg _ _ (zero_lt_one.trans hlam).le]; exact max_le hf1 hsym1
  have h0 := hle x y (by simpa only [zpow_zero, Homeomorph.one_apply] using hall 0)
  have hlam2 : 1 < lam ^ 2 := one_lt_pow₀ hlam (by decide)
  have hmul : lam ^ 2 * dist x y ≤ dist x y := by
    calc lam ^ 2 * dist x y = lam * (lam * dist x y) := by ring
      _ ≤ lam * max (dist (f x) (f y)) (dist (f.symm x) (f.symm y)) :=
        mul_le_mul_of_nonneg_left h0 (zero_lt_one.trans hlam).le
      _ ≤ dist x y := hmax
  exact eq_of_dist_eq_zero (le_antisymm (by nlinarith [dist_nonneg (x := x) (y := y)]) dist_nonneg)

/-- Local maximum-distance equality with `1 < lam` and `0 < c` automatically forces two-sided
expansivity with constant `c`, and hence yields `IsSelfSimilarMetric`. -/
theorem isSelfSimilarMetric_of_forall_dist_le_eq {X : Type*} [MetricSpace X]
    {c lam : ℝ} {f : X ≃ₜ X} (hlam : 1 < lam) (hc : 0 < c)
    (heq : ∀ x y : X, dist x y ≤ c →
      max (dist (f x) (f y)) (dist (f.symm x) (f.symm y)) = lam * dist x y) :
    IsSelfSimilarMetric c lam f :=
  ⟨hlam, (isExpansiveHyperbolicMetric_of_forall_dist_le_mul_le hlam hc
    fun x y hxy ↦ (heq x y hxy).ge).2.1, heq⟩

/-- **Forward exponential decay on bounded semi-orbits**: if
`dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) ≤ c` for all `n : ℕ`, then
`dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) ≤ dist x y / lam ^ n`. -/
theorem IsExpansiveHyperbolicMetric.dist_zpow_le_div_nat {X : Type*} [MetricSpace X]
    {c lam : ℝ} {f : X ≃ₜ X} (h : IsExpansiveHyperbolicMetric c lam f) {x y : X}
    (hfor : ∀ n : ℕ, dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) ≤ c) (n : ℕ) :
    dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) ≤ dist x y / lam ^ n := by
  have hlam0 : 0 < lam := zero_lt_one.trans h.1
  have hstep : ∀ k : ℕ,
      dist ((f ^ ((k + 1 : ℕ) : ℤ)) x) ((f ^ ((k + 1 : ℕ) : ℤ)) y) ≤
        dist ((f ^ (k : ℤ)) x) ((f ^ (k : ℤ)) y) / lam := fun k ↦ by
    rw [le_div_iff₀ hlam0, mul_comm]
    have hmul : lam * dist (f ((f ^ (k : ℤ)) x)) (f ((f ^ (k : ℤ)) y)) ≤
        dist ((f ^ (k : ℤ)) x) ((f ^ (k : ℤ)) y) :=
      seq_mul_le_of_bounded_expansion h.1 (C := c)
        (d := fun m : ℕ ↦ dist ((f ^ (m : ℤ)) ((f ^ (k : ℤ)) x))
          ((f ^ (m : ℤ)) ((f ^ (k : ℤ)) y)))
        (fun _ ↦ dist_nonneg)
        (fun m ↦ by
          rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply, ← Nat.cast_add]
          exact hfor (m + k))
        fun m hm ↦ by
          have hp : ∀ z : X, f ((f ^ (m : ℤ)) ((f ^ (k : ℤ)) z)) =
              (f ^ ((m + 1 : ℕ) : ℤ)) ((f ^ (k : ℤ)) z) := fun z ↦ by
            rw [Nat.cast_add, Nat.cast_one, add_comm, homeomorph_zpow_add_apply, zpow_one]
          have hn : ∀ z : X, f.symm ((f ^ (m : ℤ)) ((f ^ (k : ℤ)) z)) =
              (f ^ ((m - 1 : ℕ) : ℤ)) ((f ^ (k : ℤ)) z) := fun z ↦ by
            have hs : f.symm ((f ^ (m : ℤ)) ((f ^ (k : ℤ)) z)) =
                (f ^ (-1 : ℤ)) ((f ^ (m : ℤ)) ((f ^ (k : ℤ)) z)) := by
              rw [zpow_neg_one]; rfl
            rw [hs, ← homeomorph_zpow_add_apply]
            exact congrArg (fun q : ℤ ↦ (f ^ q) ((f ^ (k : ℤ)) z)) (by omega)
          have hle_c : dist ((f ^ (m : ℤ)) ((f ^ (k : ℤ)) x))
              ((f ^ (m : ℤ)) ((f ^ (k : ℤ)) y)) ≤ c := by
            rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply, ← Nat.cast_add]
            exact hfor (m + k)
          simpa only [hp, hn] using h.2.2 _ _ hle_c
    have hfk : ∀ z : X, f ((f ^ (k : ℤ)) z) = (f ^ ((k + 1 : ℕ) : ℤ)) z := fun z ↦ by
      rw [Nat.cast_add, Nat.cast_one, add_comm, homeomorph_zpow_add_apply, zpow_one]
    simpa only [hfk] using hmul
  induction n with
  | zero => simp
  | succ n ih =>
    calc dist ((f ^ ((n + 1 : ℕ) : ℤ)) x) ((f ^ ((n + 1 : ℕ) : ℤ)) y)
        ≤ dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) / lam := hstep n
      _ ≤ (dist x y / lam ^ n) / lam := div_le_div_of_nonneg_right ih hlam0.le
      _ = dist x y / lam ^ (n + 1) := by rw [div_div, pow_succ]

/-- **Backward exponential decay on bounded semi-orbits**: if
`dist ((f ^ (-(n : ℤ))) x) ((f ^ (-(n : ℤ))) y) ≤ c` for all `n : ℕ`, then
`dist ((f ^ (-(n : ℤ))) x) ((f ^ (-(n : ℤ))) y) ≤ dist x y / lam ^ n`. -/
theorem IsExpansiveHyperbolicMetric.dist_neg_zpow_le_div_nat {X : Type*} [MetricSpace X]
    {c lam : ℝ} {f : X ≃ₜ X} (h : IsExpansiveHyperbolicMetric c lam f) {x y : X}
    (hback : ∀ n : ℕ, dist ((f ^ (-(n : ℤ))) x) ((f ^ (-(n : ℤ))) y) ≤ c) (n : ℕ) :
    dist ((f ^ (-(n : ℤ))) x) ((f ^ (-(n : ℤ))) y) ≤ dist x y / lam ^ n := by
  simpa only [homeomorph_symm_zpow_apply] using h.symm.dist_zpow_le_div_nat (fun k ↦ by
    simpa only [homeomorph_symm_zpow_apply] using hback k) n

end SemiOrbitContraction

end Papers.arxiv_2412_10201
