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

public import Papers.arxiv_2412_10201.NonstandardMetric
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.Basic

/-!
# Nonstandard Characterizations of Asymptotic Points and Bounded Semi-Orbits

This module formalizes doubly asymptotic points and the nonstandard characterizations of
asymptoticity and bounded semi-orbits from Section 1 and Section 3 (`\ref{proasint}`,
`\ref{lemasint}`) of Alfonso Artigue, Luis Ferrari, and Jorge Groisman, *Nonstandard analysis of
asymptotic points of expansive systems* (`arXiv:2412.10201`, CC0 1.0):

1. **Compact nonstandard continuity under homeomorphism iterates**:
   `starInfClose_starZPow_const`.
2. **Doubly asymptotic points**: `HasDoublyAsymptoticPts`, inversion symmetry, and non-vacuity /
   separation witnesses on `twoSidedShift Bool` and `Homeomorph.refl`.
3. **Nonstandard characterizations of asymptoticity (`\ref{proasint}`)**:
   `tendsto_dist_iterate_zero_iff_forall_isInfiniteNat_starInfClose` (for arbitrary self-maps on
   pseudometric spaces), `mem_stableSet_iff_forall_isInfinitePosInt_starInfClose`,
   `mem_unstableSet_iff_forall_isInfiniteNegInt_starInfClose`, and
   `mem_stableSet_and_unstableSet_iff_forall_isInfiniteInt_starInfClose`.
4. **Bounded semi-orbit asymptoticity for two-sided expansive homeomorphisms (`\ref{lemasint}`)**:
   `mem_stableSet_of_forall_pos_dist_le` and `mem_unstableSet_of_forall_pos_dist_le`.

## Main declarations

- `Papers.«arxiv-2412.10201».starInfClose_starZPow_const`.
- `Papers.«arxiv-2412.10201».HasDoublyAsymptoticPts`, `hasDoublyAsymptoticPts_def`,
  `hasDoublyAsymptoticPts_iff`, `HasDoublyAsymptoticPts.symm`,
  `hasDoublyAsymptoticPts_symm_iff`, `not_hasDoublyAsymptoticPts_refl`,
  `hasDoublyAsymptoticPts_twoSidedShift_bool`.
- `Papers.«arxiv-2412.10201».tendsto_dist_iterate_zero_iff_forall_isInfiniteNat_starInfClose`,
  `mem_stableSet_iff_forall_isInfinitePosInt_starInfClose`,
  `mem_unstableSet_iff_forall_isInfiniteNegInt_starInfClose`,
  `mem_stableSet_and_unstableSet_iff_forall_isInfiniteInt_starInfClose`.
- `Papers.«arxiv-2412.10201».mem_stableSet_of_forall_pos_dist_le`,
  `mem_unstableSet_of_forall_pos_dist_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10201v1`):
- §1 (lines 158–160, 162, 174, 209): `HasDoublyAsymptoticPts`.
- §2–§3 (lines 305–308, 422–424): `starInfClose_starZPow_const`.
- §3 Proposition `\ref{proasint}` (lines 364–393):
  `tendsto_dist_iterate_zero_iff_forall_isInfiniteNat_starInfClose`,
  `mem_stableSet_iff_forall_isInfinitePosInt_starInfClose`,
  `mem_unstableSet_iff_forall_isInfiniteNegInt_starInfClose`,
  `mem_stableSet_and_unstableSet_iff_forall_isInfiniteInt_starInfClose`.
- §3 Lemma `\ref{lemasint}` (lines 398–420):
  `mem_stableSet_of_forall_pos_dist_le`,
  `mem_unstableSet_of_forall_pos_dist_le`.
-/

@[expose] public section

namespace Papers.arxiv_2412_10201

open Filter Dynamics Hyperreal Metric
open scoped Topology

/-- On a compact metric space, standard integer powers of a homeomorphism preserve infinitesimal
proximity between arbitrary points of `StarSpace X`. -/
theorem starInfClose_starZPow_const {X : Type*} [MetricSpace X] [CompactSpace X] (f : X ≃ₜ X)
    (k : ℤ) {x y : StarSpace X} (hxy : starInfClose x y) :
    starInfClose (starZPow f (k : StarInt) x) (starZPow f (k : StarInt) y) := by
  obtain ⟨x₀, hx₀⟩ := robinson_isCompact_iff.mp inferInstance x
  have hy₀ : starInfClose y (x₀ : StarSpace X) :=
    starInfClose_trans (starInfClose_symm hxy) (starInfClose_symm hx₀)
  exact starInfClose_trans (continuous_starZPow_const_infClose f k (starInfClose_symm hx₀))
    (starInfClose_symm (continuous_starZPow_const_infClose f k hy₀))

/-! ### 1. Doubly asymptotic points and witnesses -/

section DoublyAsymptotic

/-- A homeomorphism `f : X ≃ₜ X` on a pseudometric space has doubly asymptotic points if there
exist distinct points `x ≠ y` belonging to both `stableSet f x` and `unstableSet f x`. -/
def HasDoublyAsymptoticPts {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) : Prop :=
  ∃ x y : X, x ≠ y ∧ y ∈ stableSet f x ∧ y ∈ unstableSet f x

/-- Definitional unfolding of `HasDoublyAsymptoticPts`. -/
lemma hasDoublyAsymptoticPts_def {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) :
    HasDoublyAsymptoticPts f =
      (∃ x y : X, x ≠ y ∧ y ∈ stableSet f x ∧ y ∈ unstableSet f x) := rfl

/-- Characterization of `HasDoublyAsymptoticPts`. -/
@[simp, grind =]
lemma hasDoublyAsymptoticPts_iff {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} :
    HasDoublyAsymptoticPts f ↔
      ∃ x y : X, x ≠ y ∧ y ∈ stableSet f x ∧ y ∈ unstableSet f x := Iff.rfl

/-- Inversion symmetry of `HasDoublyAsymptoticPts`. -/
theorem HasDoublyAsymptoticPts.symm {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}
    (h : HasDoublyAsymptoticPts f) : HasDoublyAsymptoticPts f.symm := by
  obtain ⟨x, y, hne, hs, hu⟩ := hasDoublyAsymptoticPts_iff.mp h
  refine ⟨x, y, hne, ?_, ?_⟩
  · rwa [← unstableSet_eq_stableSet_symm]
  · rw [unstableSet_eq_stableSet_symm, Homeomorph.symm_symm]
    exact hs

/-- `HasDoublyAsymptoticPts` is invariant under inversion `f.symm`. -/
theorem hasDoublyAsymptoticPts_symm_iff {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} :
    HasDoublyAsymptoticPts f.symm ↔ HasDoublyAsymptoticPts f :=
  ⟨fun h ↦ h.symm, HasDoublyAsymptoticPts.symm⟩

/-- The identity homeomorphism `Homeomorph.refl X` on any metric space has no doubly asymptotic
points. -/
theorem not_hasDoublyAsymptoticPts_refl {X : Type*} [MetricSpace X] :
    ¬ HasDoublyAsymptoticPts (Homeomorph.refl X) := by
  rw [hasDoublyAsymptoticPts_iff]
  rintro ⟨x, y, hne, hs, -⟩
  rw [mem_stableSet_iff] at hs
  have hrefl : Homeomorph.refl X = (1 : X ≃ₜ X) := rfl
  have hconst : (fun n : ℕ ↦ dist (((Homeomorph.refl X) ^ (n : ℤ)) x)
      (((Homeomorph.refl X) ^ (n : ℤ)) y)) = fun _ ↦ dist x y := by
    funext n
    rw [hrefl, one_zpow, Homeomorph.one_apply, Homeomorph.one_apply]
  rw [hconst, tendsto_const_nhds_iff, dist_eq_zero] at hs
  exact hne hs

section TwoSidedShiftWitness

attribute [local instance] twoSidedShiftMetricSpace

private lemma tendsto_twoSidedShift_bool_homoclinic (s : ℕ → ℤ)
    (hs : ∀ k : ℤ, ∃ N : ℕ, ∀ n ≥ N, k + s n ≠ 0) :
    Tendsto (fun n : ℕ ↦ dist ((twoSidedShift Bool ^ s n) (fun _ ↦ false))
      ((twoSidedShift Bool ^ s n) (fun k ↦ decide (k = 0)))) atTop (𝓝 0) := by
  let x : ℤ → Bool := fun _ ↦ false
  let y : ℤ → Bool := fun k ↦ decide (k = 0)
  have hfix : ∀ n : ℤ, (twoSidedShift Bool ^ n) x = x := fun n ↦
    funext fun k ↦ twoSidedShift_zpow_apply n x k
  have htend : Tendsto (fun n : ℕ ↦ (twoSidedShift Bool ^ s n) y) atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := hs k
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [twoSidedShift_zpow_apply]
    simp [x, y, hN n hn]
  have hdist : Tendsto (fun n : ℕ ↦ dist x ((twoSidedShift Bool ^ s n) y)) atTop (𝓝 0) := by
    simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.mp htend
  exact hdist.congr fun n ↦ by rw [hfix (s n)]

/-- Non-vacuity witness: the two-sided full shift over `Bool` has doubly asymptotic points. -/
theorem hasDoublyAsymptoticPts_twoSidedShift_bool :
    HasDoublyAsymptoticPts (twoSidedShift Bool) := by
  rw [hasDoublyAsymptoticPts_iff]
  refine ⟨fun _ ↦ false, fun k ↦ decide (k = 0), fun h ↦ by simpa using congrFun h 0, ?_, ?_⟩
  · rw [mem_stableSet_iff]
    exact tendsto_twoSidedShift_bool_homoclinic (fun n ↦ (n : ℤ))
      fun k ↦ ⟨k.natAbs + 1, fun n hn ↦ by omega⟩
  · rw [mem_unstableSet_iff]
    exact tendsto_twoSidedShift_bool_homoclinic (fun n ↦ -(n : ℤ))
      fun k ↦ ⟨k.natAbs + 1, fun n hn ↦ by omega⟩

end TwoSidedShiftWitness

end DoublyAsymptotic

/-! ### 2. Nonstandard characterizations of asymptoticity (`proasint`) -/

section NonstandardAsymptoticity

private lemma starNat_map_iterate_eq_zpow {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (N : StarNat) (x : X) :
    starZPow f N.toStarInt (x : StarSpace X) = N.map fun n ↦ (⇑f)^[n] x := by
  induction N using Germ.inductionOn with | h fn =>
  rw [StarNat.toStarInt_coe, starZPow_const_right]
  exact congrArg Germ.ofFun (funext fun i ↦ homeomorph_zpow_natCast_eq_iterate f (fn i) x)

private lemma exists_isInfiniteNat_toStarInt_eq {m : StarInt} (hm : IsInfinitePosInt m) :
    ∃ N : StarNat, IsInfiniteNat N ∧ N.toStarInt = m := by
  induction m using Germ.inductionOn with | h fm =>
  have hm0 : ∀ᶠ i in hyperfilter ℕ, 0 ≤ fm i :=
    Germ.coe_le.mp (isInfinitePosInt_iff.mp hm 0).le
  refine ⟨((fun i ↦ (fm i).toNat) : StarNat), ?_, ?_⟩
  · rw [isInfiniteNat_iff]
    intro k
    rw [← StarNat.toStarInt_lt_iff, StarNat.toStarInt_const, StarNat.toStarInt_coe]
    have hk : ∀ᶠ i in hyperfilter ℕ, (k : ℤ) < fm i :=
      Germ.coe_lt.mp (isInfinitePosInt_iff.mp hm k)
    refine Germ.coe_lt.mpr ((hm0.and hk).mono fun i ⟨hi0, hki⟩ ↦ ?_)
    rwa [Int.toNat_of_nonneg hi0]
  · rw [StarNat.toStarInt_coe]
    exact Germ.coe_eq.mpr (hm0.mono fun i hi0 ↦ Int.toNat_of_nonneg hi0)

private lemma starZPow_symm_neg {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (m : StarInt)
    (x : StarSpace X) :
    starZPow f.symm (-m) x = starZPow f m x := by
  induction m using Germ.inductionOn with | h fm =>
  induction x using Germ.inductionOn with | h fx =>
  change starZPow f.symm ((fun i ↦ -(fm i)) : StarInt) (fx : StarSpace X) = _
  rw [starZPow_coe, starZPow_coe]
  exact congrArg Germ.ofFun (funext fun i ↦ by rw [homeomorph_symm_zpow_apply, neg_neg])

/-- **Nonstandard characterization of forward asymptoticity** for an arbitrary map `f : X → X`:
`dist (f^[n] x) (f^[n] y) → 0` as `n → ∞` iff `N.map (fun n ↦ f^[n] x)` and
`N.map (fun n ↦ f^[n] y)` are infinitesimally close for every infinite `N : StarNat`. -/
theorem tendsto_dist_iterate_zero_iff_forall_isInfiniteNat_starInfClose
    {X : Type*} [PseudoMetricSpace X] {f : X → X} {x y : X} :
    Tendsto (fun n : ℕ ↦ dist (f^[n] x) (f^[n] y)) atTop (𝓝 0) ↔
      ∀ N : StarNat, IsInfiniteNat N →
        starInfClose (N.map fun n ↦ f^[n] x) (N.map fun n ↦ f^[n] y) := by
  constructor
  · intro htend N hN
    rw [starInfClose_iff_forall_lt]
    intro r hr
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend r hr
    have hKN : (K : StarNat) < N := isInfiniteNat_iff.mp hN K
    induction N using Germ.inductionOn with | h fn =>
    have hlt_ev : ∀ᶠ i in hyperfilter ℕ, K < fn i := Germ.coe_lt.mp hKN
    change starDist ((fun i ↦ f^[fn i] x) : StarSpace X)
      ((fun i ↦ f^[fn i] y) : StarSpace X) < (r : ℝ*)
    rw [starDist_coe]
    refine ofSeq_lt_ofSeq.mpr (hlt_ev.mono fun i hi ↦ ?_)
    have hdist_r := hK (fn i) hi.le
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hdist_r
  · intro hstar
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨δ, hδ, hbad⟩ := hnot
    have hbad' : ∀ k : ℕ, ∃ n ≥ k, δ ≤ dist (f^[n] x) (f^[n] y) := fun k ↦ by
      obtain ⟨n, hn, hdist⟩ := hbad k
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hdist
      exact ⟨n, hn, hdist⟩
    choose ψ hψ_ge hψ_dist using hbad'
    have hψ_inf : IsInfiniteNat (ψ : StarNat) := by
      rw [isInfiniteNat_iff]
      intro k
      have hω : (k : StarNat) < StarNat.omega := isInfiniteNat_iff.mp isInfiniteNat_omega k
      have hle : StarNat.omega ≤ (ψ : StarNat) := by
        rw [StarNat.omega_def]
        exact Germ.coe_le.mpr (Eventually.of_forall hψ_ge)
      exact hω.trans_le hle
    have hlt := starInfClose_iff_forall_lt.mp (hstar (ψ : StarNat) hψ_inf) δ hδ
    change starDist ((fun i ↦ f^[ψ i] x) : StarSpace X)
      ((fun i ↦ f^[ψ i] y) : StarSpace X) < (δ : ℝ*) at hlt
    rw [starDist_coe] at hlt
    have hle : (δ : ℝ*) ≤ ofSeq (fun i ↦ dist (f^[ψ i] x) (f^[ψ i] y)) :=
      ofSeq_le_ofSeq.mpr (Eventually.of_forall hψ_dist)
    exact (hle.trans_lt hlt).false

/-- **Nonstandard characterization of `stableSet`**: `y ∈ stableSet f x` iff
`starZPow f m (x : StarSpace X)` and `starZPow f m (y : StarSpace X)` are infinitesimally close
for every infinitely positive `m : StarInt`. -/
theorem mem_stableSet_iff_forall_isInfinitePosInt_starInfClose
    {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} {x y : X} :
    y ∈ stableSet f x ↔
      ∀ m : StarInt, IsInfinitePosInt m →
        starInfClose (starZPow f m (x : StarSpace X)) (starZPow f m (y : StarSpace X)) := by
  rw [mem_stableSet_iff]
  have hiter : (fun n : ℕ ↦ dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y)) =
      fun n : ℕ ↦ dist ((⇑f)^[n] x) ((⇑f)^[n] y) :=
    funext fun n ↦ by rw [homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
  rw [hiter, tendsto_dist_iterate_zero_iff_forall_isInfiniteNat_starInfClose]
  refine ⟨fun h m hm ↦ ?_, fun h N hN ↦ ?_⟩
  · obtain ⟨N, hN, rfl⟩ := exists_isInfiniteNat_toStarInt_eq hm
    rw [starNat_map_iterate_eq_zpow, starNat_map_iterate_eq_zpow]
    exact h N hN
  · have hpos := h N.toStarInt hN.toStarInt_isInfinitePosInt
    rwa [starNat_map_iterate_eq_zpow, starNat_map_iterate_eq_zpow] at hpos

/-- **Nonstandard characterization of `unstableSet`**: `y ∈ unstableSet f x` iff
`starZPow f m (x : StarSpace X)` and `starZPow f m (y : StarSpace X)` are infinitesimally close
for every infinitely negative `m : StarInt`. -/
theorem mem_unstableSet_iff_forall_isInfiniteNegInt_starInfClose
    {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} {x y : X} :
    y ∈ unstableSet f x ↔
      ∀ m : StarInt, IsInfiniteNegInt m →
        starInfClose (starZPow f m (x : StarSpace X)) (starZPow f m (y : StarSpace X)) := by
  rw [unstableSet_eq_stableSet_symm, mem_stableSet_iff_forall_isInfinitePosInt_starInfClose]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · have hneg := h (-m) (isInfinitePosInt_neg_iff.mpr hm)
    rwa [starZPow_symm_neg, starZPow_symm_neg] at hneg
  · rw [← neg_neg m, starZPow_symm_neg, starZPow_symm_neg]
    exact h (-m) (isInfiniteNegInt_neg_iff.mpr hm)

/-- **Nonstandard characterization of doubly asymptotic points**: `y ∈ stableSet f x` and
`y ∈ unstableSet f x` iff `starZPow f m (x : StarSpace X)` and `starZPow f m (y : StarSpace X)`
are infinitesimally close for every infinite `m : StarInt`. -/
theorem mem_stableSet_and_unstableSet_iff_forall_isInfiniteInt_starInfClose
    {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} {x y : X} :
    y ∈ stableSet f x ∧ y ∈ unstableSet f x ↔
      ∀ m : StarInt, IsInfiniteInt m →
        starInfClose (starZPow f m (x : StarSpace X)) (starZPow f m (y : StarSpace X)) := by
  rw [mem_stableSet_iff_forall_isInfinitePosInt_starInfClose,
    mem_unstableSet_iff_forall_isInfiniteNegInt_starInfClose]
  refine ⟨fun ⟨hs, hu⟩ m hm ↦ ?_, fun h ↦ ⟨fun m hm ↦ h m hm.isInfiniteInt,
    fun m hm ↦ h m hm.isInfiniteInt⟩⟩
  exact (isInfiniteInt_iff_pos_or_neg.mp hm).elim (hs m) (hu m)

end NonstandardAsymptoticity

/-! ### 3. Bounded semi-orbits and asymptoticity (`lemasint`) -/

section BoundedSemiOrbits

/-- On a compact metric space, if `f : X ≃ₜ X` is two-sided expansive with constant `δ` and
`dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) ≤ δ` for all `n ≥ 1`, then `y ∈ stableSet f x`. -/
theorem mem_stableSet_of_forall_pos_dist_le
    {X : Type*} [MetricSpace X] [CompactSpace X] {δ : ℝ} {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansiveWith δ f) {x y : X}
    (hdist : ∀ n : ℕ, 1 ≤ n → dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) ≤ δ) :
    y ∈ stableSet f x := by
  by_contra hnot
  rw [mem_stableSet_iff_forall_isInfinitePosInt_starInfClose] at hnot
  push Not at hnot
  obtain ⟨N, hN, hN_nclose⟩ := hnot
  rw [starInfClose_iff_forall_lt] at hN_nclose
  push Not at hN_nclose
  obtain ⟨r, hr_pos, hr_le⟩ := hN_nclose
  obtain ⟨x', hx'⟩ := robinson_isCompact_iff.mp inferInstance (starZPow f N (x : StarSpace X))
  obtain ⟨y', hy'⟩ := robinson_isCompact_iff.mp inferInstance (starZPow f N (y : StarSpace X))
  have hx'y'_dist : r ≤ dist x' y' :=
    le_dist_of_starInfClose (starInfClose_symm hx') (starInfClose_symm hy') hr_le
  have hx'y'_ne : x' ≠ y' := fun h ↦ by
    rw [h, dist_self] at hx'y'_dist
    linarith
  have hall : ∀ k : ℤ, dist ((f ^ k) x') ((f ^ k) y') ≤ δ := fun k ↦ by
    have hxk : starInfClose (starZPow f ((k : StarInt) + N) (x : StarSpace X))
        (((f ^ k) x') : StarSpace X) := by
      rw [starZPow_add]
      exact continuous_starZPow_const_infClose f k (starInfClose_symm hx')
    have hyk : starInfClose (starZPow f ((k : StarInt) + N) (y : StarSpace X))
        (((f ^ k) y') : StarSpace X) := by
      rw [starZPow_add]
      exact continuous_starZPow_const_infClose f k (starInfClose_symm hy')
    have hinf_add : IsInfinitePosInt ((k : StarInt) + N) := by
      rw [add_comm]
      exact hN.add_const k
    have h1_lt : (1 : StarInt) < (k : StarInt) + N := isInfinitePosInt_iff.mp hinf_add 1
    have hstar_le : starDist (starZPow f ((k : StarInt) + N) (x : StarSpace X))
        (starZPow f ((k : StarInt) + N) (y : StarSpace X)) ≤ (δ : ℝ*) := by
      generalize hm : (k : StarInt) + N = m at h1_lt ⊢
      induction m using Germ.inductionOn with | h fm =>
      have h1_ev : ∀ᶠ i in hyperfilter ℕ, (1 : ℤ) < fm i := Germ.coe_lt.mp h1_lt
      rw [starZPow_const_right, starZPow_const_right]
      change starDist ((fun i ↦ (f ^ fm i) x) : StarSpace X)
        ((fun i ↦ (f ^ fm i) y) : StarSpace X) ≤ (δ : ℝ*)
      rw [starDist_coe]
      refine ofSeq_le_ofSeq.mpr (h1_ev.mono fun i hi ↦ ?_)
      have hnonneg : 0 ≤ fm i := by omega
      have hnat : 1 ≤ (fm i).toNat := by omega
      have hcast : ((fm i).toNat : ℤ) = fm i := Int.toNat_of_nonneg hnonneg
      simpa only [hcast] using hdist (fm i).toNat hnat
    exact dist_le_of_starInfClose hxk hyk hstar_le
  exact hx'y'_ne ((isTwoSidedExpansiveWith_iff.mp hf).2 hall)

/-- On a compact metric space, if `f : X ≃ₜ X` is two-sided expansive with constant `δ` and
`dist ((f ^ (-(n : ℤ))) x) ((f ^ (-(n : ℤ))) y) ≤ δ` for all `n ≥ 1`, then
`y ∈ unstableSet f x`. -/
theorem mem_unstableSet_of_forall_pos_dist_le
    {X : Type*} [MetricSpace X] [CompactSpace X] {δ : ℝ} {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansiveWith δ f) {x y : X}
    (hdist : ∀ n : ℕ, 1 ≤ n → dist ((f ^ (-(n : ℤ))) x) ((f ^ (-(n : ℤ))) y) ≤ δ) :
    y ∈ unstableSet f x := by
  rw [unstableSet_eq_stableSet_symm]
  refine mem_stableSet_of_forall_pos_dist_le (isTwoSidedExpansiveWith_symm_iff.mpr hf)
    fun n hn ↦ ?_
  simpa only [homeomorph_symm_zpow_apply] using hdist n hn

end BoundedSemiOrbits

end Papers.arxiv_2412_10201
