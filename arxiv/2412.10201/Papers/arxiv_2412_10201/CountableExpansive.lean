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

public import Papers.arxiv_2412_10201.CantorBendixsonDegree
public import Papers.arxiv_2412_10201.NonstandardExpansivity

import Papers.arxiv_2412_10201.UtzSchwartzman

/-!
# Doubly Asymptotic Points on Countable Compact Metric Spaces

This module formalizes Section 5 (Theorem `\ref{thmCountable}`) and the countable-space corollary
from Section 1 of Alfonso Artigue, Luis Ferrari, and Jorge Groisman, *Nonstandard analysis of
asymptotic points of expansive systems* (`arXiv:2412.10201`, CC0 1.0):

1. **Nonperiodic points in `Xᵈ[β] \ Xᵈ[β + 1]`**:
   applying Utz's theorem (`exists_asymptotic_pts`) to `restrictIteratedDerivedSet f β` produces a
   nonperiodic point `x ∈ Xᵈ[β] \ Xᵈ[β + 1]`.
2. **Accumulation into `Xᵈ[β + 1]` and doubly asymptotic pairs (`Theorem \ref{thmCountable}`)**:
   every two-sided expansive homeomorphism on an infinite countable compact metric space admits
   distinct doubly asymptotic points (`hasDoublyAsymptoticPts_of_countable`) and therefore cannot
   be nonstandard expansive (`not_isNonstandardExpansive_of_countable`).

## Main declarations

- `Papers.«arxiv-2412.10201».hasDoublyAsymptoticPts_of_countable`:
  existence of distinct doubly asymptotic points for any two-sided expansive homeomorphism on an
  infinite countable compact metric space (`\ref{thmCountable}`).
- `Papers.«arxiv-2412.10201».not_isNonstandardExpansive_of_countable`:
  no homeomorphism on an infinite countable compact metric space is nonstandard expansive.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10201v1`):
- §5 Theorem `\ref{thmCountable}` (lines 769–788) and §1 (line 215):
  `hasDoublyAsymptoticPts_of_countable`, `not_isNonstandardExpansive_of_countable`.
-/

@[expose] public section

namespace Papers.arxiv_2412_10201

open Filter Set CantorBendixson Dynamics Hyperreal Metric
open scoped CantorBendixson Topology

/-! ### Main theorem on countable compact spaces (`Theorem \ref{thmCountable}`) -/

section CountableTheorem

private lemma not_isPeriodic_of_mem_stable_or_unstable
    {X : Type*} [MetricSpace X] {f : X ≃ₜ X} {u v : X} (hne : u ≠ v)
    (hasymp : v ∈ stableSet f u ∨ v ∈ unstableSet f u) :
    ¬ (∃ p : ℕ, 0 < p ∧ (f ^ (p : ℤ)) u = u) ∨ ¬ (∃ q : ℕ, 0 < q ∧ (f ^ (q : ℤ)) v = v) := by
  by_contra! hboth
  obtain ⟨⟨p, hp, hup⟩, ⟨q, hq, hvq⟩⟩ := hboth
  let M : ℕ := p * q
  have hM_pos : 0 < M := Nat.mul_pos hp hq
  have huM : (f ^ (M : ℤ)) u = u := by
    rw [show (M : ℤ) = (p : ℤ) * (q : ℤ) from by simp [M], zpow_mul]
    exact homeomorph_zpow_fixed_of_fixed hup (q : ℤ)
  have hvM : (f ^ (M : ℤ)) v = v := by
    rw [show (M : ℤ) = (q : ℤ) * (p : ℤ) from by simp [M]; ring, zpow_mul]
    exact homeomorph_zpow_fixed_of_fixed hvq (p : ℤ)
  have hdist_pos : 0 < dist u v := dist_pos.mpr hne
  have hmultiple : ∀ t : ℕ, dist ((f ^ ((t * M : ℕ) : ℤ)) u) ((f ^ ((t * M : ℕ) : ℤ)) v) =
      dist u v := fun t ↦ by
    rw [Nat.cast_mul, mul_comm (t : ℤ) (M : ℤ), zpow_mul,
      homeomorph_zpow_fixed_of_fixed huM (t : ℤ), homeomorph_zpow_fixed_of_fixed hvM (t : ℤ)]
  have hmultiple_neg : ∀ t : ℕ,
      dist ((f ^ (-((t * M : ℕ) : ℤ))) u) ((f ^ (-((t * M : ℕ) : ℤ))) v) = dist u v := fun t ↦ by
    rw [← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply, Nat.cast_mul,
      mul_comm (t : ℤ) (M : ℤ), zpow_mul]
    have hus : (f.symm ^ (M : ℤ)) u = u := by
      rw [homeomorph_symm_zpow_apply]
      exact (f ^ (M : ℤ)).injective (by
        rw [← homeomorph_zpow_add_apply, add_neg_cancel, zpow_zero, Homeomorph.one_apply, huM])
    have hvs : (f.symm ^ (M : ℤ)) v = v := by
      rw [homeomorph_symm_zpow_apply]
      exact (f ^ (M : ℤ)).injective (by
        rw [← homeomorph_zpow_add_apply, add_neg_cancel, zpow_zero, Homeomorph.one_apply, hvM])
    rw [homeomorph_zpow_fixed_of_fixed hus (t : ℤ), homeomorph_zpow_fixed_of_fixed hvs (t : ℤ)]
  rcases hasymp with hs | hu
  · rw [mem_stableSet_iff, Metric.tendsto_atTop] at hs
    obtain ⟨N, hN⟩ := hs (dist u v / 2) (half_pos hdist_pos)
    have hlt := hN (N * M) (Nat.le_mul_of_pos_right N hM_pos)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, hmultiple N] at hlt
    linarith
  · rw [mem_unstableSet_iff, Metric.tendsto_atTop] at hu
    obtain ⟨N, hN⟩ := hu (dist u v / 2) (half_pos hdist_pos)
    have hlt := hN (N * M) (Nat.le_mul_of_pos_right N hM_pos)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, hmultiple_neg N] at hlt
    linarith

private lemma exists_nonperiodic_in_derived_sub_succ
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X ≃ₜ X} (hf : IsTwoSidedExpansive f) {β : Ordinal}
    (hβ_inf : ((Set.univ : Set X)ᵈ[β]).Infinite)
    (hsucc_fin : ((Set.univ : Set X)ᵈ[β + 1]).Finite) :
    ∃ x : X,
      x ∈ (Set.univ : Set X)ᵈ[β] ∧ x ∉ (Set.univ : Set X)ᵈ[β + 1] ∧
        (∀ k : ℤ, k ≠ 0 → (f ^ k) x ≠ x) := by
  let Kβ := ((Set.univ : Set X)ᵈ[β])
  have hKβ_closed : IsClosed Kβ := _root_.isClosed_iteratedDerivedSet isClosed_univ β
  have : CompactSpace Kβ := isCompact_iff_compactSpace.mp hKβ_closed.isCompact
  have : Infinite Kβ := hβ_inf.to_subtype
  let fβ : Kβ ≃ₜ Kβ := restrictIteratedDerivedSet f β
  have hfβ_exp : IsTwoSidedExpansive fβ := by
    obtain ⟨c, hc⟩ := isTwoSidedExpansive_iff.mp hf
    refine ⟨c, isTwoSidedExpansiveWith_iff.mpr
      ⟨(isTwoSidedExpansiveWith_iff.mp hc).1, fun u v huv ↦ Subtype.ext ?_⟩⟩
    refine (isTwoSidedExpansiveWith_iff.mp hc).2 fun n ↦ ?_
    have hn := huv n
    rwa [Subtype.dist_eq, restrictIteratedDerivedSet_zpow_val f β n u,
      restrictIteratedDerivedSet_zpow_val f β n v] at hn
  obtain ⟨u, v, huv_ne, hasymp⟩ := exists_asymptotic_pts hfβ_exp
  have hnot_per := not_isPeriodic_of_mem_stable_or_unstable huv_ne hasymp
  have hex_x_K : ∃ w : Kβ, ¬ ∃ p : ℕ, 0 < p ∧ (fβ ^ (p : ℤ)) w = w := by
    rcases hnot_per with hu | hv
    · exact ⟨u, hu⟩
    · exact ⟨v, hv⟩
  obtain ⟨w, hw⟩ := hex_x_K
  have hx_nonper : ∀ k : ℤ, k ≠ 0 → (f ^ k) w.1 ≠ w.1 := fun k hk hfix ↦ by
    apply hw
    refine ⟨k.natAbs, Int.natAbs_pos.mpr hk, Subtype.ext ?_⟩
    rw [restrictIteratedDerivedSet_zpow_val f β (k.natAbs : ℤ) w]
    rcases Int.natAbs_eq k with hk_eq | hk_eq
    · rwa [← hk_eq]
    · have hk_neg : (k.natAbs : ℤ) = -k := by omega
      rw [hk_neg, ← homeomorph_symm_zpow_apply]
      exact (f ^ k).injective (by simp [homeomorph_symm_zpow_apply, hfix])
  have hw_not_succ : w.1 ∉ (Set.univ : Set X)ᵈ[β + 1] := fun hsucc ↦ by
    apply hx_nonper (hsucc_fin.toFinset.card.factorial : ℤ)
      (Int.natCast_ne_zero.mpr (Nat.factorial_pos _).ne')
    exact restrictIteratedDerivedSet_factorial_fix hsucc_fin f hsucc
  exact ⟨w.1, w.2, hw_not_succ, hx_nonper⟩

private lemma starZPow_stdPart_mem_succ {X : Type*} [MetricSpace X]
    {f : X ≃ₜ X} {β : Ordinal} {x : X} (hxβ : x ∈ (Set.univ : Set X)ᵈ[β])
    (hx_nonper : ∀ k : ℤ, k ≠ 0 → (f ^ k) x ≠ x) {m : StarInt} (hm_inf : IsInfiniteInt m)
    {z : X} (hz : starInfClose (z : StarSpace X) (starZPow f m (x : StarSpace X))) :
    z ∈ (Set.univ : Set X)ᵈ[β + 1] := by
  have hzβ : z ∈ (Set.univ : Set X)ᵈ[β] := by
    have hKβ : IsClosed ((Set.univ : Set X)ᵈ[β]) :=
      _root_.isClosed_iteratedDerivedSet isClosed_univ β
    by_contra hz_not
    obtain ⟨r, hr_pos, hr_disj⟩ := Metric.isOpen_iff.mp hKβ.isOpen_compl z hz_not
    have hlt := starInfClose_iff_forall_lt.mp (starInfClose_symm hz) r hr_pos
    induction m using Germ.inductionOn with | h fm =>
    rw [starZPow_const_right] at hlt
    change starDist ((fun i ↦ (f ^ fm i) x) : StarSpace X)
      ((fun _ : ℕ ↦ z) : StarSpace X) < (r : ℝ*) at hlt
    rw [starDist_coe] at hlt
    obtain ⟨i, hi⟩ := (ofSeq_lt_ofSeq.mp hlt).exists
    have horb : (f ^ fm i) x ∈ (Set.univ : Set X)ᵈ[β] := by
      rw [← image_iteratedDerivedSet_univ (f ^ fm i) β]
      exact mem_image_of_mem (f ^ fm i) hxβ
    exact hr_disj (by simpa only [Metric.mem_ball, dist_comm] using hi) horb
  rw [_root_.iteratedDerivedSet_succ,
    (_root_.isClosed_iteratedDerivedSet isClosed_univ β).relDerivedSet_eq,
    mem_derivedSet, accPt_iff_nhds]
  intro U hU
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
  have hlt := starInfClose_iff_forall_lt.mp (starInfClose_symm hz) r hr_pos
  induction m using Germ.inductionOn with | h fm =>
  rw [starZPow_const_right] at hlt
  change starDist ((fun i ↦ (f ^ fm i) x) : StarSpace X)
    ((fun _ : ℕ ↦ z) : StarSpace X) < (r : ℝ*) at hlt
  rw [starDist_coe] at hlt
  have hball_ev : ∀ᶠ i in hyperfilter ℕ, dist ((f ^ fm i) x) z < r := ofSeq_lt_ofSeq.mp hlt
  obtain ⟨i₁, hi₁⟩ := hball_ev.exists
  have hne_ev : ∀ᶠ i in hyperfilter ℕ, fm i ≠ fm i₁ := by
    have hgt : ((fm i₁).natAbs : StarInt) < |(fm : StarInt)| :=
      isInfiniteInt_iff.mp hm_inf (fm i₁).natAbs
    have hev : ∀ᶠ i in hyperfilter ℕ, ((fm i₁).natAbs : ℤ) < |fm i| := Germ.coe_lt.mp hgt
    exact hev.mono fun i hi ↦ by
      intro heq
      rw [heq, Int.abs_eq_natAbs] at hi
      exact lt_irrefl _ hi
  obtain ⟨i₂, hi₂_ball, hi₂_ne⟩ := (hball_ev.and hne_ev).exists
  have hx_diff : (f ^ fm i₁) x ≠ (f ^ fm i₂) x := fun h ↦ by
    apply hx_nonper (fm i₁ - fm i₂) (sub_ne_zero.mpr hi₂_ne.symm)
    rw [sub_eq_neg_add, homeomorph_zpow_add_apply, h,
      ← homeomorph_zpow_add_apply, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
  rcases ne_or_eq ((f ^ fm i₁) x) z with hne1 | heq1
  · have hmem1 : (f ^ fm i₁) x ∈ (Set.univ : Set X)ᵈ[β] := by
      rw [← image_iteratedDerivedSet_univ (f ^ fm i₁) β]
      exact mem_image_of_mem (f ^ fm i₁) hxβ
    exact ⟨(f ^ fm i₁) x, ⟨hr_sub hi₁, hmem1⟩, hne1⟩
  · have hmem2 : (f ^ fm i₂) x ∈ (Set.univ : Set X)ᵈ[β] := by
      rw [← image_iteratedDerivedSet_univ (f ^ fm i₂) β]
      exact mem_image_of_mem (f ^ fm i₂) hxβ
    exact ⟨(f ^ fm i₂) x, ⟨hr_sub hi₂_ball, hmem2⟩, fun heq2 ↦ hx_diff (heq1.trans heq2.symm)⟩

/-- **Countable-space theorem (`\ref{thmCountable}`)**: every two-sided expansive homeomorphism on
an infinite countable compact metric space admits distinct doubly asymptotic points. -/
theorem hasDoublyAsymptoticPts_of_countable
    {X : Type*} [MetricSpace X] [CompactSpace X] [Countable X] [Infinite X]
    {f : X ≃ₜ X} (hf : IsTwoSidedExpansive f) : HasDoublyAsymptoticPts f := by
  classical
  obtain ⟨β, -, hβ_inf, _, hsucc_fin⟩ := derivedDegree_eq_succ_of_isTwoSidedExpansive hf
  obtain ⟨x, hxβ, _, hx_nonper⟩ := exists_nonperiodic_in_derived_sub_succ hf hβ_inf hsucc_fin
  let P : ℕ := hsucc_fin.toFinset.card.factorial
  have hP_pos : 0 < P := Nat.factorial_pos _
  let y : X := (f ^ (P : ℤ)) x
  have hxy : x ≠ y := fun h ↦ hx_nonper (P : ℤ) (Int.natCast_ne_zero.mpr hP_pos.ne') h.symm
  refine hasDoublyAsymptoticPts_iff.mpr ⟨x, y, hxy, ?_⟩
  rw [mem_stableSet_and_unstableSet_iff_forall_isInfiniteInt_starInfClose]
  intro m hm_inf
  obtain ⟨z, hz⟩ := robinson_isCompact_iff.mp inferInstance (starZPow f m (x : StarSpace X))
  have hz_succ : z ∈ (Set.univ : Set X)ᵈ[β + 1] :=
    starZPow_stdPart_mem_succ hxβ hx_nonper hm_inf hz
  have hz_fix : (f ^ (P : ℤ)) z = z :=
    restrictIteratedDerivedSet_factorial_fix hsucc_fin f hz_succ
  have hy_close : starInfClose (starZPow f m (y : StarSpace X)) (z : StarSpace X) := by
    have heq : starZPow f m (y : StarSpace X) =
        starZPow f ((P : ℤ) : StarInt) (starZPow f m (x : StarSpace X)) := by
      dsimp only [y]
      rw [← starZPow_const, ← starZPow_add, ← starZPow_add, add_comm]
    rw [heq, ← hz_fix]
    exact continuous_starZPow_const_infClose f (P : ℤ) (starInfClose_symm hz)
  exact starInfClose_trans (starInfClose_symm hz) (starInfClose_symm hy_close)

/-- No homeomorphism on an infinite countable compact metric space is nonstandard expansive. -/
theorem not_isNonstandardExpansive_of_countable
    {X : Type*} [MetricSpace X] [CompactSpace X] [Countable X] [Infinite X] (f : X ≃ₜ X) :
    ¬ IsNonstandardExpansive f := fun hf ↦
  hf.not_hasDoublyAsymptoticPts (hasDoublyAsymptoticPts_of_countable hf.isTwoSidedExpansive)

end CountableTheorem

end Papers.arxiv_2412_10201
