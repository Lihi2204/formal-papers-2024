module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayara Antunes, Bernardo Carvalho,
   Welington Cordeiro, José Cueto, "Gluing-orbit property, local stable/unstable sets, and
   induced dynamics on hyperspace", arXiv:2405.17574, https://arxiv.org/abs/2405.17574. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.SunDichotomy
public import Papers.arxiv_2405_17574.LShadowing

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Compact Perfect Subsets in Local Stable and Unstable Sets under Gluing-Orbit

This module formalizes Section 2 of `arxiv-2405.17574` (Antunes–Carvalho–Cordeiro–Cueto),
establishing the existence of nonempty compact perfect (hence uncountable) subsets inside every
local stable and unstable plaque of a self-homeomorphism with the Bomfim–Varandas gluing-orbit
property on an infinite compact metric space, together with Theorem 2.4 (sensitivity plus
shadowing), Theorem 2.6 and Corollary 2.18 (classification of positively countably expansive
homeomorphisms under gluing-orbit, transitive shadowing, or L-shadowing), compiling counterexamples
to omitted boundary hypotheses, and intended-domain non-vacuity witnesses:

1. **Dyadic plaque-tree and equicontinuous ball-closure helpers**:
   `Dynamics.exists_compact_perfect_localUnstableSet_of_forall_pos_exists_ne` constructs a compact
   perfect subset `C ⊆ localUnstableSet f ε x` containing `x` whenever every point admits a distinct
   point in every sufficiently small local unstable plaque, and
   `Dynamics.exists_compact_perfect_localStableSet_of_equicontinuous` constructs such a subset via
   ball closures on perfect compact metric spaces when `(⇑f)^[n]` is equicontinuous.
2. **Shadowing and sensitivity (`\label{teoremaACT}`, Theorem 2.4)**:
   `Dynamics.HasTwoSidedShadowing.exists_compact_perfect_localUnstableSet_of_isSensitiveWith` and
   `Dynamics.HasTwoSidedShadowing.exists_compact_perfect_localStableSet_of_isSensitiveWith_symm`.
3. **Main Theorem A (`\label{B}`) and positive-scale / non-expansivity consequences**:
   `Dynamics.HasGluingOrbit.exists_pos_forall_lt_exists_compact_perfect_localStable_and_unstable`,
   its unconditional positive-scale extension
   `Dynamics.HasGluingOrbit.forall_pos_exists_compact_perfect_localStable_and_unstable`, and the
   non-expansivity corollaries
   `Dynamics.HasGluingOrbit.not_isPositivelyCountablyExpansive_of_infinite` and
   `Dynamics.HasGluingOrbit.not_isPositivelyCountablyExpansive_symm_of_infinite`.
4. **Positively countably expansive homeomorphisms (`\label{espaço=orbita}`, Corollary 2.18, and
   `\label{ACT}`, Theorem 2.6)**:
   `Dynamics.IsPositivelyCountablyExpansive.finite_of_hasGluingOrbit`,
   `Dynamics.IsPositivelyCountablyExpansive.countable_of_hasGluingOrbit`,
   `Dynamics.IsPositivelyCountablyExpansive.isSinglePeriodicOrbit_of_hasGluingOrbit`,
   `IsPositivelyCountablyExpansive.countable_of_isTopologicallyTransitive_of_hasTwoSidedShadowing`,
   `Dynamics.IsPositivelyCountablyExpansive.finite_nonwanderingSet_of_hasLShadowing`,
   `Dynamics.IsPositivelyCountablyExpansive.countable_of_hasLShadowing`, and
   `Dynamics.IsPositivelyCountablyExpansive.countable_of_trans_shadowing_or_hasLShadowing`.
5. **Source discrepancy counterexamples**:
   `Dynamics.empty_counterexample_sun_zero_entropy_tfae`,
   `Dynamics.empty_counterexample_isSinglePeriodicOrbit_of_hasGluingOrbit`,
   `Dynamics.zero_step_counterexample_sun_separation`, and
   `Dynamics.discontinuous_counterexample_transitive_non_rigid_not_isSensitive`.
6. **Concrete intended-domain witnesses**:
   `Dynamics.localStable_and_unstable_perfect_twoSidedShift_bool` on `ℤ → Bool` and
   `Dynamics.hasTwoSidedShadowing_addRight_one_zmod_three` /
   `Dynamics.positivelyCountablyExpansive_gluing_witness_zmod_three` on `ZMod 3`.

## Main declarations

- `Dynamics.exists_compact_perfect_localUnstableSet_of_forall_pos_exists_ne`,
  `Dynamics.exists_compact_perfect_localStableSet_of_equicontinuous`: abstract dyadic plaque-tree
  and equicontinuous ball-closure perfect-subset constructors.
- `Dynamics.HasTwoSidedShadowing.exists_compact_perfect_localUnstableSet_of_isSensitiveWith`,
  `Dynamics.HasTwoSidedShadowing.exists_compact_perfect_localStableSet_of_isSensitiveWith_symm`:
  compact perfect subsets of `W^u_ε(x)` and `W^s_ε(x)` under two-sided shadowing and sensitivity.
- `Dynamics.HasGluingOrbit.exists_pos_forall_lt_exists_compact_perfect_localStable_and_unstable`,
  `Dynamics.HasGluingOrbit.forall_pos_exists_compact_perfect_localStable_and_unstable`,
  `Dynamics.HasGluingOrbit.not_isPositivelyCountablyExpansive_of_infinite`,
  `Dynamics.HasGluingOrbit.not_isPositivelyCountablyExpansive_symm_of_infinite`: Main Theorem A and
  its unconditional positive-scale and non-positively-countably-expansive corollaries.
- `Dynamics.IsPositivelyCountablyExpansive.finite_of_hasGluingOrbit`,
  `Dynamics.IsPositivelyCountablyExpansive.countable_of_hasGluingOrbit`,
  `Dynamics.IsPositivelyCountablyExpansive.isSinglePeriodicOrbit_of_hasGluingOrbit`,
  `IsPositivelyCountablyExpansive.countable_of_isTopologicallyTransitive_of_hasTwoSidedShadowing`,
  `Dynamics.IsPositivelyCountablyExpansive.finite_nonwanderingSet_of_hasLShadowing`,
  `Dynamics.IsPositivelyCountablyExpansive.countable_of_hasLShadowing`,
  `Dynamics.IsPositivelyCountablyExpansive.countable_of_trans_shadowing_or_hasLShadowing`:
  finiteness, countability, and single-periodic-orbit structure under positive countable
  expansivity.
- `Dynamics.empty_counterexample_sun_zero_entropy_tfae`,
  `Dynamics.empty_counterexample_isSinglePeriodicOrbit_of_hasGluingOrbit`,
  `Dynamics.zero_step_counterexample_sun_separation`,
  `Dynamics.discontinuous_counterexample_transitive_non_rigid_not_isSensitive`: compiling
  counterexamples justifying `[Nonempty X]`, `1 ≤ m`, and `Continuous f`.
- `Dynamics.localStable_and_unstable_perfect_twoSidedShift_bool`,
  `Dynamics.hasTwoSidedShadowing_addRight_one_zmod_three`,
  `Dynamics.positivelyCountablyExpansive_gluing_witness_zmod_three`: nontrivial intended-domain
  witnesses on `ℤ → Bool` and `ZMod 3`.

## Source correspondence

Corresponds to `subm_arxiv.tex`:
- `\label{B}` (Main Theorem A, line 272) and line 275:
  `Dynamics.HasGluingOrbit.exists_pos_forall_lt_exists_compact_perfect_localStable_and_unstable`,
  `Dynamics.HasGluingOrbit.forall_pos_exists_compact_perfect_localStable_and_unstable`,
  `Dynamics.HasGluingOrbit.not_isPositivelyCountablyExpansive_of_infinite`,
  `Dynamics.HasGluingOrbit.not_isPositivelyCountablyExpansive_symm_of_infinite`.
- `\label{teoremaACT}` (Theorem 2.4, lines 335–340):
  `Dynamics.HasTwoSidedShadowing.exists_compact_perfect_localUnstableSet_of_isSensitiveWith`,
  `Dynamics.HasTwoSidedShadowing.exists_compact_perfect_localStableSet_of_isSensitiveWith_symm`.
- `\label{ACT}` (Theorem 2.6, lines 348–355):
  `IsPositivelyCountablyExpansive.countable_of_isTopologicallyTransitive_of_hasTwoSidedShadowing`,
  `Dynamics.IsPositivelyCountablyExpansive.finite_nonwanderingSet_of_hasLShadowing`,
  `Dynamics.IsPositivelyCountablyExpansive.countable_of_hasLShadowing`,
  `Dynamics.IsPositivelyCountablyExpansive.countable_of_trans_shadowing_or_hasLShadowing`.
- Corollary 2.18 (lines 554–560):
  `Papers.arxiv_2405_17574.IsPositivelyCountablyExpansive.finite_of_hasGluingOrbit`,
  `Papers.arxiv_2405_17574.IsPositivelyCountablyExpansive.countable_of_hasGluingOrbit`,
  `Papers.arxiv_2405_17574.IsPositivelyCountablyExpansive.isSinglePeriodicOrbit_of_hasGluingOrbit`.
-/

@[expose] public section

namespace Papers.arxiv_2405_17574

open Dynamics Filter Function Set Topology

/-! ### 1. Dyadic plaque-tree and equicontinuous ball-closure helpers -/

section PlaquePerfectHelpers

private lemma isClosed_localStableSet {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) (ε : ℝ)
    (x : X) : IsClosed (localStableSet f ε x) := by
  rw [← forwardLocalStableSet_homeomorph]
  exact isClosed_forwardLocalStableSet f.continuous ε x

private lemma isClosed_localUnstableSet {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) (ε : ℝ)
    (x : X) : IsClosed (localUnstableSet f ε x) := by
  rw [localUnstableSet_eq_localStableSet_symm]
  exact isClosed_localStableSet f.symm ε x

private lemma mem_localUnstableSet_add {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} {a b : ℝ}
    {x y z : X} (hy : y ∈ localUnstableSet f a x) (hz : z ∈ localUnstableSet f b y) :
    z ∈ localUnstableSet f (a + b) x := by
  rw [mem_localUnstableSet_iff] at hy hz ⊢
  exact fun n ↦ (dist_triangle ((f ^ (-(n : ℤ))) x) ((f ^ (-(n : ℤ))) y)
    ((f ^ (-(n : ℤ))) z)).trans (add_le_add (hy n) (hz n))

private lemma dist_le_of_mem_localUnstableSet {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}
    {ε : ℝ} {x y : X} (hy : y ∈ localUnstableSet f ε x) : dist y x ≤ ε := by
  have h0 := mem_localUnstableSet_iff.mp hy 0
  simpa only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply, dist_comm] using h0

/-- **Dyadic Plaque-Tree Constructor**: on a compact metric space `X`, if `0 < ε` and every `y : X`
admits a point `z ≠ y` inside `localUnstableSet f η y` for every `0 < η < ε / 2`, then every `x : X`
admits a compact perfect subset `C ⊆ localUnstableSet f ε x` with `x ∈ C`. -/
theorem exists_compact_perfect_localUnstableSet_of_forall_pos_exists_ne
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X} {ε : ℝ} (hε : 0 < ε)
    (hstep : ∀ y : X, ∀ η : ℝ, 0 < η → η < ε / 2 → ∃ z ∈ localUnstableSet f η y, z ≠ y)
    (x : X) :
    ∃ C : Set X, IsCompact C ∧ Perfect C ∧ x ∈ C ∧ C ⊆ localUnstableSet f ε x := by
  classical
  let η : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1) * (ε / 2)
  have hη_pos : ∀ k : ℕ, 0 < η k := fun k ↦ by dsimp only [η]; positivity
  have hη_lt : ∀ k : ℕ, η k < ε / 2 := fun k ↦
    mul_lt_of_lt_one_left (half_pos hε)
      (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k))
  choose child hchild_mem hchild_ne using fun (k : ℕ) (y : X) ↦
    hstep y (η k) (hη_pos k) (hη_lt k)
  let C_seq : ℕ → Finset X := Nat.rec {x} fun k s ↦ s ∪ s.image (child k)
  have hC_mono : ∀ {k N : ℕ}, k ≤ N → C_seq k ⊆ C_seq N := by
    intro k N hkN
    induction hkN with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans Finset.subset_union_left
  let rad : ℕ → ℝ := fun k ↦ (1 - (1 / 2 : ℝ) ^ k) * (ε / 2)
  have hC_rad : ∀ (k : ℕ), ∀ y ∈ C_seq k, y ∈ localUnstableSet f (rad k) x := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [Finset.mem_singleton.mp hy]
      dsimp only [rad]
      rw [pow_zero, sub_self, zero_mul]
      exact mem_localUnstableSet_self le_rfl x
    | succ k ih =>
      intro y hy
      have hrad_succ : rad (k + 1) = rad k + η k := by dsimp only [rad, η]; ring
      rcases Finset.mem_union.mp hy with hyk | hyimg
      · exact localUnstableSet_mono (by linarith [hη_pos k]) x (ih y hyk)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hyimg
        rw [hrad_succ]
        exact mem_localUnstableSet_add (ih w hw) (hchild_mem k w)
  have hC_sub_ε : ∀ (k : ℕ), {y : X | y ∈ C_seq k} ⊆ localUnstableSet f ε x := by
    intro k y hy
    have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    have hrad_le : rad k ≤ ε := by dsimp only [rad]; nlinarith
    exact localUnstableSet_mono hrad_le x (hC_rad k y (Set.mem_ofPred.mp hy))
  let U : Set X := ⋃ k : ℕ, {y : X | y ∈ C_seq k}
  have hU_pre : Preperfect U := by
    refine preperfect_iff_nhds.mpr fun y hy V hV ↦ ?_
    obtain ⟨k, hyk⟩ := mem_iUnion.mp hy
    have hyk_fin : y ∈ C_seq k := Set.mem_ofPred.mp hyk
    obtain ⟨δ, hδ_pos, hballV⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos (half_pos hε))
      (by norm_num : (1 / 2 : ℝ) < 1)
    let N : ℕ := max k M
    have hyN : y ∈ C_seq N := hC_mono (le_max_left k M) hyk_fin
    have hchild_U : child N y ∈ U := mem_iUnion.mpr
      ⟨N + 1, Set.mem_ofPred.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyN))⟩
    have hηN_lt : η N < δ := by
      have hpow_le : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ M :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num)
          ((le_max_right k M).trans (Nat.le_succ N))
      have hmul_lt : (1 / 2 : ℝ) ^ M * (ε / 2) < δ := (lt_div_iff₀ (half_pos hε)).mp hM
      exact (mul_le_mul_of_nonneg_right hpow_le (half_pos hε).le).trans_lt hmul_lt
    have hchild_V : child N y ∈ V := hballV <| Metric.mem_ball.mpr <|
      (dist_le_of_mem_localUnstableSet (hchild_mem N y)).trans_lt hηN_lt
    exact ⟨child N y, ⟨hchild_V, hchild_U⟩, hchild_ne N y⟩
  refine ⟨closure U, isClosed_closure.isCompact, hU_pre.perfect_closure,
    subset_closure (mem_iUnion.mpr ⟨0, Set.mem_ofPred.mpr (Finset.mem_singleton_self x)⟩),
    closure_minimal (iUnion_subset hC_sub_ε) (isClosed_localUnstableSet f ε x)⟩

/-- On a perfect compact metric space `X`, if `(⇑f)^[n]` is equicontinuous, then for every `ε > 0`
and `x : X` there exists a compact perfect subset `C ⊆ localStableSet f ε x` with `x ∈ C`. -/
theorem exists_compact_perfect_localStableSet_of_equicontinuous
    {X : Type*} [MetricSpace X] [CompactSpace X] [PerfectSpace X] {f : X ≃ₜ X}
    (heq : Equicontinuous (fun n : ℕ ↦ (⇑f)^[n])) {ε : ℝ} (hε : 0 < ε) (x : X) :
    ∃ C : Set X, IsCompact C ∧ Perfect C ∧ x ∈ C ∧ C ⊆ localStableSet f ε x := by
  obtain ⟨δ, hδ_pos, hball⟩ :=
    equicontinuous_iterate_iff_ball_subset_forwardLocalStableSet.mp heq ε hε
  have hsub : Metric.ball x δ ⊆ localStableSet f ε x := by
    simpa only [forwardLocalStableSet_homeomorph] using hball x
  exact ⟨closure (Metric.ball x δ), isClosed_closure.isCompact,
    Metric.isOpen_ball.perfect_closure, subset_closure (Metric.mem_ball_self hδ_pos),
    closure_minimal hsub (isClosed_localStableSet f ε x)⟩

end PlaquePerfectHelpers

/-! ### 2. Shadowing and sensitivity (`\label{teoremaACT}`, Theorem 2.4) -/

section ShadowingAndSensitivity

/-- If a homeomorphism `f : X ≃ₜ X` of a compact metric space `X` has two-sided shadowing and is
sensitive with constant `ε > 0`, then for every `x : X` there exists a compact perfect subset
`C ⊆ localUnstableSet f ε x` with `x ∈ C`. -/
theorem HasTwoSidedShadowing.exists_compact_perfect_localUnstableSet_of_isSensitiveWith
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hshad : HasTwoSidedShadowing f) {ε : ℝ} (hsens : IsSensitiveWith (⇑f) ε) (x : X) :
    ∃ C : Set X, IsCompact C ∧ Perfect C ∧ x ∈ C ∧ C ⊆ localUnstableSet f ε x := by
  have hε : 0 < ε := hsens.pos
  refine exists_compact_perfect_localUnstableSet_of_forall_pos_exists_ne hε
    (fun y η hη_pos _ ↦ ?_) x
  let η' : ℝ := min (η / 2) (ε / 3)
  have hη'_pos : 0 < η' := lt_min (half_pos hη_pos) (by positivity)
  have hη'_le_η2 : η' ≤ η / 2 := min_le_left _ _
  have hη'_le_ε3 : η' ≤ ε / 3 := min_le_right _ _
  obtain ⟨δ, hδ_pos, hδ_shad⟩ := hasTwoSidedShadowing_iff.mp hshad η' hη'_pos
  let r : ℝ := min (δ / 2) (η / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hη_pos)
  obtain ⟨w, hwy, N, hfN⟩ := (isSensitiveWith_iff.mp hsens).2 y r hr_pos
  let ξ : ℤ → X := fun n ↦ if n < 0 then (f ^ n) y else (f ^ n) w
  have hξ_po : IsTwoSidedPseudoOrbit f δ ξ := by
    rw [isTwoSidedPseudoOrbit_iff]
    refine ⟨hδ_pos, fun n ↦ ?_⟩
    by_cases hn1 : n + 1 < 0
    · have hn0 : n < 0 := by omega
      dsimp only [ξ]
      rw [ite_eq_left hn0, ite_eq_left hn1, add_comm n 1, homeomorph_zpow_add_apply, zpow_one,
        dist_self]
      exact hδ_pos
    · by_cases hn0 : n < 0
      · obtain rfl : n = -1 := by omega
        dsimp only [ξ]
        rw [ite_eq_left (by omega), ite_eq_right (by omega)]
        simp only [neg_add_cancel, zpow_zero, Homeomorph.one_apply]
        rw [show (f ^ (-1 : ℤ)) y = f.symm y by rw [← homeomorph_symm_zpow_apply, zpow_one],
          f.apply_symm_apply, dist_comm]
        exact (hwy.trans_le (min_le_left _ _)).trans (half_lt_self hδ_pos)
      · dsimp only [ξ]
        rw [ite_eq_right hn0, ite_eq_right hn1, add_comm n 1, homeomorph_zpow_add_apply, zpow_one,
          dist_self]
        exact hδ_pos
  obtain ⟨z, hz_shad⟩ := hδ_shad ξ hξ_po
  have hz : ∀ n : ℤ, dist ((f ^ n) z) (ξ n) < η' := (twoSidedShadows_iff.mp hz_shad).2
  refine ⟨z, ?_, ?_⟩
  · rw [mem_localUnstableSet_iff]
    rintro (_ | m)
    · simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply]
      have hz0 : dist z w < η' := by
        simpa only [ξ, lt_irrefl, ite_false, zpow_zero, Homeomorph.one_apply] using hz 0
      have hwy_η2 : dist w y < η / 2 := hwy.trans_le (min_le_right _ _)
      linarith [dist_triangle y w z, dist_comm y w, dist_comm w z]
    · have hneg : -((m + 1 : ℕ) : ℤ) < 0 := by omega
      have hzm := hz (-((m + 1 : ℕ) : ℤ))
      dsimp only [ξ] at hzm
      rw [ite_eq_left hneg, dist_comm] at hzm
      linarith [half_le_self hη_pos.le]
  · intro hzy
    subst hzy
    have hN : dist ((⇑f)^[N] z) ((⇑f)^[N] w) < η' := by
      have hzN := hz (N : ℤ)
      dsimp only [ξ] at hzN
      rw [ite_eq_right (by omega : ¬ ((N : ℤ) < 0)), homeomorph_zpow_natCast_eq_iterate,
        homeomorph_zpow_natCast_eq_iterate] at hzN
      exact hzN
    linarith

/-- If a homeomorphism `f : X ≃ₜ X` of a compact metric space `X` has two-sided shadowing and
`f.symm` is sensitive with constant `ε > 0`, then for every `x : X` there exists a compact perfect
subset `C ⊆ localStableSet f ε x` with `x ∈ C`. -/
theorem HasTwoSidedShadowing.exists_compact_perfect_localStableSet_of_isSensitiveWith_symm
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hshad : HasTwoSidedShadowing f) {ε : ℝ} (hsens : IsSensitiveWith (⇑f.symm) ε) (x : X) :
    ∃ C : Set X, IsCompact C ∧ Perfect C ∧ x ∈ C ∧ C ⊆ localStableSet f ε x := by
  simpa only [localUnstableSet_eq_localStableSet_symm, Homeomorph.symm_symm] using
    HasTwoSidedShadowing.exists_compact_perfect_localUnstableSet_of_isSensitiveWith
      hshad.symm hsens x

end ShadowingAndSensitivity

/-! ### 3. Main Theorem A (`\label{B}`) and positive-scale / non-expansivity corollaries -/

section MainTheoremA

private lemma exists_ball_subset_of_isOpen_subset_biUnion_isClosed
    {X : Type*} [PseudoMetricSpace X] {ι : Type*} (s : Finset ι)
    {F : ι → Set X} (hF : ∀ i ∈ s, IsClosed (F i)) {U : Set X} (hU : IsOpen U)
    (hUne : U.Nonempty) (hcov : U ⊆ ⋃ i ∈ s, F i) :
    ∃ i ∈ s, ∃ p : X, ∃ r > 0, Metric.ball p r ⊆ F i := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, subset_empty_iff] at hcov
    exact absurd hcov hUne.ne_empty
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert] at hcov
    by_cases hUFa : U ⊆ F a
    · obtain ⟨p, hp⟩ := hUne
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
      exact ⟨a, Finset.mem_insert_self a s, p, r, hr, hball.trans hUFa⟩
    · obtain ⟨q, hqU, hqFa⟩ := Set.not_subset.mp hUFa
      have hU'_open : IsOpen (U \ F a) := hU.sdiff (hF a (Finset.mem_insert_self a s))
      have hU'_ne : (U \ F a).Nonempty := ⟨q, hqU, hqFa⟩
      have hU'_cov : U \ F a ⊆ ⋃ i ∈ s, F i := fun z ⟨hzU, hzFa⟩ ↦
        (hcov hzU).resolve_left hzFa
      obtain ⟨i, his, p, r, hr, hball⟩ :=
        ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) hU'_open hU'_ne hU'_cov
      exact ⟨i, Finset.mem_insert_of_mem his, p, r, hr, hball⟩

private lemma exists_ne_mem_localUnstableSet_of_hasGluingOrbit_of_isSensitiveWith
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hgl : HasGluingOrbit (⇑f)) {ε : ℝ} (hsens : IsSensitiveWith (⇑f) (2 * ε))
    (y : X) {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < ε / 2) :
    ∃ c ∈ localUnstableSet f η y, c ≠ y := by
  obtain ⟨M, _, hpair⟩ := hgl.trace_pair hη_pos
  have hex_y₁ : ∃ y₁ : X, ∀ n ∈ Finset.Icc 1 M, y₁ ∉ localStableSet f ε ((⇑f)^[n] y) := by
    by_contra! hcov_pt
    have hcov : (Set.univ : Set X) ⊆ ⋃ n ∈ Finset.Icc 1 M, localStableSet f ε ((⇑f)^[n] y) :=
      fun z _ ↦ let ⟨n, hn, hzn⟩ := hcov_pt z; mem_biUnion hn hzn
    obtain ⟨n, _, p, r, hr, hball⟩ := exists_ball_subset_of_isOpen_subset_biUnion_isClosed
      (Finset.Icc 1 M) (fun n _ ↦ isClosed_localStableSet f ε ((⇑f)^[n] y))
      isOpen_univ ⟨y, mem_univ y⟩ hcov
    have hp_mem : p ∈ localStableSet f ε ((⇑f)^[n] y) := hball (Metric.mem_ball_self hr)
    have hball_2ε : Metric.ball p r ⊆ forwardLocalStableSet (⇑f) (2 * ε) p := by
      intro q hq
      have hq_mem : q ∈ localStableSet f ε ((⇑f)^[n] y) := hball hq
      rw [mem_forwardLocalStableSet_iff]
      intro k
      have hp_k := mem_localStableSet_iff.mp hp_mem k
      have hq_k := mem_localStableSet_iff.mp hq_mem k
      rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_natCast_eq_iterate]
      linarith [dist_triangle ((f ^ (k : ℤ)) q) ((f ^ (k : ℤ)) ((⇑f)^[n] y)) ((f ^ (k : ℤ)) p),
        dist_comm ((f ^ (k : ℤ)) q) ((f ^ (k : ℤ)) ((⇑f)^[n] y))]
    exact (isSensitiveWith_iff_not_ball_subset.mp hsens).2 p r hr hball_2ε
  obtain ⟨y₁, hy₁⟩ := hex_y₁
  choose t_seq ht1 htM w_seq hw_back hw_fwd using
    fun L : ℕ ↦ hpair ((f ^ (-(L : ℤ))) y) L y₁ L
  let z_seq : ℕ → X := fun L ↦ (⇑f)^[L] (w_seq L)
  have hz_back : ∀ (L n : ℕ), n ≤ L →
      dist ((f ^ (-(n : ℤ))) y) ((f ^ (-(n : ℤ))) (z_seq L)) ≤ η := by
    intro L n hnL
    have hstep := hw_back L (L - n) (Nat.sub_le L n)
    have hlhs : (⇑f)^[L - n] (w_seq L) = (f ^ (-(n : ℤ))) (z_seq L) := by
      dsimp only [z_seq]
      rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_natCast_eq_iterate,
        ← homeomorph_zpow_add_apply]
      exact congrArg (fun m : ℤ ↦ (f ^ m) (w_seq L)) (by omega)
    have hrhs : (⇑f)^[L - n] ((f ^ (-(L : ℤ))) y) = (f ^ (-(n : ℤ))) y := by
      rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_add_apply]
      exact congrArg (fun m : ℤ ↦ (f ^ m) y) (by omega)
    rw [hlhs, hrhs, dist_comm] at hstep
    exact hstep
  have hz_fwd : ∀ (L n : ℕ), n ≤ L →
      dist ((⇑f)^[n] ((⇑f)^[t_seq L] (z_seq L))) ((⇑f)^[n] y₁) ≤ η := by
    intro L n hnL
    have hstep := hw_fwd L n hnL
    have hidx : L + t_seq L + n = (n + t_seq L) + L := by omega
    rw [hidx, Function.iterate_add_apply, Function.iterate_add_apply] at hstep
    exact hstep
  obtain ⟨⟨t, ht_mem⟩, hinf_sub⟩ := Finite.exists_infinite_fiber
    (fun L : ℕ ↦ (⟨t_seq L, Finset.mem_Icc.mpr ⟨ht1 L, htM L⟩⟩ : Finset.Icc 1 M))
  have hinf : {L : ℕ | t_seq L = t}.Infinite := by
    refine (Set.infinite_coe_iff.mp hinf_sub).mono fun L hL ↦ Set.mem_ofPred.mpr ?_
    simpa only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq] using hL
  choose next hnext_eq hnext_gt using fun B : ℕ ↦ hinf.exists_gt B
  let ψ : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next prev
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (ψ k)
  have hψ_eq : ∀ k : ℕ, t_seq (ψ k) = t := by rintro (_ | k) <;> exact hnext_eq _
  obtain ⟨c, -, χ, hχ_mono, hc_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := fun k ↦ z_seq (ψ k)) (fun _ ↦ mem_univ _)
  let φ : ℕ → ℕ := ψ ∘ χ
  have hφ_mono : StrictMono φ := hψ_mono.comp hχ_mono
  have hφ_eq : ∀ j : ℕ, t_seq (φ j) = t := fun j ↦ hψ_eq (χ j)
  have hc_unstable : c ∈ localUnstableSet f η y := by
    rw [mem_localUnstableSet_iff]
    intro n
    have hcont : Continuous fun x : X ↦ dist ((f ^ (-(n : ℤ))) y) ((f ^ (-(n : ℤ))) x) :=
      continuous_const.dist (f ^ (-(n : ℤ))).continuous
    refine le_of_tendsto (hcont.continuousAt.tendsto.comp hc_tend) ?_
    filter_upwards [eventually_ge_atTop n] with j hj
    exact hz_back (φ j) n (hj.trans (hφ_mono.id_le j))
  have hc_stable : y₁ ∈ localStableSet f η ((⇑f)^[t] c) := by
    rw [← forwardLocalStableSet_homeomorph, mem_forwardLocalStableSet_iff]
    intro n
    have hcont : Continuous fun x : X ↦ dist ((⇑f)^[n] y₁) ((⇑f)^[n] ((⇑f)^[t] x)) :=
      continuous_const.dist ((f.continuous.iterate n).comp (f.continuous.iterate t))
    refine le_of_tendsto (hcont.continuousAt.tendsto.comp hc_tend) ?_
    filter_upwards [eventually_ge_atTop n] with j hj
    dsimp only [Function.comp_apply]
    rw [dist_comm, ← hφ_eq j]
    exact hz_fwd (φ j) n (hj.trans (hφ_mono.id_le j))
  refine ⟨c, hc_unstable, ?_⟩
  intro hcy
  subst hcy
  exact hy₁ t ht_mem (localStableSet_mono (by linarith : η ≤ ε) _ hc_stable)

private lemma isSensitive_symm_of_hasGluingOrbit {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {f : X ≃ₜ X} (hgl : HasGluingOrbit (⇑f)) (hsens : IsSensitive (⇑f)) :
    IsSensitive (⇑f.symm) := by
  rcases hgl.symm.minimal_and_equicontinuous_or_isSensitive f.symm.continuous with
    ⟨_, heq_symm⟩ | hsens_symm
  · have hrig : IsUniformlyRigid (⇑f) :=
      ((hgl.symm.equicontinuous_iff_isUniformlyRigid f.symm.continuous).mp heq_symm).symm
    have heq : Equicontinuous (fun n : ℕ ↦ (⇑f)^[n]) :=
      (hgl.equicontinuous_iff_isUniformlyRigid f.continuous).mpr hrig
    exact absurd hsens (not_isSensitive_of_equicontinuous heq)
  · exact hsens_symm

/-- Antunes–Carvalho–Cordeiro–Cueto local plaque theorem: if `f : X ≃ₜ X` is a homeomorphism of an
infinite compact metric space `X` satisfying `Dynamics.HasGluingOrbit`, then there exists `ε₀ > 0`
such that for every `ε ∈ (0, ε₀)` and every `x : X` there exist compact perfect subsets
`C ⊆ localStableSet f ε x` (`x ∈ C`) and `D ⊆ localUnstableSet f ε x` (`x ∈ D`). -/
theorem HasGluingOrbit.exists_pos_forall_lt_exists_compact_perfect_localStable_and_unstable
    {X : Type*} [MetricSpace X] [CompactSpace X] [Infinite X] {f : X ≃ₜ X}
    (hgl : HasGluingOrbit (⇑f)) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ x : X,
      (∃ C : Set X, IsCompact C ∧ Perfect C ∧ x ∈ C ∧ C ⊆ localStableSet f ε x) ∧
      (∃ D : Set X, IsCompact D ∧ Perfect D ∧ x ∈ D ∧ D ⊆ localUnstableSet f ε x) := by
  have _ : Nonempty X := inferInstance
  have _ : PerfectSpace X := by
    rcases hgl.perfectSpace_or_isSinglePeriodicOrbit with hperf | hper
    · exact hperf
    · exact absurd hper.finite (not_finite_iff_infinite.mpr ‹Infinite X›)
  rcases hgl.minimal_and_equicontinuous_or_isSensitive f.continuous with ⟨_, heq⟩ | hsens
  · have hrig : IsUniformlyRigid (⇑f) :=
      (hgl.equicontinuous_iff_isUniformlyRigid f.continuous).mp heq
    have heq_symm : Equicontinuous (fun n : ℕ ↦ (⇑f.symm)^[n]) :=
      (hgl.symm.equicontinuous_iff_isUniformlyRigid f.symm.continuous).mpr hrig.symm
    refine ⟨1, zero_lt_one, fun ε hε_pos _ x ↦ ⟨?_, ?_⟩⟩
    · exact exists_compact_perfect_localStableSet_of_equicontinuous heq hε_pos x
    · simpa only [← localUnstableSet_eq_localStableSet_symm] using
        exists_compact_perfect_localStableSet_of_equicontinuous heq_symm hε_pos x
  · have hsens_symm : IsSensitive (⇑f.symm) := isSensitive_symm_of_hasGluingOrbit hgl hsens
    obtain ⟨ε_u, hsens_u⟩ := isSensitive_iff.mp hsens
    obtain ⟨ε_s, hsens_s⟩ := isSensitive_iff.mp hsens_symm
    let ε₀ : ℝ := min ε_u ε_s / 2
    have hε₀_pos : 0 < ε₀ := half_pos (lt_min hsens_u.pos hsens_s.pos)
    refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_lt x ↦ ?_⟩
    have h2ε_pos : 0 < 2 * ε := by positivity
    have h2ε_u : 2 * ε ≤ ε_u := by
      have hε_u : ε < ε_u / 2 :=
        hε_lt.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      linarith
    have h2ε_s : 2 * ε ≤ ε_s := by
      have hε_s : ε < ε_s / 2 :=
        hε_lt.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      linarith
    have hfu : IsSensitiveWith (⇑f) (2 * ε) := hsens_u.mono h2ε_pos h2ε_u
    have hfs : IsSensitiveWith (⇑f.symm) (2 * ε) := hsens_s.mono h2ε_pos h2ε_s
    refine ⟨?_, ?_⟩
    · simpa only [localUnstableSet_eq_localStableSet_symm, Homeomorph.symm_symm] using
        exists_compact_perfect_localUnstableSet_of_forall_pos_exists_ne hε_pos
          (fun y _ hη_pos hη_lt ↦
            exists_ne_mem_localUnstableSet_of_hasGluingOrbit_of_isSensitiveWith
              hgl.symm hfs y hη_pos hη_lt) x
    · exact exists_compact_perfect_localUnstableSet_of_forall_pos_exists_ne hε_pos
        (fun y _ hη_pos hη_lt ↦
          exists_ne_mem_localUnstableSet_of_hasGluingOrbit_of_isSensitiveWith
            hgl hfu y hη_pos hη_lt) x

/-- On an infinite compact metric space `X`, a homeomorphism `f : X ≃ₜ X` satisfying
`Dynamics.HasGluingOrbit` admits compact perfect subsets containing `x` inside both
`localStableSet f ε x` and `localUnstableSet f ε x` for every `ε > 0` and `x : X`. -/
theorem HasGluingOrbit.forall_pos_exists_compact_perfect_localStable_and_unstable
    {X : Type*} [MetricSpace X] [CompactSpace X] [Infinite X] {f : X ≃ₜ X}
    (hgl : HasGluingOrbit (⇑f)) {ε : ℝ} (hε : 0 < ε) (x : X) :
    (∃ C : Set X, IsCompact C ∧ Perfect C ∧ x ∈ C ∧ C ⊆ localStableSet f ε x) ∧
    (∃ D : Set X, IsCompact D ∧ Perfect D ∧ x ∈ D ∧ D ⊆ localUnstableSet f ε x) := by
  obtain ⟨ε₀, hε₀_pos, hall⟩ :=
    HasGluingOrbit.exists_pos_forall_lt_exists_compact_perfect_localStable_and_unstable hgl
  let ε' : ℝ := min (ε / 2) (ε₀ / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hε₀_pos)
  have hε'_lt : ε' < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀_pos)
  have hε'_le : ε' ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
  obtain ⟨⟨C, hC_comp, hC_perf, hxC, hC_sub⟩, ⟨D, hD_comp, hD_perf, hxD, hD_sub⟩⟩ :=
    hall ε' hε'_pos hε'_lt x
  exact ⟨⟨C, hC_comp, hC_perf, hxC, hC_sub.trans (localStableSet_mono hε'_le x)⟩,
    ⟨D, hD_comp, hD_perf, hxD, hD_sub.trans (localUnstableSet_mono hε'_le x)⟩⟩

/-- On an infinite compact metric space `X`, no homeomorphism `f : X ≃ₜ X` satisfying
`Dynamics.HasGluingOrbit` is positively countably expansive. -/
theorem HasGluingOrbit.not_isPositivelyCountablyExpansive_of_infinite
    {X : Type*} [MetricSpace X] [CompactSpace X] [Infinite X] {f : X ≃ₜ X}
    (hgl : HasGluingOrbit (⇑f)) :
    ¬ IsPositivelyCountablyExpansive f := by
  intro hexp
  obtain ⟨ε, hε⟩ := isPositivelyCountablyExpansive_iff.mp hexp
  obtain ⟨hε_pos, hcnt⟩ := isPositivelyCountablyExpansiveWith_iff.mp hε
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨⟨C, _, hC_perf, hxC, hC_sub⟩, _⟩ :=
    HasGluingOrbit.forall_pos_exists_compact_perfect_localStable_and_unstable hgl hε_pos x
  exact not_countable_of_perfect_nonempty hC_perf ⟨x, hxC⟩ ((hcnt x).mono hC_sub)

/-- On an infinite compact metric space `X`, if `f : X ≃ₜ X` satisfies `Dynamics.HasGluingOrbit`,
then `f.symm` is not positively countably expansive. -/
theorem HasGluingOrbit.not_isPositivelyCountablyExpansive_symm_of_infinite
    {X : Type*} [MetricSpace X] [CompactSpace X] [Infinite X] {f : X ≃ₜ X}
    (hgl : HasGluingOrbit (⇑f)) :
    ¬ IsPositivelyCountablyExpansive f.symm :=
  HasGluingOrbit.not_isPositivelyCountablyExpansive_of_infinite hgl.symm

end MainTheoremA

/-! ### 4. Positively countably expansive homeomorphisms (Corollary 2.18 & Theorem 2.6) -/

section PositivelyCountablyExpansive

namespace IsPositivelyCountablyExpansive

/-- Every compact metric space carrying a positively countably expansive homeomorphism with the
gluing-orbit property is finite (holding unconditionally, including when `X` is empty). -/
theorem finite_of_hasGluingOrbit
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hexp : IsPositivelyCountablyExpansive f) (hgl : HasGluingOrbit (⇑f)) :
    Finite X := by
  by_contra hinf
  have _ : Infinite X := not_finite_iff_infinite.mp hinf
  exact HasGluingOrbit.not_isPositivelyCountablyExpansive_of_infinite hgl hexp

/-- Every compact metric space carrying a positively countably expansive homeomorphism with the
gluing-orbit property is countable. -/
theorem countable_of_hasGluingOrbit
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hexp : IsPositivelyCountablyExpansive f) (hgl : HasGluingOrbit (⇑f)) :
    Countable X := by
  have _ : Finite X := hexp.finite_of_hasGluingOrbit hgl
  exact Finite.to_countable

/-- On any nonempty compact metric space `X`, every positively countably expansive homeomorphism
`f : X ≃ₜ X` satisfying `Dynamics.HasGluingOrbit` consists of a single periodic orbit
(`Dynamics.IsSinglePeriodicOrbit (⇑f)`). -/
theorem isSinglePeriodicOrbit_of_hasGluingOrbit
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] {f : X ≃ₜ X}
    (hexp : IsPositivelyCountablyExpansive f) (hgl : HasGluingOrbit (⇑f)) :
    IsSinglePeriodicOrbit (⇑f) := by
  have _ : Countable X := hexp.countable_of_hasGluingOrbit hgl
  rcases hgl.perfectSpace_or_isSinglePeriodicOrbit with hperf | hper
  · exact absurd (Set.to_countable (Set.univ : Set X))
      (not_countable_of_perfect_nonempty (PerfectSpace.univ_perfect X) Set.univ_nonempty)
  · exact hper

/-- If a positively countably expansive homeomorphism `f : X ≃ₜ X` on a compact metric space `X`
is topologically transitive and satisfies two-sided shadowing, then `X` is countable. -/
theorem countable_of_isTopologicallyTransitive_of_hasTwoSidedShadowing
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hexp : IsPositivelyCountablyExpansive f) (htrans : IsTopologicallyTransitive (⇑f))
    (hshad : HasTwoSidedShadowing f) :
    Countable X :=
  hexp.countable_of_hasGluingOrbit (hshad.hasGluingOrbit htrans)

/-- If a positively countably expansive homeomorphism `f : X ≃ₜ X` on a compact metric space `X`
satisfies `Dynamics.HasLShadowing`, then its nonwandering set `nonwanderingSet (⇑f)` is finite. -/
theorem finite_nonwanderingSet_of_hasLShadowing
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hexp : IsPositivelyCountablyExpansive f) (hL : HasLShadowing f) :
    (nonwanderingSet (⇑f)).Finite := by
  obtain ⟨S, hnw, hgl⟩ := hL.exists_finset_subsystemSpace_nonwanderingSet
  rw [hnw]
  exact S.finite_toSet.biUnion fun Y hY ↦
    Set.finite_coe_iff.mp ((hexp.restrictHomeomorph Y).finite_of_hasGluingOrbit (hgl Y hY))

/-- If a positively countably expansive homeomorphism `f : X ≃ₜ X` on a compact metric space `X`
satisfies `Dynamics.HasLShadowing`, then `X` is countable. -/
theorem countable_of_hasLShadowing
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hexp : IsPositivelyCountablyExpansive f) (hL : HasLShadowing f) :
    Countable X := by
  have hfin : (nonwanderingSet (⇑f)).Finite := hexp.finite_nonwanderingSet_of_hasLShadowing hL
  have hcov : (Set.univ : Set X) ⊆ ⋃ z ∈ nonwanderingSet (⇑f), stableSet f z := fun x _ ↦
    let ⟨z, hz, hx⟩ := exists_mem_nonwanderingSet_and_mem_stableSet_of_finite hfin x
    mem_biUnion hz hx
  exact Set.countable_univ_iff.mp
    ((hfin.countable.biUnion fun z _ ↦ hexp.countable_stableSet z).mono hcov)

/-- Antunes–Carvalho–Tacuri countability theorem: if a positively countably expansive
homeomorphism `f : X ≃ₜ X` on a compact metric space `X` either is topologically transitive with
two-sided shadowing or satisfies `Dynamics.HasLShadowing`, then `X` is countable. -/
theorem countable_of_trans_shadowing_or_hasLShadowing
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hexp : IsPositivelyCountablyExpansive f)
    (h : (IsTopologicallyTransitive (⇑f) ∧ HasTwoSidedShadowing f) ∨ HasLShadowing f) :
    Countable X :=
  h.elim (fun ⟨htrans, hshad⟩ ↦
    hexp.countable_of_isTopologicallyTransitive_of_hasTwoSidedShadowing htrans hshad)
    hexp.countable_of_hasLShadowing

end IsPositivelyCountablyExpansive

end PositivelyCountablyExpansive

/-! ### 5. Source discrepancy counterexamples -/

section ErrataCounterexamples

/-- On `Empty`, `id` is continuous on a compact metric space and satisfies `HasGluingOrbit`,
`IsMinimalMap`, `Equicontinuous`, and `IsUniformlyRigid`, whereas `coverEntropy id Set.univ = ⊥` is
nonzero, confirming that `[Nonempty X]` in `HasGluingOrbit.zero_entropy_tfae` is sharp. -/
theorem empty_counterexample_sun_zero_entropy_tfae :
    CompactSpace Empty ∧
      Continuous (id : Empty → Empty) ∧
      HasGluingOrbit (id : Empty → Empty) ∧
      IsMinimalMap (id : Empty → Empty) ∧
      Equicontinuous (fun n : ℕ ↦ (id : Empty → Empty)^[n]) ∧
      IsUniformlyRigid (id : Empty → Empty) ∧
      Dynamics.coverEntropy (id : Empty → Empty) Set.univ = ⊥ ∧
      Dynamics.coverEntropy (id : Empty → Empty) Set.univ ≠ 0 := by
  have huniv : (Set.univ : Set Empty) = ∅ := Set.univ_eq_empty_iff.mpr inferInstance
  have hent : Dynamics.coverEntropy (id : Empty → Empty) Set.univ = ⊥ := by
    rw [huniv, coverEntropy_empty]
  exact ⟨inferInstance, continuous_id,
    hasGluingOrbit_iff.mpr fun _ _ ↦ ⟨1, zero_lt_one, fun C ↦ Empty.elim (C 0).1⟩,
    isMinimalMap_iff.mpr fun x ↦ Empty.elim x,
    fun x ↦ Empty.elim x,
    isUniformlyRigid_of_iterate_eq_id le_rfl fun x ↦ Empty.elim x,
    hent,
    hent ▸ EReal.bot_ne_zero⟩

/-- On `Empty`, `Homeomorph.refl Empty` satisfies `CompactSpace`, `IsPositivelyCountablyExpansive`,
and `HasGluingOrbit`, yet `¬ IsSinglePeriodicOrbit ⇑(Homeomorph.refl Empty)`, confirming that
`[Nonempty X]` in `IsPositivelyCountablyExpansive.isSinglePeriodicOrbit_of_hasGluingOrbit` is
sharp. -/
theorem empty_counterexample_isSinglePeriodicOrbit_of_hasGluingOrbit :
    CompactSpace Empty ∧
      IsPositivelyCountablyExpansive (Homeomorph.refl Empty) ∧
      HasGluingOrbit ⇑(Homeomorph.refl Empty) ∧
      ¬ IsSinglePeriodicOrbit ⇑(Homeomorph.refl Empty) :=
  ⟨inferInstance,
    isPositivelyCountablyExpansive_iff.mpr
      ⟨1, isPositivelyCountablyExpansiveWith_iff.mpr ⟨zero_lt_one, fun x ↦ Empty.elim x⟩⟩,
    hasGluingOrbit_iff.mpr fun _ _ ↦ ⟨1, zero_lt_one, fun C ↦ Empty.elim (C 0).1⟩,
    fun h ↦ let ⟨x, _⟩ := isSinglePeriodicOrbit_iff.mp h; Empty.elim x⟩

/-- On `ℤ → Bool` equipped with `twoSidedShiftMetricSpace Bool`, `twoSidedShift Bool` is
continuous, not uniformly rigid, and has a transitive point `p`, yet at `m = 0` no `γ > 0` and
`τ : ℕ` satisfy `γ < dist (f^[τ] p) (f^[τ] (f^[0] p))`, confirming `1 ≤ m` in
`exists_pos_dist_iterate_gt_of_not_isUniformlyRigid`. -/
theorem zero_step_counterexample_sun_separation :
    let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
    Continuous ⇑(twoSidedShift Bool) ∧
      ¬ IsUniformlyRigid ⇑(twoSidedShift Bool) ∧
      ∃ p : ℤ → Bool, IsTransitivePoint ⇑(twoSidedShift Bool) p ∧
        ¬ ∃ γ > 0, ∃ τ : ℕ,
          γ < dist ((⇑(twoSidedShift Bool))^[τ] p)
            ((⇑(twoSidedShift Bool))^[τ] ((⇑(twoSidedShift Bool))^[0] p)) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
  have htr : IsTopologicallyTransitive ⇑(twoSidedShift Bool) :=
    hasGluingOrbit_twoSidedShift_bool.isTopologicallyTransitive
  obtain ⟨p, hp⟩ :=
    isPointTransitive_iff.mp (isTopologicallyTransitive_iff_isPointTransitive.mp htr)
  refine ⟨(twoSidedShift Bool).continuous, pos_coverEntropy_and_isSensitive_twoSidedShift_bool.2.2,
    p, hp, ?_⟩
  rintro ⟨γ, hγ, τ, hlt⟩
  simp only [Function.iterate_zero_apply, dist_self] at hlt
  exact (hγ.trans hlt).false

/-- There exists a compact metric space `X` and a (discontinuous) map `f : X → X` that is
topologically transitive and not uniformly rigid yet not sensitive, confirming that `Continuous f`
in `IsTopologicallyTransitive.isSensitive_of_not_isUniformlyRigid` cannot be omitted. -/
theorem discontinuous_counterexample_transitive_non_rigid_not_isSensitive :
    ∃ (X : Type) (_ : MetricSpace X), CompactSpace X ∧
      ∃ f : X → X, IsTopologicallyTransitive f ∧ ¬ IsUniformlyRigid f ∧ ¬ IsSensitive f := by
  classical
  let _ : MetricSpace (ZMod 2) := zmodDiscreteMetricSpace 2
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
  have _ : PerfectSpace (ℤ → Bool) :=
    hasGluingOrbit_twoSidedShift_bool.perfectSpace_or_isSinglePeriodicOrbit.resolve_right
      fun hper ↦ not_finite_iff_infinite.mpr (inferInstance : Infinite (ℤ → Bool)) hper.finite
  let z₀ : ℤ → Bool := fun _ ↦ false
  let S : Set (ZMod 2 × (ℤ → Bool)) := {(0, z₀)} ∪ ({1} ×ˢ Set.univ)
  have hS_closed : IsClosed S := isClosed_singleton.union (isClosed_singleton.prod isClosed_univ)
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp hS_closed.isCompact
  let a₀ : S := ⟨(0, z₀), Or.inl rfl⟩
  let ι : (ℤ → Bool) → S := fun y ↦ ⟨(1, y), Or.inr ⟨mem_singleton 1, mem_univ y⟩⟩
  have hι_cont : Continuous ι := (continuous_const.prodMk continuous_id).subtype_mk _
  let d₀ : ℝ := dist (1 : ZMod 2) 0
  have hd₀ : 0 < d₀ := dist_pos.mpr one_ne_zero
  have hw_cases : ∀ w : S, w = a₀ ∨ (w = ι w.1.2 ∧ d₀ ≤ dist w a₀) := fun w ↦ by
    rcases w.2 with hw0 | ⟨hw1, -⟩
    · exact Or.inl (Subtype.ext (mem_singleton_iff.mp hw0))
    · have hw1' : w.1.1 = 1 := mem_singleton_iff.mp hw1
      refine Or.inr ⟨Subtype.ext (Prod.ext hw1' rfl), ?_⟩
      rw [Subtype.dist_eq, Prod.dist_eq, hw1']
      exact le_max_left _ _
  have hι_ne : ∀ y : ℤ → Bool, ι y ≠ a₀ :=
    fun y h ↦ one_ne_zero (congrArg (fun w : S ↦ w.1.1) h)
  let σ : (ℤ → Bool) → (ℤ → Bool) := ⇑(twoSidedShift Bool)
  obtain ⟨p, hp⟩ := isPointTransitive_iff.mp
    (isTopologicallyTransitive_iff_isPointTransitive.mp
      hasGluingOrbit_twoSidedShift_bool.isTopologicallyTransitive)
  let O : Set (ℤ → Bool) := Set.range fun k : ℕ ↦ σ^[k] p
  let f : S → S := fun w ↦ if w = a₀ then ι p else if w.1.2 ∈ O then ι (σ w.1.2) else a₀
  have hf_iter : ∀ k : ℕ, f^[k + 1] a₀ = ι (σ^[k] p) := by
    intro k
    induction k with
    | zero =>
      dsimp only [Function.iterate_one, Function.iterate_zero_apply, f]
      exact ite_eq_left rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [f]
      rw [ite_eq_right (hι_ne _), ← Function.iterate_succ_apply' σ k p]
      exact ite_eq_left (mem_range_self k)
  have ha₀_hit : ∀ W : Set S, IsOpen W → W.Nonempty → ∃ m : ℕ, f^[m] a₀ ∈ W := by
    intro W hW ⟨w, hwW⟩
    rcases hw_cases w with rfl | ⟨hw_eq, -⟩
    · exact ⟨0, hwW⟩
    · obtain ⟨_, hkW, ⟨k, rfl⟩⟩ := (isTransitivePoint_iff.mp hp).inter_open_nonempty
        (ι ⁻¹' W) (hW.preimage hι_cont) ⟨w.1.2, by simpa only [mem_preimage, ← hw_eq] using hwW⟩
      exact ⟨k + 1, by rw [hf_iter k]; exact hkW⟩
  refine ⟨S, inferInstance, inferInstance, f, isTopologicallyTransitive_iff.mpr ?_, ?_, ?_⟩
  · intro U V hU ⟨u, huU⟩ hV hVne
    obtain ⟨m, hmV⟩ := ha₀_hit V hV hVne
    by_cases ha₀U : a₀ ∈ U
    · exact ⟨m, f^[m] a₀, ⟨a₀, ha₀U, rfl⟩, hmV⟩
    · have hu_eq : u = ι u.1.2 := ((hw_cases u).resolve_left fun h ↦ ha₀U (h ▸ huU)).1
      obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp (hU.preimage hι_cont) u.1.2
        (by simpa only [mem_preimage, ← hu_eq] using huU)
      let K : Set (ℤ → Bool) := closure (Metric.ball u.1.2 (r / 2))
      have hK_ne : K.Nonempty := ⟨u.1.2, subset_closure (Metric.mem_ball_self (half_pos hr_pos))⟩
      have hK_uncount : ¬ K.Countable :=
        not_countable_of_perfect_nonempty Metric.isOpen_ball.perfect_closure hK_ne
      have hK_not_sub : ¬ K ⊆ O := fun hsub ↦ hK_uncount ((Set.countable_range _).mono hsub)
      obtain ⟨y, hyK, hyO⟩ := Set.not_subset.mp hK_not_sub
      have hyU : ι y ∈ U := hrU (Metric.closedBall_subset_ball (half_lt_self hr_pos)
        (Metric.closure_ball_subset_closedBall hyK))
      have hfy : f (ι y) = a₀ := by
        dsimp only [f]
        rw [ite_eq_right (hι_ne y)]
        exact ite_eq_right hyO
      refine ⟨m + 1, f^[m + 1] (ι y), ⟨ι y, hyU, rfl⟩, ?_⟩
      rwa [Function.iterate_succ_apply, hfy]
  · intro hrig
    obtain ⟨m, hm1, hdist⟩ :=
      isUniformlyRigid_iff_forall_pos_exists_pos_iterate.mp hrig (d₀ / 2) (half_pos hd₀)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have h1 : dist (ι (σ^[k] p)) a₀ ≤ d₀ / 2 := by simpa only [hf_iter k] using hdist a₀
    have h2 : d₀ ≤ dist (ι (σ^[k] p)) a₀ :=
      ((hw_cases (ι (σ^[k] p))).resolve_left (hι_ne _)).2
    linarith
  · rintro ⟨ε, hε_pos, hsens⟩
    obtain ⟨w, hw_lt, n, hfn⟩ := hsens a₀ (d₀ / 2) (half_pos hd₀)
    rcases hw_cases w with rfl | ⟨-, hw_ge⟩
    · rw [dist_self] at hfn; linarith
    · linarith

end ErrataCounterexamples

/-! ### 6. Concrete intended-domain non-vacuity witnesses -/

section ConcreteWitnesses

/-- Joint non-vacuity witness on the infinite compact metric space `ℤ → Bool` equipped with
`twoSidedShiftMetricSpace Bool`: `twoSidedShift Bool` satisfies `HasGluingOrbit` and
`HasTwoSidedShadowing`, is sensitive along with its inverse, is not positively countably expansive
(nor is its inverse), and admits uncountable compact perfect subsets containing `x` inside every
positive-scale local stable and unstable plaque. -/
theorem localStable_and_unstable_perfect_twoSidedShift_bool :
    let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
    CompactSpace (ℤ → Bool) ∧
      Infinite (ℤ → Bool) ∧
      HasGluingOrbit ⇑(twoSidedShift Bool) ∧
      HasTwoSidedShadowing (twoSidedShift Bool) ∧
      IsSensitive ⇑(twoSidedShift Bool) ∧
      IsSensitive ⇑(twoSidedShift Bool).symm ∧
      ¬ IsPositivelyCountablyExpansive (twoSidedShift Bool) ∧
      ¬ IsPositivelyCountablyExpansive (twoSidedShift Bool).symm ∧
      ∀ ε > 0, ∀ x : ℤ → Bool,
        (∃ C : Set (ℤ → Bool), IsCompact C ∧ Perfect C ∧ x ∈ C ∧ ¬ C.Countable ∧
          C ⊆ localStableSet (twoSidedShift Bool) ε x) ∧
        (∃ D : Set (ℤ → Bool), IsCompact D ∧ Perfect D ∧ x ∈ D ∧ ¬ D.Countable ∧
          D ⊆ localUnstableSet (twoSidedShift Bool) ε x) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
  have hgl : HasGluingOrbit ⇑(twoSidedShift Bool) := hasGluingOrbit_twoSidedShift_bool
  have hsens : IsSensitive ⇑(twoSidedShift Bool) :=
    pos_coverEntropy_and_isSensitive_twoSidedShift_bool.2.1
  have hsens_symm : IsSensitive ⇑(twoSidedShift Bool).symm :=
    isSensitive_symm_of_hasGluingOrbit hgl hsens
  refine ⟨inferInstance, inferInstance, hgl, hasTwoSidedShadowing_twoSidedShift Bool,
    hsens, hsens_symm, HasGluingOrbit.not_isPositivelyCountablyExpansive_of_infinite hgl,
    HasGluingOrbit.not_isPositivelyCountablyExpansive_symm_of_infinite hgl, fun ε hε x ↦ ?_⟩
  obtain ⟨⟨C, hC_comp, hC_perf, hxC, hC_sub⟩, ⟨D, hD_comp, hD_perf, hxD, hD_sub⟩⟩ :=
    HasGluingOrbit.forall_pos_exists_compact_perfect_localStable_and_unstable hgl hε x
  exact ⟨⟨C, hC_comp, hC_perf, hxC, not_countable_of_perfect_nonempty hC_perf ⟨x, hxC⟩, hC_sub⟩,
    ⟨D, hD_comp, hD_perf, hxD, not_countable_of_perfect_nonempty hD_perf ⟨x, hxD⟩, hD_sub⟩⟩

/-- On `ZMod 3` equipped with `zmodDiscreteMetricSpace 3`, the cyclic shift
`Homeomorph.addRight (1 : ZMod 3)` satisfies two-sided shadowing. -/
theorem hasTwoSidedShadowing_addRight_one_zmod_three :
    let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
    HasTwoSidedShadowing (Homeomorph.addRight (1 : ZMod 3)) := by
  let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
  let f : ZMod 3 ≃ₜ ZMod 3 := Homeomorph.addRight (1 : ZMod 3)
  rw [hasTwoSidedShadowing_iff]
  intro ε hε
  let pairs : Finset (ZMod 3 × ZMod 3) := Finset.univ.filter fun ab ↦ ab.1 ≠ ab.2
  have hpairs_ne : pairs.Nonempty :=
    ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_ne_one⟩⟩
  let dists : Finset ℝ := pairs.image fun ab ↦ dist ab.1 ab.2
  have hdists_ne : dists.Nonempty := hpairs_ne.image _
  have hmin_pos : 0 < dists.min' hdists_ne := (dists.lt_min'_iff hdists_ne).mpr fun r hr ↦ by
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hr
    exact dist_pos.mpr (Finset.mem_filter.mp hab).2
  let δ : ℝ := dists.min' hdists_ne / 2
  have hδ_pos : 0 < δ := half_pos hmin_pos
  have heq_of_lt : ∀ a b : ZMod 3, dist a b < δ → a = b := fun a b hab ↦ by
    by_contra hne
    have hmem : dist a b ∈ dists :=
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
    dsimp only [δ] at hab
    linarith [dists.min'_le (dist a b) hmem, half_lt_self hmin_pos]
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  have hstep : ∀ n : ℤ, f (ξ n) = ξ (n + 1) :=
    fun n ↦ heq_of_lt _ _ ((isTwoSidedPseudoOrbit_iff.mp hξ).2 n)
  have horb : ∀ n : ℤ, (f ^ n) (ξ 0) = ξ n := by
    intro n
    induction n using Int.induction_on with
    | zero => simp only [zpow_zero, Homeomorph.one_apply]
    | succ k ih =>
      conv_lhs => rw [add_comm (k : ℤ) 1]
      rw [homeomorph_zpow_add_apply, zpow_one, ih, hstep (k : ℤ)]
    | pred k ih =>
      have hprev := hstep (-(k : ℤ) - 1)
      rw [sub_add_cancel] at hprev
      have hsymm : ξ (-(k : ℤ) - 1) = f.symm (ξ (-(k : ℤ))) := by
        rw [← hprev, f.symm_apply_apply]
      have hidx : (-(k : ℤ) - 1) = (-1 : ℤ) + -(k : ℤ) := by omega
      conv_lhs => rw [hidx]
      rw [homeomorph_zpow_add_apply, ← homeomorph_symm_zpow_apply, zpow_one, ih, ← hsymm]
  refine ⟨ξ 0, twoSidedShadows_iff.mpr ⟨hε, fun n ↦ ?_⟩⟩
  rw [horb n, dist_self]
  exact hε

/-- Joint non-vacuity witness on the nontrivial compact metric space `ZMod 3` equipped with
`zmodDiscreteMetricSpace 3`: `Homeomorph.addRight (1 : ZMod 3)` simultaneously satisfies
`IsPositivelyCountablyExpansive`, `HasGluingOrbit`, `IsTopologicallyTransitive`,
`HasTwoSidedShadowing`, `HasLShadowing`, `IsSinglePeriodicOrbit`, `Countable`, and `Finite`. -/
theorem positivelyCountablyExpansive_gluing_witness_zmod_three :
    let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
    CompactSpace (ZMod 3) ∧
      Nontrivial (ZMod 3) ∧
      IsPositivelyCountablyExpansive (Homeomorph.addRight (1 : ZMod 3)) ∧
      HasGluingOrbit ⇑(Homeomorph.addRight (1 : ZMod 3)) ∧
      IsTopologicallyTransitive ⇑(Homeomorph.addRight (1 : ZMod 3)) ∧
      HasTwoSidedShadowing (Homeomorph.addRight (1 : ZMod 3)) ∧
      HasLShadowing (Homeomorph.addRight (1 : ZMod 3)) ∧
      IsSinglePeriodicOrbit ⇑(Homeomorph.addRight (1 : ZMod 3)) ∧
      Countable (ZMod 3) ∧
      Finite (ZMod 3) := by
  let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
  let f : ZMod 3 ≃ₜ ZMod 3 := Homeomorph.addRight (1 : ZMod 3)
  have hexp : IsPositivelyCountablyExpansive f :=
    isPositivelyCountablyExpansive_iff.mpr
      ⟨1, isPositivelyCountablyExpansiveWith_iff.mpr ⟨zero_lt_one, fun _ ↦ Set.to_countable _⟩⟩
  have hgl : HasGluingOrbit (⇑f) := by
    change HasGluingOrbit (fun x : ZMod 3 ↦ x + 1)
    exact hasGluingOrbit_add_one_zmod_three
  exact ⟨inferInstance, inferInstance, hexp, hgl, hgl.isTopologicallyTransitive,
    hasTwoSidedShadowing_addRight_one_zmod_three,
    hasLShadowing_add_one_zmod_three,
    hexp.isSinglePeriodicOrbit_of_hasGluingOrbit hgl,
    hexp.countable_of_hasGluingOrbit hgl,
    hexp.finite_of_hasGluingOrbit hgl⟩

end ConcreteWitnesses

end Papers.arxiv_2405_17574
