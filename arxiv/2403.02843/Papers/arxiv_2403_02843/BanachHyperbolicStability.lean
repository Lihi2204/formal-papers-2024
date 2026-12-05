module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Blas M. Caraballo,
   Udayan B. Darji, Vinícius V. Fávaro, Alfred Peris, "Generalized hyperbolicity, stability and
   expansivity for operators on locally convex spaces", arXiv:2403.02843 (arXiv:2403.02843v2),
   https://arxiv.org/abs/2403.02843, DOI: https://doi.org/10.1016/j.jfa.2024.110696. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02843.Expansivity
public import Papers.arxiv_2403_02843.GeneralizedHyperbolicStability

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Hyperbolicity, Shadowing, Expansivity, and Topological Stability on Normed and Banach Spaces

This module formalizes the symmetry of two-sided operator shadowing under inversion, the
equivalence between hyperbolicity and expansivity plus shadowing for invertible operators on Banach
spaces, the equivalence between hyperbolicity and shadowing on finite-dimensional normed spaces,
and the characterizations of hyperbolicity via topological stability (with expansivity on Banach
spaces, and unconditionally on finite-dimensional normed spaces), under standard Lean axioms,
following Nilson C. Bernardes, Blas M. Caraballo, Udayan B. Darji, Vinícius V. Fávaro, and Alfred
Peris (`arXiv:2403.02843v2`).

## Main declarations

- **Inversion symmetry of two-sided shadowing**:
  `Papers.arxiv_2403_02843.HasShadowingTVS.symm`,
  `Papers.arxiv_2403_02843.hasShadowingTVS_symm_iff`.
- **Expansivity plus shadowing implies hyperbolicity (Banach characterization)**:
  `Papers.arxiv_2403_02843.isHyperbolic_of_expansive_and_shadowing_normed`,
  `Papers.arxiv_2403_02843.isHyperbolic_banach_iff_expansive_and_shadowing`,
  `Papers.arxiv_2403_02843.isHyperbolic_banach_iff_twoSidedExpansive_and_shadowing`,
  `Papers.arxiv_2403_02843.isTopologicallyStableTVS_banach_of_expansive_and_shadowing`,
  `Papers.arxiv_2403_02843.isTopologicallyStableTVS_banach_of_twoSidedExpansive_and_shadowing`.
- **Finite-dimensional shadowing and hyperbolicity**:
  `Papers.arxiv_2403_02843.isExpansiveCLM_of_hasShadowingTVS_finiteDimensional`,
  `Papers.arxiv_2403_02843.isHyperbolic_finiteDimensional_iff_hasShadowingTVS`,
  `Papers.arxiv_2403_02843.isHyperbolic_finiteDimensional_iff_hasFiniteShadowingTVS`.
- **Characterizations of hyperbolicity via topological stability (Corollaries 28 and 29)**:
  `Papers.arxiv_2403_02843.IsTopologicallyStableTVS.isHyperbolic_banach_of_isExpansiveCLM`,
  `Papers.arxiv_2403_02843.IsTopologicallyStableTVS.isHyperbolic_banach_of_isTwoSidedExpansive`,
  `Papers.arxiv_2403_02843.isHyperbolic_banach_iff_expansive_and_topologicallyStable`,
  `Papers.arxiv_2403_02843.isHyperbolic_banach_iff_twoSidedExpansive_and_topologicallyStable`,
  `Papers.arxiv_2403_02843.IsTopologicallyStableTVS.isHyperbolic_of_finiteDimensional`,
  `Papers.arxiv_2403_02843.isHyperbolic_finiteDimensional_iff_topologicallyStable`.

## Source correspondence

Corresponds to `Manuscript.tex` (Section 3, lines 1593–1619):
- Banach-space characterization of hyperbolicity via expansivity and shadowing
  (`\cite[Theorem~1]{NBerAMes21}`, lines 1593–1608):
  `HasShadowingTVS.symm`, `hasShadowingTVS_symm_iff`,
  `isHyperbolic_of_expansive_and_shadowing_normed`,
  `isHyperbolic_banach_iff_expansive_and_shadowing`,
  `isHyperbolic_banach_iff_twoSidedExpansive_and_shadowing`,
  `isTopologicallyStableTVS_banach_of_expansive_and_shadowing`,
  `isTopologicallyStableTVS_banach_of_twoSidedExpansive_and_shadowing`.
- Corollary 28 (lines 1608–1612):
  `IsTopologicallyStableTVS.isHyperbolic_banach_of_isExpansiveCLM`,
  `IsTopologicallyStableTVS.isHyperbolic_banach_of_isTwoSidedExpansive`,
  `isHyperbolic_banach_iff_expansive_and_topologicallyStable`,
  `isHyperbolic_banach_iff_twoSidedExpansive_and_topologicallyStable`.
- Finite-dimensional coincidence of shadowing, hyperbolicity, and topological stability,
  Corollary 29 (lines 1614–1619):
  `isExpansiveCLM_of_hasShadowingTVS_finiteDimensional`,
  `isHyperbolic_finiteDimensional_iff_hasShadowingTVS`,
  `isHyperbolic_finiteDimensional_iff_hasFiniteShadowingTVS`,
  `IsTopologicallyStableTVS.isHyperbolic_of_finiteDimensional`,
  `isHyperbolic_finiteDimensional_iff_topologicallyStable`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators Topology

namespace Papers.arxiv_2403_02843

/-! ### 1. Symmetry of Two-Sided Shadowing -/

section ShadowingSymmetry

private lemma cle_one_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (x : X) : (1 : X ≃L[𝕜] X) x = x := rfl

private lemma cle_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (U V : X ≃L[𝕜] X) (x : X) : (U * V) x = U (V x) := rfl

private lemma cle_apply_zpow {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (j : ℤ) (x : X) :
    T ((T ^ j) x) = (T ^ (j + 1)) x := by
  rw [add_comm j 1, zpow_add, zpow_one, cle_mul_apply]

private lemma cle_zpow_neg_natCast {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ (-(n : ℤ))) x = (T.symm ^ n) x := by
  change (T ^ (-(n : ℤ))) x = (T⁻¹ ^ n) x
  rw [zpow_neg, zpow_natCast, inv_pow]

private lemma cle_symm_pow_pow {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T.symm ^ n) ((T ^ n) x) = x := by
  change (T⁻¹ ^ n) ((T ^ n) x) = x
  rw [← cle_mul_apply, inv_pow, inv_mul_cancel, cle_one_apply]

/-- Two-sided shadowing of an invertible continuous linear operator `T : X ≃L[𝕜] X` on a
topological module with continuous negation passes to its inverse `T.symm`. -/
theorem HasShadowingTVS.symm {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousNeg X] {T : X ≃L[𝕜] X} (h : HasShadowingTVS T) :
    HasShadowingTVS T.symm := by
  rw [hasShadowingTVS_iff] at h ⊢
  intro V hV
  obtain ⟨U, hU, hshad⟩ := h V hV
  let U' : Set X := (fun w : X ↦ -T w) ⁻¹' U
  have hU' : U' ∈ 𝓝 (0 : X) :=
    (continuous_neg.comp T.continuous).continuousAt (by simpa [U'] using hU)
  refine ⟨U', hU', fun x hx ↦ ?_⟩
  let y : ℤ → X := fun j ↦ x (-j)
  have hy : ∀ j : ℤ, T (y j) - y (j + 1) ∈ U := fun j ↦ by
    have hk := hx (-j - 1)
    change -T (T.symm (x (-j - 1)) - x (-j - 1 + 1)) ∈ U at hk
    have h1 : -j - 1 + 1 = -j := by omega
    have h2 : -j - 1 = -(j + 1) := by omega
    rw [h1, map_sub, T.apply_symm_apply, neg_sub, h2] at hk
    exact hk
  obtain ⟨a, ha⟩ := hshad y hy
  refine ⟨a, fun k ↦ ?_⟩
  have hk := ha (-k)
  have hpow : (T ^ (-k)) a = (T.symm ^ k) a := by
    change (T ^ (-k)) a = (T⁻¹ ^ k) a
    rw [zpow_neg, inv_zpow]
  have hyk : y (-k) = x k := by dsimp [y]; rw [neg_neg]
  rwa [hyk, hpow] at hk

/-- For an invertible continuous linear operator `T : X ≃L[𝕜] X` on a topological module with
continuous negation, `T.symm` has the two-sided shadowing property if and only if `T` does. -/
theorem hasShadowingTVS_symm_iff {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousNeg X] (T : X ≃L[𝕜] X) :
    HasShadowingTVS T.symm ↔ HasShadowingTVS T :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

end ShadowingSymmetry

/-! ### 2. Expansivity Plus Shadowing Implies Hyperbolicity on Normed Spaces -/

section NormedExpansiveAndShadowing

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Submodule of vectors in `X` whose forward `T`-orbit is bounded in norm. -/
private def boundedForwardSubmodule (T : X ≃L[𝕜] X) : Submodule 𝕜 X where
  carrier := {y : X | ∃ B : ℝ, ∀ n : ℕ, ‖(T ^ n) y‖ ≤ B}
  zero_mem' := ⟨0, fun n ↦ by simp⟩
  add_mem' := by
    rintro y₁ y₂ ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩
    refine ⟨B₁ + B₂, fun n ↦ ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hB₁ n) (hB₂ n))
  smul_mem' := by
    rintro c y ⟨B, hB⟩
    have hB0 : 0 ≤ B := (norm_nonneg ((T ^ 0) y)).trans (hB 0)
    refine ⟨‖c‖ * B, fun n ↦ ?_⟩
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hB n) (norm_nonneg c)

private lemma mem_boundedForwardSubmodule_apply {T : X ≃L[𝕜] X} {y : X}
    (hy : y ∈ boundedForwardSubmodule T) :
    T y ∈ boundedForwardSubmodule T := by
  obtain ⟨B, hB⟩ := hy
  refine ⟨B, fun n ↦ ?_⟩
  have hpow : (T ^ n) (T y) = (T ^ (n + 1)) y := by rw [pow_succ, cle_mul_apply]
  rw [hpow]
  exact hB (n + 1)

private lemma mem_boundedForwardSubmodule_symm_apply {T : X ≃L[𝕜] X} {y : X}
    (hy : y ∈ boundedForwardSubmodule T) :
    T.symm y ∈ boundedForwardSubmodule T := by
  obtain ⟨B, hB⟩ := hy
  refine ⟨max ‖T.symm y‖ B, fun n ↦ ?_⟩
  cases n with
  | zero => simp [cle_one_apply]
  | succ m =>
    rw [pow_succ, cle_mul_apply, T.apply_symm_apply]
    exact (hB m).trans (le_max_right _ _)

private lemma mem_boundedForwardSubmodule_pow {T : X ≃L[𝕜] X} {y : X}
    (hy : y ∈ boundedForwardSubmodule T) (k : ℕ) :
    (T ^ k) y ∈ boundedForwardSubmodule T := by
  induction k with
  | zero => simpa [cle_one_apply] using hy
  | succ k ih =>
    rw [pow_succ', cle_mul_apply]
    exact mem_boundedForwardSubmodule_apply ih

private lemma mem_boundedForwardSubmodule_symm_pow {T : X ≃L[𝕜] X} {y : X}
    (hy : y ∈ boundedForwardSubmodule T) (k : ℕ) :
    (T.symm ^ k) y ∈ boundedForwardSubmodule T := by
  induction k with
  | zero => simpa [cle_one_apply] using hy
  | succ k ih =>
    rw [pow_succ', cle_mul_apply]
    exact mem_boundedForwardSubmodule_symm_apply ih

private lemma eq_zero_of_mem_boundedForward_both {T : X ≃L[𝕜] X}
    (hexp : Dynamics.IsExpansiveCLM T) {x : X}
    (hxM : x ∈ boundedForwardSubmodule T) (hxN : x ∈ boundedForwardSubmodule T.symm) :
    x = 0 := by
  by_contra hx_ne
  obtain ⟨B₁, hB₁⟩ := hxM
  obtain ⟨B₂, hB₂⟩ := hxN
  have hunb := (Dynamics.isExpansiveCLM_normed_iff T).mp hexp x hx_ne
  refine hunb ⟨max B₁ B₂, ?_⟩
  rintro _ ⟨k, rfl⟩
  change ‖(T ^ k) x‖ ≤ max B₁ B₂
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact (hB₁ n).trans (le_max_left _ _)
  | negSucc m =>
    have heq : (T ^ Int.negSucc m) x = (T.symm ^ (m + 1)) x := by
      change (T ^ Int.negSucc m) x = (T⁻¹ ^ (m + 1)) x
      rw [zpow_negSucc, inv_pow]
    rw [heq]
    exact (hB₂ (m + 1)).trans (le_max_right _ _)

private lemma unique_boundedForward_decomp {T : X ≃L[𝕜] X}
    (hexp : Dynamics.IsExpansiveCLM T)
    {y₁ y₂ : boundedForwardSubmodule T} {z₁ z₂ : boundedForwardSubmodule T.symm}
    (heq : (y₁ : X) + (z₁ : X) = (y₂ : X) + (z₂ : X)) :
    y₁ = y₂ ∧ z₁ = z₂ := by
  have hsub : (y₁ : X) - (y₂ : X) = (z₂ : X) - (z₁ : X) := by
    calc (y₁ : X) - (y₂ : X) = ((y₁ : X) + (z₁ : X)) - (y₂ : X) - (z₁ : X) := by abel
      _ = ((y₂ : X) + (z₂ : X)) - (y₂ : X) - (z₁ : X) := by rw [heq]
      _ = (z₂ : X) - (z₁ : X) := by abel
  have hM : (y₁ : X) - (y₂ : X) ∈ boundedForwardSubmodule T :=
    (boundedForwardSubmodule T).sub_mem y₁.2 y₂.2
  have hN : (y₁ : X) - (y₂ : X) ∈ boundedForwardSubmodule T.symm := by
    rw [hsub]
    exact (boundedForwardSubmodule T.symm).sub_mem z₂.2 z₁.2
  have h0 : (y₁ : X) - (y₂ : X) = 0 := eq_zero_of_mem_boundedForward_both hexp hM hN
  have hy_eq : (y₁ : X) = (y₂ : X) := sub_eq_zero.mp h0
  have hz_eq : (z₁ : X) = (z₂ : X) := by
    have h0' : (z₂ : X) - (z₁ : X) = 0 := hsub ▸ h0
    exact (sub_eq_zero.mp h0').symm
  exact ⟨Subtype.ext hy_eq, Subtype.ext hz_eq⟩

private lemma exists_jump_decomp_of_norm_lt {T : X ≃L[𝕜] X}
    {U : Set X} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_sub : Metric.ball (0 : X) δ ⊆ U)
    (hU_shad : ∀ s : ℤ → X, (∀ j : ℤ, T (s j) - s (j + 1) ∈ U) →
      ∃ a : X, ∀ j : ℤ, s j - (T ^ j) a ∈ Metric.ball (0 : X) 1)
    {w : X} (hw : ‖w‖ < δ) :
    ∃ (y : boundedForwardSubmodule T) (z : boundedForwardSubmodule T.symm),
      (y : X) + (z : X) = w ∧
      (∀ k : ℕ, ‖(T ^ k) (y : X)‖ ≤ 1) ∧
      (∀ k : ℕ, ‖(T.symm ^ k) (z : X)‖ ≤ δ + 1) := by
  let s : ℤ → X := fun j ↦ if 0 ≤ j then (T ^ j.toNat) w else 0
  have hs : ∀ j : ℤ, T (s j) - s (j + 1) ∈ U := fun j ↦ by
    by_cases hj : 0 ≤ j
    · have hj1 : 0 ≤ j + 1 := by omega
      have htoNat : (j + 1).toNat = j.toNat + 1 := by omega
      have hpow : (T ^ (j.toNat + 1)) w = T ((T ^ j.toNat) w) := by
        rw [pow_succ', cle_mul_apply]
      simp only [s, hj, hj1, ↓reduceIte, htoNat, hpow, sub_self]
      exact hδ_sub (Metric.mem_ball_self hδ_pos)
    · by_cases hj_neg1 : j = -1
      · subst hj_neg1
        have h0 : ¬ (0 : ℤ) ≤ -1 := by omega
        have h1 : (-1 : ℤ) + 1 = 0 := by omega
        simp only [s, h0, ↓reduceIte, map_zero, h1, le_rfl, Int.toNat_zero, pow_zero,
          cle_one_apply, zero_sub]
        refine hδ_sub ?_
        rw [Metric.mem_ball, dist_zero_right, norm_neg]
        exact hw
      · have hj1 : ¬ 0 ≤ j + 1 := by omega
        simp only [s, hj, hj1, ↓reduceIte, map_zero, sub_zero]
        exact hδ_sub (Metric.mem_ball_self hδ_pos)
  obtain ⟨a, ha⟩ := hU_shad s hs
  have ha_norm : ∀ j : ℤ, ‖s j - (T ^ j) a‖ < 1 := fun j ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using ha j
  have hy_bound : ∀ k : ℕ, ‖(T ^ k) (w - a)‖ ≤ 1 := fun k ↦ by
    have hk := ha_norm (k : ℤ)
    have hsk : s (k : ℤ) = (T ^ k) w := by
      simp [s]
    rw [hsk, zpow_natCast, ← map_sub] at hk
    exact hk.le
  have hz_bound : ∀ k : ℕ, ‖(T.symm ^ k) a‖ ≤ δ + 1 := fun k ↦ by
    cases k with
    | zero =>
      have h0 := ha_norm 0
      have hs0 : s 0 = w := by simp [s, cle_one_apply]
      rw [hs0, zpow_zero, cle_one_apply] at h0
      have ha0 : ‖a‖ ≤ ‖w‖ + ‖w - a‖ := by
        have heq : a = w - (w - a) := by abel
        conv_lhs => rw [heq]
        exact norm_sub_le w (w - a)
      simp only [pow_zero, cle_one_apply]
      linarith
    | succ m =>
      have hm := ha_norm (-((m + 1 : ℕ) : ℤ))
      have hneg : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
      have hsm : s (-((m + 1 : ℕ) : ℤ)) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hneg
      rw [hsm, cle_zpow_neg_natCast, zero_sub, norm_neg] at hm
      linarith
  exact ⟨⟨w - a, 1, hy_bound⟩, ⟨a, δ + 1, hz_bound⟩, sub_add_cancel w a, hy_bound, hz_bound⟩

private lemma exists_topDirectSum_and_orbit_bound {T : X ≃L[𝕜] X}
    (hexp : Dynamics.IsExpansiveCLM T) (hshad : HasShadowingTVS T) :
    IsTopDirectSum2 (boundedForwardSubmodule T) (boundedForwardSubmodule T.symm) ∧
      ∃ C > 0,
        (∀ y ∈ boundedForwardSubmodule T, ∀ n : ℕ, ‖(T ^ n) y‖ ≤ C * ‖y‖) ∧
        (∀ z ∈ boundedForwardSubmodule T.symm, ∀ n : ℕ, ‖(T.symm ^ n) z‖ ≤ C * ‖z‖) := by
  let M := boundedForwardSubmodule T
  let N := boundedForwardSubmodule T.symm
  obtain ⟨U, hU, hU_shad⟩ :=
    hasShadowingTVS_iff.mp hshad (Metric.ball (0 : X) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU
  let C : ℝ := (2 / δ) * (δ + 1)
  have hC_pos : 0 < C := by positivity
  have hex : ∀ x : X, ∃ (y : M) (z : N),
      (y : X) + (z : X) = x ∧
      (∀ k : ℕ, ‖(T ^ k) (y : X)‖ ≤ C * ‖x‖) ∧
      (∀ k : ℕ, ‖(T.symm ^ k) (z : X)‖ ≤ C * ‖x‖) := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      exact ⟨0, 0, by simp, fun k ↦ by simp, fun k ↦ by simp⟩
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let r : ℝ := (2 / δ) * ‖x‖
      have hr_pos : 0 < r := by positivity
      let w : X := (algebraMap ℝ 𝕜 r⁻¹) • x
      have hw_norm : ‖w‖ < δ := by
        have heq : r⁻¹ * ‖x‖ = δ / 2 := by
          dsimp [r]
          field_simp [hδ_pos.ne', hx_pos.ne']
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hr_pos), heq]
        exact half_lt_self hδ_pos
      obtain ⟨y₀, z₀, hsum₀, hy₀, hz₀⟩ :=
        exists_jump_decomp_of_norm_lt hδ_pos hδ_sub hU_shad hw_norm
      let y : M := (algebraMap ℝ 𝕜 r) • y₀
      let z : N := (algebraMap ℝ 𝕜 r) • z₀
      have hyz : (y : X) + (z : X) = x := by
        change (algebraMap ℝ 𝕜 r) • (y₀ : X) + (algebraMap ℝ 𝕜 r) • (z₀ : X) = x
        rw [← smul_add, hsum₀]
        dsimp [w]
        rw [smul_smul, ← map_mul, mul_inv_cancel₀ hr_pos.ne', map_one, one_smul]
      refine ⟨y, z, hyz, fun k ↦ ?_, fun k ↦ ?_⟩
      · change ‖(T ^ k) ((algebraMap ℝ 𝕜 r) • (y₀ : X))‖ ≤ C * ‖x‖
        rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos]
        have h1 : r * ‖(T ^ k) (y₀ : X)‖ ≤ r * 1 :=
          mul_le_mul_of_nonneg_left (hy₀ k) hr_pos.le
        have h2 : r * 1 ≤ C * ‖x‖ := by
          dsimp [r, C]
          nlinarith [hδ_pos, hx_pos]
        exact h1.trans h2
      · change ‖(T.symm ^ k) ((algebraMap ℝ 𝕜 r) • (z₀ : X))‖ ≤ C * ‖x‖
        rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos]
        have h1 : r * ‖(T.symm ^ k) (z₀ : X)‖ ≤ r * (δ + 1) :=
          mul_le_mul_of_nonneg_left (hz₀ k) hr_pos.le
        have h2 : r * (δ + 1) = C * ‖x‖ := by dsimp [r, C]; ring
        exact h1.trans_eq h2
  choose yM zN hsum hMy hNz using hex
  have hyM_add : ∀ x₁ x₂ : X, yM (x₁ + x₂) = yM x₁ + yM x₂ := fun x₁ x₂ ↦ by
    refine (unique_boundedForward_decomp hexp (z₁ := zN (x₁ + x₂)) (z₂ := zN x₁ + zN x₂) ?_).1
    calc (yM (x₁ + x₂) : X) + (zN (x₁ + x₂) : X) = x₁ + x₂ := hsum (x₁ + x₂)
      _ = ((yM x₁ : X) + (zN x₁ : X)) + ((yM x₂ : X) + (zN x₂ : X)) := by
          rw [hsum x₁, hsum x₂]
      _ = ((yM x₁ + yM x₂ : M) : X) + ((zN x₁ + zN x₂ : N) : X) := by
          simp only [Submodule.coe_add]; abel
  have hzN_add : ∀ x₁ x₂ : X, zN (x₁ + x₂) = zN x₁ + zN x₂ := fun x₁ x₂ ↦ by
    refine (unique_boundedForward_decomp hexp (y₁ := yM (x₁ + x₂)) (y₂ := yM x₁ + yM x₂) ?_).2
    calc (yM (x₁ + x₂) : X) + (zN (x₁ + x₂) : X) = x₁ + x₂ := hsum (x₁ + x₂)
      _ = ((yM x₁ : X) + (zN x₁ : X)) + ((yM x₂ : X) + (zN x₂ : X)) := by
          rw [hsum x₁, hsum x₂]
      _ = ((yM x₁ + yM x₂ : M) : X) + ((zN x₁ + zN x₂ : N) : X) := by
          simp only [Submodule.coe_add]; abel
  have hyM_smul : ∀ (c : 𝕜) (x : X), yM (c • x) = c • yM x := fun c x ↦ by
    refine (unique_boundedForward_decomp hexp (z₁ := zN (c • x)) (z₂ := c • zN x) ?_).1
    calc (yM (c • x) : X) + (zN (c • x) : X) = c • x := hsum (c • x)
      _ = c • ((yM x : X) + (zN x : X)) := by rw [hsum x]
      _ = ((c • yM x : M) : X) + ((c • zN x : N) : X) := by
          simp only [Submodule.coe_smul_of_tower, smul_add]
  have hzN_smul : ∀ (c : 𝕜) (x : X), zN (c • x) = c • zN x := fun c x ↦ by
    refine (unique_boundedForward_decomp hexp (y₁ := yM (c • x)) (y₂ := c • yM x) ?_).2
    calc (yM (c • x) : X) + (zN (c • x) : X) = c • x := hsum (c • x)
      _ = c • ((yM x : X) + (zN x : X)) := by rw [hsum x]
      _ = ((c • yM x : M) : X) + ((c • zN x : N) : X) := by
          simp only [Submodule.coe_smul_of_tower, smul_add]
  have hy_self : ∀ y : M, yM (y : X) = y ∧ zN (y : X) = 0 := fun y ↦
    unique_boundedForward_decomp hexp (y₂ := y) (z₂ := 0) (by rw [hsum (y : X)]; simp)
  have hz_self : ∀ z : N, yM (z : X) = 0 ∧ zN (z : X) = z := fun z ↦
    unique_boundedForward_decomp hexp (y₂ := 0) (z₂ := z) (by rw [hsum (z : X)]; simp)
  let pM_lin : X →ₗ[𝕜] M :=
    { toFun := yM, map_add' := hyM_add, map_smul' := hyM_smul }
  let pN_lin : X →ₗ[𝕜] N :=
    { toFun := zN, map_add' := hzN_add, map_smul' := hzN_smul }
  let projM : X →L[𝕜] M := pM_lin.mkContinuous C fun x ↦ by
    simpa [pM_lin, cle_one_apply] using hMy x 0
  let projN : X →L[𝕜] N := pN_lin.mkContinuous C fun x ↦ by
    simpa [pN_lin, cle_one_apply] using hNz x 0
  have htop : IsTopDirectSum2 M N :=
    IsTopDirectSum2.of_projections projM projN hsum
      (fun y ↦ (hy_self y).1) (fun z ↦ (hz_self z).2)
      (fun y ↦ (hy_self y).2) (fun z ↦ (hz_self z).1)
  refine ⟨htop, C, hC_pos, fun y hy n ↦ ?_, fun z hz n ↦ ?_⟩
  · have heq : (yM y : X) = y := congrArg Subtype.val (hy_self ⟨y, hy⟩).1
    simpa [heq] using hMy y n
  · have heq : (zN z : X) = z := congrArg Subtype.val (hz_self ⟨z, hz⟩).2
    simpa [heq] using hNz z n

private lemma exists_exp_contraction_on_boundedForward {T : X ≃L[𝕜] X}
    (hexp : Dynamics.IsExpansiveCLM T) (hshad : HasShadowingTVS T)
    {C : ℝ} (hC_pos : 0 < C)
    (hM_bound : ∀ y ∈ boundedForwardSubmodule T, ∀ n : ℕ, ‖(T ^ n) y‖ ≤ C * ‖y‖) :
    ∃ c > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      ∀ n : ℕ, ∀ y ∈ boundedForwardSubmodule T, ‖(T ^ n) y‖ ≤ c * t ^ n * ‖y‖ := by
  let M := boundedForwardSubmodule T
  let N := boundedForwardSubmodule T.symm
  obtain ⟨W, hW, hW_shad⟩ := hasShadowingTVS_iff.mp hshad
    (Metric.ball (0 : X) (1 / 4)) (Metric.ball_mem_nhds 0 (by norm_num))
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.mem_nhds_iff.mp hW
  let K : ℕ := Nat.floor (C / δ') + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hCK_lt : C / (K : ℝ) < δ' := by
    have hlt : C / δ' < (K : ℝ) := by
      dsimp [K]
      push_cast
      exact Nat.lt_floor_add_one (C / δ')
    have hmul : C < δ' * (K : ℝ) := by
      have h1 := (div_lt_iff₀ hδ'_pos).mp hlt
      linarith
    exact (div_lt_iff₀ hK_pos).mpr hmul
  have hunit_half : ∀ y ∈ M, ‖y‖ ≤ 1 → ‖(T ^ K) y‖ ≤ 1 / 2 := fun y hy hy1 ↦ by
    let cInt : ℤ → ℤ := fun j ↦ max 0 (min j (K : ℤ))
    let s : ℤ → X := fun j ↦ (algebraMap ℝ 𝕜 ((cInt j : ℝ) / (K : ℝ))) • (T ^ j) y
    have hs_chain : ∀ j : ℤ, T (s j) - s (j + 1) ∈ W := fun j ↦ by
      have hstep : T (s j) - s (j + 1) =
          (algebraMap ℝ 𝕜 (((cInt j : ℝ) - (cInt (j + 1) : ℝ)) / (K : ℝ))) •
            (T ^ (j + 1)) y := by
        dsimp [s]
        rw [map_smul, cle_apply_zpow, ← sub_smul, ← map_sub, sub_div]
      by_cases hneg : j < 0
      · have hc0 : cInt j = 0 := by dsimp [cInt]; omega
        have hc1 : cInt (j + 1) = 0 := by dsimp [cInt]; omega
        rw [hstep, hc0, hc1]
        simp only [Int.cast_zero, sub_zero, zero_div, map_zero, zero_smul]
        exact hδ'_sub (Metric.mem_ball_self hδ'_pos)
      · by_cases hge : (K : ℤ) ≤ j
        · have hc0 : cInt j = K := by dsimp [cInt]; omega
          have hc1 : cInt (j + 1) = K := by dsimp [cInt]; omega
          rw [hstep, hc0, hc1]
          simp only [sub_self, zero_div, map_zero, zero_smul]
          exact hδ'_sub (Metric.mem_ball_self hδ'_pos)
        · have hj0 : 0 ≤ j := by omega
          have hjK : j < (K : ℤ) := by omega
          have hc0 : cInt j = j := by dsimp [cInt]; omega
          have hc1 : cInt (j + 1) = j + 1 := by dsimp [cInt]; omega
          have hpow : (T ^ (j + 1)) y = (T ^ (j.toNat + 1)) y := by
            have hj_eq : j + 1 = ((j.toNat + 1 : ℕ) : ℤ) := by omega
            rw [hj_eq, zpow_natCast]
          have hy_bd : ‖(T ^ (j.toNat + 1)) y‖ ≤ C := by
            calc ‖(T ^ (j.toNat + 1)) y‖ ≤ C * ‖y‖ := hM_bound y hy (j.toNat + 1)
              _ ≤ C * 1 := mul_le_mul_of_nonneg_left hy1 hC_pos.le
              _ = C := mul_one C
          refine hδ'_sub ?_
          rw [Metric.mem_ball, dist_zero_right, hstep, hc0, hc1, hpow, norm_smul,
            RCLike.norm_ofReal]
          have hdiff : ((j : ℝ) - ((j + 1 : ℤ) : ℝ)) / (K : ℝ) = -(1 / (K : ℝ)) := by
            push_cast; ring
          rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hK_pos)]
          calc (1 / (K : ℝ)) * ‖(T ^ (j.toNat + 1)) y‖
              ≤ (1 / (K : ℝ)) * C := mul_le_mul_of_nonneg_left hy_bd (by positivity)
            _ = C / (K : ℝ) := one_div_mul_eq_div (K : ℝ) C
            _ < δ' := hCK_lt
    obtain ⟨a, ha⟩ := hW_shad s hs_chain
    have ha_norm : ∀ j : ℤ, ‖s j - (T ^ j) a‖ < 1 / 4 := fun j ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using ha j
    have haN : a ∈ N := by
      refine ⟨1 / 4, fun m ↦ ?_⟩
      have hm := ha_norm (-(m : ℤ))
      have hc0 : cInt (-(m : ℤ)) = 0 := by dsimp [cInt]; omega
      have hsm : s (-(m : ℤ)) = 0 := by simp [s, hc0]
      rw [hsm, cle_zpow_neg_natCast, zero_sub, norm_neg] at hm
      exact hm.le
    have hdiffM : (T ^ K) y - (T ^ K) a ∈ M := by
      refine ⟨1 / 4, fun m ↦ ?_⟩
      have hm := ha_norm (((K + m : ℕ) : ℤ))
      have hcK : cInt (((K + m : ℕ) : ℤ)) = K := by dsimp [cInt]; omega
      have hsm : s (((K + m : ℕ) : ℤ)) = (T ^ (K + m)) y := by
        change (algebraMap ℝ 𝕜 ((cInt (((K + m : ℕ) : ℤ)) : ℝ) / (K : ℝ))) •
          (T ^ (((K + m : ℕ) : ℤ))) y = (T ^ (K + m)) y
        rw [hcK, Int.cast_natCast, zpow_natCast, div_self hK_pos.ne', map_one, one_smul]
      have hpow_sub : (T ^ m) ((T ^ K) y - (T ^ K) a) =
          (T ^ (K + m)) y - (T ^ (K + m)) a := by
        rw [map_sub, add_comm K m, pow_add T m K, cle_mul_apply, cle_mul_apply]
      rw [hsm, zpow_natCast] at hm
      rw [hpow_sub]
      exact hm.le
    have hTKa_M : (T ^ K) a ∈ M := by
      have hTKy_M : (T ^ K) y ∈ M := mem_boundedForwardSubmodule_pow hy K
      have heq : (T ^ K) a = (T ^ K) y - ((T ^ K) y - (T ^ K) a) := by abel
      rw [heq]
      exact M.sub_mem hTKy_M hdiffM
    have haM : a ∈ M := by
      have heq : a = (T.symm ^ K) ((T ^ K) a) := (cle_symm_pow_pow T K a).symm
      rw [heq]
      exact mem_boundedForwardSubmodule_symm_pow hTKa_M K
    have ha0 : a = 0 := eq_zero_of_mem_boundedForward_both hexp haM haN
    have hK_shad := ha_norm (K : ℤ)
    have hcK : cInt (K : ℤ) = K := by dsimp [cInt]; omega
    have hsK : s (K : ℤ) = (T ^ K) y := by
      change (algebraMap ℝ 𝕜 ((cInt (K : ℤ) : ℝ) / (K : ℝ))) • (T ^ (K : ℤ)) y = (T ^ K) y
      rw [hcK, Int.cast_natCast, zpow_natCast, div_self hK_pos.ne', map_one, one_smul]
    rw [hsK, ha0, map_zero, sub_zero] at hK_shad
    linarith
  have hK_half : ∀ y ∈ M, ‖(T ^ K) y‖ ≤ (1 / 2) * ‖y‖ := fun y hy ↦ by
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let y₁ : X := (algebraMap ℝ 𝕜 ‖y‖⁻¹) • y
      have hy₁_M : y₁ ∈ M := M.smul_mem _ hy
      have hy₁_norm : ‖y₁‖ ≤ 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hy_pos),
          inv_mul_cancel₀ hy_pos.ne']
      have hbd := hunit_half y₁ hy₁_M hy₁_norm
      dsimp [y₁] at hbd
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hy_pos)] at hbd
      calc ‖(T ^ K) y‖ = ‖y‖ * (‖y‖⁻¹ * ‖(T ^ K) y‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
        _ ≤ ‖y‖ * (1 / 2) := mul_le_mul_of_nonneg_left hbd hy_pos.le
        _ = (1 / 2) * ‖y‖ := mul_comm _ _
  have hKq_pow : ∀ (q : ℕ) (y : X), y ∈ M → ‖(T ^ (K * q)) y‖ ≤ (1 / 2 : ℝ) ^ q * ‖y‖ := by
    intro q
    induction q with
    | zero => intro y _; simp [cle_one_apply]
    | succ q ih =>
      intro y hy
      have hmul : K * (q + 1) = K + K * q := by ring
      rw [hmul, pow_add T K (K * q), cle_mul_apply]
      calc ‖(T ^ K) ((T ^ (K * q)) y)‖
          ≤ (1 / 2) * ‖(T ^ (K * q)) y‖ :=
            hK_half _ (mem_boundedForwardSubmodule_pow hy (K * q))
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ q * ‖y‖) :=
            mul_le_mul_of_nonneg_left (ih y hy) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (q + 1) * ‖y‖ := by ring
  let t : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / (K : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht_lt1 : t < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hK_pos)
  have htK : t ^ K = 1 / 2 := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hK_pos.ne',
      Real.rpow_one]
  refine ⟨2 * C, by positivity, t, ⟨ht_pos, ht_lt1⟩, fun n y hy ↦ ?_⟩
  let q : ℕ := n / K
  let r : ℕ := n % K
  have hdiv : n = r + K * q := by
    have h1 := Nat.div_add_mod n K
    dsimp [q, r]
    omega
  have hn_le : n ≤ K * (q + 1) := by
    have hr_lt : r < K := Nat.mod_lt n (by omega)
    calc n = r + K * q := hdiv
      _ ≤ K + K * q := Nat.add_le_add_right hr_lt.le (K * q)
      _ = K * (q + 1) := by ring
  have hpow_le : (1 / 2 : ℝ) ^ q ≤ 2 * t ^ n := by
    have ht_mono : t ^ (K * (q + 1)) ≤ t ^ n :=
      pow_le_pow_of_le_one ht_pos.le ht_lt1.le hn_le
    have ht_eval : t ^ (K * (q + 1)) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ q := by
      rw [pow_mul, htK, pow_succ']
    linarith
  have hn_norm : ‖(T ^ n) y‖ ≤ C * ((1 / 2 : ℝ) ^ q * ‖y‖) := by
    conv_lhs => rw [hdiv, pow_add, cle_mul_apply]
    calc ‖(T ^ r) ((T ^ (K * q)) y)‖
        ≤ C * ‖(T ^ (K * q)) y‖ :=
          hM_bound _ (mem_boundedForwardSubmodule_pow hy (K * q)) r
      _ ≤ C * ((1 / 2 : ℝ) ^ q * ‖y‖) :=
          mul_le_mul_of_nonneg_left (hKq_pow q y hy) hC_pos.le
  calc ‖(T ^ n) y‖ ≤ C * ((1 / 2 : ℝ) ^ q * ‖y‖) := hn_norm
    _ ≤ C * ((2 * t ^ n) * ‖y‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg y)) hC_pos.le
    _ = (2 * C) * t ^ n * ‖y‖ := by ring

/-- On any normed space over `ℝ` or `ℂ`, every invertible continuous linear operator that is
topologically expansive and has the two-sided shadowing property is hyperbolic. -/
theorem isHyperbolic_of_expansive_and_shadowing_normed {T : X ≃L[𝕜] X}
    (hexp : Dynamics.IsExpansiveCLM T) (hshad : HasShadowingTVS T) :
    IsHyperbolic (T : X →L[𝕜] X) := by
  let M := boundedForwardSubmodule T
  let N := boundedForwardSubmodule T.symm
  obtain ⟨htop, C, hC_pos, hM_bd, hN_bd⟩ := exists_topDirectSum_and_orbit_bound hexp hshad
  obtain ⟨c₁, hc₁_pos, t₁, ht₁, hdecM⟩ :=
    exists_exp_contraction_on_boundedForward hexp hshad hC_pos hM_bd
  obtain ⟨c₂, hc₂_pos, t₂, ht₂, hdecN⟩ :=
    exists_exp_contraction_on_boundedForward hexp.symm hshad.symm hC_pos hN_bd
  let c : ℝ := max c₁ c₂
  let t : ℝ := max t₁ t₂
  have hc_pos : 0 < c := lt_of_lt_of_le hc₁_pos (le_max_left _ _)
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le ht₁.1 (le_max_left _ _), max_lt ht₁.2 ht₂.2⟩
  refine ⟨M, N, (isHyperbolicSplitting_cle_normed_iff T M N).mpr ?_⟩
  refine ⟨htop, fun y hy ↦ mem_boundedForwardSubmodule_apply hy,
    fun z hz ↦ ?_, c, hc_pos, t, ht_mem, fun n ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩⟩
  · exact mem_boundedForwardSubmodule_symm_apply (T := T.symm) hz
  · calc ‖(T ^ n) (y : X)‖ ≤ c₁ * t₁ ^ n * ‖(y : X)‖ := hdecM n (y : X) y.2
      _ ≤ c * t ^ n * ‖(y : X)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_left _ _)
              (pow_le_pow_left₀ ht₁.1.le (le_max_left _ _) n)
              (pow_nonneg ht₁.1.le n) hc_pos.le)
            (norm_nonneg _)
  · calc ‖(T.symm ^ n) (z : X)‖ ≤ c₂ * t₂ ^ n * ‖(z : X)‖ := hdecN n (z : X) z.2
      _ ≤ c * t ^ n * ‖(z : X)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_right _ _)
              (pow_le_pow_left₀ ht₂.1.le (le_max_right _ _) n)
              (pow_nonneg ht₂.1.le n) hc_pos.le)
            (norm_nonneg _)

/-- On a Banach space over `ℝ` or `ℂ`, an invertible continuous linear operator is hyperbolic if
and only if it is topologically expansive and has the two-sided shadowing property. -/
theorem isHyperbolic_banach_iff_expansive_and_shadowing [CompleteSpace X] (T : X ≃L[𝕜] X) :
    IsHyperbolic (T : X →L[𝕜] X) ↔ Dynamics.IsExpansiveCLM T ∧ HasShadowingTVS T :=
  ⟨fun hhyp ↦ ⟨hhyp.isUniformlyExpansiveCLM.isExpansiveCLM (norm_withSeminorms 𝕜 X),
    hhyp.isGenHyperbolic.hasShadowingTVS_banach⟩,
    fun ⟨hexp, hshad⟩ ↦ isHyperbolic_of_expansive_and_shadowing_normed hexp hshad⟩

/-- On a Banach space over `ℝ` or `ℂ`, an invertible continuous linear operator is hyperbolic if
and only if its underlying homeomorphism is metrically two-sided expansive and it has the
two-sided shadowing property. -/
theorem isHyperbolic_banach_iff_twoSidedExpansive_and_shadowing [CompleteSpace X]
    (T : X ≃L[𝕜] X) :
    IsHyperbolic (T : X →L[𝕜] X) ↔
      Dynamics.IsTwoSidedExpansive T.toHomeomorph ∧ HasShadowingTVS T := by
  rw [isTwoSidedExpansive_normed_iff_isExpansiveCLM,
    isHyperbolic_banach_iff_expansive_and_shadowing]

end NormedExpansiveAndShadowing

/-! ### 3. Finite-Dimensional Shadowing and Hyperbolicity -/

section FiniteDimensionalShadowing

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Submodule of vectors in `X` whose full two-sided `T`-orbit is bounded in norm. -/
private def boundedOrbitSubmodule (T : X ≃L[𝕜] X) : Submodule 𝕜 X where
  carrier := {w : X | ∃ B : ℝ, ∀ n : ℤ, ‖(T ^ n) w‖ ≤ B}
  zero_mem' := ⟨0, fun n ↦ by simp⟩
  add_mem' := by
    rintro w₁ w₂ ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩
    refine ⟨B₁ + B₂, fun n ↦ ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hB₁ n) (hB₂ n))
  smul_mem' := by
    rintro c w ⟨B, hB⟩
    have hB0 : 0 ≤ B := (norm_nonneg ((T ^ (0 : ℤ)) w)).trans (hB 0)
    refine ⟨‖c‖ * B, fun n ↦ ?_⟩
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hB n) (norm_nonneg c)

private lemma mem_boundedOrbitSubmodule_zpow {T : X ≃L[𝕜] X} {w : X}
    (hw : w ∈ boundedOrbitSubmodule T) (m : ℤ) :
    (T ^ m) w ∈ boundedOrbitSubmodule T := by
  obtain ⟨B, hB⟩ := hw
  refine ⟨B, fun n ↦ ?_⟩
  have hpow : (T ^ n) ((T ^ m) w) = (T ^ (n + m)) w := by rw [zpow_add, cle_mul_apply]
  rw [hpow]
  exact hB (n + m)

/-- On a finite-dimensional normed space over `ℝ` or `ℂ`, every invertible continuous linear
operator with the two-sided shadowing property is topologically expansive. -/
theorem isExpansiveCLM_of_hasShadowingTVS_finiteDimensional [FiniteDimensional 𝕜 X]
    {T : X ≃L[𝕜] X} (hshad : HasShadowingTVS T) :
    Dynamics.IsExpansiveCLM T := by
  let L := boundedOrbitSubmodule T
  let b := Module.finBasis 𝕜 L
  have hb_mem : ∀ i : Fin (Module.finrank 𝕜 L), ∃ B : ℝ, ∀ n : ℤ, ‖(T ^ n) (b i : X)‖ ≤ B :=
    fun i ↦ (b i).2
  choose B hB using hb_mem
  let φ : Fin (Module.finrank 𝕜 L) → (L →L[𝕜] 𝕜) :=
    fun i ↦ (b.coord i).toContinuousLinearMap
  let Cstar : ℝ := 1 + ∑ i : Fin (Module.finrank 𝕜 L), ‖φ i‖ * max (B i) 0
  have hCstar_ge1 : 1 ≤ Cstar := by
    dsimp [Cstar]
    have hsum_nonneg : 0 ≤ ∑ i : Fin (Module.finrank 𝕜 L), ‖φ i‖ * max (B i) 0 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (le_max_right _ _)
    linarith
  have hCstar_pos : 0 < Cstar := zero_lt_one.trans_le hCstar_ge1
  have hL_upper : ∀ w ∈ L, ∀ n : ℤ, ‖(T ^ n) w‖ ≤ Cstar * ‖w‖ := fun w hw n ↦ by
    let u : L := ⟨w, hw⟩
    have hu_eq : (u : X) = ∑ i : Fin (Module.finrank 𝕜 L), φ i u • (b i : X) := by
      have hrepr : (u : X) = ↑(∑ i : Fin (Module.finrank 𝕜 L), b.coord i u • b i) :=
        congrArg Subtype.val (b.sum_repr u).symm
      rw [hrepr, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ rfl
    have hTu : (T ^ n) w = ∑ i : Fin (Module.finrank 𝕜 L), φ i u • (T ^ n) (b i : X) := by
      change (T ^ n) (u : X) = _
      rw [hu_eq, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul (T ^ n) (φ i u) (b i : X)
    calc ‖(T ^ n) w‖
        = ‖∑ i : Fin (Module.finrank 𝕜 L), φ i u • (T ^ n) (b i : X)‖ := by rw [hTu]
      _ ≤ ∑ i : Fin (Module.finrank 𝕜 L), ‖φ i u • (T ^ n) (b i : X)‖ := norm_sum_le _ _
      _ = ∑ i : Fin (Module.finrank 𝕜 L), ‖φ i u‖ * ‖(T ^ n) (b i : X)‖ :=
          Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
      _ ≤ ∑ i : Fin (Module.finrank 𝕜 L), (‖φ i‖ * ‖u‖) * max (B i) 0 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ((φ i).le_opNorm u)
            ((hB i n).trans (le_max_left _ _)) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (∑ i : Fin (Module.finrank 𝕜 L), ‖φ i‖ * max (B i) 0) * ‖w‖ := by
          have hu_norm : ‖u‖ = ‖w‖ := rfl
          rw [hu_norm, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ Cstar * ‖w‖ := by
          dsimp [Cstar]
          nlinarith [norm_nonneg w]
  have hL_lower : ∀ w ∈ L, ∀ n : ℤ, ‖w‖ / Cstar ≤ ‖(T ^ n) w‖ := fun w hw n ↦ by
    have hinv := hL_upper ((T ^ n) w) (mem_boundedOrbitSubmodule_zpow hw n) (-n)
    have hcancel : (T ^ (-n)) ((T ^ n) w) = w := by
      rw [← cle_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, cle_one_apply]
    rw [hcancel] at hinv
    exact (div_le_iff₀ hCstar_pos).mpr (by linarith)
  rw [Dynamics.isExpansiveCLM_normed_iff]
  intro v₀ hv₀_ne hbdd
  obtain ⟨B₀, hB₀⟩ := hbdd
  have hv₀_L : v₀ ∈ L := ⟨B₀, fun n ↦ hB₀ ⟨n, rfl⟩⟩
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  obtain ⟨U, hU, hU_shad⟩ :=
    hasShadowingTVS_iff.mp hshad (Metric.ball (0 : X) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU
  let η : ℝ := δ / (2 * Cstar * ‖v₀‖)
  have hη_pos : 0 < η := by positivity
  let d : ℝ := η * (‖v₀‖ / Cstar)
  have hd_pos : 0 < d := by positivity
  let K : ℕ := Nat.floor ((1 + Cstar) / d) + 1
  have hK_gt : 1 + Cstar < (K : ℝ) * d := by
    have hlt : (1 + Cstar) / d < (K : ℝ) := by
      dsimp [K]
      push_cast
      exact Nat.lt_floor_add_one ((1 + Cstar) / d)
    exact (div_lt_iff₀ hd_pos).mp hlt
  let coeff : ℤ → ℤ := fun j ↦ max 0 (min j (2 * (K : ℤ) - j))
  let s : ℤ → X := fun j ↦ (algebraMap ℝ 𝕜 ((coeff j : ℝ) * η)) • (T ^ j) v₀
  have hs_chain : ∀ j : ℤ, T (s j) - s (j + 1) ∈ U := fun j ↦ by
    have hstep : T (s j) - s (j + 1) =
        (algebraMap ℝ 𝕜 (((coeff j : ℝ) - (coeff (j + 1) : ℝ)) * η)) • (T ^ (j + 1)) v₀ := by
      dsimp [s]
      rw [map_smul, cle_apply_zpow, ← sub_smul, ← map_sub, sub_mul]
    have hcoeff_int : -1 ≤ coeff j - coeff (j + 1) ∧ coeff j - coeff (j + 1) ≤ 1 := by
      dsimp [coeff]; omega
    have hcoeff_abs : |(coeff j : ℝ) - (coeff (j + 1) : ℝ)| ≤ 1 := by
      rw [abs_le]
      exact ⟨by exact_mod_cast hcoeff_int.1, by exact_mod_cast hcoeff_int.2⟩
    refine hδ_sub ?_
    rw [Metric.mem_ball, dist_zero_right, hstep, norm_smul, RCLike.norm_ofReal, abs_mul,
      abs_of_pos hη_pos]
    have hhalf : η * (Cstar * ‖v₀‖) = δ / 2 := by
      dsimp [η]
      field_simp [hCstar_pos.ne', hv₀_pos.ne']
    calc (|(coeff j : ℝ) - (coeff (j + 1) : ℝ)| * η) * ‖(T ^ (j + 1)) v₀‖
        ≤ (1 * η) * (Cstar * ‖v₀‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcoeff_abs hη_pos.le)
            (hL_upper v₀ hv₀_L (j + 1)) (norm_nonneg _) (by positivity)
      _ = η * (Cstar * ‖v₀‖) := by ring
      _ = δ / 2 := hhalf
      _ < δ := half_lt_self hδ_pos
  obtain ⟨a, ha⟩ := hU_shad s hs_chain
  have ha_norm : ∀ j : ℤ, ‖s j - (T ^ j) a‖ < 1 := fun j ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using ha j
  have ha_L : a ∈ L := by
    refine ⟨(K : ℝ) * η * (Cstar * ‖v₀‖) + 1, fun j ↦ ?_⟩
    have hc_nonneg : 0 ≤ coeff j := by dsimp [coeff]; omega
    have hc_le : coeff j ≤ (K : ℤ) := by dsimp [coeff]; omega
    have hc_real_nonneg : 0 ≤ (coeff j : ℝ) := by exact_mod_cast hc_nonneg
    have hc_real_le : (coeff j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hc_le
    have hs_bd : ‖s j‖ ≤ (K : ℝ) * η * (Cstar * ‖v₀‖) := by
      dsimp [s]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg hc_real_nonneg hη_pos.le)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hc_real_le hη_pos.le)
        (hL_upper v₀ hv₀_L j) (norm_nonneg _) (by positivity)
    have htri : ‖(T ^ j) a‖ ≤ ‖s j‖ + ‖s j - (T ^ j) a‖ := by
      have heq : (T ^ j) a = s j - (s j - (T ^ j) a) := by abel
      conv_lhs => rw [heq]
      exact norm_sub_le (s j) (s j - (T ^ j) a)
    linarith [ha_norm j]
  have ha0_lt : ‖a‖ < 1 := by
    have h0 := ha_norm 0
    have hc0 : coeff 0 = 0 := by dsimp [coeff]; omega
    have hs0 : s 0 = 0 := by simp [s, hc0]
    rw [hs0, zpow_zero, cle_one_apply, zero_sub, norm_neg] at h0
    exact h0
  have hsK_lt : ‖s (K : ℤ)‖ < 1 + Cstar := by
    have hTa : ‖(T ^ (K : ℤ)) a‖ ≤ Cstar := by
      calc ‖(T ^ (K : ℤ)) a‖ ≤ Cstar * ‖a‖ := hL_upper a ha_L (K : ℤ)
        _ ≤ Cstar * 1 := mul_le_mul_of_nonneg_left ha0_lt.le hCstar_pos.le
        _ = Cstar := mul_one Cstar
    have htri : ‖s (K : ℤ)‖ ≤ ‖s (K : ℤ) - (T ^ (K : ℤ)) a‖ + ‖(T ^ (K : ℤ)) a‖ := by
      have heq : s (K : ℤ) = (s (K : ℤ) - (T ^ (K : ℤ)) a) + (T ^ (K : ℤ)) a := by abel
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    linarith [ha_norm (K : ℤ)]
  have hsK_ge : (K : ℝ) * d ≤ ‖s (K : ℤ)‖ := by
    have hcK : coeff (K : ℤ) = (K : ℤ) := by dsimp [coeff]; omega
    have hK_nonneg : 0 ≤ (K : ℝ) * η := by positivity
    dsimp [s, d]
    rw [hcK, Int.cast_natCast, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hK_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hL_lower v₀ hv₀_L (K : ℤ)) hη_pos.le) (Nat.cast_nonneg K)
  linarith

/-- On a finite-dimensional normed space over `ℝ` or `ℂ`, an invertible continuous linear operator
is hyperbolic if and only if it has the two-sided shadowing property. -/
theorem isHyperbolic_finiteDimensional_iff_hasShadowingTVS [FiniteDimensional 𝕜 X]
    (T : X ≃L[𝕜] X) :
    IsHyperbolic (T : X →L[𝕜] X) ↔ HasShadowingTVS T := by
  have : CompleteSpace X := FiniteDimensional.completeSpace 𝕜 X
  rw [isHyperbolic_banach_iff_expansive_and_shadowing]
  exact ⟨And.right, fun h ↦ ⟨isExpansiveCLM_of_hasShadowingTVS_finiteDimensional h, h⟩⟩

/-- On a finite-dimensional normed space over `ℝ` or `ℂ`, an invertible continuous linear operator
is hyperbolic if and only if it has the finite shadowing property. -/
theorem isHyperbolic_finiteDimensional_iff_hasFiniteShadowingTVS [FiniteDimensional 𝕜 X]
    (T : X ≃L[𝕜] X) :
    IsHyperbolic (T : X →L[𝕜] X) ↔ HasFiniteShadowingTVS (T : X →L[𝕜] X) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace 𝕜 X
  rw [isHyperbolic_finiteDimensional_iff_hasShadowingTVS,
    hasShadowingTVS_iff_hasFiniteShadowingTVS_banach]

end FiniteDimensionalShadowing

/-! ### 4. Sufficiency of Topological Stability for Hyperbolicity -/

section TopologicalStabilityToHyperbolicity

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every invertible continuous linear operator on a Banach space over `ℝ` or `ℂ` that is
topologically expansive and has the two-sided shadowing property is topologically stable. -/
theorem isTopologicallyStableTVS_banach_of_expansive_and_shadowing [CompleteSpace X]
    {T : X ≃L[𝕜] X} (hexp : Dynamics.IsExpansiveCLM T) (hshad : HasShadowingTVS T) :
    IsTopologicallyStableTVS T :=
  (isHyperbolic_of_expansive_and_shadowing_normed hexp hshad).isGenHyperbolic
    |>.isTopologicallyStableTVS_banach

/-- Every invertible continuous linear operator on a Banach space over `ℝ` or `ℂ` that is
metrically two-sided expansive and has the two-sided shadowing property is topologically stable. -/
theorem isTopologicallyStableTVS_banach_of_twoSidedExpansive_and_shadowing [CompleteSpace X]
    {T : X ≃L[𝕜] X} (hexp : Dynamics.IsTwoSidedExpansive T.toHomeomorph)
    (hshad : HasShadowingTVS T) :
    IsTopologicallyStableTVS T :=
  isTopologicallyStableTVS_banach_of_expansive_and_shadowing
    ((isTwoSidedExpansive_normed_iff_isExpansiveCLM T).mp hexp) hshad

/-- Every topologically stable and topologically expansive invertible continuous linear operator on
a Banach space over `ℝ` or `ℂ` is hyperbolic. -/
theorem IsTopologicallyStableTVS.isHyperbolic_banach_of_isExpansiveCLM [CompleteSpace X]
    {T : X ≃L[𝕜] X} (hT : IsTopologicallyStableTVS T) (hexp : Dynamics.IsExpansiveCLM T) :
    IsHyperbolic (T : X →L[𝕜] X) :=
  isHyperbolic_of_expansive_and_shadowing_normed hexp hT.hasShadowingTVS_banach

/-- Every topologically stable and metrically two-sided expansive invertible continuous linear
operator on a Banach space over `ℝ` or `ℂ` is hyperbolic. -/
theorem IsTopologicallyStableTVS.isHyperbolic_banach_of_isTwoSidedExpansive [CompleteSpace X]
    {T : X ≃L[𝕜] X} (hT : IsTopologicallyStableTVS T)
    (hexp : Dynamics.IsTwoSidedExpansive T.toHomeomorph) :
    IsHyperbolic (T : X →L[𝕜] X) :=
  hT.isHyperbolic_banach_of_isExpansiveCLM
    ((isTwoSidedExpansive_normed_iff_isExpansiveCLM T).mp hexp)

/-- **Banach-space characterization of hyperbolicity via topological expansivity and topological
stability**: an invertible continuous linear operator `T : X ≃L[𝕜] X` on a Banach space `X` over
`ℝ` or `ℂ` is hyperbolic if and only if it is topologically expansive and topologically stable. -/
theorem isHyperbolic_banach_iff_expansive_and_topologicallyStable [CompleteSpace X]
    (T : X ≃L[𝕜] X) :
    IsHyperbolic (T : X →L[𝕜] X) ↔ Dynamics.IsExpansiveCLM T ∧ IsTopologicallyStableTVS T := by
  refine ⟨fun hT ↦ ⟨((isHyperbolic_banach_iff_expansive_and_shadowing T).mp hT).1,
    hT.isGenHyperbolic.isTopologicallyStableTVS_banach⟩,
    fun ⟨hexp, hstab⟩ ↦ hstab.isHyperbolic_banach_of_isExpansiveCLM hexp⟩

/-- **Banach-space characterization of hyperbolicity via metric expansivity and topological
stability**: an invertible continuous linear operator `T : X ≃L[𝕜] X` on a Banach space `X` over
`ℝ` or `ℂ` is hyperbolic if and only if `T.toHomeomorph` is metrically two-sided expansive and `T`
is topologically stable. -/
theorem isHyperbolic_banach_iff_twoSidedExpansive_and_topologicallyStable [CompleteSpace X]
    (T : X ≃L[𝕜] X) :
    IsHyperbolic (T : X →L[𝕜] X) ↔
      Dynamics.IsTwoSidedExpansive T.toHomeomorph ∧ IsTopologicallyStableTVS T := by
  rw [isHyperbolic_banach_iff_expansive_and_topologicallyStable,
    isTwoSidedExpansive_normed_iff_isExpansiveCLM]

/-- Every topologically stable invertible continuous linear operator on a finite-dimensional normed
space over `ℝ` or `ℂ` is hyperbolic. -/
theorem IsTopologicallyStableTVS.isHyperbolic_of_finiteDimensional [FiniteDimensional 𝕜 X]
    {T : X ≃L[𝕜] X} (hT : IsTopologicallyStableTVS T) :
    IsHyperbolic (T : X →L[𝕜] X) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace 𝕜 X
  exact (isHyperbolic_finiteDimensional_iff_hasShadowingTVS T).mpr hT.hasShadowingTVS_banach

/-- **Finite-dimensional equivalence of hyperbolicity and topological stability**: on a
finite-dimensional normed space `X` over `ℝ` or `ℂ`, an invertible continuous linear operator
`T : X ≃L[𝕜] X` is hyperbolic if and only if it is topologically stable. -/
theorem isHyperbolic_finiteDimensional_iff_topologicallyStable [FiniteDimensional 𝕜 X]
    (T : X ≃L[𝕜] X) :
    IsHyperbolic (T : X →L[𝕜] X) ↔ IsTopologicallyStableTVS T := by
  have : CompleteSpace X := FiniteDimensional.completeSpace 𝕜 X
  exact ⟨fun hT ↦ hT.isGenHyperbolic.isTopologicallyStableTVS_banach,
    fun hstab ↦ hstab.isHyperbolic_of_finiteDimensional⟩

end TopologicalStabilityToHyperbolicity

end Papers.arxiv_2403_02843
