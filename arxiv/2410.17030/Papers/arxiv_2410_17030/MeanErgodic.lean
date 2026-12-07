module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkursun-Ozcan,
   Svetlana Gorokhova, "Collective order boundedness of sets of operators between ordered vector
   spaces", arXiv:2410.17030 (v4), https://arxiv.org/abs/2410.17030v4. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17030.Semigroups
public import TauCeti.Analysis.Semigroups.Group.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Semigroups.Group.Generator

/-!
# Mean Ergodicity of Collectively Almost Order Bounded Semigroups on Ordered Banach Spaces

This module formalizes the mean-ergodic consequences of `Theorem 3.2` in `arXiv:2410.17030v4` across
all four one-parameter semigroup index sets `J = ℕ, ℤ, ℝ≥0, ℝ` on ordered Banach spaces with closed
generating cones and weakly compact order intervals. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `tendsto_cesaro_of_isCollAlmostOrderBounded`: mean ergodicity of discrete semigroups `(T ^ n)`
  (`J = ℕ`) when `{T ^ n | n : ℕ}` is collectively almost order bounded.
- `tendsto_cesaro_int_of_isCollAlmostOrderBounded`: mean ergodicity (forward, backward, and
  two-sided Cesàro averages) of discrete groups `(T_k)_{k ∈ ℤ}` when `{T_k | k : ℤ}` is
  collectively almost order bounded.
- `tendsto_cesaroAverage_of_isCollAlmostOrderBounded`: mean ergodicity of strongly continuous
  semigroups `(S_t)_{t ≥ 0}` when `{S_t | t : ℝ≥0}` is collectively almost order bounded.
- `tendsto_cesaroAverage_group_of_isCollAlmostOrderBounded`: mean ergodicity (forward, backward,
  and two-sided Cesàro averages) of strongly continuous groups `(U_t)_{t ∈ ℝ}` when `{U_t | t : ℝ}`
  is collectively almost order bounded.

## Source correspondence

- `Section 3` (`arXiv:2410.17030v4`, lines 438–447, 468–485): one-parameter semigroups over
  `J = ℤ_+, ℤ, ℝ_+, ℝ` and mean-ergodic specialization of `Theorem 3.2`:
  `tendsto_cesaro_of_isCollAlmostOrderBounded`, `tendsto_cesaro_int_of_isCollAlmostOrderBounded`,
  `tendsto_cesaroAverage_of_isCollAlmostOrderBounded`,
  `tendsto_cesaroAverage_group_of_isCollAlmostOrderBounded`.

## Formalization Notes

None.
-/

public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2410_17030

/-! ### Internal Helpers for Generators and Two-Sided Sums -/

section Helpers

private lemma range_neg_linearPMap {X : Type*} [AddCommGroup X] [Module ℝ X] (A : X →ₗ.[ℝ] X) :
    PaperLib.LinearPMap.range (-A) = PaperLib.LinearPMap.range A := by
  rw [PaperLib.LinearPMap.range_def, PaperLib.LinearPMap.range_def]
  ext y
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    have hxdom : x.1 ∈ A.domain := by rw [← LinearPMap.neg_domain A]; exact x.2
    refine ⟨-⟨x.1, hxdom⟩, ?_⟩
    change A (-⟨x.1, hxdom⟩) = _
    rw [LinearPMap.map_neg A ⟨x.1, hxdom⟩, ← hx]
    change -(A ⟨x.1, hxdom⟩) = (-A) x
    rw [LinearPMap.neg_apply]
    rfl
  · rintro ⟨x, hx⟩
    have hxneg : -x.1 ∈ (-A).domain := by
      rw [LinearPMap.neg_domain A]
      exact A.domain.neg_mem x.2
    refine ⟨⟨-x.1, hxneg⟩, ?_⟩
    change (-A) ⟨-x.1, hxneg⟩ = _
    rw [LinearPMap.neg_apply, ← hx]
    have hdom : (⟨-x.1, A.domain.neg_mem x.2⟩ : A.domain) = -x := rfl
    change -(A ⟨-x.1, A.domain.neg_mem x.2⟩) = A x
    rw [hdom, LinearPMap.map_neg A x, neg_neg]

private lemma sum_Icc_neg_self_eq_range {X : Type*} [AddCommGroup X]
    (T : ℤ → X) {x₀ : X} (hT0 : T 0 = x₀) (n : ℕ) :
    (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), T j) + x₀ =
      (∑ j ∈ Finset.range (n + 1), T (j : ℤ)) +
        (∑ j ∈ Finset.range (n + 1), T (-(j : ℤ))) := by
  induction n with
  | zero =>
    simp [hT0]
  | succ m ih =>
    let lo : ℤ := -((m + 1 : ℕ) : ℤ)
    let hi : ℤ := ((m + 1 : ℕ) : ℤ)
    have hlo_not : lo ∉ insert hi (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, lo, hi]
      omega
    have hhi_not : hi ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc, hi]
      omega
    have hIcc_eq : Finset.Icc lo hi = insert lo (insert hi (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, lo, hi]
      omega
    calc (∑ j ∈ Finset.Icc lo hi, T j) + x₀
        = T lo + (T hi + ((∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), T j) + x₀)) := by
            rw [hIcc_eq, Finset.sum_insert hlo_not, Finset.sum_insert hhi_not]; abel
      _ = T lo + (T hi + ((∑ j ∈ Finset.range (m + 1), T (j : ℤ)) +
            (∑ j ∈ Finset.range (m + 1), T (-(j : ℤ))))) := by rw [ih]
      _ = (∑ j ∈ Finset.range (m + 2), T (j : ℤ)) +
            (∑ j ∈ Finset.range (m + 2), T (-(j : ℤ))) := by
            rw [Finset.sum_range_succ (fun j : ℕ ↦ T (j : ℤ)) (m + 1),
              Finset.sum_range_succ (fun j : ℕ ↦ T (-(j : ℤ))) (m + 1)]
            dsimp only [lo, hi]
            abel

end Helpers

/-! ### Mean Ergodicity on Ordered Banach Spaces with Weakly Compact Order Intervals -/

section OrderedBanachMeanErgodic

/-- Discrete-time (`J = ℕ`) mean ergodicity on an ordered Banach space `X` with a closed
generating cone and weakly compact order intervals, whenever `{T ^ n | n : ℕ}` is collectively
almost order bounded. -/
theorem tendsto_cesaro_of_isCollAlmostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (hIcc : ∀ a b : X, IsCompact (toWeakSpace ℝ X '' Set.Icc a b))
    {T : X →L[ℝ] X}
    (haob : IsCollAlmostOrderBounded
      (Set.range fun n : ℕ ↦ ((T ^ n : X →L[ℝ] X) : X →ₗ[ℝ] X))) :
    ∃ P : X →L[ℝ] X,
      P.comp P = P ∧
      T.comp P = P ∧
      P.comp T = P ∧
      ∀ x : X, Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (T ^ j) x)
        atTop (𝓝 (P x)) := by
  let 𝒢 : Set (X →L[ℝ] X) := Set.range (fun n : ℕ ↦ T ^ n)
  have h𝒢 : IsCommOpSemigroup 𝒢 := (isCommOpSemigroup_iff 𝒢).mpr
    ⟨⟨T ^ 0, 0, rfl⟩,
      by rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
         exact ⟨m + n, by dsimp only; rw [pow_add, ContinuousLinearMap.mul_def]⟩,
      by rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
         dsimp only; rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
           ← pow_add, ← pow_add, add_comm]⟩
  have haob' : IsCollAlmostOrderBounded ((fun S : X →L[ℝ] X ↦ (S : X →ₗ[ℝ] X)) '' 𝒢) := by
    have himg : ((fun S : X →L[ℝ] X ↦ (S : X →ₗ[ℝ] X)) '' 𝒢) =
        Set.range (fun n : ℕ ↦ ((T ^ n : X →L[ℝ] X) : X →ₗ[ℝ] X)) := by
      ext f; simp [𝒢]
    rwa [himg]
  obtain ⟨h𝒮₀, horb'⟩ :=
    isBoundedCommConvexOpSemigroup_convexHull_of_isCollAlmostOrderBounded
      hclosed hgen hIcc h𝒢 haob'
  obtain ⟨M, hM, h𝒮₀_bdd⟩ := h𝒮₀.bounded
  have hpbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖T ^ n‖ ≤ M :=
    ⟨M, hM, fun n ↦ h𝒮₀_bdd (T ^ n) (subset_convexHull ℝ 𝒢 ⟨n, rfl⟩)⟩
  have horb : ∀ x : X, IsCompact (closure (toWeakSpace ℝ X ''
      convexHull ℝ {y : X | ∃ n : ℕ, (T ^ n) x = y})) := fun x ↦ by
    rw [← eval_convexHull_range (fun n : ℕ ↦ T ^ n) x]
    exact horb' x
  let 𝒮₀ := convexHull ℝ (Set.range (fun n : ℕ ↦ T ^ n))
  let h𝒮₁ := OperatorSemigroups.isBoundedCommConvexOpSemigroup_pow_convexHull
    hpbd.choose_spec.1 hpbd.choose_spec.2
  let horb₁ : ∀ z : X, IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ S ∈ 𝒮₀, S z = y})) :=
    fun z ↦ by rw [eval_convexHull_range (fun n : ℕ ↦ T ^ n) z]; exact horb z
  let P := OperatorSemigroups.eberleinProj 𝒮₀ h𝒮₁ horb₁
  have hTmem : T ∈ 𝒮₀ := subset_convexHull ℝ _ ⟨1, pow_one T⟩
  refine ⟨P, OperatorSemigroups.eberleinProj_comp_eberleinProj 𝒮₀ h𝒮₁ horb₁, ?_, ?_,
    fun x ↦ OperatorSemigroups.tendsto_cesaro_eberleinProj hpbd horb x⟩
  · ext x; exact OperatorSemigroups.apply_eberleinProj_eq_self 𝒮₀ h𝒮₁ horb₁ hTmem x
  · exact OperatorSemigroups.eberleinProj_comp_of_mem 𝒮₀ h𝒮₁ horb₁ hTmem

/-- Discrete-time (`J = ℤ`) mean ergodicity on an ordered Banach space `X` with a closed
generating cone and weakly compact order intervals: forward, backward, and two-sided symmetric
Cesàro averages converge strongly to an ergodic projection whenever `{T k | k : ℤ}` is
collectively almost order bounded. -/
theorem tendsto_cesaro_int_of_isCollAlmostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (hIcc : ∀ a b : X, IsCompact (toWeakSpace ℝ X '' Set.Icc a b))
    {T : ℤ → X →L[ℝ] X} (hT0 : T 0 = 1)
    (hTadd : ∀ m n : ℤ, T (m + n) = (T m).comp (T n))
    (haob : IsCollAlmostOrderBounded
      (Set.range fun k : ℤ ↦ ((T k : X →L[ℝ] X) : X →ₗ[ℝ] X))) :
    ∃ P : X →L[ℝ] X,
      P.comp P = P ∧
      (∀ k : ℤ, (T k).comp P = P ∧ P.comp (T k) = P) ∧
      ∀ x : X,
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (j : ℤ) x)
          atTop (𝓝 (P x)) ∧
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (-(j : ℤ)) x)
          atTop (𝓝 (P x)) ∧
        Tendsto
          (fun n : ℕ ↦
            ((2 * (n : ℝ) + 1)⁻¹) • ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), T j x)
          atTop (𝓝 (P x)) := by
  let 𝒢 : Set (X →L[ℝ] X) := Set.range T
  have h𝒢 : IsCommOpSemigroup 𝒢 := (isCommOpSemigroup_iff 𝒢).mpr
    ⟨⟨T 0, 0, rfl⟩,
      by rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩; exact ⟨m + n, hTadd m n⟩,
      by rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩; rw [← hTadd m n, ← hTadd n m, add_comm]⟩
  have haob' : IsCollAlmostOrderBounded ((fun S : X →L[ℝ] X ↦ (S : X →ₗ[ℝ] X)) '' 𝒢) := by
    have himg : ((fun S : X →L[ℝ] X ↦ (S : X →ₗ[ℝ] X)) '' 𝒢) =
        Set.range (fun k : ℤ ↦ ((T k : X →L[ℝ] X) : X →ₗ[ℝ] X)) := by
      ext f; simp [𝒢]
    rwa [himg]
  obtain ⟨h𝒮₀, horb₀⟩ :=
    isBoundedCommConvexOpSemigroup_convexHull_of_isCollAlmostOrderBounded
      hclosed hgen hIcc h𝒢 haob'
  obtain ⟨M, hM, h𝒮₀_bdd⟩ := h𝒮₀.bounded
  let P := OperatorSemigroups.eberleinProj (convexHull ℝ 𝒢) h𝒮₀ horb₀
  have hTP_all : ∀ k : ℤ, (T k).comp P = P ∧ P.comp (T k) = P := fun k ↦ by
    have hk : T k ∈ convexHull ℝ 𝒢 := subset_convexHull ℝ 𝒢 ⟨k, rfl⟩
    exact ⟨by ext z; exact OperatorSemigroups.apply_eberleinProj_eq_self _ h𝒮₀ horb₀ hk z,
      OperatorSemigroups.eberleinProj_comp_of_mem _ h𝒮₀ horb₀ hk⟩
  refine ⟨P, OperatorSemigroups.eberleinProj_comp_eberleinProj _ h𝒮₀ horb₀, hTP_all, fun x ↦ ?_⟩
  let Rng : Submodule ℝ X := LinearMap.range ((1 : X →L[ℝ] X) - T 1).toLinearMap
  have hsub_mem_Rng : ∀ k : ℤ, x - T k x ∈ Rng := fun k ↦ by
    rcases le_or_gt 0 k with hk | hk
    · lift k to ℕ using hk
      refine ⟨∑ i ∈ Finset.range k, T (i : ℤ) x, ?_⟩
      simp only [ContinuousLinearMap.coe_coe, sub_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, _root_.map_sum]
      have hshift : ∑ i ∈ Finset.range k, (T (i : ℤ) x - T ((i + 1 : ℕ) : ℤ) x) =
          ∑ i ∈ Finset.range k, (T (i : ℤ) x - T 1 (T (i : ℤ) x)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          have heq : ((i + 1 : ℕ) : ℤ) = 1 + (i : ℤ) := by omega
          rw [heq, hTadd, ContinuousLinearMap.comp_apply]
      rw [← hshift, Finset.sum_range_sub' (fun i : ℕ ↦ T (i : ℤ) x) k]
      simp [hT0]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
      subst hm
      refine ⟨-∑ i ∈ Finset.range m, T (-((i + 1 : ℕ) : ℤ)) x, ?_⟩
      simp only [ContinuousLinearMap.coe_coe, sub_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, map_neg, _root_.map_sum]
      have hshift :
          -∑ i ∈ Finset.range m,
              (T (-((i + 1 : ℕ) : ℤ)) x - T 1 (T (-((i + 1 : ℕ) : ℤ)) x)) =
            ∑ i ∈ Finset.range m, (T (-(i : ℤ)) x - T (-((i + 1 : ℕ) : ℤ)) x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have heq : (1 : ℤ) + -((i + 1 : ℕ) : ℤ) = -(i : ℤ) := by omega
        rw [← ContinuousLinearMap.comp_apply, ← hTadd, heq, neg_sub]
      rw [hshift, Finset.sum_range_sub' (fun i : ℕ ↦ T (-(i : ℤ)) x) m]
      simp [hT0]
  have hxP_cl : x - P x ∈ closure (Rng : Set X) := by
    have hconv_mem : ∀ S ∈ convexHull ℝ 𝒢, x - S x ∈ Rng := fun S hS ↦ by
      have hconv : Convex ℝ {U : X →L[ℝ] X | x - U x ∈ Rng} := by
        intro U hU V hV a b ha hb hab
        simp only [Set.mem_ofPred_eq, add_apply, smul_apply] at hU hV ⊢
        have hdecomp : x - (a • U x + b • V x) = a • (x - U x) + b • (x - V x) := by
          calc x - (a • U x + b • V x) = (a + b) • x - (a • U x + b • V x) := by
                rw [hab, one_smul]
            _ = a • (x - U x) + b • (x - V x) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [hdecomp]; exact Rng.add_mem (Rng.smul_mem a hU) (Rng.smul_mem b hV)
      exact convexHull_min (by rintro _ ⟨k, rfl⟩; exact hsub_mem_Rng k) hconv hS
    have himg : (fun y : X ↦ x - y) '' {y : X | ∃ S ∈ convexHull ℝ 𝒢, S x = y} ⊆
        (Rng : Set X) := by
      rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩; exact hconv_mem S hS
    exact closure_mono himg (image_closure_subset_closure_image (continuous_const.sub continuous_id)
      ⟨P x, OperatorSemigroups.eberleinProj_apply_mem_closure_orbit _ h𝒮₀ horb₀ x, rfl⟩)
  have h_ergodic_limit :
      ∀ (A : ℕ → X →L[ℝ] X),
        (∀ n : ℕ, ‖A n‖ ≤ M) →
        (∀ n : ℕ, 1 ≤ n → A n (P x) = P x) →
        (∀ z ∈ (Rng : Set X), Tendsto (fun n : ℕ ↦ A n z) atTop (𝓝 0)) →
        Tendsto (fun n : ℕ ↦ A n x) atTop (𝓝 (P x)) := by
    intro A hA_norm hAP hRng_zero
    have hAxP_zero : Tendsto (fun n : ℕ ↦ A n (x - P x)) atTop (𝓝 0) := by
      let M₁ : ℝ := max 1 M
      have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le (le_max_left 1 M)
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨z, hzR, hxz⟩ := Metric.mem_closure_iff.mp hxP_cl (ε / (2 * M₁))
        (div_pos hε (mul_pos zero_lt_two hM₁_pos))
      rw [dist_eq_norm] at hxz
      filter_upwards [(Metric.tendsto_nhds.mp (hRng_zero z hzR)) (ε / 2) (half_pos hε)] with n hn
      rw [dist_zero_right] at hn ⊢
      calc ‖A n (x - P x)‖ = ‖A n ((x - P x) - z) + A n z‖ := by
            rw [← _root_.map_add, sub_add_cancel]
        _ ≤ ‖A n ((x - P x) - z)‖ + ‖A n z‖ := norm_add_le _ _
        _ ≤ M₁ * ‖(x - P x) - z‖ + ‖A n z‖ := add_le_add (((A n).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right ((hA_norm n).trans (le_max_right 1 M)) (norm_nonneg _)))
            le_rfl
        _ < M₁ * (ε / (2 * M₁)) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hxz hM₁_pos) hn
        _ = ε := by have := hM₁_pos.ne'; field_simp; ring
    have hlim := tendsto_const_nhds (x := P x).add hAxP_zero; rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hsplit : A n x = A n (P x) + A n (x - P x) := by
      rw [← _root_.map_add, add_sub_cancel]
    rw [hsplit, hAP n hn]
  let A_fwd : ℕ → X →L[ℝ] X := fun n ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (j : ℤ)
  have hA_fwd_norm : ∀ n : ℕ, ‖A_fwd n‖ ≤ M := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [A_fwd, hM]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      dsimp only [A_fwd]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos]
      calc (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n, T (j : ℤ)‖
          ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖T (j : ℤ)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _j ∈ Finset.range n, M := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ h𝒮₀_bdd _ (subset_convexHull ℝ 𝒢 ⟨(j : ℤ), rfl⟩))
            (inv_nonneg.mpr hn_pos.le)
        _ = M := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hA_fwd_fix : ∀ n : ℕ, 1 ≤ n → A_fwd n (P x) = P x := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hfix : ∀ j : ℕ, T (j : ℤ) (P x) = P x := fun j ↦
      DFunLike.congr_fun (hTP_all (j : ℤ)).1 x
    dsimp only [A_fwd]
    simp only [smul_apply, sum_apply, hfix, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℝ n (P x), smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  have hA_fwd_rng : ∀ z ∈ (Rng : Set X), Tendsto (fun n : ℕ ↦ A_fwd n z) atTop (𝓝 0) := by
    rintro _ ⟨u, rfl⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun n : ℕ ↦ ((2 * M) * ‖u‖) / (n : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hAn : A_fwd n (((1 : X →L[ℝ] X) - T 1).toLinearMap u) =
        ((n : ℝ)⁻¹) • (u - T (n : ℤ) u) := by
      dsimp only [A_fwd]
      simp only [smul_apply, sum_apply, ContinuousLinearMap.coe_coe, sub_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      congr 1
      have hshift : ∑ j ∈ Finset.range n, (T (j : ℤ) u - T ((j + 1 : ℕ) : ℤ) u) =
          ∑ j ∈ Finset.range n, T (j : ℤ) (u - T 1 u) :=
        Finset.sum_congr rfl fun j _ ↦ by
          have heq : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by omega
          rw [_root_.map_sub, ← ContinuousLinearMap.comp_apply, ← hTadd, heq]
      rw [← hshift, Finset.sum_range_sub' (fun j : ℕ ↦ T (j : ℤ) u) n]
      simp [hT0]
    rw [hAn, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos]
    have hM0 : ‖(1 : X →L[ℝ] X)‖ ≤ M := h𝒮₀_bdd 1 (hT0 ▸ subset_convexHull ℝ 𝒢 ⟨0, rfl⟩)
    have hnu : ‖u - T (n : ℤ) u‖ ≤ (2 * M) * ‖u‖ := by
      have hu1 : ‖u‖ ≤ M * ‖u‖ := by
        calc ‖u‖ = ‖(1 : X →L[ℝ] X) u‖ := by simp
          _ ≤ ‖(1 : X →L[ℝ] X)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
          _ ≤ M * ‖u‖ := mul_le_mul_of_nonneg_right hM0 (norm_nonneg u)
      have hu2 : ‖T (n : ℤ) u‖ ≤ M * ‖u‖ :=
        ((T (n : ℤ)).le_opNorm u).trans (mul_le_mul_of_nonneg_right
          (h𝒮₀_bdd _ (subset_convexHull ℝ 𝒢 ⟨(n : ℤ), rfl⟩)) (norm_nonneg u))
      calc ‖u - T (n : ℤ) u‖ ≤ ‖u‖ + ‖T (n : ℤ) u‖ := norm_sub_le _ _
        _ ≤ M * ‖u‖ + M * ‖u‖ := add_le_add hu1 hu2
        _ = (2 * M) * ‖u‖ := by ring
    exact (mul_le_mul_of_nonneg_left hnu (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)
  have h_fwd : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (j : ℤ) x)
      atTop (𝓝 (P x)) := by
    simpa [A_fwd] using h_ergodic_limit A_fwd hA_fwd_norm hA_fwd_fix hA_fwd_rng
  let A_bwd : ℕ → X →L[ℝ] X := fun n ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (-(j : ℤ))
  have hA_bwd_norm : ∀ n : ℕ, ‖A_bwd n‖ ≤ M := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [A_bwd, hM]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      dsimp only [A_bwd]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos]
      calc (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n, T (-(j : ℤ))‖
          ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖T (-(j : ℤ))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _j ∈ Finset.range n, M := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ h𝒮₀_bdd _ (subset_convexHull ℝ 𝒢 ⟨-(j : ℤ), rfl⟩))
            (inv_nonneg.mpr hn_pos.le)
        _ = M := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hA_bwd_fix : ∀ n : ℕ, 1 ≤ n → A_bwd n (P x) = P x := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hfix : ∀ j : ℕ, T (-(j : ℤ)) (P x) = P x := fun j ↦
      DFunLike.congr_fun (hTP_all (-(j : ℤ))).1 x
    dsimp only [A_bwd]
    simp only [smul_apply, sum_apply, hfix, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℝ n (P x), smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  have hA_bwd_rng : ∀ z ∈ (Rng : Set X), Tendsto (fun n : ℕ ↦ A_bwd n z) atTop (𝓝 0) := by
    rintro _ ⟨u, rfl⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun n : ℕ ↦ ((2 * M) * ‖u‖) / (n : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hAn : A_bwd n (((1 : X →L[ℝ] X) - T 1).toLinearMap u) =
        ((n : ℝ)⁻¹) • (T (1 - (n : ℤ)) u - T 1 u) := by
      dsimp only [A_bwd]
      simp only [smul_apply, sum_apply, ContinuousLinearMap.coe_coe, sub_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      congr 1
      let g : ℕ → X := fun j ↦ T (1 - (j : ℤ)) u
      have hshift : ∑ j ∈ Finset.range n, (g (j + 1) - g j) =
          ∑ j ∈ Finset.range n, T (-(j : ℤ)) (u - T 1 u) :=
        Finset.sum_congr rfl fun j _ ↦ by
          have heq1 : (1 - ((j + 1 : ℕ) : ℤ)) = -(j : ℤ) := by omega
          have heq2 : (1 - (j : ℤ)) = -(j : ℤ) + 1 := by omega
          dsimp only [g]
          rw [heq1, heq2, hTadd, ContinuousLinearMap.comp_apply, _root_.map_sub]
      rw [← hshift, Finset.sum_range_sub g n]
      simp [g]
    rw [hAn, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos]
    have hnu : ‖T (1 - (n : ℤ)) u - T 1 u‖ ≤ (2 * M) * ‖u‖ := by
      have hu1 : ‖T (1 - (n : ℤ)) u‖ ≤ M * ‖u‖ :=
        ((T (1 - (n : ℤ))).le_opNorm u).trans (mul_le_mul_of_nonneg_right
          (h𝒮₀_bdd _ (subset_convexHull ℝ 𝒢 ⟨1 - (n : ℤ), rfl⟩)) (norm_nonneg u))
      have hu2 : ‖T 1 u‖ ≤ M * ‖u‖ :=
        ((T 1).le_opNorm u).trans (mul_le_mul_of_nonneg_right
          (h𝒮₀_bdd _ (subset_convexHull ℝ 𝒢 ⟨1, rfl⟩)) (norm_nonneg u))
      calc ‖T (1 - (n : ℤ)) u - T 1 u‖ ≤ ‖T (1 - (n : ℤ)) u‖ + ‖T 1 u‖ := norm_sub_le _ _
        _ ≤ M * ‖u‖ + M * ‖u‖ := add_le_add hu1 hu2
        _ = (2 * M) * ‖u‖ := by ring
    exact (mul_le_mul_of_nonneg_left hnu (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)
  have h_bwd : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (-(j : ℤ)) x)
      atTop (𝓝 (P x)) := by
    simpa [A_bwd] using h_ergodic_limit A_bwd hA_bwd_norm hA_bwd_fix hA_bwd_rng
  have h_symm :
      Tendsto
        (fun n : ℕ ↦
          ((2 * (n : ℝ) + 1)⁻¹) • ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), T j x)
        atTop (𝓝 (P x)) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) = (1 + (n : ℝ)⁻¹) / (2 + (n : ℝ)⁻¹) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        field_simp [hn0]
      refine Tendsto.congr' (Filter.EventuallyEq.symm heq) ?_
      have hnum : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hden : Tendsto (fun n : ℕ ↦ (2 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (2 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hdiv : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + (n : ℝ)⁻¹) / ((2 : ℝ) + (n : ℝ)⁻¹))
          atTop (𝓝 ((1 + 0) / (2 + 0))) := hnum.div hden (by norm_num)
      simpa using hdiv
    have hinv0 : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ (2 * (n : ℝ) + 1)⁻¹) =
          fun n : ℕ ↦ ((2 : ℝ) * (n : ℝ) + 1)⁻¹ := rfl
      rw [heq]
      refine tendsto_inv_atTop_zero.comp ?_
      exact ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
    have hf1 := hratio.smul (h_fwd.comp (tendsto_add_atTop_nat 1))
    have hf2 := hratio.smul (h_bwd.comp (tendsto_add_atTop_nat 1))
    have hx0 : Tendsto (fun n : ℕ ↦ ((2 * (n : ℝ) + 1)⁻¹) • x) atTop (𝓝 ((0 : ℝ) • x)) :=
      hinv0.smul_const x
    have hcomb := (hf1.add hf2).sub hx0
    have hlim_eq : ((1 / 2 : ℝ) • P x + (1 / 2 : ℝ) • P x) - (0 : ℝ) • x = P x := by
      rw [zero_smul, sub_zero, ← add_smul]
      norm_num
    rw [hlim_eq] at hcomb
    refine hcomb.congr fun n ↦ ?_
    have hsum := sum_Icc_neg_self_eq_range (fun k : ℤ ↦ T k x)
      (by rw [hT0, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]) n
    have hIcc : ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), T j x =
        ((∑ j ∈ Finset.range (n + 1), T (j : ℤ) x) +
          (∑ j ∈ Finset.range (n + 1), T (-(j : ℤ)) x)) - x :=
      eq_sub_of_add_eq hsum
    dsimp only [Function.comp_def]
    rw [hIcc, smul_sub, smul_add]
    congr 1
    congr 1
    · rw [smul_smul]
      congr 1
      push_cast
      field_simp
    · rw [smul_smul]
      congr 1
      push_cast
      field_simp
  exact ⟨h_fwd, h_bwd, h_symm⟩

/-- Continuous-time (`J = ℝ≥0`) `C₀`-semigroup mean ergodicity on an ordered Banach space `X` with
a closed generating cone and weakly compact order intervals, whenever `{S t | t : ℝ≥0}` is
collectively almost order bounded. -/
theorem tendsto_cesaroAverage_of_isCollAlmostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (hIcc : ∀ a b : X, IsCompact (toWeakSpace ℝ X '' Set.Icc a b))
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (haob : IsCollAlmostOrderBounded
      (Set.range fun t : ℝ≥0 ↦ ((S t : X →L[ℝ] X) : X →ₗ[ℝ] X))) :
    ∃ P : X →L[ℝ] X,
      P.comp P = P ∧
      (∀ t : ℝ≥0, (S t).comp P = P ∧ P.comp (S t) = P) ∧
      ∀ x : X, Tendsto (fun t : ℝ ↦ S.cesaroAverage t x) atTop (𝓝 (P x)) := by
  let 𝒢 : Set (X →L[ℝ] X) := Set.range (fun t : ℝ≥0 ↦ S t)
  have h𝒢 : IsCommOpSemigroup 𝒢 := (isCommOpSemigroup_iff 𝒢).mpr
    ⟨⟨S 0, 0, rfl⟩,
      by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact ⟨s + t, by dsimp only; rw [S.map_add]⟩,
      by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; dsimp only; rw [← S.map_add, ← S.map_add, add_comm]⟩
  have haob' : IsCollAlmostOrderBounded ((fun T : X →L[ℝ] X ↦ (T : X →ₗ[ℝ] X)) '' 𝒢) := by
    have himg : ((fun T : X →L[ℝ] X ↦ (T : X →ₗ[ℝ] X)) '' 𝒢) =
        Set.range (fun t : ℝ≥0 ↦ ((S t : X →L[ℝ] X) : X →ₗ[ℝ] X)) := by
      ext f; simp [𝒢]
    rwa [himg]
  obtain ⟨h𝒮₀, horb'⟩ :=
    isBoundedCommConvexOpSemigroup_convexHull_of_isCollAlmostOrderBounded
      hclosed hgen hIcc h𝒢 haob'
  obtain ⟨M, hM, h𝒮₀_bdd⟩ := h𝒮₀.bounded
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ T ∈ convexHull ℝ 𝒢, ‖T‖ ≤ M := ⟨M, hM, h𝒮₀_bdd⟩
  have horb : ∀ x : X, IsCompact (closure (toWeakSpace ℝ X ''
      convexHull ℝ {y : X | ∃ t : ℝ≥0, S t x = y})) := fun x ↦ by
    rw [← eval_convexHull_range (fun t : ℝ≥0 ↦ S t) x]
    exact horb' x
  let 𝒮₀ := convexHull ℝ (Set.range (fun t : ℝ≥0 ↦ S t))
  let h𝒮₁ := OperatorSemigroups.isBoundedCommConvexOpSemigroup_semigroup_convexHull S
    hbdd.choose_spec.1 (fun t ↦ hbdd.choose_spec.2 (S t) (subset_convexHull ℝ _ ⟨t, rfl⟩))
  let horb₁ : ∀ z : X, IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ T ∈ 𝒮₀, T z = y})) :=
    fun z ↦ by rw [eval_convexHull_range (fun t : ℝ≥0 ↦ S t) z]; exact horb z
  let P := OperatorSemigroups.eberleinProj 𝒮₀ h𝒮₁ horb₁
  refine ⟨P, OperatorSemigroups.eberleinProj_comp_eberleinProj 𝒮₀ h𝒮₁ horb₁, fun t ↦ ?_,
    fun x ↦ S.tendsto_cesaroAverage_eberleinProj hbdd horb x⟩
  have ht : S t ∈ 𝒮₀ := subset_convexHull ℝ _ ⟨t, rfl⟩
  exact ⟨by ext x; exact OperatorSemigroups.apply_eberleinProj_eq_self 𝒮₀ h𝒮₁ horb₁ ht x,
    OperatorSemigroups.eberleinProj_comp_of_mem 𝒮₀ h𝒮₁ horb₁ ht⟩

/-- Continuous-time (`J = ℝ`) `C₀`-group mean ergodicity on an ordered Banach space `X` with a
closed generating cone and weakly compact order intervals: forward, backward, and two-sided
symmetric Cesàro averages converge strongly to an ergodic projection whenever `{U t | t : ℝ}` is
collectively almost order bounded. -/
theorem tendsto_cesaroAverage_group_of_isCollAlmostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (hIcc : ∀ a b : X, IsCompact (toWeakSpace ℝ X '' Set.Icc a b))
    (U : TauCeti.Semigroups.StronglyContinuousGroup X)
    (haob : IsCollAlmostOrderBounded
      (Set.range fun t : ℝ ↦ ((U t : X →L[ℝ] X) : X →ₗ[ℝ] X))) :
    ∃ P : X →L[ℝ] X,
      P.comp P = P ∧
      (∀ t : ℝ, (U t).comp P = P ∧ P.comp (U t) = P) ∧
      ∀ x : X,
        Tendsto (fun t : ℝ ↦ U.toSemigroup.cesaroAverage t x) atTop (𝓝 (P x)) ∧
        Tendsto (fun t : ℝ ↦ U.reflect.toSemigroup.cesaroAverage t x) atTop (𝓝 (P x)) ∧
        Tendsto (fun t : ℝ ↦ (2 * t)⁻¹ • ∫ s in (-t)..t, U s x) atTop (𝓝 (P x)) := by
  let 𝒢 : Set (X →L[ℝ] X) := Set.range (fun t : ℝ ↦ U t)
  have h𝒢 : IsCommOpSemigroup 𝒢 := (isCommOpSemigroup_iff 𝒢).mpr
    ⟨⟨U 0, 0, rfl⟩,
      by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
         exact ⟨s + t, by dsimp only; rw [TauCeti.Semigroups.StronglyContinuousGroup.map_add]⟩,
      by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
         dsimp only
         rw [← TauCeti.Semigroups.StronglyContinuousGroup.map_add,
           ← TauCeti.Semigroups.StronglyContinuousGroup.map_add, add_comm]⟩
  have haob' : IsCollAlmostOrderBounded ((fun T : X →L[ℝ] X ↦ (T : X →ₗ[ℝ] X)) '' 𝒢) := by
    have himg : ((fun T : X →L[ℝ] X ↦ (T : X →ₗ[ℝ] X)) '' 𝒢) =
        Set.range (fun t : ℝ ↦ ((U t : X →L[ℝ] X) : X →ₗ[ℝ] X)) := by
      ext f; simp [𝒢]
    rwa [himg]
  obtain ⟨h𝒮₀, horb₀⟩ :=
    isBoundedCommConvexOpSemigroup_convexHull_of_isCollAlmostOrderBounded
      hclosed hgen hIcc h𝒢 haob'
  obtain ⟨M, _, h𝒮₀_bdd⟩ := h𝒮₀.bounded
  let P := OperatorSemigroups.eberleinProj (convexHull ℝ 𝒢) h𝒮₀ horb₀
  have hUP_all : ∀ t : ℝ, (U t).comp P = P ∧ P.comp (U t) = P := fun t ↦ by
    have ht : U t ∈ convexHull ℝ 𝒢 := subset_convexHull ℝ 𝒢 ⟨t, rfl⟩
    exact ⟨by ext z; exact OperatorSemigroups.apply_eberleinProj_eq_self _ h𝒮₀ horb₀ ht z,
      OperatorSemigroups.eberleinProj_comp_of_mem _ h𝒮₀ horb₀ ht⟩
  have hU_gb : U.HasGrowthBound 0 (max M 1) :=
    U.hasGrowthBound_of_bound (le_max_right M 1) fun t ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]
      exact (h𝒮₀_bdd (U t) (subset_convexHull ℝ 𝒢 ⟨t, rfl⟩)).trans (le_max_left M 1)
  have h_fwd_gb : U.toSemigroup.HasGrowthBound 0 (max M 1) := hU_gb.toSemigroup
  have h_bwd_gb : U.reflect.toSemigroup.HasGrowthBound 0 (max M 1) := hU_gb.reflect.toSemigroup
  refine ⟨P, OperatorSemigroups.eberleinProj_comp_eberleinProj _ h𝒮₀ horb₀, hUP_all, fun x ↦ ?_⟩
  let ClRng : Submodule ℝ X := (PaperLib.LinearPMap.range U.generator).topologicalClosure
  have h_reflect_rng : PaperLib.LinearPMap.range U.reflect.toSemigroup.generator =
      PaperLib.LinearPMap.range U.generator := by
    rw [← U.reflect.generator_def, U.reflect_generator, range_neg_linearPMap]
  have h_sub_all : ∀ t : ℝ, x - U t x ∈ PaperLib.LinearPMap.range U.generator := fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · have hmem := U.toSemigroup.sub_realOperator_mem_range_generator t x
      rwa [U.toSemigroup_realOperator_of_nonneg ht, ← U.generator_def] at hmem
    · have hmem := U.reflect.toSemigroup.sub_realOperator_mem_range_generator (-t) x
      rw [U.reflect_toSemigroup_realOperator_of_nonneg (neg_nonneg.mpr ht.le), neg_neg,
        h_reflect_rng] at hmem
      exact hmem
  have hxP_cl : x - P x ∈ ClRng := by
    have hconv_mem : ∀ T ∈ convexHull ℝ 𝒢, x - T x ∈ ClRng := fun T hT ↦ by
      have hconv : Convex ℝ {V : X →L[ℝ] X | x - V x ∈ ClRng} := by
        intro V hV W hW a b ha hb hab
        simp only [Set.mem_ofPred_eq, add_apply, smul_apply] at hV hW ⊢
        have hdecomp : x - (a • V x + b • W x) = a • (x - V x) + b • (x - W x) := by
          calc x - (a • V x + b • W x) = (a + b) • x - (a • V x + b • W x) := by
                rw [hab, one_smul]
            _ = a • (x - V x) + b • (x - W x) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [hdecomp]; exact ClRng.add_mem (ClRng.smul_mem a hV) (ClRng.smul_mem b hW)
      refine convexHull_min ?_ hconv hT
      rintro _ ⟨t, rfl⟩
      exact Submodule.le_topologicalClosure _ (h_sub_all t)
    have himg : (fun y : X ↦ x - y) '' {y : X | ∃ T ∈ convexHull ℝ 𝒢, T x = y} ⊆
        (ClRng : Set X) := by
      rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩; exact hconv_mem T hT
    have hcl_mem : x - P x ∈ closure (ClRng : Set X) :=
      closure_mono himg (image_closure_subset_closure_image (continuous_const.sub continuous_id)
        ⟨P x, OperatorSemigroups.eberleinProj_apply_mem_closure_orbit _ h𝒮₀ horb₀ x, rfl⟩)
    rwa [← SetLike.mem_coe, ← (Submodule.isClosed_topologicalClosure _).closure_eq]
  have hP_fwd : P x ∈ U.toSemigroup.fixedSubmodule :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.mem_fixedSubmodule_iff.mpr fun t ↦
      by rw [U.toSemigroup_apply]; exact DFunLike.congr_fun (hUP_all (t : ℝ)).1 x
  have hP_bwd : P x ∈ U.reflect.toSemigroup.fixedSubmodule :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.mem_fixedSubmodule_iff.mpr fun t ↦ by
      rw [U.reflect.toSemigroup_apply, U.reflect_apply]
      exact DFunLike.congr_fun (hUP_all (-(t : ℝ))).1 x
  have h_fwd : Tendsto (fun t : ℝ ↦ U.toSemigroup.cesaroAverage t x) atTop (𝓝 (P x)) := by
    refine (U.toSemigroup.tendsto_cesaroAverage_iff_mem_fixedSubmodule_and_sub_mem h_fwd_gb).mpr
      ⟨hP_fwd, ?_⟩
    simpa only [← U.generator_def] using hxP_cl
  have h_bwd :
      Tendsto (fun t : ℝ ↦ U.reflect.toSemigroup.cesaroAverage t x) atTop (𝓝 (P x)) := by
    refine (U.reflect.toSemigroup.tendsto_cesaroAverage_iff_mem_fixedSubmodule_and_sub_mem
      h_bwd_gb).mpr ⟨hP_bwd, ?_⟩
    simpa only [ClRng, h_reflect_rng] using hxP_cl
  have h_symm : Tendsto (fun t : ℝ ↦ (2 * t)⁻¹ • ∫ s in (-t)..t, U s x) atTop (𝓝 (P x)) := by
    have havg : Tendsto (fun t : ℝ ↦
        (2 : ℝ)⁻¹ • (U.reflect.toSemigroup.cesaroAverage t x + U.toSemigroup.cesaroAverage t x))
        atTop (𝓝 ((2 : ℝ)⁻¹ • (P x + P x))) :=
      (h_bwd.add h_fwd).const_smul (2 : ℝ)⁻¹
    have hlim_eq : (2 : ℝ)⁻¹ • (P x + P x) = P x := by
      rw [← two_smul ℝ (P x), smul_smul]
      norm_num
    rw [hlim_eq] at havg
    refine havg.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ U s x) volume (-t) 0 :=
      (U.continuous_orbit x).intervalIntegrable (-t) 0
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ U s x) volume 0 t :=
      (U.continuous_orbit x).intervalIntegrable 0 t
    have hneg_int : ∫ s in (-t)..0, U s x = ∫ s in (0 : ℝ)..t, U (-s) x := by
      have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) (fun s : ℝ ↦ U s x)
      rw [neg_zero] at hc
      exact hc.symm
    have hpos_eq : ∫ s in (0 : ℝ)..t, U s x = t • U.toSemigroup.cesaroAverage t x := by
      rw [U.toSemigroup.cesaroAverage_of_pos ht, intervalIntegral.integral_of_le ht.le,
        smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [U.toSemigroup_realOperator_of_nonneg hs.1.le]
    have hneg_eq : ∫ s in (0 : ℝ)..t, U (-s) x =
        t • U.reflect.toSemigroup.cesaroAverage t x := by
      rw [U.reflect.toSemigroup.cesaroAverage_of_pos ht, intervalIntegral.integral_of_le ht.le,
        smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [U.reflect_toSemigroup_realOperator_of_nonneg hs.1.le]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hneg_int, hpos_eq, hneg_eq,
      ← smul_add, smul_smul]
    congr 1
    field_simp [ht.ne']
  exact ⟨h_fwd, h_bwd, h_symm⟩

end OrderedBanachMeanErgodic

end Papers.arxiv_2410_17030

end
