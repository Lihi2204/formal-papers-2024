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

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Dynamics.LinearDynamics.Expansivity.Obstructions
public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Topology.CompactOpen.CompactSeminorm
public import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
public import Papers.arxiv_2403_02843.GeneralizedHyperbolic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.TietzeExtension

/-!
# Topological Expansivity, Uniform Expansivity, and Generalized Hyperbolicity

This module formalizes the first part of Section 4 (`\label{ExpSection}`, L1654–1839) and
Remark 44 (L2124–2132) of Nilson C. Bernardes, Blas M. Caraballo, Udayan B. Darji,
Vinícius V. Fávaro, and Alfred Peris, *Generalized hyperbolicity, stability and expansivity for
operators on locally convex spaces* (`arXiv:2403.02843v2`), proved under standard Lean axioms.
Li-Yorke chaos, semi-irregular vectors, Theorem 38, Remark 39, and
Examples 47–48 are formalized in `Papers/arxiv_2403_02843/ExpansivityChaosExamples.lean`.

## Main declarations

- **Normed-space characterizations** (L1662–1671, L1697–1703):
  `isTwoSidedExpansive_normed_iff_sphere_two`,
  `isTwoSidedExpansive_normed_iff_isExpansiveCLM`,
  `isUniformlyExpansiveCLM_normed_iff_exists_nat_sphere_two`.
- **Canonical Fréchet series metric, Example 32, and Remark 34**:
  `frechetSeriesDist`, `frechetSeriesMetricSpace`,
  `isExpansiveCLM_of_isTwoSidedExpansive_frechetSeriesDist`, `isUniformlyExpansiveCLM_smul_id`,
  `complexDiskSeminorm`, `withSeminorms_complexDiskSeminorm`,
  `doubleComplexMap_isUniformlyExpansiveCLM`, `doubleComplexMap_isHyperbolic`,
  `doubleComplexMap_not_isTwoSidedExpansive_frechetSeries`.
- **Definition 33 and Proposition 35**:
  `isExpansiveCLM_iff_not_isVonNBounded_orbit`,
  `isExpansiveWithSeminorms_iff_orbit_gt_one`,
  `isExpansiveWithSeminorms_iff_orbit_two`,
  `isExpansiveCLM_iff_orbit_gt_one`, `isExpansiveCLM_iff_orbit_two`.
- **Theorem 36, Corollary 37, and Remark 44**:
  `IsGenHyperbolic.expansive_tfae`,
  `IsGenHyperbolic.isExpansiveCLM_iff_isUniformlyExpansiveCLM`,
  `IsGenHyperbolic.isExpansiveCLM_iff_isHyperbolic`,
  `IsGenHyperbolic.isUniformlyExpansiveCLM_iff_isHyperbolic`,
  `IsHyperbolic.isUniformlyExpansiveCLM`,
  `IsHyperbolicSplitting.not_isPositivelyExpansiveCLM_of_nontrivial`.

## Source correspondence

Corresponds to `Manuscript.tex`:
- Section 4 (`\label{ExpSection}`, L1654–1839): normed characterizations, Example 32,
  Definition 33, Remark 34, Proposition 35, Theorem 36,
  and Corollary 37.
- Section 5 (`\label{TEWS}`, L2124–2132): Remark 44.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology PaperLib
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2403_02843

section SharedHelpers

private lemma cle_one_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (x : X) : (1 : X ≃L[𝕜] X) x = x := rfl

private lemma cle_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (U V : X ≃L[𝕜] X) (x : X) : (U * V) x = U (V x) := rfl

private lemma clm_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (U V : X →L[𝕜] X) (x : X) : (U * V) x = U (V x) := rfl

private lemma coe_cle_zpow_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (n : ℤ) (x : X) :
    (T.toHomeomorph ^ n) x = (T ^ n) x := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Homeomorph.mul_apply, ih, pow_succ', cle_mul_apply]
      rfl
  | negSucc m =>
    have hpow : T.toHomeomorph ^ Int.negSucc m = (T.toHomeomorph.symm) ^ (m + 1) := by
      rw [zpow_negSucc, ← inv_pow]; rfl
    have hpow' : T ^ Int.negSucc m = T.symm ^ (m + 1) := by
      rw [zpow_negSucc, ← inv_pow]; rfl
    rw [hpow, hpow']
    clear hpow hpow'
    induction (m + 1) generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Homeomorph.mul_apply, ih, pow_succ', cle_mul_apply]
      rfl

private lemma coe_cle_pow_eq_clm_pow {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ n) x = ((T : X →L[𝕜] X) ^ n) x :=
  Dynamics.cle_pow_apply_eq_clm_pow_apply T n x

private lemma coe_cle_zpow_natCast {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ (n : ℤ)) x = (T ^ n) x := by
  rw [zpow_natCast]

private lemma coe_cle_zpow_neg_natCast {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ (-(n : ℤ))) x = (T.symm ^ n) x := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]; rfl

private lemma cle_pow_symm_pow {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ n) ((T.symm ^ n) x) = x := by
  have hinv : T.symm = T⁻¹ := rfl
  rw [hinv, inv_pow, ← cle_mul_apply, mul_inv_cancel, cle_one_apply]

private lemma cle_symm_pow_pow {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T.symm ^ n) ((T ^ n) x) = x :=
  cle_pow_symm_pow T.symm n x

private lemma cle_zpow_add {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (m n : ℤ) (x : X) :
    (T ^ (m + n)) x = (T ^ m) ((T ^ n) x) := by
  rw [zpow_add, cle_mul_apply]

private lemma clm_pow_apply_eq_iterate {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ n) x = (⇑T)^[n] x :=
  Dynamics.clm_pow_apply_eq_iterate T n x

private lemma isTopDirectSum2_top_bot_local {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] :
    IsTopDirectSum2 (⊤ : Submodule 𝕜 X) (⊥ : Submodule 𝕜 X) :=
  IsTopDirectSum2.of_projections
    { toLinearMap := { toFun := fun x ↦ ⟨x, trivial⟩, map_add' := fun _ _ ↦ rfl,
                       map_smul' := fun _ _ ↦ rfl }
      cont := continuous_id.subtype_mk _ }
    0 (fun x ↦ add_zero x) (fun _ ↦ rfl) (fun z ↦ Subsingleton.elim _ z)
    (fun _ ↦ rfl) (fun z ↦ Subtype.ext z.2)

private lemma isTopDirectSum2_bot_top_local {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] :
    IsTopDirectSum2 (⊥ : Submodule 𝕜 X) (⊤ : Submodule 𝕜 X) :=
  isTopDirectSum2_top_bot_local.symm

private lemma hasSum_inv_two_pow_shift (K : ℕ) :
    HasSum (fun m : ℕ ↦ 1 / (2 : ℝ) ^ (m + K + 1)) (1 / (2 : ℝ) ^ K) := by
  have h := hasSum_geometric_two' (1 / (2 : ℝ) ^ K)
  have heq : (fun m : ℕ ↦ (1 / (2 : ℝ) ^ K) / 2 / (2 : ℝ) ^ m) =
      fun m : ℕ ↦ 1 / (2 : ℝ) ^ (m + K + 1) := by
    ext m
    rw [pow_add, pow_add, pow_one]
    ring
  rwa [heq] at h

private lemma hasSum_inv_two_pow : HasSum (fun k : ℕ ↦ 1 / (2 : ℝ) ^ (k + 1)) 1 := by
  simpa using hasSum_inv_two_pow_shift 0

end SharedHelpers

/-! ### Section 1: Normed-Space Characterizations of Expansivity and Uniform Expansivity -/

section NormedExpansivity

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma inv_norm_smul_mem_sphere {x : X} (hx : x ≠ 0) :
    ((‖x‖ : 𝕜))⁻¹ • x ∈ Metric.sphere (0 : X) 1 := by
  rw [← Seminorm.unitSphere_normSeminorm_eq_sphere (𝕜 := 𝕜)]
  exact Seminorm.inv_cast_smul_mem_unitSphere (p := normSeminorm 𝕜 X) (norm_ne_zero_iff.mpr hx)

/-- On a normed space $X$ over $\mathbb{K}$ ($\mathbb{R}$ or $\mathbb{C}$), a continuous linear
automorphism $T \in GL(X)$ is metrically two-sided expansive if and only if for every vector
$x \in S_X$ on the unit sphere, there exists $n \in \mathbb{Z}$ with $\|T^n x\| \ge 2$. -/
theorem isTwoSidedExpansive_normed_iff_sphere_two (T : X ≃L[𝕜] X) :
    Dynamics.IsTwoSidedExpansive T.toHomeomorph ↔
      ∀ x ∈ Metric.sphere (0 : X) 1, ∃ n : ℤ, 2 ≤ ‖(T ^ n) x‖ := by
  rw [Dynamics.isTwoSidedExpansive_iff]
  constructor
  · rintro ⟨c, hc, hT⟩ x hx
    have hx_ne : x ≠ 0 := by
      intro h0; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hx; norm_num at hx
    let s : 𝕜 := algebraMap ℝ 𝕜 (c / 2)
    have hs_pos : 0 < ‖s‖ := by
      rw [RCLike.norm_ofReal, abs_of_pos (half_pos hc)]
      exact half_pos hc
    have hs_ne : s ≠ 0 := norm_pos_iff.mp hs_pos
    let y : X := s • x
    have hy_ne : y ≠ 0 := smul_ne_zero hs_ne hx_ne
    have hnot : ¬ ∀ n : ℤ, dist ((T.toHomeomorph ^ n) y) ((T.toHomeomorph ^ n) 0) ≤ c := by
      intro hle; exact hy_ne (hT hle)
    push Not at hnot
    obtain ⟨n, hn⟩ := hnot
    have hfix0 : T.toHomeomorph (0 : X) = 0 := T.map_zero
    rw [Dynamics.homeomorph_zpow_fixed_of_fixed hfix0, coe_cle_zpow_apply, dist_zero_right,
      map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (half_pos hc)] at hn
    refine ⟨n, ?_⟩
    have hmul : c < c / 2 * ‖(T ^ n) x‖ := hn
    nlinarith [hc]
  · intro h
    refine ⟨1 / 2, by norm_num, fun x y hxy ↦ ?_⟩
    by_contra hne
    let z : X := x - y
    have hz_ne : z ≠ 0 := sub_ne_zero.mpr hne
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hrec : ∀ k : ℕ, ∃ m : ℤ, (2 : ℝ) ^ k * ‖z‖ ≤ ‖(T ^ m) z‖ := fun k ↦ by
      induction k with
      | zero => exact ⟨0, by simp [cle_one_apply]⟩
      | succ k ih =>
        obtain ⟨m, hm⟩ := ih
        let w : X := (T ^ m) z
        have hw_ne : w ≠ 0 := (T ^ m).map_eq_zero_iff.not.mpr hz_ne
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        obtain ⟨r, hr⟩ := h (((‖w‖ : 𝕜))⁻¹ • w) (inv_norm_smul_mem_sphere hw_ne)
        rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hw_pos] at hr
        have hstep : 2 * ‖w‖ ≤ ‖(T ^ r) w‖ := by
          calc 2 * ‖w‖ ≤ (‖w‖⁻¹ * ‖(T ^ r) w‖) * ‖w‖ :=
                mul_le_mul_of_nonneg_right hr hw_pos.le
            _ = ‖(T ^ r) w‖ := by
                rw [mul_comm ‖w‖⁻¹, mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]
        refine ⟨r + m, ?_⟩
        rw [cle_zpow_add]
        calc (2 : ℝ) ^ (k + 1) * ‖z‖ = 2 * ((2 : ℝ) ^ k * ‖z‖) := by ring
          _ ≤ 2 * ‖w‖ := mul_le_mul_of_nonneg_left hm zero_le_two
          _ ≤ ‖(T ^ r) w‖ := hstep
    obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop
      ((1 / 2 : ℝ) / ‖z‖) |>.exists
    obtain ⟨m, hm⟩ := hrec k
    have hdist : dist ((T.toHomeomorph ^ m) x) ((T.toHomeomorph ^ m) y) = ‖(T ^ m) z‖ := by
      rw [coe_cle_zpow_apply, coe_cle_zpow_apply, dist_eq_norm, ← map_sub]
    have hle := hxy m
    rw [hdist] at hle
    have hlt : (1 / 2 : ℝ) < (2 : ℝ) ^ k * ‖z‖ := (div_lt_iff₀ hz_pos).mp hk
    linarith

/-- On a normed space $X$ over $\mathbb{K}$, metric two-sided expansivity of $T \in GL(X)$ is
equivalent to topological expansivity `Dynamics.IsExpansiveCLM T`. -/
theorem isTwoSidedExpansive_normed_iff_isExpansiveCLM (T : X ≃L[𝕜] X) :
    Dynamics.IsTwoSidedExpansive T.toHomeomorph ↔ Dynamics.IsExpansiveCLM T := by
  rw [isTwoSidedExpansive_normed_iff_sphere_two, Dynamics.isExpansiveCLM_normed_iff]
  constructor
  · intro hs x hx
    have hrec : ∀ k : ℕ, ∃ m : ℤ, (2 : ℝ) ^ k * ‖x‖ ≤ ‖(T ^ m) x‖ := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp [cle_one_apply]⟩
      | succ k ih =>
        obtain ⟨m, hm⟩ := ih
        let w : X := (T ^ m) x
        have hw_ne : w ≠ 0 := (T ^ m).map_eq_zero_iff.not.mpr hx
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        obtain ⟨r, hr⟩ := hs (((‖w‖ : 𝕜))⁻¹ • w) (inv_norm_smul_mem_sphere hw_ne)
        rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hw_pos] at hr
        have hstep : 2 * ‖w‖ ≤ ‖(T ^ r) w‖ := by
          calc 2 * ‖w‖ ≤ (‖w‖⁻¹ * ‖(T ^ r) w‖) * ‖w‖ :=
                mul_le_mul_of_nonneg_right hr hw_pos.le
            _ = ‖(T ^ r) w‖ := by
                rw [mul_comm ‖w‖⁻¹, mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]
        refine ⟨r + m, ?_⟩
        rw [cle_zpow_add]
        calc (2 : ℝ) ^ (k + 1) * ‖x‖ = 2 * ((2 : ℝ) ^ k * ‖x‖) := by ring
          _ ≤ 2 * ‖w‖ := mul_le_mul_of_nonneg_left hm zero_le_two
          _ ≤ ‖(T ^ r) w‖ := hstep
    rintro ⟨M, hM⟩
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hgt := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop (M / ‖x‖)
    obtain ⟨k, hk⟩ := hgt.exists
    obtain ⟨m, hm⟩ := hrec k
    have hle : ‖(T ^ m) x‖ ≤ M := hM ⟨m, rfl⟩
    have hlt : M < (2 : ℝ) ^ k * ‖x‖ := (div_lt_iff₀ hx_pos).mp hk
    linarith
  · intro hexp x hx
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
    have hunb := hexp x hx_ne
    by_contra! hle
    exact hunb ⟨2, by rintro _ ⟨n, rfl⟩; exact (hle n).le⟩

/-- On a normed space $X$ over $\mathbb{K}$, uniform topological expansivity of $T \in GL(X)$
is equivalent to the classical Banach/normed uniform expansivity condition: there exists
$n \ge 1$ such that $\|T^n x\| \ge 2$ or $\|T^{-n} x\| \ge 2$ for every $x \in S_X$. -/
theorem isUniformlyExpansiveCLM_normed_iff_exists_nat_sphere_two (T : X ≃L[𝕜] X) :
    Dynamics.IsUniformlyExpansiveCLM T ↔
      ∃ n : ℕ, 1 ≤ n ∧ ∀ x ∈ Metric.sphere (0 : X) 1, 2 ≤ ‖(T ^ n) x‖ ∨ 2 ≤ ‖(T.symm ^ n) x‖ := by
  constructor
  · intro hue
    obtain ⟨Spos, Sneg, c, r, hc, hr, hcov, hpos, hneg⟩ := hue.exists_norm_sphere_exp_growth
    have hgt := ((tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop hc).eventually_ge_atTop 2
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hgt
    let n : ℕ := max n₀ 1
    refine ⟨n, le_max_right _ _, fun x hx ↦ ?_⟩
    rw [hcov] at hx
    rcases hx with hx_pos | hx_neg
    · exact Or.inl ((hn₀ n (le_max_left _ _)).trans (hpos x hx_pos n))
    · exact Or.inr ((hn₀ n (le_max_left _ _)).trans (hneg x hx_neg n))
  · rintro ⟨N, hN1, hN⟩
    have hblock : ∀ (U : X ≃L[𝕜] X) (S₁ S₂ : Set X),
        Metric.sphere (0 : X) 1 = S₁ ∪ S₂ →
        (∀ y ∈ S₁, 2 ≤ ‖(U ^ N) y‖) → (∀ y ∈ S₂, 2 ≤ ‖(U.symm ^ N) y‖) →
        ∀ M : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∀ y ∈ S₁, M ≤ ‖(U ^ n) y‖ := by
      intro U S₁ S₂ hcovU hU₁ hU₂ M
      obtain ⟨C₁, _, hC₁⟩ := (U : X →L[𝕜] X).bound
      let K : ℝ := max C₁ 1
      have hK1 : 1 ≤ K := le_max_right _ _
      have hK_nn : 0 ≤ K := le_trans zero_le_one hK1
      have hU_le : ∀ z : X, ‖(U : X →L[𝕜] X) z‖ ≤ K * ‖z‖ := fun z ↦
        (hC₁ z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
      have hK_pow : ∀ (r : ℕ) (z : X), ‖(U ^ r) z‖ ≤ K ^ r * ‖z‖ := fun r z ↦ by
        induction r generalizing z with
        | zero => simp [cle_one_apply]
        | succ r ih =>
          rw [pow_succ', cle_mul_apply, pow_succ', mul_assoc]
          exact (hU_le _).trans (mul_le_mul_of_nonneg_left (ih z) hK_nn)
      have hstep : ∀ {y : X} (hy : y ∈ S₁) (k : ℕ), (2 : ℝ) ^ k ≤ ‖(U ^ (k * N)) y‖ := by
        intro y hy k
        have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp (hcovU.symm ▸ Or.inl hy)
        have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy1
        have hiter : ∀ j : ℕ, 2 * ‖(U ^ (j * N)) y‖ ≤ ‖(U ^ ((j + 1) * N)) y‖ ∧
            (2 : ℝ) ^ (j + 1) ≤ ‖(U ^ ((j + 1) * N)) y‖ := by
          intro j
          induction j with
          | zero =>
            have h0 := hU₁ y hy
            simp only [Nat.zero_add, one_mul, pow_one]
            refine ⟨by simpa [cle_one_apply, hy1] using h0, h0⟩
          | succ m ihm =>
            let w : X := (U ^ ((m + 1) * N)) y
            have hw_ne : w ≠ 0 := (U ^ ((m + 1) * N)).map_eq_zero_iff.not.mpr hy_ne
            have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
            let u : X := ((‖w‖ : 𝕜))⁻¹ • w
            have hu : u ∈ Metric.sphere (0 : X) 1 := inv_norm_smul_mem_sphere hw_ne
            rw [hcovU] at hu
            rcases hu with hu₁ | hu₂
            · have hs := hU₁ u hu₁
              have heq : (U ^ N) u = ((‖w‖ : 𝕜))⁻¹ • (U ^ ((m + 2) * N)) y := by
                dsimp [u, w]; rw [map_smul, ← cle_mul_apply, ← pow_add]; congr 3; ring
              rw [heq, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hw_pos] at hs
              have hstep_m : 2 * ‖w‖ ≤ ‖(U ^ ((m + 2) * N)) y‖ := by
                calc 2 * ‖w‖ ≤ (‖w‖⁻¹ * ‖(U ^ ((m + 2) * N)) y‖) * ‖w‖ :=
                      mul_le_mul_of_nonneg_right hs hw_pos.le
                  _ = ‖(U ^ ((m + 2) * N)) y‖ := by
                      rw [mul_comm ‖w‖⁻¹, mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]
              have hpow_ge : (2 : ℝ) ^ (m + 2) ≤ ‖(U ^ ((m + 2) * N)) y‖ := by
                calc (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
                  _ ≤ 2 * ‖w‖ := mul_le_mul_of_nonneg_left ihm.2 zero_le_two
                  _ ≤ ‖(U ^ ((m + 2) * N)) y‖ := hstep_m
              exact ⟨hstep_m, hpow_ge⟩
            · exfalso
              have hs := hU₂ u hu₂
              have hadd : (m + 1) * N = N + m * N := by ring
              have heq : (U.symm ^ N) u = ((‖w‖ : 𝕜))⁻¹ • (U ^ (m * N)) y := by
                dsimp [u, w]; rw [map_smul, hadd, pow_add, cle_mul_apply, cle_symm_pow_pow]
              rw [heq, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hw_pos] at hs
              have hback : 2 * ‖w‖ ≤ ‖(U ^ (m * N)) y‖ := by
                calc 2 * ‖w‖ ≤ (‖w‖⁻¹ * ‖(U ^ (m * N)) y‖) * ‖w‖ :=
                      mul_le_mul_of_nonneg_right hs hw_pos.le
                  _ = ‖(U ^ (m * N)) y‖ := by
                      rw [mul_comm ‖w‖⁻¹, mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]
              have hfwd : 2 * ‖(U ^ (m * N)) y‖ ≤ ‖w‖ := ihm.1
              linarith
        cases k with
        | zero => simp [cle_one_apply, hy1]
        | succ m => exact (hiter m).2
      have hKN_pos : 0 < K ^ N := pow_pos (lt_of_lt_of_le zero_lt_one hK1) N
      obtain ⟨k₀, hk₀⟩ := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop
        (M * K ^ N) |>.exists
      refine Filter.eventually_atTop.mpr ⟨(k₀ + 1) * N, fun n hn y hy ↦ ?_⟩
      let q : ℕ := n / N
      let rem : ℕ := n % N
      have hdiv : q * N + rem = n := by dsimp [q, rem]; rw [mul_comm, Nat.div_add_mod]
      have hrem_lt : rem < N := Nat.mod_lt n (by omega)
      have hq_ge : k₀ + 1 ≤ q := by dsimp [q]; exact (Nat.le_div_iff_mul_le hN1).mpr hn
      have hsplit : (q + 1) * N = (N - rem) + n := by
        rw [Nat.add_mul, one_mul, ← hdiv]
        omega
      have hblock_q := hstep hy (q + 1)
      have h2_ge : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ (q + 1) :=
        pow_le_pow_right₀ one_le_two (by omega)
      have hub : ‖(U ^ ((q + 1) * N)) y‖ ≤ K ^ N * ‖(U ^ n) y‖ := by
        rw [hsplit, pow_add, cle_mul_apply]
        exact (hK_pow (N - rem) ((U ^ n) y)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (by omega)) (norm_nonneg _))
      have hmul : M * K ^ N ≤ ‖(U ^ n) y‖ * K ^ N := by
        rw [mul_comm ‖(U ^ n) y‖ (K ^ N)]
        exact le_trans hk₀ (h2_ge.trans (hblock_q.trans hub))
      exact le_of_mul_le_mul_right hmul hKN_pos
    let Spos : Set X := {y ∈ Metric.sphere (0 : X) 1 | 2 ≤ ‖(T ^ N) y‖}
    let Sneg : Set X := {y ∈ Metric.sphere (0 : X) 1 | 2 ≤ ‖(T.symm ^ N) y‖}
    have hcov : Metric.sphere (0 : X) 1 = Spos ∪ Sneg := by
      ext y; simp only [Spos, Sneg, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hy ↦ (hN y hy).imp (fun h ↦ ⟨hy, h⟩) (fun h ↦ ⟨hy, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hcov' : Metric.sphere (0 : X) 1 = Sneg ∪ Spos := by rw [hcov, Set.union_comm]
    rw [Dynamics.isUniformlyExpansiveCLM_normed_iff]
    exact ⟨Spos, Sneg, hcov,
      hblock T Spos Sneg hcov (fun _ hx ↦ hx.2) (fun _ hx ↦ hx.2),
      hblock T.symm Sneg Spos hcov' (fun _ hx ↦ hx.2) (fun _ hx ↦ hx.2)⟩

end NormedExpansivity

/-! ### Section 2: Canonical Fréchet Series Metric, Example 32, and Remark 34 -/

section FrechetSeriesMetric

/-- Canonical translation-invariant Fréchet series distance
$d(x, y) = \sum_{k=0}^\infty 2^{-(k+1)} \min\{1, p_k(x - y)\}$ associated to a sequence of
seminorms $p : \mathbb{N} \to \mathrm{Seminorm}\ \mathbb{K}\ X$. -/
def frechetSeriesDist {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (p : SeminormFamily 𝕜 X ℕ) (x y : X) : ℝ :=
  ∑' k : ℕ, (1 / (2 : ℝ) ^ (k + 1)) * min 1 (p k (x - y))

/-- Definitional equality for `frechetSeriesDist`. -/
lemma frechetSeriesDist_def {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (p : SeminormFamily 𝕜 X ℕ) (x y : X) :
    frechetSeriesDist p x y = ∑' k : ℕ, (1 / (2 : ℝ) ^ (k + 1)) * min 1 (p k (x - y)) := rfl

private lemma frechetSeriesDist_summable {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (p : SeminormFamily 𝕜 X ℕ) (x y : X) :
    Summable fun k : ℕ ↦ (1 / (2 : ℝ) ^ (k + 1)) * min 1 (p k (x - y)) := by
  refine hasSum_inv_two_pow.summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity)
    (le_min zero_le_one (apply_nonneg (p k) (x - y)))) fun k ↦
      mul_le_of_le_one_right (by positivity) (min_le_left _ _)

lemma frechetSeriesDist_nonneg {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (p : SeminormFamily 𝕜 X ℕ) (x y : X) : 0 ≤ frechetSeriesDist p x y :=
  tsum_nonneg fun k ↦ mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg (p k) _))

lemma frechetSeriesDist_self {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (p : SeminormFamily 𝕜 X ℕ) (x : X) : frechetSeriesDist p x x = 0 := by
  simp [frechetSeriesDist]

lemma frechetSeriesDist_comm {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (p : SeminormFamily 𝕜 X ℕ) (x y : X) :
    frechetSeriesDist p x y = frechetSeriesDist p y x := by
  simp only [frechetSeriesDist]
  refine tsum_congr fun k ↦ ?_
  rw [← map_neg_eq_map (p k), neg_sub]

lemma frechetSeriesDist_triangle {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (p : SeminormFamily 𝕜 X ℕ) (x y z : X) :
    frechetSeriesDist p x z ≤ frechetSeriesDist p x y + frechetSeriesDist p y z := by
  have hle : ∀ k : ℕ, (1 / (2 : ℝ) ^ (k + 1)) * min 1 (p k (x - z)) ≤
      (1 / (2 : ℝ) ^ (k + 1)) * min 1 (p k (x - y)) +
        (1 / (2 : ℝ) ^ (k + 1)) * min 1 (p k (y - z)) := fun k ↦ by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htri : p k (x - z) ≤ p k (x - y) + p k (y - z) := by
      rw [show x - z = (x - y) + (y - z) by abel]
      exact map_add_le_add (p k) _ _
    have hnn1 : 0 ≤ min 1 (p k (x - y)) := le_min zero_le_one (apply_nonneg (p k) _)
    have hnn2 : 0 ≤ min 1 (p k (y - z)) := le_min zero_le_one (apply_nonneg (p k) _)
    rcases le_total 1 (p k (x - y)) with h1 | h1
    · rw [min_eq_left h1]; exact (min_le_left _ _).trans (le_add_of_nonneg_right hnn2)
    · rcases le_total 1 (p k (y - z)) with h2 | h2
      · rw [min_eq_left h2]; exact (min_le_left _ _).trans (le_add_of_nonneg_left hnn1)
      · rw [min_eq_right h1, min_eq_right h2]
        exact (min_le_right _ _).trans htri
  have hsum_add := (frechetSeriesDist_summable p x y).tsum_add (frechetSeriesDist_summable p y z)
  calc frechetSeriesDist p x z
      ≤ ∑' k : ℕ, ((1 / (2 : ℝ) ^ (k + 1)) * min 1 (p k (x - y)) +
          (1 / (2 : ℝ) ^ (k + 1)) * min 1 (p k (y - z))) :=
        (frechetSeriesDist_summable p x z).tsum_le_tsum hle
          ((frechetSeriesDist_summable p x y).add (frechetSeriesDist_summable p y z))
    _ = frechetSeriesDist p x y + frechetSeriesDist p y z := hsum_add

lemma frechetSeriesDist_eq_add_left {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (p : SeminormFamily 𝕜 X ℕ) (x y z : X) :
    frechetSeriesDist p (z + x) (z + y) = frechetSeriesDist p x y := by
  simp only [frechetSeriesDist, add_sub_add_left_eq_sub]

lemma frechetSeriesDist_le_one {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (p : SeminormFamily 𝕜 X ℕ) (x y : X) : frechetSeriesDist p x y ≤ 1 := by
  calc frechetSeriesDist p x y
      ≤ ∑' k : ℕ, (1 / (2 : ℝ) ^ (k + 1)) :=
        (frechetSeriesDist_summable p x y).tsum_le_tsum
          (fun k ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _))
          hasSum_inv_two_pow.summable
    _ = 1 := hasSum_inv_two_pow.tsum_eq

lemma frechetSeriesDist_le_inv_two_pow_of_vanish {𝕜 X : Type*} [SeminormedRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] (p : SeminormFamily 𝕜 X ℕ) {k : ℕ} {x y : X}
    (hvan : ∀ j ≤ k, p j (x - y) = 0) :
    frechetSeriesDist p x y ≤ 1 / (2 : ℝ) ^ (k + 1) := by
  let f : ℕ → ℝ := fun j ↦ (1 / (2 : ℝ) ^ (j + 1)) * min 1 (p j (x - y))
  have hsum : Summable f := frechetSeriesDist_summable p x y
  have htail_eq : ∑' j : ℕ, f j = ∑' m : ℕ, f (m + (k + 1)) := by
    rw [← hsum.sum_add_tsum_nat_add (k + 1)]
    have h0 : ∑ j ∈ Finset.range (k + 1), f j = Finset.sum (Finset.range (k + 1)) fun _ ↦ 0 :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [f, hvan j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [h0, Finset.sum_const_zero, zero_add]
  have hg := hasSum_inv_two_pow_shift (k + 1)
  calc frechetSeriesDist p x y
      = ∑' m : ℕ, f (m + (k + 1)) := htail_eq
    _ ≤ ∑' m : ℕ, (1 / (2 : ℝ) ^ (m + (k + 1) + 1)) :=
        ((summable_nat_add_iff (k + 1)).mpr hsum).tsum_le_tsum
          (fun m ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _)) hg.summable
    _ = 1 / (2 : ℝ) ^ (k + 1) := hg.tsum_eq

lemma eq_of_frechetSeriesDist_eq_zero {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [T2Space X] {p : SeminormFamily 𝕜 X ℕ} (hp : WithSeminorms p)
    {x y : X} (h : frechetSeriesDist p x y = 0) : x = y := by
  have hzero : ∀ k : ℕ, (1 / (2 : ℝ) ^ (k + 1)) * min 1 (p k (x - y)) = 0 := by
    intro k
    have hle : (1 / (2 : ℝ) ^ (k + 1)) * min 1 (p k (x - y)) ≤ frechetSeriesDist p x y :=
      (frechetSeriesDist_summable p x y).le_tsum k fun j _ ↦
        mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg (p j) _))
    have hnn : 0 ≤ (1 / (2 : ℝ) ^ (k + 1)) * min 1 (p k (x - y)) :=
      mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg (p k) _))
    linarith
  have hp0 : ∀ k : ℕ, p k (x - y) = 0 := fun k ↦ by
    have hm := (mul_eq_zero.mp (hzero k)).resolve_left (by positivity)
    rcases le_total 1 (p k (x - y)) with h1 | h1
    · rw [min_eq_left h1] at hm; norm_num at hm
    · rwa [min_eq_right h1] at hm
  by_contra hne
  obtain ⟨k, hk⟩ := hp.separating_of_T1 (x - y) (sub_ne_zero.mpr hne)
  exact hk (hp0 k)

private lemma frechetSeriesDist_term_le {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (p : SeminormFamily 𝕜 X ℕ) (k : ℕ) (x y : X) :
    (1 / (2 : ℝ) ^ (k + 1)) * min 1 (p k (x - y)) ≤ frechetSeriesDist p x y :=
  (frechetSeriesDist_summable p x y).le_tsum k fun j _ ↦
    mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg (p j) _))

/-- The metric space induced by `frechetSeriesDist p` on a Hausdorff locally convex space
generated by a countable sequence of seminorms `p : SeminormFamily 𝕜 X ℕ`. Its topology agrees
with the pre-existing `WithSeminorms p` topology. -/
@[instance_reducible]
def frechetSeriesMetricSpace {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [T2Space X]
    (p : SeminormFamily 𝕜 X ℕ) (hp : WithSeminorms p) : MetricSpace X :=
  MetricSpace.ofDistTopology (frechetSeriesDist p)
    (frechetSeriesDist_self p)
    (frechetSeriesDist_comm p)
    (frechetSeriesDist_triangle p)
    (fun s ↦ by
      rw [hp.isOpen_iff_mem_balls]
      refine ⟨fun hs x hx ↦ ?_, fun hs x hx ↦ ?_⟩
      · obtain ⟨I, r, hr, hI⟩ := hs x hx
        by_cases hI_ne : I.Nonempty
        · let K : ℕ := I.sup id
          let δ : ℝ := min (1 / 2) r / (2 : ℝ) ^ (K + 1)
          have hδ_pos : 0 < δ := by positivity
          refine ⟨δ, hδ_pos, fun y hy ↦ hI ?_⟩
          rw [Seminorm.mem_ball]
          refine Seminorm.finset_sup_apply_lt hr fun i hi ↦ ?_
          have hiK : i ≤ K := Finset.le_sup (f := id) hi
          have hterm : (1 / (2 : ℝ) ^ (i + 1)) * min 1 (p i (x - y)) ≤
              frechetSeriesDist p x y := frechetSeriesDist_term_le p i x y
          have hpow_le : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (K + 1) :=
            pow_le_pow_right₀ one_le_two (by omega)
          have hlt_min : min 1 (p i (x - y)) < min (1 / 2) r := by
            have h1 : min 1 (p i (x - y)) ≤ (2 : ℝ) ^ (i + 1) * frechetSeriesDist p x y := by
              rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at hterm
              linarith
            have h2 : (2 : ℝ) ^ (i + 1) * frechetSeriesDist p x y <
                (2 : ℝ) ^ (i + 1) * δ := mul_lt_mul_of_pos_left hy (by positivity)
            have h3 : (2 : ℝ) ^ (i + 1) * δ ≤ min (1 / 2) r := by
              calc (2 : ℝ) ^ (i + 1) * δ
                  = ((2 : ℝ) ^ (i + 1) / (2 : ℝ) ^ (K + 1)) * min (1 / 2) r := by
                    dsimp [δ]; ring
                _ ≤ 1 * min (1 / 2) r := by
                    gcongr
                    exact div_le_one_of_le₀ hpow_le (by positivity)
                _ = min (1 / 2) r := one_mul _
            exact (h1.trans_lt h2).trans_le h3
          have hlt_half : min 1 (p i (x - y)) < 1 :=
            lt_of_lt_of_le hlt_min ((min_le_left _ _).trans (by norm_num))
          have hp_eq : p i (x - y) = min 1 (p i (x - y)) := by
            rw [min_eq_right]
            by_contra! hgt
            rw [min_eq_left hgt.le] at hlt_half
            exact lt_irrefl 1 hlt_half
          rw [← map_neg_eq_map (p i), neg_sub]
          exact hp_eq ▸ hlt_min.trans_le (min_le_right _ _)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hI_ne, Finset.sup_empty, Seminorm.bot_eq_zero]
            at hI
          refine ⟨1, zero_lt_one, fun y _ ↦ hI ?_⟩
          simpa only [Seminorm.mem_ball, _root_.zero_apply] using hr
      · obtain ⟨ε, hε, hball⟩ := hs x hx
        have htail : ∃ K : ℕ, 1 / (2 : ℝ) ^ K < ε / 2 := by
          obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
          refine ⟨K, ?_⟩
          simpa only [one_div, inv_pow] using hK
        obtain ⟨K, hK⟩ := htail
        let I : Finset ℕ := Finset.range (K + 1)
        let r : ℝ := ε / 2
        refine ⟨I, r, half_pos hε, fun y hy ↦ hball y ?_⟩
        rw [Seminorm.mem_ball] at hy
        have hy' : ∀ k < K + 1, p k (x - y) < ε / 2 := fun k hk ↦ by
          rw [← map_neg_eq_map (p k), neg_sub]
          exact lt_of_le_of_lt (Finset.le_sup (f := p) (Finset.mem_range.mpr hk) (y - x)) hy
        let f : ℕ → ℝ := fun k ↦ (1 / (2 : ℝ) ^ (k + 1)) * min 1 (p k (x - y))
        have hsum : Summable f := frechetSeriesDist_summable p x y
        have hsplit := hsum.sum_add_tsum_nat_add (K + 1)
        have hhead : ∑ k ∈ Finset.range (K + 1), f k ≤ (ε / 2) * 1 := by
          have hle : ∑ k ∈ Finset.range (K + 1), f k ≤
              ∑ k ∈ Finset.range (K + 1), (ε / 2) * (1 / (2 : ℝ) ^ (k + 1)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hpk : min 1 (p k (x - y)) ≤ ε / 2 :=
              (min_le_right _ _).trans (hy' k (Finset.mem_range.mp hk)).le
            calc (1 / (2 : ℝ) ^ (k + 1)) * min 1 (p k (x - y))
                ≤ (1 / (2 : ℝ) ^ (k + 1)) * (ε / 2) :=
                  mul_le_mul_of_nonneg_left hpk (by positivity)
              _ = (ε / 2) * (1 / (2 : ℝ) ^ (k + 1)) := mul_comm _ _
          have hgeo : ∑ k ∈ Finset.range (K + 1), (1 / (2 : ℝ) ^ (k + 1)) ≤ 1 :=
            (hasSum_inv_two_pow.summable.sum_le_tsum (Finset.range (K + 1))
              (fun _ _ ↦ by positivity)).trans_eq hasSum_inv_two_pow.tsum_eq
          calc ∑ k ∈ Finset.range (K + 1), f k
              ≤ ∑ k ∈ Finset.range (K + 1), (ε / 2) * (1 / (2 : ℝ) ^ (k + 1)) := hle
            _ = (ε / 2) * ∑ k ∈ Finset.range (K + 1), (1 / (2 : ℝ) ^ (k + 1)) := by
                rw [← Finset.mul_sum]
            _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hgeo (half_pos hε).le
        have htail_le : ∑' m : ℕ, f (m + (K + 1)) ≤ 1 / (2 : ℝ) ^ (K + 1) := by
          have hg := hasSum_inv_two_pow_shift (K + 1)
          exact ((summable_nat_add_iff (K + 1)).mpr hsum).tsum_le_tsum
            (fun m ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _)) hg.summable
            |>.trans_eq hg.tsum_eq
        have hpow_lt : 1 / (2 : ℝ) ^ (K + 1) ≤ 1 / (2 : ℝ) ^ K := by
          gcongr
          · norm_num
          · omega
        have hdist_eq : frechetSeriesDist p x y =
            ∑ k ∈ Finset.range (K + 1), f k + ∑' m : ℕ, f (m + (K + 1)) := hsplit.symm
        change frechetSeriesDist p x y < ε
        linarith)
    (fun _ _ h ↦ eq_of_frechetSeriesDist_eq_zero hp h)

/-- On a Hausdorff locally convex space $X$ over $\mathbb{K}$ ($\mathbb{R}$ or $\mathbb{C}$)
whose topology is induced by a countable seminorm sequence `p : SeminormFamily 𝕜 X ℕ` (endowed
with `frechetSeriesMetricSpace p hp`), every metrically two-sided expansive automorphism
$T \in GL(X)$ is topologically expansive (`Dynamics.IsExpansiveCLM T`). -/
theorem isExpansiveCLM_of_isTwoSidedExpansive_frechetSeriesDist {𝕜 X : Type*}
    [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T2Space X]
    {p : SeminormFamily 𝕜 X ℕ} (hp : WithSeminorms p) (T : X ≃L[𝕜] X)
    (hexp : @Dynamics.IsTwoSidedExpansive X (frechetSeriesMetricSpace p hp).toPseudoMetricSpace
      T.toHomeomorph) :
    Dynamics.IsExpansiveCLM T := by
  let _ : MetricSpace X := frechetSeriesMetricSpace p hp
  rw [hp.isExpansiveCLM_iff, Dynamics.isExpansiveWithSeminorms_iff]
  obtain ⟨c, hc, hT⟩ := hexp
  have htail : ∃ K : ℕ, 1 / (2 : ℝ) ^ (K + 1) < c / 2 := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hc) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨K, ?_⟩
    have h1 : (1 / (2 : ℝ)) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ K)
    simpa only [one_div, inv_pow] using h1.trans_lt hK
  obtain ⟨K, hK⟩ := htail
  intro x hx
  by_contra! hbdd
  have hbdd_all : ∀ j : ℕ, BddAbove (Set.range fun n : ℤ ↦ p j ((T ^ n) x)) := hbdd
  choose M hM using hbdd_all
  let B : ℝ := max ((Finset.range (K + 1)).sup' ⟨0, by simp⟩ M) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let s : 𝕜 := algebraMap ℝ 𝕜 ((c / 2) / B)
  have hs_pos : 0 < ‖s‖ := by
    rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
    positivity
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs_pos
  let y : X := s • x
  have hy_ne : y ≠ 0 := smul_ne_zero hs_ne hx
  have hfix0 : T.toHomeomorph (0 : X) = 0 := T.map_zero
  have hdist_le : ∀ n : ℤ, dist ((T.toHomeomorph ^ n) y) ((T.toHomeomorph ^ n) 0) ≤ c := by
    intro n
    rw [Dynamics.homeomorph_zpow_fixed_of_fixed hfix0, coe_cle_zpow_apply]
    change frechetSeriesDist p ((T ^ n) y) 0 ≤ c
    have hsum : Summable fun j : ℕ ↦ (1 / (2 : ℝ) ^ (j + 1)) * min 1 (p j ((T ^ n) y - 0)) :=
      frechetSeriesDist_summable p ((T ^ n) y) 0
    rw [frechetSeriesDist, ← hsum.sum_add_tsum_nat_add (K + 1)]
    have hhead : ∑ j ∈ Finset.range (K + 1),
        (1 / (2 : ℝ) ^ (j + 1)) * min 1 (p j ((T ^ n) y - 0)) ≤ c / 2 := by
      have hterm_le : ∀ j ∈ Finset.range (K + 1),
          (1 / (2 : ℝ) ^ (j + 1)) * min 1 (p j ((T ^ n) y - 0)) ≤
            (c / 2) * (1 / (2 : ℝ) ^ (j + 1)) := by
        intro j hj
        have hpn : p j ((T ^ n) y - 0) ≤ c / 2 := by
          rw [sub_zero, map_smul, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
          have hM_le : p j ((T ^ n) x) ≤ B :=
            (hM j ⟨n, rfl⟩).trans ((Finset.le_sup' M hj).trans (le_max_left _ _))
          calc ((c / 2) / B) * p j ((T ^ n) x) ≤ ((c / 2) / B) * B :=
                mul_le_mul_of_nonneg_left hM_le (by positivity)
            _ = c / 2 := div_mul_cancel₀ _ hB_pos.ne'
        calc (1 / (2 : ℝ) ^ (j + 1)) * min 1 (p j ((T ^ n) y - 0))
            ≤ (1 / (2 : ℝ) ^ (j + 1)) * (c / 2) :=
              mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hpn) (by positivity)
          _ = (c / 2) * (1 / (2 : ℝ) ^ (j + 1)) := mul_comm _ _
      have hgeo : ∑ j ∈ Finset.range (K + 1), (1 / (2 : ℝ) ^ (j + 1)) ≤ 1 :=
        (hasSum_inv_two_pow.summable.sum_le_tsum (Finset.range (K + 1))
          (fun _ _ ↦ by positivity)).trans_eq hasSum_inv_two_pow.tsum_eq
      calc ∑ j ∈ Finset.range (K + 1),
              (1 / (2 : ℝ) ^ (j + 1)) * min 1 (p j ((T ^ n) y - 0))
          ≤ ∑ j ∈ Finset.range (K + 1), (c / 2) * (1 / (2 : ℝ) ^ (j + 1)) :=
            Finset.sum_le_sum hterm_le
        _ = (c / 2) * ∑ j ∈ Finset.range (K + 1), (1 / (2 : ℝ) ^ (j + 1)) := by
            rw [← Finset.mul_sum]
        _ ≤ (c / 2) * 1 := mul_le_mul_of_nonneg_left hgeo (half_pos hc).le
        _ = c / 2 := mul_one _
    have htail_le : ∑' m : ℕ,
        (1 / (2 : ℝ) ^ (m + (K + 1) + 1)) * min 1 (p (m + (K + 1)) ((T ^ n) y - 0)) ≤
        1 / (2 : ℝ) ^ (K + 1) := by
      have hg := hasSum_inv_two_pow_shift (K + 1)
      exact ((summable_nat_add_iff (K + 1)).mpr hsum).tsum_le_tsum
        (fun m ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _)) hg.summable
        |>.trans_eq hg.tsum_eq
    linarith
  exact hy_ne (hT hdist_le)

/-- Every scalar multiple `c • 1` (`ContinuousLinearEquiv.smulLeft`) with `c ≠ 0` and `‖c‖ ≠ 1`
on a topological `𝕜`-module (`[RCLike 𝕜]`) with continuous constant scalar multiplication is
uniformly topologically expansive (`Dynamics.IsUniformlyExpansiveCLM`). -/
theorem isUniformlyExpansiveCLM_smul_id {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousConstSMul 𝕜 X] {c : 𝕜} (hc0 : c ≠ 0) (hc1 : ‖c‖ ≠ 1) :
    Dynamics.IsUniformlyExpansiveCLM
      (ContinuousLinearEquiv.smulLeft (R₁ := 𝕜) (M₁ := X) (Units.mk0 c hc0)) := by
  let T := ContinuousLinearEquiv.smulLeft (R₁ := 𝕜) (M₁ := X) (Units.mk0 c hc0)
  have hTpow : ∀ (n : ℕ) (x : X), (T ^ n) x = c ^ n • x := fun n x ↦ by
    induction n with
    | zero => simp [cle_one_apply]
    | succ n ih =>
      rw [pow_succ', cle_mul_apply, ih]
      change c • (c ^ n • x) = c ^ (n + 1) • x
      rw [smul_smul, pow_succ']
  have hTsymmpow : ∀ (n : ℕ) (x : X), (T.symm ^ n) x = (c⁻¹) ^ n • x := fun n x ↦ by
    induction n with
    | zero => simp [cle_one_apply]
    | succ n ih =>
      rw [pow_succ', cle_mul_apply, ih]
      change c⁻¹ • ((c⁻¹) ^ n • x) = (c⁻¹) ^ (n + 1) • x
      rw [smul_smul, pow_succ']
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  intro q hq
  rcases lt_or_gt_of_ne hc1 with hlt | hgt
  · refine ⟨q, hq, ∅, q.unitSphere, (Set.empty_union _).symm, fun M ↦ ?_, fun M ↦ ?_⟩
    · exact Filter.Eventually.of_forall fun n x (hx : x ∈ (∅ : Set X)) ↦ hx.elim
    · have hgt_inv : 1 < ‖c‖⁻¹ := (one_lt_inv₀ hc_pos).mpr hlt
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt hgt_inv).eventually_ge_atTop M)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
      rw [hTsymmpow, map_smul_eq_mul, norm_pow, norm_inv,
        Seminorm.mem_unitSphere_iff.mp hx, mul_one]
      exact hN n hn
  · refine ⟨q, hq, q.unitSphere, ∅, (Set.union_empty _).symm, fun M ↦ ?_, fun M ↦ ?_⟩
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_ge_atTop M)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
      rw [hTpow, map_smul_eq_mul, norm_pow, Seminorm.mem_unitSphere_iff.mp hx, mul_one]
      exact hN n hn
    · exact Filter.Eventually.of_forall fun n x (hx : x ∈ (∅ : Set X)) ↦ hx.elim

/-- Closed-disk supremum seminorm $\|f\|_{k+1} = \max_{|z| \le k+1} |f(z)|$ on
$C(\mathbb{C}, \mathbb{C})$ over the closed disk of positive integer radius $k + 1$. -/
def complexDiskSeminorm (k : ℕ) : Seminorm ℂ C(ℂ, ℂ) :=
  ContinuousMap.compactSeminorm ℂ ℂ
    ⟨Metric.closedBall (0 : ℂ) ((k : ℝ) + 1), isCompact_closedBall 0 ((k : ℝ) + 1)⟩

/-- Definitional equality for `complexDiskSeminorm`. -/
lemma complexDiskSeminorm_def (k : ℕ) :
    complexDiskSeminorm k =
      ContinuousMap.compactSeminorm ℂ ℂ
        ⟨Metric.closedBall (0 : ℂ) ((k : ℝ) + 1), isCompact_closedBall 0 ((k : ℝ) + 1)⟩ :=
  rfl

@[simp, grind =]
lemma complexDiskSeminorm_apply (k : ℕ) (f : C(ℂ, ℂ)) :
    complexDiskSeminorm k f =
      ‖f.restrict (Metric.closedBall (0 : ℂ) ((k : ℝ) + 1))‖ := rfl

lemma complexDiskSeminorm_mono : Monotone complexDiskSeminorm := fun _ _ hmn f ↦
  ContinuousMap.compactSeminorm_mono
    (Metric.closedBall_subset_closedBall (by gcongr)) f

lemma complexDiskSeminorm_eq_zero_of_support_disjoint {k : ℕ} {f : C(ℂ, ℂ)}
    (hf : ∀ z : ℂ, ‖z‖ ≤ (k : ℝ) + 1 → f z = 0) :
    ∀ j ≤ k, complexDiskSeminorm j f = 0 := fun j hj ↦ by
  refine le_antisymm ?_ (apply_nonneg _ _)
  rw [complexDiskSeminorm_def, ContinuousMap.compactSeminorm_le_iff le_rfl]
  intro z hz
  change z ∈ Metric.closedBall (0 : ℂ) ((j : ℝ) + 1) at hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hj_le : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by gcongr
  rw [hf z (hz.trans hj_le), norm_zero]

/-- The closed-disk seminorms `complexDiskSeminorm` generate the compact-open topology on
$C(\mathbb{C}, \mathbb{C})$. -/
theorem withSeminorms_complexDiskSeminorm :
    WithSeminorms (complexDiskSeminorm : SeminormFamily ℂ C(ℂ, ℂ) ℕ) := by
  let φ : C(ℂ, ℂ) →+ UniformOnFun ℂ ℂ {K | IsCompact K} :=
    { toFun := ContinuousMap.toUniformOnFunIsCompact, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have huc : UniformContinuous fun p : C(ℂ, ℂ) × C(ℂ, ℂ) ↦ p.1 - p.2 :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous_iff.mpr <| by
      change UniformContinuous fun p : C(ℂ, ℂ) × C(ℂ, ℂ) ↦ φ p.1 - φ p.2
      exact uniformContinuous_sub.comp
        ((ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous.comp
          uniformContinuous_fst).prodMk
          (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous.comp
            uniformContinuous_snd))
  have _ : IsUniformAddGroup C(ℂ, ℂ) := ⟨huc⟩
  have hbase := ContinuousMap.withSeminorms_compactSeminorm ℂ ℂ (X := ℂ)
  refine hbase.congr ?_ ?_
  · intro k
    refine ⟨{⟨Metric.closedBall (0 : ℂ) ((k : ℝ) + 1), isCompact_closedBall 0 ((k : ℝ) + 1)⟩},
      1, fun f ↦ ?_⟩
    simp [complexDiskSeminorm]
  · intro K
    obtain ⟨R, hKR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨k, hk⟩ := exists_nat_ge R
    refine ⟨{k}, 1, fun f ↦ ?_⟩
    simp only [Seminorm.comp_apply, LinearMap.id_coe, id_eq, Finset.sup_singleton, one_smul]
    exact ContinuousMap.compactSeminorm_mono
      (hKR.trans (Metric.closedBall_subset_closedBall (by linarith))) f

/-- The doubling operator $T = 2I$ on $C(\mathbb{C}, \mathbb{C})$. -/
def doubleComplexMap : C(ℂ, ℂ) ≃L[ℂ] C(ℂ, ℂ) :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := C(ℂ, ℂ)) (Units.mk0 (2 : ℂ) (by norm_num))

@[simp, grind =]
lemma doubleComplexMap_apply (f : C(ℂ, ℂ)) (z : ℂ) : doubleComplexMap f z = 2 * f z := rfl

@[simp, grind =]
lemma doubleComplexMap_symm_apply (f : C(ℂ, ℂ)) (z : ℂ) :
    doubleComplexMap.symm f z = (2 : ℂ)⁻¹ * f z := rfl

private lemma doubleComplexMap_zpow_apply (n : ℤ) (f : C(ℂ, ℂ)) (z : ℂ) :
    (doubleComplexMap ^ n) f z = (2 : ℂ) ^ n * f z := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, coe_cle_zpow_natCast, zpow_natCast]
    induction m with
    | zero => simp [cle_one_apply]
    | succ m ih => rw [pow_succ', cle_mul_apply, doubleComplexMap_apply, ih, pow_succ']; ring
  | negSucc m =>
    have heq : (doubleComplexMap ^ Int.negSucc m) = doubleComplexMap.symm ^ (m + 1) := by
      rw [zpow_negSucc, ← inv_pow]; rfl
    rw [heq, zpow_negSucc, ← inv_pow]
    clear heq
    induction m with
    | zero => simp [doubleComplexMap_symm_apply]
    | succ m ih =>
      rw [pow_succ', cle_mul_apply, doubleComplexMap_symm_apply, ih, pow_succ']; ring

/-- The doubling operator $T = 2I$ on $C(\mathbb{C}, \mathbb{C})$ is uniformly topologically
expansive. -/
theorem doubleComplexMap_isUniformlyExpansiveCLM :
    Dynamics.IsUniformlyExpansiveCLM doubleComplexMap :=
  isUniformlyExpansiveCLM_smul_id (c := (2 : ℂ)) (by norm_num) (by norm_num)

/-- The doubling operator $T = 2I$ on $C(\mathbb{C}, \mathbb{C})$ is hyperbolic. -/
theorem doubleComplexMap_isHyperbolic :
    IsHyperbolic (doubleComplexMap : C(ℂ, ℂ) →L[ℂ] C(ℂ, ℂ)) := by
  refine ⟨⊥, ⊤, ?_⟩
  rw [isHyperbolicSplitting_cle_iff]
  refine ⟨isTopDirectSum2_bot_top_local, fun y hy ↦ by rw [Submodule.mem_bot] at hy ⊢; simp [hy],
    fun _ _ ↦ trivial, fun q hq ↦ ?_⟩
  refine ⟨q, hq, 1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩,
    fun n ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩⟩
  · rw [show (y : C(ℂ, ℂ)) = 0 from y.2, map_zero, map_zero, mul_zero]
  · have hsymm : ∀ (m : ℕ) (w : C(ℂ, ℂ)),
        (doubleComplexMap.symm ^ m) w = ((2 : ℂ)⁻¹ ^ m) • w := fun m w ↦ by
      ext u
      rw [← coe_cle_zpow_neg_natCast, doubleComplexMap_zpow_apply, zpow_neg, zpow_natCast,
        ← inv_pow]
      rfl
    rw [hsymm n z.1, map_smul_eq_mul, norm_pow, norm_inv, Complex.norm_ofNat, one_mul, one_div]

private noncomputable def diskVanishBump (k : ℕ) : C(ℂ, ℂ) :=
  ⟨fun z ↦ algebraMap ℝ ℂ (max 0 (‖z‖ - ((k : ℝ) + 1))), by fun_prop⟩

private lemma diskVanishBump_vanish {k : ℕ} {z : ℂ} (hz : ‖z‖ ≤ (k : ℝ) + 1) :
    diskVanishBump k z = 0 := by
  simp only [diskVanishBump, ContinuousMap.coe_mk, map_eq_zero]
  exact max_eq_left (sub_nonpos.mpr hz)

private lemma diskVanishBump_ne_zero (k : ℕ) : diskVanishBump k ≠ 0 := by
  intro h0
  have h1 := congrFun (congrArg DFunLike.coe h0) ((k + 2 : ℕ) : ℂ)
  simp only [diskVanishBump, ContinuousMap.coe_mk, ContinuousMap.coe_zero, Pi.zero_apply,
    map_eq_zero] at h1
  have hnorm : ‖((k + 2 : ℕ) : ℂ)‖ = (k : ℝ) + 2 := by
    have heq : ((k + 2 : ℕ) : ℂ) = (((k + 2 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    push_cast; ring
  rw [hnorm] at h1
  have hpos : (0 : ℝ) < max 0 (((k : ℝ) + 2) - ((k : ℝ) + 1)) := lt_max_of_lt_right (by linarith)
  linarith

/-- The doubling operator $T = 2I$ on $C(\mathbb{C}, \mathbb{C})$ is **not** metrically two-sided
expansive with respect to the canonical Fréchet series metric
`frechetSeriesMetricSpace complexDiskSeminorm withSeminorms_complexDiskSeminorm`. -/
theorem doubleComplexMap_not_isTwoSidedExpansive_frechetSeries :
    ¬ @Dynamics.IsTwoSidedExpansive C(ℂ, ℂ)
      (frechetSeriesMetricSpace complexDiskSeminorm
        withSeminorms_complexDiskSeminorm).toPseudoMetricSpace
      doubleComplexMap.toHomeomorph := by
  let _ : MetricSpace C(ℂ, ℂ) :=
    frechetSeriesMetricSpace complexDiskSeminorm withSeminorms_complexDiskSeminorm
  rw [Dynamics.isTwoSidedExpansive_iff]
  rintro ⟨c, hc, hT⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1 / 2 : ℝ) < 1)
  have hk_div : 1 / (2 : ℝ) ^ (k + 1) ≤ c := by
    have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)
    simpa only [one_div, inv_pow] using (h1.trans hk.le)
  let f : C(ℂ, ℂ) := diskVanishBump k
  have hvan : ∀ n : ℤ, ∀ j ≤ k,
      complexDiskSeminorm j ((doubleComplexMap ^ n) f - 0) = 0 := fun n j hj ↦ by
    refine complexDiskSeminorm_eq_zero_of_support_disjoint (fun z hz ↦ ?_) j hj
    rw [ContinuousMap.sub_apply, ContinuousMap.zero_apply, sub_zero, doubleComplexMap_zpow_apply,
      diskVanishBump_vanish hz, mul_zero]
  have hfix0 : doubleComplexMap.toHomeomorph (0 : C(ℂ, ℂ)) = 0 := doubleComplexMap.map_zero
  have hle : ∀ n : ℤ,
      dist ((doubleComplexMap.toHomeomorph ^ n) f) ((doubleComplexMap.toHomeomorph ^ n) 0) ≤ c :=
    fun n ↦ by
      rw [Dynamics.homeomorph_zpow_fixed_of_fixed hfix0, coe_cle_zpow_apply]
      exact (frechetSeriesDist_le_inv_two_pow_of_vanish complexDiskSeminorm (hvan n)).trans hk_div
  exact diskVanishBump_ne_zero k (hT hle)

end FrechetSeriesMetric

/-! ### Section 3: Definition 33 and Proposition 35 -/

section OrbitGrowthCharacterizations

/-- On a polynormable space, a continuous linear automorphism `T` is topologically expansive if and
only if for every nonzero `x : X`, its two-sided orbit `{T^n x | n : ℤ}` is not von Neumann
bounded. -/
theorem isExpansiveCLM_iff_not_isVonNBounded_orbit {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X]
    (T : X ≃L[𝕜] X) :
    Dynamics.IsExpansiveCLM T ↔
      ∀ x : X, x ≠ 0 → ¬ Bornology.IsVonNBounded 𝕜 (Set.range fun n : ℤ ↦ (T ^ n) x) := by
  let p : SeminormFamily 𝕜 X {q : Seminorm 𝕜 X // Continuous q} := fun q ↦ q.1
  have hp : WithSeminorms p := PolynormableSpace.withSeminorms 𝕜 X
  rw [hp.isExpansiveCLM_iff, Dynamics.isExpansiveWithSeminorms_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [hp.isVonNBounded_iff_seminorm_bddAbove]
  push Not
  simp only [Subtype.exists, Set.range_comp', p]

/-- On a `T1` topological module `X` whose topology is generated by a directed seminorm family `p`,
an automorphism `T` is topologically expansive with respect to `p` (`1 < c` arbitrary) if and only
if every nonzero `x` admits an index `α` with `p α x ≠ 0` such that every point `y` on the two-sided
orbit of `x` admits `n : ℤ` with `c * p α y ≤ p α ((T ^ n) y)`. -/
theorem isExpansiveWithSeminorms_iff_orbit_gt_one {𝕜 X ι : Type*} [NormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (hdir : Dynamics.IsDirectedSeminormFamily p) (T : X ≃L[𝕜] X)
    {c : ℝ} (hc : 1 < c) :
    Dynamics.IsExpansiveWithSeminorms p T ↔
      ∀ x : X, x ≠ 0 → ∃ α : ι, p α x ≠ 0 ∧
        ∀ y ∈ Set.range fun k : ℤ ↦ (T ^ k) x, ∃ n : ℤ, c * p α y ≤ p α ((T ^ n) y) := by
  rw [Dynamics.isExpansiveWithSeminorms_iff]
  constructor
  · intro hexp x hx
    obtain ⟨α₀, hα₀⟩ := hexp x hx
    obtain ⟨β, hβ⟩ := hp.separating_of_T1 x hx
    obtain ⟨α, hα₀_le, hβ_le⟩ := hdir α₀ β
    have hα_ne : p α x ≠ 0 := fun h0 ↦ hβ (le_antisymm (h0 ▸ hβ_le x) (apply_nonneg _ _))
    have hα_unb : ¬ BddAbove (Set.range fun n : ℤ ↦ p α ((T ^ n) x)) := by
      rintro ⟨M, hM⟩
      exact hα₀ ⟨M, by rintro _ ⟨n, rfl⟩; exact (hα₀_le _).trans (hM ⟨n, rfl⟩)⟩
    refine ⟨α, hα_ne, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_contra! hlt
    refine hα_unb ⟨c * p α ((T ^ k) x), ?_⟩
    rintro _ ⟨m, rfl⟩
    have h1 := (hlt (m - k)).le
    rwa [← cle_zpow_add, sub_add_cancel] at h1
  · intro h x hx
    obtain ⟨α, hα_ne, hstep⟩ := h x hx
    have hα_pos : 0 < p α x := lt_of_le_of_ne (apply_nonneg (p α) x) (Ne.symm hα_ne)
    refine ⟨α, ?_⟩
    have hrec : ∀ j : ℕ, ∃ m : ℤ, c ^ j * p α x ≤ p α ((T ^ m) x) := fun j ↦ by
      induction j with
      | zero => exact ⟨0, by simp [cle_one_apply]⟩
      | succ j ih =>
        obtain ⟨m, hm⟩ := ih
        obtain ⟨n, hn⟩ := hstep ((T ^ m) x) ⟨m, rfl⟩
        refine ⟨n + m, ?_⟩
        rw [cle_zpow_add]
        calc c ^ (j + 1) * p α x = c * (c ^ j * p α x) := by ring
          _ ≤ c * p α ((T ^ m) x) := mul_le_mul_of_nonneg_left hm (by linarith)
          _ ≤ p α ((T ^ n) ((T ^ m) x)) := hn
    rintro ⟨M, hM⟩
    obtain ⟨j, hj⟩ := (tendsto_pow_atTop_atTop_of_one_lt hc).eventually_gt_atTop
      (M / p α x) |>.exists
    obtain ⟨m, hm⟩ := hrec j
    have hle : p α ((T ^ m) x) ≤ M := hM ⟨m, rfl⟩
    have hlt : M < c ^ j * p α x := (div_lt_iff₀ hα_pos).mp hj
    linarith

/-- Orbit-doubling characterization of topological expansivity on a `T1` topological module `X`
whose topology is generated by a directed seminorm family `p`. -/
theorem isExpansiveWithSeminorms_iff_orbit_two {𝕜 X ι : Type*} [NormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (hdir : Dynamics.IsDirectedSeminormFamily p) (T : X ≃L[𝕜] X) :
    Dynamics.IsExpansiveWithSeminorms p T ↔
      ∀ x : X, x ≠ 0 → ∃ α : ι, p α x ≠ 0 ∧
        ∀ y ∈ Set.range fun k : ℤ ↦ (T ^ k) x, ∃ n : ℤ, 2 * p α y ≤ p α ((T ^ n) y) :=
  isExpansiveWithSeminorms_iff_orbit_gt_one hp hdir T one_lt_two

/-- Intrinsic orbit-amplification characterization (`1 < c`) of topological expansivity on any `T1`
polynormable space in terms of continuous seminorms. -/
theorem isExpansiveCLM_iff_orbit_gt_one {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X] [T1Space X]
    (T : X ≃L[𝕜] X) {c : ℝ} (hc : 1 < c) :
    Dynamics.IsExpansiveCLM T ↔
      ∀ x : X, x ≠ 0 → ∃ q : Seminorm 𝕜 X, Continuous q ∧ q x ≠ 0 ∧
        ∀ y ∈ Set.range fun k : ℤ ↦ (T ^ k) x, ∃ n : ℤ, c * q y ≤ q ((T ^ n) y) := by
  let p : SeminormFamily 𝕜 X {q : Seminorm 𝕜 X // Continuous q} := fun q ↦ q.1
  have hp : WithSeminorms p := PolynormableSpace.withSeminorms 𝕜 X
  have hdir : Dynamics.IsDirectedSeminormFamily p := fun q₁ q₂ ↦
    ⟨⟨q₁.1 ⊔ q₂.1, q₁.2.max q₂.2⟩, le_sup_left, le_sup_right⟩
  rw [hp.isExpansiveCLM_iff, isExpansiveWithSeminorms_iff_orbit_gt_one hp hdir T hc]
  simp only [Subtype.exists, p]
  refine forall₂_congr fun x _ ↦ ?_
  constructor
  · rintro ⟨q, hqc, hq0, h⟩
    exact ⟨q, hqc, hq0, h⟩
  · rintro ⟨q, hqc, hq0, h⟩
    exact ⟨q, hqc, ⟨hq0, h⟩⟩

/-- Intrinsic orbit-doubling characterization of topological expansivity on any `T1` polynormable
space in terms of continuous seminorms. -/
theorem isExpansiveCLM_iff_orbit_two {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X] [T1Space X]
    (T : X ≃L[𝕜] X) :
    Dynamics.IsExpansiveCLM T ↔
      ∀ x : X, x ≠ 0 → ∃ q : Seminorm 𝕜 X, Continuous q ∧ q x ≠ 0 ∧
        ∀ y ∈ Set.range fun k : ℤ ↦ (T ^ k) x, ∃ n : ℤ, 2 * q y ≤ q ((T ^ n) y) :=
  isExpansiveCLM_iff_orbit_gt_one T one_lt_two

end OrbitGrowthCharacterizations

/-! ### Section 4: Theorem 36, Corollary 37, and Remark 44 -/

section GeneralizedHyperbolicityEquivalence

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

private lemma isUniformlyExpansiveCLM_of_isHyperbolicSplitting {T : X ≃L[𝕜] X}
    {M N : Submodule 𝕜 X} (hhyp : IsHyperbolicSplitting (T : X →L[𝕜] X) M N) :
    Dynamics.IsUniformlyExpansiveCLM T := by
  obtain ⟨hsum, hM, hN, hdec⟩ := (isHyperbolicSplitting_cle_iff T M N).mp hhyp
  have hM_inv : ∀ y ∈ M, T.symm y ∈ M := fun y hy ↦ by
    have him : T '' (M : Set X) = (M : Set X) := hhyp.image_eq_of_cle.1
    obtain ⟨u, huM, hTu⟩ := him.symm.subset hy
    have hTu' : T u = y := hTu
    rwa [← hTu', T.symm_apply_apply]
  have hN_inv : ∀ z ∈ N, T.symm z ∈ N :=
    ((isGenHyperbolicSplitting_cle_iff T M N).mp hhyp.1).2.2.1
  have hpM_pow : ∀ (n : ℕ) (y : X), y ∈ M → (T.symm ^ n) y ∈ M := fun n y hy ↦ by
    induction n generalizing y with
    | zero => simpa [cle_one_apply] using hy
    | succ n ih => rw [pow_succ', cle_mul_apply]; exact hM_inv _ (ih y hy)
  have hpN_pow : ∀ (n : ℕ) (z : X), z ∈ N → (T ^ n) z ∈ N := fun n z hz ↦ by
    induction n generalizing z with
    | zero => simpa [cle_one_apply] using hz
    | succ n ih => rw [pow_succ', cle_mul_apply]; exact hN _ (ih z hz)
  intro q hq
  obtain ⟨r, hr, c, hc_pos, t, ht, hbound⟩ := hdec q hq
  let qrM : Seminorm 𝕜 X := r.comp hsum.pM.toLinearMap
  let qrN : Seminorm 𝕜 X := r.comp hsum.pN.toLinearMap
  have hqr_cont : Continuous (qrM ⊔ qrN) :=
    (hr.comp hsum.pM.continuous).max (hr.comp hsum.pN.continuous)
  let Apos : Set X := {x ∈ q.unitSphere | 1 / 2 ≤ q (hsum.pN x)}
  let Bneg : Set X := {x ∈ q.unitSphere | 1 / 2 ≤ q (hsum.pM x)}
  have hcov : q.unitSphere = Apos ∪ Bneg := by
    ext x
    simp only [Apos, Bneg, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_contra! hboth
    have hsum_q : q x ≤ q (hsum.pM x) + q (hsum.pN x) := by
      conv_lhs => rw [← hsum.pM_add_pN x]
      exact map_add_le_add q _ _
    have hx1 : q x = 1 := Seminorm.mem_unitSphere_iff.mp hx
    linarith [hboth.1 hx, hboth.2 hx]
  refine ⟨qrM ⊔ qrN, hqr_cont, Apos, Bneg, hcov, fun K ↦ ?_, fun K ↦ ?_⟩
  · have ht_pos : 0 < t := ht.1
    have ht_lt1 : t < 1 := ht.2
    have hgt :=
      ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ ht_pos).mpr ht_lt1)).const_mul_atTop
        (by positivity : 0 < (1 / (2 * c)))).eventually_ge_atTop K
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hgt
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn x hx ↦ ?_⟩
    let zN : N := ⟨hsum.pN x, hsum.pN_mem x⟩
    have hzn_mem : (T ^ n) (zN : X) ∈ N := hpN_pow n _ zN.2
    have hlower : 1 / 2 ≤ c * t ^ n * r ((T ^ n) (zN : X)) := by
      have hbd := (hbound n).2 ⟨(T ^ n) (zN : X), hzn_mem⟩
      rw [cle_symm_pow_pow] at hbd
      exact hx.2.trans hbd
    have hpN_comm : hsum.pN ((T ^ n) x) = (T ^ n) (zN : X) := by
      have hdecomp : (T ^ n) x = (T ^ n) (hsum.pM x) + (T ^ n) (zN : X) := by
        rw [← map_add, hsum.pM_add_pN x]
      have hM_mem : (T ^ n) (hsum.pM x) ∈ M := by
        have : ∀ (k : ℕ) (w : X), w ∈ M → (T ^ k) w ∈ M := fun k w hw ↦ by
          induction k generalizing w with
          | zero => simpa [cle_one_apply] using hw
          | succ k ih => rw [pow_succ', cle_mul_apply]; exact hM _ (ih w hw)
        exact this n _ (hsum.pM_mem x)
      rw [hdecomp, map_add, hsum.pN_eq_zero_of_mem hM_mem, zero_add,
        hsum.pN_eq_self_of_mem hzn_mem]
    have hle_qr : r ((T ^ n) (zN : X)) ≤ (qrM ⊔ qrN) ((T ^ n) x) := by
      calc r ((T ^ n) (zN : X)) = qrN ((T ^ n) x) := by dsimp [qrN]; simp [hpN_comm]
        _ ≤ (qrM ⊔ qrN) ((T ^ n) x) := le_sup_right
    have hct_pos : 0 < c * t ^ n := mul_pos hc_pos (pow_pos ht_pos n)
    have h1 : 1 / (2 * c) * (t⁻¹) ^ n ≤ r ((T ^ n) (zN : X)) := by
      rw [inv_pow]
      have hdiv : (1 / 2 : ℝ) / (c * t ^ n) ≤ r ((T ^ n) (zN : X)) :=
        (div_le_iff₀ hct_pos).mpr (by linarith)
      have heq : 1 / (2 * c) * (t ^ n)⁻¹ = (1 / 2 : ℝ) / (c * t ^ n) := by ring
      rwa [heq]
    exact (hN₀ n hn).trans (h1.trans hle_qr)
  · have ht_pos : 0 < t := ht.1
    have ht_lt1 : t < 1 := ht.2
    have hgt :=
      ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ ht_pos).mpr ht_lt1)).const_mul_atTop
        (by positivity : 0 < (1 / (2 * c)))).eventually_ge_atTop K
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hgt
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn x hx ↦ ?_⟩
    let yM : M := ⟨hsum.pM x, hsum.pM_mem x⟩
    have hym_mem : (T.symm ^ n) (yM : X) ∈ M := hpM_pow n _ yM.2
    have hlower : 1 / 2 ≤ c * t ^ n * r ((T.symm ^ n) (yM : X)) := by
      have hbd := (hbound n).1 ⟨(T.symm ^ n) (yM : X), hym_mem⟩
      rw [cle_pow_symm_pow] at hbd
      exact hx.2.trans hbd
    have hpM_comm : hsum.pM ((T.symm ^ n) x) = (T.symm ^ n) (yM : X) := by
      have hdecomp : (T.symm ^ n) x = (T.symm ^ n) (yM : X) + (T.symm ^ n) (hsum.pN x) := by
        rw [← map_add, hsum.pM_add_pN x]
      have hN_mem : (T.symm ^ n) (hsum.pN x) ∈ N := by
        have : ∀ (k : ℕ) (w : X), w ∈ N → (T.symm ^ k) w ∈ N := fun k w hw ↦ by
          induction k generalizing w with
          | zero => simpa [cle_one_apply] using hw
          | succ k ih => rw [pow_succ', cle_mul_apply]; exact hN_inv _ (ih w hw)
        exact this n _ (hsum.pN_mem x)
      rw [hdecomp, map_add, hsum.pM_eq_self_of_mem hym_mem, hsum.pM_eq_zero_of_mem hN_mem, add_zero]
    have hle_qr : r ((T.symm ^ n) (yM : X)) ≤ (qrM ⊔ qrN) ((T.symm ^ n) x) := by
      calc r ((T.symm ^ n) (yM : X)) = qrM ((T.symm ^ n) x) := by dsimp [qrM]; simp [hpM_comm]
        _ ≤ (qrM ⊔ qrN) ((T.symm ^ n) x) := le_sup_left
    have hct_pos : 0 < c * t ^ n := mul_pos hc_pos (pow_pos ht_pos n)
    have h1 : 1 / (2 * c) * (t⁻¹) ^ n ≤ r ((T.symm ^ n) (yM : X)) := by
      rw [inv_pow]
      have hdiv : (1 / 2 : ℝ) / (c * t ^ n) ≤ r ((T.symm ^ n) (yM : X)) :=
        (div_le_iff₀ hct_pos).mpr (by linarith)
      have heq : 1 / (2 * c) * (t ^ n)⁻¹ = (1 / 2 : ℝ) / (c * t ^ n) := by ring
      rwa [heq]
    exact (hN₀ n hn).trans (h1.trans hle_qr)

/-- Every invertible hyperbolic operator on a topological module over an `RCLike` field is
uniformly topologically expansive (`Dynamics.IsUniformlyExpansiveCLM`). -/
theorem IsHyperbolic.isUniformlyExpansiveCLM {T : X ≃L[𝕜] X}
    (hhyp : IsHyperbolic (T : X →L[𝕜] X)) :
    Dynamics.IsUniformlyExpansiveCLM T := by
  obtain ⟨M, N, hsplit⟩ := hhyp
  exact isUniformlyExpansiveCLM_of_isHyperbolicSplitting hsplit

/-- For any invertible generalized hyperbolic operator $T \in GL(X)$ on a Hausdorff polynormable
space $X$, topological expansivity, uniform topological expansivity, and hyperbolicity are
equivalent. -/
theorem IsGenHyperbolic.expansive_tfae [PolynormableSpace 𝕜 X] [T2Space X]
    {T : X ≃L[𝕜] X} (hgh : IsGenHyperbolic (T : X →L[𝕜] X)) :
    List.TFAE [
      Dynamics.IsExpansiveCLM T,
      Dynamics.IsUniformlyExpansiveCLM T,
      IsHyperbolic (T : X →L[𝕜] X)
    ] := by
  let p : SeminormFamily 𝕜 X {q : Seminorm 𝕜 X // Continuous q} := fun q ↦ q.1
  have hp : WithSeminorms p := PolynormableSpace.withSeminorms 𝕜 X
  tfae_have 3 → 2 := fun hhyp ↦ hhyp.isUniformlyExpansiveCLM
  tfae_have 2 → 1 := fun hue ↦ hue.isExpansiveCLM hp
  tfae_have 1 → 3 := fun hexp ↦ by
    obtain ⟨M, N, hsplit⟩ := hgh
    obtain ⟨hsum, hM, hN_symm, hdec⟩ := (isGenHyperbolicSplitting_cle_iff T M N).mp hsplit
    refine ⟨M, N, ?_⟩
    rw [isHyperbolicSplitting_cle_iff]
    refine ⟨hsum, hM, fun z hz ↦ ?_, hdec⟩
    let x : X := hsum.pM (T z)
    have hxM : x ∈ M := hsum.pM_mem (T z)
    have hxN : T.symm x ∈ N := by
      have hdecomp : T z = x + hsum.pN (T z) := (hsum.pM_add_pN (T z)).symm
      have hsymm_eq : T.symm x = z - T.symm (hsum.pN (T z)) := by
        apply T.injective
        rw [map_sub, T.apply_symm_apply, T.apply_symm_apply]
        exact eq_sub_of_add_eq hdecomp.symm
      rw [hsymm_eq]
      exact N.sub_mem hz (hN_symm _ (hsum.pN_mem (T z)))
    have hx0 : x = 0 := by
      by_contra hx_ne
      let ps : SeminormFamily 𝕜 X {q : Seminorm 𝕜 X // Continuous q} := fun q ↦ q.1
      have hps : WithSeminorms ps := PolynormableSpace.withSeminorms 𝕜 X
      have hexp' := (hps.isExpansiveCLM_iff T).mp hexp
      obtain ⟨⟨q, hq⟩, hq_unb⟩ := (Dynamics.isExpansiveWithSeminorms_iff.mp hexp') x hx_ne
      obtain ⟨r, _, c, hc_pos, t, ht, hbound⟩ := hdec q hq
      have hpow_M : ∀ n : ℕ, q ((T ^ n) x) ≤ c * t ^ n * r x := fun n ↦
        (hbound n).1 ⟨x, hxM⟩
      have hpow_N : ∀ m : ℕ, q ((T.symm ^ (m + 1)) x) ≤ c * t ^ m * r (T.symm x) := fun m ↦ by
        have hpow_eq : (T.symm ^ (m + 1)) x = (T.symm ^ m) (T.symm x) := by
          rw [pow_succ, cle_mul_apply]
        rw [hpow_eq]
        exact (hbound m).2 ⟨T.symm x, hxN⟩
      have hbdd : BddAbove (Set.range fun n : ℤ ↦ q ((T ^ n) x)) := by
        refine ⟨max (c * r x) (c * r (T.symm x)), ?_⟩
        rintro _ ⟨n, rfl⟩
        change q ((T ^ n) x) ≤ max (c * r x) (c * r (T.symm x))
        cases n with
        | ofNat m =>
          rw [Int.ofNat_eq_natCast, coe_cle_zpow_natCast]
          have ht_le1 : t ^ m ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
          exact ((hpow_M m).trans (by
            simpa only [mul_one] using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht_le1 hc_pos.le) (apply_nonneg r x))).trans
            (le_max_left _ _)
        | negSucc m =>
          have heq : (T ^ Int.negSucc m) x = (T.symm ^ (m + 1)) x := by
            rw [zpow_negSucc, ← inv_pow]; rfl
          rw [heq]
          have ht_le1 : t ^ m ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
          exact ((hpow_N m).trans (by
            simpa only [mul_one] using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht_le1 hc_pos.le) (apply_nonneg r (T.symm x)))).trans
            (le_max_right _ _)
      exact hq_unb hbdd
    have hTz_eq : T z = hsum.pN (T z) := by
      conv_lhs => rw [← hsum.pM_add_pN (T z)]
      change x + hsum.pN (T z) = hsum.pN (T z)
      rw [hx0, zero_add]
    rw [hTz_eq]
    exact hsum.pN_mem (T z)
  tfae_finish

/-- Equivalence between topological expansivity and uniform topological expansivity for any
invertible generalized hyperbolic operator on a Hausdorff locally convex space. -/
theorem IsGenHyperbolic.isExpansiveCLM_iff_isUniformlyExpansiveCLM
    [PolynormableSpace 𝕜 X] [T2Space X] {T : X ≃L[𝕜] X}
    (hgh : IsGenHyperbolic (T : X →L[𝕜] X)) :
    Dynamics.IsExpansiveCLM T ↔ Dynamics.IsUniformlyExpansiveCLM T :=
  hgh.expansive_tfae.out 1 2

/-- Equivalence between topological expansivity and hyperbolicity for any invertible generalized
hyperbolic operator on a Hausdorff locally convex space. -/
theorem IsGenHyperbolic.isExpansiveCLM_iff_isHyperbolic
    [PolynormableSpace 𝕜 X] [T2Space X] {T : X ≃L[𝕜] X}
    (hgh : IsGenHyperbolic (T : X →L[𝕜] X)) :
    Dynamics.IsExpansiveCLM T ↔ IsHyperbolic (T : X →L[𝕜] X) :=
  hgh.expansive_tfae.out 1 3

/-- Equivalence between uniform topological expansivity and hyperbolicity for any invertible
generalized hyperbolic operator on a Hausdorff locally convex space. -/
theorem IsGenHyperbolic.isUniformlyExpansiveCLM_iff_isHyperbolic
    [PolynormableSpace 𝕜 X] [T2Space X] {T : X ≃L[𝕜] X}
    (hgh : IsGenHyperbolic (T : X →L[𝕜] X)) :
    Dynamics.IsUniformlyExpansiveCLM T ↔ IsHyperbolic (T : X →L[𝕜] X) :=
  hgh.expansive_tfae.out 2 3

/-- For any invertible operator `T : X ≃L[𝕜] X` on a polynormable space with a nontrivial
hyperbolic splitting (`M ≠ ⊥` and `N ≠ ⊥`), neither `T` nor `T.symm` is topologically positively
expansive. -/
theorem IsHyperbolicSplitting.not_isPositivelyExpansiveCLM_of_nontrivial
    [PolynormableSpace 𝕜 X] {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hhyp : IsHyperbolicSplitting (T : X →L[𝕜] X) M N) (hM_ne : M ≠ ⊥) (hN_ne : N ≠ ⊥) :
    ¬ Dynamics.IsPositivelyExpansiveCLM (T : X →L[𝕜] X) ∧
      ¬ Dynamics.IsPositivelyExpansiveCLM (T.symm : X →L[𝕜] X) := by
  let p : SeminormFamily 𝕜 X {q : Seminorm 𝕜 X // Continuous q} := fun q ↦ q.1
  have hp : WithSeminorms p := PolynormableSpace.withSeminorms 𝕜 X
  obtain ⟨_, _, _, hdec⟩ := (isHyperbolicSplitting_cle_iff T M N).mp hhyp
  have hM_exists : ∃ y ∈ M, y ≠ 0 := by
    by_contra! hall
    apply hM_ne
    ext y
    exact ⟨fun hy ↦ (Submodule.mem_bot 𝕜).mpr (hall y hy),
      fun hy ↦ by rw [Submodule.mem_bot] at hy; rw [hy]; exact M.zero_mem⟩
  have hN_exists : ∃ z ∈ N, z ≠ 0 := by
    by_contra! hall
    apply hN_ne
    ext z
    exact ⟨fun hz ↦ (Submodule.mem_bot 𝕜).mpr (hall z hz),
      fun hz ↦ by rw [Submodule.mem_bot] at hz; rw [hz]; exact N.zero_mem⟩
  obtain ⟨y, hyM, hy0⟩ := hM_exists
  obtain ⟨z, hzN, hz0⟩ := hN_exists
  refine ⟨fun hpe ↦ ?_, fun hpe ↦ ?_⟩
  · have hpe' := (hp.isPositivelyExpansiveCLM_iff (T : X →L[𝕜] X)).mp hpe
    obtain ⟨⟨q, hq⟩, hq_unb⟩ := (Dynamics.isPositivelyExpansiveWithSeminorms_iff.mp hpe') y hy0
    obtain ⟨r, _, c, hc_pos, t, ht, hbound⟩ := hdec q hq
    refine hq_unb ⟨c * r y, ?_⟩
    rintro _ ⟨n, rfl⟩
    change q (((T : X →L[𝕜] X) ^ n) y) ≤ c * r y
    rw [← coe_cle_pow_eq_clm_pow]
    have ht_le : t ^ n ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    exact ((hbound n).1 ⟨y, hyM⟩).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht_le hc_pos.le) (apply_nonneg r y))
  · have hpe' := (hp.isPositivelyExpansiveCLM_iff (T.symm : X →L[𝕜] X)).mp hpe
    obtain ⟨⟨q, hq⟩, hq_unb⟩ := (Dynamics.isPositivelyExpansiveWithSeminorms_iff.mp hpe') z hz0
    obtain ⟨r, _, c, hc_pos, t, ht, hbound⟩ := hdec q hq
    refine hq_unb ⟨c * r z, ?_⟩
    rintro _ ⟨n, rfl⟩
    change q (((T.symm : X →L[𝕜] X) ^ n) z) ≤ c * r z
    rw [← coe_cle_pow_eq_clm_pow]
    have ht_le : t ^ n ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    exact ((hbound n).2 ⟨z, hzN⟩).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht_le hc_pos.le) (apply_nonneg r z))

end GeneralizedHyperbolicityEquivalence

end Papers.arxiv_2403_02843
