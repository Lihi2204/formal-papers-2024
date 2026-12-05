module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Luis Acosta Babb, "Exploring Convexity
   in Normed Spaces", arXiv:2405.13463, https://arxiv.org/abs/2405.13463. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.KadecKlee
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2405_13463.Convexity
public import Papers.arxiv_2405_13463.DualityAndRiesz
public import Papers.arxiv_2405_13463.HahnBanach
public import Papers.arxiv_2405_13463.LpConvexity

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Convergence and the Riesz–Radon Property

This module formalizes the weak convergence subsection of Section 2 (Example 17 through
Corollary 23) of Ryan L. Acosta Babb, *Exploring Convexity in Normed Spaces*
(`arXiv:2405.13463v1`).

## Main declarations

* `Papers.«arxiv-2405.13463».mini_extreme_value_theorem`: Example 17, a continuous real-valued
  function on a nonempty compact interval `[a, b]` attains its infimum via sequential compactness.
* `Papers.«arxiv-2405.13463».ellTwoBasis`, `Papers.«arxiv-2405.13463».norm_ellTwoBasis`,
  `Papers.«arxiv-2405.13463».norm_ellTwoBasis_sub`,
  `Papers.«arxiv-2405.13463».ellTwoBasis_no_cauchy_subseq`,
  `Papers.«arxiv-2405.13463».ellTwoBasis_no_convergent_subseq`: Example 18, the standard unit
  vector sequence `(e_n)` in `ℓ²` is bounded with pairwise distance `√2` and has no Cauchy or
  convergent subsequence.
* `Papers.«arxiv-2405.13463».tendsto_weak_iff_forall_dual`: Definition 19, sequential weak
  convergence `x_n ⇀ x` characterized by `f(x_n) → f(x)` for all `f ∈ X*`.
* `Papers.«arxiv-2405.13463».tendsto_weak_of_tendsto`,
  `Papers.«arxiv-2405.13463».tendsto_weak_and_norm_of_tendsto`,
  `Papers.«arxiv-2405.13463».IsRieszRadon`,
  `Papers.«arxiv-2405.13463».isRieszRadon_iff_hasKadecKlee`,
  `Papers.«arxiv-2405.13463».isRieszRadon_of_innerProductSpace`: Equation (4) and the Riesz–Radon
  (Kadec–Klee) property for inner product spaces.
* `Papers.«arxiv-2405.13463».uniformConvexSpace_tendsto_sub_zero_of_tendsto_midpoint_one`:
  Lemma 20, in a uniformly convex space `x_n, y_n ∈ ball(X)` with `‖(x_n + y_n) / 2‖ → 1`
  satisfy `‖x_n - y_n‖ → 0`.
* `Papers.«arxiv-2405.13463».uniformConvexSpace_cauchySeq_of_tendsto_midpoint_one`: Corollary 21,
  a sequence in `ball(X)` with `‖(x_n + x_m) / 2‖ → 1` is Cauchy.
* `Papers.«arxiv-2405.13463».isRieszRadon_of_uniformConvexSpace`: Theorem 22, every uniformly
  convex Banach space is a Riesz–Radon space.
* `Papers.«arxiv-2405.13463».isRieszRadon_measureTheoryLp`,
  `Papers.«arxiv-2405.13463».isRieszRadon_lp`: Corollary 23, `L^p(μ)` and `ℓ^p` (`1 < p < ∞`)
  are Riesz–Radon spaces.

## Source correspondence

* Example 17 (`\label{exa:dmcv}`, L421–430): `mini_extreme_value_theorem`.
* Example 18 (`exploring_convexity.tex`, L433–440): `ellTwoBasis`, `norm_ellTwoBasis`,
  `norm_ellTwoBasis_sub`, `ellTwoBasis_no_cauchy_subseq`, `ellTwoBasis_no_convergent_subseq`.
* Definition 19 (`exploring_convexity.tex`, L443–446): `tendsto_weak_iff_forall_dual`.
* Equation (4) (`\label{eqn:wktostr}`, L453–463): `tendsto_weak_of_tendsto`,
  `tendsto_weak_and_norm_of_tendsto`, `IsRieszRadon`, `isRieszRadon_iff_hasKadecKlee`,
  `isRieszRadon_of_innerProductSpace`.
* Lemma 20 (`exploring_convexity.tex`, L467–477):
  `uniformConvexSpace_tendsto_sub_zero_of_tendsto_midpoint_one`.
* Corollary 21 (`exploring_convexity.tex`, L478–481):
  `uniformConvexSpace_cauchySeq_of_tendsto_midpoint_one`.
* Theorem 22 (`exploring_convexity.tex`, L482–503): `isRieszRadon_of_uniformConvexSpace`.
* Corollary 23 (`exploring_convexity.tex`, L506–508): `isRieszRadon_measureTheoryLp`,
  `isRieszRadon_lp`.
-/

@[expose] public section

namespace Papers.arxiv_2405_13463

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace lp Real

section CompactnessExamples

/-- **Example 17 (Mini Extreme Value Theorem).** A continuous real-valued function `f` on a
nonempty compact interval `[a, b]` attains its infimum `sInf (f '' Set.Icc a b)` at some point
`xStar ∈ Set.Icc a b`, proved via a minimizing sequence and sequential compactness. -/
theorem mini_extreme_value_theorem {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ xStar ∈ Set.Icc a b, f xStar = sInf (f '' Set.Icc a b) := by
  have hne : (f '' Set.Icc a b).Nonempty := ⟨f a, a, Set.left_mem_Icc.2 hab, rfl⟩
  have hbdd : BddBelow (f '' Set.Icc a b) := (isCompact_Icc.image_of_continuousOn hf).bddBelow
  set m : ℝ := sInf (f '' Set.Icc a b)
  have hseq : ∀ n : ℕ, ∃ x ∈ Set.Icc a b, f x < m + 1 / (n + 1 : ℝ) := by
    intro n
    obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := Real.lt_sInf_add_pos hne (by positivity : (0 : ℝ) < 1 / (n + 1))
    exact ⟨x, hx, hy⟩
  choose x hx_mem hx_lt using hseq
  have hfx_lim : Tendsto (fun n ↦ f (x n)) atTop (𝓝 m) := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hge : m ≤ f (x n) := csInf_le hbdd ⟨x n, hx_mem n, rfl⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hge)]
    linarith [hx_lt n]
  obtain ⟨xStar, hxStar_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hx_mem
  have hsub_lim1 : Tendsto (fun n ↦ f (x (φ n))) atTop (𝓝 (f xStar)) :=
    (hf xStar hxStar_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Eventually.of_forall fun n ↦ hx_mem (φ n)))
  have hsub_lim2 : Tendsto (fun n ↦ f (x (φ n))) atTop (𝓝 m) :=
    hfx_lim.comp hφ_mono.tendsto_atTop
  exact ⟨xStar, hxStar_mem, tendsto_nhds_unique hsub_lim1 hsub_lim2⟩

/-- The `n`-th standard unit basis vector `e_n` in `ℓ²(ℕ, 𝕜)`. -/
noncomputable def ellTwoBasis (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : lp (fun _ : ℕ ↦ 𝕜) 2 :=
  lp.single 2 n 1

/-- Every standard unit vector `e_n` in `ℓ²(ℕ, 𝕜)` has norm `1`. -/
theorem norm_ellTwoBasis (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖ellTwoBasis 𝕜 n‖ = 1 := by
  simp [ellTwoBasis, lp.norm_single]

/-- Distinct standard unit vectors `e_n` and `e_k` (`n ≠ k`) in `ℓ²(ℕ, 𝕜)` have distance `√2`. -/
theorem norm_ellTwoBasis_sub (𝕜 : Type*) [RCLike 𝕜] {n k : ℕ} (hnk : n ≠ k) :
    ‖ellTwoBasis 𝕜 n - ellTwoBasis 𝕜 k‖ = √2 := by
  rw [lp.norm_eq_tsum_rpow (p := 2) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hterm : (fun i : ℕ ↦ ‖(ellTwoBasis 𝕜 n - ellTwoBasis 𝕜 k) i‖ ^ (2 : ℝ)) =
      fun i : ℕ ↦ (if i = n then (1 : ℝ) else 0) + (if i = k then (1 : ℝ) else 0) := by
    ext i
    simp only [ellTwoBasis, lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_apply]
    split_ifs with hin hik
    · exact absurd (hin.symm.trans hik) hnk
    · norm_num
    · norm_num
    · norm_num
  rw [hterm]
  have hsum1 : HasSum (fun i : ℕ ↦ if i = n then (1 : ℝ) else 0) 1 := by
    simpa using (hasSum_ite_eq n (1 : ℝ))
  have hsum2 : HasSum (fun i : ℕ ↦ if i = k then (1 : ℝ) else 0) 1 := by
    simpa using (hasSum_ite_eq k (1 : ℝ))
  rw [(hsum1.add hsum2).tsum_eq, Real.sqrt_eq_rpow, one_div]
  norm_num

/-- **Example 18 (Cauchy failure).** The bounded sequence `(e_n)` in `ℓ²(ℕ, 𝕜)` has no Cauchy
subsequence. -/
theorem ellTwoBasis_no_cauchy_subseq (𝕜 : Type*) [RCLike 𝕜] (φ : ℕ → ℕ)
    (hφ : StrictMono φ) :
    ¬ CauchySeq (fun n ↦ ellTwoBasis 𝕜 (φ n)) := by
  intro hcauchy
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy 1 zero_lt_one
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have hdist := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm, norm_ellTwoBasis_sub 𝕜 hne] at hdist
  have hgt : (1 : ℝ) < √2 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
  linarith

/-- **Example 18 (Convergence failure).** The bounded sequence `(e_n)` in `ℓ²(ℕ, 𝕜)` has no
norm-convergent subsequence. -/
theorem ellTwoBasis_no_convergent_subseq (𝕜 : Type*) [RCLike 𝕜] (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ¬ Tendsto (fun n ↦ ellTwoBasis 𝕜 (φ n)) atTop (𝓝 x) := fun hlim ↦
  ellTwoBasis_no_cauchy_subseq 𝕜 φ hφ hlim.cauchySeq

end CompactnessExamples

section WeakConvergenceAndRieszRadon

/-- **Definition 19 (Weak convergence).** A sequence `x_n` in a normed space `X` over `𝕜`
converges weakly to `x₀` if and only if `f (x_n) → f (x₀)` for every continuous linear functional
`f : StrongDual 𝕜 X`. -/
theorem tendsto_weak_iff_forall_dual {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (x : ℕ → X) (x₀ : X) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 X (x n)) atTop (𝓝 (toWeakSpace 𝕜 X x₀)) ↔
      ∀ f : StrongDual 𝕜 X, Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀)) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto

/-- Norm convergence implies weak convergence in any normed space. -/
theorem tendsto_weak_of_tendsto {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {x : ℕ → X} {x₀ : X}
    (hlim : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 X (x n)) atTop (𝓝 (toWeakSpace 𝕜 X x₀)) :=
  (tendsto_weak_iff_forall_dual x x₀).2 fun f ↦ (f.continuous.tendsto x₀).comp hlim

/-- Converse of Equation (4): in any normed space, norm convergence `x_n → x₀` implies both weak
convergence `x_n ⇀ x₀` and norm convergence `‖x_n‖ → ‖x₀‖`. -/
theorem tendsto_weak_and_norm_of_tendsto {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {x : ℕ → X} {x₀ : X}
    (hlim : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 X (x n)) atTop (𝓝 (toWeakSpace 𝕜 X x₀)) ∧
      Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 ‖x₀‖) :=
  ⟨tendsto_weak_of_tendsto hlim, hlim.norm⟩

/-- **Riesz–Radon property.** A normed space `X` over `𝕜` (`ℝ` or `ℂ`) is a *Riesz–Radon* (or
Kadec–Klee) space if whenever `x_n ⇀ x₀` weakly and `‖x_n‖ → ‖x₀‖`, we have `x_n → x₀` in norm.
-/
def IsRieszRadon (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ (x : ℕ → X) (x₀ : X),
    Tendsto (fun n ↦ toWeakSpace 𝕜 X (x n)) atTop (𝓝 (toWeakSpace 𝕜 X x₀)) →
    Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 ‖x₀‖) →
    Tendsto x atTop (𝓝 x₀)

/-- Unfolding characterization of `IsRieszRadon`. -/
@[simp]
theorem isRieszRadon_iff {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsRieszRadon 𝕜 X ↔
      ∀ (x : ℕ → X) (x₀ : X),
        Tendsto (fun n ↦ toWeakSpace 𝕜 X (x n)) atTop (𝓝 (toWeakSpace 𝕜 X x₀)) →
        Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 ‖x₀‖) →
        Tendsto x atTop (𝓝 x₀) :=
  Iff.rfl

/-- `IsRieszRadon 𝕜 X` coincides with `NormedSpace.HasKadecKlee 𝕜 X`. -/
theorem isRieszRadon_iff_hasKadecKlee (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsRieszRadon 𝕜 X ↔ NormedSpace.HasKadecKlee 𝕜 X :=
  ⟨fun h ↦ ⟨fun _ _ hw hn ↦ h _ _ hw hn⟩,
    fun h _ _ hw hn ↦ h.tendsto_of_tendsto_weak_of_tendsto_norm hw hn⟩

/-- **Equation (4) in Hilbert spaces.** Every Hilbert space over `𝕜` (`ℝ` or `ℂ`) is a
Riesz–Radon space, proved directly from the inner product expansion
`‖x_n - x₀‖² = ‖x_n‖² - 2 Re ⟪x₀, x_n⟫ + ‖x₀‖²`. -/
theorem isRieszRadon_of_innerProductSpace (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] :
    IsRieszRadon 𝕜 X := by
  intro x x₀ hweak hnorm
  let f : StrongDual 𝕜 X := InnerProductSpace.toDual 𝕜 X x₀
  have hinner : Tendsto (fun n ↦ ⟪x₀, x n⟫_𝕜) atTop (𝓝 ⟪x₀, x₀⟫_𝕜) := by
    simpa [f, InnerProductSpace.toDual_apply_apply] using
      (tendsto_weak_iff_forall_dual x x₀).1 hweak f
  have hre : Tendsto (fun n ↦ RCLike.re ⟪x₀, x n⟫_𝕜) atTop (𝓝 (‖x₀‖ ^ 2)) := by
    have h1 := RCLike.continuous_re.continuousAt.tendsto.comp hinner
    simpa [Function.comp_def, inner_self_eq_norm_sq] using h1
  have hnorm_sq : Tendsto (fun n ↦ ‖x n‖ ^ 2) atTop (𝓝 (‖x₀‖ ^ 2)) :=
    (continuous_pow 2).continuousAt.tendsto.comp hnorm
  have hdiff_sq : Tendsto (fun n ↦ ‖x n - x₀‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun n ↦ ‖x n - x₀‖ ^ 2) =
        fun n ↦ ‖x n‖ ^ 2 - 2 * RCLike.re ⟪x₀, x n⟫_𝕜 + ‖x₀‖ ^ 2 := by
      ext n
      rw [norm_sub_sq (𝕜 := 𝕜) (x n) x₀, ← inner_conj_symm x₀ (x n), RCLike.conj_re]
    rw [heq]
    have hlim := (hnorm_sq.sub (hre.const_mul 2)).add (tendsto_const_nhds (x := ‖x₀‖ ^ 2))
    convert hlim using 2
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hdiff_sq
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- **Lemma 20.** Let `X` be a uniformly convex real normed space and `x_n, y_n ∈ ball(X)` be
sequences such that `‖(1 / 2 : ℝ) • (x_n + y_n)‖ → 1`. Then `‖x_n - y_n‖ → 0`. -/
theorem uniformConvexSpace_tendsto_sub_zero_of_tendsto_midpoint_one {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [UniformConvexSpace X]
    {x y : ℕ → X} (hx : ∀ n, x n ∈ Metric.closedBall 0 1)
    (hy : ∀ n, y n ∈ Metric.closedBall 0 1)
    (hmid : Tendsto (fun n ↦ ‖(1 / 2 : ℝ) • (x n + y n)‖) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' : ℝ := min ε 2 / 2
  have hε'0 : 0 < ε' := div_pos (lt_min hε two_pos) two_pos
  have hε'2 : ε' ≤ 2 := by
    have hmin : min ε 2 ≤ 2 := min_le_right _ _
    dsimp [ε']
    linarith
  obtain ⟨δ, _, hδ1, hball⟩ := uniformConvexSpace_iff_closedBall.1 ‹_› hε'0 hε'2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hmid (1 - δ) (sub_pos.2 hδ1)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra! hge
  have hmin_le : ε' < ε := by
    have hmin : min ε 2 ≤ ε := min_le_left _ _
    dsimp [ε']
    linarith
  have hlt := hball (hx n) (hy n) (lt_of_lt_of_le hmin_le hge)
  have hdist := hN n hn
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist
  linarith

/-- **Corollary 21.** If `x_n ∈ ball(X)` in a uniformly convex real normed space `X` satisfy
`‖(1 / 2 : ℝ) • (x_n + x_m)‖ → 1` as `n, m → ∞`, then `(x_n)` is a Cauchy sequence in `X`. -/
theorem uniformConvexSpace_cauchySeq_of_tendsto_midpoint_one {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [UniformConvexSpace X]
    {x : ℕ → X} (hx : ∀ n, x n ∈ Metric.closedBall 0 1)
    (hmid : Tendsto (fun p : ℕ × ℕ ↦ ‖(1 / 2 : ℝ) • (x p.1 + x p.2)‖) (atTop ×ˢ atTop) (𝓝 1)) :
    CauchySeq x := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set ε' : ℝ := min ε 2 / 2
  have hε'0 : 0 < ε' := div_pos (lt_min hε two_pos) two_pos
  have hε'2 : ε' ≤ 2 := by
    have hmin : min ε 2 ≤ 2 := min_le_right _ _
    dsimp [ε']
    linarith
  obtain ⟨δ, _, hδ1, hball⟩ := uniformConvexSpace_iff_closedBall.1 ‹_› hε'0 hε'2
  obtain ⟨P, hP, Q, hQ, hPQ⟩ :=
    Filter.eventually_prod_iff.1 (Metric.tendsto_nhds.1 hmid (1 - δ) (sub_pos.2 hδ1))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hP
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hQ
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  by_contra! hge
  have hmin_le : ε' < ε := by
    have hmin : min ε 2 ≤ ε := min_le_left _ _
    dsimp [ε']
    linarith
  have hlt := hball (hx m) (hx n) (lt_of_lt_of_le hmin_le hge)
  have hdist := hPQ (hN₁ m (le_trans (le_max_left _ _) hm)) (hN₂ n (le_trans (le_max_right _ _) hn))
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist
  linarith

/-- **Theorem 22.** Every uniformly convex Banach space over `𝕜` (`ℝ` or `ℂ`) is a Riesz–Radon
space. -/
theorem isRieszRadon_of_uniformConvexSpace (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [UniformConvexSpace X] [CompleteSpace X] :
    IsRieszRadon 𝕜 X := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  intro x x₀ hweak hnorm
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa using hnorm
  have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  have hev_pos : ∀ᶠ n in atTop, 0 < ‖x n‖ := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hnorm (‖x₀‖ / 2) (half_pos hnorm_pos)
    refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have hd := hN n hn
    rw [Real.dist_eq, abs_sub_lt_iff] at hd
    linarith
  let y : ℕ → X := fun n ↦ ((‖x n‖⁻¹ : ℝ) : 𝕜) • x n
  let y₀ : X := ((‖x₀‖⁻¹ : ℝ) : 𝕜) • x₀
  have hy_norm (n : ℕ) (hn : 0 < ‖x n‖) : ‖y n‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hn.le), inv_mul_cancel₀ hn.ne']
  have hy₀_norm : ‖y₀‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hy_ball (n : ℕ) : y n ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases eq_or_lt_of_le (norm_nonneg (x n)) with h0 | hpos
    · simp [y, ← h0]
    · exact (hy_norm n hpos).le
  have hy_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 X (y n)) atTop (𝓝 (toWeakSpace 𝕜 X y₀)) := by
    rw [tendsto_weak_iff_forall_dual] at hweak ⊢
    intro f
    have hinv : Tendsto (fun n ↦ ((‖x n‖⁻¹ : ℝ) : 𝕜)) atTop (𝓝 ((‖x₀‖⁻¹ : ℝ) : 𝕜)) :=
      RCLike.continuous_ofReal.continuousAt.tendsto.comp (hnorm.inv₀ hnorm_pos.ne')
    have hmul := hinv.mul (hweak f)
    have hfun : (fun n ↦ f (y n)) = fun n ↦ ((‖x n‖⁻¹ : ℝ) : 𝕜) * f (x n) := by
      ext n
      simp [y, map_smul, smul_eq_mul]
    have hlim0 : f y₀ = ((‖x₀‖⁻¹ : ℝ) : 𝕜) * f x₀ := by
      dsimp [y₀]
      rw [map_smul, smul_eq_mul]
    rw [hfun, hlim0]
    exact hmul
  obtain ⟨f, hf_le, hf_eq1, hfy₀⟩ := exists_norming_functional (𝕜 := 𝕜) y₀
  have hy₀_ne : y₀ ≠ 0 := norm_ne_zero_iff.1 (by simp [hy₀_norm])
  have hf_norm : ‖f‖ = 1 := hf_eq1 hy₀_ne
  have hfy₀' : f y₀ = 1 := by
    rw [hfy₀, hy₀_norm]
    simp
  have hfy_lim : Tendsto (fun n ↦ f (y n)) atTop (𝓝 1) := by
    rw [← hfy₀']
    exact (tendsto_weak_iff_forall_dual y y₀).1 hy_weak f
  have hmid_prod : Tendsto (fun p : ℕ × ℕ ↦ ‖(1 / 2 : ℝ) • (y p.1 + y p.2)‖)
      (atTop ×ˢ atTop) (𝓝 1) := by
    have hf_mid : Tendsto (fun p : ℕ × ℕ ↦ f ((1 / 2 : ℝ) • (y p.1 + y p.2)))
        (atTop ×ˢ atTop) (𝓝 1) := by
      have h1 : Tendsto (fun p : ℕ × ℕ ↦ f (y p.1)) (atTop ×ˢ atTop) (𝓝 1) :=
        hfy_lim.comp tendsto_fst
      have h2 : Tendsto (fun p : ℕ × ℕ ↦ f (y p.2)) (atTop ×ˢ atTop) (𝓝 1) :=
        hfy_lim.comp tendsto_snd
      have havg := ((h1.add h2).const_mul ((1 / 2 : ℝ) : 𝕜))
      have heq : (fun p : ℕ × ℕ ↦ f ((1 / 2 : ℝ) • (y p.1 + y p.2))) =
          fun p : ℕ × ℕ ↦ ((1 / 2 : ℝ) : 𝕜) * (f (y p.1) + f (y p.2)) := by
        ext p
        rw [← algebraMap_smul 𝕜 (1 / 2 : ℝ), map_smul, map_add, smul_eq_mul]
      rw [heq]
      convert havg using 2
      simp only [one_div, map_inv₀, map_ofNat]
      ring
    have hnorm_mid : Tendsto (fun p : ℕ × ℕ ↦ ‖f ((1 / 2 : ℝ) • (y p.1 + y p.2))‖)
        (atTop ×ˢ atTop) (𝓝 1) := by
      simpa using hf_mid.norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hnorm_mid tendsto_const_nhds
      (fun p ↦ ?_) (fun p ↦ ?_)
    · calc
        ‖f ((1 / 2 : ℝ) • (y p.1 + y p.2))‖ ≤ ‖f‖ * ‖(1 / 2 : ℝ) • (y p.1 + y p.2)‖ :=
          f.le_opNorm _
        _ = ‖(1 / 2 : ℝ) • (y p.1 + y p.2)‖ := by rw [hf_norm, one_mul]
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h1 : ‖y p.1‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy_ball p.1
      have h2 : ‖y p.2‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy_ball p.2
      linarith [norm_add_le (y p.1) (y p.2)]
  have hy_cauchy : CauchySeq y :=
    uniformConvexSpace_cauchySeq_of_tendsto_midpoint_one hy_ball hmid_prod
  obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  have hz_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 X (y n)) atTop (𝓝 (toWeakSpace 𝕜 X z)) :=
    tendsto_weak_of_tendsto hz_lim
  have hy₀_eq_z : y₀ = z := by
    by_contra hne
    obtain ⟨g, _, hgeq⟩ := exists_dual_vector 𝕜 (y₀ - z) (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
    have hgy₀ := (tendsto_weak_iff_forall_dual y y₀).1 hy_weak g
    have hgz := (tendsto_weak_iff_forall_dual y z).1 hz_weak g
    have heq_g : g y₀ = g z := tendsto_nhds_unique hgy₀ hgz
    have hsub0 : g (y₀ - z) = 0 := by rw [map_sub, heq_g, sub_self]
    rw [hsub0] at hgeq
    exact (norm_pos_iff.2 (sub_ne_zero.2 hne)).ne' (by exact_mod_cast hgeq.symm)
  rw [← hy₀_eq_z] at hz_lim
  have hx_eq : ∀ᶠ n in atTop, x n = ((‖x n‖ : ℝ) : 𝕜) • y n := by
    refine hev_pos.mono fun n hn ↦ ?_
    dsimp [y]
    rw [smul_smul, ← map_mul, mul_inv_cancel₀ hn.ne']
    rw [map_one, one_smul]
  have hx₀_eq : x₀ = ((‖x₀‖ : ℝ) : 𝕜) • y₀ := by
    dsimp [y₀]
    rw [smul_smul, ← map_mul, mul_inv_cancel₀ hnorm_pos.ne']
    rw [map_one, one_smul]
  have hscale : Tendsto (fun n ↦ ((‖x n‖ : ℝ) : 𝕜) • y n) atTop (𝓝 x₀) := by
    rw [hx₀_eq]
    exact (RCLike.continuous_ofReal.continuousAt.tendsto.comp hnorm).smul hz_lim
  exact hscale.congr' (hx_eq.mono fun _ h ↦ h.symm)

/-- **Corollary 23 (`L^p(μ)` case).** Every `Lp 𝕜 p μ` space (`1 < p < ∞`) over `𝕜` (`ℝ` or `ℂ`)
is a Riesz–Radon space. -/
theorem isRieszRadon_measureTheoryLp {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    (μ : Measure α) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    IsRieszRadon 𝕜 (Lp 𝕜 p μ) :=
  have _ : UniformConvexSpace (Lp 𝕜 p μ) := measureTheoryLp_uniformConvexSpace_rclike μ hp hp_top
  isRieszRadon_of_uniformConvexSpace 𝕜 (Lp 𝕜 p μ)

/-- **Corollary 23 (sequence-space `ℓ^p` case).** Every `lp (fun _ : ι ↦ 𝕜) p` space
(`1 < p < ∞`) over `𝕜` (`ℝ` or `ℂ`) is a Riesz–Radon space. -/
theorem isRieszRadon_lp {ι 𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    IsRieszRadon 𝕜 (lp (fun _ : ι ↦ 𝕜) p) :=
  have _ : UniformConvexSpace 𝕜 := uniformConvexSpace_of_innerProductSpace 𝕜 𝕜
  have _ : UniformConvexSpace (lp (fun _ : ι ↦ 𝕜) p) := lp_uniformConvexSpace hp hp_top
  isRieszRadon_of_uniformConvexSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) p)

end WeakConvergenceAndRieszRadon

end Papers.arxiv_2405_13463
