module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changbing Hu, Junyuan Yang, James D. Johnson, and Jiaxu Li, "Modeling the distribution of insulin
in pancreas", arXiv:2406.00458 (v1), https://arxiv.org/abs/2406.00458v1. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_00458.MildSolution
public import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Advection--Diffusion Boundary Subspaces, Weighted Resolvent Bounds, and Green's Function

Constructs the boundary-compatible Banach subspaces `SpaceXBC` and `SpaceYBC`, proves the
non-density obstruction on the full space `SpaceX`, establishes the sharp weighted maximum
principle for the scalar advection--diffusion resolvent equation
`λ u - ε u'' + c u' = f` with `u(L) = α u(0)` and `u'(L) = u'(0)` for all `α ≥ 1`, and builds
the explicit Green-function resolvent operator `advDiffResolventCLM : SpaceX L →L[ℝ] SpaceXBC`
together with its weighted norm bound and full resolvent identity.

## Main declarations

* `Papers.arxiv_2406_00458.spaceXBCSubmodule`, `Papers.arxiv_2406_00458.SpaceXBC`,
  `Papers.arxiv_2406_00458.SpaceYBC`: closed boundary-compatible subspaces
  `{φ ∈ C([0, L], ℝ) | φ(L) = α φ(0)}` and their `L²` product.
* `Papers.arxiv_2406_00458.spaceXBCIncl`, `Papers.arxiv_2406_00458.spaceYBCIncl`: canonical
  isometric inclusions into `SpaceX L` and `SpaceY p.L`.
* `Papers.arxiv_2406_00458.advDiff_boundarySubspace_not_dense`,
  `Papers.arxiv_2406_00458.not_exists_semigroup_on_SpaceX_with_bc_domain`: proof that the
  boundary subspace is not dense in `C([0, L], ℝ)`, so no `C₀`-semigroup on `SpaceX L` can have
  generator domain contained in `spaceXBCSubmodule`.
* `Papers.arxiv_2406_00458.advDiffWeight`,
  `Papers.arxiv_2406_00458.advDiff_weighted_resolvent_bound`,
  `Papers.arxiv_2406_00458.advDiff_resolvent_sup_bound`: linear weight
  `w(x) = 1 + (α - 1) x / L` and weighted maximum principle `|u(x)| / w(x) ≤ M / λ`.
* `Papers.arxiv_2406_00458.advDiffResolventCLM`,
  `Papers.arxiv_2406_00458.advDiffResolventCLM_isSol`,
  `Papers.arxiv_2406_00458.advDiffResolventCLM_weighted_le`,
  `Papers.arxiv_2406_00458.norm_advDiffResolventCLM_le`,
  `Papers.arxiv_2406_00458.advDiffResolventCLM_sub_eq`: explicit Green-function resolvent
  operator, classical solution property, weighted estimate, operator norm bound `≤ α / λ`, and
  resolvent identity.

## Axioms

Standard Lean axioms only.
-/

public section

open Filter Set TauCeti.Semigroups
open scoped NNReal Topology

namespace Papers.arxiv_2406_00458

/-! ### Boundary-compatible Banach subspaces and non-density obstruction -/

/-- Closed linear subspace `{φ ∈ C([0, L], ℝ) | φ(L) = α φ(0)}` of boundary-compatible
continuous functions on `[0, L]`. -/
def spaceXBCSubmodule (L α : ℝ) (hL : 0 < L) : Submodule ℝ (SpaceX L) where
  carrier := {φ : SpaceX L |
    φ ⟨L, right_mem_Icc.mpr hL.le⟩ = α * φ ⟨0, left_mem_Icc.mpr hL.le⟩}
  add_mem' {φ ψ} hφ hψ := by
    change φ ⟨L, _⟩ + ψ ⟨L, _⟩ = α * (φ ⟨0, _⟩ + ψ ⟨0, _⟩)
    rw [hφ, hψ]; ring
  zero_mem' := by
    change (0 : ℝ) = α * 0
    ring
  smul_mem' r {φ} hφ := by
    change r * φ ⟨L, _⟩ = α * (r * φ ⟨0, _⟩)
    rw [hφ]; ring

@[simp]
lemma mem_spaceXBCSubmodule_iff {L α : ℝ} {hL : 0 < L} {φ : SpaceX L} :
    φ ∈ spaceXBCSubmodule L α hL ↔
      φ ⟨L, right_mem_Icc.mpr hL.le⟩ = α * φ ⟨0, left_mem_Icc.mpr hL.le⟩ := by rfl

lemma spaceXBCSubmodule_carrier_def (L α : ℝ) (hL : 0 < L) :
    (spaceXBCSubmodule L α hL : Set (SpaceX L)) =
      {φ : SpaceX L | φ ⟨L, right_mem_Icc.mpr hL.le⟩ = α * φ ⟨0, left_mem_Icc.mpr hL.le⟩} := by
  rfl

/-- The boundary-compatible subspace `spaceXBCSubmodule L α hL` is closed in `SpaceX L`. -/
theorem isClosed_spaceXBCSubmodule (L α : ℝ) (hL : 0 < L) :
    IsClosed (spaceXBCSubmodule L α hL : Set (SpaceX L)) := by
  have hL_cont : Continuous (fun φ : SpaceX L ↦ φ ⟨L, right_mem_Icc.mpr hL.le⟩) :=
    (BoundedContinuousFunction.evalCLM ℝ (⟨L, right_mem_Icc.mpr hL.le⟩ : Domain L)).continuous
  have h0_cont : Continuous (fun φ : SpaceX L ↦ φ ⟨0, left_mem_Icc.mpr hL.le⟩) :=
    (BoundedContinuousFunction.evalCLM ℝ (⟨0, left_mem_Icc.mpr hL.le⟩ : Domain L)).continuous
  exact isClosed_eq hL_cont (continuous_const.mul h0_cont)

/-- Scalar Banach space of boundary-compatible continuous functions
`{φ ∈ C([0, L], ℝ) | φ(L) = α φ(0)}`. -/
abbrev SpaceXBC (L α : ℝ) (hL : 0 < L) := spaceXBCSubmodule L α hL

/-- Completeness of `SpaceXBC L α hL` as a closed subspace of the Banach space `SpaceX L`. -/
scoped instance instCompleteSpaceSpaceXBC (L α : ℝ) (hL : 0 < L) :
    CompleteSpace (SpaceXBC L α hL) :=
  (isClosed_spaceXBCSubmodule L α hL).completeSpace_coe

/-- Product Banach space of boundary-compatible glucose--insulin pairs equipped with the
Euclidean product `L²` norm. -/
abbrev SpaceYBC (p : Params) :=
  WithLp 2 (SpaceXBC p.L p.α₁ p.hL × SpaceXBC p.L p.α₂ p.hL)

/-- Canonical isometric inclusion `SpaceXBC L α hL →L[ℝ] SpaceX L`. -/
noncomputable def spaceXBCIncl (L α : ℝ) (hL : 0 < L) :
    SpaceXBC L α hL →L[ℝ] SpaceX L :=
  (spaceXBCSubmodule L α hL).subtypeL

lemma spaceXBCIncl_def (L α : ℝ) (hL : 0 < L) :
    spaceXBCIncl L α hL = (spaceXBCSubmodule L α hL).subtypeL := by rfl

@[simp]
lemma spaceXBCIncl_apply (L α : ℝ) (hL : 0 < L) (φ : SpaceXBC L α hL) :
    spaceXBCIncl L α hL φ = φ.1 := by rfl

lemma norm_spaceXBCIncl_apply (L α : ℝ) (hL : 0 < L) (φ : SpaceXBC L α hL) :
    ‖spaceXBCIncl L α hL φ‖ = ‖φ‖ := by rfl

lemma norm_spaceXBCIncl_le (L α : ℝ) (hL : 0 < L) :
    ‖spaceXBCIncl L α hL‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun φ ↦ by simp)

/-- Canonical isometric inclusion `SpaceYBC p →L[ℝ] SpaceY p.L`. -/
noncomputable def spaceYBCIncl (p : Params) : SpaceYBC p →L[ℝ] SpaceY p.L :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun u ↦ by
      rw [one_mul]
      change ‖WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1)‖ ≤ ‖u‖
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
      exact le_rfl)

lemma spaceYBCIncl_apply_fst (p : Params) (u : SpaceYBC p) :
    (spaceYBCIncl p u).ofLp.1 = u.ofLp.1.1 := by rfl

lemma spaceYBCIncl_apply_snd (p : Params) (u : SpaceYBC p) :
    (spaceYBCIncl p u).ofLp.2 = u.ofLp.2.1 := by rfl

lemma norm_spaceYBCIncl_apply (p : Params) (u : SpaceYBC p) :
    ‖spaceYBCIncl p u‖ = ‖u‖ := by
  change ‖WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1)‖ = ‖u‖
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  rfl

lemma norm_spaceYBCIncl_le (p : Params) : ‖spaceYBCIncl p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u ↦ by
    rw [one_mul, norm_spaceYBCIncl_apply])

/-- The boundary-compatible subspace `{φ ∈ C([0, L], ℝ) | φ(L) = α φ(0)}` is never dense in
`C([0, L], ℝ)` for `L > 0`. -/
theorem advDiff_boundarySubspace_not_dense (L α : ℝ) (hL : 0 < L) :
    ¬ Dense (spaceXBCSubmodule L α hL : Set (SpaceX L)) := by
  intro hdense
  have huniv : (spaceXBCSubmodule L α hL : Set (SpaceX L)) = Set.univ := by
    rw [← (isClosed_spaceXBCSubmodule L α hL).closure_eq, hdense.closure_eq]
  let φ₀ : SpaceX L :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x : Domain L ↦ x.1, continuous_subtype_val⟩
  have hmem : φ₀ ∈ spaceXBCSubmodule L α hL := by
    change φ₀ ∈ (spaceXBCSubmodule L α hL : Set (SpaceX L))
    rw [huniv]; trivial
  rw [mem_spaceXBCSubmodule_iff] at hmem
  have hval : L = α * 0 := hmem
  linarith

/-- Because the generator domain of any `C₀`-semigroup on a Banach space is dense, no
`C₀`-semigroup on the full space `SpaceX L` can have its generator domain contained in the
boundary subspace `spaceXBCSubmodule L α hL`. -/
theorem not_exists_semigroup_on_SpaceX_with_bc_domain (L α : ℝ) (hL : 0 < L)
    (S : StronglyContinuousSemigroup (SpaceX L)) :
    ¬ ((S.generator.domain : Set (SpaceX L)) ⊆
        (spaceXBCSubmodule L α hL : Set (SpaceX L))) := by
  intro hsub
  apply advDiff_boundarySubspace_not_dense L α hL
  have hdense : Dense (S.generator.domain : Set (SpaceX L)) := by
    simpa only [S.generator_domain] using S.dense_domain
  exact hdense.mono hsub

/-! ### Weighted-norm maximum principle -/

/-- Linear boundary weight `w(x) = 1 + ((α - 1) / L) x` interpolating monotonically from
`w(0) = 1` to `w(L) = α`. -/
noncomputable def advDiffWeight (L α x : ℝ) : ℝ :=
  1 + (α - 1) / L * x

lemma advDiffWeight_def (L α x : ℝ) :
    advDiffWeight L α x = 1 + (α - 1) / L * x := by rfl

@[simp]
lemma advDiffWeight_zero (L α : ℝ) : advDiffWeight L α 0 = 1 := by
  simp [advDiffWeight]

lemma advDiffWeight_L {L : ℝ} (hL : L ≠ 0) (α : ℝ) : advDiffWeight L α L = α := by
  simp only [advDiffWeight, div_mul_cancel₀ _ hL]
  ring

lemma one_le_advDiffWeight {L α x : ℝ} (hL : 0 < L) (hα : 1 ≤ α) (hx : x ∈ Icc 0 L) :
    1 ≤ advDiffWeight L α x := by
  rw [advDiffWeight_def]
  have hnn : 0 ≤ (α - 1) / L * x := mul_nonneg (div_nonneg (by linarith) hL.le) hx.1
  linarith

lemma advDiffWeight_pos {L α x : ℝ} (hL : 0 < L) (hα : 1 ≤ α) (hx : x ∈ Icc 0 L) :
    0 < advDiffWeight L α x :=
  lt_of_lt_of_le zero_lt_one (one_le_advDiffWeight hL hα hx)

lemma advDiffWeight_le {L α x : ℝ} (hL : 0 < L) (hα : 1 ≤ α) (hx : x ∈ Icc 0 L) :
    advDiffWeight L α x ≤ α := by
  rw [advDiffWeight_def]
  have h1 : (α - 1) / L * x ≤ (α - 1) / L * L :=
    mul_le_mul_of_nonneg_left hx.2 (div_nonneg (by linarith) hL.le)
  rw [div_mul_cancel₀ _ hL.ne'] at h1
  linarith

private lemma endpoint_max_deriv_nonpos {v v' v'' : ℝ → ℝ} {L α : ℝ}
    (hL : 0 < L) (hα : 0 < α)
    (hmax0 : IsMaxOn v (Icc 0 L) 0) (hvL : v L = v 0) (hv'L : α * v' L = v' 0)
    (hd1 : ∀ x ∈ Icc 0 L, HasDerivAt v (v' x) x)
    (hd2 : HasDerivAt v' (v'' 0) 0) :
    v' 0 = 0 ∧ v'' 0 ≤ 0 := by
  have hv'0_nonpos : v' 0 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hslope := (hd1 0 (left_mem_Icc.mpr hL.le)).tendsto_slope_zero_right
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ * (v (0 + h) - v 0) :=
      hslope.eventually (lt_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set h := min (δ / 2) (L / 2)
    have hh : 0 < h := lt_min (half_pos hδ) (half_pos hL)
    have hdist : dist h 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh]; linarith [min_le_left (δ / 2) (L / 2)]
    have hq := hball hdist hh
    rw [zero_add] at hq
    have hgt : v 0 < v h := by
      have : 0 < v h - v 0 := (mul_pos_iff_of_pos_left (inv_pos.mpr hh)).mp hq
      linarith
    have hle : v h ≤ v 0 := hmax0 ⟨hh.le, by linarith [min_le_right (δ / 2) (L / 2)]⟩
    linarith
  have hv'L_nonneg : 0 ≤ v' L := by
    by_contra hneg
    push Not at hneg
    have hslope := (hd1 L (right_mem_Icc.mpr hL.le)).tendsto_slope_zero_left
    have hev : ∀ᶠ h in 𝓝[<] (0 : ℝ), h⁻¹ * (v (L + h) - v L) < 0 :=
      hslope.eventually (gt_mem_nhds hneg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set h := -min (δ / 2) (L / 2)
    have hh : h < 0 := by
      dsimp only [h]; have := lt_min (half_pos hδ) (half_pos hL); linarith
    have hdist : dist h 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hh]
      dsimp only [h]; linarith [min_le_left (δ / 2) (L / 2)]
    have hq := hball hdist hh
    have hgt : v L < v (L + h) := by
      have hhinv : h⁻¹ < 0 := inv_lt_zero.mpr hh
      nlinarith
    have hmem : L + h ∈ Icc 0 L := by
      dsimp only [h]; constructor <;> linarith [min_le_right (δ / 2) (L / 2), hL]
    have hmaxL : v (L + h) ≤ v L := by rw [hvL]; exact hmax0 hmem
    linarith
  have hv'0 : v' 0 = 0 := by
    have : 0 ≤ v' 0 := by rw [← hv'L]; exact mul_nonneg hα.le hv'L_nonneg
    exact le_antisymm hv'0_nonpos this
  refine ⟨hv'0, ?_⟩
  by_contra hpos
  push Not at hpos
  have hslope := hd2.tendsto_slope_zero_right
  rw [hv'0] at hslope
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ * (v' (0 + h) - 0) :=
    hslope.eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set ε₀ := min (δ / 2) (L / 2)
  have hε₀ : 0 < ε₀ := lt_min (half_pos hδ) (half_pos hL)
  have hstrict : StrictMonoOn v (Icc 0 ε₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 ε₀) ?_ ?_
    · intro x hx
      have hxIcc : x ∈ Icc 0 L :=
        ⟨hx.1, hx.2.trans (by linarith [min_le_right (δ / 2) (L / 2)])⟩
      exact (hd1 x hxIcc).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxIcc : x ∈ Icc 0 L :=
        ⟨hx.1.le, hx.2.le.trans (by linarith [min_le_right (δ / 2) (L / 2)])⟩
      rw [(hd1 x hxIcc).deriv]
      have hh_dist : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
        linarith [hx.2, min_le_left (δ / 2) (L / 2)]
      have hq := hball hh_dist hx.1
      rw [zero_add, sub_zero] at hq
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hx.1)).mp hq
  have hlt : v 0 < v ε₀ := hstrict (left_mem_Icc.mpr hε₀.le) (right_mem_Icc.mpr hε₀.le) hε₀
  have hle : v ε₀ ≤ v 0 := hmax0 ⟨hε₀.le, by linarith [min_le_right (δ / 2) (L / 2)]⟩
  linarith

/-- **Weighted-norm maximum principle for the advection--diffusion resolvent equation**:
for all `ε > 0`, `c > 0`, `L > 0`, `α ≥ 1`, and `λ > 0`, every classical solution of
`λ u - ε u'' + c u' = f` on `[0, L]` with `u(L) = α u(0)` and `u'(L) = u'(0)` satisfies
`|u(x)| / w(x) ≤ M / λ` whenever `|f(x)| / w(x) ≤ M`, where `w(x) = 1 + ((α - 1) / L) x`. -/
theorem advDiff_weighted_resolvent_bound {ε c L α lam M : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L) (hα : 1 ≤ α) (hlam : 0 < lam)
    {f u u' u'' : ℝ → ℝ}
    (hsol : IsAdvDiffResolventSol ε c L α lam f u u' u'')
    (hf : ∀ x ∈ Icc 0 L, |f x| / advDiffWeight L α x ≤ M) :
    ∀ x ∈ Icc 0 L, |u x| / advDiffWeight L α x ≤ M / lam := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hM_nn : 0 ≤ M := by
    have h0 := hf 0 (left_mem_Icc.mpr hL.le)
    rw [advDiffWeight_zero, div_one] at h0
    exact (abs_nonneg (f 0)).trans h0
  let w : ℝ → ℝ := advDiffWeight L α
  set w' : ℝ := (α - 1) / L
  have hw'_nn : 0 ≤ w' := div_nonneg (by linarith) hL.le
  have hw_deriv : ∀ x : ℝ, HasDerivAt w w' x := fun x ↦ by
    have h1 := ((hasDerivAt_id' x).const_mul w').const_add (1 : ℝ)
    rwa [mul_one] at h1
  have hbound_pos : ∀ {g z z' z'' : ℝ → ℝ},
      IsAdvDiffResolventSol ε c L α lam g z z' z'' →
      (∀ x ∈ Icc 0 L, g x / w x ≤ M) →
      ∀ x ∈ Icc 0 L, z x / w x ≤ M / lam := by
    intro g z z' z'' hz hg
    let v : ℝ → ℝ := fun x ↦ z x / w x
    let v' : ℝ → ℝ := fun x ↦ (z' x * w x - z x * w') / (w x) ^ 2
    let v'' : ℝ → ℝ := fun x ↦ (z'' x - 2 * w' * v' x) / w x
    have hv_d1 : ∀ x ∈ Icc 0 L, HasDerivAt v (v' x) x := by
      intro x hx
      have hw_ne : w x ≠ 0 := (advDiffWeight_pos hL hα hx).ne'
      exact (hz.1 x hx).1.div (hw_deriv x) hw_ne
    have hv_d2 : ∀ x ∈ Icc 0 L, HasDerivAt v' (v'' x) x := by
      intro x hx
      have hw_pos : 0 < w x := advDiffWeight_pos hL hα hx
      have hw_ne : w x ≠ 0 := hw_pos.ne'
      have hnum : HasDerivAt (fun y ↦ z' y * w y - z y * w') (z'' x * w x) x := by
        have h1 := (hz.1 x hx).2.mul (hw_deriv x)
        have h2 := (hz.1 x hx).1.mul_const w'
        convert h1.sub h2 using 1
        ring
      have hden : HasDerivAt (fun y ↦ (w y) ^ 2) (2 * w x * w') x := by
        have h1 := (hw_deriv x).pow 2
        convert h1 using 1
        ring
      have hq := hnum.div hden (pow_ne_zero 2 hw_ne)
      convert hq using 1
      dsimp only [v'', v']
      field_simp [hw_ne]
    have hv_cont : ContinuousOn v (Icc 0 L) :=
      fun x hx ↦ (hv_d1 x hx).continuousAt.continuousWithinAt
    have hvL : v L = v 0 := by
      dsimp only [v, w]
      rw [advDiffWeight_L hL.ne', advDiffWeight_zero, div_one, hz.2.2.1,
        mul_div_cancel_left₀ _ hα_pos.ne']
    have hv'L : α * v' L = v' 0 := by
      dsimp only [v', w]
      rw [advDiffWeight_L hL.ne', advDiffWeight_zero, one_pow, div_one, mul_one,
        hz.2.2.1, hz.2.2.2]
      field_simp [hα_pos.ne']
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hv_cont
    have hat_point : ∀ x₁ ∈ Icc 0 L, v' x₁ = 0 → v'' x₁ ≤ 0 → lam * v x₁ ≤ M := by
      intro x₁ hx₁ hv'1 hv''1
      have hw1_pos : 0 < w x₁ := advDiffWeight_pos hL hα hx₁
      have hz1 : z x₁ = w x₁ * v x₁ := by
        dsimp only [v]; field_simp [hw1_pos.ne']
      have hz'1 : z' x₁ = w' * v x₁ := by
        have h0 : z' x₁ * w x₁ - z x₁ * w' = 0 := by
          have := hv'1
          dsimp only [v'] at this
          exact (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 2 hw1_pos.ne')
        rw [hz1] at h0
        have : (z' x₁ - w' * v x₁) * w x₁ = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_right hw1_pos.ne']
      have hz''1 : z'' x₁ = w x₁ * v'' x₁ := by
        dsimp only [v'']
        rw [hv'1, mul_zero, sub_zero]
        field_simp [hw1_pos.ne']
      have hode := hz.2.1 x₁ hx₁
      rw [hz1, hz'1, hz''1] at hode
      have hdiv : (lam + c * w' / w x₁) * v x₁ - ε * v'' x₁ = g x₁ / w x₁ := by
        field_simp [hw1_pos.ne']
        linarith
      have hge := hg x₁ hx₁
      have hε_nn : 0 ≤ -ε * v'' x₁ := mul_nonneg_of_nonpos_of_nonpos (by linarith) hv''1
      have hleM : (lam + c * w' / w x₁) * v x₁ ≤ M := by linarith
      rcases le_or_gt 0 (v x₁) with hv_nn | hv_neg
      · have hcw_nn : 0 ≤ c * w' / w x₁ := div_nonneg (mul_nonneg hc.le hw'_nn) hw1_pos.le
        nlinarith
      · have : lam * v x₁ < 0 := mul_neg_of_pos_of_neg hlam hv_neg
        linarith
    have htop : lam * v x₀ ≤ M := by
      rcases eq_or_lt_of_le hx₀_mem.1 with h0 | hgt0
      · have hmax0 : IsMaxOn v (Icc 0 L) 0 := by rwa [← h0] at hx₀_max
        obtain ⟨hv'0, hv''0⟩ := endpoint_max_deriv_nonpos hL hα_pos hmax0 hvL hv'L
          hv_d1 (hv_d2 0 (left_mem_Icc.mpr hL.le))
        rw [← h0]
        exact hat_point 0 (left_mem_Icc.mpr hL.le) hv'0 hv''0
      · rcases eq_or_lt_of_le hx₀_mem.2 with hL_eq | hltL
        · have hmax0 : IsMaxOn v (Icc 0 L) 0 := by
            intro y hy; rw [← hvL, ← hL_eq]; exact hx₀_max hy
          obtain ⟨hv'0, hv''0⟩ := endpoint_max_deriv_nonpos hL hα_pos hmax0 hvL hv'L
            hv_d1 (hv_d2 0 (left_mem_Icc.mpr hL.le))
          rw [hL_eq, hvL]
          exact hat_point 0 (left_mem_Icc.mpr hL.le) hv'0 hv''0
        · obtain ⟨hv'0, hv''0⟩ := second_deriv_nonpos_of_isMaxOn_Ioo ⟨hgt0, hltL⟩ hx₀_max
            hv_d1 (hv_d2 x₀ hx₀_mem)
          exact hat_point x₀ hx₀_mem hv'0 hv''0
    intro x hx
    rw [le_div_iff₀ hlam, mul_comm]
    have : v x ≤ v x₀ := hx₀_max hx
    nlinarith
  have hneg_sol : IsAdvDiffResolventSol ε c L α lam (fun x ↦ -f x) (fun x ↦ -u x)
      (fun x ↦ -u' x) (fun x ↦ -u'' x) := by
    refine ⟨fun x hx ↦ ⟨(hsol.1 x hx).1.neg, (hsol.1 x hx).2.neg⟩, fun x hx ↦ ?_, ?_, ?_⟩
    · have := hsol.2.1 x hx; linarith
    · have := hsol.2.2.1; linarith
    · have := hsol.2.2.2; linarith
  intro x hx
  have hwx : 0 < w x := advDiffWeight_pos hL hα hx
  rw [div_le_iff₀ hwx, abs_le]
  have h1 := hbound_pos hsol (fun y hy ↦ by
    have hwy : 0 < w y := advDiffWeight_pos hL hα hy
    exact (div_le_div_of_nonneg_right (le_abs_self (f y)) hwy.le).trans (hf y hy)) x hx
  have h2 := hbound_pos hneg_sol (fun y hy ↦ by
    have hwy : 0 < w y := advDiffWeight_pos hL hα hy
    have hneg : -f y ≤ |f y| := neg_le_abs (f y)
    exact (div_le_div_of_nonneg_right hneg hwy.le).trans (hf y hy)) x hx
  rw [div_le_iff₀ hwx] at h1 h2
  constructor <;> linarith

/-- Uniform supremum resolvent bound `|u(x)| ≤ α M / λ` for all `α ≥ 1`, obtained immediately
from `advDiff_weighted_resolvent_bound` and `1 ≤ w(x) ≤ α`. -/
theorem advDiff_resolvent_sup_bound {ε c L α lam M : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L) (hα : 1 ≤ α) (hlam : 0 < lam)
    {f u u' u'' : ℝ → ℝ}
    (hsol : IsAdvDiffResolventSol ε c L α lam f u u' u'')
    (hf : ∀ x ∈ Icc 0 L, |f x| ≤ M) :
    ∀ x ∈ Icc 0 L, |u x| ≤ α * M / lam := by
  have hfw : ∀ x ∈ Icc 0 L, |f x| / advDiffWeight L α x ≤ M := fun x hx ↦ by
    have h1 : 1 ≤ advDiffWeight L α x := one_le_advDiffWeight hL hα hx
    exact (div_le_self (abs_nonneg (f x)) h1).trans (hf x hx)
  have hw := advDiff_weighted_resolvent_bound hε hc hL hα hlam hsol hfw
  intro x hx
  have hwx_pos : 0 < advDiffWeight L α x := advDiffWeight_pos hL hα hx
  have hwx_le : advDiffWeight L α x ≤ α := advDiffWeight_le hL hα hx
  have h1 : |u x| ≤ (M / lam) * advDiffWeight L α x := (div_le_iff₀ hwx_pos).mp (hw x hx)
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0)).trans (hf 0 (left_mem_Icc.mpr hL.le))
  have h2 : (M / lam) * advDiffWeight L α x ≤ (M / lam) * α :=
    mul_le_mul_of_nonneg_left hwx_le (div_nonneg hM_nn hlam.le)
  have h3 : (M / lam) * α = α * M / lam := by ring
  linarith

/-! ### Explicit Green-function resolvent operator -/

/-- Continuous clamping extension of `f ∈ C([0, L], ℝ)` to `ℝ` agreeing with `f` on `[0, L]`. -/
private def extendSpaceX {L : ℝ} (hL : 0 < L) (f : SpaceX L) (x : ℝ) : ℝ :=
  f ⟨max 0 (min L x), le_max_left 0 _, max_le hL.le (min_le_left L x)⟩

private lemma extendSpaceX_eq {L : ℝ} (hL : 0 < L) (f : SpaceX L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    extendSpaceX hL f x = f ⟨x, hx⟩ := by
  dsimp only [extendSpaceX]
  congr 1
  apply Subtype.ext
  simp only [min_eq_right hx.2, max_eq_right hx.1]

private lemma continuous_extendSpaceX {L : ℝ} (hL : 0 < L) (f : SpaceX L) :
    Continuous (extendSpaceX hL f) := by
  refine f.continuous.comp (Continuous.subtype_mk ?_ _)
  exact continuous_const.max (continuous_const.min continuous_id)

private lemma extendSpaceX_add {L : ℝ} (hL : 0 < L) (f g : SpaceX L) (x : ℝ) :
    extendSpaceX hL (f + g) x = extendSpaceX hL f x + extendSpaceX hL g x := rfl

private lemma extendSpaceX_smul {L : ℝ} (hL : 0 < L) (a : ℝ) (f : SpaceX L) (x : ℝ) :
    extendSpaceX hL (a • f) x = a * extendSpaceX hL f x := rfl

/-- Existence of a classical `C²` solution to
`IsAdvDiffResolventSol ε c L α lam (extendSpaceX hL f)` constructed explicitly via variation of
parameters and the nonvanishing boundary determinant. -/
private theorem exists_advDiffResolventSol {ε c L α lam : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L) (hα : 1 ≤ α) (hlam : 0 < lam) (f : SpaceX L) :
    ∃ u u' u'' : ℝ → ℝ, IsAdvDiffResolventSol ε c L α lam (extendSpaceX hL f) u u' u'' := by
  set s := Real.sqrt (c ^ 2 + 4 * ε * lam)
  have hs_gt : c < s := by
    have hsq : c ^ 2 < c ^ 2 + 4 * ε * lam := by nlinarith
    have := Real.sqrt_lt_sqrt (sq_nonneg c) hsq
    rwa [Real.sqrt_sq hc.le] at this
  have hs_pos : 0 < s := hc.trans hs_gt
  have hs_sq : s ^ 2 = c ^ 2 + 4 * ε * lam := Real.sq_sqrt (by positivity)
  set r₁ := (c + s) / (2 * ε)
  set r₂ := (c - s) / (2 * ε)
  have hr₁_pos : 0 < r₁ := div_pos (by linarith) (by positivity)
  have hr₂_neg : r₂ < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hr_diff : r₁ - r₂ = s / ε := by dsimp only [r₁, r₂]; field_simp [hε.ne']; ring
  have hr_sum : r₁ + r₂ = c / ε := by dsimp only [r₁, r₂]; field_simp [hε.ne']; ring
  have hr_diff_pos : 0 < r₁ - r₂ := by rw [hr_diff]; exact div_pos hs_pos hε
  have hr₁_char : lam - ε * r₁ ^ 2 + c * r₁ = 0 := by
    dsimp only [r₁]
    field_simp [hε.ne']
    nlinarith [hs_sq]
  have hr₂_char : lam - ε * r₂ ^ 2 + c * r₂ = 0 := by
    dsimp only [r₂]
    field_simp [hε.ne']
    nlinarith [hs_sq]
  let g : ℝ → ℝ := extendSpaceX hL f
  have hg_cont : Continuous g := continuous_extendSpaceX hL f
  let k₂ : ℝ → ℝ := fun y ↦ Real.exp (-r₂ * y) * g y
  let k₁ : ℝ → ℝ := fun y ↦ Real.exp (-r₁ * y) * g y
  have hk₂_cont : Continuous k₂ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg_cont
  have hk₁_cont : Continuous k₁ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg_cont
  let I₂ : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, k₂ y
  let I₁ : ℝ → ℝ := fun x ↦ ∫ y in x..L, k₁ y
  have hI₂_d : ∀ x : ℝ, HasDerivAt I₂ (k₂ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hk₂_cont.intervalIntegrable 0 x)
      hk₂_cont.stronglyMeasurable.stronglyMeasurableAtFilter hk₂_cont.continuousAt
  have hI₁_d : ∀ x : ℝ, HasDerivAt I₁ (-k₁ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_left (hk₁_cont.intervalIntegrable x L)
      hk₁_cont.stronglyMeasurable.stronglyMeasurableAtFilter hk₁_cont.continuousAt
  let u_p : ℝ → ℝ := fun x ↦ (1 / s) * (Real.exp (r₂ * x) * I₂ x + Real.exp (r₁ * x) * I₁ x)
  let u_p' : ℝ → ℝ :=
    fun x ↦ (1 / s) * (r₂ * Real.exp (r₂ * x) * I₂ x + r₁ * Real.exp (r₁ * x) * I₁ x)
  let u_p'' : ℝ → ℝ :=
    fun x ↦ (1 / s) *
      (r₂ ^ 2 * Real.exp (r₂ * x) * I₂ x + r₁ ^ 2 * Real.exp (r₁ * x) * I₁ x + (r₂ - r₁) * g x)
  have hup_d1 : ∀ x : ℝ, HasDerivAt u_p (u_p' x) x := by
    intro x
    have he₂ : HasDerivAt (fun y ↦ Real.exp (r₂ * y)) (r₂ * Real.exp (r₂ * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul r₂).exp
    have he₁ : HasDerivAt (fun y ↦ Real.exp (r₁ * y)) (r₁ * Real.exp (r₁ * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul r₁).exp
    have hd := ((he₂.mul (hI₂_d x)).add (he₁.mul (hI₁_d x))).const_mul (1 / s)
    convert hd using 1
    dsimp only [u_p', k₂, k₁]
    have hcancel₂ : Real.exp (r₂ * x) * (Real.exp (-r₂ * x) * g x) = g x := by
      rw [← mul_assoc, ← Real.exp_add, show r₂ * x + -r₂ * x = 0 by ring, Real.exp_zero, one_mul]
    have hcancel₁ : Real.exp (r₁ * x) * -(Real.exp (-r₁ * x) * g x) = -g x := by
      rw [mul_neg, ← mul_assoc, ← Real.exp_add, show r₁ * x + -r₁ * x = 0 by ring,
        Real.exp_zero, one_mul]
    rw [hcancel₂, hcancel₁]
    ring
  have hup_d2 : ∀ x : ℝ, HasDerivAt u_p' (u_p'' x) x := by
    intro x
    have he₂ : HasDerivAt (fun y ↦ r₂ * Real.exp (r₂ * y)) (r₂ ^ 2 * Real.exp (r₂ * x)) x := by
      have h := (((hasDerivAt_id' x).const_mul r₂).exp).const_mul r₂
      convert h using 1; ring
    have he₁ : HasDerivAt (fun y ↦ r₁ * Real.exp (r₁ * y)) (r₁ ^ 2 * Real.exp (r₁ * x)) x := by
      have h := (((hasDerivAt_id' x).const_mul r₁).exp).const_mul r₁
      convert h using 1; ring
    have hd := ((he₂.mul (hI₂_d x)).add (he₁.mul (hI₁_d x))).const_mul (1 / s)
    convert hd using 1
    dsimp only [u_p'', k₂, k₁]
    have hcancel₂ : r₂ * Real.exp (r₂ * x) * (Real.exp (-r₂ * x) * g x) = r₂ * g x := by
      rw [mul_assoc, ← mul_assoc (Real.exp (r₂ * x)), ← Real.exp_add,
        show r₂ * x + -r₂ * x = 0 by ring, Real.exp_zero, one_mul]
    have hcancel₁ : r₁ * Real.exp (r₁ * x) * -(Real.exp (-r₁ * x) * g x) = -(r₁ * g x) := by
      rw [mul_neg, mul_assoc, ← mul_assoc (Real.exp (r₁ * x)), ← Real.exp_add,
        show r₁ * x + -r₁ * x = 0 by ring, Real.exp_zero, one_mul]
    rw [hcancel₂, hcancel₁]
    ring
  have hup_ode : ∀ x : ℝ, lam * u_p x - ε * u_p'' x + c * u_p' x = g x := by
    intro x
    dsimp only [u_p, u_p', u_p'']
    have hεr : ε * (r₁ - r₂) = s := by rw [hr_diff]; field_simp [hε.ne']
    have hlin : lam * (1 / s * (Real.exp (r₂ * x) * I₂ x + Real.exp (r₁ * x) * I₁ x)) -
        ε * (1 / s * (r₂ ^ 2 * Real.exp (r₂ * x) * I₂ x + r₁ ^ 2 * Real.exp (r₁ * x) * I₁ x +
          (r₂ - r₁) * g x)) +
        c * (1 / s * (r₂ * Real.exp (r₂ * x) * I₂ x + r₁ * Real.exp (r₁ * x) * I₁ x)) =
        (1 / s) * ((lam - ε * r₂ ^ 2 + c * r₂) * (Real.exp (r₂ * x) * I₂ x) +
          (lam - ε * r₁ ^ 2 + c * r₁) * (Real.exp (r₁ * x) * I₁ x) +
          (ε * (r₁ - r₂)) * g x) := by ring
    rw [hlin, hr₂_char, hr₁_char, hεr]
    field_simp [hs_pos.ne']
    ring
  -- Boundary matrix entries and positivity of determinant
  set a₁₁ := Real.exp (r₁ * L) - α
  set a₁₂ := Real.exp (r₂ * L) - α
  set a₂₁ := r₁ * (Real.exp (r₁ * L) - 1)
  set a₂₂ := r₂ * (Real.exp (r₂ * L) - 1)
  set det := a₁₁ * a₂₂ - a₁₂ * a₂₁
  have hdet_pos : 0 < det := by
    have he1_gt : 1 < Real.exp (r₁ * L) := Real.one_lt_exp_iff.mpr (mul_pos hr₁_pos hL)
    have he2_lt : Real.exp (r₂ * L) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hr₂_neg hL)
    have hterm1 : 0 < (r₁ - r₂) * (Real.exp (r₁ * L) - 1) * (1 - Real.exp (r₂ * L)) :=
      mul_pos (mul_pos hr_diff_pos (by linarith)) (by linarith)
    have hbracket : 0 < r₁ * (Real.exp (r₁ * L) - 1) - r₂ * (Real.exp (r₂ * L) - 1) := by
      have h1 : r₁ * L < Real.exp (r₁ * L) - 1 := by
        linarith [Real.add_one_lt_exp (mul_pos hr₁_pos hL).ne']
      have h2 : 1 - Real.exp (r₂ * L) < -r₂ * L := by
        linarith [Real.add_one_lt_exp (mul_neg_of_neg_of_pos hr₂_neg hL).ne]
      have hr1_gt_neg_r2 : -r₂ < r₁ := by
        have : 0 < r₁ + r₂ := by rw [hr_sum]; exact div_pos hc hε
        linarith
      have hsq : (-r₂) ^ 2 * L < r₁ ^ 2 * L :=
        mul_lt_mul_of_pos_right (by nlinarith) hL
      have ha : r₁ ^ 2 * L < r₁ * (Real.exp (r₁ * L) - 1) := by nlinarith
      have hb : r₂ * (Real.exp (r₂ * L) - 1) < (-r₂) ^ 2 * L := by
        have : r₂ * (Real.exp (r₂ * L) - 1) = (-r₂) * (1 - Real.exp (r₂ * L)) := by ring
        rw [this]; nlinarith
      linarith
    have hdet_eq : det = (r₁ - r₂) * (Real.exp (r₁ * L) - 1) * (1 - Real.exp (r₂ * L)) +
        (α - 1) * (r₁ * (Real.exp (r₁ * L) - 1) - r₂ * (Real.exp (r₂ * L) - 1)) := by
      dsimp only [det, a₁₁, a₁₂, a₂₁, a₂₂]; ring
    rw [hdet_eq]
    have hterm2 : 0 ≤ (α - 1) * (r₁ * (Real.exp (r₁ * L) - 1) - r₂ * (Real.exp (r₂ * L) - 1)) :=
      mul_nonneg (by linarith) hbracket.le
    linarith
  set b₁ := -(u_p L - α * u_p 0)
  set b₂ := -(u_p' L - u_p' 0)
  set C₁ := (a₂₂ * b₁ - a₁₂ * b₂) / det
  set C₂ := (-a₂₁ * b₁ + a₁₁ * b₂) / det
  let u : ℝ → ℝ := fun x ↦ u_p x + C₁ * Real.exp (r₁ * x) + C₂ * Real.exp (r₂ * x)
  let u' : ℝ → ℝ := fun x ↦ u_p' x + C₁ * r₁ * Real.exp (r₁ * x) + C₂ * r₂ * Real.exp (r₂ * x)
  let u'' : ℝ → ℝ :=
    fun x ↦ u_p'' x + C₁ * r₁ ^ 2 * Real.exp (r₁ * x) + C₂ * r₂ ^ 2 * Real.exp (r₂ * x)
  refine ⟨u, u', u'', fun x _ ↦ ⟨?_, ?_⟩, fun x _ ↦ ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun y ↦ C₁ * Real.exp (r₁ * y)) (C₁ * r₁ * Real.exp (r₁ * x)) x := by
      convert (((hasDerivAt_id' x).const_mul r₁).exp).const_mul C₁ using 1; ring
    have h2 : HasDerivAt (fun y ↦ C₂ * Real.exp (r₂ * y)) (C₂ * r₂ * Real.exp (r₂ * x)) x := by
      convert (((hasDerivAt_id' x).const_mul r₂).exp).const_mul C₂ using 1; ring
    exact ((hup_d1 x).add h1).add h2
  · have h1 : HasDerivAt (fun y ↦ C₁ * r₁ * Real.exp (r₁ * y))
        (C₁ * r₁ ^ 2 * Real.exp (r₁ * x)) x := by
      convert (((hasDerivAt_id' x).const_mul r₁).exp).const_mul (C₁ * r₁) using 1; ring
    have h2 : HasDerivAt (fun y ↦ C₂ * r₂ * Real.exp (r₂ * y))
        (C₂ * r₂ ^ 2 * Real.exp (r₂ * x)) x := by
      convert (((hasDerivAt_id' x).const_mul r₂).exp).const_mul (C₂ * r₂) using 1; ring
    exact ((hup_d2 x).add h1).add h2
  · dsimp only [u, u', u'']
    have hode := hup_ode x
    have hid : lam * (u_p x + C₁ * Real.exp (r₁ * x) + C₂ * Real.exp (r₂ * x)) -
        ε * (u_p'' x + C₁ * r₁ ^ 2 * Real.exp (r₁ * x) + C₂ * r₂ ^ 2 * Real.exp (r₂ * x)) +
        c * (u_p' x + C₁ * r₁ * Real.exp (r₁ * x) + C₂ * r₂ * Real.exp (r₂ * x)) =
        (lam * u_p x - ε * u_p'' x + c * u_p' x) +
        C₁ * Real.exp (r₁ * x) * (lam - ε * r₁ ^ 2 + c * r₁) +
        C₂ * Real.exp (r₂ * x) * (lam - ε * r₂ ^ 2 + c * r₂) := by ring
    rw [hid, hode, hr₁_char, hr₂_char]
    ring
  · dsimp only [u]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hsys : a₁₁ * C₁ + a₁₂ * C₂ = b₁ := by
      dsimp only [C₁, C₂]
      have hne := hdet_pos.ne'
      field_simp [hne]
      dsimp only [det]; ring
    dsimp only [a₁₁, a₁₂, b₁] at hsys
    linarith
  · dsimp only [u']
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hsys : a₂₁ * C₁ + a₂₂ * C₂ = b₂ := by
      dsimp only [C₁, C₂]
      have hne := hdet_pos.ne'
      field_simp [hne]
      dsimp only [det]; ring
    dsimp only [a₂₁, a₂₂, b₂] at hsys
    linarith

/-- Auxiliary classical solution function selected for `advDiffResolventCLM`. -/
private noncomputable def advDiffResolventFun {ε c L α lam : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L) (hα : 1 ≤ α) (hlam : 0 < lam)
    (f : SpaceX L) : ℝ → ℝ :=
  (exists_advDiffResolventSol hε hc hL hα hlam f).choose

private lemma advDiffResolventFun_isSol {ε c L α lam : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L) (hα : 1 ≤ α) (hlam : 0 < lam)
    (f : SpaceX L) :
    ∃ u' u'' : ℝ → ℝ,
      IsAdvDiffResolventSol ε c L α lam (extendSpaceX hL f)
        (advDiffResolventFun hε hc hL hα hlam f) u' u'' :=
  (exists_advDiffResolventSol hε hc hL hα hlam f).choose_spec

private lemma advDiffResolventFun_eq_of_isSol {ε c L α lam : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L) (hα : 1 ≤ α) (hlam : 0 < lam)
    {f : SpaceX L} {u u' u'' : ℝ → ℝ}
    (hsol : IsAdvDiffResolventSol ε c L α lam (extendSpaceX hL f) u u' u'') :
    ∀ x ∈ Icc 0 L, u x = advDiffResolventFun hε hc hL hα hlam f x := by
  obtain ⟨v', v'', hv⟩ := advDiffResolventFun_isSol hε hc hL hα hlam f
  have hdiff : IsAdvDiffResolventSol ε c L α lam (fun _ ↦ 0)
      (fun x ↦ u x - advDiffResolventFun hε hc hL hα hlam f x)
      (fun x ↦ u' x - v' x) (fun x ↦ u'' x - v'' x) := by
    refine ⟨fun x hx ↦ ⟨(hsol.1 x hx).1.sub (hv.1 x hx).1, (hsol.1 x hx).2.sub (hv.1 x hx).2⟩,
      fun x hx ↦ ?_, ?_, ?_⟩
    · have h1 := hsol.2.1 x hx; have h2 := hv.2.1 x hx; linarith
    · have h1 := hsol.2.2.1; have h2 := hv.2.2.1; linarith
    · have h1 := hsol.2.2.2; have h2 := hv.2.2.2; linarith
  intro x hx
  exact sub_eq_zero.mp (advDiff_resolvent_unique hε hc hL hα hlam hdiff x hx)

private noncomputable def advDiffResolventToXBC {ε c L α lam : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L) (hα : 1 ≤ α) (hlam : 0 < lam)
    (f : SpaceX L) : SpaceXBC L α hL :=
  ⟨BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Domain L ↦ advDiffResolventFun hε hc hL hα hlam f x.1, by
        obtain ⟨u', u'', hsol⟩ := advDiffResolventFun_isSol hε hc hL hα hlam f
        have hcOn : ContinuousOn (advDiffResolventFun hε hc hL hα hlam f) (Icc 0 L) :=
          fun x hx ↦ (hsol.1 x hx).1.continuousAt.continuousWithinAt
        exact continuousOn_iff_continuous_domRestrict.mp hcOn⟩, by
    obtain ⟨u', u'', hsol⟩ := advDiffResolventFun_isSol hε hc hL hα hlam f
    rw [mem_spaceXBCSubmodule_iff]
    exact hsol.2.2.1⟩

/-- Explicit Green-function resolvent operator
`R(λ) : SpaceX L →L[ℝ] SpaceXBC L α hL` solving `λ u - ε u'' + c u' = f` on `[0, L]`
with `u(L) = α u(0)` and `u'(L) = u'(0)` for all `ε > 0`, `c > 0`, `L > 0`, `α ≥ 1`, `λ > 0`. -/
noncomputable def advDiffResolventCLM {ε c L α : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L) (hα : 1 ≤ α) {lam : ℝ} (hlam : 0 < lam) :
    SpaceX L →L[ℝ] SpaceXBC L α hL :=
  LinearMap.mkContinuous
    { toFun := advDiffResolventToXBC hε hc hL hα hlam
      map_add' := fun f g ↦ by
        obtain ⟨uf', uf'', hsf⟩ := advDiffResolventFun_isSol hε hc hL hα hlam f
        obtain ⟨ug', ug'', hsg⟩ := advDiffResolventFun_isSol hε hc hL hα hlam g
        have hsum : IsAdvDiffResolventSol ε c L α lam (extendSpaceX hL (f + g))
            (fun x ↦ advDiffResolventFun hε hc hL hα hlam f x +
              advDiffResolventFun hε hc hL hα hlam g x)
            (fun x ↦ uf' x + ug' x) (fun x ↦ uf'' x + ug'' x) := by
          refine ⟨fun x hx ↦ ⟨(hsf.1 x hx).1.add (hsg.1 x hx).1,
              (hsf.1 x hx).2.add (hsg.1 x hx).2⟩, fun x hx ↦ ?_, ?_, ?_⟩
          · rw [extendSpaceX_add]; have h1 := hsf.2.1 x hx; have h2 := hsg.2.1 x hx; linarith
          · have h1 := hsf.2.2.1; have h2 := hsg.2.2.1; linarith
          · have h1 := hsf.2.2.2; have h2 := hsg.2.2.2; linarith
        apply Subtype.ext
        ext x
        exact (advDiffResolventFun_eq_of_isSol hε hc hL hα hlam hsum x.1 x.2).symm
      map_smul' := fun a f ↦ by
        obtain ⟨uf', uf'', hsf⟩ := advDiffResolventFun_isSol hε hc hL hα hlam f
        have hsmul : IsAdvDiffResolventSol ε c L α lam (extendSpaceX hL (a • f))
            (fun x ↦ a * advDiffResolventFun hε hc hL hα hlam f x)
            (fun x ↦ a * uf' x) (fun x ↦ a * uf'' x) := by
          refine ⟨fun x hx ↦ ⟨(hsf.1 x hx).1.const_mul a, (hsf.1 x hx).2.const_mul a⟩,
            fun x hx ↦ ?_, ?_, ?_⟩
          · rw [extendSpaceX_smul]; have h1 := hsf.2.1 x hx; linear_combination a * h1
          · have h1 := hsf.2.2.1; linear_combination a * h1
          · have h1 := hsf.2.2.2; linear_combination a * h1
        apply Subtype.ext
        ext x
        exact (advDiffResolventFun_eq_of_isSol hε hc hL hα hlam hsmul x.1 x.2).symm }
    (α / lam)
    (fun f ↦ by
      obtain ⟨u', u'', hsol⟩ := advDiffResolventFun_isSol hε hc hL hα hlam f
      have hf_le : ∀ x ∈ Icc 0 L, |extendSpaceX hL f x| ≤ ‖f‖ := fun x hx ↦ by
        rw [extendSpaceX_eq hL f hx]
        exact f.norm_coe_le_norm ⟨x, hx⟩
      have hsup := advDiff_resolvent_sup_bound hε hc hL hα hlam hsol hf_le
      change ‖(advDiffResolventToXBC hε hc hL hα hlam f).1‖ ≤ (α / lam) * ‖f‖
      rw [BoundedContinuousFunction.norm_le (mul_nonneg (div_nonneg (by linarith) hlam.le)
        (norm_nonneg f))]
      intro x
      have hx := hsup x.1 x.2
      rw [Real.norm_eq_abs]
      calc |advDiffResolventFun hε hc hL hα hlam f x.1|
          ≤ α * ‖f‖ / lam := hx
        _ = (α / lam) * ‖f‖ := by ring)

/-- For every `f : SpaceX L`, `advDiffResolventCLM ... f` is the restriction to `[0, L]` of a
classical `C²` solution to `IsAdvDiffResolventSol` with right-hand side `f`. -/
theorem advDiffResolventCLM_isSol {ε c L α lam : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L) (hα : 1 ≤ α) (hlam : 0 < lam) (f : SpaceX L) :
    ∃ u u' u'' : ℝ → ℝ,
      (∀ x : Domain L, u x.1 = (advDiffResolventCLM hε hc hL hα hlam f).1 x) ∧
      (∀ x ∈ Icc 0 L, HasDerivAt u (u' x) x ∧ HasDerivAt u' (u'' x) x) ∧
      (∀ x : Domain L, lam * u x.1 - ε * u'' x.1 + c * u' x.1 = f x) ∧
      u L = α * u 0 ∧
      u' L = u' 0 := by
  obtain ⟨u', u'', hsol⟩ := advDiffResolventFun_isSol hε hc hL hα hlam f
  refine ⟨advDiffResolventFun hε hc hL hα hlam f, u', u'', fun _ ↦ rfl, hsol.1, fun x ↦ ?_,
    hsol.2.2.1, hsol.2.2.2⟩
  have hode := hsol.2.1 x.1 x.2
  rwa [extendSpaceX_eq hL f x.2] at hode

/-- Uniqueness characterization: any classical `C²` solution `u` of `λ u - ε u'' + c u' = f` on
`[0, L]` with `u(L) = α u(0)` and `u'(L) = u'(0)` agrees with `advDiffResolventCLM ... f`. -/
theorem advDiffResolventCLM_eq_of_isSol {ε c L α lam : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L) (hα : 1 ≤ α) (hlam : 0 < lam)
    {f : SpaceX L} {u u' u'' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc 0 L, HasDerivAt u (u' x) x ∧ HasDerivAt u' (u'' x) x)
    (hode : ∀ x : Domain L, lam * u x.1 - ε * u'' x.1 + c * u' x.1 = f x)
    (hbc1 : u L = α * u 0) (hbc2 : u' L = u' 0) :
    ∀ x : Domain L, (advDiffResolventCLM hε hc hL hα hlam f).1 x = u x.1 := by
  have hsol : IsAdvDiffResolventSol ε c L α lam (extendSpaceX hL f) u u' u'' :=
    ⟨hd, fun x hx ↦ by rw [extendSpaceX_eq hL f hx]; exact hode ⟨x, hx⟩, hbc1, hbc2⟩
  intro x
  exact (advDiffResolventFun_eq_of_isSol hε hc hL hα hlam hsol x.1 x.2).symm

/-- Weighted norm estimate for `advDiffResolventCLM`: if `|f(x)| / w(x) ≤ M` on `[0, L]`, then
`|(R(λ) f)(x)| / w(x) ≤ M / λ` on `[0, L]`. -/
theorem advDiffResolventCLM_weighted_le {ε c L α lam M : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L) (hα : 1 ≤ α) (hlam : 0 < lam)
    {f : SpaceX L}
    (hf : ∀ x : Domain L, |f x| / advDiffWeight L α x.1 ≤ M) :
    ∀ x : Domain L,
      |(advDiffResolventCLM hε hc hL hα hlam f).1 x| / advDiffWeight L α x.1 ≤ M / lam := by
  obtain ⟨u', u'', hsol⟩ := advDiffResolventFun_isSol hε hc hL hα hlam f
  have hfw : ∀ x ∈ Icc 0 L, |extendSpaceX hL f x| / advDiffWeight L α x ≤ M := fun x hx ↦ by
    rw [extendSpaceX_eq hL f hx]; exact hf ⟨x, hx⟩
  intro x
  exact advDiff_weighted_resolvent_bound hε hc hL hα hlam hsol hfw x.1 x.2

/-- Operator norm bound `‖advDiffResolventCLM ...‖ ≤ α / λ`. -/
theorem norm_advDiffResolventCLM_le {ε c L α lam : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L) (hα : 1 ≤ α) (hlam : 0 < lam) :
    ‖advDiffResolventCLM hε hc hL hα hlam‖ ≤ α / lam :=
  LinearMap.mkContinuous_norm_le _ (div_nonneg (by linarith) hlam.le) _

/-- **Full resolvent identity on `SpaceX L`**: for all `λ > 0`, `μ > 0`, and `f : SpaceX L`,
`R(λ) f - R(μ) f = (μ - λ) • R(μ) (R(λ) f)`. -/
theorem advDiffResolventCLM_sub_eq {ε c L α lam mu : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L) (hα : 1 ≤ α)
    (hlam : 0 < lam) (hmu : 0 < mu) (f : SpaceX L) :
    advDiffResolventCLM hε hc hL hα hlam f - advDiffResolventCLM hε hc hL hα hmu f =
      (mu - lam) •
        advDiffResolventCLM hε hc hL hα hmu (advDiffResolventCLM hε hc hL hα hlam f).1 := by
  obtain ⟨u₁, u₁', u₁'', hu₁, hd₁, hode₁, hbc1₁, hbc2₁⟩ :=
    advDiffResolventCLM_isSol hε hc hL hα hlam f
  obtain ⟨u₂, u₂', u₂'', hu₂, hd₂, hode₂, hbc1₂, hbc2₂⟩ :=
    advDiffResolventCLM_isSol hε hc hL hα hmu f
  obtain ⟨v, v', v'', hv, hdv, hodev, hbc1v, hbc2v⟩ :=
    advDiffResolventCLM_isSol hε hc hL hα hmu (advDiffResolventCLM hε hc hL hα hlam f).1
  have hdiff : IsAdvDiffResolventSol ε c L α mu (fun _ ↦ 0)
      (fun x ↦ u₁ x - u₂ x - (mu - lam) * v x)
      (fun x ↦ u₁' x - u₂' x - (mu - lam) * v' x)
      (fun x ↦ u₁'' x - u₂'' x - (mu - lam) * v'' x) := by
    refine ⟨fun x hx ↦ ⟨((hd₁ x hx).1.sub (hd₂ x hx).1).sub ((hdv x hx).1.const_mul (mu - lam)),
        ((hd₁ x hx).2.sub (hd₂ x hx).2).sub ((hdv x hx).2.const_mul (mu - lam))⟩,
      fun x hx ↦ ?_, ?_, ?_⟩
    · have h1 := hode₁ ⟨x, hx⟩
      have h2 := hode₂ ⟨x, hx⟩
      have h3 := hodev ⟨x, hx⟩
      have hu1x := hu₁ ⟨x, hx⟩
      dsimp only at h1 h2 h3 hu1x
      rw [← hu1x] at h3
      linear_combination h1 - h2 - (mu - lam) * h3
    · linear_combination hbc1₁ - hbc1₂ - (mu - lam) * hbc1v
    · linear_combination hbc2₁ - hbc2₂ - (mu - lam) * hbc2v
  apply Subtype.ext
  ext x
  have h0 := advDiff_resolvent_unique hε hc hL hα hmu hdiff x.1 x.2
  have hx1 := hu₁ x
  have hx2 := hu₂ x
  have hxv := hv x
  rw [hx1, hx2, hxv] at h0
  change (advDiffResolventCLM hε hc hL hα hlam f).1 x -
      (advDiffResolventCLM hε hc hL hα hmu f).1 x =
    (mu - lam) *
      (advDiffResolventCLM hε hc hL hα hmu (advDiffResolventCLM hε hc hL hα hlam f).1).1 x
  linarith

end Papers.arxiv_2406_00458
