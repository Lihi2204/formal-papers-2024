module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, "Limited type subsets of
   locally convex spaces", arXiv:2403.02016v1, https://arxiv.org/abs/2403.02016. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_02016/README.md.
-/

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Analysis.LocallyConvex.LocalCompleteness
public import Papers.arxiv_2403_02016.LimitedBasic

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Operator Adjoints, Disk-Span Precompactness, and Sequential Compactness of `(p, q)`-Limited Sets

Operator characterizations, Banach-disk precompactness criteria, `ℓ₁⁰` / `ℓ₁` sequence synthesis
operators, and compact-type operator equivalences for `(p, q)`-limited and `(p, q)`-`ℰ`-limited
subsets from Saak Gabriyelyan, *Limited type subsets of locally convex spaces*, `arXiv:2403.02016v1`
(Sections 3 and 5):

1. **Transpose of the `ℓ₁⁰(A)` synthesis operator**: weak-`*` transpose `diskLpOneAdjoint` of
   `LocallyConvex.diskLpOneSubCLM`, finite-support duality identity, exact `ℓ_∞(A)` norm equality
   with `dualSupNorm A` (including `A = ∅`), and equivalence of `IsPQLimited` (and `IsPQELimited` on
   `p`-barrelled spaces) with `(q, p)`-convergence of `diskLpOneAdjoint`.
2. **Normed-domain operators and weak-`*` to strong-dual adjoints**: `weakDualAdjoint`, identity
between operator norm and
   `dualSupNorm` on images of the closed unit ball, and equivalence of `(p, q)`-limitedness of
   `T '' Metric.closedBall 0 1` with `(q, p)`-convergence of `weakDualAdjoint T`.
3. **Spaces in which `(p, q)`-limited sets are precompact**:
   equivalence of precompactness of all `(p, q)`-limited (resp. `(p, q)`-`ℰ`-limited) sets with
   precompactness of bounded images under operators from locally convex spaces, normed spaces, and
   (under local completeness) Banach spaces via Minkowski-gauge `DiskSpan` inclusions.
4. **Bounded-sequence `ℓ₁⁰` / `ℓ₁` operators and `p`-convergent adjoints**: action of
`LocallyConvex.lpOneFamilySubCLM` on unit basis
   vectors, continuous extension `lpOneSeqCLM` to `ℓ₁(ℕ, 𝕜)` on locally complete Hausdorff locally
   convex spaces, weak-`*` transpose `lpOneSeqAdjoint` into `ℓ_∞(ℕ, 𝕜)`, and `(q, p)`- /
   `p`-convergence when `Set.range x` is `(p, q)`- / `(p, ∞)`-limited.
5. **Operator characterizations of sequential compactness properties of `(p, q)`-limited sets**:
equivalences across arbitrary normed domains, `ℓ₁⁰`, set
   properties on `(p, q)`-limited subsets, and (under local completeness) `ℓ₁` for all six
   sequential compactness / precompactness classes.

## Main declarations

- `Papers.arxiv_2403_02016.diskLpOneAdjoint`,
  `Papers.arxiv_2403_02016.apply_diskLpOneSubCLM_eq_tsum`,
  `Papers.arxiv_2403_02016.norm_diskLpOneAdjoint_toWeakDual`,
  `Papers.arxiv_2403_02016.isPQLimited_iff_isQPConvergent_diskLpOneAdjoint`,
  `Papers.arxiv_2403_02016.isPQELimited_iff_isQPConvergent_diskLpOneAdjoint`
- `Papers.arxiv_2403_02016.weakDualAdjoint`,
  `Papers.arxiv_2403_02016.norm_comp_eq_dualSupNorm_image_closedBall`,
  `Papers.arxiv_2403_02016.isPQLimited_image_closedBall_iff_isQPConvergent_weakDualAdjoint`
- `Papers.arxiv_2403_02016.isPQLimited_totallyBounded_tfae`,
  `Papers.arxiv_2403_02016.isPQLimited_totallyBounded_of_isLocallyComplete_tfae`,
  `Papers.arxiv_2403_02016.isPQELimited_totallyBounded_tfae`,
  `Papers.arxiv_2403_02016.isPQELimited_totallyBounded_of_isLocallyComplete_tfae`
- `Papers.arxiv_2403_02016.lpOneSeqCLM`, `Papers.arxiv_2403_02016.lpOneSeqAdjoint`,
  `Papers.arxiv_2403_02016.norm_lpOneSeqAdjoint_toWeakDual`,
  `Papers.arxiv_2403_02016.isPQLimited_range_iff_isQPConvergent_lpOneSeqAdjoint`,
  `Papers.arxiv_2403_02016.IsPQLimited.isPConvergent_lpOneSeqAdjoint`
- `Papers.arxiv_2403_02016.isWeaklySeqCompactOp_isPQLimited_tfae`,
  `Papers.arxiv_2403_02016.isSeqCompactOp_isPQLimited_tfae`,
  `Papers.arxiv_2403_02016.isWeaklySeqPrecompactOp_isPQLimited_tfae`,
  `Papers.arxiv_2403_02016.isSeqPrecompactOp_isPQLimited_tfae`,
  `Papers.arxiv_2403_02016.isRelWeaklySeqPCompact_isPQLimited_tfae`,
  `Papers.arxiv_2403_02016.isWeaklySeqPPrecompact_isPQLimited_tfae`

## Source correspondence

`main.tex` (`arXiv:2403.02016v1`):
- `\label{equ:L1-E}`, `\label{t:pq-limited-summing}`: `diskLpOneAdjoint`,
  `apply_diskLpOneSubCLM_eq_tsum`, `norm_diskLpOneAdjoint`, `norm_diskLpOneAdjoint_toWeakDual`,
  `isPQLimited_iff_isQPConvergent_diskLpOneAdjoint`,
  `isPQELimited_iff_isQPConvergent_diskLpOneAdjoint`
- `\label{t:qp-convergent-pq-limited-1}`: `weakDualAdjoint`, `dualSupNorm_closedBall_eq_norm`,
  `norm_comp_eq_dualSupNorm_image_closedBall`, `norm_weakDualAdjoint_eq_dualSupNorm`,
  `isPQLimited_image_closedBall_iff_isQPConvergent_weakDualAdjoint`,
  `isPQELimited_image_closedBall_iff_isQPConvergent_weakDualAdjoint`
- `\label{t:limited-set-precompact}`: `isPQLimited_totallyBounded_tfae`,
  `isPQLimited_totallyBounded_of_isLocallyComplete_tfae`, `isPQELimited_totallyBounded_tfae`,
  `isPQELimited_totallyBounded_of_isLocallyComplete_tfae`
- `\label{p:seq-p-convergent}`: `lpOneFamilySubCLM_single_one`, `lpOneSeqCLM`, `lpOneSeqCLM_coe`,
  `lpOneSeqCLM_single`, `lpOneSeqCLM_single_one`, `lpOneSeqCLM_unique`, `lpOneSeqAdjoint`,
  `apply_lpOneFamilySubCLM_eq_tsum`, `norm_lpOneSeqAdjoint`, `norm_lpOneSeqAdjoint_toWeakDual`,
  `isPQLimited_range_iff_isQPConvergent_lpOneSeqAdjoint`,
  `IsPQLimited.isQPConvergent_lpOneSeqAdjoint`, `IsPQLimited.isPConvergent_lpOneSeqAdjoint`
- `\label{t:qp*-convergent-Limited}`: `isWeaklySeqCompactOp_isPQLimited_tfae`,
  `isWeaklySeqCompactOp_isPQLimited_of_isLocallyComplete_tfae`,
  `isSeqCompactOp_isPQLimited_tfae`, `isSeqCompactOp_isPQLimited_of_isLocallyComplete_tfae`,
  `isWeaklySeqPrecompactOp_isPQLimited_tfae`,
  `isWeaklySeqPrecompactOp_isPQLimited_of_isLocallyComplete_tfae`,
  `isSeqPrecompactOp_isPQLimited_tfae`, `isSeqPrecompactOp_isPQLimited_of_isLocallyComplete_tfae`,
  `isRelWeaklySeqPCompact_isPQLimited_tfae`,
  `isRelWeaklySeqPCompact_isPQLimited_of_isLocallyComplete_tfae`,
  `isWeaklySeqPPrecompact_isPQLimited_tfae`,
  `isWeaklySeqPPrecompact_isPQLimited_of_isLocallyComplete_tfae`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02016

open Bornology Filter Function LocallyConvex Metric Set TopologicalSpace Topology
open scoped BigOperators ComplexOrder ENNReal NNReal Pointwise UniformConvergenceCLM ZeroAtInfty

/-! ### 1. Transpose of `T_A : ℓ₁⁰(A) → E` and `(q, p)`-Convergence -/

section DiskLpOneAdjoint

section GeneralTVS
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {p q : ℝ≥0∞}

/-- Weak-`*` transpose `T_A^* : WeakDual 𝕜 E →ₗ[𝕜] ℓ_∞(A)` sending `χ` to `(χ a)_{a ∈ A}`. -/
noncomputable def diskLpOneAdjoint (A : Set E) (hA : IsVonNBounded 𝕜 A) :
    WeakDual 𝕜 E →ₗ[𝕜] lp (fun _ : A ↦ 𝕜) ∞ where
  toFun χ := ⟨fun a : A ↦ χ (a : E), memℓp_infty ⟨dualSupNorm A (WeakDual.toStrongDual χ), by
    rintro _ ⟨a, rfl⟩
    exact norm_apply_le_dualSupNorm_of_isVonNBounded hA (WeakDual.toStrongDual χ) a.2⟩⟩
  map_add' _ _ := by ext a; rfl
  map_smul' _ _ := by ext a; rfl

@[simp, grind =] theorem diskLpOneAdjoint_apply (A : Set E) (hA : IsVonNBounded 𝕜 A)
    (χ : WeakDual 𝕜 E) (a : A) : diskLpOneAdjoint A hA χ a = χ (a : E) := by rfl

/-- The `ℓ_∞(A)` norm of `diskLpOneAdjoint A hA χ` equals `dualSupNorm A (WeakDual.toStrongDual χ)`
for every von Neumann bounded set `A` (including `A = ∅`). -/
theorem norm_diskLpOneAdjoint (A : Set E) (hA : IsVonNBounded 𝕜 A) (χ : WeakDual 𝕜 E) :
    ‖diskLpOneAdjoint A hA χ‖ = dualSupNorm A (WeakDual.toStrongDual χ) := by
  rw [lp.norm_eq_ciSup]
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have h0 : Set.range (fun a : (∅ : Set E) ↦ ‖diskLpOneAdjoint ∅ hA χ a‖) = ∅ :=
      Set.range_eq_empty_iff.2 (Set.isEmpty_coe_sort.2 rfl)
    rw [iSup, h0, Real.sSup_empty, dualSupNorm_empty]
  · rw [dualSupNorm_eq_sSup_of_nonempty_isVonNBounded hAne hA (WeakDual.toStrongDual χ), iSup]
    congr 1; ext r; simp only [diskLpOneAdjoint_apply, Set.mem_range, Set.mem_image, Subtype.exists]
    exact ⟨fun ⟨a, ha, hr⟩ ↦ ⟨a, ha, hr⟩, fun ⟨a, ha, hr⟩ ↦ ⟨a, ha, hr⟩⟩

/-- For `χ : StrongDual 𝕜 E`, `‖diskLpOneAdjoint A hA (StrongDual.toWeakDual χ)‖ = dualSupNorm A χ`
for every von Neumann bounded set `A` (including `A = ∅`). -/
@[simp] theorem norm_diskLpOneAdjoint_toWeakDual (A : Set E) (hA : IsVonNBounded 𝕜 A)
    (χ : StrongDual 𝕜 E) : ‖diskLpOneAdjoint A hA (StrongDual.toWeakDual χ)‖ = dualSupNorm A χ := by
  have hid : WeakDual.toStrongDual (StrongDual.toWeakDual χ) = χ := by ext x; rfl
  rw [norm_diskLpOneAdjoint, hid]

/-- A von Neumann bounded subset `A ⊆ E` is `(p, q)`-limited if and only if its transpose
`diskLpOneAdjoint A hA : WeakDual 𝕜 E →ₗ[𝕜] ℓ_∞(A)` is `(q, p)`-convergent. -/
theorem isPQLimited_iff_isQPConvergent_diskLpOneAdjoint {A : Set E} (hA : IsVonNBounded 𝕜 A) :
    IsPQLimited 𝕜 p q A ↔ (diskLpOneAdjoint A hA).IsQPConvergent q p := by
  rw [isPQLimited_iff, LinearMap.isQPConvergent_iff]
  refine ⟨fun hlim φ hφ ↦ isStronglyPSummable_iff_norm.2 ?_, fun hconv χ hχ ↦
    ⟨fun n ↦ dualSupENorm_ne_top_of_isVonNBounded hA (χ n), ?_⟩⟩
  · simpa only [Function.comp_apply, norm_diskLpOneAdjoint] using
      (hlim (fun n ↦ WeakDual.toStrongDual (φ n))
        (WeakDual.isWeakStarPSummable_iff_isWeaklyPSummable_toWeakDual.2 hφ)).2
  · simpa only [Function.comp_apply, norm_diskLpOneAdjoint_toWeakDual] using
      isStronglyPSummable_iff_norm.1
        (hconv _ (WeakDual.isWeakStarPSummable_iff_isWeaklyPSummable_toWeakDual.1 hχ))

/-- In a `p`-barrelled space, a von Neumann bounded subset `A ⊆ E` is `(p, q)`-`ℰ`-limited if and
only if `diskLpOneAdjoint A hA : WeakDual 𝕜 E →ₗ[𝕜] ℓ_∞(A)` is `(q, p)`-convergent. -/
theorem isPQELimited_iff_isQPConvergent_diskLpOneAdjoint [IsPBarrelled 𝕜 p E] {A : Set E}
    (hA : IsVonNBounded 𝕜 A) :
    IsPQELimited 𝕜 p q A ↔ (diskLpOneAdjoint A hA).IsQPConvergent q p := by
  rw [← isPQLimited_iff_isPQELimited_of_isPBarrelled]
  exact isPQLimited_iff_isQPConvergent_diskLpOneAdjoint hA
end GeneralTVS

/-- Duality pairing identity between `diskLpOneSubCLM A hA` and `diskLpOneAdjoint A hA`. -/
theorem apply_diskLpOneSubCLM_eq_tsum {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] (A : Set E) (hA : IsVonNBounded 𝕜 A)
    (χ : StrongDual 𝕜 E) (x : finitelySupportedLpOne 𝕜 A) :
    χ (diskLpOneSubCLM A hA x) =
      ∑' a : A, x.1 a * diskLpOneAdjoint A hA (StrongDual.toWeakDual χ) a := by
  classical
  let s : Finset A := x.2.toFinset
  have hzero : ∀ a : A, a ∉ s → x.1 a = 0 := fun a ha ↦
    Function.notMem_support.1 fun hmem ↦ ha (x.2.mem_toFinset.2 hmem)
  rw [diskLpOneSubCLM_apply, tsum_eq_sum (s := s) fun a ha ↦ by simp [hzero a ha], map_sum,
    tsum_eq_sum (s := s) fun a ha ↦ by simp [hzero a ha]]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [map_smul, smul_eq_mul]

end DiskLpOneAdjoint

/-! ### 2. Weak-`*` to Strong-Dual Adjoint of Operators from Normed Spaces -/

section WeakDualAdjoint

/-- Weak-`*` to strong-dual transpose `T^* : WeakDual 𝕜 E →ₗ[𝕜] StrongDual 𝕜 L`. -/
noncomputable def weakDualAdjoint {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L] (T : L →L[𝕜] E) :
    WeakDual 𝕜 E →ₗ[𝕜] StrongDual 𝕜 L where
  toFun χ := (WeakDual.toStrongDual χ).comp T
  map_add' _ _ := by ext y; rfl
  map_smul' _ _ := by ext y; rfl

theorem weakDualAdjoint_def {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
    (T : L →L[𝕜] E) (χ : WeakDual 𝕜 E) :
    weakDualAdjoint T χ = (WeakDual.toStrongDual χ).comp T := by rfl

@[simp, grind =] theorem weakDualAdjoint_apply {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
    (T : L →L[𝕜] E) (χ : WeakDual 𝕜 E) (y : L) : weakDualAdjoint T χ y = χ (T y) := by rfl

section SeminormedDomain
variable {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [SeminormedAddCommGroup L] [NormedSpace 𝕜 L] {p q : ℝ≥0∞}

/-- On a seminormed space `L`, `dualSupENorm` over `Metric.closedBall 0 1` is finite. -/
theorem dualSupENorm_closedBall_ne_top (ψ : StrongDual 𝕜 L) :
    dualSupENorm (Metric.closedBall (0 : L) 1) ψ ≠ ⊤ :=
  dualSupENorm_ne_top_of_isVonNBounded (NormedSpace.isVonNBounded_closedBall 𝕜 L 1) ψ

/-- On a seminormed space `L`, `dualSupNorm` over `Metric.closedBall 0 1` equals operator norm. -/
theorem dualSupNorm_closedBall_eq_norm (ψ : StrongDual 𝕜 L) :
    dualSupNorm (Metric.closedBall (0 : L) 1) ψ = ‖ψ‖ := by
  have hfin := dualSupENorm_closedBall_ne_top ψ
  refine le_antisymm ((dualSupNorm_le_iff hfin (norm_nonneg ψ)).2 fun y hy ↦
      (ψ.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg ψ) (mem_closedBall_zero_iff.1 hy)))
    (ψ.opNorm_le_bound (dualSupNorm_nonneg _ ψ) fun y ↦ ?_)
  rcases (norm_nonneg y).eq_or_lt with hy0 | hy_pos
  · exact (ψ.le_opNorm y).trans (by rw [← hy0, mul_zero, mul_zero])
  · let u : L := ((‖y‖ : 𝕜)⁻¹) • y
    have hu : u ∈ Metric.closedBall (0 : L) 1 := by
      rw [mem_closedBall_zero_iff]; dsimp only [u]
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
    have hle : ‖ψ u‖ ≤ dualSupNorm (Metric.closedBall (0 : L) 1) ψ :=
      norm_apply_le_dualSupNorm hfin hu
    have hψy : ‖ψ y‖ = ‖ψ u‖ * ‖y‖ := by
      dsimp only [u]; rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hy_pos,
        mul_right_comm, inv_mul_cancel₀ hy_pos.ne', one_mul]
    exact hψy ▸ mul_le_mul_of_nonneg_right hle (norm_nonneg y)

private lemma isStronglyPSummable_strongDual_iff_norm {g : ℕ → StrongDual 𝕜 L} :
    IsStronglyPSummable 𝕜 q g ↔ lp.IsSeqInLpOrC0 q (fun n ↦ ‖g n‖) := by
  let sNorm : Seminorm 𝕜 (StrongDual 𝕜 L) :=
    Seminorm.ofSMulLE norm norm_zero norm_add_le fun c ψ ↦ (norm_smul c ψ).le
  have hsNorm_cont : Continuous sNorm := by
    rw [continuous_iff_continuousAt]; intro ψ₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hmem := ContinuousLinearMap.eventually_nhds_zero_mapsTo (𝕜₁ := 𝕜) (σ := RingHom.id 𝕜)
      (NormedSpace.isVonNBounded_closedBall 𝕜 L 1) (Metric.ball_mem_nhds (0 : 𝕜) (half_pos hε))
    refine (((sub_self ψ₀ ▸ (continuous_sub_right ψ₀).continuousAt.tendsto).eventually hmem).mono
      fun ψ hψ ↦ ?_)
    have hdiff : ‖ψ - ψ₀‖ ≤ ε / 2 := (dualSupNorm_closedBall_eq_norm (ψ - ψ₀)) ▸
      (dualSupNorm_le_iff (dualSupENorm_closedBall_ne_top _) (half_pos hε).le).2 fun y hy ↦ by
        simpa [dist_zero_right] using (Metric.mem_ball.1 (hψ hy)).le
    rw [Real.dist_eq]
    exact (abs_norm_sub_norm_le ψ ψ₀).trans_lt (hdiff.trans_lt (half_lt_self hε))
  refine ⟨fun hg ↦ hg sNorm hsNorm_cont, fun hg s hs ↦ ?_⟩
  obtain ⟨⟨S, V⟩, ⟨hS_bdd, hV_nhds⟩, hSV⟩ :=
    (ContinuousLinearMap.hasBasis_nhds_zero (𝕜₁ := 𝕜) (𝕜₂ := 𝕜) (σ := RingHom.id 𝕜)
      (E := L) (F := 𝕜)).mem_iff.1 (hs.continuousAt.preimage_mem_nhds
      (by simpa [map_zero] using Metric.ball_mem_nhds (0 : ℝ) one_pos))
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.1 ((NormedSpace.isVonNBounded_iff 𝕜).1 hS_bdd)
  obtain ⟨δ, hδ_pos, hδV⟩ := Metric.mem_nhds_iff.1 hV_nhds
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let C : ℝ := 2 * R / δ; have hC_pos : 0 < C := by positivity
  have hbound : ∀ ψ : StrongDual 𝕜 L, s ψ ≤ C * ‖ψ‖ := fun ψ ↦ by
    rcases (norm_nonneg ψ).eq_or_lt with hψ0 | hψ_pos
    · have h0 : ψ = 0 := ContinuousLinearMap.ext fun y ↦ norm_eq_zero.1
        (le_antisymm ((ψ.le_opNorm y).trans (by rw [← hψ0, zero_mul])) (norm_nonneg _))
      simp [h0]
    · let r : ℝ := δ / (2 * R * ‖ψ‖); have hr_pos : 0 < r := by positivity
      have hmaps : MapsTo ((r : 𝕜) • ψ) S V := fun y hy ↦ hδV (by
        rw [Metric.mem_ball, dist_zero_right, smul_apply, smul_eq_mul, norm_mul,
          RCLike.norm_ofReal, abs_of_pos hr_pos]
        have hyR : ‖y‖ ≤ R := (hR₀ y hy).trans (le_max_left R₀ 1)
        have h1 : r * ‖ψ y‖ ≤ r * (‖ψ‖ * R) := mul_le_mul_of_nonneg_left
          ((ψ.le_opNorm y).trans (mul_le_mul_of_nonneg_left hyR (norm_nonneg ψ))) hr_pos.le
        have h2 : r * (‖ψ‖ * R) = δ / 2 := by dsimp only [r]; field_simp [hR_pos.ne', hψ_pos.ne']
        linarith)
      have hslt : r * s ψ < 1 := by
        have h1 : s ((r : 𝕜) • ψ) < 1 := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (apply_nonneg s _)] using hSV hmaps
        rwa [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hr_pos] at h1
      have hle : s ψ ≤ r⁻¹ := by
        simpa [inv_mul_cancel_left₀ hr_pos.ne'] using
          mul_le_mul_of_nonneg_left hslt.le (inv_nonneg.2 hr_pos.le)
      have hrinv : r⁻¹ = C * ‖ψ‖ := by
        dsimp only [r, C]; field_simp [hδ_pos.ne', hR_pos.ne', hψ_pos.ne']
      exact hrinv ▸ hle
  refine (hg.smul C).norm_le fun n ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (apply_nonneg s _),
    Real.norm_of_nonneg (mul_nonneg hC_pos.le (norm_nonneg (g n)))]
  exact hbound (g n)

/-- For `T : L →L[𝕜] E` from a seminormed space `L`, the strong-dual norm of
`(WeakDual.toStrongDual χ).comp T` equals `dualSupNorm` on `T '' Metric.closedBall 0 1`. -/
theorem norm_comp_eq_dualSupNorm_image_closedBall (T : L →L[𝕜] E) (χ : WeakDual 𝕜 E) :
    ‖(WeakDual.toStrongDual χ).comp T‖ =
      dualSupNorm (T '' Metric.closedBall (0 : L) 1) (WeakDual.toStrongDual χ) := by
  rw [dualSupNorm_image_clm, dualSupNorm_closedBall_eq_norm]

/-- Operator norm identity for `weakDualAdjoint T χ` via `dualSupNorm` on
`T '' Metric.closedBall 0 1`. -/
theorem norm_weakDualAdjoint_eq_dualSupNorm (T : L →L[𝕜] E) (χ : WeakDual 𝕜 E) :
    ‖weakDualAdjoint T χ‖ =
      dualSupNorm (T '' Metric.closedBall (0 : L) 1) (WeakDual.toStrongDual χ) :=
  norm_comp_eq_dualSupNorm_image_closedBall T χ

/-- For a continuous linear operator `T : L →L[𝕜] E` from a seminormed space `L`, the image
`T '' Metric.closedBall (0 : L) 1` is `(p, q)`-limited in `E` if and only if
`weakDualAdjoint T : WeakDual 𝕜 E →ₗ[𝕜] StrongDual 𝕜 L` is `(q, p)`-convergent. -/
theorem isPQLimited_image_closedBall_iff_isQPConvergent_weakDualAdjoint (T : L →L[𝕜] E) :
    IsPQLimited 𝕜 p q (T '' Metric.closedBall (0 : L) 1) ↔
      (weakDualAdjoint T).IsQPConvergent q p := by
  rw [isPQLimited_iff, LinearMap.isQPConvergent_iff]
  refine ⟨fun hlim φ hφ ↦ isStronglyPSummable_strongDual_iff_norm.2 ?_, fun hconv χ hχ ↦
    ⟨fun n ↦ dualSupENorm_image_clm T _ (χ n) ▸ dualSupENorm_closedBall_ne_top ((χ n).comp T), ?_⟩⟩
  · simpa only [Function.comp_apply, norm_weakDualAdjoint_eq_dualSupNorm] using
      (hlim (fun n ↦ WeakDual.toStrongDual (φ n))
        (WeakDual.isWeakStarPSummable_iff_isWeaklyPSummable_toWeakDual.2 hφ)).2
  · have hid (φ : StrongDual 𝕜 E) : WeakDual.toStrongDual (StrongDual.toWeakDual φ) = φ := by
      ext x; rfl
    simpa only [Function.comp_apply, norm_weakDualAdjoint_eq_dualSupNorm, hid] using
      isStronglyPSummable_strongDual_iff_norm.1
        (hconv _ (WeakDual.isWeakStarPSummable_iff_isWeaklyPSummable_toWeakDual.1 hχ))

/-- In a `p`-barrelled space `E`, `T '' Metric.closedBall (0 : L) 1` is `(p, q)`-`ℰ`-limited if and
only if `weakDualAdjoint T` is `(q, p)`-convergent. -/
theorem isPQELimited_image_closedBall_iff_isQPConvergent_weakDualAdjoint [IsPBarrelled 𝕜 p E]
    (T : L →L[𝕜] E) : IsPQELimited 𝕜 p q (T '' Metric.closedBall (0 : L) 1) ↔
      (weakDualAdjoint T).IsQPConvergent q p := by
  rw [← isPQLimited_iff_isPQELimited_of_isPBarrelled]
  exact isPQLimited_image_closedBall_iff_isQPConvergent_weakDualAdjoint T
end SeminormedDomain

end WeakDualAdjoint

/-! ### 3. Locally Convex Spaces Whose `(p, q)`-Limited Subsets Are Precompact -/

section LimitedSetPrecompact

universe u

private lemma subset_image_closedBall_diskSpan {𝕜 : Type*} [RCLike 𝕜] {E : Type u} [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {A B : Set E} [IsBoundedDisk B] (hB_bal : Balanced 𝕜 B) (hAB : A ⊆ B) :
    let _ : NormedSpace 𝕜 (DiskSpan B) := DiskSpan.normedSpaceOfBalanced B hB_bal
    A ⊆ diskSpanInclusionRCLike B hB_bal '' Metric.closedBall (0 : DiskSpan B) 1 := by
  dsimp only; let _ : NormedSpace 𝕜 (DiskSpan B) := DiskSpan.normedSpaceOfBalanced B hB_bal
  exact fun a ha ↦ ⟨DiskSpan.ofMem B (Submodule.subset_span (hAB ha)),
    mem_closedBall_zero_iff.2 (DiskSpan.norm_le_one_of_mem (hAB ha)), rfl⟩

section ParametricPrecompact
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type u} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E]

omit [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] in
private lemma normedSpace_to_lcs_aux {L : Type u} [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    (T : L →L[𝕜] E) {P : Set E → Prop}
    (h : ∀ (M : Type u) [AddCommGroup M] [Module 𝕜 M] [Module ℝ M] [IsScalarTower ℝ 𝕜 M]
      [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul 𝕜 M] [LocallyConvexSpace ℝ M]
      [T2Space M] (S : M →L[𝕜] E),
      (∀ B : Set M, IsVonNBounded 𝕜 B → P (S '' B)) →
      ∀ B : Set M, IsVonNBounded 𝕜 B →
        @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (S '' B))
    (hT : ∀ B : Set L, IsVonNBounded 𝕜 B → P (T '' B)) :
    ∀ B : Set L, IsVonNBounded 𝕜 B →
      @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' B) := by
  let _ : NormedSpace ℝ L := NormedSpace.restrictScalars ℝ 𝕜 L
  have : IsScalarTower ℝ 𝕜 L := RestrictScalars.isScalarTower ℝ 𝕜 L
  have : LocallyConvexSpace ℝ L := NormedSpace.toLocallyConvexSpace' 𝕜
  exact h L T hT

omit [LocallyConvexSpace ℝ E] [T2Space E] in
private lemma diskSpan_maps_isVonNBounded_aux {P : Set E → Prop}
    (hP_smul : ∀ (c : 𝕜) {S : Set E}, P S → P (c • S))
    (hP_mono : ∀ {S₁ S₂ : Set E}, P S₂ → S₁ ⊆ S₂ → P S₁)
    {B : Set E} [IsBoundedDisk B] (hB_cl : IsClosed B) (hB_bal : Balanced 𝕜 B) (hPB : P B) :
    let _ : NormedSpace 𝕜 (DiskSpan B) := DiskSpan.normedSpaceOfBalanced B hB_bal
    ∀ S : Set (DiskSpan B), IsVonNBounded 𝕜 S →
      P (diskSpanInclusionRCLike B hB_bal '' S) := by
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  dsimp only; let _ : NormedSpace 𝕜 (DiskSpan B) := DiskSpan.normedSpaceOfBalanced B hB_bal
  intro S hS
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 ((NormedSpace.isVonNBounded_iff 𝕜).1 hS)
  let c : ℝ := max R 1; have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine hP_mono (hP_smul (c : 𝕜) hPB) ?_
  rintro _ ⟨x, hxS, rfl⟩
  let y : DiskSpan B := ((c : 𝕜)⁻¹) • x
  have hy_norm : ‖y‖ ≤ 1 := by
    dsimp only [y]; rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hc_pos]
    exact (inv_mul_le_iff₀ hc_pos).2 (by rw [mul_one]; exact (hR x hxS).trans (le_max_left R 1))
  refine ⟨(y : E), (DiskSpan.norm_le_one_iff_mem hB_cl y).1 hy_norm, ?_⟩
  dsimp only
  have hcoe : (y : E) = (c : 𝕜)⁻¹ • (x : E) :=
    DiskSpan.coe_smulOfNormedSpace B hB_bal (c : 𝕜)⁻¹ x
  rw [diskSpanInclusionRCLike_apply, hcoe, smul_inv_smul₀ (by exact_mod_cast hc_pos.ne')]

private lemma totallyBounded_tfae_aux {P : Set E → Prop}
    (hP_bdd : ∀ {A : Set E}, P A → IsVonNBounded 𝕜 A)
    (hP_hull : ∀ {A : Set E}, P A → P (closedAbsConvexHull 𝕜 (insert (0 : E) A)))
    (hP_smul : ∀ (c : 𝕜) {A : Set E}, P A → P (c • A))
    (hP_mono : ∀ {A B : Set E}, P B → A ⊆ B → P A) :
    List.TFAE
      [ ∀ A : Set E, P A → @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A,
        ∀ (L : Type u) [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
          [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L]
          [LocallyConvexSpace ℝ L] [T2Space L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → P (T '' S)) → ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S),
        ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → P (T '' S)) → ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S) ] := by
  tfae_have 1 → 2 := fun h L _ _ _ _ _ _ _ _ _ T hT S hS ↦ h (T '' S) (hT S hS)
  tfae_have 2 → 3 := fun h L _ _ T hT ↦ normedSpace_to_lcs_aux T h hT
  tfae_have 3 → 1 := fun h A hPA ↦ by
    let B : Set E := closedAbsConvexHull 𝕜 (insert (0 : E) A)
    have hB0 : (0 : E) ∈ B := subset_closedAbsConvexHull (mem_insert 0 A)
    have hB_abs : AbsConvex 𝕜 B := absConvex_convexClosedHull
    have hB_bdd : IsVonNBounded 𝕜 B := ((hP_bdd hPA).insert 0).closedAbsConvexHull
    let _ : IsBoundedDisk B := isBoundedDisk_of_absConvex hB0 hB_abs hB_bdd
    let _ : NormedSpace 𝕜 (DiskSpan B) := DiskSpan.normedSpaceOfBalanced B hB_abs.1
    exact @TotallyBounded.subset E (IsTopologicalAddGroup.rightUniformSpace E) _ _
      (subset_image_closedBall_diskSpan hB_abs.1 ((subset_insert 0 A).trans
        subset_closedAbsConvexHull))
      (h (DiskSpan B) (diskSpanInclusionRCLike B hB_abs.1)
        (diskSpan_maps_isVonNBounded_aux hP_smul hP_mono isClosed_closedAbsConvexHull hB_abs.1
          (hP_hull hPA))
        (Metric.closedBall 0 1) (NormedSpace.isVonNBounded_closedBall 𝕜 (DiskSpan B) 1))
  tfae_finish

private lemma totallyBounded_of_isLocallyComplete_tfae_aux [IsLocallyComplete 𝕜 E]
    {P : Set E → Prop} (hP_bdd : ∀ {A : Set E}, P A → IsVonNBounded 𝕜 A)
    (hP_hull : ∀ {A : Set E}, P A → P (closedAbsConvexHull 𝕜 (insert (0 : E) A)))
    (hP_smul : ∀ (c : 𝕜) {A : Set E}, P A → P (c • A))
    (hP_mono : ∀ {A B : Set E}, P B → A ⊆ B → P A) :
    List.TFAE
      [ ∀ A : Set E, P A → @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A,
        ∀ (L : Type u) [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
          [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L]
          [LocallyConvexSpace ℝ L] [T2Space L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → P (T '' S)) → ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S),
        ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → P (T '' S)) → ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S),
        ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] [CompleteSpace L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → P (T '' S)) → ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S) ] := by
  have h123 := totallyBounded_tfae_aux hP_bdd hP_hull hP_smul hP_mono
  tfae_have 1 → 2 := (h123.out 1 2).1
  tfae_have 2 → 3 := (h123.out 2 3).1
  tfae_have 3 → 4 := fun h L _ _ _ T hT ↦ h L T hT
  tfae_have 4 → 1 := fun h A hPA ↦ by
    have _ : ConvenientSpace E := IsLocallyComplete.convenientSpace (𝕜 := 𝕜)
    let B : Set E := closedAbsConvexHull 𝕜 (insert (0 : E) A)
    have hB0 : (0 : E) ∈ B := subset_closedAbsConvexHull (mem_insert 0 A)
    have hB_abs : AbsConvex 𝕜 B := absConvex_convexClosedHull
    have hB_bdd : IsVonNBounded 𝕜 B := ((hP_bdd hPA).insert 0).closedAbsConvexHull
    let _ : IsBoundedDisk B := isBoundedDisk_of_absConvex hB0 hB_abs hB_bdd
    let _ : NormedSpace 𝕜 (DiskSpan B) := DiskSpan.normedSpaceOfBalanced B hB_abs.1
    have _ : CompleteSpace (DiskSpan B) :=
      ConvenientSpace.completeSpace_diskSpan hB0 hB_abs hB_bdd isClosed_closedAbsConvexHull
    exact @TotallyBounded.subset E (IsTopologicalAddGroup.rightUniformSpace E) _ _
      (subset_image_closedBall_diskSpan hB_abs.1 ((subset_insert 0 A).trans
        subset_closedAbsConvexHull))
      (h (DiskSpan B) (diskSpanInclusionRCLike B hB_abs.1)
        (diskSpan_maps_isVonNBounded_aux hP_smul hP_mono isClosed_closedAbsConvexHull hB_abs.1
          (hP_hull hPA))
        (Metric.closedBall 0 1) (NormedSpace.isVonNBounded_closedBall 𝕜 (DiskSpan B) 1))
  tfae_finish

/-- Characterization of Hausdorff locally convex spaces `E : Type u` whose `(p, q)`-limited subsets
(`1 ≤ p`) are precompact (`TotallyBounded`), via operators from Hausdorff locally convex spaces and
normed spaces `L : Type u`. -/
theorem isPQLimited_totallyBounded_tfae {p q : ℝ≥0∞} (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ A : Set E, IsPQLimited 𝕜 p q A →
          @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A,
        ∀ (L : Type u) [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
          [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L]
          [LocallyConvexSpace ℝ L] [T2Space L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → IsPQLimited 𝕜 p q (T '' S)) →
          ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S),
        ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → IsPQLimited 𝕜 p q (T '' S)) →
          ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S) ] :=
  totallyBounded_tfae_aux (fun hA ↦ hA.isVonNBounded hp)
    (fun {A} hA ↦ Set.insert_eq (0 : E) A ▸
      (isPQLimited_singleton_zero.union hA).closedAbsConvexHull)
    (fun c {_} hA ↦ hA.smul c) (fun {_ _} hB hAB ↦ hB.mono hAB)

/-- In a locally complete Hausdorff locally convex space `E : Type u`, precompactness of all
`(p, q)`-limited subsets (`1 ≤ p`) is also equivalent to the operator criterion over Banach spaces
`L : Type u`. -/
theorem isPQLimited_totallyBounded_of_isLocallyComplete_tfae [IsLocallyComplete 𝕜 E]
    {p q : ℝ≥0∞} (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ A : Set E, IsPQLimited 𝕜 p q A →
          @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A,
        ∀ (L : Type u) [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
          [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L]
          [LocallyConvexSpace ℝ L] [T2Space L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → IsPQLimited 𝕜 p q (T '' S)) →
          ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S),
        ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → IsPQLimited 𝕜 p q (T '' S)) →
          ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S),
        ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] [CompleteSpace L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → IsPQLimited 𝕜 p q (T '' S)) →
          ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S) ] :=
  totallyBounded_of_isLocallyComplete_tfae_aux (fun hA ↦ hA.isVonNBounded hp)
    (fun {A} hA ↦ Set.insert_eq (0 : E) A ▸
      (isPQLimited_singleton_zero.union hA).closedAbsConvexHull)
    (fun c {_} hA ↦ hA.smul c) (fun {_ _} hB hAB ↦ hB.mono hAB)

/-- Characterization of Hausdorff locally convex spaces `E : Type u` whose `(p, q)`-`ℰ`-limited
subsets (`1 ≤ p`) are precompact (`TotallyBounded`), via operators from Hausdorff locally convex
spaces and normed spaces `L : Type u`. -/
theorem isPQELimited_totallyBounded_tfae {p q : ℝ≥0∞} (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ A : Set E, IsPQELimited 𝕜 p q A →
          @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A,
        ∀ (L : Type u) [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
          [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L]
          [LocallyConvexSpace ℝ L] [T2Space L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → IsPQELimited 𝕜 p q (T '' S)) →
          ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S),
        ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → IsPQELimited 𝕜 p q (T '' S)) →
          ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S) ] :=
  totallyBounded_tfae_aux (fun hA ↦ hA.isVonNBounded hp)
    (fun {A} hA ↦ Set.insert_eq (0 : E) A ▸
      (isPQELimited_singleton_zero.union hA).closedAbsConvexHull)
    (fun c {_} hA ↦ hA.smul c) (fun {_ _} hB hAB ↦ hB.mono hAB)

/-- In a locally complete Hausdorff locally convex space `E : Type u`, precompactness of all
`(p, q)`-`ℰ`-limited subsets (`1 ≤ p`) is also equivalent to the operator criterion over Banach
spaces `L : Type u`. -/
theorem isPQELimited_totallyBounded_of_isLocallyComplete_tfae [IsLocallyComplete 𝕜 E]
    {p q : ℝ≥0∞} (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ A : Set E, IsPQELimited 𝕜 p q A →
          @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A,
        ∀ (L : Type u) [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
          [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul 𝕜 L]
          [LocallyConvexSpace ℝ L] [T2Space L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → IsPQELimited 𝕜 p q (T '' S)) →
          ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S),
        ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → IsPQELimited 𝕜 p q (T '' S)) →
          ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S),
        ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] [CompleteSpace L] (T : L →L[𝕜] E),
          (∀ S : Set L, IsVonNBounded 𝕜 S → IsPQELimited 𝕜 p q (T '' S)) →
          ∀ S : Set L, IsVonNBounded 𝕜 S →
            @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) (T '' S) ] :=
  totallyBounded_of_isLocallyComplete_tfae_aux (fun hA ↦ hA.isVonNBounded hp)
    (fun {A} hA ↦ Set.insert_eq (0 : E) A ▸
      (isPQELimited_singleton_zero.union hA).closedAbsConvexHull)
    (fun c {_} hA ↦ hA.smul c) (fun {_ _} hB hAB ↦ hB.mono hAB)

end ParametricPrecompact

end LimitedSetPrecompact

/-! ### 4. Bounded-Sequence `ℓ₁⁰` / `ℓ₁` Operators and `p`-Convergent Transpose -/

section SeqPConvergent

section GeneralTVS
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {p q : ℝ≥0∞}

/-- Weak-`*` transpose `T^* : WeakDual 𝕜 E →ₗ[𝕜] ℓ_∞(ℕ, 𝕜)` sending `χ` to `(χ (x k))_{k ∈ ℕ}`. -/
noncomputable def lpOneSeqAdjoint (x : ℕ → E) (hx : IsVonNBounded 𝕜 (Set.range x)) :
    WeakDual 𝕜 E →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ where
  toFun χ := ⟨fun k : ℕ ↦ χ (x k), memℓp_infty ⟨dualSupNorm (Set.range x) (WeakDual.toStrongDual χ),
    by rintro _ ⟨k, rfl⟩
       exact norm_apply_le_dualSupNorm_of_isVonNBounded hx (WeakDual.toStrongDual χ) ⟨k, rfl⟩⟩⟩
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl

@[simp, grind =] theorem lpOneSeqAdjoint_apply (x : ℕ → E) (hx : IsVonNBounded 𝕜 (Set.range x))
    (χ : WeakDual 𝕜 E) (k : ℕ) : lpOneSeqAdjoint x hx χ k = χ (x k) := by rfl

/-- The `ℓ_∞(ℕ, 𝕜)` norm of `lpOneSeqAdjoint x hx χ` equals
`dualSupNorm (Set.range x) (WeakDual.toStrongDual χ)`. -/
theorem norm_lpOneSeqAdjoint (x : ℕ → E) (hx : IsVonNBounded 𝕜 (Set.range x)) (χ : WeakDual 𝕜 E) :
    ‖lpOneSeqAdjoint x hx χ‖ = dualSupNorm (Set.range x) (WeakDual.toStrongDual χ) := by
  rw [lp.norm_eq_ciSup,
    dualSupNorm_eq_sSup_of_nonempty_isVonNBounded (Set.range_nonempty x) hx
      (WeakDual.toStrongDual χ), iSup]
  congr 1; ext r
  simp only [lpOneSeqAdjoint_apply, Set.mem_range, Set.mem_image, exists_exists_eq_and]; rfl

/-- For `χ : StrongDual 𝕜 E`, `‖lpOneSeqAdjoint x hx (StrongDual.toWeakDual χ)‖` equals
`dualSupNorm (Set.range x) χ`. -/
@[simp] theorem norm_lpOneSeqAdjoint_toWeakDual (x : ℕ → E) (hx : IsVonNBounded 𝕜 (Set.range x))
    (χ : StrongDual 𝕜 E) :
    ‖lpOneSeqAdjoint x hx (StrongDual.toWeakDual χ)‖ = dualSupNorm (Set.range x) χ := by
  have hid : WeakDual.toStrongDual (StrongDual.toWeakDual χ) = χ := by ext y; rfl
  rw [norm_lpOneSeqAdjoint, hid]

/-- For a bounded sequence `x : ℕ → E`, `Set.range x` is `(p, q)`-limited if and only if
`lpOneSeqAdjoint x hx : WeakDual 𝕜 E →ₗ[𝕜] ℓ_∞(ℕ, 𝕜)` is `(q, p)`-convergent. -/
theorem isPQLimited_range_iff_isQPConvergent_lpOneSeqAdjoint {x : ℕ → E}
    (hx : IsVonNBounded 𝕜 (Set.range x)) :
    IsPQLimited 𝕜 p q (Set.range x) ↔ (lpOneSeqAdjoint x hx).IsQPConvergent q p := by
  rw [isPQLimited_iff, LinearMap.isQPConvergent_iff]
  refine ⟨fun hlim φ hφ ↦ isStronglyPSummable_iff_norm.2 ?_, fun hconv χ hχ ↦
    ⟨fun n ↦ dualSupENorm_ne_top_of_isVonNBounded hx (χ n), ?_⟩⟩
  · simpa only [Function.comp_apply, norm_lpOneSeqAdjoint] using
      (hlim (fun n ↦ WeakDual.toStrongDual (φ n))
        (WeakDual.isWeakStarPSummable_iff_isWeaklyPSummable_toWeakDual.2 hφ)).2
  · simpa only [Function.comp_apply, norm_lpOneSeqAdjoint_toWeakDual] using
      isStronglyPSummable_iff_norm.1
        (hconv _ (WeakDual.isWeakStarPSummable_iff_isWeaklyPSummable_toWeakDual.1 hχ))

/-- If a bounded sequence `x : ℕ → E` has `(p, q)`-limited range, then `lpOneSeqAdjoint x hx` is
`(q, p)`-convergent. -/
theorem IsPQLimited.isQPConvergent_lpOneSeqAdjoint {x : ℕ → E}
    (hx : IsVonNBounded 𝕜 (Set.range x)) (hlim : IsPQLimited 𝕜 p q (Set.range x)) :
    (lpOneSeqAdjoint x hx).IsQPConvergent q p :=
  (isPQLimited_range_iff_isQPConvergent_lpOneSeqAdjoint hx).1 hlim

/-- If a bounded sequence `x : ℕ → E` has `(p, ∞)`-limited range, then `lpOneSeqAdjoint x hx` is
`p`-convergent (`(∞, p)`-convergent). -/
theorem IsPQLimited.isPConvergent_lpOneSeqAdjoint {x : ℕ → E}
    (hx : IsVonNBounded 𝕜 (Set.range x)) (hlim : IsPQLimited 𝕜 p ∞ (Set.range x)) :
    (lpOneSeqAdjoint x hx).IsQPConvergent ∞ p :=
  hlim.isQPConvergent_lpOneSeqAdjoint hx
end GeneralTVS

section LCSOperators
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

/-- `lpOneFamilySubCLM x hx` sends the `n`-th unit vector of `ℓ₁⁰` to `x n`. -/
@[simp] theorem lpOneFamilySubCLM_single_one (x : ℕ → E) (hx : IsVonNBounded 𝕜 (Set.range x))
    (n : ℕ) :
    lpOneFamilySubCLM x hx ⟨lp.single 1 n 1, single_mem_finitelySupportedLpOne n 1⟩ = x n := by
  rw [lpOneFamilySubCLM_single, one_smul]

/-- Duality pairing between `lpOneFamilySubCLM x hx` and `lpOneSeqAdjoint x hx`. -/
theorem apply_lpOneFamilySubCLM_eq_tsum (x : ℕ → E) (hx : IsVonNBounded 𝕜 (Set.range x))
    (χ : StrongDual 𝕜 E) (y : finitelySupportedLpOne 𝕜 ℕ) :
    χ (lpOneFamilySubCLM x hx y) =
      ∑' k : ℕ, y.1 k * lpOneSeqAdjoint x hx (StrongDual.toWeakDual χ) k := by
  classical
  let s : Finset ℕ := y.2.toFinset
  have hzero : ∀ k : ℕ, k ∉ s → y.1 k = 0 := fun k hk ↦
    Function.notMem_support.1 fun hmem ↦ hk (y.2.mem_toFinset.2 hmem)
  rw [lpOneFamilySubCLM_apply, tsum_eq_sum (s := s) fun k hk ↦ by simp [hzero k hk], map_sum,
    tsum_eq_sum (s := s) fun k hk ↦ by simp [hzero k hk]]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [map_smul, smul_eq_mul]

private lemma norm_weakDualAdjoint_lpOneFamilySubCLM (x : ℕ → E)
    (hx : IsVonNBounded 𝕜 (Set.range x)) (χ : WeakDual 𝕜 E) :
    ‖weakDualAdjoint (lpOneFamilySubCLM x hx) χ‖ = ‖lpOneSeqAdjoint x hx χ‖ := by
  rw [norm_lpOneSeqAdjoint]
  let T₀ := lpOneFamilySubCLM x hx; let ψ : StrongDual 𝕜 E := WeakDual.toStrongDual χ
  refine le_antisymm ?_ ?_
  · rw [norm_weakDualAdjoint_eq_dualSupNorm]
    refine (dualSupNorm_le_iff (dualSupENorm_ne_top_of_isVonNBounded
        ((NormedSpace.isVonNBounded_closedBall 𝕜 _ 1).image T₀) ψ)
        (dualSupNorm_nonneg _ ψ)).2 ?_
    rintro _ ⟨y, hy, rfl⟩; rw [mem_closedBall_zero_iff] at hy
    let s : Finset ℕ := y.2.toFinset
    have hzero : ∀ k : ℕ, k ∉ s → y.1 k = 0 := fun k hk ↦
      Function.notMem_support.1 fun hmem ↦ hk (y.2.mem_toFinset.2 hmem)
    have hsum_norm : ∑ k ∈ s, ‖y.1 k‖ ≤ 1 := by
      have heq : ∑ k ∈ s, ‖y.1 k‖ = ‖y‖ := by
        change _ = ‖y.1‖; rw [← (lp.hasSum_norm_one y.1).tsum_eq,
          tsum_eq_sum (s := s) fun k hk ↦ by simp [hzero k hk]]
      exact heq.trans_le hy
    have hval : ψ (T₀ y) = ∑ k ∈ s, y.1 k * ψ (x k) := by
      rw [show T₀ = lpOneFamilySubCLM x hx from rfl, apply_lpOneFamilySubCLM_eq_tsum,
        tsum_eq_sum (s := s) fun k hk ↦ by simp [hzero k hk]]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hval]
    calc ‖∑ k ∈ s, y.1 k * ψ (x k)‖ ≤ ∑ k ∈ s, ‖y.1 k * ψ (x k)‖ := norm_sum_le s _
      _ ≤ ∑ k ∈ s, ‖y.1 k‖ * dualSupNorm (Set.range x) ψ := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left
            (norm_apply_le_dualSupNorm_of_isVonNBounded hx ψ ⟨k, rfl⟩) (norm_nonneg _)
      _ = (∑ k ∈ s, ‖y.1 k‖) * dualSupNorm (Set.range x) ψ := (Finset.sum_mul ..).symm
      _ ≤ 1 * dualSupNorm (Set.range x) ψ :=
          mul_le_mul_of_nonneg_right hsum_norm (dualSupNorm_nonneg _ ψ)
      _ = dualSupNorm (Set.range x) ψ := one_mul _
  · refine (dualSupNorm_le_iff (dualSupENorm_ne_top_of_isVonNBounded hx ψ) (norm_nonneg _)).2 ?_
    rintro _ ⟨k, rfl⟩
    let ek : finitelySupportedLpOne 𝕜 ℕ :=
      ⟨lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k 1, single_mem_finitelySupportedLpOne k 1⟩
    have hek_norm : ‖ek‖ = 1 := by
      change ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k (1 : 𝕜)‖ = 1
      rw [lp.norm_single zero_lt_one, norm_one]
    have happ : (weakDualAdjoint T₀ χ) ek = ψ (x k) := by
      change ψ (lpOneFamilySubCLM x hx ek) = ψ (x k); rw [lpOneFamilySubCLM_single_one]
    exact happ ▸ ((weakDualAdjoint T₀ χ).le_opNorm ek).trans_eq (by rw [hek_norm, mul_one])

section LocallyCompleteExtension
variable [T2Space E] [IsLocallyComplete 𝕜 E]

/-- Continuous `𝕜`-linear extension `T : ℓ₁(ℕ, 𝕜) →L[𝕜] E` of `lpOneFamilySubCLM x hx` on a
locally complete Hausdorff locally convex space. -/
noncomputable def lpOneSeqCLM (x : ℕ → E) (hx : IsVonNBounded 𝕜 (Set.range x)) :
    lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E :=
  let _ : ConvenientSpace E := IsLocallyComplete.convenientSpace (𝕜 := 𝕜)
  lpOneFamilyCLM x hx

@[simp, grind =] theorem lpOneSeqCLM_coe (x : ℕ → E) (hx : IsVonNBounded 𝕜 (Set.range x))
    (y : finitelySupportedLpOne 𝕜 ℕ) :
    lpOneSeqCLM x hx (y : lp (fun _ : ℕ ↦ 𝕜) 1) = lpOneFamilySubCLM x hx y :=
  let _ : ConvenientSpace E := IsLocallyComplete.convenientSpace (𝕜 := 𝕜)
  lpOneFamilyCLM_coe x hx y

@[simp, grind =] theorem lpOneSeqCLM_single (x : ℕ → E) (hx : IsVonNBounded 𝕜 (Set.range x))
    (n : ℕ) (c : 𝕜) : lpOneSeqCLM x hx (lp.single 1 n c) = c • x n :=
  let _ : ConvenientSpace E := IsLocallyComplete.convenientSpace (𝕜 := 𝕜)
  lpOneFamilyCLM_single x hx n c

theorem lpOneSeqCLM_single_one (x : ℕ → E) (hx : IsVonNBounded 𝕜 (Set.range x)) (n : ℕ) :
    lpOneSeqCLM x hx (lp.single 1 n 1) = x n := by rw [lpOneSeqCLM_single, one_smul]

/-- Uniqueness of the continuous `ℓ₁(ℕ, 𝕜)` extension `lpOneSeqCLM x hx`. -/
theorem lpOneSeqCLM_unique (x : ℕ → E) (hx : IsVonNBounded 𝕜 (Set.range x))
    {g : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E}
    (hg : ∀ y : finitelySupportedLpOne 𝕜 ℕ,
      g (y : lp (fun _ : ℕ ↦ 𝕜) 1) = lpOneFamilySubCLM x hx y) : g = lpOneSeqCLM x hx :=
  let _ : ConvenientSpace E := IsLocallyComplete.convenientSpace (𝕜 := 𝕜)
  lpOneFamilyCLM_unique x hx hg

private lemma mem_closedAbsConvexHull_lpOneSeqCLM (x : ℕ → E) (hx : IsVonNBounded 𝕜 (Set.range x))
    {y : lp (fun _ : ℕ ↦ 𝕜) 1} (hy : ‖y‖ ≤ 1) :
    lpOneSeqCLM x hx y ∈ closedAbsConvexHull 𝕜 (insert (0 : E) (Set.range x)) :=
  let _ : ConvenientSpace E := IsLocallyComplete.convenientSpace (𝕜 := 𝕜)
  lpOneFamilyCLM_mem_closedAbsConvexHull x hx hy
end LocallyCompleteExtension
end LCSOperators

end SeqPConvergent

/-! ### 5. Operator Characterizations of Sequential Compactness of `(p, q)`-Limited Sets -/

section OperatorCharacterizations

universe u v

section SeqSetHelpers
variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

private lemma range_mem_of_exists_nhds_image {L : Type u} [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    {T : L →L[𝕜] E} {e : ℕ → L} (he_norm : ∀ n, ‖e n‖ = 1) {x : ℕ → E}
    (hTe : ∀ n, T (e n) = x n) {P : Set E → Prop}
    (hP_mono : ∀ {S₁ S₂ : Set E}, P S₂ → S₁ ⊆ S₂ → P S₁)
    (hP_smul : ∀ {c : 𝕜}, c ≠ 0 → ∀ {S : Set E}, P S → P (c • S))
    (hTU : ∃ U ∈ 𝓝 (0 : L), P (T '' U)) : P (Set.range x) := by
  obtain ⟨U, hU, hPU⟩ := hTU; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  let r : ℝ := ε / 2; have hr_pos : 0 < r := half_pos hε
  have hr_ne : (r : 𝕜) ≠ 0 := by exact_mod_cast hr_pos.ne'
  refine hP_mono (hP_smul (inv_ne_zero hr_ne) hPU) ?_
  rintro _ ⟨n, rfl⟩
  have hmem : (r : 𝕜) • e n ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos,
      he_norm n, mul_one]
    exact half_lt_self hε)
  refine ⟨T ((r : 𝕜) • e n), mem_image_of_mem T hmem, ?_⟩
  dsimp only; rw [map_smul, hTe n, inv_smul_smul₀ hr_ne]

private lemma isRelSeqCompact_toWeakSpace_smul (c : 𝕜) {S : Set E}
    (hS : IsRelSeqCompact (toWeakSpace 𝕜 E '' S)) :
    IsRelSeqCompact (toWeakSpace 𝕜 E '' (c • S)) := by
  have himg : toWeakSpace 𝕜 E '' (c • S) =
      (fun w : WeakSpace 𝕜 E ↦ c • w) '' (toWeakSpace 𝕜 E '' S) := by
    ext w; simp only [Set.mem_image, Set.mem_smul_set]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hw⟩ ↦ ⟨toWeakSpace 𝕜 E y, ⟨y, hy, rfl⟩, by rw [← map_smul, hw]⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, hw⟩ ↦ ⟨c • y, ⟨y, hy, rfl⟩, by rw [map_smul, hw]⟩⟩
  have hcont : Continuous (fun w : WeakSpace 𝕜 E ↦ c • w) :=
    WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 E).flip fun φ ↦ by
      have heq : (fun w : WeakSpace 𝕜 E ↦ (topDualPairing 𝕜 E).flip (c • w) φ) =
          fun w ↦ c * (topDualPairing 𝕜 E).flip w φ := by
        ext w; change φ ((toWeakSpace 𝕜 E).symm (c • w)) = c * φ ((toWeakSpace 𝕜 E).symm w)
        rw [map_smul, map_smul, smul_eq_mul]
      rw [heq]; exact continuous_const.mul (WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip φ)
  rw [himg]; exact hS.image hcont.seqContinuous

private lemma isRelSeqCompact_toWeakSpace_of_forall_seq {A : Set E}
    (h : ∀ x : ℕ → E, (∀ n, x n ∈ A) → IsRelSeqCompact (toWeakSpace 𝕜 E '' Set.range x)) :
    IsRelSeqCompact (toWeakSpace 𝕜 E '' A) := fun w hw ↦ by
  choose x hxA hxw using hw; exact h x hxA w fun n ↦ ⟨x n, ⟨n, rfl⟩, hxw n⟩

private lemma isRelWeaklySeqPCompact_smul [ContinuousSMul 𝕜 E] {r : ℝ≥0∞} (c : 𝕜) {S : Set E}
    (hS : WeakSpace.IsRelWeaklySeqPCompact 𝕜 r S) :
    WeakSpace.IsRelWeaklySeqPCompact 𝕜 r (c • S) := fun u hu ↦ by
  choose v hvS hvu using fun n ↦ Set.mem_smul_set.1 (hu n)
  obtain ⟨a, φ, hφ, hva⟩ := hS v hvS
  have heq : (c • ContinuousLinearMap.id 𝕜 E) ∘ (v ∘ φ) = u ∘ φ := funext fun k ↦ hvu (φ k)
  exact ⟨c • a, φ, hφ, by
    simpa only [heq, smul_apply, ContinuousLinearMap.id_apply] using
      hva.comp_clm (c • ContinuousLinearMap.id 𝕜 E)⟩

private lemma isWeaklySeqPPrecompact_smul [ContinuousSMul 𝕜 E] {r : ℝ≥0∞} (c : 𝕜) {S : Set E}
    (hS : WeakSpace.IsWeaklySeqPPrecompact 𝕜 r S) :
    WeakSpace.IsWeaklySeqPPrecompact 𝕜 r (c • S) := fun u hu ↦ by
  choose v hvS hvu using fun n ↦ Set.mem_smul_set.1 (hu n)
  obtain ⟨φ, hφ, hvc⟩ := hS v hvS
  have heq : (c • ContinuousLinearMap.id 𝕜 E) ∘ (v ∘ φ) = u ∘ φ := funext fun k ↦ hvu (φ k)
  exact ⟨φ, hφ, by simpa only [heq] using hvc.comp_clm (c • ContinuousLinearMap.id 𝕜 E)⟩

private lemma isSeqPrecompact_smul_aux [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] (c : 𝕜)
    {S : Set E} (hS : @IsSeqPrecompact E (IsTopologicalAddGroup.rightUniformSpace E) S) :
    @IsSeqPrecompact E (IsTopologicalAddGroup.rightUniformSpace E) (c • S) := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  intro u hu; choose v hvS hvu using fun n ↦ Set.mem_smul_set.1 (hu n)
  obtain ⟨φ, hφ, hv_cau⟩ := hS v hvS
  have heq : (⇑(c • ContinuousLinearMap.id 𝕜 E) ∘ v ∘ φ) = u ∘ φ := funext fun k ↦ hvu (φ k)
  exact ⟨φ, hφ, heq ▸ (c • ContinuousLinearMap.id 𝕜 E).uniformContinuous.comp_cauchySeq hv_cau⟩
end SeqSetHelpers

section ParametricOperatorTFAE
variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] {p q : ℝ≥0∞}

private lemma operator_isPQLimited_tfae_aux (hp : 1 ≤ p) {P : Set E → Prop}
    {OpProp : ∀ {L : Type u} [NormedAddCommGroup L] [NormedSpace 𝕜 L], (L →L[𝕜] E) → Prop}
    (hOp : ∀ {L : Type u} [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
      OpProp T ↔ ∃ U ∈ 𝓝 (0 : L), P (T '' U))
    (hP_mono : ∀ {S₁ S₂ : Set E}, P S₂ → S₁ ⊆ S₂ → P S₁)
    (hP_smul : ∀ {c : 𝕜}, c ≠ 0 → ∀ {S : Set E}, P S → P (c • S))
    (hP_seq : ∀ {A : Set E}, (∀ x : ℕ → E, (∀ n, x n ∈ A) → P (Set.range x)) → P A) :
    List.TFAE
      [ ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (weakDualAdjoint T).IsQPConvergent q p → OpProp T,
        ∀ T : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → OpProp T,
        ∀ A : Set E, IsPQLimited 𝕜 p q A → P A ] := by
  tfae_have 1 → 2 := fun h T hT ↦ h (finitelySupportedLpOne 𝕜 ℕ) T hT
  tfae_have 2 → 3 := fun h A hA ↦ hP_seq fun x hxA ↦ by
    have hx_lim : IsPQLimited 𝕜 p q (Set.range x) := hA.mono (Set.range_subset_iff.2 hxA)
    have hx_bdd : IsVonNBounded 𝕜 (Set.range x) := hx_lim.isVonNBounded hp
    let T₀ : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E := lpOneFamilySubCLM x hx_bdd
    have hT₀_conv : (weakDualAdjoint T₀).IsQPConvergent q p := by
      rw [LinearMap.isQPConvergent_iff]; intro φ hφ
      have hlp := isStronglyPSummable_iff_norm.1
        (LinearMap.isQPConvergent_iff.1 (hx_lim.isQPConvergent_lpOneSeqAdjoint hx_bdd) φ hφ)
      refine isStronglyPSummable_strongDual_iff_norm.2 ?_
      simpa only [Function.comp_apply, ← norm_weakDualAdjoint_lpOneFamilySubCLM] using hlp
    let e : ℕ → finitelySupportedLpOne 𝕜 ℕ :=
      fun n ↦ ⟨lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1, single_mem_finitelySupportedLpOne n 1⟩
    have he_norm : ∀ n, ‖e n‖ = 1 := fun n ↦ by
      change ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (1 : 𝕜)‖ = 1
      rw [lp.norm_single zero_lt_one, norm_one]
    exact range_mem_of_exists_nhds_image he_norm (lpOneFamilySubCLM_single_one x hx_bdd) hP_mono
      hP_smul ((hOp T₀).1 (h T₀ hT₀_conv))
  tfae_have 3 → 1 := fun h L _ _ T hT ↦ (hOp T).2 ⟨Metric.closedBall (0 : L) 1,
    Metric.closedBall_mem_nhds (0 : L) one_pos,
    h _ ((isPQLimited_image_closedBall_iff_isQPConvergent_weakDualAdjoint T).2 hT)⟩
  tfae_finish

private lemma operator_isPQLimited_of_isLocallyComplete_tfae_aux [T2Space E]
    [IsLocallyComplete 𝕜 E] (hp : 1 ≤ p) {P : Set E → Prop}
    {OpProp : ∀ {L : Type u} [NormedAddCommGroup L] [NormedSpace 𝕜 L], (L →L[𝕜] E) → Prop}
    (hOp : ∀ {L : Type u} [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
      OpProp T ↔ ∃ U ∈ 𝓝 (0 : L), P (T '' U))
    (hP_mono : ∀ {S₁ S₂ : Set E}, P S₂ → S₁ ⊆ S₂ → P S₁)
    (hP_smul : ∀ {c : 𝕜}, c ≠ 0 → ∀ {S : Set E}, P S → P (c • S))
    (hP_seq : ∀ {A : Set E}, (∀ x : ℕ → E, (∀ n, x n ∈ A) → P (Set.range x)) → P A) :
    List.TFAE
      [ ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (weakDualAdjoint T).IsQPConvergent q p → OpProp T,
        ∀ T : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → OpProp T,
        ∀ A : Set E, IsPQLimited 𝕜 p q A → P A,
        ∀ T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → OpProp T ] := by
  have h123 := operator_isPQLimited_tfae_aux (q := q) hp hOp hP_mono hP_smul hP_seq
  tfae_have 1 → 2 := (h123.out 1 2).1
  tfae_have 2 → 3 := (h123.out 2 3).1
  tfae_have 3 → 1 := (h123.out 3 1).1
  tfae_have 1 → 4 := fun h T hT ↦ h (lp (fun _ : ℕ ↦ 𝕜) 1) T hT
  tfae_have 4 → 3 := fun h A hA ↦ hP_seq fun x hxA ↦ by
    have hx_lim : IsPQLimited 𝕜 p q (Set.range x) := hA.mono (Set.range_subset_iff.2 hxA)
    have hx_bdd : IsVonNBounded 𝕜 (Set.range x) := hx_lim.isVonNBounded hp
    let T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E := lpOneSeqCLM x hx_bdd
    have hT_ball : IsPQLimited 𝕜 p q (T '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) 1) 1) := by
      have hhull : IsPQLimited 𝕜 p q (closedAbsConvexHull 𝕜 (insert (0 : E) (Set.range x))) :=
        Set.insert_eq (0 : E) (Set.range x) ▸
          (isPQLimited_singleton_zero.union hx_lim).closedAbsConvexHull
      exact hhull.mono fun _ ⟨y, hy, heq⟩ ↦ heq ▸
        mem_closedAbsConvexHull_lpOneSeqCLM x hx_bdd (mem_closedBall_zero_iff.1 hy)
    let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun n ↦ lp.single 1 n 1
    have he_norm : ∀ n, ‖e n‖ = 1 := fun n ↦ by
      dsimp only [e]; rw [lp.norm_single zero_lt_one, norm_one]
    exact range_mem_of_exists_nhds_image he_norm (lpOneSeqCLM_single_one x hx_bdd) hP_mono
      hP_smul ((hOp T).1 (h T
        ((isPQLimited_image_closedBall_iff_isQPConvergent_weakDualAdjoint T).1 hT_ball)))
  tfae_finish

/-- Operator characterization (`(i)–(iii)`) of locally convex spaces in which every `(p, q)`-limited
subset (`1 ≤ p`) is relatively weakly sequentially compact. -/
theorem isWeaklySeqCompactOp_isPQLimited_tfae (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (weakDualAdjoint T).IsQPConvergent q p → IsWeaklySeqCompactOp T,
        ∀ T : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → IsWeaklySeqCompactOp T,
        ∀ A : Set E, IsPQLimited 𝕜 p q A → IsRelSeqCompact (toWeakSpace 𝕜 E '' A) ] :=
  operator_isPQLimited_tfae_aux hp (fun _ ↦ isWeaklySeqCompactOp_iff)
    (fun hB hAB ↦ hB.mono (Set.image_mono hAB))
    (fun {c} _ _ hS ↦ isRelSeqCompact_toWeakSpace_smul c hS)
    isRelSeqCompact_toWeakSpace_of_forall_seq

/-- In a locally complete Hausdorff locally convex space, relative weak sequential compactness of
all `(p, q)`-limited subsets (`1 ≤ p`) is also equivalent to weak sequential compactness of
operators from `ℓ₁(ℕ, 𝕜)` with `(q, p)`-convergent `weakDualAdjoint`. -/
theorem isWeaklySeqCompactOp_isPQLimited_of_isLocallyComplete_tfae [T2Space E]
    [IsLocallyComplete 𝕜 E] (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (weakDualAdjoint T).IsQPConvergent q p → IsWeaklySeqCompactOp T,
        ∀ T : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → IsWeaklySeqCompactOp T,
        ∀ A : Set E, IsPQLimited 𝕜 p q A → IsRelSeqCompact (toWeakSpace 𝕜 E '' A),
        ∀ T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → IsWeaklySeqCompactOp T ] :=
  operator_isPQLimited_of_isLocallyComplete_tfae_aux hp (fun _ ↦ isWeaklySeqCompactOp_iff)
    (fun hB hAB ↦ hB.mono (Set.image_mono hAB))
    (fun {c} _ _ hS ↦ isRelSeqCompact_toWeakSpace_smul c hS)
    isRelSeqCompact_toWeakSpace_of_forall_seq

/-- Operator characterization (`(i)–(iii)`) of locally convex spaces in which every `(p, q)`-limited
subset (`1 ≤ p`) is relatively sequentially compact. -/
theorem isSeqCompactOp_isPQLimited_tfae (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (weakDualAdjoint T).IsQPConvergent q p → IsSeqCompactOp T,
        ∀ T : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → IsSeqCompactOp T,
        ∀ A : Set E, IsPQLimited 𝕜 p q A → IsRelSeqCompact A ] :=
  operator_isPQLimited_tfae_aux hp (fun _ ↦ isSeqCompactOp_iff) (fun hB hAB ↦ hB.mono hAB)
    (fun {c} _ {S} hS ↦
      (Set.image_smul (a := c) (t := S)) ▸ hS.image (continuous_const_smul c).seqContinuous)
    (fun h x hxA ↦ h x hxA x Set.mem_range_self)

/-- Locally complete Hausdorff extension (`(i)–(iv)`) of the sequentially compact operator
characterization for `(p, q)`-limited sets (`1 ≤ p`). -/
theorem isSeqCompactOp_isPQLimited_of_isLocallyComplete_tfae [T2Space E] [IsLocallyComplete 𝕜 E]
    (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (weakDualAdjoint T).IsQPConvergent q p → IsSeqCompactOp T,
        ∀ T : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → IsSeqCompactOp T,
        ∀ A : Set E, IsPQLimited 𝕜 p q A → IsRelSeqCompact A,
        ∀ T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → IsSeqCompactOp T ] :=
  operator_isPQLimited_of_isLocallyComplete_tfae_aux hp (fun _ ↦ isSeqCompactOp_iff)
    (fun hB hAB ↦ hB.mono hAB)
    (fun {c} _ {S} hS ↦
      (Set.image_smul (a := c) (t := S)) ▸ hS.image (continuous_const_smul c).seqContinuous)
    (fun h x hxA ↦ h x hxA x Set.mem_range_self)

/-- Operator characterization (`(i)–(iii)`) of locally convex spaces in which every `(p, q)`-limited
subset (`1 ≤ p`) is weakly sequentially precompact. -/
theorem isWeaklySeqPrecompactOp_isPQLimited_tfae (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (weakDualAdjoint T).IsQPConvergent q p → IsWeaklySeqPrecompactOp T,
        ∀ T : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → IsWeaklySeqPrecompactOp T,
        ∀ A : Set E, IsPQLimited 𝕜 p q A → WeakSpace.IsWeaklySeqPPrecompact 𝕜 ∞ A ] :=
  operator_isPQLimited_tfae_aux hp (fun _ ↦ isWeaklySeqPrecompactOp_iff)
    (fun hB hAB x hx ↦ hB x fun n ↦ hAB (hx n))
    (fun {c} _ _ hS ↦ isWeaklySeqPPrecompact_smul c hS)
    (fun h x hxA ↦ h x hxA x Set.mem_range_self)

/-- Locally complete Hausdorff extension (`(i)–(iv)`) of the weakly sequentially precompact operator
characterization for `(p, q)`-limited sets (`1 ≤ p`). -/
theorem isWeaklySeqPrecompactOp_isPQLimited_of_isLocallyComplete_tfae [T2Space E]
    [IsLocallyComplete 𝕜 E] (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (weakDualAdjoint T).IsQPConvergent q p → IsWeaklySeqPrecompactOp T,
        ∀ T : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → IsWeaklySeqPrecompactOp T,
        ∀ A : Set E, IsPQLimited 𝕜 p q A → WeakSpace.IsWeaklySeqPPrecompact 𝕜 ∞ A,
        ∀ T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → IsWeaklySeqPrecompactOp T ] :=
  operator_isPQLimited_of_isLocallyComplete_tfae_aux hp (fun _ ↦ isWeaklySeqPrecompactOp_iff)
    (fun hB hAB x hx ↦ hB x fun n ↦ hAB (hx n))
    (fun {c} _ _ hS ↦ isWeaklySeqPPrecompact_smul c hS)
    (fun h x hxA ↦ h x hxA x Set.mem_range_self)

/-- Operator characterization (`(i)–(iii)`) of locally convex spaces in which every `(p, q)`-limited
subset (`1 ≤ p`) is sequentially precompact. -/
theorem isSeqPrecompactOp_isPQLimited_tfae (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (weakDualAdjoint T).IsQPConvergent q p → IsSeqPrecompactOp T,
        ∀ T : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → IsSeqPrecompactOp T,
        ∀ A : Set E, IsPQLimited 𝕜 p q A →
          @IsSeqPrecompact E (IsTopologicalAddGroup.rightUniformSpace E) A ] := by
  let uE : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have huE : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact operator_isPQLimited_tfae_aux hp
    (fun T ↦ @isSeqPrecompactOp_iff_of_uniformSpace 𝕜 _ E _ _ _ _ _ _ uE huE T)
    (fun hB hAB x hx ↦ hB x fun n ↦ hAB (hx n))
    (fun {c} _ _ hS ↦ isSeqPrecompact_smul_aux c hS)
    (fun h x hxA ↦ h x hxA x Set.mem_range_self)

/-- Locally complete Hausdorff extension (`(i)–(iv)`) of the sequentially precompact operator
characterization for `(p, q)`-limited sets (`1 ≤ p`). -/
theorem isSeqPrecompactOp_isPQLimited_of_isLocallyComplete_tfae [T2Space E]
    [IsLocallyComplete 𝕜 E] (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (weakDualAdjoint T).IsQPConvergent q p → IsSeqPrecompactOp T,
        ∀ T : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → IsSeqPrecompactOp T,
        ∀ A : Set E, IsPQLimited 𝕜 p q A →
          @IsSeqPrecompact E (IsTopologicalAddGroup.rightUniformSpace E) A,
        ∀ T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p → IsSeqPrecompactOp T ] := by
  let uE : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have huE : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact operator_isPQLimited_of_isLocallyComplete_tfae_aux hp
    (fun T ↦ @isSeqPrecompactOp_iff_of_uniformSpace 𝕜 _ E _ _ _ _ _ _ uE huE T)
    (fun hB hAB x hx ↦ hB x fun n ↦ hAB (hx n))
    (fun {c} _ _ hS ↦ isSeqPrecompact_smul_aux c hS)
    (fun h x hxA ↦ h x hxA x Set.mem_range_self)

/-- Operator characterization (`(i)–(iii)`) of locally convex spaces in which every `(p, q)`-limited
subset (`1 ≤ p`) is relatively weakly sequentially `p`-compact. -/
theorem isRelWeaklySeqPCompact_isPQLimited_tfae (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (weakDualAdjoint T).IsQPConvergent q p →
            ∃ U ∈ 𝓝 (0 : L), WeakSpace.IsRelWeaklySeqPCompact 𝕜 p (T '' U),
        ∀ T : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p →
            ∃ U ∈ 𝓝 (0 : finitelySupportedLpOne 𝕜 ℕ),
              WeakSpace.IsRelWeaklySeqPCompact 𝕜 p (T '' U),
        ∀ A : Set E, IsPQLimited 𝕜 p q A → WeakSpace.IsRelWeaklySeqPCompact 𝕜 p A ] :=
  operator_isPQLimited_tfae_aux hp (fun _ ↦ Iff.rfl)
    (fun hB hAB x hx ↦ hB x fun n ↦ hAB (hx n))
    (fun {c} _ _ hS ↦ isRelWeaklySeqPCompact_smul c hS)
    (fun h x hxA ↦ h x hxA x Set.mem_range_self)

/-- Locally complete Hausdorff extension (`(i)–(iv)`) of the relatively weakly sequentially
`p`-compact operator characterization for `(p, q)`-limited sets (`1 ≤ p`). -/
theorem isRelWeaklySeqPCompact_isPQLimited_of_isLocallyComplete_tfae [T2Space E]
    [IsLocallyComplete 𝕜 E] (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (weakDualAdjoint T).IsQPConvergent q p →
            ∃ U ∈ 𝓝 (0 : L), WeakSpace.IsRelWeaklySeqPCompact 𝕜 p (T '' U),
        ∀ T : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p →
            ∃ U ∈ 𝓝 (0 : finitelySupportedLpOne 𝕜 ℕ),
              WeakSpace.IsRelWeaklySeqPCompact 𝕜 p (T '' U),
        ∀ A : Set E, IsPQLimited 𝕜 p q A → WeakSpace.IsRelWeaklySeqPCompact 𝕜 p A,
        ∀ T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p →
            ∃ U ∈ 𝓝 (0 : lp (fun _ : ℕ ↦ 𝕜) 1),
              WeakSpace.IsRelWeaklySeqPCompact 𝕜 p (T '' U) ] :=
  operator_isPQLimited_of_isLocallyComplete_tfae_aux hp (fun _ ↦ Iff.rfl)
    (fun hB hAB x hx ↦ hB x fun n ↦ hAB (hx n))
    (fun {c} _ _ hS ↦ isRelWeaklySeqPCompact_smul c hS)
    (fun h x hxA ↦ h x hxA x Set.mem_range_self)

/-- Operator characterization (`(i)–(iii)`) of locally convex spaces in which every `(p, q)`-limited
subset (`1 ≤ p`) is weakly sequentially `p`-precompact. -/
theorem isWeaklySeqPPrecompact_isPQLimited_tfae (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (weakDualAdjoint T).IsQPConvergent q p →
            ∃ U ∈ 𝓝 (0 : L), WeakSpace.IsWeaklySeqPPrecompact 𝕜 p (T '' U),
        ∀ T : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p →
            ∃ U ∈ 𝓝 (0 : finitelySupportedLpOne 𝕜 ℕ),
              WeakSpace.IsWeaklySeqPPrecompact 𝕜 p (T '' U),
        ∀ A : Set E, IsPQLimited 𝕜 p q A → WeakSpace.IsWeaklySeqPPrecompact 𝕜 p A ] :=
  operator_isPQLimited_tfae_aux hp (fun _ ↦ Iff.rfl)
    (fun hB hAB x hx ↦ hB x fun n ↦ hAB (hx n))
    (fun {c} _ _ hS ↦ isWeaklySeqPPrecompact_smul c hS)
    (fun h x hxA ↦ h x hxA x Set.mem_range_self)

/-- Locally complete Hausdorff extension (`(i)–(iv)`) of the weakly sequentially `p`-precompact
operator characterization for `(p, q)`-limited sets (`1 ≤ p`). -/
theorem isWeaklySeqPPrecompact_isPQLimited_of_isLocallyComplete_tfae [T2Space E]
    [IsLocallyComplete 𝕜 E] (hp : 1 ≤ p) :
    List.TFAE
      [ ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : L →L[𝕜] E),
          (weakDualAdjoint T).IsQPConvergent q p →
            ∃ U ∈ 𝓝 (0 : L), WeakSpace.IsWeaklySeqPPrecompact 𝕜 p (T '' U),
        ∀ T : finitelySupportedLpOne 𝕜 ℕ →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p →
            ∃ U ∈ 𝓝 (0 : finitelySupportedLpOne 𝕜 ℕ),
              WeakSpace.IsWeaklySeqPPrecompact 𝕜 p (T '' U),
        ∀ A : Set E, IsPQLimited 𝕜 p q A → WeakSpace.IsWeaklySeqPPrecompact 𝕜 p A,
        ∀ T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E,
          (weakDualAdjoint T).IsQPConvergent q p →
            ∃ U ∈ 𝓝 (0 : lp (fun _ : ℕ ↦ 𝕜) 1),
              WeakSpace.IsWeaklySeqPPrecompact 𝕜 p (T '' U) ] :=
  operator_isPQLimited_of_isLocallyComplete_tfae_aux hp (fun _ ↦ Iff.rfl)
    (fun hB hAB x hx ↦ hB x fun n ↦ hAB (hx n))
    (fun {c} _ _ hS ↦ isWeaklySeqPPrecompact_smul c hS)
    (fun h x hxA ↦ h x hxA x Set.mem_range_self)

end ParametricOperatorTFAE

end OperatorCharacterizations

end Papers.arxiv_2403_02016
