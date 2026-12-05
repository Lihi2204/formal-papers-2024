module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, "Limited type subsets of
   locally convex spaces", arXiv:2403.02016v1, https://arxiv.org/abs/2403.02016. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_02016/README.md.
-/

public import PaperLib.Analysis.LocallyConvex.FreeSpace.BuchwalterSchmets
public import PaperLib.Analysis.LocallyConvex.MackeyTopology
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2403_02016.OperatorsAndPolars

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Precompact Limited-Type Sets, `p`-Barrelled `C_p(X)`, and Free Locally Convex Spaces

Precompact `(p, ∞)`-limited sets, `p`-barrelledness of `C_p(X, 𝕜)` and completeness of the free
locally convex space `L(X)`, feral strong dual and `(p, q)`-`(V*)` subsets of `C_p(X, 𝕜)`, and
compact non-limited subsets of `C_p(𝐬, 𝕜)` from Saak Gabriyelyan, *Limited type subsets of locally
convex spaces*, `arXiv:2403.02016v1` (Section 3):

1. **Precompact `(p, ∞)`-limited subsets**: precompact subsets are `(p, ∞)`-`ℰ`-limited, `(p, ∞)`-
   limited when `E` is `p`-barrelled, and limited when `E` is `c₀`-barrelled.
2. **`p`-barrelledness of `C_p(X, 𝕜)` and completeness of `L_𝒯(X)`**: equivalence of precompactness
   and von Neumann boundedness in `C_p(X, 𝕜)`, canonical pairing `freeSpacePairing`, and the 9-way
   characterization linking `IsPBarrelled 𝕜 p (PointwiseContinuousMap X 𝕜)`, `(p, q)`-limitedness of
   bounded subsets, finiteness of functionally bounded subsets of `X`, and quasi-, sequential, and
   local completeness of `(L(X), τ)` for compatible topologies `τ`.
3. **Feral strong dual and `(p, q)`-`(V*)` sets in `C_p(X, 𝕜)`**: `StrongDual 𝕜 C_p(X, 𝕜)` is feral,
   `(p, q)`-`(V*)` subsets coincide with bounded subsets, and infinite functionally bounded subsets
   of `X` yield `(p, q)`-`(V*)` sets that are not `(p, q)`-limited.
4. **Compact non-limited subsets of `C_p(𝐬, 𝕜)`**: explicit compact subset `convergentSeqCompactSet`
   of `PointwiseContinuousMap (OnePoint ℕ) 𝕜` that is not limited.

## Main declarations

- `Papers.arxiv_2403_02016.isPQELimited_top_of_totallyBounded`,
  `Papers.arxiv_2403_02016.isPQLimited_top_of_totallyBounded`,
  `Papers.arxiv_2403_02016.isLimited_of_totallyBounded`
- `Papers.arxiv_2403_02016.totallyBounded_pointwiseContinuousMap_iff_isVonNBounded`,
  `Papers.arxiv_2403_02016.freeSpacePairing`,
  `Papers.arxiv_2403_02016.pointwiseContinuousMap_isPBarrelled_tfae`,
  `Papers.arxiv_2403_02016.isPBarrelled_pointwiseContinuousMap_iff`
- `Papers.arxiv_2403_02016.instIsFeralSpaceStrongDualPointwiseContinuousMap`,
  `Papers.arxiv_2403_02016.isPQVStarSet_pointwiseContinuousMap_iff_isVonNBounded`,
  `Papers.arxiv_2403_02016.exists_isPQVStarSet_and_not_isPQLimited_pointwiseContinuousMap`
- `Papers.arxiv_2403_02016.convergentSeqIndicator`,
  `Papers.arxiv_2403_02016.convergentSeqCompactSet`,
  `Papers.arxiv_2403_02016.isCompact_convergentSeqCompactSet`,
  `Papers.arxiv_2403_02016.not_isLimited_convergentSeqCompactSet`

## Source correspondence

`main.tex` (`arXiv:2403.02016v1`):
- `\label{p:precompact-p-limited}`: `isPQELimited_top_of_totallyBounded`,
  `isPQELimited_top_of_uniform_totallyBounded`, `isPQLimited_top_of_totallyBounded`,
  `isPQLimited_top_of_uniform_totallyBounded`
- `\label{c:precompact-p-limited}`: `isLimited_of_totallyBounded`,
  `isLimited_of_uniform_totallyBounded`
- `\label{t:Cp-p-barreled}`: `totallyBounded_pointwiseContinuousMap_iff_isVonNBounded`,
  `freeSpacePairing`, `pointwiseContinuousMap_isPBarrelled_tfae`,
  `isPBarrelled_pointwiseContinuousMap_iff`,
  `isPBarrelled_pointwiseContinuousMap_iff_not_exists_infinite_isFunctionallyBounded`,
  `forall_isPQLimited_pointwiseContinuousMap_iff`,
  `isQuasiComplete_freeLocallyConvexSpace_iff_isLocallyComplete`,
  `isLocallyComplete_freeLocallyConvexSpace_iff_isPBarrelled`
- `\label{c:Cp-V*-sets-non-GP}`: `instIsFeralSpaceStrongDualPointwiseContinuousMap`,
  `isPQVStarSet_pointwiseContinuousMap_iff_isVonNBounded`,
  `exists_isPQVStarSet_and_not_isPQLimited_pointwiseContinuousMap`
- `\label{exa:compact-not-limited}`: `convergentSeqIndicator`, `convergentSeqCompactSet`,
  `isCompact_convergentSeqCompactSet`, `not_isLimited_range_convergentSeqIndicator`,
  `not_isLimited_convergentSeqCompactSet`,
  `exists_isCompact_and_not_isLimited_pointwiseContinuousMap_onePoint`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02016

open Bornology Filter Function LocallyConvex Metric Set TopologicalSpace Topology
open scoped BigOperators ComplexOrder ENNReal NNReal Pointwise UniformConvergenceCLM ZeroAtInfty

/-! ### 1. Precompact Subsets and `(p, ∞)`-Limitedness -/

section PrecompactLimited

/-- Every precompact subset `A` of a topological vector space `E` over `𝕜 ∈ {ℝ, ℂ}` is
`(p, ∞)`-`ℰ`-limited. -/
theorem isPQELimited_top_of_totallyBounded {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] (p : ℝ≥0∞) {A : Set E}
    (hA : @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A) :
    IsPQELimited 𝕜 p ∞ A := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have hAtb : TotallyBounded A := hA
  have hAbdd : IsVonNBounded 𝕜 A := hAtb.isVonNBounded 𝕜
  rw [isPQELimited_iff]; intro χ heq hχ
  refine ⟨fun n ↦ dualSupENorm_ne_top_of_isVonNBounded hAbdd (χ n), lp.isSeqInLpOrC0_top_iff.2 ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨U, hU, hpol⟩ := equicontinuous_seq_iff_exists_mem_nhds_polar.1 heq
  have hc_ne : ((ε / 3 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < ε / 3).ne'
  obtain ⟨F, hF_fin, hF_cov⟩ := (totallyBounded_iff_subset_finite_iUnion_nhds_zero.1 hAtb)
    (((ε / 3 : ℝ) : 𝕜) • U) ((set_smul_mem_nhds_zero_iff hc_ne).2 hU)
  have hnull : ∀ y : E, Tendsto (fun n ↦ ‖χ n y‖) atTop (𝓝 0) := fun y ↦ by
    simpa using (lp.isSeqInLpOrC0_top_iff.1 ((hχ.mono le_top) y)).norm
  obtain ⟨N, hN⟩ := eventually_atTop.1 <| (Filter.eventually_all_finite hF_fin).2 fun y _ ↦
    (hnull y).eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : dualSupNorm A (χ n) ≤ 2 * ε / 3 := by
    refine (dualSupNorm_le_iff (dualSupENorm_ne_top_of_isVonNBounded hAbdd (χ n))
      (by positivity)).2 fun a ha ↦ ?_
    obtain ⟨y, hyF, hay⟩ := mem_iUnion₂.1 (hF_cov ha)
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hay
    obtain ⟨u, huU, hau⟩ := hay
    have hdiff : ‖χ n (a - y)‖ ≤ ε / 3 := by
      rw [← hau, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (hpol n u huU)
    calc ‖χ n a‖ = ‖χ n y + χ n (a - y)‖ := by rw [← map_add, add_sub_cancel]
      _ ≤ ‖χ n y‖ + ‖χ n (a - y)‖ := norm_add_le _ _
      _ ≤ ε / 3 + ε / 3 := add_le_add (hN n hn y hyF) hdiff
      _ = 2 * ε / 3 := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dualSupNorm_nonneg A (χ n))]; linarith

/-- Uniform-space version of `(p, ∞)`-`ℰ`-limitedness of totally bounded sets. -/
theorem isPQELimited_top_of_uniform_totallyBounded {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] (p : ℝ≥0∞)
    {A : Set E} (hA : TotallyBounded A) : IsPQELimited 𝕜 p ∞ A :=
  isPQELimited_top_of_totallyBounded p (by rwa [IsUniformAddGroup.rightUniformSpace_eq])

/-- In a `p`-barrelled topological vector space `E`, every precompact subset `A` is
`(p, ∞)`-limited. -/
theorem isPQLimited_top_of_totallyBounded {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] {p : ℝ≥0∞}
    [IsPBarrelled 𝕜 p E] {A : Set E}
    (hA : @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A) :
    IsPQLimited 𝕜 p ∞ A :=
  isPQLimited_iff.2 fun χ hχ ↦ isPQELimited_iff.1 (isPQELimited_top_of_totallyBounded p hA) χ
    (IsPBarrelled.equicontinuous_of_isWeakStarPSummable χ hχ) hχ

/-- Uniform-space version of `(p, ∞)`-limitedness of totally bounded sets in `p`-barrelled
spaces. -/
theorem isPQLimited_top_of_uniform_totallyBounded {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] {p : ℝ≥0∞}
    [IsPBarrelled 𝕜 p E] {A : Set E} (hA : TotallyBounded A) : IsPQLimited 𝕜 p ∞ A :=
  isPQLimited_top_of_totallyBounded (by rwa [IsUniformAddGroup.rightUniformSpace_eq])

/-- In a `c₀`-barrelled topological vector space `E`, every precompact subset `A` is limited. -/
theorem isLimited_of_totallyBounded {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [IsC0Barrelled 𝕜 E]
    {A : Set E} (hA : @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) A) :
    IsLimited 𝕜 A :=
  isLimited_iff.2 (isPQLimited_top_of_totallyBounded (p := ∞) hA)

/-- Uniform-space version of limitedness of totally bounded sets in `c₀`-barrelled spaces. -/
theorem isLimited_of_uniform_totallyBounded {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [IsC0Barrelled 𝕜 E] {A : Set E}
    (hA : TotallyBounded A) : IsLimited 𝕜 A :=
  isLimited_of_totallyBounded (by rwa [IsUniformAddGroup.rightUniformSpace_eq])

end PrecompactLimited

/-! ### 2. `p`-Barrelled `C_p(X, 𝕜)` and Completeness of `L_𝒯(X)` -/

section CpBarrelledAndFreeSpace

/-- In `PointwiseContinuousMap X 𝕜`, precompactness (`TotallyBounded` in the additive-group
uniformity) is equivalent to von Neumann boundedness. -/
theorem totallyBounded_pointwiseContinuousMap_iff_isVonNBounded {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] {B : Set (PointwiseContinuousMap X 𝕜)} :
    @TotallyBounded (PointwiseContinuousMap X 𝕜)
      (IsTopologicalAddGroup.rightUniformSpace (PointwiseContinuousMap X 𝕜)) B ↔
      IsVonNBounded 𝕜 B := by
  let _ : UniformSpace (PointwiseContinuousMap X 𝕜) :=
    IsTopologicalAddGroup.rightUniformSpace (PointwiseContinuousMap X 𝕜)
  have _ : IsUniformAddGroup (PointwiseContinuousMap X 𝕜) := isUniformAddGroup_of_addCommGroup
  refine ⟨fun hB ↦ hB.isVonNBounded 𝕜, fun hB ↦ ?_⟩
  choose R hR using PointwiseContinuousMap.isVonNBounded_iff_forall_bddAbove.1 hB
  have hK_tb : TotallyBounded (Set.pi Set.univ fun x : X ↦ Metric.closedBall (0 : 𝕜) (R x)) :=
    (isCompact_univ_pi fun x ↦ isCompact_closedBall (0 : 𝕜) (R x)).totallyBounded
  have hUI : IsUniformInducing (DFunLike.coe : PointwiseContinuousMap X 𝕜 → (X → 𝕜)) := ⟨by
    rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap,
      PointwiseContinuousMap.isInducing_coeFn.nhds_eq_comap 0, Filter.comap_comap]; rfl⟩
  refine (totallyBounded_preimage hUI hK_tb).subset fun f hf ↦ Set.mem_pi.2 fun x _ ↦ ?_
  simpa [Metric.mem_closedBall, dist_zero_right] using hR x (mem_image_of_mem _ hf)

/-- Canonical bilinear duality pairing `(μ, f) ↦ ∑ x ∈ μ.support, μ(x) f(x)` between
`FreeLocallyConvexSpace 𝕜 X` and `C(X, 𝕜)`. -/
noncomputable def freeSpacePairing (𝕜 X : Type*) [RCLike 𝕜] [TopologicalSpace X] :
    FreeLocallyConvexSpace 𝕜 X →ₗ[𝕜] C(X, 𝕜) →ₗ[𝕜] 𝕜 :=
  ((ContinuousLinearMap.coeLM 𝕜).comp (FreeLocallyConvexSpace.dualEquiv 𝕜 X).toLinearMap).flip

theorem freeSpacePairing_def (𝕜 X : Type*) [RCLike 𝕜] [TopologicalSpace X] :
    freeSpacePairing 𝕜 X = ((ContinuousLinearMap.coeLM 𝕜).comp
      (FreeLocallyConvexSpace.dualEquiv 𝕜 X).toLinearMap).flip := by rfl

@[simp, grind =] theorem freeSpacePairing_apply {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    (μ : FreeLocallyConvexSpace 𝕜 X) (f : C(X, 𝕜)) :
    freeSpacePairing 𝕜 X μ f = Finsupp.linearCombination 𝕜 f μ.toFinsupp := by rfl

/-- The canonical free locally convex topology on `FreeLocallyConvexSpace 𝕜 X` is compatible with
`freeSpacePairing 𝕜 X`. -/
theorem isCompatibleTopology_freeLocallyConvexSpace (𝕜 X : Type*) [RCLike 𝕜]
    [TopologicalSpace X] :
    (freeSpacePairing 𝕜 X).IsCompatibleTopology FreeLocallyConvexSpace.instTopologicalSpace := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun φ ↦ ⟨fun hφ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩⟩
  · let ψ : StrongDual 𝕜 (FreeLocallyConvexSpace 𝕜 X) := ⟨φ, hφ⟩
    exact ⟨(FreeLocallyConvexSpace.dualEquiv 𝕜 X).symm ψ, fun μ ↦
      (DFunLike.congr_fun ((FreeLocallyConvexSpace.dualEquiv 𝕜 X).apply_symm_apply ψ) μ).symm⟩
  · exact (funext hf : (φ : FreeLocallyConvexSpace 𝕜 X → 𝕜) =
      ⇑(FreeLocallyConvexSpace.dualEquiv 𝕜 X f)) ▸
      (FreeLocallyConvexSpace.dualEquiv 𝕜 X f).continuous

private lemma exists_continuousMap_eq_one_eqOn_zero {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [CompletelyRegularSpace X] (K : Set X) (hK : IsClosed K) (x₀ : X) (hx₀ : x₀ ∉ K) :
    ∃ f : C(X, 𝕜), f x₀ = 1 ∧ EqOn f 0 K := by
  obtain ⟨h, hc, hx0, hhK⟩ := CompletelyRegularSpace.completely_regular x₀ K hK hx₀
  exact ⟨⟨fun x ↦ ((1 - (h x : ℝ) : ℝ) : 𝕜), RCLike.continuous_ofReal.comp
    (continuous_const.sub (continuous_subtype_val.comp hc))⟩, by simp [hx0],
    fun x hx ↦ by simp [congrArg Subtype.val (hhK hx)]⟩

private lemma memℓp_one_inv_two_pow (𝕜 : Type*) [RCLike 𝕜] :
    Memℓp (fun n : ℕ ↦ ((2 : 𝕜) ^ n)⁻¹) 1 :=
  memℓp_gen (by simpa using summable_geometric_two)

private lemma isSeqInLpOrC0_dualSupNorm_of_support_subset_finset {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T35Space X] {p q : ℝ≥0∞} (hpq : p ≤ q)
    {B : Set (PointwiseContinuousMap X 𝕜)} (hB : IsVonNBounded 𝕜 B)
    {χ : ℕ → StrongDual 𝕜 (PointwiseContinuousMap X 𝕜)}
    (hχ : WeakDual.IsWeakStarPSummable 𝕜 p χ) (F : Finset X)
    (hsupp : ∀ n,
      ((PointwiseContinuousMap.strongDualEquiv (𝕜 := 𝕜) (X := X)).symm (χ n)).support ⊆ F) :
    lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm B (χ n)) := by
  classical
  let e := PointwiseContinuousMap.strongDualEquiv (𝕜 := 𝕜) (X := X)
  let μ : ℕ → FreeLocallyConvexSpace 𝕜 X := fun n ↦ e.symm (χ n)
  have hcoord : ∀ x ∈ F, lp.IsSeqInLpOrC0 q (fun n ↦ ‖(μ n).toFinsupp x‖) := fun x _ ↦ by
    let K : Set X := ((F.erase x : Finset X) : Set X)
    obtain ⟨f, hf1, hf0⟩ := exists_continuousMap_eq_one_eqOn_zero (𝕜 := 𝕜) K
      (F.erase x).finite_toSet.isClosed x (by simp [K])
    let fx : PointwiseContinuousMap X 𝕜 := PointwiseContinuousMap.ofContinuousMap f
    have heq : (fun n ↦ (μ n).toFinsupp x) = fun n ↦ χ n fx := by
      ext n
      have happ : χ n fx = e (μ n) fx := by simp [μ]
      rw [happ, PointwiseContinuousMap.strongDualEquiv_apply, Finsupp.linearCombination_apply,
        Finsupp.sum]
      change _ = ∑ y ∈ (μ n).support, (μ n).toFinsupp y • (fx y : 𝕜)
      rw [Finset.sum_eq_single x ?_ ?_]
      · change _ = (μ n).toFinsupp x * f x; rw [hf1, mul_one]
      · intro y hy hne; simp [fx, hf0 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hsupp n hy⟩))]
      · intro hnot; simp [Finsupp.notMem_support_iff.1 hnot]
    exact lp.isSeqInLpOrC0_norm_iff.2 (heq ▸ (hχ fx).mono hpq)
  let c : X → ℝ := fun x ↦ dualSupNorm B (PointwiseContinuousMap.evalCLM 𝕜 X x)
  have hmaj_lp : lp.IsSeqInLpOrC0 q (fun n ↦ ∑ x ∈ F, c x * ‖(μ n).toFinsupp x‖) := by
    have hsum : ∀ s : Finset X, s ⊆ F →
        lp.IsSeqInLpOrC0 q (fun n ↦ ∑ x ∈ s, c x * ‖(μ n).toFinsupp x‖) := by
      intro s hs; induction s using Finset.induction_on with
      | empty => simpa [← Pi.zero_def] using (lp.IsSeqInLpOrC0.zero (𝕜 := ℝ) q)
      | insert a s ha ih =>
        have hterm := (hcoord a (hs (Finset.mem_insert_self a s))).smul (c a)
        have hadd_eq : (fun n ↦ ∑ x ∈ insert a s, c x * ‖(μ n).toFinsupp x‖) =
            (fun n ↦ c a * ‖(μ n).toFinsupp a‖) +
            (fun n ↦ ∑ x ∈ s, c x * ‖(μ n).toFinsupp x‖) := funext fun _ ↦ Finset.sum_insert ha
        exact hadd_eq ▸ hterm.add (ih (Subset.trans (Finset.subset_insert a s) hs))
    exact hsum F Subset.rfl
  refine hmaj_lp.norm_le fun n ↦ ?_
  have hmaj_nn : 0 ≤ ∑ x ∈ F, c x * ‖(μ n).toFinsupp x‖ :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (dualSupNorm_nonneg _ _) (norm_nonneg _)
  rw [Real.norm_of_nonneg (dualSupNorm_nonneg _ _), Real.norm_of_nonneg hmaj_nn]
  refine (dualSupNorm_le_iff (dualSupENorm_ne_top_of_isVonNBounded hB (χ n)) hmaj_nn).2
    fun g hg ↦ ?_
  have hχg : χ n g = ∑ x ∈ (μ n).support, (μ n).toFinsupp x • g x := by
    rw [show χ n g = e (μ n) g by simp [μ], PointwiseContinuousMap.strongDualEquiv_apply,
      Finsupp.linearCombination_apply, Finsupp.sum]; rfl
  calc ‖χ n g‖ ≤ ∑ x ∈ (μ n).support, ‖(μ n).toFinsupp x‖ * ‖g x‖ := by
        rw [hχg]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ (norm_smul _ _).le)
    _ ≤ ∑ x ∈ F, ‖(μ n).toFinsupp x‖ * ‖g x‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (hsupp n) fun _ _ _ ↦ by positivity
    _ ≤ ∑ x ∈ F, c x * ‖(μ n).toFinsupp x‖ := Finset.sum_le_sum fun x _ ↦ by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (norm_apply_le_dualSupNorm_of_isVonNBounded hB
            (PointwiseContinuousMap.evalCLM 𝕜 X x) hg) (norm_nonneg _)

private lemma forall_isFunctionallyBounded_finite_of_forall_isPQLimited_top {𝕜 X : Type*}
    [RCLike 𝕜] [TopologicalSpace X] [T35Space X] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hlim : ∀ B : Set (PointwiseContinuousMap X 𝕜), IsVonNBounded 𝕜 B → IsPQLimited 𝕜 p ∞ B) :
    ∀ s : Set X, IsFunctionallyBounded s → s.Finite := by
  intro s hs; by_contra hs_inf
  obtain ⟨x, U, _, hxs, hU_open, hxU, hU_disj⟩ :=
    T2Space.exists_pairwise_disjoint_open_mem (Set.not_finite.1 hs_inf)
  have hg_ex : ∀ n : ℕ, ∃ g : PointwiseContinuousMap X 𝕜,
      (∀ z ∉ U n, g z = 0) ∧ g (x n) = (2 : 𝕜) ^ n := fun n ↦ by
    obtain ⟨h, hh1, hh0⟩ := exists_continuousMap_eq_one_eqOn_zero (𝕜 := 𝕜) (U n)ᶜ
      (hU_open n).isClosed_compl (x n) (by simp [hxU n])
    exact ⟨((2 : 𝕜) ^ n) • PointwiseContinuousMap.ofContinuousMap h,
      fun z hz ↦ by simp [hh0 hz], by simp [hh1]⟩
  choose g hg_out hg_val using hg_ex
  have hB_bdd : IsVonNBounded 𝕜 (Set.range g) :=
    PointwiseContinuousMap.isVonNBounded_iff_forall_bddAbove.2 fun z ↦ by
      by_cases hex : ∃ n : ℕ, z ∈ U n
      · obtain ⟨n, hzn⟩ := hex
        refine ⟨‖g n z‖, forall_mem_image.2 fun _ ⟨m, hm⟩ ↦ hm ▸ ?_⟩
        rcases eq_or_ne m n with rfl | hmn; · exact le_rfl
        · simp [hg_out m z fun hzm ↦ Set.disjoint_left.1 (hU_disj hmn) hzm hzn]
      · exact ⟨0, forall_mem_image.2 fun _ ⟨m, hm⟩ ↦ by
          rw [← hm]; simp [hg_out m z fun hzm ↦ hex ⟨m, hzm⟩]⟩
  let χ : ℕ → StrongDual 𝕜 (PointwiseContinuousMap X 𝕜) :=
    fun n ↦ ((2 : 𝕜) ^ n)⁻¹ • PointwiseContinuousMap.evalCLM 𝕜 X (x n)
  have hχ1 : WeakDual.IsWeakStarPSummable 𝕜 1 χ := fun f ↦ by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1
      ((isFunctionallyBounded_iff_forall_continuousMap_rclike 𝕜).1 hs f.toContinuousMap)
    have hgeom := lp.IsSeqInLpOrC0.of_ne_top ENNReal.one_ne_top (memℓp_one_inv_two_pow 𝕜)
    refine ((lp.isSeqInLpOrC0_norm_iff.2 hgeom).smul (max M 0)).norm_le fun n ↦ ?_
    have hfx := (hM (f (x n)) (mem_image_of_mem _ (hxs n))).trans (le_max_left M 0)
    change ‖((2 : 𝕜) ^ n)⁻¹ * f (x n)‖ ≤ ‖max M 0 • ‖((2 : 𝕜) ^ n)⁻¹‖‖
    rw [norm_mul, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg (le_max_right M 0) (norm_nonneg (((2 : 𝕜) ^ n)⁻¹))),
      mul_comm]
    exact mul_le_mul_of_nonneg_right hfx (norm_nonneg (((2 : 𝕜) ^ n)⁻¹))
  have htend : Tendsto (fun n ↦ dualSupNorm (Set.range g) (χ n)) atTop (𝓝 0) :=
    lp.isSeqInLpOrC0_top_iff.1 ((isPQLimited_iff.1 (hlim _ hB_bdd) χ (hχ1.mono hp)).2)
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ dualSupNorm (Set.range g) (χ n) := fun n ↦ by
    have hval : ‖χ n (g n)‖ = 1 := by
      simp only [χ, smul_apply, PointwiseContinuousMap.evalCLM_apply, hg_val n, smul_eq_mul]
      rw [inv_mul_cancel₀ (pow_ne_zero n two_ne_zero), norm_one]
    exact hval ▸ norm_apply_le_dualSupNorm_of_isVonNBounded hB_bdd (χ n) (mem_range_self n)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (Iio_mem_nhds one_half_pos))
  linarith [hge1 N, hN N le_rfl]

private lemma forall_isPQLimited_of_forall_isFunctionallyBounded_finite {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T35Space X] {p q : ℝ≥0∞} (hpq : p ≤ q)
    (hfin : ∀ s : Set X, IsFunctionallyBounded s → s.Finite)
    {B : Set (PointwiseContinuousMap X 𝕜)} (hB : IsVonNBounded 𝕜 B) :
    IsPQLimited 𝕜 p q B := by
  classical
  rw [isPQLimited_iff]; intro χ hχ
  refine ⟨fun n ↦ dualSupENorm_ne_top_of_isVonNBounded hB (χ n), ?_⟩
  let e := PointwiseContinuousMap.strongDualEquiv (𝕜 := 𝕜) (X := X)
  let μ : ℕ → FreeLocallyConvexSpace 𝕜 X := fun n ↦ e.symm (χ n)
  have hμ_bdd : IsVonNBounded 𝕜 (Set.range μ) := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]; intro ψ
    let f : C(X, 𝕜) := (FreeLocallyConvexSpace.dualEquiv 𝕜 X).symm ψ
    obtain ⟨M, hM⟩ := (hχ (PointwiseContinuousMap.ofContinuousMap f)).bddAbove
    refine isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have h1 := ((FreeLocallyConvexSpace.dualEquiv 𝕜 X).apply_symm_apply ψ).symm
    have h2 : e (μ n) = χ n := e.apply_symm_apply (χ n)
    have hψ : ψ (μ n) = χ n (PointwiseContinuousMap.ofContinuousMap f) := by
      rw [h1, FreeLocallyConvexSpace.dualEquiv_apply, ← h2,
        PointwiseContinuousMap.strongDualEquiv_apply]; rfl
    rw [hψ]; exact hM ⟨n, rfl⟩
  have hS_fin : (⋃ ν ∈ Set.range μ, (ν.support : Set X)).Finite :=
    hfin _ (FreeLocallyConvexSpace.isFunctionallyBounded_iUnion_support_of_isVonNBounded
      (isCompatibleTopology_freeLocallyConvexSpace 𝕜 X).continuous_iff hμ_bdd)
  exact isSeqInLpOrC0_dualSupNorm_of_support_subset_finset hpq hB hχ hS_fin.toFinset
    fun n x hx ↦ hS_fin.mem_toFinset.2 (Set.mem_biUnion (mem_range_self n) hx)

private def WithTopSpace {E : Type*} (_ : TopologicalSpace E) : Type _ := E

section WithTopSpaceInstances
variable {R₁ R₂ R E : Type*} (τ : TopologicalSpace E)
private instance instAddCommGroupWithTopSpace [AddCommGroup E] :
    AddCommGroup (WithTopSpace τ) := inferInstanceAs (AddCommGroup E)
private instance instSMulWithTopSpace [SMul R E] :
    SMul R (WithTopSpace τ) := inferInstanceAs (SMul R E)
private instance instModuleWithTopSpace [Semiring R] [AddCommGroup E] [Module R E] :
    Module R (WithTopSpace τ) := inferInstanceAs (Module R E)
private instance instIsScalarTowerWithTopSpace [SMul R₁ R₂] [SMul R₁ E] [SMul R₂ E]
    [IsScalarTower R₁ R₂ E] : IsScalarTower R₁ R₂ (WithTopSpace τ) :=
  inferInstanceAs (IsScalarTower R₁ R₂ E)
private instance instTopologicalSpaceWithTopSpace : TopologicalSpace (WithTopSpace τ) := τ
end WithTopSpaceInstances

private lemma separatingDual_withTopSpace {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [T35Space X] {τ : TopologicalSpace (FreeLocallyConvexSpace 𝕜 X)}
    (hτ : (freeSpacePairing 𝕜 X).IsCompatibleTopology τ) :
    SeparatingDual 𝕜 (WithTopSpace τ) := ⟨fun μ hμ ↦ by
  let _ : IsTopologicalAddGroup (WithTopSpace τ) := hτ.isTopologicalAddGroup
  let _ : ContinuousSMul 𝕜 (WithTopSpace τ) := hτ.continuousSMul
  obtain ⟨ψ, hψ⟩ := FreeLocallyConvexSpace.instSeparatingDual.exists_ne_zero' μ hμ
  let f : C(X, 𝕜) := (FreeLocallyConvexSpace.dualEquiv 𝕜 X).symm ψ
  let φ : FreeLocallyConvexSpace 𝕜 X →ₗ[𝕜] 𝕜 := (freeSpacePairing 𝕜 X).flip f
  refine ⟨⟨φ, (hτ.continuous_iff φ).2 ⟨f, fun _ ↦ rfl⟩⟩, ?_⟩
  change freeSpacePairing 𝕜 X μ f ≠ 0
  rwa [show freeSpacePairing 𝕜 X μ f = ψ μ from
    DFunLike.congr_fun ((FreeLocallyConvexSpace.dualEquiv 𝕜 X).apply_symm_apply ψ) μ]⟩

private lemma isQuasiComplete_of_forall_isFunctionallyBounded_finite {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T35Space X] {τ : TopologicalSpace (FreeLocallyConvexSpace 𝕜 X)}
    (hτ : (freeSpacePairing 𝕜 X).IsCompatibleTopology τ)
    (hfin : ∀ s : Set X, IsFunctionallyBounded s → s.Finite) :
    @IsQuasiComplete 𝕜 (FreeLocallyConvexSpace 𝕜 X) _ _ _ τ hτ.isTopologicalAddGroup := by
  let _ : IsTopologicalAddGroup (WithTopSpace τ) := hτ.isTopologicalAddGroup
  let _ : ContinuousSMul 𝕜 (WithTopSpace τ) := hτ.continuousSMul
  have _ : SeparatingDual 𝕜 (WithTopSpace τ) := separatingDual_withTopSpace hτ
  have _ : T2Space (WithTopSpace τ) := SeparatingDual.t2Space (R := 𝕜)
  let _ : UniformSpace (WithTopSpace τ) := IsTopologicalAddGroup.rightUniformSpace (WithTopSpace τ)
  have _ : IsUniformAddGroup (WithTopSpace τ) := isUniformAddGroup_of_addCommGroup
  change IsQuasiComplete 𝕜 (WithTopSpace τ)
  rw [isQuasiComplete_iff, IsUniformAddGroup.rightUniformSpace_eq]
  intro B hB_closed hB_bdd
  obtain ⟨V, hV_fd, hBV⟩ :=
    FreeLocallyConvexSpace.exists_finiteDimensional_superset_of_isVonNBounded
      hτ.continuous_iff hfin hB_bdd
  let V' : Submodule 𝕜 (WithTopSpace τ) := V
  have _ : FiniteDimensional 𝕜 V' := hV_fd
  have hV_comp := Submodule.isComplete_of_finiteDimensional V'
  intro f hf hfB
  obtain ⟨x, _, hfx⟩ := hV_comp f hf (hfB.trans (Filter.principal_mono.2 hBV))
  exact ⟨x, hB_closed.closure_eq ▸ mem_closure_iff_clusterPt.2 (hf.1.mono (le_inf hfx hfB)), hfx⟩

private lemma forall_isFunctionallyBounded_finite_of_isLocallyComplete {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T35Space X] {τ : TopologicalSpace (FreeLocallyConvexSpace 𝕜 X)}
    (hτ : (freeSpacePairing 𝕜 X).IsCompatibleTopology τ)
    (hlc : @IsLocallyComplete 𝕜 (FreeLocallyConvexSpace 𝕜 X) _ _ _ _ τ) :
    ∀ s : Set X, IsFunctionallyBounded s → s.Finite := by
  let _ : IsTopologicalAddGroup (WithTopSpace τ) := hτ.isTopologicalAddGroup
  let _ : ContinuousSMul 𝕜 (WithTopSpace τ) := hτ.continuousSMul
  let _ : LocallyConvexSpace ℝ (WithTopSpace τ) := hτ.locallyConvexSpace
  have _ : SeparatingDual 𝕜 (WithTopSpace τ) := separatingDual_withTopSpace hτ
  have _ : T2Space (WithTopSpace τ) := SeparatingDual.t2Space (R := 𝕜)
  have _ : IsLocallyComplete 𝕜 (WithTopSpace τ) := hlc
  have _ : ConvenientSpace (WithTopSpace τ) := IsLocallyComplete.convenientSpace (𝕜 := 𝕜)
  intro s hs; by_contra hs_inf
  obtain ⟨x, U, hx_inj, hxs, hU_open, hxU, hU_disj⟩ :=
    T2Space.exists_pairwise_disjoint_open_mem (Set.not_finite.1 hs_inf)
  let v : ℕ → WithTopSpace τ := fun n ↦ FreeLocallyConvexSpace.of (x n)
  have hv_bdd : IsVonNBounded 𝕜 (Set.range v) := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]; intro ψ
    obtain ⟨f, hf⟩ := (hτ.continuous_iff ψ.toLinearMap).1 ψ.continuous
    refine ((isFunctionallyBounded_iff_forall_continuousMap_rclike 𝕜).1 hs f).subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; refine ⟨x n, hxs n, ?_⟩
    have hval : ψ (v n) = freeSpacePairing 𝕜 X (FreeLocallyConvexSpace.of (x n)) f := hf (v n)
    rw [hval, freeSpacePairing_apply, FreeLocallyConvexSpace.toFinsupp_of,
      Finsupp.linearCombination_single, one_smul]
  let y : lp (fun _ : ℕ ↦ 𝕜) 1 := ⟨fun n ↦ ((2 : 𝕜) ^ n)⁻¹, memℓp_one_inv_two_pow 𝕜⟩
  let μ : WithTopSpace τ := lpOneFamilyCLM v hv_bdd y
  have hsum : HasSum (fun n : ℕ ↦ y n • v n) μ := lpOneFamilyCLM_hasSum v hv_bdd y
  let μ₀ : FreeLocallyConvexSpace 𝕜 X := μ
  have hex_m : ∃ m : ℕ, x m ∉ μ₀.support := by
    by_contra hall; push Not at hall
    exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ)
      (Finite.of_injective (fun n : ℕ ↦ (⟨x n, hall n⟩ : μ₀.support))
        fun a b h ↦ hx_inj (Subtype.mk.inj h))
  obtain ⟨m, hxm⟩ := hex_m
  let K : Set X := (U m)ᶜ ∪ (μ₀.support : Set X)
  obtain ⟨f, hf1, hf0⟩ := exists_continuousMap_eq_one_eqOn_zero (𝕜 := 𝕜) K
    ((hU_open m).isClosed_compl.union μ₀.support.finite_toSet.isClosed) (x m)
    (by simp [K, hxU m, hxm])
  let φ : FreeLocallyConvexSpace 𝕜 X →ₗ[𝕜] 𝕜 := (freeSpacePairing 𝕜 X).flip f
  let φCLM : WithTopSpace τ →L[𝕜] 𝕜 := ⟨φ, (hτ.continuous_iff φ).2 ⟨f, fun _ ↦ rfl⟩⟩
  have hφ_sum : HasSum (fun n : ℕ ↦ φCLM (y n • v n)) (φCLM μ) := hsum.mapL φCLM
  have hφ_μ : φCLM μ = 0 := by
    change Finsupp.linearCombination 𝕜 f μ₀.toFinsupp = 0
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun z hz ↦ by simp [hf0 (Or.inr hz)]
  have hφ_single : HasSum (fun n : ℕ ↦ φCLM (y n • v n)) (((2 : 𝕜) ^ m)⁻¹) := by
    refine (hasSum_ite_eq m (((2 : 𝕜) ^ m)⁻¹)).congr_fun fun n ↦ ?_
    change Finsupp.linearCombination 𝕜 f (y n • FreeLocallyConvexSpace.of (x n)).toFinsupp = _
    rw [FreeLocallyConvexSpace.toFinsupp_smul, FreeLocallyConvexSpace.toFinsupp_of,
      LinearMap.map_smul, Finsupp.linearCombination_single, one_smul, smul_eq_mul]
    rcases eq_or_ne n m with rfl | hnm
    · simp [y, hf1]
    · simp [hf0 (Or.inl fun h ↦ Set.disjoint_left.1 (hU_disj hnm) (hxU n) h), hnm]
  exact inv_ne_zero (pow_ne_zero m (two_ne_zero : (2 : 𝕜) ≠ 0)) (hφ_μ ▸ hφ_single.unique hφ_sum)

/-- **Characterization of `p`-Barrelled `C_p(X, 𝕜)` and Completeness of `(L(X), τ)`**: for
`1 ≤ p ≤ ∞`, a Tychonoff space `X`, and any locally convex topology `τ` on
`FreeLocallyConvexSpace 𝕜 X` compatible with `freeSpacePairing 𝕜 X`, `p`-barrelledness of
`C_p(X, 𝕜)`, `(p, ∞)`- and `(p, q)`-limitedness of precompact/bounded subsets of `C_p(X, 𝕜)`,
finiteness of functionally bounded subsets of `X`, and quasi-completeness, sequential
completeness, and local completeness of `(L(X), τ)` are all equivalent. -/
theorem pointwiseContinuousMap_isPBarrelled_tfae {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [T35Space X] {p : ℝ≥0∞} (hp : 1 ≤ p) {τ : TopologicalSpace (FreeLocallyConvexSpace 𝕜 X)}
    (hτ : (freeSpacePairing 𝕜 X).IsCompatibleTopology τ) :
    List.TFAE [
      IsPBarrelled 𝕜 p (PointwiseContinuousMap X 𝕜),
      ∀ B : Set (PointwiseContinuousMap X 𝕜),
        @TotallyBounded (PointwiseContinuousMap X 𝕜)
          (IsTopologicalAddGroup.rightUniformSpace (PointwiseContinuousMap X 𝕜)) B →
          IsPQLimited 𝕜 p ∞ B,
      ∀ B : Set (PointwiseContinuousMap X 𝕜), IsVonNBounded 𝕜 B → IsPQLimited 𝕜 p ∞ B,
      ∀ s : Set X, IsFunctionallyBounded s → s.Finite,
      ∀ q : ℝ≥0∞, p ≤ q → ∀ B : Set (PointwiseContinuousMap X 𝕜),
        IsVonNBounded 𝕜 B → IsPQLimited 𝕜 p q B,
      ∃ q : ℝ≥0∞, p ≤ q ∧ ∀ B : Set (PointwiseContinuousMap X 𝕜),
        IsVonNBounded 𝕜 B → IsPQLimited 𝕜 p q B,
      @IsQuasiComplete 𝕜 (FreeLocallyConvexSpace 𝕜 X) _ _ _ τ hτ.isTopologicalAddGroup,
      @IsSeqComplete (FreeLocallyConvexSpace 𝕜 X)
        (@IsTopologicalAddGroup.rightUniformSpace (FreeLocallyConvexSpace 𝕜 X) _ τ
          hτ.isTopologicalAddGroup),
      @IsLocallyComplete 𝕜 (FreeLocallyConvexSpace 𝕜 X) _ _ _ _ τ ] := by
  tfae_have 1 → 2 := fun h _ hB ↦ @isPQLimited_top_of_totallyBounded 𝕜 _ _ _ _ _ _ _ p h _ hB
  tfae_have 2 → 3 := fun h B hB ↦ h B (totallyBounded_pointwiseContinuousMap_iff_isVonNBounded.2 hB)
  tfae_have 3 → 4 := forall_isFunctionallyBounded_finite_of_forall_isPQLimited_top hp
  tfae_have 4 → 1 := fun hfin ↦ by
    have _ : BarrelledSpace 𝕜 (PointwiseContinuousMap X 𝕜) :=
      (PointwiseContinuousMap.barrelledSpace_iff_forall_isFunctionallyBounded_finite (𝕜 := 𝕜)).2
        hfin
    exact inferInstance
  tfae_have 4 → 5 := fun hfin _ hpq _ hB ↦
    forall_isPQLimited_of_forall_isFunctionallyBounded_finite hpq hfin hB
  tfae_have 5 → 6 := fun h ↦ ⟨p, le_rfl, h p le_rfl⟩
  tfae_have 6 → 3 := by
    rintro ⟨q, _, hq⟩ B hB; rw [isPQLimited_iff]; intro χ hχ
    exact ⟨(isPQLimited_iff.1 (hq B hB) χ hχ).1, (isPQLimited_iff.1 (hq B hB) χ hχ).2.mono le_top⟩
  tfae_have 4 → 7 := isQuasiComplete_of_forall_isFunctionallyBounded_finite hτ
  tfae_have 7 → 8 := fun hqc ↦ by
    let _ : IsTopologicalAddGroup (WithTopSpace τ) := hτ.isTopologicalAddGroup
    let _ : ContinuousSMul 𝕜 (WithTopSpace τ) := hτ.continuousSMul
    let _ : UniformSpace (WithTopSpace τ) := IsTopologicalAddGroup.rightUniformSpace _
    have _ : IsUniformAddGroup (WithTopSpace τ) := isUniformAddGroup_of_addCommGroup
    have _ : IsQuasiComplete 𝕜 (WithTopSpace τ) := hqc
    exact IsQuasiComplete.isSeqComplete (𝕜 := 𝕜) (E := WithTopSpace τ)
  tfae_have 8 → 9 := fun hsc ↦ by
    let _ : IsTopologicalAddGroup (WithTopSpace τ) := hτ.isTopologicalAddGroup
    let _ : ContinuousSMul 𝕜 (WithTopSpace τ) := hτ.continuousSMul
    let _ : LocallyConvexSpace ℝ (WithTopSpace τ) := hτ.locallyConvexSpace
    have _ : ContinuousSMul ℝ (WithTopSpace τ) := IsScalarTower.continuousSMul 𝕜
    have _ : SeparatingDual 𝕜 (WithTopSpace τ) := separatingDual_withTopSpace hτ
    have _ : T2Space (WithTopSpace τ) := SeparatingDual.t2Space (R := 𝕜)
    let _ : UniformSpace (WithTopSpace τ) := IsTopologicalAddGroup.rightUniformSpace _
    have _ : IsUniformAddGroup (WithTopSpace τ) := isUniformAddGroup_of_addCommGroup
    have _ : IsSeqComplete (WithTopSpace τ) := hsc
    have _ : ConvenientSpace (WithTopSpace τ) := IsSeqComplete.convenientSpace
    exact ConvenientSpace.isLocallyComplete (𝕜 := 𝕜) (E := WithTopSpace τ)
  tfae_have 9 → 4 := forall_isFunctionallyBounded_finite_of_isLocallyComplete hτ
  tfae_finish

/-- For `1 ≤ p` and a Tychonoff space `X`, `C_p(X, 𝕜)` is `p`-barrelled if and only if every
functionally bounded subset of `X` is finite. -/
theorem isPBarrelled_pointwiseContinuousMap_iff {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [T35Space X] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsPBarrelled 𝕜 p (PointwiseContinuousMap X 𝕜) ↔
      ∀ s : Set X, IsFunctionallyBounded s → s.Finite :=
  (pointwiseContinuousMap_isPBarrelled_tfae (𝕜 := 𝕜) hp
    (isCompatibleTopology_freeLocallyConvexSpace 𝕜 X)).out 1 4

/-- Negated-existential reformulation: for `1 ≤ p` and a Tychonoff space `X`, `C_p(X, 𝕜)` is
`p`-barrelled if and only if `X` has no infinite functionally bounded subsets. -/
theorem isPBarrelled_pointwiseContinuousMap_iff_not_exists_infinite_isFunctionallyBounded
    {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X] [T35Space X] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsPBarrelled 𝕜 p (PointwiseContinuousMap X 𝕜) ↔
      ¬ ∃ s : Set X, s.Infinite ∧ IsFunctionallyBounded s := by
  rw [isPBarrelled_pointwiseContinuousMap_iff hp]
  exact ⟨fun h ⟨s, hinf, hs⟩ ↦ hinf (h s hs), fun h s hs ↦ by_contra fun hinf ↦ h ⟨s, hinf, hs⟩⟩

/-- For `1 ≤ p ≤ q` and a Tychonoff space `X`, every bounded subset of `C_p(X, 𝕜)` is
`(p, q)`-limited if and only if `C_p(X, 𝕜)` is `p`-barrelled. -/
theorem forall_isPQLimited_pointwiseContinuousMap_iff {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [T35Space X] {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    (∀ B : Set (PointwiseContinuousMap X 𝕜), IsVonNBounded 𝕜 B → IsPQLimited 𝕜 p q B) ↔
      IsPBarrelled 𝕜 p (PointwiseContinuousMap X 𝕜) := by
  have htfae := pointwiseContinuousMap_isPBarrelled_tfae (𝕜 := 𝕜) hp
    (isCompatibleTopology_freeLocallyConvexSpace 𝕜 X)
  have h15 : IsPBarrelled 𝕜 p (PointwiseContinuousMap X 𝕜) ↔
      ∀ q' : ℝ≥0∞, p ≤ q' → ∀ B : Set (PointwiseContinuousMap X 𝕜),
        IsVonNBounded 𝕜 B → IsPQLimited 𝕜 p q' B := htfae.out 1 5
  have h61 : (∃ q' : ℝ≥0∞, p ≤ q' ∧ ∀ B : Set (PointwiseContinuousMap X 𝕜),
        IsVonNBounded 𝕜 B → IsPQLimited 𝕜 p q' B) ↔
      IsPBarrelled 𝕜 p (PointwiseContinuousMap X 𝕜) := htfae.out 6 1
  exact ⟨fun h ↦ h61.1 ⟨q, hpq, h⟩, fun h ↦ h15.1 h q hpq⟩

/-- For any compatible locally convex topology `τ` on `FreeLocallyConvexSpace 𝕜 X` over a
Tychonoff space `X`, quasi-completeness and local completeness of `(L(X), τ)` are equivalent. -/
theorem isQuasiComplete_freeLocallyConvexSpace_iff_isLocallyComplete {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T35Space X] {τ : TopologicalSpace (FreeLocallyConvexSpace 𝕜 X)}
    (hτ : (freeSpacePairing 𝕜 X).IsCompatibleTopology τ) :
    @IsQuasiComplete 𝕜 (FreeLocallyConvexSpace 𝕜 X) _ _ _ τ hτ.isTopologicalAddGroup ↔
      @IsLocallyComplete 𝕜 (FreeLocallyConvexSpace 𝕜 X) _ _ _ _ τ :=
  (pointwiseContinuousMap_isPBarrelled_tfae (𝕜 := 𝕜) (p := 1) le_rfl hτ).out 7 9

/-- For `1 ≤ p` and any compatible locally convex topology `τ` on `FreeLocallyConvexSpace 𝕜 X`
over a Tychonoff space `X`, local completeness of `(L(X), τ)` is equivalent to `p`-barrelledness of
`C_p(X, 𝕜)`. -/
theorem isLocallyComplete_freeLocallyConvexSpace_iff_isPBarrelled {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T35Space X] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {τ : TopologicalSpace (FreeLocallyConvexSpace 𝕜 X)}
    (hτ : (freeSpacePairing 𝕜 X).IsCompatibleTopology τ) :
    @IsLocallyComplete 𝕜 (FreeLocallyConvexSpace 𝕜 X) _ _ _ _ τ ↔
      IsPBarrelled 𝕜 p (PointwiseContinuousMap X 𝕜) :=
  (pointwiseContinuousMap_isPBarrelled_tfae (𝕜 := 𝕜) hp hτ).out 9 1

end CpBarrelledAndFreeSpace

/-! ### 3. Feral Strong Dual and `(p, q)`-`(V*)` vs. `(p, q)`-Limited Sets in `C_p(X, 𝕜)` -/

section FeralDualAndVStarSets

private lemma exists_finset_support_subset_of_isVonNBounded_strongDual {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T35Space X] {H : Set (StrongDual 𝕜 (PointwiseContinuousMap X 𝕜))}
    (hH : IsVonNBounded 𝕜 H) :
    ∃ F : Finset X, ∀ φ ∈ H,
      ((PointwiseContinuousMap.strongDualEquiv (𝕜 := 𝕜) (X := X)).symm φ).support ⊆ F := by
  classical
  obtain ⟨U, hU, hHU⟩ := StrongDual.exists_mem_nhds_polar_of_isVonNBounded hH
  obtain ⟨F, r, hr_pos, hFU⟩ := (PointwiseContinuousMap.withSeminorms 𝕜 X).mem_nhds_iff 0 U |>.1 hU
  refine ⟨F, fun φ hφ x₀ hx₀ ↦ ?_⟩
  by_contra hxF
  let e := PointwiseContinuousMap.strongDualEquiv (𝕜 := 𝕜) (X := X)
  let μ : FreeLocallyConvexSpace 𝕜 X := e.symm φ
  let K : Set X := (F : Set X) ∪ ((μ.support.erase x₀ : Finset X) : Set X)
  obtain ⟨h, hh1, hh0⟩ := exists_continuousMap_eq_one_eqOn_zero (𝕜 := 𝕜) K
    (F.finite_toSet.isClosed.union (μ.support.erase x₀).finite_toSet.isClosed) x₀ (by simp [K, hxF])
  let c : 𝕜 := (2 : 𝕜) / μ.toFinsupp x₀
  let f : PointwiseContinuousMap X 𝕜 := c • PointwiseContinuousMap.ofContinuousMap h
  have hf_ball : f ∈ (F.sup fun y : X ↦
      (PointwiseContinuousMap.evalCLM 𝕜 X y).toLinearMap.toSeminorm).ball 0 r := by
    rw [Seminorm.mem_ball_zero]
    exact Seminorm.finset_sup_apply_lt hr_pos fun y hy ↦ by simp [f, hh0 (Or.inl hy), hr_pos]
  have hle : ‖φ f‖ ≤ 1 := hHU hφ f (hFU hf_ball)
  have heval : φ f = 2 := by
    rw [show φ = e μ from (e.apply_symm_apply φ).symm, PointwiseContinuousMap.strongDualEquiv_apply,
      Finsupp.linearCombination_apply, Finsupp.sum]
    change ∑ y ∈ μ.support, μ.toFinsupp y • (f y : 𝕜) = 2
    rw [Finset.sum_eq_single x₀ ?_ ?_]
    · change μ.toFinsupp x₀ * (c * h x₀) = 2
      rw [hh1, mul_one]; exact mul_div_cancel₀ _ (Finsupp.mem_support_iff.1 hx₀)
    · intro y hy hne; simp [f, hh0 (Or.inr (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hy⟩)))]
    · intro hnot; exact False.elim (hnot hx₀)
  rw [heval] at hle; norm_num at hle

/-- For any Tychonoff space `X`, the strong dual `StrongDual 𝕜 (PointwiseContinuousMap X 𝕜)` is
feral: every strong-bounded subset spans a finite-dimensional subspace. -/
instance instIsFeralSpaceStrongDualPointwiseContinuousMap {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T35Space X] :
    IsFeralSpace 𝕜 (StrongDual 𝕜 (PointwiseContinuousMap X 𝕜)) where
  finiteDimensional_span_of_isVonNBounded H hH := by
    obtain ⟨F, hF⟩ := exists_finset_support_subset_of_isVonNBounded_strongDual hH
    let W : Submodule 𝕜 (StrongDual 𝕜 (PointwiseContinuousMap X 𝕜)) :=
      Submodule.span 𝕜 (PointwiseContinuousMap.evalCLM 𝕜 X '' (F : Set X))
    have _ : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (F.finite_toSet.image _)
    refine Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 fun φ hφ ↦ ?_)
    let e := PointwiseContinuousMap.strongDualEquiv (𝕜 := 𝕜) (X := X)
    let μ := e.symm φ
    have hsum : φ = ∑ x ∈ μ.support, μ.toFinsupp x • PointwiseContinuousMap.evalCLM 𝕜 X x := by
      ext g
      rw [show φ = e μ from (e.apply_symm_apply φ).symm,
        PointwiseContinuousMap.strongDualEquiv_apply, Finsupp.linearCombination_apply,
        Finsupp.sum, FunLike.coe_sum, Finset.sum_apply]; rfl
    rw [hsum]
    exact Submodule.sum_mem W fun x hx ↦
      Submodule.smul_mem W _ (Submodule.subset_span (mem_image_of_mem _ (hF φ hφ hx)))

/-- For any Tychonoff space `X` and `p ≤ q`, every von Neumann bounded subset `B` of
`PointwiseContinuousMap X 𝕜` is a `(p, q)`-`(V*)` set. -/
theorem isPQVStarSet_pointwiseContinuousMap_of_isVonNBounded {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T35Space X] {p q : ℝ≥0∞} (hpq : p ≤ q)
    {B : Set (PointwiseContinuousMap X 𝕜)} (hB : IsVonNBounded 𝕜 B) :
    IsPQVStarSet 𝕜 p q B := by
  rw [isPQVStarSet_iff]; intro χ hχ
  obtain ⟨F, hF⟩ := exists_finset_support_subset_of_isVonNBounded_strongDual hχ.isVonNBounded
  exact ⟨fun n ↦ dualSupENorm_ne_top_of_isVonNBounded hB (χ n),
    isSeqInLpOrC0_dualSupNorm_of_support_subset_finset hpq hB
      (isWeakStarPSummable_of_isWeaklyPSummable_strongDual hχ) F fun n ↦ hF (χ n) ⟨n, rfl⟩⟩

/-- For any Tychonoff space `X` and `p ≤ q`, the `(p, q)`-`(V*)` subsets of
`PointwiseContinuousMap X 𝕜` coincide with its von Neumann bounded subsets. -/
theorem isPQVStarSet_pointwiseContinuousMap_iff_isVonNBounded {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T35Space X] {p q : ℝ≥0∞} (hpq : p ≤ q)
    {B : Set (PointwiseContinuousMap X 𝕜)} :
    IsPQVStarSet 𝕜 p q B ↔ IsVonNBounded 𝕜 B := by
  refine ⟨fun hV ↦ PointwiseContinuousMap.isVonNBounded_iff_forall_bddAbove.2 fun x ↦ ?_,
    isPQVStarSet_pointwiseContinuousMap_of_isVonNBounded hpq⟩
  let χ : ℕ → StrongDual 𝕜 (PointwiseContinuousMap X 𝕜) :=
    fun n ↦ if n = 0 then PointwiseContinuousMap.evalCLM 𝕜 X x else 0
  have hχ : WeakSpace.IsWeaklyPSummable 𝕜 p χ := fun Λ ↦ by
    refine (lp.IsSeqInLpOrC0.of_ne_top ENNReal.zero_ne_top (memℓp_zero
      (Set.finite_singleton 0 |>.subset fun n hn ↦ ?_))).mono zero_le
    by_contra hne
    have hn0 : n ≠ 0 := by simpa using hne
    exact hn (by simp [χ, hn0])
  have hfin : dualSupENorm B (PointwiseContinuousMap.evalCLM 𝕜 X x) ≠ ⊤ := by
    simpa [χ] using (isPQVStarSet_iff.1 hV χ hχ).1 0
  exact ⟨dualSupNorm B (PointwiseContinuousMap.evalCLM 𝕜 X x),
    forall_mem_image.2 fun f hf ↦ norm_apply_le_dualSupNorm hfin hf⟩

/-- For `1 ≤ p ≤ q ≤ ∞` and any Tychonoff space `X` containing an infinite functionally bounded
subset, `PointwiseContinuousMap X 𝕜` possesses a `(p, q)`-`(V*)` subset that is not
`(p, q)`-limited. -/
theorem exists_isPQVStarSet_and_not_isPQLimited_pointwiseContinuousMap {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [T35Space X] {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hs : ∃ s : Set X, s.Infinite ∧ IsFunctionallyBounded s) :
    ∃ B : Set (PointwiseContinuousMap X 𝕜), IsPQVStarSet 𝕜 p q B ∧ ¬ IsPQLimited 𝕜 p q B := by
  have hnot_all : ¬ ∀ B : Set (PointwiseContinuousMap X 𝕜),
      IsVonNBounded 𝕜 B → IsPQLimited 𝕜 p q B := fun hall ↦
    (isPBarrelled_pointwiseContinuousMap_iff_not_exists_infinite_isFunctionallyBounded
      (𝕜 := 𝕜) hp).1 ((forall_isPQLimited_pointwiseContinuousMap_iff hp hpq).1 hall) hs
  push Not at hnot_all
  obtain ⟨B, hB, hnot_lim⟩ := hnot_all
  exact ⟨B, isPQVStarSet_pointwiseContinuousMap_of_isVonNBounded hpq hB, hnot_lim⟩

end FeralDualAndVStarSets

/-! ### 4. Compact Non-Limited Subsets of `C_p(𝐬, 𝕜)` -/

section CompactNotLimitedExample

/-- Characteristic function `1_{\{n\}}` on the convergent sequence `𝐬 = OnePoint ℕ` as an element
of `PointwiseContinuousMap (OnePoint ℕ) 𝕜`. -/
noncomputable def convergentSeqIndicator (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    PointwiseContinuousMap (OnePoint ℕ) 𝕜 :=
  PointwiseContinuousMap.ofContinuousMap
    ⟨OnePoint.rec (0 : 𝕜) (fun m : ℕ ↦ if m = n then (1 : 𝕜) else 0), by
      rw [OnePoint.continuous_iff, Filter.coclosedCompact_eq_cocompact,
        Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
      refine ⟨tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n + 1, fun m hm ↦ ?_⟩),
        continuous_of_discreteTopology⟩
      change (0 : 𝕜) = if m = n then 1 else 0; simp [show m ≠ n by omega]⟩

theorem convergentSeqIndicator_apply (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (x : OnePoint ℕ) :
    convergentSeqIndicator 𝕜 n x =
      OnePoint.rec (0 : 𝕜) (fun m : ℕ ↦ if m = n then (1 : 𝕜) else 0) x := by rfl

@[simp, grind =] theorem convergentSeqIndicator_apply_coe (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) :
    convergentSeqIndicator 𝕜 n (m : ℕ) = if m = n then (1 : 𝕜) else 0 := by rfl

@[simp, grind =] theorem convergentSeqIndicator_apply_infty (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    convergentSeqIndicator 𝕜 n OnePoint.infty = 0 := by rfl

/-- The sequence `convergentSeqIndicator 𝕜` converges to `0` in
`PointwiseContinuousMap (OnePoint ℕ) 𝕜`. -/
theorem tendsto_convergentSeqIndicator_zero (𝕜 : Type*) [RCLike 𝕜] :
    Tendsto (convergentSeqIndicator 𝕜) atTop (𝓝 0) := by
  rw [PointwiseContinuousMap.tendsto_iff_forall_eval]; intro x
  cases x using OnePoint.rec with
  | infty => simp
  | coe m =>
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m + 1, fun n hn ↦
      by simp [show m ≠ n by omega]⟩)

/-- Compact subset `{0} ∪ {1_{\{n\}} : n ∈ ℕ}` of `PointwiseContinuousMap (OnePoint ℕ) 𝕜`. -/
noncomputable def convergentSeqCompactSet (𝕜 : Type*) [RCLike 𝕜] :
    Set (PointwiseContinuousMap (OnePoint ℕ) 𝕜) :=
  insert 0 (Set.range (convergentSeqIndicator 𝕜))

theorem convergentSeqCompactSet_def (𝕜 : Type*) [RCLike 𝕜] :
    convergentSeqCompactSet 𝕜 = insert 0 (Set.range (convergentSeqIndicator 𝕜)) := by rfl

/-- `convergentSeqCompactSet 𝕜` is compact in `PointwiseContinuousMap (OnePoint ℕ) 𝕜`. -/
theorem isCompact_convergentSeqCompactSet (𝕜 : Type*) [RCLike 𝕜] :
    IsCompact (convergentSeqCompactSet 𝕜) :=
  (tendsto_convergentSeqIndicator_zero 𝕜).isCompact_insert_range

/-- The null sequence range `{1_{\{n\}} : n ∈ ℕ}` in `PointwiseContinuousMap (OnePoint ℕ) 𝕜` is
not limited. -/
theorem not_isLimited_range_convergentSeqIndicator (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsLimited 𝕜 (Set.range (convergentSeqIndicator 𝕜)) := by
  intro hlim
  let χ : ℕ → StrongDual 𝕜 (PointwiseContinuousMap (OnePoint ℕ) 𝕜) :=
    fun n ↦ PointwiseContinuousMap.evalCLM 𝕜 (OnePoint ℕ) (n : ℕ) -
      PointwiseContinuousMap.evalCLM 𝕜 (OnePoint ℕ) ((n + 1 : ℕ))
  have hχ : WeakDual.IsWeakStarPSummable 𝕜 ∞ χ := fun g ↦ by
    rw [lp.isSeqInLpOrC0_top_iff]
    have hg_lim : Tendsto (fun n : ℕ ↦ g (n : ℕ)) atTop (𝓝 (g OnePoint.infty)) := by
      have h := (OnePoint.continuous_iff g).1 g.continuous |>.1
      rwa [Filter.coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite,
        Nat.cofinite_eq_atTop] at h
    simpa [χ, sub_self] using hg_lim.sub (hg_lim.comp (tendsto_add_atTop_nat 1))
  obtain ⟨hfin, hnull⟩ := isPQLimited_iff.1 (isLimited_iff.1 hlim) χ hχ
  have htend := lp.isSeqInLpOrC0_top_iff.1 hnull
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ dualSupNorm (Set.range (convergentSeqIndicator 𝕜)) (χ n) :=
    fun n ↦ (show ‖χ n (convergentSeqIndicator 𝕜 n)‖ = 1 by simp [χ]) ▸
      norm_apply_le_dualSupNorm (hfin n) (mem_range_self n)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (Iio_mem_nhds one_half_pos))
  linarith [hge1 N, hN N le_rfl]

/-- The compact subset `convergentSeqCompactSet 𝕜` of `PointwiseContinuousMap (OnePoint ℕ) 𝕜` is
not limited. -/
theorem not_isLimited_convergentSeqCompactSet (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsLimited 𝕜 (convergentSeqCompactSet 𝕜) := fun hlim ↦
  not_isLimited_range_convergentSeqIndicator 𝕜 <| isLimited_iff.2 <| isPQLimited_iff.2 fun χ hχ ↦
    let ⟨hfin, hnull⟩ := isPQLimited_iff.1 (isLimited_iff.1 hlim) χ hχ
    ⟨fun n ↦ by simpa [convergentSeqCompactSet_def] using hfin n,
      by simpa [convergentSeqCompactSet_def] using hnull⟩

/-- The space `C_p(𝐬, 𝕜)` over the convergent sequence `𝐬 = OnePoint ℕ` contains a compact subset
that is not limited. -/
theorem exists_isCompact_and_not_isLimited_pointwiseContinuousMap_onePoint (𝕜 : Type*)
    [RCLike 𝕜] :
    ∃ K : Set (PointwiseContinuousMap (OnePoint ℕ) 𝕜), IsCompact K ∧ ¬ IsLimited 𝕜 K :=
  ⟨convergentSeqCompactSet 𝕜, isCompact_convergentSeqCompactSet 𝕜,
    not_isLimited_convergentSeqCompactSet 𝕜⟩

end CompactNotLimitedExample

end Papers.arxiv_2403_02016
