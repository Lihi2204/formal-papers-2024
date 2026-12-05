module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evie Nielen, Oliver Tse, Karen Veroy,
   "Polytope Division Method: A Scalable Sampling Method for Problems with High-dimensional
   Parameters", arXiv:2410.17938, https://arxiv.org/abs/2410.17938. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17938.EmpiricalInterpolation
public import Papers.arxiv_2410_17938.PolytopeDivision
public import Papers.arxiv_2410_17938.ReducedBasis

/-!
# Numerical Benchmark Models: Thermal Block and Correlated Gaussian Heat Source

Complete, `sorry`-free formalization of Section 5 (`Numerical_examples.tex`: Section 5.1 Thermal
block example and Section 5.2 `\label{sec: Numerics - subsec: gaussian heat source}`) of Evie
Nielen, Oliver Tse, and Karen Veroy, *Polytope Division Method: A Scalable Sampling Method for
Problems with High-Dimensional Parameters* (`arxiv-2410.17938`), jointly instantiating the theorems
of `PolytopeDivision`, `ReducedBasis`, `CopGsm`, and `EmpiricalInterpolation` on both benchmark
models:

1. **Hyperrectangle PDM facet lower bounds and strict evaluation growth**: proves that every cell
   in a PDM division of a `d`-dimensional Euclidean hyperrectangle (`1 ≤ d`) has at least `d + 1`
   facets (`ReducedOrder.ncard_facets_ge_dim_add_one_euclideanBox`), yielding strict step-count
   growth `(𝒟 k).ncard + d ≤ (𝒟 (k + 1)).ncard` and `∑ k ∈ Icc 1 K, (𝒟 k).ncard < K * (𝒟 K).ncard`.
2. **Section 5.1 — Thermal Block Benchmark on `[1, 10]^d`**: formalizes `thermalBlockDomain`,
   piecewise-constant block conductivity `thermalBlockConductivity`, affine stiffness matrix
   `thermalBlockMatrix`, constant load `thermalBlockLoad`, uniform `[1, 10]` Rayleigh bounds, SPD
   `IsGsmObjective` residual verification, joint PDM-RBM instantiation, the `d = 14` sample-count
   comparison (`2 ^ 14 = 16,384` per GSM step vs `28` initial and `≤ 14 * N * (N + 1)` cumulative
   PDM samples), and concrete `N_h = 2` witnesses for `d = 6` and `d = 14`.
3. **Section 5.2 — Correlated Bivariate Gaussian Heat Source on `P ⊂ ℝ^5`**: formalizes the 5D
   parameter box `gaussianHeatDomain = [-1, 1]^2 × [1, 3]^2 × [-4/5, 4/5]`, normalization factor
   `gaussianNormFactor`, and correlated bivariate source `gaussianHeatSource` with complete
   totalized-value guards, completing-the-square definiteness, unique spatial peak at `(μ₁, μ₂)`,
   sharp `5 / (6 * π)` bound, joint continuity, non-rank-1-separability, and constructive 2-step
   `eimConstruct` / `IsEimGreedySystem` instantiation.

## Main declarations

- Hyperrectangle PDM lower bounds: `ReducedOrder.ncard_facets_ge_dim_add_one_euclideanBox`,
  `ReducedOrder.ncard_pdmDivision_add_dim_le_succ_euclideanBox`,
  `ReducedOrder.sum_ncard_pdmDivision_lt_mul_final_euclideanBox`.
- Section 5.1 Thermal Block: `ReducedOrder.thermalBlockDomain`, `ReducedOrder.thermalBlockCenter`,
  `ReducedOrder.ncard_facets_thermalBlockDomain`, `ReducedOrder.thermalBlockConductivity`,
  `ReducedOrder.thermalBlockConductivity_mem_Icc`, `ReducedOrder.thermalBlockMatrix`,
  `ReducedOrder.thermalBlockLoad`, `ReducedOrder.hasAffineDecomposition_thermalBlock`,
  `ReducedOrder.qNormSq_thermalBlockMatrix_bounds`, `ReducedOrder.posDef_thermalBlockMatrix`,
  `ReducedOrder.thermalBlockSolution`, `ReducedOrder.isGsmObjective_thermalBlockResidual`,
  `ReducedOrder.thermalBlock_pdm_rbm_instantiation`,
  `ReducedOrder.thermalBlock_fourteen_sample_comparison`, `ReducedOrder.thermalBlockDiagBlocks`,
  `ReducedOrder.thermalBlock_concrete_witness_six_and_fourteen`.
- Section 5.2 Correlated Gaussian Heat Source: `ReducedOrder.gaussianHeatLower`,
  `ReducedOrder.gaussianHeatUpper`, `ReducedOrder.gaussianHeatDomain`,
  `ReducedOrder.gaussianHeatCenter`, `ReducedOrder.ncard_facets_gaussianHeatDomain`,
  `ReducedOrder.gaussianHeat_pdm_scaling`, `ReducedOrder.gaussianNormFactor`,
  `ReducedOrder.gaussianHeatSource`, `ReducedOrder.gaussianHeatDomain_denom_guards`,
  `ReducedOrder.gaussianHeatSource_pos`, `ReducedOrder.gaussianHeatSource_le_normFactor`,
  `ReducedOrder.gaussianHeatSource_eq_normFactor_iff`, `ReducedOrder.gaussianHeatSource_at_mean`,
  `ReducedOrder.gaussianNormFactor_le_five_div_six_pi`,
  `ReducedOrder.continuousOn_gaussianHeatSource`,
  `ReducedOrder.continuousOn_quadratureSnapshot_gaussianHeatSource`,
  `ReducedOrder.gaussianQuadNodes`, `ReducedOrder.gaussianEimParams`,
  `ReducedOrder.linearIndependent_gaussianQuadSnapshots`,
  `ReducedOrder.not_rank_one_separable_gaussianHeatSource`,
  `ReducedOrder.gaussianHeat_eim_instantiation`.

## Source correspondence

- `Numerical_examples.tex`:
  - Section 5.1 (`\subsection{Thermal block example}`, lines 8–33):
    `ReducedOrder.thermalBlockDomain`, `ReducedOrder.ncard_facets_thermalBlockDomain`,
    `ReducedOrder.ncard_facets_thermalBlockDomain_six`,
    `ReducedOrder.ncard_facets_thermalBlockDomain_fourteen`,
    `ReducedOrder.thermalBlockConductivity`, `ReducedOrder.thermalBlockConductivity_mem_Icc`,
    `ReducedOrder.thermalBlockMatrix`, `ReducedOrder.thermalBlockLoad`,
    `ReducedOrder.hasAffineDecomposition_thermalBlock`,
    `ReducedOrder.qNormSq_thermalBlockMatrix_bounds`, `ReducedOrder.posDef_thermalBlockMatrix`.
  - Section 5.1 (lines 34–65):
    `ReducedOrder.isGsmObjective_thermalBlockResidual`,
    `ReducedOrder.thermalBlock_pdm_rbm_instantiation`,
    `ReducedOrder.thermalBlock_fourteen_sample_comparison`,
    `ReducedOrder.thermalBlock_concrete_witness_six_and_fourteen`.
  - Section 5.2 (`\label{sec: Numerics - subsec: gaussian heat source}`, lines 66–87):
    `ReducedOrder.gaussianHeatDomain`, `ReducedOrder.ncard_facets_gaussianHeatDomain`,
    `ReducedOrder.gaussianNormFactor`, `ReducedOrder.gaussianHeatSource`,
    `ReducedOrder.gaussianHeatDomain_denom_guards`, `ReducedOrder.gaussianHeatSource_pos`,
    `ReducedOrder.gaussianHeatSource_le_normFactor`,
    `ReducedOrder.gaussianHeatSource_eq_normFactor_iff`,
    `ReducedOrder.gaussianNormFactor_le_five_div_six_pi`,
    `ReducedOrder.continuousOn_gaussianHeatSource`.
  - Section 5.2 (lines 88–136):
    `ReducedOrder.gaussianHeat_pdm_scaling`,
    `ReducedOrder.sum_ncard_pdmDivision_lt_mul_final_euclideanBox`,
    `ReducedOrder.linearIndependent_gaussianQuadSnapshots`,
    `ReducedOrder.not_rank_one_separable_gaussianHeatSource`,
    `ReducedOrder.gaussianHeat_eim_instantiation`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace NNReal

namespace ReducedOrder

/-! ### 1. Exact Facet Lower Bounds and Strict PDM Sample Growth on Hyperrectangles -/

section HyperrectangleFacetLowerBounds

private lemma isPolytope_convexHull_range_union_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Set E} (hF : Convex.IsPolytope F) {n : ℕ} (x : Fin n → E) :
    Convex.IsPolytope (convexHull ℝ (Set.range x ∪ F)) := by
  classical
  obtain ⟨S, rfl⟩ := Convex.isPolytope_iff.mp hF
  refine Convex.isPolytope_iff.mpr ⟨Finset.univ.image x ∪ S, ?_⟩
  rw [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact Subset.antisymm
    (convexHull_mono (union_subset_union_right _ (subset_convexHull ℝ (S : Set E))))
    (convexHull_min (union_subset (subset_union_left.trans (subset_convexHull ℝ _))
      (convexHull_mono subset_union_right)) (convex_convexHull ℝ _))

private lemma ncard_facets_pyramid_eq_add_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Set E} (hF : Convex.IsPolytope F) (hFne : F.Nonempty)
    (hdim : 1 ≤ Convex.affineDim F) {x : E} (hx : x ∉ affineSpan ℝ F) :
    (Convex.facets (Convex.pyramid F x)).ncard = (Convex.facets F).ncard + 1 := by
  have hnot : F ∉ (fun G ↦ Convex.pyramid G x) '' Convex.facets F := by
    rintro ⟨G, _, hGF⟩
    exact hx (subset_affineSpan ℝ F (hGF ▸ Convex.apex_mem_pyramid G x))
  have hinj : Set.InjOn (fun G ↦ Convex.pyramid G x) (Convex.facets F) := by
    intro G₁ hG₁ G₂ hG₂ heq
    have hf₁ := Convex.isFacet_iff.mp (Convex.mem_facets_iff.mp hG₁)
    have hf₂ := Convex.isFacet_iff.mp (Convex.mem_facets_iff.mp hG₂)
    have h1 := Convex.pyramid_inter_base_eq hFne hx hf₁.1.subset (hf₁.1.convex hF.convex)
    have h2 := Convex.pyramid_inter_base_eq hFne hx hf₂.1.subset (hf₂.1.convex hF.convex)
    exact h1.symm.trans ((congrArg (· ∩ F) heq).trans h2)
  rw [Convex.facets_pyramid_of_one_le_affineDim hF hFne hdim hx,
    Set.ncard_insert_of_notMem hnot (hF.facets_finite.image _), hinj.ncard_image]

private lemma ncard_facets_convexHull_range_union_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : Set E} {n : ℕ} (hF : Convex.IsPolytope F)
    (hFne : F.Nonempty) (hdimF : 1 ≤ Convex.affineDim F) {x : Fin n → E}
    (hdim : Convex.affineDim (convexHull ℝ (Set.range x ∪ F)) = Convex.affineDim F + n) :
    (Convex.facets (convexHull ℝ (Set.range x ∪ F))).ncard = n + (Convex.facets F).ncard := by
  induction n with
  | zero =>
    have hempty : Set.range x = ∅ := by ext z; simp
    rw [hempty, empty_union, hF.convex.convexHull_eq, zero_add]
  | succ m ih =>
    obtain ⟨hinj, hnot⟩ := Convex.injective_and_notMem_affineSpan_of_affineDim_eq hFne hdim
    let x' : Fin m → E := x ∘ Fin.castSucc; let p : E := x (Fin.last m)
    have hrange_x' : Set.range x' = Set.range x \ {p} := by
      ext z; simp only [mem_range, Set.mem_sdiff, mem_singleton_iff, x', p, Function.comp_apply]
      refine ⟨fun ⟨j, hj⟩ ↦ ⟨⟨Fin.castSucc j, hj⟩,
          fun h ↦ Fin.castSucc_ne_last j (hinj (hj.trans h))⟩, ?_⟩
      rintro ⟨⟨i, rfl⟩, hne⟩
      exact (Fin.eq_castSucc_or_eq_last i).elim (fun ⟨j, hj⟩ ↦ ⟨j, hj.symm ▸ rfl⟩)
        fun hl ↦ False.elim (hne (congrArg x hl))
    have hrange_ins : Set.range x = insert p (Set.range x') := by
      rw [hrange_x', insert_sdiff_singleton, insert_eq_of_mem (mem_range_self (Fin.last m))]
    let P' : Set E := convexHull ℝ (Set.range x' ∪ F)
    have hP'_poly : Convex.IsPolytope P' := isPolytope_convexHull_range_union_aux hF x'
    have hP'_ne : P'.Nonempty := (hFne.mono subset_union_right).convexHull
    have hp_not : p ∉ affineSpan ℝ P' := by
      rw [affineSpan_convexHull, hrange_x']; exact hnot (Fin.last m)
    have hpyr_eq : convexHull ℝ (Set.range x ∪ F) = Convex.pyramid P' p := by
      rw [hrange_ins, insert_union, Convex.pyramid_def]
      exact Subset.antisymm
        (convexHull_mono (insert_subset_insert (subset_convexHull ℝ _)))
        (convexHull_min (insert_subset (subset_convexHull ℝ _ (mem_insert _ _))
          (convexHull_mono (subset_insert _ _))) (convex_convexHull ℝ _))
    have hdim_P' : Convex.affineDim P' = Convex.affineDim F + m := by
      have h1 := Convex.affineDim_pyramid hP'_ne hp_not; rw [← hpyr_eq, hdim] at h1; omega
    rw [hpyr_eq, ncard_facets_pyramid_eq_add_one hP'_poly hP'_ne (by omega) hp_not, ih hdim_P']
    omega

/-- **Exact `d + 1` facet lower bound for hyperrectangle PDM divisions**: for `1 ≤ d`, `N ≥ 1`, and
any cell `D ∈ 𝒟 N` along an `Optimization.IsPdmDivisionSeq` on `Convex.euclideanBox l u`,
`d + 1 ≤ (Convex.facets D).ncard`. -/
theorem ncard_facets_ge_dim_add_one_euclideanBox {d : ℕ} (hd : 1 ≤ d) {l u : Fin d → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin d)} {𝒟 : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    {D_sel : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hseq : Optimization.IsPdmDivisionSeq (Convex.euclideanBox l u) p₀ 𝒟 D_sel)
    {N : ℕ} (hN : 1 ≤ N) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D ∈ 𝒟 N) :
    d + 1 ≤ (Convex.facets D).ncard := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hP := Convex.isPolytope_euclideanBox l u
  have hl := Convex.nonempty_interior_euclideanBox_iff.mp ⟨p₀, hseq.mem_interior⟩
  rcases hseq.isSimplex_or_mem_boundaryPolytopes hP hN hD with hsimp | hbpoly
  · rw [Convex.IsSimplex.ncard_facets_euclidean hd hsimp]
  · obtain ⟨_, _, hD_dim, n, hn1, hnd, x, F, _, hF, rfl⟩ :=
      Convex.isBoundaryPolytope_iff.mp (Convex.mem_boundaryPolytopes_iff.mp hbpoly)
    rw [finrank_euclideanSpace_fin] at hD_dim hnd
    have hPne := Convex.nonempty_euclideanBox_iff.mpr fun i ↦ (hl i).le
    have hPdim : Convex.affineDim (Convex.euclideanBox l u) = d := by
      simpa using (Convex.affineDim_euclideanBox_eq_card_iff_of_le fun i ↦ (hl i).le).mpr hl
    have hk : Convex.IsKFace (Convex.euclideanBox l u) (d - n) F := by
      simpa [hPdim] using (hP.mem_iteratedSubfacets_iff_isKFace hPne (by omega)).mp hF
    obtain ⟨hPF, hFne, hFdim⟩ := Convex.isKFace_iff.mp hk
    rw [ncard_facets_convexHull_range_union_eq (hP.of_isFace hPF) hFne (by omega) (by omega),
      Convex.ncard_facets_of_mem_iteratedSubfacets_euclideanBox hl (by omega) hF]
    omega

/-- **Quantitative step-count growth**: at every step `N ≥ 1` on `Convex.euclideanBox l u`
(`1 ≤ d`), `(𝒟 N).ncard + d ≤ (𝒟 (N + 1)).ncard`. -/
theorem ncard_pdmDivision_add_dim_le_succ_euclideanBox {d : ℕ} (hd : 1 ≤ d) {l u : Fin d → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin d)} {𝒟 : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    {D_sel : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hseq : Optimization.IsPdmDivisionSeq (Convex.euclideanBox l u) p₀ 𝒟 D_sel)
    {N : ℕ} (hN : 1 ≤ N) : (𝒟 N).ncard + d ≤ (𝒟 (N + 1)).ncard := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hrec := hseq.ncard_succ_add_one (Convex.isPolytope_euclideanBox l u) hN
  have hfac := ncard_facets_ge_dim_add_one_euclideanBox hd hseq hN (hseq.mem_of_ge_one hN)
  omega

/-- **Strict evaluation advantage of PDM over fixed-sample GSM matching the final barycenter count**
(`Numerical_examples.tex`, lines 109–112): for `1 ≤ d` and `2 ≤ K`,
`∑ k ∈ Finset.Icc 1 K, (𝒟 k).ncard < K * (𝒟 K).ncard`. -/
theorem sum_ncard_pdmDivision_lt_mul_final_euclideanBox {d : ℕ} (hd : 1 ≤ d) {l u : Fin d → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin d)} {𝒟 : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    {D_sel : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hseq : Optimization.IsPdmDivisionSeq (Convex.euclideanBox l u) p₀ 𝒟 D_sel)
    {K : ℕ} (hK : 2 ≤ K) : ∑ k ∈ Finset.Icc 1 K, (𝒟 k).ncard < K * (𝒟 K).ncard := by
  have hmono : ∀ {i j : ℕ}, 1 ≤ i → i < j → (𝒟 i).ncard < (𝒟 j).ncard := by
    intro i j hi hij; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    induction m with
    | zero =>
      rw [Nat.add_zero]
      have hstep := ncard_pdmDivision_add_dim_le_succ_euclideanBox hd hseq hi; omega
    | succ m ih =>
      rw [show i + (m + 1) + 1 = (i + m + 1) + 1 by omega]
      have hprev := ih (by omega)
      have hstep := ncard_pdmDivision_add_dim_le_succ_euclideanBox hd hseq
        (by omega : 1 ≤ i + m + 1)
      omega
  have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h1 : (𝒟 1).ncard < (𝒟 K).ncard := hmono le_rfl (Nat.lt_of_lt_of_le Nat.one_lt_two hK)
  have hrest : ∑ k ∈ Finset.Icc 2 K, (𝒟 k).ncard ≤ (K - 1) * (𝒟 K).ncard := by
    calc ∑ k ∈ Finset.Icc 2 K, (𝒟 k).ncard
        ≤ ∑ _k ∈ Finset.Icc 2 K, (𝒟 K).ncard := Finset.sum_le_sum fun k hk ↦ by
          rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).2 with rfl | hlt
          · exact le_rfl
          · exact (hmono (by linarith [(Finset.mem_Icc.mp hk).1]) hlt).le
      _ = (K - 1) * (𝒟 K).ncard := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, show K + 1 - 2 = K - 1 by omega]
  calc (𝒟 1).ncard + ∑ k ∈ Finset.Icc 2 K, (𝒟 k).ncard
      < (𝒟 K).ncard + (K - 1) * (𝒟 K).ncard := Nat.add_lt_add_of_lt_of_le h1 hrest
    _ = K * (𝒟 K).ncard := by
        cases K with | zero => omega | succ m => simp [Nat.succ_mul, Nat.add_comm]

end HyperrectangleFacetLowerBounds

/-! ### 2. Section 5.1 — Thermal Block Benchmark on `[1, 10]^d` -/

section ThermalBlockDomain

/-- The `d`-dimensional Thermal Block parameter domain `𝒫 = [1, 10]^d ⊂ EuclideanSpace ℝ (Fin d)`.
-/
def thermalBlockDomain (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Convex.euclideanBox (fun _ : Fin d ↦ (1 : ℝ)) (fun _ : Fin d ↦ (10 : ℝ))
/-- Defining formula for `thermalBlockDomain`. -/
theorem thermalBlockDomain_def (d : ℕ) :
    thermalBlockDomain d =
      Convex.euclideanBox (fun _ : Fin d ↦ (1 : ℝ)) (fun _ : Fin d ↦ (10 : ℝ)) := rfl
@[simp, grind =] theorem mem_thermalBlockDomain_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ thermalBlockDomain d ↔ ∀ i : Fin d, 1 ≤ p.ofLp i ∧ p.ofLp i ≤ 10 := by
  rw [thermalBlockDomain_def, Convex.mem_euclideanBox_iff]

/-- `thermalBlockDomain d` is a convex polytope. -/
theorem isPolytope_thermalBlockDomain (d : ℕ) : Convex.IsPolytope (thermalBlockDomain d) :=
  Convex.isPolytope_euclideanBox _ _

/-- `thermalBlockDomain d` is compact. -/
theorem isCompact_thermalBlockDomain (d : ℕ) : IsCompact (thermalBlockDomain d) :=
  (isPolytope_thermalBlockDomain d).isCompact

/-- Canonical center `(11 / 2, ..., 11 / 2)` of `thermalBlockDomain d`. -/
noncomputable def thermalBlockCenter (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun _ : Fin d ↦ (11 / 2 : ℝ)
/-- Defining formula for `thermalBlockCenter`. -/
theorem thermalBlockCenter_def (d : ℕ) :
    thermalBlockCenter d = WithLp.toLp 2 fun _ : Fin d ↦ (11 / 2 : ℝ) := rfl
@[simp, grind =] theorem thermalBlockCenter_ofLp (d : ℕ) (i : Fin d) :
    (thermalBlockCenter d).ofLp i = 11 / 2 := rfl

/-- `thermalBlockCenter d` lies in the topological interior of `thermalBlockDomain d`. -/
theorem thermalBlockCenter_mem_interior (d : ℕ) :
    thermalBlockCenter d ∈ interior (thermalBlockDomain d) := by
  rw [thermalBlockDomain_def, Convex.interior_euclideanBox]; intro _; simp; norm_num

/-- `(interior (thermalBlockDomain d)).Nonempty` holds for every `d : ℕ`. -/
theorem nonempty_interior_thermalBlockDomain (d : ℕ) :
    (interior (thermalBlockDomain d)).Nonempty :=
  ⟨thermalBlockCenter d, thermalBlockCenter_mem_interior d⟩

/-- `thermalBlockDomain d` is nonempty. -/
theorem thermalBlockDomain_nonempty (d : ℕ) : (thermalBlockDomain d).Nonempty :=
  (nonempty_interior_thermalBlockDomain d).mono interior_subset

/-- `Convex.affineDim (thermalBlockDomain d) = d`. -/
theorem affineDim_thermalBlockDomain (d : ℕ) : Convex.affineDim (thermalBlockDomain d) = d := by
  rw [thermalBlockDomain_def]
  simpa using (Convex.affineDim_euclideanBox_eq_card_iff_of_le
    (fun _ : Fin d ↦ (by norm_num : (1 : ℝ) ≤ 10))).mpr (fun _ ↦ by norm_num)

/-- `(Convex.facets (thermalBlockDomain d)).ncard = 2 * d`. -/
theorem ncard_facets_thermalBlockDomain (d : ℕ) :
    (Convex.facets (thermalBlockDomain d)).ncard = 2 * d :=
  Convex.ncard_facets_euclideanBox fun _ ↦ by norm_num

/-- The `2 × 3` six-parameter Thermal Block domain `thermalBlockDomain 6` has `12` facets. -/
@[simp, grind =] theorem ncard_facets_thermalBlockDomain_six :
    (Convex.facets (thermalBlockDomain 6)).ncard = 12 := by rw [ncard_facets_thermalBlockDomain]

/-- The `2 × 7` fourteen-parameter Thermal Block domain `thermalBlockDomain 14` has `28` facets. -/
@[simp, grind =] theorem ncard_facets_thermalBlockDomain_fourteen :
    (Convex.facets (thermalBlockDomain 14)).ncard = 28 := by rw [ncard_facets_thermalBlockDomain]

end ThermalBlockDomain

section ThermalBlockAssemblyAndRbm
variable {d N_h : ℕ}

/-- Piecewise-constant spatial conductivity `κ(p, x) = ∑ i, 1_{B i}(x) p_i` over blocks `B i ⊆ ℝ^2`.
-/
noncomputable def thermalBlockConductivity (B : Fin d → Set (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin d, Set.indicator (B i) (fun _ ↦ p.ofLp i) x
/-- Defining formula for `thermalBlockConductivity`. -/
theorem thermalBlockConductivity_def (B : Fin d → Set (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin 2)) :
    thermalBlockConductivity B p x = ∑ i : Fin d, Set.indicator (B i) (fun _ ↦ p.ofLp i) x := rfl

/-- On pairwise disjoint blocks `B`, `thermalBlockConductivity B p x = p.ofLp j` whenever `x ∈ B j`.
-/
theorem thermalBlockConductivity_of_mem {B : Fin d → Set (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Pairwise (Function.onFun Disjoint B)) (p : EuclideanSpace ℝ (Fin d))
    {j : Fin d} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ B j) :
    thermalBlockConductivity B p x = p.ofLp j := by
  rw [thermalBlockConductivity_def, Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hx _
  · intro i _ hij
    exact Set.indicator_of_notMem (fun hxi ↦ Set.disjoint_left.mp (hdisj hij) hxi hx) _
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Uniform ellipticity bounds `1 ≤ κ(p, x) ≤ 10` across `Ω ⊆ ⋃ i, B i` for `p ∈ [1, 10]^d`. -/
theorem thermalBlockConductivity_mem_Icc {B : Fin d → Set (EuclideanSpace ℝ (Fin 2))}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hdisj : Pairwise (Function.onFun Disjoint B))
    (hcov : Ω ⊆ ⋃ i : Fin d, B i) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ thermalBlockDomain d)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    1 ≤ thermalBlockConductivity B p x ∧ thermalBlockConductivity B p x ≤ 10 := by
  obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hcov hx)
  rw [thermalBlockConductivity_of_mem hdisj p hxj]
  exact (mem_thermalBlockDomain_iff.mp hp) j

/-- Affine Thermal Block stiffness matrix `A(p) = ∑ i : Fin d, p_i • A_block i`. -/
def thermalBlockMatrix (A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : Matrix (Fin N_h) (Fin N_h) ℝ :=
  affineMatrixSum (fun i q ↦ q.ofLp i) A_block p
/-- Defining formula for `thermalBlockMatrix`. -/
theorem thermalBlockMatrix_def (A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    thermalBlockMatrix A_block p = affineMatrixSum (fun i q ↦ q.ofLp i) A_block p := rfl

/-- Constant Thermal Block load vector `f(p) = f₀` corresponding to source `1` on `Ω`. -/
def thermalBlockLoad (f₀ : Fin N_h → ℝ) (_ : EuclideanSpace ℝ (Fin d)) : Fin N_h → ℝ := f₀
/-- Defining formula for `thermalBlockLoad`. -/
theorem thermalBlockLoad_def (f₀ : Fin N_h → ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    thermalBlockLoad f₀ p = f₀ := rfl
@[simp, grind =] theorem thermalBlockLoad_apply (f₀ : Fin N_h → ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    thermalBlockLoad f₀ p = f₀ := rfl

/-- Exact `HasAffineDecomposition` (`Q_a = d`, `Q_f = 1`) for the Thermal Block FEM system. -/
theorem hasAffineDecomposition_thermalBlock (A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ)
    (f₀ : Fin N_h → ℝ) :
    HasAffineDecomposition (thermalBlockDomain d) (thermalBlockMatrix A_block) (thermalBlockLoad f₀)
      (fun i q ↦ q.ofLp i) A_block
      (fun _ _ ↦ 1 : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ) (fun _ ↦ f₀) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ by ext k; simp [affineVecSum_apply]⟩

/-- At unit conductivities `(1, ..., 1)`, `thermalBlockMatrix` equals `∑ i, A_block i`. -/
@[simp, grind =] theorem thermalBlockMatrix_ones (A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ) :
    thermalBlockMatrix A_block (WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)) =
      ∑ i : Fin d, A_block i := by
  simp [thermalBlockMatrix_def, affineMatrixSum_def]

/-- Quadratic-form expansion of `thermalBlockMatrix`. -/
theorem qNormSq_thermalBlockMatrix (A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (v : Fin N_h → ℝ) :
    Matrix.qNormSq (thermalBlockMatrix A_block p) v =
      ∑ i : Fin d, p.ofLp i * Matrix.qNormSq (A_block i) v := by
  rw [Matrix.qNormSq_def, Matrix.qInner_def, thermalBlockMatrix_def, affineMatrixSum_def]
  have hmv : (∑ i : Fin d, p.ofLp i • A_block i) *ᵥ v =
      ∑ i : Fin d, p.ofLp i • (A_block i *ᵥ v) := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmv, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [dotProduct_smul, smul_eq_mul, ← Matrix.qInner_def, ← Matrix.qNormSq_def]

/-- Reference-sum quadratic form `qNormSq (∑ i, A_block i) v = ∑ i, qNormSq (A_block i) v`. -/
theorem qNormSq_sum_blocks (A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ) (v : Fin N_h → ℝ) :
    Matrix.qNormSq (∑ i : Fin d, A_block i) v = ∑ i : Fin d, Matrix.qNormSq (A_block i) v := by
  simpa using qNormSq_thermalBlockMatrix A_block (WithLp.toLp 2 fun _ ↦ 1) v

/-- **Uniform Thermal Block Rayleigh bounds**: when each `A_block i` is positive semidefinite and
`p ∈ thermalBlockDomain d`, `qNormSq` of `thermalBlockMatrix A_block p` is sandwiched between `1`
and `10` times `qNormSq (∑ i, A_block i) v`. -/
theorem qNormSq_thermalBlockMatrix_bounds {A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ}
    (hpsd : ∀ i : Fin d, (A_block i).PosSemidef) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ thermalBlockDomain d) (v : Fin N_h → ℝ) :
    Matrix.qNormSq (∑ i : Fin d, A_block i) v ≤ Matrix.qNormSq (thermalBlockMatrix A_block p) v ∧
      Matrix.qNormSq (thermalBlockMatrix A_block p) v ≤
        10 * Matrix.qNormSq (∑ i : Fin d, A_block i) v := by
  rw [qNormSq_sum_blocks, qNormSq_thermalBlockMatrix, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
  · nlinarith [Matrix.qNormSq_nonneg (hpsd i) v, ((mem_thermalBlockDomain_iff.mp hp) i).1]
  · nlinarith [Matrix.qNormSq_nonneg (hpsd i) v, ((mem_thermalBlockDomain_iff.mp hp) i).2]

/-- **SPD well-posedness of `thermalBlockMatrix`** across all `p ∈ thermalBlockDomain d`. -/
theorem posDef_thermalBlockMatrix {A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ}
    (hpsd : ∀ i : Fin d, (A_block i).PosSemidef)
    (hpd_sum : (∑ i : Fin d, A_block i).PosDef) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ thermalBlockDomain d) : (thermalBlockMatrix A_block p).PosDef := by
  have hsymm : (thermalBlockMatrix A_block p).IsHermitian := by
    change (thermalBlockMatrix A_block p)ᴴ = thermalBlockMatrix A_block p
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, thermalBlockMatrix_def, affineMatrixSum_def,
      Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (A_block i)ᵀ = A_block i := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using (hpsd i).1
    rw [Matrix.transpose_smul, hi]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hpos := Matrix.qNormSq_pos hpd_sum hv
  have hle := (qNormSq_thermalBlockMatrix_bounds hpsd hp v).1
  simpa only [Matrix.qNormSq_def, Matrix.qInner_def, star_trivial] using hpos.trans_le hle

/-- Invertibility `IsUnit (thermalBlockMatrix A_block p)` on `thermalBlockDomain d`. -/
theorem isUnit_thermalBlockMatrix {A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ}
    (hpsd : ∀ i : Fin d, (A_block i).PosSemidef)
    (hpd_sum : (∑ i : Fin d, A_block i).PosDef) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ thermalBlockDomain d) : IsUnit (thermalBlockMatrix A_block p) :=
  (posDef_thermalBlockMatrix hpsd hpd_sum hp).isUnit

/-- Exact full-order Thermal Block FEM solution `u_fe(p) = (thermalBlockMatrix A_block p)⁻¹ *ᵥ f₀`.
-/
noncomputable def thermalBlockSolution (A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ)
    (f₀ : Fin N_h → ℝ) (p : EuclideanSpace ℝ (Fin d)) : Fin N_h → ℝ :=
  (thermalBlockMatrix A_block p)⁻¹ *ᵥ f₀
/-- Defining formula for `thermalBlockSolution`. -/
theorem thermalBlockSolution_def (A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ)
    (f₀ : Fin N_h → ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    thermalBlockSolution A_block f₀ p = (thermalBlockMatrix A_block p)⁻¹ *ᵥ f₀ := rfl

/-- `thermalBlockSolution` satisfies `IsFeSolution` across `thermalBlockDomain d`. -/
theorem isFeSolution_thermalBlockSolution {A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ}
    (hpsd : ∀ i : Fin d, (A_block i).PosSemidef)
    (hpd_sum : (∑ i : Fin d, A_block i).PosDef) (f₀ : Fin N_h → ℝ) :
    IsFeSolution (thermalBlockMatrix A_block) (thermalBlockLoad f₀)
      (thermalBlockSolution A_block f₀) (thermalBlockDomain d) :=
  isFeSolution_inv_mulVec (thermalBlockLoad f₀) fun _ hp ↦ isUnit_thermalBlockMatrix hpsd hpd_sum hp

private lemma opNorm_thermalBlockMatrix_le (A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ thermalBlockDomain d) :
    ‖thermalBlockMatrix A_block p‖ ≤ ↑(10 * ∑ i : Fin d, ‖A_block i‖₊) := by
  rw [thermalBlockMatrix_def, affineMatrixSum_def]
  calc ‖∑ i : Fin d, p.ofLp i • A_block i‖
      ≤ ∑ i : Fin d, ‖p.ofLp i • A_block i‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, |p.ofLp i| * ‖A_block i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, 10 * ‖A_block i‖ := Finset.sum_le_sum fun i _ ↦ by
        obtain ⟨h1, h10⟩ := (mem_thermalBlockDomain_iff.mp hp) i
        rw [abs_of_nonneg (by linarith)]; exact mul_le_mul_of_nonneg_right h10 (norm_nonneg _)
    _ = ↑(10 * ∑ i : Fin d, ‖A_block i‖₊) := by push_cast [Finset.mul_sum]; rfl

private lemma lipschitz_thermalBlockMatrix (A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ) :
    LipschitzOnWith (∑ i : Fin d, ‖A_block i‖₊) (thermalBlockMatrix A_block)
      (thermalBlockDomain d) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro p _ q _
  rw [dist_eq_norm, thermalBlockMatrix_def, thermalBlockMatrix_def, affineMatrixSum_def,
    affineMatrixSum_def, ← Finset.sum_sub_distrib]
  calc ‖∑ i : Fin d, (p.ofLp i • A_block i - q.ofLp i • A_block i)‖
      ≤ ∑ i : Fin d, ‖(p.ofLp i - q.ofLp i) • A_block i‖ := by
        simpa only [sub_smul] using norm_sum_le _ _
    _ = ∑ i : Fin d, |p.ofLp i - q.ofLp i| * ‖A_block i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, dist p q * ‖A_block i‖ := Finset.sum_le_sum fun i _ ↦ by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) i
    _ = ↑(∑ i : Fin d, ‖A_block i‖₊) * dist p q := by
        push_cast [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Thermal Block Dual-Residual `IsGsmObjective` Theorem**: under PSD block matrices and a
coercive PD reference sum (`0 < α`), the Thermal Block squared residual error satisfies all 4 GSM
axioms on `thermalBlockDomain d`. -/
theorem isGsmObjective_thermalBlockResidual {A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ}
    (hpsd : ∀ i : Fin d, (A_block i).PosSemidef)
    (hpd_sum : (∑ i : Fin d, A_block i).PosDef) {α : ℝ≥0} (hα : 0 < α)
    (hcoer_sum : ∀ v : Fin N_h → ℝ, (α : ℝ) * dotProduct v v ≤ Matrix.qNormSq (∑ i, A_block i) v)
    (f₀ : Fin N_h → ℝ) :
    let M_A : ℝ≥0 := 10 * ∑ i : Fin d, ‖A_block i‖₊
    let M_f : ℝ≥0 := ‖WithLp.toLp 2 f₀‖₊
    let L_A : ℝ≥0 := ∑ i : Fin d, ‖A_block i‖₊
    Optimization.IsGsmObjective (thermalBlockDomain d)
      (rbResidualError (thermalBlockMatrix A_block) (thermalBlockLoad f₀)
        (thermalBlockSolution A_block f₀))
      (rbResidualLipConst α M_A (M_f / α) L_A ((0 + L_A * (M_f / α)) / α)) := by
  refine isGsmObjective_rbResidualError (fun _ hp ↦ posDef_thermalBlockMatrix hpsd hpd_sum hp)
    (isFeSolution_thermalBlockSolution hpsd hpd_sum f₀) hα
    (fun p hp v ↦ (hcoer_sum v).trans (by
      simpa only [Matrix.qNormSq_def, Matrix.qInner_def] using
        (qNormSq_thermalBlockMatrix_bounds hpsd hp v).1))
    (fun _ hp ↦ opNorm_thermalBlockMatrix_le A_block hp)
    (fun _ _ ↦ le_rfl) (lipschitz_thermalBlockMatrix A_block) ?_
  rw [lipschitzOnWith_iff_dist_le_mul]; intro _ _ _ _; simp

end ThermalBlockAssemblyAndRbm

section ThermalBlockPdmAndComparison

/-- **Joint PDM + RBM Instantiation on `thermalBlockDomain d`** (`1 ≤ d`,
`Numerical_examples.tex:34-65`): running `pdmDivisionSeq` from `thermalBlockCenter d` driven by the
Thermal Block `rbResidualError` produces valid `N`-point configurations in `thermalBlockDomain d`
with zero residual at all selected parameters, monotone worst-case `rbResidualLoss`, simplex /
boundary-polytope cell decomposition, `d + 1 ≤ (facets D).ncard ≤ 2 * d`, and `≤ d * N * (N + 1)`
cumulative sample evaluations. -/
theorem thermalBlock_pdm_rbm_instantiation {d N_h : ℕ} (hd : 1 ≤ d)
    {A_block : Fin d → Matrix (Fin N_h) (Fin N_h) ℝ}
    (hpsd : ∀ i : Fin d, (A_block i).PosSemidef)
    (hpd_sum : (∑ i : Fin d, A_block i).PosDef) {α : ℝ≥0} (hα : 0 < α)
    (hcoer_sum : ∀ v : Fin N_h → ℝ, (α : ℝ) * dotProduct v v ≤ Matrix.qNormSq (∑ i, A_block i) v)
    (f₀ : Fin N_h → ℝ) :
    let J_TB := rbResidualError (thermalBlockMatrix A_block) (thermalBlockLoad f₀)
      (thermalBlockSolution A_block f₀)
    let p₀ := thermalBlockCenter d
    let 𝒟 := Optimization.pdmDivisionSeq J_TB p₀ (thermalBlockDomain d)
    let D_sel := Optimization.pdmSelectedCell J_TB p₀ (thermalBlockDomain d)
    let γ := Optimization.pdmConfigSeq p₀ D_sel
    (∃ L_TB : ℝ≥0, Optimization.IsGsmObjective (thermalBlockDomain d) J_TB L_TB) ∧
      Optimization.IsPdmDivisionSeq (thermalBlockDomain d) p₀ 𝒟 D_sel ∧
      (𝒟 1).ncard = 2 * d ∧
      ∀ N ≥ 1,
        γ N ∈ Optimization.configSpaceN (thermalBlockDomain d) N ∧
        (∀ p ∈ γ N, J_TB p (γ N) = 0) ∧
        rbResidualLoss (thermalBlockDomain d) (thermalBlockMatrix A_block) (thermalBlockLoad f₀)
            (thermalBlockSolution A_block f₀) (γ (N + 1)) ≤
          rbResidualLoss (thermalBlockDomain d) (thermalBlockMatrix A_block) (thermalBlockLoad f₀)
            (thermalBlockSolution A_block f₀) (γ N) ∧
        (∃ 𝒮 ℬ : Set (Set (EuclideanSpace ℝ (Fin d))),
          𝒟 N = 𝒮 ∪ ℬ ∧ (∀ σ ∈ 𝒮, Convex.IsSimplex σ) ∧
            ℬ ⊆ Convex.boundaryPolytopes (thermalBlockDomain d)) ∧
        (∀ D ∈ 𝒟 N, d + 1 ≤ (Convex.facets D).ncard ∧ (Convex.facets D).ncard ≤ 2 * d) ∧
        (𝒟 N).ncard ≤ 2 * d + (N - 1) * (2 * d - 1) ∧
        ∑ k ∈ Finset.Icc 1 N, (𝒟 k).ncard ≤ d * N * (N + 1) := by
  intro J_TB p₀ 𝒟 D_sel γ
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let hobj := isGsmObjective_thermalBlockResidual hpsd hpd_sum hα hcoer_sum f₀
  have hP := isPolytope_thermalBlockDomain d
  have hseq : Optimization.IsPdmDivisionSeq (thermalBlockDomain d) p₀ 𝒟 D_sel :=
    Optimization.isPdmDivisionSeq_pdmDivisionSeq J_TB hP (thermalBlockCenter_mem_interior d)
  refine ⟨⟨_, hobj⟩, hseq, Optimization.ncard_pdmDivision_one_euclideanBox hseq, fun N hN ↦ ?_⟩
  have hcfgN := hseq.pdmConfigSeq_mem_configSpaceN hP hN
  have hcfgN1 := hseq.pdmConfigSeq_mem_configSpaceN hP (by omega : 1 ≤ N + 1)
  refine ⟨hcfgN, fun p hp ↦ hobj.vanish_mem (γ N)
      (Optimization.mem_configSpaceN_iff.mp hcfgN).1 p hp, ?_,
    Optimization.main_theorem_polytope_division hd hseq hN,
    fun D hD ↦ ⟨ncard_facets_ge_dim_add_one_euclideanBox hd hseq hN hD,
      Optimization.ncard_facets_le_two_mul_dim hd hseq hN hD⟩,
    (Optimization.ncard_pdmDivision_le_linear_euclideanBox hd hseq hN).1,
    Optimization.sum_ncard_pdmDivision_le_euclideanBox hd hseq N⟩
  rw [rbResidualLoss_def, rbResidualLoss_def]
  exact @Optimization.maxLoss_antitone_of_isCompact _ _ _ _ _ hobj
    (isCompact_thermalBlockDomain d) (thermalBlockDomain_nonempty d) _ _
    (Optimization.mem_configSpaceN_iff.mp hcfgN1).1
    (Optimization.pdmConfigSeq_mono p₀ D_sel hN (Nat.le_succ N))

/-- **Section 5.1 Fourteen-Parameter Sample-Scaling Comparison** (`d = 14`,
`Numerical_examples.tex:34-65`): a 2-point-per-coordinate GSM grid has `2 ^ 14 = 16,384` samples per
step (`16,384 * N` over `N` steps), whereas PDM on `thermalBlockDomain 14` starts with `28` cells,
has `≤ 27 * N + 1` cells at step `N ≥ 1`, and evaluates `≤ 14 * N * (N + 1)` cumulative samples —
strictly below a **single** GSM step (`16,384`) for `1 ≤ N ≤ 33`, and strictly below `16,384 * N`
for `1 ≤ N ≤ 1,169`. -/
theorem thermalBlock_fourteen_sample_comparison
    {p₀ : EuclideanSpace ℝ (Fin 14)} {𝒟 : ℕ → Set (Set (EuclideanSpace ℝ (Fin 14)))}
    {D_sel : ℕ → Set (EuclideanSpace ℝ (Fin 14))}
    (hseq : Optimization.IsPdmDivisionSeq (thermalBlockDomain 14) p₀ 𝒟 D_sel) :
    (Optimization.euclideanGridSamples 14 ({1, 10} : Finset ℝ)).card = 16384 ∧
      Optimization.euclideanGridSamples 14 ({1, 10} : Finset ℝ) ∈
        Optimization.configSpaceN (thermalBlockDomain 14) 16384 ∧
      (𝒟 1).ncard = 28 ∧
      (∀ N ≥ 1, (𝒟 N).ncard ≤ 27 * N + 1 ∧
        ∑ k ∈ Finset.Icc 1 N, (𝒟 k).ncard ≤ 14 * N * (N + 1)) ∧
      (∀ N, 1 ≤ N → N ≤ 33 → ∑ k ∈ Finset.Icc 1 N, (𝒟 k).ncard < 16384) ∧
      (∀ N, 1 ≤ N → N ≤ 1169 → ∑ k ∈ Finset.Icc 1 N, (𝒟 k).ncard < 16384 * N) := by
  have hcard2 : (({1, 10} : Finset ℝ)).card = 2 := Finset.card_pair (by norm_num)
  have hgrid_card : (Optimization.euclideanGridSamples 14 ({1, 10} : Finset ℝ)).card = 16384 := by
    rw [Optimization.card_euclideanGridSamples, hcard2]; norm_num
  have hgrid_cfg : Optimization.euclideanGridSamples 14 ({1, 10} : Finset ℝ) ∈
      Optimization.configSpaceN (thermalBlockDomain 14) 16384 := by
    have hsub : (({1, 10} : Finset ℝ) : Set ℝ) ⊆ Set.Icc (1 : ℝ) 10 := by
      intro x hx; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx10
      · norm_num
      · rw [Finset.mem_singleton.mp hx10]; norm_num
    have hmem := Optimization.euclideanGridSamples_mem_configSpaceN (d := 14) hsub
    have hdom : {x : EuclideanSpace ℝ (Fin 14) | ∀ i : Fin 14, x i ∈ Set.Icc (1 : ℝ) 10} =
        thermalBlockDomain 14 := by ext x; simp [Set.mem_Icc]
    rwa [hdom, hcard2] at hmem
  have h14 : (1 : ℕ) ≤ 14 := by decide
  refine ⟨hgrid_card, hgrid_cfg,
    by simpa using Optimization.ncard_pdmDivision_one_euclideanBox hseq, fun N hN ↦ ?_,
    fun N _ hN33 ↦ ?_, fun N hN1 hN1169 ↦ ?_⟩
  · have hlin := (Optimization.ncard_pdmDivision_le_linear_euclideanBox h14 hseq hN).1
    exact ⟨by omega, Optimization.sum_ncard_pdmDivision_le_euclideanBox h14 hseq N⟩
  · have hsum := Optimization.sum_ncard_pdmDivision_le_euclideanBox h14 hseq N
    have h33 : 14 * N * (N + 1) ≤ 14 * 33 * 34 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 14 hN33) (by omega)
    omega
  · have hsum := Optimization.sum_ncard_pdmDivision_le_euclideanBox h14 hseq N
    have hlt : 14 * (N + 1) < 16384 := by omega
    have hmul : 14 * N * (N + 1) < 16384 * N := by
      calc 14 * N * (N + 1) = 14 * (N + 1) * N := by ring
        _ < 16384 * N := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    exact hsum.trans_lt hmul

/-- Concrete 2-DOF PSD block family on `Fin d` (`d ≥ 2`) summing to the `2 × 2` identity matrix. -/
def thermalBlockDiagBlocks (d : ℕ) (i : Fin d) : Matrix (Fin 2) (Fin 2) ℝ :=
  if i.val = 0 then Matrix.diagonal ![1, 0]
  else if i.val = 1 then Matrix.diagonal ![0, 1]
  else 0
/-- Defining formula for `thermalBlockDiagBlocks`. -/
theorem thermalBlockDiagBlocks_def (d : ℕ) (i : Fin d) :
    thermalBlockDiagBlocks d i =
      if i.val = 0 then Matrix.diagonal ![1, 0]
      else if i.val = 1 then Matrix.diagonal ![0, 1] else 0 := rfl

private lemma posSemidef_thermalBlockDiagBlocks (d : ℕ) (i : Fin d) :
    (thermalBlockDiagBlocks d i).PosSemidef := by
  rw [thermalBlockDiagBlocks_def]; split_ifs
  · exact Matrix.PosSemidef.diagonal fun j ↦ by fin_cases j <;> norm_num
  · exact Matrix.PosSemidef.diagonal fun j ↦ by fin_cases j <;> norm_num
  · exact Matrix.PosSemidef.zero

private lemma sum_thermalBlockDiagBlocks_eq_one {d : ℕ} (hd : 2 ≤ d) :
    ∑ i : Fin d, thermalBlockDiagBlocks d i = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hne01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  have hsum : ∑ i : Fin d, thermalBlockDiagBlocks d i =
      thermalBlockDiagBlocks d i₀ + thermalBlockDiagBlocks d i₁ := by
    rw [← Finset.sum_pair hne01]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hj0 : j.val ≠ 0 := fun h ↦ hj (by simp [Fin.ext_iff, i₀, h])
    have hj1 : j.val ≠ 1 := fun h ↦ hj (by simp [Fin.ext_iff, i₁, h])
    simp [thermalBlockDiagBlocks_def, hj0, hj1]
  rw [hsum]; ext r c; fin_cases r <;> fin_cases c <;> simp [thermalBlockDiagBlocks_def, i₀, i₁]

/-- **Concrete `[Nontrivial]` `d = 6` and `d = 14` Thermal Block Witness**: simultaneously verifies
all hypotheses of `thermalBlock_pdm_rbm_instantiation` on `thermalBlockDomain 6` and
`thermalBlockDomain 14`, together with PDM step-error oscillation. -/
theorem thermalBlock_concrete_witness_six_and_fourteen :
    Nontrivial (Fin 2) ∧
      (∀ i : Fin 6, (thermalBlockDiagBlocks 6 i).PosSemidef) ∧
      (∑ i : Fin 6, thermalBlockDiagBlocks 6 i).PosDef ∧
      (∀ i : Fin 14, (thermalBlockDiagBlocks 14 i).PosSemidef) ∧
      (∑ i : Fin 14, thermalBlockDiagBlocks 14 i).PosDef ∧
      (∃ L₆ : ℝ≥0, Optimization.IsGsmObjective (thermalBlockDomain 6)
        (rbResidualError (thermalBlockMatrix (thermalBlockDiagBlocks 6))
          (thermalBlockLoad ![1, 1]) (thermalBlockSolution (thermalBlockDiagBlocks 6) ![1, 1]))
        L₆) ∧
      (∃ L₁₄ : ℝ≥0, Optimization.IsGsmObjective (thermalBlockDomain 14)
        (rbResidualError (thermalBlockMatrix (thermalBlockDiagBlocks 14))
          (thermalBlockLoad ![1, 1]) (thermalBlockSolution (thermalBlockDiagBlocks 14) ![1, 1]))
        L₁₄) ∧
      (let P₁ := Convex.euclideanBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ 1)
       let p₀ := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)
       let D_sel := Optimization.pdmSelectedCell Optimization.pdmOscObjective p₀ P₁
       let γ := Optimization.pdmConfigSeq p₀ D_sel
       Optimization.pdmOscObjective (Convex.vertexBarycenter (D_sel 1)) (γ 1) <
         Optimization.pdmOscObjective (Convex.vertexBarycenter (D_sel 2)) (γ 2)) := by
  have hpd6 : (∑ i : Fin 6, thermalBlockDiagBlocks 6 i).PosDef := by
    rw [sum_thermalBlockDiagBlocks_eq_one (by decide)]; exact Matrix.PosDef.one
  have hpd14 : (∑ i : Fin 14, thermalBlockDiagBlocks 14 i).PosDef := by
    rw [sum_thermalBlockDiagBlocks_eq_one (by decide)]; exact Matrix.PosDef.one
  have hcoer6 : ∀ v : Fin 2 → ℝ, ((1 : ℝ≥0) : ℝ) * dotProduct v v ≤
      Matrix.qNormSq (∑ i : Fin 6, thermalBlockDiagBlocks 6 i) v := fun v ↦ by
    rw [sum_thermalBlockDiagBlocks_eq_one (by decide), Matrix.qNormSq_one]; simp
  have hcoer14 : ∀ v : Fin 2 → ℝ, ((1 : ℝ≥0) : ℝ) * dotProduct v v ≤
      Matrix.qNormSq (∑ i : Fin 14, thermalBlockDiagBlocks 14 i) v := fun v ↦ by
    rw [sum_thermalBlockDiagBlocks_eq_one (by decide), Matrix.qNormSq_one]; simp
  exact ⟨inferInstance, posSemidef_thermalBlockDiagBlocks 6, hpd6,
    posSemidef_thermalBlockDiagBlocks 14, hpd14,
    ⟨_, isGsmObjective_thermalBlockResidual (posSemidef_thermalBlockDiagBlocks 6) hpd6
      zero_lt_one hcoer6 ![1, 1]⟩,
    ⟨_, isGsmObjective_thermalBlockResidual (posSemidef_thermalBlockDiagBlocks 14) hpd14
      zero_lt_one hcoer14 ![1, 1]⟩,
    Optimization.exists_pdm_oscillation_and_run_witnesses.2.2.2.2.1⟩

end ThermalBlockPdmAndComparison

/-! ### 3. Section 5.2 — Correlated Bivariate Gaussian Heat Source on `P ⊂ ℝ^5` -/

section GaussianHeatDomainAndPdm

/-- Lower bounds `(-1, -1, 1, 1, -4/5)` of the 5D Gaussian heat source parameter box. -/
noncomputable def gaussianHeatLower : Fin 5 → ℝ := ![-1, -1, 1, 1, -(4 / 5 : ℝ)]
/-- Defining formula for `gaussianHeatLower`. -/
theorem gaussianHeatLower_def : gaussianHeatLower = ![-1, -1, 1, 1, -(4 / 5 : ℝ)] := rfl

/-- Upper bounds `(1, 1, 3, 3, 4/5)` of the 5D Gaussian heat source parameter box. -/
noncomputable def gaussianHeatUpper : Fin 5 → ℝ := ![1, 1, 3, 3, (4 / 5 : ℝ)]
/-- Defining formula for `gaussianHeatUpper`. -/
theorem gaussianHeatUpper_def : gaussianHeatUpper = ![1, 1, 3, 3, (4 / 5 : ℝ)] := rfl

/-- The 5D Gaussian heat source parameter hyperrectangle
`P = [-1, 1]^2 × [1, 3]^2 × [-4/5, 4/5] ⊂ EuclideanSpace ℝ (Fin 5)` (`Numerical_examples.tex:73`).
-/
noncomputable def gaussianHeatDomain : Set (EuclideanSpace ℝ (Fin 5)) :=
  Convex.euclideanBox gaussianHeatLower gaussianHeatUpper
/-- Defining formula for `gaussianHeatDomain`. -/
theorem gaussianHeatDomain_def :
    gaussianHeatDomain = Convex.euclideanBox gaussianHeatLower gaussianHeatUpper := rfl
@[simp, grind =] theorem mem_gaussianHeatDomain_iff {p : EuclideanSpace ℝ (Fin 5)} :
    p ∈ gaussianHeatDomain ↔
      ∀ i : Fin 5, gaussianHeatLower i ≤ p.ofLp i ∧ p.ofLp i ≤ gaussianHeatUpper i := by
  rw [gaussianHeatDomain_def, Convex.mem_euclideanBox_iff]

/-- Strict coordinate inequalities `gaussianHeatLower i < gaussianHeatUpper i` for all `i : Fin 5`.
-/
theorem gaussianHeatLower_lt_upper (i : Fin 5) : gaussianHeatLower i < gaussianHeatUpper i := by
  fin_cases i <;> norm_num [gaussianHeatLower_def, gaussianHeatUpper_def]

/-- `gaussianHeatDomain` is a convex polytope. -/
theorem isPolytope_gaussianHeatDomain : Convex.IsPolytope gaussianHeatDomain :=
  Convex.isPolytope_euclideanBox _ _

/-- `gaussianHeatDomain` is compact. -/
theorem isCompact_gaussianHeatDomain : IsCompact gaussianHeatDomain :=
  isPolytope_gaussianHeatDomain.isCompact

/-- Canonical center `(0, 0, 2, 2, 0)` of `gaussianHeatDomain`. -/
noncomputable def gaussianHeatCenter : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 2, 2, 0]
/-- Defining formula for `gaussianHeatCenter`. -/
theorem gaussianHeatCenter_def : gaussianHeatCenter = WithLp.toLp 2 ![0, 0, 2, 2, 0] := rfl

/-- `gaussianHeatCenter` belongs to `interior gaussianHeatDomain`. -/
theorem gaussianHeatCenter_mem_interior : gaussianHeatCenter ∈ interior gaussianHeatDomain := by
  rw [gaussianHeatDomain_def, Convex.interior_euclideanBox]; intro i
  fin_cases i <;>
    simp [gaussianHeatCenter_def, gaussianHeatLower_def, gaussianHeatUpper_def] <;> norm_num

/-- `gaussianHeatDomain` is nonempty. -/
theorem gaussianHeatDomain_nonempty : gaussianHeatDomain.Nonempty :=
  ⟨gaussianHeatCenter, interior_subset gaussianHeatCenter_mem_interior⟩

/-- `gaussianHeatDomain` has `10` facets. -/
@[simp, grind =] theorem ncard_facets_gaussianHeatDomain :
    (Convex.facets gaussianHeatDomain).ncard = 10 :=
  Convex.ncard_facets_euclideanBox gaussianHeatLower_lt_upper

/-- **5D Gaussian Heat Source PDM Decomposition and Sample-Scaling Theorem**
(`Numerical_examples.tex:108-115`): along any `IsPdmDivisionSeq` on `gaussianHeatDomain`,
`(𝒟 1).ncard = 10`, every cell at step `N ≥ 1` decomposes into simplices and boundary polytopes with
`6 ≤ (facets D).ncard ≤ 10`, `(𝒟 N).ncard ≤ 9 * N + 1`, `(𝒟 N).ncard + 5 ≤ (𝒟 (N + 1)).ncard`, and
for every `K ≥ 2` (such as `K = 183` with `(𝒟 K).ncard = 481`), PDM evaluates **strictly fewer**
total samples `∑ k ∈ Icc 1 K, (𝒟 k).ncard` than `K * (𝒟 K).ncard`. -/
theorem gaussianHeat_pdm_scaling {p₀ : EuclideanSpace ℝ (Fin 5)}
    {𝒟 : ℕ → Set (Set (EuclideanSpace ℝ (Fin 5)))}
    {D_sel : ℕ → Set (EuclideanSpace ℝ (Fin 5))}
    (hseq : Optimization.IsPdmDivisionSeq gaussianHeatDomain p₀ 𝒟 D_sel) :
    (𝒟 1).ncard = 10 ∧
      (∀ N ≥ 1,
        (∃ 𝒮 ℬ : Set (Set (EuclideanSpace ℝ (Fin 5))),
          𝒟 N = 𝒮 ∪ ℬ ∧ (∀ σ ∈ 𝒮, Convex.IsSimplex σ) ∧
            ℬ ⊆ Convex.boundaryPolytopes gaussianHeatDomain) ∧
        (∀ D ∈ 𝒟 N, 6 ≤ (Convex.facets D).ncard ∧ (Convex.facets D).ncard ≤ 10) ∧
        (𝒟 N).ncard ≤ 9 * N + 1 ∧
        (𝒟 N).ncard + 5 ≤ (𝒟 (N + 1)).ncard) ∧
      (∀ K ≥ 2, ∑ k ∈ Finset.Icc 1 K, (𝒟 k).ncard < K * (𝒟 K).ncard) := by
  have h5 : (1 : ℕ) ≤ 5 := by decide
  refine ⟨by simpa using Optimization.ncard_pdmDivision_one_euclideanBox hseq, fun N hN ↦ ?_,
    fun K hK ↦ sum_ncard_pdmDivision_lt_mul_final_euclideanBox h5 hseq hK⟩
  have hlin := (Optimization.ncard_pdmDivision_le_linear_euclideanBox h5 hseq hN).1
  exact ⟨Optimization.main_theorem_polytope_division h5 hseq hN,
    fun D hD ↦ ⟨ncard_facets_ge_dim_add_one_euclideanBox h5 hseq hN hD,
      Optimization.ncard_facets_le_two_mul_dim h5 hseq hN hD⟩,
    by omega, ncard_pdmDivision_add_dim_le_succ_euclideanBox h5 hseq hN⟩

end GaussianHeatDomainAndPdm

section GaussianHeatFunction

/-- Bivariate Gaussian normalization factor `N(p) = (2 π σ₁ σ₂ √(1 - ρ²))⁻¹`
(`Numerical_examples.tex:85`). -/
noncomputable def gaussianNormFactor (p : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (2 * Real.pi * p.ofLp 2 * p.ofLp 3 * Real.sqrt (1 - (p.ofLp 4) ^ 2))⁻¹
/-- Defining formula for `gaussianNormFactor`. -/
theorem gaussianNormFactor_def (p : EuclideanSpace ℝ (Fin 5)) :
    gaussianNormFactor p =
      (2 * Real.pi * p.ofLp 2 * p.ofLp 3 * Real.sqrt (1 - (p.ofLp 4) ^ 2))⁻¹ := rfl

/-- Correlated bivariate Gaussian heat source `g(x, p)` on `ℝ^2 × ℝ^5`
(`Numerical_examples.tex:81`). -/
noncomputable def gaussianHeatSource (x : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  gaussianNormFactor p * Real.exp
    (-(1 / (2 * (1 - (p.ofLp 4) ^ 2))) *
      (((x.ofLp 0 - p.ofLp 0) / p.ofLp 2) ^ 2 -
        2 * p.ofLp 4 * ((x.ofLp 0 - p.ofLp 0) / p.ofLp 2) *
          ((x.ofLp 1 - p.ofLp 1) / p.ofLp 3) +
        ((x.ofLp 1 - p.ofLp 1) / p.ofLp 3) ^ 2))
/-- Defining formula for `gaussianHeatSource`. -/
theorem gaussianHeatSource_def (x : EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 5)) :
    gaussianHeatSource x p =
      gaussianNormFactor p * Real.exp
        (-(1 / (2 * (1 - (p.ofLp 4) ^ 2))) *
          (((x.ofLp 0 - p.ofLp 0) / p.ofLp 2) ^ 2 -
            2 * p.ofLp 4 * ((x.ofLp 0 - p.ofLp 0) / p.ofLp 2) *
              ((x.ofLp 1 - p.ofLp 1) / p.ofLp 3) +
            ((x.ofLp 1 - p.ofLp 1) / p.ofLp 3) ^ 2)) := rfl

/-- **Explicit totalized-value guards on `gaussianHeatDomain`**: every denominator and square-root
argument in `gaussianNormFactor p` and `gaussianHeatSource x p` is strictly bounded away from `0`.
-/
theorem gaussianHeatDomain_denom_guards {p : EuclideanSpace ℝ (Fin 5)}
    (hp : p ∈ gaussianHeatDomain) :
    1 ≤ p.ofLp 2 ∧ 1 ≤ p.ofLp 3 ∧
      9 / 25 ≤ 1 - (p.ofLp 4) ^ 2 ∧
      3 / 5 ≤ Real.sqrt (1 - (p.ofLp 4) ^ 2) ∧
      0 < 2 * Real.pi * p.ofLp 2 * p.ofLp 3 * Real.sqrt (1 - (p.ofLp 4) ^ 2) := by
  have hp2 := (mem_gaussianHeatDomain_iff.mp hp) 2
  have hp3 := (mem_gaussianHeatDomain_iff.mp hp) 3
  have hp4 := (mem_gaussianHeatDomain_iff.mp hp) 4
  simp only [gaussianHeatLower_def, gaussianHeatUpper_def, Matrix.cons_val] at hp2 hp3 hp4
  have h1m : 9 / 25 ≤ 1 - (p.ofLp 4) ^ 2 := by nlinarith [hp4.1, hp4.2]
  have hsqrt : 3 / 5 ≤ Real.sqrt (1 - (p.ofLp 4) ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2p : 0 < p.ofLp 2 := by linarith [hp2.1]
  have h3p : 0 < p.ofLp 3 := by linarith [hp3.1]
  have hsp : 0 < Real.sqrt (1 - (p.ofLp 4) ^ 2) := by linarith
  exact ⟨hp2.1, hp3.1, h1m, hsqrt, by positivity⟩

/-- Strict positivity and sharp `5 / (6 * π)` upper bound for `gaussianNormFactor` on
`gaussianHeatDomain`. -/
theorem gaussianNormFactor_le_five_div_six_pi {p : EuclideanSpace ℝ (Fin 5)}
    (hp : p ∈ gaussianHeatDomain) :
    0 < gaussianNormFactor p ∧ gaussianNormFactor p ≤ 5 / (6 * Real.pi) := by
  obtain ⟨h2, h3, _, hsqrt, hden_pos⟩ := gaussianHeatDomain_denom_guards hp
  rw [gaussianNormFactor_def]; refine ⟨inv_pos.mpr hden_pos, ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlow : (6 * Real.pi) / 5 ≤
      2 * Real.pi * p.ofLp 2 * p.ofLp 3 * Real.sqrt (1 - (p.ofLp 4) ^ 2) := by
    have hmul1 : 1 ≤ p.ofLp 2 * p.ofLp 3 := by nlinarith
    have hmul2 : 3 / 5 ≤ p.ofLp 2 * p.ofLp 3 * Real.sqrt (1 - (p.ofLp 4) ^ 2) := by nlinarith
    calc (6 * Real.pi) / 5 = (2 * Real.pi) * (3 / 5) := by ring
      _ ≤ (2 * Real.pi) * (p.ofLp 2 * p.ofLp 3 * Real.sqrt (1 - (p.ofLp 4) ^ 2)) :=
          mul_le_mul_of_nonneg_left hmul2 (by positivity)
      _ = 2 * Real.pi * p.ofLp 2 * p.ofLp 3 * Real.sqrt (1 - (p.ofLp 4) ^ 2) := by ring
  calc (2 * Real.pi * p.ofLp 2 * p.ofLp 3 * Real.sqrt (1 - (p.ofLp 4) ^ 2))⁻¹
      ≤ ((6 * Real.pi) / 5)⁻¹ := inv_anti₀ (by positivity) hlow
    _ = 5 / (6 * Real.pi) := by rw [inv_div]

private lemma gaussianQuadratic_nonneg_and_eq_zero_iff {x : EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 5)} (hp : p ∈ gaussianHeatDomain) :
    let a := (x.ofLp 0 - p.ofLp 0) / p.ofLp 2
    let b := (x.ofLp 1 - p.ofLp 1) / p.ofLp 3
    let q := a ^ 2 - 2 * p.ofLp 4 * a * b + b ^ 2
    0 ≤ q ∧ (q = 0 ↔ x.ofLp 0 = p.ofLp 0 ∧ x.ofLp 1 = p.ofLp 1) := by
  intro a b q
  obtain ⟨h2, h3, h1m, _, _⟩ := gaussianHeatDomain_denom_guards hp
  have hsq : q = (a - p.ofLp 4 * b) ^ 2 + (1 - (p.ofLp 4) ^ 2) * b ^ 2 := by dsimp [q]; ring
  have hnn : 0 ≤ q := by rw [hsq]; nlinarith [sq_nonneg (a - p.ofLp 4 * b), sq_nonneg b]
  refine ⟨hnn, ⟨fun hq0 ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ?_⟩⟩
  · rw [hsq] at hq0
    have hb0 : b = 0 := by
      by_contra hbne; have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hbne
      nlinarith [sq_nonneg (a - p.ofLp 4 * b)]
    have ha0 : a = 0 := by rw [hb0] at hq0; exact sq_eq_zero_iff.mp (by linarith)
    exact ⟨sub_eq_zero.mp ((div_eq_zero_iff.mp ha0).resolve_right (by linarith)),
      sub_eq_zero.mp ((div_eq_zero_iff.mp hb0).resolve_right (by linarith))⟩
  · dsimp [q, a, b]; rw [hx0, hx1]; ring

/-- Strict positivity `0 < gaussianHeatSource x p` for all `x ∈ ℝ^2` and `p ∈ gaussianHeatDomain`.
-/
theorem gaussianHeatSource_pos (x : EuclideanSpace ℝ (Fin 2)) {p : EuclideanSpace ℝ (Fin 5)}
    (hp : p ∈ gaussianHeatDomain) : 0 < gaussianHeatSource x p := by
  rw [gaussianHeatSource_def]
  exact mul_pos (gaussianNormFactor_le_five_div_six_pi hp).1 (Real.exp_pos _)

/-- Upper bound `gaussianHeatSource x p ≤ gaussianNormFactor p` for all `x ∈ ℝ^2` and
`p ∈ gaussianHeatDomain`. -/
theorem gaussianHeatSource_le_normFactor (x : EuclideanSpace ℝ (Fin 2))
    {p : EuclideanSpace ℝ (Fin 5)} (hp : p ∈ gaussianHeatDomain) :
    gaussianHeatSource x p ≤ gaussianNormFactor p := by
  obtain ⟨_, _, h1m, _, _⟩ := gaussianHeatDomain_denom_guards hp
  have hq := (gaussianQuadratic_nonneg_and_eq_zero_iff (x := x) hp).1
  have hexp_arg : -(1 / (2 * (1 - (p.ofLp 4) ^ 2))) *
      (((x.ofLp 0 - p.ofLp 0) / p.ofLp 2) ^ 2 -
        2 * p.ofLp 4 * ((x.ofLp 0 - p.ofLp 0) / p.ofLp 2) *
          ((x.ofLp 1 - p.ofLp 1) / p.ofLp 3) +
        ((x.ofLp 1 - p.ofLp 1) / p.ofLp 3) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg zero_le_one (by linarith))) hq
  rw [gaussianHeatSource_def]
  exact mul_le_of_le_one_right (gaussianNormFactor_le_five_div_six_pi hp).1.le
    (Real.exp_le_one_iff.mpr hexp_arg)

/-- **Unique global spatial maximum characterization**: for `p ∈ gaussianHeatDomain`,
`gaussianHeatSource x p = gaussianNormFactor p` iff `x = (μ₁, μ₂)`. -/
theorem gaussianHeatSource_eq_normFactor_iff {x : EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 5)} (hp : p ∈ gaussianHeatDomain) :
    gaussianHeatSource x p = gaussianNormFactor p ↔
      x.ofLp 0 = p.ofLp 0 ∧ x.ofLp 1 = p.ofLp 1 := by
  obtain ⟨_, _, h1m, _, _⟩ := gaussianHeatDomain_denom_guards hp
  have hNpos := (gaussianNormFactor_le_five_div_six_pi hp).1
  have hfac_ne : -(1 / (2 * (1 - (p.ofLp 4) ^ 2))) ≠ 0 :=
    neg_ne_zero.mpr (one_div_ne_zero (by linarith))
  rw [gaussianHeatSource_def, mul_eq_left₀ hNpos.ne', Real.exp_eq_one_iff,
    mul_eq_zero, or_iff_right hfac_ne]
  exact (gaussianQuadratic_nonneg_and_eq_zero_iff (x := x) hp).2

/-- Peak evaluation `gaussianHeatSource (μ₁, μ₂) p = gaussianNormFactor p` on `gaussianHeatDomain`.
-/
@[simp, grind =] theorem gaussianHeatSource_at_mean {p : EuclideanSpace ℝ (Fin 5)}
    (hp : p ∈ gaussianHeatDomain) :
    gaussianHeatSource (WithLp.toLp 2 ![p.ofLp 0, p.ofLp 1]) p = gaussianNormFactor p :=
  (gaussianHeatSource_eq_normFactor_iff hp).mpr ⟨rfl, rfl⟩

/-- Joint continuity of `(x, p) ↦ gaussianHeatSource x p` on `Set.univ ×ˢ gaussianHeatDomain`. -/
theorem continuousOn_gaussianHeatSource :
    ContinuousOn
      (fun xp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 5) ↦
        gaussianHeatSource xp.1 xp.2)
      (Set.univ ×ˢ gaussianHeatDomain) := by
  set S : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 5)) :=
    Set.univ ×ˢ gaussianHeatDomain
  have cx : ∀ j : Fin 2, ContinuousOn
      (fun xp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 5) ↦ xp.1.ofLp j) S := fun j ↦
    ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)).continuousOn
  have cp : ∀ i : Fin 5, ContinuousOn
      (fun xp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 5) ↦ xp.2.ofLp i) S := fun i ↦
    ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).continuousOn
  have hnorm : ContinuousOn
      (fun xp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 5) ↦
        gaussianNormFactor xp.2) S := by
    have hden : ContinuousOn
        (fun xp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 5) ↦
          2 * Real.pi * xp.2.ofLp 2 * xp.2.ofLp 3 * Real.sqrt (1 - (xp.2.ofLp 4) ^ 2)) S :=
      (((continuousOn_const.mul (cp 2)).mul (cp 3)).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub ((cp 4).pow 2))))
    exact hden.inv₀ fun xp hxp ↦ (gaussianHeatDomain_denom_guards hxp.2).2.2.2.2.ne'
  have ha : ContinuousOn
      (fun xp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 5) ↦
        (xp.1.ofLp 0 - xp.2.ofLp 0) / xp.2.ofLp 2) S :=
    ((cx 0).sub (cp 0)).div (cp 2) fun xp hxp ↦
      by linarith [(gaussianHeatDomain_denom_guards hxp.2).1]
  have hb : ContinuousOn
      (fun xp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 5) ↦
        (xp.1.ofLp 1 - xp.2.ofLp 1) / xp.2.ofLp 3) S :=
    ((cx 1).sub (cp 1)).div (cp 3) fun xp hxp ↦
      by linarith [(gaussianHeatDomain_denom_guards hxp.2).2.1]
  have hden2 : ContinuousOn
      (fun xp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 5) ↦
        2 * (1 - (xp.2.ofLp 4) ^ 2)) S :=
    continuousOn_const.mul (continuousOn_const.sub ((cp 4).pow 2))
  have hpre : ContinuousOn
      (fun xp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 5) ↦
        -(1 / (2 * (1 - (xp.2.ofLp 4) ^ 2)))) S :=
    (continuousOn_const.div hden2
      fun xp hxp ↦ by linarith [(gaussianHeatDomain_denom_guards hxp.2).2.2.1]).neg
  have hquad : ContinuousOn
      (fun xp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 5) ↦
        ((xp.1.ofLp 0 - xp.2.ofLp 0) / xp.2.ofLp 2) ^ 2 -
          2 * xp.2.ofLp 4 * ((xp.1.ofLp 0 - xp.2.ofLp 0) / xp.2.ofLp 2) *
            ((xp.1.ofLp 1 - xp.2.ofLp 1) / xp.2.ofLp 3) +
          ((xp.1.ofLp 1 - xp.2.ofLp 1) / xp.2.ofLp 3) ^ 2) S :=
    ((ha.pow 2).sub (((continuousOn_const.mul (cp 4)).mul ha).mul hb)).add (hb.pow 2)
  exact hnorm.mul (Real.continuous_exp.comp_continuousOn (hpre.mul hquad))

/-- Continuity of `quadratureSnapshot gaussianHeatSource X` on `gaussianHeatDomain` for any spatial
quadrature nodes `X`. -/
theorem continuousOn_quadratureSnapshot_gaussianHeatSource {N_q : ℕ}
    (X : Fin N_q → EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (quadratureSnapshot gaussianHeatSource X) gaussianHeatDomain := by
  rw [continuousOn_pi]; intro k
  exact continuousOn_gaussianHeatSource.comp
    (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨trivial, hp⟩

end GaussianHeatFunction

section GaussianHeatEimInstantiation

/-- Three interior quadrature points `(-1/2, 0), (0, 0), (1/2, 0)` in `Ω = (-1, 1)^2`. -/
noncomputable def gaussianQuadNodes : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-(1 / 2 : ℝ), 0], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1 / 2, 0]]
/-- Defining formula for `gaussianQuadNodes`. -/
theorem gaussianQuadNodes_def :
    gaussianQuadNodes =
      ![WithLp.toLp 2 ![-(1 / 2 : ℝ), 0], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1 / 2, 0]] := rfl

/-- All three `gaussianQuadNodes` lie strictly inside `Ω = (-1, 1)^2`. -/
theorem gaussianQuadNodes_mem_interior (k : Fin 3) :
    gaussianQuadNodes k ∈ interior (Convex.euclideanBox ![-1, -1] ![1, 1]) := by
  rw [Convex.interior_euclideanBox]; intro j
  fin_cases k <;> fin_cases j <;> simp [gaussianQuadNodes_def] <;> norm_num

/-- Two concrete Gaussian parameter configurations `(-1/2, 0, 1, 1, 0)` and `(1/2, 0, 1, 1, 0)` in
`gaussianHeatDomain`. -/
noncomputable def gaussianEimParams : Fin 2 → EuclideanSpace ℝ (Fin 5) :=
  ![WithLp.toLp 2 ![-(1 / 2 : ℝ), 0, 1, 1, 0], WithLp.toLp 2 ![1 / 2, 0, 1, 1, 0]]
/-- Defining formula for `gaussianEimParams`. -/
theorem gaussianEimParams_def :
    gaussianEimParams =
      ![WithLp.toLp 2 ![-(1 / 2 : ℝ), 0, 1, 1, 0], WithLp.toLp 2 ![1 / 2, 0, 1, 1, 0]] := rfl

/-- Both `gaussianEimParams` belong to `gaussianHeatDomain`. -/
theorem gaussianEimParams_mem (j : Fin 2) : gaussianEimParams j ∈ gaussianHeatDomain := by
  rw [mem_gaussianHeatDomain_iff]; intro i
  fin_cases j <;> fin_cases i <;>
    simp [gaussianEimParams_def, gaussianHeatLower_def, gaussianHeatUpper_def] <;> norm_num

private lemma gaussianSnapshot_eval :
    let s_vec := quadratureSnapshot gaussianHeatSource gaussianQuadNodes
    s_vec (gaussianEimParams 0) 0 = (2 * Real.pi)⁻¹ ∧
      s_vec (gaussianEimParams 0) 2 = (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2 : ℝ)) ∧
      s_vec (gaussianEimParams 1) 0 = (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2 : ℝ)) ∧
      s_vec (gaussianEimParams 1) 2 = (2 * Real.pi)⁻¹ := by
  have hnorm0 : gaussianNormFactor (gaussianEimParams 0) = (2 * Real.pi)⁻¹ := by
    simp [gaussianNormFactor_def, gaussianEimParams_def]
  have hnorm1 : gaussianNormFactor (gaussianEimParams 1) = (2 * Real.pi)⁻¹ := by
    simp [gaussianNormFactor_def, gaussianEimParams_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quadratureSnapshot_apply, gaussianHeatSource_def, hnorm0]
    simp [gaussianQuadNodes_def, gaussianEimParams_def]
  · rw [quadratureSnapshot_apply, gaussianHeatSource_def, hnorm0]; congr 2
    simp [gaussianQuadNodes_def, gaussianEimParams_def]; norm_num
  · rw [quadratureSnapshot_apply, gaussianHeatSource_def, hnorm1]; congr 2
    simp [gaussianQuadNodes_def, gaussianEimParams_def]; norm_num
  · rw [quadratureSnapshot_apply, gaussianHeatSource_def, hnorm1]
    simp [gaussianQuadNodes_def, gaussianEimParams_def]

/-- **Snapshot Linear Independence for `gaussianHeatSource`**: the quadrature snapshots at
`gaussianEimParams` over `gaussianQuadNodes` are linearly independent over `ℝ`. -/
theorem linearIndependent_gaussianQuadSnapshots :
    LinearIndependent ℝ
      (fun j : Fin 2 ↦
        quadratureSnapshot gaussianHeatSource gaussianQuadNodes (gaussianEimParams j)) := by
  obtain ⟨h00, h02, h10, h12⟩ := gaussianSnapshot_eval
  rw [Fintype.linearIndependent_iff]; intro g hg
  have eq0 := congrFun hg 0; have eq2 := congrFun hg 2
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at eq0 eq2
  rw [h00, h10] at eq0; rw [h02, h12] at eq2
  have hpi : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (by linarith [Real.pi_pos])
  have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
  have hexp_lt : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1 : g 0 + g 1 * Real.exp (-(1 / 2 : ℝ)) = 0 := by nlinarith
  have h2 : g 0 * Real.exp (-(1 / 2 : ℝ)) + g 1 = 0 := by nlinarith
  have hsub : g 0 - g 1 = 0 :=
    (mul_eq_zero.mp (by linarith : (g 0 - g 1) * (1 - Real.exp (-(1 / 2 : ℝ))) = 0)).resolve_right
      (by linarith)
  have hadd : g 0 + g 1 = 0 :=
    (mul_eq_zero.mp (by linarith : (g 0 + g 1) * (1 + Real.exp (-(1 / 2 : ℝ))) = 0)).resolve_right
      (by linarith)
  have hg0 : g 0 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  intro j; fin_cases j <;> assumption

/-- **Non-Separability of `gaussianHeatSource`** (`Numerical_examples.tex:68-70`):
`gaussianHeatSource` admits no 1-term affine separation `θ(p) * φ(x)` on
`[-1, 1]^2 × gaussianHeatDomain`, proving why multi-term EIM is genuinely required. -/
theorem not_rank_one_separable_gaussianHeatSource :
    ¬ ∃ (θ : EuclideanSpace ℝ (Fin 5) → ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      ∀ x ∈ Convex.euclideanBox ![-1, -1] ![1, 1], ∀ p ∈ gaussianHeatDomain,
        gaussianHeatSource x p = θ p * φ x := by
  rintro ⟨θ, φ, hsep⟩
  let s_vec := quadratureSnapshot gaussianHeatSource gaussianQuadNodes
  have hs : ∀ j : Fin 2,
      s_vec (gaussianEimParams j) = θ (gaussianEimParams j) • (φ ∘ gaussianQuadNodes) := fun j ↦ by
    ext k; exact hsep (gaussianQuadNodes k) (interior_subset (gaussianQuadNodes_mem_interior k))
      (gaussianEimParams j) (gaussianEimParams_mem j)
  have hli := linearIndependent_gaussianQuadSnapshots
  have hne0 : s_vec (gaussianEimParams 0) ≠ 0 := hli.ne_zero 0
  have hθ0 : θ (gaussianEimParams 0) ≠ 0 := fun h0 ↦ hne0 (by rw [hs 0, h0, zero_smul])
  have hrel : θ (gaussianEimParams 1) • s_vec (gaussianEimParams 0) +
      (-θ (gaussianEimParams 0)) • s_vec (gaussianEimParams 1) = 0 := by
    rw [hs 0, hs 1, smul_smul, smul_smul]; ext k; simp; ring
  have hlin := Fintype.linearIndependent_iff.mp hli
    ![θ (gaussianEimParams 1), -θ (gaussianEimParams 0)]
    (by simpa [Fin.sum_univ_two] using hrel) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero] at hlin
  exact hθ0 hlin

/-- **Joint Constructive EIM Instantiation for `gaussianHeatSource`**
(`Numerical_examples.tex:68-115`): `eimConstruct` along `gaussianEimParams` over `gaussianQuadNodes`
yields a valid 2-step `IsEimGreedySystem` with unit-determinant invertible `eimRestrictedMatrix`,
distinct magic points, exact snapshot reproduction, zero EIM loss on the configuration range, and
compact worst-case loss attainment over `gaussianHeatDomain`. -/
theorem gaussianHeat_eim_instantiation :
    let s_vec := quadratureSnapshot gaussianHeatSource gaussianQuadNodes
    let I := eimIndices s_vec gaussianEimParams
    let r := eimPivots s_vec gaussianEimParams
    let ρ := eimBasis s_vec gaussianEimParams
    IsEimGreedySystem s_vec gaussianEimParams I r ρ ∧
      (eimRestrictedMatrix ρ I).det = 1 ∧
      IsUnit (eimRestrictedMatrix ρ I) ∧
      Function.Injective I ∧
      (∀ j : Fin 2, eimApprox ρ I s_vec (gaussianEimParams j) = s_vec (gaussianEimParams j)) ∧
      eimLoss (Set.range gaussianEimParams) ρ I s_vec = 0 ∧
      ∃ q_max ∈ gaussianHeatDomain,
        eimLoss gaussianHeatDomain ρ I s_vec = ‖s_vec q_max - eimApprox ρ I s_vec q_max‖ ∧
          ∀ q ∈ gaussianHeatDomain,
            ‖s_vec q - eimApprox ρ I s_vec q‖ ≤ ‖s_vec q_max - eimApprox ρ I s_vec q_max‖ := by
  intro s_vec I r ρ
  have hG := isEimGreedySystem_eimConstruct s_vec gaussianEimParams
  have hli := linearIndependent_gaussianQuadSnapshots
  exact ⟨hG, hG.det_eimRestrictedMatrix_eq_one hli, hG.isUnit_eimRestrictedMatrix hli,
    hG.injective_magicPoints hli, hG.eimApprox_configParam_eq_self hli,
    hG.eimLoss_range_eq_zero hli,
    exists_mem_eq_eimLoss_of_isCompact isCompact_gaussianHeatDomain gaussianHeatDomain_nonempty ρ I
      (continuousOn_quadratureSnapshot_gaussianHeatSource gaussianQuadNodes)⟩

end GaussianHeatEimInstantiation

end ReducedOrder
