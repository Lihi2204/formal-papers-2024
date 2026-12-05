module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose C. Garay, Hannah Mohr, Daniel
   Peterseim, Christoph Zimmer, "Hierarchical Super-Localized Orthogonal Decomposition Method",
   arXiv:2407.18671v1, https://arxiv.org/abs/2407.18671v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18671.Defs
public import Papers.arxiv_2407_18671.MeshHierarchy
public import Papers.arxiv_2407_18671.PatchTrace

/-!
# Local LOD Saddle-Point System, SLOD Basis, and Stability Condition Equivalence

Formalizes the first half of Section 3.1 (`Stable-SLOD-subsection`) of `arXiv:2407.18671`:
the local LOD saddle-point system and its Schur-complement elimination, the SLOD basis
construction, and the equivalence of the $L^\infty$ stability condition with coefficient bounds.

## Main declarations

* `lodProj`, `lodSchurMatrix`, `lodSchurMatrix_eq_inv_vol_mul_energyForm`,
  `lodSchurMatrix_isHermitian`, `lodSchurMatrix_posSemidef`, `lodSchurMatrix_posDef_iff`,
  `isUnit_lodSchurMatrix_of_posDef`: local LOD Schur complement $\mathcal{D}$ and its SPD
  characterization.
* `IsLODSaddlePointSol`, `lodCoeff`, `lodCompanion`, `lodBasisLocal`, `isLODSaddlePointSol_iff`,
  `existsUnique_isLODSaddlePointSol`, `l2Proj_extendW1p0_lodBasisLocal`, `lodBasisLocal_ne_zero`,
  `energyNorm_extendW1p0_lodBasisLocal_pos`: saddle-point elimination and Kronecker projection
  property of local LOD basis functions.
* `slodCorrectionLocal`, `slodUnnorm`, `slodNormalized`, `coe_slodUnnorm_eq`,
  `coe_slodNormalized`, `l2Proj_slodUnnorm`, `slodUnnorm_ne_zero`, `energyNorm_slodUnnorm_pos`,
  `energyNorm_slodNormalized`, `slodStabilityWeight`, `slodStabilityWeight_eq_inv_energyNorm`,
  `slodStabilityWeight_pos`, `slod_stability_rescaled_proj`, `slod_stability_cellAvg_iff`,
  `slod_stability_linfty_iff`: SLOD basis functions, weight $z_T$, and equivalence of the
  $L^\infty$ stability condition with coefficient bounds.

## Source correspondence

Formalizes Section 3.1 (`LOD-Saddle-point-formulation`, `SLOD-stability-condition`,
`SLOD-stability-condition-weight`) and the SLOD basis definitions used in Appendix A
(`SLOD_basis_def_apdx`) of `arXiv:2407.18671`.
-/

public section

open scoped Real InnerProductSpace ENNReal Matrix
open MeasureTheory Metric Set TopologicalSpace TauCeti

namespace Papers.arxiv_2407_18671

/-! ### Generic algebraic helpers (avoiding concrete `W1p`/`StrongDual` instance diamonds) -/

private lemma linear_map_sum_smul {V W κ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (f : V →ₗ[ℝ] W) (s : Finset κ) (c : κ → ℝ) (u : κ → V) :
    f (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • f (u i) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul f _ _

private lemma w1p_value_zero {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} :
    W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]

private lemma w1p_value_add {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u v : W1p volume Ω 2) :
    W1p.value (u + v) = W1p.value u + W1p.value v := by
  rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]

private lemma w1p_value_smul {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (c : ℝ)
    (u : W1p volume Ω 2) : W1p.value (c • u) = c • W1p.value u := by
  rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]

private lemma w1p_value_sum_smul {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {κ : Type*}
    (s : Finset κ) (c : κ → ℝ) (u : κ → W1p volume Ω 2) :
    W1p.value (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • W1p.value (u i) := by
  rw [← W1p.valueL_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, W1p.valueL_apply]

/-! ### Section 1: Local LOD saddle-point formulation and Schur complement -/

section LocalLODSaddlePoint

variable {n : ℕ} (E : EllipticCoefficient n) {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (M : CartesianMesh E.domain H ι) (S : Finset ι)

private lemma restrictL2_cellIndicator_coeFn_ae (K : {K : ι // K ∈ S}) :
    (E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1) : _ → ℝ) =ᵐ[
      volume.restrict (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) :=
  (E.restrictL2_coeFn_ae (M.patchDomain_le_dom S) (M.cellIndicator K.1)).trans
    (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (M.patchDomain_le_dom S))
      (M.cellIndicator_coeFn_ae K.1))

private lemma inner_restrictL2_cellIndicator_eq_setIntegral (K : {K : ι // K ∈ S})
    (v : Lp ℝ 2 (volume.restrict (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ⟪E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1), v⟫_ℝ =
      ∫ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))), v x := by
  rw [L2.inner_def]
  have hcongr :
      (fun x ↦ ⟪(E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1) : _ → ℝ) x,
          (v : _ → ℝ) x⟫_ℝ) =ᵐ[
        volume.restrict (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun x ↦ (v : _ → ℝ) x) := by
    filter_upwards [restrictL2_cellIndicator_coeFn_ae E M S K] with x hx
    rw [hx]; by_cases hxK : x ∈ (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) <;> simp [hxK]
  rw [integral_congr_ae hcongr, integral_indicator (M.cell K.1).isOpen.measurableSet,
    Measure.restrict_restrict (M.cell K.1).isOpen.measurableSet,
    inter_eq_left.mpr (SetLike.coe_subset_coe.mpr (M.cell_le_patchDomain K.2))]

private lemma setAverage_eq_inv_vol_mul_inner_restrictL2 (K : {K : ι // K ∈ S})
    (v : Lp ℝ 2 (volume.restrict (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    (⨍ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))), v x) =
      (H ^ (n + 1))⁻¹ * ⟪E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1), v⟫_ℝ := by
  rw [setAverage_eq, smul_eq_mul, M.volume_real_cell K.1,
    inner_restrictL2_cellIndicator_eq_setIntegral E M S K v]

private lemma setAverage_extendW1p0_of_mem (u : W1p0 volume (M.patchDomain S) 2)
    (K : {K : ι // K ∈ S}) :
    (⨍ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value ((E.extendW1p0 (M.patchDomain_le_dom S) u :
          W1p0 volume E.domain 2) : W1p volume E.domain 2) x) =
      ⨍ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value (u : W1p volume (M.patchDomain S) 2) x := by
  have hint :
      ∫ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          W1p.value ((E.extendW1p0 (M.patchDomain_le_dom S) u :
            W1p0 volume E.domain 2) : W1p volume E.domain 2) x =
        ∫ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          W1p.value (u : W1p volume (M.patchDomain S) 2) x := by
    rw [← M.inner_cellIndicator_eq_setIntegral, real_inner_comm, E.inner_value_extendW1p0,
      inner_restrictL2_cellIndicator_eq_setIntegral E M S K]
  simp only [setAverage_eq, hint]

private lemma setAverage_extendW1p0_of_notMem (u : W1p0 volume (M.patchDomain S) 2)
    {j : ι} (hj : j ∉ S) :
    (⨍ x in (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value ((E.extendW1p0 (M.patchDomain_le_dom S) u :
          W1p0 volume E.domain 2) : W1p volume E.domain 2) x) = 0 := by
  have hval :
      (W1p.value ((E.extendW1p0 (M.patchDomain_le_dom S) u :
          W1p0 volume E.domain 2) : W1p volume E.domain 2) : _ → ℝ) =ᵐ[volume.restrict E.domSet]
        (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (W1p.value (u : W1p volume (M.patchDomain S) 2) : _ → ℝ) := by
    rw [E.extendW1p0_apply, W1p0.value_extendByZeroL]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (μ := volume)
      (M.patchDomain S).isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (M.patchDomain_le_dom S))
      (W1p.value (u : W1p volume (M.patchDomain S) 2))
  have hsub : (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
        ⋃ i ∈ S, (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro x hx
    refine ⟨hx.2, fun hxU ↦ ?_⟩
    rcases mem_iUnion₂.mp hxU with ⟨i, hi, hxi⟩
    have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    have hdisj : Disjoint (M.cell i : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [M.cell_def i, M.cell_def j]; exact M.pairwise_disjoint hij
    exact Set.disjoint_left.mp hdisj hxi hx.1
  have hnull : volume ((M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1))))) = 0 :=
    measure_mono_null hsub (M.volume_patchDomain_sdiff_biUnion_eq_zero S)
  have hae_not : ∀ᵐ x ∂volume.restrict (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      x ∉ (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [ae_iff]; simp only [not_not]
    change (volume.restrict (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0
    rw [Measure.restrict_apply (M.patchDomain S).isOpen.measurableSet, inter_comm]; exact hnull
  have hzero :
      (W1p.value ((E.extendW1p0 (M.patchDomain_le_dom S) u :
          W1p0 volume E.domain 2) : W1p volume E.domain 2) : _ → ℝ) =ᵐ[
        volume.restrict (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1))))] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (M.cell_subset_dom j) hval, hae_not] with
      x hx hnot
    exact hx.trans (indicator_of_notMem hnot _)
  rw [setAverage_eq, integral_congr_ae hzero, integral_zero, smul_zero]

/-- The local cell-average projection map $\mathcal{P} u = (\fint_K u)_{K \in S}$ on a patch
$\widetilde{\omega} = \mathrm{patchDomain}(S)$. -/
noncomputable def lodProj (u : W1p volume (M.patchDomain S) 2) : {K : ι // K ∈ S} → ℝ :=
  fun K ↦ ⨍ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))), W1p.value u x

theorem lodProj_def (u : W1p volume (M.patchDomain S) 2) :
    lodProj E M S u =
      fun K ↦ ⨍ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))), W1p.value u x := by rfl

@[simp] theorem lodProj_apply (u : W1p volume (M.patchDomain S) 2) (K : {K : ι // K ∈ S}) :
    lodProj E M S u K =
      ⨍ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))), W1p.value u x := by rfl

variable (Vtilde : Submodule ℝ (W1p volume (M.patchDomain S) 2))
  (hclosed : IsClosed (Vtilde : Set (W1p volume (M.patchDomain S) 2)))

/-- The local LOD Schur complement matrix
$\mathcal{D} = \mathcal{P} \circ \mathcal{A}_{h,\widetilde{\omega}}^{-1} \circ \mathcal{P}^T$
in the cell-indicator basis $\{\chi_K\}_{K \in S}$. -/
noncomputable def lodSchurMatrix : Matrix {K : ι // K ∈ S} {K : ι // K ∈ S} ℝ :=
  Matrix.of fun K₁ K₂ ↦
    ⨍ x in (M.cell K₁.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      W1p.value (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
        (E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K₂.1))).1 x

theorem lodSchurMatrix_def :
    lodSchurMatrix E M S Vtilde hclosed =
      Matrix.of fun K₁ K₂ ↦
        ⨍ x in (M.cell K₁.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          W1p.value (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
            (E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K₂.1))).1 x := by rfl

@[simp] theorem lodSchurMatrix_apply (K₁ K₂ : {K : ι // K ∈ S}) :
    lodSchurMatrix E M S Vtilde hclosed K₁ K₂ =
      ⨍ x in (M.cell K₁.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
          (E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K₂.1))).1 x := by rfl

/-- Energy-form identity for the local LOD Schur matrix:
$\mathcal{D}_{K_1 K_2} = H^{-(n+1)} a_{\widetilde{\omega}}(\mathcal{A}_{h,\widetilde{\omega}}^{-1}
\chi_{K_1}, \mathcal{A}_{h,\widetilde{\omega}}^{-1} \chi_{K_2})$. -/
theorem lodSchurMatrix_eq_inv_vol_mul_energyForm (K₁ K₂ : {K : ι // K ∈ S}) :
    lodSchurMatrix E M S Vtilde hclosed K₁ K₂ =
      (H ^ (n + 1))⁻¹ *
        (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm
          (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
            (E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K₁.1))).1
          (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
            (E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K₂.1))).1 := by
  rw [lodSchurMatrix_apply, setAverage_eq_inv_vol_mul_inner_restrictL2 E M S K₁,
    E.energyForm_localSolOp_eq (M.patchDomain_le_dom S) Vtilde hclosed
      (E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K₁.1))
      (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
        (E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K₂.1))).2]

/-- The local LOD Schur matrix $\mathcal{D}$ is symmetric (`IsHermitian`). -/
theorem lodSchurMatrix_isHermitian : (lodSchurMatrix E M S Vtilde hclosed).IsHermitian := by
  ext K₁ K₂
  simp only [Matrix.conjTranspose_apply, star_trivial,
    lodSchurMatrix_eq_inv_vol_mul_energyForm E M S Vtilde hclosed]
  exact congrArg ((H ^ (n + 1))⁻¹ * ·)
    ((E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm_symm _ _)

private lemma localSolOp_sum_smul_val {κ : Type*} (s : Finset κ) (c : κ → ℝ)
    (g : κ → Lp ℝ 2 (volume.restrict (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed (∑ i ∈ s, c i • g i)).1 =
      ∑ i ∈ s, c i • (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed (g i)).1 := by
  have h1 : E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed (∑ i ∈ s, c i • g i) =
      ∑ i ∈ s, c i • E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed (g i) := by
    rw [E.localSolOp_sum (M.patchDomain_le_dom S) Vtilde hclosed]
    exact Finset.sum_congr rfl fun i _ ↦
      E.localSolOp_smul (M.patchDomain_le_dom S) Vtilde hclosed (c i) (g i)
  exact (congrArg Subtype.val h1).trans
    (linear_map_sum_smul (localZeroSpace Vtilde).subtype s c
      (fun i ↦ E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed (g i)))

private lemma restrict_energyForm_sum_smul_self {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hω : ω ≤ E.domain) {κ : Type*} (s : Finset κ) (d : κ → ℝ) (u : κ → W1p volume ω 2) :
    (E.restrict ω hω).energyForm (∑ i ∈ s, d i • u i) (∑ i ∈ s, d i • u i) =
      ∑ i ∈ s, ∑ j ∈ s, d i * (d j * (E.restrict ω hω).energyForm (u i) (u j)) := by
  have haux : ∀ (F : EllipticCoefficient n) (v : κ → W1p volume F.domain 2),
      F.energyForm (∑ i ∈ s, d i • v i) (∑ i ∈ s, d i • v i) =
        ∑ i ∈ s, ∑ j ∈ s, d i * (d j * F.energyForm (v i) (v j)) := by
    intro F v
    rw [F.energyForm_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [F.energyForm_smul_left, F.energyForm_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [F.energyForm_smul_right]
  exact haux (E.restrict ω hω) u

private lemma restrict_energyForm_zero_of_self_eq_zero {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hω : ω ≤ E.domain) {u : W1p volume ω 2} (hu : u ∈ W1p0 volume ω 2)
    (ha0 : (E.restrict ω hω).energyForm u u = 0) (v : W1p volume ω 2) :
    (E.restrict ω hω).energyForm u v = 0 := by
  have haux : ∀ (F : EllipticCoefficient n) (w : W1p volume F.domain 2)
      (hw : w ∈ W1p0 volume F.domain 2), F.energyForm w w = 0 →
      ∀ z : W1p volume F.domain 2, F.energyForm w z = 0 := by
    intro F w hw hww z
    have hnorm0 : F.energyNorm w = 0 := by rw [F.energyNorm_def, hww, Real.sqrt_zero]
    have hw0 : w = 0 := congrArg Subtype.val ((F.energyNorm_eq_zero_iff ⟨w, hw⟩).mp hnorm0)
    rw [hw0, F.energyForm_zero_left]
  exact haux (E.restrict ω hω) u hu ha0 v

private lemma eq_localSolOp_of_energyForm_eq {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hω : ω ≤ E.domain) (W : Submodule ℝ (W1p volume ω 2))
    (hW : IsClosed (W : Set (W1p volume ω 2)))
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (u : localZeroSpace W)
    (h : ∀ v ∈ localZeroSpace W, (E.restrict ω hω).energyForm u.1 v = ⟪g, W1p.value v⟫_ℝ) :
    u = E.localSolOp hω W hW g := by
  rw [E.localSolOp_def]
  exact (E.restrict ω hω).eq_galerkinSolOp (localZeroSpace W) (localZeroSpace_le_right W)
    (isClosed_localZeroSpace hW) h

private lemma dotProduct_lodSchurMatrix_mulVec (d : {K : ι // K ∈ S} → ℝ) :
    d ⬝ᵥ lodSchurMatrix E M S Vtilde hclosed *ᵥ d =
      (H ^ (n + 1))⁻¹ *
        (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm
          (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
            (∑ K : {K : ι // K ∈ S},
              d K • E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1))).1
          (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
            (∑ K : {K : ι // K ∈ S},
              d K • E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1))).1 := by
  let u : {K : ι // K ∈ S} → W1p volume (M.patchDomain S) 2 := fun K ↦
    (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
      (E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1))).1
  have hsum :
      (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
        (∑ K : {K : ι // K ∈ S},
          d K • E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1))).1 =
      ∑ K : {K : ι // K ∈ S}, d K • u K :=
    localSolOp_sum_smul_val E M S Vtilde hclosed Finset.univ d
      (fun K ↦ E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1))
  have hbilin :
      (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm
        (∑ K : {K : ι // K ∈ S}, d K • u K) (∑ K : {K : ι // K ∈ S}, d K • u K) =
      ∑ K₁ : {K : ι // K ∈ S}, ∑ K₂ : {K : ι // K ∈ S},
        d K₁ * (d K₂ *
          (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm (u K₁) (u K₂)) :=
    restrict_energyForm_sum_smul_self E (M.patchDomain_le_dom S) Finset.univ d u
  have hform :
      (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm
        (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
          (∑ K : {K : ι // K ∈ S},
            d K • E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1))).1
        (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
          (∑ K : {K : ι // K ∈ S},
            d K • E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1))).1 =
      ∑ K₁ : {K : ι // K ∈ S}, ∑ K₂ : {K : ι // K ∈ S},
        d K₁ * (d K₂ *
          (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm (u K₁) (u K₂)) :=
    (congrArg (fun w ↦ (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm w w)
      hsum).trans hbilin
  rw [hform, Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, lodSchurMatrix_eq_inv_vol_mul_energyForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K₁ _ ↦ Finset.sum_congr rfl fun K₂ _ ↦ by
    dsimp only [u]; ring

/-- The local LOD Schur matrix $\mathcal{D}$ is positive semidefinite. -/
theorem lodSchurMatrix_posSemidef : (lodSchurMatrix E M S Vtilde hclosed).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨lodSchurMatrix_isHermitian E M S Vtilde hclosed, fun d ↦ ?_⟩
  rw [star_trivial, dotProduct_lodSchurMatrix_mulVec E M S Vtilde hclosed d]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg M.meshSize_pos.le _))
    ((E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm_self_nonneg _)

/-- Positive-definiteness characterization of $\mathcal{D}$: $\mathcal{D}$ is SPD (hence
invertible) if and only if $\mathcal{P}^T$ is injective on $\mathbb{Q}^0(\mathcal{T}_{H,S})$. -/
theorem lodSchurMatrix_posDef_iff :
    (lodSchurMatrix E M S Vtilde hclosed).PosDef ↔
      ∀ d : {K : ι // K ∈ S} → ℝ,
        (∀ v ∈ localZeroSpace Vtilde,
          ∑ K : {K : ι // K ∈ S},
            d K * (∫ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
              W1p.value v x) = 0) →
        d = 0 := by
  have hHinv_pos : 0 < (H ^ (n + 1))⁻¹ := inv_pos.mpr (pow_pos M.meshSize_pos _)
  have hzero_iff : ∀ d : {K : ι // K ∈ S} → ℝ,
      d ⬝ᵥ lodSchurMatrix E M S Vtilde hclosed *ᵥ d = 0 ↔
        ∀ v ∈ localZeroSpace Vtilde,
          ∑ K : {K : ι // K ∈ S},
            d K * (∫ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
              W1p.value v x) = 0 := by
    intro d
    let g := ∑ K : {K : ι // K ∈ S},
      d K • E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1)
    let u := E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed g
    have hinner : ∀ v : W1p volume (M.patchDomain S) 2,
        ⟪g, W1p.value v⟫_ℝ =
          ∑ K : {K : ι // K ∈ S},
            d K * (∫ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))), W1p.value v x) := by
      intro v; simp only [g, sum_inner, real_inner_smul_left,
        inner_restrictL2_cellIndicator_eq_setIntegral E M S]
    rw [dotProduct_lodSchurMatrix_mulVec E M S Vtilde hclosed d]
    change (H ^ (n + 1))⁻¹ *
      (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm u.1 u.1 = 0 ↔ _
    constructor
    · intro h0 v hv
      have ha0 : (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm u.1 u.1 = 0 :=
        (mul_eq_zero.mp h0).resolve_left hHinv_pos.ne'
      have hzero : (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm u.1 v = 0 :=
        restrict_energyForm_zero_of_self_eq_zero E (M.patchDomain_le_dom S)
          (localZeroSpace_le_right Vtilde u.2) ha0 v
      have heq : (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm u.1 v =
          ⟪g, W1p.value v⟫_ℝ :=
        E.energyForm_localSolOp_eq (M.patchDomain_le_dom S) Vtilde hclosed g hv
      rw [← hinner v, ← heq, hzero]
    · intro hall
      have heq : (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm u.1 u.1 =
          ⟪g, W1p.value u.1⟫_ℝ :=
        E.energyForm_localSolOp_eq (M.patchDomain_le_dom S) Vtilde hclosed g u.2
      rw [heq, hinner u.1, hall u.1 u.2, mul_zero]
  constructor
  · intro hD d hd; by_contra hne
    have hpos : 0 < d ⬝ᵥ lodSchurMatrix E M S Vtilde hclosed *ᵥ d := by
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hD).2 hne
    exact hpos.ne' ((hzero_iff d).mpr hd)
  · intro hinj
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨lodSchurMatrix_isHermitian E M S Vtilde hclosed, fun d hd ↦ ?_⟩
    rw [star_trivial]
    have hnn : 0 ≤ d ⬝ᵥ lodSchurMatrix E M S Vtilde hclosed *ᵥ d := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (lodSchurMatrix_posSemidef E M S Vtilde hclosed)).2 d
    exact lt_of_le_of_ne hnn fun h0 ↦ hd (hinj d ((hzero_iff d).mp h0.symm))

/-- A positive-definite local LOD Schur matrix $\mathcal{D}$ is invertible (`IsUnit`). -/
theorem isUnit_lodSchurMatrix_of_posDef
    (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef) :
    IsUnit (lodSchurMatrix E M S Vtilde hclosed) :=
  Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hD.det_pos.ne')

/-- Saddle-point solution predicate for the local LOD system:
$a_{\widetilde{\omega}}(u, v) + (\sum_K \lambda_K \chi_K, v)_{L^2(\widetilde{\omega})} = 0$ for all
$v \in V_{h,\widetilde{\omega}}$ and $\fint_K u = \delta_{K,T}$ for all $K \in S$. -/
def IsLODSaddlePointSol (T : {K : ι // K ∈ S})
    (u : localZeroSpace Vtilde) (lam : {K : ι // K ∈ S} → ℝ) : Prop :=
  (∀ v ∈ localZeroSpace Vtilde,
    (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm u.1 v +
      ∑ K : {K : ι // K ∈ S},
        lam K * ⟪E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1),
          W1p.value v⟫_ℝ = 0) ∧
  (∀ K : {K : ι // K ∈ S},
    (⨍ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))), W1p.value u.1 x) =
      if K = T then 1 else 0)

/-- The LOD companion coefficient vector $\mathbf{d}^{(T)} = \mathcal{D}^{-1} \mathbf{e}_T$. -/
noncomputable def lodCoeff (T : {K : ι // K ∈ S}) : {K : ι // K ∈ S} → ℝ :=
  (lodSchurMatrix E M S Vtilde hclosed)⁻¹ *ᵥ Pi.single T 1

theorem lodCoeff_def (T : {K : ι // K ∈ S}) :
    lodCoeff E M S Vtilde hclosed T =
      (lodSchurMatrix E M S Vtilde hclosed)⁻¹ *ᵥ Pi.single T 1 := by rfl

/-- The LOD companion right-hand side
$g_{T,\ell} = \mathcal{D}^{-1} \chi_T = \sum_{K \in S} d_K^{(T)} \chi_K$. -/
noncomputable def lodCompanion (T : {K : ι // K ∈ S}) :
    Lp ℝ 2 (volume.restrict (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  ∑ K : {K : ι // K ∈ S},
    lodCoeff E M S Vtilde hclosed T K •
      E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1)

theorem lodCompanion_def (T : {K : ι // K ∈ S}) :
    lodCompanion E M S Vtilde hclosed T =
      ∑ K : {K : ι // K ∈ S},
        lodCoeff E M S Vtilde hclosed T K •
          E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1) := by rfl

/-- The local LOD basis function $\bar{\psi}^{\mathrm{LOD}}_{T,\ell} =
\mathcal{A}_{h,\widetilde{\omega}}^{-1} g_{T,\ell} \in H^1_0(\widetilde{\omega})$. -/
noncomputable def lodBasisLocal (T : {K : ι // K ∈ S}) : W1p0 volume (M.patchDomain S) 2 :=
  E.localSolW1p0 (M.patchDomain_le_dom S) Vtilde hclosed (lodCompanion E M S Vtilde hclosed T)

theorem lodBasisLocal_def (T : {K : ι // K ∈ S}) :
    lodBasisLocal E M S Vtilde hclosed T =
      E.localSolW1p0 (M.patchDomain_le_dom S) Vtilde hclosed
        (lodCompanion E M S Vtilde hclosed T) := by rfl

private lemma setAverage_localSolOp_sum_cellIndicator (d : {K : ι // K ∈ S} → ℝ)
    (K : {K : ι // K ∈ S}) :
    (⨍ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
          (∑ L : {K : ι // K ∈ S},
            d L • E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator L.1))).1 x) =
      (lodSchurMatrix E M S Vtilde hclosed *ᵥ d) K := by
  have hsum :
      W1p.value (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
        (∑ L : {K : ι // K ∈ S},
          d L • E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator L.1))).1 =
      ∑ L : {K : ι // K ∈ S}, d L •
        W1p.value (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
          (E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator L.1))).1 := by
    rw [localSolOp_sum_smul_val E M S Vtilde hclosed Finset.univ d, w1p_value_sum_smul]
  rw [setAverage_eq_inv_vol_mul_inner_restrictL2 E M S K, hsum, inner_sum, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, lodSchurMatrix_apply,
    setAverage_eq_inv_vol_mul_inner_restrictL2 E M S K, real_inner_smul_right]
  exact Finset.sum_congr rfl fun L _ ↦ by ring

/-- Exact equivalence for the local LOD saddle-point system:
when $\mathcal{D}$ is SPD, $(u, \lambda)$ solves the saddle-point system if and only if
$u = \mathcal{A}_{h,\widetilde{\omega}}^{-1} g_{T,\ell}$ and $\lambda = -\mathbf{d}^{(T)}$. -/
theorem isLODSaddlePointSol_iff (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) (u : localZeroSpace Vtilde) (lam : {K : ι // K ∈ S} → ℝ) :
    IsLODSaddlePointSol E M S Vtilde T u lam ↔
      u = E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
          (lodCompanion E M S Vtilde hclosed T) ∧
        lam = -lodCoeff E M S Vtilde hclosed T := by
  have hdet : IsUnit (lodSchurMatrix E M S Vtilde hclosed).det :=
    isUnit_iff_ne_zero.mpr hD.det_pos.ne'
  have hmul_inv :
      lodSchurMatrix E M S Vtilde hclosed * (lodSchurMatrix E M S Vtilde hclosed)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hinv_mul :
      (lodSchurMatrix E M S Vtilde hclosed)⁻¹ * lodSchurMatrix E M S Vtilde hclosed = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hfirst :
      (∀ v ∈ localZeroSpace Vtilde,
        (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm u.1 v +
          ∑ K : {K : ι // K ∈ S},
            lam K * ⟪E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1),
              W1p.value v⟫_ℝ = 0) ↔
      u = E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
        (∑ K : {K : ι // K ∈ S},
          (-lam) K • E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1)) := by
    constructor
    · intro h
      refine eq_localSolOp_of_energyForm_eq E (M.patchDomain_le_dom S) Vtilde hclosed _ u
        fun v hv ↦ ?_
      have hv0 := h v hv
      simp only [sum_inner, real_inner_smul_left, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      linarith
    · rintro rfl v hv
      have heq := E.energyForm_localSolOp_eq (M.patchDomain_le_dom S) Vtilde hclosed
        (∑ K : {K : ι // K ∈ S},
          (-lam) K • E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1)) hv
      have hsum :
          ⟪∑ K : {K : ι // K ∈ S},
              (-lam) K • E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1),
            W1p.value v⟫_ℝ =
          -∑ K : {K : ι // K ∈ S},
            lam K * ⟪E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1),
              W1p.value v⟫_ℝ := by
        simp only [sum_inner, real_inner_smul_left, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      rw [heq, hsum, neg_add_cancel]
  constructor
  · rintro ⟨h1, h2⟩
    have hu := hfirst.mp h1
    have hDlam : lodSchurMatrix E M S Vtilde hclosed *ᵥ (-lam) = Pi.single T 1 := by
      ext K
      have hK := h2 K
      rw [hu, setAverage_localSolOp_sum_cellIndicator E M S Vtilde hclosed (-lam) K] at hK
      simpa [Pi.single_apply] using hK
    have hneg : -lam = lodCoeff E M S Vtilde hclosed T := by
      calc -lam = (1 : Matrix _ _ ℝ) *ᵥ (-lam) := (Matrix.one_mulVec (-lam)).symm
        _ = ((lodSchurMatrix E M S Vtilde hclosed)⁻¹ *
              lodSchurMatrix E M S Vtilde hclosed) *ᵥ (-lam) := by rw [hinv_mul]
        _ = (lodSchurMatrix E M S Vtilde hclosed)⁻¹ *ᵥ
              (lodSchurMatrix E M S Vtilde hclosed *ᵥ (-lam)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = lodCoeff E M S Vtilde hclosed T := by rw [hDlam, lodCoeff_def]
    have hlam : lam = -lodCoeff E M S Vtilde hclosed T := by rw [← neg_neg lam, hneg]
    refine ⟨?_, hlam⟩
    rw [hu, lodCompanion_def]; congr 1
    exact Finset.sum_congr rfl fun K _ ↦ by rw [hlam, neg_neg]
  · rintro ⟨rfl, rfl⟩
    have hcomp :
        lodCompanion E M S Vtilde hclosed T =
          ∑ K : {K : ι // K ∈ S}, (-(-lodCoeff E M S Vtilde hclosed T)) K •
            E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1) := by
      rw [lodCompanion_def]; exact Finset.sum_congr rfl fun K _ ↦ by simp
    refine ⟨hfirst.mpr (by rw [hcomp]), fun K ↦ ?_⟩
    rw [lodCompanion_def,
      setAverage_localSolOp_sum_cellIndicator E M S Vtilde hclosed
        (lodCoeff E M S Vtilde hclosed T) K,
      lodCoeff_def, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec, Pi.single_apply]

/-- Existence and uniqueness of the local LOD saddle-point solution when $\mathcal{D}$ is SPD. -/
theorem existsUnique_isLODSaddlePointSol (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) :
    ∃! p : localZeroSpace Vtilde × ({K : ι // K ∈ S} → ℝ),
      IsLODSaddlePointSol E M S Vtilde T p.1 p.2 := by
  refine ⟨⟨E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
        (lodCompanion E M S Vtilde hclosed T), -lodCoeff E M S Vtilde hclosed T⟩,
    (isLODSaddlePointSol_iff E M S Vtilde hclosed hD T _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨u, lam⟩ hp
  obtain ⟨rfl, rfl⟩ := (isLODSaddlePointSol_iff E M S Vtilde hclosed hD T u lam).mp hp
  rfl

/-- Exact Kronecker projection property of the zero-extended local LOD basis function:
$\Pi_H \mathcal{E}_{\widetilde{\omega}}(\bar{\psi}^{\mathrm{LOD}}_{T,\ell}) = \chi_T$. -/
theorem l2Proj_extendW1p0_lodBasisLocal (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) :
    M.l2Proj (W1p.value ((E.extendW1p0 (M.patchDomain_le_dom S)
        (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
      W1p volume E.domain 2)) = M.cellIndicator T.1 := by
  have hsp := (isLODSaddlePointSol_iff E M S Vtilde hclosed hD T _ _).mpr ⟨rfl, rfl⟩
  rw [M.l2Proj_def, Finset.sum_eq_single T.1]
  · rw [setAverage_extendW1p0_of_mem E M S (lodBasisLocal E M S Vtilde hclosed T) T]
    have hT := hsp.2 T; simp only [↓reduceIte] at hT
    rw [lodBasisLocal_def, E.coe_localSolW1p0, hT, one_smul]
  · intro j _ hjT
    by_cases hjS : j ∈ S
    · rw [setAverage_extendW1p0_of_mem E M S (lodBasisLocal E M S Vtilde hclosed T) ⟨j, hjS⟩]
      have hj := hsp.2 ⟨j, hjS⟩
      have hne : (⟨j, hjS⟩ : {K : ι // K ∈ S}) ≠ T := fun h ↦ hjT (congrArg Subtype.val h)
      simp only [hne, ↓reduceIte] at hj
      rw [lodBasisLocal_def, E.coe_localSolW1p0, hj, zero_smul]
    · rw [setAverage_extendW1p0_of_notMem E M S (lodBasisLocal E M S Vtilde hclosed T) hjS,
        zero_smul]
  · intro h; exact absurd (Finset.mem_univ T.1) h

/-- Every local LOD basis function is nonzero when $\mathcal{D}$ is SPD. -/
theorem lodBasisLocal_ne_zero (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) :
    lodBasisLocal E M S Vtilde hclosed T ≠ 0 := by
  intro h0
  have hproj := l2Proj_extendW1p0_lodBasisLocal E M S Vtilde hclosed hD T
  have hext_w0 : E.extendW1p0 (M.patchDomain_le_dom S) (lodBasisLocal E M S Vtilde hclosed T) = 0 :=
    (congrArg (E.extendW1p0 (M.patchDomain_le_dom S)) h0).trans
      (E.extendW1p0 (M.patchDomain_le_dom S)).map_zero
  have hext0 : ((E.extendW1p0 (M.patchDomain_le_dom S)
      (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
      W1p volume E.domain 2) = 0 :=
    (congrArg Subtype.val hext_w0).trans (W1p0 volume E.domain 2).coe_zero
  have hval0 : W1p.value ((E.extendW1p0 (M.patchDomain_le_dom S)
      (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
      W1p volume E.domain 2) = 0 :=
    (congrArg W1p.value hext0).trans w1p_value_zero
  have hzero_eq : (0 : Lp ℝ 2 (volume.restrict E.domSet)) = M.cellIndicator T.1 :=
    M.l2Proj_zero.symm.trans ((congrArg M.l2Proj hval0).symm.trans hproj)
  have hnorm := M.norm_cellIndicator_sq T.1
  rw [← hzero_eq, norm_zero, zero_pow two_ne_zero] at hnorm
  exact (pow_pos M.meshSize_pos (n + 1)).ne hnorm

/-- Strict positivity of the energy norm of every zero-extended local LOD basis function. -/
theorem energyNorm_extendW1p0_lodBasisLocal_pos
    (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef) (T : {K : ι // K ∈ S}) :
    0 < E.energyNorm ((E.extendW1p0 (M.patchDomain_le_dom S)
      (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
      W1p volume E.domain 2) := by
  refine lt_of_le_of_ne (E.energyNorm_nonneg _) (Ne.symm fun h0 ↦ ?_)
  have hext0 : E.extendW1p0 (M.patchDomain_le_dom S) (lodBasisLocal E M S Vtilde hclosed T) = 0 :=
    (E.energyNorm_eq_zero_iff _).mp h0
  have hres : lodBasisLocal E M S Vtilde hclosed T = 0 := by
    apply Subtype.ext
    have h1 := W1p0.restrictL_extendByZeroL (M.patchDomain_le_dom S)
      (lodBasisLocal E M S Vtilde hclosed T)
    have h2 : ((W1p0.extendByZeroL (M.patchDomain_le_dom S)
        (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
        W1p volume E.domain 2) = 0 := by
      rw [← E.extendW1p0_apply, hext0]; rfl
    rw [h2, map_zero] at h1
    exact h1.symm
  exact lodBasisLocal_ne_zero E M S Vtilde hclosed hD T hres

end LocalLODSaddlePoint

/-! ### Section 2: SLOD basis and stability condition equivalence -/

section SLODBasisAndStability

variable {n : ℕ} (E : EllipticCoefficient n) {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (M : CartesianMesh E.domain H ι) (S : Finset ι)
  (Vtilde : Submodule ℝ (W1p volume (M.patchDomain S) 2))
  (hclosed : IsClosed (Vtilde : Set (W1p volume (M.patchDomain S) 2)))

/-- The local SLOD correction
$\Psi_{\mathbf{c}}^{(T)} = \sum_{K \in S \setminus \{T\}} c_K \bar{\psi}^{\mathrm{LOD}}_{K,\ell}
\in H^1_0(\widetilde{\omega})$. -/
noncomputable def slodCorrectionLocal (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) : W1p0 volume (M.patchDomain S) 2 :=
  ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K • lodBasisLocal E M S Vtilde hclosed K.1

theorem slodCorrectionLocal_def (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    slodCorrectionLocal E M S Vtilde hclosed T c =
      ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K • lodBasisLocal E M S Vtilde hclosed K.1 := by rfl

@[simp] theorem slodCorrectionLocal_zero (T : {K : ι // K ∈ S}) :
    slodCorrectionLocal E M S Vtilde hclosed T 0 = 0 := by simp [slodCorrectionLocal]

/-- The unnormalized zero-extended SLOD basis function
$\mathcal{E}_{\widetilde{\omega}}(\bar{\psi}^{\mathrm{LOD}}_{T,\ell} + \Psi_{\mathbf{c}}^{(T)})
\in H^1_0(\Omega)$. -/
noncomputable def slodUnnorm (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) : W1p0 volume E.domain 2 :=
  E.extendW1p0 (M.patchDomain_le_dom S)
    (lodBasisLocal E M S Vtilde hclosed T + slodCorrectionLocal E M S Vtilde hclosed T c)

theorem slodUnnorm_def (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    slodUnnorm E M S Vtilde hclosed T c =
      E.extendW1p0 (M.patchDomain_le_dom S)
        (lodBasisLocal E M S Vtilde hclosed T + slodCorrectionLocal E M S Vtilde hclosed T c) := by
  rfl

theorem slodUnnorm_zero (T : {K : ι // K ∈ S}) :
    slodUnnorm E M S Vtilde hclosed T 0 =
      E.extendW1p0 (M.patchDomain_le_dom S) (lodBasisLocal E M S Vtilde hclosed T) := by
  simp [slodUnnorm]

/-- The energy-normalized SLOD basis function $\hat{\theta}^{\mathrm{SLOD}}_{T,\ell} \in
H^1_0(\Omega)$. -/
noncomputable def slodNormalized (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) : W1p0 volume E.domain 2 :=
  (E.energyNorm (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2))⁻¹ •
    slodUnnorm E M S Vtilde hclosed T c

theorem slodNormalized_def (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    slodNormalized E M S Vtilde hclosed T c =
      (E.energyNorm (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2))⁻¹ •
        slodUnnorm E M S Vtilde hclosed T c := by rfl

/-- Linear expansion of the ambient $W^{1,2}(\Omega)$ value of `slodUnnorm` in terms of the
zero-extended local LOD basis functions. -/
theorem coe_slodUnnorm_eq (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2) =
      ((E.extendW1p0 (M.patchDomain_le_dom S)
          (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
        W1p volume E.domain 2) +
      ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K •
        ((E.extendW1p0 (M.patchDomain_le_dom S)
            (lodBasisLocal E M S Vtilde hclosed K.1) : W1p0 volume E.domain 2) :
          W1p volume E.domain 2) := by
  let L : W1p0 volume (M.patchDomain S) 2 →ₗ[ℝ] W1p volume E.domain 2 :=
    (W1p0 volume E.domain 2).subtype.comp (E.extendW1p0 (M.patchDomain_le_dom S)).toLinearMap
  have h1 : (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2) =
      L (lodBasisLocal E M S Vtilde hclosed T + slodCorrectionLocal E M S Vtilde hclosed T c) :=
    congrArg Subtype.val (slodUnnorm_def E M S Vtilde hclosed T c)
  have h2 : L (slodCorrectionLocal E M S Vtilde hclosed T c) =
      ∑ K : {K : {K : ι // K ∈ S} // K ≠ T},
        c K • L (lodBasisLocal E M S Vtilde hclosed K.1) :=
    (congrArg L (slodCorrectionLocal_def E M S Vtilde hclosed T c)).trans
      (linear_map_sum_smul L Finset.univ c (fun K ↦ lodBasisLocal E M S Vtilde hclosed K.1))
  exact h1.trans ((L.map_add _ _).trans (congrArg (L _ + ·) h2))

/-- Ambient $W^{1,2}(\Omega)$ coercion of `slodNormalized`. -/
theorem coe_slodNormalized (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2) =
      (E.energyNorm (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2))⁻¹ •
        (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2) :=
  (congrArg Subtype.val (slodNormalized_def E M S Vtilde hclosed T c)).trans
    ((W1p0 volume E.domain 2).coe_smul _ _)

/-- Exact $L^2$-projection identity for the unnormalized SLOD basis function:
$\Pi_H \mathcal{E}_{\widetilde{\omega}}(\bar{\psi}^{\mathrm{LOD}}_{T,\ell} +
\Psi_{\mathbf{c}}^{(T)}) = \chi_T + \sum_{K \in S \setminus \{T\}} c_K \chi_K$. -/
theorem l2Proj_slodUnnorm (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    M.l2Proj (W1p.value (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2)) =
      M.cellIndicator T.1 +
        ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K • M.cellIndicator K.1.1 := by
  have hval :
      W1p.value (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2) =
        W1p.value ((E.extendW1p0 (M.patchDomain_le_dom S)
            (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
          W1p volume E.domain 2) +
        ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K •
          W1p.value ((E.extendW1p0 (M.patchDomain_le_dom S)
              (lodBasisLocal E M S Vtilde hclosed K.1) : W1p0 volume E.domain 2) :
            W1p volume E.domain 2) := by
    calc W1p.value (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2)
        = W1p.value (((E.extendW1p0 (M.patchDomain_le_dom S)
            (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
              W1p volume E.domain 2) +
          ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K •
            ((E.extendW1p0 (M.patchDomain_le_dom S)
              (lodBasisLocal E M S Vtilde hclosed K.1) : W1p0 volume E.domain 2) :
                W1p volume E.domain 2)) :=
            congrArg W1p.value (coe_slodUnnorm_eq E M S Vtilde hclosed T c)
      _ = _ := (w1p_value_add _ _).trans (congrArg (_ + ·) (w1p_value_sum_smul Finset.univ c _))
  calc M.l2Proj (W1p.value (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2))
      = M.l2Proj (W1p.value ((E.extendW1p0 (M.patchDomain_le_dom S)
            (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
          W1p volume E.domain 2) +
        ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K •
          W1p.value ((E.extendW1p0 (M.patchDomain_le_dom S)
              (lodBasisLocal E M S Vtilde hclosed K.1) : W1p0 volume E.domain 2) :
            W1p volume E.domain 2)) := congrArg M.l2Proj hval
    _ = M.l2Proj (W1p.value ((E.extendW1p0 (M.patchDomain_le_dom S)
            (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
          W1p volume E.domain 2)) +
        M.l2Proj (∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K •
          W1p.value ((E.extendW1p0 (M.patchDomain_le_dom S)
              (lodBasisLocal E M S Vtilde hclosed K.1) : W1p0 volume E.domain 2) :
            W1p volume E.domain 2)) := M.l2Proj_add _ _
    _ = M.cellIndicator T.1 +
        ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K • M.cellIndicator K.1.1 := by
        refine congrArg₂ (· + ·) (l2Proj_extendW1p0_lodBasisLocal E M S Vtilde hclosed hD T) ?_
        refine (M.l2Proj_sum Finset.univ _).trans (Finset.sum_congr rfl fun K _ ↦ ?_)
        exact (M.l2Proj_smul _ _).trans
          (congrArg (c K • ·) (l2Proj_extendW1p0_lodBasisLocal E M S Vtilde hclosed hD K.1))

private lemma inner_sum_slod_cellIndicator_self (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    ⟪M.cellIndicator T.1 + ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K • M.cellIndicator K.1.1,
      M.cellIndicator T.1⟫_ℝ = H ^ (n + 1) := by
  rw [inner_add_left, sum_inner]
  have hsum0 : ∑ K : {K : {K : ι // K ∈ S} // K ≠ T},
      ⟪c K • M.cellIndicator K.1.1, M.cellIndicator T.1⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun K _ ↦ ?_
    have hne : K.1.1 ≠ T.1 := fun h ↦ K.2 (Subtype.ext h)
    rw [real_inner_smul_left, M.inner_cellIndicator_eq]; simp [hne]
  rw [hsum0, add_zero, M.inner_cellIndicator_eq]; simp

/-- For every choice of correction coefficients $\mathbf{c}$, the unnormalized SLOD function is
nonzero (its cell average on $T$ equals $1$). -/
theorem slodUnnorm_ne_zero (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    slodUnnorm E M S Vtilde hclosed T c ≠ 0 := by
  intro h0
  have hinner := congrArg (fun v ↦ ⟪v, M.cellIndicator T.1⟫_ℝ)
    (l2Proj_slodUnnorm E M S Vtilde hclosed hD T c)
  have hcoe0 : (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2) = 0 :=
    (congrArg Subtype.val h0).trans (W1p0 volume E.domain 2).coe_zero
  have hval0 : W1p.value (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2) = 0 :=
    (congrArg W1p.value hcoe0).trans w1p_value_zero
  have hlhs0 :
      ⟪M.l2Proj (W1p.value (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2)),
        M.cellIndicator T.1⟫_ℝ = 0 := by
    rw [hval0, M.l2Proj_zero, inner_zero_left]
  have hzero : (0 : ℝ) = H ^ (n + 1) :=
    hlhs0.symm.trans (hinner.trans (inner_sum_slod_cellIndicator_self E M S T c))
  exact (pow_pos M.meshSize_pos (n + 1)).ne hzero

/-- Strict positivity of the energy norm of the unnormalized SLOD function for every $\mathbf{c}$.
-/
theorem energyNorm_slodUnnorm_pos (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    0 < E.energyNorm (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2) :=
  lt_of_le_of_ne (E.energyNorm_nonneg _) (Ne.symm fun h0 ↦
    slodUnnorm_ne_zero E M S Vtilde hclosed hD T c ((E.energyNorm_eq_zero_iff _).mp h0))

/-- Every normalized SLOD basis function has unit energy norm:
$\|\hat{\theta}^{\mathrm{SLOD}}_{T,\ell}\|_a = 1$. -/
theorem energyNorm_slodNormalized (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    E.energyNorm (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2) = 1 := by
  have hpos := energyNorm_slodUnnorm_pos E M S Vtilde hclosed hD T c
  rw [coe_slodNormalized, E.energyNorm_smul, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- The SLOD stability weight $z_T$:
$z_T = (\Pi_\ell \hat{\theta}^{\mathrm{SLOD}}_{T,\ell}, \chi_T)_{L^2} /
(\chi_T, \chi_T)_{L^2}$. -/
noncomputable def slodStabilityWeight (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) : ℝ :=
  ⟪M.l2Proj (W1p.value (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2)),
      M.cellIndicator T.1⟫_ℝ /
    ⟪M.cellIndicator T.1, M.cellIndicator T.1⟫_ℝ

theorem slodStabilityWeight_def (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    slodStabilityWeight E M S Vtilde hclosed T c =
      ⟪M.l2Proj (W1p.value (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2)),
          M.cellIndicator T.1⟫_ℝ /
        ⟪M.cellIndicator T.1, M.cellIndicator T.1⟫_ℝ := by rfl

private lemma l2Proj_slodNormalized (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    M.l2Proj (W1p.value (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2)) =
      (E.energyNorm (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2))⁻¹ •
        (M.cellIndicator T.1 +
          ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K • M.cellIndicator K.1.1) := by
  calc M.l2Proj (W1p.value (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2))
      = M.l2Proj (W1p.value
          ((E.energyNorm (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2))⁻¹ •
            (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2))) :=
          congrArg (fun x ↦ M.l2Proj (W1p.value x)) (coe_slodNormalized E M S Vtilde hclosed T c)
    _ = M.l2Proj ((E.energyNorm (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2))⁻¹ •
          W1p.value (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2)) :=
          congrArg M.l2Proj (w1p_value_smul _ _)
    _ = (E.energyNorm (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2))⁻¹ •
          M.l2Proj (W1p.value (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2)) :=
          M.l2Proj_smul _ _
    _ = _ := congrArg (_ • ·) (l2Proj_slodUnnorm E M S Vtilde hclosed hD T c)

/-- Exact formula for the SLOD stability weight:
$z_T = \|\mathcal{E}_{\widetilde{\omega}}(\bar{\psi}^{\mathrm{LOD}}_{T,\ell} +
\Psi_{\mathbf{c}}^{(T)})\|_a^{-1}$. -/
theorem slodStabilityWeight_eq_inv_energyNorm
    (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    slodStabilityWeight E M S Vtilde hclosed T c =
      (E.energyNorm (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2))⁻¹ := by
  rw [slodStabilityWeight_def, l2Proj_slodNormalized E M S Vtilde hclosed hD T c,
    real_inner_smul_left, inner_sum_slod_cellIndicator_self E M S T c, M.inner_cellIndicator_eq]
  simp only [↓reduceIte]
  exact mul_div_cancel_right₀ _ (pow_ne_zero (n + 1) M.meshSize_pos.ne')

/-- Positivity of the SLOD stability weight $z_T > 0$. -/
theorem slodStabilityWeight_pos (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    0 < slodStabilityWeight E M S Vtilde hclosed T c := by
  rw [slodStabilityWeight_eq_inv_energyNorm E M S Vtilde hclosed hD T c]
  exact inv_pos.mpr (energyNorm_slodUnnorm_pos E M S Vtilde hclosed hD T c)

/-- Rescaled projection deviation identity:
$z_T^{-1} \Pi_\ell \hat{\theta}^{\mathrm{SLOD}}_{T,\ell} - \chi_T =
\sum_{K \in S \setminus \{T\}} c_K \chi_K$. -/
theorem slod_stability_rescaled_proj (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    (slodStabilityWeight E M S Vtilde hclosed T c)⁻¹ •
        M.l2Proj (W1p.value (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2)) -
      M.cellIndicator T.1 =
        ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K • M.cellIndicator K.1.1 := by
  have hpos := energyNorm_slodUnnorm_pos E M S Vtilde hclosed hD T c
  rw [slodStabilityWeight_eq_inv_energyNorm E M S Vtilde hclosed hD T c, inv_inv,
    l2Proj_slodNormalized E M S Vtilde hclosed hD T c, smul_smul, mul_inv_cancel₀ hpos.ne',
    one_smul, add_sub_cancel_left]

private lemma coeFn_sum_smul_cellIndicator
    {κ : Type*} (s : Finset κ) (f : κ → ℝ) (g : κ → ι) :
    ((∑ K ∈ s, f K • M.cellIndicator (g K) : Lp ℝ 2 (volume.restrict E.domSet)) : _ → ℝ) =ᵐ[
      volume.restrict E.domSet]
      fun x ↦ ∑ K ∈ s, f K *
        (M.cell (g K) : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  induction s using Finset.induction with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict E.domSet)] with x hx; simpa using hx
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a • M.cellIndicator (g a))
          (∑ K ∈ s, f K • M.cellIndicator (g K)),
        Lp.coeFn_smul (f a) (M.cellIndicator (g a)), M.cellIndicator_coeFn_ae (g a), ih] with
        x hadd hsmul hind hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hind, hih, Finset.sum_insert ha]

private lemma sum_indicator_eq_of_mem_cell (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) (K : {K : {K : ι // K ∈ S} // K ≠ T})
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hxK : x ∈ (M.cell K.1.1 : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (∑ L : {K : {K : ι // K ∈ S} // K ≠ T}, c L *
      (M.cell L.1.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) =
      c K := by
  rw [Finset.sum_eq_single K]
  · simp [hxK]
  · intro L _ hLK
    have hne : L.1.1 ≠ K.1.1 := fun h ↦ hLK (Subtype.ext (Subtype.ext h))
    have hdisj : Disjoint (M.cell K.1.1 : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (M.cell L.1.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [M.cell_def K.1.1, M.cell_def L.1.1]; exact M.pairwise_disjoint hne.symm
    have hnot : x ∉ (M.cell L.1.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      Set.disjoint_left.mp hdisj hxK
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ K) h

/-- Cell-average equivalence of the SLOD stability condition:
all cell averages of $z_T^{-1} \Pi_\ell \hat{\theta}^{\mathrm{SLOD}}_{T,\ell} - \chi_T$ have
magnitude at most $\delta_s$ if and only if $|c_K| \le \delta_s$ for every
$K \in S \setminus \{T\}$. -/
theorem slod_stability_cellAvg_iff (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ)
    {δs : ℝ} (hδs : 0 ≤ δs) :
    (∀ K : {K : {K : ι // K ∈ S} // K ≠ T}, |c K| ≤ δs) ↔
      ∀ j : ι,
        |⨍ x in (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          (((slodStabilityWeight E M S Vtilde hclosed T c)⁻¹ •
              M.l2Proj (W1p.value (slodNormalized E M S Vtilde hclosed T c :
                W1p volume E.domain 2)) -
            M.cellIndicator T.1 : Lp ℝ 2 (volume.restrict E.domSet)) : _ → ℝ) x| ≤ δs := by
  rw [slod_stability_rescaled_proj E M S Vtilde hclosed hD T c]
  have havg : ∀ j : ι,
      (⨍ x in (M.cell j : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ((∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K • M.cellIndicator K.1.1 :
          Lp ℝ 2 (volume.restrict E.domSet)) : _ → ℝ) x) =
      if hj : j ∈ S then
        if hne : (⟨j, hj⟩ : {K : ι // K ∈ S}) ≠ T then c ⟨⟨j, hj⟩, hne⟩ else 0
      else 0 := by
    intro j
    rw [setAverage_eq, smul_eq_mul, M.volume_real_cell j, ← M.inner_cellIndicator_eq_setIntegral,
      sum_inner]
    simp only [real_inner_smul_left, M.inner_cellIndicator_eq]
    split_ifs with hj hne
    · rw [Finset.sum_eq_single (⟨⟨j, hj⟩, hne⟩ : {K : {K : ι // K ∈ S} // K ≠ T})]
      · simp only [↓reduceIte]; field_simp [pow_ne_zero (n + 1) M.meshSize_pos.ne']
      · intro K _ hK
        have hne' : K.1.1 ≠ j := fun h ↦ hK (Subtype.ext (Subtype.ext h))
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun K _ ↦ by
        have hne' : K.1.1 ≠ j := fun h ↦ K.2 (Subtype.ext (by rw [h, ← not_not.mp hne]))
        simp [hne'], mul_zero]
    · rw [Finset.sum_eq_zero fun K _ ↦ by
        have hne' : K.1.1 ≠ j := fun h ↦ hj (h ▸ K.1.2)
        simp [hne'], mul_zero]
  simp_rw [havg]
  constructor
  · intro hc j; split_ifs with hj hne
    · exact hc ⟨⟨j, hj⟩, hne⟩
    · simpa using hδs
    · simpa using hδs
  · intro hall K
    have hK := hall K.1.1
    split_ifs at hK with hj hne
    · exact hK
    · exact absurd K.2 hne
    · exact absurd K.1.2 hj

/-- **$L^\infty$ equivalence of the SLOD stability condition**:
$\|z_T^{-1} \Pi_\ell \hat{\theta}^{\mathrm{SLOD}}_{T,\ell} - \chi_T\|_{L^\infty(\Omega)} \le
\delta_s \iff \forall K \in S \setminus \{T\},\ |c_K| \le \delta_s$. -/
theorem slod_stability_linfty_iff (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ)
    {δs : ℝ} (hδs : 0 ≤ δs) :
    eLpNorm
        ((slodStabilityWeight E M S Vtilde hclosed T c)⁻¹ •
            M.l2Proj (W1p.value (slodNormalized E M S Vtilde hclosed T c :
              W1p volume E.domain 2)) -
          M.cellIndicator T.1) ⊤ (volume.restrict E.domSet) ≤ ENNReal.ofReal δs ↔
      ∀ K : {K : {K : ι // K ∈ S} // K ≠ T}, |c K| ≤ δs := by
  rw [slod_stability_rescaled_proj E M S Vtilde hclosed hD T c]
  let g : Lp ℝ 2 (volume.restrict E.domSet) :=
    ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K • M.cellIndicator K.1.1
  have hcoe := coeFn_sum_smul_cellIndicator E M Finset.univ c (fun K ↦ K.1.1)
  change eLpNorm g ⊤ (volume.restrict E.domSet) ≤ ENNReal.ofReal δs ↔ _
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
  constructor
  · intro hle K
    have hae_bound : ∀ᵐ x ∂volume.restrict E.domSet, ‖(g : _ → ℝ) x‖ₑ ≤ ENNReal.ofReal δs := by
      filter_upwards [ae_le_eLpNormEssSup (f := (g : _ → ℝ))
        (μ := volume.restrict E.domSet)] with x hx
      exact hx.trans hle
    have hcomb : ∀ᵐ x ∂volume.restrict (M.cell K.1.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ‖c K‖ₑ ≤ ENNReal.ofReal δs := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (M.cell_subset_dom K.1.1) hae_bound,
        ae_restrict_of_ae_restrict_of_subset (M.cell_subset_dom K.1.1) hcoe,
        ae_restrict_mem (M.cell K.1.1).isOpen.measurableSet] with x hbx hcx hxK
      rwa [hcx, sum_indicator_eq_of_mem_cell E M S T c K hxK] at hbx
    have hvol_ne : volume.restrict (M.cell K.1.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ 0 := by
      intro h0
      have hu : (volume.restrict (M.cell K.1.1 : Set (EuclideanSpace ℝ (Fin (n + 1))))) univ = 0 :=
        by rw [h0]; rfl
      rw [Measure.restrict_apply_univ, M.volume_cell K.1.1] at hu
      exact (ENNReal.ofReal_pos.mpr (pow_pos M.meshSize_pos (n + 1))).ne' hu
    have : NeZero (volume.restrict (M.cell K.1.1 : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      ⟨hvol_ne⟩
    obtain ⟨_, hx⟩ := hcomb.exists
    rw [Real.eNorm_eq_ofReal_abs] at hx
    exact (ENNReal.ofReal_le_ofReal_iff hδs).mp hx
  · intro hc
    refine eLpNormEssSup_le_of_ae_bound (C := δs) ?_
    filter_upwards [hcoe] with x hx
    rw [hx]
    by_cases hex : ∃ K : {K : {K : ι // K ∈ S} // K ≠ T},
        x ∈ (M.cell K.1.1 : Set (EuclideanSpace ℝ (Fin (n + 1))))
    · rcases hex with ⟨K, hxK⟩
      rw [sum_indicator_eq_of_mem_cell E M S T c K hxK, Real.norm_eq_abs]; exact hc K
    · push Not at hex
      rw [Finset.sum_eq_zero fun L _ ↦ by simp [hex L], norm_zero]; exact hδs

end SLODBasisAndStability

end Papers.arxiv_2407_18671
