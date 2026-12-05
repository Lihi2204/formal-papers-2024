module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu Popescu, "Noncommutative domains,
   universal operator models, and operator algebras, II", arXiv:2404.09073,
   https://arxiv.org/abs/2404.09073. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09073.UniversalModel
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry
public import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Cyclic Spans, Reducing Subspaces, and Uniqueness of Multi-Analytic Representations

Tensor subspace Fourier-slice calculus on $F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{K}$,
the cyclic-span formula, characterization of jointly reducing subspaces
(Corollary 2.9), multi-analytic operators, supports, coincidence, uniqueness of multi-analytic
factorizations, and essential uniqueness of Beurling–Lax–Halmos representations, from Gelu Popescu,
*Noncommutative domains, universal operator models, and operator algebras, II*
(`arXiv:2404.09073v1`), verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_09073

open Filter Topology ContinuousLinearMap HilbertTensor
open scoped InnerProductSpace InnerProduct ComplexConjugate

universe u v w

/-! ### Tensor Subspace and Fourier-Slice Helpers -/

section TensorSubspace

variable (n : ℕ) (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The closed tensor subspace $F^2(H_n) \mathbin{\widehat{\otimes}} E \subseteq
F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{K}$. -/
noncomputable def fockTensorSubspace (E : Submodule ℂ K) :
    Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K) :=
  (Submodule.span ℂ {z | ∃ (α : FreeMonoid (Fin n)) (h : K), h ∈ E ∧
    z = tmul ℂ (fockBasisVec n α) h}).topologicalClosure

theorem fockTensorSubspace_def (E : Submodule ℂ K) :
    fockTensorSubspace n K E = (Submodule.span ℂ {z | ∃ (α : FreeMonoid (Fin n)) (h : K),
      h ∈ E ∧ z = tmul ℂ (fockBasisVec n α) h}).topologicalClosure := by rfl

theorem isClosed_fockTensorSubspace (E : Submodule ℂ K) :
    IsClosed (fockTensorSubspace n K E : Set (HilbertTensor ℂ (FullFockSpace n) K)) :=
  Submodule.isClosed_topologicalClosure _

theorem tmul_fockBasisVec_mem_fockTensorSubspace {E : Submodule ℂ K} (α : FreeMonoid (Fin n))
    {h : K} (hh : h ∈ E) : tmul ℂ (fockBasisVec n α) h ∈ fockTensorSubspace n K E :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨α, h, hh, rfl⟩)

theorem tmul_mem_fockTensorSubspace {E : Submodule ℂ K} (x : FullFockSpace n) {h : K}
    (hh : h ∈ E) : tmul ℂ x h ∈ fockTensorSubspace n K E := by
  have hs := (tmulLeft ℂ h).hasSum ((fockHilbertBasis n).hasSum_repr x)
  rw [tmulLeft_apply] at hs
  refine (isClosed_fockTensorSubspace n K E).mem_of_tendsto hs (Eventually.of_forall fun _ ↦
    Submodule.sum_mem _ fun α _ ↦ ?_)
  rw [map_smul, tmulLeft_apply, fockHilbertBasis_apply]
  exact Submodule.smul_mem _ _ (tmul_fockBasisVec_mem_fockTensorSubspace n K α hh)

theorem fockTensorSubspace_mono {E₁ E₂ : Submodule ℂ K} (h : E₁ ≤ E₂) :
    fockTensorSubspace n K E₁ ≤ fockTensorSubspace n K E₂ :=
  Submodule.topologicalClosure_mono (Submodule.span_mono fun _ ⟨α, k, hk, hz⟩ ↦ ⟨α, k, h hk, hz⟩)

theorem mapL_id_mem_fockTensorSubspace {E : Submodule ℂ K}
    (S : FullFockSpace n →L[ℂ] FullFockSpace n)
    {φ : HilbertTensor ℂ (FullFockSpace n) K} (hφ : φ ∈ fockTensorSubspace n K E) :
    mapL S (.id ℂ K) φ ∈ fockTensorSubspace n K E := by
  refine (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    ((isClosed_fockTensorSubspace n K E).preimage (mapL S (.id ℂ K)).continuous) :
      fockTensorSubspace n K E ≤ (fockTensorSubspace n K E).comap (mapL S (.id ℂ K)).toLinearMap) hφ
  rintro _ ⟨_, _, hh, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, coe_coe, mapL_tmul, id_apply]
  exact tmul_mem_fockTensorSubspace n K _ hh

variable [CompleteSpace K]

/-- The $\alpha$-th Fourier-coordinate extraction map sending $x \otimes k \mapsto x_\alpha k$. -/
noncomputable def fockCoord (α : FreeMonoid (Fin n)) :
    HilbertTensor ℂ (FullFockSpace n) K →L[ℂ] K :=
  (tmulRight ℂ (fockBasisVec n α)).adjoint

theorem fockCoord_def (α : FreeMonoid (Fin n)) :
    fockCoord n K α = (tmulRight ℂ (fockBasisVec n α)).adjoint := by rfl

@[simp] theorem fockCoord_adjoint (α : FreeMonoid (Fin n)) :
    (fockCoord n K α).adjoint = tmulRight ℂ (fockBasisVec n α) := by
  rw [fockCoord_def, adjoint_adjoint]

@[simp] theorem fockCoord_tmul (α : FreeMonoid (Fin n)) (x : FullFockSpace n) (k : K) :
    fockCoord n K α (tmul ℂ x k) = x α • k := ext_inner_left ℂ fun _ ↦ by
  rw [fockCoord_def, adjoint_inner_right, tmulRight_apply, inner_tmul, inner_fockBasisVec_left,
    inner_smul_right]

theorem fockCoord_tmul_fockBasisVec (α β : FreeMonoid (Fin n)) (k : K) :
    fockCoord n K α (tmul ℂ (fockBasisVec n β) k) = if α = β then k else 0 := by
  rw [fockCoord_tmul, fockBasisVec_apply]; by_cases h : α = β <;> simp [h]

theorem fockCoord_comp_mapL_id {L : Type v} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (α : FreeMonoid (Fin n)) (T : K →L[ℂ] L) :
    fockCoord n L α ∘L mapL (.id ℂ (FullFockSpace n)) T = T ∘L fockCoord n K α :=
  hom_ext fun _ _ ↦ by simp

/-- Fourier expansion $\varphi = \sum_{\alpha \in \mathbb{F}_n^+} e_\alpha \otimes h_\alpha$. -/
theorem hasSum_tmul_fockCoord (φ : HilbertTensor ℂ (FullFockSpace n) K) :
    HasSum (fun α ↦ tmul ℂ (fockBasisVec n α) (fockCoord n K α φ)) φ := by
  let b : FreeMonoid (Fin n) → ℝ := fun _ ↦ 1
  have hb : HasPositiveBoundedWeights b := (hasPositiveBoundedWeights_iff b).mpr
    ⟨rfl, fun _ ↦ zero_lt_one, fun _ ↦ ⟨1, by rintro _ ⟨_, rfl⟩; simp [b]⟩⟩
  refine (hasSum_berezin_tensorModel_apply b hb K φ).congr_fun fun α ↦ ?_
  have hop : (b α : ℂ) • (wordOp (tensorModel b hb K) α * mapL (vacProj n) (.id ℂ K) *
      (wordOp (tensorModel b hb K) α)†) = tmulRight ℂ (fockBasisVec n α) ∘L fockCoord n K α := by
    refine hom_ext fun x _ ↦ ?_
    have hber := berezinTerm_weightedLeftCreation_apply b hb α x
    simp only [smul_apply, mul_apply_eq_comp] at hber ⊢
    rw [wordOp_mapL_id, adjoint_mapL_id_right, mapL_tmul, mapL_tmul, mapL_tmul, id_apply, id_apply,
      id_apply, comp_apply, fockCoord_tmul, tmulRight_apply, ← smul_tmul', hber, smul_tmul]
  simpa only [comp_apply, tmulRight_apply] using (DFunLike.congr_fun hop φ).symm

/-- The vacuum-slice extraction map sending $x \otimes k \mapsto x_1 k$. -/
noncomputable def vacSlice : HilbertTensor ℂ (FullFockSpace n) K →L[ℂ] K := fockCoord n K 1

theorem vacSlice_def : vacSlice n K = fockCoord n K 1 := by rfl

@[simp] theorem vacSlice_adjoint : (vacSlice n K).adjoint = tmulRight ℂ (fockVac n) := by
  rw [vacSlice_def, fockCoord_adjoint, fockVac_def]

@[simp] theorem vacSlice_tmul (x : FullFockSpace n) (k : K) :
    vacSlice n K (tmul ℂ x k) = x 1 • k := fockCoord_tmul n K 1 x k

theorem vacSlice_tmul_fockVac (k : K) : vacSlice n K (tmul ℂ (fockVac n) k) = k := by
  simp [vacSlice_tmul, fockVac_def]

theorem mapL_vacProj_id_apply (z : HilbertTensor ℂ (FullFockSpace n) K) :
    mapL (vacProj n) (.id ℂ K) z = tmul ℂ (fockVac n) (vacSlice n K z) := by
  simpa only [comp_apply, tmulRight_apply] using DFunLike.congr_fun
    (hom_ext (fun _ _ ↦ by simp) :
      mapL (vacProj n) (.id ℂ K) = tmulRight ℂ (fockVac n) ∘L vacSlice n K) z

theorem norm_mapL_vacProj_id_apply (z : HilbertTensor ℂ (FullFockSpace n) K) :
    ‖mapL (vacProj n) (.id ℂ K) z‖ = ‖vacSlice n K z‖ := by
  rw [mapL_vacProj_id_apply, norm_tmul, fockVac_def, norm_fockBasisVec, one_mul]

/-- The closed vacuum-slice range $\overline{(P_{\mathbb{C} e_1} \otimes I_{\mathcal{K}}) M}$. -/
noncomputable def vacSliceRange (M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K)) :
    Submodule ℂ K := (M.map (vacSlice n K).toLinearMap).topologicalClosure

theorem vacSliceRange_def (M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K)) :
    vacSliceRange n K M = (M.map (vacSlice n K).toLinearMap).topologicalClosure := by rfl

theorem isClosed_vacSliceRange (M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K)) :
    IsClosed (vacSliceRange n K M : Set K) := Submodule.isClosed_topologicalClosure _

theorem vacSliceRange_topologicalClosure (M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K)) :
    vacSliceRange n K M.topologicalClosure = vacSliceRange n K M := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_ (isClosed_vacSliceRange n K M))
    (Submodule.topologicalClosure_mono (Submodule.map_mono (Submodule.le_topologicalClosure M)))
  rintro _ ⟨z, hz, rfl⟩
  exact image_closure_subset_closure_image (vacSlice n K).continuous ⟨z, hz, rfl⟩

/-- `fockTensorSubspace n K E` is characterized by membership of all Fourier coordinates in `E`. -/
theorem mem_fockTensorSubspace_iff_forall_coord {E : Submodule ℂ K} (hE : IsClosed (E : Set K))
    {φ : HilbertTensor ℂ (FullFockSpace n) K} :
    φ ∈ fockTensorSubspace n K E ↔ ∀ α : FreeMonoid (Fin n), fockCoord n K α φ ∈ E := by
  refine ⟨fun hφ α ↦ ?_, fun hcoord ↦ (isClosed_fockTensorSubspace n K E).mem_of_tendsto
    (hasSum_tmul_fockCoord n K φ) (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun α _ ↦
      tmul_fockBasisVec_mem_fockTensorSubspace n K α (hcoord α))⟩
  refine (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (hE.preimage (fockCoord n K α).continuous) :
      fockTensorSubspace n K E ≤ E.comap (fockCoord n K α).toLinearMap) hφ
  rintro _ ⟨_, _, hh, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, coe_coe, fockCoord_tmul_fockBasisVec]
  split_ifs <;> [exact hh; exact E.zero_mem]

/-- `I ⊗ E.subtypeL` is a linear isometry when `E` is a closed subspace of `K`. -/
noncomputable def fockTensorSubtypeIsometry {E : Submodule ℂ K} (hE : IsClosed (E : Set K)) :
    HilbertTensor ℂ (FullFockSpace n) E →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) K where
  toLinearMap := (mapL (.id ℂ (FullFockSpace n)) E.subtypeL).toLinearMap
  norm_map' w := by
    have := hE.completeSpace_coe
    have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hE
    have hleft : (mapL (.id ℂ (FullFockSpace n)) E.subtypeL).adjoint ∘L
        mapL (.id ℂ (FullFockSpace n)) E.subtypeL =
        .id ℂ (HilbertTensor ℂ (FullFockSpace n) E) := by
      rw [adjoint_mapL_id_left, ← mapL_comp, id_comp, Submodule.adjoint_subtypeL,
        show E.orthogonalProjectionOnto ∘L E.subtypeL = .id ℂ E by
          ext x; exact congrArg Subtype.val
            (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x), mapL_id_id]
    have hre := congrArg Complex.re (show ⟪mapL (.id ℂ (FullFockSpace n)) E.subtypeL w,
      mapL (.id ℂ (FullFockSpace n)) E.subtypeL w⟫_ℂ = ⟪w, w⟫_ℂ by
      rw [← adjoint_inner_right, ← comp_apply, hleft, id_apply])
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
    have hsq : ‖mapL (.id ℂ (FullFockSpace n)) E.subtypeL w‖ ^ 2 = ‖w‖ ^ 2 := by exact_mod_cast hre
    change ‖mapL (.id ℂ (FullFockSpace n)) E.subtypeL w‖ = ‖w‖
    nlinarith [norm_nonneg (mapL (.id ℂ (FullFockSpace n)) E.subtypeL w), norm_nonneg w]

/-- `fockTensorSubspace n K E` equals the range of `I ⊗ E.subtypeL` when `E` is closed. -/
theorem fockTensorSubspace_eq_range {E : Submodule ℂ K} (hE : IsClosed (E : Set K)) :
    fockTensorSubspace n K E =
      LinearMap.range (mapL (.id ℂ (FullFockSpace n)) E.subtypeL).toLinearMap := by
  have := hE.completeSpace_coe
  have hcl : IsClosed (LinearMap.range (mapL (.id ℂ (FullFockSpace n)) E.subtypeL).toLinearMap :
      Set (HilbertTensor ℂ (FullFockSpace n) K)) :=
    (fockTensorSubtypeIsometry n K hE).isometry.isClosedEmbedding.isClosed_range
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hcl) ?_
  · rintro _ ⟨α, h, hh, rfl⟩; exact ⟨tmul ℂ (fockBasisVec n α) ⟨h, hh⟩, by simp⟩
  · rintro _ ⟨z, rfl⟩
    refine (mem_fockTensorSubspace_iff_forall_coord n K hE).mpr fun α ↦ ?_
    have hcomp := DFunLike.congr_fun (fockCoord_comp_mapL_id n E α E.subtypeL) z
    simp only [comp_apply, Submodule.subtypeL_apply] at hcomp
    change fockCoord n K α (mapL (.id ℂ (FullFockSpace n)) E.subtypeL z) ∈ E
    rw [hcomp]; exact (fockCoord n E α z).2

theorem fockTensorSubspace_eq_top_iff {E : Submodule ℂ K} (hE : IsClosed (E : Set K)) :
    fockTensorSubspace n K E = ⊤ ↔ E = ⊤ := by
  refine ⟨fun htop ↦ eq_top_iff.mpr fun k _ ↦ ?_, fun htop ↦ eq_top_iff.mpr fun _ _ ↦
    (mem_fockTensorSubspace_iff_forall_coord n K hE).mpr fun _ ↦ htop ▸ trivial⟩
  have hc := (mem_fockTensorSubspace_iff_forall_coord n K hE).mp
    (htop ▸ Submodule.mem_top (x := tmul ℂ (fockVac n) k)) 1
  rwa [← vacSlice_def, vacSlice_tmul_fockVac] at hc

/-- Orthogonal complement distributes over `fockTensorSubspace`:
`(F^2(H_n) ⊗ E)ᗮ = F^2(H_n) ⊗ Eᗮ`. -/
theorem orthogonal_fockTensorSubspace (E : Submodule ℂ K) :
    (fockTensorSubspace n K E)ᗮ = fockTensorSubspace n K Eᗮ := by
  ext φ
  rw [Submodule.mem_orthogonal, mem_fockTensorSubspace_iff_forall_coord n K E.isClosed_orthogonal]
  refine ⟨fun hφ α _ hh ↦ ?_, fun hcoord _ hu ↦ ?_⟩
  · have h0 := hφ _ (tmul_fockBasisVec_mem_fockTensorSubspace n K α hh)
    rwa [← tmulRight_apply, ← fockCoord_adjoint, adjoint_inner_left] at h0
  · refine inner_eq_zero_symm.mp ((Submodule.mem_orthogonal_singleton_iff_inner_right).mp
      ((Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (Submodule.span ℂ {φ}).isClosed_orthogonal :
          fockTensorSubspace n K E ≤ (Submodule.span ℂ {φ})ᗮ) hu))
    rintro _ ⟨α, h, hh, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have h0 : ⟪h, fockCoord n K α φ⟫_ℂ = 0 := hcoord α h hh
    rw [fockCoord_def, adjoint_inner_right, tmulRight_apply] at h0; exact inner_eq_zero_symm.mp h0

/-- The orthogonal projection onto `fockTensorSubspace n K E` equals `I ⊗ P_E`. -/
theorem starProjection_fockTensorSubspace {E : Submodule ℂ K} (hE : IsClosed (E : Set K)) :
    have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_fockTensorSubspace n K E)
    have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hE
    (fockTensorSubspace n K E).starProjection =
      mapL (.id ℂ (FullFockSpace n)) E.starProjection := by
  have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_fockTensorSubspace n K E)
  have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hE
  refine hom_ext fun x k ↦ ?_
  conv_lhs => rw [(E.starProjection_add_starProjection_orthogonal k).symm, tmul_add, map_add]
  have h1 := Submodule.starProjection_eq_self_iff.mpr
    (tmul_mem_fockTensorSubspace n K x (E.starProjection_apply_mem k))
  have h2 : (fockTensorSubspace n K E).starProjection (tmul ℂ x (Eᗮ.starProjection k)) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, orthogonal_fockTensorSubspace]
    exact tmul_mem_fockTensorSubspace n K x (Eᗮ.starProjection_apply_mem k)
  rw [h1, h2, add_zero, mapL_tmul, id_apply]

/-- Canonical unitary $F^2(H_n) \mathbin{\widehat{\otimes}} E \simeq F^2(H_n) \otimes E$. -/
noncomputable def fockTensorSubspaceEquiv {E : Submodule ℂ K} (hE : IsClosed (E : Set K)) :
    HilbertTensor ℂ (FullFockSpace n) E ≃ₗᵢ[ℂ] fockTensorSubspace n K E :=
  (fockTensorSubtypeIsometry n K hE).equivRange.trans
    (LinearIsometryEquiv.ofEq _ _ (fockTensorSubspace_eq_range n K hE).symm)

@[simp] theorem coe_fockTensorSubspaceEquiv {E : Submodule ℂ K} (hE : IsClosed (E : Set K))
    (z : HilbertTensor ℂ (FullFockSpace n) E) :
    (fockTensorSubspaceEquiv n K hE z : HilbertTensor ℂ (FullFockSpace n) K) =
      mapL (.id ℂ (FullFockSpace n)) E.subtypeL z := by rfl

end TensorSubspace

/-! ### Cyclic Span of a Jointly Co-Invariant Subspace -/

section CyclicSpan

variable {n : ℕ} (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
variable (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The closed cyclic span $\overline{\mathrm{span}}\{(W_\alpha \otimes I_{\mathcal{K}}) M :
\alpha \in \mathbb{F}_n^+\}$ generated by a subspace $M$. -/
noncomputable def cyclicSpan (M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K)) :
    Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K) :=
  (Submodule.span ℂ {z | ∃ (α : FreeMonoid (Fin n)) (m : HilbertTensor ℂ (FullFockSpace n) K),
    m ∈ M ∧ z = wordOp (tensorModel b hb K) α m}).topologicalClosure

theorem cyclicSpan_def (M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K)) :
    cyclicSpan b hb K M = (Submodule.span ℂ {z | ∃ (α : FreeMonoid (Fin n))
      (m : HilbertTensor ℂ (FullFockSpace n) K),
        m ∈ M ∧ z = wordOp (tensorModel b hb K) α m}).topologicalClosure := by rfl

theorem isClosed_cyclicSpan (M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K)) :
    IsClosed (cyclicSpan b hb K M : Set (HilbertTensor ℂ (FullFockSpace n) K)) :=
  Submodule.isClosed_topologicalClosure _

theorem le_cyclicSpan (M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K)) :
    M ≤ cyclicSpan b hb K M := fun m hm ↦
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, m, hm, by simp⟩)

theorem wordOp_mem_cyclicSpan (M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K))
    (α : FreeMonoid (Fin n)) {z : HilbertTensor ℂ (FullFockSpace n) K}
    (hz : z ∈ cyclicSpan b hb K M) : wordOp (tensorModel b hb K) α z ∈ cyclicSpan b hb K M := by
  refine (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    ((isClosed_cyclicSpan b hb K M).preimage (wordOp (tensorModel b hb K) α).continuous) :
      cyclicSpan b hb K M ≤
        (cyclicSpan b hb K M).comap (wordOp (tensorModel b hb K) α).toLinearMap) hz
  rintro _ ⟨β, m, hm, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, coe_coe, ← mul_apply_eq_comp, ← wordOp_mul]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨α * β, m, hm, rfl⟩)

/-- Cyclic-span identity: for a jointly co-invariant subspace $M$ of
$\mathbf{W} \otimes I_{\mathcal{K}}$,
$\overline{\mathrm{span}}\{(W_\alpha \otimes I) M : \alpha \in \mathbb{F}_n^+\} =
F^2(H_n) \mathbin{\widehat{\otimes}} \overline{(P_{\mathbb{C} e_1} \otimes I) M}$. -/
theorem proposition_cyclic_span_eq [CompleteSpace K] (hadm : IsAdmissible b)
    {M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K)}
    (hM : IsJointCoinvariant (tensorModel b hb K) M) :
    cyclicSpan b hb K M = fockTensorSubspace n K (vacSliceRange n K M) := by
  have hword_adj : ∀ (α : FreeMonoid (Fin n)) {m : HilbertTensor ℂ (FullFockSpace n) K},
      m ∈ M → (wordOp (tensorModel b hb K) α).adjoint m ∈ M := fun α ↦ by
    induction α using FreeMonoid.mulRecOn with
    | one => intro _ hm; simpa [one_def, adjoint_id] using hm
    | of_mul i _ ih =>
      intro m hm; rw [wordOp_adjoint_mul, wordOp_of, mul_apply_eq_comp]
      exact ih (((isJointCoinvariant_iff _ M).mp hM).2 i m hm)
  have hvac_adj : ∀ (β : FreeMonoid (Fin n)) (φ : HilbertTensor ℂ (FullFockSpace n) K),
      vacSlice n K ((wordOp (tensorModel b hb K) β).adjoint φ) =
        (((Real.sqrt (b β))⁻¹ : ℝ) : ℂ) • fockCoord n K β φ := fun β φ ↦ by
    refine DFunLike.congr_fun (hom_ext fun _ _ ↦ ?_ :
      vacSlice n K ∘L (wordOp (tensorModel b hb K) β).adjoint =
        (((Real.sqrt (b β))⁻¹ : ℝ) : ℂ) • fockCoord n K β) φ
    simp only [comp_apply, smul_apply, wordOp_mapL_id, adjoint_mapL_id_right, mapL_tmul, id_apply,
      vacSlice_tmul, fockCoord_tmul, smul_smul]; congr 1
    rw [← inner_fockBasisVec_left, ← fockVac_def, adjoint_inner_right,
      wordOp_weightedLeftCreation_apply_vac, inner_smul_left, Complex.conj_ofReal,
      inner_fockBasisVec_left]
  refine le_antisymm ?_ ?_
  · have hMsub : M ≤ fockTensorSubspace n K (vacSliceRange n K M) := fun φ hφ ↦
      (mem_fockTensorSubspace_iff_forall_coord n K (isClosed_vacSliceRange n K M)).mpr fun β ↦ by
        have hv : vacSlice n K ((wordOp (tensorModel b hb K) β).adjoint φ) ∈ vacSliceRange n K M :=
          Submodule.le_topologicalClosure _ ⟨_, hword_adj β hφ, rfl⟩
        rw [hvac_adj] at hv; have hsm := Submodule.smul_mem _ (Real.sqrt (b β) : ℂ) hv
        rwa [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hb.pos β)).ne',
          Complex.ofReal_one, one_smul] at hsm
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_fockTensorSubspace n K _)
    rintro _ ⟨_, _, hm, rfl⟩
    rw [wordOp_mapL_id]; exact mapL_id_mem_fockTensorSubspace n K _ (hMsub hm)
  · have hvac_cl : ∀ h ∈ vacSliceRange n K M, tmul ℂ (fockVac n) h ∈ cyclicSpan b hb K M := by
      have hsub : vacSliceRange n K M ≤
          (cyclicSpan b hb K M).comap (tmulRight ℂ (fockVac n)).toLinearMap := by
        refine Submodule.topologicalClosure_minimal _ ?_
          ((isClosed_cyclicSpan b hb K M).preimage (tmulRight ℂ (fockVac n)).continuous)
        rintro _ ⟨g, hg, rfl⟩
        rw [Submodule.mem_comap, coe_coe, tmulRight_apply]
        change tmul ℂ (fockVac n) (vacSlice n K g) ∈ cyclicSpan b hb K M
        rw [← mapL_vacProj_id_apply]
        refine (isClosed_cyclicSpan b hb K M).mem_of_tendsto
          (tendsto_defectPartialSum_tensorModel_apply b hb K hadm g) (Eventually.of_forall fun _ ↦
            by
              rw [defectPartialSum_def, sum_apply]; refine Submodule.sum_mem _ fun _ _ ↦ ?_
              rw [sum_apply]; refine Submodule.sum_mem _ fun α _ ↦ ?_
              rw [smul_apply, mul_apply_eq_comp]
              exact Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
                (Submodule.subset_span ⟨α, (wordOp (tensorModel b hb K) α).adjoint g,
                  hword_adj α hg, rfl⟩)))
      exact fun _ hh ↦ by simpa only [Submodule.mem_comap, coe_coe, tmulRight_apply] using hsub hh
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_cyclicSpan b hb K M)
    rintro _ ⟨α, h, hh, rfl⟩
    have hw := wordOp_mem_cyclicSpan b hb K M α (hvac_cl h hh)
    rw [wordOp_mapL_id, mapL_tmul, id_apply, wordOp_weightedLeftCreation_apply_vac,
      smul_tmul'] at hw
    have hsm := Submodule.smul_mem _ (Real.sqrt (b α) : ℂ) hw
    rwa [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hb.pos α)).ne',
      Complex.ofReal_one, one_smul] at hsm

end CyclicSpan

/-! ### Jointly Reducing Subspaces -/

section JointReducing

variable {n : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A closed subspace $M \subseteq \mathcal{H}$ is jointly reducing for an operator tuple $T$
if it is closed and reduces each $T_i$. -/
def IsJointReducing (T : Fin n → (H →L[ℂ] H)) (M : Submodule ℂ H) : Prop :=
  IsClosed (M : Set H) ∧ ∀ i : Fin n, M.IsReducing (T i).toLinearMap

theorem isJointReducing_iff (T : Fin n → (H →L[ℂ] H)) (M : Submodule ℂ H) :
    IsJointReducing T M ↔ IsClosed (M : Set H) ∧ ∀ i : Fin n, M.IsReducing (T i).toLinearMap := by
  rfl

theorem isJointReducing_iff_invariant_coinvariant [CompleteSpace H] (T : Fin n → (H →L[ℂ] H))
    (M : Submodule ℂ H) :
    IsJointReducing T M ↔ IsJointInvariant T M ∧ IsJointCoinvariant T M := by
  rw [isJointReducing_iff, isJointInvariant_iff, isJointCoinvariant_iff]
  constructor
  · rintro ⟨hM, hred⟩; have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hM
    exact ⟨⟨hM, fun i _ hx ↦ (hred i).mem_invtSubmodule hx⟩, ⟨hM, fun i _ hx ↦
      ((isReducing_iff_mem_invtSubmodule_adjoint (A := T i)).mp (hred i)).2 hx⟩⟩
  · rintro ⟨⟨hM, hinv⟩, ⟨-, hcoinv⟩⟩; have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hM
    exact ⟨hM, fun i ↦ (isReducing_iff_mem_invtSubmodule_adjoint (A := T i)).mpr
      ⟨fun _ hx ↦ hinv i _ hx, fun _ hx ↦ hcoinv i _ hx⟩⟩

/-- Characterization of jointly reducing subspaces of $\mathbf{W} \otimes I_{\mathcal{K}}$
(Corollary 2.9): $M$ is jointly reducing iff $M = F^2(H_n) \mathbin{\widehat{\otimes}} E$ for
a closed subspace $E \subseteq \mathcal{K}$. -/
theorem corollary_reducing_subspace_iff {b : FreeMonoid (Fin n) → ℝ}
    (hb : HasPositiveBoundedWeights b) (hadm : IsAdmissible b)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) K)) :
    IsJointReducing (tensorModel b hb K) M ↔
      ∃ E : Submodule ℂ K, IsClosed (E : Set K) ∧ M = fockTensorSubspace n K E := by
  constructor
  · intro hred
    obtain ⟨hinv, hcoinv⟩ := (isJointReducing_iff_invariant_coinvariant _ M).mp hred
    obtain ⟨hMcl, hMinv⟩ := (isJointInvariant_iff _ M).mp hinv
    refine ⟨vacSliceRange n K M, isClosed_vacSliceRange n K M, ?_⟩
    rw [← proposition_cyclic_span_eq b hb K hadm hcoinv]
    refine le_antisymm (le_cyclicSpan b hb K M)
      (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hMcl)
    rintro _ ⟨α, m, hm, rfl⟩
    induction α using FreeMonoid.mulRecOn with
    | one => simpa using hm
    | of_mul i _ ih => rw [wordOp_mul, wordOp_of, mul_apply_eq_comp]; exact hMinv i _ ih
  · rintro ⟨E, -, rfl⟩
    rw [isJointReducing_iff_invariant_coinvariant, isJointInvariant_iff, isJointCoinvariant_iff]
    refine ⟨⟨isClosed_fockTensorSubspace n K E, fun i _ hφ ↦
      mapL_id_mem_fockTensorSubspace n K (weightedLeftCreation b hb i) hφ⟩,
      ⟨isClosed_fockTensorSubspace n K E, fun i _ hφ ↦ ?_⟩⟩
    rw [adjoint_mapL_id_right]
    exact mapL_id_mem_fockTensorSubspace n K (weightedLeftCreation b hb i).adjoint hφ

end JointReducing

/-! ### Multi-Analytic Operators, Supports, and Coincidence -/

section MultiAnalytic

variable {n : ℕ} {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Multi-analyticity of $A : F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{H} \to \mathcal{K}$
with respect to $\mathbf{W}$ and $Y$: $A (W_i \otimes I_{\mathcal{H}}) = Y_i A$ for every $i$. -/
def IsMultiAnalytic (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (Y : Fin n → (K →L[ℂ] K)) (A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K) : Prop :=
  ∀ i : Fin n, A ∘L tensorModel b hb H i = Y i ∘L A

theorem isMultiAnalytic_iff (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (Y : Fin n → (K →L[ℂ] K)) (A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K) :
    IsMultiAnalytic b hb Y A ↔ ∀ i : Fin n, A ∘L tensorModel b hb H i = Y i ∘L A := by rfl

theorem IsMultiAnalytic.wordOp {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b}
    {Y : Fin n → (K →L[ℂ] K)} {A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K}
    (hA : IsMultiAnalytic b hb Y A) (α : FreeMonoid (Fin n)) :
    A ∘L wordOp (tensorModel b hb H) α = wordOp Y α ∘L A := by
  induction α using FreeMonoid.mulRecOn with
  | one => simp [one_def]
  | of_mul i _ ih =>
    rw [wordOp_mul, wordOp_of, wordOp_mul, wordOp_of, mul_def, mul_def, ← comp_assoc, hA i,
      comp_assoc, ih, ← comp_assoc]

/-- Two multi-analytic operators $A_1, A_2$ coincide if $A_1 = A_2 (I_{F^2(H_n)} \otimes \tau)$
for a unitary $\tau : \mathcal{K}_1 \simeq_{\ell^2} \mathcal{K}_2$. -/
def MultiAnalyticCoincide {K₁ : Type u} {K₂ : Type w}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (A₁ : HilbertTensor ℂ (FullFockSpace n) K₁ →L[ℂ] K)
    (A₂ : HilbertTensor ℂ (FullFockSpace n) K₂ →L[ℂ] K) : Prop :=
  ∃ τ : K₁ ≃ₗᵢ[ℂ] K₂,
    A₁ = A₂ ∘L mapL (.id ℂ (FullFockSpace n)) τ.toContinuousLinearEquiv.toContinuousLinearMap

theorem multiAnalyticCoincide_iff {K₁ : Type u} {K₂ : Type w}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (A₁ : HilbertTensor ℂ (FullFockSpace n) K₁ →L[ℂ] K)
    (A₂ : HilbertTensor ℂ (FullFockSpace n) K₂ →L[ℂ] K) :
    MultiAnalyticCoincide A₁ A₂ ↔ ∃ τ : K₁ ≃ₗᵢ[ℂ] K₂,
      A₁ = A₂ ∘L mapL (.id ℂ (FullFockSpace n))
        τ.toContinuousLinearEquiv.toContinuousLinearMap := by rfl

theorem isJointCoinvariant_range_adjoint [CompleteSpace K] {b : FreeMonoid (Fin n) → ℝ}
    {hb : HasPositiveBoundedWeights b} {Y : Fin n → (K →L[ℂ] K)}
    {A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K} (hA : IsMultiAnalytic b hb Y A) :
    IsJointCoinvariant (tensorModel b hb H)
      (LinearMap.range A.adjoint.toLinearMap).topologicalClosure := by
  rw [isJointCoinvariant_iff]
  refine ⟨Submodule.isClosed_topologicalClosure _, fun i _ hx ↦ ?_⟩
  have hadj : (tensorModel b hb H i).adjoint ∘L A.adjoint = A.adjoint ∘L (Y i).adjoint := by
    simpa only [adjoint_comp] using congrArg adjoint (hA i)
  refine (Submodule.topologicalClosure_minimal _ ?_
    ((Submodule.isClosed_topologicalClosure _).preimage (tensorModel b hb H i).adjoint.continuous) :
      (LinearMap.range A.adjoint.toLinearMap).topologicalClosure ≤
        (LinearMap.range A.adjoint.toLinearMap).topologicalClosure.comap
          (tensorModel b hb H i).adjoint.toLinearMap) hx
  rintro _ ⟨k, rfl⟩
  rw [Submodule.mem_comap, coe_coe, coe_coe]
  have heq := DFunLike.congr_fun hadj k; simp only [comp_apply] at heq
  rw [heq]; exact Submodule.le_topologicalClosure _ ⟨(Y i).adjoint k, rfl⟩

/-- The support slice $\mathcal{G} = \overline{(P_{\mathbb{C} e_1} \otimes I_{\mathcal{H}})
A^*(\mathcal{K})} \subseteq \mathcal{H}$. -/
noncomputable def multiAnalyticSupportSlice [CompleteSpace H] [CompleteSpace K]
    (A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K) : Submodule ℂ H :=
  vacSliceRange n H (LinearMap.range A.adjoint.toLinearMap).topologicalClosure

theorem multiAnalyticSupportSlice_def [CompleteSpace H] [CompleteSpace K]
    (A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K) :
    multiAnalyticSupportSlice A =
      vacSliceRange n H (LinearMap.range A.adjoint.toLinearMap).topologicalClosure := by rfl

theorem isClosed_multiAnalyticSupportSlice [CompleteSpace H] [CompleteSpace K]
    (A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K) :
    IsClosed (multiAnalyticSupportSlice A : Set H) := isClosed_vacSliceRange n H _

theorem multiAnalyticSupportSlice_eq_range_closure [CompleteSpace H] [CompleteSpace K]
    (A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K) :
    multiAnalyticSupportSlice A =
      (LinearMap.range (vacSlice n H ∘L A.adjoint).toLinearMap).topologicalClosure := by
  rw [multiAnalyticSupportSlice_def, vacSliceRange_topologicalClosure, vacSliceRange_def]
  congr 1; ext _; simp [Submodule.mem_map, LinearMap.mem_range]

/-- The support $\mathrm{supp}\, A = F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{G}$ of $A$. -/
noncomputable def multiAnalyticSupport [CompleteSpace H] [CompleteSpace K]
    (A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K) :
    Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) H) :=
  fockTensorSubspace n H (multiAnalyticSupportSlice A)

theorem multiAnalyticSupport_def [CompleteSpace H] [CompleteSpace K]
    (A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K) :
    multiAnalyticSupport A = fockTensorSubspace n H (multiAnalyticSupportSlice A) := by rfl

theorem isClosed_multiAnalyticSupport [CompleteSpace H] [CompleteSpace K]
    (A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K) :
    IsClosed (multiAnalyticSupport A : Set (HilbertTensor ℂ (FullFockSpace n) H)) :=
  isClosed_fockTensorSubspace n H _

/-- The support of a multi-analytic operator $A$ is the smallest closed jointly reducing subspace
containing $\overline{A^*(\mathcal{K})}$ (equivalently, on whose orthogonal complement $A$
vanishes), and restricting $A$ via its support projection preserves $A A^*$. -/
theorem multiAnalyticSupport_eq_least_reducing [CompleteSpace H] [CompleteSpace K]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    {Y : Fin n → (K →L[ℂ] K)} {A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K}
    (hA : IsMultiAnalytic b hb Y A) :
    have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_multiAnalyticSupport A)
    IsJointReducing (tensorModel b hb H) (multiAnalyticSupport A) ∧
      (LinearMap.range A.adjoint.toLinearMap).topologicalClosure ≤ multiAnalyticSupport A ∧
      (∀ N : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) H),
        IsJointReducing (tensorModel b hb H) N →
          ((LinearMap.range A.adjoint.toLinearMap).topologicalClosure ≤ N ↔
            ∀ z ∈ Nᗮ, A z = 0) ∧
          ((LinearMap.range A.adjoint.toLinearMap).topologicalClosure ≤ N →
            multiAnalyticSupport A ≤ N)) ∧
      (A ∘L (multiAnalyticSupport A).starProjection) ∘L
        (A ∘L (multiAnalyticSupport A).starProjection)† = A ∘L A† := by
  have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_multiAnalyticSupport A)
  have hcyc : multiAnalyticSupport A =
      cyclicSpan b hb H (LinearMap.range A.adjoint.toLinearMap).topologicalClosure :=
    (proposition_cyclic_span_eq b hb H hadm (isJointCoinvariant_range_adjoint hA)).symm
  have hred : IsJointReducing (tensorModel b hb H) (multiAnalyticSupport A) :=
    (corollary_reducing_subspace_iff hb hadm _).mpr
      ⟨multiAnalyticSupportSlice A, isClosed_multiAnalyticSupportSlice A, rfl⟩
  have hle : (LinearMap.range A.adjoint.toLinearMap).topologicalClosure ≤
      multiAnalyticSupport A := hcyc ▸ le_cyclicSpan b hb H _
  have hmin : ∀ N : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) H),
      IsJointReducing (tensorModel b hb H) N →
        ((LinearMap.range A.adjoint.toLinearMap).topologicalClosure ≤ N ↔ ∀ z ∈ Nᗮ, A z = 0) ∧
        ((LinearMap.range A.adjoint.toLinearMap).topologicalClosure ≤ N →
          multiAnalyticSupport A ≤ N) := fun N hN ↦ by
    refine ⟨⟨fun hsub _ hz ↦ ext_inner_left ℂ fun k ↦ ?_, fun hvan ↦ ?_⟩, fun hsub ↦ ?_⟩
    · rw [← adjoint_inner_left, inner_zero_right]
      exact hz (A.adjoint k) (hsub (Submodule.le_topologicalClosure _ ⟨k, rfl⟩))
    · refine Submodule.topologicalClosure_minimal _ ?_ hN.1
      rintro _ ⟨k, rfl⟩
      rw [← hN.1.submodule_topologicalClosure_eq, ← N.orthogonal_orthogonal_eq_closure]
      intro z hz; change ⟪z, A.adjoint k⟫_ℂ = 0
      rw [adjoint_inner_right, hvan z hz, inner_zero_left]
    · obtain ⟨hNcl, hNinv⟩ := (isJointInvariant_iff _ N).mp
        ((isJointReducing_iff_invariant_coinvariant _ N).mp hN).1
      rw [hcyc]; refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hNcl
      rintro _ ⟨α, _, hm, rfl⟩; have hmN : _ ∈ N := hsub hm
      induction α using FreeMonoid.mulRecOn with
      | one => simpa using hmN
      | of_mul i _ ih => rw [wordOp_mul, wordOp_of, mul_apply_eq_comp]; exact hNinv i _ ih
  have hcomp : A ∘L (multiAnalyticSupport A).starProjection = A := by
    ext z
    have hzero := (hmin _ hred).1.mp hle _
      ((multiAnalyticSupport A).sub_starProjection_mem_orthogonal z)
    exact (sub_eq_zero.mp (by rwa [map_sub] at hzero)).symm
  exact ⟨hred, hle, hmin, by rw [hcomp]⟩

private theorem comp_starProjection_multiAnalyticSupport [CompleteSpace H] [CompleteSpace K]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    {Y : Fin n → (K →L[ℂ] K)} {A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K}
    (hA : IsMultiAnalytic b hb Y A) :
    have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_multiAnalyticSupport A)
    A ∘L (multiAnalyticSupport A).starProjection = A := by
  have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_multiAnalyticSupport A)
  have hleast := multiAnalyticSupport_eq_least_reducing hadm hA
  ext z
  have hzero := (hleast.2.2.1 _ hleast.1).1.mp hleast.2.1 _
    ((multiAnalyticSupport A).sub_starProjection_mem_orthogonal z)
  exact (sub_eq_zero.mp (by rwa [map_sub] at hzero)).symm

/-- The restriction of $A : F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{H} \to \mathcal{K}$ to
its support, acting on $F^2(H_n) \mathbin{\widehat{\otimes}} \mathcal{G}$. -/
noncomputable def multiAnalyticRestrict [CompleteSpace H] [CompleteSpace K]
    (A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K) :
    HilbertTensor ℂ (FullFockSpace n) (multiAnalyticSupportSlice A) →L[ℂ] K :=
  A ∘L mapL (.id ℂ (FullFockSpace n)) (multiAnalyticSupportSlice A).subtypeL

theorem multiAnalyticRestrict_def [CompleteSpace H] [CompleteSpace K]
    (A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K) :
    multiAnalyticRestrict A =
      A ∘L mapL (.id ℂ (FullFockSpace n)) (multiAnalyticSupportSlice A).subtypeL := by rfl

theorem isMultiAnalytic_multiAnalyticRestrict [CompleteSpace H] [CompleteSpace K]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} {Y : Fin n → (K →L[ℂ] K)}
    {A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K} (hA : IsMultiAnalytic b hb Y A) :
    IsMultiAnalytic b hb Y (multiAnalyticRestrict A) := fun i ↦ by
  rw [multiAnalyticRestrict_def, comp_assoc, ← mapL_comp, id_comp, comp_id,
    ← id_comp (multiAnalyticSupportSlice A).subtypeL, ← comp_id (weightedLeftCreation b hb i),
    mapL_comp, ← comp_assoc, hA i, comp_assoc, id_comp]

theorem multiAnalyticRestrict_comp_adjoint [CompleteSpace H] [CompleteSpace K]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    {Y : Fin n → (K →L[ℂ] K)} {A : HilbertTensor ℂ (FullFockSpace n) H →L[ℂ] K}
    (hA : IsMultiAnalytic b hb Y A) :
    have := (isClosed_multiAnalyticSupportSlice A).completeSpace_coe
    multiAnalyticRestrict A ∘L (multiAnalyticRestrict A)† = A ∘L A† := by
  have := (isClosed_multiAnalyticSupportSlice A).completeSpace_coe
  have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_multiAnalyticSupportSlice A)
  have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_multiAnalyticSupport A)
  have hproj : mapL (.id ℂ (FullFockSpace n)) (multiAnalyticSupportSlice A).subtypeL ∘L
      (mapL (.id ℂ (FullFockSpace n)) (multiAnalyticSupportSlice A).subtypeL)† =
      (multiAnalyticSupport A).starProjection := by
    rw [adjoint_mapL_id_left, ← mapL_comp, id_comp, Submodule.adjoint_subtypeL]
    exact (starProjection_fockTensorSubspace n H (isClosed_multiAnalyticSupportSlice A)).symm
  rw [multiAnalyticRestrict_def, adjoint_comp, comp_assoc, ← comp_assoc (mapL _ _), hproj,
    ← comp_assoc, comp_starProjection_multiAnalyticSupport hadm hA]

end MultiAnalytic

/-! ### Uniqueness Theorem and Essential Uniqueness of Beurling–Lax–Halmos Representations -/

section Uniqueness

private theorem denseRange_codRestrict_cl {K E : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : K →L[ℂ] E) :
    DenseRange (f.toLinearMap.codRestrict (LinearMap.range f.toLinearMap).topologicalClosure
      fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩) := by
  rw [denseRange_iff_closure_range]; ext ⟨_, hy⟩
  simp only [Set.mem_univ, iff_true]; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨_, ⟨x, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hy ε hε; exact ⟨_, ⟨x, rfl⟩, hdist⟩

private theorem exists_unitary_of_norm_eq {K : Type v} {K₁ : Type u} {K₂ : Type w}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (f₁ : K →L[ℂ] K₁) (f₂ : K →L[ℂ] K₂) (hnorm : ∀ x : K, ‖f₁ x‖ = ‖f₂ x‖) :
    let G₁ := (LinearMap.range f₁.toLinearMap).topologicalClosure
    let G₂ := (LinearMap.range f₂.toLinearMap).topologicalClosure
    ∃ U : G₁ ≃ₗᵢ[ℂ] G₂, ∀ x : K,
      (U ⟨f₁ x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩ : K₂) = f₂ x := by
  intro G₁ G₂
  have := (Submodule.isClosed_topologicalClosure (LinearMap.range f₁.toLinearMap)).completeSpace_coe
  have := (Submodule.isClosed_topologicalClosure (LinearMap.range f₂.toLinearMap)).completeSpace_coe
  let e₁ : K →ₗ[ℂ] G₁ :=
    f₁.toLinearMap.codRestrict G₁ fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  let e₂ : K →ₗ[ℂ] G₂ :=
    f₂.toLinearMap.codRestrict G₂ fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  have hd₁ : DenseRange e₁ := denseRange_codRestrict_cl f₁
  have hd₂ : DenseRange e₂ := denseRange_codRestrict_cl f₂
  let U₁₂ : G₁ →ₗᵢ[ℂ] G₂ := e₂.extendOfIsometry hd₁ fun x ↦ (hnorm x).symm
  let U₂₁ : G₂ →ₗᵢ[ℂ] G₁ := e₁.extendOfIsometry hd₂ fun x ↦ hnorm x
  have hU₁₂ := LinearMap.extendOfIsometry_eq e₂ hd₁ fun x ↦ (hnorm x).symm
  have hU₂₁ := LinearMap.extendOfIsometry_eq e₁ hd₂ hnorm
  refine ⟨LinearIsometryEquiv.ofLinearIsometry U₁₂ U₂₁.toLinearMap (by
    ext g; exact congrArg Subtype.val (hd₂.induction
      (by rintro _ ⟨x, rfl⟩; change U₁₂ (U₂₁ (e₂ x)) = e₂ x; rw [hU₂₁, hU₁₂])
      (isClosed_eq (U₁₂.continuous.comp U₂₁.continuous) continuous_id) g : (U₁₂ ∘ U₂₁) g = id g))
    (by
    ext g; exact congrArg Subtype.val (hd₁.induction
      (by rintro _ ⟨x, rfl⟩; change U₂₁ (U₁₂ (e₁ x)) = e₁ x; rw [hU₁₂, hU₂₁])
      (isClosed_eq (U₂₁.continuous.comp U₁₂.continuous) continuous_id) g : (U₂₁ ∘ U₁₂) g = id g)),
    fun x ↦ congrArg Subtype.val (hU₁₂ x)⟩

private theorem defectPartialSum_sandwich {n : ℕ} {K : Type v} {E : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b}
    {Y : Fin n → (K →L[ℂ] K)} {A : HilbertTensor ℂ (FullFockSpace n) E →L[ℂ] K}
    (hA : IsMultiAnalytic b hb Y A) (k : ℕ) (x : K) :
    A (defectPartialSum (formalInv b) (tensorModel b hb E) k (A.adjoint x)) =
      ∑ p ∈ Finset.range (k + 1), ∑ α ∈ wordsOfLength n p,
        (formalInv b α : ℂ) • (wordOp Y α ∘L (A ∘L A†) ∘L (wordOp Y α)†) x := by
  simp only [defectPartialSum_def, sum_apply, map_sum, smul_apply, map_smul]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun α _ ↦ congrArg _ ?_
  have hw := hA.wordOp α
  have hwadj : (wordOp (tensorModel b hb E) α)† ∘L A† = A† ∘L (wordOp Y α)† := by
    simpa only [adjoint_comp] using congrArg adjoint hw
  exact DFunLike.congr_fun (by
    rw [mul_def, ← comp_assoc, ← comp_assoc, hw, comp_assoc, comp_assoc, hwadj];
      simp only [comp_assoc] :
    A ∘L (wordOp (tensorModel b hb E) α * (wordOp (tensorModel b hb E) α)†) ∘L A† =
      wordOp Y α ∘L (A ∘L A†) ∘L (wordOp Y α)†) x

private theorem re_inner_vacProj_sandwich {n : ℕ} {K : Type v} {E : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : HilbertTensor ℂ (FullFockSpace n) E →L[ℂ] K) (x : K) :
    (⟪x, (A ∘L mapL (vacProj n) (.id ℂ E) ∘L A.adjoint) x⟫_ℂ).re =
      ‖vacSlice n E (A.adjoint x)‖ ^ 2 := by
  have hp : IsStarProjection (mapL (vacProj n) (.id ℂ E)) := by
    rw [← includeLeftStarAlgHom_apply]
    exact (vacProj_isStarProjection n).map (includeLeftStarAlgHom ℂ (FullFockSpace n) E)
  have hself : ⟪x, (A ∘L mapL (vacProj n) (.id ℂ E) ∘L A.adjoint) x⟫_ℂ =
      ⟪mapL (vacProj n) (.id ℂ E) (A.adjoint x), mapL (vacProj n) (.id ℂ E) (A.adjoint x)⟫_ℂ := by
    rw [comp_apply, comp_apply, ← adjoint_inner_left]
    conv_lhs => rw [← hp.isIdempotentElem.eq]
    rw [mul_apply_eq_comp, ← adjoint_inner_left, isSelfAdjoint_iff'.mp hp.isSelfAdjoint]
  rw [hself, inner_self_eq_norm_sq_to_K, norm_mapL_vacProj_id_apply]; norm_cast

/-- Uniqueness theorem for multi-analytic operators: if $A_1, A_2$ are
multi-analytic with respect to $\mathbf{W}$ and $Y$ and satisfy $A_1 A_1^* = A_2 A_2^*$, then
there is a partial isometry $V : \mathcal{K}_1 \to \mathcal{K}_2$ with $A_1 = A_2 (I \otimes V)$,
where $I \otimes V$ is a partially isometric multi-analytic operator with initial space
$\mathrm{supp}\, A_1$ and final space $\mathrm{supp}\, A_2$; in particular, the restrictions
of $A_1$ and $A_2$ to their supports coincide via a unitary between their support slices. -/
theorem theorem_unique_multiAnalytic {n : ℕ} {K : Type v} {K₁ : Type u} {K₂ : Type w}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {b : FreeMonoid (Fin n) → ℝ} {hb : HasPositiveBoundedWeights b} (hadm : IsAdmissible b)
    {Y : Fin n → (K →L[ℂ] K)}
    {A₁ : HilbertTensor ℂ (FullFockSpace n) K₁ →L[ℂ] K}
    {A₂ : HilbertTensor ℂ (FullFockSpace n) K₂ →L[ℂ] K}
    (hA₁ : IsMultiAnalytic b hb Y A₁) (hA₂ : IsMultiAnalytic b hb Y A₂)
    (hEq : A₁ ∘L A₁† = A₂ ∘L A₂†) :
    ∃ V : K₁ →L[ℂ] K₂,
      V.IsPartialIsometry ∧
      A₁ = A₂ ∘L mapL (.id ℂ (FullFockSpace n)) V ∧
      (mapL (.id ℂ (FullFockSpace n)) V).IsPartialIsometry ∧
      IsMultiAnalytic b hb (tensorModel b hb K₂) (mapL (.id ℂ (FullFockSpace n)) V) ∧
      (mapL (.id ℂ (FullFockSpace n)) V).kerᗮ = multiAnalyticSupport A₁ ∧
      LinearMap.range (mapL (.id ℂ (FullFockSpace n)) V).toLinearMap = multiAnalyticSupport A₂ ∧
      MultiAnalyticCoincide (multiAnalyticRestrict A₁) (multiAnalyticRestrict A₂) := by
  have hG₁_cl := isClosed_multiAnalyticSupportSlice A₁
  have hG₂_cl := isClosed_multiAnalyticSupportSlice A₂
  have := hG₁_cl.completeSpace_coe; have := hG₂_cl.completeSpace_coe
  have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hG₁_cl
  have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hG₂_cl
  have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_multiAnalyticSupport A₁)
  have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr (isClosed_multiAnalyticSupport A₂)
  set G₁ := multiAnalyticSupportSlice A₁; set G₂ := multiAnalyticSupportSlice A₂
  set f₁ : K →L[ℂ] K₁ := vacSlice n K₁ ∘L A₁.adjoint
  set f₂ : K →L[ℂ] K₂ := vacSlice n K₂ ∘L A₂.adjoint
  have hG₁_eq : G₁ = (LinearMap.range f₁.toLinearMap).topologicalClosure :=
    multiAnalyticSupportSlice_eq_range_closure A₁
  have hG₂_eq : G₂ = (LinearMap.range f₂.toLinearMap).topologicalClosure :=
    multiAnalyticSupportSlice_eq_range_closure A₂
  have hvac_eq : A₁ ∘L mapL (vacProj n) (.id ℂ K₁) ∘L A₁† =
      A₂ ∘L mapL (vacProj n) (.id ℂ K₂) ∘L A₂† := by
    ext1 x; refine tendsto_nhds_unique (A₁.continuous.continuousAt.tendsto.comp
      (tendsto_defectPartialSum_tensorModel_apply b hb K₁ hadm (A₁.adjoint x)))
      ((A₂.continuous.continuousAt.tendsto.comp
        (tendsto_defectPartialSum_tensorModel_apply b hb K₂ hadm (A₂.adjoint x))).congr fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [defectPartialSum_sandwich hA₁ k x, defectPartialSum_sandwich hA₂ k x, hEq])
  have hnorm : ∀ x : K, ‖f₁ x‖ = ‖f₂ x‖ := fun x ↦ by
    have hsq : ‖f₁ x‖ ^ 2 = ‖f₂ x‖ ^ 2 := by
      change ‖vacSlice n K₁ (A₁.adjoint x)‖ ^ 2 = ‖vacSlice n K₂ (A₂.adjoint x)‖ ^ 2
      rw [← re_inner_vacProj_sandwich A₁ x, ← re_inner_vacProj_sandwich A₂ x, hvac_eq]
    nlinarith [norm_nonneg (f₁ x), norm_nonneg (f₂ x)]
  obtain ⟨U₀, hU₀⟩ := exists_unitary_of_norm_eq f₁ f₂ hnorm
  let U : G₁ ≃ₗᵢ[ℂ] G₂ := (LinearIsometryEquiv.ofEq _ _ hG₁_eq).trans
    (U₀.trans (LinearIsometryEquiv.ofEq _ _ hG₂_eq.symm))
  let V : K₁ →L[ℂ] K₂ :=
    G₂.subtypeL ∘L U.toContinuousLinearEquiv.toContinuousLinearMap ∘L G₁.orthogonalProjectionOnto
  have hVadj : V.adjoint = G₁.subtypeL ∘L U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      G₂.orthogonalProjectionOnto := by
    simp only [V, adjoint_comp, Submodule.adjoint_subtypeL,
      Submodule.adjoint_orthogonalProjectionOnto, LinearIsometryEquiv.adjoint_eq_symm, comp_assoc]
  have hVadjV : V.adjoint ∘L V = G₁.starProjection := by
    ext _; simp [V, hVadj, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hVVadj : V ∘L V.adjoint = G₂.starProjection := by
    ext _; simp [V, hVadj, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hVpi : V.IsPartialIsometry :=
    isPartialIsometry_iff_isStarProjection_adjoint_comp_self.mpr
      (hVadjV ▸ isStarProjection_starProjection)
  have hIVpi : (mapL (.id ℂ (FullFockSpace n)) V).IsPartialIsometry := by
    rw [isPartialIsometry_iff, adjoint_mapL_id_left, ← mapL_comp, ← mapL_comp, id_comp, id_comp,
      hVpi.comp_adjoint_comp]
  have hV_vac : ∀ h : K₂,
      A₁ (tmul ℂ (fockVac n) (V.adjoint h)) = A₂ (tmul ℂ (fockVac n) h) := fun h ↦
    ext_inner_left ℂ fun x ↦ by
      have hVf₁ : V (f₁ x) = f₂ x := by
        let y : G₁ := ⟨f₁ x, hG₁_eq ▸ Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩
        change (U (G₁.orthogonalProjectionOnto (y : K₁)) : K₂) = f₂ x
        rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y]; exact hU₀ x
      calc ⟪x, A₁ (tmul ℂ (fockVac n) (V.adjoint h))⟫_ℂ
          = ⟪A₁.adjoint x, (vacSlice n K₁).adjoint (V.adjoint h)⟫_ℂ := by
              rw [← adjoint_inner_left, vacSlice_adjoint, tmulRight_apply]
        _ = ⟪V (f₁ x), h⟫_ℂ := by rw [adjoint_inner_right]; exact adjoint_inner_right V (f₁ x) h
        _ = ⟪A₂.adjoint x, (vacSlice n K₂).adjoint h⟫_ℂ := by
              rw [hVf₁]; exact (adjoint_inner_right (vacSlice n K₂) (A₂.adjoint x) h).symm
        _ = ⟪x, A₂ (tmul ℂ (fockVac n) h)⟫_ℂ := by
              rw [vacSlice_adjoint, tmulRight_apply, adjoint_inner_left]
  have hA₁Vadj : A₁ ∘L mapL (.id ℂ (FullFockSpace n)) V.adjoint = A₂ := by
    have hbasis : ∀ (α : FreeMonoid (Fin n)) (h : K₂),
        (A₁ ∘L mapL (.id ℂ (FullFockSpace n)) V.adjoint) (tmul ℂ (fockBasisVec n α) h) =
          A₂ (tmul ℂ (fockBasisVec n α) h) := fun α h ↦ by
      have h1 : (A₁ ∘L mapL (.id ℂ (FullFockSpace n)) V.adjoint)
          (wordOp (tensorModel b hb K₂) α (tmul ℂ (fockVac n) h)) =
          A₂ (wordOp (tensorModel b hb K₂) α (tmul ℂ (fockVac n) h)) := by
        rw [← comp_apply, comp_assoc, show mapL (.id ℂ (FullFockSpace n)) V.adjoint ∘L
          wordOp (tensorModel b hb K₂) α = wordOp (tensorModel b hb K₁) α ∘L
            mapL (.id ℂ (FullFockSpace n)) V.adjoint by
          rw [wordOp_mapL_id, wordOp_mapL_id, ← mapL_comp, ← mapL_comp, id_comp, comp_id, comp_id,
            id_comp], ← comp_assoc, hA₁.wordOp α, comp_assoc, comp_apply, comp_apply, mapL_tmul,
          id_apply, hV_vac h, ← comp_apply, ← hA₂.wordOp α, comp_apply]
      rw [wordOp_mapL_id, mapL_tmul, id_apply, wordOp_weightedLeftCreation_apply_vac, smul_tmul',
        map_smul, map_smul] at h1
      simpa only [smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hb.pos α)).ne', Complex.ofReal_one, one_smul] using
        congrArg (fun v ↦ (Real.sqrt (b α) : ℂ) • v) h1
    refine hom_ext fun x h ↦ ?_
    have hs := (tmulLeft ℂ h).hasSum ((fockHilbertBasis n).hasSum_repr x)
    rw [tmulLeft_apply] at hs
    exact ((A₁ ∘L mapL (.id ℂ (FullFockSpace n)) V.adjoint).hasSum hs).unique
      ((A₂.hasSum hs).congr_fun fun α ↦ by
        simp only [map_smul, tmulLeft_apply, fockHilbertBasis_apply, hbasis])
  have hA₁eq : A₁ = A₂ ∘L mapL (.id ℂ (FullFockSpace n)) V := by
    rw [← hA₁Vadj, comp_assoc, ← mapL_comp, id_comp, hVadjV]
    exact ((comp_starProjection_multiAnalyticSupport hadm hA₁).symm.trans
      (congrArg (A₁ ∘L ·) (starProjection_fockTensorSubspace n K₁ hG₁_cl)))
  have hmulti : IsMultiAnalytic b hb (tensorModel b hb K₂) (mapL (.id ℂ (FullFockSpace n)) V) :=
    fun _ ↦ by rw [← mapL_comp, ← mapL_comp, id_comp, comp_id, comp_id, id_comp]
  have hker : (mapL (.id ℂ (FullFockSpace n)) V).kerᗮ = multiAnalyticSupport A₁ := by
    rw [← Submodule.starProjection_inj, ← hIVpi.adjoint_comp_self_eq_starProjection,
      adjoint_mapL_id_left, ← mapL_comp, id_comp, hVadjV]
    exact (starProjection_fockTensorSubspace n K₁ hG₁_cl).symm
  have hrg : LinearMap.range (mapL (.id ℂ (FullFockSpace n)) V).toLinearMap =
      multiAnalyticSupport A₂ := by
    set IV := mapL (.id ℂ (FullFockSpace n)) V
    have := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hIVpi.isClosed_range
    have hstar : IV ∘L IV† = (LinearMap.range IV.toLinearMap).starProjection := by
      simpa only [hIVpi.isClosed_range.submodule_topologicalClosure_eq] using
        hIVpi.comp_adjoint_eq_starProjection
    rw [← Submodule.starProjection_inj, ← hstar, adjoint_mapL_id_left, ← mapL_comp, id_comp, hVVadj]
    exact (starProjection_fockTensorSubspace n K₂ hG₂_cl).symm
  have hcoinc : MultiAnalyticCoincide (multiAnalyticRestrict A₁) (multiAnalyticRestrict A₂) := by
    refine ⟨U, ?_⟩
    rw [multiAnalyticRestrict_def, multiAnalyticRestrict_def]
    conv_lhs => arg 1; rw [hA₁eq]
    conv_lhs => rw [comp_assoc, ← mapL_comp, id_comp]
    conv_rhs => rw [comp_assoc, ← mapL_comp, id_comp]
    congr 2; ext ⟨k, hk⟩
    change (U (G₁.orthogonalProjectionOnto k) : K₂) = (U ⟨k, hk⟩ : K₂)
    exact congrArg (fun x ↦ (U x : K₂))
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨k, hk⟩)
  exact ⟨V, hVpi, hA₁eq, hIVpi, hmulti, hker, hrg, hcoinc⟩

/-- Essential uniqueness of Beurling–Lax–Halmos representations: if two
partially isometric multi-analytic operators $\Psi_1, \Psi_2$ (with respect to $\mathbf{W}^{(g)}$
and $\mathbf{W}^{(f)} \otimes I_{\mathcal{K}}$) have the same range, then
$\Psi_1 \Psi_1^* = \Psi_2 \Psi_2^*$, there exists a partial isometry $V : \mathcal{E}_1 \to
\mathcal{E}_2$ with $\Psi_1 = \Psi_2 (I \otimes V)$, and their restrictions to their supports
coincide. -/
theorem corollary_unique_beurling {n : ℕ} {K : Type v} {E₁ : Type u} {E₂ : Type w}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {bg bf : FreeMonoid (Fin n) → ℝ}
    {hbg : HasPositiveBoundedWeights bg} (hadmg : IsAdmissible bg)
    {hbf : HasPositiveBoundedWeights bf}
    {Ψ₁ : HilbertTensor ℂ (FullFockSpace n) E₁ →L[ℂ] HilbertTensor ℂ (FullFockSpace n) K}
    {Ψ₂ : HilbertTensor ℂ (FullFockSpace n) E₂ →L[ℂ] HilbertTensor ℂ (FullFockSpace n) K}
    (hpi₁ : Ψ₁.IsPartialIsometry) (hpi₂ : Ψ₂.IsPartialIsometry)
    (hΨ₁ : IsMultiAnalytic bg hbg (tensorModel bf hbf K) Ψ₁)
    (hΨ₂ : IsMultiAnalytic bg hbg (tensorModel bf hbf K) Ψ₂)
    (hrange : LinearMap.range Ψ₁.toLinearMap = LinearMap.range Ψ₂.toLinearMap) :
    Ψ₁ ∘L Ψ₁† = Ψ₂ ∘L Ψ₂† ∧
      ∃ V : E₁ →L[ℂ] E₂,
        V.IsPartialIsometry ∧
        Ψ₁ = Ψ₂ ∘L mapL (.id ℂ (FullFockSpace n)) V ∧
        (mapL (.id ℂ (FullFockSpace n)) V).kerᗮ = multiAnalyticSupport Ψ₁ ∧
        LinearMap.range (mapL (.id ℂ (FullFockSpace n)) V).toLinearMap =
          multiAnalyticSupport Ψ₂ ∧
        MultiAnalyticCoincide (multiAnalyticRestrict Ψ₁) (multiAnalyticRestrict Ψ₂) := by
  have hEq : Ψ₁ ∘L Ψ₁† = Ψ₂ ∘L Ψ₂† := by
    rw [hpi₁.comp_adjoint_eq_starProjection, hpi₂.comp_adjoint_eq_starProjection]
    congr 1; exact congrArg Submodule.topologicalClosure hrange
  obtain ⟨V, hVpi, hΨeq, -, -, hker, hrg, hcoinc⟩ :=
    theorem_unique_multiAnalytic hadmg hΨ₁ hΨ₂ hEq
  exact ⟨hEq, V, hVpi, hΨeq, hker, hrg, hcoinc⟩

end Uniqueness

end Papers.arxiv_2404_09073
