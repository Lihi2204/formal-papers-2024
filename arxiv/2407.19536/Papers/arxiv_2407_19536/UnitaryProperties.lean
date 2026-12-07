module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Salcedo, "Reduction of unitary
   operators, quantum graphs and quantum channels", arXiv:2407.19536 (v2),
   https://arxiv.org/abs/2407.19536v2, DOI: https://doi.org/10.1088/1751-8121/ada2c8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19536.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Properties of Unitary Operator Reduction

This module formalizes the structural, spectral, algebraic, and reciprocity properties of
unitary operator reduction from Section 2.2 of the paper.

## Main declarations

* `Papers.arxiv_2407_19536.unitaryReduction_strip_maxInvariant` — decoupling and stripping
  invariance along `maxInvariantSubspace` (`lm:1`).
* `Papers.arxiv_2407_19536.pow_extLoopOp_comp_U_eq_stripped` — invariant-projector identity
  `(2.10)` (`eq:1.5`) together with `[F_V, U Ω] = 0`.
* `Papers.arxiv_2407_19536.unitaryReduction_of_map_eq` and
  `Papers.arxiv_2407_19536.unitaryReduction_of_map_eq_orthogonal` — extreme decoupling cases
  (`pc:2`, `pc:3`).
* `Papers.arxiv_2407_19536.exists_invariant_submodule_iff_opNorm_pow_eq_one` — spectral
  criterion for `U`-invariant subspaces (`lm:2`), plus necessity and counterexample.
* `Papers.arxiv_2407_19536.ex1_case_i`, `ex1_case_ii`, `ex1_case_iii`,
  `ex1_phi1_unbounded`, `ex1_discontinuous_at_resonant` — two-dimensional example (`ex:1`).
* `Papers.arxiv_2407_19536.unitaryReduction_sequential` — sequential reductions (`pr:1`).
* `Papers.arxiv_2407_19536.unitaryReduction_symm` — inversion of unitary reduction (`pr:2`).
* `Papers.arxiv_2407_19536.unitaryReduction_chiral` — chiral identity `(2.25)` (`eq:1.22`,
  `pr:3`).
* `Papers.arxiv_2407_19536.unitaryReduction_tensorProduct` — tensor product compatibility
  (`pr:5`).
* `Papers.arxiv_2407_19536.unitaryReduction_reciprocity_tfae`,
  `Papers.arxiv_2407_19536.reciprocity_corollary`,
  `Papers.arxiv_2407_19536.reciprocity_corollary_converse_counterexample`, and
  realization/particular-case reciprocity corollaries (`th:2`, `cor:1`, lines 1151-1186).

## Source correspondence

* `paper.v2.tex` Section 2.1-2.2: Lemma 2 (`lm:1`, lines 638-715), `(2.10)` (`eq:1.5`),
  Particular Cases 2 and 3 (`pc:2`, `pc:3`, lines 717-726), Lemma 3 (`lm:2`, lines 732-750),
  Example 1 (`ex:1`, lines 752-814), Proposition 1 (`pr:1`, lines 821-872), Proposition 2
  (`pr:2`, lines 876-909), Prop. 3 (`pr:3`, `(2.25)` / `eq:1.22`, lines 913-967), Prop. 4
  (`pr:5`, lines 971-1037), Thm. 2 (`th:2`, `(2.35)`-`(2.40)` / `eq:1.22a`-`eq:1.22c`, lines
  1047-1126), Cor. 1 (`cor:1`, lines 1128-1143), realization corollaries (lines 1145-1186).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19536

open scoped InnerProductSpace TensorProduct

section SubspaceEquivs

private theorem orthogonal_map_linearIsometryEquiv {H F : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (U : H ≃ₗᵢ[ℂ] F) (K : Submodule ℂ H) :
    Kᗮ.map U.toLinearMap = (K.map U.toLinearMap)ᗮ := by
  ext y; simp only [Submodule.mem_map, Submodule.mem_orthogonal,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
  exact ⟨fun ⟨x, hx, hx'⟩ _ ⟨a, ha, ha'⟩ => hx' ▸ ha' ▸ (U.inner_map_map a x).symm ▸ hx a ha,
    fun hy => ⟨U.symm y, fun a ha => (U.inner_map_map a (U.symm y)).symm ▸
      (U.apply_symm_apply y).symm ▸ hy _ ⟨a, ha, rfl⟩, U.apply_symm_apply y⟩⟩

private noncomputable def isometryOfMapEq {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (U : E ≃ₗᵢ[ℂ] G) (A : Submodule ℂ E) (B : Submodule ℂ G)
    (h : B = A.map U.toLinearMap) : A ≃ₗᵢ[ℂ] B where
  toFun x := ⟨U (x : E), h.symm ▸ ⟨(x : E), x.2, rfl⟩⟩
  invFun y := ⟨U.symm (y : G), by
    obtain ⟨_, hx, hxy⟩ := (h ▸ y.2 : (y : G) ∈ A.map U.toLinearMap)
    exact (U.symm_apply_eq.mpr hxy.symm) ▸ hx⟩
  left_inv _ := (by ext1; simp); right_inv _ := (by ext1; simp); norm_map' _ := U.norm_map _
  map_add' _ _ := Subtype.ext (map_add U _ _); map_smul' _ _ := Subtype.ext (map_smul U _ _)

section SingleSpaceEquivs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem proj_add_left_of_isOrtho {A B : Submodule ℂ E} [A.HasOrthogonalProjection]
    (hAB : A ⟂ B) (a : A) {b : E} (hb : b ∈ B) :
    A.orthogonalProjectionOnto ((a : E) + b) = a := by
  rw [map_add, A.orthogonalProjectionOnto_mem_subspace_eq_self,
    A.orthogonalProjectionOnto_apply_of_mem_orthogonal (hAB.symm hb), add_zero]

private theorem proj_add_right_of_isOrtho {A B : Submodule ℂ E} [B.HasOrthogonalProjection]
    (hAB : A ⟂ B) {a : E} (ha : a ∈ A) (b : B) :
    B.orthogonalProjectionOnto (a + (b : E)) = b := by
  rw [map_add, B.orthogonalProjectionOnto_apply_of_mem_orthogonal (hAB ha),
    B.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]

private theorem norm_add_eq_of_inner_eq_zero {u v : E} {x : ℝ} (hx : 0 ≤ x) (huv : ⟪u, v⟫_ℂ = 0)
    (hsq : ‖u‖ ^ 2 + ‖v‖ ^ 2 = x ^ 2) : ‖u + v‖ = x := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hx, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ huv, ← sq, ← sq, hsq]

/-- Canonical linear isometry equivalence `K ≃ₗᵢ[ℂ] Kᗮᗮ` when `K` has orthogonal projection. -/
noncomputable def orthogonalOrthogonalEquiv (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    K ≃ₗᵢ[ℂ] ↥Kᗮᗮ := LinearIsometryEquiv.ofEq K Kᗮᗮ K.orthogonal_orthogonal.symm

@[simp] theorem coe_orthogonalOrthogonalEquiv (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (x : K) : ((orthogonalOrthogonalEquiv K x : ↥Kᗮᗮ) : E) = (x : E) := by rfl

@[simp] theorem coe_orthogonalOrthogonalEquiv_symm (K : Submodule ℂ E)
    [K.HasOrthogonalProjection] (x : ↥Kᗮᗮ) :
    (((orthogonalOrthogonalEquiv K).symm x : K) : E) = (x : E) := by rfl

/-- Canonical linear isometry equivalence `B ≃ₗᵢ[ℂ] B.comap W.subtype` when `B ≤ W`. -/
noncomputable def comapSubtypeEquiv {B W : Submodule ℂ E} (hBW : B ≤ W) :
    B ≃ₗᵢ[ℂ] B.comap W.subtype where
  toFun x := ⟨⟨x.1, hBW x.2⟩, x.2⟩; invFun x := ⟨x.1.1, x.2⟩; norm_map' _ := rfl
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem coe_comapSubtypeEquiv {B W : Submodule ℂ E} (hBW : B ≤ W) (x : B) :
    ((comapSubtypeEquiv hBW x : ↥(B.comap W.subtype)) : E) = (x : E) := by rfl

@[simp] theorem coe_comapSubtypeEquiv_symm {B W : Submodule ℂ E} (hBW : B ≤ W)
    (x : B.comap W.subtype) : (((comapSubtypeEquiv hBW).symm x : B) : E) = (x : E) := by rfl

/-- Canonical equivalence `(B ⊔ A)ᗮ ≃ₗᵢ[ℂ] (B.comap Aᗮ.subtype)ᗮ` when `B ≤ Aᗮ`. -/
noncomputable def orthogonalComapOrthogonalEquiv (A B : Submodule ℂ E) (hBA : B ≤ Aᗮ) :
    ↥(B ⊔ A)ᗮ ≃ₗᵢ[ℂ] ↥(B.comap Aᗮ.subtype)ᗮ where
  toFun x := ⟨⟨x.1, fun _ ha => x.2 _ (Submodule.mem_sup_right ha)⟩,
    fun b hb => x.2 b.1 (Submodule.mem_sup_left hb)⟩
  invFun y := ⟨y.1.1, fun _ hz => let ⟨b, hb, a, ha, h⟩ := Submodule.mem_sup.mp hz; h ▸ by
    rw [inner_add_left, show ⟪b, (y.1 : E)⟫_ℂ = 0 from y.2 ⟨b, hBA hb⟩ hb,
      y.1.2 a ha, add_zero]⟩; norm_map' _ := rfl
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem coe_orthogonalComapOrthogonalEquiv (A B : Submodule ℂ E) (hBA : B ≤ Aᗮ)
    (x : ↥(B ⊔ A)ᗮ) : ((orthogonalComapOrthogonalEquiv A B hBA x : ↥Aᗮ) : E) = (x : E) := by rfl

@[simp] theorem coe_orthogonalComapOrthogonalEquiv_symm (A B : Submodule ℂ E) (hBA : B ≤ Aᗮ)
    (y : ↥(B.comap Aᗮ.subtype)ᗮ) :
    ((orthogonalComapOrthogonalEquiv A B hBA).symm y : E) = (y : E) := by rfl

/-- Canonical equivalence `Bᗮ ≃ₗᵢ[ℂ] (B.comap Aᗮ.subtype)ᗮ` when `A ≤ B`. -/
noncomputable def orthogonalSubspaceOrthogonalEquiv {A B : Submodule ℂ E}
    [A.HasOrthogonalProjection] (hAB : A ≤ B) : ↥Bᗮ ≃ₗᵢ[ℂ] ↥(B.comap Aᗮ.subtype)ᗮ where
  toFun x := ⟨⟨x.1, Submodule.orthogonal_le hAB x.2⟩, fun y hy => x.2 y.1 hy⟩
  invFun y := ⟨y.1.1, fun _ hb =>
    let ⟨a, ha, b', hb'', h⟩ := Submodule.mem_sup.mp
      ((Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hAB).symm ▸ hb)
    h ▸ by rw [inner_add_left, y.1.2 a ha, zero_add]; exact y.2 ⟨b', hb''.1⟩ hb''.2⟩
  norm_map' _ := rfl; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem coe_orthogonalSubspaceOrthogonalEquiv {A B : Submodule ℂ E}
    [A.HasOrthogonalProjection] (hAB : A ≤ B) (x : ↥Bᗮ) :
    ((orthogonalSubspaceOrthogonalEquiv hAB x : ↥Aᗮ) : E) = (x : E) := by rfl

@[simp] theorem coe_orthogonalSubspaceOrthogonalEquiv_symm {A B : Submodule ℂ E}
    [A.HasOrthogonalProjection] (hAB : A ≤ B) (y : ↥(B.comap Aᗮ.subtype)ᗮ) :
    ((orthogonalSubspaceOrthogonalEquiv hAB).symm y : E) = (y : E) := by rfl

private theorem orthoBlockDiag_aux (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (A₀ B₀ : ↥Kᗮ ≃ₗᵢ[ℂ] ↥Kᗮ) (A₁ B₁ : K ≃ₗᵢ[ℂ] K) (h0 : ∀ y, A₀ (B₀ y) = y)
    (h1 : ∀ y, A₁ (B₁ y) = y) (x : E) :
    let y := (B₀ (Kᗮ.orthogonalProjectionOnto x) : E) + (B₁ (K.orthogonalProjectionOnto x) : E)
    (A₀ (Kᗮ.orthogonalProjectionOnto y) : E) + (A₁ (K.orthogonalProjectionOnto y) : E) = x := by
  intro y; rw [proj_add_left_of_isOrtho Kᗮ.isOrtho_orthogonal_right _
      (K.le_orthogonal_orthogonal (B₁ _).2),
    proj_add_right_of_isOrtho K.isOrtho_orthogonal_left (B₀ _).2 _, h0, h1,
    ← Kᗮ.starProjection_apply, ← K.starProjection_apply, add_comm,
    K.starProjection_add_starProjection_orthogonal]

/-- Block-diagonal unitary extension `A₀ ⊕ A₁ : E ≃ₗᵢ[ℂ] E` along `Kᗮ ⊕ K`. -/
noncomputable def orthoBlockDiag (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (A₀ : ↥Kᗮ ≃ₗᵢ[ℂ] ↥Kᗮ) (A₁ : K ≃ₗᵢ[ℂ] K) : E ≃ₗᵢ[ℂ] E where
  toFun x := (A₀ (Kᗮ.orthogonalProjectionOnto x) : E) + (A₁ (K.orthogonalProjectionOnto x) : E)
  invFun x :=
    (A₀.symm (Kᗮ.orthogonalProjectionOnto x) : E) + (A₁.symm (K.orthogonalProjectionOnto x) : E)
  left_inv := orthoBlockDiag_aux K A₀.symm A₀ A₁.symm A₁ A₀.symm_apply_apply A₁.symm_apply_apply
  right_inv := orthoBlockDiag_aux K A₀ A₀.symm A₁ A₁.symm A₀.apply_symm_apply A₁.apply_symm_apply
  map_add' _ _ := (by simp [add_add_add_comm]); map_smul' _ _ := (by simp [smul_add])
  norm_map' x := norm_add_eq_of_inner_eq_zero (norm_nonneg _)
    (inner_eq_zero_symm.mpr ((A₀ _).2 _ (A₁ _).2)) <| by
      rw [show ‖(A₀ (Kᗮ.orthogonalProjectionOnto x) : E)‖ = ‖Kᗮ.starProjection x‖ from
          A₀.norm_map _,
        show ‖(A₁ (K.orthogonalProjectionOnto x) : E)‖ = ‖K.starProjection x‖ from
          A₁.norm_map _, K.norm_sq_eq_add_norm_sq_starProjection x, add_comm]

@[simp] theorem orthoBlockDiag_apply_add (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (A₀ : ↥Kᗮ ≃ₗᵢ[ℂ] ↥Kᗮ) (A₁ : K ≃ₗᵢ[ℂ] K) (x₀ : ↥Kᗮ) (x₁ : K) :
    orthoBlockDiag K A₀ A₁ ((x₀ : E) + (x₁ : E)) = (A₀ x₀ : E) + (A₁ x₁ : E) := by
  dsimp [orthoBlockDiag]
  rw [proj_add_left_of_isOrtho Kᗮ.isOrtho_orthogonal_right x₀ (K.le_orthogonal_orthogonal x₁.2),
    proj_add_right_of_isOrtho K.isOrtho_orthogonal_left x₀.2 x₁]

@[simp] theorem orthoBlockDiag_symm (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (A₀ : ↥Kᗮ ≃ₗᵢ[ℂ] ↥Kᗮ) (A₁ : K ≃ₗᵢ[ℂ] K) :
    (orthoBlockDiag K A₀ A₁).symm = orthoBlockDiag K A₀.symm A₁.symm := by rfl

end SingleSpaceEquivs

section TwoSpaceEquivs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {A₁ A₂ : Submodule ℂ E}
  [A₁.HasOrthogonalProjection] [A₂.HasOrthogonalProjection] {B₁ B₂ : Submodule ℂ F}
  [B₁.HasOrthogonalProjection] [B₂.HasOrthogonalProjection]

private theorem orthoSup_cancel (hA : A₁ ⟂ A₂) (hB : B₁ ⟂ B₂) (e₁ : A₁ ≃ₗᵢ[ℂ] B₁)
    (e₂ : A₂ ≃ₗᵢ[ℂ] B₂) (he₁ : ∀ a, e₁.symm (e₁ a) = a) (he₂ : ∀ a, e₂.symm (e₂ a) = a)
    (x : ↥(A₁ ⊔ A₂)) :
    let y := (e₁ (A₁.orthogonalProjectionOnto (x : E)) : F) +
      (e₂ (A₂.orthogonalProjectionOnto (x : E)) : F)
    (e₁.symm (B₁.orthogonalProjectionOnto y) : E) +
      (e₂.symm (B₂.orthogonalProjectionOnto y) : E) = x := by
  intro y; rw [proj_add_left_of_isOrtho hB _ (e₂ _).2, proj_add_right_of_isOrtho hB (e₁ _).2 _,
    he₁, he₂]
  obtain ⟨a₁, ha₁, a₂, ha₂, hax⟩ := Submodule.mem_sup.mp x.2
  rw [← hax, proj_add_left_of_isOrtho hA ⟨a₁, ha₁⟩ ha₂,
    proj_add_right_of_isOrtho hA ha₁ ⟨a₂, ha₂⟩]

/-- Orthogonal direct sum of two linear isometry equivalences `A₁ ⊔ A₂ ≃ₗᵢ[ℂ] B₁ ⊔ B₂`. -/
noncomputable def orthoSupIsometryEquiv (hA : A₁ ⟂ A₂) (hB : B₁ ⟂ B₂) (e₁ : A₁ ≃ₗᵢ[ℂ] B₁)
    (e₂ : A₂ ≃ₗᵢ[ℂ] B₂) : ↥(A₁ ⊔ A₂) ≃ₗᵢ[ℂ] ↥(B₁ ⊔ B₂) where
  toFun x := ⟨(e₁ (A₁.orthogonalProjectionOnto (x : E)) : F) +
    (e₂ (A₂.orthogonalProjectionOnto (x : E)) : F),
    Submodule.add_mem _ (Submodule.mem_sup_left (e₁ _).2) (Submodule.mem_sup_right (e₂ _).2)⟩
  invFun y := ⟨(e₁.symm (B₁.orthogonalProjectionOnto (y : F)) : E) +
    (e₂.symm (B₂.orthogonalProjectionOnto (y : F)) : E), Submodule.add_mem _
    (Submodule.mem_sup_left (e₁.symm _).2) (Submodule.mem_sup_right (e₂.symm _).2)⟩
  left_inv x :=
    Subtype.ext <| orthoSup_cancel hA hB e₁ e₂ e₁.symm_apply_apply e₂.symm_apply_apply x
  right_inv y :=
    Subtype.ext <| orthoSup_cancel hB hA e₁.symm e₂.symm e₁.apply_symm_apply e₂.apply_symm_apply y
  map_add' _ _ := (by ext; simp [add_add_add_comm]); map_smul' _ _ := (by ext; simp [smul_add])
  norm_map' x := by
    obtain ⟨a₁, ha₁, a₂, ha₂, hax⟩ := Submodule.mem_sup.mp x.2
    refine norm_add_eq_of_inner_eq_zero (norm_nonneg _)
      (inner_eq_zero_symm.mpr (hB (e₁ _).2 _ (e₂ _).2)) ?_
    have h1 := proj_add_left_of_isOrtho hA ⟨a₁, ha₁⟩ ha₂
    have h2 := proj_add_right_of_isOrtho hA ha₁ ⟨a₂, ha₂⟩
    rw [show ‖(e₁ _ : F)‖ = ‖a₁‖ from (e₁.norm_map _).trans (congrArg norm (hax ▸ h1)),
      show ‖(e₂ _ : F)‖ = ‖a₂‖ from (e₂.norm_map _).trans (congrArg norm (hax ▸ h2)),
      show ‖x‖ = ‖a₁ + a₂‖ from hax ▸ rfl]
    simpa [sq] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a₁ a₂
      (inner_eq_zero_symm.mpr (hA ha₁ a₂ ha₂))).symm

@[simp] theorem coe_orthoSupIsometryEquiv_add (hA : A₁ ⟂ A₂) (hB : B₁ ⟂ B₂) (e₁ : A₁ ≃ₗᵢ[ℂ] B₁)
    (e₂ : A₂ ≃ₗᵢ[ℂ] B₂) (a₁ : A₁) (a₂ : A₂) :
    (orthoSupIsometryEquiv hA hB e₁ e₂ ⟨(a₁ : E) + (a₂ : E), Submodule.add_mem _
      (Submodule.mem_sup_left a₁.2) (Submodule.mem_sup_right a₂.2)⟩ : F) =
      (e₁ a₁ : F) + (e₂ a₂ : F) := by
  dsimp [orthoSupIsometryEquiv]
  rw [proj_add_left_of_isOrtho hA a₁ a₂.2, proj_add_right_of_isOrtho hA a₁.2 a₂]

end TwoSpaceEquivs

end SubspaceEquivs

section DecouplingAndParticularCases

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The ambient invariant subspace `V_F = V ≤ F₁` viewed in `F`. -/
noncomputable def maxInvariantSubspaceF (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : Submodule ℂ F :=
  (maxInvariantSubspace U Ω).map F₁.subtype

theorem maxInvariantSubspaceF_def (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : maxInvariantSubspaceF U Ω = (maxInvariantSubspace U Ω).map F₁.subtype :=
  by rfl

/-- The ambient preimage invariant subspace `V_H = Ω V ≤ H₁` viewed in `H`. -/
noncomputable def maxInvariantSubspaceH (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : Submodule ℂ H :=
  ((maxInvariantSubspace U Ω).map Ω.toLinearMap).map H₁.subtype

theorem maxInvariantSubspaceF_le (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : maxInvariantSubspaceF U Ω ≤ F₁ := by rintro _ ⟨x, _, rfl⟩; exact x.2

theorem maxInvariantSubspaceH_le (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : maxInvariantSubspaceH U Ω ≤ H₁ := by
  rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩; exact Submodule.coe_mem _

/-- Restriction of `Ω` to `F₁ ⊓ V_Fᗮ ≃ₗᵢ[ℂ] H₁ ⊓ V_Hᗮ`. -/
noncomputable def strippedConnection (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    ↥(F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype) ≃ₗᵢ[ℂ]
      ↥(H₁.comap (maxInvariantSubspaceH U Ω)ᗮ.subtype) where
  toFun x := ⟨⟨(Ω ⟨(x : F), x.2⟩ : H), by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; change ⟪Ω v, Ω ⟨(x : F), x.2⟩⟫_ℂ = 0
    rw [Ω.inner_map_map]; exact x.1.2 (v : F) ⟨v, hv, rfl⟩⟩, (Ω ⟨(x : F), x.2⟩).2⟩
  invFun y := ⟨⟨(Ω.symm ⟨(y : H), y.2⟩ : F), by
    rintro _ ⟨v, hv, rfl⟩; change ⟪v, Ω.symm ⟨(y : H), y.2⟩⟫_ℂ = 0
    rw [← Ω.inner_map_map v _, Ω.apply_symm_apply]
    exact y.1.2 (Ω v : H) ⟨Ω v, ⟨v, hv, rfl⟩, rfl⟩⟩, (Ω.symm ⟨(y : H), y.2⟩).2⟩
  left_inv x := by ext1; ext1; dsimp only; exact congrArg Subtype.val (Ω.symm_apply_apply _)
  right_inv y := by ext1; ext1; dsimp only; exact congrArg Subtype.val (Ω.apply_symm_apply _)
  map_add' x y := by ext1; ext1; change (Ω (⟨(x : F), x.2⟩ + ⟨(y : F), y.2⟩) : H) = _; simp
  map_smul' c x := by ext1; ext1; change (Ω (c • ⟨(x : F), x.2⟩) : H) = _; simp
  norm_map' x := Ω.norm_map ⟨(x : F), x.2⟩

@[simp] theorem coe_strippedConnection (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (x : ↥(F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype)) :
    (strippedConnection U Ω x : H) = Ω ⟨(x : F), x.2⟩ := by rfl

/-- When `F₁ = U H₁`, the maximal `(U Ω)`-invariant subspace is `⊤`. -/
theorem maxInvariantSubspace_eq_top_of_map_eq (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (h1 : F₁ = H₁.map U.toLinearMap) :
    maxInvariantSubspace U Ω = ⊤ :=
  let hmem : ∀ y : H₁, U (y : H) ∈ F₁ := fun y => h1 ▸ ⟨(y : H), y.2, rfl⟩
  eq_top_iff.mpr <| le_maxInvariantSubspace_of_isLoopInvariant <| (isLoopInvariant_iff U Ω _).mpr
    fun x _ => ⟨⟨U (Ω x : H), hmem (Ω x)⟩, Submodule.mem_top, rfl⟩

private theorem mem_maxInvariant_of_mem_F {U : H ≃ₗᵢ[ℂ] F} {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} {Ω : F₁ ≃ₗᵢ[ℂ] H₁} (xV : F₁)
    (hx : (xV : F) ∈ maxInvariantSubspaceF U Ω) :
    xV ∈ maxInvariantSubspace U Ω ∧ U (Ω xV : H) ∈ maxInvariantSubspaceF U Ω := by
  obtain ⟨v, hv, heq⟩ := hx; obtain ⟨y, hy, hy_eq⟩ := (isLoopInvariant_iff U Ω _).mp
    (isLoopInvariant_maxInvariantSubspace U Ω) xV (Subtype.ext heq ▸ hv)
  exact ⟨Subtype.ext heq ▸ hv, hy_eq ▸ ⟨y, hy, rfl⟩⟩

section FiniteDimCodomain

variable [FiniteDimensional ℂ F]

theorem maxInvariantSubspaceF_eq_map (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    maxInvariantSubspaceF U Ω = (maxInvariantSubspaceH U Ω).map U.toLinearMap := by
  change (maxInvariantSubspace U Ω).map F₁.subtype = _; rw [← map_maxInvariantSubspace_eq U Ω]
  ext y; simp only [maxInvariantSubspaceH, Submodule.mem_map, LinearIsometry.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe, loopFullMap_apply,
    Submodule.coe_subtype, exists_exists_and_eq_and]

theorem maxInvariantSubspaceF_orthogonal_eq_map (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (maxInvariantSubspaceF U Ω)ᗮ = (maxInvariantSubspaceH U Ω)ᗮ.map U.toLinearMap := by
  rw [maxInvariantSubspaceF_eq_map U Ω, orthogonal_map_linearIsometryEquiv]

private theorem loopFullMap_mem_orthogonal_maxInvariantF (U : H ≃ₗᵢ[ℂ] F)
    {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (φ₁ : F₁)
    (hφ : (φ₁ : F) ∈ (maxInvariantSubspaceF U Ω)ᗮ) :
    U (Ω φ₁ : H) ∈ (maxInvariantSubspaceF U Ω)ᗮ := by
  rw [maxInvariantSubspaceF_eq_map U Ω]; rintro _ ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
  change ⟪U (Ω v : H), U (Ω φ₁ : H)⟫_ℂ = 0; rw [U.inner_map_map]
  change ⟪Ω v, Ω φ₁⟫_ℂ = 0; rw [Ω.inner_map_map]; exact hφ (v : F) ⟨v, hv, rfl⟩

/-- Vanishing of `F_V (U ψ₀)` for `ψ₀ ∈ H₁ᗮ`. -/
theorem starProjection_maxInvariantF_comp_U_subtypeL (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (maxInvariantSubspaceF U Ω).starProjection ∘L ((U : H →L[ℂ] F) ∘L H₁ᗮ.subtypeL) = 0 := by
  ext ψ₀; simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, zero_apply, Submodule.starProjection_apply_eq_zero_iff,
    maxInvariantSubspaceF_orthogonal_eq_map]
  exact ⟨(ψ₀ : H), Submodule.orthogonal_le (maxInvariantSubspaceH_le U Ω) ψ₀.2, rfl⟩

/-- Orthogonality relation `F_V F₁' = 0` where `F₁' = F₁ ⊓ V_Fᗮ`. -/
theorem starProjection_maxInvariantF_comp_stripped (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : (maxInvariantSubspaceF U Ω).starProjection ∘L
      (F₁ ⊓ (maxInvariantSubspaceF U Ω)ᗮ).starProjection = 0 :=
  Submodule.starProjection_comp_starProjection_eq_zero_iff.mpr fun _ hv _ hw =>
    inner_eq_zero_symm.mpr (hw.2 _ hv)

/-- Projector decomposition `F₁ = F₁' + F_V` on `F`. -/
theorem starProjection_eq_stripped_add_maxInvariantF (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    F₁.starProjection = (F₁ ⊓ (maxInvariantSubspaceF U Ω)ᗮ).starProjection +
      (maxInvariantSubspaceF U Ω).starProjection := by
  set VF := maxInvariantSubspaceF U Ω; have hle := maxInvariantSubspaceF_le U Ω; ext x
  obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp (show F₁.starProjection x ∈ VF ⊔ F₁ ⊓ VFᗮ by
    rw [inf_comm, Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle]
    exact F₁.starProjection_apply_mem x)
  have hsum : x = v + w + F₁ᗮ.starProjection x :=
    hvw ▸ (F₁.starProjection_add_starProjection_orthogonal x).symm
  have horth : ∀ {A : Submodule ℂ F} [A.HasOrthogonalProjection] (a b : F),
      a ∈ A → v + w = a + b → b ∈ Aᗮ → A ≤ F₁ → A.starProjection x = a :=
    fun a b ha hab hb hAF => Submodule.eq_starProjection_of_mem_orthogonal ha fun z hz => by
      rw [show x - a = b + F₁ᗮ.starProjection x from sub_eq_iff_eq_add.mpr <| by
          (conv_lhs => rw [hsum, hab]); ac_rfl, inner_add_right, hb z hz, zero_add]
      exact F₁ᗮ.starProjection_apply_mem x z (hAF hz)
  simp only [add_apply, horth w v hw (add_comm v w)
    (fun _ hz => inner_eq_zero_symm.mpr (hz.2 v hv)) inf_le_left, horth v w hv rfl hw.2 hle,
    add_comm, hvw]

/-- Commutator relation `[F_V, U Ω F₁] = 0` on the ambient space `F`. -/
theorem starProjection_maxInvariantF_comm_extLoopOp (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (maxInvariantSubspaceF U Ω).starProjection ∘L extLoopOp U Ω =
      extLoopOp U Ω ∘L (maxInvariantSubspaceF U Ω).starProjection := by
  set VF := maxInvariantSubspaceF U Ω; have hle := maxInvariantSubspaceF_le U Ω; ext x
  simp only [ContinuousLinearMap.comp_apply, extLoopOp_apply]
  let x' : F₁ := ⟨(F₁ ⊓ VFᗮ).starProjection x, ((F₁ ⊓ VFᗮ).starProjection_apply_mem x).1⟩
  let xV : F₁ := ⟨VF.starProjection x, hle (VF.starProjection_apply_mem x)⟩
  rw [show F₁.orthogonalProjectionOnto (VF.starProjection x) = xV from Subtype.ext <| by
      rw [← F₁.starProjection_apply, F₁.starProjection_eq_self_iff.mpr xV.2],
    show F₁.orthogonalProjectionOnto x = x' + xV from Subtype.ext <| by
      rw [← F₁.starProjection_apply, starProjection_eq_stripped_add_maxInvariantF U Ω]; rfl,
    map_add, Submodule.coe_add, map_add, map_add, VF.starProjection_apply_eq_zero_iff.mpr
      (loopFullMap_mem_orthogonal_maxInvariantF U Ω x'
        ((F₁ ⊓ VFᗮ).starProjection_apply_mem x).2),
    VF.starProjection_eq_self_iff.mpr
      (mem_maxInvariant_of_mem_F xV (VF.starProjection_apply_mem x)).2, zero_add]

/-- Commutator relation `[P_V, F₁ U Ω] = 0` on `F₁`. -/
theorem starProjection_maxInvariant_comm_loopOp (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (maxInvariantSubspace U Ω).starProjection ∘L loopOp U Ω =
      loopOp U Ω ∘L (maxInvariantSubspace U Ω).starProjection := by
  set V := maxInvariantSubspace U Ω; ext1 x
  simp only [ContinuousLinearMap.comp_apply, loopOp_apply]
  set xV := V.starProjection x; set xP := Vᗮ.starProjection x
  have hxV : F₁.orthogonalProjectionOnto (U (Ω xV : H)) ∈ V := by
    obtain ⟨y, hy, hy_eq⟩ := (isLoopInvariant_iff U Ω _).mp
      (isLoopInvariant_maxInvariantSubspace U Ω) xV (V.starProjection_apply_mem x)
    rwa [hy_eq, F₁.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hxP : F₁.orthogonalProjectionOnto (U (Ω xP : H)) ∈ Vᗮ := fun v hv => by
    rw [F₁.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact loopFullMap_mem_orthogonal_maxInvariantF U Ω xP
      (fun _ ⟨w, hw, hweq⟩ => hweq ▸ (Vᗮ.starProjection_apply_mem x) w hw) (v : F) ⟨v, hv, rfl⟩
  rw [show Ω x = Ω xV + Ω xP from by
      rw [← map_add, V.starProjection_add_starProjection_orthogonal],
    Submodule.coe_add, map_add, map_add, map_add, V.starProjection_eq_self_iff.mpr hxV,
    V.starProjection_apply_eq_zero_iff.mpr hxP, add_zero]

/-- Stripping `V_F` leaves iterated ambient loop operators invariant on `U H₀`:
`(U Ω F₁) ^ n (U H₀) = (U Ω F₁') ^ n (U H₀)`. -/
theorem pow_extLoopOp_comp_U_eq_stripped (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (n : ℕ) :
    (extLoopOp U Ω ^ n) ∘L ((U : H →L[ℂ] F) ∘L H₁ᗮ.subtypeL) =
      ((extLoopOp U Ω ∘L (F₁ ⊓ (maxInvariantSubspaceF U Ω)ᗮ).starProjection) ^ n) ∘L
        ((U : H →L[ℂ] F) ∘L H₁ᗮ.subtypeL) := by
  set VF := maxInvariantSubspaceF U Ω; set F₁' := F₁ ⊓ VFᗮ; ext ψ₀
  simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
  suffices h : (extLoopOp U Ω ^ n) (U (ψ₀ : H)) =
      ((extLoopOp U Ω ∘L F₁'.starProjection) ^ n) (U (ψ₀ : H)) ∧
      VF.starProjection ((extLoopOp U Ω ^ n) (U (ψ₀ : H))) = 0 from h.1
  induction n with
  | zero => exact ⟨rfl, by
      simpa [VF] using DFunLike.congr_fun (starProjection_maxInvariantF_comp_U_subtypeL U Ω) ψ₀⟩
  | succ n ih =>
    let y := (extLoopOp U Ω ^ n) (U (ψ₀ : H))
    have hproj : F₁.orthogonalProjectionOnto y =
        F₁.orthogonalProjectionOnto (F₁'.starProjection y) := Subtype.ext <| by
      have hF1 := DFunLike.congr_fun (starProjection_eq_stripped_add_maxInvariantF U Ω) y
      rw [add_apply, ih.2, add_zero] at hF1
      rw [← F₁.starProjection_apply, ← F₁.starProjection_apply, hF1,
        F₁.starProjection_eq_self_iff.mpr (F₁'.starProjection_apply_mem _).1]
    simp only [pow_succ', mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
    exact ⟨by rw [← ih.1]; simp only [extLoopOp_apply]; rw [hproj], by
      rw [← ContinuousLinearMap.comp_apply, starProjection_maxInvariantF_comm_extLoopOp,
        ContinuousLinearMap.comp_apply, ih.2, map_zero]⟩

/-- Stripping the `V`-component of `φ₁` yields a solution to `ReductionSystem` inside
`F₁ ⊓ V_Fᗮ`. -/
theorem reductionSystem_strip_maxInvariant {U : H ≃ₗᵢ[ℂ] F} {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} {Ω : F₁ ≃ₗᵢ[ℂ] H₁} {ψ₀ : ↥H₁ᗮ} {ψ₁ : H₁} {φ₀ : ↥F₁ᗮ} {φ₁ : F₁}
    (h : ReductionSystem U Ω ψ₀ ψ₁ φ₀ φ₁) :
    let VF := maxInvariantSubspaceF U Ω
    let φ₁' : F₁ := ⟨(F₁ ⊓ VFᗮ).starProjection (φ₁ : F),
      ((F₁ ⊓ VFᗮ).starProjection_apply_mem (φ₁ : F)).1⟩
    ReductionSystem U Ω ψ₀ (Ω φ₁') φ₀ φ₁' := by
  intro VF φ₁'; have hle := maxInvariantSubspaceF_le U Ω
  let φV : F₁ := ⟨VF.starProjection (φ₁ : F), hle (VF.starProjection_apply_mem (φ₁ : F))⟩
  have hsplit : (φ₁ : F) = (φ₁' : F) + (φV : F) := by
    simpa [F₁.starProjection_mem_subspace_eq_self φ₁] using
      DFunLike.congr_fun (starProjection_eq_stripped_add_maxInvariantF U Ω) (φ₁ : F)
  obtain ⟨heq, hψ⟩ := (reductionSystem_def U Ω ψ₀ ψ₁ φ₀ φ₁).mp h
  have hΩsplit : (ψ₁ : H) = (Ω φ₁' : H) + (Ω φV : H) := by
    rw [hψ, show φ₁ = φ₁' + φV from Subtype.ext hsplit, map_add, Submodule.coe_add]
  have hprojV := congrArg VF.starProjection heq
  rw [map_add, VF.starProjection_apply_eq_zero_iff.mpr (Submodule.orthogonal_le hle φ₀.2),
    show VF.starProjection (φ₁ : F) = (φV : F) from rfl, zero_add, hΩsplit, map_add, map_add,
    map_add, map_add, show VF.starProjection (U (ψ₀ : H)) = 0 from by
      simpa [VF] using DFunLike.congr_fun (starProjection_maxInvariantF_comp_U_subtypeL U Ω) ψ₀,
    VF.starProjection_apply_eq_zero_iff.mpr (loopFullMap_mem_orthogonal_maxInvariantF U Ω φ₁'
      ((F₁ ⊓ VFᗮ).starProjection_apply_mem _).2), VF.starProjection_eq_self_iff.mpr
      (mem_maxInvariant_of_mem_F φV (VF.starProjection_apply_mem _)).2, zero_add, zero_add]
    at hprojV
  exact (reductionSystem_def _ _ _ _ _ _).mpr ⟨add_right_cancel (b := (φV : F)) <| by
    rw [add_assoc, ← hsplit, heq, hΩsplit, ← add_assoc, map_add, map_add, ← hprojV], rfl⟩

/-- Restriction of `U` to the orthogonal complements `V_Hᗮ ≃ₗᵢ[ℂ] V_Fᗮ`. -/
noncomputable def strippedUnitaryMap (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : ↥(maxInvariantSubspaceH U Ω)ᗮ ≃ₗᵢ[ℂ] ↥(maxInvariantSubspaceF U Ω)ᗮ :=
  isometryOfMapEq U _ _ (maxInvariantSubspaceF_orthogonal_eq_map U Ω)

@[simp] theorem coe_strippedUnitaryMap (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (x : ↥(maxInvariantSubspaceH U Ω)ᗮ) :
    (strippedUnitaryMap U Ω x : F) = U (x : H) := by rfl

/-- When `F₁ᗮ = U H₁`, the maximal `(U Ω)`-invariant subspace vanishes. -/
theorem maxInvariantSubspace_eq_bot_of_map_eq_orthogonal (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (h0 : F₁ᗮ = H₁.map U.toLinearMap) :
    maxInvariantSubspace U Ω = ⊥ := eq_bot_iff.mpr fun x hx =>
  (Submodule.mem_bot ℂ).mpr <| Subtype.ext <| inner_self_eq_zero.mp
    ((h0 ▸ maxInvariantSubspace_le_comap_map U Ω hx) (x : F) x.2)

end FiniteDimCodomain

section FiniteDimBoth

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ F]

/-- Stripping the maximal `(U Ω)`-invariant subspaces `V_F` and `V_H = Ω V` leaves the unitary
reduction `Ω · U` unchanged. -/
theorem unitaryReduction_strip_maxInvariant (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) :
    (unitaryReduction (strippedUnitaryMap U Ω) (strippedConnection U Ω)
      (orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceH_le U Ω) ψ₀) : F) =
      (unitaryReduction U Ω ψ₀ : F) := by
  let eH₀ := orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceH_le U Ω)
  let eF₀ := orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceF_le U Ω)
  obtain ⟨ψ₁', φ₁', hsys'⟩ := unitaryReduction_spec (strippedUnitaryMap U Ω)
    (strippedConnection U Ω) (eH₀ ψ₀)
  set φ₀' := unitaryReduction (strippedUnitaryMap U Ω) (strippedConnection U Ω) (eH₀ ψ₀)
  obtain ⟨heq', hψ'⟩ := (reductionSystem_def _ _ _ _ _ _).mp hsys'
  exact (coe_orthogonalSubspaceOrthogonalEquiv_symm _ φ₀').symm.trans (congrArg Subtype.val <|
    eq_unitaryReduction_of_reductionSystem ((reductionSystem_def U Ω ψ₀ ⟨(ψ₁' : H), ψ₁'.2⟩
      (eF₀.symm φ₀') ⟨(φ₁' : F), φ₁'.2⟩).mpr ⟨by simpa [eH₀, eF₀] using congrArg Subtype.val heq',
        by simpa using congrArg Subtype.val hψ'⟩))

/-- Equivalent `LinearIsometryEquiv` formulation of invariant-subspace stripping. -/
theorem unitaryReduction_strip_maxInvariant_equiv (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceH_le U Ω)).trans
      ((unitaryReduction (strippedUnitaryMap U Ω) (strippedConnection U Ω)).trans
        (orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceF_le U Ω)).symm) =
      unitaryReduction U Ω := by ext ψ₀; exact unitaryReduction_strip_maxInvariant U Ω ψ₀

/-- When `F₁ᗮ = U H₁ᗮ`, the reduction satisfies `Ω · U = U|_{H₁ᗮ}` regardless of `Ω`. -/
theorem unitaryReduction_of_map_eq (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (h0 : F₁ᗮ = H₁ᗮ.map U.toLinearMap) (ψ₀ : ↥H₁ᗮ) :
    (unitaryReduction U Ω ψ₀ : F) = U (ψ₀ : H) :=
  (congrArg Subtype.val <| eq_unitaryReduction_of_reductionSystem (ψ₁ := (0 : H₁))
    (φ₀ := ⟨U (ψ₀ : H), h0.symm ▸ ⟨(ψ₀ : H), ψ₀.2, rfl⟩⟩) (φ₁ := (0 : F₁)) <| by
    rw [reductionSystem_def]; simp).symm

/-- Combined decoupling when `F₁ᗮ = U H₁ᗮ` and `F₁ = U H₁`: `V = ⊤` and `Ω · U = U|_{H₀}`. -/
theorem particularCase2_decoupling (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (h0 : F₁ᗮ = H₁ᗮ.map U.toLinearMap) (h1 : F₁ = H₁.map U.toLinearMap) :
    maxInvariantSubspace U Ω = ⊤ ∧
      ∀ ψ₀ : ↥H₁ᗮ, (unitaryReduction U Ω ψ₀ : F) = U (ψ₀ : H) :=
  ⟨maxInvariantSubspace_eq_top_of_map_eq U Ω h1, fun ψ₀ => unitaryReduction_of_map_eq U Ω h0 ψ₀⟩

/-- When `F₁ = U H₁ᗮ` and `F₁ᗮ = U H₁`, the reduction satisfies `Ω · U = U Ω U` on `H₁ᗮ`. -/
theorem unitaryReduction_of_map_eq_orthogonal (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (h1 : F₁ = H₁ᗮ.map U.toLinearMap)
    (h0 : F₁ᗮ = H₁.map U.toLinearMap) (ψ₀ : ↥H₁ᗮ) :
    (unitaryReduction U Ω ψ₀ : F) = U (Ω ⟨U (ψ₀ : H), h1.symm ▸ ⟨(ψ₀ : H), ψ₀.2, rfl⟩⟩ : H) :=
  let φ₁ : F₁ := ⟨U (ψ₀ : H), h1.symm ▸ ⟨(ψ₀ : H), ψ₀.2, rfl⟩⟩
  (congrArg Subtype.val <| eq_unitaryReduction_of_reductionSystem
    (φ₀ := ⟨U (Ω φ₁ : H), h0.symm ▸ ⟨(Ω φ₁ : H), (Ω φ₁).2, rfl⟩⟩) <|
    (reductionSystem_def U Ω ψ₀ (Ω φ₁) _ φ₁).mpr ⟨by
      change U (Ω φ₁ : H) + U (ψ₀ : H) = U ((ψ₀ : H) + (Ω φ₁ : H)); rw [map_add, add_comm],
      rfl⟩).symm

end FiniteDimBoth

end DecouplingAndParticularCases

section SpectralCriterion

section SpectralHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem exists_unit_norm_apply_eq_opNorm [FiniteDimensional ℂ H] [Nontrivial H]
    (T : H →L[ℂ] H) : ∃ u : H, ‖u‖ = 1 ∧ ‖T u‖ = ‖T‖ := by
  have := FiniteDimensional.proper ℂ H
  obtain ⟨u, hu_mem, hu_max⟩ := (isCompact_sphere (0 : H) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) T.continuous.norm.continuousOn
  have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_mem
  refine ⟨u, hu, le_antisymm (by simpa [hu] using T.le_opNorm u)
    (T.opNorm_le_bound (norm_nonneg _) fun x => ?_)⟩
  by_cases hx : x = 0; · simp [hx]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hinv : ‖((‖x‖⁻¹ : ℝ) : ℂ)‖ = ‖x‖⁻¹ := by simp
  have hmax : ‖T (((‖x‖⁻¹ : ℝ) : ℂ) • x)‖ ≤ ‖T u‖ := hu_max <| by
    rw [mem_sphere_zero_iff_norm, norm_smul, hinv, inv_mul_cancel₀ hxpos.ne']
  rw [map_smul, norm_smul, hinv] at hmax
  have hle := (mul_le_mul_of_nonneg_left hmax hxpos.le).trans_eq (mul_comm _ _)
  rwa [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul] at hle

private theorem opNorm_pow_le_one {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (m : ℕ) : ‖T ^ m‖ ≤ 1 :=
  Nat.rec (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp) (fun _ ih => by
    rw [pow_succ']; exact (ContinuousLinearMap.opNorm_comp_le T _).trans
      ((mul_le_mul hT ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))) m

private theorem norm_pow_linearIsometryEquiv_apply (U : H ≃ₗᵢ[ℂ] H) (k : ℕ) (x : H) :
    ‖((U : H →L[ℂ] H) ^ k) x‖ = ‖x‖ := Nat.rec (by simp)
  (fun _ ih => by rw [pow_succ', mul_apply_eq_comp]; exact (U.norm_map _).trans ih) k

private theorem opNorm_proj_comp_unitary_le_one (U : H ≃ₗᵢ[ℂ] H) (W : Submodule ℂ H)
    [W.HasOrthogonalProjection] :
    ‖W.starProjection ∘L ((U : H →L[ℂ] H) ∘L W.starProjection)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa [one_mul] using (W.norm_starProjection_apply_le _).trans
      (by rw [U.norm_map]; exact W.norm_starProjection_apply_le x)

private theorem proj_unitary_succ_apply (U : H ≃ₗᵢ[ℂ] H) (W : Submodule ℂ H)
    [W.HasOrthogonalProjection] {k : ℕ} {u : H}
    (hTk : ((W.starProjection ∘L ((U : H →L[ℂ] H) ∘L W.starProjection)) ^ k) u =
      ((U : H →L[ℂ] H) ^ k) u) (hUk : ((U : H →L[ℂ] H) ^ k) u ∈ W) :
    ((W.starProjection ∘L ((U : H →L[ℂ] H) ∘L W.starProjection)) ^ (k + 1)) u =
      W.starProjection (((U : H →L[ℂ] H) ^ (k + 1)) u) := by
  rw [pow_succ', mul_apply_eq_comp, hTk]; dsimp
  rw [W.starProjection_eq_self_iff.mpr hUk, pow_succ', mul_apply_eq_comp]; rfl

end SpectralHelpers

private theorem opNorm_loopOp_le_one {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (U : H ≃ₗᵢ[ℂ] F)
    {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : ‖loopOp U Ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [loopOp_apply, one_mul]; exact (F₁.norm_orthogonalProjectionOnto_apply_le _).trans
      (by rw [U.norm_map]; exact (Ω.norm_map z).le)

/-- Spectral criterion: a nontrivial subspace `W` contains a nontrivial `U`-invariant subspace iff
`‖(P U P) ^ d'‖ = 1` for any `d' ≥ finrank W`. -/
theorem exists_invariant_submodule_iff_opNorm_pow_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (U : H ≃ₗᵢ[ℂ] H) (W : Submodule ℂ H)
    (hW : W ≠ ⊥) {d' : ℕ} (hd : Module.finrank ℂ W ≤ d') :
    (∃ K ≤ W, K ≠ ⊥ ∧ ∀ x ∈ K, U x ∈ K) ↔
      ‖(W.starProjection ∘L ((U : H →L[ℂ] H) ∘L W.starProjection)) ^ d'‖ = 1 := by
  set P : H →L[ℂ] H := W.starProjection; set T : H →L[ℂ] H := P ∘L ((U : H →L[ℂ] H) ∘L P)
  have hTpow_le : ∀ m : ℕ, ‖T ^ m‖ ≤ 1 := opNorm_pow_le_one (opNorm_proj_comp_unitary_le_one U W)
  refine ⟨fun ⟨K, hKW, hKne, hKinv⟩ => ?_, fun hnorm => ?_⟩
  · obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
    let u : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have hUk : ∀ k, ((U : H →L[ℂ] H) ^ k) u ∈ K ∧ (T ^ k) u = ((U : H →L[ℂ] H) ^ k) u :=
      Nat.rec ⟨Submodule.smul_mem K _ hvK, rfl⟩ fun k ih =>
        let hm : ((U : H →L[ℂ] H) ^ (k + 1)) u ∈ K := by
          rw [pow_succ', mul_apply_eq_comp]; exact hKinv _ ih.1
        ⟨hm, (proj_unitary_succ_apply U W ih.2 (hKW ih.1)).trans
          (W.starProjection_eq_self_iff.mpr (hKW hm))⟩
    exact le_antisymm (hTpow_le d') <| by
      simpa [(hUk d').2, norm_pow_linearIsometryEquiv_apply, hu] using (T ^ d').le_opNorm u
  · obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have : Nontrivial W := ⟨⟨⟨w, hwW⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
    have : Nontrivial H := ⟨⟨w, 0, hw0⟩⟩
    obtain ⟨u₀, hu₀, hTu₀⟩ := exists_unit_norm_apply_eq_opNorm (T ^ d'); rw [hnorm] at hTu₀
    have hnorm_Tk : ∀ k ≤ d', 1 ≤ ‖(T ^ k) u₀‖ := fun k hk => by
      have hs : (T ^ d') u₀ = (T ^ (d' - k)) ((T ^ k) u₀) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add, mul_apply_eq_comp]
      exact hTu₀ ▸ ((hs ▸ (T ^ (d' - k)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hTpow_le _) (norm_nonneg _))).trans_eq (one_mul _)
    have hUk : ∀ k ≤ d',
        ((U : H →L[ℂ] H) ^ k) u₀ ∈ W ∧ (T ^ k) u₀ = ((U : H →L[ℂ] H) ^ k) u₀ := by
      intro k hk; induction k with
      | zero =>
        have h1 := hnorm_Tk 1 (lt_of_lt_of_le (Module.finrank_pos (R := ℂ) (M := W)) hd)
        rw [pow_one] at h1
        exact ⟨(W.mem_iff_norm_starProjection u₀).mpr (le_antisymm
          (W.norm_starProjection_apply_le u₀) (hu₀ ▸ h1.trans
            ((W.norm_starProjection_apply_le (U (P u₀))).trans_eq (U.norm_map _)))), rfl⟩
      | succ k ih =>
        have hk' := ih (Nat.le_of_succ_le hk)
        have hTk1 := proj_unitary_succ_apply U W hk'.2 hk'.1
        have hmemW : ((U : H →L[ℂ] H) ^ (k + 1)) u₀ ∈ W := (W.mem_iff_norm_starProjection _).mpr
          (le_antisymm (W.norm_starProjection_apply_le _)
            (by rw [norm_pow_linearIsometryEquiv_apply, hu₀, ← hTk1]; exact hnorm_Tk _ hk))
        exact ⟨hmemW, hTk1.trans (W.starProjection_eq_self_iff.mpr hmemW)⟩
    let S : ℕ → Submodule ℂ H := Nat.rec ⊥ fun m prev => prev ⊔ (ℂ ∙ ((U : H →L[ℂ] H) ^ m) u₀)
    have hS_le : ∀ m ≤ Module.finrank ℂ W + 1, S m ≤ W := Nat.rec (fun _ => bot_le) fun m ih hm =>
      sup_le (ih (Nat.le_of_succ_le hm)) (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (hUk m (le_trans (Nat.lt_succ_iff.mp hm) hd)).1))
    have hS_gen : ∀ m j : ℕ, j < m → ((U : H →L[ℂ] H) ^ j) u₀ ∈ S m :=
      Nat.rec (fun _ hj => absurd hj (Nat.not_lt_zero _)) fun _ ih j hj =>
        (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun hj' => Submodule.mem_sup_left (ih j hj'))
          (fun heq => heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have hex_eq : ∃ k ≤ Module.finrank ℂ W, S k = S (k + 1) := by
      refine Classical.byContradiction fun hnone => ?_; push Not at hnone
      let rk : Submodule ℂ H → ℕ := fun K => Module.finrank ℂ ↥K
      have hfin : ∀ m ≤ Module.finrank ℂ W + 1, m ≤ rk (S m) := Nat.rec (fun _ => Nat.zero_le _)
        fun m ih hm => Nat.succ_le_of_lt <| lt_of_le_of_lt (ih (Nat.le_of_succ_le hm))
          (Submodule.finrank_strictMono (K := ℂ) (V := H) (lt_of_le_of_ne
            (le_sup_left : S m ≤ S (m + 1)) (hnone m (Nat.lt_succ_iff.mp hm))))
      have hcontra := hfin (Module.finrank ℂ W + 1) (le_refl _)
      have hle_fin : rk (S (Module.finrank ℂ W + 1)) ≤ Module.finrank ℂ W :=
        Submodule.finrank_mono (hS_le _ (le_refl _)); omega
    obtain ⟨k, hk_le, hk_eq⟩ := hex_eq
    have hne_bot : ∀ m, 0 < m → S m ≠ ⊥ := fun m hm hbot => by
      have hmem := hS_gen m 0 hm; simp [hbot] at hmem; simp [hmem] at hu₀
    have hS_inv : ∀ m ≤ k, S m ≤ (S k).comap (U : H →L[ℂ] H).toLinearMap :=
      Nat.rec (fun _ => bot_le) (fun m ih hm => sup_le (ih (Nat.le_of_succ_le hm))
        (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr <| by
          change (U : H →L[ℂ] H) (((U : H →L[ℂ] H) ^ m) u₀) ∈ S k
          rw [← mul_apply_eq_comp, ← pow_succ', hk_eq]
          exact hS_gen (k + 1) (m + 1) (Nat.lt_succ_of_le hm)))
    exact ⟨S k, hS_le k (Nat.le_succ_of_le hk_le), hne_bot k (Nat.pos_of_ne_zero fun hk0 =>
      hne_bot 1 Nat.zero_lt_one (by rw [hk0] at hk_eq; exact hk_eq.symm)),
      fun _ hx => hS_inv k (le_refl k) hx⟩

/-- Exact-finrank spectral criterion for a nontrivial `U`-invariant subspace inside `W`. -/
theorem exists_invariant_submodule_iff_opNorm_pow_finrank_eq_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (U : H ≃ₗᵢ[ℂ] H)
    (W : Submodule ℂ H) (hW : W ≠ ⊥) :
    (∃ K ≤ W, K ≠ ⊥ ∧ ∀ x ∈ K, U x ∈ K) ↔
      ‖(W.starProjection ∘L ((U : H →L[ℂ] H) ∘L W.starProjection)) ^ Module.finrank ℂ W‖ = 1 :=
  exists_invariant_submodule_iff_opNorm_pow_eq_one U W hW (le_refl _)

/-- Necessity of `‖loopOp U Ω‖ = 1` whenever `maxInvariantSubspace U Ω ≠ ⊥`. -/
theorem opNorm_loopOp_eq_one_of_maxInvariantSubspace_ne_bot {H F : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (hV : maxInvariantSubspace U Ω ≠ ⊥) : ‖loopOp U Ω‖ = 1 := by
  obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  obtain ⟨y, _, hy⟩ := (isLoopInvariant_iff U Ω _).mp
    (isLoopInvariant_maxInvariantSubspace U Ω) x hxV
  have h1 := (loopOp U Ω).le_opNorm x
  rw [show loopOp U Ω x = y by
      rw [loopOp_apply, hy, F₁.orthogonalProjectionOnto_mem_subspace_eq_self],
    show ‖y‖ = ‖x‖ from by change ‖(y : F)‖ = ‖x‖; rw [← hy, U.norm_map]; exact Ω.norm_map x]
    at h1
  exact le_antisymm (opNorm_loopOp_le_one U Ω)
    ((le_mul_iff_one_le_left (norm_pos_iff.mpr hx0)).mp h1)

/-- Counterexample on `ℂ³`: the cyclic shift satisfies `‖loopOp‖ = 1` and `‖(P U P) ^ 1‖ = 1`
on a `2`-dimensional subspace `W` with no nontrivial invariant subspace
(`maxInvariantSubspace = ⊥`). -/
theorem cyclicShift_opNorm_eq_one_without_invariant :
    let H := EuclideanSpace ℂ (Fin 3)
    let U : H ≃ₗᵢ[ℂ] H :=
      { toFun := fun x => !₂[x 2, x 0, x 1], invFun := fun x => !₂[x 1, x 2, x 0]
        left_inv := fun _ => by ext i; fin_cases i <;> rfl
        right_inv := fun _ => by ext i; fin_cases i <;> rfl
        map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
        norm_map' := fun x => by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
          change ‖x 2‖ ^ 2 + ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2; ring }
    let W : Submodule ℂ H := (ℂ ∙ EuclideanSpace.single (2 : Fin 3) 1)ᗮ
    let Ω : W ≃ₗᵢ[ℂ] W := LinearIsometryEquiv.refl ℂ W
    ‖loopOp U Ω‖ = 1 ∧ maxInvariantSubspace U Ω = ⊥ ∧
      ‖(W.starProjection ∘L ((U : H →L[ℂ] H) ∘L W.starProjection)) ^ 1‖ = 1 ∧
      ¬ ∃ K ≤ W, K ≠ ⊥ ∧ ∀ x ∈ K, U x ∈ K := by
  intro H U W Ω; have hmemW : ∀ x : H, x ∈ W ↔ x 2 = 0 := fun x => by
    dsimp only [W]; rw [Submodule.mem_orthogonal]; refine ⟨fun h => by
      simpa [H, EuclideanSpace.inner_single_left] using h (EuclideanSpace.single (2 : Fin 3)
        (1 : ℂ)) (Submodule.mem_span_singleton_self _), fun hx2 _ hmem => by
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
      rw [inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul, hx2, mul_zero]⟩
  let e₀ : W := ⟨EuclideanSpace.single 0 1, (hmemW _).mpr (by simp)⟩
  let e₁ : W := ⟨EuclideanSpace.single 1 1, (hmemW _).mpr (by simp)⟩
  have he0 : ‖e₀‖ = 1 := by change ‖EuclideanSpace.single (0 : Fin 3) (1 : ℂ)‖ = 1; simp
  have he1 : ‖e₁‖ = 1 := by change ‖EuclideanSpace.single (1 : Fin 3) (1 : ℂ)‖ = 1; simp
  have hUe0 : U (e₀ : H) = (e₁ : H) := by ext i; fin_cases i <;> simp [U, e₀, e₁]
  have hloop_norm : ‖loopOp U Ω‖ = 1 := le_antisymm (opNorm_loopOp_le_one U Ω) <| by
    have he01 : loopOp U Ω e₀ = e₁ := Subtype.ext <| by
      rw [loopOp_apply, ← W.starProjection_apply]
      change W.starProjection (U (e₀ : H)) = (e₁ : H)
      rw [hUe0, W.starProjection_eq_self_iff.mpr e₁.2]
    simpa [he01, he0, he1] using (loopOp U Ω).le_opNorm e₀
  have hno_inv : ¬ ∃ K ≤ W, K ≠ ⊥ ∧ ∀ x ∈ K, U x ∈ K := fun ⟨K, hKW, hKne, hKinv⟩ => by
    obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
    have hx2 := (hmemW x).mp (hKW hxK)
    have hx1 : x 1 = 0 := by simpa [U] using (hmemW (U x)).mp (hKW (hKinv x hxK))
    have hx0' : x 0 = 0 := by simpa [U] using (hmemW (U (U x))).mp (hKW (hKinv _ (hKinv x hxK)))
    exact hx0 (by ext i; fin_cases i <;> simp [hx0', hx1, hx2])
  have hVbot : maxInvariantSubspace U Ω = ⊥ := Classical.byContradiction fun hne => hno_inv
    ⟨(maxInvariantSubspace U Ω).map W.subtype, fun _ ⟨x, _, hx⟩ => hx ▸ x.2, fun hbot =>
      hne (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot ℂ).mpr <| Subtype.ext <|
        (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨x, hx, rfl⟩)), fun _ ⟨x, hx, hxy⟩ =>
      let ⟨y, hy, hy_eq⟩ := (isLoopInvariant_iff U Ω _).mp
        (isLoopInvariant_maxInvariantSubspace U Ω) x hx; ⟨y, hy, hxy ▸ hy_eq.symm⟩⟩
  have hpow1 : ‖(W.starProjection ∘L ((U : H →L[ℂ] H) ∘L W.starProjection)) ^ 1‖ = 1 := by
    rw [pow_one]; refine le_antisymm (opNorm_proj_comp_unitary_le_one U W) ?_
    have h1 := (W.starProjection ∘L ((U : H →L[ℂ] H) ∘L W.starProjection)).le_opNorm (e₀ : H)
    change ‖W.starProjection (U (W.starProjection (e₀ : H)))‖ ≤ _ * ‖(e₀ : H)‖ at h1
    rw [W.starProjection_eq_self_iff.mpr e₀.2, hUe0, W.starProjection_eq_self_iff.mpr e₁.2,
      show ‖(e₁ : H)‖ = 1 from he1, show ‖(e₀ : H)‖ = 1 from he0, mul_one] at h1; exact h1
  exact ⟨hloop_norm, hVbot, hpow1, hno_inv⟩

end SpectralCriterion

section Example1

private lemma complex_mul_star_self (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℂ) := by
  simpa [RCLike.star_def] using Complex.mul_conj' z

private lemma complex_star_mul_self (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℂ) := by
  simpa [RCLike.star_def] using Complex.conj_mul' z

/-- Generic `2 × 2` unitary operator `[[t, -ω r*], [r, ω t*]]` on `ℂ²`. -/
noncomputable def ex1Unitary (t r ω : ℂ) (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) (hω : ‖ω‖ = 1) :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) := by
  let L : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun x => !₂[t * x 0 - ω * star r * x 1, r * x 0 + ω * star t * x 1]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring }
  refine LinearIsometry.toLinearIsometryEquiv ⟨L, fun x => ?_⟩ (by simp)
  have htrC : star t * t + star r * r = 1 := by
    rw [complex_star_mul_self, complex_star_mul_self]; exact_mod_cast htr
  have hωC : star ω * ω = 1 := by rw [complex_star_mul_self, hω]; norm_num
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), show ⟪L x, L x⟫_ℂ = ⟪x, x⟫_ℂ from ?_]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, L, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
    ← RCLike.star_def, star_sub, star_add, star_mul, star_star]
  linear_combination (x 0 * star (x 0) + x 1 * star (x 1)) * htrC +
    (star t * t + star r * r) * (x 1 * star (x 1)) * hωC

@[simp] theorem ex1Unitary_apply_zero (t r ω : ℂ) (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) (hω : ‖ω‖ = 1)
    (x : EuclideanSpace ℂ (Fin 2)) :
    ex1Unitary t r ω htr hω x 0 = t * x 0 - ω * star r * x 1 := by rfl

@[simp] theorem ex1Unitary_apply_one (t r ω : ℂ) (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) (hω : ‖ω‖ = 1)
    (x : EuclideanSpace ℂ (Fin 2)) :
    ex1Unitary t r ω htr hω x 1 = r * x 0 + ω * star t * x 1 := by rfl

/-- The lower-component subspace `H₁ = F₁ = span {e₁}` of `ℂ²`. -/
noncomputable def ex1Subspace : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ℂ ∙ EuclideanSpace.single (1 : Fin 2) 1

theorem mem_ex1Subspace_iff (x : EuclideanSpace ℂ (Fin 2)) : x ∈ ex1Subspace ↔ x 0 = 0 := by
  simp only [ex1Subspace, Submodule.mem_span_singleton]
  exact ⟨fun ⟨_, hc⟩ => by subst hc; simp, fun h => ⟨x 1, by ext i; fin_cases i <;> simp [h]⟩⟩

theorem mem_ex1Subspace_orthogonal_iff (x : EuclideanSpace ℂ (Fin 2)) :
    x ∈ ex1Subspaceᗮ ↔ x 1 = 0 := by
  rw [ex1Subspace, Submodule.mem_orthogonal]; refine ⟨fun h => ?_, fun hx1 _ hmem => ?_⟩
  · simpa [EuclideanSpace.inner_single_left] using
      h (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) (Submodule.mem_span_singleton_self _)
  · rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
    rw [inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul, hx1, mul_zero]

/-- Unitary connection `Ω = ω_Ω • id` on `ex1Subspace`. -/
noncomputable def ex1Conn (ωΩ : ℂ) (hωΩ : ‖ωΩ‖ = 1) : ex1Subspace ≃ₗᵢ[ℂ] ex1Subspace where
  toFun x := ⟨ωΩ • (x : EuclideanSpace ℂ (Fin 2)), Submodule.smul_mem _ ωΩ x.2⟩
  invFun x := ⟨ωΩ⁻¹ • (x : EuclideanSpace ℂ (Fin 2)), Submodule.smul_mem _ ωΩ⁻¹ x.2⟩
  left_inv _ := Subtype.ext <| by
    dsimp; rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mp (hωΩ ▸ one_ne_zero)), one_smul]
  right_inv _ := Subtype.ext <| by
    dsimp; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mp (hωΩ ▸ one_ne_zero)), one_smul]
  map_add' _ _ := Subtype.ext (smul_add _ _ _); map_smul' _ _ := Subtype.ext (smul_comm _ _ _)
  norm_map' x := (norm_smul ωΩ (x : EuclideanSpace ℂ (Fin 2))).trans (by rw [hωΩ, one_mul]; rfl)

@[simp] theorem coe_ex1Conn (ωΩ : ℂ) (hωΩ : ‖ωΩ‖ = 1) (x : ex1Subspace) :
    ((ex1Conn ωΩ hωΩ x : ex1Subspace) : EuclideanSpace ℂ (Fin 2)) =
      ωΩ • (x : EuclideanSpace ℂ (Fin 2)) := by rfl

private theorem ex1_denom_ne_zero {t ω ωΩ : ℂ} (hω : ‖ω‖ = 1) (hωΩ : ‖ωΩ‖ = 1)
    (ht : t ≠ ω * ωΩ) : 1 - ω * ωΩ * star t ≠ 0 := fun h => ht (star_injective <| by
  have hωu : ω * star ω = 1 := by rw [complex_mul_star_self, hω]; norm_num
  have hωΩu : ωΩ * star ωΩ = 1 := by rw [complex_mul_star_self, hωΩ]; norm_num
  rw [star_mul]
  linear_combination -(star ω * star ωΩ) * h - (star t * ωΩ * star ωΩ) * hωu - star t * hωΩu)

private theorem ex1_reduction_coords {t r ω ωΩ : ℂ} (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1)
    (hω : ‖ω‖ = 1) (hωΩ : ‖ωΩ‖ = 1) {ψ₀ φ₀ : ↥ex1Subspaceᗮ} {ψ₁ φ₁ : ex1Subspace}
    (hsys : ReductionSystem (ex1Unitary t r ω htr hω) (ex1Conn ωΩ hωΩ) ψ₀ ψ₁ φ₀ φ₁) :
    (φ₀ : EuclideanSpace ℂ (Fin 2)) 0 = t * (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 -
      ω * star r * ωΩ * (φ₁ : EuclideanSpace ℂ (Fin 2)) 1 ∧
    (1 - ω * ωΩ * star t) * (φ₁ : EuclideanSpace ℂ (Fin 2)) 1 =
      r * (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 := by
  obtain ⟨heq, hψ⟩ := (reductionSystem_def _ _ _ _ _ _).mp hsys
  have hψ1 : (ψ₁ : EuclideanSpace ℂ (Fin 2)) 1 = ωΩ * (φ₁ : EuclideanSpace ℂ (Fin 2)) 1 := by
    simpa using congrArg (· 1) hψ
  have heq0 := congrArg (· 0) heq; have heq1 := congrArg (· 1) heq
  simp only [PiLp.add_apply, ex1Unitary_apply_zero, ex1Unitary_apply_one,
    (mem_ex1Subspace_iff _).mp φ₁.2, (mem_ex1Subspace_iff _).mp ψ₁.2,
    (mem_ex1Subspace_orthogonal_iff _).mp ψ₀.2, (mem_ex1Subspace_orthogonal_iff _).mp φ₀.2,
    hψ1, add_zero, zero_add] at heq0 heq1
  exact ⟨by linear_combination heq0, by linear_combination heq1⟩

private theorem ex1_case_formula {t r ω ωΩ : ℂ} (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1)
    (hω : ‖ω‖ = 1) (hωΩ : ‖ωΩ‖ = 1) (ht : t ≠ ω * ωΩ) :
    t - ω * star r * ωΩ * (r / (1 - ω * ωΩ * star t)) =
      -(1 / (ω * ωΩ)) * ((t - ω * ωΩ) / star (t - ω * ωΩ)) := by
  have hd := ex1_denom_ne_zero hω hωΩ ht
  have htrC : t * star t + r * star r = 1 := by
    rw [complex_mul_star_self, complex_mul_star_self]; exact_mod_cast htr
  have hωp : (ω * ωΩ) * star (ω * ωΩ) = 1 := by
    rw [complex_mul_star_self, norm_mul, hω, hωΩ]; norm_num
  rw [show t - ω * star r * ωΩ * (r / (1 - ω * ωΩ * star t)) = (t * (1 - ω * ωΩ * star t) -
    ω * star r * ωΩ * r) / (1 - ω * ωΩ * star t) by field_simp [hd],
    show t * (1 - ω * ωΩ * star t) - ω * star r * ωΩ * r = t - ω * ωΩ by
      linear_combination -(ω * ωΩ) * htrC,
    show 1 - ω * ωΩ * star t = -(ω * ωΩ) * star (t - ω * ωΩ) by
      rw [star_sub]; linear_combination -hωp]; ring

private theorem unit_circle_real_branch {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ‖(√(1 - ε ^ 2) : ℂ)‖ ^ 2 + ‖(ε : ℂ)‖ ^ 2 = 1 ∧ √(1 - ε ^ 2) < 1 ∧
      1 - √(1 - ε ^ 2) ≤ ε ^ 2 := by
  have hsq : √(1 - ε ^ 2) ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt (by nlinarith)
  refine ⟨by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg hε0.le, hsq]; ring,
    lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [hsq]; nlinarith),
    by have := Real.sqrt_nonneg (1 - ε ^ 2); nlinarith⟩

/-- Non-degenerate branch (`r ≠ 0`) of the `2 × 2` unitary reduction: `F₁ ⊓ U H₁ = ⊥`, `V = ⊥`,
unique `φ₁`, and the rational formula for `(Ω · U) ψ₀` in `t - ω ω_Ω`. -/
theorem ex1_case_i {t r ω ωΩ : ℂ} (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) (hω : ‖ω‖ = 1)
    (hωΩ : ‖ωΩ‖ = 1) (hr : r ≠ 0) (ψ₀ : ↥ex1Subspaceᗮ) :
    ex1Subspace ⊓ ex1Subspace.map (ex1Unitary t r ω htr hω).toLinearMap = ⊥ ∧
      maxInvariantSubspace (ex1Unitary t r ω htr hω) (ex1Conn ωΩ hωΩ) = ⊥ ∧
      1 - ω * ωΩ * star t ≠ 0 ∧
      (∀ ψ₁ φ₀ φ₁, ReductionSystem (ex1Unitary t r ω htr hω) (ex1Conn ωΩ hωΩ) ψ₀ ψ₁ φ₀ φ₁ →
        (φ₁ : EuclideanSpace ℂ (Fin 2)) 1 =
          (r / (1 - ω * ωΩ * star t)) * (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0) ∧
      (unitaryReduction (ex1Unitary t r ω htr hω) (ex1Conn ωΩ hωΩ) ψ₀ :
        EuclideanSpace ℂ (Fin 2)) 0 = -(1 / (ω * ωΩ)) *
          ((t - ω * ωΩ) / star (t - ω * ωΩ)) * (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 := by
  set U := ex1Unitary t r ω htr hω; set Ω := ex1Conn ωΩ hωΩ
  have ht : t ≠ ω * ωΩ := fun h => by
    have := sq_pos_of_pos (norm_pos_iff.mpr hr); nlinarith [show ‖t‖ = 1 by simp [h, hω, hωΩ]]
  have hd := ex1_denom_ne_zero hω hωΩ ht
  have hinter : ex1Subspace ⊓ ex1Subspace.map U.toLinearMap = ⊥ := eq_bot_iff.mpr
    fun y ⟨hyF, z, hzH, hyz⟩ => by
      subst hyz; have hz0 := (mem_ex1Subspace_iff z).mp hzH
      have hz1 : z 1 = 0 := by simpa [U, hz0, hr, norm_ne_zero_iff.mp (hω ▸ one_ne_zero)]
        using (mem_ex1Subspace_iff (U z)).mp hyF
      ext i; fin_cases i <;> simp [U, hz0, hz1]
  have hphi1_eq : ∀ ψ₁ φ₀ φ₁, ReductionSystem U Ω ψ₀ ψ₁ φ₀ φ₁ →
      (φ₁ : EuclideanSpace ℂ (Fin 2)) 1 =
        (r / (1 - ω * ωΩ * star t)) * (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 := fun _ _ _ hsys => by
    rw [div_mul_eq_mul_div, eq_div_iff hd, mul_comm]
    exact (ex1_reduction_coords htr hω hωΩ hsys).2
  refine ⟨hinter, eq_bot_iff.mpr fun x hx => (Submodule.mem_bot ℂ).mpr <| Subtype.ext <|
    (Submodule.mem_bot ℂ).mp <| hinter ▸ ⟨x.2, maxInvariantSubspace_le_comap_map U Ω hx⟩,
    hd, hphi1_eq, ?_⟩
  obtain ⟨ψ₁, φ₁, hsys⟩ := unitaryReduction_spec U Ω ψ₀
  have hcs := ex1_reduction_coords htr hω hωΩ hsys; rw [hphi1_eq ψ₁ _ φ₁ hsys] at hcs
  rw [hcs.1, ← ex1_case_formula htr hω hωΩ ht]; ring

/-- Decoupled off-resonance branch (`r = 0`, `t ≠ ω ω_Ω`): `V = F₁`, `V₁ = ⊥`, unique `φ₁ = 0`,
and `(Ω · U) ψ₀ = t ψ₀`. -/
theorem ex1_case_ii {t r ω ωΩ : ℂ} (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) (hω : ‖ω‖ = 1)
    (hωΩ : ‖ωΩ‖ = 1) (hr : r = 0) (ht : t ≠ ω * ωΩ) (ψ₀ : ↥ex1Subspaceᗮ) :
    maxInvariantSubspace (ex1Unitary t r ω htr hω) (ex1Conn ωΩ hωΩ) = ⊤ ∧
      fixedSubspace (ex1Unitary t r ω htr hω) (ex1Conn ωΩ hωΩ) = ⊥ ∧
      (∀ ψ₁ φ₀ φ₁, ReductionSystem (ex1Unitary t r ω htr hω) (ex1Conn ωΩ hωΩ) ψ₀ ψ₁ φ₀ φ₁ →
        φ₁ = 0) ∧
      (unitaryReduction (ex1Unitary t r ω htr hω) (ex1Conn ωΩ hωΩ) ψ₀ :
        EuclideanSpace ℂ (Fin 2)) 0 = t * (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 ∧
      t * (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 = -(1 / (ω * ωΩ)) *
        ((t - ω * ωΩ) / star (t - ω * ωΩ)) * (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 := by
  set U := ex1Unitary t r ω htr hω; set Ω := ex1Conn ωΩ hωΩ
  have hd := ex1_denom_ne_zero hω hωΩ ht
  have hmap : ex1Subspace = ex1Subspace.map U.toLinearMap := le_antisymm (fun x hx =>
    ⟨(star ω * t) • x, Submodule.smul_mem _ _ hx, by
      have hωu : ω * star ω = 1 := by rw [complex_mul_star_self, hω]; norm_num
      have htu : star t * t = 1 := by
        rw [complex_star_mul_self]; exact_mod_cast (by simpa [hr] using htr : ‖t‖ ^ 2 = 1)
      ext i; fin_cases i
      · simp [U, hr, (mem_ex1Subspace_iff x).mp hx]
      · change r * ((star ω * t) • x) 0 + ω * star t * ((star ω * t) • x) 1 = x 1
        rw [hr, zero_mul, zero_add, PiLp.smul_apply, smul_eq_mul]
        linear_combination (star t * t * x 1) * hωu + x 1 * htu⟩)
    (fun _ ⟨y, hy, hy_eq⟩ => hy_eq ▸ (mem_ex1Subspace_iff _).mpr
      (by simp [U, hr, (mem_ex1Subspace_iff y).mp hy]))
  have hkill : ∀ φ₁ : ex1Subspace,
      (1 - ω * ωΩ * star t) * (φ₁ : EuclideanSpace ℂ (Fin 2)) 1 = 0 → φ₁ = 0 := fun φ₁ h1 => by
    ext1; ext i; fin_cases i <;>
      simp [(mem_ex1Subspace_iff _).mp φ₁.2, (mul_eq_zero.mp h1).resolve_left hd]
  have hV1bot : fixedSubspace U Ω = ⊥ := eq_bot_iff.mpr fun φ₁ hφ₁ =>
    (Submodule.mem_bot ℂ).mpr <| hkill φ₁ <| by
      have h1 := (ex1_reduction_coords htr hω hωΩ (ψ₀ := (0 : ↥ex1Subspaceᗮ))
        (φ₀ := (0 : ↥ex1Subspaceᗮ)) (ψ₁ := Ω φ₁) (φ₁ := φ₁) ((reductionSystem_def
          _ _ _ _ _ _).mpr ⟨by simpa using ((mem_fixedSubspace_iff U Ω φ₁).mp hφ₁).symm,
          rfl⟩)).2; rwa [hr, zero_mul] at h1
  have hphi1_zero : ∀ ψ₁ φ₀ φ₁, ReductionSystem U Ω ψ₀ ψ₁ φ₀ φ₁ → φ₁ = 0 := fun _ _ φ₁ hsys =>
    hkill φ₁ (by have h1 := (ex1_reduction_coords htr hω hωΩ hsys).2; rwa [hr, zero_mul] at h1)
  have hform := ex1_case_formula htr hω hωΩ ht; rw [hr] at hform
  simp only [star_zero, mul_zero, zero_mul, sub_zero] at hform
  obtain ⟨ψ₁, φ₁, hsys⟩ := unitaryReduction_spec U Ω ψ₀
  have hcs := ex1_reduction_coords htr hω hωΩ hsys; rw [hphi1_zero ψ₁ _ φ₁ hsys] at hcs
  exact ⟨maxInvariantSubspace_eq_top_of_map_eq U Ω hmap, hV1bot, hphi1_zero,
    by simpa using hcs.1, by conv_lhs => rw [hform]⟩

/-- Resonant branch (`t = ω ω_Ω`): `r = 0`, `V₁ = F₁`, arbitrary `φ₁ ∈ F₁` solves the reduction
system, and `(Ω · U) ψ₀ = t ψ₀`. -/
theorem ex1_case_iii {t r ω ωΩ : ℂ} (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) (hω : ‖ω‖ = 1)
    (hωΩ : ‖ωΩ‖ = 1) (ht : t = ω * ωΩ) (ψ₀ : ↥ex1Subspaceᗮ) :
    r = 0 ∧
      fixedSubspace (ex1Unitary t r ω htr hω) (ex1Conn ωΩ hωΩ) = ⊤ ∧
      (∀ φ₁ : ex1Subspace,
        ReductionSystem (ex1Unitary t r ω htr hω) (ex1Conn ωΩ hωΩ) ψ₀
          (ex1Conn ωΩ hωΩ φ₁) ⟨t • (ψ₀ : EuclideanSpace ℂ (Fin 2)),
            Submodule.smul_mem _ t ψ₀.2⟩ φ₁) ∧
      (unitaryReduction (ex1Unitary t r ω htr hω) (ex1Conn ωΩ hωΩ) ψ₀ :
        EuclideanSpace ℂ (Fin 2)) 0 = t * (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 := by
  set U := ex1Unitary t r ω htr hω; set Ω := ex1Conn ωΩ hωΩ
  have hr : r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by nlinarith [show ‖t‖ = 1 by simp [ht, hω, hωΩ]]))
  have hωω : ω * star ω = 1 := by rw [complex_mul_star_self, hω]; norm_num
  have hωΩωΩ : ωΩ * star ωΩ = 1 := by rw [complex_mul_star_self, hωΩ]; norm_num
  have hmul : ω * (starRingEnd ℂ) t * ωΩ = 1 := by
    rw [← RCLike.star_def, ht, star_mul]; linear_combination (ω * star ω) * hωΩωΩ + hωω
  let φ₀ : ↥ex1Subspaceᗮ := ⟨t • (ψ₀ : EuclideanSpace ℂ (Fin 2)), Submodule.smul_mem _ t ψ₀.2⟩
  have hsol : ∀ φ₁ : ex1Subspace, ReductionSystem U Ω ψ₀ (Ω φ₁) φ₀ φ₁ := fun φ₁ =>
    (reductionSystem_def _ _ _ _ _ _).mpr ⟨by
      ext i; fin_cases i
      · simp [φ₀, U, hr, (mem_ex1Subspace_iff _).mp φ₁.2, (mem_ex1Subspace_iff _).mp (Ω φ₁).2]
      · simp [φ₀, U, Ω, hr, (mem_ex1Subspace_orthogonal_iff _).mp ψ₀.2]
        linear_combination -(φ₁ : EuclideanSpace ℂ (Fin 2)) 1 * hmul, rfl⟩
  refine ⟨hr, eq_top_iff.mpr fun φ₁ _ => (mem_fixedSubspace_iff U Ω φ₁).mpr (by
    ext i; fin_cases i
    · simp [U, Ω, hr, (mem_ex1Subspace_iff _).mp φ₁.2]
    · simp [U, Ω, hr]; linear_combination (φ₁ : EuclideanSpace ℂ (Fin 2)) 1 * hmul), hsol,
    by rw [← eq_unitaryReduction_of_reductionSystem (hsol 0)]; rfl⟩

/-- Unboundedness of `‖φ₁‖` for fixed unit `ψ₀` as `(t, r) → (1, 0)` in the `2 × 2` model. -/
theorem ex1_phi1_unbounded (M : ℝ) :
    ∃ (t r : ℂ) (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) (ψ₀ : ↥ex1Subspaceᗮ) (ψ₁ : ex1Subspace)
      (φ₀ : ↥ex1Subspaceᗮ) (φ₁ : ex1Subspace),
      r ≠ 0 ∧ ‖ψ₀‖ = 1 ∧
      ReductionSystem (ex1Unitary t r 1 htr norm_one) (ex1Conn 1 norm_one) ψ₀ ψ₁ φ₀ φ₁ ∧
      M < ‖φ₁‖ := by
  let ε : ℝ := min (1 / 2) (1 / (|M| + 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hbr := unit_circle_real_branch hε_pos (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  let tR := √(1 - ε ^ 2); let t : ℂ := (tR : ℂ); let r : ℂ := (ε : ℂ)
  have hr0 : r ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
  let ψ₀ : ↥ex1Subspaceᗮ :=
    ⟨EuclideanSpace.single 0 1, (mem_ex1Subspace_orthogonal_iff _).mpr (by simp)⟩
  obtain ⟨ψ₁, φ₁, hsys⟩ := unitaryReduction_spec (ex1Unitary t r 1 hbr.1 norm_one)
    (ex1Conn 1 norm_one) ψ₀
  refine ⟨t, r, hbr.1, ψ₀, ψ₁, unitaryReduction _ _ ψ₀, φ₁, hr0,
    by change ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1; simp, hsys, ?_⟩
  have hφ1_1 := (ex1_case_i hbr.1 norm_one norm_one hr0 ψ₀).2.2.2.1 ψ₁ _ φ₁ hsys
  have hφ1_norm : ‖φ₁‖ = ‖(φ₁ : EuclideanSpace ℂ (Fin 2)) 1‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, (mem_ex1Subspace_iff _).mp φ₁.2]; simp
  have h1mt : 0 < 1 - tR := sub_pos.mpr hbr.2.1
  rw [hφ1_norm, hφ1_1, show (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 = 1 by simp [ψ₀],
    mul_one, one_mul, one_mul, show ‖r / (1 - star t)‖ = ε / (1 - tR) by
      rw [show star t = t from Complex.conj_ofReal tR, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hε_pos.le, show (1 : ℂ) - t = ((1 - tR : ℝ) : ℂ) by simp [t],
        Complex.norm_real, Real.norm_of_nonneg h1mt.le]]
  have hinv : 1 / ε ≤ ε / (1 - tR) :=
    (div_le_div_iff₀ hε_pos h1mt).mpr (by simpa [tR, sq] using hbr.2.2)
  have h2 : |M| + 2 ≤ 1 / ε := (le_div_iff₀ hε_pos).mpr <| (mul_le_mul_of_nonneg_left
    (min_le_right _ _) (by positivity)).trans_eq (mul_one_div_cancel (by positivity))
  linarith [le_abs_self M]

/-- Discontinuity of `Ω · U` at `t = ω ω_Ω` (`(1, 0, 1, 1)`), contrasted with continuity along
`|t| = 1`. -/
theorem ex1_discontinuous_at_resonant :
    let e₀ : ↥ex1Subspaceᗮ :=
      ⟨EuclideanSpace.single 0 1, (mem_ex1Subspace_orthogonal_iff _).mpr (by simp)⟩
    let S : Set (ℂ × ℂ × ℂ × ℂ) :=
      {p | ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 = 1 ∧ ‖p.2.2.1‖ = 1 ∧ ‖p.2.2.2‖ = 1}
    let f : ℂ × ℂ × ℂ × ℂ → ℂ := fun p =>
      if h : p ∈ S then
        (unitaryReduction (ex1Unitary p.1 p.2.1 p.2.2.1 h.1 h.2.1)
          (ex1Conn p.2.2.2 h.2.2) e₀ : EuclideanSpace ℂ (Fin 2)) 0
      else 0
    f (1, 0, 1, 1) = 1 ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        ((√(1 - ε ^ 2) : ℂ), (ε : ℂ), (1 : ℂ), (1 : ℂ)) ∈ S ∧
        f ((√(1 - ε ^ 2) : ℂ), (ε : ℂ), (1 : ℂ), (1 : ℂ)) = -1) ∧
      ¬ ContinuousWithinAt f S (1, 0, 1, 1) ∧
      Filter.Tendsto f (nhdsWithin (1, 0, 1, 1) (S ∩ {p | ‖p.1‖ = 1})) (nhds 1) := by
  intro e₀ S f; have he0 : (e₀ : EuclideanSpace ℂ (Fin 2)) 0 = 1 := by simp [e₀]
  have hf1 : f (1, 0, 1, 1) = 1 := by
    dsimp only [f]; split_ifs with h
    · simpa [he0] using (ex1_case_iii h.1 h.2.1 h.2.2 (by norm_num) e₀).2.2.2
    · exact absurd (by simp [S]) h
  have hbranch : ∀ ε : ℝ, 0 < ε → ε < 1 → ((√(1 - ε ^ 2) : ℂ), (ε : ℂ), (1 : ℂ), (1 : ℂ)) ∈ S ∧
      f ((√(1 - ε ^ 2) : ℂ), (ε : ℂ), (1 : ℂ), (1 : ℂ)) = -1 := fun ε hε0 hε1 => by
    have hbr := unit_circle_real_branch hε0 hε1
    have hmem : ((√(1 - ε ^ 2) : ℂ), (ε : ℂ), (1 : ℂ), (1 : ℂ)) ∈ S := ⟨hbr.1, norm_one, norm_one⟩
    refine ⟨hmem, ?_⟩; dsimp only [f]; split_ifs
    have hc := (ex1_case_i hmem.1 hmem.2.1 hmem.2.2
      (Complex.ofReal_ne_zero.mpr hε0.ne') e₀).2.2.2.2
    have hne : (√(1 - ε ^ 2) : ℂ) - 1 ≠ 0 := fun h => by
      linarith [hbr.2.1, Complex.ofReal_inj.mp (sub_eq_zero.mp h)]
    dsimp only at hc; rw [hc, he0, mul_one, one_mul, show star ((√(1 - ε ^ 2) : ℂ) - 1) =
      (√(1 - ε ^ 2) : ℂ) - 1 by simp, div_self hne]; norm_num
  refine ⟨hf1, hbranch, fun hcont => ?_, ?_⟩
  · have hpre : f ⁻¹' Metric.ball (f (1, 0, 1, 1)) 1 ∈ nhdsWithin ((1 : ℂ), 0, 1, 1) S :=
      hcont.tendsto (Metric.ball_mem_nhds _ zero_lt_one)
    rw [hf1, Metric.mem_nhdsWithin_iff] at hpre; obtain ⟨δ, hδ_pos, hδ⟩ := hpre
    let ε : ℝ := min (1 / 2) (δ / 2); have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
    have hbr := unit_circle_real_branch hε0 (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    have hb := hbranch ε hε0 (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    have hmem := hδ ⟨by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      simp only [dist_self, max_lt_iff, Complex.dist_eq, sub_zero,
        show (√(1 - ε ^ 2) : ℂ) - 1 = ((√(1 - ε ^ 2) - 1 : ℝ) : ℂ) by simp, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hε0.le, abs_of_nonpos (sub_nonpos.mpr hbr.2.1.le)]
      exact ⟨by nlinarith [hbr.2.2, show ε ≤ 1 / 2 from min_le_left _ _,
          show ε ≤ δ / 2 from min_le_right _ _, hε0.le, hδ_pos],
        by linarith [min_le_right (1 / 2) (δ / 2)], hδ_pos, hδ_pos⟩, hb.1⟩
    simp only [Set.mem_preimage, Metric.mem_ball, hb.2, Complex.dist_eq] at hmem; norm_num at hmem
  · refine continuous_fst.continuousAt.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p ⟨hpS, hp1⟩
    have hp2 : p.2.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by have hpS1 := hpS.1; rw [hp1, one_pow] at hpS1; linarith))
    dsimp only [f]; split_ifs; by_cases ht : p.1 = p.2.2.1 * p.2.2.2
    · simpa [he0] using (ex1_case_iii hpS.1 hpS.2.1 hpS.2.2 ht e₀).2.2.2.symm
    · simpa [he0] using (ex1_case_ii hpS.1 hpS.2.1 hpS.2.2 hp2 ht e₀).2.2.2.1.symm

end Example1

section AlgebraicProperties

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Sequential unitary reductions satisfy `(Ω₁ ⊕ Ω₂) · U = Ω₁ · (Ω₂ · U)`. -/
theorem unitaryReduction_sequential (U : H ≃ₗᵢ[ℂ] F) {H₁ H₂ : Submodule ℂ H}
    {F₁ F₂ : Submodule ℂ F} (hH : H₁ ⟂ H₂) (hF : F₁ ⟂ F₂) (Ω₁ : F₁ ≃ₗᵢ[ℂ] H₁)
    (Ω₂ : F₂ ≃ₗᵢ[ℂ] H₂) (ψ₀ : ↥(H₁ ⊔ H₂)ᗮ) :
    let eH₁ := comapSubtypeEquiv (show H₁ ≤ H₂ᗮ from fun _ hx _ hy => hH hx _ hy)
    let eF₁ := comapSubtypeEquiv (show F₁ ≤ F₂ᗮ from fun _ hx _ hy => hF hx _ hy)
    let Ω₁' := eF₁.symm.trans (Ω₁.trans eH₁)
    let eH₀ := orthogonalComapOrthogonalEquiv H₂ H₁ (fun _ hx _ hy => hH hx _ hy)
    (unitaryReduction (unitaryReduction U Ω₂) Ω₁' (eH₀ ψ₀) : F) =
      (unitaryReduction U (orthoSupIsometryEquiv hF hH Ω₁ Ω₂) ψ₀ : F) := by
  intro eH₁ eF₁ Ω₁' eH₀
  let eF₀ := orthogonalComapOrthogonalEquiv F₂ F₁ (fun _ hx _ hy => hF hx _ hy)
  set U₂ := unitaryReduction U Ω₂; set φ₀' := unitaryReduction U₂ Ω₁' (eH₀ ψ₀)
  obtain ⟨ψ₁', φ₁', hsys'⟩ := unitaryReduction_spec U₂ Ω₁' (eH₀ ψ₀)
  obtain ⟨heq', hψ'⟩ := (reductionSystem_def U₂ Ω₁' _ ψ₁' φ₀' φ₁').mp hsys'
  obtain ⟨ψ₂, φ₂, hsys₂⟩ := (unitaryReduction_apply_eq_iff U Ω₂ _ _).mp heq'.symm
  obtain ⟨heq₂, hψ₂⟩ := (reductionSystem_def U Ω₂ _ ψ₂ _ φ₂).mp hsys₂
  let ψ₁ : H₁ := eH₁.symm ψ₁'; let φ₁ : F₁ := eF₁.symm φ₁'
  let φ₁₂ : ↥(F₁ ⊔ F₂) := ⟨(φ₁ : F) + (φ₂ : F),
    Submodule.add_mem _ (Submodule.mem_sup_left φ₁.2) (Submodule.mem_sup_right φ₂.2)⟩
  exact congrArg Subtype.val <| eq_unitaryReduction_of_reductionSystem (φ₀ := eF₀.symm φ₀')
    (φ₁ := φ₁₂) (ψ₁ := ⟨(ψ₁ : H) + (ψ₂ : H), Submodule.add_mem _ (Submodule.mem_sup_left ψ₁.2)
      (Submodule.mem_sup_right ψ₂.2)⟩) <| (reductionSystem_def _ _ _ _ _ _).mpr ⟨by
      change (φ₀' : F) + ((φ₁ : F) + (φ₂ : F)) = U ((ψ₀ : H) + ((ψ₁ : H) + (ψ₂ : H)))
      rw [coe_comapSubtypeEquiv_symm, coe_comapSubtypeEquiv_symm, ← add_assoc, ← add_assoc]
      change (φ₀' : F) + (φ₁' : F) + (φ₂ : F) =
        U (((eH₀ ψ₀ : ↥H₂ᗮ) : H) + ((ψ₁' : ↥H₂ᗮ) : H) + (ψ₂ : H))
      simpa [Submodule.coe_add] using heq₂, by
      change (ψ₁ : H) + (ψ₂ : H) = (orthoSupIsometryEquiv hF hH Ω₁ Ω₂ φ₁₂ : H)
      rw [show (ψ₁ : H) = (Ω₁ φ₁ : H) from congrArg Subtype.val (by
        simpa [ψ₁, φ₁, Ω₁'] using congrArg eH₁.symm (Subtype.ext hψ' : ψ₁' = Ω₁' φ₁')),
        hψ₂, coe_orthoSupIsometryEquiv_add]⟩

/-- Inversion compatibility: `Ω⁻¹ · U⁻¹ = (Ω · U)⁻¹`. -/
theorem unitaryReduction_symm (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : unitaryReduction U.symm Ω.symm = (unitaryReduction U Ω).symm := by
  ext1 φ₀; set ψ₀ := (unitaryReduction U Ω).symm φ₀
  obtain ⟨ψ₁, φ₁, hsys⟩ := unitaryReduction_spec U Ω ψ₀
  rw [(unitaryReduction U Ω).apply_symm_apply φ₀] at hsys
  obtain ⟨heq, hψ⟩ := (reductionSystem_def U Ω ψ₀ ψ₁ φ₀ φ₁).mp hsys
  have h1 : Ω.symm ψ₁ = φ₁ := Ω.injective (by rw [Ω.apply_symm_apply]; exact Subtype.ext hψ)
  exact (eq_unitaryReduction_of_reductionSystem <| (reductionSystem_def _ _ _ _ _ _).mpr
    ⟨by rw [← U.symm_apply_apply ((ψ₀ : H) + (ψ₁ : H)), heq], by rw [← h1]⟩).symm

/-- Chiral transformation covariance: `Ω · (R₀ R₁ U Q₀ Q₁) = R₀ (Q₁ Ω R₁ · U) Q₀`. -/
theorem unitaryReduction_chiral (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (Q₀ : ↥H₁ᗮ ≃ₗᵢ[ℂ] ↥H₁ᗮ) (Q₁ : H₁ ≃ₗᵢ[ℂ] H₁)
    (R₀ : ↥F₁ᗮ ≃ₗᵢ[ℂ] ↥F₁ᗮ) (R₁ : F₁ ≃ₗᵢ[ℂ] F₁) :
    unitaryReduction ((orthoBlockDiag H₁ Q₀ Q₁).trans (U.trans (orthoBlockDiag F₁ R₀ R₁))) Ω =
      Q₀.trans ((unitaryReduction U (R₁.trans (Ω.trans Q₁))).trans R₀) := by
  ext1 ψ₀; let Qext := orthoBlockDiag H₁ Q₀ Q₁; let Rext := orthoBlockDiag F₁ R₀ R₁
  set φ₀ := unitaryReduction (Qext.trans (U.trans Rext)) Ω ψ₀
  obtain ⟨ψ₁, φ₁, hsys⟩ := unitaryReduction_spec (Qext.trans (U.trans Rext)) Ω ψ₀
  obtain ⟨heq, hψ⟩ := (reductionSystem_def _ Ω ψ₀ ψ₁ φ₀ φ₁).mp hsys
  change φ₀ = R₀ (unitaryReduction U (R₁.trans (Ω.trans Q₁)) (Q₀ ψ₀))
  rw [← eq_unitaryReduction_of_reductionSystem ((reductionSystem_def U (R₁.trans (Ω.trans Q₁))
    (Q₀ ψ₀) (Q₁ ψ₁) (R₀.symm φ₀) (R₁.symm φ₁)).mpr ⟨by
      have hR := congrArg Rext.symm heq
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
        Rext.symm_apply_apply] at hR; simpa [Qext, Rext] using hR, by
      change (Q₁ ψ₁ : H) = (Q₁ (Ω (R₁ (R₁.symm φ₁))) : H)
      rw [R₁.apply_symm_apply, Subtype.ext hψ]⟩), R₀.apply_symm_apply]

section TensorProductProp

section
variable {E H' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Subspace `K ⊗ H' ⊆ E ⊗ H'` as the range of `(K.subtypeₗᵢ.rTensor H')`. -/
noncomputable def tensorRangeSubmodule (K : Submodule ℂ E) : Submodule ℂ (E ⊗[ℂ] H') :=
  LinearMap.range (K.subtypeₗᵢ.rTensor H').toLinearMap

/-- Canonical linear isometry equivalence `K ⊗[ℂ] H' ≃ₗᵢ[ℂ] tensorRangeSubmodule K`. -/
noncomputable def tensorRangeEquiv (K : Submodule ℂ E) :
    K ⊗[ℂ] H' ≃ₗᵢ[ℂ] tensorRangeSubmodule (H' := H') K :=
  { toLinearEquiv := LinearEquiv.ofInjective _ (K.subtypeₗᵢ.rTensor H').injective
    norm_map' := (K.subtypeₗᵢ.rTensor H').norm_map }

@[simp] theorem coe_tensorRangeEquiv_tmul (K : Submodule ℂ E) (x : K) (y : H') :
    (tensorRangeEquiv K (x ⊗ₜ[ℂ] y) : E ⊗[ℂ] H') = (x : E) ⊗ₜ[ℂ] y :=
  LinearIsometry.rTensor_apply K.subtypeₗᵢ (x ⊗ₜ[ℂ] y)

theorem tensorRangeSubmodule_orthogonal [FiniteDimensional ℂ E] [FiniteDimensional ℂ H']
    (K : Submodule ℂ E) :
    (tensorRangeSubmodule (H' := H') K)ᗮ = tensorRangeSubmodule (H' := H') Kᗮ := by
  have hle : tensorRangeSubmodule (H' := H') Kᗮ ≤ (tensorRangeSubmodule (H' := H') K)ᗮ := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change ⟪(K.subtypeₗᵢ.rTensor H') y, (Kᗮ.subtypeₗᵢ.rTensor H') x⟫_ℂ = 0
    refine y.inductionOn (fun a _ => x.inductionOn (fun a₀ _ => by
      simp [LinearIsometry.rTensor_apply, TensorProduct.inner_tmul, a₀.2 (a : E) a.2])
      (fun _ _ hu hv => by simp only [map_add, inner_add_right, hu, hv, add_zero]))
      (fun _ _ hu hv => by simp only [map_add, inner_add_left, hu, hv, add_zero])
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 := (tensorRangeEquiv (H' := H') K).symm.toLinearEquiv.finrank_eq
  have h2 := (tensorRangeEquiv (H' := H') Kᗮ).symm.toLinearEquiv.finrank_eq
  rw [Module.finrank_tensorProduct] at h1 h2
  have := Submodule.finrank_add_finrank_orthogonal (tensorRangeSubmodule (H' := H') K)
  have := Module.finrank_tensorProduct (R := ℂ) (S := ℂ) (M := E) (M' := H')
  have := K.finrank_add_finrank_orthogonal; nlinarith

end

/-- Tensor product compatibility: `(Ω ⊗ V⁻¹) · (U ⊗ V) = (Ω · U) ⊗ V`. -/
theorem unitaryReduction_tensorProduct {H' F' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [FiniteDimensional ℂ H'] [NormedAddCommGroup F']
    [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁)
    (V : H' ≃ₗᵢ[ℂ] F') :
    let H₁_ten := tensorRangeSubmodule (H' := H') H₁
    let F₁_ten := tensorRangeSubmodule (H' := F') F₁
    let eH₁ : H₁ ⊗[ℂ] H' ≃ₗᵢ[ℂ] H₁_ten := tensorRangeEquiv H₁
    let eF₁ : F₁ ⊗[ℂ] F' ≃ₗᵢ[ℂ] F₁_ten := tensorRangeEquiv F₁
    let eH₀ : ↥H₁ᗮ ⊗[ℂ] H' ≃ₗᵢ[ℂ] ↥H₁_tenᗮ := (tensorRangeEquiv H₁ᗮ).trans
      (LinearIsometryEquiv.ofEq _ _ (tensorRangeSubmodule_orthogonal H₁).symm)
    let eF₀ : ↥F₁ᗮ ⊗[ℂ] F' ≃ₗᵢ[ℂ] ↥F₁_tenᗮ := (tensorRangeEquiv F₁ᗮ).trans
      (LinearIsometryEquiv.ofEq _ _ (tensorRangeSubmodule_orthogonal F₁).symm)
    let Ωten : F₁_ten ≃ₗᵢ[ℂ] H₁_ten :=
      eF₁.symm.trans ((TensorProduct.congrIsometry Ω V.symm).trans eH₁)
    eH₀.trans ((unitaryReduction (TensorProduct.congrIsometry U V) Ωten).trans eF₀.symm) =
      TensorProduct.congrIsometry (unitaryReduction U Ω) V := by
  intro H₁_ten F₁_ten eH₁ eF₁ eH₀ eF₀ Ωten; apply LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective; apply TensorProduct.ext'; intro ψ₀ ψ'
  obtain ⟨ψ₁, φ₁, hsys⟩ := unitaryReduction_spec U Ω ψ₀; set φ₀ := unitaryReduction U Ω ψ₀
  obtain ⟨heq, hψ⟩ := (reductionSystem_def U Ω ψ₀ ψ₁ φ₀ φ₁).mp hsys
  let Ψ₀ : ↥H₁_tenᗮ := eH₀ (ψ₀ ⊗ₜ[ℂ] ψ'); let Ψ₁ : H₁_ten := eH₁ (ψ₁ ⊗ₜ[ℂ] ψ')
  let Φ₀ : ↥F₁_tenᗮ := eF₀ (φ₀ ⊗ₜ[ℂ] V ψ'); let Φ₁ : F₁_ten := eF₁ (φ₁ ⊗ₜ[ℂ] V ψ')
  change eF₀.symm (unitaryReduction (TensorProduct.congrIsometry U V) Ωten Ψ₀) =
    TensorProduct.congrIsometry (unitaryReduction U Ω) V (ψ₀ ⊗ₜ[ℂ] ψ')
  rw [← eq_unitaryReduction_of_reductionSystem ((reductionSystem_def _ _ Ψ₀ Ψ₁ Φ₀ Φ₁).mpr ⟨by
    rw [show (Φ₀ : F ⊗[ℂ] F') = (φ₀ : F) ⊗ₜ[ℂ] V ψ' by simp [Φ₀, eF₀],
      show (Φ₁ : F ⊗[ℂ] F') = (φ₁ : F) ⊗ₜ[ℂ] V ψ' by simp [Φ₁, eF₁, F₁_ten],
      show (Ψ₀ : H ⊗[ℂ] H') = (ψ₀ : H) ⊗ₜ[ℂ] ψ' by simp [Ψ₀, eH₀],
      show (Ψ₁ : H ⊗[ℂ] H') = (ψ₁ : H) ⊗ₜ[ℂ] ψ' by simp [Ψ₁, eH₁, H₁_ten],
      ← TensorProduct.add_tmul, ← TensorProduct.add_tmul, heq]
    simp [TensorProduct.congrIsometry_apply], by
    dsimp [Ωten, Φ₁, Ψ₁]; rw [eF₁.symm_apply_apply]; congr 1; simp [Subtype.ext hψ]⟩)]
  dsimp [Φ₀]; rw [eF₀.symm_apply_apply]

end TensorProductProp

end AlgebraicProperties

section ReciprocityAndRealization

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- When reciprocity holds, `maxInvariantSubspace` coincides with `fixedSubspace`. -/
theorem maxInvariantSubspace_eq_fixedSubspace_of_reciprocity [FiniteDimensional ℂ F]
    (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁)
    (h : fixedSubspace U Ω = (H₁.map U.toLinearMap).comap F₁.subtype) :
    maxInvariantSubspace U Ω = fixedSubspace U Ω :=
  le_antisymm (h ▸ maxInvariantSubspace_le_comap_map U Ω)
    (fixedSubspace_le_maxInvariantSubspace U Ω)

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ F]

private theorem range_block10_orthogonal_eq (U : H ≃ₗᵢ[ℂ] F) (H₁ : Submodule ℂ H)
    (F₁ : Submodule ℂ F) : (LinearMap.range (block10 U H₁ F₁).toLinearMap)ᗮ =
      (H₁.map U.toLinearMap).comap F₁.subtype := by
  ext x; simp only [Submodule.mem_orthogonal, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    forall_exists_index, Submodule.mem_comap, Submodule.coe_subtype]
  have heq : (H₁ᗮ.map U.toLinearMap)ᗮ = H₁.map U.toLinearMap := by
    rw [orthogonal_map_linearIsometryEquiv, Submodule.orthogonal_orthogonal]
  refine ⟨fun hx => heq ▸ fun _ ⟨ψ₀, hψ₀, hψeq⟩ => hψeq ▸ ?_, fun hx _ ψ₀ hψ => by
    rw [← hψ, block10_apply, F₁.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact (heq.symm ▸ hx) _ ⟨(ψ₀ : H), ψ₀.2, rfl⟩⟩
  simpa [block10_apply, F₁.inner_orthogonalProjectionOnto_eq_of_mem_right] using
    hx (block10 U H₁ F₁ ⟨ψ₀, hψ₀⟩) ⟨ψ₀, hψ₀⟩ rfl

/-- Equivalent characterizations of reciprocity `(Ω · U)⁻¹ · U = Ω⁻¹`. -/
theorem unitaryReduction_reciprocity_tfae (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : List.TFAE
      [ (orthogonalOrthogonalEquiv H₁).trans ((unitaryReduction U
          (unitaryReduction U Ω).symm).trans (orthogonalOrthogonalEquiv F₁).symm) = Ω.symm,
        fixedSubspace U Ω = (H₁.map U.toLinearMap).comap F₁.subtype,
        (fixedSubspace U Ω).map F₁.subtype = F₁ ⊓ H₁.map U.toLinearMap,
        LinearMap.range (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω).toLinearMap ≤
          LinearMap.range (block10 U H₁ F₁).toLinearMap ] := by
  tfae_have 1 ↔ 4 := by
    refine Iff.trans (b := ∀ φ₁ : F₁, unitaryReduction U (unitaryReduction U Ω).symm
        (orthogonalOrthogonalEquiv H₁ (Ω φ₁)) = orthogonalOrthogonalEquiv F₁ φ₁)
      ⟨fun heq φ₁ => (orthogonalOrthogonalEquiv F₁).symm.injective <| by
          simpa [Ω.symm_apply_apply] using congrArg (fun f : H₁ ≃ₗᵢ[ℂ] F₁ => f (Ω φ₁)) heq,
        fun hall => LinearIsometryEquiv.ext fun ψ₁ =>
          (orthogonalOrthogonalEquiv F₁).symm_apply_eq.mpr
            (by simpa [Ω.apply_symm_apply] using hall (Ω.symm ψ₁))⟩ ?_
    refine Iff.trans (b := ∀ φ₁ : F₁, ∃ (ψ₀ : ↥H₁ᗮ) (φ₀ : ↥F₁ᗮ),
      (φ₀ : F) + (φ₁ : F) = U ((ψ₀ : H) + (Ω φ₁ : H))) (forall_congr' fun φ₁ => ?_) ?_
    · rw [unitaryReduction_apply_eq_iff]; refine ⟨fun ⟨ψ₀, φ₀, hs⟩ =>
        ⟨ψ₀, φ₀, by simpa [add_comm] using ((reductionSystem_def _ _ _ _ _ _).mp hs).1⟩,
        fun ⟨ψ₀, φ₀, heq⟩ => ⟨ψ₀, φ₀, (reductionSystem_def _ _ _ _ _ _).mpr ⟨by
          simpa [add_comm] using heq, by rw [eq_unitaryReduction_of_reductionSystem
            ((reductionSystem_def _ _ _ _ _ _).mpr ⟨heq, rfl⟩),
            (unitaryReduction U Ω).symm_apply_apply]⟩⟩⟩
    · rw [show (LinearMap.range (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω).toLinearMap ≤
          LinearMap.range (block10 U H₁ F₁).toLinearMap) ↔ ∀ φ₁ : F₁, ∃ ψ₀ : ↥H₁ᗮ,
          block10 U H₁ F₁ ψ₀ = (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω) φ₁ from
        ⟨fun h φ₁ => h ⟨φ₁, rfl⟩, fun h _ ⟨φ₁, hy⟩ => hy ▸ h φ₁⟩]
      exact forall_congr' fun φ₁ => ⟨fun ⟨ψ₀, φ₀, heq⟩ => ⟨ψ₀,
        ((reductionSystem_iff_block U Ω ψ₀ (Ω φ₁) φ₀ φ₁).mp
          ((reductionSystem_def _ _ _ _ _ _).mpr ⟨heq, rfl⟩)).2.2.symm⟩,
        fun ⟨ψ₀, hblk⟩ => ⟨ψ₀, block00 U H₁ F₁ ψ₀ + block01 U Ω φ₁,
          ((reductionSystem_def _ _ _ _ _ _).mp
            ((reductionSystem_iff_block _ _ _ _ _ _).mpr ⟨rfl, rfl, hblk.symm⟩)).1⟩⟩
  tfae_have 4 ↔ 2 := by
    rw [show (LinearMap.range (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω).toLinearMap ≤
          LinearMap.range (block10 U H₁ F₁).toLinearMap) ↔
        LinearMap.range (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω).toLinearMap =
          LinearMap.range (block10 U H₁ F₁).toLinearMap from
      ⟨fun h => le_antisymm h (range_block10_le_range_one_sub_loopOp U Ω), le_of_eq⟩,
      ← Submodule.orthogonalComplement_eq_orthogonalComplement,
      ← fixedSubspace_orthogonal_eq_range U Ω, Submodule.orthogonal_orthogonal,
      range_block10_orthogonal_eq]
  tfae_have 2 ↔ 3 := ⟨fun h => by rw [h, Submodule.map_comap_eq, F₁.range_subtype], fun h =>
    Submodule.map_injective_of_injective F₁.subtype_injective <| by
      rw [h, Submodule.map_comap_eq, F₁.range_subtype]⟩; tfae_finish

theorem unitaryReduction_reciprocity_iff (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (orthogonalOrthogonalEquiv H₁).trans ((unitaryReduction U (unitaryReduction U Ω).symm).trans
        (orthogonalOrthogonalEquiv F₁).symm) = Ω.symm ↔
      fixedSubspace U Ω = (H₁.map U.toLinearMap).comap F₁.subtype :=
  (unitaryReduction_reciprocity_tfae U Ω).out 1 2

theorem unitaryReduction_reciprocity_iff_inter (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (orthogonalOrthogonalEquiv H₁).trans ((unitaryReduction U (unitaryReduction U Ω).symm).trans
        (orthogonalOrthogonalEquiv F₁).symm) = Ω.symm ↔
      (fixedSubspace U Ω).map F₁.subtype = F₁ ⊓ H₁.map U.toLinearMap :=
  (unitaryReduction_reciprocity_tfae U Ω).out 1 3

theorem unitaryReduction_reciprocity_iff_range (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (orthogonalOrthogonalEquiv H₁).trans ((unitaryReduction U (unitaryReduction U Ω).symm).trans
        (orthogonalOrthogonalEquiv F₁).symm) = Ω.symm ↔
      LinearMap.range (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω).toLinearMap ≤
        LinearMap.range (block10 U H₁ F₁).toLinearMap :=
  (unitaryReduction_reciprocity_tfae U Ω).out 1 4

/-- For every `U` and `Ω`, the fixed subspace of `(Ω · U)⁻¹` equals `F₀ ∩ U H₀`. -/
theorem fixedSubspace_unitaryReduction_symm_eq (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    fixedSubspace U (unitaryReduction U Ω).symm = (H₁ᗮ.map U.toLinearMap).comap F₁ᗮ.subtype := by
  refine le_antisymm ((fixedSubspace_le_maxInvariantSubspace U _).trans
    (maxInvariantSubspace_le_comap_map U _)) fun φ₀ ⟨ψ₀, hψ₀, hψeq⟩ => ?_
  have hsym : (unitaryReduction U Ω).symm φ₀ = ⟨ψ₀, hψ₀⟩ := by
    rw [eq_unitaryReduction_of_reductionSystem ((reductionSystem_def U Ω ⟨ψ₀, hψ₀⟩ 0 φ₀ 0).mpr
      ⟨by simpa using hψeq.symm, by simp⟩), (unitaryReduction U Ω).symm_apply_apply]
  exact (mem_fixedSubspace_iff U _ φ₀).mpr (by simpa [hsym] using hψeq)

/-- Forward reciprocity invariance: if `V₁ = F₁ ∩ U H₁`, then `V₁' = F₀ ∩ U H₀`. -/
theorem reciprocity_corollary (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (h : (fixedSubspace U Ω).map F₁.subtype = F₁ ⊓ H₁.map U.toLinearMap) :
    (fixedSubspace U (unitaryReduction U Ω).symm).map F₁ᗮ.subtype =
      F₁ᗮ ⊓ H₁ᗮ.map U.toLinearMap := by
  have hrec := (unitaryReduction_reciprocity_iff_inter U Ω).mpr h
  rw [← unitaryReduction_reciprocity_iff_inter U (unitaryReduction U Ω).symm]; ext1 ψ₀
  obtain ⟨ψ₁, φ₁, hsys⟩ := unitaryReduction_spec U Ω ψ₀; set φ₀ := unitaryReduction U Ω ψ₀
  obtain ⟨heq, hψ⟩ := (reductionSystem_def U Ω ψ₀ ψ₁ φ₀ φ₁).mp hsys
  have hΩ' : unitaryReduction U (unitaryReduction U Ω).symm (orthogonalOrthogonalEquiv H₁ (Ω φ₁))
      = orthogonalOrthogonalEquiv F₁ φ₁ := (orthogonalOrthogonalEquiv F₁).symm.injective <| by
    simpa [Ω.symm_apply_apply] using congrArg (fun f : H₁ ≃ₗᵢ[ℂ] F₁ => f (Ω φ₁)) hrec
  simp only [LinearIsometryEquiv.trans_apply]; rw [← eq_unitaryReduction_of_reductionSystem
    ((reductionSystem_def U (unitaryReduction U (unitaryReduction U Ω).symm).symm
      (orthogonalOrthogonalEquiv H₁ᗮ ψ₀) (orthogonalOrthogonalEquiv H₁ ψ₁)
      (orthogonalOrthogonalEquiv F₁ᗮ φ₀) (orthogonalOrthogonalEquiv F₁ φ₁)).mpr ⟨heq, by
        rw [(unitaryReduction U (unitaryReduction U Ω).symm).symm_apply_eq.mpr hΩ'.symm]
        exact hψ⟩), (orthogonalOrthogonalEquiv F₁ᗮ).symm_apply_apply]; rfl

/-- Counterexample showing that `V₁' = F₀ ∩ U H₀` does not imply `V₁ = F₁ ∩ U H₁`. -/
theorem reciprocity_corollary_converse_counterexample :
    let H := EuclideanSpace ℂ (Fin 2); let U : H ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.refl ℂ H
    let Ω : ex1Subspace ≃ₗᵢ[ℂ] ex1Subspace := LinearIsometryEquiv.neg ℂ
    (fixedSubspace U (unitaryReduction U Ω).symm).map ex1Subspaceᗮ.subtype =
        ex1Subspaceᗮ ⊓ ex1Subspaceᗮ.map U.toLinearMap ∧
      (fixedSubspace U Ω).map ex1Subspace.subtype ≠
        ex1Subspace ⊓ ex1Subspace.map U.toLinearMap := by
  intro H U Ω; refine ⟨by
    simp [fixedSubspace_unitaryReduction_symm_eq, Submodule.map_comap_eq], fun heq => ?_⟩
  let e₁ : H := EuclideanSpace.single (1 : Fin 2) 1
  obtain ⟨φ₁, hφ₁, hφeq⟩ := heq.symm.le (⟨Submodule.mem_span_singleton_self _,
    ⟨e₁, Submodule.mem_span_singleton_self _, rfl⟩⟩ :
    e₁ ∈ ex1Subspace ⊓ ex1Subspace.map U.toLinearMap)
  have hneg : -(φ₁ : H) = (φ₁ : H) := by simpa [U, Ω] using (mem_fixedSubspace_iff U Ω φ₁).mp hφ₁
  rw [Submodule.coe_subtype] at hφeq
  have hc1 := congrArg (fun z : H => z 1) (hneg.trans hφeq)
  rw [PiLp.neg_apply, hφeq, show e₁ 1 = 1 by simp [e₁]] at hc1; norm_num at hc1

/-- When `U H₁ ≤ F₀`, `V = V₁ = ⊥`, reciprocity holds for every `Ω`, and
`finrank H₁ ≤ finrank F₁ᗮ`. -/
theorem reciprocity_of_map_le_orthogonal (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (h : H₁.map U.toLinearMap ≤ F₁ᗮ) :
    maxInvariantSubspace U Ω = ⊥ ∧ fixedSubspace U Ω = ⊥ ∧
      (fixedSubspace U Ω).map F₁.subtype = F₁ ⊓ H₁.map U.toLinearMap ∧
      (orthogonalOrthogonalEquiv H₁).trans ((unitaryReduction U (unitaryReduction U Ω).symm).trans
        (orthogonalOrthogonalEquiv F₁).symm) = Ω.symm ∧
      Module.finrank ℂ H₁ ≤ Module.finrank ℂ F₁ᗮ := by
  have hinter : F₁ ⊓ H₁.map U.toLinearMap = ⊥ := eq_bot_iff.mpr fun x ⟨hx1, hxU⟩ =>
    (Submodule.mem_bot ℂ).mpr (inner_self_eq_zero.mp ((h hxU) x hx1))
  have hVbot : maxInvariantSubspace U Ω = ⊥ := eq_bot_iff.mpr fun x hx =>
    (Submodule.mem_bot ℂ).mpr <| Subtype.ext <| (Submodule.mem_bot ℂ).mp <|
      hinter ▸ ⟨x.2, maxInvariantSubspace_le_comap_map U Ω hx⟩
  have hV1bot : fixedSubspace U Ω = ⊥ :=
    le_antisymm ((fixedSubspace_le_maxInvariantSubspace U Ω).trans hVbot.le) bot_le
  have hmap_eq : (fixedSubspace U Ω).map F₁.subtype = F₁ ⊓ H₁.map U.toLinearMap := by
    rw [hV1bot, Submodule.map_bot, hinter]
  exact ⟨hVbot, hV1bot, hmap_eq, (unitaryReduction_reciprocity_iff_inter U Ω).mpr hmap_eq,
    (Submodule.equivMapOfInjective U.toLinearMap U.injective H₁).finrank_eq.trans_le
      (Submodule.finrank_mono h)⟩

/-- Realization of any `U₁ : H₁ ≃ₗᵢ[ℂ] F₁` as `Ω₀ · U` with `Ω₀ = (U₁⁻¹ · U)⁻¹` when
`U H₁ ≤ F₀`. -/
theorem unitaryReduction_realization_of_map_le_orthogonal (U : H ≃ₗᵢ[ℂ] F)
    {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F} (h : H₁.map U.toLinearMap ≤ F₁ᗮ)
    (U₁ : H₁ ≃ₗᵢ[ℂ] F₁) : Module.finrank ℂ H₁ ≤ Module.finrank ℂ H₁ᗮ ∧
      (orthogonalOrthogonalEquiv H₁).trans ((unitaryReduction U
        (unitaryReduction U U₁.symm).symm).trans (orthogonalOrthogonalEquiv F₁).symm) = U₁ := by
  obtain ⟨_, _, _, hrec_eq, hdim⟩ := reciprocity_of_map_le_orthogonal U U₁.symm h
  have := U.toLinearEquiv.finrank_eq; have := U₁.symm.toLinearEquiv.finrank_eq
  have := H₁.finrank_add_finrank_orthogonal; have := F₁.finrank_add_finrank_orthogonal
  exact ⟨by omega, by simpa using hrec_eq⟩

/-- When `F₁ = U H₁`, any `Ω' : F₀ ≃ₗᵢ[ℂ] H₀` reduces to `U|_{H₁}`. -/
theorem unitaryReduction_symm_of_map_eq (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (h1 : F₁ = H₁.map U.toLinearMap) (Ω' : ↥F₁ᗮ ≃ₗᵢ[ℂ] ↥H₁ᗮ) (ψ₁ : H₁) :
    (unitaryReduction U Ω' (orthogonalOrthogonalEquiv H₁ ψ₁) : F) = U (ψ₁ : H) :=
  unitaryReduction_of_map_eq U Ω' (by simpa [Submodule.orthogonal_orthogonal] using h1)
    (orthogonalOrthogonalEquiv H₁ ψ₁)

/-- When `F₁ = U H₁`, reciprocity holds iff `U Ω = id_{F₁}`, i.e., `V₁ = F₁`. -/
theorem reciprocity_iff_of_map_eq (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (h1 : F₁ = H₁.map U.toLinearMap) : List.TFAE
      [ (orthogonalOrthogonalEquiv H₁).trans ((unitaryReduction U
          (unitaryReduction U Ω).symm).trans (orthogonalOrthogonalEquiv F₁).symm) = Ω.symm,
        ∀ φ₁ : F₁, U (Ω φ₁ : H) = (φ₁ : F), fixedSubspace U Ω = ⊤ ] := by
  tfae_have 1 ↔ 3 := by rw [unitaryReduction_reciprocity_iff U Ω,
    show (H₁.map U.toLinearMap).comap F₁.subtype = ⊤ from eq_top_iff.mpr fun φ₁ _ => h1 ▸ φ₁.2]
  tfae_have 3 ↔ 2 := ⟨fun h φ₁ => (mem_fixedSubspace_iff U Ω φ₁).mp (h ▸ Submodule.mem_top),
    fun h => eq_top_iff.mpr fun φ₁ _ => (mem_fixedSubspace_iff U Ω φ₁).mpr (h φ₁)⟩; tfae_finish

/-- When `U H₁ = F₀`, reciprocity holds for every unitary connection `Ω`. -/
theorem reciprocity_of_map_eq_orthogonal (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (h0 : F₁ᗮ = H₁.map U.toLinearMap) :
    maxInvariantSubspace U Ω = ⊥ ∧ fixedSubspace U Ω = ⊥ ∧
      (orthogonalOrthogonalEquiv H₁).trans ((unitaryReduction U (unitaryReduction U Ω).symm).trans
        (orthogonalOrthogonalEquiv F₁).symm) = Ω.symm :=
  have h := reciprocity_of_map_le_orthogonal U Ω h0.symm.le; ⟨h.1, h.2.1, h.2.2.2.1⟩

/-- When `U H₀ = F₁` and `U H₁ = F₀`, every `U₀ : H₀ ≃ₗᵢ[ℂ] F₀` is realized as `Ω · U` for an
explicit `Ω`. -/
theorem unitaryReduction_realization_of_map_eq_orthogonal (U : H ≃ₗᵢ[ℂ] F)
    {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F} (h1 : F₁ = H₁ᗮ.map U.toLinearMap)
    (h0 : F₁ᗮ = H₁.map U.toLinearMap) (U₀ : ↥H₁ᗮ ≃ₗᵢ[ℂ] ↥F₁ᗮ) :
    ∃ Ω : F₁ ≃ₗᵢ[ℂ] H₁, unitaryReduction U Ω = U₀ := by
  let e₀₁ := isometryOfMapEq U H₁ᗮ F₁ h1; let e₁₀ := isometryOfMapEq U H₁ F₁ᗮ h0
  refine ⟨e₀₁.symm.trans (U₀.trans e₁₀.symm), by
    ext1 ψ₀; ext1; rw [unitaryReduction_of_map_eq_orthogonal U _ h1 h0 ψ₀]
    change (e₁₀ (e₁₀.symm (U₀ (e₀₁.symm (e₀₁ ψ₀)))) : F) = (U₀ ψ₀ : F)
    rw [e₀₁.symm_apply_apply, e₁₀.apply_symm_apply]⟩

end ReciprocityAndRealization

end Papers.arxiv_2407_19536
