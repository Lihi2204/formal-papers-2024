module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrique Vitório,
   "The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in a
   Symplectic Reduction", arXiv:2410.06930 (2026-06-24),
   https://arxiv.org/abs/2410.06930. Original paper copyright (c) 2024-2026
   Henrique Vitório, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Analysis.Spectral.SpectralFlow.Hilbertable

import TauCeti.Analysis.InnerProductSpace.Projection.GraphSubspace
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Preliminaries on Bilinear Forms of Fredholm Type

This file establishes the algebraic and topological preliminaries on symmetric and skew-symmetric
continuous bilinear forms of Fredholm type over real Hilbertable Banach spaces:

* Double-orthogonal identity $(U^{\perp_Q})^{\perp_Q} = U + \ker Q$ for subspaces $U$ that are
  either finite-dimensional or closed of finite codimension.
* Direct-sum orthogonal complement formula $(W^{\perp_Q} \cap V)^{\perp_Q} = W \oplus V^{\perp_Q}$
  and associated subspace intersection identities for nested closed finite-codimensional subspaces
  $W \subseteq V$ with $W$ non-degenerate.
* Openness of the locus of $Q$-non-degenerate subspaces in the finite-codimensional Grassmannian
  `CodimGrassmannian E k`, together with density whenever $\ker Q = \{0\}$.
* Existence of a common $Q_a$- and $Q_b$-non-degenerate closed finite-codimensional subspace
  $W \subseteq V$ for any pair of symmetric Fredholm bilinear forms $Q_a, Q_b$.

## Main declarations

* `orthogonal_orthogonal_toBilinForm`,
  `orthogonal_orthogonal_toBilinForm_of_finiteDimensional`,
  `orthogonal_orthogonal_toBilinForm_of_isClosed_cofg`:
  double-orthogonal identity $(U^{\perp_Q})^{\perp_Q} = U \sqcup \ker Q$.
* `disjoint_and_orthogonal_orthogonal_inf`:
  direct-sum decomposition $(W^{\perp_Q} \cap V)^{\perp_Q} = W \oplus V^{\perp_Q}$.
* `map_subtype_ker_restrictBilin_orthogonal`,
  `orthogonal_inf_inf_ker_eq`,
  `map_subtype_inf_ker_restrictBilin_orthogonal`,
  `inf_orthogonal_orthogonal_inf_eq`,
  `orthogonal_orthogonal_inf_inf_orthogonal_eq`:
  subspace intersection and kernel simplification identities on $W^{\perp_Q}$.
* `isOpen_setOf_disjoint_orthogonal`,
  `dense_setOf_disjoint_orthogonal`:
  openness and density of $Q$-non-degenerate subspaces in `CodimGrassmannian E k`.
* `exists_le_isClosed_cofg_disjoint_orthogonal_pair`:
  existence of a closed finite-codimensional subspace $W \subseteq V$ non-degenerate for two
  symmetric Fredholm bilinear forms simultaneously.

## Source correspondence

Formalizes `Spectralflow_Maslovreduction.tex`
(`sectionpreliminaries`, `sectionproof`):
* `lemmaperpperp`: `orthogonal_orthogonal_toBilinForm`,
  `orthogonal_orthogonal_toBilinForm_of_finiteDimensional`,
  `orthogonal_orthogonal_toBilinForm_of_isClosed_cofg`.
* `lemmaalgebraic`, `eq307`:
  `disjoint_and_orthogonal_orthogonal_inf`,
  `map_subtype_ker_restrictBilin_orthogonal`,
  `orthogonal_inf_inf_ker_eq`,
  `map_subtype_inf_ker_restrictBilin_orthogonal`,
  `inf_orthogonal_orthogonal_inf_eq`,
  `orthogonal_orthogonal_inf_inf_orthogonal_eq`.
* `lemmadensity`: `isOpen_setOf_disjoint_orthogonal`,
  `dense_setOf_disjoint_orthogonal`.
* `lemmaW`: `exists_le_isClosed_cofg_disjoint_orthogonal_pair`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2410_06930

open SpectralFlow
open Module Submodule Topology ContinuousLinearMap CodimGrassmannian
open scoped InnerProductSpace

universe u

/-! ### Private transfer and lattice helpers -/

section PrivateHelpers

private theorem completeSpace_of_isHilbertable {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [IsHilbertable ℝ E] : CompleteSpace E :=
  completeSpace_iff_isComplete_univ.mpr <| by
    simpa [Set.range_eq_univ.mpr (IsHilbertable.modelEquiv ℝ E).symm.surjective] using
      (IsHilbertable.modelEquiv ℝ E).symm.isUniformEmbedding.isUniformInducing.isComplete_range

private theorem eq_zero_comm_of_symm_or_skew {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : V →L[ℝ] V →L[ℝ] ℝ} (hs : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x) {x y : V} :
    Q x y = 0 ↔ Q y x = 0 := by
  rcases hs with hsym | hskew
  · rw [ContinuousLinearMap.isSymm_toBilinForm_iff.mp hsym x y]
  · refine ⟨fun h ↦ ?_, fun h ↦ by rw [hskew x y, h, neg_zero]⟩
    have h' := hskew y x
    linarith

private theorem ker_le_orthogonal_of_symm_or_skew {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Q : V →L[ℝ] V →L[ℝ] ℝ}
    (hs : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x) (S : Submodule ℝ V) :
    Q.ker ≤ Q.toBilinForm.orthogonal S := by
  intro x hx s _
  have hx0 : Q x s = 0 := by
    rw [LinearMap.mem_ker] at hx
    exact DFunLike.congr_fun hx s
  exact (eq_zero_comm_of_symm_or_skew hs).mp hx0

private theorem orthogonal_sup_toBilinForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : V →L[ℝ] V →L[ℝ] ℝ) (A B : Submodule ℝ V) :
    Q.toBilinForm.orthogonal (A ⊔ B) =
      Q.toBilinForm.orthogonal A ⊓ Q.toBilinForm.orthogonal B := by
  ext x
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf,
    ContinuousLinearMap.toBilinForm_apply]
  refine ⟨fun h ↦ ⟨fun a ha ↦ h a (Submodule.mem_sup_left ha),
      fun b hb ↦ h b (Submodule.mem_sup_right hb)⟩, fun ⟨hA, hB⟩ u hu ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
  rw [map_add, add_apply, hA a ha, hB b hb, add_zero]

private theorem orthogonal_ker_toBilinForm_eq_top {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (Q : V →L[ℝ] V →L[ℝ] ℝ) :
    Q.toBilinForm.orthogonal Q.ker = ⊤ := by
  rw [eq_top_iff]
  intro x _ k hk
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hk
  change (Q k) x = 0
  rw [hk, zero_apply]

private theorem isClosed_and_cofg_of_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsHilbertable ℝ E] {W S : Submodule ℝ E} (hWS : W ≤ S)
    (hW_closed : IsClosed (W : Set E)) (hW_cofg : W.CoFG) :
    IsClosed (S : Set E) ∧ S.CoFG := by
  have hS_cofg : S.CoFG := by
    let _ : Module.Finite ℝ (E ⧸ W) := hW_cofg
    exact Module.Finite.of_surjective (Submodule.factor hWS) (Submodule.factor_surjective hWS)
  let e := IsHilbertable.modelEquiv ℝ E
  let M := HilbertableModel ℝ E
  let W' : Submodule ℝ M := W.map (e : E →ₗ[ℝ] M)
  let S' : Submodule ℝ M := S.map (e : E →ₗ[ℝ] M)
  have hW'_closed : IsClosed (W' : Set M) := by
    rw [Submodule.map_coe]; exact e.toHomeomorph.isClosed_image.mpr hW_closed
  have : CompleteSpace W' := hW'_closed.completeSpace_coe
  have : FiniteDimensional ℝ (M ⧸ W') := by
    let _ : Module.Finite ℝ (E ⧸ W) := hW_cofg
    exact (Submodule.Quotient.equiv W W' e.toLinearEquiv rfl).finiteDimensional
  have : FiniteDimensional ℝ W'ᗮ := W'.quotientEquivOrthogonal.toLinearEquiv.finiteDimensional
  have : CompleteSpace W'ᗮ := FiniteDimensional.completeSpace ℝ W'ᗮ
  have hW'S' : W' ≤ S' := Submodule.map_mono hWS
  have hpre : (S' : Set M) = W'ᗮ.starProjection ⁻¹' ((S' ⊓ W'ᗮ : Submodule ℝ M) : Set M) := by
    ext y; simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_inf]
    refine ⟨fun hy ↦ ⟨?_, W'ᗮ.starProjection_apply_mem y⟩, fun ⟨hyS, _⟩ ↦ ?_⟩
    · rw [eq_sub_of_add_eq' (Submodule.starProjection_add_starProjection_orthogonal (K := W') y)]
      exact S'.sub_mem hy (hW'S' (W'.starProjection_apply_mem y))
    · rw [← Submodule.starProjection_add_starProjection_orthogonal (K := W') y]
      exact S'.add_mem (hW'S' (W'.starProjection_apply_mem y)) hyS
  have : FiniteDimensional ℝ ↥(S' ⊓ W'ᗮ) := Submodule.finiteDimensional_inf_right S' W'ᗮ
  have hS'_closed : IsClosed (S' : Set M) := hpre ▸
    (Submodule.isClosed_of_finiteDimensional (S' ⊓ W'ᗮ)).preimage W'ᗮ.starProjection.continuous
  have hS_closed : IsClosed (S : Set E) := by
    have heq : (S : Set E) = e ⁻¹' (S' : Set M) := by ext x; simp [S']
    exact heq ▸ hS'_closed.preimage e.continuous
  exact ⟨hS_closed, hS_cofg⟩

private theorem cofg_map_subtype {X : Type*} [AddCommGroup X] [Module ℝ X]
    {M : Submodule ℝ X} (hM : M.CoFG) {N : Submodule ℝ M} (hN : N.CoFG) :
    (N.map M.subtype).CoFG := by
  let _ : Module.Finite ℝ (X ⧸ M) := hM
  let _ : Module.Finite ℝ (M ⧸ N) := hN
  set L : Submodule ℝ X := N.map M.subtype
  have hLM : L ≤ M := Submodule.map_subtype_le M N
  set K : Submodule ℝ (X ⧸ L) := M.map L.mkQ
  let φ : (M ⧸ N) →ₗ[ℝ] K :=
    LinearMap.codRestrict K (N.liftQ (L.mkQ ∘ₗ M.subtype) fun u hu ↦ by
      change L.mkQ (u : X) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem hu) (fun q ↦ by
        obtain ⟨m, rfl⟩ := N.mkQ_surjective q
        exact ⟨m.1, m.2, rfl⟩)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨_, ⟨x, hxM, rfl⟩⟩
    refine ⟨N.mkQ ⟨x, hxM⟩, Subtype.ext ?_⟩
    rfl
  have : Module.Finite ℝ K := Module.Finite.of_surjective φ hφ_surj
  have : Module.Finite ℝ ((X ⧸ L) ⧸ K) :=
    Module.Finite.equiv (Submodule.quotientQuotientEquivQuotient L M hLM).symm
  exact Module.Finite.of_submodule_quotient K

private theorem disjoint_orthogonal_map_subtype_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Q : X →L[ℝ] X →L[ℝ] ℝ) (M : Submodule ℝ X) (N : Submodule ℝ M) :
    Disjoint (N.map M.subtype) (Q.toBilinForm.orthogonal (N.map M.subtype)) ↔
      Disjoint N ((Q.restrictBilin M).toBilinForm.orthogonal N) := by
  simp only [Submodule.disjoint_def]
  refine ⟨fun h u huN huO ↦ ?_, fun h x hxN hxO ↦ ?_⟩
  · have hxN : (u : X) ∈ N.map M.subtype := ⟨u, huN, rfl⟩
    have hxO : (u : X) ∈ Q.toBilinForm.orthogonal (N.map M.subtype) := by
      rintro _ ⟨v, hvN, rfl⟩
      exact huO v hvN
    exact Subtype.ext (h (u : X) hxN hxO)
  · obtain ⟨u, huN, rfl⟩ := Submodule.mem_map.mp hxN
    have huO : u ∈ (Q.restrictBilin M).toBilinForm.orthogonal N := fun v hvN ↦
      hxO (v : X) ⟨v, hvN, rfl⟩
    exact congrArg Subtype.val (h u huN huO)

private theorem disjoint_orthogonal_map_equiv_iff {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y)
    (Q : Y →L[ℝ] Y →L[ℝ] ℝ) (S : Submodule ℝ X) :
    Disjoint (S.map (e : X →ₗ[ℝ] Y)) (Q.toBilinForm.orthogonal (S.map (e : X →ₗ[ℝ] Y))) ↔
      Disjoint S ((Q.congrBilin e).toBilinForm.orthogonal S) := by
  simp only [Submodule.disjoint_def]
  refine ⟨fun h x hxS hxO ↦ ?_, fun h y hyS hyO ↦ ?_⟩
  · have hyS : e x ∈ S.map (e : X →ₗ[ℝ] Y) := ⟨x, hxS, rfl⟩
    have hyO : e x ∈ Q.toBilinForm.orthogonal (S.map (e : X →ₗ[ℝ] Y)) := by
      rintro _ ⟨z, hzS, rfl⟩
      exact hxO z hzS
    exact e.injective ((h (e x) hyS hyO).trans (map_zero e).symm)
  · obtain ⟨x, hxS, rfl⟩ := Submodule.mem_map.mp hyS
    have hxO : x ∈ (Q.congrBilin e).toBilinForm.orthogonal S := fun z hzS ↦
      hyO (e z) ⟨z, hzS, rfl⟩
    rw [h x hxS hxO, map_zero]

end PrivateHelpers

/-! ### Double-orthogonal and direct-sum identities for Fredholm bilinear forms -/

section DoubleOrthogonal
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsHilbertable ℝ E]

private theorem orthogonal_orthogonal_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : H →L[ℝ] H →L[ℝ] ℝ} (hQ : Q.IsFredholm)
    (hs : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x) {U : Submodule ℝ H}
    (hU : FiniteDimensional ℝ U ∨ IsClosed (U : Set H) ∧ U.CoFG) :
    Q.toBilinForm.orthogonal (Q.toBilinForm.orthogonal U) = U ⊔ Q.ker := by
  let A : H →L[ℝ] H := Q.rieszOp
  have hA_fred : A.IsFredholm := (isFredholm_rieszOp_iff Q).mpr hQ
  have hort₁ : Q.toBilinForm.orthogonal U = (U.map (A : H →ₗ[ℝ] H))ᗮ := by
    ext x
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_orthogonal,
      Submodule.mem_map, toBilinForm_apply, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun u _ ↦ by rw [← inner_rieszOp_left Q u x]; rfl
  have hort₂ (T : Submodule ℝ H) :
      Q.toBilinForm.orthogonal T = Tᗮ.comap (A : H →ₗ[ℝ] H) := by
    ext x
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_comap,
      Submodule.mem_orthogonal, toBilinForm_apply, coe_coe]
    refine forall₂_congr fun t _ ↦ ?_
    rw [eq_zero_comm_of_symm_or_skew hs, ← inner_rieszOp_left Q x t, real_inner_comm]
  have hM_closed : IsClosed ((U.map (A : H →ₗ[ℝ] H)) : Set H) := by
    rcases hU with hfin | ⟨hU_cl, hU_cf⟩
    · have : FiniteDimensional ℝ ↥(U.map (A : H →ₗ[ℝ] H)) := Module.Finite.map U (A : H →ₗ[ℝ] H)
      exact Submodule.isClosed_of_finiteDimensional _
    · have : CompleteSpace U := hU_cl.completeSpace_coe
      have : U.CoFG := hU_cf
      have hF : (A.comp U.subtypeL).IsFredholm := hA_fred.comp (Submodule.isFredholm_subtypeL hU_cl)
      have hrange : (A.comp U.subtypeL).range = U.map (A : H →ₗ[ℝ] H) := by
        ext y
        simp
      exact hrange ▸ hF.isClosed_range
  have : CompleteSpace ↥(U.map (A : H →ₗ[ℝ] H)) := hM_closed.completeSpace_coe
  rw [hort₂, hort₁, Submodule.orthogonal_orthogonal, Submodule.comap_map_eq]
  have hker : LinearMap.ker (A : H →ₗ[ℝ] H) = Q.ker := ker_rieszOp Q
  rw [hker]

/-- If `Q` is a symmetric or skew-symmetric continuous bilinear form of Fredholm type on a real
Hilbertable Banach space `E`, and `U` is either finite-dimensional or closed of finite codimension,
then the double `Q`-orthogonal complement of `U` equals `U ⊔ Q.ker`. -/
theorem orthogonal_orthogonal_toBilinForm {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (hQ : Q.IsFredholm) (hs : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x)
    {U : Submodule ℝ E} (hU : FiniteDimensional ℝ U ∨ IsClosed (U : Set E) ∧ U.CoFG) :
    Q.toBilinForm.orthogonal (Q.toBilinForm.orthogonal U) = U ⊔ Q.ker := by
  let e := IsHilbertable.modelEquiv ℝ E
  let M := HilbertableModel ℝ E
  let Q' : M →L[ℝ] M →L[ℝ] ℝ := Q.congrBilin e.symm
  let U' : Submodule ℝ M := U.map (e : E →ₗ[ℝ] M)
  have hQ' : Q'.IsFredholm := (isFredholm_congrBilin_iff e.symm Q).mpr hQ
  have hs' : Q'.toBilinForm.IsSymm ∨ ∀ x y, Q' x y = -Q' y x :=
    hs.imp (fun h ↦ (isSymm_toBilinForm_congrBilin_iff e.symm Q).mpr h)
      (fun h x y ↦ h (e.symm x) (e.symm y))
  have hU' : FiniteDimensional ℝ U' ∨ IsClosed (U' : Set M) ∧ U'.CoFG := by
    rcases hU with hfin | ⟨hU_cl, hU_cf⟩
    · exact Or.inl (Module.Finite.map U (e : E →ₗ[ℝ] M))
    · refine Or.inr ⟨by rw [Submodule.map_coe]; exact e.toHomeomorph.isClosed_image.mpr hU_cl, ?_⟩
      let _ : Module.Finite ℝ (E ⧸ U) := hU_cf
      exact (Submodule.Quotient.equiv U U' e.toLinearEquiv rfl).finiteDimensional
  have hmap_orth (S : Submodule ℝ E) :
      Q'.toBilinForm.orthogonal (S.map (e : E →ₗ[ℝ] M)) =
        (Q.toBilinForm.orthogonal S).map (e : E →ₗ[ℝ] M) := by
    rw [orthogonal_toBilinForm_congrBilin, Submodule.comap_equiv_eq_map_symm e.symm.toLinearEquiv]
    congr 1
    ext x
    simp
  have h_eq := orthogonal_orthogonal_hilbert hQ' hs' hU'
  dsimp only [U'] at h_eq
  rw [hmap_orth U, hmap_orth (Q.toBilinForm.orthogonal U)] at h_eq
  have hker : Q'.ker = Q.ker.map (e : E →ₗ[ℝ] M) := by
    rw [ker_congrBilin, Submodule.comap_equiv_eq_map_symm e.symm.toLinearEquiv]
    rfl
  rw [hker, ← Submodule.map_sup] at h_eq
  exact Submodule.map_injective_of_injective e.injective h_eq

/-- Specialization of `orthogonal_orthogonal_toBilinForm` to finite-dimensional subspaces `U`. -/
theorem orthogonal_orthogonal_toBilinForm_of_finiteDimensional
    {Q : E →L[ℝ] E →L[ℝ] ℝ} (hQ : Q.IsFredholm)
    (hs : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] :
    Q.toBilinForm.orthogonal (Q.toBilinForm.orthogonal U) = U ⊔ Q.ker :=
  orthogonal_orthogonal_toBilinForm hQ hs (Or.inl inferInstance)

/-- Specialization of `orthogonal_orthogonal_toBilinForm` to closed subspaces `U` of finite
codimension. -/
theorem orthogonal_orthogonal_toBilinForm_of_isClosed_cofg
    {Q : E →L[ℝ] E →L[ℝ] ℝ} (hQ : Q.IsFredholm)
    (hs : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x)
    {U : Submodule ℝ E} (hU_closed : IsClosed (U : Set E)) (hU_cofg : U.CoFG) :
    Q.toBilinForm.orthogonal (Q.toBilinForm.orthogonal U) = U ⊔ Q.ker :=
  orthogonal_orthogonal_toBilinForm hQ hs (Or.inr ⟨hU_closed, hU_cofg⟩)

end DoubleOrthogonal

section AlgebraicIdentities
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsHilbertable ℝ E]

private theorem orthogonal_orthogonal_inf_aux {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (hQ_fred : Q.IsFredholm) (hQ_sym : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x)
    {W V : Submodule ℝ E} (hW_closed : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hV_closed : IsClosed (V : Set E)) (hV_cofg : V.CoFG) :
    Q.toBilinForm.orthogonal (Q.toBilinForm.orthogonal W ⊓ V) =
      W ⊔ Q.toBilinForm.orthogonal V := by
  set S : Submodule ℝ E := W ⊔ Q.toBilinForm.orthogonal V
  obtain ⟨hS_closed, hS_cofg⟩ := isClosed_and_cofg_of_le le_sup_left hW_closed hW_cofg
  have hK_W : Q.ker ≤ Q.toBilinForm.orthogonal W :=
    ker_le_orthogonal_of_symm_or_skew hQ_sym W
  have hK_V : Q.ker ≤ Q.toBilinForm.orthogonal V :=
    ker_le_orthogonal_of_symm_or_skew hQ_sym V
  have hort_S : Q.toBilinForm.orthogonal S =
      (Q.toBilinForm.orthogonal W ⊓ V) ⊔ Q.ker := by
    rw [orthogonal_sup_toBilinForm,
      orthogonal_orthogonal_toBilinForm_of_isClosed_cofg hQ_fred hQ_sym hV_closed hV_cofg]
    refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (le_inf hK_W le_sup_right))
    rintro x ⟨hxW, hxVK⟩
    obtain ⟨v, hv, k, hk, rfl⟩ := Submodule.mem_sup.mp hxVK
    have hvW : v ∈ Q.toBilinForm.orthogonal W := by
      have hsub := (Q.toBilinForm.orthogonal W).sub_mem hxW (hK_W hk)
      rwa [add_sub_cancel_right] at hsub
    exact Submodule.add_mem_sup ⟨hvW, hv⟩ hk
  have hort2 := congrArg Q.toBilinForm.orthogonal hort_S
  rw [orthogonal_orthogonal_toBilinForm_of_isClosed_cofg hQ_fred hQ_sym hS_closed hS_cofg,
    sup_eq_left.mpr (hK_V.trans le_sup_right), orthogonal_sup_toBilinForm,
    orthogonal_ker_toBilinForm_eq_top, inf_top_eq] at hort2
  exact hort2.symm

/-- For nested closed finite-codimensional subspaces `W ≤ V` of a real Hilbertable Banach space `E`
with `W` non-degenerate with respect to a symmetric or skew-symmetric Fredholm bilinear form `Q`,
the subspaces `W` and `Q.toBilinForm.orthogonal V` are disjoint and their sum equals
`Q.toBilinForm.orthogonal (Q.toBilinForm.orthogonal W ⊓ V)`. -/
theorem disjoint_and_orthogonal_orthogonal_inf {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (hQ_fred : Q.IsFredholm) (hQ_sym : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x)
    {W V : Submodule ℝ E} (hWV : W ≤ V) (hW_closed : IsClosed (W : Set E))
    (hW_cofg : W.CoFG) (hV_closed : IsClosed (V : Set E)) (hV_cofg : V.CoFG)
    (hW_nd : Disjoint W (Q.toBilinForm.orthogonal W)) :
    Disjoint W (Q.toBilinForm.orthogonal V) ∧
      Q.toBilinForm.orthogonal (Q.toBilinForm.orthogonal W ⊓ V) =
        W ⊔ Q.toBilinForm.orthogonal V :=
  ⟨hW_nd.mono_right (Q.toBilinForm.orthogonal_le hWV),
    orthogonal_orthogonal_inf_aux hQ_fred hQ_sym hW_closed hW_cofg hV_closed hV_cofg⟩

/-- If `W` is a closed finite-codimensional `Q`-non-degenerate subspace for a symmetric or
skew-symmetric Fredholm bilinear form `Q`, then the kernel of the restriction of `Q` to
`Q.toBilinForm.orthogonal W` coincides (upon mapping into `E`) with `Q.ker`. -/
theorem map_subtype_ker_restrictBilin_orthogonal {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (hQ_fred : Q.IsFredholm) (hQ_sym : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x)
    {W : Submodule ℝ E} (hW_closed : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_nd : Disjoint W (Q.toBilinForm.orthogonal W)) :
    (Q.restrictBilin (Q.toBilinForm.orthogonal W)).ker.map
      (Q.toBilinForm.orthogonal W).subtype = Q.ker := by
  have : W.CoFG := hW_cofg
  have hTop := hQ_fred.isTopCompl_orthogonal_of_disjoint hQ_sym hW_closed hW_nd
  have hsup : W ⊔ Q.toBilinForm.orthogonal W = ⊤ := hTop.isCompl.sup_eq_top
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
    ContinuousLinearMap.ext_iff, coe_coe, zero_apply]
  refine ⟨fun ⟨⟨y, hyW⟩, hy0, hyx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · subst hyx
    intro z
    have hz_mem : z ∈ W ⊔ Q.toBilinForm.orthogonal W := by rw [hsup]; trivial
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hz_mem
    have hxw : Q y w = 0 := (eq_zero_comm_of_symm_or_skew hQ_sym).mpr (hyW w hw)
    have hyu : Q y u = 0 := hy0 ⟨u, hu⟩
    rw [map_add, hxw, hyu, add_zero]
  · refine ⟨⟨x, ker_le_orthogonal_of_symm_or_skew hQ_sym W (LinearMap.mem_ker.mpr
      (ContinuousLinearMap.ext hx))⟩, fun u ↦ hx u.1, rfl⟩

end AlgebraicIdentities

section PureLatticeKer

/-- For any symmetric or skew-symmetric continuous bilinear form `Q` and submodules `W, V`,
intersecting `Q.toBilinForm.orthogonal W ⊓ V` with `Q.ker` reduces to `V ⊓ Q.ker`. -/
theorem orthogonal_inf_inf_ker_eq {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {Q : V₀ →L[ℝ] V₀ →L[ℝ] ℝ} (hQ_sym : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x)
    (W V : Submodule ℝ V₀) :
    (Q.toBilinForm.orthogonal W ⊓ V) ⊓ Q.ker = V ⊓ Q.ker := by
  rw [inf_comm (Q.toBilinForm.orthogonal W) V, inf_assoc,
    inf_eq_right.mpr (ker_le_orthogonal_of_symm_or_skew hQ_sym W)]

end PureLatticeKer

section MoreAlgebraicIdentities
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsHilbertable ℝ E]

/-- On `Q.toBilinForm.orthogonal W` for a closed finite-codimensional `Q`-non-degenerate subspace
`W`, intersecting the pullback of `V` with `(Q.restrictBilin (Q.toBilinForm.orthogonal W)).ker`
maps onto `V ⊓ Q.ker`. -/
theorem map_subtype_inf_ker_restrictBilin_orthogonal {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (hQ_fred : Q.IsFredholm) (hQ_sym : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x)
    {W : Submodule ℝ E} (V : Submodule ℝ E) (hW_closed : IsClosed (W : Set E))
    (hW_cofg : W.CoFG) (hW_nd : Disjoint W (Q.toBilinForm.orthogonal W)) :
    (V.comap (Q.toBilinForm.orthogonal W).subtype ⊓
        (Q.restrictBilin (Q.toBilinForm.orthogonal W)).ker).map
      (Q.toBilinForm.orthogonal W).subtype = V ⊓ Q.ker := by
  rw [Submodule.map_inf _ (Submodule.injective_subtype _), Submodule.map_comap_eq,
    Submodule.range_subtype,
    map_subtype_ker_restrictBilin_orthogonal hQ_fred hQ_sym hW_closed hW_cofg hW_nd,
    orthogonal_inf_inf_ker_eq hQ_sym W V]

/-- For nested closed finite-codimensional subspaces `W ≤ V` with `W` non-degenerate for a
symmetric or skew-symmetric Fredholm bilinear form `Q`, the radical of `Q` on
`Q.toBilinForm.orthogonal W ⊓ V` equals `V ⊓ Q.toBilinForm.orthogonal V`. -/
theorem inf_orthogonal_orthogonal_inf_eq {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (hQ_fred : Q.IsFredholm) (hQ_sym : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x)
    {W V : Submodule ℝ E} (hWV : W ≤ V) (hW_closed : IsClosed (W : Set E))
    (hW_cofg : W.CoFG) (hV_closed : IsClosed (V : Set E)) (hV_cofg : V.CoFG)
    (hW_nd : Disjoint W (Q.toBilinForm.orthogonal W)) :
    (Q.toBilinForm.orthogonal W ⊓ V) ⊓
      Q.toBilinForm.orthogonal (Q.toBilinForm.orthogonal W ⊓ V) =
        V ⊓ Q.toBilinForm.orthogonal V := by
  rw [(disjoint_and_orthogonal_orthogonal_inf hQ_fred hQ_sym hWV hW_closed hW_cofg
    hV_closed hV_cofg hW_nd).2]
  have hort_le := Q.toBilinForm.orthogonal_le hWV
  refine le_antisymm ?_ (le_inf (le_inf (inf_le_right.trans hort_le) inf_le_left)
    (inf_le_right.trans le_sup_right))
  rintro x ⟨⟨hxW, hxV⟩, hxsup⟩
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hxsup
  have hw_ort : w ∈ Q.toBilinForm.orthogonal W := by
    simpa using (Q.toBilinForm.orthogonal W).sub_mem hxW (hort_le hz)
  have hw0 : w = 0 := hW_nd.le_bot ⟨hw, hw_ort⟩
  subst hw0; rw [zero_add] at hxV ⊢; exact ⟨hxV, hz⟩

/-- For nested closed finite-codimensional subspaces `W ≤ V` with `W` non-degenerate for a
symmetric or skew-symmetric Fredholm bilinear form `Q`, intersecting
`Q.toBilinForm.orthogonal (Q.toBilinForm.orthogonal W ⊓ V)` with `Q.toBilinForm.orthogonal W`
recovers `Q.toBilinForm.orthogonal V`. -/
theorem orthogonal_orthogonal_inf_inf_orthogonal_eq {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (hQ_fred : Q.IsFredholm) (hQ_sym : Q.toBilinForm.IsSymm ∨ ∀ x y, Q x y = -Q y x)
    {W V : Submodule ℝ E} (hWV : W ≤ V) (hW_closed : IsClosed (W : Set E))
    (hW_cofg : W.CoFG) (hV_closed : IsClosed (V : Set E)) (hV_cofg : V.CoFG)
    (hW_nd : Disjoint W (Q.toBilinForm.orthogonal W)) :
    Q.toBilinForm.orthogonal (Q.toBilinForm.orthogonal W ⊓ V) ⊓
      Q.toBilinForm.orthogonal W = Q.toBilinForm.orthogonal V := by
  rw [(disjoint_and_orthogonal_orthogonal_inf hQ_fred hQ_sym hWV hW_closed hW_cofg
    hV_closed hV_cofg hW_nd).2]
  have hort_le := Q.toBilinForm.orthogonal_le hWV
  refine le_antisymm ?_ (le_inf le_sup_right hort_le)
  rintro x ⟨hxsup, hxW⟩
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hxsup
  have hw_ort : w ∈ Q.toBilinForm.orthogonal W := by
    simpa using (Q.toBilinForm.orthogonal W).sub_mem hxW (hort_le hz)
  have hw0 : w = 0 := hW_nd.le_bot ⟨hw, hw_ort⟩
  subst hw0; rwa [zero_add]

end MoreAlgebraicIdentities

/-! ### Openness and density of non-degenerate subspaces in `CodimGrassmannian` -/

section OpenAndDenseHilbert

private theorem isOpen_setOf_disjoint_orthogonal_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : H →L[ℝ] H →L[ℝ] ℝ}
    (hQ_symm : Q.toBilinForm.IsSymm) (hQ_fred : Q.IsFredholm) (k : ℕ) :
    IsOpen {W : CodimGrassmannian H k | Disjoint W.1 (Q.toBilinForm.orthogonal W.1)} := by
  rw [isOpen_iff_mem_nhds]
  intro W₀ hW₀
  have : CompleteSpace W₀.1 := W₀.2.1.completeSpace_coe
  set C : Submodule ℝ H := W₀.1ᗮ
  have : CompleteSpace C := W₀.1.isClosed_orthogonal.completeSpace_coe
  have hC : IsCompl W₀.1 C := W₀.1.isCompl_orthogonal
  let ι : (W₀.1 →L[ℝ] C) → (W₀.1 →L[ℝ] H) := fun f ↦ W₀.1.subtypeL + C.subtypeL ∘L f
  let Tf : (W₀.1 →L[ℝ] C) → (W₀.1 →L[ℝ] W₀.1) := fun f ↦
    adjoint (ι f) ∘L Q.rieszOp ∘L ι f
  have hTf_cont : Continuous Tf := by fun_prop
  have hTf_inner (f : W₀.1 →L[ℝ] C) (u v : W₀.1) :
      ⟪Tf f u, v⟫_ℝ = Q (ι f u) (ι f v) := by
    change ⟪adjoint (ι f) (Q.rieszOp (ι f u)), v⟫_ℝ = Q (ι f u) (ι f v)
    rw [adjoint_inner_left, inner_rieszOp_left]
  have hTf0_eq : Tf 0 = (Q.restrictBilin W₀.1).rieszOp := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [hTf_inner, inner_rieszOp_left, restrictBilin_apply]
    simp [ι]
  have hInv0 : (Tf 0).IsInvertible := by
    rw [hTf0_eq, isInvertible_rieszOp_iff]
    exact hQ_fred.isInvertible_restrictBilin_of_disjoint (Or.inl hQ_symm) W₀.2.1 hW₀
  let V₀ : Set (W₀.1 →L[ℝ] C) := {f | (Tf f).IsInvertible}
  have hV₀_open : IsOpen V₀ := isOpen_setOfPred_isInvertible.preimage hTf_cont
  let chart := graphChart W₀ hC
  have hchart_open : IsOpen (Subtype.val '' (chart '' V₀) : Set (CodimGrassmannian H k)) :=
    (isOpen_setOf_isCompl W₀ hC).isOpenMap_subtype_val _ (chart.isOpenMap V₀ hV₀_open)
  refine Filter.mem_of_superset (hchart_open.mem_nhds ?_) ?_
  · exact ⟨⟨W₀, hC⟩, ⟨0, hInv0, Subtype.ext (graphChart_zero W₀ hC)⟩, rfl⟩
  · rintro _ ⟨_, ⟨f, hfInv, rfl⟩, rfl⟩
    change Disjoint (chart f : CodimGrassmannian H k).1
      (Q.toBilinForm.orthogonal (chart f : CodimGrassmannian H k).1)
    rw [coe_graphChart_apply, Submodule.disjoint_def]
    intro x hxG hxO
    obtain ⟨u, hux⟩ := (mem_graphSubmodule_iff f x).mp hxG
    have hιu : ι f u = x := hux
    have hTu0 : Tf f u = 0 := ext_inner_right ℝ fun v ↦ by
      rw [inner_zero_left, hTf_inner, hιu]
      have hιv : ι f v ∈ graphSubmodule f := (mem_graphSubmodule_iff f _).mpr ⟨v, rfl⟩
      exact (isSymm_toBilinForm_iff.mp hQ_symm _ _).trans (hxO (ι f v) hιv)
    have hu0 : u = 0 := hfInv.injective (hTu0.trans (map_zero (Tf f)).symm)
    rw [← hιu, hu0, map_zero]

private theorem compressedOp_bound_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {B : H →L[ℝ] H}
    (hB_inner : ∀ x y, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ) (S₀ : Submodule ℝ H) [FiniteDimensional ℝ S₀]
    [CompleteSpace S₀] :
    let b₀ : S₀ →L[ℝ] S₀ := S₀.orthogonalProjectionOnto ∘L B ∘L S₀.subtypeL
    (∀ u v : S₀, ⟪b₀ u, v⟫_ℝ = ⟪B (u : H), (v : H)⟫_ℝ) ∧
      (∀ {y : S₀}, y ∈ b₀.ker → B (y : H) ∈ S₀ᗮ) ∧
      (∀ {u : S₀}, u ∈ b₀.kerᗮ → b₀ u ∈ b₀.kerᗮ) ∧
      ∃ β : ℝ, 0 < β ∧ ∀ {u : S₀}, u ∈ b₀.kerᗮ → ‖(u : H)‖ ≤ β * ‖b₀ u‖ := by
  intro b₀
  have hb₀_inner (u v : S₀) : ⟪b₀ u, v⟫_ℝ = ⟪B (u : H), (v : H)⟫_ℝ := by
    change ⟪S₀.orthogonalProjectionOnto (B (u : H)), v⟫_ℝ = ⟪B (u : H), (v : H)⟫_ℝ
    rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr v.2]
  have hb₀_symm (u v : S₀) : ⟪b₀ u, v⟫_ℝ = ⟪u, b₀ v⟫_ℝ :=
    calc ⟪b₀ u, v⟫_ℝ = ⟪(u : H), B (v : H)⟫_ℝ := (hb₀_inner u v).trans (hB_inner _ _)
      _ = ⟪B (v : H), (u : H)⟫_ℝ := real_inner_comm _ _
      _ = ⟪b₀ v, u⟫_ℝ := (hb₀_inner v u).symm
      _ = ⟪u, b₀ v⟫_ℝ := real_inner_comm _ _
  set K₀ : Submodule ℝ S₀ := b₀.ker
  set U₀₀ : Submodule ℝ S₀ := K₀ᗮ
  have : CompleteSpace K₀ := FiniteDimensional.completeSpace ℝ K₀
  have : CompleteSpace U₀₀ := FiniteDimensional.completeSpace ℝ U₀₀
  have hBy_orth {y : S₀} (hy : y ∈ K₀) : B (y : H) ∈ S₀ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz
    have hy0 : b₀ y = 0 := by rwa [LinearMap.mem_ker, coe_coe] at hy
    rw [real_inner_comm, ← hb₀_inner y ⟨z, hz⟩, hy0, inner_zero_left]
  have hb₀_maps {u : S₀} (hu : u ∈ U₀₀) : b₀ u ∈ U₀₀ := by
    rw [Submodule.mem_orthogonal]; intro y hy
    have hy0 : b₀ y = 0 := by rwa [LinearMap.mem_ker, coe_coe] at hy
    rw [← hb₀_symm y u, hy0, inner_zero_left]
  let b₀₀ : U₀₀ →L[ℝ] U₀₀ := U₀₀.orthogonalProjectionOnto ∘L b₀ ∘L U₀₀.subtypeL
  have hb₀₀_coe (u : U₀₀) : ((b₀₀ u : U₀₀) : S₀) = b₀ (u : S₀) :=
    Submodule.starProjection_eq_self_iff.mpr (hb₀_maps u.2)
  have hb₀₀_inj : Function.Injective b₀₀ := (injective_iff_map_eq_zero b₀₀).mpr fun u hu ↦ by
    have h0 : b₀ (u : S₀) = 0 := by rw [← hb₀₀_coe u, hu, ZeroMemClass.coe_zero]
    exact Subtype.ext (K₀.isCompl_orthogonal.disjoint.le_bot ⟨LinearMap.mem_ker.mpr h0, u.2⟩)
  let eb₀ : U₀₀ ≃L[ℝ] U₀₀ :=
    ((b₀₀ : U₀₀ →ₗ[ℝ] U₀₀).linearEquivOfInjective hb₀₀_inj rfl).toContinuousLinearEquiv
  refine ⟨hb₀_inner, hBy_orth, hb₀_maps, ‖(eb₀.symm : U₀₀ →L[ℝ] U₀₀)‖ + 1, by positivity,
    fun {u} hu ↦ ?_⟩
  have h1 : ‖(⟨u, hu⟩ : U₀₀)‖ = ‖(eb₀.symm : U₀₀ →L[ℝ] U₀₀) (b₀₀ ⟨u, hu⟩)‖ := by
    change ‖(⟨u, hu⟩ : U₀₀)‖ = ‖eb₀.symm (eb₀ ⟨u, hu⟩)‖; rw [eb₀.symm_apply_apply]
  have h2 : ‖b₀₀ ⟨u, hu⟩‖ = ‖b₀ u‖ := by rw [← Submodule.norm_coe (b₀₀ ⟨u, hu⟩), hb₀₀_coe]
  calc ‖(u : H)‖ = ‖(⟨u, hu⟩ : U₀₀)‖ := rfl
    _ ≤ ‖(eb₀.symm : U₀₀ →L[ℝ] U₀₀)‖ * ‖b₀₀ ⟨u, hu⟩‖ := by
      rw [h1]; exact le_opNorm (eb₀.symm : U₀₀ →L[ℝ] U₀₀) _
    _ ≤ (‖(eb₀.symm : U₀₀ →L[ℝ] U₀₀)‖ + 1) * ‖b₀ u‖ := by rw [h2]; nlinarith [norm_nonneg (b₀ u)]

private theorem exists_graphSubspace_perturbation_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : H →L[ℝ] H} (hAB : ∀ x, A (B x) = x) (hB_inner : ∀ x y, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ)
    (S₀ : Submodule ℝ H) [FiniteDimensional ℝ S₀] [CompleteSpace S₀] :
    ∃ (X₀ : H →L[ℝ] H) (δ : ℝ), 0 < δ ∧ (∀ t : ℝ, S₀.IsAngularOperator (t • X₀)) ∧
      ∀ t : ℝ, 0 < t → t < δ → ∀ w ∈ S₀.graphSubspace (t • X₀),
        (∀ z ∈ S₀.graphSubspace (t • X₀), ⟪B w, z⟫_ℝ = 0) → w = 0 := by
  obtain ⟨hb₀_inner, hBy_orth, hb₀_maps, β, hβ_pos, hβ_bound⟩ :=
    compressedOp_bound_hilbert hB_inner S₀
  let b₀ : S₀ →L[ℝ] S₀ := S₀.orthogonalProjectionOnto ∘L B ∘L S₀.subtypeL
  set K₀ : Submodule ℝ S₀ := b₀.ker
  set U₀₀ : Submodule ℝ S₀ := K₀ᗮ
  have : CompleteSpace K₀ := FiniteDimensional.completeSpace ℝ K₀
  have : CompleteSpace U₀₀ := FiniteDimensional.completeSpace ℝ U₀₀
  let X₀ : H →L[ℝ] H := B ∘L S₀.subtypeL ∘L K₀.starProjection ∘L S₀.orthogonalProjectionOnto
  have hAng (t : ℝ) : S₀.IsAngularOperator (t • X₀) := by
    rw [Submodule.isAngularOperator_iff]
    refine ⟨fun w hw ↦ ?_, fun w ↦ S₀ᗮ.smul_mem t
      (hBy_orth (K₀.starProjection_apply_mem (S₀.orthogonalProjectionOnto w)))⟩
    simp [X₀, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hw]
  set M : ℝ := β * ‖B‖ ^ 2 + ‖B‖ + 1
  have hM_pos : 0 < M := by positivity
  set δ : ℝ := M⁻¹
  refine ⟨X₀, δ, inv_pos.mpr hM_pos, hAng, fun t ht_pos ht_lt w hw h_orth ↦ ?_⟩
  obtain ⟨x_val, hxU, rfl⟩ := Submodule.mem_graphSubspace.mp hw
  let x : S₀ := ⟨x_val, hxU⟩
  let y : S₀ := K₀.starProjection x
  let u : S₀ := U₀₀.starProjection x
  have hx_decomp : x = u + y := by
    rw [add_comm]
    exact (Submodule.starProjection_add_starProjection_orthogonal (K := K₀) x).symm
  have hX₀_coe (z : S₀) : X₀ (z : H) = B ((K₀.starProjection z : S₀) : H) := by
    have hoz : S₀.orthogonalProjectionOnto (z : H) = z := Subtype.ext <| by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_eq_self_iff.mpr z.2
    simp [X₀, hoz]
  have hX₀_x : (t • X₀) (x : H) = t • B (y : H) := by rw [smul_apply, hX₀_coe x]
  have hw_vec : (x : H) + (t • X₀) (x : H) = (u : H) + (y : H) + t • B (y : H) := by
    rw [hX₀_x, hx_decomp, Submodule.coe_add]
  have hu_mem : u ∈ U₀₀ := U₀₀.starProjection_apply_mem x
  have hy_mem : y ∈ K₀ := K₀.starProjection_apply_mem x
  have hBy_perp : B (y : H) ∈ S₀ᗮ := hBy_orth hy_mem
  have hX₀_b₀u : (t • X₀) ((b₀ u : S₀) : H) = 0 := by
    rw [smul_apply, hX₀_coe (b₀ u),
      (Submodule.starProjection_apply_eq_zero_iff K₀).mpr (hb₀_maps hu_mem),
      ZeroMemClass.coe_zero, map_zero, smul_zero]
  have htest₁ := h_orth ((b₀ u : S₀) : H) (by
    have hm := Submodule.add_apply_mem_graphSubspace (X := t • X₀) (b₀ u).2
    rwa [hX₀_b₀u, add_zero] at hm)
  have hBy_b₀u : ⟪B (y : H), ((b₀ u : S₀) : H)⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal (b₀ u).2 hBy_perp
  rw [hw_vec, map_add, map_add, map_smul, inner_add_left, inner_add_left, real_inner_smul_left,
    ← hb₀_inner u (b₀ u), real_inner_self_eq_norm_sq, hBy_b₀u, add_zero] at htest₁
  have hb₀u_sq : ‖b₀ u‖ ^ 2 ≤ t * ‖B‖ * ‖B (y : H)‖ * ‖b₀ u‖ := by
    have hcs : -⟪B (B (y : H)), ((b₀ u : S₀) : H)⟫_ℝ ≤ ‖B‖ * ‖B (y : H)‖ * ‖b₀ u‖ :=
      calc -⟪B (B (y : H)), ((b₀ u : S₀) : H)⟫_ℝ
          ≤ |⟪B (B (y : H)), ((b₀ u : S₀) : H)⟫_ℝ| := neg_le_abs _
        _ ≤ ‖B (B (y : H))‖ * ‖((b₀ u : S₀) : H)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖B‖ * ‖B (y : H)‖) * ‖b₀ u‖ := by
          gcongr
          · exact le_opNorm B _
          · exact le_rfl
        _ = ‖B‖ * ‖B (y : H)‖ * ‖b₀ u‖ := by ring
    have heq₁ : ‖b₀ u‖ ^ 2 = t * (-⟪B (B (y : H)), ((b₀ u : S₀) : H)⟫_ℝ) := by linarith
    rw [heq₁, mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
  have hb₀u_norm : ‖b₀ u‖ ≤ t * ‖B‖ * ‖B (y : H)‖ := by
    by_cases hb0 : ‖b₀ u‖ = 0
    · rw [hb0]; positivity
    · have hb_pos : 0 < ‖b₀ u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb0); nlinarith
  have hu_norm : ‖(u : H)‖ ≤ β * t * ‖B‖ * ‖B (y : H)‖ :=
    calc ‖(u : H)‖ ≤ β * ‖b₀ u‖ := hβ_bound hu_mem
      _ ≤ β * (t * ‖B‖ * ‖B (y : H)‖) := mul_le_mul_of_nonneg_left hb₀u_norm hβ_pos.le
      _ = β * t * ‖B‖ * ‖B (y : H)‖ := by ring
  have htest₂ := h_orth ((y : H) + t • B (y : H)) (by
    have hX₀_y : (t • X₀) (y : H) = t • B (y : H) := by
      rw [smul_apply, hX₀_coe y, Submodule.starProjection_eq_self_iff.mpr hy_mem]
    rw [← hX₀_y]; exact Submodule.add_apply_mem_graphSubspace y.2)
  have hBu_y : ⟪B (u : H), (y : H)⟫_ℝ = 0 := by
    rw [hB_inner]; exact Submodule.inner_right_of_mem_orthogonal u.2 hBy_perp
  have hBy_y : ⟪B (y : H), (y : H)⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal y.2 hBy_perp
  have hBBy_y : ⟪B (B (y : H)), (y : H)⟫_ℝ = ‖B (y : H)‖ ^ 2 := by
    rw [hB_inner, real_inner_self_eq_norm_sq]
  rw [hw_vec, map_add, map_add, map_smul, inner_add_left, inner_add_left, inner_add_right,
    inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    hBu_y, hBy_y, hBBy_y, real_inner_self_eq_norm_sq] at htest₂
  have hquad : 2 * ‖B (y : H)‖ ^ 2 =
      -⟪B (u : H), B (y : H)⟫_ℝ - t * ⟪B (B (y : H)), B (y : H)⟫_ℝ := by
    have hmul : t * (2 * ‖B (y : H)‖ ^ 2 + ⟪B (u : H), B (y : H)⟫_ℝ +
        t * ⟪B (B (y : H)), B (y : H)⟫_ℝ) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 ht_pos.ne'
    · linarith
  have hterm₁ : -⟪B (u : H), B (y : H)⟫_ℝ ≤ t * (β * ‖B‖ ^ 2) * ‖B (y : H)‖ ^ 2 :=
    calc -⟪B (u : H), B (y : H)⟫_ℝ ≤ |⟪B (u : H), B (y : H)⟫_ℝ| := neg_le_abs _
      _ ≤ ‖B (u : H)‖ * ‖B (y : H)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖B‖ * ‖(u : H)‖) * ‖B (y : H)‖ := by gcongr; exact le_opNorm B (u : H)
      _ ≤ (‖B‖ * (β * t * ‖B‖ * ‖B (y : H)‖)) * ‖B (y : H)‖ := by gcongr
      _ = t * (β * ‖B‖ ^ 2) * ‖B (y : H)‖ ^ 2 := by ring
  have hterm₂ : -t * ⟪B (B (y : H)), B (y : H)⟫_ℝ ≤ t * ‖B‖ * ‖B (y : H)‖ ^ 2 := by
    have hcs : -⟪B (B (y : H)), B (y : H)⟫_ℝ ≤ ‖B‖ * ‖B (y : H)‖ ^ 2 :=
      calc -⟪B (B (y : H)), B (y : H)⟫_ℝ ≤ |⟪B (B (y : H)), B (y : H)⟫_ℝ| := neg_le_abs _
        _ ≤ ‖B (B (y : H))‖ * ‖B (y : H)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖B‖ * ‖B (y : H)‖) * ‖B (y : H)‖ := by gcongr; exact le_opNorm B (B (y : H))
        _ = ‖B‖ * ‖B (y : H)‖ ^ 2 := by ring
    calc -t * ⟪B (B (y : H)), B (y : H)⟫_ℝ
        = t * (-⟪B (B (y : H)), B (y : H)⟫_ℝ) := by ring
      _ ≤ t * (‖B‖ * ‖B (y : H)‖ ^ 2) := mul_le_mul_of_nonneg_left hcs ht_pos.le
      _ = t * ‖B‖ * ‖B (y : H)‖ ^ 2 := by ring
  have htM_lt : t * M < 1 :=
    calc t * M < δ * M := mul_lt_mul_of_pos_right ht_lt hM_pos
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  have hBy_sq_le : 2 * ‖B (y : H)‖ ^ 2 ≤ 1 * ‖B (y : H)‖ ^ 2 := by
    have hsum : 2 * ‖B (y : H)‖ ^ 2 ≤ t * (β * ‖B‖ ^ 2 + ‖B‖) * ‖B (y : H)‖ ^ 2 := by linarith
    have hcoef : t * (β * ‖B‖ ^ 2 + ‖B‖) ≤ 1 := by
      have : t * (β * ‖B‖ ^ 2 + ‖B‖) ≤ t * M := by gcongr; dsimp only [M]; linarith
      linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  have hBy_zero : B (y : H) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖B (y : H)‖]))
  have hy_zero : (y : H) = 0 := by rw [← hAB (y : H), hBy_zero, map_zero]
  have hu_zero : (u : H) = 0 := norm_le_zero_iff.mp (by simpa [hBy_zero] using hu_norm)
  rw [hw_vec, hu_zero, hy_zero, map_zero, add_zero, smul_zero, add_zero]

private theorem dense_setOf_disjoint_orthogonal_dimGrassmannian {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : H →L[ℝ] H →L[ℝ] ℝ} (hQ_symm : Q.toBilinForm.IsSymm)
    (hQ_fred : Q.IsFredholm) (hQ_nd : Q.ker = ⊥) (k : ℕ) :
    Dense {U : DimGrassmannian H k | Disjoint U.1ᗮ (Q.toBilinForm.orthogonal U.1ᗮ)} := by
  intro U₀
  let A : H →L[ℝ] H := Q.rieszOp
  have hA_sa : IsSelfAdjoint A := (isSelfAdjoint_rieszOp_iff Q).mpr hQ_symm
  have hA_inv : A.IsInvertible :=
    (isInvertible_rieszOp_iff Q).mpr
      (hQ_fred.isInvertible_of_ker_eq_bot (Or.inl hQ_symm) hQ_nd)
  obtain ⟨eA, heA⟩ := hA_inv
  let B : H →L[ℝ] H := (eA.symm : H →L[ℝ] H)
  have hAB (x : H) : A (B x) = x := by rw [← heA]; exact eA.apply_symm_apply x
  have hBA (x : H) : B (A x) = x := by rw [← heA]; exact eA.symm_apply_apply x
  have hA_inner (x y : H) : ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := by
    rw [← adjoint_inner_right, hA_sa.adjoint_eq]
  have hB_inner (x y : H) : ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ := by
    calc ⟪B x, y⟫_ℝ = ⟪B x, A (B y)⟫_ℝ := by rw [hAB]
      _ = ⟪A (B x), B y⟫_ℝ := (hA_inner (B x) (B y)).symm
      _ = ⟪x, B y⟫_ℝ := by rw [hAB]
  have h_crit (S : Submodule ℝ H) [S.HasOrthogonalProjection]
      (hB_nd : ∀ y ∈ S, (∀ z ∈ S, ⟪B y, z⟫_ℝ = 0) → y = 0) :
      Disjoint Sᗮ (Q.toBilinForm.orthogonal Sᗮ) := by
    rw [Submodule.disjoint_def]
    intro w hwU hwQ
    have hAw : A w ∈ S := by
      rw [← Submodule.orthogonal_orthogonal (K := S), Submodule.mem_orthogonal]
      intro v hv
      rw [real_inner_comm, inner_rieszOp_left, isSymm_toBilinForm_iff.mp hQ_symm]
      exact hwQ v hv
    have hAw0 : A w = 0 := hB_nd (A w) hAw fun z hz ↦ by
      rw [hBA, real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal hz hwU
    rw [← hBA w, hAw0, map_zero]
  set S₀ : Submodule ℝ H := U₀.1
  have : CompleteSpace S₀ := FiniteDimensional.completeSpace ℝ S₀
  obtain ⟨X₀, δ, hδ_pos, hAng, hB_pert⟩ :=
    exists_graphSubspace_perturbation_hilbert hAB hB_inner S₀
  let Ut (t : ℝ) : DimGrassmannian H k :=
    ⟨S₀.graphSubspace (t • X₀), by
      let φ : S₀ →ₗ[ℝ] S₀.graphSubspace (t • X₀) :=
        { toFun := fun x ↦ ⟨(x : H) + (t • X₀) (x : H),
            Submodule.add_apply_mem_graphSubspace x.2⟩
          map_add' := fun x₁ x₂ ↦ Subtype.ext (by simp [add_add_add_comm])
          map_smul' := fun c x ↦ Subtype.ext (by simp [smul_add]) }
      have hφ_inj : Function.Injective φ :=
        (injective_iff_map_eq_zero φ).mpr fun x hx ↦ by
          have h0 : ‖(x : H) + (t • X₀) (x : H)‖ = 0 := by
            simpa [φ] using congrArg (fun z : S₀.graphSubspace (t • X₀) ↦ ‖(z : H)‖) hx
          have hnx : ‖(x : H)‖ ≤ 0 := by
            have hle := (hAng t).norm_le_norm_add_apply x.2
            rwa [h0] at hle
          exact Subtype.ext (norm_le_zero_iff.mp hnx)
      have hφ_surj : Function.Surjective φ := fun ⟨w, hw⟩ ↦ by
        obtain ⟨x, hxU, rfl⟩ := Submodule.mem_graphSubspace.mp hw
        exact ⟨⟨x, hxU⟩, rfl⟩
      exact (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).rank_eq.symm.trans U₀.rank_val⟩
  have (t : ℝ) : CompleteSpace ↥(S₀.graphSubspace (t • X₀)) := (hAng t).completeSpace_graphSubspace
  have (t : ℝ) : (Ut t).1.HasOrthogonalProjection :=
    DimGrassmannian.instHasOrthogonalProjectionVal (Ut t)
  have hUt_tendsto : Filter.Tendsto Ut (𝓝 0) (𝓝 U₀) := by
    rw [DimGrassmannian.isEmbedding_starProjection.tendsto_nhds_iff,
      tendsto_iff_norm_sub_tendsto_zero]
    have hgap_fn : (fun t : ℝ ↦ ‖(Ut t).1.starProjection - U₀.1.starProjection‖) =
        fun t : ℝ ↦ ‖t • X₀‖ / √(1 + ‖t • X₀‖ ^ 2) := funext fun t ↦ by
      change ‖(S₀.graphSubspace (t • X₀)).starProjection - S₀.starProjection‖ =
        ‖t • X₀‖ / √(1 + ‖t • X₀‖ ^ 2)
      rw [norm_sub_rev, ← Submodule.projectionGap_def]
      exact (hAng t).projectionGap_graphSubspace
    have hcont : Continuous fun t : ℝ ↦ ‖t • X₀‖ / √(1 + ‖t • X₀‖ ^ 2) :=
      (continuous_id.smul continuous_const).norm.div
        (Real.continuous_sqrt.comp (continuous_const.add
          ((continuous_id.smul continuous_const).norm.pow 2)))
        fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    have hlim : Filter.Tendsto (fun t : ℝ ↦ ‖t • X₀‖ / √(1 + ‖t • X₀‖ ^ 2)) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto 0
    exact hgap_fn ▸ hlim
  have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Ut t ∈ {U : DimGrassmannian H k | Disjoint U.1ᗮ (Q.toBilinForm.orthogonal U.1ᗮ)} :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hδ_pos) fun t ht ↦
      h_crit (S₀.graphSubspace (t • X₀)) (hB_pert t ht.1 ht.2)
  exact mem_closure_of_tendsto (hUt_tendsto.mono_left nhdsWithin_le_nhds) h_ev

end OpenAndDenseHilbert

section OpenAndDenseHilbertable
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsHilbertable ℝ E]

/-- For a symmetric continuous bilinear form `Q` of Fredholm type on a real Hilbertable Banach
space `E`, the `Q`-non-degenerate subspaces form an open subset of `CodimGrassmannian E k`. -/
theorem isOpen_setOf_disjoint_orthogonal {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (hQ_symm : Q.toBilinForm.IsSymm) (hQ_fred : Q.IsFredholm) (k : ℕ) :
    IsOpen {W : CodimGrassmannian E k | Disjoint W.1 (Q.toBilinForm.orthogonal W.1)} := by
  have : CompleteSpace E := completeSpace_of_isHilbertable
  let e := IsHilbertable.modelEquiv ℝ E
  let M := HilbertableModel ℝ E
  let Q' : M →L[ℝ] M →L[ℝ] ℝ := Q.congrBilin e.symm
  have hQ'_symm : Q'.toBilinForm.IsSymm := (isSymm_toBilinForm_congrBilin_iff e.symm Q).mpr hQ_symm
  have hQ'_fred : Q'.IsFredholm := (isFredholm_congrBilin_iff e.symm Q).mpr hQ_fred
  have hOpenM := isOpen_setOf_disjoint_orthogonal_hilbert hQ'_symm hQ'_fred k
  have hpre : {W : CodimGrassmannian E k | Disjoint W.1 (Q.toBilinForm.orthogonal W.1)} =
      (mapHomeomorph (k := k) e) ⁻¹'
        {W' : CodimGrassmannian M k | Disjoint W'.1 (Q'.toBilinForm.orthogonal W'.1)} := by
    ext W; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hmapW : (mapHomeomorph (k := k) e W).1 = W.1.map (e : E →ₗ[ℝ] M) :=
      coe_mapHomeomorph_apply e W
    have hcongr : Q'.congrBilin e = Q := by ext x y; simp [Q']
    exact (hcongr ▸ (disjoint_orthogonal_map_equiv_iff e Q' W.1).symm).trans
      (iff_of_eq (congrArg (fun S : Submodule ℝ M ↦ Disjoint S (Q'.toBilinForm.orthogonal S))
        hmapW.symm))
  exact hpre ▸ hOpenM.preimage (mapHomeomorph (k := k) e).continuous

/-- For a non-degenerate (`Q.ker = ⊥`) symmetric continuous bilinear form `Q` of Fredholm
type on a real Hilbertable Banach space `E`, the `Q`-non-degenerate subspaces form a dense subset
of `CodimGrassmannian E k`. -/
theorem dense_setOf_disjoint_orthogonal {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (hQ_symm : Q.toBilinForm.IsSymm) (hQ_fred : Q.IsFredholm)
    (hQ_nd : Q.ker = ⊥) (k : ℕ) :
    Dense {W : CodimGrassmannian E k | Disjoint W.1 (Q.toBilinForm.orthogonal W.1)} := by
  have : CompleteSpace E := completeSpace_of_isHilbertable
  let e := IsHilbertable.modelEquiv ℝ E
  let M := HilbertableModel ℝ E
  let Q' : M →L[ℝ] M →L[ℝ] ℝ := Q.congrBilin e.symm
  have hQ'_symm : Q'.toBilinForm.IsSymm := (isSymm_toBilinForm_congrBilin_iff e.symm Q).mpr hQ_symm
  have hQ'_fred : Q'.IsFredholm := (isFredholm_congrBilin_iff e.symm Q).mpr hQ_fred
  have hQ'_nd : Q'.ker = ⊥ := by rw [ker_congrBilin, hQ_nd, Submodule.comap_bot, LinearEquiv.ker]
  have hDenseDim := dense_setOf_disjoint_orthogonal_dimGrassmannian hQ'_symm hQ'_fred hQ'_nd k
  let ψ : DimGrassmannian M k ≃ₜ CodimGrassmannian E k :=
    (orthogonalHomeomorph M k).symm.trans (mapHomeomorph (k := k) e).symm
  have himg : ψ '' {U : DimGrassmannian M k | Disjoint U.1ᗮ (Q'.toBilinForm.orthogonal U.1ᗮ)} =
      {W : CodimGrassmannian E k | Disjoint W.1 (Q.toBilinForm.orthogonal W.1)} := by
    ext W; refine ⟨fun ⟨U, hU, hUW⟩ ↦ ?_, fun hW ↦ ⟨ψ.symm W, ?_, ψ.apply_symm_apply W⟩⟩
    · subst hUW; simp only [Set.mem_ofPred_eq] at hU ⊢
      have hψU : (ψ U).1 = U.1ᗮ.map (e.symm : M →ₗ[ℝ] E) := by
        have h1 : ψ U = mapHomeomorph (k := k) e.symm ((orthogonalHomeomorph M k).symm U) := by
          dsimp only [ψ, Homeomorph.trans_apply]; rw [mapHomeomorph_symm]
        rw [h1, coe_mapHomeomorph_apply, coe_orthogonalHomeomorph_symm_apply]
      rwa [hψU, disjoint_orthogonal_map_equiv_iff e.symm Q U.1ᗮ]
    · simp only [Set.mem_ofPred_eq] at hW ⊢
      have hψW : ((ψ.symm W).1)ᗮ = W.1.map (e : E →ₗ[ℝ] M) := by
        have h1 : (ψ.symm W).1 = (mapHomeomorph (k := k) e W).1ᗮ := by
          dsimp only [ψ, Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
          exact coe_orthogonalHomeomorph_apply _
        rw [h1, Submodule.orthogonal_orthogonal]; exact coe_mapHomeomorph_apply e W
      rw [hψW, disjoint_orthogonal_map_equiv_iff e Q' W.1]
      have hcongr : Q'.congrBilin e = Q := by ext x y; simp [Q']
      rwa [hcongr]
  exact himg ▸ ψ.surjective.denseRange.dense_image ψ.continuous hDenseDim

end OpenAndDenseHilbertable

/-! ### Simultaneous non-degenerate finite-codimensional subspace for two forms -/

section SimultaneousSubspace
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsHilbertable ℝ E]

private theorem orthogonal_ker_rank_and_cofg_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {q : H →L[ℝ] H →L[ℝ] ℝ} (hq_fred : q.IsFredholm) :
    FiniteDimensional ℝ q.ker ∧ q.kerᗮ.CoFG ∧
      Module.rank ℝ (H ⧸ q.kerᗮ) = (Module.finrank ℝ q.ker : Cardinal) := by
  have hK_fin : FiniteDimensional ℝ q.ker :=
    ker_rieszOp q ▸ ((isFredholm_rieszOp_iff q).mpr hq_fred).finite_ker
  have : CompleteSpace q.ker := FiniteDimensional.completeSpace ℝ q.ker
  have : CompleteSpace ↥q.kerᗮ := q.ker.isClosed_orthogonal.completeSpace_coe
  let eqv : (H ⧸ q.kerᗮ) ≃ₗ[ℝ] q.ker :=
    q.kerᗮ.quotientEquivOrthogonal.toLinearEquiv.trans
      (LinearEquiv.ofEq _ _ (Submodule.orthogonal_orthogonal (K := q.ker)))
  refine ⟨hK_fin, eqv.symm.finiteDimensional, ?_⟩
  rw [eqv.rank_eq, ← Module.finrank_eq_rank]

private theorem ker_restrictBilin_orthogonal_ker_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {q : H →L[ℝ] H →L[ℝ] ℝ}
    (hq_symm : q.toBilinForm.IsSymm) (hq_fred : q.IsFredholm) :
    (q.restrictBilin q.kerᗮ).ker = ⊥ ∧ Disjoint q.kerᗮ (q.toBilinForm.orthogonal q.kerᗮ) := by
  have : FiniteDimensional ℝ q.ker :=
    ker_rieszOp q ▸ ((isFredholm_rieszOp_iff q).mpr hq_fred).finite_ker
  have : CompleteSpace q.ker := FiniteDimensional.completeSpace ℝ q.ker
  have hker_bot : (q.restrictBilin q.kerᗮ).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    have huK : (u : H) ∈ q.ker := by
      rw [LinearMap.mem_ker, coe_coe]; ext z; rw [zero_apply]
      have hz_eq : z = (q.ker.starProjection z : H) + (z - (q.ker.starProjection z : H)) :=
        (add_sub_cancel _ _).symm
      rw [hz_eq, map_add]
      have h1 : q (u : H) (q.ker.starProjection z) = 0 := by
        rw [isSymm_toBilinForm_iff.mp hq_symm]
        have hk : (q.ker.starProjection z : H) ∈ q.ker := q.ker.starProjection_apply_mem z
        rw [LinearMap.mem_ker, coe_coe] at hk; exact DFunLike.congr_fun hk (u : H)
      have h2 : q (u : H) (z - (q.ker.starProjection z : H)) = 0 := by
        rw [LinearMap.mem_ker, coe_coe] at hu
        exact DFunLike.congr_fun hu ⟨z - (q.ker.starProjection z : H),
          Submodule.sub_starProjection_mem_orthogonal z⟩
      rw [h1, h2, add_zero]
    exact Subtype.ext (q.ker.isCompl_orthogonal.disjoint.le_bot ⟨huK, u.2⟩)
  refine ⟨hker_bot, Submodule.disjoint_def.mpr fun x hxM hxO ↦ ?_⟩
  have hx_ker : (⟨x, hxM⟩ : q.kerᗮ) ∈ (q.restrictBilin q.kerᗮ).ker := by
    rw [LinearMap.mem_ker, coe_coe]; ext m
    rw [zero_apply, restrictBilin_apply, isSymm_toBilinForm_iff.mp hq_symm]; exact hxO m.1 m.2
  rw [hker_bot, Submodule.mem_bot] at hx_ker; exact congrArg Subtype.val hx_ker

private theorem exists_isClosed_cofg_disjoint_orthogonal_pair_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {qa₁ qb₁ : H →L[ℝ] H →L[ℝ] ℝ}
    (hqa₁_symm : qa₁.toBilinForm.IsSymm) (hqa₁_fred : qa₁.IsFredholm)
    (hqb₁_symm : qb₁.toBilinForm.IsSymm) (hqb₁_fred : qb₁.IsFredholm) :
    ∃ W_H : Submodule ℝ H, IsClosed (W_H : Set H) ∧ W_H.CoFG ∧
      Disjoint W_H (qa₁.toBilinForm.orthogonal W_H) ∧
      Disjoint W_H (qb₁.toBilinForm.orthogonal W_H) := by
  obtain ⟨_, hW'_cofg, _⟩ := orthogonal_ker_rank_and_cofg_hilbert hqa₁_fred
  obtain ⟨hqa₂_ker, _⟩ := ker_restrictBilin_orthogonal_ker_hilbert hqa₁_symm hqa₁_fred
  set W' : Submodule ℝ H := qa₁.kerᗮ
  have hW'_closed : IsClosed (W' : Set H) := qa₁.ker.isClosed_orthogonal
  have : CompleteSpace W' := hW'_closed.completeSpace_coe
  have : W'.CoFG := hW'_cofg
  let qa₂ : W' →L[ℝ] W' →L[ℝ] ℝ := qa₁.restrictBilin W'
  let qb₂ : W' →L[ℝ] W' →L[ℝ] ℝ := qb₁.restrictBilin W'
  have hqa₂_symm : qa₂.toBilinForm.IsSymm := isSymm_toBilinForm_restrictBilin hqa₁_symm W'
  have hqa₂_fred : qa₂.IsFredholm := hqa₁_fred.restrictBilin hW'_closed
  have hqb₂_symm : qb₂.toBilinForm.IsSymm := isSymm_toBilinForm_restrictBilin hqb₁_symm W'
  have hqb₂_fred : qb₂.IsFredholm := hqb₁_fred.restrictBilin hW'_closed
  obtain ⟨_, _, hW''_rank⟩ := orthogonal_ker_rank_and_cofg_hilbert hqb₂_fred
  obtain ⟨_, hW''_disj_b⟩ := ker_restrictBilin_orthogonal_ker_hilbert hqb₂_symm hqb₂_fred
  set k : ℕ := Module.finrank ℝ qb₂.ker
  let W'' : CodimGrassmannian W' k := ⟨qb₂.kerᗮ, qb₂.ker.isClosed_orthogonal, hW''_rank⟩
  have hOpen_b := isOpen_setOf_disjoint_orthogonal hqb₂_symm hqb₂_fred k
  have hDense_a :=
    dense_setOf_disjoint_orthogonal hqa₂_symm hqa₂_fred hqa₂_ker k
  obtain ⟨Z₀, hZ₀_b, hZ₀_a⟩ := hDense_a.inter_open_nonempty _ hOpen_b ⟨W'', hW''_disj_b⟩
  refine ⟨Z₀.1.map W'.subtype, ?_,
    cofg_map_subtype hW'_cofg (CodimGrassmannian.instFiniteDimensionalQuotient Z₀),
    (disjoint_orthogonal_map_subtype_iff qa₁ W' Z₀.1).mpr hZ₀_a,
    (disjoint_orthogonal_map_subtype_iff qb₁ W' Z₀.1).mpr hZ₀_b⟩
  rw [Submodule.map_coe]; exact hW'_closed.isClosedEmbedding_subtypeVal.isClosedMap _ Z₀.2.1

/-- Given a closed finite-codimensional subspace `V` of a real Hilbertable Banach space `E` and two
symmetric continuous bilinear forms `Q_a, Q_b` of Fredholm type on `E`, there exists a closed
finite-codimensional subspace `W ≤ V` of `E` that is simultaneously non-degenerate with respect to
both `Q_a` and `Q_b`. -/
theorem exists_le_isClosed_cofg_disjoint_orthogonal_pair
    {V : Submodule ℝ E} (hV_closed : IsClosed (V : Set E)) (hV_cofg : V.CoFG)
    {Q_a Q_b : E →L[ℝ] E →L[ℝ] ℝ}
    (hQa_symm : Q_a.toBilinForm.IsSymm) (hQa_fred : Q_a.IsFredholm)
    (hQb_symm : Q_b.toBilinForm.IsSymm) (hQb_fred : Q_b.IsFredholm) :
    ∃ W : Submodule ℝ E, W ≤ V ∧ IsClosed (W : Set E) ∧ W.CoFG ∧
      Disjoint W (Q_a.toBilinForm.orthogonal W) ∧
      Disjoint W (Q_b.toBilinForm.orthogonal W) := by
  have : V.CoFG := hV_cofg
  have : IsHilbertable ℝ V := IsHilbertable.submodule hV_closed
  let HV := HilbertableModel ℝ V
  let eV : HV ≃L[ℝ] V := (IsHilbertable.modelEquiv ℝ V).symm
  let qa₁ : HV →L[ℝ] HV →L[ℝ] ℝ := (Q_a.restrictBilin V).congrBilin eV
  let qb₁ : HV →L[ℝ] HV →L[ℝ] ℝ := (Q_b.restrictBilin V).congrBilin eV
  have hqa₁_symm : qa₁.toBilinForm.IsSymm :=
    (isSymm_toBilinForm_congrBilin_iff eV _).mpr (isSymm_toBilinForm_restrictBilin hQa_symm V)
  have hqa₁_fred : qa₁.IsFredholm :=
    (isFredholm_congrBilin_iff eV _).mpr (hQa_fred.restrictBilin hV_closed)
  have hqb₁_symm : qb₁.toBilinForm.IsSymm :=
    (isSymm_toBilinForm_congrBilin_iff eV _).mpr (isSymm_toBilinForm_restrictBilin hQb_symm V)
  have hqb₁_fred : qb₁.IsFredholm :=
    (isFredholm_congrBilin_iff eV _).mpr (hQb_fred.restrictBilin hV_closed)
  obtain ⟨W_HV, hW_HV_closed, hW_HV_cofg, hW_HV_a, hW_HV_b⟩ :=
    exists_isClosed_cofg_disjoint_orthogonal_pair_hilbert hqa₁_symm hqa₁_fred hqb₁_symm hqb₁_fred
  set W_V : Submodule ℝ V := W_HV.map (eV : HV →ₗ[ℝ] V)
  set W : Submodule ℝ E := W_V.map V.subtype
  have hW_V_closed : IsClosed (W_V : Set V) := by
    rw [Submodule.map_coe]; exact eV.toHomeomorph.isClosed_image.mpr hW_HV_closed
  have hW_closed : IsClosed (W : Set E) := by
    rw [Submodule.map_coe]; exact hV_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hW_V_closed
  have hW_V_cofg : W_V.CoFG := by
    let _ : Module.Finite ℝ (HV ⧸ W_HV) := hW_HV_cofg
    exact (Submodule.Quotient.equiv W_HV W_V eV.toLinearEquiv rfl).finiteDimensional
  have hW_cofg : W.CoFG := cofg_map_subtype hV_cofg hW_V_cofg
  have hW_disj_a : Disjoint W (Q_a.toBilinForm.orthogonal W) := by
    rwa [disjoint_orthogonal_map_subtype_iff Q_a V W_V,
      disjoint_orthogonal_map_equiv_iff eV (Q_a.restrictBilin V) W_HV]
  have hW_disj_b : Disjoint W (Q_b.toBilinForm.orthogonal W) := by
    rwa [disjoint_orthogonal_map_subtype_iff Q_b V W_V,
      disjoint_orthogonal_map_equiv_iff eV (Q_b.restrictBilin V) W_HV]
  exact ⟨W, Submodule.map_subtype_le V W_V, hW_closed, hW_cofg, hW_disj_a, hW_disj_b⟩

end SimultaneousSubspace

end Papers.arxiv_2410_06930

end
