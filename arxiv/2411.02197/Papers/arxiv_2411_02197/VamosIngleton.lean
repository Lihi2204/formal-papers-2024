module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Balázs Maga, Tamás Schwarcz, "Matroid products via submodular
   coupling", arXiv:2411.02197, https://arxiv.org/abs/2411.02197, DOI:
   https://doi.org/10.19086/aic.2026.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Representable
public import Papers.arxiv_2411_02197.TensorIngleton

import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Linear Matroid Tensor Products, the Vámos Matroid, and Ingleton's Inequality

This module formalizes the linear-matroid representability bridge and the Vámos matroid
non-existence corollaries from Section 3.3.3 (`\label{sec:ingleton}`) of Kristóf Bérczi,
Boglárka Gehér, András Imolay, László Lovász, Balázs Maga, and Tamás Schwarcz, *Matroid Products
via Submodular Coupling* (`arXiv:2411.02197v3`), under standard Lean axioms.

## Main declarations

* `isSubmodular_of_submodular_tensorProduct_u23Rank`,
  `satisfiesDisjointIngleton_of_submodular_tensorProduct_iso_unif_two_three`,
  `satisfiesIngleton_of_polymatroid_tensorProduct_iso_unif_two_three`,
  `satisfiesDisjointIngleton_of_submodular_tensorProduct_isIso_unif_two_three`,
  `satisfiesIngleton_of_polymatroid_tensorProduct_isIso_unif_two_three`: polymorphic
  $U_{2,3}$-isomorphism versions of Ingleton's inequality for submodular and polymatroid tensor
  products.
* `isPolymatroidSetFn_rk`, `IsMatroidTensorProduct.isTensorProduct_rk`: set-function polymatroid
  and tensor-product properties of real-valued matroid rank functions.
* `isRepresentableOver_unif_two_three`, `exists_isMatroidTensorProduct_of_isRepresentableOver`,
  `satisfiesIngleton_rk_of_isRepresentableOver`: linear representability of $U_{2,3}$ over every
  division ring, existence of $K$-representable matroid tensor products of finite
  $K$-representable matroids over a field $K$, and Ingleton's inequality for finite
  $K$-representable matroids.
* `vamosBlock`, `vamosNonBases`, `vamosRk`, `isMatroidRankOn_vamosRk`, `vamosMatroid`,
  `vamosMatroid_isBase_iff`: the 8-element, rank-4 Vámos matroid and its base characterization.
* `not_satisfiesDisjointIngleton_vamosMatroid`, `not_satisfiesIngleton_vamosMatroid`,
  `not_exists_submodular_tensorProduct_vamos_unif_two_three`,
  `not_exists_polymatroid_tensorProduct_vamos_unif_two_three`,
  `not_exists_matroidTensorProduct_vamos_unif_two_three`, `not_isRepresentableOver_vamosMatroid`:
  failure of disjoint Ingleton on the four canonical 2-element blocks of the Vámos matroid and
  consequent non-existence of a submodular or matroid tensor product with $U_{2,3}$ as well as
  non-representability over every field.

## Source correspondence

In `coupling_aic.tex` (`arXiv:2411.02197v3`):
* Theorem 3.16 polymorphic $U_{2,3}$ versions (`\label{thm:tensor_ingleton}`):
  `satisfiesDisjointIngleton_of_submodular_tensorProduct_iso_unif_two_three`,
  `satisfiesIngleton_of_polymatroid_tensorProduct_iso_unif_two_three`.
* Section 3.3.3 linear matroids and Ingleton's inequality:
  `isRepresentableOver_unif_two_three`, `exists_isMatroidTensorProduct_of_isRepresentableOver`,
  `satisfiesIngleton_rk_of_isRepresentableOver`.
* Vámos matroid and Corollary 3.17: `vamosMatroid`, `vamosMatroid_isBase_iff`,
  `not_satisfiesDisjointIngleton_vamosMatroid`,
  `not_exists_submodular_tensorProduct_vamos_unif_two_three`,
  `not_exists_matroidTensorProduct_vamos_unif_two_three`, `not_isRepresentableOver_vamosMatroid`.
-/

public section

namespace Papers.arxiv_2411_02197

open Set Function
open scoped Matroid TensorProduct

/-! ### 1. Polymorphic $U_{2,3}$ Extensions and Linearly Representable Matroids -/

section LinearMatroids

/-- If `φ₁` admits a submodular tensor product with `u23Rank`, then `φ₁` is automatically
submodular. -/
lemma isSubmodular_of_submodular_tensorProduct_u23Rank {S₁ : Type*} {φ₁ : Set S₁ → ℝ}
    (h : ∃ φ : Set (S₁ × Fin 3) → ℝ, TauCeti.IsSubmodular φ ∧ IsTensorProduct φ φ₁ u23Rank) :
    TauCeti.IsSubmodular φ₁ := by
  obtain ⟨φ, hsub, htp⟩ := h
  rw [TauCeti.isSubmodular_def] at hsub ⊢; rw [isTensorProduct_iff] at htp
  have hu23 : u23Rank univ = 2 := by
    rw [u23Rank_apply, Matroid.unif_rk_eq, show (univ : Set (Fin 3)).ncard = 3 by simp]; norm_num
  intro X Y
  have hXY := hsub (X ×ˢ univ) (Y ×ˢ univ)
  have hu : (X ×ˢ (univ : Set (Fin 3))) ∪ (Y ×ˢ univ) = (X ∪ Y) ×ˢ univ := by ext ⟨x, j⟩; simp
  have hi : (X ×ˢ (univ : Set (Fin 3))) ∩ (Y ×ˢ univ) = (X ∩ Y) ×ˢ univ := by ext ⟨x, j⟩; simp
  rw [hu, hi, htp (X ∪ Y) univ, htp (X ∩ Y) univ, htp X univ, htp Y univ, hu23] at hXY
  linarith

private lemma iso_unif_pullback_tensorProduct {S₁ S₂ : Type*} {M₂ : Matroid S₂}
    (e : M₂.Iso (Matroid.unif 2 3)) {φ : Set (S₁ × S₂) → ℝ} {φ₁ : Set S₁ → ℝ}
    (htp : IsTensorProduct φ φ₁ (fun Y ↦ (M₂.rk Y : ℝ))) :
    ∃ f : Fin 3 → S₂, Injective f ∧
      IsTensorProduct (fun Z ↦ φ (Prod.map id f '' Z)) φ₁ u23Rank := by
  rw [isTensorProduct_iff] at htp
  let f : Fin 3 → S₂ := fun j ↦ (e.symm.toEquiv ⟨j, mem_univ j⟩).1
  have hf_inj : Injective f := fun i j hij ↦
    congr_arg Subtype.val (e.symm.toEquiv.injective (Subtype.ext hij))
  refine ⟨f, hf_inj, isTensorProduct_iff.mpr fun X₁ X₂ ↦ ?_⟩
  have himg_prod : Prod.map id f '' (X₁ ×ˢ X₂) = X₁ ×ˢ (f '' X₂) := by
    simpa [image_id] using Set.prodMap_image_prod id f X₁ X₂
  have himg_eq : f '' X₂ = e.symm.image X₂ := by ext y; simp [Matroid.Iso.image_def, f]
  rw [himg_prod, htp X₁ (f '' X₂), himg_eq, e.symm.rk_image (subset_univ X₂), u23Rank_apply]

/-- Polymorphic disjoint Ingleton's inequality for a set function `φ₁` admitting a submodular
tensor product with the rank function of any matroid `M₂` isomorphic to `Matroid.unif 2 3`. -/
theorem satisfiesDisjointIngleton_of_submodular_tensorProduct_iso_unif_two_three
    {S₁ S₂ : Type*} {φ₁ : Set S₁ → ℝ} {M₂ : Matroid S₂} (e : M₂.Iso (Matroid.unif 2 3))
    (h : ∃ φ : Set (S₁ × S₂) → ℝ,
      TauCeti.IsSubmodular φ ∧ IsTensorProduct φ φ₁ (fun Y ↦ (M₂.rk Y : ℝ))) :
    SatisfiesDisjointIngleton φ₁ := by
  obtain ⟨φ, hsub, htp⟩ := h
  obtain ⟨f, hf_inj, htp'⟩ := iso_unif_pullback_tensorProduct e htp
  refine satisfiesDisjointIngleton_of_submodular_tensorProduct_u23Rank
    ⟨fun Z ↦ φ (Prod.map id f '' Z), ?_, htp'⟩
  rw [TauCeti.isSubmodular_def] at hsub ⊢; intro X Y
  rw [image_union, image_inter (injective_id.prodMap hf_inj)]; exact hsub _ _

/-- Polymorphic full Ingleton's inequality for a set function `φ₁` admitting a polymatroid tensor
product with the rank function of any matroid `M₂` isomorphic to `Matroid.unif 2 3`. -/
theorem satisfiesIngleton_of_polymatroid_tensorProduct_iso_unif_two_three
    {S₁ S₂ : Type*} {φ₁ : Set S₁ → ℝ} {M₂ : Matroid S₂} (e : M₂.Iso (Matroid.unif 2 3))
    (h : ∃ φ : Set (S₁ × S₂) → ℝ,
      IsPolymatroidSetFn φ ∧ IsTensorProduct φ φ₁ (fun Y ↦ (M₂.rk Y : ℝ))) :
    SatisfiesIngleton φ₁ := by
  obtain ⟨φ, hpoly, htp⟩ := h
  obtain ⟨h0, hmono, hsub⟩ := isPolymatroidSetFn_iff.mp hpoly
  obtain ⟨f, hf_inj, htp'⟩ := iso_unif_pullback_tensorProduct e htp
  refine satisfiesIngleton_of_polymatroid_tensorProduct_u23Rank
    ⟨fun Z ↦ φ (Prod.map id f '' Z), ?_, htp'⟩
  rw [isPolymatroidSetFn_iff]
  refine ⟨by simpa using h0, fun X Y hXY ↦ hmono (image_mono hXY), ?_⟩
  rw [TauCeti.isSubmodular_def] at hsub ⊢; intro X Y
  rw [image_union, image_inter (injective_id.prodMap hf_inj)]; exact hsub _ _

/-- `Matroid.IsIso` version of disjoint Ingleton's inequality for submodular tensor products with
any matroid isomorphic to `Matroid.unif 2 3`. -/
theorem satisfiesDisjointIngleton_of_submodular_tensorProduct_isIso_unif_two_three
    {S₁ S₂ : Type*} {φ₁ : Set S₁ → ℝ} {M₂ : Matroid S₂} (he : M₂.IsIso (Matroid.unif 2 3))
    (h : ∃ φ : Set (S₁ × S₂) → ℝ,
      TauCeti.IsSubmodular φ ∧ IsTensorProduct φ φ₁ (fun Y ↦ (M₂.rk Y : ℝ))) :
    SatisfiesDisjointIngleton φ₁ :=
  let ⟨e⟩ := he
  satisfiesDisjointIngleton_of_submodular_tensorProduct_iso_unif_two_three e h

/-- `Matroid.IsIso` version of full Ingleton's inequality for polymatroid tensor products with any
matroid isomorphic to `Matroid.unif 2 3`. -/
theorem satisfiesIngleton_of_polymatroid_tensorProduct_isIso_unif_two_three
    {S₁ S₂ : Type*} {φ₁ : Set S₁ → ℝ} {M₂ : Matroid S₂} (he : M₂.IsIso (Matroid.unif 2 3))
    (h : ∃ φ : Set (S₁ × S₂) → ℝ,
      IsPolymatroidSetFn φ ∧ IsTensorProduct φ φ₁ (fun Y ↦ (M₂.rk Y : ℝ))) :
    SatisfiesIngleton φ₁ :=
  let ⟨e⟩ := he
  satisfiesIngleton_of_polymatroid_tensorProduct_iso_unif_two_three e h

/-- Real-valued subset rank `(fun X ↦ (M.rk X : ℝ))` of any finite-rank matroid is a polymatroid
set function. -/
lemma isPolymatroidSetFn_rk {α : Type*} (M : Matroid α) [M.RankFinite] :
    IsPolymatroidSetFn (fun X : Set α ↦ (M.rk X : ℝ)) := by
  rw [isPolymatroidSetFn_iff]
  refine ⟨by simp, fun X Y hXY ↦ Nat.cast_le.mpr (M.rk_mono hXY), ?_⟩
  rw [TauCeti.isSubmodular_def]
  intro X Y
  have h' : (M.rk (X ∩ Y) : ℝ) + (M.rk (X ∪ Y) : ℝ) ≤ (M.rk X : ℝ) + (M.rk Y : ℝ) := by
    exact_mod_cast M.rk_submod X Y
  linarith

/-- Any matroid tensor product `M` of `M₁` and `M₂` induces a set-function tensor product of their
real-valued rank functions on the full power sets. -/
lemma IsMatroidTensorProduct.isTensorProduct_rk {S₁ S₂ : Type*} {M : Matroid (S₁ × S₂)}
    {M₁ : Matroid S₁} {M₂ : Matroid S₂} (ht : IsMatroidTensorProduct M M₁ M₂) :
    IsTensorProduct (fun Z ↦ (M.rk Z : ℝ)) (fun X₁ ↦ (M₁.rk X₁ : ℝ))
      (fun X₂ ↦ (M₂.rk X₂ : ℝ)) := by
  obtain ⟨htE, ht_rk⟩ := isMatroidTensorProduct_iff.mp ht
  rw [isTensorProduct_iff]
  intro X₁ X₂
  have hinter : (X₁ ×ˢ X₂) ∩ M.E = (X₁ ∩ M₁.E) ×ˢ (X₂ ∩ M₂.E) := by
    rw [htE]; ext ⟨x, y⟩; simp; tauto
  have hrk : M.rk (X₁ ×ˢ X₂) = M₁.rk X₁ * M₂.rk X₂ := by
    rw [← M.rk_inter_ground, hinter, ht_rk (X₁ ∩ M₁.E) inter_subset_right
      (X₂ ∩ M₂.E) inter_subset_right, M₁.rk_inter_ground, M₂.rk_inter_ground]
  exact_mod_cast hrk

private def unifTwoThreeVec (K : Type*) [Zero K] [One K] : Fin 3 → Fin 2 → K
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 2, _ => 1

/-- The uniform matroid `Matroid.unif 2 3` ($U_{2,3}$) is linearly representable over every
division ring `K`. -/
theorem isRepresentableOver_unif_two_three (K : Type*) [DivisionRing K] :
    (Matroid.unif 2 3).IsRepresentableOver K := by
  let v : Fin 3 → Fin 2 → K := unifTwoThreeVec K
  refine Matroid.IsRepresentableOver.of_vectorMatroid (v := v)
    (Matroid.ext_indep rfl fun I _ ↦ ?_)
  rw [Matroid.unif_ground, Matroid.unif_indep_iff, Matroid.vectorMatroid_indep_iff,
    and_iff_right (subset_univ I)]
  have hv_ne (i : Fin 3) : v i ≠ 0 := by
    fin_cases i <;> intro h0 <;>
      [exact one_ne_zero (congr_fun h0 0); exact one_ne_zero (congr_fun h0 1);
       exact one_ne_zero (congr_fun h0 0)]
  constructor
  · intro hle
    rcases le_or_gt I.encard 1 with h1 | h2
    · rcases encard_le_one_iff_eq.mp h1 with rfl | ⟨i, rfl⟩
      · exact linearIndependent_empty_type
      · exact LinearIndepOn.singleton (hv_ne i)
    · obtain ⟨i, j, hij, rfl⟩ := encard_eq_two.mp (le_antisymm hle (Order.add_one_le_of_lt h2))
      change LinearIndepOn K v {i, j}
      rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hij)]
      refine ⟨LinearIndepOn.singleton (hv_ne j), ?_⟩
      rw [image_singleton, Submodule.mem_span_singleton]
      rintro ⟨c, hc⟩
      have h0 : c * v j 0 = v i 0 := congr_fun hc 0
      have h1 : c * v j 1 = v i 1 := congr_fun hc 1
      fin_cases j <;> fin_cases i <;> simp_all [v, unifTwoThreeVec]
  · intro hli
    by_contra hgt
    have hge3 : (3 : ℕ∞) ≤ I.encard := Order.add_one_le_of_lt (lt_of_not_ge hgt)
    have hIuniv : I = univ := Set.Finite.eq_of_subset_of_encard_le' finite_univ (subset_univ I)
      (by simpa using hge3)
    subst hIuniv
    have hli' : LinearIndepOn K v (insert (2 : Fin 3) ({0, 1} : Set (Fin 3))) := by
      have huniv_eq : insert (2 : Fin 3) ({0, 1} : Set (Fin 3)) = univ := by
        ext x; fin_cases x <;> simp
      rwa [huniv_eq]
    rw [linearIndepOn_insert (by decide : (2 : Fin 3) ∉ ({0, 1} : Set (Fin 3)))] at hli'
    refine hli'.2 ?_
    have hv2 : v 2 = v 0 + v 1 := by ext k; fin_cases k <;> simp [v, unifTwoThreeVec]
    rw [hv2]
    exact add_mem (Submodule.subset_span (mem_image_of_mem v (by simp)))
      (Submodule.subset_span (mem_image_of_mem v (by simp)))

private noncomputable def basisOfVectorMatroidIsBase {α K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {v : α → V} {E B : Set α}
    (hB : (Matroid.vectorMatroid K v E).IsBase B) :
    Module.Basis ↥B K ↥(Submodule.span K (v '' E)) := by
  let S := Submodule.span K (v '' E)
  have hBE : B ⊆ E := hB.subset_ground
  have hcl : E ⊆ (Matroid.vectorMatroid K v E).closure B := by
    simpa [Matroid.vectorMatroid_ground] using hB.closure_eq.symm.subset
  have hspan : Submodule.span K (v '' B) = S := by
    refine le_antisymm (Submodule.span_mono (image_mono hBE)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, hxE, rfl⟩
    have hmem := (Matroid.mem_vectorMatroid_closure_iff.mp (hcl hxE)).2
    rwa [inter_eq_self_of_subset_left hBE] at hmem
  let bvec : ↥B → S := fun x ↦ ⟨v x.1, Submodule.subset_span (mem_image_of_mem v (hBE x.2))⟩
  have hcomp : S.subtype ∘ bvec = fun x : ↥B ↦ v x.1 := rfl
  exact Module.Basis.mk (LinearIndependent.of_comp S.subtype (by rw [hcomp]; exact hB.indep.2))
    fun ⟨u, hu⟩ _ ↦ by
      have hmap : Submodule.map S.subtype (Submodule.span K (range bvec)) =
          Submodule.span K (v '' B) := by
        rw [LinearMap.map_span, ← image_univ, ← image_comp]
        congr 1; ext z; simp [bvec]
      obtain ⟨w, hw, hw_eq⟩ := (hmap.symm ▸ hspan.symm ▸ hu :
        u ∈ Submodule.map S.subtype (Submodule.span K (range bvec)))
      exact (Subtype.ext hw_eq : w = ⟨u, hu⟩) ▸ hw

private lemma tmul_mem_span_image_prod {S₁ S₂ K V₁ V₂ : Type*} [CommRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (v₁ : S₁ → V₁) (v₂ : S₂ → V₂) {I₁ : Set S₁} {I₂ : Set S₂} {u₁ : V₁} {u₂ : V₂}
    (hu₁ : u₁ ∈ Submodule.span K (v₁ '' I₁)) (hu₂ : u₂ ∈ Submodule.span K (v₂ '' I₂)) :
    u₁ ⊗ₜ[K] u₂ ∈
      Submodule.span K ((fun p : S₁ × S₂ ↦ v₁ p.1 ⊗ₜ[K] v₂ p.2) '' (I₁ ×ˢ I₂)) := by
  induction hu₁ using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x₁, hx₁, rfl⟩ := ha
    induction hu₂ using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨x₂, hx₂, rfl⟩ := hb
      exact Submodule.subset_span ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, rfl⟩
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add y₁ y₂ _ _ iy₁ iy₂ => rw [TensorProduct.tmul_add]; exact add_mem iy₁ iy₂
    | smul c y _ iy => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ c iy
  | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
  | add x₁ x₂ _ _ ix₁ ix₂ => rw [TensorProduct.add_tmul]; exact add_mem ix₁ ix₂
  | smul c x _ ix =>
    rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    exact Submodule.smul_mem _ c ix

/-- Any two finite matroids linearly representable over a field `K` admit a `K`-representable
matroid tensor product. -/
theorem exists_isMatroidTensorProduct_of_isRepresentableOver {S₁ S₂ K : Type*} [Field K]
    {M₁ : Matroid S₁} {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite]
    (h₁ : M₁.IsRepresentableOver K) (h₂ : M₂.IsRepresentableOver K) :
    ∃ M : Matroid (S₁ × S₂), M.IsRepresentableOver K ∧ IsMatroidTensorProduct M M₁ M₂ := by
  classical
  rw [Matroid.isRepresentableOver_def] at h₁ h₂
  obtain ⟨v₁, hv₁⟩ := h₁
  obtain ⟨v₂, hv₂⟩ := h₂
  let V₁ := Submodule.span K (v₁ '' M₁.E)
  let V₂ := Submodule.span K (v₂ '' M₂.E)
  let v₁' : S₁ → V₁ := fun a ↦
    if ha : a ∈ M₁.E then ⟨v₁ a, Submodule.subset_span (mem_image_of_mem v₁ ha)⟩ else 0
  let v₂' : S₂ → V₂ := fun b ↦
    if hb : b ∈ M₂.E then ⟨v₂ b, Submodule.subset_span (mem_image_of_mem v₂ hb)⟩ else 0
  have hv₁'_coe : ∀ {a : S₁}, a ∈ M₁.E → (v₁' a : M₁.E →₀ K) = v₁ a := fun ha ↦ by
    dsimp only [v₁']; split_ifs; rfl
  have hv₂'_coe : ∀ {b : S₂}, b ∈ M₂.E → (v₂' b : M₂.E →₀ K) = v₂ b := fun hb ↦ by
    dsimp only [v₂']; split_ifs; rfl
  let w : S₁ × S₂ → V₁ ⊗[K] V₂ := fun p ↦ v₁' p.1 ⊗ₜ[K] v₂' p.2
  let M := Matroid.vectorMatroid K w (M₁.E ×ˢ M₂.E)
  have : M.Finite := ⟨M₁.ground_finite.prod M₂.ground_finite⟩
  refine ⟨M, Matroid.vectorMatroid_isRepresentableOver K w (M₁.E ×ˢ M₂.E),
    isMatroidTensorProduct_iff.mpr ⟨rfl, ?_⟩⟩
  intro X₁ hX₁ X₂ hX₂
  obtain ⟨I₁, hI₁⟩ := M₁.exists_isBasis X₁ hX₁
  obtain ⟨I₂, hI₂⟩ := M₂.exists_isBasis X₂ hX₂
  obtain ⟨B₁, hB₁, hI₁B₁⟩ := hI₁.indep.exists_isBase_superset
  obtain ⟨B₂, hB₂, hI₂B₂⟩ := hI₂.indep.exists_isBase_superset
  let b₁ : Module.Basis ↥B₁ K V₁ := basisOfVectorMatroidIsBase (hv₁ ▸ hB₁)
  let b₂ : Module.Basis ↥B₂ K V₂ := basisOfVectorMatroidIsBase (hv₂ ▸ hB₂)
  have hb₁_apply : ∀ x : ↥B₁, b₁ x = v₁' x.1 := fun x ↦ Subtype.ext <| by
    simpa [b₁, basisOfVectorMatroidIsBase] using (hv₁'_coe (hB₁.subset_ground x.2)).symm
  have hb₂_apply : ∀ y : ↥B₂, b₂ y = v₂' y.1 := fun y ↦ Subtype.ext <| by
    simpa [b₂, basisOfVectorMatroidIsBase] using (hv₂'_coe (hB₂.subset_ground y.2)).symm
  have hBind : M.Indep (B₁ ×ˢ B₂) := by
    rw [Matroid.vectorMatroid_indep_iff]
    refine ⟨prod_mono hB₁.subset_ground hB₂.subset_ground, ?_⟩
    let g : ↥(B₁ ×ˢ B₂) → ↥B₁ × ↥B₂ := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
    have hg_inj : Injective g := fun p q hpq ↦ Subtype.ext (Prod.ext
      (congr_arg (fun z : ↥B₁ × ↥B₂ ↦ z.1.1) hpq) (congr_arg (fun z : ↥B₁ × ↥B₂ ↦ z.2.1) hpq))
    have hw_comp : (fun p : ↥(B₁ ×ˢ B₂) ↦ w p.1) = (b₁.tensorProduct b₂) ∘ g := by
      ext p; simp [g, Module.Basis.tensorProduct_apply, hb₁_apply, hb₂_apply, w]
    rw [hw_comp]
    exact (b₁.tensorProduct b₂).linearIndependent.comp g hg_inj
  have hIbasis : M.IsBasis (I₁ ×ˢ I₂) (X₁ ×ˢ X₂) := by
    refine (hBind.subset (prod_mono hI₁B₁ hI₂B₂)).isBasis_of_subset_of_subset_closure
      (prod_mono hI₁.subset hI₂.subset) ?_
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    rw [Matroid.mem_vectorMatroid_closure_iff]
    refine ⟨⟨hX₁ hx₁, hX₂ hx₂⟩, ?_⟩
    have hv₁_mem : v₁' x₁ ∈ Submodule.span K (v₁' '' I₁) := by
      have hsp₁ := (Matroid.mem_vectorMatroid_closure_iff.mp (hv₁ ▸ hI₁.subset_closure hx₁)).2
      rw [inter_eq_self_of_subset_left hI₁.indep.subset_ground] at hsp₁
      have hsub_sp : Submodule.span K (v₁ '' I₁) ≤
          Submodule.map V₁.subtype (Submodule.span K (v₁' '' I₁)) := by
        rw [Submodule.span_le]
        rintro _ ⟨z, hzI₁, rfl⟩
        exact ⟨v₁' z, Submodule.subset_span (mem_image_of_mem v₁' hzI₁),
          hv₁'_coe (hI₁.indep.subset_ground hzI₁)⟩
      obtain ⟨u, hu, hu_eq⟩ := hsub_sp hsp₁
      exact (Subtype.ext (hu_eq.trans (hv₁'_coe (hX₁ hx₁)).symm) : u = v₁' x₁) ▸ hu
    have hv₂_mem : v₂' x₂ ∈ Submodule.span K (v₂' '' I₂) := by
      have hsp₂ := (Matroid.mem_vectorMatroid_closure_iff.mp (hv₂ ▸ hI₂.subset_closure hx₂)).2
      rw [inter_eq_self_of_subset_left hI₂.indep.subset_ground] at hsp₂
      have hsub_sp : Submodule.span K (v₂ '' I₂) ≤
          Submodule.map V₂.subtype (Submodule.span K (v₂' '' I₂)) := by
        rw [Submodule.span_le]
        rintro _ ⟨z, hzI₂, rfl⟩
        exact ⟨v₂' z, Submodule.subset_span (mem_image_of_mem v₂' hzI₂),
          hv₂'_coe (hI₂.indep.subset_ground hzI₂)⟩
      obtain ⟨u, hu, hu_eq⟩ := hsub_sp hsp₂
      exact (Subtype.ext (hu_eq.trans (hv₂'_coe (hX₂ hx₂)).symm) : u = v₂' x₂) ▸ hu
    rw [inter_eq_self_of_subset_left (prod_mono hI₁.indep.subset_ground hI₂.indep.subset_ground)]
    exact tmul_mem_span_image_prod v₁' v₂' hv₁_mem hv₂_mem
  rw [hIbasis.rk_eq_ncard, hI₁.rk_eq_ncard, hI₂.rk_eq_ncard, ncard_prod]

/-- Ingleton's inequality holds for the real-valued rank function of every finite matroid linearly
representable over a field `K`. -/
theorem satisfiesIngleton_rk_of_isRepresentableOver {S₁ K : Type*} [Field K] {M₁ : Matroid S₁}
    [M₁.Finite] (h₁ : M₁.IsRepresentableOver K) :
    SatisfiesIngleton (fun X : Set S₁ ↦ (M₁.rk X : ℝ)) := by
  obtain ⟨M, -, ht⟩ := exists_isMatroidTensorProduct_of_isRepresentableOver h₁
    (isRepresentableOver_unif_two_three K)
  have : M.Finite := ht.isMatroidCoupling.finite
  exact satisfiesIngleton_of_polymatroid_tensorProduct_u23Rank
    ⟨fun Z ↦ (M.rk Z : ℝ), isPolymatroidSetFn_rk M, u23Rank_def.symm ▸ ht.isTensorProduct_rk⟩

end LinearMatroids

/-! ### 2. The Vámos Matroid and Non-Existence of Submodular Tensor Products with $U_{2,3}$ -/

section VamosMatroid

/-- The $i$-th two-element coordinate block `{(i, false), (i, true)}` of the 8-element Vámos
ground set `Fin 4 × Bool`. -/
def vamosBlock (i : Fin 4) : Set (Fin 4 × Bool) :=
  {i} ×ˢ univ

lemma vamosBlock_def (i : Fin 4) : vamosBlock i = {i} ×ˢ univ := by rfl

@[simp, grind =] lemma mem_vamosBlock_iff {i : Fin 4} {p : Fin 4 × Bool} :
    p ∈ vamosBlock i ↔ p.1 = i := by
  simp [vamosBlock_def]

/-- The five 4-element circuit-hyperplane non-bases $A \cup B$, $A \cup C$, $A \cup D$,
$B \cup C$, and $B \cup D$ of the Vámos matroid. -/
def vamosNonBases : Set (Set (Fin 4 × Bool)) :=
  { vamosBlock 0 ∪ vamosBlock 1,
    vamosBlock 0 ∪ vamosBlock 2,
    vamosBlock 0 ∪ vamosBlock 3,
    vamosBlock 1 ∪ vamosBlock 2,
    vamosBlock 1 ∪ vamosBlock 3 }

lemma vamosNonBases_def :
    vamosNonBases =
      { vamosBlock 0 ∪ vamosBlock 1,
        vamosBlock 0 ∪ vamosBlock 2,
        vamosBlock 0 ∪ vamosBlock 3,
        vamosBlock 1 ∪ vamosBlock 2,
        vamosBlock 1 ∪ vamosBlock 3 } := by rfl

/-- Natural-number subset-rank function of the Vámos matroid on `Fin 4 × Bool`. -/
noncomputable def vamosRk (X : Set (Fin 4 × Bool)) : ℕ :=
  if X.ncard ≤ 3 then X.ncard else @ite ℕ (X ∈ vamosNonBases) (Classical.propDecidable _) 3 4

lemma vamosRk_def (X : Set (Fin 4 × Bool)) :
    vamosRk X = if X.ncard ≤ 3 then X.ncard
      else @ite ℕ (X ∈ vamosNonBases) (Classical.propDecidable _) 3 4 := by rfl

private lemma ncard_vamosBlock (i : Fin 4) : (vamosBlock i).ncard = 2 := by
  rw [vamosBlock_def, ncard_prod, ncard_singleton]; simp

private lemma disjoint_vamosBlock {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (vamosBlock i) (vamosBlock j) := by
  rw [Set.disjoint_left]
  intro p hpi hpj
  exact hij ((mem_vamosBlock_iff.mp hpi).symm.trans (mem_vamosBlock_iff.mp hpj))

private lemma ncard_union_vamosBlock {i j : Fin 4} (hij : i ≠ j) :
    (vamosBlock i ∪ vamosBlock j).ncard = 4 := by
  rw [ncard_union_eq (disjoint_vamosBlock hij) (toFinite _) (toFinite _),
    ncard_vamosBlock, ncard_vamosBlock]

private lemma mem_vamosNonBases_pairs {H : Set (Fin 4 × Bool)} (hH : H ∈ vamosNonBases) :
    ∃ i j : Fin 4, i < j ∧ H = vamosBlock i ∪ vamosBlock j := by
  rw [vamosNonBases_def] at hH
  rcases hH with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 1, by decide, rfl⟩
  · exact ⟨0, 2, by decide, rfl⟩
  · exact ⟨0, 3, by decide, rfl⟩
  · exact ⟨1, 2, by decide, rfl⟩
  · exact ⟨1, 3, by decide, rfl⟩

private lemma ncard_eq_four_of_mem_vamosNonBases {H : Set (Fin 4 × Bool)}
    (hH : H ∈ vamosNonBases) : H.ncard = 4 := by
  obtain ⟨i, j, hij, rfl⟩ := mem_vamosNonBases_pairs hH
  exact ncard_union_vamosBlock (ne_of_lt hij)

private lemma ncard_inter_le_two_of_vamosNonBases {H₁ H₂ : Set (Fin 4 × Bool)}
    (h₁ : H₁ ∈ vamosNonBases) (h₂ : H₂ ∈ vamosNonBases) (hne : H₁ ≠ H₂) :
    (H₁ ∩ H₂).ncard ≤ 2 := by
  obtain ⟨i₁, j₁, hij₁, rfl⟩ := mem_vamosNonBases_pairs h₁
  obtain ⟨i₂, j₂, hij₂, rfl⟩ := mem_vamosNonBases_pairs h₂
  by_cases hi₁ : i₁ = i₂ ∨ i₁ = j₂
  · have hj₁ : ¬ (j₁ = i₂ ∨ j₁ = j₂) := by
      intro hj; apply hne
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp_all [union_comm]
    have hsub : (vamosBlock i₁ ∪ vamosBlock j₁) ∩ (vamosBlock i₂ ∪ vamosBlock j₂) ⊆
        vamosBlock i₁ := by
      intro p ⟨hp₁, hp₂⟩
      simp only [mem_union, mem_vamosBlock_iff] at hp₁ hp₂ ⊢
      rcases hp₁ with h | h
      · exact h
      · exact (hj₁ (h ▸ hp₂)).elim
    exact (ncard_le_ncard hsub (toFinite _)).trans_eq (ncard_vamosBlock i₁)
  · have hsub : (vamosBlock i₁ ∪ vamosBlock j₁) ∩ (vamosBlock i₂ ∪ vamosBlock j₂) ⊆
        vamosBlock j₁ := by
      intro p ⟨hp₁, hp₂⟩
      simp only [mem_union, mem_vamosBlock_iff] at hp₁ hp₂ ⊢
      rcases hp₁ with h | h
      · exact (hi₁ (h ▸ hp₂)).elim
      · exact h
    exact (ncard_le_ncard hsub (toFinite _)).trans_eq (ncard_vamosBlock j₁)

private lemma vamosRk_eq_of_le_three {X : Set (Fin 4 × Bool)} (h : X.ncard ≤ 3) :
    vamosRk X = X.ncard := by
  classical rw [vamosRk_def]; split_ifs; rfl

private lemma vamosRk_eq_three_of_mem {X : Set (Fin 4 × Bool)} (h : X ∈ vamosNonBases) :
    vamosRk X = 3 := by
  classical
  have hc := ncard_eq_four_of_mem_vamosNonBases h
  rw [vamosRk_def]; split_ifs <;> omega

private lemma vamosRk_eq_four_of_gt_three_notMem {X : Set (Fin 4 × Bool)} (h3 : 3 < X.ncard)
    (h : X ∉ vamosNonBases) : vamosRk X = 4 := by
  classical rw [vamosRk_def]; split_ifs <;> omega

private lemma vamosRk_le_four (X : Set (Fin 4 × Bool)) : vamosRk X ≤ 4 := by
  classical rw [vamosRk_def]; split_ifs <;> omega

private lemma vamosRk_le_ncard (X : Set (Fin 4 × Bool)) : vamosRk X ≤ X.ncard := by
  classical rw [vamosRk_def]; split_ifs <;> omega

private lemma three_le_vamosRk_of_gt_three {X : Set (Fin 4 × Bool)} (h : 3 < X.ncard) :
    3 ≤ vamosRk X := by
  classical rw [vamosRk_def]; split_ifs <;> omega

/-- `vamosRk` satisfies the finite matroid rank axioms on `Set.univ : Set (Fin 4 × Bool)`. -/
theorem isMatroidRankOn_vamosRk : Matroid.IsMatroidRankOn univ vamosRk := by
  rw [Matroid.isMatroidRankOn_def]
  refine ⟨by simp [vamosRk_def], ?_, ?_⟩
  · intro X _ e _
    by_cases heX : e ∈ X
    · rw [insert_eq_of_mem heX]; exact ⟨le_rfl, Nat.le_succ _⟩
    have hcard : (insert e X).ncard = X.ncard + 1 := ncard_insert_of_notMem heX (toFinite X)
    by_cases hk2 : X.ncard ≤ 2
    · have h1 := vamosRk_eq_of_le_three (by omega : X.ncard ≤ 3)
      have h2 := vamosRk_eq_of_le_three (by omega : (insert e X).ncard ≤ 3)
      omega
    · by_cases hk3 : X.ncard = 3
      · have h1 := vamosRk_eq_of_le_three (by omega : X.ncard ≤ 3)
        have h2 := three_le_vamosRk_of_gt_three (by omega : 3 < (insert e X).ncard)
        have h3 := vamosRk_le_four (insert e X)
        omega
      · have hnot_mem : insert e X ∉ vamosNonBases := fun hm ↦ by
          have hc := ncard_eq_four_of_mem_vamosNonBases hm; omega
        have h2 := vamosRk_eq_four_of_gt_three_notMem (by omega) hnot_mem
        have h1 := three_le_vamosRk_of_gt_three (by omega : 3 < X.ncard)
        have h3 := vamosRk_le_four X
        omega
  · intro X _ Y _
    by_cases hXY : X ⊆ Y
    · rw [inter_eq_self_of_subset_left hXY, union_eq_self_of_subset_left hXY]
    by_cases hYX : Y ⊆ X
    · rw [inter_eq_self_of_subset_right hYX, union_eq_self_of_subset_right hYX, add_comm]
    have hltX : (X ∩ Y).ncard < X.ncard :=
      ncard_lt_ncard (inter_subset_left.ssubset_of_ne fun h ↦ hXY (h ▸ inter_subset_right))
        (toFinite X)
    have hltY : (X ∩ Y).ncard < Y.ncard :=
      ncard_lt_ncard (inter_subset_right.ssubset_of_ne fun h ↦ hYX (h ▸ inter_subset_left))
        (toFinite Y)
    have hmod : (X ∪ Y).ncard + (X ∩ Y).ncard = X.ncard + Y.ncard :=
      ncard_union_add_ncard_inter X Y (toFinite X) (toFinite Y)
    have hu4 := vamosRk_le_four (X ∪ Y)
    have hi4 := vamosRk_le_four (X ∩ Y)
    have hi_le := vamosRk_le_ncard (X ∩ Y)
    have hu_le := vamosRk_le_ncard (X ∪ Y)
    by_cases hX3 : X.ncard ≤ 3
    · have hrX := vamosRk_eq_of_le_three hX3
      by_cases hY3 : Y.ncard ≤ 3
      · have hrY := vamosRk_eq_of_le_three hY3; omega
      · have hrY := three_le_vamosRk_of_gt_three (by omega : 3 < Y.ncard); omega
    · by_cases hY3 : Y.ncard ≤ 3
      · have hrY := vamosRk_eq_of_le_three hY3
        have hrX := three_le_vamosRk_of_gt_three (by omega : 3 < X.ncard); omega
      · by_cases hXm : X ∈ vamosNonBases
        · have hcX := ncard_eq_four_of_mem_vamosNonBases hXm
          have hrX := vamosRk_eq_three_of_mem hXm
          by_cases hYm : Y ∈ vamosNonBases
          · have hrY := vamosRk_eq_three_of_mem hYm
            have hi2 := ncard_inter_le_two_of_vamosNonBases hXm hYm (fun h ↦ hXY h.subset)
            omega
          · have hrY := vamosRk_eq_four_of_gt_three_notMem (by omega) hYm; omega
        · have hrX := vamosRk_eq_four_of_gt_three_notMem (by omega) hXm
          by_cases hYm : Y ∈ vamosNonBases
          · have hcY := ncard_eq_four_of_mem_vamosNonBases hYm
            have hrY := vamosRk_eq_three_of_mem hYm; omega
          · have hrY := vamosRk_eq_four_of_gt_three_notMem (by omega) hYm; omega

/-- The 8-element, rank-4 **Vámos matroid** on ground set `Set.univ : Set (Fin 4 × Bool)`. -/
noncomputable def vamosMatroid : Matroid (Fin 4 × Bool) :=
  Matroid.ofSubmodularRank finite_univ vamosRk isMatroidRankOn_vamosRk

/-- The ground set of `vamosMatroid` is `Set.univ`. -/
@[simp] theorem vamosMatroid_ground : vamosMatroid.E = univ :=
  Matroid.ofSubmodularRank_ground finite_univ vamosRk isMatroidRankOn_vamosRk

/-- `vamosMatroid` is a finite matroid. -/
instance instFiniteVamosMatroid : vamosMatroid.Finite :=
  ⟨by rw [vamosMatroid_ground]; exact finite_univ⟩

/-- The subset rank of `vamosMatroid` equals `vamosRk` on all subsets of `Fin 4 × Bool`. -/
@[simp] theorem vamosMatroid_rk_eq (X : Set (Fin 4 × Bool)) : vamosMatroid.rk X = vamosRk X :=
  Matroid.ofSubmodularRank_rk_eq (subset_univ X)

/-- The ambient rank of `vamosMatroid` is `4`. -/
@[simp] theorem vamosMatroid_rank : vamosMatroid.rank = 4 := by
  have hcard : (univ : Set (Fin 4 × Bool)).ncard = 8 := by simp
  have hnot_mem : (univ : Set (Fin 4 × Bool)) ∉ vamosNonBases := fun hm ↦ by
    have hc := ncard_eq_four_of_mem_vamosNonBases hm; omega
  rw [← Matroid.rk_ground, vamosMatroid_ground, vamosMatroid_rk_eq]
  exact vamosRk_eq_four_of_gt_three_notMem (by omega) hnot_mem

/-- Base characterization of `vamosMatroid`: a subset `B` of `Fin 4 × Bool` is a base of the Vámos
matroid if and only if `B` has cardinality `4` and is none of the five dependent unions
$A \cup B, A \cup C, A \cup D, B \cup C, B \cup D$. -/
theorem vamosMatroid_isBase_iff {B : Set (Fin 4 × Bool)} :
    vamosMatroid.IsBase B ↔ B.ncard = 4 ∧ B ∉ vamosNonBases := by
  constructor
  · intro hB
    have hcard : B.ncard = 4 := by rw [hB.ncard_eq_rank, vamosMatroid_rank]
    have hrk : vamosRk B = 4 := by rw [← vamosMatroid_rk_eq, hB.indep.rk_eq_ncard, hcard]
    refine ⟨hcard, fun hm ↦ ?_⟩
    have hr3 := vamosRk_eq_three_of_mem hm; omega
  · rintro ⟨hcard, hnot_mem⟩
    have hind : vamosMatroid.Indep B := by
      rw [vamosMatroid, Matroid.ofSubmodularRank_indep_iff, and_iff_right (subset_univ B),
        vamosRk_eq_four_of_gt_three_notMem (by omega) hnot_mem, hcard]
    obtain ⟨B', hB', hBB'⟩ := hind.exists_isBase_superset
    have hcard' : B'.ncard = 4 := by rw [hB'.ncard_eq_rank, vamosMatroid_rank]
    exact (eq_of_subset_of_ncard_le hBB' (by omega) (toFinite B')) ▸ hB'

/-- The rank function of the Vámos matroid violates Ingleton's inequality on the four pairwise
disjoint 2-element blocks $A, B, C, D$ ($16 \not\le 15$). -/
theorem not_satisfiesDisjointIngleton_vamosMatroid :
    ¬ SatisfiesDisjointIngleton (fun X : Set (Fin 4 × Bool) ↦ (vamosMatroid.rk X : ℝ)) := by
  rw [satisfiesDisjointIngleton_iff]
  intro h
  have hineq := h (vamosBlock 0) (vamosBlock 1) (vamosBlock 2) (vamosBlock 3)
    (disjoint_vamosBlock (by decide)) (disjoint_vamosBlock (by decide))
    (disjoint_vamosBlock (by decide)) (disjoint_vamosBlock (by decide))
    (disjoint_vamosBlock (by decide)) (disjoint_vamosBlock (by decide))
  simp only [vamosMatroid_rk_eq] at hineq
  have hrA : vamosRk (vamosBlock 0) = 2 := by
    rw [vamosRk_eq_of_le_three (by rw [ncard_vamosBlock]; omega), ncard_vamosBlock]
  have hrB : vamosRk (vamosBlock 1) = 2 := by
    rw [vamosRk_eq_of_le_three (by rw [ncard_vamosBlock]; omega), ncard_vamosBlock]
  have hrAB : vamosRk (vamosBlock 0 ∪ vamosBlock 1) = 3 :=
    vamosRk_eq_three_of_mem (by simp [vamosNonBases_def])
  have hrAC : vamosRk (vamosBlock 0 ∪ vamosBlock 2) = 3 :=
    vamosRk_eq_three_of_mem (by simp [vamosNonBases_def])
  have hrAD : vamosRk (vamosBlock 0 ∪ vamosBlock 3) = 3 :=
    vamosRk_eq_three_of_mem (by simp [vamosNonBases_def])
  have hrBC : vamosRk (vamosBlock 1 ∪ vamosBlock 2) = 3 :=
    vamosRk_eq_three_of_mem (by simp [vamosNonBases_def])
  have hrBD : vamosRk (vamosBlock 1 ∪ vamosBlock 3) = 3 :=
    vamosRk_eq_three_of_mem (by simp [vamosNonBases_def])
  have hCD_not_mem : vamosBlock 2 ∪ vamosBlock 3 ∉ vamosNonBases := by
    rw [vamosNonBases_def]
    rintro (h | h | h | h | h) <;>
      [have hm : ((0 : Fin 4), false) ∈ vamosBlock 2 ∪ vamosBlock 3 := h ▸ Or.inl (by simp);
       have hm : ((0 : Fin 4), false) ∈ vamosBlock 2 ∪ vamosBlock 3 := h ▸ Or.inl (by simp);
       have hm : ((0 : Fin 4), false) ∈ vamosBlock 2 ∪ vamosBlock 3 := h ▸ Or.inl (by simp);
       have hm : ((1 : Fin 4), false) ∈ vamosBlock 2 ∪ vamosBlock 3 := h ▸ Or.inl (by simp);
       have hm : ((1 : Fin 4), false) ∈ vamosBlock 2 ∪ vamosBlock 3 := h ▸ Or.inl (by simp)] <;>
      simp at hm
  have hrCD : vamosRk (vamosBlock 2 ∪ vamosBlock 3) = 4 :=
    vamosRk_eq_four_of_gt_three_notMem
      (by rw [ncard_union_vamosBlock (by decide)]; omega) hCD_not_mem
  have hncard_ABC : (vamosBlock 0 ∪ vamosBlock 1 ∪ vamosBlock 2).ncard = 6 := by
    have hdj := (disjoint_vamosBlock (i := 0) (j := 2) (by decide)).union_left
      (disjoint_vamosBlock (i := 1) (j := 2) (by decide))
    rw [ncard_union_eq hdj (toFinite _) (toFinite _), ncard_union_vamosBlock (by decide),
      ncard_vamosBlock]
  have hrABC : vamosRk (vamosBlock 0 ∪ vamosBlock 1 ∪ vamosBlock 2) = 4 :=
    vamosRk_eq_four_of_gt_three_notMem (by omega) fun hm ↦ by
      have hc := ncard_eq_four_of_mem_vamosNonBases hm; omega
  have hncard_ABD : (vamosBlock 0 ∪ vamosBlock 1 ∪ vamosBlock 3).ncard = 6 := by
    have hdj := (disjoint_vamosBlock (i := 0) (j := 3) (by decide)).union_left
      (disjoint_vamosBlock (i := 1) (j := 3) (by decide))
    rw [ncard_union_eq hdj (toFinite _) (toFinite _), ncard_union_vamosBlock (by decide),
      ncard_vamosBlock]
  have hrABD : vamosRk (vamosBlock 0 ∪ vamosBlock 1 ∪ vamosBlock 3) = 4 :=
    vamosRk_eq_four_of_gt_three_notMem (by omega) fun hm ↦ by
      have hc := ncard_eq_four_of_mem_vamosNonBases hm; omega
  rw [hrA, hrB, hrAB, hrAC, hrAD, hrBC, hrBD, hrCD, hrABC, hrABD] at hineq
  norm_num at hineq

/-- The rank function of the Vámos matroid does not satisfy Ingleton's inequality. -/
theorem not_satisfiesIngleton_vamosMatroid :
    ¬ SatisfiesIngleton (fun X : Set (Fin 4 × Bool) ↦ (vamosMatroid.rk X : ℝ)) :=
  fun h ↦ not_satisfiesDisjointIngleton_vamosMatroid h.satisfiesDisjointIngleton

/-- The rank function of the Vámos matroid does not admit a submodular tensor product with the
rank function `u23Rank` of the uniform matroid `Matroid.unif 2 3`. -/
theorem not_exists_submodular_tensorProduct_vamos_unif_two_three :
    ¬ ∃ φ : Set ((Fin 4 × Bool) × Fin 3) → ℝ,
      TauCeti.IsSubmodular φ ∧
        IsTensorProduct φ (fun X ↦ (vamosMatroid.rk X : ℝ)) u23Rank :=
  fun h ↦ not_satisfiesDisjointIngleton_vamosMatroid
    (satisfiesDisjointIngleton_of_submodular_tensorProduct_u23Rank h)

/-- The rank function of the Vámos matroid does not admit a polymatroid tensor product with the
rank function `u23Rank` of the uniform matroid `Matroid.unif 2 3`. -/
theorem not_exists_polymatroid_tensorProduct_vamos_unif_two_three :
    ¬ ∃ φ : Set ((Fin 4 × Bool) × Fin 3) → ℝ,
      IsPolymatroidSetFn φ ∧
        IsTensorProduct φ (fun X ↦ (vamosMatroid.rk X : ℝ)) u23Rank :=
  fun ⟨φ, hpoly, htp⟩ ↦ not_exists_submodular_tensorProduct_vamos_unif_two_three
    ⟨φ, (isPolymatroidSetFn_iff.mp hpoly).2.2, htp⟩

/-- The Vámos matroid and the uniform matroid `Matroid.unif 2 3` admit no matroid tensor
product. -/
theorem not_exists_matroidTensorProduct_vamos_unif_two_three :
    ¬ ∃ M : Matroid ((Fin 4 × Bool) × Fin 3),
      IsMatroidTensorProduct M vamosMatroid (Matroid.unif 2 3) := by
  rintro ⟨M, ht⟩
  have : M.Finite := ht.isMatroidCoupling.finite
  exact not_exists_submodular_tensorProduct_vamos_unif_two_three
    ⟨fun Z ↦ (M.rk Z : ℝ), (isPolymatroidSetFn_iff.mp (isPolymatroidSetFn_rk M)).2.2,
      u23Rank_def.symm ▸ ht.isTensorProduct_rk⟩

/-- The Vámos matroid is not linearly representable over any field `K`. -/
theorem not_isRepresentableOver_vamosMatroid (K : Type*) [Field K] :
    ¬ vamosMatroid.IsRepresentableOver K :=
  fun hrep ↦ not_satisfiesDisjointIngleton_vamosMatroid
    (satisfiesIngleton_rk_of_isRepresentableOver hrep).satisfiesDisjointIngleton

end VamosMatroid

end Papers.arxiv_2411_02197
