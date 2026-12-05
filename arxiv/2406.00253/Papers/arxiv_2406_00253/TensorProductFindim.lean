module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Guo, "Symmetry of Derived Delooping
   Level", arXiv:2406.00253 (v2), https://arxiv.org/abs/2406.00253v2, DOI:
   https://doi.org/10.1007/s10468-025-10355-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00253.TensorProductProjectiveDim

import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

/-!
# Superadditivity of Opposite Big Finitistic Dimension Under Tensor Products (Lemma 4.1(1))

This module formalizes the superadditivity inequality
`Findim (Λ₁ ⊗[K] Λ₂)ᵒᵖ ≥ Findim Λ₁ᵒᵖ + Findim Λ₂ᵒᵖ` in Lemma 4.1(1) (`lem:tensor product`) of
Ruoyu Guo's *Symmetry of Derived Delooping Level* (`arXiv:2406.00253v2`), Section 4.

## Main results

* `FindimLeft_tensor_ge_add`: Lemma 4.1(1), proving
  `Findim Λ₁ᵒᵖ + Findim Λ₂ᵒᵖ ≤ Findim (Λ₁ ⊗[K] Λ₂)ᵒᵖ`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00253

open CategoryTheory CategoryTheory.Abelian MulOpposite TensorProduct

universe u

private lemma withBot_add_ne_top {a b : WithBot ℕ∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    a + b ≠ ⊤ := by
  cases a with
  | bot => simp
  | coe x =>
    cases b with
    | bot => simp
    | coe y =>
      intro htop
      have hxy : x + y = ⊤ := WithBot.coe_eq_coe.mp htop
      rw [ENat.add_eq_top] at hxy
      rcases hxy with rfl | rfl
      · exact ha rfl
      · exact hb rfl

private lemma hasProjectiveDimensionLT_of_ringEquiv {R S : Type u} [Ring R] [Ring S]
    (e : R ≃+* S) :
    ∀ (m : ℕ) (X : Type u) [AddCommGroup X] [Module R X],
      HasProjectiveDimensionLT (ModuleCat.of R X) m →
      @HasProjectiveDimensionLT (ModuleCat.{u} S) _ _
        (@ModuleCat.of S _ X _ (Module.compHom X e.symm.toRingHom)) m
  | 0, X, _, _, hX => by
    let _ : Module S X := Module.compHom X e.symm.toRingHom
    exact (hasProjectiveDimensionLT_zero_iff_isZero _).mpr
      ((ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of S X)).mpr
        ((ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of R X)).mp
          ((hasProjectiveDimensionLT_zero_iff_isZero _).mp hX)))
  | 1, X, _, _, hX => by
    let _ : Module S X := Module.compHom X e.symm.toRingHom
    have hXp : Module.Projective R X :=
      (IsProjective.iff_projective X).mpr
        ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of R X)).mpr hX)
    obtain ⟨s, hs⟩ := Module.projective_def.mp hXp
    let _ : Module S (X →₀ R) := Module.compHom (X →₀ R) e.symm.toRingHom
    let eFree : (X →₀ S) ≃ₗ[S] (X →₀ R) :=
      { toFun := Finsupp.mapRange e.symm (map_zero _)
        invFun := Finsupp.mapRange e (map_zero _)
        left_inv := fun f ↦ by ext x; simp
        right_inv := fun f ↦ by ext x; simp
        map_add' := fun f g ↦ by ext x; exact map_add e.symm (f x) (g x)
        map_smul' := fun r f ↦ by
          rw [RingHom.id_apply]; ext x
          change e.symm (r * f x) = e.symm r * e.symm (f x)
          rw [map_mul] }
    have _ : Module.Projective S (X →₀ R) := Module.Projective.of_equiv eFree
    let s₂ : X →ₗ[S] (X →₀ R) :=
      { toFun := s, map_add' := s.map_add,
        map_smul' := fun c x ↦ by
          rw [RingHom.id_apply]
          change s (e.symm c • x) = e.symm c • s x
          rw [s.map_smul] }
    let r₂ : (X →₀ R) →ₗ[S] X :=
      { toFun := Finsupp.linearCombination R id
        map_add' := map_add _
        map_smul' := fun c f ↦ by
          rw [RingHom.id_apply]
          change Finsupp.linearCombination R id (e.symm c • f) =
            e.symm c • Finsupp.linearCombination R id f
          exact (Finsupp.linearCombination R id).map_smul (e.symm c) f }
    have hXp2 : Module.Projective S X :=
      Module.Projective.of_split s₂ r₂ (LinearMap.ext fun x ↦ hs x)
    exact (projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of S X)).mp
      ((IsProjective.iff_projective X).mp hXp2)
  | m + 2, X, _, _, hX => by
    let _ : Module S X := Module.compHom X e.symm.toRingHom
    let P := X →₀ R
    let π : P →ₗ[R] X := Finsupp.linearCombination R id
    have hπ_surj : Function.Surjective π := fun x ↦ ⟨Finsupp.single x 1, by
      change Finsupp.linearCombination R id (Finsupp.single x 1) = x
      simp⟩
    let _ : Module S P := Module.compHom P e.symm.toRingHom
    let eFree : (X →₀ S) ≃ₗ[S] P :=
      { toFun := Finsupp.mapRange e.symm (map_zero _)
        invFun := Finsupp.mapRange e (map_zero _)
        left_inv := fun f ↦ by ext x; simp
        right_inv := fun f ↦ by ext x; simp
        map_add' := fun f g ↦ by ext x; exact map_add e.symm (f x) (g x)
        map_smul' := fun r f ↦ by
          rw [RingHom.id_apply]; ext x
          change e.symm (r * f x) = e.symm r * e.symm (f x)
          rw [map_mul] }
    have _ : Module.Projective S P := Module.Projective.of_equiv eFree
    let π₂ : P →ₗ[S] X :=
      { toFun := π, map_add' := π.map_add,
        map_smul' := fun r p ↦ by rw [RingHom.id_apply]; exact π.map_smul (e.symm r) p }
    have hker : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker π)) (m + 1) :=
      (π.hasProjectiveDimensionLE_succ_iff_ker hπ_surj m).mp hX
    have _ := hasProjectiveDimensionLT_of_ringEquiv e (m + 1) (LinearMap.ker π) hker
    let _ : Module S (LinearMap.ker π) := Module.compHom (LinearMap.ker π) e.symm.toRingHom
    have eKer : LinearMap.ker π₂ ≃ₗ[S] LinearMap.ker π :=
      { toFun := fun z ↦ ⟨z.1, z.2⟩
        invFun := fun z ↦ ⟨z.1, z.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have ih_ker2 : HasProjectiveDimensionLT (ModuleCat.of S (LinearMap.ker π₂)) (m + 1) :=
      hasProjectiveDimensionLT_of_iso eKer.symm.toModuleIso (m + 1)
    exact (π₂.hasProjectiveDimensionLE_succ_iff_ker hπ_surj m).mpr ih_ker2

private lemma projectiveDimension_le_of_ringEquiv {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S)
    (X : Type u) [AddCommGroup X] [Module R X] :
    @CategoryTheory.projectiveDimension (ModuleCat.{u} S) _ _
      (@ModuleCat.of S _ X _ (Module.compHom X e.symm.toRingHom)) ≤
    CategoryTheory.projectiveDimension (ModuleCat.of R X) := by
  let _ : Module S X := Module.compHom X e.symm.toRingHom
  cases h : CategoryTheory.projectiveDimension (ModuleCat.of R X) with
  | bot =>
    exact ((projectiveDimension_eq_bot_iff _).mpr
      ((hasProjectiveDimensionLT_zero_iff_isZero _).mp
        (hasProjectiveDimensionLT_of_ringEquiv e 0 X
          ((hasProjectiveDimensionLT_zero_iff_isZero _).mpr
            ((projectiveDimension_eq_bot_iff _).mp h))))).le
  | coe x =>
    cases x with
    | top => exact le_top
    | coe k =>
      exact (projectiveDimension_le_iff _ k).mpr
        (hasProjectiveDimensionLT_of_ringEquiv e (k + 1) X
          ((projectiveDimension_le_iff _ k).mp h.le))

private lemma hasProjectiveDimensionLT_of_ringEquiv' {R S : Type u} [Ring R] [Ring S]
    (e : R ≃+* S) :
    ∀ (m : ℕ) (X : Type u) [AddCommGroup X] [Module R X],
      @HasProjectiveDimensionLT (ModuleCat.{u} S) _ _
        (@ModuleCat.of S _ X _ (Module.compHom X e.symm.toRingHom)) m →
      HasProjectiveDimensionLT (ModuleCat.of R X) m
  | 0, X, _, _, hX => by
    let _ : Module S X := Module.compHom X e.symm.toRingHom
    exact (hasProjectiveDimensionLT_zero_iff_isZero _).mpr
      ((ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of R X)).mpr
        ((ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of S X)).mp
          ((hasProjectiveDimensionLT_zero_iff_isZero _).mp hX)))
  | 1, X, _, _, hX => by
    let _ : Module S X := Module.compHom X e.symm.toRingHom
    have hXp : Module.Projective S X :=
      (IsProjective.iff_projective X).mpr
        ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of S X)).mpr hX)
    obtain ⟨s, hs⟩ := Module.projective_def.mp hXp
    let _ : Module R (X →₀ S) := Module.compHom (X →₀ S) e.toRingHom
    let eFree : (X →₀ R) ≃ₗ[R] (X →₀ S) :=
      { toFun := Finsupp.mapRange e (map_zero _)
        invFun := Finsupp.mapRange e.symm (map_zero _)
        left_inv := fun f ↦ by ext x; simp
        right_inv := fun f ↦ by ext x; simp
        map_add' := fun f g ↦ by ext x; exact map_add e (f x) (g x)
        map_smul' := fun r f ↦ by
          rw [RingHom.id_apply]; ext x
          change e (r * f x) = e r * e (f x)
          rw [map_mul] }
    have _ : Module.Projective R (X →₀ S) := Module.Projective.of_equiv eFree
    let s₁ : X →ₗ[R] (X →₀ S) :=
      { toFun := s, map_add' := s.map_add,
        map_smul' := fun c x ↦ by
          rw [RingHom.id_apply]
          have hc : c • x = e.symm (e c) • x := by rw [e.symm_apply_apply]
          rw [hc]
          exact s.map_smul (e c) x }
    let r₁ : (X →₀ S) →ₗ[R] X :=
      { toFun := Finsupp.linearCombination S id
        map_add' := map_add _
        map_smul' := fun c f ↦ by
          rw [RingHom.id_apply]
          have hc : c • Finsupp.linearCombination S id f =
              e.symm (e c) • Finsupp.linearCombination S id f := by rw [e.symm_apply_apply]
          rw [hc]
          exact (Finsupp.linearCombination S id).map_smul (e c) f }
    have hXp1 : Module.Projective R X :=
      Module.Projective.of_split s₁ r₁ (LinearMap.ext fun x ↦ hs x)
    exact (projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of R X)).mp
      ((IsProjective.iff_projective X).mp hXp1)
  | m + 2, X, _, _, hX => by
    let _ : Module S X := Module.compHom X e.symm.toRingHom
    let P := X →₀ S
    let π : P →ₗ[S] X := Finsupp.linearCombination S id
    have hπ_surj : Function.Surjective π := fun x ↦ ⟨Finsupp.single x 1, by
      change Finsupp.linearCombination S id (Finsupp.single x 1) = x
      simp⟩
    let _ : Module R P := Module.compHom P e.toRingHom
    let eFree : (X →₀ R) ≃ₗ[R] P :=
      { toFun := Finsupp.mapRange e (map_zero _)
        invFun := Finsupp.mapRange e.symm (map_zero _)
        left_inv := fun f ↦ by ext x; simp
        right_inv := fun f ↦ by ext x; simp
        map_add' := fun f g ↦ by ext x; exact map_add e (f x) (g x)
        map_smul' := fun r f ↦ by
          rw [RingHom.id_apply]; ext x
          change e (r * f x) = e r * e (f x)
          rw [map_mul] }
    have _ : Module.Projective R P := Module.Projective.of_equiv eFree
    let π₁ : P →ₗ[R] X :=
      { toFun := π, map_add' := π.map_add,
        map_smul' := fun r p ↦ by
          rw [RingHom.id_apply]
          have hr : r • π p = e.symm (e r) • π p := by rw [e.symm_apply_apply]
          rw [hr]
          exact π.map_smul (e r) p }
    have hker : HasProjectiveDimensionLT (ModuleCat.of S (LinearMap.ker π)) (m + 1) :=
      (π.hasProjectiveDimensionLE_succ_iff_ker hπ_surj m).mp hX
    let _ : Module R (LinearMap.ker π) := Module.compHom (LinearMap.ker π) e.toRingHom
    let isoSub : ModuleCat.of S (LinearMap.ker π) ≅
        @ModuleCat.of S _ (LinearMap.ker π) _
          (Module.compHom (LinearMap.ker π) e.symm.toRingHom) :=
      { hom :=
          { hom' := @LinearMap.mk S S _ _ (RingHom.id S)
              (LinearMap.ker π) (LinearMap.ker π) _ _
              (Submodule.module (LinearMap.ker π))
              (Module.compHom (LinearMap.ker π) e.symm.toRingHom)
              ⟨id, fun _ _ ↦ rfl⟩
              (fun s z ↦ by
                rw [RingHom.id_apply]
                apply Subtype.ext
                change (s • z).1 = e (e.symm s) • z.1
                rw [e.apply_symm_apply]
                rfl) }
        inv :=
          { hom' := @LinearMap.mk S S _ _ (RingHom.id S)
              (LinearMap.ker π) (LinearMap.ker π) _ _
              (Module.compHom (LinearMap.ker π) e.symm.toRingHom)
              (Submodule.module (LinearMap.ker π))
              ⟨id, fun _ _ ↦ rfl⟩
              (fun s z ↦ by
                rw [RingHom.id_apply]
                apply Subtype.ext
                change e (e.symm s) • z.1 = (s • z).1
                rw [e.apply_symm_apply]
                rfl) }
        hom_inv_id := rfl
        inv_hom_id := rfl }
    have _ := hker
    have _ := hasProjectiveDimensionLT_of_ringEquiv' e (m + 1) (LinearMap.ker π)
      (hasProjectiveDimensionLT_of_iso isoSub (m + 1))
    have eKer : LinearMap.ker π₁ ≃ₗ[R] LinearMap.ker π :=
      { toFun := fun z ↦ ⟨z.1, z.2⟩
        invFun := fun z ↦ ⟨z.1, z.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have ih_ker1 : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker π₁)) (m + 1) :=
      hasProjectiveDimensionLT_of_iso eKer.symm.toModuleIso (m + 1)
    exact (π₁.hasProjectiveDimensionLE_succ_iff_ker hπ_surj m).mpr ih_ker1

private lemma projectiveDimension_of_ringEquiv {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S)
    (X : Type u) [AddCommGroup X] [Module R X] :
    @CategoryTheory.projectiveDimension (ModuleCat.{u} S) _ _
      (@ModuleCat.of S _ X _ (Module.compHom X e.symm.toRingHom)) =
    CategoryTheory.projectiveDimension (ModuleCat.of R X) := by
  refine le_antisymm (projectiveDimension_le_of_ringEquiv e X) ?_
  let _ : Module S X := Module.compHom X e.symm.toRingHom
  cases h : @CategoryTheory.projectiveDimension (ModuleCat.{u} S) _ _ (ModuleCat.of S X) with
  | bot =>
    exact ((projectiveDimension_eq_bot_iff _).mpr
      ((hasProjectiveDimensionLT_zero_iff_isZero _).mp
        (hasProjectiveDimensionLT_of_ringEquiv' e 0 X
          ((hasProjectiveDimensionLT_zero_iff_isZero _).mpr
            ((projectiveDimension_eq_bot_iff _).mp h))))).le
  | coe x =>
    cases x with
    | top => exact le_top
    | coe k =>
      exact (projectiveDimension_le_iff _ k).mpr
        (hasProjectiveDimensionLT_of_ringEquiv' e (k + 1) X
          ((projectiveDimension_le_iff _ k).mp h.le))

private noncomputable def tensorOpOpEquiv (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] :
    (Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)ᵐᵒᵖ ≃+* ((Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ)ᵐᵒᵖ :=
  let eOp : (Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ) ≃+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
    (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingEquiv
  { toFun := fun x ↦ op (eOp x.unop)
    invFun := fun y ↦ op (eOp.symm y.unop)
    left_inv := fun x ↦ by simp
    right_inv := fun y ↦ by simp
    map_mul' := fun x y ↦ by
      apply unop_injective
      simp [unop_mul, map_mul]
    map_add' := fun x y ↦ by
      apply unop_injective
      simp [map_add] }

private lemma FindimLeft_eq_iSup (A : Type u) [Ring A] :
    FindimLeft.{u, u} A =
      ⨆ (M : ModuleCat.{u} Aᵐᵒᵖᵐᵒᵖ) (_ : CategoryTheory.projectiveDimension M ≠ ⊤),
        CategoryTheory.projectiveDimension M := by
  rw [FindimLeft_def, FindimRight_def]

private lemma exists_of_lt_FindimLeft {A : Type u} [Ring A] {a : WithBot ℕ∞}
    (ha : a < FindimLeft.{u, u} A) :
    ∃ (M : ModuleCat.{u} Aᵐᵒᵖᵐᵒᵖ) (_ : CategoryTheory.projectiveDimension M ≠ ⊤),
      a < CategoryTheory.projectiveDimension M := by
  rw [FindimLeft_eq_iSup] at ha
  obtain ⟨M, hM_gt⟩ := lt_iSup_iff.mp ha
  obtain ⟨hM, hM_gt⟩ := lt_iSup_iff.mp hM_gt
  exact ⟨M, hM, hM_gt⟩

private lemma eq_bot_or_top_or_nat (a : WithBot ℕ∞) :
    a = ⊥ ∨ a = ⊤ ∨ ∃ m : ℕ, a = ((m : ℕ∞) : WithBot ℕ∞) := by
  cases a with
  | bot => exact Or.inl rfl
  | coe x =>
    cases x with
    | top => exact Or.inr (Or.inl rfl)
    | coe m => exact Or.inr (Or.inr ⟨m, rfl⟩)

/-- Lemma 4.1(1) (`lem:tensor product`): for finite-dimensional `K`-algebras `Λ₁` and `Λ₂`,
`Findim (Λ₁ ⊗[K] Λ₂)ᵒᵖ ≥ Findim Λ₁ᵒᵖ + Findim Λ₂ᵒᵖ`. -/
theorem FindimLeft_tensor_ge_add (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] [Module.Finite K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] [Module.Finite K Λ₂] :
    FindimLeft.{u, u} Λ₁ + FindimLeft.{u, u} Λ₂ ≤ FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂) := by
  have hbound : ∀ (M : ModuleCat.{u} Λ₁ᵐᵒᵖᵐᵒᵖ) (hM : CategoryTheory.projectiveDimension M ≠ ⊤)
      (N : ModuleCat.{u} Λ₂ᵐᵒᵖᵐᵒᵖ) (hN : CategoryTheory.projectiveDimension N ≠ ⊤),
      CategoryTheory.projectiveDimension M + CategoryTheory.projectiveDimension N ≤
        FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂) := by
    intro M hM N hN
    by_cases hM_bot : CategoryTheory.projectiveDimension M = ⊥
    · rw [hM_bot, WithBot.bot_add]
      exact bot_le
    · by_cases hN_bot : CategoryTheory.projectiveDimension N = ⊥
      · rw [hN_bot, WithBot.add_bot]
        exact bot_le
      · have _ : Nontrivial M := by
          by_contra hsub
          rw [not_nontrivial_iff_subsingleton] at hsub
          exact hM_bot ((projectiveDimension_eq_bot_iff M).mpr
            ((ModuleCat.isZero_iff_subsingleton (M := M)).mpr hsub))
        have _ : Nontrivial N := by
          by_contra hsub
          rw [not_nontrivial_iff_subsingleton] at hsub
          exact hN_bot ((projectiveDimension_eq_bot_iff N).mpr
            ((ModuleCat.isZero_iff_subsingleton (M := N)).mpr hsub))
        let MK := KRightMod K Λ₁ᵐᵒᵖ M
        let NK := KRightMod K Λ₂ᵐᵒᵖ N
        have _ : Nontrivial MK := ⟨⟨KRightMod.ofOrig 0, KRightMod.ofOrig (exists_ne (0 : M)).choose,
          fun h ↦ (exists_ne (0 : M)).choose_spec (congr_arg KRightMod.toOrig h).symm⟩⟩
        have _ : Nontrivial NK := ⟨⟨KRightMod.ofOrig 0, KRightMod.ofOrig (exists_ne (0 : N)).choose,
          fun h ↦ (exists_ne (0 : N)).choose_spec (congr_arg KRightMod.toOrig h).symm⟩⟩
        have hpdM : CategoryTheory.projectiveDimension (ModuleCat.of Λ₁ᵐᵒᵖᵐᵒᵖ MK) =
            CategoryTheory.projectiveDimension M :=
          projectiveDimension_eq_of_iso (KRightMod.linearEquiv K Λ₁ᵐᵒᵖ M).toModuleIso
        have hpdN : CategoryTheory.projectiveDimension (ModuleCat.of Λ₂ᵐᵒᵖᵐᵒᵖ NK) =
            CategoryTheory.projectiveDimension N :=
          projectiveDimension_eq_of_iso (KRightMod.linearEquiv K Λ₂ᵐᵒᵖ N).toModuleIso
        have _ : Module.Finite K Λ₁ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
        have _ : Module.Finite K Λ₂ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
        let _ : Module (Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)ᵐᵒᵖ (MK ⊗[K] NK) :=
          moduleTensorRight K Λ₁ᵐᵒᵖ Λ₂ᵐᵒᵖ MK NK
        have hpdMN := projectiveDimension_tensorRight_eq_add K Λ₁ᵐᵒᵖ Λ₂ᵐᵒᵖ MK NK
        rw [hpdM, hpdN] at hpdMN
        let eTen := tensorOpOpEquiv K Λ₁ Λ₂
        let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖᵐᵒᵖ (MK ⊗[K] NK) :=
          Module.compHom (MK ⊗[K] NK) eTen.symm.toRingHom
        have hpd_tr : CategoryTheory.projectiveDimension
            (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖᵐᵒᵖ (MK ⊗[K] NK)) =
            CategoryTheory.projectiveDimension (ModuleCat.of (Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)ᵐᵒᵖ (MK ⊗[K] NK)) :=
          projectiveDimension_of_ringEquiv eTen (MK ⊗[K] NK)
        have hMN_ne_top : CategoryTheory.projectiveDimension
            (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖᵐᵒᵖ (MK ⊗[K] NK)) ≠ ⊤ := by
          rw [hpd_tr, hpdMN]
          exact withBot_add_ne_top hM hN
        rw [← hpdMN, ← hpd_tr, FindimLeft_eq_iSup]
        exact le_iSup₂ (f := fun (X : ModuleCat.{u} (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖᵐᵒᵖ)
            (_ : CategoryTheory.projectiveDimension X ≠ ⊤) ↦
          CategoryTheory.projectiveDimension X)
          (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖᵐᵒᵖ (MK ⊗[K] NK)) hMN_ne_top
  have hpoint : ∀ (M : ModuleCat.{u} Λ₁ᵐᵒᵖᵐᵒᵖ) (hM : CategoryTheory.projectiveDimension M ≠ ⊤),
      CategoryTheory.projectiveDimension M + FindimLeft.{u, u} Λ₂ ≤
        FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂) := by
    intro M hM
    rcases eq_bot_or_top_or_nat (CategoryTheory.projectiveDimension M) with hd | hd | ⟨m, hd⟩
    · rw [hd, WithBot.bot_add]
      exact bot_le
    · exact absurd hd hM
    · rcases eq_bot_or_top_or_nat (FindimLeft.{u, u} Λ₂) with hF2 | hF2 | ⟨y, hF2⟩
      · rw [hF2, WithBot.add_bot]
        exact bot_le
      · have hexN :
            ∃ (N₀ : ModuleCat.{u} Λ₂ᵐᵒᵖᵐᵒᵖ) (hN₀ : CategoryTheory.projectiveDimension N₀ ≠ ⊤),
              CategoryTheory.projectiveDimension N₀ ≠ ⊥ := by
          by_contra hall
          push Not at hall
          have hbot : FindimLeft.{u, u} Λ₂ = ⊥ := by
            rw [FindimLeft_eq_iSup]
            exact le_antisymm (iSup₂_le fun N hN ↦ (hall N hN).le) bot_le
          rw [hbot] at hF2
          exact bot_ne_top hF2
        obtain ⟨N₀, hN₀_top, hN₀_bot⟩ := hexN
        rcases eq_bot_or_top_or_nat (CategoryTheory.projectiveDimension N₀) with
          h0 | h0 | ⟨w₀, h0⟩
        · exact absurd h0 hN₀_bot
        · exact absurd h0 hN₀_top
        · have htop_lhs : CategoryTheory.projectiveDimension M + FindimLeft.{u, u} Λ₂ = ⊤ := by
            rw [hd, hF2]
            change (((m : ℕ∞) + ⊤ : ℕ∞) : WithBot ℕ∞) = ⊤
            rw [add_top]
            rfl
          rw [htop_lhs, top_le_iff]
          by_contra hne_top
          rcases eq_bot_or_top_or_nat (FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂)) with h12 | h12 | ⟨b, h12⟩
          · have hle0 : ((m : ℕ∞) : WithBot ℕ∞) ≤ FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂) := by
              have h1 := hbound M hM N₀ hN₀_top
              rw [hd, h0] at h1
              exact (WithBot.coe_le_coe.mpr
                (le_self_add : (m : ℕ∞) ≤ (m : ℕ∞) + (w₀ : ℕ∞))).trans h1
            rw [h12] at hle0
            exact absurd (le_antisymm hle0 bot_le) WithBot.coe_ne_bot
          · exact hne_top h12
          · have hlt : ((b : ℕ∞) : WithBot ℕ∞) < FindimLeft.{u, u} Λ₂ := by
              rw [hF2]
              exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top b)
            obtain ⟨N, hN, hN_gt⟩ := exists_of_lt_FindimLeft hlt
            have hle2 : CategoryTheory.projectiveDimension N ≤
                CategoryTheory.projectiveDimension M + CategoryTheory.projectiveDimension N := by
              rw [hd]
              rcases eq_bot_or_top_or_nat (CategoryTheory.projectiveDimension N) with
                hN' | hN' | ⟨w, hN'⟩
              · exact absurd (lt_of_lt_of_eq hN_gt hN') (not_lt_of_ge bot_le)
              · exact absurd hN' hN
              · rw [hN']
                change ((w : ℕ∞) : WithBot ℕ∞) ≤ (((m : ℕ∞) + (w : ℕ∞) : ℕ∞) : WithBot ℕ∞)
                exact WithBot.coe_le_coe.mpr le_add_self
            have hcontra : CategoryTheory.projectiveDimension N ≤ ((b : ℕ∞) : WithBot ℕ∞) :=
              (hle2.trans (hbound M hM N hN)).trans h12.le
            exact absurd hN_gt (not_lt_of_ge hcontra)
      · rw [hd, hF2]
        change (((m : ℕ∞) + (y : ℕ∞) : ℕ∞) : WithBot ℕ∞) ≤ FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂)
        cases y with
        | zero =>
          have hexN : ∃ (N₀ : ModuleCat.{u} Λ₂ᵐᵒᵖᵐᵒᵖ)
              (hN₀ : CategoryTheory.projectiveDimension N₀ ≠ ⊤),
              CategoryTheory.projectiveDimension N₀ ≠ ⊥ := by
            by_contra hall
            push Not at hall
            have hbot : FindimLeft.{u, u} Λ₂ = ⊥ := by
              rw [FindimLeft_eq_iSup]
              exact le_antisymm (iSup₂_le fun N hN ↦ (hall N hN).le) bot_le
            rw [hbot] at hF2
            exact WithBot.bot_ne_coe hF2
          obtain ⟨N₀, hN₀_top, hN₀_bot⟩ := hexN
          rcases eq_bot_or_top_or_nat (CategoryTheory.projectiveDimension N₀) with
            h0 | h0 | ⟨w₀, h0⟩
          · exact absurd h0 hN₀_bot
          · exact absurd h0 hN₀_top
          · have h1 := hbound M hM N₀ hN₀_top
            rw [hd, h0] at h1
            have hle : (((m : ℕ∞) + (0 : ℕ∞) : ℕ∞) : WithBot ℕ∞) ≤
                (((m : ℕ∞) + (w₀ : ℕ∞) : ℕ∞) : WithBot ℕ∞) :=
              WithBot.coe_le_coe.mpr (by simp)
            exact hle.trans h1
        | succ y' =>
          have hlt : (((y' : ℕ) : ℕ∞) : WithBot ℕ∞) < FindimLeft.{u, u} Λ₂ := by
            rw [hF2]
            exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self y'))
          obtain ⟨N, hN, hN_gt⟩ := exists_of_lt_FindimLeft hlt
          rcases eq_bot_or_top_or_nat (CategoryTheory.projectiveDimension N) with
            hN' | hN' | ⟨w, hN'⟩
          · exact absurd (lt_of_lt_of_eq hN_gt hN') (not_lt_of_ge bot_le)
          · exact absurd hN' hN
          · have hN_gt' : (((y' : ℕ) : ℕ∞) : WithBot ℕ∞) < ((w : ℕ∞) : WithBot ℕ∞) :=
              lt_of_lt_of_eq hN_gt hN'
            have hw_gt : (y' : ℕ∞) < (w : ℕ∞) := WithBot.coe_lt_coe.mp hN_gt'
            have hw_nat : y' < w := Nat.cast_lt.mp hw_gt
            have h1 := hbound M hM N hN
            rw [hd, hN'] at h1
            have hle : (((m : ℕ∞) + ((y' + 1 : ℕ) : ℕ∞) : ℕ∞) : WithBot ℕ∞) ≤
                (((m : ℕ∞) + (w : ℕ∞) : ℕ∞) : WithBot ℕ∞) := by
              refine WithBot.coe_le_coe.mpr ?_
              norm_cast
              omega
            exact hle.trans h1
  rcases eq_bot_or_top_or_nat (FindimLeft.{u, u} Λ₂) with hF2 | hF2 | ⟨y, hF2⟩
  · rw [hF2, WithBot.add_bot]
    exact bot_le
  · rcases eq_bot_or_top_or_nat (FindimLeft.{u, u} Λ₁) with hF1 | hF1 | ⟨m, hF1⟩
    · rw [hF1, WithBot.bot_add]
      exact bot_le
    · have htop_lhs : FindimLeft.{u, u} Λ₁ + FindimLeft.{u, u} Λ₂ = ⊤ := by
        rw [hF1, hF2]
        rfl
      rw [htop_lhs, top_le_iff]
      by_contra hne_top
      rcases eq_bot_or_top_or_nat (FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂)) with h12 | h12 | ⟨b, h12⟩
      · have hlt : (⊥ : WithBot ℕ∞) < FindimLeft.{u, u} Λ₁ := by
          rw [hF1]
          exact WithBot.bot_lt_coe _
        obtain ⟨M, hM, hM_gt⟩ := exists_of_lt_FindimLeft hlt
        rcases eq_bot_or_top_or_nat (CategoryTheory.projectiveDimension M) with
          hM' | hM' | ⟨w, hM'⟩
        · exact absurd (lt_of_lt_of_eq hM_gt hM') (lt_irrefl _)
        · exact absurd hM' hM
        · have hpt := hpoint M hM
          rw [hM', hF2] at hpt
          rw [h12] at hpt
          exact absurd (le_antisymm hpt bot_le) WithBot.coe_ne_bot
      · exact hne_top h12
      · have hlt : ((b : ℕ∞) : WithBot ℕ∞) < FindimLeft.{u, u} Λ₁ := by
          rw [hF1]
          exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top b)
        obtain ⟨M, hM, hM_gt⟩ := exists_of_lt_FindimLeft hlt
        have hle2 : CategoryTheory.projectiveDimension M ≤
            CategoryTheory.projectiveDimension M + FindimLeft.{u, u} Λ₂ := by
          rw [hF2]
          rcases eq_bot_or_top_or_nat (CategoryTheory.projectiveDimension M) with
            hM' | hM' | ⟨w, hM'⟩
          · exact absurd (lt_of_lt_of_eq hM_gt hM') (not_lt_of_ge bot_le)
          · exact absurd hM' hM
          · rw [hM']
            change ((w : ℕ∞) : WithBot ℕ∞) ≤ (((w : ℕ∞) + ⊤ : ℕ∞) : WithBot ℕ∞)
            exact WithBot.coe_le_coe.mpr le_self_add
        have hcontra : CategoryTheory.projectiveDimension M ≤ ((b : ℕ∞) : WithBot ℕ∞) :=
          (hle2.trans (hpoint M hM)).trans h12.le
        exact absurd hM_gt (not_lt_of_ge hcontra)
    · cases m with
      | zero =>
        have h0_lhs : FindimLeft.{u, u} Λ₁ + FindimLeft.{u, u} Λ₂ = FindimLeft.{u, u} Λ₂ := by
          rw [hF1, hF2]
          change (((0 : ℕ∞) + ⊤ : ℕ∞) : WithBot ℕ∞) = ⊤
          rw [zero_add]
          rfl
        rw [h0_lhs]
        have hbot_lt : (⊥ : WithBot ℕ∞) < FindimLeft.{u, u} Λ₁ := by
          rw [hF1]
          exact WithBot.bot_lt_coe _
        obtain ⟨M, hM, hM_gt⟩ := exists_of_lt_FindimLeft hbot_lt
        rcases eq_bot_or_top_or_nat (CategoryTheory.projectiveDimension M) with
          hM' | hM' | ⟨w, hM'⟩
        · exact absurd (lt_of_lt_of_eq hM_gt hM') (lt_irrefl _)
        · exact absurd hM' hM
        · have hpt := hpoint M hM
          have hle : FindimLeft.{u, u} Λ₂ ≤
              CategoryTheory.projectiveDimension M + FindimLeft.{u, u} Λ₂ := by
            rw [hM', hF2]
            change ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ (((w : ℕ∞) + ⊤ : ℕ∞) : WithBot ℕ∞)
            exact WithBot.coe_le_coe.mpr le_add_self
          exact hle.trans hpt
      | succ m' =>
        have hlt : (((m' : ℕ) : ℕ∞) : WithBot ℕ∞) < FindimLeft.{u, u} Λ₁ := by
          rw [hF1]
          exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self m'))
        obtain ⟨M, hM, hM_gt⟩ := exists_of_lt_FindimLeft hlt
        rcases eq_bot_or_top_or_nat (CategoryTheory.projectiveDimension M) with
          hM' | hM' | ⟨w, hM'⟩
        · exact absurd (lt_of_lt_of_eq hM_gt hM') (not_lt_of_ge bot_le)
        · exact absurd hM' hM
        · have hM_gt' : (((m' : ℕ) : ℕ∞) : WithBot ℕ∞) < ((w : ℕ∞) : WithBot ℕ∞) :=
            lt_of_lt_of_eq hM_gt hM'
          have hw_gt : (m' : ℕ∞) < (w : ℕ∞) := WithBot.coe_lt_coe.mp hM_gt'
          have hw_nat : m' < w := Nat.cast_lt.mp hw_gt
          have hpt := hpoint M hM
          rw [hM'] at hpt
          rw [hF1]
          have hle : (((m' + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) + FindimLeft.{u, u} Λ₂ ≤
              ((w : ℕ∞) : WithBot ℕ∞) + FindimLeft.{u, u} Λ₂ :=
            add_le_add_left (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hw_nat))) _
          exact hle.trans hpt
  · rcases eq_bot_or_top_or_nat (FindimLeft.{u, u} Λ₁) with hF1 | hF1 | ⟨m, hF1⟩
    · rw [hF1, WithBot.bot_add]
      exact bot_le
    · have htop_lhs : FindimLeft.{u, u} Λ₁ + FindimLeft.{u, u} Λ₂ = ⊤ := by
        rw [hF1, hF2]
        change (((⊤ : ℕ∞) + (y : ℕ∞) : ℕ∞) : WithBot ℕ∞) = ⊤
        rw [top_add]
        rfl
      rw [htop_lhs, top_le_iff]
      by_contra hne_top
      rcases eq_bot_or_top_or_nat (FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂)) with h12 | h12 | ⟨b, h12⟩
      · have hlt : (⊥ : WithBot ℕ∞) < FindimLeft.{u, u} Λ₁ := by
          rw [hF1]
          exact WithBot.bot_lt_coe _
        obtain ⟨M, hM, hM_gt⟩ := exists_of_lt_FindimLeft hlt
        rcases eq_bot_or_top_or_nat (CategoryTheory.projectiveDimension M) with
          hM' | hM' | ⟨w, hM'⟩
        · exact absurd (lt_of_lt_of_eq hM_gt hM') (lt_irrefl _)
        · exact absurd hM' hM
        · have hpt := hpoint M hM
          rw [hM', hF2] at hpt
          rw [h12] at hpt
          exact absurd (le_antisymm hpt bot_le) WithBot.coe_ne_bot
      · exact hne_top h12
      · have hlt : ((b : ℕ∞) : WithBot ℕ∞) < FindimLeft.{u, u} Λ₁ := by
          rw [hF1]
          exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top b)
        obtain ⟨M, hM, hM_gt⟩ := exists_of_lt_FindimLeft hlt
        have hle2 : CategoryTheory.projectiveDimension M ≤
            CategoryTheory.projectiveDimension M + FindimLeft.{u, u} Λ₂ := by
          rw [hF2]
          rcases eq_bot_or_top_or_nat (CategoryTheory.projectiveDimension M) with
            hM' | hM' | ⟨w, hM'⟩
          · exact absurd (lt_of_lt_of_eq hM_gt hM') (not_lt_of_ge bot_le)
          · exact absurd hM' hM
          · rw [hM']
            change ((w : ℕ∞) : WithBot ℕ∞) ≤ (((w : ℕ∞) + (y : ℕ∞) : ℕ∞) : WithBot ℕ∞)
            exact WithBot.coe_le_coe.mpr le_self_add
        have hcontra : CategoryTheory.projectiveDimension M ≤ ((b : ℕ∞) : WithBot ℕ∞) :=
          (hle2.trans (hpoint M hM)).trans h12.le
        exact absurd hM_gt (not_lt_of_ge hcontra)
    · cases m with
      | zero =>
        have h0_lhs : FindimLeft.{u, u} Λ₁ + FindimLeft.{u, u} Λ₂ = FindimLeft.{u, u} Λ₂ := by
          rw [hF1, hF2]
          change (((0 : ℕ∞) + (y : ℕ∞) : ℕ∞) : WithBot ℕ∞) = ((y : ℕ∞) : WithBot ℕ∞)
          rw [zero_add]
        rw [h0_lhs]
        have hbot_lt : (⊥ : WithBot ℕ∞) < FindimLeft.{u, u} Λ₁ := by
          rw [hF1]
          exact WithBot.bot_lt_coe _
        obtain ⟨M, hM, hM_gt⟩ := exists_of_lt_FindimLeft hbot_lt
        rcases eq_bot_or_top_or_nat (CategoryTheory.projectiveDimension M) with
          hM' | hM' | ⟨w, hM'⟩
        · exact absurd (lt_of_lt_of_eq hM_gt hM') (lt_irrefl _)
        · exact absurd hM' hM
        · have hpt := hpoint M hM
          have hle : FindimLeft.{u, u} Λ₂ ≤
              CategoryTheory.projectiveDimension M + FindimLeft.{u, u} Λ₂ := by
            rw [hM', hF2]
            change ((y : ℕ∞) : WithBot ℕ∞) ≤ (((w : ℕ∞) + (y : ℕ∞) : ℕ∞) : WithBot ℕ∞)
            exact WithBot.coe_le_coe.mpr le_add_self
          exact hle.trans hpt
      | succ m' =>
        have hlt : (((m' : ℕ) : ℕ∞) : WithBot ℕ∞) < FindimLeft.{u, u} Λ₁ := by
          rw [hF1]
          exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self m'))
        obtain ⟨M, hM, hM_gt⟩ := exists_of_lt_FindimLeft hlt
        rcases eq_bot_or_top_or_nat (CategoryTheory.projectiveDimension M) with
          hM' | hM' | ⟨w, hM'⟩
        · exact absurd (lt_of_lt_of_eq hM_gt hM') (not_lt_of_ge bot_le)
        · exact absurd hM' hM
        · have hM_gt' : (((m' : ℕ) : ℕ∞) : WithBot ℕ∞) < ((w : ℕ∞) : WithBot ℕ∞) :=
            lt_of_lt_of_eq hM_gt hM'
          have hw_gt : (m' : ℕ∞) < (w : ℕ∞) := WithBot.coe_lt_coe.mp hM_gt'
          have hw_nat : m' < w := Nat.cast_lt.mp hw_gt
          have hpt := hpoint M hM
          rw [hM'] at hpt
          rw [hF1]
          have hle : (((m' + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) + FindimLeft.{u, u} Λ₂ ≤
              ((w : ℕ∞) : WithBot ℕ∞) + FindimLeft.{u, u} Λ₂ :=
            add_le_add_left (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hw_nat))) _
          exact hle.trans hpt

end Papers.arxiv_2406_00253
