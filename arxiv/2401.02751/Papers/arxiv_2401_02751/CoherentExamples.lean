module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal,
"A convenient category to study asymptotic primes and related questions",
arXiv:2401.02751 (v1), https://arxiv.org/abs/2401.02751.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Papers.arxiv_2401_02751.CoherentStability

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Coherent Functor Instances for Quotients and `Ext` (Section 6 Preliminaries)

This module constructs and proves coherence of the `A`-linear functors on `mod(A)` invoked in the
proof of **Theorem 6.1(5)** (`\label{main-body}`) of Tony J. Puthenpurakal,
*"A convenient category to study asymptotic primes and related questions"* (`arXiv:2401.02751`):

* `modIdealFGFunctor` and `isCoherentFunctor_modIdealFGFunctor`: coherence of `M ↦ M ⧸ J M`
  (`(-) ⊗_A A ⧸ J`).
* `extFGFunctor` and `isCoherentFunctor_extFGFunctor`: coherence of `M ↦ Ext^i_A(N, M)` for any
  `N ∈ mod(A)` and `i : ℕ`.

## Source correspondence

* `main.tex`:
  * Section 1 (lines 89–92) and Section 6 (lines 646–656): coherence of `(-) ⊗_A A ⧸ J` and
    `Ext^i_A(A ⧸ J, -)`.
-/

public section

namespace Papers.arxiv_2401_02751

open CategoryTheory CategoryTheory.Abelian Pointwise
open scoped Papers.arxiv_2401_02751

universe u

/-- The `A`-linear functor `M ↦ M ⧸ (J • ⊤)` on `mod(A)` for an ideal `J` of a commutative ring
`A`. -/
noncomputable abbrev modIdealFGFunctor {A : Type u} [CommRing A]
    (J : Ideal A) : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A where
  obj M := FGModuleCat.of A (M ⧸ (J • (⊤ : Submodule A M)))
  map {M₁ M₂} f := fgHomOfLinearMap
    ((J • (⊤ : Submodule A M₁)).mapQ (J • (⊤ : Submodule A M₂)) (fgHomToLinearMap f)
      (by
        rw [Submodule.smul_le]
        intro r hr m _
        change fgHomToLinearMap f (r • m) ∈ J • (⊤ : Submodule A M₂)
        rw [map_smul]
        exact Submodule.smul_mem_smul hr Submodule.mem_top))
  map_id _ := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro q
    obtain ⟨_, rfl⟩ := Submodule.mkQ_surjective _ q; rfl
  map_comp _ _ := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro q
    obtain ⟨_, rfl⟩ := Submodule.mkQ_surjective _ q; rfl

instance instAdditiveModIdealFGFunctor {A : Type u} [CommRing A]
    (J : Ideal A) : (modIdealFGFunctor J).Additive where
  map_add {_ _ _ _} := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro q
    obtain ⟨_, rfl⟩ := Submodule.mkQ_surjective _ q; rfl

instance instLinearModIdealFGFunctor {A : Type u} [CommRing A]
    (J : Ideal A) : Functor.Linear A (modIdealFGFunctor J) where
  map_smul {_ _ _ _} := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro q
    obtain ⟨_, rfl⟩ := Submodule.mkQ_surjective _ q; rfl

/-- `M ↦ M ⧸ (J • ⊤)` is a coherent functor on `mod(A)` for any ideal `J` of a Noetherian ring
`A`. -/
theorem isCoherentFunctor_modIdealFGFunctor {A : Type u} [CommRing A] [IsNoetherianRing A]
    (J : Ideal A) : IsCoherentFunctor (modIdealFGFunctor J) := by
  classical
  obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' A J
  let gen : Fin k → A := fun i ↦ (p (Pi.single i 1)).1
  let U := FGModuleCat.of A (Fin k → A)
  let V := FGModuleCat.of A A
  let φ : (V : Type u) →ₗ[A] (U : Type u) :=
    { toFun c i := c * gen i
      map_add' c₁ c₂ := by ext i; exact add_mul c₁ c₂ (gen i)
      map_smul' a c := by ext i; exact mul_assoc a c (gen i) }
  let η : homFGFunctor V ⟶ modIdealFGFunctor J :=
    { app M := fgHomOfLinearMap
        { toFun g := (J • (⊤ : Submodule A M)).mkQ (g (1 : A))
          map_add' g₁ g₂ := by simp
          map_smul' a g := by
            change (J • (⊤ : Submodule A M)).mkQ (a • g 1) =
              a • (J • (⊤ : Submodule A M)).mkQ (g 1)
            rw [map_smul] }
      naturality {M₁ M₂} f := by
        apply FGModuleCat.hom_ext
        apply LinearMap.ext; intro g
        rfl }
  refine isCoherentFunctor_iff_exists_linearMap.mpr ⟨U, V, φ, η, fun M ↦ ⟨?_, ?_⟩⟩
  · intro q
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (J • (⊤ : Submodule A M)) q
    refine ⟨LinearMap.toSpanSingleton A M m, ?_⟩
    change (J • (⊤ : Submodule A M)).mkQ (LinearMap.toSpanSingleton A M m 1) = _
    rw [LinearMap.toSpanSingleton_apply, one_smul]
  · intro g
    change (J • (⊤ : Submodule A M)).mkQ (g 1) = 0 ↔
      ∃ ψ : (Fin k → A) →ₗ[A] M, ψ.comp φ = g
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun hg1 ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩
    · have hex_vec : ∀ y ∈ J • (⊤ : Submodule A M), ∃ v : Fin k → M, ∑ i, gen i • v i = y := by
        intro y hy
        refine Submodule.smul_induction_on hy ?_ ?_
        · intro r hr x _
          obtain ⟨w, hw⟩ := hp ⟨r, hr⟩
          have hr_eq : r = ∑ i : Fin k, w i * gen i := by
            have hw_sum : w = ∑ i : Fin k, w i • Pi.single i 1 := by
              ext i; simp [Finset.sum_apply, Pi.single_apply]
            have h1 : r = (p w).1 := congrArg (fun z : J ↦ z.1) hw.symm
            rw [hw_sum, map_sum, Submodule.coe_sum] at h1
            rw [h1]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, SetLike.val_smul, smul_eq_mul]
          refine ⟨fun i ↦ w i • x, ?_⟩
          rw [hr_eq, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, mul_comm]
        · rintro y₁ y₂ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
          exact ⟨v₁ + v₂, by simp [smul_add, Finset.sum_add_distrib]⟩
      obtain ⟨v, hv⟩ := hex_vec (g 1) hg1
      let ψ : (Fin k → A) →ₗ[A] M :=
        { toFun u := ∑ i : Fin k, u i • v i
          map_add' u₁ u₂ := by simp [add_smul, Finset.sum_add_distrib]
          map_smul' a u := by simp [Finset.smul_sum, mul_smul] }
      refine ⟨ψ, LinearMap.ext fun c ↦ ?_⟩
      have hc : g c = c • g 1 := by simpa using map_smul g c (1 : A)
      rw [hc, ← hv, Finset.smul_sum]
      change ∑ i : Fin k, (c * gen i) • v i = ∑ i : Fin k, c • gen i • v i
      refine Finset.sum_congr rfl fun i _ ↦ mul_smul c (gen i) (v i)
    · rw [← hψ]
      change ψ (φ 1) ∈ J • (⊤ : Submodule A M)
      have hφ1 : φ 1 = ∑ i : Fin k, gen i • Pi.single i 1 := by
        ext i; simp [φ, Finset.sum_apply, Pi.single_apply]
      rw [hφ1, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem_smul (p (Pi.single i 1)).2 Submodule.mem_top

/-- The covariant `A`-linear functor `M ↦ Ext^i_A(N, M)` on `mod(A)` for `N ∈ mod(A)` and
`i : ℕ`. -/
noncomputable abbrev extFGFunctor {A : Type u} [CommRing A] [IsNoetherianRing A]
    (N : FGModuleCat.{u} A) (i : ℕ) : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A where
  obj M := FGModuleCat.of A (Ext N.obj M.obj i)
  map f := fgHomOfLinearMap (Ext.postcompOfLinear (Ext.mk₀ f.hom) A N.obj (add_zero i))
  map_id M := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext; intro x
    exact Ext.comp_mk₀_id x
  map_comp f g := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext; intro x
    change x.comp (Ext.mk₀ (f.hom ≫ g.hom)) (add_zero i) =
      (x.comp (Ext.mk₀ f.hom) (add_zero i)).comp (Ext.mk₀ g.hom) (add_zero i)
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

instance instAdditiveExtFGFunctor {A : Type u} [CommRing A] [IsNoetherianRing A]
    (N : FGModuleCat.{u} A) (i : ℕ) : (extFGFunctor N i).Additive where
  map_add {M₁ M₂ f g} := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext; intro x
    change x.comp (Ext.mk₀ (f.hom + g.hom)) (add_zero i) =
      x.comp (Ext.mk₀ f.hom) (add_zero i) + x.comp (Ext.mk₀ g.hom) (add_zero i)
    rw [Ext.mk₀_add, Ext.comp_add]

instance instLinearExtFGFunctor {A : Type u} [CommRing A] [IsNoetherianRing A]
    (N : FGModuleCat.{u} A) (i : ℕ) : Functor.Linear A (extFGFunctor N i) where
  map_smul {M₁ M₂ f a} := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext; intro x
    change x.comp (Ext.mk₀ (a • f.hom)) (add_zero i) = a • x.comp (Ext.mk₀ f.hom) (add_zero i)
    rw [Ext.mk₀_smul, Ext.comp_smul]

/-- Natural isomorphism `h_N ≅ Ext^0_A(N, -)` on `mod(A)`. -/
noncomputable def homFGIsoExtZero {A : Type u} [CommRing A] [IsNoetherianRing A]
    (N : FGModuleCat.{u} A) : homFGFunctor N ≅ extFGFunctor N 0 :=
  NatIso.ofComponents
    (fun M ↦ LinearEquiv.toFGModuleCatIso
      (ModuleCat.homLinearEquiv.symm.trans Ext.linearEquiv₀.symm))
    (fun {M₁ M₂} f ↦ by
      apply FGModuleCat.hom_ext
      apply LinearMap.ext; intro g
      change Ext.mk₀ (ModuleCat.ofHom (fgHomToLinearMap f ∘ₗ g)) =
        (Ext.mk₀ (ModuleCat.ofHom g)).comp (Ext.mk₀ f.hom) (add_zero 0)
      rw [Ext.mk₀_comp_mk₀]
      rfl)

/-- Every `Ext^i_A(N, -)` (`N ∈ mod(A)`, `i : ℕ`) is a coherent functor on `mod(A)` over a
Noetherian ring `A`. -/
theorem isCoherentFunctor_extFGFunctor {A : Type u} [CommRing A] [IsNoetherianRing A]
    (N : FGModuleCat.{u} A) (i : ℕ) : IsCoherentFunctor (extFGFunctor N i) := by
  induction i generalizing N with
  | zero =>
    exact (isRepresentableFunctor_iff.mpr ⟨N, ⟨homFGIsoExtZero N⟩⟩).isCoherentFunctor
  | succ i ih =>
    obtain ⟨P, _, _, _, _, f, surjf⟩ := Module.exists_finite_presentation A N.obj
    let S := f.shortComplexKer
    let exac : S.ShortExact := LinearMap.shortExact_shortComplexKer surjf
    let K_fg : FGModuleCat.{u} A := FGModuleCat.of A (LinearMap.ker f)
    let P_fg : FGModuleCat.{u} A := FGModuleCat.of A P
    cases i with
    | zero =>
      let δ₁ : extFGFunctor K_fg 0 ⟶ extFGFunctor N 1 :=
        { app M := fgHomOfLinearMap (exac.extClass.precompOfLinear A M.obj (add_comm 1 0))
          naturality {M₁ M₂} g := by
            apply FGModuleCat.hom_ext
            apply LinearMap.ext; intro x
            change exac.extClass.comp (x.comp (Ext.mk₀ g.hom) (add_zero 0)) (add_comm 1 0) =
              (exac.extClass.comp x (add_comm 1 0)).comp (Ext.mk₀ g.hom) (add_zero 1)
            exact (Ext.comp_assoc_of_third_deg_zero exac.extClass x (Ext.mk₀ g.hom)
              (add_comm 1 0)).symm }
      let φ : (K_fg : Type u) →ₗ[A] (P_fg : Type u) := S.f.hom
      refine isCoherentFunctor_iff_exists_linearMap.mpr
        ⟨P_fg, K_fg, φ, (homFGIsoExtZero K_fg).hom ≫ δ₁, fun M ↦ ⟨?_, ?_⟩⟩
      · have hδ_surj : Function.Surjective (fgHomToLinearMap (δ₁.app M)) :=
          fun y ↦ precomp_extClass_surjective_of_projective_X₂ M.obj exac 0 y
        exact hδ_surj.comp (FGModuleCat.isoToLinearEquiv ((homFGIsoExtZero K_fg).app M)).surjective
      · intro g
        change exac.extClass.comp (Ext.mk₀ (ModuleCat.ofHom (g : (K_fg : Type u) →ₗ[A] M) :
            S.X₁ ⟶ M.obj)) (add_comm 1 0) = 0 ↔
          ∃ ψ : (P_fg : Type u) →ₗ[A] M, ψ.comp φ = g
        refine ⟨fun hg ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩
        · obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ exac M.obj
            (Ext.mk₀ (ModuleCat.ofHom (g : (K_fg : Type u) →ₗ[A] M) : S.X₁ ⟶ M.obj))
            (add_comm 1 0) hg
          obtain ⟨ψ_hom, rfl⟩ := (Ext.mk₀_bijective S.X₂ M.obj).2 x₂
          refine ⟨ψ_hom.hom, ?_⟩
          rw [Ext.mk₀_comp_mk₀] at hx₂
          have hhom : S.f ≫ ψ_hom =
              (ModuleCat.ofHom (g : (K_fg : Type u) →ₗ[A] M) : S.X₁ ⟶ M.obj) :=
            (Ext.mk₀_bijective S.X₁ M.obj).1 hx₂
          exact congrArg ModuleCat.Hom.hom hhom
        · rw [← hψ]
          let ψ_hom : S.X₂ ⟶ M.obj := ModuleCat.ofHom (ψ : (P_fg : Type u) →ₗ[A] M)
          have hmk : (ModuleCat.ofHom (ψ.comp φ) : S.X₁ ⟶ M.obj) = S.f ≫ ψ_hom := rfl
          rw [hmk, ← Ext.mk₀_comp_mk₀]
          exact ShortComplex.ShortExact.extClass_comp_assoc exac (Ext.mk₀ ψ_hom)
    | succ m =>
      have hbij : ∀ M : FGModuleCat.{u} A,
          Function.Bijective (exac.extClass.precompOfLinear A M.obj (add_comm 1 (m + 1))) := by
        intro M
        refine ⟨?_, fun y ↦ precomp_extClass_surjective_of_projective_X₂ M.obj exac (m + 1) y⟩
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ exac M.obj x
          (add_comm 1 (m + 1)) hx
        have hx₂_zero : x₂ = 0 := Ext.eq_zero_of_projective x₂
        rw [← hx₂, hx₂_zero, Ext.comp_zero]
      let iso_shift : extFGFunctor K_fg (m + 1) ≅ extFGFunctor N (m + 2) :=
        NatIso.ofComponents
          (fun M ↦ LinearEquiv.toFGModuleCatIso
            (LinearEquiv.ofBijective
              (exac.extClass.precompOfLinear A M.obj (add_comm 1 (m + 1))) (hbij M)))
          (fun {M₁ M₂} g ↦ by
            apply FGModuleCat.hom_ext
            apply LinearMap.ext; intro x
            change exac.extClass.comp (x.comp (Ext.mk₀ g.hom) (add_zero (m + 1)))
                (add_comm 1 (m + 1)) =
              (exac.extClass.comp x (add_comm 1 (m + 1))).comp (Ext.mk₀ g.hom)
                (add_zero (m + 2))
            exact (Ext.comp_assoc_of_third_deg_zero exac.extClass x (Ext.mk₀ g.hom)
              (add_comm 1 (m + 1))).symm)
      exact (ih K_fg).of_iso iso_shift

end Papers.arxiv_2401_02751
