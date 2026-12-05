module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nil Mansuroglu, Bouzid Mosbahi,
   "Generalized derivations of BiHom-supertrialgebras", arXiv:2404.12112 (v1),
   https://arxiv.org/abs/2404.12112v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_12112.Structures

/-!
# Morphisms, Equivalences, Yau Twisting, and Direct Sums

Morphisms (both ungraded linear `IsLinearTrialgebraHom` and degree-zero graded
`BiHomSuperTrialgebraHom`), equivalences, bridges from associative supertrialgebras via Yau
twisting, and direct sums for BiHom-associative supertrialgebras.

## Main declarations

- `Papers.arxiv_2404_12112.IsLinearTrialgebraHom`: ungraded linear intertwining predicate
  matching Definition 2.3.
- `Papers.arxiv_2404_12112.BiHomSuperTrialgebraHom`: even graded morphisms of
  BiHom-associative supertrialgebras.
- `Papers.arxiv_2404_12112.BiHomSuperTrialgebraEquiv`: even graded equivalences of
  BiHom-associative supertrialgebras.
- `Papers.arxiv_2404_12112.AssocSuperTrialgebra.toHomSuperTrialgebra`,
  `Papers.arxiv_2404_12112.AssocSuperTrialgebra.equivHomSuperTrialgebraId`,
  `Papers.arxiv_2404_12112.AssocSuperTrialgebra.toBiHomSuperTrialgebra`,
  `Papers.arxiv_2404_12112.AssocSuperTrialgebra.yauTwist`: bridges and Yau twisting.
- `Papers.arxiv_2404_12112.BiHomSuperTrialgebra.directSum`: direct sum on `S₁ × S₂`.

## Source correspondence

- `main.tex` (`arXiv:2404.12112v1`):
  Section 2 (Remark 2.1 at lines 163–165, Definition 2.3 `\label{def1}` at lines 191–203, and
  the direct-sum construction in Proposition 2.6 at lines 296–315).

## Formalization Notes

- In Proposition 2.6 (`main.tex:302`), `(n₁ + m₁) ⊣ (n₂ + m₂)` writes `m₂ ⊣_M m₂` instead of
  `m₁ ⊣_M m₂`; `BiHomSuperTrialgebra.directSum` uses `T₂.dashv m₁ m₂` as required for bilinearity
  and used in the proof at `main.tex:322, 338`.
-/

public section

namespace Papers.arxiv_2404_12112

open Superalgebra

/-! ### Linear and graded morphisms -/

section LinearHom
variable {R S₁ S₂ S₃ : Type*} [CommRing R]
  [AddCommGroup S₁] [Module R S₁] [AddCommGroup S₂] [Module R S₂]
  [AddCommGroup S₃] [Module R S₃]
  {𝒮₁ : ZMod 2 → Submodule R S₁} {𝒮₂ : ZMod 2 → Submodule R S₂}
  {𝒮₃ : ZMod 2 → Submodule R S₃}

/-- An `R`-linear map `f : S₁ →ₗ[R] S₂` is a linear BiHom-trialgebra morphism from `T₁` to `T₂`
if it intertwines `gamma`, `xi`, `dashv`, `vdash`, and `botOp`. -/
def IsLinearTrialgebraHom (T₁ : BiHomSuperTrialgebra R 𝒮₁) (T₂ : BiHomSuperTrialgebra R 𝒮₂)
    (f : S₁ →ₗ[R] S₂) : Prop :=
  (∀ x : S₁, f (T₁.gamma x) = T₂.gamma (f x)) ∧
    (∀ x : S₁, f (T₁.xi x) = T₂.xi (f x)) ∧
    (∀ d q : S₁, f (T₁.dashv d q) = T₂.dashv (f d) (f q)) ∧
    (∀ d q : S₁, f (T₁.vdash d q) = T₂.vdash (f d) (f q)) ∧
    (∀ d q : S₁, f (T₁.botOp d q) = T₂.botOp (f d) (f q))

/-- Definitional unfolding of `IsLinearTrialgebraHom`. -/
theorem isLinearTrialgebraHom_def (T₁ : BiHomSuperTrialgebra R 𝒮₁)
    (T₂ : BiHomSuperTrialgebra R 𝒮₂) (f : S₁ →ₗ[R] S₂) :
    IsLinearTrialgebraHom T₁ T₂ f =
      ((∀ x : S₁, f (T₁.gamma x) = T₂.gamma (f x)) ∧
        (∀ x : S₁, f (T₁.xi x) = T₂.xi (f x)) ∧
        (∀ d q : S₁, f (T₁.dashv d q) = T₂.dashv (f d) (f q)) ∧
        (∀ d q : S₁, f (T₁.vdash d q) = T₂.vdash (f d) (f q)) ∧
        (∀ d q : S₁, f (T₁.botOp d q) = T₂.botOp (f d) (f q))) := by rfl

@[simp, grind =] theorem isLinearTrialgebraHom_iff {T₁ : BiHomSuperTrialgebra R 𝒮₁}
    {T₂ : BiHomSuperTrialgebra R 𝒮₂} {f : S₁ →ₗ[R] S₂} :
    IsLinearTrialgebraHom T₁ T₂ f ↔
      (∀ x : S₁, f (T₁.gamma x) = T₂.gamma (f x)) ∧
        (∀ x : S₁, f (T₁.xi x) = T₂.xi (f x)) ∧
        (∀ d q : S₁, f (T₁.dashv d q) = T₂.dashv (f d) (f q)) ∧
        (∀ d q : S₁, f (T₁.vdash d q) = T₂.vdash (f d) (f q)) ∧
        (∀ d q : S₁, f (T₁.botOp d q) = T₂.botOp (f d) (f q)) := by rfl

/-- The identity linear map satisfies `IsLinearTrialgebraHom`. -/
theorem isLinearTrialgebraHom_id (T : BiHomSuperTrialgebra R 𝒮₁) :
    IsLinearTrialgebraHom T T LinearMap.id :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition of linear BiHom-trialgebra morphisms satisfies `IsLinearTrialgebraHom`. -/
theorem IsLinearTrialgebraHom.comp {T₁ : BiHomSuperTrialgebra R 𝒮₁}
    {T₂ : BiHomSuperTrialgebra R 𝒮₂} {T₃ : BiHomSuperTrialgebra R 𝒮₃}
    {g : S₂ →ₗ[R] S₃} {f : S₁ →ₗ[R] S₂}
    (hg : IsLinearTrialgebraHom T₂ T₃ g) (hf : IsLinearTrialgebraHom T₁ T₂ f) :
    IsLinearTrialgebraHom T₁ T₃ (g.comp f) :=
  ⟨fun x ↦ by simp only [LinearMap.comp_apply, hf.1, hg.1],
   fun x ↦ by simp only [LinearMap.comp_apply, hf.2.1, hg.2.1],
   fun d q ↦ by simp only [LinearMap.comp_apply, hf.2.2.1, hg.2.2.1],
   fun d q ↦ by simp only [LinearMap.comp_apply, hf.2.2.2.1, hg.2.2.2.1],
   fun d q ↦ by simp only [LinearMap.comp_apply, hf.2.2.2.2, hg.2.2.2.2]⟩

end LinearHom

/-- A morphism of BiHom-associative supertrialgebras is an even `R`-linear map intertwining
`gamma`, `xi`, `dashv`, `vdash`, and `botOp`. -/
structure BiHomSuperTrialgebraHom {R S₁ S₂ : Type*} [CommRing R]
    [AddCommGroup S₁] [Module R S₁] [AddCommGroup S₂] [Module R S₂]
    {𝒮₁ : ZMod 2 → Submodule R S₁} {𝒮₂ : ZMod 2 → Submodule R S₂}
    (T₁ : BiHomSuperTrialgebra R 𝒮₁) (T₂ : BiHomSuperTrialgebra R 𝒮₂) where
  /-- Underlying `R`-linear map. -/
  toLinearMap : S₁ →ₗ[R] S₂
  /-- Degree-zero homogeneity. -/
  homogeneous' : TauCeti.LinearMap.IsHomogeneous toLinearMap 𝒮₁ 𝒮₂ 0
  /-- Intertwining with `gamma`. -/
  map_gamma' : ∀ x : S₁, toLinearMap (T₁.gamma x) = T₂.gamma (toLinearMap x)
  /-- Intertwining with `xi`. -/
  map_xi' : ∀ x : S₁, toLinearMap (T₁.xi x) = T₂.xi (toLinearMap x)
  /-- Preservation of `dashv`. -/
  map_dashv' : ∀ d q : S₁, toLinearMap (T₁.dashv d q) = T₂.dashv (toLinearMap d) (toLinearMap q)
  /-- Preservation of `vdash`. -/
  map_vdash' : ∀ d q : S₁, toLinearMap (T₁.vdash d q) = T₂.vdash (toLinearMap d) (toLinearMap q)
  /-- Preservation of `botOp`. -/
  map_botOp' : ∀ d q : S₁, toLinearMap (T₁.botOp d q) = T₂.botOp (toLinearMap d) (toLinearMap q)

namespace BiHomSuperTrialgebraHom
section Basic
variable {R S₁ S₂ S₃ : Type*} [CommRing R]
  [AddCommGroup S₁] [Module R S₁] [AddCommGroup S₂] [Module R S₂]
  [AddCommGroup S₃] [Module R S₃]
  {𝒮₁ : ZMod 2 → Submodule R S₁} {𝒮₂ : ZMod 2 → Submodule R S₂}
  {𝒮₃ : ZMod 2 → Submodule R S₃}
  {T₁ : BiHomSuperTrialgebra R 𝒮₁} {T₂ : BiHomSuperTrialgebra R 𝒮₂}
  {T₃ : BiHomSuperTrialgebra R 𝒮₃}

/-- `toLinearMap` is injective on `BiHomSuperTrialgebraHom`. -/
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : BiHomSuperTrialgebraHom T₁ T₂ → S₁ →ₗ[R] S₂) := by
  rintro ⟨f, _, _, _, _, _, _⟩ ⟨g, _, _, _, _, _, _⟩ h; cases h; rfl

instance instFunLike : FunLike (BiHomSuperTrialgebraHom T₁ T₂) S₁ S₂ where
  coe f := f.toLinearMap
  coe_injective _ _ h := toLinearMap_injective (LinearMap.ext fun x ↦ congrFun h x)

instance instLinearMapClass : LinearMapClass (BiHomSuperTrialgebraHom T₁ T₂) R S₁ S₂ where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

instance instCoeOutLinearMap : CoeOut (BiHomSuperTrialgebraHom T₁ T₂) (S₁ →ₗ[R] S₂) :=
  ⟨toLinearMap⟩

@[simp] theorem coe_toLinearMap (f : BiHomSuperTrialgebraHom T₁ T₂) : ⇑f.toLinearMap = f := rfl
@[simp] theorem coe_mk (f : S₁ →ₗ[R] S₂) (h₀ hγ hξ h₁ h₂ h₃) :
    ⇑(BiHomSuperTrialgebraHom.mk f h₀ hγ hξ h₁ h₂ h₃ : BiHomSuperTrialgebraHom T₁ T₂) = f := rfl
@[ext] theorem ext {f g : BiHomSuperTrialgebraHom T₁ T₂} (h : ∀ x : S₁, f x = g x) : f = g :=
  toLinearMap_injective (LinearMap.ext h)
/-- Homogeneity of a morphism of BiHom-associative supertrialgebras. -/
theorem homogeneous (f : BiHomSuperTrialgebraHom T₁ T₂) :
    TauCeti.LinearMap.IsHomogeneous f.toLinearMap 𝒮₁ 𝒮₂ 0 := f.homogeneous'
/-- Underlying linear map satisfies `IsLinearTrialgebraHom`. -/
theorem isLinearTrialgebraHom (f : BiHomSuperTrialgebraHom T₁ T₂) :
    IsLinearTrialgebraHom T₁ T₂ f.toLinearMap :=
  ⟨f.map_gamma', f.map_xi', f.map_dashv', f.map_vdash', f.map_botOp'⟩
/-- A morphism preserves homogeneous parity subspaces. -/
theorem map_mem (f : BiHomSuperTrialgebraHom T₁ T₂) {i : ZMod 2} {x : S₁} (hx : x ∈ 𝒮₁ i) :
    f x ∈ 𝒮₂ i := by
  have h := f.homogeneous'.map_mem hx; rwa [add_zero] at h
@[simp, grind =] theorem map_gamma (f : BiHomSuperTrialgebraHom T₁ T₂) (x : S₁) :
    f (T₁.gamma x) = T₂.gamma (f x) := f.map_gamma' x
@[simp, grind =] theorem map_xi (f : BiHomSuperTrialgebraHom T₁ T₂) (x : S₁) :
    f (T₁.xi x) = T₂.xi (f x) := f.map_xi' x
@[simp, grind =] theorem map_dashv (f : BiHomSuperTrialgebraHom T₁ T₂) (d q : S₁) :
    f (T₁.dashv d q) = T₂.dashv (f d) (f q) := f.map_dashv' d q
@[simp, grind =] theorem map_vdash (f : BiHomSuperTrialgebraHom T₁ T₂) (d q : S₁) :
    f (T₁.vdash d q) = T₂.vdash (f d) (f q) := f.map_vdash' d q
@[simp, grind =] theorem map_botOp (f : BiHomSuperTrialgebraHom T₁ T₂) (d q : S₁) :
    f (T₁.botOp d q) = T₂.botOp (f d) (f q) := f.map_botOp' d q

/-- The identity morphism on a `BiHomSuperTrialgebra`. -/
def id (T : BiHomSuperTrialgebra R 𝒮₁) : BiHomSuperTrialgebraHom T T where
  toLinearMap := LinearMap.id; homogeneous' := TauCeti.LinearMap.isHomogeneous_id 𝒮₁
  map_gamma' _ := rfl; map_xi' _ := rfl; map_dashv' _ _ := rfl; map_vdash' _ _ := rfl
  map_botOp' _ _ := rfl
@[simp, grind =] theorem id_apply (T : BiHomSuperTrialgebra R 𝒮₁) (x : S₁) : id T x = x := by rfl
@[simp] theorem toLinearMap_id (T : BiHomSuperTrialgebra R 𝒮₁) :
    (id T).toLinearMap = LinearMap.id := by rfl

/-- Composition of morphisms of BiHom-associative supertrialgebras. -/
def comp (g : BiHomSuperTrialgebraHom T₂ T₃) (f : BiHomSuperTrialgebraHom T₁ T₂) :
    BiHomSuperTrialgebraHom T₁ T₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  homogeneous' := by simpa only [add_zero] using g.homogeneous'.comp f.homogeneous'
  map_gamma' _ := by simp
  map_xi' _ := by simp
  map_dashv' _ _ := by simp
  map_vdash' _ _ := by simp
  map_botOp' _ _ := by simp
@[simp, grind =] theorem comp_apply (g : BiHomSuperTrialgebraHom T₂ T₃)
    (f : BiHomSuperTrialgebraHom T₁ T₂) (x : S₁) : g.comp f x = g (f x) := by rfl
@[simp] theorem toLinearMap_comp (g : BiHomSuperTrialgebraHom T₂ T₃)
    (f : BiHomSuperTrialgebraHom T₁ T₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := by rfl
@[simp] theorem id_comp (f : BiHomSuperTrialgebraHom T₁ T₂) : (id T₂).comp f = f := by ext; rfl
@[simp] theorem comp_id (f : BiHomSuperTrialgebraHom T₁ T₂) : f.comp (id T₁) = f := by ext; rfl
/-- Associativity of morphism composition. -/
theorem comp_assoc {S₄ : Type*} [AddCommGroup S₄] [Module R S₄] {𝒮₄ : ZMod 2 → Submodule R S₄}
    {T₄ : BiHomSuperTrialgebra R 𝒮₄} (h : BiHomSuperTrialgebraHom T₃ T₄)
    (g : BiHomSuperTrialgebraHom T₂ T₃) (f : BiHomSuperTrialgebraHom T₁ T₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

end Basic
end BiHomSuperTrialgebraHom

/-- An isomorphism (equivalence) of BiHom-associative supertrialgebras. -/
structure BiHomSuperTrialgebraEquiv {R S₁ S₂ : Type*} [CommRing R]
    [AddCommGroup S₁] [Module R S₁] [AddCommGroup S₂] [Module R S₂]
    {𝒮₁ : ZMod 2 → Submodule R S₁} {𝒮₂ : ZMod 2 → Submodule R S₂}
    (T₁ : BiHomSuperTrialgebra R 𝒮₁) (T₂ : BiHomSuperTrialgebra R 𝒮₂) where
  /-- Underlying `R`-linear equivalence. -/
  toLinearEquiv : S₁ ≃ₗ[R] S₂
  /-- Forward degree-zero homogeneity. -/
  homogeneous_toFun' : TauCeti.LinearMap.IsHomogeneous toLinearEquiv.toLinearMap 𝒮₁ 𝒮₂ 0
  /-- Inverse degree-zero homogeneity. -/
  homogeneous_invFun' : TauCeti.LinearMap.IsHomogeneous toLinearEquiv.symm.toLinearMap 𝒮₂ 𝒮₁ 0
  /-- Intertwining with `gamma`. -/
  map_gamma' : ∀ x : S₁, toLinearEquiv (T₁.gamma x) = T₂.gamma (toLinearEquiv x)
  /-- Intertwining with `xi`. -/
  map_xi' : ∀ x : S₁, toLinearEquiv (T₁.xi x) = T₂.xi (toLinearEquiv x)
  /-- Preservation of `dashv`. -/
  map_dashv' : ∀ d q : S₁, toLinearEquiv (T₁.dashv d q) =
    T₂.dashv (toLinearEquiv d) (toLinearEquiv q)
  /-- Preservation of `vdash`. -/
  map_vdash' : ∀ d q : S₁, toLinearEquiv (T₁.vdash d q) =
    T₂.vdash (toLinearEquiv d) (toLinearEquiv q)
  /-- Preservation of `botOp`. -/
  map_botOp' : ∀ d q : S₁, toLinearEquiv (T₁.botOp d q) =
    T₂.botOp (toLinearEquiv d) (toLinearEquiv q)

namespace BiHomSuperTrialgebraEquiv
section Basic
variable {R S₁ S₂ S₃ : Type*} [CommRing R]
  [AddCommGroup S₁] [Module R S₁] [AddCommGroup S₂] [Module R S₂]
  [AddCommGroup S₃] [Module R S₃]
  {𝒮₁ : ZMod 2 → Submodule R S₁} {𝒮₂ : ZMod 2 → Submodule R S₂}
  {𝒮₃ : ZMod 2 → Submodule R S₃}
  {T₁ : BiHomSuperTrialgebra R 𝒮₁} {T₂ : BiHomSuperTrialgebra R 𝒮₂}
  {T₃ : BiHomSuperTrialgebra R 𝒮₃}

/-- `toLinearEquiv` is injective on `BiHomSuperTrialgebraEquiv`. -/
theorem toLinearEquiv_injective :
    Function.Injective (toLinearEquiv : BiHomSuperTrialgebraEquiv T₁ T₂ → S₁ ≃ₗ[R] S₂) := by
  rintro ⟨e₁, _, _, _, _, _, _, _⟩ ⟨e₂, _, _, _, _, _, _, _⟩ h; cases h; rfl

instance instEquivLike : EquivLike (BiHomSuperTrialgebraEquiv T₁ T₂) S₁ S₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' _ _ h _ := toLinearEquiv_injective (LinearEquiv.ext fun x ↦ congrFun h x)

instance instLinearEquivClass : LinearEquivClass (BiHomSuperTrialgebraEquiv T₁ T₂) R S₁ S₂ where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

instance instCoeOutLinearEquiv : CoeOut (BiHomSuperTrialgebraEquiv T₁ T₂) (S₁ ≃ₗ[R] S₂) :=
  ⟨toLinearEquiv⟩

/-- View a `BiHomSuperTrialgebraEquiv` as a `BiHomSuperTrialgebraHom`. -/
def toHom (e : BiHomSuperTrialgebraEquiv T₁ T₂) : BiHomSuperTrialgebraHom T₁ T₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap; homogeneous' := e.homogeneous_toFun'
  map_gamma' := e.map_gamma'; map_xi' := e.map_xi'
  map_dashv' := e.map_dashv'; map_vdash' := e.map_vdash'; map_botOp' := e.map_botOp'

instance instCoeOutHom : CoeOut (BiHomSuperTrialgebraEquiv T₁ T₂) (BiHomSuperTrialgebraHom T₁ T₂) :=
  ⟨toHom⟩

@[simp] theorem coe_toLinearEquiv (e : BiHomSuperTrialgebraEquiv T₁ T₂) :
    ⇑e.toLinearEquiv = e := rfl
@[simp] theorem coe_toHom (e : BiHomSuperTrialgebraEquiv T₁ T₂) : ⇑e.toHom = e := by rfl
@[simp, grind =] theorem toHom_apply (e : BiHomSuperTrialgebraEquiv T₁ T₂) (x : S₁) :
    e.toHom x = e x := by rfl
@[simp] theorem coe_mk (e : S₁ ≃ₗ[R] S₂) (h₀ h₀' hγ hξ h₁ h₂ h₃) :
    ⇑(BiHomSuperTrialgebraEquiv.mk e h₀ h₀' hγ hξ h₁ h₂ h₃ :
      BiHomSuperTrialgebraEquiv T₁ T₂) = e := rfl
@[ext] theorem ext {e₁ e₂ : BiHomSuperTrialgebraEquiv T₁ T₂} (h : ∀ x : S₁, e₁ x = e₂ x) :
    e₁ = e₂ := toLinearEquiv_injective (LinearEquiv.ext h)
/-- Forward homogeneity of an equivalence. -/
theorem homogeneous_toFun (e : BiHomSuperTrialgebraEquiv T₁ T₂) :
    TauCeti.LinearMap.IsHomogeneous e.toLinearEquiv.toLinearMap 𝒮₁ 𝒮₂ 0 := e.homogeneous_toFun'
/-- Inverse homogeneity of an equivalence. -/
theorem homogeneous_invFun (e : BiHomSuperTrialgebraEquiv T₁ T₂) :
    TauCeti.LinearMap.IsHomogeneous e.toLinearEquiv.symm.toLinearMap 𝒮₂ 𝒮₁ 0 :=
  e.homogeneous_invFun'
/-- An equivalence maps `𝒮₁ i` into `𝒮₂ i`. -/
theorem map_mem (e : BiHomSuperTrialgebraEquiv T₁ T₂) {i : ZMod 2} {x : S₁} (hx : x ∈ 𝒮₁ i) :
    e x ∈ 𝒮₂ i := by
  have h := e.homogeneous_toFun'.map_mem hx; rwa [add_zero] at h
/-- An equivalence maps `𝒮₂ i` back into `𝒮₁ i` under `invFun`. -/
theorem map_symm_mem (e : BiHomSuperTrialgebraEquiv T₁ T₂) {i : ZMod 2} {y : S₂}
    (hy : y ∈ 𝒮₂ i) : e.toLinearEquiv.symm y ∈ 𝒮₁ i := by
  have h := e.homogeneous_invFun'.map_mem hy; rwa [add_zero] at h
@[simp, grind =] theorem map_gamma (e : BiHomSuperTrialgebraEquiv T₁ T₂) (x : S₁) :
    e (T₁.gamma x) = T₂.gamma (e x) := e.map_gamma' x
@[simp, grind =] theorem map_xi (e : BiHomSuperTrialgebraEquiv T₁ T₂) (x : S₁) :
    e (T₁.xi x) = T₂.xi (e x) := e.map_xi' x
@[simp, grind =] theorem map_dashv (e : BiHomSuperTrialgebraEquiv T₁ T₂) (d q : S₁) :
    e (T₁.dashv d q) = T₂.dashv (e d) (e q) := e.map_dashv' d q
@[simp, grind =] theorem map_vdash (e : BiHomSuperTrialgebraEquiv T₁ T₂) (d q : S₁) :
    e (T₁.vdash d q) = T₂.vdash (e d) (e q) := e.map_vdash' d q
@[simp, grind =] theorem map_botOp (e : BiHomSuperTrialgebraEquiv T₁ T₂) (d q : S₁) :
    e (T₁.botOp d q) = T₂.botOp (e d) (e q) := e.map_botOp' d q

/-- Identity equivalence on a `BiHomSuperTrialgebra`. -/
@[refl] def refl (T : BiHomSuperTrialgebra R 𝒮₁) : BiHomSuperTrialgebraEquiv T T where
  toLinearEquiv := LinearEquiv.refl R S₁
  homogeneous_toFun' := TauCeti.LinearMap.isHomogeneous_id 𝒮₁
  homogeneous_invFun' := TauCeti.LinearMap.isHomogeneous_id 𝒮₁
  map_gamma' _ := rfl; map_xi' _ := rfl; map_dashv' _ _ := rfl; map_vdash' _ _ := rfl
  map_botOp' _ _ := rfl
@[simp, grind =] theorem refl_apply (T : BiHomSuperTrialgebra R 𝒮₁) (x : S₁) :
    refl T x = x := by rfl
@[simp] theorem toLinearEquiv_refl (T : BiHomSuperTrialgebra R 𝒮₁) :
    (refl T).toLinearEquiv = LinearEquiv.refl R S₁ := by rfl
@[simp] theorem toHom_refl (T : BiHomSuperTrialgebra R 𝒮₁) :
    (refl T).toHom = BiHomSuperTrialgebraHom.id T := by ext; rfl

/-- Inverse of an equivalence of BiHom-associative supertrialgebras. -/
@[symm] def symm (e : BiHomSuperTrialgebraEquiv T₁ T₂) : BiHomSuperTrialgebraEquiv T₂ T₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  homogeneous_toFun' := e.homogeneous_invFun'; homogeneous_invFun' := e.homogeneous_toFun'
  map_gamma' _ := e.toLinearEquiv.symm_apply_eq.mpr
    ((e.map_gamma' _).trans (congrArg T₂.gamma (e.toLinearEquiv.apply_symm_apply _))).symm
  map_xi' _ := e.toLinearEquiv.symm_apply_eq.mpr
    ((e.map_xi' _).trans (congrArg T₂.xi (e.toLinearEquiv.apply_symm_apply _))).symm
  map_dashv' _ _ := e.toLinearEquiv.symm_apply_eq.mpr
    ((e.map_dashv' _ _).trans
      (congrArg₂ (T₂.dashv · ·) (e.toLinearEquiv.apply_symm_apply _)
        (e.toLinearEquiv.apply_symm_apply _))).symm
  map_vdash' _ _ := e.toLinearEquiv.symm_apply_eq.mpr
    ((e.map_vdash' _ _).trans
      (congrArg₂ (T₂.vdash · ·) (e.toLinearEquiv.apply_symm_apply _)
        (e.toLinearEquiv.apply_symm_apply _))).symm
  map_botOp' _ _ := e.toLinearEquiv.symm_apply_eq.mpr
    ((e.map_botOp' _ _).trans
      (congrArg₂ (T₂.botOp · ·) (e.toLinearEquiv.apply_symm_apply _)
        (e.toLinearEquiv.apply_symm_apply _))).symm
@[simp, grind =] theorem symm_symm (e : BiHomSuperTrialgebraEquiv T₁ T₂) : e.symm.symm = e := by
  ext; rfl
@[simp, grind =] theorem apply_symm_apply (e : BiHomSuperTrialgebraEquiv T₁ T₂) (x : S₂) :
    e (e.symm x) = x := e.toLinearEquiv.apply_symm_apply x
@[simp, grind =] theorem symm_apply_apply (e : BiHomSuperTrialgebraEquiv T₁ T₂) (x : S₁) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x
theorem symm_apply_eq (e : BiHomSuperTrialgebraEquiv T₁ T₂) {x : S₂} {y : S₁} :
    e.symm x = y ↔ x = e y := e.toLinearEquiv.symm_apply_eq
theorem eq_symm_apply (e : BiHomSuperTrialgebraEquiv T₁ T₂) {x : S₂} {y : S₁} :
    y = e.symm x ↔ e y = x := e.toLinearEquiv.eq_symm_apply
@[simp, grind =] theorem refl_symm (T : BiHomSuperTrialgebra R 𝒮₁) :
    (refl T).symm = refl T := by ext; rfl
@[simp] theorem toLinearEquiv_symm (e : BiHomSuperTrialgebraEquiv T₁ T₂) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := by rfl

/-- Composition of equivalences of BiHom-associative supertrialgebras. -/
@[trans] def trans (e₁ : BiHomSuperTrialgebraEquiv T₁ T₂) (e₂ : BiHomSuperTrialgebraEquiv T₂ T₃) :
    BiHomSuperTrialgebraEquiv T₁ T₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  homogeneous_toFun' := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    simpa only [add_zero, LinearEquiv.coe_coe, LinearEquiv.trans_apply] using
      e₂.homogeneous_toFun'.map_mem (e₁.homogeneous_toFun'.map_mem hx)
  homogeneous_invFun' := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    simpa only [add_zero, LinearEquiv.coe_coe, LinearEquiv.trans_symm,
      LinearEquiv.trans_apply] using
      e₁.homogeneous_invFun'.map_mem (e₂.homogeneous_invFun'.map_mem hx)
  map_gamma' _ := by simp [e₁.map_gamma', e₂.map_gamma']
  map_xi' _ := by simp [e₁.map_xi', e₂.map_xi']
  map_dashv' _ _ := by simp [e₁.map_dashv', e₂.map_dashv']
  map_vdash' _ _ := by simp [e₁.map_vdash', e₂.map_vdash']
  map_botOp' _ _ := by simp [e₁.map_botOp', e₂.map_botOp']
@[simp, grind =] theorem trans_apply (e₁ : BiHomSuperTrialgebraEquiv T₁ T₂)
    (e₂ : BiHomSuperTrialgebraEquiv T₂ T₃) (x : S₁) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl
@[simp, grind =] theorem self_trans_symm (e : BiHomSuperTrialgebraEquiv T₁ T₂) :
    e.trans e.symm = refl T₁ := by ext x; simp
@[simp, grind =] theorem symm_trans_self (e : BiHomSuperTrialgebraEquiv T₁ T₂) :
    e.symm.trans e = refl T₂ := by ext x; simp
@[simp, grind =] theorem symm_trans (e₁ : BiHomSuperTrialgebraEquiv T₁ T₂)
    (e₂ : BiHomSuperTrialgebraEquiv T₂ T₃) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := by ext; rfl
@[simp] theorem toLinearEquiv_trans (e₁ : BiHomSuperTrialgebraEquiv T₁ T₂)
    (e₂ : BiHomSuperTrialgebraEquiv T₂ T₃) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := by rfl
@[simp] theorem toHom_trans (e₁ : BiHomSuperTrialgebraEquiv T₁ T₂)
    (e₂ : BiHomSuperTrialgebraEquiv T₂ T₃) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := by ext; rfl
/-- Associativity of equivalence composition. -/
theorem trans_assoc {S₄ : Type*} [AddCommGroup S₄] [Module R S₄] {𝒮₄ : ZMod 2 → Submodule R S₄}
    {T₄ : BiHomSuperTrialgebra R 𝒮₄} (e₁ : BiHomSuperTrialgebraEquiv T₁ T₂)
    (e₂ : BiHomSuperTrialgebraEquiv T₂ T₃) (e₃ : BiHomSuperTrialgebraEquiv T₃ T₄) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext; rfl
@[simp] theorem refl_trans (e : BiHomSuperTrialgebraEquiv T₁ T₂) :
    (refl T₁).trans e = e := by ext; rfl
@[simp] theorem trans_refl (e : BiHomSuperTrialgebraEquiv T₁ T₂) :
    e.trans (refl T₂) = e := by ext; rfl

end Basic
end BiHomSuperTrialgebraEquiv

/-! ### Canonical bridges and Yau twisting -/

namespace AssocSuperTrialgebra
section Bridges
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}

/-- Any `AssocSuperTrialgebra` is a `HomSuperTrialgebra` with twisting map `LinearMap.id`. -/
def toHomSuperTrialgebra (A : AssocSuperTrialgebra R 𝒮) : HomSuperTrialgebra R 𝒮 where
  dashv := A.dashv; vdash := A.vdash; botOp := A.botOp
  even_dashv := A.even_dashv; even_vdash := A.even_vdash; even_botOp := A.even_botOp
  gamma := LinearMap.id; even_gamma := TauCeti.LinearMap.isHomogeneous_id 𝒮
  gamma_dashv _ _ := rfl; gamma_vdash _ _ := rfl; gamma_botOp _ _ := rfl
  dashv_dashv_eq_dashv_dashv := A.dashv_dashv_eq_dashv_dashv
  dashv_dashv_eq_dashv_vdash := A.dashv_dashv_eq_dashv_vdash
  dashv_dashv_eq_dashv_botOp := A.dashv_dashv_eq_dashv_botOp
  vdash_dashv_eq_vdash_dashv := A.vdash_dashv_eq_vdash_dashv
  botOp_dashv_eq_botOp_dashv := A.botOp_dashv_eq_botOp_dashv
  dashv_vdash_eq_vdash_vdash := A.dashv_vdash_eq_vdash_vdash
  vdash_vdash_eq_vdash_vdash := A.vdash_vdash_eq_vdash_vdash
  botOp_vdash_eq_vdash_vdash := A.botOp_vdash_eq_vdash_vdash
  dashv_botOp_eq_botOp_vdash := A.dashv_botOp_eq_botOp_vdash
  vdash_botOp_eq_vdash_botOp := A.vdash_botOp_eq_vdash_botOp
  botOp_botOp_eq_botOp_botOp := A.botOp_botOp_eq_botOp_botOp
@[simp, grind =] theorem toHomSuperTrialgebra_dashv (A : AssocSuperTrialgebra R 𝒮) :
    A.toHomSuperTrialgebra.dashv = A.dashv := by rfl
@[simp, grind =] theorem toHomSuperTrialgebra_vdash (A : AssocSuperTrialgebra R 𝒮) :
    A.toHomSuperTrialgebra.vdash = A.vdash := by rfl
@[simp, grind =] theorem toHomSuperTrialgebra_botOp (A : AssocSuperTrialgebra R 𝒮) :
    A.toHomSuperTrialgebra.botOp = A.botOp := by rfl
@[simp, grind =] theorem toHomSuperTrialgebra_gamma (A : AssocSuperTrialgebra R 𝒮) :
    A.toHomSuperTrialgebra.gamma = LinearMap.id := by rfl

/-- `AssocSuperTrialgebra` is equivalent to `HomSuperTrialgebra` with `gamma = LinearMap.id`. -/
def equivHomSuperTrialgebraId :
    AssocSuperTrialgebra R 𝒮 ≃ {H : HomSuperTrialgebra R 𝒮 // H.gamma = LinearMap.id} where
  toFun A := ⟨A.toHomSuperTrialgebra, rfl⟩
  invFun H :=
    { dashv := H.1.dashv, vdash := H.1.vdash, botOp := H.1.botOp
      even_dashv := H.1.even_dashv, even_vdash := H.1.even_vdash, even_botOp := H.1.even_botOp
      dashv_dashv_eq_dashv_dashv := fun d q y ↦ by
        simpa [H.2] using H.1.dashv_dashv_eq_dashv_dashv d q y
      dashv_dashv_eq_dashv_vdash := fun d q y ↦ by
        simpa [H.2] using H.1.dashv_dashv_eq_dashv_vdash d q y
      dashv_dashv_eq_dashv_botOp := fun d q y ↦ by
        simpa [H.2] using H.1.dashv_dashv_eq_dashv_botOp d q y
      vdash_dashv_eq_vdash_dashv := fun d q y ↦ by
        simpa [H.2] using H.1.vdash_dashv_eq_vdash_dashv d q y
      botOp_dashv_eq_botOp_dashv := fun d q y ↦ by
        simpa [H.2] using H.1.botOp_dashv_eq_botOp_dashv d q y
      dashv_vdash_eq_vdash_vdash := fun d q y ↦ by
        simpa [H.2] using H.1.dashv_vdash_eq_vdash_vdash d q y
      vdash_vdash_eq_vdash_vdash := fun d q y ↦ by
        simpa [H.2] using H.1.vdash_vdash_eq_vdash_vdash d q y
      botOp_vdash_eq_vdash_vdash := fun d q y ↦ by
        simpa [H.2] using H.1.botOp_vdash_eq_vdash_vdash d q y
      dashv_botOp_eq_botOp_vdash := fun d q y ↦ by
        simpa [H.2] using H.1.dashv_botOp_eq_botOp_vdash d q y
      vdash_botOp_eq_vdash_botOp := fun d q y ↦ by
        simpa [H.2] using H.1.vdash_botOp_eq_vdash_botOp d q y
      botOp_botOp_eq_botOp_botOp := fun d q y ↦ by
        simpa [H.2] using H.1.botOp_botOp_eq_botOp_botOp d q y }
  left_inv A := by ext <;> rfl
  right_inv H := Subtype.ext <| by
    rcases H with ⟨⟨_, _, _, _, _, _, γ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, hγ⟩
    dsimp only at hγ ⊢; subst hγ; rfl

/-- Any `AssocSuperTrialgebra` becomes a `BiHomSuperTrialgebra` with `γ = ξ = LinearMap.id`. -/
def toBiHomSuperTrialgebra (A : AssocSuperTrialgebra R 𝒮) : BiHomSuperTrialgebra R 𝒮 where
  dashv := A.dashv; vdash := A.vdash; botOp := A.botOp
  even_dashv := A.even_dashv; even_vdash := A.even_vdash; even_botOp := A.even_botOp
  gamma := LinearMap.id; xi := LinearMap.id
  even_gamma := TauCeti.LinearMap.isHomogeneous_id 𝒮
  even_xi := TauCeti.LinearMap.isHomogeneous_id 𝒮
  gamma_comp_xi := rfl
  dashv_dashv_eq_dashv_dashv := A.dashv_dashv_eq_dashv_dashv
  dashv_dashv_eq_dashv_vdash := A.dashv_dashv_eq_dashv_vdash
  dashv_dashv_eq_dashv_botOp := A.dashv_dashv_eq_dashv_botOp
  vdash_dashv_eq_vdash_dashv := A.vdash_dashv_eq_vdash_dashv
  botOp_dashv_eq_botOp_dashv := A.botOp_dashv_eq_botOp_dashv
  dashv_vdash_eq_vdash_vdash := A.dashv_vdash_eq_vdash_vdash
  vdash_vdash_eq_vdash_vdash := A.vdash_vdash_eq_vdash_vdash
  botOp_vdash_eq_vdash_vdash := A.botOp_vdash_eq_vdash_vdash
  dashv_botOp_eq_botOp_vdash := A.dashv_botOp_eq_botOp_vdash
  vdash_botOp_eq_vdash_botOp := A.vdash_botOp_eq_vdash_botOp
  botOp_botOp_eq_botOp_botOp := A.botOp_botOp_eq_botOp_botOp
@[simp, grind =] theorem toBiHomSuperTrialgebra_dashv (A : AssocSuperTrialgebra R 𝒮) :
    A.toBiHomSuperTrialgebra.dashv = A.dashv := by rfl
@[simp, grind =] theorem toBiHomSuperTrialgebra_vdash (A : AssocSuperTrialgebra R 𝒮) :
    A.toBiHomSuperTrialgebra.vdash = A.vdash := by rfl
@[simp, grind =] theorem toBiHomSuperTrialgebra_botOp (A : AssocSuperTrialgebra R 𝒮) :
    A.toBiHomSuperTrialgebra.botOp = A.botOp := by rfl
@[simp, grind =] theorem toBiHomSuperTrialgebra_gamma (A : AssocSuperTrialgebra R 𝒮) :
    A.toBiHomSuperTrialgebra.gamma = LinearMap.id := by rfl
@[simp, grind =] theorem toBiHomSuperTrialgebra_xi (A : AssocSuperTrialgebra R 𝒮) :
    A.toBiHomSuperTrialgebra.xi = LinearMap.id := by rfl

/-- `AssocSuperTrialgebra.toBiHomSuperTrialgebra` is always multiplicative. -/
theorem isMultiplicative_toBiHomSuperTrialgebra (A : AssocSuperTrialgebra R 𝒮) :
    A.toBiHomSuperTrialgebra.IsMultiplicative :=
  BiHomSuperTrialgebra.isMultiplicative_iff.mpr
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Yau twist of an associative supertrialgebra `A` by commuting even endomorphisms `γ, ξ` that
preserve `A.dashv`, `A.vdash`, and `A.botOp`: `d ∘' v = A.∘ (γ d) (ξ v)`. -/
def yauTwist (A : AssocSuperTrialgebra R 𝒮) {γ ξ : S →ₗ[R] S}
    (hγ : TauCeti.LinearMap.IsHomogeneous γ 𝒮 𝒮 0)
    (hξ : TauCeti.LinearMap.IsHomogeneous ξ 𝒮 𝒮 0)
    (hcomm : γ.comp ξ = ξ.comp γ)
    (hγ_dashv : ∀ d q : S, γ (A.dashv d q) = A.dashv (γ d) (γ q))
    (hγ_vdash : ∀ d q : S, γ (A.vdash d q) = A.vdash (γ d) (γ q))
    (hγ_botOp : ∀ d q : S, γ (A.botOp d q) = A.botOp (γ d) (γ q))
    (hξ_dashv : ∀ d q : S, ξ (A.dashv d q) = A.dashv (ξ d) (ξ q))
    (hξ_vdash : ∀ d q : S, ξ (A.vdash d q) = A.vdash (ξ d) (ξ q))
    (hξ_botOp : ∀ d q : S, ξ (A.botOp d q) = A.botOp (ξ d) (ξ q)) :
    BiHomSuperTrialgebra R 𝒮 where
  dashv := (A.dashv.comp γ).compl₂ ξ; vdash := (A.vdash.comp γ).compl₂ ξ
  botOp := (A.botOp.comp γ).compl₂ ξ
  even_dashv _ _ _ _ hx hy := A.even_dashv
    (by simpa only [add_zero] using hγ.map_mem hx) (by simpa only [add_zero] using hξ.map_mem hy)
  even_vdash _ _ _ _ hx hy := A.even_vdash
    (by simpa only [add_zero] using hγ.map_mem hx) (by simpa only [add_zero] using hξ.map_mem hy)
  even_botOp _ _ _ _ hx hy := A.even_botOp
    (by simpa only [add_zero] using hγ.map_mem hx) (by simpa only [add_zero] using hξ.map_mem hy)
  gamma := γ; xi := ξ; even_gamma := hγ; even_xi := hξ; gamma_comp_xi := hcomm
  dashv_dashv_eq_dashv_dashv d q y := by
    have hc : γ (ξ q) = ξ (γ q) := LinearMap.congr_fun hcomm q
    simp [hγ_dashv, hξ_dashv, ← hc, A.dashv_dashv_eq_dashv_dashv]
  dashv_dashv_eq_dashv_vdash d q y := by
    have hc : γ (ξ q) = ξ (γ q) := LinearMap.congr_fun hcomm q
    simp [hγ_dashv, hξ_vdash, ← hc, A.dashv_dashv_eq_dashv_vdash]
  dashv_dashv_eq_dashv_botOp d q y := by
    have hc : γ (ξ q) = ξ (γ q) := LinearMap.congr_fun hcomm q
    simp [hγ_dashv, hξ_botOp, ← hc, A.dashv_dashv_eq_dashv_botOp]
  vdash_dashv_eq_vdash_dashv d q y := by
    have hc : γ (ξ q) = ξ (γ q) := LinearMap.congr_fun hcomm q
    simp [hγ_vdash, hξ_dashv, ← hc, A.vdash_dashv_eq_vdash_dashv]
  botOp_dashv_eq_botOp_dashv d q y := by
    have hc : γ (ξ q) = ξ (γ q) := LinearMap.congr_fun hcomm q
    simp [hγ_botOp, hξ_dashv, ← hc, A.botOp_dashv_eq_botOp_dashv]
  dashv_vdash_eq_vdash_vdash d q y := by
    have hc : γ (ξ q) = ξ (γ q) := LinearMap.congr_fun hcomm q
    simp [hγ_dashv, hξ_vdash, ← hc, A.dashv_vdash_eq_vdash_vdash]
  vdash_vdash_eq_vdash_vdash d q y := by
    have hc : γ (ξ q) = ξ (γ q) := LinearMap.congr_fun hcomm q
    simp [hγ_vdash, hξ_vdash, ← hc, A.vdash_vdash_eq_vdash_vdash]
  botOp_vdash_eq_vdash_vdash d q y := by
    have hc : γ (ξ q) = ξ (γ q) := LinearMap.congr_fun hcomm q
    simp [hγ_botOp, hξ_vdash, ← hc, A.botOp_vdash_eq_vdash_vdash]
  dashv_botOp_eq_botOp_vdash d q y := by
    have hc : γ (ξ q) = ξ (γ q) := LinearMap.congr_fun hcomm q
    simp [hγ_dashv, hξ_vdash, ← hc, A.dashv_botOp_eq_botOp_vdash]
  vdash_botOp_eq_vdash_botOp d q y := by
    have hc : γ (ξ q) = ξ (γ q) := LinearMap.congr_fun hcomm q
    simp [hγ_vdash, hξ_botOp, ← hc, A.vdash_botOp_eq_vdash_botOp]
  botOp_botOp_eq_botOp_botOp d q y := by
    have hc : γ (ξ q) = ξ (γ q) := LinearMap.congr_fun hcomm q
    simp [hγ_botOp, hξ_botOp, ← hc, A.botOp_botOp_eq_botOp_botOp]

section YauTwistAPI
variable (A : AssocSuperTrialgebra R 𝒮) {γ ξ : S →ₗ[R] S}
  (hγ : TauCeti.LinearMap.IsHomogeneous γ 𝒮 𝒮 0) (hξ : TauCeti.LinearMap.IsHomogeneous ξ 𝒮 𝒮 0)
  (hcomm : γ.comp ξ = ξ.comp γ)
  (hγ_dashv : ∀ d q : S, γ (A.dashv d q) = A.dashv (γ d) (γ q))
  (hγ_vdash : ∀ d q : S, γ (A.vdash d q) = A.vdash (γ d) (γ q))
  (hγ_botOp : ∀ d q : S, γ (A.botOp d q) = A.botOp (γ d) (γ q))
  (hξ_dashv : ∀ d q : S, ξ (A.dashv d q) = A.dashv (ξ d) (ξ q))
  (hξ_vdash : ∀ d q : S, ξ (A.vdash d q) = A.vdash (ξ d) (ξ q))
  (hξ_botOp : ∀ d q : S, ξ (A.botOp d q) = A.botOp (ξ d) (ξ q))

@[simp, grind =] theorem yauTwist_dashv_apply (d q : S) :
    (A.yauTwist hγ hξ hcomm hγ_dashv hγ_vdash hγ_botOp hξ_dashv hξ_vdash hξ_botOp).dashv d q =
      A.dashv (γ d) (ξ q) := by rfl
@[simp, grind =] theorem yauTwist_vdash_apply (d q : S) :
    (A.yauTwist hγ hξ hcomm hγ_dashv hγ_vdash hγ_botOp hξ_dashv hξ_vdash hξ_botOp).vdash d q =
      A.vdash (γ d) (ξ q) := by rfl
@[simp, grind =] theorem yauTwist_botOp_apply (d q : S) :
    (A.yauTwist hγ hξ hcomm hγ_dashv hγ_vdash hγ_botOp hξ_dashv hξ_vdash hξ_botOp).botOp d q =
      A.botOp (γ d) (ξ q) := by rfl
@[simp, grind =] theorem yauTwist_gamma :
    (A.yauTwist hγ hξ hcomm hγ_dashv hγ_vdash hγ_botOp hξ_dashv hξ_vdash hξ_botOp).gamma =
      γ := by rfl
@[simp, grind =] theorem yauTwist_xi :
    (A.yauTwist hγ hξ hcomm hγ_dashv hγ_vdash hγ_botOp hξ_dashv hξ_vdash hξ_botOp).xi =
      ξ := by rfl

/-- Every Yau twist `AssocSuperTrialgebra.yauTwist` is multiplicative. -/
theorem isMultiplicative_yauTwist :
    (A.yauTwist hγ hξ hcomm hγ_dashv hγ_vdash hγ_botOp hξ_dashv hξ_vdash
      hξ_botOp).IsMultiplicative := by
  have hc : ∀ x : S, γ (ξ x) = ξ (γ x) := LinearMap.congr_fun hcomm
  rw [BiHomSuperTrialgebra.isMultiplicative_iff]
  refine ⟨fun d q ↦ ?_, fun d q ↦ ?_, fun d q ↦ ?_, fun d q ↦ ?_, fun d q ↦ ?_, fun d q ↦ ?_⟩
  · simp [hγ_dashv, hc]
  · simp [hξ_dashv, ← hc]
  · simp [hγ_vdash, hc]
  · simp [hξ_vdash, ← hc]
  · simp [hγ_botOp, hc]
  · simp [hξ_botOp, ← hc]

end YauTwistAPI
end Bridges
end AssocSuperTrialgebra

/-! ### Direct sum of BiHom-associative supertrialgebras -/

namespace BiHomSuperTrialgebra
section DirectSum
variable {R S₁ S₂ : Type*} [CommRing R] [AddCommGroup S₁] [Module R S₁]
  [AddCommGroup S₂] [Module R S₂]
  {𝒮₁ : ZMod 2 → Submodule R S₁} {𝒮₂ : ZMod 2 → Submodule R S₂}

private def prodBilinearMap (φ₁ : S₁ →ₗ[R] S₁ →ₗ[R] S₁) (φ₂ : S₂ →ₗ[R] S₂ →ₗ[R] S₂) :
    (S₁ × S₂) →ₗ[R] (S₁ × S₂) →ₗ[R] (S₁ × S₂) :=
  LinearMap.mk₂ R (fun x y ↦ (φ₁ x.1 y.1, φ₂ x.2 y.2))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))

/-- Direct sum of two BiHom-associative supertrialgebras on `S₁ × S₂` with `directProdGrading`. -/
def directSum (T₁ : BiHomSuperTrialgebra R 𝒮₁) (T₂ : BiHomSuperTrialgebra R 𝒮₂) :
    BiHomSuperTrialgebra R (directProdGrading R 𝒮₁ 𝒮₂) where
  dashv := prodBilinearMap T₁.dashv T₂.dashv
  vdash := prodBilinearMap T₁.vdash T₂.vdash
  botOp := prodBilinearMap T₁.botOp T₂.botOp
  even_dashv _ _ _ _ hx hy := (mem_directProdGrading_iff R).mpr
    ⟨T₁.even_dashv ((mem_directProdGrading_iff R).mp hx).1
        ((mem_directProdGrading_iff R).mp hy).1,
     T₂.even_dashv ((mem_directProdGrading_iff R).mp hx).2
        ((mem_directProdGrading_iff R).mp hy).2⟩
  even_vdash _ _ _ _ hx hy := (mem_directProdGrading_iff R).mpr
    ⟨T₁.even_vdash ((mem_directProdGrading_iff R).mp hx).1
        ((mem_directProdGrading_iff R).mp hy).1,
     T₂.even_vdash ((mem_directProdGrading_iff R).mp hx).2
        ((mem_directProdGrading_iff R).mp hy).2⟩
  even_botOp _ _ _ _ hx hy := (mem_directProdGrading_iff R).mpr
    ⟨T₁.even_botOp ((mem_directProdGrading_iff R).mp hx).1
        ((mem_directProdGrading_iff R).mp hy).1,
     T₂.even_botOp ((mem_directProdGrading_iff R).mp hx).2
        ((mem_directProdGrading_iff R).mp hy).2⟩
  gamma := T₁.gamma.prodMap T₂.gamma
  xi := T₁.xi.prodMap T₂.xi
  even_gamma := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [mem_directProdGrading_iff] at hx ⊢
    exact ⟨T₁.even_gamma.map_mem hx.1, T₂.even_gamma.map_mem hx.2⟩
  even_xi := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [mem_directProdGrading_iff] at hx ⊢
    exact ⟨T₁.even_xi.map_mem hx.1, T₂.even_xi.map_mem hx.2⟩
  gamma_comp_xi := LinearMap.ext fun x ↦ Prod.ext (T₁.gamma_xi_apply x.1) (T₂.gamma_xi_apply x.2)
  dashv_dashv_eq_dashv_dashv _ _ _ :=
    Prod.ext (T₁.dashv_dashv_eq_dashv_dashv _ _ _) (T₂.dashv_dashv_eq_dashv_dashv _ _ _)
  dashv_dashv_eq_dashv_vdash _ _ _ :=
    Prod.ext (T₁.dashv_dashv_eq_dashv_vdash _ _ _) (T₂.dashv_dashv_eq_dashv_vdash _ _ _)
  dashv_dashv_eq_dashv_botOp _ _ _ :=
    Prod.ext (T₁.dashv_dashv_eq_dashv_botOp _ _ _) (T₂.dashv_dashv_eq_dashv_botOp _ _ _)
  vdash_dashv_eq_vdash_dashv _ _ _ :=
    Prod.ext (T₁.vdash_dashv_eq_vdash_dashv _ _ _) (T₂.vdash_dashv_eq_vdash_dashv _ _ _)
  botOp_dashv_eq_botOp_dashv _ _ _ :=
    Prod.ext (T₁.botOp_dashv_eq_botOp_dashv _ _ _) (T₂.botOp_dashv_eq_botOp_dashv _ _ _)
  dashv_vdash_eq_vdash_vdash _ _ _ :=
    Prod.ext (T₁.dashv_vdash_eq_vdash_vdash _ _ _) (T₂.dashv_vdash_eq_vdash_vdash _ _ _)
  vdash_vdash_eq_vdash_vdash _ _ _ :=
    Prod.ext (T₁.vdash_vdash_eq_vdash_vdash _ _ _) (T₂.vdash_vdash_eq_vdash_vdash _ _ _)
  botOp_vdash_eq_vdash_vdash _ _ _ :=
    Prod.ext (T₁.botOp_vdash_eq_vdash_vdash _ _ _) (T₂.botOp_vdash_eq_vdash_vdash _ _ _)
  dashv_botOp_eq_botOp_vdash _ _ _ :=
    Prod.ext (T₁.dashv_botOp_eq_botOp_vdash _ _ _) (T₂.dashv_botOp_eq_botOp_vdash _ _ _)
  vdash_botOp_eq_vdash_botOp _ _ _ :=
    Prod.ext (T₁.vdash_botOp_eq_vdash_botOp _ _ _) (T₂.vdash_botOp_eq_vdash_botOp _ _ _)
  botOp_botOp_eq_botOp_botOp _ _ _ :=
    Prod.ext (T₁.botOp_botOp_eq_botOp_botOp _ _ _) (T₂.botOp_botOp_eq_botOp_botOp _ _ _)

@[simp, grind =] theorem directSum_dashv_apply (T₁ : BiHomSuperTrialgebra R 𝒮₁)
    (T₂ : BiHomSuperTrialgebra R 𝒮₂) (x y : S₁ × S₂) :
    (directSum T₁ T₂).dashv x y = (T₁.dashv x.1 y.1, T₂.dashv x.2 y.2) := by rfl
@[simp, grind =] theorem directSum_vdash_apply (T₁ : BiHomSuperTrialgebra R 𝒮₁)
    (T₂ : BiHomSuperTrialgebra R 𝒮₂) (x y : S₁ × S₂) :
    (directSum T₁ T₂).vdash x y = (T₁.vdash x.1 y.1, T₂.vdash x.2 y.2) := by rfl
@[simp, grind =] theorem directSum_botOp_apply (T₁ : BiHomSuperTrialgebra R 𝒮₁)
    (T₂ : BiHomSuperTrialgebra R 𝒮₂) (x y : S₁ × S₂) :
    (directSum T₁ T₂).botOp x y = (T₁.botOp x.1 y.1, T₂.botOp x.2 y.2) := by rfl
@[simp, grind =] theorem directSum_gamma_apply (T₁ : BiHomSuperTrialgebra R 𝒮₁)
    (T₂ : BiHomSuperTrialgebra R 𝒮₂) (x : S₁ × S₂) :
    (directSum T₁ T₂).gamma x = (T₁.gamma x.1, T₂.gamma x.2) := by rfl
@[simp, grind =] theorem directSum_xi_apply (T₁ : BiHomSuperTrialgebra R 𝒮₁)
    (T₂ : BiHomSuperTrialgebra R 𝒮₂) (x : S₁ × S₂) :
    (directSum T₁ T₂).xi x = (T₁.xi x.1, T₂.xi x.2) := by rfl

/-- The direct sum of two multiplicative BiHom-associative supertrialgebras is multiplicative. -/
theorem isMultiplicative_directSum {T₁ : BiHomSuperTrialgebra R 𝒮₁}
    {T₂ : BiHomSuperTrialgebra R 𝒮₂} (h₁ : T₁.IsMultiplicative) (h₂ : T₂.IsMultiplicative) :
    (directSum T₁ T₂).IsMultiplicative :=
  isMultiplicative_iff.mpr
    ⟨fun _ _ ↦ Prod.ext (h₁.gamma_dashv _ _) (h₂.gamma_dashv _ _),
     fun _ _ ↦ Prod.ext (h₁.xi_dashv _ _) (h₂.xi_dashv _ _),
     fun _ _ ↦ Prod.ext (h₁.gamma_vdash _ _) (h₂.gamma_vdash _ _),
     fun _ _ ↦ Prod.ext (h₁.xi_vdash _ _) (h₂.xi_vdash _ _),
     fun _ _ ↦ Prod.ext (h₁.gamma_botOp _ _) (h₂.gamma_botOp _ _),
     fun _ _ ↦ Prod.ext (h₁.xi_botOp _ _) (h₂.xi_botOp _ _)⟩

end DirectSum
end BiHomSuperTrialgebra

end Papers.arxiv_2404_12112
