module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinxiu Sun, Qianwen Zhu, "Non-abelian
   extensions of relative Rota-Baxter Lie algebras and Wells type exact sequences",
   arXiv:2404.02752, https://arxiv.org/abs/2404.02752. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02752.TwistedSum
public import Mathlib.Algebra.Lie.Extension
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Non-Abelian Extensions of Relative Rota–Baxter Lie Algebras

This module formalizes non-abelian extensions of relative Rota–Baxter Lie algebras
(`Ws.tex:591-824`, `arXiv:2404.02752`): short exact sequences `0 → ℬ → ℰ → 𝒜 → 0`, linear
sections and splitting coordinates (`ExtensionSection`, `exists_section`), Proposition `CY`
constructing `cocycleOfSection`, Lemma `Le1` proving section independence of the cohomology class,
`ExtensionEquiv` and `ExtNab`, Proposition `Ceg` establishing `ExtNab T S ≃ H²_nab(𝒜, ℬ)`, and
Theorem `[35]` identifying abelian extensions with `Σ rep : Rep T S, secondCohomology rep` and
matching fixed-representation fibers with `secondCohomology rep`.

## Main declarations

* `Papers.arxiv_2404_02752.NonAbelianExtension`, `ExtensionSection`, `exists_section`:
  non-abelian extensions `0 → ℬ → ℰ → 𝒜 → 0` and linear splittings.
* `Papers.arxiv_2404_02752.cocycleOfSection`, `twistedEquivOfSection`: Proposition `CY`
  attaching a `NonAbelianTwoCocycle` and twisted-sum isomorphism to a section.
* `Papers.arxiv_2404_02752.cocycleOfSection_equiv`: Lemma `Le1` showing sections yield
  equivalent non-abelian `2`-cocycles.
* `Papers.arxiv_2404_02752.ofNonAbelianTwoCocycle`, `ExtensionEquiv`, `ExtNab`: cocycle
  model extension, equivalence of extensions, and `Ext_nab(𝒜, ℬ)`.
* `Papers.arxiv_2404_02752.extNabEquivH2Nab`, `extAbEquivSigma`,
  `extAbWithRepEquivSecondCohomology`: Proposition `Ceg` and Theorem `[35]`.

## Source correspondence

In `Ws.tex`:
* `Ene1`: `NonAbelianExtension`, `ExtensionSection`.
* `Ene2`–`Ene3`: `ExtensionEquiv`, `ExtNab`.
* `C1`–`C3`, `CY`: `cocycleOfSection`, `twistedEquivOfSection`.
* `Le1`: `cocycleOfSection_isEquivBy`, `cocycleOfSection_equiv`.
* `Ceg`: `extNabEquivH2Nab`.
* `Ws.tex:819-824` (`[35]`): `extAbEquivSigma`, `extAbWithRepEquivSecondCohomology`.

## Formalization Notes

* `Ws.tex:819-824` (Theorem `[35]`): abelian extensions `ℬ` induce their own representation
  `(ρ_B, ρ_M, μ) : Rep T S`, so `Ext_nab(𝒜, ℬ)` classifies as `Σ rep : Rep T S, H²(rep)`, and
  each fixed-representation fiber identifies with `secondCohomology rep`.
-/

public section

universe uR uA uV uB uM uE₁ uE₂ uE₃ uE₄ uE₅ uE₆

namespace Papers.arxiv_2404_02752

open LieAlgebra.RelRotaBaxter LieAlgebra.RelRotaBaxter.Cohomology

section ExtensionDefs

variable {R : Type uR} {A : Type uA} {V : Type uV} {B : Type uB} {M : Type uM} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]

/-- A non-abelian extension of `(A, V, T)` by `(B, M, S)` is a relative Rota–Baxter Lie algebra
`(EAlg, EMod, op)` sitting in a short exact sequence `0 → ℬ → ℰ → 𝒜 → 0`. -/
structure NonAbelianExtension (T : V →ₗ[R] A) (S : M →ₗ[R] B) where
  /-- The extended base Lie algebra. -/
  EAlg : Type uE₁
  /-- The extended module. -/
  EMod : Type uE₂
  /-- Lie ring structure on `EAlg`. -/
  instLieRing : LieRing EAlg
  /-- Lie algebra structure on `EAlg`. -/
  instLieAlgebra : LieAlgebra R EAlg
  /-- Additive group structure on `EMod`. -/
  instAddCommGroup : AddCommGroup EMod
  /-- `R`-module structure on `EMod`. -/
  instModule : Module R EMod
  /-- Lie ring module action of `EAlg` on `EMod`. -/
  instLieRingModule : LieRingModule EAlg EMod
  /-- `R`-Lie module action of `EAlg` on `EMod`. -/
  instLieModule : LieModule R EAlg EMod
  /-- Relative Rota–Baxter operator on `ℰ`. -/
  op : EMod →ₗ[R] EAlg
  /-- `op` satisfies the relative Rota–Baxter identity. -/
  instIsRelRotaBaxterOp : LieModule.IsRelRotaBaxterOp op
  /-- Inclusion morphism `ℬ → ℰ`. -/
  inclHom : Hom S op
  /-- Projection morphism `ℰ → 𝒜`. -/
  projHom : Hom op T
  /-- Exactness of `0 → B → EAlg → A → 0`. -/
  isLieExtension : LieAlgebra.IsExtension inclHom.toLieHom projHom.toLieHom
  /-- Injectivity of `M → EMod`. -/
  inclV_ker_eq_bot' : LinearMap.ker inclHom.toLinearMap = ⊥
  /-- Surjectivity of `EMod → V`. -/
  projV_range_eq_top' : LinearMap.range projHom.toLinearMap = ⊤
  /-- Exactness `im(M → EMod) = ker(EMod → V)`. -/
  exactV' : LinearMap.range inclHom.toLinearMap = LinearMap.ker projHom.toLinearMap

namespace NonAbelianExtension

variable {T : V →ₗ[R] A} {S : M →ₗ[R] B}

instance (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    LieRing E.EAlg := E.instLieRing

instance (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    LieAlgebra R E.EAlg := E.instLieAlgebra

instance (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    AddCommGroup E.EMod := E.instAddCommGroup

instance (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    Module R E.EMod := E.instModule

instance (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    LieRingModule E.EAlg E.EMod := E.instLieRingModule

instance (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    LieModule R E.EAlg E.EMod := E.instLieModule

instance (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    LieModule.IsRelRotaBaxterOp E.op := E.instIsRelRotaBaxterOp

/-- Base Lie algebra inclusion `B →ₗ⁅R⁆ E.EAlg`. -/
abbrev inclA (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    B →ₗ⁅R⁆ E.EAlg := E.inclHom.toLieHom

/-- Base Lie algebra projection `E.EAlg →ₗ⁅R⁆ A`. -/
abbrev projA (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    E.EAlg →ₗ⁅R⁆ A := E.projHom.toLieHom

/-- Module inclusion `M →ₗ[R] E.EMod`. -/
abbrev inclV (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    M →ₗ[R] E.EMod := E.inclHom.toLinearMap

/-- Module projection `E.EMod →ₗ[R] V`. -/
abbrev projV (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    E.EMod →ₗ[R] V := E.projHom.toLinearMap

theorem inclA_injective (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    Function.Injective E.inclA :=
  (LieHom.ker_eq_bot E.inclA).mp E.isLieExtension.ker_eq_bot

theorem projA_surjective (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    Function.Surjective E.projA :=
  (LieHom.range_eq_top E.projA).mp E.isLieExtension.range_eq_top

@[simp]
theorem projA_inclA (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) (a : B) :
    E.projA (E.inclA a) = 0 := by
  have hx : E.inclA a ∈ E.inclA.range := ⟨a, rfl⟩
  rw [E.isLieExtension.exact] at hx
  exact LieHom.mem_ker.mp hx

theorem inclA_mem_ker_projA (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S)
    (a : B) : E.inclA a ∈ E.projA.ker :=
  LieHom.mem_ker.mpr (E.projA_inclA a)

theorem mem_ker_projA_iff (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S)
    {x : E.EAlg} : x ∈ E.projA.ker ↔ ∃ a : B, E.inclA a = x :=
  (SetLike.ext_iff.mp E.isLieExtension.exact x).symm

theorem inclV_injective (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    Function.Injective E.inclV :=
  LinearMap.ker_eq_bot.mp E.inclV_ker_eq_bot'

theorem projV_surjective (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    Function.Surjective E.projV :=
  LinearMap.range_eq_top.mp E.projV_range_eq_top'

@[simp]
theorem projV_inclV (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) (m : M) :
    E.projV (E.inclV m) = 0 := by
  have hx : E.inclV m ∈ LinearMap.range E.inclV := ⟨m, rfl⟩
  rw [E.exactV'] at hx
  exact LinearMap.mem_ker.mp hx

theorem inclV_mem_ker_projV (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S)
    (m : M) : E.inclV m ∈ LinearMap.ker E.projV :=
  LinearMap.mem_ker.mpr (E.projV_inclV m)

theorem mem_ker_projV_iff (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S)
    {v : E.EMod} : v ∈ LinearMap.ker E.projV ↔ ∃ m : M, E.inclV m = v := by
  rw [← E.exactV']
  rfl

@[simp]
theorem op_inclV (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) (m : M) :
    E.op (E.inclV m) = E.inclA (S m) :=
  E.inclHom.map_op m

@[simp]
theorem projA_op (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) (v : E.EMod) :
    E.projA (E.op v) = T (E.projV v) :=
  (E.projHom.map_op v).symm

@[simp]
theorem projV_bracket (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S)
    (x : E.EAlg) (v : E.EMod) :
    E.projV ⁅x, v⁆ = ⁅E.projA x, E.projV v⁆ :=
  E.projHom.map_lie_mod x v

@[simp]
theorem inclV_bracket_inclA_inclV
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) (a : B) (m : M) :
    E.inclV ⁅a, m⁆ = ⁅E.inclA a, E.inclV m⁆ :=
  E.inclHom.map_lie_mod a m

/-- Inverse Lie isomorphism `B ≃ₗ⁅R⁆ E.projA.ker`. -/
noncomputable def toKerA (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    B ≃ₗ⁅R⁆ E.projA.ker :=
  let e : B ≃ E.projA.ker :=
    Equiv.ofBijective (fun a ↦ ⟨E.inclA a, E.inclA_mem_ker_projA a⟩)
      ⟨fun _ _ h ↦ E.inclA_injective (congrArg Subtype.val h),
       fun ⟨_, hx⟩ ↦ let ⟨a, ha⟩ := E.mem_ker_projA_iff.mp hx; ⟨a, Subtype.ext ha⟩⟩
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := fun _ _ ↦ Subtype.ext (map_add E.inclA _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul E.inclA _ _)
    map_lie' := fun {_ _} ↦ Subtype.ext (LieHom.map_lie E.inclA _ _) }

@[simp]
theorem coe_toKerA (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) (a : B) :
    (E.toKerA a : E.EAlg) = E.inclA a := by
  rfl

@[simp]
theorem inclA_toKerA_symm (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S)
    (x : E.projA.ker) : E.inclA (E.toKerA.symm x) = x :=
  congrArg Subtype.val (E.toKerA.apply_symm_apply x)

@[simp]
theorem toKerA_symm_inclA (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S)
    (a : B) (h : E.inclA a ∈ E.projA.ker) :
    E.toKerA.symm ⟨E.inclA a, h⟩ = a :=
  E.toKerA.symm_apply_apply a

/-- Inverse linear isomorphism `M ≃ₗ[R] LinearMap.ker E.projV`. -/
noncomputable def toKerV (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    M ≃ₗ[R] LinearMap.ker E.projV :=
  LinearEquiv.ofBijective
    { toFun := fun m ↦ ⟨E.inclV m, E.inclV_mem_ker_projV m⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add E.inclV _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul E.inclV _ _) }
    ⟨fun _ _ h ↦ E.inclV_injective (congrArg Subtype.val h),
     fun ⟨_, hv⟩ ↦ let ⟨m, hm⟩ := E.mem_ker_projV_iff.mp hv; ⟨m, Subtype.ext hm⟩⟩

@[simp]
theorem coe_toKerV (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) (m : M) :
    (E.toKerV m : E.EMod) = E.inclV m := by
  rfl

@[simp]
theorem inclV_toKerV_symm (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S)
    (v : LinearMap.ker E.projV) : E.inclV (E.toKerV.symm v) = v :=
  congrArg Subtype.val (E.toKerV.apply_symm_apply v)

@[simp]
theorem toKerV_symm_inclV (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S)
    (m : M) (h : E.inclV m ∈ LinearMap.ker E.projV) :
    E.toKerV.symm ⟨E.inclV m, h⟩ = m :=
  E.toKerV.symm_apply_apply m

end NonAbelianExtension

/-- A linear section `(s_A, s_V)` of a non-abelian extension `ℰ`. -/
@[ext]
structure ExtensionSection {T : V →ₗ[R] A} {S : M →ₗ[R] B}
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) where
  /-- Linear splitting `A →ₗ[R] E.EAlg` of `E.projA`. -/
  secA : A →ₗ[R] E.EAlg
  /-- Linear splitting `V →ₗ[R] E.EMod` of `E.projV`. -/
  secV : V →ₗ[R] E.EMod
  /-- Right-inverse property `E.projA (secA x) = x`. -/
  projA_secA' : ∀ x : A, E.projA (secA x) = x
  /-- Right-inverse property `E.projV (secV v) = v`. -/
  projV_secV' : ∀ v : V, E.projV (secV v) = v

namespace ExtensionSection

variable {T : V →ₗ[R] A} {S : M →ₗ[R] B}
  {E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S}

@[simp]
theorem projA_secA (sec : ExtensionSection E) (x : A) : E.projA (sec.secA x) = x :=
  sec.projA_secA' x

@[simp]
theorem projV_secV (sec : ExtensionSection E) (v : V) : E.projV (sec.secV v) = v :=
  sec.projV_secV' v

/-- Splitting coordinate `E.EAlg →ₗ[R] B` associated to a linear section. -/
noncomputable def coordB (sec : ExtensionSection E) : E.EAlg →ₗ[R] B where
  toFun x := E.toKerA.symm ⟨x - sec.secA (E.projA x), by simp [LieHom.mem_ker]⟩
  map_add' x y := by
    apply E.inclA_injective
    simp only [NonAbelianExtension.inclA_toKerA_symm, map_add]
    abel
  map_smul' r x := by
    apply E.inclA_injective
    simp only [NonAbelianExtension.inclA_toKerA_symm, map_smul, RingHom.id_apply, smul_sub]

@[simp]
theorem inclA_coordB (sec : ExtensionSection E) (x : E.EAlg) :
    E.inclA (sec.coordB x) = x - sec.secA (E.projA x) :=
  E.inclA_toKerA_symm _

@[simp]
theorem coordB_secA (sec : ExtensionSection E) (x : A) : sec.coordB (sec.secA x) = 0 := by
  apply E.inclA_injective
  simp

@[simp]
theorem coordB_inclA (sec : ExtensionSection E) (a : B) : sec.coordB (E.inclA a) = a := by
  apply E.inclA_injective
  simp

theorem inclA_coordB_add_secA (sec : ExtensionSection E) (x : E.EAlg) :
    E.inclA (sec.coordB x) + sec.secA (E.projA x) = x := by
  rw [inclA_coordB, sub_add_cancel]

/-- Splitting coordinate `E.EMod →ₗ[R] M` associated to a linear section. -/
noncomputable def coordM (sec : ExtensionSection E) : E.EMod →ₗ[R] M where
  toFun v := E.toKerV.symm ⟨v - sec.secV (E.projV v), by simp [LinearMap.mem_ker]⟩
  map_add' u v := by
    apply E.inclV_injective
    simp only [NonAbelianExtension.inclV_toKerV_symm, map_add]
    abel
  map_smul' r v := by
    apply E.inclV_injective
    simp only [NonAbelianExtension.inclV_toKerV_symm, map_smul, RingHom.id_apply, smul_sub]

@[simp]
theorem inclV_coordM (sec : ExtensionSection E) (v : E.EMod) :
    E.inclV (sec.coordM v) = v - sec.secV (E.projV v) :=
  E.inclV_toKerV_symm _

@[simp]
theorem coordM_secV (sec : ExtensionSection E) (v : V) : sec.coordM (sec.secV v) = 0 := by
  apply E.inclV_injective
  simp

@[simp]
theorem coordM_inclV (sec : ExtensionSection E) (m : M) : sec.coordM (E.inclV m) = m := by
  apply E.inclV_injective
  simp

theorem inclV_coordM_add_secV (sec : ExtensionSection E) (v : E.EMod) :
    E.inclV (sec.coordM v) + sec.secV (E.projV v) = v := by
  rw [inclV_coordM, sub_add_cancel]

end ExtensionSection

/-- Any non-abelian extension over projective `R`-modules `A` and `V` admits a linear section. -/
theorem NonAbelianExtension.exists_section_of_projective {T : V →ₗ[R] A} {S : M →ₗ[R] B}
    [Module.Projective R A] [Module.Projective R V]
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    Nonempty (ExtensionSection E) := by
  have hA : LinearMap.range E.projA.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr E.projA_surjective
  obtain ⟨sA, hsA⟩ := LinearMap.exists_rightInverse_of_surjective E.projA.toLinearMap hA
  obtain ⟨sV, hsV⟩ :=
    LinearMap.exists_rightInverse_of_surjective E.projV E.projV_range_eq_top'
  exact ⟨⟨sA, sV, fun x ↦ LinearMap.congr_fun hsA x, fun v ↦ LinearMap.congr_fun hsV v⟩⟩

end ExtensionDefs

section FieldSection

/-- Any non-abelian extension over a field admits a linear section. -/
theorem NonAbelianExtension.exists_section {k : Type uR}
    {A : Type uA} {V : Type uV} {B : Type uB} {M : Type uM} [Field k]
    [LieRing A] [LieAlgebra k A] [AddCommGroup V] [Module k V] [LieRingModule A V]
    [LieRing B] [LieAlgebra k B] [AddCommGroup M] [Module k M] [LieRingModule B M]
    {T : V →ₗ[k] A} {S : M →ₗ[k] B}
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    Nonempty (ExtensionSection E) :=
  E.exists_section_of_projective

end FieldSection

section SectionCocycle

variable {R : Type uR} {A : Type uA} {V : Type uV} {B : Type uB} {M : Type uM} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

/-- Raw base `2`-cochain `ω_s` induced by a linear section `sec`. -/
noncomputable def rawOmega (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    A →ₗ[R] A →ₗ[R] B where
  toFun x :=
    { toFun := fun y ↦
        E.toKerA.symm ⟨⁅sec.secA x, sec.secA y⁆ - sec.secA ⁅x, y⁆, by simp [LieHom.mem_ker]⟩
      map_add' := fun y₁ y₂ ↦ by
        apply E.inclA_injective
        simp only [NonAbelianExtension.inclA_toKerA_symm, map_add, lie_add]
        abel
      map_smul' := fun r y ↦ by
        apply E.inclA_injective
        simp only [NonAbelianExtension.inclA_toKerA_symm, map_smul, lie_smul, RingHom.id_apply,
          smul_sub] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    apply E.inclA_injective
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      NonAbelianExtension.inclA_toKerA_symm, map_add, add_lie]
    abel
  map_smul' r x := LinearMap.ext fun y ↦ by
    apply E.inclA_injective
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      NonAbelianExtension.inclA_toKerA_symm, map_smul, smul_lie, RingHom.id_apply, smul_sub]

private lemma inclA_rawOmega (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (x y : A) : E.inclA (rawOmega E sec x y) = ⁅sec.secA x, sec.secA y⁆ - sec.secA ⁅x, y⁆ :=
  E.inclA_toKerA_symm _

/-- Raw mixed `2`-cochain `ϖ_s` induced by a linear section `sec`. -/
noncomputable def rawVarpi [LieModule R A V] (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) : A →ₗ[R] V →ₗ[R] M where
  toFun x :=
    { toFun := fun v ↦
        E.toKerV.symm ⟨⁅sec.secA x, sec.secV v⁆ - sec.secV ⁅x, v⁆, by simp [LinearMap.mem_ker]⟩
      map_add' := fun v₁ v₂ ↦ by
        apply E.inclV_injective
        simp only [NonAbelianExtension.inclV_toKerV_symm, map_add, lie_add]
        abel
      map_smul' := fun r v ↦ by
        apply E.inclV_injective
        simp only [NonAbelianExtension.inclV_toKerV_symm, map_smul, lie_smul, RingHom.id_apply,
          smul_sub] }
  map_add' x₁ x₂ := LinearMap.ext fun v ↦ by
    apply E.inclV_injective
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      NonAbelianExtension.inclV_toKerV_symm, map_add, add_lie]
    abel
  map_smul' r x := LinearMap.ext fun v ↦ by
    apply E.inclV_injective
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      NonAbelianExtension.inclV_toKerV_symm, map_smul, smul_lie, RingHom.id_apply, smul_sub]

private lemma inclV_rawVarpi [LieModule R A V] (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (x : A) (v : V) :
    E.inclV (rawVarpi E sec x v) = ⁅sec.secA x, sec.secV v⁆ - sec.secV ⁅x, v⁆ :=
  E.inclV_toKerV_symm _

/-- Raw operator `2`-cochain `χ_s` induced by a linear section `sec`. -/
noncomputable def rawChi (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    V →ₗ[R] B where
  toFun v := E.toKerA.symm ⟨E.op (sec.secV v) - sec.secA (T v), by simp [LieHom.mem_ker]⟩
  map_add' v₁ v₂ := by
    apply E.inclA_injective
    simp only [NonAbelianExtension.inclA_toKerA_symm, map_add]
    abel
  map_smul' r v := by
    apply E.inclA_injective
    simp only [NonAbelianExtension.inclA_toKerA_symm, map_smul, RingHom.id_apply, smul_sub]

private lemma inclA_rawChi (E : NonAbelianExtension T S) (sec : ExtensionSection E) (v : V) :
    E.inclA (rawChi E sec v) = E.op (sec.secV v) - sec.secA (T v) :=
  E.inclA_toKerA_symm _

/-- Raw crossed coupling `μ_s` induced by a linear section `sec`. -/
noncomputable def rawMu (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    V →ₗ[R] B →ₗ[R] M where
  toFun v :=
    { toFun := fun a ↦
        E.toKerV.symm ⟨-⁅E.inclA a, sec.secV v⁆, by simp [LinearMap.mem_ker]⟩
      map_add' := fun a₁ a₂ ↦ by
        apply E.inclV_injective
        simp only [NonAbelianExtension.inclV_toKerV_symm, map_add, add_lie, neg_add]
      map_smul' := fun r a ↦ by
        apply E.inclV_injective
        simp only [NonAbelianExtension.inclV_toKerV_symm, map_smul, smul_lie, smul_neg,
          RingHom.id_apply] }
  map_add' v₁ v₂ := LinearMap.ext fun a ↦ by
    apply E.inclV_injective
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      NonAbelianExtension.inclV_toKerV_symm, map_add, lie_add, neg_add]
  map_smul' r v := LinearMap.ext fun a ↦ by
    apply E.inclV_injective
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      NonAbelianExtension.inclV_toKerV_symm, map_smul, lie_smul, smul_neg, RingHom.id_apply]

private lemma inclV_rawMu (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (v : V) (a : B) : E.inclV (rawMu E sec v a) = -⁅E.inclA a, sec.secV v⁆ :=
  E.inclV_toKerV_symm _

/-- Raw action `ρ_{B,s} : A →ₗ[R] Module.End R B` induced by a linear section `sec`. -/
noncomputable def rawRhoB (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    A →ₗ[R] Module.End R B where
  toFun x :=
    { toFun := fun a ↦ E.toKerA.symm ⟨⁅sec.secA x, E.inclA a⁆, by simp [LieHom.mem_ker]⟩
      map_add' := fun a₁ a₂ ↦ by
        apply E.inclA_injective
        simp only [NonAbelianExtension.inclA_toKerA_symm, map_add, lie_add]
      map_smul' := fun r a ↦ by
        apply E.inclA_injective
        simp only [NonAbelianExtension.inclA_toKerA_symm, map_smul, lie_smul, RingHom.id_apply] }
  map_add' x₁ x₂ := LinearMap.ext fun a ↦ by
    apply E.inclA_injective
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      NonAbelianExtension.inclA_toKerA_symm, map_add, add_lie]
  map_smul' r x := LinearMap.ext fun a ↦ by
    apply E.inclA_injective
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      NonAbelianExtension.inclA_toKerA_symm, map_smul, smul_lie, RingHom.id_apply]

private lemma inclA_rawRhoB (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (x : A) (a : B) : E.inclA (rawRhoB E sec x a) = ⁅sec.secA x, E.inclA a⁆ :=
  E.inclA_toKerA_symm _

/-- Raw action `ρ_{M,s} : A →ₗ[R] Module.End R M` induced by a linear section `sec`. -/
noncomputable def rawRhoM (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    A →ₗ[R] Module.End R M where
  toFun x :=
    { toFun := fun m ↦ E.toKerV.symm ⟨⁅sec.secA x, E.inclV m⁆, by simp [LinearMap.mem_ker]⟩
      map_add' := fun m₁ m₂ ↦ by
        apply E.inclV_injective
        simp only [NonAbelianExtension.inclV_toKerV_symm, map_add, lie_add]
      map_smul' := fun r m ↦ by
        apply E.inclV_injective
        simp only [NonAbelianExtension.inclV_toKerV_symm, map_smul, lie_smul, RingHom.id_apply] }
  map_add' x₁ x₂ := LinearMap.ext fun m ↦ by
    apply E.inclV_injective
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      NonAbelianExtension.inclV_toKerV_symm, map_add, add_lie]
  map_smul' r x := LinearMap.ext fun m ↦ by
    apply E.inclV_injective
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      NonAbelianExtension.inclV_toKerV_symm, map_smul, smul_lie, RingHom.id_apply]

private lemma inclV_rawRhoM (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (x : A) (m : M) : E.inclV (rawRhoM E sec x m) = ⁅sec.secA x, E.inclV m⁆ :=
  E.inclV_toKerV_symm _

private noncomputable def sectionRawAlgEquiv (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) : RawTwistedAlg (rawOmega E sec) (rawRhoB E sec) ≃ₗ[R] E.EAlg where
  toFun u := E.inclA u.snd + sec.secA u.fst
  invFun x := ⟨E.projA x, sec.coordB x⟩
  left_inv u := RawTwistedAlg.ext (by simp) (by simp)
  right_inv x := sec.inclA_coordB_add_secA x
  map_add' u v := by
    simp only [RawTwistedAlg.add_fst, RawTwistedAlg.add_snd, map_add]
    abel
  map_smul' r u := by
    simp only [RawTwistedAlg.smul_fst, RawTwistedAlg.smul_snd, map_smul, RingHom.id_apply, smul_add]

private lemma sectionRawAlgEquiv_apply (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (u : RawTwistedAlg (rawOmega E sec) (rawRhoB E sec)) :
    sectionRawAlgEquiv E sec u = E.inclA u.snd + sec.secA u.fst :=
  rfl

private lemma sectionRawAlgEquiv_bracket (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (u v : RawTwistedAlg (rawOmega E sec) (rawRhoB E sec)) :
    sectionRawAlgEquiv E sec ⁅u, v⁆ =
      ⁅sectionRawAlgEquiv E sec u, sectionRawAlgEquiv E sec v⁆ := by
  rw [sectionRawAlgEquiv_apply, sectionRawAlgEquiv_apply, sectionRawAlgEquiv_apply]
  rw [RawTwistedAlg.lie_fst, RawTwistedAlg.lie_snd, map_add, map_sub, map_add,
    inclA_rawOmega, inclA_rawRhoB, inclA_rawRhoB, LieHom.map_lie, add_lie, lie_add, lie_add]
  rw [← lie_skew (E.inclA u.snd) (sec.secA v.fst)]
  abel

private noncomputable def sectionRawModEquiv [LieModule R A V] (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    RawTwistedMod (rawVarpi E sec) (rawMu E sec) (rawRhoM E sec) ≃ₗ[R] E.EMod where
  toFun u := E.inclV u.snd + sec.secV u.fst
  invFun v := ⟨E.projV v, sec.coordM v⟩
  left_inv u := RawTwistedMod.ext (by simp) (by simp)
  right_inv v := sec.inclV_coordM_add_secV v
  map_add' u v := by simp only [RawTwistedMod.add_fst, RawTwistedMod.add_snd, map_add]; abel
  map_smul' r u := by simp only [RawTwistedMod.smul_fst, RawTwistedMod.smul_snd, map_smul,
    RingHom.id_apply, smul_add]

private lemma sectionRawModEquiv_apply [LieModule R A V] (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (u : RawTwistedMod (rawVarpi E sec) (rawMu E sec) (rawRhoM E sec)) :
    sectionRawModEquiv E sec u = E.inclV u.snd + sec.secV u.fst :=
  rfl

private lemma sectionRawModEquiv_bracket [LieModule R A V] (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (x : RawTwistedAlg (rawOmega E sec) (rawRhoB E sec))
    (v : RawTwistedMod (rawVarpi E sec) (rawMu E sec) (rawRhoM E sec)) :
    sectionRawModEquiv E sec ⁅x, v⁆ =
      ⁅sectionRawAlgEquiv E sec x, sectionRawModEquiv E sec v⁆ := by
  rw [sectionRawModEquiv_apply, sectionRawAlgEquiv_apply, sectionRawModEquiv_apply]
  rw [RawTwistedMod.lie_fst, RawTwistedMod.lie_snd, map_add, map_add, map_sub,
    inclV_rawRhoM, inclV_rawMu, inclV_rawVarpi,
    NonAbelianExtension.inclV_bracket_inclA_inclV, add_lie, lie_add, lie_add]
  abel

private lemma sectionRawAlgEquiv_rawTwistedOp [LieModule R A V] (E : NonAbelianExtension T S)
    (sec : ExtensionSection E)
    (u : RawTwistedMod (rawVarpi E sec) (rawMu E sec) (rawRhoM E sec)) :
    sectionRawAlgEquiv E sec
        (rawTwistedOp T S (rawOmega E sec) (rawRhoB E sec)
          (rawVarpi E sec) (rawMu E sec) (rawRhoM E sec) (rawChi E sec) u) =
      E.op (sectionRawModEquiv E sec u) := by
  rw [sectionRawAlgEquiv_apply, sectionRawModEquiv_apply, rawTwistedOp_fst, rawTwistedOp_snd,
    map_add, map_add, NonAbelianExtension.op_inclV, inclA_rawChi]
  abel

/-- The sextuple `(ω_s, ϖ_s, χ_s, μ_s, ρ_{B,s}, ρ_{M,s})` induced by a linear section `sec` of
`E` is a non-abelian `2`-cocycle. -/
theorem cocycleOfSection_isNonAbelianTwoCocycle [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    IsNonAbelianTwoCocycle T S (rawOmega E sec) (rawVarpi E sec) (rawChi E sec)
      (rawMu E sec) (rawRhoB E sec) (rawRhoM E sec) := by
  rw [← twisted_isRelRotaBaxter_iff]
  let eA := sectionRawAlgEquiv E sec
  let eV := sectionRawModEquiv E sec
  refine ⟨fun u ↦ eA.injective ?_, fun u v w ↦ eA.injective ?_, fun u v z ↦ eV.injective ?_,
    fun u v ↦ eA.injective ?_⟩
  · dsimp only [eA]
    rw [sectionRawAlgEquiv_bracket, lie_self, map_zero]
  · dsimp only [eA]
    simp only [sectionRawAlgEquiv_bracket, map_add]
    exact leibniz_lie (eA u) (eA v) (eA w)
  · dsimp only [eA, eV]
    simp only [sectionRawModEquiv_bracket, sectionRawAlgEquiv_bracket, map_add]
    exact leibniz_lie (eA u) (eA v) (eV z)
  · dsimp only [eA, eV]
    rw [sectionRawAlgEquiv_bracket, sectionRawAlgEquiv_rawTwistedOp,
      sectionRawAlgEquiv_rawTwistedOp, LieModule.IsRelRotaBaxterOp.map_lie_relRotaBaxter,
      sectionRawAlgEquiv_rawTwistedOp]
    congr 1
    rw [map_sub, sectionRawModEquiv_bracket, sectionRawModEquiv_bracket,
      sectionRawAlgEquiv_rawTwistedOp, sectionRawAlgEquiv_rawTwistedOp]

/-- Bundled non-abelian `2`-cocycle `cocycleOfSection E sec` induced by a linear section. -/
noncomputable def cocycleOfSection [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    NonAbelianTwoCocycle T S :=
  NonAbelianTwoCocycle.ofIsNonAbelianTwoCocycle
    (cocycleOfSection_isNonAbelianTwoCocycle E sec)

@[simp]
theorem inclA_cocycleOfSection_omega [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (x y : A) :
    E.inclA ((cocycleOfSection E sec).omega x y) = ⁅sec.secA x, sec.secA y⁆ - sec.secA ⁅x, y⁆ := by
  simp [cocycleOfSection, inclA_rawOmega]

@[simp]
theorem inclV_cocycleOfSection_varpi [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (x : A) (v : V) :
    E.inclV ((cocycleOfSection E sec).varpi x v) = ⁅sec.secA x, sec.secV v⁆ - sec.secV ⁅x, v⁆ := by
  simp [cocycleOfSection, inclV_rawVarpi]

@[simp]
theorem inclA_cocycleOfSection_chi [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (v : V) :
    E.inclA ((cocycleOfSection E sec).chi v) = E.op (sec.secV v) - sec.secA (T v) := by
  simp [cocycleOfSection, inclA_rawChi]

@[simp]
theorem inclV_cocycleOfSection_mu [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (v : V) (a : B) :
    E.inclV ((cocycleOfSection E sec).mu v a) = -⁅E.inclA a, sec.secV v⁆ := by
  simp [cocycleOfSection, inclV_rawMu]

@[simp]
theorem inclA_cocycleOfSection_rhoB [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (x : A) (a : B) :
    E.inclA ((cocycleOfSection E sec).rhoB x a) = ⁅sec.secA x, E.inclA a⁆ := by
  simp [cocycleOfSection, inclA_rawRhoB]

@[simp]
theorem inclV_cocycleOfSection_rhoM [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (x : A) (m : M) :
    E.inclV ((cocycleOfSection E sec).rhoM x m) = ⁅sec.secA x, E.inclV m⁆ := by
  simp [cocycleOfSection, inclV_rawRhoM]

/-- Canonical isomorphism `Equiv (twistedOp (cocycleOfSection E sec)) E.op` induced by a linear
section `sec`. -/
noncomputable def twistedEquivOfSection [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    Equiv (twistedOp (cocycleOfSection E sec)) E.op where
  toLieEquiv :=
    { toFun := fun u ↦ E.inclA u.snd + sec.secA u.fst
      invFun := fun x ↦ ⟨E.projA x, sec.coordB x⟩
      left_inv := fun u ↦ TwistedAlg.ext (by simp) (by simp)
      right_inv := sec.inclA_coordB_add_secA
      map_add' := fun _ _ ↦ by
        simp only [TwistedAlg.add_fst, TwistedAlg.add_snd, map_add]; abel
      map_smul' := fun _ _ ↦ by
        simp only [TwistedAlg.smul_fst, TwistedAlg.smul_snd, map_smul,
          RingHom.id_apply, smul_add]
      map_lie' := fun {u v} ↦ by
        simp only [TwistedAlg.lie_fst, TwistedAlg.lie_snd, map_add, map_sub,
          inclA_cocycleOfSection_omega, inclA_cocycleOfSection_rhoB, ← LieHom.map_lie,
          add_lie, lie_add]
        rw [← lie_skew (E.inclA u.snd) (sec.secA v.fst)]
        abel }
  toLinearEquiv :=
    { toFun := fun u ↦ E.inclV u.snd + sec.secV u.fst
      invFun := fun v ↦ ⟨E.projV v, sec.coordM v⟩
      left_inv := fun u ↦ TwistedMod.ext (by simp) (by simp)
      right_inv := sec.inclV_coordM_add_secV
      map_add' := fun _ _ ↦ by
        simp only [TwistedMod.add_fst, TwistedMod.add_snd, map_add]; abel
      map_smul' := fun _ _ ↦ by
        simp only [TwistedMod.smul_fst, TwistedMod.smul_snd, map_smul, RingHom.id_apply, smul_add] }
  map_op' u := by
    change E.op (E.inclV u.snd + sec.secV u.fst) =
      E.inclA (twistedOp (cocycleOfSection E sec) u).snd +
        sec.secA (twistedOp (cocycleOfSection E sec) u).fst
    rw [twistedOp_fst, twistedOp_snd, map_add, map_add, NonAbelianExtension.op_inclV,
      inclA_cocycleOfSection_chi]
    abel
  map_lie_mod' x v := by
    change E.inclV ⁅x, v⁆.snd + sec.secV ⁅x, v⁆.fst =
      ⁅E.inclA x.snd + sec.secA x.fst, E.inclV v.snd + sec.secV v.fst⁆
    simp only [TwistedMod.lie_fst, TwistedMod.lie_snd, map_add, map_sub,
      inclV_cocycleOfSection_rhoM, inclV_cocycleOfSection_mu, inclV_cocycleOfSection_varpi,
      ← NonAbelianExtension.inclV_bracket_inclA_inclV, add_lie, lie_add]
    abel

@[simp]
theorem twistedEquivOfSection_lieEquiv_apply [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (u : TwistedAlg (cocycleOfSection E sec)) :
    (twistedEquivOfSection E sec).toLieEquiv u = E.inclA u.snd + sec.secA u.fst := by
  rfl

@[simp]
theorem twistedEquivOfSection_linearEquiv_apply [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (u : TwistedMod (cocycleOfSection E sec)) :
    (twistedEquivOfSection E sec).toLinearEquiv u = E.inclV u.snd + sec.secV u.fst := by
  rfl

/-- Difference linear map `ζ : A →ₗ[R] B` between two sections `sec₁` and `sec₂`. -/
noncomputable def sectionDiffA (E : NonAbelianExtension T S)
    (sec₁ sec₂ : ExtensionSection E) : A →ₗ[R] B where
  toFun x := E.toKerA.symm ⟨sec₁.secA x - sec₂.secA x, by simp [LieHom.mem_ker]⟩
  map_add' x y := by
    apply E.inclA_injective
    simp only [NonAbelianExtension.inclA_toKerA_symm, map_add]
    abel
  map_smul' r x := by
    apply E.inclA_injective
    simp only [NonAbelianExtension.inclA_toKerA_symm, map_smul, RingHom.id_apply, smul_sub]

@[simp]
theorem inclA_sectionDiffA (E : NonAbelianExtension T S) (sec₁ sec₂ : ExtensionSection E)
    (x : A) : E.inclA (sectionDiffA E sec₁ sec₂ x) = sec₁.secA x - sec₂.secA x :=
  E.inclA_toKerA_symm _

/-- Difference linear map `η : V →ₗ[R] M` between two sections `sec₁` and `sec₂`. -/
noncomputable def sectionDiffV (E : NonAbelianExtension T S)
    (sec₁ sec₂ : ExtensionSection E) : V →ₗ[R] M where
  toFun v := E.toKerV.symm ⟨sec₁.secV v - sec₂.secV v, by simp [LinearMap.mem_ker]⟩
  map_add' u v := by
    apply E.inclV_injective
    simp only [NonAbelianExtension.inclV_toKerV_symm, map_add]
    abel
  map_smul' r v := by
    apply E.inclV_injective
    simp only [NonAbelianExtension.inclV_toKerV_symm, map_smul, RingHom.id_apply, smul_sub]

@[simp]
theorem inclV_sectionDiffV (E : NonAbelianExtension T S) (sec₁ sec₂ : ExtensionSection E)
    (v : V) : E.inclV (sectionDiffV E sec₁ sec₂ v) = sec₁.secV v - sec₂.secV v :=
  E.inclV_toKerV_symm _

/-- The non-abelian `2`-cocycles induced by two sections `sec₁` and `sec₂` of `E` are equivalent
via `(sectionDiffA E sec₁ sec₂, sectionDiffV E sec₁ sec₂)`. -/
theorem cocycleOfSection_isEquivBy [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S)
    (sec₁ sec₂ : ExtensionSection E) :
    (cocycleOfSection E sec₁).IsEquivBy (cocycleOfSection E sec₂)
      (sectionDiffA E sec₁ sec₂) (sectionDiffV E sec₁ sec₂) := by
  rw [NonAbelianTwoCocycle.isEquivBy_def]
  refine ⟨fun x y ↦ E.inclA_injective ?_, fun x a ↦ E.inclA_injective ?_,
    fun x m ↦ E.inclV_injective ?_, fun v a ↦ E.inclV_injective ?_,
    fun v ↦ E.inclA_injective ?_, fun x v ↦ E.inclV_injective ?_⟩
  · rw [map_sub, inclA_cocycleOfSection_omega, inclA_cocycleOfSection_omega,
      map_add, map_sub, map_sub, inclA_cocycleOfSection_rhoB, inclA_cocycleOfSection_rhoB,
      LieHom.map_lie, inclA_sectionDiffA, inclA_sectionDiffA, inclA_sectionDiffA,
      lie_sub, lie_sub, sub_lie, lie_sub, lie_sub,
      ← lie_skew (sec₂.secA y) (sec₁.secA x), ← lie_skew (sec₂.secA y) (sec₂.secA x)]
    abel
  · rw [map_sub, inclA_cocycleOfSection_rhoB, inclA_cocycleOfSection_rhoB,
      LieHom.map_lie, inclA_sectionDiffA, sub_lie]
  · rw [map_sub, inclV_cocycleOfSection_rhoM, inclV_cocycleOfSection_rhoM,
      NonAbelianExtension.inclV_bracket_inclA_inclV, inclA_sectionDiffA, sub_lie]
  · rw [map_sub, inclV_cocycleOfSection_mu, inclV_cocycleOfSection_mu,
      map_neg, NonAbelianExtension.inclV_bracket_inclA_inclV, inclV_sectionDiffV, lie_sub]
    abel
  · rw [map_sub, inclA_cocycleOfSection_chi, inclA_cocycleOfSection_chi,
      map_sub, ← NonAbelianExtension.op_inclV, inclV_sectionDiffV, inclA_sectionDiffA, map_sub]
    abel
  · rw [map_sub, inclV_cocycleOfSection_varpi, inclV_cocycleOfSection_varpi,
      map_sub, map_sub, map_add, inclV_cocycleOfSection_rhoM,
      NonAbelianExtension.inclV_bracket_inclA_inclV, inclV_cocycleOfSection_mu,
      inclA_sectionDiffA, inclV_sectionDiffV, inclV_sectionDiffV]
    simp only [sub_lie, lie_sub]
    abel

/-- Any two sections of `E` induce equivalent non-abelian `2`-cocycles. -/
theorem cocycleOfSection_equiv [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S)
    (sec₁ sec₂ : ExtensionSection E) :
    (cocycleOfSection E sec₁).Equiv (cocycleOfSection E sec₂) :=
  (NonAbelianTwoCocycle.equiv_def _ _).mpr
    ⟨sectionDiffA E sec₁ sec₂, sectionDiffV E sec₁ sec₂, cocycleOfSection_isEquivBy E sec₁ sec₂⟩

end SectionCocycle

section ExtensionEquivAndClass

variable {R : Type uR} {A : Type uA} {V : Type uV} {B : Type uB} {M : Type uM} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

/-- The canonical non-abelian extension associated to a non-abelian `2`-cocycle `c`. -/
@[expose]
def ofNonAbelianTwoCocycle [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (c : NonAbelianTwoCocycle T S) :
    NonAbelianExtension.{uR, uA, uV, uB, uM, max uA uB, max uV uM} T S where
  EAlg := TwistedAlg c
  EMod := TwistedMod c
  instLieRing := inferInstance
  instLieAlgebra := inferInstance
  instAddCommGroup := inferInstance
  instModule := inferInstance
  instLieRingModule := inferInstance
  instLieModule := inferInstance
  op := twistedOp c
  instIsRelRotaBaxterOp := inferInstance
  inclHom :=
    { toLieHom :=
        { toFun := fun a ↦ ⟨0, a⟩
          map_add' := fun _ _ ↦ TwistedAlg.ext (add_zero _).symm rfl
          map_smul' := fun _ _ ↦ TwistedAlg.ext (smul_zero _).symm rfl
          map_lie' := fun {_ _} ↦ TwistedAlg.ext (lie_zero _).symm <| by
            simp only [TwistedAlg.lie_snd, map_zero, LinearMap.zero_apply, zero_add, sub_self] }
      toLinearMap :=
        { toFun := fun m ↦ ⟨0, m⟩
          map_add' := fun _ _ ↦ TwistedMod.ext (add_zero _).symm rfl
          map_smul' := fun _ _ ↦ TwistedMod.ext (smul_zero _).symm rfl }
      map_op' := fun m ↦ TwistedAlg.ext (by simp) (by simp)
      map_lie_mod' := fun a m ↦ TwistedMod.ext (lie_zero _).symm <| by simp }
  projHom :=
    { toLieHom :=
        { toFun := fun u ↦ u.fst
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          map_lie' := fun {_ _} ↦ rfl }
      toLinearMap :=
        { toFun := fun u ↦ u.fst
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_op' := fun u ↦ (twistedOp_fst c u).symm
      map_lie_mod' := fun _ _ ↦ rfl }
  isLieExtension :=
    { ker_eq_bot := by
        rw [LieHom.ker_eq_bot]
        intro a b h
        exact congrArg TwistedAlg.snd h
      range_eq_top := by
        rw [LieHom.range_eq_top]
        intro x
        exact ⟨⟨x, 0⟩, rfl⟩
      exact := by
        ext u
        constructor
        · rintro ⟨a, rfl⟩
          rfl
        · intro hu
          exact ⟨u.snd, TwistedAlg.ext (show (0 : A) = u.fst from hu.symm) rfl⟩ }
  inclV_ker_eq_bot' := by
    rw [LinearMap.ker_eq_bot]
    intro m₁ m₂ h
    exact congrArg TwistedMod.snd h
  projV_range_eq_top' := by
    rw [LinearMap.range_eq_top]
    intro v
    exact ⟨⟨v, 0⟩, rfl⟩
  exactV' := by
    ext u
    constructor
    · rintro ⟨m, rfl⟩
      rfl
    · intro hu
      exact ⟨u.snd, TwistedMod.ext (show (0 : V) = u.fst from hu.symm) rfl⟩

@[simp]
theorem ofNonAbelianTwoCocycle_inclA_apply [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (c : NonAbelianTwoCocycle T S) (a : B) :
    (ofNonAbelianTwoCocycle c).inclA a = ⟨0, a⟩ := by
  rfl

@[simp]
theorem ofNonAbelianTwoCocycle_inclV_apply [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (c : NonAbelianTwoCocycle T S) (m : M) :
    (ofNonAbelianTwoCocycle c).inclV m = ⟨0, m⟩ := by
  rfl

@[simp]
theorem ofNonAbelianTwoCocycle_projA_apply [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (c : NonAbelianTwoCocycle T S) (u : TwistedAlg c) :
    (ofNonAbelianTwoCocycle c).projA u = u.fst := by
  rfl

@[simp]
theorem ofNonAbelianTwoCocycle_projV_apply [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (c : NonAbelianTwoCocycle T S) (u : TwistedMod c) :
    (ofNonAbelianTwoCocycle c).projV u = u.fst := by
  rfl

/-- Canonical section `(x ↦ ⟨x, 0⟩, v ↦ ⟨v, 0⟩)` of `ofNonAbelianTwoCocycle c`. -/
def canonicalSection [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (c : NonAbelianTwoCocycle T S) : ExtensionSection (ofNonAbelianTwoCocycle c) where
  secA :=
    { toFun := fun x ↦ ⟨x, 0⟩
      map_add' := fun _ _ ↦ TwistedAlg.ext rfl (add_zero _).symm
      map_smul' := fun _ _ ↦ TwistedAlg.ext rfl (smul_zero _).symm }
  secV :=
    { toFun := fun v ↦ ⟨v, 0⟩
      map_add' := fun _ _ ↦ TwistedMod.ext rfl (add_zero _).symm
      map_smul' := fun _ _ ↦ TwistedMod.ext rfl (smul_zero _).symm }
  projA_secA' _ := rfl
  projV_secV' _ := rfl

@[simp]
theorem canonicalSection_secA_apply [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (c : NonAbelianTwoCocycle T S) (x : A) :
    (canonicalSection c).secA x = ⟨x, 0⟩ := by
  rfl

@[simp]
theorem canonicalSection_secV_apply [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (c : NonAbelianTwoCocycle T S) (v : V) :
    (canonicalSection c).secV v = ⟨v, 0⟩ := by
  rfl

@[simp]
theorem cocycleOfSection_ofNonAbelianTwoCocycle [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (c : NonAbelianTwoCocycle T S) :
    cocycleOfSection (ofNonAbelianTwoCocycle c) (canonicalSection c) = c := by
  ext x y
  · apply (ofNonAbelianTwoCocycle c).inclA_injective
    simp only [inclA_cocycleOfSection_omega, canonicalSection_secA_apply,
      ofNonAbelianTwoCocycle_inclA_apply]
    change (⁅(⟨x, 0⟩ : TwistedAlg c), (⟨y, 0⟩ : TwistedAlg c)⁆ -
      (⟨⁅x, y⁆, 0⟩ : TwistedAlg c)) = ⟨0, c.omega x y⟩
    exact TwistedAlg.ext (by simp) (by simp)
  · apply (ofNonAbelianTwoCocycle c).inclV_injective
    simp only [inclV_cocycleOfSection_varpi, canonicalSection_secA_apply,
      canonicalSection_secV_apply, ofNonAbelianTwoCocycle_inclV_apply]
    change (⁅(⟨x, 0⟩ : TwistedAlg c), (⟨y, 0⟩ : TwistedMod c)⁆ - ⟨⁅x, y⁆, 0⟩) =
      ⟨0, c.varpi x y⟩
    exact TwistedMod.ext (by simp) (by simp)
  · apply (ofNonAbelianTwoCocycle c).inclA_injective
    simp only [inclA_cocycleOfSection_chi, canonicalSection_secV_apply,
      canonicalSection_secA_apply, ofNonAbelianTwoCocycle_inclA_apply]
    change (twistedOp c ⟨x, 0⟩ - ⟨T x, 0⟩) = ⟨0, c.chi x⟩
    exact TwistedAlg.ext (by simp) (by simp)
  · apply (ofNonAbelianTwoCocycle c).inclV_injective
    simp only [inclV_cocycleOfSection_mu, ofNonAbelianTwoCocycle_inclA_apply,
      canonicalSection_secV_apply, ofNonAbelianTwoCocycle_inclV_apply]
    change (-⁅(⟨0, y⟩ : TwistedAlg c), (⟨x, 0⟩ : TwistedMod c)⁆) = ⟨0, c.mu x y⟩
    exact TwistedMod.ext (by simp) (by simp)
  · apply (ofNonAbelianTwoCocycle c).inclA_injective
    simp only [inclA_cocycleOfSection_rhoB, canonicalSection_secA_apply,
      ofNonAbelianTwoCocycle_inclA_apply]
    change ⁅(⟨x, 0⟩ : TwistedAlg c), (⟨0, y⟩ : TwistedAlg c)⁆ = ⟨0, c.rhoB x y⟩
    exact TwistedAlg.ext (by simp) (by simp)
  · apply (ofNonAbelianTwoCocycle c).inclV_injective
    simp only [inclV_cocycleOfSection_rhoM, canonicalSection_secA_apply,
      ofNonAbelianTwoCocycle_inclV_apply]
    change ⁅(⟨x, 0⟩ : TwistedAlg c), (⟨0, y⟩ : TwistedMod c)⁆ = ⟨0, c.rhoM x y⟩
    exact TwistedMod.ext (by simp) (by simp)

/-- Equivalence of non-abelian extensions: an isomorphism `ℰ₁ ≃ ℰ₂` commuting with the
canonical inclusions `ℬ → ℰᵢ` and projections `ℰᵢ → 𝒜`. -/
@[ext]
structure ExtensionEquiv
    (E₁ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S)
    (E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₃, uE₄} T S) extends
    LieAlgebra.RelRotaBaxter.Equiv E₁.op E₂.op where
  /-- Commutation with base inclusion `B → Eᵢ.EAlg`. -/
  map_inclA' : ∀ a : B, toLieEquiv (E₁.inclA a) = E₂.inclA a
  /-- Commutation with module inclusion `M → Eᵢ.EMod`. -/
  map_inclV' : ∀ m : M, toLinearEquiv (E₁.inclV m) = E₂.inclV m
  /-- Commutation with base projection `Eᵢ.EAlg → A`. -/
  map_projA' : ∀ x : E₁.EAlg, E₂.projA (toLieEquiv x) = E₁.projA x
  /-- Commutation with module projection `Eᵢ.EMod → V`. -/
  map_projV' : ∀ v : E₁.EMod, E₂.projV (toLinearEquiv v) = E₁.projV v

namespace ExtensionEquiv

@[simp]
theorem map_inclA {E₁ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S}
    {E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₃, uE₄} T S}
    (e : ExtensionEquiv E₁ E₂) (a : B) : e.toLieEquiv (E₁.inclA a) = E₂.inclA a :=
  e.map_inclA' a

@[simp]
theorem map_inclV {E₁ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S}
    {E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₃, uE₄} T S}
    (e : ExtensionEquiv E₁ E₂) (m : M) : e.toLinearEquiv (E₁.inclV m) = E₂.inclV m :=
  e.map_inclV' m

@[simp]
theorem map_projA {E₁ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S}
    {E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₃, uE₄} T S}
    (e : ExtensionEquiv E₁ E₂) (x : E₁.EAlg) : E₂.projA (e.toLieEquiv x) = E₁.projA x :=
  e.map_projA' x

@[simp]
theorem map_projV {E₁ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S}
    {E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₃, uE₄} T S}
    (e : ExtensionEquiv E₁ E₂) (v : E₁.EMod) : E₂.projV (e.toLinearEquiv v) = E₁.projV v :=
  e.map_projV' v

/-- Reflexivity of extension equivalence. -/
def refl (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    ExtensionEquiv E E where
  toEquiv := LieAlgebra.RelRotaBaxter.Equiv.refl E.op
  map_inclA' _ := by simp
  map_inclV' _ := by simp
  map_projA' _ := by simp
  map_projV' _ := by simp

/-- Symmetry of extension equivalence. -/
def symm {E₁ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S}
    {E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₃, uE₄} T S}
    (e : ExtensionEquiv E₁ E₂) : ExtensionEquiv E₂ E₁ where
  toEquiv := e.toEquiv.symm
  map_inclA' a := e.toLieEquiv.injective <| by
    rw [LieAlgebra.RelRotaBaxter.Equiv.symm_toLieEquiv]
    change e.toLieEquiv (e.toLieEquiv.symm (E₂.inclA a)) = e.toLieEquiv (E₁.inclA a)
    rw [e.toLieEquiv.apply_symm_apply, e.map_inclA]
  map_inclV' m := e.toLinearEquiv.injective <| by
    simp only [LieAlgebra.RelRotaBaxter.Equiv.symm_toLinearEquiv, LinearEquiv.apply_symm_apply,
      e.map_inclV]
  map_projA' x := by
    simp only [LieAlgebra.RelRotaBaxter.Equiv.symm_toLieEquiv]
    calc E₁.projA (e.toLieEquiv.symm x)
        = E₂.projA (e.toLieEquiv (e.toLieEquiv.symm x)) := (e.map_projA _).symm
      _ = E₂.projA x := by rw [e.toLieEquiv.apply_symm_apply]
  map_projV' v := by
    simp only [LieAlgebra.RelRotaBaxter.Equiv.symm_toLinearEquiv]
    calc E₁.projV (e.toLinearEquiv.symm v)
        = E₂.projV (e.toLinearEquiv (e.toLinearEquiv.symm v)) := (e.map_projV _).symm
      _ = E₂.projV v := by rw [e.toLinearEquiv.apply_symm_apply]

/-- Transitivity of extension equivalence. -/
def trans {E₁ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S}
    {E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₃, uE₄} T S}
    {E₃ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₅, uE₆} T S}
    (e₁ : ExtensionEquiv E₁ E₂) (e₂ : ExtensionEquiv E₂ E₃) :
    ExtensionEquiv E₁ E₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_inclA' a := by
    simp only [LieAlgebra.RelRotaBaxter.Equiv.trans_toLieEquiv, LieEquiv.trans_apply,
      e₁.map_inclA, e₂.map_inclA]
  map_inclV' m := by
    simp only [LieAlgebra.RelRotaBaxter.Equiv.trans_toLinearEquiv, LinearEquiv.trans_apply,
      e₁.map_inclV, e₂.map_inclV]
  map_projA' x := by
    simp only [LieAlgebra.RelRotaBaxter.Equiv.trans_toLieEquiv, LieEquiv.trans_apply,
      e₂.map_projA, e₁.map_projA]
  map_projV' v := by
    simp only [LieAlgebra.RelRotaBaxter.Equiv.trans_toLinearEquiv, LinearEquiv.trans_apply,
      e₂.map_projV, e₁.map_projV]

/-- Push a linear section along an extension equivalence `e : ExtensionEquiv E₁ E₂`. -/
def compSection {E₁ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S}
    {E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₃, uE₄} T S}
    (e : ExtensionEquiv E₁ E₂) (sec : ExtensionSection E₁) : ExtensionSection E₂ where
  secA := e.toLieEquiv.toLinearEquiv.toLinearMap.comp sec.secA
  secV := e.toLinearEquiv.toLinearMap.comp sec.secV
  projA_secA' x := by simp [e.map_projA]
  projV_secV' v := by simp [e.map_projV]

@[simp]
theorem compSection_secA {E₁ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S}
    {E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₃, uE₄} T S}
    (e : ExtensionEquiv E₁ E₂) (sec : ExtensionSection E₁) (x : A) :
    (e.compSection sec).secA x = e.toLieEquiv (sec.secA x) := by
  rfl

@[simp]
theorem compSection_secV {E₁ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S}
    {E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₃, uE₄} T S}
    (e : ExtensionEquiv E₁ E₂) (sec : ExtensionSection E₁) (v : V) :
    (e.compSection sec).secV v = e.toLinearEquiv (sec.secV v) := by
  rfl

theorem cocycleOfSection_compSection [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S]
    {E₁ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S}
    {E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₃, uE₄} T S}
    (e : ExtensionEquiv E₁ E₂) (sec : ExtensionSection E₁) :
    cocycleOfSection E₂ (e.compSection sec) = cocycleOfSection E₁ sec := by
  ext x y
  · apply E₂.inclA_injective
    rw [inclA_cocycleOfSection_omega, compSection_secA, compSection_secA, compSection_secA,
      ← LieEquiv.map_lie, ← map_sub, ← inclA_cocycleOfSection_omega, e.map_inclA]
  · apply E₂.inclV_injective
    rw [inclV_cocycleOfSection_varpi, compSection_secA, compSection_secV, compSection_secV,
      ← e.map_lie_mod, ← map_sub, ← inclV_cocycleOfSection_varpi, e.map_inclV]
  · apply E₂.inclA_injective
    rw [inclA_cocycleOfSection_chi, compSection_secV, compSection_secA, e.map_op,
      ← map_sub, ← inclA_cocycleOfSection_chi, e.map_inclA]
  · apply E₂.inclV_injective
    rw [inclV_cocycleOfSection_mu, compSection_secV, ← e.map_inclA,
      ← e.map_lie_mod, ← map_neg, ← inclV_cocycleOfSection_mu, e.map_inclV]
  · apply E₂.inclA_injective
    rw [inclA_cocycleOfSection_rhoB, compSection_secA, ← e.map_inclA,
      ← LieEquiv.map_lie, ← inclA_cocycleOfSection_rhoB, e.map_inclA]
  · apply E₂.inclV_injective
    rw [inclV_cocycleOfSection_rhoM, compSection_secA, ← e.map_inclV,
      ← e.map_lie_mod, ← inclV_cocycleOfSection_rhoM, e.map_inclV]

end ExtensionEquiv

/-- An equivalence of non-abelian `2`-cocycles yields an equivalence between the corresponding
cocycle-model extensions. -/
def extensionEquivOfCocycleEquiv [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    {c c' : NonAbelianTwoCocycle T S} {ζ : A →ₗ[R] B} {η : V →ₗ[R] M} (h : c.IsEquivBy c' ζ η) :
    ExtensionEquiv (ofNonAbelianTwoCocycle c) (ofNonAbelianTwoCocycle c') where
  toEquiv := twistedEquivOfCocycleEquiv h
  map_inclA' a := (twistedEquivOfCocycleEquiv_lieEquiv_apply h ⟨0, a⟩).trans (by simp)
  map_inclV' m := (twistedEquivOfCocycleEquiv_linearEquiv_apply h ⟨0, m⟩).trans (by simp)
  map_projA' u := congrArg TwistedAlg.fst (twistedEquivOfCocycleEquiv_lieEquiv_apply h u)
  map_projV' u := congrArg TwistedMod.fst (twistedEquivOfCocycleEquiv_linearEquiv_apply h u)

/-- Every extension `E` with a linear section `sec` is equivalent to the cocycle-model extension
`ofNonAbelianTwoCocycle (cocycleOfSection E sec)`. -/
noncomputable def extensionEquivTwistedOfSection [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) (sec : ExtensionSection E) :
    ExtensionEquiv (ofNonAbelianTwoCocycle (cocycleOfSection E sec)) E where
  toEquiv := twistedEquivOfSection E sec
  map_inclA' a := (twistedEquivOfSection_lieEquiv_apply E sec ⟨0, a⟩).trans (by simp)
  map_inclV' m := (twistedEquivOfSection_linearEquiv_apply E sec ⟨0, m⟩).trans (by simp)
  map_projA' u := by
    refine (congrArg E.projA (twistedEquivOfSection_lieEquiv_apply E sec u)).trans ?_
    simp only [map_add, NonAbelianExtension.projA_inclA, ExtensionSection.projA_secA, zero_add]
    rfl
  map_projV' u := by
    refine (congrArg E.projV (twistedEquivOfSection_linearEquiv_apply E sec u)).trans ?_
    simp only [map_add, NonAbelianExtension.projV_inclV, ExtensionSection.projV_secV, zero_add]
    rfl

/-- Setoid of non-abelian extensions of `T` by `S` under existence of `ExtensionEquiv`. -/
def extensionSetoid (T : V →ₗ[R] A) (S : M →ₗ[R] B) :
    Setoid (NonAbelianExtension.{uR, uA, uV, uB, uM, max uA uB, max uV uM} T S) where
  r E₁ E₂ := Nonempty (ExtensionEquiv E₁ E₂)
  iseqv := ⟨fun E ↦ ⟨ExtensionEquiv.refl E⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Set of equivalence classes `Ext_nab(𝒜, ℬ)` of non-abelian extensions of `𝒜` by `ℬ`. -/
abbrev ExtNab (T : V →ₗ[R] A) (S : M →ₗ[R] B) :=
  Quotient (extensionSetoid T S)

/-- Canonical quotient projection into `ExtNab T S`. -/
def extNabMk {T : V →ₗ[R] A} {S : M →ₗ[R] B}
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, max uA uB, max uV uM} T S) : ExtNab T S :=
  Quotient.mk (extensionSetoid T S) E

theorem extNabMk_def (E : NonAbelianExtension.{uR, uA, uV, uB, uM, max uA uB, max uV uM} T S) :
    extNabMk E = Quotient.mk (extensionSetoid T S) E := by
  rfl

theorem extNabMk_surjective : Function.Surjective (extNabMk (T := T) (S := S)) :=
  Quotient.mk_surjective

theorem extNabMk_eq_iff
    {E₁ E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, max uA uB, max uV uM} T S} :
    extNabMk E₁ = extNabMk E₂ ↔ Nonempty (ExtensionEquiv E₁ E₂) := by
  rw [extNabMk_def, extNabMk_def]
  exact Quotient.eq (r := extensionSetoid T S)

/-- Cohomology class of a non-abelian extension computed from a given linear section. -/
noncomputable def extensionClassOfSection [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    NonAbelianSecondCohomology T S :=
  nonAbelianSecondCohomologyMk (cocycleOfSection E sec)

/-- Defining equality for `extensionClassOfSection`. -/
theorem extensionClassOfSection_def [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    extensionClassOfSection E sec = nonAbelianSecondCohomologyMk (cocycleOfSection E sec) := by
  rfl

theorem extensionClassOfSection_eq [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S)
    (sec₁ sec₂ : ExtensionSection E) :
    extensionClassOfSection E sec₁ = extensionClassOfSection E sec₂ :=
  nonAbelianSecondCohomologyMk_eq_iff.mpr (cocycleOfSection_equiv E sec₁ sec₂)

theorem extensionClassOfSection_congr [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S]
    {E₁ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S}
    {E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₃, uE₄} T S}
    (e : ExtensionEquiv E₁ E₂) (sec₁ : ExtensionSection E₁) (sec₂ : ExtensionSection E₂) :
    extensionClassOfSection E₁ sec₁ = extensionClassOfSection E₂ sec₂ := by
  have h1 : extensionClassOfSection E₁ sec₁ = extensionClassOfSection E₂ (e.compSection sec₁) := by
    simp only [extensionClassOfSection, e.cocycleOfSection_compSection]
  exact h1.trans (extensionClassOfSection_eq E₂ (e.compSection sec₁) sec₂)

namespace NonAbelianExtension

/-- The canonical non-abelian second cohomology class `[ℰ] ∈ ℋ²_nab(𝒜, ℬ)` of an extension
over projective `R`-modules (in particular, over any field). -/
noncomputable def extensionClass [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) :
    NonAbelianSecondCohomology T S :=
  extensionClassOfSection E (Classical.choice E.exists_section_of_projective)

theorem extensionClass_eq_mk_cocycleOfSection [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S)
    (sec : ExtensionSection E) :
    E.extensionClass = nonAbelianSecondCohomologyMk (cocycleOfSection E sec) :=
  extensionClassOfSection_eq E (Classical.choice E.exists_section_of_projective) sec

theorem extensionClass_congr [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    {E₁ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S}
    {E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₃, uE₄} T S}
    (e : ExtensionEquiv E₁ E₂) : E₁.extensionClass = E₂.extensionClass :=
  extensionClassOfSection_congr e _ _

end NonAbelianExtension

private noncomputable def extNabToH2Aux [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S] :
    ExtNab T S → NonAbelianSecondCohomology T S :=
  Quotient.lift (fun E ↦ E.extensionClass) fun _ _ ⟨e⟩ ↦ NonAbelianExtension.extensionClass_congr e

private lemma extNabToH2Aux_mk [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, max uA uB, max uV uM} T S) :
    extNabToH2Aux (extNabMk E) = E.extensionClass := by
  rw [extNabToH2Aux, extNabMk_def, Quotient.lift_mk]

private noncomputable def h2ToExtNabAux [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S] :
    NonAbelianSecondCohomology T S → ExtNab T S :=
  Quotient.lift (fun c ↦ extNabMk (ofNonAbelianTwoCocycle c)) fun c₁ c₂ hc ↦
    let hq : nonAbelianSecondCohomologyMk c₁ = nonAbelianSecondCohomologyMk c₂ := by
      rw [nonAbelianSecondCohomologyMk_def, nonAbelianSecondCohomologyMk_def]
      exact Quotient.sound hc
    let ⟨_, _, h⟩ :=
      (NonAbelianTwoCocycle.equiv_def c₁ c₂).mp (nonAbelianSecondCohomologyMk_eq_iff.mp hq)
    extNabMk_eq_iff.mpr ⟨extensionEquivOfCocycleEquiv h⟩

private lemma h2ToExtNabAux_mk [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (c : NonAbelianTwoCocycle T S) :
    h2ToExtNabAux (nonAbelianSecondCohomologyMk c) = extNabMk (ofNonAbelianTwoCocycle c) := by
  rw [h2ToExtNabAux, nonAbelianSecondCohomologyMk_def, Quotient.lift_mk]

/-- Bijection classifying non-abelian extensions of `𝒜` by `ℬ` via `ℋ²_nab(𝒜, ℬ)`
(`ExtNab T S ≃ NonAbelianSecondCohomology T S`) over projective `R`-modules `A` and `V`. -/
noncomputable def extNabEquivH2Nab [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S] :
    ExtNab T S ≃ NonAbelianSecondCohomology T S where
  toFun := extNabToH2Aux
  invFun := h2ToExtNabAux
  left_inv q := by
    obtain ⟨E, rfl⟩ := extNabMk_surjective q
    obtain ⟨sec⟩ := E.exists_section_of_projective
    rw [extNabToH2Aux_mk, NonAbelianExtension.extensionClass_eq_mk_cocycleOfSection E sec,
      h2ToExtNabAux_mk]
    exact extNabMk_eq_iff.mpr ⟨extensionEquivTwistedOfSection E sec⟩
  right_inv q := by
    obtain ⟨c, rfl⟩ := nonAbelianSecondCohomologyMk_surjective q
    rw [h2ToExtNabAux_mk, extNabToH2Aux_mk,
      NonAbelianExtension.extensionClass_eq_mk_cocycleOfSection
        (ofNonAbelianTwoCocycle c) (canonicalSection c),
      cocycleOfSection_ofNonAbelianTwoCocycle]

@[simp]
theorem extNabEquivH2Nab_mk [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, max uA uB, max uV uM} T S) :
    extNabEquivH2Nab (extNabMk E) = E.extensionClass :=
  extNabToH2Aux_mk E

@[simp]
theorem extNabEquivH2Nab_symm_mk [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (c : NonAbelianTwoCocycle T S) :
    extNabEquivH2Nab.symm (nonAbelianSecondCohomologyMk c) =
      extNabMk (ofNonAbelianTwoCocycle c) :=
  h2ToExtNabAux_mk c

end ExtensionEquivAndClass

section AbelianClassification

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type uR} {A : Type uA} {V : Type uV} {B : Type uB} {M : Type uM} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}
  [IsLieAbelian B] [LieModule.IsTrivial B M]

/-- Representation `Rep T S` induced by an abelian extension `E` via any linear section. -/
noncomputable def abelianRepOfSection [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    Rep T S :=
  (cocycleOfSection E sec).toRep

/-- Defining equality for `abelianRepOfSection`. -/
theorem abelianRepOfSection_def [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    abelianRepOfSection E sec = (cocycleOfSection E sec).toRep := by
  rfl

theorem abelianRepOfSection_eq_of_section [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S)
    (sec₁ sec₂ : ExtensionSection E) :
    abelianRepOfSection E sec₁ = abelianRepOfSection E sec₂ := by
  have heq := (NonAbelianTwoCocycle.equiv_def _ _).mp (cocycleOfSection_equiv E sec₁ sec₂)
  rcases heq with ⟨ζ, η, h⟩
  rcases (NonAbelianTwoCocycle.isEquivBy_def _ _ _ _).mp h with ⟨_, h2, h3, h4, _, _⟩
  refine Rep.ext (LieHom.ext fun x ↦ LinearMap.ext fun b ↦ ?_)
    (LieHom.ext fun x ↦ LinearMap.ext fun m ↦ ?_)
    (LinearMap.ext fun v ↦ LinearMap.ext fun b ↦ ?_)
  · simp only [abelianRepOfSection, NonAbelianTwoCocycle.toRep_rhoB]
    exact sub_eq_zero.mp (by simpa [trivial_lie_zero] using h2 x b)
  · simp only [abelianRepOfSection, NonAbelianTwoCocycle.toRep_rhoM]
    exact sub_eq_zero.mp (by simpa [trivial_lie_zero] using h3 x m)
  · simp only [abelianRepOfSection, NonAbelianTwoCocycle.toRep_mu]
    exact sub_eq_zero.mp (by simpa [trivial_lie_zero] using h4 v b)

theorem abelianRepOfSection_congr [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S]
    {E₁ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S}
    {E₂ : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₃, uE₄} T S}
    (e : ExtensionEquiv E₁ E₂) (sec₁ : ExtensionSection E₁) (sec₂ : ExtensionSection E₂) :
    abelianRepOfSection E₁ sec₁ = abelianRepOfSection E₂ sec₂ := by
  have h1 : abelianRepOfSection E₁ sec₁ = abelianRepOfSection E₂ (e.compSection sec₁) := by
    simp only [abelianRepOfSection, e.cocycleOfSection_compSection]
  exact h1.trans (abelianRepOfSection_eq_of_section E₂ (e.compSection sec₁) sec₂)

/-- The canonical representation `Rep T S` induced by an abelian extension `E` over projective
`R`-modules. -/
noncomputable def extensionRep [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) : Rep T S :=
  abelianRepOfSection E (Classical.choice E.exists_section_of_projective)

theorem extensionRep_eq_abelianRepOfSection [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) (sec : ExtensionSection E) :
    extensionRep E = abelianRepOfSection E sec :=
  abelianRepOfSection_eq_of_section E _ sec

theorem extensionRep_eq_toRep [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, uE₁, uE₂} T S) (sec : ExtensionSection E) :
    extensionRep E = (cocycleOfSection E sec).toRep :=
  (extensionRep_eq_abelianRepOfSection E sec).trans (abelianRepOfSection_def E sec)

/-- Induced representation on equivalence classes `ExtNab T S`. -/
noncomputable def extNabRep [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S] :
    ExtNab T S → Rep T S :=
  Quotient.lift (fun E ↦ extensionRep E) fun _ _ ⟨e⟩ ↦
    abelianRepOfSection_congr e _ _

@[simp]
theorem extNabRep_mk [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, max uA uB, max uV uM} T S) :
    extNabRep (extNabMk E) = extensionRep E := by
  rw [extNabRep, extNabMk_def, Quotient.lift_mk]

/-- Disjoint-union classification of abelian extensions over projective `R`-modules `A` and `V`:
`ExtNab T S` classifies as `Σ rep : Rep T S, secondCohomology rep`. -/
noncomputable def extAbEquivSigma [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S] :
    ExtNab T S ≃ Σ rep : Rep T S, secondCohomology rep :=
  extNabEquivH2Nab.trans nonAbelianSecondCohomologyEquivSigma

@[simp]
theorem extAbEquivSigma_mk_fst [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension.{uR, uA, uV, uB, uM, max uA uB, max uV uM} T S) :
    (extAbEquivSigma (extNabMk E)).1 = extensionRep E := by
  obtain ⟨sec⟩ := E.exists_section_of_projective
  rw [extAbEquivSigma, Equiv.trans_apply, extNabEquivH2Nab_mk,
    NonAbelianExtension.extensionClass_eq_mk_cocycleOfSection E sec,
    nonAbelianSecondCohomologyEquivSigma_mk, extensionRep_eq_abelianRepOfSection E sec]
  rfl

private def sigmaFiberEquiv {α : Type*} (β : α → Type*) (a : α) :
    { p : Σ x : α, β x // p.1 = a } ≃ β a where
  toFun p := p.2 ▸ p.1.2
  invFun b := ⟨⟨a, b⟩, rfl⟩
  left_inv p := by
    rcases p with ⟨⟨x, b⟩, rfl⟩
    rfl
  right_inv _ := rfl

/-- Fixed-representation fiber classification: equivalence classes of abelian extensions over
projective `R`-modules `A` and `V` inducing `rep : Rep T S` classify as `secondCohomology rep`. -/
noncomputable def extAbWithRepEquivSecondCohomology [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule R B M]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S] (rep : Rep T S) :
    { q : ExtNab T S // extNabRep q = rep } ≃ secondCohomology rep :=
  (Equiv.subtypeEquiv extAbEquivSigma fun q ↦ by
    obtain ⟨E, rfl⟩ := extNabMk_surjective q
    rw [extAbEquivSigma_mk_fst, extNabRep_mk]).trans (sigmaFiberEquiv secondCohomology rep)

end AbelianClassification

end Papers.arxiv_2404_02752
