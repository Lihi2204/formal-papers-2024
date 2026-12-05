module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Chacón, María Camila Ramírez,
   Armando Reyes, "Maps between schematic semi-graded rings", arXiv:2401.15631,
   https://arxiv.org/abs/2401.15631. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15631.SemiGradedRing
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Categories of Semi-Graded and Localizable Semi-Graded Modules and Adjoint Functors

Formalization of the categorical structures and adjoint functors from Section 2 and Section 3
of Andrés Chacón, María Camila Ramírez, and Armando Reyes,
*Maps between schematic semi-graded rings* (`arXiv:2401.15631v1`):

- **Categories $\mathsf{SGR}\text{-}R$ and $\mathsf{LSG}\text{-}R$**:
  - `SGRModule`, `SGRHom`, and `SGRModCat`: the category of semi-graded $R$-modules and
    homogeneous $R$-linear maps, shown to be preadditive with zero object, binary biproducts,
    kernels, cokernels, normal monomorphisms and epimorphisms, and hence abelian.
  - `sgrDirectSum`: arbitrary direct sums $\bigoplus_{i \in I} M_i$ with homogeneous pieces
    $(\bigoplus_i M_i)_p = \bigoplus_i (M_i)_p$, forming a semi-graded $R$-module and categorical
    coproduct in $\mathsf{SGR}\text{-}R$.
  - `isLSGProperty` and `LSGModCat`: the full subcategory of localizable semi-graded
    ($\mathsf{LSG}$) $R$-modules, closed under zero, subobjects, quotients, binary biproducts,
    and direct sums, and hence abelian.
- **Scalar restriction, exceptional pullback, and pullback functors**:
  - `restrictScalarsSGR`: scalar restriction
    $f_* : \mathsf{SGR}\text{-}S \to \mathsf{SGR}\text{-}R$
    along a homogeneous ring homomorphism $f : R \to S$, specialized to the canonical quotient
    map $R \to R/J$ for a semi-graded two-sided ideal $J$ as the fully faithful functor
    `pushforwardSGR` ($f_* : \mathsf{SGR}\text{-}R/J \to \mathsf{SGR}\text{-}R$).
  - `exceptionalPullbackSubmodule`, `exceptionalPullbackObj`, `exceptionalPullbackSGR`, and
    `adjPushforwardExceptionalSGR`: the right adjoint $f^! : \mathsf{SGR}\text{-}R \to
    \mathsf{SGR}\text{-}R/J$ sending $M$ to the largest semi-graded $R$-submodule of $M$
    annihilated by $J$, with adjunction $f_* \dashv f^!$.
  - `pullbackSubmodule`, `pullbackObj`, `pullbackSGR`, and `adjPullbackPushforwardSGR`: the
    left adjoint $f^* : \mathsf{SGR}\text{-}R \to \mathsf{SGR}\text{-}R/J$ sending $M$ to
    $M / \langle J M \rangle^{\mathsf{SG}}$, with adjunction $f^* \dashv f_*$.
  - `pushforwardLSG`, `exceptionalPullbackLSG`, `pullbackLSG`, `adjPushforwardExceptionalLSG`,
    and `adjPullbackPushforwardLSG`: restrictions of $f_*$, $f^!$, and $f^*$ and their
    adjunctions to $\mathsf{LSG}$ module categories when $J$ is a compatible semi-graded ideal.
-/

@[expose] public section

namespace Papers.arxiv_2401_15631

open CategoryTheory DirectSum

universe u v w

/-! ### 1. The category `SGR-R` of semi-graded modules -/

section SGRCategory

/-- A semi-graded `R`-module `(M, M_piece)` over a semi-graded ring `(R, R_piece)`, bundling
the underlying `R`-module `carrier` together with its `ℤ`-indexed internal direct-sum
decomposition `piece : ℤ → AddSubgroup carrier`. -/
structure SGRModule {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R) where
  /-- The underlying carrier type of the semi-graded module. -/
  carrier : Type v
  /-- The additive commutative group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The left `R`-module structure on `carrier`. -/
  [module : Module R carrier]
  /-- The `ℤ`-indexed family of homogeneous additive subgroups `M_p`. -/
  piece : ℤ → AddSubgroup carrier
  /-- The internal direct-sum decomposition `M = ⨁ p : ℤ, M_p`. -/
  [decomp : DirectSum.Decomposition piece]
  /-- The semi-graded module compatibility condition. -/
  isSG : IsSemiGradedModule R_piece piece

attribute [local instance] SGRModule.addCommGroup SGRModule.module SGRModule.decomp

/-- A morphism in `SGR-R`: an `R`-linear map preserving homogeneous pieces (`f (M_n) ⊆ N_n`). -/
@[ext]
structure SGRHom {R : Type u} [Ring R] {R_piece : ℤ → AddSubgroup R}
    (M N : SGRModule.{u, v} R_piece) where
  /-- The underlying `R`-linear map. -/
  hom : M.carrier →ₗ[R] N.carrier
  /-- Homogeneity of the underlying linear map. -/
  isHomogeneous : IsHomogeneousLinearMap M.piece N.piece hom

/-- The category `SGR-R` of semi-graded `R`-modules and homogeneous `R`-linear maps. -/
abbrev SGRModCat := @SGRModule

section Instances

variable {R : Type u} [Ring R] {R_piece : ℤ → AddSubgroup R}

/-- Category structure on `SGRModule.{u, v} R_piece` (`SGR-R`). -/
instance instCategorySGRModule : Category (SGRModule.{u, v} R_piece) where
  Hom M N := SGRHom.{u, v} M N
  id M := ⟨LinearMap.id, isHomogeneousLinearMap_id M.piece⟩
  comp f g := ⟨g.hom.comp f.hom, g.isHomogeneous.comp f.isHomogeneous⟩
  id_comp _ := SGRHom.ext (LinearMap.id_comp _)
  comp_id _ := SGRHom.ext (LinearMap.comp_id _)
  assoc _ _ _ := SGRHom.ext (LinearMap.comp_assoc _ _ _)

/-- Category structure on the `SGRModCat` abbreviation. -/
instance instCategorySGRModCat : Category (SGRModCat.{u, v} R_piece) :=
  instCategorySGRModule

@[ext]
theorem sgrHom_ext {M N : SGRModCat.{u, v} R_piece} {f g : M ⟶ N}
    (h : ∀ x : M.carrier, f.hom x = g.hom x) : f = g :=
  SGRHom.ext (LinearMap.ext h)

@[simp]
theorem sgrHom_id_hom (M : SGRModCat.{u, v} R_piece) :
    (𝟙 M : M ⟶ M).hom = LinearMap.id :=
  rfl

@[simp]
theorem sgrHom_comp_hom {M N P : SGRModCat.{u, v} R_piece} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = g.hom.comp f.hom :=
  rfl

/-- Additive commutative group structure on `SGRHom M N`. -/
instance instAddCommGroupSGRHom (M N : SGRModCat.{u, v} R_piece) : AddCommGroup (M ⟶ N) where
  zero := ⟨0, isHomogeneousLinearMap_zero M.piece N.piece⟩
  add f g := ⟨f.hom + g.hom, f.isHomogeneous.add g.isHomogeneous⟩
  neg f := ⟨-f.hom, f.isHomogeneous.neg⟩
  sub f g :=
    ⟨f.hom - g.hom, by rw [sub_eq_add_neg]; exact f.isHomogeneous.add g.isHomogeneous.neg⟩
  nsmul n f :=
    ⟨n • f.hom, fun p x hx ↦ by
      rw [LinearMap.smul_apply]; exact nsmul_mem (f.isHomogeneous p x hx) n⟩
  zsmul n f :=
    ⟨n • f.hom, fun p x hx ↦ by
      rw [LinearMap.smul_apply]; exact zsmul_mem (f.isHomogeneous p x hx) n⟩
  add_assoc _ _ _ := SGRHom.ext (add_assoc _ _ _)
  zero_add _ := SGRHom.ext (zero_add _)
  add_zero _ := SGRHom.ext (add_zero _)
  nsmul_zero _ := SGRHom.ext (zero_nsmul _)
  nsmul_succ _ _ := SGRHom.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := SGRHom.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := SGRHom.ext (zero_zsmul _)
  zsmul_succ' _ _ := SGRHom.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := SGRHom.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := SGRHom.ext (neg_add_cancel _)
  add_comm _ _ := SGRHom.ext (add_comm _ _)

@[simp]
theorem sgrHom_zero_hom (M N : SGRModCat.{u, v} R_piece) :
    (0 : M ⟶ N).hom = 0 :=
  rfl

@[simp]
theorem sgrHom_add_hom {M N : SGRModCat.{u, v} R_piece} (f g : M ⟶ N) :
    (f + g).hom = f.hom + g.hom :=
  rfl

@[simp]
theorem sgrHom_neg_hom {M N : SGRModCat.{u, v} R_piece} (f : M ⟶ N) :
    (-f).hom = -f.hom :=
  rfl

@[simp]
theorem sgrHom_sub_hom {M N : SGRModCat.{u, v} R_piece} (f g : M ⟶ N) :
    (f - g).hom = f.hom - g.hom :=
  rfl

/-- Preadditive structure on `SGR-R`. -/
instance instPreadditiveSGRModCat : Preadditive (SGRModCat.{u, v} R_piece) where
  add_comp _ _ _ _ _ _ := SGRHom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := SGRHom.ext (LinearMap.add_comp _ _ _)

variable (R_piece) in
/-- The trivial semi-graded `R`-module `{0}`, serving as the zero object of `SGR-R`. -/
def sgrZeroModule : SGRModCat.{u, v} R_piece where
  carrier := PUnit.{v + 1}
  piece := fun _ ↦ ⊥
  decomp :=
    DirectSum.Decomposition.ofAddHom
      (ℳ := fun _ : ℤ ↦ (⊥ : AddSubgroup PUnit.{v + 1}))
      (0 : PUnit.{v + 1} →+ ⨁ _ : ℤ, (⊥ : AddSubgroup PUnit.{v + 1}))
      (by ext ⟨⟩) (by ext n ⟨y, hy⟩)
  isSG := fun _ _ _ _ _ _ ↦ zero_mem _

/-- `sgrZeroModule R_piece` is a categorical zero object in `SGR-R`. -/
theorem isZero_sgrZeroModule : Limits.IsZero (sgrZeroModule.{u, v} R_piece) where
  unique_to X := ⟨⟨0⟩, fun f ↦ by ext (x : PUnit.{v + 1}); exact map_zero f.hom⟩
  unique_from X := ⟨⟨0⟩, fun f ↦ by ext x; rfl⟩

/-- `SGR-R` has a zero object. -/
instance instHasZeroObjectSGRModCat : Limits.HasZeroObject (SGRModCat.{u, v} R_piece) :=
  ⟨⟨sgrZeroModule.{u, v} R_piece, isZero_sgrZeroModule⟩⟩

/-- Binary direct sum `M ⊕ N` of two semi-graded `R`-modules with `(M ⊕ N)_p = M_p × N_p`. -/
def sgrBiprod (M N : SGRModCat.{u, v} R_piece) : SGRModCat.{u, v} R_piece where
  carrier := M.carrier × N.carrier
  piece := fun n ↦ (M.piece n).prod (N.piece n)
  decomp := by
    let inlP : (n : ℤ) → M.piece n →+ (M.piece n).prod (N.piece n) := fun _ ↦
      { toFun := fun x ↦ ⟨(x.1, 0), x.2, zero_mem _⟩
        map_zero' := by ext <;> simp
        map_add' := fun _ _ ↦ by ext <;> simp }
    let inrP : (n : ℤ) → N.piece n →+ (M.piece n).prod (N.piece n) := fun _ ↦
      { toFun := fun y ↦ ⟨(0, y.1), zero_mem _, y.2⟩
        map_zero' := by ext <;> simp
        map_add' := fun _ _ ↦ by ext <;> simp }
    let toL : (⨁ n : ℤ, M.piece n) →+ ⨁ n : ℤ, (M.piece n).prod (N.piece n) :=
      DirectSum.map inlP
    let toR : (⨁ n : ℤ, N.piece n) →+ ⨁ n : ℤ, (M.piece n).prod (N.piece n) :=
      DirectSum.map inrP
    have hcoeL : ∀ d : ⨁ n : ℤ, M.piece n,
        DirectSum.coeAddMonoidHom (fun n ↦ (M.piece n).prod (N.piece n)) (toL d) =
          (DirectSum.coeAddMonoidHom M.piece d, 0) := fun d ↦ by
      induction d using DirectSum.induction_on with
      | zero => simp only [map_zero]; rfl
      | of _ _ => simp [toL, inlP]
      | add _ _ iha ihb => simp [iha, ihb]
    have hcoeR : ∀ d : ⨁ n : ℤ, N.piece n,
        DirectSum.coeAddMonoidHom (fun n ↦ (M.piece n).prod (N.piece n)) (toR d) =
          (0, DirectSum.coeAddMonoidHom N.piece d) := fun d ↦ by
      induction d using DirectSum.induction_on with
      | zero => simp only [map_zero]; rfl
      | of _ _ => simp [toR, inrP]
      | add _ _ iha ihb => simp [iha, ihb]
    let decompHom : M.carrier × N.carrier →+ ⨁ n : ℤ, (M.piece n).prod (N.piece n) :=
      (toL.comp (DirectSum.decomposeAddEquiv M.piece).toAddMonoidHom).coprod
        (toR.comp (DirectSum.decomposeAddEquiv N.piece).toAddMonoidHom)
    refine DirectSum.Decomposition.ofAddHom
      (ℳ := fun n : ℤ ↦ (M.piece n).prod (N.piece n)) decompHom ?_ ?_
    · ext ⟨x, y⟩
      · simp only [decompHom, AddMonoidHom.coe_comp, Function.comp_apply,
          AddMonoidHom.coprod_apply, AddEquiv.coe_toAddMonoidHom,
          DirectSum.decomposeAddEquiv_apply, map_add, hcoeL, hcoeR, Prod.fst_add,
          add_zero]
        exact (DirectSum.decompose M.piece).symm_apply_apply x
      · simp only [decompHom, AddMonoidHom.coe_comp, Function.comp_apply,
          AddMonoidHom.coprod_apply, AddEquiv.coe_toAddMonoidHom,
          DirectSum.decomposeAddEquiv_apply, map_add, hcoeL, hcoeR, Prod.snd_add,
          zero_add]
        exact (DirectSum.decompose N.piece).symm_apply_apply y
    · refine DirectSum.addHom_ext fun n ⟨⟨x, y⟩, hx, hy⟩ ↦ ?_
      have hxy : (⟨(x, y), hx, hy⟩ : (M.piece n).prod (N.piece n)) =
          ⟨(x, 0), hx, zero_mem _⟩ + ⟨(0, y), zero_mem _, hy⟩ := by
        ext <;> simp
      rw [hxy, map_add, map_add]
      simp [decompHom, toL, toR, inlP, inrP, DirectSum.decompose_of_mem M.piece hx,
        DirectSum.decompose_of_mem N.piece hy]
  isSG := by
    rintro m n r hr ⟨x, y⟩ ⟨hx, hy⟩
    have hx' : (r • x, (0 : N.carrier)) ∈ ⨆ k ≤ (m : ℤ) + n, (M.piece k).prod (N.piece k) := by
      have hmap : AddMonoidHom.inl M.carrier N.carrier (r • x) ∈
          (⨆ k ≤ (m : ℤ) + n, M.piece k).map (AddMonoidHom.inl M.carrier N.carrier) :=
        AddSubgroup.mem_map_of_mem _ (M.isSG m n r hr x hx)
      simp_rw [AddSubgroup.map_iSup] at hmap
      have hle : (⨆ k ≤ (m : ℤ) + n, (M.piece k).map (AddMonoidHom.inl M.carrier N.carrier)) ≤
          ⨆ k ≤ (m : ℤ) + n, (M.piece k).prod (N.piece k) := by
        refine iSup_mono fun k ↦ iSup_mono fun _ ↦ ?_
        rintro _ ⟨z, hz, hzeq⟩
        cases hzeq
        exact ⟨hz, zero_mem _⟩
      exact hle hmap
    have hy' : ((0 : M.carrier), r • y) ∈ ⨆ k ≤ (m : ℤ) + n, (M.piece k).prod (N.piece k) := by
      have hmap : AddMonoidHom.inr M.carrier N.carrier (r • y) ∈
          (⨆ k ≤ (m : ℤ) + n, N.piece k).map (AddMonoidHom.inr M.carrier N.carrier) :=
        AddSubgroup.mem_map_of_mem _ (N.isSG m n r hr y hy)
      simp_rw [AddSubgroup.map_iSup] at hmap
      have hle : (⨆ k ≤ (m : ℤ) + n, (N.piece k).map (AddMonoidHom.inr M.carrier N.carrier)) ≤
          ⨆ k ≤ (m : ℤ) + n, (M.piece k).prod (N.piece k) := by
        refine iSup_mono fun k ↦ iSup_mono fun _ ↦ ?_
        rintro _ ⟨z, hz, hzeq⟩
        cases hzeq
        exact ⟨zero_mem _, hz⟩
      exact hle hmap
    change (r • x, r • y) ∈ ⨆ k ≤ (m : ℤ) + n, (M.piece k).prod (N.piece k)
    have hxy_eq : (r • x, r • y) = (r • x, (0 : N.carrier)) + ((0 : M.carrier), r • y) := by
      ext <;> simp
    rw [hxy_eq]
    exact add_mem hx' hy'

/-- The canonical binary bicone on `sgrBiprod M N` in `SGR-R`. -/
def sgrBinaryBicone (M N : SGRModCat.{u, v} R_piece) : Limits.BinaryBicone M N where
  pt := sgrBiprod M N
  fst := ⟨LinearMap.fst R M.carrier N.carrier, fun _ _ h ↦ h.1⟩
  snd := ⟨LinearMap.snd R M.carrier N.carrier, fun _ _ h ↦ h.2⟩
  inl := ⟨LinearMap.inl R M.carrier N.carrier, fun _ _ hx ↦ ⟨hx, zero_mem _⟩⟩
  inr := ⟨LinearMap.inr R M.carrier N.carrier, fun _ _ hy ↦ ⟨zero_mem _, hy⟩⟩
  inl_fst := by ext; rfl
  inl_snd := by ext; rfl
  inr_fst := by ext; rfl
  inr_snd := by ext; rfl

/-- `sgrBinaryBicone M N` is a bilimit bicone in `SGR-R`. -/
def isBilimitSgrBinaryBicone (M N : SGRModCat.{u, v} R_piece) :
    (sgrBinaryBicone M N).IsBilimit where
  isLimit :=
    Limits.BinaryFan.IsLimit.mk (sgrBinaryBicone M N).toCone
      (fun f g ↦ ⟨f.hom.prod g.hom, fun n x hx ↦
        ⟨f.isHomogeneous n x hx, g.isHomogeneous n x hx⟩⟩)
      (fun _ _ ↦ by ext; rfl)
      (fun _ _ ↦ by ext; rfl)
      (fun _ _ _ h1 h2 ↦ by
        ext x
        refine Prod.ext ?_ ?_
        · exact LinearMap.congr_fun (congrArg SGRHom.hom h1) x
        · exact LinearMap.congr_fun (congrArg SGRHom.hom h2) x)
  isColimit :=
    Limits.BinaryCofan.IsColimit.mk (sgrBinaryBicone M N).toCocone
      (fun f g ↦ ⟨f.hom.coprod g.hom, fun n p hp ↦
        add_mem (f.isHomogeneous n p.1 hp.1) (g.isHomogeneous n p.2 hp.2)⟩)
      (fun f g ↦ by ext x; exact LinearMap.congr_fun (LinearMap.coprod_inl f.hom g.hom) x)
      (fun f g ↦ by ext x; exact LinearMap.congr_fun (LinearMap.coprod_inr f.hom g.hom) x)
      (fun f g m h1 h2 ↦ by
        ext p
        obtain ⟨x, y⟩ := p
        let mLin : M.carrier × N.carrier →ₗ[R] _ := m.hom
        change mLin (x, y) = f.hom x + g.hom y
        have hxy : (x, y) = (x, (0 : N.carrier)) + ((0 : M.carrier), y) := by
          ext <;> simp
        rw [hxy, map_add mLin]
        exact congrArg₂ (· + ·)
          (LinearMap.congr_fun (congrArg SGRHom.hom h1) x)
          (LinearMap.congr_fun (congrArg SGRHom.hom h2) y))

/-- `SGR-R` has binary biproducts. -/
instance instHasBinaryBiproductsSGRModCat :
    Limits.HasBinaryBiproducts (SGRModCat.{u, v} R_piece) where
  has_binary_biproduct M N :=
    Limits.HasBinaryBiproduct.mk
      { bicone := sgrBinaryBicone M N
        isBilimit := isBilimitSgrBinaryBicone M N }

/-- View a semi-graded `R`-submodule `N` of `M` as an object of `SGR-R`. -/
noncomputable def sgrSubmodule (M : SGRModCat.{u, v} R_piece) {N : Submodule R M.carrier}
    (hN : IsSemiGradedSubmodule M.piece N) : SGRModCat.{u, v} R_piece where
  carrier := N
  piece := fun n ↦ (M.piece n).comap N.subtype.toAddMonoidHom
  decomp :=
    DirectSum.IsInternal.chooseDecomposition _
      ((isSemiGradedSubmodule_iff_isInternal M.piece N).mp hN)
  isSG := hN.toIsSemiGradedModule M.isSG

/-- The canonical inclusion `sgrSubmodule M hN ⟶ M` in `SGR-R`. -/
noncomputable def sgrSubmoduleSubtype (M : SGRModCat.{u, v} R_piece) {N : Submodule R M.carrier}
    (hN : IsSemiGradedSubmodule M.piece N) : sgrSubmodule M hN ⟶ M where
  hom := N.subtype
  isHomogeneous _ _ hx := hx

/-- View the quotient `M ⧸ N` by a semi-graded `R`-submodule `N` as an object of `SGR-R`. -/
noncomputable def sgrQuotient (M : SGRModCat.{u, v} R_piece) {N : Submodule R M.carrier}
    (hN : IsSemiGradedSubmodule M.piece N) : SGRModCat.{u, v} R_piece where
  carrier := M.carrier ⧸ N
  piece := quotientPiece M.piece N
  decomp := quotientDecomposition M.piece hN
  isSG := isSemiGradedModule_quotientPiece M.isSG N

/-- The canonical quotient morphism `M ⟶ sgrQuotient M hN` in `SGR-R`. -/
noncomputable def sgrQuotientMkQ (M : SGRModCat.{u, v} R_piece) {N : Submodule R M.carrier}
    (hN : IsSemiGradedSubmodule M.piece N) : M ⟶ sgrQuotient M hN where
  hom := Submodule.mkQ N
  isHomogeneous := isHomogeneousLinearMap_mkQ M.piece N

/-- The kernel object `Ker(f)` of a morphism `f : M ⟶ N` in `SGR-R`. -/
noncomputable def sgrKer {M N : SGRModCat.{u, v} R_piece} (f : M ⟶ N) :
    SGRModCat.{u, v} R_piece :=
  sgrSubmodule M f.isHomogeneous.isHomogeneous_ker

/-- The kernel inclusion `Ker(f) ⟶ M` in `SGR-R`. -/
noncomputable def sgrKerι {M N : SGRModCat.{u, v} R_piece} (f : M ⟶ N) :
    sgrKer f ⟶ M :=
  sgrSubmoduleSubtype M f.isHomogeneous.isHomogeneous_ker

theorem sgrKerι_comp {M N : SGRModCat.{u, v} R_piece} (f : M ⟶ N) :
    sgrKerι f ≫ f = 0 := by
  ext x
  exact x.2

/-- `sgrKer f` with `sgrKerι f` is a categorical kernel of `f` in `SGR-R`. -/
noncomputable def isLimitSgrKer {M N : SGRModCat.{u, v} R_piece} (f : M ⟶ N) :
    Limits.IsLimit (Limits.KernelFork.ofι (sgrKerι f) (sgrKerι_comp f)) :=
  Limits.KernelFork.IsLimit.ofι (sgrKerι f) (sgrKerι_comp f)
    (fun g' hg' ↦
      { hom := g'.hom.codRestrict (LinearMap.ker f.hom) fun x ↦
          LinearMap.mem_ker.mpr (LinearMap.congr_fun (congrArg SGRHom.hom hg') x)
        isHomogeneous := fun n x hx ↦ g'.isHomogeneous n x hx })
    (fun _ _ ↦ by ext; rfl)
    (fun _ _ m hm ↦ by
      ext x
      exact Subtype.ext (LinearMap.congr_fun (congrArg SGRHom.hom hm) x))

/-- `SGR-R` has kernels. -/
instance instHasKernelsSGRModCat : Limits.HasKernels (SGRModCat.{u, v} R_piece) where
  has_limit f :=
    Limits.HasLimit.mk
      { cone := Limits.KernelFork.ofι (sgrKerι f) (sgrKerι_comp f)
        isLimit := isLimitSgrKer f }

/-- The cokernel object `N ⧸ Im(f)` of a morphism `f : M ⟶ N` in `SGR-R`. -/
noncomputable def sgrCoker {M N : SGRModCat.{u, v} R_piece} (f : M ⟶ N) :
    SGRModCat.{u, v} R_piece :=
  sgrQuotient N f.isHomogeneous.isHomogeneous_range

/-- The cokernel projection `N ⟶ N ⧸ Im(f)` in `SGR-R`. -/
noncomputable def sgrCokerπ {M N : SGRModCat.{u, v} R_piece} (f : M ⟶ N) :
    N ⟶ sgrCoker f :=
  sgrQuotientMkQ N f.isHomogeneous.isHomogeneous_range

theorem comp_sgrCokerπ {M N : SGRModCat.{u, v} R_piece} (f : M ⟶ N) :
    f ≫ sgrCokerπ f = 0 := by
  ext x
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩

/-- `sgrCoker f` with `sgrCokerπ f` is a categorical cokernel of `f` in `SGR-R`. -/
noncomputable def isColimitSgrCoker {M N : SGRModCat.{u, v} R_piece} (f : M ⟶ N) :
    Limits.IsColimit (Limits.CokernelCofork.ofπ (sgrCokerπ f) (comp_sgrCokerπ f)) :=
  Limits.CokernelCofork.IsColimit.ofπ (sgrCokerπ f) (comp_sgrCokerπ f)
    (fun g' hg' ↦
      { hom := Submodule.liftQ (LinearMap.range f.hom) g'.hom
          (LinearMap.range_le_iff_comap.mpr (eq_top_iff.mpr fun x _ ↦
            LinearMap.mem_ker.mpr (LinearMap.congr_fun (congrArg SGRHom.hom hg') x)))
        isHomogeneous := by
          rintro n _ ⟨x, hx, rfl⟩
          exact g'.isHomogeneous n x hx })
    (fun _ _ ↦ by ext; rfl)
    (fun _ _ m hm ↦ by
      ext y
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
      exact LinearMap.congr_fun (congrArg SGRHom.hom hm) x)

/-- `SGR-R` has cokernels. -/
instance instHasCokernelsSGRModCat : Limits.HasCokernels (SGRModCat.{u, v} R_piece) where
  has_colimit f :=
    Limits.HasColimit.mk
      { cocone := Limits.CokernelCofork.ofπ (sgrCokerπ f) (comp_sgrCokerπ f)
        isColimit := isColimitSgrCoker f }

/-- Every monomorphism in `SGR-R` has injective underlying linear map. -/
theorem sgrHom_injective_of_mono {M N : SGRModCat.{u, v} R_piece} (f : M ⟶ N) [Mono f] :
    Function.Injective f.hom := by
  have h0 : sgrKerι f = 0 :=
    (cancel_mono f).mp ((sgrKerι_comp f).trans (Limits.zero_comp).symm)
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  have hval := LinearMap.congr_fun (congrArg SGRHom.hom h0) ⟨x, hx⟩
  exact (Submodule.mem_bot R).mpr hval

/-- Every epimorphism in `SGR-R` has surjective underlying linear map. -/
theorem sgrHom_surjective_of_epi {M N : SGRModCat.{u, v} R_piece} (f : M ⟶ N) [Epi f] :
    Function.Surjective f.hom := by
  have h0 : sgrCokerπ f = 0 :=
    (cancel_epi f).mp ((comp_sgrCokerπ f).trans (Limits.comp_zero).symm)
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro y _
  have hval := LinearMap.congr_fun (congrArg SGRHom.hom h0) y
  exact (Submodule.Quotient.mk_eq_zero _).mp hval

/-- Every monomorphism `f : M ⟶ N` in `SGR-R` is the kernel of `sgrCokerπ f`. -/
instance instIsNormalMonoCategorySGRModCat :
    IsNormalMonoCategory (SGRModCat.{u, v} R_piece) where
  normalMonoOfMono {M N} f _ := by
    classical
    have hinj : Function.Injective f.hom := sgrHom_injective_of_mono f
    let e := LinearEquiv.ofInjective f.hom hinj
    refine ⟨{ Z := sgrCoker f, g := sgrCokerπ f, w := comp_sgrCokerπ f, isLimit := ?_ }⟩
    refine Limits.KernelFork.IsLimit.ofι f (comp_sgrCokerπ f)
      (fun ι' hι' ↦
        let liftLin : _ →ₗ[R] M.carrier :=
          e.symm.toLinearMap.comp
            (ι'.hom.codRestrict (LinearMap.range f.hom) fun x ↦
              (Submodule.Quotient.mk_eq_zero _).mp
                (LinearMap.congr_fun (congrArg SGRHom.hom hι') x))
        have hfac : ∀ x, f.hom (liftLin x) = ι'.hom x := fun x ↦
          congrArg Subtype.val (e.apply_symm_apply _)
        { hom := liftLin
          isHomogeneous := fun n x hx ↦ by
            have hdec : f.hom (DirectSum.decompose M.piece (liftLin x) n : M.carrier) =
                f.hom (liftLin x) := by
              rw [f.isHomogeneous.apply_decompose, hfac x,
                DirectSum.decompose_of_mem_same N.piece (ι'.isHomogeneous n x hx)]
            rw [← hinj hdec]
            exact (DirectSum.decompose M.piece (liftLin x) n).2 })
      (fun _ _ ↦ by
        ext x
        exact congrArg Subtype.val (e.apply_symm_apply _))
      (fun _ _ m hm ↦ (cancel_mono f).mp (hm.trans (Eq.symm (by
        ext x
        exact congrArg Subtype.val (e.apply_symm_apply _)))))

/-- Every epimorphism `f : M ⟶ N` in `SGR-R` is the cokernel of `sgrKerι f`. -/
instance instIsNormalEpiCategorySGRModCat :
    IsNormalEpiCategory (SGRModCat.{u, v} R_piece) where
  normalEpiOfEpi {M N} f _ := by
    classical
    have hsurj : Function.Surjective f.hom := sgrHom_surjective_of_epi f
    let e := f.hom.quotKerEquivOfSurjective hsurj
    have hker : ∀ {Z' : SGRModCat.{u, v} R_piece} (π' : M ⟶ Z'),
        sgrKerι f ≫ π' = 0 → LinearMap.ker f.hom ≤ LinearMap.ker π'.hom :=
      fun π' hπ' x hx ↦
        LinearMap.mem_ker.mpr
          (LinearMap.congr_fun (congrArg SGRHom.hom hπ') ⟨x, hx⟩)
    refine ⟨{ W := sgrKer f, g := sgrKerι f, w := sgrKerι_comp f, isColimit := ?_ }⟩
    refine Limits.CokernelCofork.IsColimit.ofπ f (sgrKerι_comp f)
      (fun π' hπ' ↦
        let descLin : N.carrier →ₗ[R] _ :=
          (Submodule.liftQ (LinearMap.ker f.hom) π'.hom (hker π' hπ')).comp e.symm.toLinearMap
        have hfac : ∀ x : M.carrier, descLin (f.hom x) = π'.hom x := fun x ↦ by
          change Submodule.liftQ _ π'.hom (hker π' hπ')
            (e.symm (e (Submodule.mkQ (LinearMap.ker f.hom) x))) = π'.hom x
          rw [e.symm_apply_apply]
          rfl
        { hom := descLin
          isHomogeneous := fun n y hy ↦ by
            obtain ⟨x, rfl⟩ := hsurj y
            let xn : M.carrier := (DirectSum.decompose M.piece x n : M.carrier)
            have hfxn : f.hom xn = f.hom x := by
              rw [f.isHomogeneous.apply_decompose,
                DirectSum.decompose_of_mem_same N.piece hy]
            rw [← hfxn, hfac xn]
            exact π'.isHomogeneous n xn (DirectSum.decompose M.piece x n).2 })
      (fun π' hπ' ↦ by
        ext x
        change Submodule.liftQ _ π'.hom (hker π' hπ')
          (e.symm (e (Submodule.mkQ (LinearMap.ker f.hom) x))) = π'.hom x
        rw [e.symm_apply_apply]
        rfl)
      (fun π' hπ' m hm ↦ (cancel_epi f).mp (hm.trans (Eq.symm (by
        ext x
        change Submodule.liftQ _ π'.hom (hker π' hπ')
          (e.symm (e (Submodule.mkQ (LinearMap.ker f.hom) x))) = π'.hom x
        rw [e.symm_apply_apply]
        rfl))))

/-- `SGR-R` has finite products. -/
noncomputable instance instHasFiniteProductsSGRModCat :
    Limits.HasFiniteProducts (SGRModCat.{u, v} R_piece) :=
  CategoryTheory.hasFiniteProducts_of_has_binary_and_terminal

/-- `SGR-R` is an abelian category. -/
noncomputable instance instAbelianSGRModCat : Abelian (SGRModCat.{u, v} R_piece) where
  has_finite_products := instHasFiniteProductsSGRModCat

end Instances

end SGRCategory

attribute [local instance] SGRModule.addCommGroup SGRModule.module SGRModule.decomp

/-! ### 2. Arbitrary direct sums in `SGR-R` -/

section DirectSums

/-- The `p`-th homogeneous subgroup `(⨁_i M_i)_p = ⨁_i (M_i)_p` of a direct sum of semi-graded
modules. -/
def sgrDirectSumPiece {R : Type u} [Ring R] {R_piece : ℤ → AddSubgroup R}
    {ι : Type w} (M : ι → SGRModCat.{u, v} R_piece) (p : ℤ) :
    AddSubgroup (⨁ i : ι, (M i).carrier) where
  carrier := {x : ⨁ i : ι, (M i).carrier | ∀ i : ι, x i ∈ (M i).piece p}
  zero_mem' _ := zero_mem _
  add_mem' hx hy i := add_mem (hx i) (hy i)
  neg_mem' hx i := neg_mem (hx i)

theorem mem_sgrDirectSumPiece_iff {R : Type u} [Ring R] {R_piece : ℤ → AddSubgroup R}
    {ι : Type w} (M : ι → SGRModCat.{u, v} R_piece) (p : ℤ) (x : ⨁ i : ι, (M i).carrier) :
    x ∈ sgrDirectSumPiece M p ↔ ∀ i : ι, x i ∈ (M i).piece p :=
  Iff.rfl

/-- Inclusion of a homogeneous element of `M i` into `sgrDirectSumPiece M p`. -/
theorem of_mem_sgrDirectSumPiece {R : Type u} [Ring R]
    {R_piece : ℤ → AddSubgroup R} {ι : Type w} [DecidableEq ι]
    (M : ι → SGRModCat.{u, v} R_piece) {p : ℤ} (i : ι) (y : (M i).piece p) :
    DirectSum.of (fun j : ι ↦ (M j).carrier) i (y : (M i).carrier) ∈ sgrDirectSumPiece M p := by
  intro j
  by_cases hji : i = j
  · subst hji; simp
  · simp [DirectSum.of_eq_of_ne (β := fun j : ι ↦ (M j).carrier) i j
      (y : (M i).carrier) (Ne.symm hji)]

/-- The direct sum `⨁_{i ∈ ι} M_i` in `SGR-R` with `(⨁_i M_i)_p = ⨁_i (M_i)_p`. -/
noncomputable def sgrDirectSum {R : Type u} [Ring R] {R_piece : ℤ → AddSubgroup R}
    {ι : Type w} (M : ι → SGRModCat.{u, v} R_piece) :
    SGRModCat.{u, max w v} R_piece where
  carrier := ⨁ i : ι, (M i).carrier
  piece := sgrDirectSumPiece M
  decomp := by
    classical
    let pieceHom : (i : ι) → (p : ℤ) → (M i).piece p →+ ⨁ q : ℤ, sgrDirectSumPiece M q :=
      fun i p ↦
        { toFun := fun y ↦
            DirectSum.of (fun q ↦ sgrDirectSumPiece M q) p
              ⟨DirectSum.of (fun j ↦ (M j).carrier) i (y : (M i).carrier),
                of_mem_sgrDirectSumPiece M i y⟩
          map_zero' := by
            have h0 :
                (⟨DirectSum.of (fun j ↦ (M j).carrier) i ((0 : (M i).piece p) : (M i).carrier),
                  of_mem_sgrDirectSumPiece M i (0 : (M i).piece p)⟩ :
                  sgrDirectSumPiece M p) = 0 := by
              ext j
              simp
            rw [h0, map_zero]
          map_add' := fun a b ↦ by
            rw [← map_add]
            congr 1
            ext j
            simp }
    let toComp : (i : ι) → (M i).carrier →+ ⨁ p : ℤ, sgrDirectSumPiece M p := fun i ↦
      (DirectSum.toAddMonoid (pieceHom i)).comp
        (DirectSum.decomposeAddEquiv (M i).piece).toAddMonoidHom
    let decompHom : (⨁ i : ι, (M i).carrier) →+ ⨁ p : ℤ, sgrDirectSumPiece M p :=
      DirectSum.toAddMonoid toComp
    refine DirectSum.Decomposition.ofAddHom (ℳ := sgrDirectSumPiece M) decompHom ?_ ?_
    · refine DirectSum.addHom_ext fun i x ↦ ?_
      simp only [decompHom, AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.toAddMonoid_of,
        toComp, AddEquiv.coe_toAddMonoidHom, DirectSum.decomposeAddEquiv_apply]
      have hsum : ∀ d : ⨁ p : ℤ, (M i).piece p,
          DirectSum.coeAddMonoidHom (sgrDirectSumPiece M)
            (DirectSum.toAddMonoid (pieceHom i) d) =
            DirectSum.of (fun j ↦ (M j).carrier) i
              (DirectSum.coeAddMonoidHom (M i).piece d) := fun d ↦ by
        induction d using DirectSum.induction_on with
        | zero => simp
        | of _ _ => simp [pieceHom]
        | add _ _ iha ihb => simp [iha, ihb]
      rw [hsum]
      exact congrArg (DirectSum.of (fun j ↦ (M j).carrier) i)
        ((DirectSum.decompose (M i).piece).symm_apply_apply x)
    · refine DirectSum.addHom_ext fun p ⟨y, hy⟩ ↦ ?_
      have hy_eq : (⟨y, hy⟩ : sgrDirectSumPiece M p) =
          ∑ i ∈ y.support, ⟨DirectSum.of (fun j ↦ (M j).carrier) i (y i),
            of_mem_sgrDirectSumPiece M i ⟨y i, hy i⟩⟩ := by
        ext i
        push_cast
        exact DFunLike.congr_fun (DirectSum.sum_support_of y).symm i
      rw [hy_eq, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [decompHom, toComp, pieceHom, DirectSum.decompose_of_mem (M i).piece (hy i)]
  isSG := by
    classical
    intro m n r hr x hx
    rw [← DirectSum.sum_support_of x, Finset.smul_sum]
    refine sum_mem fun i _ ↦ ?_
    have hxi : x i ∈ (M i).piece n := (mem_sgrDirectSumPiece_iff M n x).mp hx i
    have hsmul : r • x i ∈ ⨆ k ≤ (m : ℤ) + n, (M i).piece k :=
      (M i).isSG m n r hr (x i) hxi
    let ofHom : (M i).carrier →+ ⨁ j : ι, (M j).carrier :=
      DirectSum.of (fun j : ι ↦ (M j).carrier) i
    have hmap : ofHom (r • x i) ∈
        (⨆ k ≤ (m : ℤ) + n, (M i).piece k).map ofHom :=
      AddSubgroup.mem_map_of_mem _ hsmul
    have hof : r • DirectSum.of (fun j : ι ↦ (M j).carrier) i (x i) = ofHom (r • x i) :=
      (DirectSum.of_smul R (M := fun j : ι ↦ (M j).carrier) i r (x i)).symm
    rw [hof]
    simp_rw [AddSubgroup.map_iSup] at hmap
    have hle : (⨆ k ≤ (m : ℤ) + n, ((M i).piece k).map ofHom) ≤
        ⨆ k ≤ (m : ℤ) + n, sgrDirectSumPiece M k := by
      refine iSup_mono fun k ↦ iSup_mono fun _ ↦ ?_
      rintro _ ⟨z, hz, hzeq⟩
      rw [← hzeq, mem_sgrDirectSumPiece_iff]
      intro j
      by_cases hji : i = j
      · subst hji; simpa [ofHom] using hz
      · simp [ofHom, DirectSum.of_eq_of_ne (β := fun j : ι ↦ (M j).carrier) i j z (Ne.symm hji)]
    exact hle hmap

/-- The canonical injection `M i ⟶ ⨁_j M j` in `SGR-R` when `ι : Type v`. -/
noncomputable def sgrDirectSumInl {R : Type u} [Ring R] {R_piece : ℤ → AddSubgroup R}
    {ι : Type v} [DecidableEq ι] (M : ι → SGRModCat.{u, v} R_piece) (i : ι) :
    M i ⟶ sgrDirectSum M where
  hom := DirectSum.lof R ι (fun j ↦ (M j).carrier) i
  isHomogeneous := fun n x hx ↦ by
    change DirectSum.lof R ι (fun j ↦ (M j).carrier) i x ∈ sgrDirectSumPiece M n
    rw [DirectSum.lof_eq_of]
    exact of_mem_sgrDirectSumPiece M i ⟨x, hx⟩

/-- Universal morphism `⨁_i M i ⟶ N` out of `sgrDirectSum M` in `SGR-R`. -/
noncomputable def sgrDirectSumDesc {R : Type u} [Ring R] {R_piece : ℤ → AddSubgroup R}
    {ι : Type v} [DecidableEq ι] (M : ι → SGRModCat.{u, v} R_piece)
    {N : SGRModCat.{u, v} R_piece} (f : ∀ i : ι, M i ⟶ N) :
    sgrDirectSum M ⟶ N :=
  let descLin : (⨁ j : ι, (M j).carrier) →ₗ[R] N.carrier :=
    DirectSum.toModule R ι N.carrier (M := fun j ↦ (M j).carrier) (fun i ↦ (f i).hom)
  { hom := descLin
    isHomogeneous := fun n x hx ↦ by
      classical
      let y : ⨁ j : ι, (M j).carrier := x
      change descLin y ∈ N.piece n
      rw [← DirectSum.sum_support_of y, map_sum]
      refine sum_mem fun i _ ↦ ?_
      rw [← DirectSum.lof_eq_of (R := R)]
      change DirectSum.toModule R ι N.carrier (M := fun j ↦ (M j).carrier) (fun i ↦ (f i).hom)
        (DirectSum.lof R ι (fun j ↦ (M j).carrier) i (y i)) ∈ N.piece n
      rw [DirectSum.toModule_lof R (M := fun j ↦ (M j).carrier) (φ := fun i ↦ (f i).hom) i (y i)]
      exact (f i).isHomogeneous n (y i) (hx i) }

@[simp]
theorem sgrDirectSumInl_desc {R : Type u} [Ring R] {R_piece : ℤ → AddSubgroup R}
    {ι : Type v} [DecidableEq ι] (M : ι → SGRModCat.{u, v} R_piece)
    {N : SGRModCat.{u, v} R_piece} (f : ∀ i : ι, M i ⟶ N) (i : ι) :
    sgrDirectSumInl M i ≫ sgrDirectSumDesc M f = f i := by
  ext x
  exact DirectSum.toModule_lof R (M := fun j ↦ (M j).carrier) (φ := fun i ↦ (f i).hom) i x

theorem sgrDirectSum_hom_ext {R : Type u} [Ring R] {R_piece : ℤ → AddSubgroup R}
    {ι : Type v} [DecidableEq ι] (M : ι → SGRModCat.{u, v} R_piece)
    {N : SGRModCat.{u, v} R_piece} {g₁ g₂ : sgrDirectSum M ⟶ N}
    (h : ∀ i : ι, sgrDirectSumInl M i ≫ g₁ = sgrDirectSumInl M i ≫ g₂) :
    g₁ = g₂ := by
  classical
  ext x
  let y : ⨁ j : ι, (M j).carrier := x
  let lin₁ : (⨁ j : ι, (M j).carrier) →ₗ[R] N.carrier := g₁.hom
  let lin₂ : (⨁ j : ι, (M j).carrier) →ₗ[R] N.carrier := g₂.hom
  change lin₁ y = lin₂ y
  rw [← DirectSum.sum_support_of y, map_sum lin₁, map_sum lin₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← DirectSum.lof_eq_of (R := R)]
  exact LinearMap.congr_fun (congrArg SGRHom.hom (h i)) (y i)

/-- `sgrDirectSum M` with `sgrDirectSumInl M` is a categorical coproduct in `SGR-R`. -/
noncomputable def isColimitSgrDirectSumCofan {R : Type u} [Ring R]
    {R_piece : ℤ → AddSubgroup R} {ι : Type v} [DecidableEq ι]
    (M : ι → SGRModCat.{u, v} R_piece) :
    Limits.IsColimit (Limits.Cofan.mk (sgrDirectSum M) (sgrDirectSumInl M)) :=
  Limits.Cofan.IsColimit.mk _
    (fun s ↦ sgrDirectSumDesc M fun i ↦ s.inj i)
    (fun s i ↦ sgrDirectSumInl_desc M (fun j ↦ s.inj j) i)
    (fun s _ hm ↦ sgrDirectSum_hom_ext M fun i ↦
      (hm i).trans (sgrDirectSumInl_desc M (fun j ↦ s.inj j) i).symm)

end DirectSums

/-! ### 3. The abelian full subcategory `LSG-R` of localizable semi-graded modules -/

section LSGCategory

/-- The object property on `SGR-R` selecting localizable semi-graded (`\mathsf{LSG}`) modules. -/
def isLSGProperty {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R) :
    ObjectProperty.{v} (SGRModCat.{u, v} R_piece) :=
  fun (M : SGRModCat.{u, v} R_piece) ↦ IsLSGModule R_piece M.piece

/-- The full subcategory `LSG-R` of localizable semi-graded `R`-modules. -/
abbrev LSGModCat {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R) :=
  (isLSGProperty.{u, v} R_piece).FullSubcategory

theorem isLSGProperty_iff {R : Type u} [Ring R] {R_piece : ℤ → AddSubgroup R}
    (M : SGRModCat.{u, v} R_piece) :
    isLSGProperty.{u, v} R_piece M ↔ IsLSGModule R_piece M.piece :=
  Iff.rfl

instance instIsClosedUnderIsomorphismsIsLSGProperty {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) :
    (isLSGProperty.{u, v} R_piece).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM := by
    refine ⟨N.isSG, fun n m r hr y hy ↦ ?_⟩
    have hy' : e.inv.hom y ∈ M.piece m := e.inv.isHomogeneous m y hy
    have hsmul : r • e.inv.hom y ∈ M.piece (n + m) := hM.2 n m r hr _ hy'
    have heq : e.hom.hom (r • e.inv.hom y) = r • y := by
      rw [map_smul]
      exact congrArg (r • ·) (LinearMap.congr_fun (congrArg SGRHom.hom e.inv_hom_id) y)
    rw [← heq]
    exact e.hom.isHomogeneous (n + m) _ hsmul

instance instContainsZeroIsLSGProperty {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) :
    (isLSGProperty.{u, v} R_piece).ContainsZero where
  exists_zero :=
    ⟨sgrZeroModule.{u, v} R_piece, isZero_sgrZeroModule,
      ⟨(sgrZeroModule.{u, v} R_piece).isSG, fun _ _ _ _ _ _ ↦ zero_mem _⟩⟩

instance instIsClosedUnderSubobjectsIsLSGProperty {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) :
    (isLSGProperty.{u, v} R_piece).IsClosedUnderSubobjects where
  prop_of_mono {S M} f _ hM := by
    refine ⟨S.isSG, fun n m r hr x hx ↦ ?_⟩
    have hinj : Function.Injective f.hom := sgrHom_injective_of_mono f
    have hf : f.hom (r • x) ∈ M.piece (n + m) := by
      rw [map_smul]
      exact hM.2 n m r hr (f.hom x) (f.isHomogeneous m x hx)
    have hdec : f.hom (DirectSum.decompose S.piece (r • x) (n + m) : S.carrier) =
        f.hom (r • x) := by
      rw [f.isHomogeneous.apply_decompose, DirectSum.decompose_of_mem_same M.piece hf]
    rw [← hinj hdec]
    exact (DirectSum.decompose S.piece (r • x) (n + m)).2

instance instIsClosedUnderQuotientsIsLSGProperty {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) :
    (isLSGProperty.{u, v} R_piece).IsClosedUnderQuotients where
  prop_of_epi {M Q} f _ hM := by
    refine ⟨Q.isSG, fun n m r hr y hy ↦ ?_⟩
    obtain ⟨x, rfl⟩ := sgrHom_surjective_of_epi f y
    let xm : M.carrier := (DirectSum.decompose M.piece x m : M.carrier)
    have hfxm : f.hom xm = f.hom x := by
      rw [f.isHomogeneous.apply_decompose, DirectSum.decompose_of_mem_same Q.piece hy]
    rw [← hfxm, ← map_smul]
    exact f.isHomogeneous (n + m) (r • xm)
      (hM.2 n m r hr xm (DirectSum.decompose M.piece x m).2)

/-- Binary biproducts preserve the `\mathsf{LSG}` module property. -/
theorem isLSGModule_sgrBiprod {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    {M N : SGRModCat.{u, v} R_piece}
    (hM : isLSGProperty.{u, v} R_piece M) (hN : isLSGProperty.{u, v} R_piece N) :
    isLSGProperty.{u, v} R_piece (sgrBiprod M N) :=
  ⟨(sgrBiprod M N).isSG, fun n m r hr p hp ↦
    ⟨hM.2 n m r hr p.1 hp.1, hN.2 n m r hr p.2 hp.2⟩⟩

instance instIsClosedUnderBinaryProductsIsLSGProperty {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) :
    (isLSGProperty.{u, v} R_piece).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    let M : SGRModCat.{u, v} R_piece := p.diag.obj ⟨Limits.WalkingPair.left⟩
    let N : SGRModCat.{u, v} R_piece := p.diag.obj ⟨Limits.WalkingPair.right⟩
    have hM : isLSGProperty.{u, v} R_piece M := p.prop_diag_obj ⟨Limits.WalkingPair.left⟩
    have hN : isLSGProperty.{u, v} R_piece N := p.prop_diag_obj ⟨Limits.WalkingPair.right⟩
    let fan : Limits.BinaryFan M N :=
      Limits.BinaryFan.mk (p.cone.π.app ⟨Limits.WalkingPair.left⟩)
        (p.cone.π.app ⟨Limits.WalkingPair.right⟩)
    let mkCone {T : SGRModCat.{u, v} R_piece} (l : T ⟶ M) (r : T ⟶ N) : Limits.Cone p.diag :=
      { pt := T
        π :=
          { app := fun j ↦ match j with
              | ⟨Limits.WalkingPair.left⟩ => l
              | ⟨Limits.WalkingPair.right⟩ => r
            naturality := fun ⟨i⟩ ⟨j⟩ ⟨h⟩ ↦ by
              cases h
              simp } }
    have hfan : Limits.IsLimit fan :=
      Limits.BinaryFan.IsLimit.mk _
        (fun l r ↦ p.isLimit.lift (mkCone l r))
        (fun l r ↦ p.isLimit.fac (mkCone l r) ⟨Limits.WalkingPair.left⟩)
        (fun l r ↦ p.isLimit.fac (mkCone l r) ⟨Limits.WalkingPair.right⟩)
        (fun l r m h1 h2 ↦ p.isLimit.uniq (mkCone l r) m fun j ↦ by
          rcases j with ⟨_ | _⟩
          · exact h1
          · exact h2)
    let e : X ≅ sgrBiprod M N :=
      Limits.IsLimit.conePointUniqueUpToIso hfan (isBilimitSgrBinaryBicone M N).isLimit
    exact (isLSGProperty.{u, v} R_piece).prop_of_iso e.symm
      (isLSGModule_sgrBiprod R_piece hM hN)

instance instIsClosedUnderFiniteProductsIsLSGProperty {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) :
    (isLSGProperty.{u, v} R_piece).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk' (P := isLSGProperty.{u, v} R_piece)

/-- Arbitrary direct sums preserve the `\mathsf{LSG}` module property. -/
theorem isLSGModule_sgrDirectSum {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    {ι : Type w} {M : ι → SGRModCat.{u, v} R_piece}
    (hM : ∀ i : ι, isLSGProperty.{u, v} R_piece (M i)) :
    isLSGProperty.{u, max w v} R_piece (sgrDirectSum M) := by
  refine ⟨(sgrDirectSum M).isSG, fun n m r hr x hx i ↦ ?_⟩
  let y : ⨁ j : ι, (M j).carrier := x
  change (r • y) i ∈ (M i).piece (n + m)
  rw [DirectSum.smul_apply]
  exact (hM i).2 n m r hr (y i) (hx i)

/-- `LSG-R` is closed under coproducts of arbitrary `Type v`-indexed families. -/
theorem isClosedUnderColimitsOfShape_discrete_isLSGProperty {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) (ι : Type v) :
    (isLSGProperty.{u, v} R_piece).IsClosedUnderColimitsOfShape (Discrete ι) where
  colimitsOfShape_le := by
    classical
    rintro X ⟨p⟩
    let M : ι → SGRModCat.{u, v} R_piece := fun i ↦ p.diag.obj ⟨i⟩
    have hM : ∀ i : ι, isLSGProperty.{u, v} R_piece (M i) := fun i ↦ p.prop_diag_obj ⟨i⟩
    let cofan : Limits.Cofan M := Limits.Cofan.mk X fun i ↦ p.cocone.ι.app ⟨i⟩
    let mkCocone {T : SGRModCat.{u, v} R_piece} (f : ∀ i : ι, M i ⟶ T) :
        Limits.Cocone p.diag :=
      { pt := T
        ι :=
          { app := fun j ↦ f j.as
            naturality := fun ⟨i⟩ ⟨j⟩ ⟨h⟩ ↦ by
              cases h
              simp } }
    have hcofan : Limits.IsColimit cofan :=
      Limits.Cofan.IsColimit.mk _
        (fun s ↦ p.isColimit.desc (mkCocone s.inj))
        (fun s i ↦ p.isColimit.fac (mkCocone s.inj) ⟨i⟩)
        (fun s m hm ↦ p.isColimit.uniq (mkCocone s.inj) m fun j ↦ hm j.as)
    let e : X ≅ sgrDirectSum M :=
      Limits.IsColimit.coconePointUniqueUpToIso hcofan (isColimitSgrDirectSumCofan M)
    exact (isLSGProperty.{u, v} R_piece).prop_of_iso e.symm
      (isLSGModule_sgrDirectSum R_piece hM)

/-- `LSG-R` is an abelian category. -/
@[instance_reducible]
noncomputable def abelianLSGModCat {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R) :
    Abelian (LSGModCat.{u, v} R_piece) :=
  inferInstance

end LSGCategory

/-! ### 4. Scalar restriction `f_*`, exceptional pullback `f^!`, and pullback `f^*` -/

section Functors

section RestrictScalars

/-- Restrict scalars of a semi-graded `S`-module along a homogeneous ring homomorphism
`f : R →+* S`, keeping the underlying additive group and homogeneous decomposition unchanged. -/
def restrictScalarsObj {R S : Type u} [Ring R] [Ring S]
    {R_piece : ℤ → AddSubgroup R} {S_piece : ℤ → AddSubgroup S}
    {f : R →+* S} (hf : IsHomogeneousRingHom R_piece S_piece f)
    (M : SGRModCat.{u, v} S_piece) : SGRModCat.{u, v} R_piece where
  carrier := M.carrier
  addCommGroup := M.addCommGroup
  module := Module.compHom M.carrier f
  piece := M.piece
  decomp := M.decomp
  isSG m n r hr x hx := M.isSG m n (f r) (hf m r hr) x hx

/-- Restrict scalars of a morphism in `SGR-S` along a homogeneous ring homomorphism
`f : R →+* S`. -/
def restrictScalarsHom {R S : Type u} [Ring R] [Ring S]
    {R_piece : ℤ → AddSubgroup R} {S_piece : ℤ → AddSubgroup S}
    {f : R →+* S} (hf : IsHomogeneousRingHom R_piece S_piece f)
    {M N : SGRModCat.{u, v} S_piece} (g : SGRHom.{u, v} M N) :
    SGRHom.{u, v} (restrictScalarsObj.{u, v} hf M) (restrictScalarsObj.{u, v} hf N) where
  hom :=
    { toFun := g.hom
      map_add' := g.hom.map_add
      map_smul' := fun r x ↦ g.hom.map_smul (f r) x }
  isHomogeneous := g.isHomogeneous

/-- Scalar restriction functor `f_* : SGR-S ⥤ SGR-R` associated to a homogeneous ring
homomorphism `f : R →+* S`. -/
def restrictScalarsSGR {R S : Type u} [Ring R] [Ring S]
    {R_piece : ℤ → AddSubgroup R} {S_piece : ℤ → AddSubgroup S}
    {f : R →+* S} (hf : IsHomogeneousRingHom R_piece S_piece f) :
    CategoryTheory.Functor.{v, v} (SGRModCat.{u, v} S_piece) (SGRModCat.{u, v} R_piece) where
  obj M := restrictScalarsObj.{u, v} hf M
  map g := restrictScalarsHom.{u, v} hf g

end RestrictScalars

section QuotientAdjoints

/-- Equip an `R`-module `N` annihilated by a two-sided ideal `J` with the induced
`J.ringCon.Quotient`-module structure satisfying `J.ringCon.mk' r • m = r • m`. -/
@[instance_reducible]
def quotientModuleOfAnnihilated {R : Type*} [Ring R] (J : TwoSidedIdeal R) (N : Type*)
    [AddCommGroup N] [Module R N] (hann : ∀ j ∈ J, ∀ m : N, j • m = 0) :
    Module J.ringCon.Quotient N where
  smul q m :=
    Quotient.liftOn' q (fun r ↦ r • m) fun r s hrs ↦
      sub_eq_zero.mp (by
        rw [← sub_smul]
        exact hann (r - s) ((J.rel_iff r s).mp hrs) m)
  one_smul m := one_smul R m
  mul_smul q₁ q₂ m :=
    Quotient.inductionOn₂' q₁ q₂ fun r s ↦ mul_smul r s m
  smul_zero q :=
    Quotient.inductionOn' q fun r ↦ smul_zero r
  smul_add q m₁ m₂ :=
    Quotient.inductionOn' q fun r ↦ smul_add r m₁ m₂
  add_smul q₁ q₂ m :=
    Quotient.inductionOn₂' q₁ q₂ fun r s ↦ add_smul r s m
  zero_smul m := zero_smul R m

theorem isSemiGradedModule_quotientOfAnnihilated {R : Type*} [Ring R]
    (R_piece : ℤ → AddSubgroup R) (J : TwoSidedIdeal R)
    {N : Type*} [AddCommGroup N] [Module R N] {N_piece : ℤ → AddSubgroup N}
    (hN : IsSemiGradedModule R_piece N_piece) (hann : ∀ j ∈ J, ∀ m : N, j • m = 0) :
    let _ := quotientModuleOfAnnihilated J N hann
    IsSemiGradedModule (quotientRingPiece R_piece J) N_piece := by
  let _ := quotientModuleOfAnnihilated J N hann
  intro _ m n q hq x hx
  obtain ⟨r, hr, rfl⟩ := hq
  exact hN m n r hr x hx

/-- The pushforward (scalar restriction) functor `f_* : SGR-(R/J) ⥤ SGR-R` along the canonical
quotient map `f : R →+* R/J` of a semi-graded two-sided ideal `J`. -/
def pushforwardSGR {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R} (_hJ : IsSemiGradedIdeal R_piece J) :
    CategoryTheory.Functor.{v, v} (SGRModCat.{u, v} (quotientRingPiece R_piece J))
      (SGRModCat.{u, v} R_piece) :=
  restrictScalarsSGR.{u, v} (isHomogeneousRingHom_mk' R_piece J)

instance instFaithfulPushforwardSGR {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R} (hJ : IsSemiGradedIdeal R_piece J) :
    (pushforwardSGR.{u, v} R_piece hJ).Faithful where
  map_injective h := SGRHom.ext (LinearMap.ext fun x ↦
    LinearMap.congr_fun (congrArg SGRHom.hom h) x)

instance instFullPushforwardSGR {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R} (hJ : IsSemiGradedIdeal R_piece J) :
    (pushforwardSGR.{u, v} R_piece hJ).Full where
  map_surjective {M N} g := by
    refine ⟨{ hom := { toFun := g.hom, map_add' := g.hom.map_add, map_smul' := fun q x ↦ ?_ },
              isHomogeneous := g.isHomogeneous }, ?_⟩
    · obtain ⟨r, rfl⟩ := J.ringCon.mk'_surjective q
      exact g.hom.map_smul r x
    · ext x
      rfl

/-- The largest semi-graded `R`-submodule `f^!(M)` of `M` annihilated by the two-sided ideal
`J`. -/
def exceptionalPullbackSubmodule {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    (J : TwoSidedIdeal R) (M : SGRModCat.{u, v} R_piece) : Submodule R M.carrier :=
  sSup {N : Submodule R M.carrier |
    IsSemiGradedSubmodule M.piece N ∧ ∀ j ∈ J, ∀ m ∈ N, j • m = 0}

theorem isSemiGradedSubmodule_exceptionalPullbackSubmodule {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) (J : TwoSidedIdeal R) (M : SGRModCat.{u, v} R_piece) :
    IsSemiGradedSubmodule M.piece (exceptionalPullbackSubmodule R_piece J M) := by
  intro n m hm
  dsimp only [exceptionalPullbackSubmodule] at hm ⊢
  rw [← Submodule.mem_toAddSubmonoid, Submodule.toAddSubmonoid_sSup, sSup_eq_iSup'] at hm ⊢
  induction hm using AddSubmonoid.iSup_induction' with
  | mem p x hx =>
    obtain ⟨-, ⟨N, hN, rfl⟩⟩ := p
    exact AddSubmonoid.mem_iSup_of_mem ⟨N.toAddSubmonoid, ⟨N, hN, rfl⟩⟩ (hN.1 n hx)
  | zero => simp
  | add _ _ _ _ ihx ihy =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, AddSubmonoid.coe_add]
    exact add_mem ihx ihy

theorem smul_eq_zero_of_mem_exceptionalPullbackSubmodule {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) (J : TwoSidedIdeal R) (M : SGRModCat.{u, v} R_piece)
    {j : R} (hj : j ∈ J) {m : M.carrier}
    (hm : m ∈ exceptionalPullbackSubmodule R_piece J M) : j • m = 0 := by
  let annJ : Submodule R M.carrier :=
    { carrier := {x : M.carrier | ∀ i ∈ J, i • x = 0}
      zero_mem' := fun _ _ ↦ smul_zero _
      add_mem' := fun hx hy i hi ↦ by rw [smul_add, hx i hi, hy i hi, add_zero]
      smul_mem' := fun r {x} hx i hi ↦ by
        rw [smul_smul]
        exact hx (i * r) (J.mul_mem_right i r hi) }
  have hle : exceptionalPullbackSubmodule R_piece J M ≤ annJ :=
    sSup_le fun N hN x hx i hi ↦ hN.2 i hi x hx
  exact hle hm j hj

theorem le_exceptionalPullbackSubmodule {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) {J : TwoSidedIdeal R}
    {M : SGRModCat.{u, v} R_piece} {N : Submodule R M.carrier}
    (hN_sg : IsSemiGradedSubmodule M.piece N) (hN_ann : ∀ j ∈ J, ∀ m ∈ N, j • m = 0) :
    N ≤ exceptionalPullbackSubmodule R_piece J M :=
  le_sSup ⟨hN_sg, hN_ann⟩

/-- The semi-graded `R/J`-module `f^!(M)` equipped with `r̄ • m = r • m`. -/
noncomputable def exceptionalPullbackObj {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R}
    (_hJ : IsSemiGradedIdeal R_piece J) (M : SGRModCat.{u, v} R_piece) :
    SGRModCat.{u, v} (quotientRingPiece R_piece J) where
  carrier := exceptionalPullbackSubmodule R_piece J M
  module :=
    quotientModuleOfAnnihilated J (exceptionalPullbackSubmodule R_piece J M) fun _ hj m ↦
      Subtype.ext (smul_eq_zero_of_mem_exceptionalPullbackSubmodule R_piece J M hj m.2)
  piece := fun n ↦
    (M.piece n).comap (exceptionalPullbackSubmodule R_piece J M).subtype.toAddMonoidHom
  decomp :=
    DirectSum.IsInternal.chooseDecomposition
      (ℳ := fun n ↦
        (M.piece n).comap (exceptionalPullbackSubmodule R_piece J M).subtype.toAddMonoidHom)
      ((isSemiGradedSubmodule_iff_isInternal M.piece _).mp
        (isSemiGradedSubmodule_exceptionalPullbackSubmodule R_piece J M))
  isSG :=
    isSemiGradedModule_quotientOfAnnihilated R_piece J
      ((isSemiGradedSubmodule_exceptionalPullbackSubmodule R_piece J M).toIsSemiGradedModule
        M.isSG)
      fun _ hj m ↦
        Subtype.ext (smul_eq_zero_of_mem_exceptionalPullbackSubmodule R_piece J M hj m.2)

/-- Any morphism `g : M ⟶ N` in `SGR-R` maps `f^!(M)` into `f^!(N)`. -/
theorem exceptionalPullbackSubmodule_map_le {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) (J : TwoSidedIdeal R)
    {M N : SGRModCat.{u, v} R_piece} (g : SGRHom.{u, v} M N) :
    (exceptionalPullbackSubmodule R_piece J M).map g.hom ≤
      exceptionalPullbackSubmodule R_piece J N :=
  le_exceptionalPullbackSubmodule R_piece
    (g.isHomogeneous.isHomogeneous_map
      (isSemiGradedSubmodule_exceptionalPullbackSubmodule R_piece J M))
    (by
      rintro j hj _ ⟨m, hm, rfl⟩
      rw [← map_smul,
        smul_eq_zero_of_mem_exceptionalPullbackSubmodule R_piece J M hj hm, map_zero])

/-- The exceptional pullback functor `f^! : SGR-R ⥤ SGR-(R/J)`. -/
noncomputable def exceptionalPullbackSGR {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R}
    (hJ : IsSemiGradedIdeal R_piece J) :
    CategoryTheory.Functor.{v, v} (SGRModCat.{u, v} R_piece)
      (SGRModCat.{u, v} (quotientRingPiece R_piece J)) where
  obj M := exceptionalPullbackObj.{u, v} R_piece hJ M
  map {M N} g :=
    { hom :=
        { toFun := fun m ↦
            ⟨g.hom m.1, exceptionalPullbackSubmodule_map_le R_piece J g ⟨m.1, m.2, rfl⟩⟩
          map_add' := fun m₁ m₂ ↦ Subtype.ext (g.hom.map_add m₁.1 m₂.1)
          map_smul' := fun q m ↦ by
            obtain ⟨r, rfl⟩ := J.ringCon.mk'_surjective q
            exact Subtype.ext (g.hom.map_smul r m.1) }
      isHomogeneous := fun n m hm ↦ g.isHomogeneous n m.1 hm }

/-- The adjunction `f_* ⊣ f^!` between `pushforwardSGR` and `exceptionalPullbackSGR`. -/
noncomputable def adjPushforwardExceptionalSGR {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R}
    (hJ : IsSemiGradedIdeal R_piece J) :
    pushforwardSGR.{u, v} R_piece hJ ⊣ exceptionalPullbackSGR.{u, v} R_piece hJ where
  unit :=
    { app := fun K ↦
        have htop : (⊤ : Submodule R ((pushforwardSGR.{u, v} R_piece hJ).obj K).carrier) ≤
            exceptionalPullbackSubmodule R_piece J
              ((pushforwardSGR.{u, v} R_piece hJ).obj K) :=
          le_exceptionalPullbackSubmodule R_piece (fun _ _ _ ↦ trivial)
            fun j hj x _ ↦ by
              let x' : K.carrier := x
              change (J.ringCon.mk' j) • x' = (0 : K.carrier)
              have h0 : J.ringCon.mk' j = 0 :=
                (J.ringCon.eq.mpr ((J.rel_iff j 0).mpr (by simpa using hj))).trans
                  (map_zero J.ringCon.mk')
              rw [h0, zero_smul]
        { hom :=
            { toFun := fun x ↦ ⟨x, htop trivial⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun q x ↦ by
                obtain ⟨r, rfl⟩ := J.ringCon.mk'_surjective q
                rfl }
          isHomogeneous := fun _ _ hx ↦ hx } }
  counit :=
    { app := fun M ↦
        { hom :=
            { toFun := fun m ↦ m.1
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          isHomogeneous := fun _ _ hm ↦ hm } }

/-- The semi-graded submodule `\langle J M \rangle^{\mathsf{SG}}` generated by `J • M`. -/
def pullbackSubmodule {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    (J : TwoSidedIdeal R) (M : SGRModCat.{u, v} R_piece) : Submodule R M.carrier :=
  semiGradedSpan (R := R) M.piece {x : M.carrier | ∃ j ∈ J, ∃ m : M.carrier, j • m = x}

theorem isSemiGradedSubmodule_pullbackSubmodule {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) (J : TwoSidedIdeal R) (M : SGRModCat.{u, v} R_piece) :
    IsSemiGradedSubmodule M.piece (pullbackSubmodule R_piece J M) :=
  isSemiGradedSubmodule_semiGradedSpan (R := R) M.piece _

theorem smul_mem_pullbackSubmodule {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) (J : TwoSidedIdeal R) (M : SGRModCat.{u, v} R_piece)
    {j : R} (hj : j ∈ J) (m : M.carrier) :
    j • m ∈ pullbackSubmodule R_piece J M :=
  subset_semiGradedSpan (R := R) M.piece _ ⟨j, hj, m, rfl⟩

/-- The semi-graded `R/J`-module `f^*(M) = M / \langle J M \rangle^{\mathsf{SG}}`. -/
noncomputable def pullbackObj {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R} (_hJ : IsSemiGradedIdeal R_piece J)
    (M : SGRModCat.{u, v} R_piece) : SGRModCat.{u, v} (quotientRingPiece R_piece J) where
  carrier := M.carrier ⧸ pullbackSubmodule R_piece J M
  module :=
    quotientModuleOfAnnihilated J (M.carrier ⧸ pullbackSubmodule R_piece J M) fun j hj y ↦ by
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (smul_mem_pullbackSubmodule R_piece J M hj m)
  piece := quotientPiece M.piece (pullbackSubmodule R_piece J M)
  decomp :=
    quotientDecomposition M.piece (isSemiGradedSubmodule_pullbackSubmodule R_piece J M)
  isSG :=
    isSemiGradedModule_quotientOfAnnihilated R_piece J
      (isSemiGradedModule_quotientPiece M.isSG (pullbackSubmodule R_piece J M))
      fun j hj y ↦ by
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
        exact (Submodule.Quotient.mk_eq_zero _).mpr
          (smul_mem_pullbackSubmodule R_piece J M hj m)

theorem pullbackSubmodule_map_le {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    (J : TwoSidedIdeal R) {N M : SGRModCat.{u, v} R_piece} (α : SGRHom.{u, v} N M) :
    pullbackSubmodule R_piece J N ≤ (pullbackSubmodule R_piece J M).comap α.hom := by
  rw [← Submodule.map_le_iff_le_comap, pullbackSubmodule,
    map_semiGradedSpan (R := R) α.isHomogeneous]
  refine (semiGradedSpan_le (isSemiGradedSubmodule_pullbackSubmodule R_piece J M)).mpr ?_
  rintro _ ⟨_, ⟨j, hj, n, rfl⟩, rfl⟩
  rw [map_smul]
  exact smul_mem_pullbackSubmodule R_piece J M hj (α.hom n)

/-- The pullback functor `f^* : SGR-R ⥤ SGR-(R/J)`. -/
noncomputable def pullbackSGR {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R} (hJ : IsSemiGradedIdeal R_piece J) :
    CategoryTheory.Functor.{v, v} (SGRModCat.{u, v} R_piece)
      (SGRModCat.{u, v} (quotientRingPiece R_piece J)) where
  obj M := pullbackObj.{u, v} R_piece hJ M
  map {N M} α :=
    let mapLin : N.carrier ⧸ pullbackSubmodule R_piece J N →ₗ[R]
        M.carrier ⧸ pullbackSubmodule R_piece J M :=
      Submodule.mapQ (pullbackSubmodule R_piece J N) (pullbackSubmodule R_piece J M) α.hom
        (pullbackSubmodule_map_le R_piece J α)
    { hom :=
        { toFun := mapLin
          map_add' := mapLin.map_add
          map_smul' := fun q y ↦ by
            obtain ⟨r, rfl⟩ := J.ringCon.mk'_surjective q
            exact mapLin.map_smul r y }
      isHomogeneous := by
        rintro n _ ⟨x, hx, rfl⟩
        exact ⟨α.hom x, α.isHomogeneous n x hx, rfl⟩ }
  map_id M := by
    ext y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    rfl
  map_comp α β := by
    ext y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    rfl

/-- The adjunction `f^* ⊣ f_*` between `pullbackSGR` and `pushforwardSGR`. -/
noncomputable def adjPullbackPushforwardSGR {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R}
    (hJ : IsSemiGradedIdeal R_piece J) :
    pullbackSGR.{u, v} R_piece hJ ⊣ pushforwardSGR.{u, v} R_piece hJ where
  unit :=
    { app := fun M ↦
        { hom :=
            { toFun := Submodule.mkQ (pullbackSubmodule R_piece J M)
              map_add' := (Submodule.mkQ _).map_add
              map_smul' := fun _ _ ↦ rfl }
          isHomogeneous := isHomogeneousLinearMap_mkQ M.piece _ } }
  counit :=
    { app := fun K ↦
        let K' : SGRModCat.{u, v} R_piece := (pushforwardSGR.{u, v} R_piece hJ).obj K
        have hker : pullbackSubmodule R_piece J K' ≤ ⊥ := by
          refine (semiGradedSpan_le (fun _ _ hx ↦ by
            rw [(Submodule.mem_bot R).mp hx, DirectSum.decompose_zero]
            exact zero_mem _)).mpr ?_
          rintro _ ⟨j, hj, (k : K.carrier), rfl⟩
          change (J.ringCon.mk' j) • k = (0 : K.carrier)
          have h0 : J.ringCon.mk' j = 0 :=
            (J.ringCon.eq.mpr ((J.rel_iff j 0).mpr (by simpa using hj))).trans
              (map_zero J.ringCon.mk')
          rw [h0, zero_smul]
        let liftLin : K'.carrier ⧸ pullbackSubmodule R_piece J K' →ₗ[R] K'.carrier :=
          Submodule.liftQ _ LinearMap.id (hker.trans bot_le)
        { hom :=
            { toFun := liftLin
              map_add' := liftLin.map_add
              map_smul' := fun q y ↦ by
                obtain ⟨r, rfl⟩ := J.ringCon.mk'_surjective q
                exact liftLin.map_smul r y }
          isHomogeneous := by
            intro n y hy
            obtain ⟨k, hk, rfl⟩ := hy
            change k ∈ K.piece n at hk
            exact hk }
      naturality := fun _ _ g ↦ by
        ext y
        obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ y
        rfl }
  left_triangle_components M := by
    ext y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    rfl
  right_triangle_components K := by
    ext k
    rfl

end QuotientAdjoints

/-! ### 5. Restrictions to `LSG` module categories along compatible ideals -/

section LSGAdjoints

/-- Scalar restriction `f_*` preserves localizable semi-graded modules for any semi-graded
two-sided ideal `J`. -/
theorem isLSGModule_pushforward {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R} (hJ : IsSemiGradedIdeal R_piece J)
    {K : SGRModCat.{u, v} (quotientRingPiece R_piece J)}
    (hK : IsLSGModule (quotientRingPiece R_piece J) K.piece) :
    IsLSGModule R_piece ((pushforwardSGR.{u, v} R_piece hJ).obj K).piece := by
  refine ⟨((pushforwardSGR.{u, v} R_piece hJ).obj K).isSG, fun n m r hr x hx ↦ ?_⟩
  have hr' : J.ringCon.mk' r ∈ strictRightPiece (quotientRingPiece R_piece J) n :=
    map_strictRightPiece_le R_piece J n ⟨r, hr, rfl⟩
  exact hK.2 n m (J.ringCon.mk' r) hr' x hx

/-- Pushforward functor `f_* : LSG-(R/J) ⥤ LSG-R` for a semi-graded two-sided ideal `J`. -/
def pushforwardLSG {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R} (hJ : IsSemiGradedIdeal R_piece J) :
    CategoryTheory.Functor.{v, v} (LSGModCat.{u, v} (quotientRingPiece R_piece J))
      (LSGModCat.{u, v} R_piece) where
  obj K :=
    ⟨(pushforwardSGR.{u, v} R_piece hJ).obj K.obj, isLSGModule_pushforward R_piece hJ K.property⟩
  map g := ⟨(pushforwardSGR.{u, v} R_piece hJ).map g.hom⟩

instance instFaithfulPushforwardLSG {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R} (hJ : IsSemiGradedIdeal R_piece J) :
    (pushforwardLSG.{u, v} R_piece hJ).Faithful where
  map_injective {X Y} {a₁ a₂} h := by
    ext x
    have h' : (pushforwardSGR.{u, v} R_piece hJ).map a₁.hom =
        (pushforwardSGR.{u, v} R_piece hJ).map a₂.hom :=
      congrArg (fun u ↦ u.hom) h
    exact LinearMap.congr_fun
      (congrArg SGRHom.hom ((pushforwardSGR.{u, v} R_piece hJ).map_injective h')) x

instance instFullPushforwardLSG {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R} (hJ : IsSemiGradedIdeal R_piece J) :
    (pushforwardLSG.{u, v} R_piece hJ).Full where
  map_surjective g := by
    obtain ⟨f, hf⟩ := (pushforwardSGR.{u, v} R_piece hJ).map_surjective g.hom
    refine ⟨⟨f⟩, ?_⟩
    ext x
    exact LinearMap.congr_fun (congrArg SGRHom.hom hf) x

/-- For a compatible semi-graded ideal `J`, `f^!(M)` is an `\mathsf{LSG}` `(R/J)`-module
whenever `M` is an `\mathsf{LSG}` `R`-module. -/
theorem isLSGModule_exceptionalPullback {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J) {M : SGRModCat.{u, v} R_piece}
    (hM : IsLSGModule R_piece M.piece) :
    IsLSGModule (quotientRingPiece R_piece J)
      (exceptionalPullbackObj.{u, v} R_piece hCompat.isSemiGradedIdeal M).piece := by
  refine ⟨(exceptionalPullbackObj.{u, v} R_piece hCompat.isSemiGradedIdeal M).isSG, ?_⟩
  intro n m q hq x hx
  obtain ⟨r, hr, rfl⟩ := hCompat.exists_lift_strictRightPiece R_piece hq
  exact hM.2 n m r hr x.1 hx

/-- For a compatible semi-graded ideal `J`, `f^*(M)` is an `\mathsf{LSG}` `(R/J)`-module
whenever `M` is an `\mathsf{LSG}` `R`-module. -/
theorem isLSGModule_pullback {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J) {M : SGRModCat.{u, v} R_piece}
    (hM : IsLSGModule R_piece M.piece) :
    IsLSGModule (quotientRingPiece R_piece J)
      (pullbackObj.{u, v} R_piece hCompat.isSemiGradedIdeal M).piece := by
  refine ⟨(pullbackObj.{u, v} R_piece hCompat.isSemiGradedIdeal M).isSG, ?_⟩
  rintro n m q hq _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, rfl⟩ := hCompat.exists_lift_strictRightPiece R_piece hq
  exact ⟨r • x, hM.2 n m r hr x hx, rfl⟩

/-- The exceptional pullback functor `f^! : LSG-R ⥤ LSG-(R/J)` for a compatible ideal `J`. -/
noncomputable def exceptionalPullbackLSG {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J) :
    CategoryTheory.Functor.{v, v} (LSGModCat.{u, v} R_piece)
      (LSGModCat.{u, v} (quotientRingPiece R_piece J)) where
  obj M :=
    ⟨exceptionalPullbackObj.{u, v} R_piece hCompat.isSemiGradedIdeal M.obj,
      isLSGModule_exceptionalPullback R_piece hCompat M.property⟩
  map g := ⟨(exceptionalPullbackSGR.{u, v} R_piece hCompat.isSemiGradedIdeal).map g.hom⟩

/-- The pullback functor `f^* : LSG-R ⥤ LSG-(R/J)` for a compatible ideal `J`. -/
noncomputable def pullbackLSG {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J) :
    CategoryTheory.Functor.{v, v} (LSGModCat.{u, v} R_piece)
      (LSGModCat.{u, v} (quotientRingPiece R_piece J)) where
  obj M :=
    ⟨pullbackObj.{u, v} R_piece hCompat.isSemiGradedIdeal M.obj,
      isLSGModule_pullback R_piece hCompat M.property⟩
  map g := ObjectProperty.homMk ((pullbackSGR.{u, v} R_piece hCompat.isSemiGradedIdeal).map g.hom)
  map_id M := ObjectProperty.hom_ext _
    ((pullbackSGR.{u, v} R_piece hCompat.isSemiGradedIdeal).map_id M.obj)
  map_comp f g := ObjectProperty.hom_ext _
    ((pullbackSGR.{u, v} R_piece hCompat.isSemiGradedIdeal).map_comp f.hom g.hom)

/-- The adjunction `f_* ⊣ f^!` on `\mathsf{LSG}` module categories for a compatible ideal `J`. -/
noncomputable def adjPushforwardExceptionalLSG {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J) :
    pushforwardLSG.{u, v} R_piece hCompat.isSemiGradedIdeal ⊣
      exceptionalPullbackLSG.{u, v} R_piece hCompat where
  unit :=
    { app := fun K ↦
        ⟨(adjPushforwardExceptionalSGR.{u, v} R_piece hCompat.isSemiGradedIdeal).unit.app K.obj⟩
      naturality := fun _ _ f ↦ by
        ext x
        exact LinearMap.congr_fun
          (congrArg SGRHom.hom
            ((adjPushforwardExceptionalSGR.{u, v} R_piece
              hCompat.isSemiGradedIdeal).unit.naturality f.hom)) x }
  counit :=
    { app := fun M ↦
        ⟨(adjPushforwardExceptionalSGR.{u, v} R_piece hCompat.isSemiGradedIdeal).counit.app M.obj⟩
      naturality := fun _ _ f ↦ by
        ext x
        exact LinearMap.congr_fun
          (congrArg SGRHom.hom
            ((adjPushforwardExceptionalSGR.{u, v} R_piece
              hCompat.isSemiGradedIdeal).counit.naturality f.hom)) x }
  left_triangle_components K := by
    ext x
    exact LinearMap.congr_fun
      (congrArg SGRHom.hom
        ((adjPushforwardExceptionalSGR.{u, v} R_piece
          hCompat.isSemiGradedIdeal).left_triangle_components K.obj)) x
  right_triangle_components M := by
    ext x
    exact LinearMap.congr_fun
      (congrArg SGRHom.hom
        ((adjPushforwardExceptionalSGR.{u, v} R_piece
          hCompat.isSemiGradedIdeal).right_triangle_components M.obj)) x

/-- The adjunction `f^* ⊣ f_*` on `\mathsf{LSG}` module categories for a compatible ideal `J`. -/
noncomputable def adjPullbackPushforwardLSG {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece] {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J) :
    pullbackLSG.{u, v} R_piece hCompat ⊣
      pushforwardLSG.{u, v} R_piece hCompat.isSemiGradedIdeal where
  unit :=
    { app := fun M ↦
        ⟨(adjPullbackPushforwardSGR.{u, v} R_piece hCompat.isSemiGradedIdeal).unit.app M.obj⟩
      naturality := fun _ _ f ↦ by
        ext x
        exact LinearMap.congr_fun
          (congrArg SGRHom.hom
            ((adjPullbackPushforwardSGR.{u, v} R_piece hCompat.isSemiGradedIdeal).unit.naturality
              f.hom)) x }
  counit :=
    { app := fun K ↦
        ⟨(adjPullbackPushforwardSGR.{u, v} R_piece hCompat.isSemiGradedIdeal).counit.app K.obj⟩
      naturality := fun _ _ f ↦ by
        ext x
        exact LinearMap.congr_fun
          (congrArg SGRHom.hom
            ((adjPullbackPushforwardSGR.{u, v} R_piece
              hCompat.isSemiGradedIdeal).counit.naturality f.hom)) x }
  left_triangle_components M := by
    ext x
    exact LinearMap.congr_fun
      (congrArg SGRHom.hom
        ((adjPullbackPushforwardSGR.{u, v} R_piece
          hCompat.isSemiGradedIdeal).left_triangle_components M.obj)) x
  right_triangle_components K := by
    ext x
    exact LinearMap.congr_fun
      (congrArg SGRHom.hom
        ((adjPullbackPushforwardSGR.{u, v} R_piece
          hCompat.isSemiGradedIdeal).right_triangle_components K.obj)) x

end LSGAdjoints

end Functors

end Papers.arxiv_2401_15631
