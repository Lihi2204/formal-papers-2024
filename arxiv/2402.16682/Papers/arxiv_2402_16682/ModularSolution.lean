module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Korablev (Ph. G. Korablev),
   "Pentagon relation and Biedenharn-Elliott identity", arXiv:2402.16682 (v1),
   https://arxiv.org/abs/2402.16682v1. Original paper copyright (c) 2024 Philipp Korablev,
   licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2402_16682.Pentagon
public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Preadditive.Schur
public import TauCeti.CategoryTheory.Semisimple.Multiplicity
import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
import PaperLib.CategoryTheory.ModularTensorExtension.AffineSl2Modularity

/-!
# Solution of the Pentagon Relation from Modular Categories

Over an algebraically closed field `k` and a `k`-linear abelian finite semisimple monoidal
category `C` (in particular, any modular category), we formalize Section 4 of Korablev
(`arXiv:2402.16682v1`) constructing an explicit solution of the algebraic pentagon relation
`IsPentagonSolution`.

Taking the colour set `I := TauCeti.SimpleClasses C` of isomorphism classes of simple objects and
the fusion multiplicity `k`-vector spaces `simpleHomSpace C a b c := (c.repr ⟶ b.repr ⊗ a.repr)`,
we construct the forward `k`-linear association maps `rightAssocHom` and `leftAssocHom`,
establish their `k`-linear invertibility (`rightAssocEquiv`, `leftAssocEquiv`) via simple biproduct
decompositions and Schur's lemma, and form the categorical diagonal-flip family
`modularFlipFamily k C : FlipFamily k (simpleHomSpace C)` given in diagrammatic left-to-right order
by `A_{abc}^d ∘ α_{c,b,a}^{-1} ∘ (B_{abc}^d)^{-1}`.

Identifying the five pentagon triangulation modules `PentagonMod1` through `PentagonMod5` with
`e.repr ⟶ -` reduces the pentagon relation for `modularFlipFamily k C` directly to Mac Lane's
pentagon coherence identity (`CategoryTheory.MonoidalCategory.pentagon_inv`). Finally, we
instantiate the construction on the level-$2$ affine $\mathfrak{sl}_2$ modular tensor category
`CategoryTheory.Sl2TL 2` to verify that it yields a non-zero solution.

## Main declarations

* `Papers.arxiv_2402_16682.simpleHomSpace`: fusion multiplicity `k`-module
  `V_{ab}^c = (c.repr ⟶ b.repr ⊗ a.repr)` for simple isomorphism classes `a, b, c`.
* `Papers.arxiv_2402_16682.rightAssocSummandHom`, `Papers.arxiv_2402_16682.rightAssocHom`,
  `Papers.arxiv_2402_16682.rightAssocEquiv`: summand and direct-sum `k`-linear isomorphism
  `A_{abc}^d` on `SquareLeft k (simpleHomSpace C) a b c d`.
* `Papers.arxiv_2402_16682.leftAssocSummandHom`, `Papers.arxiv_2402_16682.leftAssocHom`,
  `Papers.arxiv_2402_16682.leftAssocEquiv`: summand and direct-sum `k`-linear isomorphism
  `B_{abc}^d` on `SquareRight k (simpleHomSpace C) a b c d`.
* `Papers.arxiv_2402_16682.postcompAssociatorInv`,
  `Papers.arxiv_2402_16682.modularFlipFamily`: inverse-associator postcomposition and the
  categorical diagonal-flip family `𝓕_{abc}^d`.
* `Papers.arxiv_2402_16682.isPentagonSolution_modularFlipFamily`: proof that
  `modularFlipFamily k C` satisfies `IsPentagonSolution` for every `k`-linear finite semisimple
  monoidal category (and in particular every modular category).

## Source correspondence

* Fusion multiplicity spaces `V_{ab}^c`, association isomorphisms `A_{abc}^d` and `B_{abc}^d`,
  diagonal-flip family `𝓕_{abc}^d`, and pentagon relation: `main.tex`
  (`arXiv:2402.16682v1`), Section 4 "Solution of the pentagon relation from modular categories"
  (lines 518--533).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_16682

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped DirectSum TensorProduct

universe w v u

/-! ### Fusion multiplicity spaces and forward association maps -/

section ForwardMaps

/-- Fusion multiplicity `k`-module `V_{ab}^c = Hom(c → b ⊗ a)` associated to three simple
isomorphism classes `a, b, c : TauCeti.SimpleClasses C`. -/
abbrev simpleHomSpace (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
    (a b c : TauCeti.SimpleClasses C) : Type v :=
  c.repr ⟶ b.repr ⊗ a.repr

/-- Summand `k`-linear map `A_{abc}^d|^x : V_{xc}^d ⊗[k] V_{ab}^x →ₗ[k] Hom(d → c ⊗ (b ⊗ a))`
sending `f_x ⊗ g_x ↦ f_x ≫ (c.repr ◁ g_x)` (diagrammatic `f_x ∘ (id_c ⊗ g_x)`). -/
@[expose] def rightAssocSummandHom (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (a b c d x : TauCeti.SimpleClasses C) :
    simpleHomSpace C x c d ⊗[k] simpleHomSpace C a b x →ₗ[k]
      (d.repr ⟶ c.repr ⊗ (b.repr ⊗ a.repr)) :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun f g ↦ f ≫ (c.repr ◁ g))
      (fun f₁ f₂ g ↦ Preadditive.add_comp _ _ _ f₁ f₂ _)
      (fun r f g ↦ Linear.smul_comp _ _ _ r f _)
      (fun f g₁ g₂ ↦ by rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add])
      (fun r f g ↦ by rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]))

theorem rightAssocSummandHom_def (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (a b c d x : TauCeti.SimpleClasses C) :
    rightAssocSummandHom k C a b c d x =
      TensorProduct.lift
        (LinearMap.mk₂ k (fun f g ↦ f ≫ (c.repr ◁ g))
          (fun f₁ f₂ g ↦ Preadditive.add_comp _ _ _ f₁ f₂ _)
          (fun r f g ↦ Linear.smul_comp _ _ _ r f _)
          (fun f g₁ g₂ ↦ by rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add])
          (fun r f g ↦ by rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul])) :=
  rfl

@[simp, grind =]
theorem rightAssocSummandHom_tmul (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (a b c d x : TauCeti.SimpleClasses C)
    (f : simpleHomSpace C x c d) (g : simpleHomSpace C a b x) :
    rightAssocSummandHom k C a b c d x (f ⊗ₜ[k] g) = f ≫ (c.repr ◁ g) :=
  rfl

/-- Summand `k`-linear map `B_{abc}^d|^y : V_{ay}^d ⊗[k] V_{bc}^y →ₗ[k] Hom(d → (c ⊗ b) ⊗ a)`
sending `f_y ⊗ g_y ↦ f_y ≫ (g_y ▷ a.repr)` (diagrammatic `f_y ∘ (g_y ⊗ id_a)`). -/
@[expose] def leftAssocSummandHom (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (a b c d y : TauCeti.SimpleClasses C) :
    simpleHomSpace C a y d ⊗[k] simpleHomSpace C b c y →ₗ[k]
      (d.repr ⟶ (c.repr ⊗ b.repr) ⊗ a.repr) :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun f g ↦ f ≫ (g ▷ a.repr))
      (fun f₁ f₂ g ↦ Preadditive.add_comp _ _ _ f₁ f₂ _)
      (fun r f g ↦ Linear.smul_comp _ _ _ r f _)
      (fun f g₁ g₂ ↦ by rw [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add])
      (fun r f g ↦ by rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul]))

theorem leftAssocSummandHom_def (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (a b c d y : TauCeti.SimpleClasses C) :
    leftAssocSummandHom k C a b c d y =
      TensorProduct.lift
        (LinearMap.mk₂ k (fun f g ↦ f ≫ (g ▷ a.repr))
          (fun f₁ f₂ g ↦ Preadditive.add_comp _ _ _ f₁ f₂ _)
          (fun r f g ↦ Linear.smul_comp _ _ _ r f _)
          (fun f g₁ g₂ ↦ by rw [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add])
          (fun r f g ↦ by rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul])) :=
  rfl

@[simp, grind =]
theorem leftAssocSummandHom_tmul (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (a b c d y : TauCeti.SimpleClasses C)
    (f : simpleHomSpace C a y d) (g : simpleHomSpace C b c y) :
    leftAssocSummandHom k C a b c d y (f ⊗ₜ[k] g) = f ≫ (g ▷ a.repr) :=
  rfl

private lemma lof_decidableEq_congr (k : Type w) [Semiring k] {ι : Type*}
    (d₁ d₂ : DecidableEq ι) (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    (i : ι) (x : M i) :
    @DirectSum.lof k _ ι M _ _ d₁ i x = @DirectSum.lof k _ ι M _ _ d₂ i x := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst h
  rfl

/-- Direct-sum `k`-linear map
`A_{abc}^d : SquareLeft k (simpleHomSpace C) a b c d →ₗ[k] Hom(d → c ⊗ (b ⊗ a))`
assembling `rightAssocSummandHom` over all intermediate simple classes `x`. -/
@[expose] def rightAssocHom (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (a b c d : TauCeti.SimpleClasses C) :
    SquareLeft k (simpleHomSpace C) a b c d →ₗ[k] (d.repr ⟶ c.repr ⊗ (b.repr ⊗ a.repr)) := by
  classical
  exact DirectSum.toModule k (TauCeti.SimpleClasses C) _ (rightAssocSummandHom k C a b c d)

theorem rightAssocHom_def (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (a b c d : TauCeti.SimpleClasses C) :
    rightAssocHom k C a b c d = by
      classical
      exact DirectSum.toModule k (TauCeti.SimpleClasses C) _ (rightAssocSummandHom k C a b c d) :=
  rfl

@[simp, grind =]
theorem rightAssocHom_squareLeftIn (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (a b c d x : TauCeti.SimpleClasses C)
    (v : simpleHomSpace C x c d ⊗[k] simpleHomSpace C a b x) :
    rightAssocHom k C a b c d (squareLeftIn k (simpleHomSpace C) a b c d x v) =
      rightAssocSummandHom k C a b c d x v := by
  classical
  dsimp only [rightAssocHom]
  change DirectSum.toModule k (TauCeti.SimpleClasses C) _ (rightAssocSummandHom k C a b c d)
    (@DirectSum.lof k _ (TauCeti.SimpleClasses C) _ _ _ (Classical.decEq _) x v) = _
  rw [lof_decidableEq_congr k (Classical.decEq _) inferInstance]
  exact DirectSum.toModule_lof k (M := fun s ↦ simpleHomSpace C s c d ⊗[k] simpleHomSpace C a b s)
    (φ := rightAssocSummandHom k C a b c d) x v

/-- Direct-sum `k`-linear map
`B_{abc}^d : SquareRight k (simpleHomSpace C) a b c d →ₗ[k] Hom(d → (c ⊗ b) ⊗ a)`
assembling `leftAssocSummandHom` over all intermediate simple classes `y`. -/
@[expose] def leftAssocHom (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (a b c d : TauCeti.SimpleClasses C) :
    SquareRight k (simpleHomSpace C) a b c d →ₗ[k] (d.repr ⟶ (c.repr ⊗ b.repr) ⊗ a.repr) := by
  classical
  exact DirectSum.toModule k (TauCeti.SimpleClasses C) _ (leftAssocSummandHom k C a b c d)

theorem leftAssocHom_def (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (a b c d : TauCeti.SimpleClasses C) :
    leftAssocHom k C a b c d = by
      classical
      exact DirectSum.toModule k (TauCeti.SimpleClasses C) _ (leftAssocSummandHom k C a b c d) :=
  rfl

@[simp, grind =]
theorem leftAssocHom_squareRightIn (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (a b c d y : TauCeti.SimpleClasses C)
    (v : simpleHomSpace C a y d ⊗[k] simpleHomSpace C b c y) :
    leftAssocHom k C a b c d (squareRightIn k (simpleHomSpace C) a b c d y v) =
      leftAssocSummandHom k C a b c d y v := by
  classical
  dsimp only [leftAssocHom]
  change DirectSum.toModule k (TauCeti.SimpleClasses C) _ (leftAssocSummandHom k C a b c d)
    (@DirectSum.lof k _ (TauCeti.SimpleClasses C) _ _ _ (Classical.decEq _) y v) = _
  rw [lof_decidableEq_congr k (Classical.decEq _) inferInstance]
  exact DirectSum.toModule_lof k (M := fun s ↦ simpleHomSpace C a s d ⊗[k] simpleHomSpace C b c s)
    (φ := leftAssocSummandHom k C a b c d) y v

end ForwardMaps

/-! ### Invertibility via simple biproduct decompositions and Schur's lemma -/

section AssocEquivs

private lemma lof_tmul_congr {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [DecidableEq (TauCeti.SimpleClasses C)] {D Z : C} {obj : C → C}
    {map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y)}
    (hmap_id : ∀ X : C, map (𝟙 X) = 𝟙 (obj X))
    {x x' : TauCeti.SimpleClasses C} (hx : x = x')
    (f : D ⟶ obj x.repr) (g : x'.repr ⟶ Z) :
    DirectSum.lof k (TauCeti.SimpleClasses C)
        (fun s ↦ (D ⟶ obj s.repr) ⊗[k] (s.repr ⟶ Z)) x
        (f ⊗ₜ[k] (eqToHom (congrArg TauCeti.SimpleClasses.repr hx) ≫ g)) =
      DirectSum.lof k (TauCeti.SimpleClasses C)
        (fun s ↦ (D ⟶ obj s.repr) ⊗[k] (s.repr ⟶ Z)) x'
        ((f ≫ map (eqToHom (congrArg TauCeti.SimpleClasses.repr hx))) ⊗ₜ[k] g) := by
  subst hx
  simp only [eqToHom_refl, hmap_id, Category.comp_id, Category.id_comp]

/-- Canonical composition map
`(⨁ x : TauCeti.SimpleClasses C, (D ⟶ obj x.repr) ⊗[k] (x.repr ⟶ Z)) →ₗ[k] (D ⟶ obj Z)` induced
by a `k`-linear endofunctor `obj` on `C`. -/
@[expose] def assocHomFwd (k : Type w) [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    (D Z : C) (obj : C → C) (map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y))
    (hmap_add : ∀ {X Y : C} (f g : X ⟶ Y), map (f + g) = map f + map g)
    (hmap_smul : ∀ {X Y : C} (r : k) (f : X ⟶ Y), map (r • f) = r • map f) :
    (⨁ x : TauCeti.SimpleClasses C, (D ⟶ obj x.repr) ⊗[k] (x.repr ⟶ Z)) →ₗ[k] (D ⟶ obj Z) := by
  classical
  exact DirectSum.toModule k (TauCeti.SimpleClasses C) (D ⟶ obj Z) fun x ↦
    TensorProduct.lift
      (LinearMap.mk₂ k (fun f g ↦ f ≫ map g)
        (fun f₁ f₂ g ↦ Preadditive.add_comp _ _ _ f₁ f₂ _)
        (fun r f g ↦ Linear.smul_comp _ _ _ r f _)
        (fun f g₁ g₂ ↦ by rw [hmap_add, Preadditive.comp_add])
        (fun r f g ↦ by rw [hmap_smul, Linear.comp_smul]))

/-- In a `k`-linear finite semisimple category over an algebraically closed field `k` with
finite-dimensional Hom spaces, `assocHomFwd` is bijective for every `k`-linear endofunctor `obj`. -/
theorem assocHomFwd_bijective (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (D Z : C) (obj : C → C) (map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y))
    (hmap_id : ∀ X : C, map (𝟙 X) = 𝟙 (obj X))
    (hmap_comp : ∀ {X Y W : C} (f : X ⟶ Y) (g : Y ⟶ W), map (f ≫ g) = map f ≫ map g)
    (hmap_zero : ∀ {X Y : C}, map (0 : X ⟶ Y) = 0)
    (hmap_add : ∀ {X Y : C} (f g : X ⟶ Y), map (f + g) = map f + map g)
    (hmap_smul : ∀ {X Y : C} (r : k) (f : X ⟶ Y), map (r • f) = r • map f) :
    Function.Bijective (assocHomFwd k D Z obj map hmap_add hmap_smul) := by
  classical
  have hfwd_lof : ∀ (x : TauCeti.SimpleClasses C) (f : D ⟶ obj x.repr) (g : x.repr ⟶ Z),
      assocHomFwd k D Z obj map hmap_add hmap_smul
        (DirectSum.lof k (TauCeti.SimpleClasses C)
          (fun s ↦ (D ⟶ obj s.repr) ⊗[k] (s.repr ⟶ Z)) x (f ⊗ₜ[k] g)) = f ≫ map g := by
    intro x f g
    simp [assocHomFwd]
  let hex := TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples Z
  let ι := hex.choose
  let hι : Fintype ι := hex.choose_spec.choose
  let S : ι → C := hex.choose_spec.choose_spec.choose
  let hS : ∀ i, Simple (S i) := hex.choose_spec.choose_spec.choose_spec.choose
  let hbf : HasBiproduct S := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let isoZ : Z ≅ ⨁ S := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.some
  let _ := hι
  let _ := hS
  let _ := hbf
  have hmap_sum : ∀ {X Y : C} (s : Finset ι) (u : ι → (X ⟶ Y)),
      map (∑ i ∈ s, u i) = ∑ i ∈ s, map (u i) := by
    intro X Y s u
    induction s using Finset.induction_on with
    | empty => simp [hmap_zero]
    | insert a s ha ih => simp [Finset.sum_insert ha, hmap_add, ih]
  let xi (i : ι) : TauCeti.SimpleClasses C := TauCeti.SimpleClasses.classOf (S i)
  let inc (i : ι) : (xi i).repr ⟶ Z :=
    (TauCeti.SimpleClasses.classOfReprIso (S i)).hom ≫ biproduct.ι S i ≫ isoZ.inv
  let prj (i : ι) : Z ⟶ (xi i).repr :=
    isoZ.hom ≫ biproduct.π S i ≫ (TauCeti.SimpleClasses.classOfReprIso (S i)).inv
  have hsum_id : ∑ i : ι, prj i ≫ inc i = 𝟙 Z := by
    calc ∑ i : ι, prj i ≫ inc i
        = ∑ i : ι, isoZ.hom ≫ (biproduct.π S i ≫ biproduct.ι S i) ≫ isoZ.inv := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [prj, inc]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = isoZ.hom ≫ (∑ i : ι, biproduct.π S i ≫ biproduct.ι S i) ≫ isoZ.inv := by
          rw [← Preadditive.comp_sum, ← Preadditive.sum_comp]
      _ = 𝟙 Z := by
          rw [biproduct.total, Category.id_comp, Iso.hom_inv_id]
  let inv : (D ⟶ obj Z) →ₗ[k]
      ⨁ x : TauCeti.SimpleClasses C, (D ⟶ obj x.repr) ⊗[k] (x.repr ⟶ Z) :=
    { toFun := fun h ↦
        ∑ i : ι, DirectSum.lof k (TauCeti.SimpleClasses C)
          (fun s ↦ (D ⟶ obj s.repr) ⊗[k] (s.repr ⟶ Z)) (xi i)
          ((h ≫ map (prj i)) ⊗ₜ[k] inc i)
      map_add' := fun h₁ h₂ ↦ by
        simp only [Preadditive.add_comp, TensorProduct.add_tmul, map_add, Finset.sum_add_distrib]
      map_smul' := fun r h ↦ by
        simp only [Linear.smul_comp, Finset.smul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← TensorProduct.smul_tmul', LinearMap.map_smul] }
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro x
    have hcomp : inv.comp (assocHomFwd k D Z obj map hmap_add hmap_smul) = LinearMap.id := by
      refine DirectSum.linearMap_ext k fun x ↦ TensorProduct.ext' fun f g ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hfwd_lof]
      dsimp only [inv, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [Category.assoc, ← hmap_comp]
      have hterm : ∀ i : ι,
          DirectSum.lof k (TauCeti.SimpleClasses C)
            (fun s ↦ (D ⟶ obj s.repr) ⊗[k] (s.repr ⟶ Z)) (xi i)
            ((f ≫ map (g ≫ prj i)) ⊗ₜ[k] inc i) =
          DirectSum.lof k (TauCeti.SimpleClasses C)
            (fun s ↦ (D ⟶ obj s.repr) ⊗[k] (s.repr ⟶ Z)) x
            (f ⊗ₜ[k] (g ≫ prj i ≫ inc i)) := by
        intro i
        by_cases hxi : xi i = x
        · let p : x.repr ⟶ x.repr :=
            g ≫ prj i ≫ eqToHom (congrArg TauCeti.SimpleClasses.repr hxi)
          let c : k := TauCeti.homPairing k x.repr x.repr (𝟙 x.repr) p
          have hp : p = c • 𝟙 x.repr := by
            have hs := TauCeti.homPairing_smul_id (k := k) (𝟙 x.repr) p
            simpa only [c, Category.id_comp] using hs.symm
          have hgp : g ≫ prj i = c • eqToHom (congrArg TauCeti.SimpleClasses.repr hxi.symm) := by
            have hp2 := congrArg (· ≫ eqToHom (congrArg TauCeti.SimpleClasses.repr hxi.symm)) hp
            dsimp only [p] at hp2
            simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
              Linear.smul_comp, Category.id_comp] using hp2
          rw [hgp, hmap_smul, Linear.comp_smul, TensorProduct.smul_tmul,
            ← lof_tmul_congr hmap_id hxi.symm, ← Category.assoc, hgp,
            Linear.smul_comp, Linear.comp_smul]
        · have horth := TauCeti.SimpleClasses.homOrthogonal_repr (D := C) (Ne.symm hxi)
          have hzero : g ≫ prj i = 0 := Subsingleton.elim _ _
          rw [hzero, hmap_zero, comp_zero, TensorProduct.zero_tmul, map_zero,
            ← Category.assoc, hzero, zero_comp, TensorProduct.tmul_zero, map_zero]
      simp_rw [hterm]
      calc ∑ i : ι, DirectSum.lof k (TauCeti.SimpleClasses C)
              (fun s ↦ (D ⟶ obj s.repr) ⊗[k] (s.repr ⟶ Z)) x
              (f ⊗ₜ[k] (g ≫ prj i ≫ inc i))
          = DirectSum.lof k (TauCeti.SimpleClasses C)
              (fun s ↦ (D ⟶ obj s.repr) ⊗[k] (s.repr ⟶ Z)) x
              (f ⊗ₜ[k] (g ≫ ∑ i : ι, prj i ≫ inc i)) := by
            rw [← map_sum, ← TensorProduct.tmul_sum, ← Preadditive.comp_sum]
        _ = DirectSum.lof k (TauCeti.SimpleClasses C)
              (fun s ↦ (D ⟶ obj s.repr) ⊗[k] (s.repr ⟶ Z)) x (f ⊗ₜ[k] g) := by
            rw [hsum_id, Category.comp_id]
    exact LinearMap.congr_fun hcomp x
  · intro h
    dsimp only [inv, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    simp_rw [hfwd_lof]
    calc ∑ i : ι, (h ≫ map (prj i)) ≫ map (inc i)
        = ∑ i : ι, h ≫ map (prj i ≫ inc i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Category.assoc, ← hmap_comp]
      _ = h ≫ ∑ i : ι, map (prj i ≫ inc i) := by
          rw [← Preadditive.comp_sum]
      _ = h ≫ map (∑ i : ι, prj i ≫ inc i) := by
          rw [← hmap_sum Finset.univ (fun i ↦ prj i ≫ inc i)]
      _ = h := by rw [hsum_id, hmap_id, Category.comp_id]

private def assocHomEquiv (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (D Z : C) (obj : C → C) (map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y))
    (hmap_id : ∀ X : C, map (𝟙 X) = 𝟙 (obj X))
    (hmap_comp : ∀ {X Y W : C} (f : X ⟶ Y) (g : Y ⟶ W), map (f ≫ g) = map f ≫ map g)
    (hmap_zero : ∀ {X Y : C}, map (0 : X ⟶ Y) = 0)
    (hmap_add : ∀ {X Y : C} (f g : X ⟶ Y), map (f + g) = map f + map g)
    (hmap_smul : ∀ {X Y : C} (r : k) (f : X ⟶ Y), map (r • f) = r • map f) :
    (⨁ x : TauCeti.SimpleClasses C, (D ⟶ obj x.repr) ⊗[k] (x.repr ⟶ Z)) ≃ₗ[k] (D ⟶ obj Z) :=
  LinearEquiv.ofBijective (assocHomFwd k D Z obj map hmap_add hmap_smul)
    (assocHomFwd_bijective k D Z obj map hmap_id hmap_comp hmap_zero hmap_add hmap_smul)

/-- Explicit `k`-linear equivalence
`A_{abc}^d : SquareLeft k (simpleHomSpace C) a b c d ≃ₗ[k] Hom(d → c ⊗ (b ⊗ a))`
constructed from a simple biproduct decomposition of `b.repr ⊗ a.repr` and Schur's lemma. -/
@[expose] def rightAssocEquiv (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (a b c d : TauCeti.SimpleClasses C) :
    SquareLeft k (simpleHomSpace C) a b c d ≃ₗ[k] (d.repr ⟶ c.repr ⊗ (b.repr ⊗ a.repr)) :=
  have hbij : Function.Bijective (rightAssocHom k C a b c d) :=
    assocHomFwd_bijective k d.repr (b.repr ⊗ a.repr) (fun X ↦ c.repr ⊗ X) (fun g ↦ c.repr ◁ g)
      (fun X ↦ MonoidalCategory.whiskerLeft_id c.repr X)
      (fun f g ↦ MonoidalCategory.whiskerLeft_comp c.repr f g)
      MonoidalPreadditive.whiskerLeft_zero
      (fun f g ↦ MonoidalPreadditive.whiskerLeft_add f g)
      (fun r f ↦ MonoidalLinear.whiskerLeft_smul c.repr r f)
  LinearEquiv.ofBijective (rightAssocHom k C a b c d) hbij

/-- Explicit `k`-linear equivalence
`B_{abc}^d : SquareRight k (simpleHomSpace C) a b c d ≃ₗ[k] Hom(d → (c ⊗ b) ⊗ a)`
constructed from a simple biproduct decomposition of `c.repr ⊗ b.repr` and Schur's lemma. -/
@[expose] def leftAssocEquiv (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (a b c d : TauCeti.SimpleClasses C) :
    SquareRight k (simpleHomSpace C) a b c d ≃ₗ[k] (d.repr ⟶ (c.repr ⊗ b.repr) ⊗ a.repr) :=
  have hbij : Function.Bijective (leftAssocHom k C a b c d) :=
    assocHomFwd_bijective k d.repr (c.repr ⊗ b.repr) (fun X ↦ X ⊗ a.repr) (fun g ↦ g ▷ a.repr)
      (fun X ↦ MonoidalCategory.id_whiskerRight X a.repr)
      (fun f g ↦ MonoidalCategory.comp_whiskerRight f g a.repr)
      MonoidalPreadditive.zero_whiskerRight
      (fun f g ↦ MonoidalPreadditive.add_whiskerRight f g)
      (fun r f ↦ MonoidalLinear.smul_whiskerRight r f a.repr)
  LinearEquiv.ofBijective (leftAssocHom k C a b c d) hbij

@[simp, grind =]
theorem rightAssocEquiv_apply (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (a b c d : TauCeti.SimpleClasses C) (α : SquareLeft k (simpleHomSpace C) a b c d) :
    rightAssocEquiv k C a b c d α = rightAssocHom k C a b c d α :=
  rfl

@[simp, grind =]
theorem rightAssocEquiv_toLinearMap (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (a b c d : TauCeti.SimpleClasses C) :
    (rightAssocEquiv k C a b c d).toLinearMap = rightAssocHom k C a b c d :=
  rfl

@[simp, grind =]
theorem leftAssocEquiv_apply (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (a b c d : TauCeti.SimpleClasses C) (β : SquareRight k (simpleHomSpace C) a b c d) :
    leftAssocEquiv k C a b c d β = leftAssocHom k C a b c d β :=
  rfl

@[simp, grind =]
theorem leftAssocEquiv_toLinearMap (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (a b c d : TauCeti.SimpleClasses C) :
    (leftAssocEquiv k C a b c d).toLinearMap = leftAssocHom k C a b c d :=
  rfl

end AssocEquivs

/-! ### Categorical diagonal-flip family and proof of the pentagon relation -/

section ModularFlip

/-- `k`-linear postcomposition with the inverse monoidal associator
`α_{c,b,a}^{-1} : c ⊗ (b ⊗ a) ⟶ (c ⊗ b) ⊗ a`. -/
@[expose] def postcompAssociatorInv (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (a b c d : TauCeti.SimpleClasses C) :
    (d.repr ⟶ c.repr ⊗ (b.repr ⊗ a.repr)) →ₗ[k] (d.repr ⟶ (c.repr ⊗ b.repr) ⊗ a.repr) where
  toFun h := h ≫ (α_ c.repr b.repr a.repr).inv
  map_add' h₁ h₂ := Preadditive.add_comp _ _ _ h₁ h₂ _
  map_smul' r h := by
    rw [Linear.smul_comp, RingHom.id_apply]

theorem postcompAssociatorInv_def (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (a b c d : TauCeti.SimpleClasses C) :
    postcompAssociatorInv k C a b c d =
      { toFun := fun h ↦ h ≫ (α_ c.repr b.repr a.repr).inv
        map_add' := fun h₁ h₂ ↦ Preadditive.add_comp _ _ _ h₁ h₂ _
        map_smul' := fun r h ↦ by rw [Linear.smul_comp, RingHom.id_apply] } :=
  rfl

@[simp, grind =]
theorem postcompAssociatorInv_apply (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (a b c d : TauCeti.SimpleClasses C)
    (h : d.repr ⟶ c.repr ⊗ (b.repr ⊗ a.repr)) :
    postcompAssociatorInv k C a b c d h = h ≫ (α_ c.repr b.repr a.repr).inv :=
  rfl

/-- Categorical diagonal-flip family `𝓕_{abc}^d = A_{abc}^d ∘ α_{c,b,a}^{-1} ∘ (B_{abc}^d)^{-1}`
(written in diagrammatic left-to-right composition order) associated to a `k`-linear abelian
finite semisimple monoidal category `C`. -/
@[expose] def modularFlipFamily (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] :
    FlipFamily k (simpleHomSpace C) :=
  fun a b c d ↦
    (leftAssocEquiv k C a b c d).symm.toLinearMap ∘ₗ
      postcompAssociatorInv k C a b c d ∘ₗ
      (rightAssocEquiv k C a b c d).toLinearMap

theorem modularFlipFamily_def (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (a b c d : TauCeti.SimpleClasses C) :
    modularFlipFamily k C a b c d =
      (leftAssocEquiv k C a b c d).symm.toLinearMap ∘ₗ
        postcompAssociatorInv k C a b c d ∘ₗ
        (rightAssocEquiv k C a b c d).toLinearMap :=
  rfl

@[simp, grind =]
theorem leftAssocHom_modularFlipFamily (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (a b c d : TauCeti.SimpleClasses C) (α : SquareLeft k (simpleHomSpace C) a b c d) :
    leftAssocHom k C a b c d (modularFlipFamily k C a b c d α) =
      rightAssocHom k C a b c d α ≫ (α_ c.repr b.repr a.repr).inv := by
  dsimp only [modularFlipFamily, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← leftAssocEquiv_apply, LinearEquiv.apply_symm_apply, postcompAssociatorInv_apply,
    rightAssocEquiv_apply]

private lemma pentagonStep12_eq {K : Type*} [CommRing K] {I : Type*}
    {V : I → I → I → Type*} [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)]
    (F : FlipFamily K V) (a b c d e : I) : pentagonStep12 F a b c d e = by
  classical
  exact (directSumProdCurry K (fun y z ↦ (V y d e ⊗[K] V a z y) ⊗[K] V b c z)).symm.toLinearMap ∘ₗ
    DirectSum.lmap (fun y ↦
      DirectSum.lmap
        (fun z ↦ (TensorProduct.assoc K (V y d e) (V a z y) (V b c z)).symm.toLinearMap) ∘ₗ
      (TensorProduct.directSumRight K K (V y d e) (fun z ↦ V a z y ⊗[K] V b c z)).toLinearMap ∘ₗ
      LinearMap.lTensor (V y d e) (F a b c y) ∘ₗ
      (TensorProduct.directSumRight K K (V y d e)
        (fun x ↦ V x c y ⊗[K] V a b x)).symm.toLinearMap ∘ₗ
      DirectSum.lmap (fun x ↦ (TensorProduct.assoc K (V y d e) (V x c y) (V a b x)).toLinearMap)) ∘ₗ
    (directSumProdSwapCurry K (fun y x ↦ (V y d e ⊗[K] V x c y) ⊗[K] V a b x)).toLinearMap := rfl

private lemma pentagonStep23_eq {K : Type*} [CommRing K] {I : Type*}
    {V : I → I → I → Type*} [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)]
    (F : FlipFamily K V) (a b c d e : I) : pentagonStep23 F a b c d e = by
  classical
  exact (directSumProdCurry K (fun z p ↦ (V a p e ⊗[K] V z d p) ⊗[K] V b c z)).symm.toLinearMap ∘ₗ
    DirectSum.lmap (fun z ↦
      (TensorProduct.directSumLeft K K (fun p ↦ V a p e ⊗[K] V z d p) (V b c z)).toLinearMap ∘ₗ
      LinearMap.rTensor (V b c z) (F a z d e) ∘ₗ
      (TensorProduct.directSumLeft K K (fun y ↦ V y d e ⊗[K] V a z y)
        (V b c z)).symm.toLinearMap) ∘ₗ
    (directSumProdSwapCurry K (fun z y ↦ (V y d e ⊗[K] V a z y) ⊗[K] V b c z)).toLinearMap := rfl

private lemma pentagonStep34_eq {K : Type*} [CommRing K] {I : Type*}
    {V : I → I → I → Type*} [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)]
    (F : FlipFamily K V) (a b c d e : I) : pentagonStep34 F a b c d e = by
  classical
  exact (directSumProdCurry K (fun p q ↦ (V a p e ⊗[K] V b q p) ⊗[K] V c d q)).symm.toLinearMap ∘ₗ
    DirectSum.lmap (fun p ↦
      DirectSum.lmap
        (fun q ↦ (TensorProduct.assoc K (V a p e) (V b q p) (V c d q)).symm.toLinearMap) ∘ₗ
      (TensorProduct.directSumRight K K (V a p e) (fun q ↦ V b q p ⊗[K] V c d q)).toLinearMap ∘ₗ
      LinearMap.lTensor (V a p e) (F b c d p) ∘ₗ
      (TensorProduct.directSumRight K K (V a p e)
        (fun z ↦ V z d p ⊗[K] V b c z)).symm.toLinearMap ∘ₗ
      DirectSum.lmap (fun z ↦ (TensorProduct.assoc K (V a p e) (V z d p) (V b c z)).toLinearMap)) ∘ₗ
    (directSumProdSwapCurry K (fun p z ↦ (V a p e ⊗[K] V z d p) ⊗[K] V b c z)).toLinearMap := rfl

private lemma pentagonStep15_eq {K : Type*} [CommRing K] {I : Type*}
    {V : I → I → I → Type*} [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)]
    (F : FlipFamily K V) (a b c d e : I) : pentagonStep15 F a b c d e = by
  classical
  exact (directSumProdCurry K (fun x q ↦ (V x q e ⊗[K] V c d q) ⊗[K] V a b x)).symm.toLinearMap ∘ₗ
    DirectSum.lmap (fun x ↦
      (TensorProduct.directSumLeft K K (fun q ↦ V x q e ⊗[K] V c d q) (V a b x)).toLinearMap ∘ₗ
      LinearMap.rTensor (V a b x) (F x c d e) ∘ₗ
      (TensorProduct.directSumLeft K K (fun y ↦ V y d e ⊗[K] V x c y)
        (V a b x)).symm.toLinearMap) ∘ₗ
    (directSumProdCurry K (fun x y ↦ (V y d e ⊗[K] V x c y) ⊗[K] V a b x)).toLinearMap := rfl

private lemma pentagonStep54_eq {K : Type*} [CommRing K] {I : Type*}
    {V : I → I → I → Type*} [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)]
    (F : FlipFamily K V) (a b c d e : I) : pentagonStep54 F a b c d e = by
  classical
  exact (directSumProdSwapCurry K (fun q p ↦
      (V a p e ⊗[K] V b q p) ⊗[K] V c d q)).symm.toLinearMap ∘ₗ
    DirectSum.lmap (fun q ↦
      (TensorProduct.directSumLeft K K (fun p ↦ V a p e ⊗[K] V b q p) (V c d q)).toLinearMap ∘ₗ
      LinearMap.rTensor (V c d q) (F a b q e) ∘ₗ
      (TensorProduct.directSumLeft K K (fun x ↦ V x q e ⊗[K] V a b x)
        (V c d q)).symm.toLinearMap) ∘ₗ
    (directSumProdSwapCurry K (fun q x ↦ (V x q e ⊗[K] V a b x) ⊗[K] V c d q)).toLinearMap := rfl

section PentagonIdentifications

private lemma directSumProdCurry_lof (k : Type w) [CommRing k] {I : Type*}
    {dProd : DecidableEq (I × I)} {d₁ d₂ : DecidableEq I}
    (M : I → I → Type*) [∀ i j, AddCommGroup (M i j)] [∀ i j, Module k (M i j)]
    (i j : I) (v : M i j) :
    directSumProdCurry k M
      (@DirectSum.lof k _ (I × I) (fun p ↦ M p.1 p.2) _ _ dProd (i, j) v) =
      @DirectSum.lof k _ I (fun i ↦ ⨁ j : I, M i j) _ _ d₁ i
        (@DirectSum.lof k _ I (M i) _ _ d₂ j v) := by
  classical
  rw [lof_decidableEq_congr k dProd (Classical.decEq _),
    lof_decidableEq_congr k d₁ (Classical.decEq _),
    lof_decidableEq_congr k d₂ (Classical.decEq _)]
  ext i' j'
  simp only [directSumProdCurry_apply, DirectSum.lof_eq_of, DirectSum.of_apply, Prod.mk.injEq]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> subst_vars <;> simp_all [DirectSum.of_apply]

private lemma directSumProdSwapCurry_lof (k : Type w) [CommRing k] {I : Type*}
    {dProd : DecidableEq (I × I)} {d₁ d₂ : DecidableEq I}
    (M : I → I → Type*) [∀ i j, AddCommGroup (M i j)] [∀ i j, Module k (M i j)]
    (i j : I) (v : M i j) :
    directSumProdSwapCurry k M
      (@DirectSum.lof k _ (I × I) (fun p ↦ M p.2 p.1) _ _ dProd (j, i) v) =
      @DirectSum.lof k _ I (fun i ↦ ⨁ j : I, M i j) _ _ d₁ i
        (@DirectSum.lof k _ I (M i) _ _ d₂ j v) := by
  classical
  rw [lof_decidableEq_congr k dProd (Classical.decEq _),
    lof_decidableEq_congr k d₁ (Classical.decEq _),
    lof_decidableEq_congr k d₂ (Classical.decEq _)]
  ext i' j'
  simp only [directSumProdSwapCurry_apply, DirectSum.lof_eq_of, DirectSum.of_apply, Prod.mk.injEq]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> subst_vars <;> simp_all [DirectSum.of_apply]

private lemma directSumProdSwapCurry_symm_lof (k : Type w) [CommRing k] {I : Type*}
    {dProd : DecidableEq (I × I)} {d₁ d₂ : DecidableEq I}
    (M : I → I → Type*) [∀ i j, AddCommGroup (M i j)] [∀ i j, Module k (M i j)]
    (i j : I) (v : M i j) :
    (directSumProdSwapCurry k M).symm
      (@DirectSum.lof k _ I (fun i ↦ ⨁ j : I, M i j) _ _ d₁ i
        (@DirectSum.lof k _ I (M i) _ _ d₂ j v)) =
      @DirectSum.lof k _ (I × I) (fun p ↦ M p.2 p.1) _ _ dProd (j, i) v :=
  (directSumProdSwapCurry k M).symm_apply_eq.mpr (directSumProdSwapCurry_lof k M i j v).symm

private def directSumCongrRight {k : Type w} [Semiring k] {ι : Type*}
    {A B : ι → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)]
    [∀ i, Module k (A i)] [∀ i, Module k (B i)]
    (e : ∀ i, A i ≃ₗ[k] B i) :
    (⨁ i, A i) ≃ₗ[k] (⨁ i, B i) := by
  classical
  exact LinearEquiv.ofLinearMap
    (DirectSum.lmap fun i ↦ (e i).toLinearMap)
    (DirectSum.lmap fun i ↦ (e i).symm.toLinearMap)
    (DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun x ↦ by simp)
    (DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun x ↦ by simp)

private lemma directSumCongrRight_lof {k : Type w} [Semiring k] {ι : Type*}
    {d : DecidableEq ι}
    {A B : ι → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)]
    [∀ i, Module k (A i)] [∀ i, Module k (B i)]
    (e : ∀ i, A i ≃ₗ[k] B i) (i : ι) (x : A i) :
    directSumCongrRight e (@DirectSum.lof k _ ι A _ _ d i x) =
      @DirectSum.lof k _ ι B _ _ d i (e i x) := by
  classical
  rw [lof_decidableEq_congr k d (Classical.decEq _), lof_decidableEq_congr k d (Classical.decEq _)]
  simp [directSumCongrRight]

private lemma pentagonMod_linearMap_ext {k : Type w} [CommRing k] {I : Type*} [DecidableEq I]
    {A B D : I × I → Type*} {N : Type*}
    [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)] [∀ p, AddCommGroup (D p)]
    [AddCommGroup N] [∀ p, Module k (A p)] [∀ p, Module k (B p)] [∀ p, Module k (D p)]
    [Module k N]
    {L₁ L₂ : (⨁ p : I × I, (A p ⊗[k] B p) ⊗[k] D p) →ₗ[k] N}
    (h : ∀ (i j : I) (f : A (i, j)) (g : B (i, j)) (u : D (i, j)),
      L₁ (DirectSum.lof k (I × I) _ (i, j) ((f ⊗ₜ[k] g) ⊗ₜ[k] u)) =
        L₂ (DirectSum.lof k (I × I) _ (i, j) ((f ⊗ₜ[k] g) ⊗ₜ[k] u))) :
    L₁ = L₂ := by
  refine DirectSum.linearMap_ext k fun ⟨i, j⟩ ↦ TensorProduct.ext' fun fg u ↦ ?_
  induction fg using TensorProduct.inductionOn with
  | tmul f g => exact h i j f g u
  | add x y hx hy =>
    simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at hx hy ⊢
    rw [hx, hy]

private lemma directSumLeft_symm_lof_tmul_dec {k : Type w} [CommSemiring k] {ι : Type*}
    {d : DecidableEq ι} {M₁ : ι → Type*} {M₂ : Type*}
    [∀ i, AddCommMonoid (M₁ i)] [AddCommMonoid M₂]
    [∀ i, Module k (M₁ i)] [Module k M₂] (i : ι) (x : M₁ i) (y : M₂) :
    (TensorProduct.directSumLeft k k M₁ M₂).symm
      (@DirectSum.lof k _ ι (fun j ↦ M₁ j ⊗[k] M₂) _ _ d i (x ⊗ₜ[k] y)) =
      @DirectSum.lof k _ ι M₁ _ _ d i x ⊗ₜ[k] y := by
  classical
  refine (TensorProduct.directSumLeft k k M₁ M₂).symm_apply_eq.mpr ?_
  rw [lof_decidableEq_congr k d (Classical.decEq _), lof_decidableEq_congr k d (Classical.decEq _)]
  ext j
  simp only [TensorProduct.directSumLeft_tmul, DirectSum.lof_eq_of, DirectSum.of_apply]
  split_ifs with hj
  · subst hj; rfl
  · simp

private lemma directSumLeft_lof_tmul_dec {k : Type w} [CommSemiring k] {ι : Type*}
    {d : DecidableEq ι} {M₁ : ι → Type*} {M₂ : Type*}
    [∀ i, AddCommMonoid (M₁ i)] [AddCommMonoid M₂]
    [∀ i, Module k (M₁ i)] [Module k M₂] (i : ι) (x : M₁ i) (y : M₂) :
    (TensorProduct.directSumLeft k k M₁ M₂)
      (@DirectSum.lof k _ ι M₁ _ _ d i x ⊗ₜ[k] y) =
      @DirectSum.lof k _ ι (fun j ↦ M₁ j ⊗[k] M₂) _ _ d i (x ⊗ₜ[k] y) := by
  rw [← directSumLeft_symm_lof_tmul_dec, LinearEquiv.apply_symm_apply]

private lemma directSumCongrRight_lmap_assoc_cancel {k : Type w} [CommRing k] {ι : Type*}
    (M : Type*) (P R : ι → Type*)
    [AddCommGroup M] [∀ z, AddCommGroup (P z)] [∀ z, AddCommGroup (R z)]
    [Module k M] [∀ z, Module k (P z)] [∀ z, Module k (R z)]
    (w : ⨁ z, M ⊗[k] (P z ⊗[k] R z)) :
    (directSumCongrRight fun z ↦ TensorProduct.assoc k M (P z) (R z))
      ((DirectSum.lmap fun z ↦ (TensorProduct.assoc k M (P z) (R z)).symm.toLinearMap) w) = w := by
  let _ := Classical.decEq ι
  refine DirectSum.induction_on w (by simp) (fun z pr ↦ ?_) (fun u v ihu ihv ↦ ?_)
  · rw [← DirectSum.lof_eq_of (R := k)]
    induction pr using TensorProduct.inductionOn with
    | tmul m pr' =>
      induction pr' using TensorProduct.inductionOn with
      | tmul p r =>
        rw [DirectSum.lmap_lof, LinearEquiv.coe_toLinearMap,
          TensorProduct.assoc_symm_tmul, directSumCongrRight_lof, TensorProduct.assoc_tmul]
      | add a b ha hb =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, ha, hb]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy]
  · rw [map_add, map_add, ihu, ihv]

private lemma directSumRight_symm_directSumRight_dec (k : Type w) [CommSemiring k] {ι : Type*}
    {d₁ d₂ : DecidableEq ι} (M : Type*) (N : ι → Type*)
    [AddCommMonoid M] [∀ z, AddCommMonoid (N z)] [Module k M] [∀ z, Module k (N z)]
    (x : M ⊗[k] ⨁ z, N z) :
    (let _ := d₁; (TensorProduct.directSumRight k k M N).symm)
      (let _ := d₂; TensorProduct.directSumRight k k M N x) = x := by
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst hd
  exact LinearEquiv.symm_apply_apply _ x

private lemma directSumLeft_symm_directSumLeft_dec (k : Type w) [CommSemiring k] {ι : Type*}
    {d₁ d₂ : DecidableEq ι} (M : ι → Type*) (N : Type*)
    [∀ z, AddCommMonoid (M z)] [AddCommMonoid N] [∀ z, Module k (M z)] [Module k N]
    (x : (⨁ z, M z) ⊗[k] N) :
    (let _ := d₁; (TensorProduct.directSumLeft k k M N).symm)
      (let _ := d₂; TensorProduct.directSumLeft k k M N x) = x := by
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst hd
  exact LinearEquiv.symm_apply_apply _ x

private lemma rightAssocHom_lof_apply (k : Type w) [Field k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {dec : DecidableEq (TauCeti.SimpleClasses C)}
    (a b c y x : TauCeti.SimpleClasses C)
    (v : simpleHomSpace C x c y ⊗[k] simpleHomSpace C a b x) :
    rightAssocHom k C a b c y
      (@DirectSum.lof k _ (TauCeti.SimpleClasses C)
        (fun s ↦ simpleHomSpace C s c y ⊗[k] simpleHomSpace C a b s) _ _ dec x v) =
      rightAssocSummandHom k C a b c y x v := by
  classical
  rw [lof_decidableEq_congr k dec (Classical.decEq _)]
  exact rightAssocHom_squareLeftIn k C a b c y x v

private lemma leftAssocHom_lof_apply (k : Type w) [Field k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {dec : DecidableEq (TauCeti.SimpleClasses C)}
    (a b c y z : TauCeti.SimpleClasses C)
    (v : simpleHomSpace C a z y ⊗[k] simpleHomSpace C b c z) :
    leftAssocHom k C a b c y
      (@DirectSum.lof k _ (TauCeti.SimpleClasses C)
        (fun s ↦ simpleHomSpace C a s y ⊗[k] simpleHomSpace C b c s) _ _ dec z v) =
      leftAssocSummandHom k C a b c y z v := by
  classical
  rw [lof_decidableEq_congr k dec (Classical.decEq _)]
  exact leftAssocHom_squareRightIn k C a b c y z v

private lemma assocHomFwd_lof (k : Type w) [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    {instDec : DecidableEq (TauCeti.SimpleClasses C)}
    (D Z : C) (obj : C → C) (map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y))
    (hmap_add : ∀ {X Y : C} (f g : X ⟶ Y), map (f + g) = map f + map g)
    (hmap_smul : ∀ {X Y : C} (r : k) (f : X ⟶ Y), map (r • f) = r • map f)
    (x : TauCeti.SimpleClasses C) (f : D ⟶ obj x.repr) (g : x.repr ⟶ Z) :
    assocHomFwd k D Z obj map hmap_add hmap_smul
      (@DirectSum.lof k _ (TauCeti.SimpleClasses C)
        (fun s ↦ (D ⟶ obj s.repr) ⊗[k] (s.repr ⟶ Z)) _ _ instDec x (f ⊗ₜ[k] g)) =
      f ≫ map g := by
  dsimp only [assocHomFwd]
  exact DirectSum.toModule_lof k (M := fun s ↦ (D ⟶ obj s.repr) ⊗[k] (s.repr ⟶ Z))
    (N := (D ⟶ obj Z)) (φ := _) x (f ⊗ₜ[k] g)

private lemma assocHomEquiv_lof (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    [dec : DecidableEq (TauCeti.SimpleClasses C)]
    (D Z : C) (obj : C → C) (map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y))
    (hmap_id : ∀ X : C, map (𝟙 X) = 𝟙 (obj X))
    (hmap_comp : ∀ {X Y W : C} (f : X ⟶ Y) (g : Y ⟶ W), map (f ≫ g) = map f ≫ map g)
    (hmap_zero : ∀ {X Y : C}, map (0 : X ⟶ Y) = 0)
    (hmap_add : ∀ {X Y : C} (f g : X ⟶ Y), map (f + g) = map f + map g)
    (hmap_smul : ∀ {X Y : C} (r : k) (f : X ⟶ Y), map (r • f) = r • map f)
    (x : TauCeti.SimpleClasses C) (f : D ⟶ obj x.repr) (g : x.repr ⟶ Z) :
    assocHomEquiv k D Z obj map hmap_id hmap_comp hmap_zero hmap_add hmap_smul
      (@DirectSum.lof k _ (TauCeti.SimpleClasses C)
        (fun s ↦ (D ⟶ obj s.repr) ⊗[k] (s.repr ⟶ Z)) _ _ dec x (f ⊗ₜ[k] g)) =
      f ≫ map g := by
  classical
  rw [lof_decidableEq_congr k dec (Classical.decEq _), assocHomEquiv, LinearEquiv.ofBijective_apply]
  exact assocHomFwd_lof (instDec := Classical.decEq _) k D Z obj map hmap_add hmap_smul x f g

variable (k : Type w) [Field k] [IsAlgClosed k]
  (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [DecidableEq (TauCeti.SimpleClasses C)]

private def pentagonEquiv1 (a b c d e : TauCeti.SimpleClasses C) :
    PentagonMod1 k (simpleHomSpace C) a b c d e ≃ₗ[k]
      (e.repr ⟶ d.repr ⊗ (c.repr ⊗ (b.repr ⊗ a.repr))) :=
  (directSumProdSwapCurry k
      (fun y x ↦ (simpleHomSpace C y d e ⊗[k] simpleHomSpace C x c y) ⊗[k]
        simpleHomSpace C a b x)).trans
    ((directSumCongrRight fun y ↦
        (directSumCongrRight fun x ↦
            TensorProduct.assoc k (simpleHomSpace C y d e) (simpleHomSpace C x c y)
              (simpleHomSpace C a b x)).trans
          ((TensorProduct.directSumRight k k (simpleHomSpace C y d e)
              (fun x ↦ simpleHomSpace C x c y ⊗[k] simpleHomSpace C a b x)).symm.trans
            (LinearEquiv.lTensor (simpleHomSpace C y d e) (rightAssocEquiv k C a b c y)))).trans
      (assocHomEquiv k e.repr (c.repr ⊗ (b.repr ⊗ a.repr))
        (fun X ↦ d.repr ⊗ X) (fun g ↦ d.repr ◁ g)
        (fun X ↦ MonoidalCategory.whiskerLeft_id d.repr X)
        (fun f g ↦ MonoidalCategory.whiskerLeft_comp d.repr f g)
        MonoidalPreadditive.whiskerLeft_zero
        (fun f g ↦ MonoidalPreadditive.whiskerLeft_add f g)
        (fun r f ↦ MonoidalLinear.whiskerLeft_smul d.repr r f)))

private lemma pentagonEquiv1_lof
    (a b c d e x y : TauCeti.SimpleClasses C)
    (f : simpleHomSpace C y d e) (g : simpleHomSpace C x c y) (h : simpleHomSpace C a b x) :
    pentagonEquiv1 k C a b c d e
      (DirectSum.lof k (TauCeti.SimpleClasses C × TauCeti.SimpleClasses C) _ (x, y)
        ((f ⊗ₜ[k] g) ⊗ₜ[k] h)) =
      f ≫ (d.repr ◁ (g ≫ (c.repr ◁ h))) := by
  simp only [pentagonEquiv1, LinearEquiv.trans_apply]
  rw [directSumProdSwapCurry_lof k
      (fun y x ↦ (simpleHomSpace C y d e ⊗[k] simpleHomSpace C x c y) ⊗[k]
        simpleHomSpace C a b x),
    directSumCongrRight_lof, LinearEquiv.trans_apply, directSumCongrRight_lof,
    TensorProduct.assoc_tmul, LinearEquiv.trans_apply,
    TensorProduct.directSumRight_symm_lof_tmul,
    LinearEquiv.lTensor_tmul, rightAssocEquiv_apply, rightAssocHom_lof_apply,
    rightAssocSummandHom_tmul]
  apply assocHomEquiv_lof <;> intros <;> simp

private def pentagonEquiv2 (a b c d e : TauCeti.SimpleClasses C) :
    PentagonMod2 k (simpleHomSpace C) a b c d e ≃ₗ[k]
      (e.repr ⟶ d.repr ⊗ ((c.repr ⊗ b.repr) ⊗ a.repr)) :=
  (directSumProdCurry k
      (fun y z ↦ (simpleHomSpace C y d e ⊗[k] simpleHomSpace C a z y) ⊗[k]
        simpleHomSpace C b c z)).trans
    ((directSumCongrRight fun y ↦
        (directSumCongrRight fun z ↦
            TensorProduct.assoc k (simpleHomSpace C y d e) (simpleHomSpace C a z y)
              (simpleHomSpace C b c z)).trans
          ((TensorProduct.directSumRight k k (simpleHomSpace C y d e)
              (fun z ↦ simpleHomSpace C a z y ⊗[k] simpleHomSpace C b c z)).symm.trans
            (LinearEquiv.lTensor (simpleHomSpace C y d e) (leftAssocEquiv k C a b c y)))).trans
      (assocHomEquiv k e.repr ((c.repr ⊗ b.repr) ⊗ a.repr)
        (fun X ↦ d.repr ⊗ X) (fun g ↦ d.repr ◁ g)
        (fun X ↦ MonoidalCategory.whiskerLeft_id d.repr X)
        (fun f g ↦ MonoidalCategory.whiskerLeft_comp d.repr f g)
        MonoidalPreadditive.whiskerLeft_zero
        (fun f g ↦ MonoidalPreadditive.whiskerLeft_add f g)
        (fun r f ↦ MonoidalLinear.whiskerLeft_smul d.repr r f)))

private lemma pentagonEquiv2_lof
    (a b c d e y z : TauCeti.SimpleClasses C)
    (f : simpleHomSpace C y d e) (g : simpleHomSpace C a z y) (h : simpleHomSpace C b c z) :
    pentagonEquiv2 k C a b c d e
      (DirectSum.lof k (TauCeti.SimpleClasses C × TauCeti.SimpleClasses C) _ (y, z)
        ((f ⊗ₜ[k] g) ⊗ₜ[k] h)) =
      f ≫ (d.repr ◁ (g ≫ (h ▷ a.repr))) := by
  simp only [pentagonEquiv2, LinearEquiv.trans_apply]
  rw [directSumProdCurry_lof k
      (fun y z ↦ (simpleHomSpace C y d e ⊗[k] simpleHomSpace C a z y) ⊗[k]
        simpleHomSpace C b c z),
    directSumCongrRight_lof, LinearEquiv.trans_apply, directSumCongrRight_lof,
    TensorProduct.assoc_tmul, LinearEquiv.trans_apply,
    TensorProduct.directSumRight_symm_lof_tmul,
    LinearEquiv.lTensor_tmul, leftAssocEquiv_apply, leftAssocHom_lof_apply,
    leftAssocSummandHom_tmul]
  apply assocHomEquiv_lof <;> intros <;> simp

private def pentagonEquiv3 (a b c d e : TauCeti.SimpleClasses C) :
    PentagonMod3 k (simpleHomSpace C) a b c d e ≃ₗ[k]
      (e.repr ⟶ (d.repr ⊗ (c.repr ⊗ b.repr)) ⊗ a.repr) :=
  (directSumProdCurry k
      (fun z p ↦ (simpleHomSpace C a p e ⊗[k] simpleHomSpace C z d p) ⊗[k]
        simpleHomSpace C b c z)).trans
    ((directSumCongrRight fun z ↦
        (TensorProduct.directSumLeft k k
            (fun p ↦ simpleHomSpace C a p e ⊗[k] simpleHomSpace C z d p)
            (simpleHomSpace C b c z)).symm.trans
          (LinearEquiv.rTensor (simpleHomSpace C b c z) (leftAssocEquiv k C a z d e))).trans
      (assocHomEquiv k e.repr (c.repr ⊗ b.repr)
        (fun X ↦ (d.repr ⊗ X) ⊗ a.repr) (fun g ↦ (d.repr ◁ g) ▷ a.repr)
        (fun X ↦ by
          rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight])
        (fun f g ↦ by
          rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight])
        (by
          intro X Y
          rw [MonoidalPreadditive.whiskerLeft_zero, MonoidalPreadditive.zero_whiskerRight])
        (fun f g ↦ by
          rw [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight])
        (fun r f ↦ by
          rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight])))

private lemma pentagonEquiv3_lof
    (a b c d e z p : TauCeti.SimpleClasses C)
    (f : simpleHomSpace C a p e) (g : simpleHomSpace C z d p) (h : simpleHomSpace C b c z) :
    pentagonEquiv3 k C a b c d e
      (DirectSum.lof k (TauCeti.SimpleClasses C × TauCeti.SimpleClasses C) _ (z, p)
        ((f ⊗ₜ[k] g) ⊗ₜ[k] h)) =
      (f ≫ (g ▷ a.repr)) ≫ ((d.repr ◁ h) ▷ a.repr) := by
  simp only [pentagonEquiv3, LinearEquiv.trans_apply]
  rw [directSumProdCurry_lof k
      (fun z p ↦ (simpleHomSpace C a p e ⊗[k] simpleHomSpace C z d p) ⊗[k]
        simpleHomSpace C b c z),
    directSumCongrRight_lof, LinearEquiv.trans_apply,
    directSumLeft_symm_lof_tmul_dec
      (M₁ := fun p ↦ simpleHomSpace C a p e ⊗[k] simpleHomSpace C z d p)
      (M₂ := simpleHomSpace C b c z),
    LinearEquiv.rTensor_tmul, leftAssocEquiv_apply, leftAssocHom_lof_apply,
    leftAssocSummandHom_tmul]
  apply assocHomEquiv_lof <;> intros <;> simp

private def pentagonEquiv4 (a b c d e : TauCeti.SimpleClasses C) :
    PentagonMod4 k (simpleHomSpace C) a b c d e ≃ₗ[k]
      (e.repr ⟶ ((d.repr ⊗ c.repr) ⊗ b.repr) ⊗ a.repr) :=
  (directSumProdCurry k
      (fun p q ↦ (simpleHomSpace C a p e ⊗[k] simpleHomSpace C b q p) ⊗[k]
        simpleHomSpace C c d q)).trans
    ((directSumCongrRight fun p ↦
        (directSumCongrRight fun q ↦
            TensorProduct.assoc k (simpleHomSpace C a p e) (simpleHomSpace C b q p)
              (simpleHomSpace C c d q)).trans
          ((TensorProduct.directSumRight k k (simpleHomSpace C a p e)
              (fun q ↦ simpleHomSpace C b q p ⊗[k] simpleHomSpace C c d q)).symm.trans
            (LinearEquiv.lTensor (simpleHomSpace C a p e) (leftAssocEquiv k C b c d p)))).trans
      (assocHomEquiv k e.repr ((d.repr ⊗ c.repr) ⊗ b.repr)
        (fun X ↦ X ⊗ a.repr) (fun g ↦ g ▷ a.repr)
        (fun X ↦ MonoidalCategory.id_whiskerRight X a.repr)
        (fun f g ↦ MonoidalCategory.comp_whiskerRight f g a.repr)
        MonoidalPreadditive.zero_whiskerRight
        (fun f g ↦ MonoidalPreadditive.add_whiskerRight f g)
        (fun r f ↦ MonoidalLinear.smul_whiskerRight r f a.repr)))

private def pentagonEquiv5 (a b c d e : TauCeti.SimpleClasses C) :
    PentagonMod5 k (simpleHomSpace C) a b c d e ≃ₗ[k]
      (e.repr ⟶ (d.repr ⊗ c.repr) ⊗ (b.repr ⊗ a.repr)) :=
  (directSumProdCurry k
      (fun x q ↦ (simpleHomSpace C x q e ⊗[k] simpleHomSpace C c d q) ⊗[k]
        simpleHomSpace C a b x)).trans
    ((directSumCongrRight fun x ↦
        (TensorProduct.directSumLeft k k
            (fun q ↦ simpleHomSpace C x q e ⊗[k] simpleHomSpace C c d q)
            (simpleHomSpace C a b x)).symm.trans
          (LinearEquiv.rTensor (simpleHomSpace C a b x) (leftAssocEquiv k C x c d e))).trans
      (assocHomEquiv k e.repr (b.repr ⊗ a.repr)
        (fun X ↦ (d.repr ⊗ c.repr) ⊗ X) (fun g ↦ (d.repr ⊗ c.repr) ◁ g)
        (fun X ↦ MonoidalCategory.whiskerLeft_id (d.repr ⊗ c.repr) X)
        (fun f g ↦ MonoidalCategory.whiskerLeft_comp (d.repr ⊗ c.repr) f g)
        MonoidalPreadditive.whiskerLeft_zero
        (fun f g ↦ MonoidalPreadditive.whiskerLeft_add f g)
        (fun r f ↦ MonoidalLinear.whiskerLeft_smul (d.repr ⊗ c.repr) r f)))

private lemma pentagonEquiv5_lof
    (a b c d e x q : TauCeti.SimpleClasses C)
    (f : simpleHomSpace C x q e) (g : simpleHomSpace C c d q) (h : simpleHomSpace C a b x) :
    pentagonEquiv5 k C a b c d e
      (DirectSum.lof k (TauCeti.SimpleClasses C × TauCeti.SimpleClasses C) _ (x, q)
        ((f ⊗ₜ[k] g) ⊗ₜ[k] h)) =
      (f ≫ (g ▷ x.repr)) ≫ ((d.repr ⊗ c.repr) ◁ h) := by
  simp only [pentagonEquiv5, LinearEquiv.trans_apply]
  rw [directSumProdCurry_lof k
      (fun x q ↦ (simpleHomSpace C x q e ⊗[k] simpleHomSpace C c d q) ⊗[k]
        simpleHomSpace C a b x),
    directSumCongrRight_lof, LinearEquiv.trans_apply,
    directSumLeft_symm_lof_tmul_dec
      (M₁ := fun q ↦ simpleHomSpace C x q e ⊗[k] simpleHomSpace C c d q)
      (M₂ := simpleHomSpace C a b x),
    LinearEquiv.rTensor_tmul, leftAssocEquiv_apply, leftAssocHom_lof_apply,
    leftAssocSummandHom_tmul]
  apply assocHomEquiv_lof <;> intros <;> simp

private def pentagonEquiv5Swap (a b c d e : TauCeti.SimpleClasses C) :
    PentagonMod5Swap k (simpleHomSpace C) a b c d e ≃ₗ[k]
      (e.repr ⟶ (d.repr ⊗ c.repr) ⊗ (b.repr ⊗ a.repr)) :=
  (directSumProdSwapCurry k
      (fun q x ↦ (simpleHomSpace C x q e ⊗[k] simpleHomSpace C a b x) ⊗[k]
        simpleHomSpace C c d q)).trans
    ((directSumCongrRight fun q ↦
        (TensorProduct.directSumLeft k k
            (fun x ↦ simpleHomSpace C x q e ⊗[k] simpleHomSpace C a b x)
            (simpleHomSpace C c d q)).symm.trans
          (LinearEquiv.rTensor (simpleHomSpace C c d q) (rightAssocEquiv k C a b q e))).trans
      (assocHomEquiv k e.repr (d.repr ⊗ c.repr)
        (fun X ↦ X ⊗ (b.repr ⊗ a.repr)) (fun g ↦ g ▷ (b.repr ⊗ a.repr))
        (fun X ↦ MonoidalCategory.id_whiskerRight X (b.repr ⊗ a.repr))
        (fun f g ↦ MonoidalCategory.comp_whiskerRight f g (b.repr ⊗ a.repr))
        MonoidalPreadditive.zero_whiskerRight
        (fun f g ↦ MonoidalPreadditive.add_whiskerRight f g)
        (fun r f ↦ MonoidalLinear.smul_whiskerRight r f (b.repr ⊗ a.repr))))

private lemma pentagonEquiv5Swap_lof
    (a b c d e x q : TauCeti.SimpleClasses C)
    (f : simpleHomSpace C x q e) (h : simpleHomSpace C a b x) (g : simpleHomSpace C c d q) :
    pentagonEquiv5Swap k C a b c d e
      (DirectSum.lof k (TauCeti.SimpleClasses C × TauCeti.SimpleClasses C) _ (x, q)
        ((f ⊗ₜ[k] h) ⊗ₜ[k] g)) =
      (f ≫ (q.repr ◁ h)) ≫ (g ▷ (b.repr ⊗ a.repr)) := by
  simp only [pentagonEquiv5Swap, LinearEquiv.trans_apply]
  rw [directSumProdSwapCurry_lof k
      (fun q x ↦ (simpleHomSpace C x q e ⊗[k] simpleHomSpace C a b x) ⊗[k]
        simpleHomSpace C c d q),
    directSumCongrRight_lof, LinearEquiv.trans_apply,
    directSumLeft_symm_lof_tmul_dec
      (M₁ := fun x ↦ simpleHomSpace C x q e ⊗[k] simpleHomSpace C a b x)
      (M₂ := simpleHomSpace C c d q),
    LinearEquiv.rTensor_tmul, rightAssocEquiv_apply, rightAssocHom_lof_apply,
    rightAssocSummandHom_tmul]
  apply assocHomEquiv_lof <;> intros <;> simp

private lemma pentagonStep12_comm (a b c d e : TauCeti.SimpleClasses C)
    (α : PentagonMod1 k (simpleHomSpace C) a b c d e) :
    pentagonEquiv2 k C a b c d e (pentagonStep12 (modularFlipFamily k C) a b c d e α) =
      pentagonEquiv1 k C a b c d e α ≫ (d.repr ◁ (α_ c.repr b.repr a.repr).inv) := by
  suffices h : (pentagonEquiv2 k C a b c d e).toLinearMap ∘ₗ
      pentagonStep12 (modularFlipFamily k C) a b c d e =
    { toFun := fun φ ↦ φ ≫ (d.repr ◁ (α_ c.repr b.repr a.repr).inv)
      map_add' := fun φ₁ φ₂ ↦ Preadditive.add_comp _ _ _ φ₁ φ₂ _
      map_smul' := fun r φ ↦ by rw [Linear.smul_comp, RingHom.id_apply] } ∘ₗ
      (pentagonEquiv1 k C a b c d e).toLinearMap from DFunLike.congr_fun h α
  refine pentagonMod_linearMap_ext fun x y
      (f : simpleHomSpace C y d e) (g : simpleHomSpace C x c y) (h : simpleHomSpace C a b x) ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [pentagonEquiv1_lof]
  have h12 : pentagonStep12 (modularFlipFamily k C) a b c d e
        (DirectSum.lof k (TauCeti.SimpleClasses C × TauCeti.SimpleClasses C) _ (x, y)
          ((f ⊗ₜ[k] g) ⊗ₜ[k] h)) =
      (pentagonEquiv2 k C a b c d e).symm
        (f ≫ (d.repr ◁ ((g ≫ (c.repr ◁ h)) ≫ (α_ c.repr b.repr a.repr).inv))) := by
    apply (pentagonEquiv2 k C a b c d e).injective
    rw [LinearEquiv.apply_symm_apply, pentagonStep12_eq, pentagonEquiv2,
      LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      directSumProdSwapCurry_lof k (fun y x ↦
        (simpleHomSpace C y d e ⊗[k] simpleHomSpace C x c y) ⊗[k] simpleHomSpace C a b x),
      DirectSum.lmap_lof]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        DirectSum.lmap_lof, TensorProduct.assoc_tmul]
      rw [TensorProduct.directSumRight_symm_lof_tmul, LinearMap.lTensor_tmul, modularFlipFamily_def,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, rightAssocEquiv_apply, rightAssocHom_lof_apply,
        rightAssocSummandHom_tmul, postcompAssociatorInv_apply, LinearEquiv.apply_symm_apply,
        directSumCongrRight_lof, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        directSumCongrRight_lmap_assoc_cancel, directSumRight_symm_directSumRight_dec k,
        LinearEquiv.lTensor_tmul, LinearEquiv.apply_symm_apply]
      apply assocHomEquiv_lof <;> intros <;> simp
  rw [h12, LinearEquiv.apply_symm_apply, MonoidalCategory.whiskerLeft_comp, Category.assoc]

private lemma pentagonStep23_comm (a b c d e : TauCeti.SimpleClasses C)
    (β : PentagonMod2 k (simpleHomSpace C) a b c d e) :
    pentagonEquiv3 k C a b c d e (pentagonStep23 (modularFlipFamily k C) a b c d e β) =
      pentagonEquiv2 k C a b c d e β ≫ (α_ d.repr (c.repr ⊗ b.repr) a.repr).inv := by
  suffices h : (pentagonEquiv3 k C a b c d e).toLinearMap ∘ₗ
      pentagonStep23 (modularFlipFamily k C) a b c d e =
    { toFun := fun φ ↦ φ ≫ (α_ d.repr (c.repr ⊗ b.repr) a.repr).inv
      map_add' := fun φ₁ φ₂ ↦ Preadditive.add_comp _ _ _ φ₁ φ₂ _
      map_smul' := fun r φ ↦ by rw [Linear.smul_comp, RingHom.id_apply] } ∘ₗ
      (pentagonEquiv2 k C a b c d e).toLinearMap from DFunLike.congr_fun h β
  refine pentagonMod_linearMap_ext fun y z
      (f : simpleHomSpace C y d e) (g : simpleHomSpace C a z y) (h : simpleHomSpace C b c z) ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [pentagonEquiv2_lof]
  have h23 : pentagonStep23 (modularFlipFamily k C) a b c d e
        (DirectSum.lof k (TauCeti.SimpleClasses C × TauCeti.SimpleClasses C) _ (y, z)
          ((f ⊗ₜ[k] g) ⊗ₜ[k] h)) =
      (pentagonEquiv3 k C a b c d e).symm
        (((f ≫ (d.repr ◁ g)) ≫ (α_ d.repr z.repr a.repr).inv) ≫ ((d.repr ◁ h) ▷ a.repr)) := by
    apply (pentagonEquiv3 k C a b c d e).injective
    rw [LinearEquiv.apply_symm_apply, pentagonStep23_eq, pentagonEquiv3,
      LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      directSumProdSwapCurry_lof k (fun z y ↦
        (simpleHomSpace C y d e ⊗[k] simpleHomSpace C a z y) ⊗[k] simpleHomSpace C b c z),
      DirectSum.lmap_lof]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [directSumLeft_symm_lof_tmul_dec
          (M₁ := fun y ↦ simpleHomSpace C y d e ⊗[k] simpleHomSpace C a z y)
          (M₂ := simpleHomSpace C b c z),
        LinearMap.rTensor_tmul, modularFlipFamily_def, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, rightAssocEquiv_apply,
        rightAssocHom_lof_apply, rightAssocSummandHom_tmul, postcompAssociatorInv_apply,
        LinearEquiv.apply_symm_apply, directSumCongrRight_lof, LinearEquiv.trans_apply,
        directSumLeft_symm_directSumLeft_dec k, LinearEquiv.rTensor_tmul,
        LinearEquiv.apply_symm_apply]
      apply assocHomEquiv_lof <;> intros <;> simp
  rw [h23, LinearEquiv.apply_symm_apply, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, MonoidalCategory.associator_inv_naturality_middle]

private lemma pentagonStep34_comm (a b c d e : TauCeti.SimpleClasses C)
    (γ : PentagonMod3 k (simpleHomSpace C) a b c d e) :
    pentagonEquiv4 k C a b c d e (pentagonStep34 (modularFlipFamily k C) a b c d e γ) =
      pentagonEquiv3 k C a b c d e γ ≫ ((α_ d.repr c.repr b.repr).inv ▷ a.repr) := by
  suffices h : (pentagonEquiv4 k C a b c d e).toLinearMap ∘ₗ
      pentagonStep34 (modularFlipFamily k C) a b c d e =
    { toFun := fun φ ↦ φ ≫ ((α_ d.repr c.repr b.repr).inv ▷ a.repr)
      map_add' := fun φ₁ φ₂ ↦ Preadditive.add_comp _ _ _ φ₁ φ₂ _
      map_smul' := fun r φ ↦ by rw [Linear.smul_comp, RingHom.id_apply] } ∘ₗ
      (pentagonEquiv3 k C a b c d e).toLinearMap from DFunLike.congr_fun h γ
  refine pentagonMod_linearMap_ext fun z p
      (f : simpleHomSpace C a p e) (g : simpleHomSpace C z d p) (h : simpleHomSpace C b c z) ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [pentagonEquiv3_lof]
  have h34 : pentagonStep34 (modularFlipFamily k C) a b c d e
        (DirectSum.lof k (TauCeti.SimpleClasses C × TauCeti.SimpleClasses C) _ (z, p)
          ((f ⊗ₜ[k] g) ⊗ₜ[k] h)) =
      (pentagonEquiv4 k C a b c d e).symm
        (f ≫ (((g ≫ (d.repr ◁ h)) ≫ (α_ d.repr c.repr b.repr).inv) ▷ a.repr)) := by
    apply (pentagonEquiv4 k C a b c d e).injective
    rw [LinearEquiv.apply_symm_apply, pentagonStep34_eq, pentagonEquiv4,
      LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      directSumProdSwapCurry_lof k (fun p z ↦
        (simpleHomSpace C a p e ⊗[k] simpleHomSpace C z d p) ⊗[k] simpleHomSpace C b c z),
      DirectSum.lmap_lof]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        DirectSum.lmap_lof, TensorProduct.assoc_tmul]
      rw [TensorProduct.directSumRight_symm_lof_tmul, LinearMap.lTensor_tmul, modularFlipFamily_def,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, rightAssocEquiv_apply, rightAssocHom_lof_apply,
        rightAssocSummandHom_tmul, postcompAssociatorInv_apply, LinearEquiv.apply_symm_apply,
        directSumCongrRight_lof, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        directSumCongrRight_lmap_assoc_cancel, directSumRight_symm_directSumRight_dec k,
        LinearEquiv.lTensor_tmul, LinearEquiv.apply_symm_apply]
      apply assocHomEquiv_lof <;> intros <;> simp
  rw [h34, LinearEquiv.apply_symm_apply, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]

private lemma pentagonStep15_comm (a b c d e : TauCeti.SimpleClasses C)
    (α : PentagonMod1 k (simpleHomSpace C) a b c d e) :
    pentagonEquiv5 k C a b c d e (pentagonStep15 (modularFlipFamily k C) a b c d e α) =
      pentagonEquiv1 k C a b c d e α ≫ (α_ d.repr c.repr (b.repr ⊗ a.repr)).inv := by
  suffices h : (pentagonEquiv5 k C a b c d e).toLinearMap ∘ₗ
      pentagonStep15 (modularFlipFamily k C) a b c d e =
    { toFun := fun φ ↦ φ ≫ (α_ d.repr c.repr (b.repr ⊗ a.repr)).inv
      map_add' := fun φ₁ φ₂ ↦ Preadditive.add_comp _ _ _ φ₁ φ₂ _
      map_smul' := fun r φ ↦ by rw [Linear.smul_comp, RingHom.id_apply] } ∘ₗ
      (pentagonEquiv1 k C a b c d e).toLinearMap from DFunLike.congr_fun h α
  refine pentagonMod_linearMap_ext fun x y
      (f : simpleHomSpace C y d e) (g : simpleHomSpace C x c y) (h : simpleHomSpace C a b x) ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [pentagonEquiv1_lof]
  have h15 : pentagonStep15 (modularFlipFamily k C) a b c d e
        (DirectSum.lof k (TauCeti.SimpleClasses C × TauCeti.SimpleClasses C) _ (x, y)
          ((f ⊗ₜ[k] g) ⊗ₜ[k] h)) =
      (pentagonEquiv5 k C a b c d e).symm
        (((f ≫ (d.repr ◁ g)) ≫ (α_ d.repr c.repr x.repr).inv) ≫ ((d.repr ⊗ c.repr) ◁ h)) := by
    apply (pentagonEquiv5 k C a b c d e).injective
    rw [LinearEquiv.apply_symm_apply, pentagonStep15_eq, pentagonEquiv5,
      LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      directSumProdCurry_lof k (fun x y ↦
        (simpleHomSpace C y d e ⊗[k] simpleHomSpace C x c y) ⊗[k] simpleHomSpace C a b x),
      DirectSum.lmap_lof]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [directSumLeft_symm_lof_tmul_dec
          (M₁ := fun y ↦ simpleHomSpace C y d e ⊗[k] simpleHomSpace C x c y)
          (M₂ := simpleHomSpace C a b x),
        LinearMap.rTensor_tmul, modularFlipFamily_def, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, rightAssocEquiv_apply,
        rightAssocHom_lof_apply, rightAssocSummandHom_tmul, postcompAssociatorInv_apply,
        LinearEquiv.apply_symm_apply, directSumCongrRight_lof, LinearEquiv.trans_apply,
        directSumLeft_symm_directSumLeft_dec k, LinearEquiv.rTensor_tmul,
        LinearEquiv.apply_symm_apply]
      apply assocHomEquiv_lof <;> intros <;> simp
  rw [h15, LinearEquiv.apply_symm_apply, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, MonoidalCategory.associator_inv_naturality_right]

private lemma pentagonSwap23_comm (a b c d e : TauCeti.SimpleClasses C)
    (δ : PentagonMod5 k (simpleHomSpace C) a b c d e) :
    pentagonEquiv5Swap k C a b c d e
      (pentagonSwap23 k (simpleHomSpace C) a b c d e δ) =
      pentagonEquiv5 k C a b c d e δ := by
  suffices h :
      (pentagonEquiv5Swap k C a b c d e).toLinearMap ∘ₗ
        pentagonSwap23 k (simpleHomSpace C) a b c d e =
      (pentagonEquiv5 k C a b c d e).toLinearMap from
    DFunLike.congr_fun h δ
  refine pentagonMod_linearMap_ext fun x q
      (f : simpleHomSpace C x q e) (g : simpleHomSpace C c d q) (h : simpleHomSpace C a b x) ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, pentagonSwap23_def,
    DirectSum.lmap_lof, swap23_tmul]
  rw [pentagonEquiv5Swap_lof, pentagonEquiv5_lof]
  simp only [Category.assoc, MonoidalCategory.whisker_exchange]

private lemma pentagonStep54_inner (a b c d e q : TauCeti.SimpleClasses C)
    (g : simpleHomSpace C c d q) (w : SquareRight k (simpleHomSpace C) a b q e) :
    pentagonEquiv4 k C a b c d e
      ((directSumProdSwapCurry k (fun q p ↦
          (simpleHomSpace C a p e ⊗[k] simpleHomSpace C b q p) ⊗[k] simpleHomSpace C c d q)).symm
        (DirectSum.lof k (TauCeti.SimpleClasses C) _ q (TensorProduct.directSumLeft k k
          (fun p ↦ simpleHomSpace C a p e ⊗[k] simpleHomSpace C b q p)
          (simpleHomSpace C c d q) (w ⊗ₜ[k] g)))) =
    leftAssocEquiv k C a b q e w ≫ ((g ▷ b.repr) ▷ a.repr) := by
  suffices h : ((pentagonEquiv4 k C a b c d e).toLinearMap ∘ₗ
      (directSumProdSwapCurry k (fun q p ↦
        (simpleHomSpace C a p e ⊗[k] simpleHomSpace C b q p) ⊗[k]
          simpleHomSpace C c d q)).symm.toLinearMap ∘ₗ
      (DirectSum.lof k (TauCeti.SimpleClasses C) _ q) ∘ₗ
      (TensorProduct.directSumLeft k k (fun p ↦ simpleHomSpace C a p e ⊗[k] simpleHomSpace C b q p)
        (simpleHomSpace C c d q)).toLinearMap ∘ₗ
      (TensorProduct.mk k (SquareRight k (simpleHomSpace C) a b q e)
        (simpleHomSpace C c d q)).flip g) =
    ({ toFun := fun w ↦ leftAssocEquiv k C a b q e w ≫ ((g ▷ b.repr) ▷ a.repr)
       map_add' := fun w₁ w₂ ↦ by rw [map_add, Preadditive.add_comp]
       map_smul' := fun r w ↦ by rw [map_smul, Linear.smul_comp, RingHom.id_apply] } :
      SquareRight k (simpleHomSpace C) a b q e →ₗ[k]
        (e.repr ⟶ ((d.repr ⊗ c.repr) ⊗ b.repr) ⊗ a.repr)) from DFunLike.congr_fun h w
  refine DirectSum.linearMap_ext k fun p ↦ TensorProduct.ext' fun u v ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.flip_apply,
    TensorProduct.mk_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [leftAssocEquiv_apply, leftAssocHom_lof_apply, leftAssocSummandHom_tmul,
    directSumLeft_lof_tmul_dec (M₁ := fun p ↦ simpleHomSpace C a p e ⊗[k] simpleHomSpace C b q p)
      (M₂ := simpleHomSpace C c d q),
    directSumProdSwapCurry_symm_lof k (fun q p ↦
      (simpleHomSpace C a p e ⊗[k] simpleHomSpace C b q p) ⊗[k] simpleHomSpace C c d q),
    pentagonEquiv4, LinearEquiv.trans_apply, directSumProdCurry_lof k (fun p q ↦
      (simpleHomSpace C a p e ⊗[k] simpleHomSpace C b q p) ⊗[k] simpleHomSpace C c d q),
    LinearEquiv.trans_apply, directSumCongrRight_lof, LinearEquiv.trans_apply,
    directSumCongrRight_lof, TensorProduct.assoc_tmul, LinearEquiv.trans_apply,
    TensorProduct.directSumRight_symm_lof_tmul, LinearEquiv.lTensor_tmul, leftAssocEquiv_apply,
    leftAssocHom_lof_apply, leftAssocSummandHom_tmul]
  · refine (assocHomEquiv_lof k _ _ _ _ ?_ ?_ ?_ ?_ ?_ _ _ _).trans ?_
    · intros; simp
    · intros; simp
    · intros; simp
    · intros; simp
    · rw [MonoidalCategory.comp_whiskerRight, Category.assoc]
  · infer_instance

private lemma pentagonStep54_comm (a b c d e : TauCeti.SimpleClasses C)
    (η : PentagonMod5Swap k (simpleHomSpace C) a b c d e) :
    pentagonEquiv4 k C a b c d e (pentagonStep54 (modularFlipFamily k C) a b c d e η) =
      pentagonEquiv5Swap k C a b c d e η ≫ (α_ (d.repr ⊗ c.repr) b.repr a.repr).inv := by
  suffices h : (pentagonEquiv4 k C a b c d e).toLinearMap ∘ₗ
      pentagonStep54 (modularFlipFamily k C) a b c d e =
    { toFun := fun φ ↦ φ ≫ (α_ (d.repr ⊗ c.repr) b.repr a.repr).inv
      map_add' := fun φ₁ φ₂ ↦ Preadditive.add_comp _ _ _ φ₁ φ₂ _
      map_smul' := fun r φ ↦ by rw [Linear.smul_comp, RingHom.id_apply] } ∘ₗ
      (pentagonEquiv5Swap k C a b c d e).toLinearMap from DFunLike.congr_fun h η
  refine pentagonMod_linearMap_ext fun x q
      (f : simpleHomSpace C x q e) (h : simpleHomSpace C a b x) (g : simpleHomSpace C c d q) ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [pentagonEquiv5Swap_lof]
  have h54 : pentagonStep54 (modularFlipFamily k C) a b c d e
        (DirectSum.lof k (TauCeti.SimpleClasses C × TauCeti.SimpleClasses C) _ (x, q)
          ((f ⊗ₜ[k] h) ⊗ₜ[k] g)) =
      (pentagonEquiv4 k C a b c d e).symm
        (((f ≫ (q.repr ◁ h)) ≫ (α_ q.repr b.repr a.repr).inv) ≫ ((g ▷ b.repr) ▷ a.repr)) := by
    apply (pentagonEquiv4 k C a b c d e).injective
    rw [LinearEquiv.apply_symm_apply, pentagonStep54_eq, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      directSumProdSwapCurry_lof k (fun q x ↦
        (simpleHomSpace C x q e ⊗[k] simpleHomSpace C a b x) ⊗[k] simpleHomSpace C c d q),
      DirectSum.lmap_lof]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [directSumLeft_symm_lof_tmul_dec
          (M₁ := fun x ↦ simpleHomSpace C x q e ⊗[k] simpleHomSpace C a b x)
          (M₂ := simpleHomSpace C c d q),
        LinearMap.rTensor_tmul, modularFlipFamily_def, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, rightAssocEquiv_apply,
        rightAssocHom_lof_apply, rightAssocSummandHom_tmul, postcompAssociatorInv_apply]
      calc
        _ = leftAssocEquiv k C a b q e ((leftAssocEquiv k C a b q e).symm
              ((f ≫ (q.repr ◁ h)) ≫ (α_ q.repr b.repr a.repr).inv)) ≫ ((g ▷ b.repr) ▷ a.repr) := by
            convert pentagonStep54_inner k C a b c d e q g
              ((leftAssocEquiv k C a b q e).symm
                ((f ≫ (q.repr ◁ h)) ≫ (α_ q.repr b.repr a.repr).inv))
        _ = _ := by rw [LinearEquiv.apply_symm_apply]
  rw [h54, LinearEquiv.apply_symm_apply]
  simp only [Category.assoc, MonoidalCategory.associator_inv_naturality_left]

end PentagonIdentifications

/-- **Solution of the pentagon relation from a finite semisimple monoidal category**: over an
algebraically closed field `k`, the diagonal-flip family `modularFlipFamily k C` satisfies
`IsPentagonSolution`, deduced from Mac Lane's pentagon coherence identity. -/
theorem isPentagonSolution_modularFlipFamily (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] :
    IsPentagonSolution (modularFlipFamily k C) := by
  classical
  intro a b c d e
  refine LinearMap.ext fun α ↦ (pentagonEquiv4 k C a b c d e).injective ?_
  simp only [LinearMap.comp_apply]
  rw [pentagonStep34_comm, pentagonStep23_comm, pentagonStep12_comm,
    pentagonStep54_comm, pentagonSwap23_comm, pentagonStep15_comm]
  simp only [Category.assoc,
    MonoidalCategory.pentagon_inv (W := d.repr) (X := c.repr) (Y := b.repr) (Z := a.repr)]

/-- Whenever the monoidal unit `𝟙_ C` is simple, the categorical diagonal-flip family
`modularFlipFamily k C` is non-zero (witnessed on the unit fusion channel `V_{1,1}^1`). -/
theorem modularFlipFamily_ne_zero (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [Simple (𝟙_ C)] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] :
    modularFlipFamily k C ≠ 0 := by
  intro h0
  let u : TauCeti.SimpleClasses C := TauCeti.SimpleClasses.classOf (𝟙_ C)
  let eu : u.repr ≅ 𝟙_ C := TauCeti.SimpleClasses.classOfReprIso (𝟙_ C)
  let η : simpleHomSpace C u u u := eu.hom ≫ (λ_ (𝟙_ C)).inv ≫ (eu.inv ⊗ₘ eu.inv)
  let η_inv : u.repr ⊗ u.repr ⟶ u.repr := (eu.hom ⊗ₘ eu.hom) ≫ (λ_ (𝟙_ C)).hom ≫ eu.inv
  have hη : η ≫ η_inv = 𝟙 u.repr := by
    dsimp only [η, η_inv]
    rw [Category.assoc, Category.assoc, ← Category.assoc (eu.inv ⊗ₘ eu.inv),
      MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id, tensorHom_id,
      id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  have hzero := DFunLike.congr_fun
    (congr_fun (congr_fun (congr_fun (congr_fun h0 u) u) u) u)
    (squareLeftIn k (simpleHomSpace C) u u u u u (η ⊗ₜ[k] η))
  have hleft := congr_arg (leftAssocEquiv k C u u u u) hzero
  have h1 := leftAssocEquiv_apply k C u u u u
    (modularFlipFamily k C u u u u (squareLeftIn k (simpleHomSpace C) u u u u u (η ⊗ₜ[k] η)))
  have h2 := leftAssocHom_modularFlipFamily k C u u u u
    (squareLeftIn k (simpleHomSpace C) u u u u u (η ⊗ₜ[k] η))
  have h3 := rightAssocHom_squareLeftIn k C u u u u u (η ⊗ₜ[k] η)
  have h4 := rightAssocSummandHom_tmul k C u u u u u η η
  rw [h1, h2, h3, h4, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply,
    LinearMap.zero_apply, map_zero] at hleft
  have hid : 𝟙 u.repr = 0 := by
    calc 𝟙 u.repr
        = η ≫ η_inv := hη.symm
      _ = η ≫ (𝟙 (u.repr ⊗ u.repr) ≫ η_inv) := by rw [Category.id_comp]
      _ = η ≫ ((u.repr ◁ (η ≫ η_inv)) ≫ η_inv) := by rw [hη, whiskerLeft_id]
      _ = ((η ≫ (u.repr ◁ η)) ≫ (α_ u.repr u.repr u.repr).inv) ≫
            ((α_ u.repr u.repr u.repr).hom ≫ (u.repr ◁ η_inv) ≫ η_inv) := by
          simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
      _ = 0 := by rw [hleft, zero_comp]
  exact CategoryTheory.id_ne_zero u.repr hid

end ModularFlip

/-! ### Non-vacuity witness on the modular tensor category `Sl2TL 2` -/

section NonVacuity

open scoped PaperLib.CategoryTheory.MonoidalQuotient

private theorem sl2TL_finiteDimensional_hom (k : ℕ) (hk : 1 ≤ k) :
    ∀ X Y : CategoryTheory.Sl2TL k, FiniteDimensional ℂ (X ⟶ Y) := by
  intro X Y
  let _ := CategoryTheory.sl2Abelian k hk
  let _ := CategoryTheory.sl2FiniteSemisimple k hk
  obtain ⟨ι, hι, f, hf, hbf, ⟨eX⟩⟩ := TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples X
  obtain ⟨κ, hκ, g, hg, hbg, ⟨eY⟩⟩ := TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples Y
  have hsimple : ∀ (S T : CategoryTheory.Sl2TL k) [Simple S] [Simple T],
      FiniteDimensional ℂ (S ⟶ T) := by
    intro S T _ _
    by_cases hst : Nonempty (S ≅ T)
    · obtain ⟨iso⟩ := hst
      let _ := CategoryTheory.sl2FinDimEnd k hk S
      exact ({ toFun := fun φ ↦ φ ≫ iso.hom
               invFun := fun ψ ↦ ψ ≫ iso.inv
               map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
               map_smul' := fun _ _ ↦ Linear.smul_comp _ _ _ _ _ _
               left_inv := fun φ ↦ by simp
               right_inv := fun ψ ↦ by simp } : (S ⟶ S) ≃ₗ[ℂ] (S ⟶ T)).finiteDimensional
    · have hsub : Subsingleton (S ⟶ T) := subsingleton_of_forall_eq 0 fun φ ↦ by
        by_contra hφ
        have := isIso_of_hom_simple hφ
        exact hst ⟨asIso φ⟩
      exact ({ toFun := fun _ ↦ 0
               invFun := fun _ ↦ 0
               map_add' := fun _ _ ↦ by simp
               map_smul' := fun _ _ ↦ by simp
               left_inv := fun _ ↦ Subsingleton.elim _ _
               right_inv := fun _ ↦ Subsingleton.elim _ _ } :
        (S ⟶ T) ≃ₗ[ℂ] (Fin 0 → ℂ)).symm.finiteDimensional
  exact ({ toFun := fun φ (p : ι × κ) ↦ biproduct.ι f p.1 ≫ eX.inv ≫ φ ≫ eY.hom ≫ biproduct.π g p.2
           invFun := fun ψ ↦
             eX.hom ≫ biproduct.desc (fun i ↦ biproduct.lift (fun j ↦ ψ (i, j))) ≫ eY.inv
           map_add' := fun φ₁ φ₂ ↦ by
             funext ⟨i, j⟩
             simp only [Preadditive.add_comp, Preadditive.comp_add, Pi.add_apply]
           map_smul' := fun r φ ↦ by
             funext ⟨i, j⟩
             simp only [Linear.smul_comp, Linear.comp_smul, Pi.smul_apply, RingHom.id_apply]
           left_inv := fun φ ↦ by
             dsimp only
             rw [← Iso.eq_inv_comp, Iso.comp_inv_eq]
             apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
             simp only [biproduct.ι_desc_assoc, biproduct.lift_π, Category.assoc]
           right_inv := fun ψ ↦ by
             funext ⟨i, j⟩; dsimp only
             simp only [Category.assoc, Iso.inv_hom_id_assoc]
             rw [← Category.assoc, biproduct.ι_desc, biproduct.lift_π] } :
    (X ⟶ Y) ≃ₗ[ℂ] (∀ p : ι × κ, f p.1 ⟶ g p.2)).symm.finiteDimensional

private theorem sl2TL_isPentagonSolution_nonvacuous :
    let _ := CategoryTheory.sl2Abelian 2 (Nat.le_succ 1)
    let _ := CategoryTheory.sl2FiniteSemisimple 2 (Nat.le_succ 1)
    let _ := CategoryTheory.sl2Balanced 2
    let _ := CategoryTheory.sl2Ribbon 2 (Nat.le_succ 1)
    let _ := CategoryTheory.sl2SimpleUnit 2 (Nat.le_succ 1)
    let _ := CategoryTheory.sl2FinDimUnit 2 (Nat.le_succ 1)
    let _ : Fintype (TauCeti.SimpleClasses (CategoryTheory.Sl2TL 2)) :=
      Fintype.ofEquiv _ (CategoryTheory.jwSimpleEquiv 2 (Nat.le_succ 1))
    ∃ (_ : ∀ X Y : CategoryTheory.Sl2TL 2, FiniteDimensional ℂ (X ⟶ Y)),
      CategoryTheory.IsModularCategory ℂ (CategoryTheory.Sl2TL 2) ∧
        IsPentagonSolution (modularFlipFamily ℂ (CategoryTheory.Sl2TL 2)) ∧
        modularFlipFamily ℂ (CategoryTheory.Sl2TL 2) ≠ 0 := by
  let _ := CategoryTheory.sl2Abelian 2 (Nat.le_succ 1)
  let _ := CategoryTheory.sl2FiniteSemisimple 2 (Nat.le_succ 1)
  let _ := CategoryTheory.sl2Balanced 2
  let _ := CategoryTheory.sl2Ribbon 2 (Nat.le_succ 1)
  let _ := CategoryTheory.sl2SimpleUnit 2 (Nat.le_succ 1)
  let _ := CategoryTheory.sl2FinDimUnit 2 (Nat.le_succ 1)
  let _ : Fintype (TauCeti.SimpleClasses (CategoryTheory.Sl2TL 2)) :=
    Fintype.ofEquiv _ (CategoryTheory.jwSimpleEquiv 2 (Nat.le_succ 1))
  let _ := sl2TL_finiteDimensional_hom 2 (Nat.le_succ 1)
  have hmod : CategoryTheory.IsModularCategory ℂ (CategoryTheory.Sl2TL 2) :=
    CategoryTheory.isModularCategory_of_isModularRealization
      (CategoryTheory.isModularRealization_sl2TL 2 (Nat.le_succ 1))
  exact ⟨sl2TL_finiteDimensional_hom 2 (Nat.le_succ 1), hmod,
    isPentagonSolution_modularFlipFamily ℂ (CategoryTheory.Sl2TL 2),
    modularFlipFamily_ne_zero ℂ (CategoryTheory.Sl2TL 2)⟩

end NonVacuity

end Papers.arxiv_2402_16682
