module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Graves, "Pirashvili--Richter-type
   theorems for the reflexive and dihedral homology theories", arXiv:2401.12884,
   https://arxiv.org/abs/2401.12884, DOI: https://doi.org/10.5802/crmath.698. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12884.GroupsAndGroupoids
public import PaperLib.AlgebraicTopology.SimplexCategory.CrossedSimplicial

/-!
# Involutive Non-Commutative Sets and Exact Decompositions (Sections 2.3, 3.2, 7, 8)

This module formalizes:
* Functor homology theories `reflexiveHomology` (`HR_⋆`), `dihedralHomology` (`HD_⋆`), and
  `hyperoctahedralHomology` (`HO_⋆`) (Section 2.3).
* The `C₂`-action `c2FiberAct` on finite totally-ordered `C₂`-sets and the subcategory
  `BasedInvolutiveNonCommSetCat` (`IΓ(as)`) of `InvolutiveNonCommSetCat` (`IF(as)`) (Section 3.2).
* The faithful dihedral inclusion `dihedralToIFas : ΔD ⥤ IF(as)` and contravariant Dunn-oriented
  inclusion `dihedralOpToIFas : ΔDᵒᵖ ⥤ IF(as)`, together with the decompositions
  `ifasDihedralFactorization` (`IF(as) = ΔD ∘ H⁺`) and `ifasDihedralOpFactorization`
  (`IF(as) = ΔDᵒᵖ ∘ H⁺`) (Section 7).
* The faithful reflexive inclusion `reflexiveOpToBasedIFas : ΔRᵒᵖ ⥤ IΓ(as)` (Lemma 8.1) and the
  exact category factorization `igammaFactorization` (`IΓ(as) = ΔRᵒᵖ ∘ H⁺`, Lemma 8.2).
-/

public section

namespace Papers.arxiv_2401_12884

open CategoryTheory Opposite Simplicial PaperLib PaperLib.CategoryTheory

/-! ### 1. Reflexive, Dihedral, and Hyperoctahedral Functor Homology (Section 2.3) -/

section HomologyDefinitions

universe r w

open scoped CategoryTheory.FunctorHomology in
/-- **Reflexive homology** of a functor `F : ΔRᵒᵖ ⥤ Mod_k`: `HR_n(F) = Tor_n^{ΔRᵒᵖ}(k*, F)`. -/
@[expose] noncomputable def reflexiveHomology (k : Type w) [CommRing k] [Small.{r} k]
    (n : ℕ) (F : FunctorHomology.CMod.{r} ReflexiveCategoryᵒᵖ k) : ModuleCat.{r} k :=
  (FunctorHomology.functorTor.{r} ReflexiveCategoryᵒᵖ k n
    (FunctorHomology.constFunctor.{r} ReflexiveCategoryᵒᵖ k)).obj F

open scoped CategoryTheory.FunctorHomology in
/-- **Dihedral homology** of a functor `F : ΔDᵒᵖ ⥤ Mod_k`: `HD_n(F) = Tor_n^{ΔDᵒᵖ}(k*, F)`. -/
@[expose] noncomputable def dihedralHomology (k : Type w) [CommRing k] [Small.{r} k]
    (n : ℕ) (F : FunctorHomology.CMod.{r} DihedralCategoryᵒᵖ k) : ModuleCat.{r} k :=
  (FunctorHomology.functorTor.{r} DihedralCategoryᵒᵖ k n
    (FunctorHomology.constFunctor.{r} DihedralCategoryᵒᵖ k)).obj F

open scoped CategoryTheory.FunctorHomology in
/-- **Hyperoctahedral homology** of a functor `F : ΔH ⥤ Mod_k`: `HO_n(F) = Tor_n^{ΔH}(k*, F)`. -/
@[expose] noncomputable def hyperoctahedralHomology (k : Type w) [CommRing k] [Small.{r} k]
    (n : ℕ) (F : FunctorHomology.CMod.{r} HyperoctahedralCategory k) : ModuleCat.{r} k :=
  (FunctorHomology.functorTor.{r} HyperoctahedralCategory k n
    (FunctorHomology.constFunctor.{r} HyperoctahedralCategory k)).obj F

end HomologyDefinitions

/-! ### 2. `C₂`-Action on Fibers and Based Involutive Non-Commutative Sets `IΓ(as)` (Sec. 3.2) -/

/-- The `C₂`-action on finite totally-ordered `C₂`-labeled lists: `false` acts
trivially and `true` reverses the order and flips every `C₂`-label. -/
@[expose] def c2FiberAct {α : Type*} (t : Bool) (l : List (α × Bool)) : List (α × Bool) :=
  if t then l.reverse.map (fun p => (p.1, !p.2)) else l

@[simp] theorem c2FiberAct_false {α : Type*} (l : List (α × Bool)) : c2FiberAct false l = l := rfl
@[simp] theorem c2FiberAct_true {α : Type*} (l : List (α × Bool)) :
    c2FiberAct true l = l.reverse.map (fun p => (p.1, !p.2)) := rfl

/-- Ordered `C₂`-labeled fiber list `f⁻¹(i)` for `f : X ⟶ Y` in `IF(as)`. -/
@[expose] noncomputable def fiberLabeledList {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y)
    (i : Fin (Y.len + 1)) : List (Fin (X.len + 1) × Bool) :=
  (InvolutiveNonCommSetCat.fiberList f i).map fun j => (j, f.sign j)

theorem fiberLabeledList_def {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y)
    (i : Fin (Y.len + 1)) :
    fiberLabeledList f i = (InvolutiveNonCommSetCat.fiberList f i).map fun j => (j, f.sign j) :=
  rfl

theorem fiberLabeledList_comp {X Y Z : InvolutiveNonCommSetCat} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : Fin (Z.len + 1)) :
    fiberLabeledList (f ≫ g) i =
      (fiberLabeledList g i).flatMap fun p => c2FiberAct p.2 (fiberLabeledList f p.1) := by
  dsimp only [fiberLabeledList]
  rw [InvolutiveNonCommSetCat.fiberList_comp, List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun x hx => ?_
  have hmem : g.toFun x = i := (InvolutiveNonCommSetCat.mem_fiberList_iff g i x).mp hx
  cases hs : g.sign x
  · simp only [Bool.false_eq_true, ↓reduceIte, c2FiberAct_false]
    refine List.map_congr_left fun j hj => ?_
    have hfx : f.toFun j = x := (InvolutiveNonCommSetCat.mem_fiberList_iff f x j).mp hj
    simp [InvolutiveNonCommSetCat.comp_sign, hfx, hs]
  · simp only [↓reduceIte, c2FiberAct_true, List.map_reverse, List.map_map]
    refine congrArg List.reverse (List.map_congr_left fun j hj => ?_)
    have hfx : f.toFun j = x := (InvolutiveNonCommSetCat.mem_fiberList_iff f x j).mp hj
    simp [InvolutiveNonCommSetCat.comp_sign, hfx, hs]

/-- The category `IΓ(as)` of based involutive non-commutative sets: morphisms in `IF(as)`
satisfying `f(0) = 0`. -/
@[ext] structure BasedInvolutiveNonCommSetCat : Type where
  /-- Constructor `ℕ → BasedInvolutiveNonCommSetCat`. -/
  mk ::
  /-- Dimension `n` (representing the pointed finite set `[n]` with basepoint `0`). -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace BasedInvolutiveNonCommSetCat

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := rfl
@[simp] theorem mk_len (x : BasedInvolutiveNonCommSetCat) : mk x.len = x := rfl

/-- A morphism `X ⟶ Y` in `IΓ(as)` is a morphism `val : IF(as)` satisfying `val.toFun 0 = 0`. -/
@[ext] structure Hom (X Y : BasedInvolutiveNonCommSetCat) : Type where
  /-- Underlying morphism in `InvolutiveNonCommSetCat`. -/
  val : InvolutiveNonCommSetCat.mk X.len ⟶ InvolutiveNonCommSetCat.mk Y.len
  /-- Basepoint preservation `val.toFun 0 = 0`. -/
  zero_eq : val.toFun 0 = 0

instance smallCategory : SmallCategory.{0} BasedInvolutiveNonCommSetCat where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 (InvolutiveNonCommSetCat.mk X.len), rfl⟩
  comp f g := ⟨f.val ≫ g.val, by simp [f.zero_eq, g.zero_eq]⟩
  id_comp f := Hom.ext (Category.id_comp f.val)
  comp_id f := Hom.ext (Category.comp_id f.val)
  assoc f g h := Hom.ext (Category.assoc f.val g.val h.val)

@[simp] theorem id_val (X : BasedInvolutiveNonCommSetCat) :
    (𝟙 X : X ⟶ X).val = 𝟙 (InvolutiveNonCommSetCat.mk X.len) := rfl
@[simp] theorem comp_val {X Y Z : BasedInvolutiveNonCommSetCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = f.val ≫ g.val := rfl

/-- Faithful inclusion `IΓ(as) ⥤ IF(as)`. -/
@[expose] def basedToInvolutive : BasedInvolutiveNonCommSetCat ⥤ InvolutiveNonCommSetCat where
  obj X := InvolutiveNonCommSetCat.mk X.len
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem basedToInvolutive_obj (X : BasedInvolutiveNonCommSetCat) :
    basedToInvolutive.obj X = InvolutiveNonCommSetCat.mk X.len := rfl
@[simp] theorem basedToInvolutive_map {X Y : BasedInvolutiveNonCommSetCat} (f : X ⟶ Y) :
    basedToInvolutive.map f = f.val := rfl

instance instFaithfulBasedToInvolutive : basedToInvolutive.Faithful where
  map_injective h := Hom.ext h

/-- Canonical inclusion `H⁺ ⥤ IΓ(as)`. -/
@[expose] def hypPosToBasedInvolutive :
    HyperoctahedralPosGroupoid ⥤ BasedInvolutiveNonCommSetCat where
  obj X := mk X.len
  map {X Y} f :=
    { val := InvolutiveNonCommSetCat.hypToInvolutiveNonComm.map
        (hyperoctahedralPosToHyperoctahedral.map f)
      zero_eq := by
        cases f with | mk hf g => cases X with | mk x => cases Y with | mk y =>
        dsimp only at hf; cases hf
        change (InvolutiveNonCommSetCat.ofHypHom (g : Hyperoctahedral (x + 1))).toFun 0 = 0
        rw [InvolutiveNonCommSetCat.ofHypHom_toFun, Hyperoctahedral.equivSignedPerm_perm]
        exact (mem_hyperoctahedralPosSubgroup_iff.mp g.prop).1 }
  map_id X := Hom.ext
    ((hyperoctahedralPosToHyperoctahedral ⋙ InvolutiveNonCommSetCat.hypToInvolutiveNonComm).map_id
      X)
  map_comp {X Y Z} f g := Hom.ext
    ((hyperoctahedralPosToHyperoctahedral ⋙
        InvolutiveNonCommSetCat.hypToInvolutiveNonComm).map_comp f g)

@[simp] theorem hypPosToBasedInvolutive_obj (X : HyperoctahedralPosGroupoid) :
    hypPosToBasedInvolutive.obj X = mk X.len := rfl

end BasedInvolutiveNonCommSetCat

/-- Canonical embedding `H⁺ ⥤ IF(as)` factoring through `IΓ(as)`. -/
@[expose] def hypPosToInvolutiveNonComm :
    HyperoctahedralPosGroupoid ⥤ InvolutiveNonCommSetCat :=
  hyperoctahedralPosToHyperoctahedral ⋙ InvolutiveNonCommSetCat.hypToInvolutiveNonComm

@[simp] theorem hypPosToInvolutiveNonComm_obj (X : HyperoctahedralPosGroupoid) :
    hypPosToInvolutiveNonComm.obj X = InvolutiveNonCommSetCat.mk X.len := rfl

theorem hypPosToInvolutiveNonComm_eq_comp :
    hypPosToInvolutiveNonComm =
      BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive ⋙
        BasedInvolutiveNonCommSetCat.basedToInvolutive :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun {X Y} f => by
    cases X; cases Y
    change hypPosToInvolutiveNonComm.map f =
      eqToHom rfl ≫
        (BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive ⋙
          BasedInvolutiveNonCommSetCat.basedToInvolutive).map f ≫
        eqToHom rfl
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; rfl

/-! ### 3. Dihedral Embeddings `ΔD ⥤ IF(as)` and `ΔDᵒᵖ ⥤ IF(as)` (Section 7) -/

private lemma fin_rev_eq_last_sub {n : ℕ} (x : Fin (n + 1)) :
    Fin.rev x = Fin.last n - x := by
  rw [eq_sub_iff_add_eq]; apply Fin.ext
  have hx := x.isLt
  rw [Fin.val_add, Fin.val_rev, Fin.val_last, Nat.mod_eq_of_lt (by omega)]; omega

private lemma finRevPerm_mul_cycleSubPerm_mul_finRevPerm (n : ℕ) (k : ZMod (n + 1)) :
    finRevPerm n * cycleSubPerm n k * finRevPerm n = cycleSubPerm n (-k) := by
  ext j; simp only [Equiv.Perm.mul_apply, finRevPerm_apply, cycleSubPerm_apply, finOfZMod_neg]
  rw [fin_rev_eq_last_sub, fin_rev_eq_last_sub]; abel_nf

private lemma reflGen_mul_inclPerm_cycleSubPerm (n : ℕ) (k : ZMod (n + 1)) :
    Hyperoctahedral.inclPerm (n + 1) (cycleSubPerm n (-k)) * reflGen n =
      reflGen n * Hyperoctahedral.inclPerm (n + 1) (cycleSubPerm n k) := by
  apply SemidirectProduct.ext
  · funext i
    rw [TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.mul_left]
    simp
  · simp only [SemidirectProduct.mul_right, Hyperoctahedral.right_inclPerm, reflGen_right]
    calc cycleSubPerm n (-k) * finRevPerm n
        = (finRevPerm n * cycleSubPerm n k * finRevPerm n) * finRevPerm n := by
            rw [finRevPerm_mul_cycleSubPerm_mul_finRevPerm]
      _ = finRevPerm n * cycleSubPerm n k := by
            rw [mul_assoc, finRevPerm_sq, mul_one]

private lemma ofHypHom_reflGen_comp_ofSimplexHom {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) :
    InvolutiveNonCommSetCat.ofHypHom (reflGen n) ≫ InvolutiveNonCommSetCat.ofSimplexHom φ =
      InvolutiveNonCommSetCat.ofSimplexHom (SimplexCategory.rev.map φ) ≫
        InvolutiveNonCommSetCat.ofHypHom (reflGen m) := by
  apply InvolutiveNonCommSetCat.hom_ext
  · funext j; simp [InvolutiveNonCommSetCat.ofHypHom_toFun]
  · ext j; simp [InvolutiveNonCommSetCat.comp_sign, InvolutiveNonCommSetCat.ofHypHom_sign]
  · intro j₁ j₂
    simp only [InvolutiveNonCommSetCat.comp_lt, InvolutiveNonCommSetCat.ofHypHom_toFun,
      Hyperoctahedral.equivSignedPerm_perm, reflGen_right, finRevPerm_apply,
      InvolutiveNonCommSetCat.ofHypHom_lt, InvolutiveNonCommSetCat.ofSimplexHom_sign,
      Bool.false_eq_true, ↓reduceIte, InvolutiveNonCommSetCat.ofSimplexHom_lt, and_false, false_or,
      InvolutiveNonCommSetCat.ofSimplexHom_toFun, InvolutiveNonCommSetCat.ofHypHom_sign,
      Hyperoctahedral.equivSignedPerm_sign, reflGen_left]
    have htf : ((Equiv.swap false true) false) = true := rfl
    simp only [htf, ↓reduceIte, SimplexCategory.rev_map_apply, Fin.rev_inj, Fin.rev_lt_rev]
    constructor
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, h1.symm, h2⟩
    · rintro (⟨h1, _, h2⟩ | h)
      · exact ⟨h1, h2⟩
      · exact False.elim h

private noncomputable def cyclicIFas {n m : ℕ}
    (c : CyclicCategory.mk n ⟶ CyclicCategory.mk m) :
    InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m :=
  InvolutiveNonCommSetCat.ofHypHom
      (Hyperoctahedral.inclPerm (n + 1) (cycleSubPerm n (CyclicCategory.cyclicShift c))) ≫
    InvolutiveNonCommSetCat.ofSimplexHom (CyclicCategory.simplexPart c)

private lemma cyclicIFas_eq {n m : ℕ} (c : CyclicCategory.mk n ⟶ CyclicCategory.mk m) :
    (InvolutiveNonCommSetCat.nonCommToInvolutive.map (cyclicToNonComm.map c) :
        InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m) = cyclicIFas c := by
  refine InvolutiveNonCommSetCat.hom_ext
    (X := InvolutiveNonCommSetCat.mk n) (Y := InvolutiveNonCommSetCat.mk m) ?_ ?_ ?_
  · funext j
    change (cyclicToNonComm.map c).toFun j = (cyclicIFas c).toFun j
    rw [cyclicToNonComm_map_def]
    simp [cyclicIFas, InvolutiveNonCommSetCat.comp_toFun, InvolutiveNonCommSetCat.ofHypHom_toFun,
      InvolutiveNonCommSetCat.ofSimplexHom_toFun, NonCommSetCat.comp_toFun,
      NonCommSetCat.ofPermHom_toFun, NonCommSetCat.ofSimplexHom_toFun,
      Hyperoctahedral.equivSignedPerm_perm, Hyperoctahedral.right_inclPerm]
  · ext j
    change false = (cyclicIFas c).sign j
    simp [cyclicIFas, InvolutiveNonCommSetCat.comp_sign, InvolutiveNonCommSetCat.ofHypHom_sign,
      InvolutiveNonCommSetCat.ofSimplexHom_sign, Hyperoctahedral.equivSignedPerm_sign,
      Hyperoctahedral.left_inclPerm]
  · intro j₁ j₂
    change (cyclicToNonComm.map c).lt j₁ j₂ ↔ (cyclicIFas c).lt j₁ j₂
    rw [cyclicToNonComm_map_def]
    simp [cyclicIFas, InvolutiveNonCommSetCat.comp_lt, NonCommSetCat.comp_lt,
      InvolutiveNonCommSetCat.ofHypHom_toFun,
      InvolutiveNonCommSetCat.ofHypHom_lt, InvolutiveNonCommSetCat.ofSimplexHom_lt,
      NonCommSetCat.ofPermHom_toFun, NonCommSetCat.ofPermHom_lt, NonCommSetCat.ofSimplexHom_lt,
      Hyperoctahedral.equivSignedPerm_perm,
      Hyperoctahedral.right_inclPerm]

private lemma cyclicIFas_id (n : ℕ) :
    cyclicIFas (𝟙 (CyclicCategory.mk n)) = 𝟙 (InvolutiveNonCommSetCat.mk n) := by
  rw [← cyclicIFas_eq]
  change InvolutiveNonCommSetCat.nonCommToInvolutive.map (cyclicToNonComm.map (𝟙 _)) = _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl

private lemma cyclicIFas_comp {x y z : ℕ}
    (c₁ : CyclicCategory.mk x ⟶ CyclicCategory.mk y)
    (c₂ : CyclicCategory.mk y ⟶ CyclicCategory.mk z) :
    cyclicIFas (c₁ ≫ c₂) = cyclicIFas c₁ ≫ cyclicIFas c₂ := by
  have h1 : (InvolutiveNonCommSetCat.nonCommToInvolutive.map (cyclicToNonComm.map (c₁ ≫ c₂)) :
      InvolutiveNonCommSetCat.mk x ⟶ InvolutiveNonCommSetCat.mk z) =
    (InvolutiveNonCommSetCat.nonCommToInvolutive.map (cyclicToNonComm.map c₁) :
        InvolutiveNonCommSetCat.mk x ⟶ InvolutiveNonCommSetCat.mk y) ≫
      (InvolutiveNonCommSetCat.nonCommToInvolutive.map (cyclicToNonComm.map c₂) :
        InvolutiveNonCommSetCat.mk y ⟶ InvolutiveNonCommSetCat.mk z) :=
    (cyclicToNonComm ⋙ InvolutiveNonCommSetCat.nonCommToInvolutive).map_comp c₁ c₂
  rw [← cyclicIFas_eq (c₁ ≫ c₂), h1, cyclicIFas_eq c₁, cyclicIFas_eq c₂]; rfl

private lemma ofHypHom_reflGen_comp_cyclicIFas {n m : ℕ}
    (c : CyclicCategory.mk n ⟶ CyclicCategory.mk m) :
    InvolutiveNonCommSetCat.ofHypHom (reflGen n) ≫ cyclicIFas c =
      cyclicIFas (CyclicCategory.conjRev c) ≫ InvolutiveNonCommSetCat.ofHypHom (reflGen m) := by
  dsimp only [cyclicIFas]
  rw [CyclicCategory.cyclicShift_conjRev, CyclicCategory.simplexPart_conjRev,
    ← Category.assoc, ← InvolutiveNonCommSetCat.ofHypHom_comp]
  have hmul := reflGen_mul_inclPerm_cycleSubPerm n (-CyclicCategory.cyclicShift c)
  rw [neg_neg] at hmul
  rw [hmul, InvolutiveNonCommSetCat.ofHypHom_comp, Category.assoc,
    ofHypHom_reflGen_comp_ofSimplexHom, ← Category.assoc]

/-- Canonical faithful inclusion `dihedralToIFas : ΔD ⥤ IF(as)`. -/
@[expose] def dihedralToIFas : DihedralCategory ⥤ InvolutiveNonCommSetCat where
  obj X := InvolutiveNonCommSetCat.mk X.len
  map {X Y} f :=
    (if f.reflect then InvolutiveNonCommSetCat.ofHypHom (reflGen X.len) else 𝟙 _) ≫
      (InvolutiveNonCommSetCat.ofHypHom
          (Hyperoctahedral.inclPerm (X.len + 1)
            (cycleSubPerm X.len (CyclicCategory.cyclicShift f.cyclic))) ≫
        InvolutiveNonCommSetCat.ofSimplexHom (CyclicCategory.simplexPart f.cyclic))
  map_id X := by
    change (if false then _ else 𝟙 _) ≫ cyclicIFas (𝟙 (CyclicCategory.mk X.len)) = _
    simp [cyclicIFas_id]
  map_comp {X Y Z} f g := by
    cases X with | mk x => cases Y with | mk y => cases Z with | mk z =>
    cases f with | mk ε₁ c₁ => cases g with | mk ε₂ c₂ =>
    change (if ε₁ ^^ ε₂ then InvolutiveNonCommSetCat.ofHypHom (reflGen x) else 𝟙 _) ≫
        cyclicIFas ((if ε₂ then CyclicCategory.conjRev c₁ else c₁) ≫ c₂) =
      ((if ε₁ then InvolutiveNonCommSetCat.ofHypHom (reflGen x) else 𝟙 _) ≫ cyclicIFas c₁) ≫
        ((if ε₂ then InvolutiveNonCommSetCat.ofHypHom (reflGen y) else 𝟙 _) ≫ cyclicIFas c₂)
    cases ε₁ <;> cases ε₂
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, Category.id_comp, cyclicIFas_comp]
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, Category.id_comp, cyclicIFas_comp]
      rw [← Category.assoc _ (cyclicIFas (CyclicCategory.conjRev c₁)),
        ofHypHom_reflGen_comp_cyclicIFas, CyclicCategory.conjRev_conjRev, Category.assoc]
    · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, Bool.false_eq_true, Category.id_comp,
        cyclicIFas_comp, Category.assoc]
    · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Category.id_comp,
        cyclicIFas_comp]
      rw [ofHypHom_reflGen_comp_cyclicIFas,
        Category.assoc (cyclicIFas (CyclicCategory.conjRev c₁)),
        ← Category.assoc _ _ (cyclicIFas c₂),
        ← InvolutiveNonCommSetCat.ofHypHom_comp, reflGen_sq, InvolutiveNonCommSetCat.ofHypHom_id,
        Category.id_comp]

@[simp] theorem dihedralToIFas_obj (X : DihedralCategory) :
    dihedralToIFas.obj X = InvolutiveNonCommSetCat.mk X.len := rfl

theorem dihedralToIFas_map_cyclic_mk {n m : ℕ} (c : CyclicCategory.mk n ⟶ CyclicCategory.mk m) :
    dihedralToIFas.map (DihedralCategory.cyclicToDihedral.map c) =
      InvolutiveNonCommSetCat.nonCommToInvolutive.map (cyclicToNonComm.map c) := by
  dsimp only [dihedralToIFas]
  change (if false then InvolutiveNonCommSetCat.ofHypHom (reflGen n) else
      𝟙 (InvolutiveNonCommSetCat.mk n)) ≫ cyclicIFas c = _
  simp [cyclicIFas_eq]

@[simp] theorem dihedralToIFas_map_r (n : ℕ) :
    dihedralToIFas.map (DihedralCategory.r n).hom =
      InvolutiveNonCommSetCat.ofHypHom (reflGen n) := by
  dsimp only [dihedralToIFas]
  change (if true then InvolutiveNonCommSetCat.ofHypHom (reflGen n) else
      𝟙 (InvolutiveNonCommSetCat.mk n)) ≫ cyclicIFas (𝟙 (CyclicCategory.mk n)) = _
  simp [cyclicIFas_id]

private lemma dihedralToIFas_factor {n m : ℕ} (f : DihedralCategory.mk n ⟶ DihedralCategory.mk m) :
    let k := CyclicCategory.cyclicShift f.cyclic
    let ψ := CyclicCategory.simplexPart f.cyclic
    let g : Hyperoctahedral (n + 1) :=
      Hyperoctahedral.inclPerm (n + 1) (cycleSubPerm n k) * (if f.reflect then reflGen n else 1)
    dihedralToIFas.map f =
      InvolutiveNonCommSetCat.ofHypHom g ≫ InvolutiveNonCommSetCat.ofSimplexHom ψ := by
  intro k ψ g
  change (if f.reflect then InvolutiveNonCommSetCat.ofHypHom (reflGen n) else 𝟙 _) ≫
    cyclicIFas f.cyclic = _
  dsimp only [cyclicIFas]
  cases hε : f.reflect
  · simp [g, hε]; rfl
  · simp [g, hε, ← Category.assoc, ← InvolutiveNonCommSetCat.ofHypHom_comp]; rfl

instance instFaithfulDihedralToIFas : dihedralToIFas.Faithful where
  map_injective {X Y} f₁ f₂ h := by
    cases X with | mk n => cases Y with | mk m =>
    have h' : (dihedralToIFas.map f₁ :
        InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk ⦋m⦌.len) =
      (dihedralToIFas.map f₂ :
        InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk ⦋m⦌.len) := h
    have hhyp := congrArg (InvolutiveNonCommSetCat.ifasHyp
      (X := InvolutiveNonCommSetCat.mk n) (Y := InvolutiveNonCommSetCat.mk ⦋m⦌.len)) h'
    have hsim := congrArg (InvolutiveNonCommSetCat.ifasSimplex
      (X := InvolutiveNonCommSetCat.mk n) (Y := InvolutiveNonCommSetCat.mk ⦋m⦌.len)) h'
    rw [dihedralToIFas_factor f₁, dihedralToIFas_factor f₂,
      InvolutiveNonCommSetCat.ifasHyp_of_factor,
      InvolutiveNonCommSetCat.ifasHyp_of_factor] at hhyp
    rw [dihedralToIFas_factor f₁, dihedralToIFas_factor f₂,
      InvolutiveNonCommSetCat.ifasSimplex_of_factor,
      InvolutiveNonCommSetCat.ifasSimplex_of_factor] at hsim
    have href : f₁.reflect = f₂.reflect := by
      have hl := congrArg (fun g : Hyperoctahedral (n + 1) => g.left 0) hhyp
      have hne : Equiv.swap false true ≠ (1 : Equiv.Perm Bool) := by decide
      cases hε₁ : f₁.reflect <;> cases hε₂ : f₂.reflect
      · rfl
      · exfalso
        simp only [hε₁, hε₂, ↓reduceIte, Hyperoctahedral.left_inclPerm, Pi.one_apply,
          TauCeti.PermutationWreathProduct.mul_left, reflGen_left] at hl
        exact hne hl.symm
      · exfalso
        simp only [hε₁, hε₂, ↓reduceIte, Hyperoctahedral.left_inclPerm, Pi.one_apply,
          TauCeti.PermutationWreathProduct.mul_left, reflGen_left] at hl
        exact hne hl
      · rfl
    have hc_eq : Hyperoctahedral.inclPerm (n + 1) (cycleSubPerm n
          (CyclicCategory.cyclicShift f₁.cyclic)) =
        Hyperoctahedral.inclPerm (n + 1) (cycleSubPerm n
          (CyclicCategory.cyclicShift f₂.cyclic)) := by
      rw [href] at hhyp; exact mul_right_cancel hhyp
    have hk := cycleSubPerm_inj (Hyperoctahedral.inclPerm_inj.mp hc_eq)
    apply DihedralCategory.hom_ext href
    rw [CyclicCategory.eq_τZMod_comp_toCyclic f₁.cyclic,
      CyclicCategory.eq_τZMod_comp_toCyclic f₂.cyclic, hk, hsim]

theorem simplex_hom_induction
    (P : ∀ {a b : SimplexCategory}, (a ⟶ b) → Prop)
    (hid : ∀ n, P (𝟙 ⦋n⦌))
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)), P (SimplexCategory.δ i))
    (hσ : ∀ (n : ℕ) (i : Fin (n + 1)), P (SimplexCategory.σ i))
    (hcomp : ∀ {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c), P f → P g → P (f ≫ g)) :
    ∀ {a b : SimplexCategory} (φ : a ⟶ b), P φ := by
  have hstrong : ∀ N : ℕ, ∀ {a b : SimplexCategory}, a.len + b.len ≤ N →
      ∀ (φ : a ⟶ b), P φ := by
    intro N
    induction N with
    | zero =>
      intro a b hlen φ
      cases a with | mk al => cases b with | mk bl =>
      have ha0 : al = 0 := by dsimp at hlen; omega
      have hb0 : bl = 0 := by dsimp at hlen; omega
      subst ha0; subst hb0
      have hφ : φ = 𝟙 ⦋0⦌ := by
        ext1; apply OrderHom.ext; funext i; apply Fin.ext
        have h1 := i.isLt; have h2 := (φ.toOrderHom i).isLt
        simp only [SimplexCategory.len_mk] at h1 h2; omega
      rw [hφ]; exact hid 0
    | succ N ih =>
      intro a b hlen φ
      by_cases hinj : Function.Injective φ.toOrderHom
      · by_cases hsurj : Function.Surjective φ.toOrderHom
        · have hle1 : a.len + 1 ≤ b.len + 1 := by
            simpa using Fintype.card_le_of_injective _ hinj
          have hle2 : b.len + 1 ≤ a.len + 1 := by
            simpa using Fintype.card_le_of_surjective _ hsurj
          have hlen_eq : a.len = b.len := by omega
          cases a with | mk al => cases b with | mk bl =>
          dsimp at hlen_eq; subst hlen_eq
          have hiso : IsIso φ := SimplexCategory.isIso_of_bijective ⟨hinj, hsurj⟩
          have heq : φ = 𝟙 ⦋al⦌ := SimplexCategory.eq_id_of_isIso φ
          rw [heq]; exact hid al
        · cases b with | mk bl =>
          cases bl with
          | zero =>
            exfalso; apply hsurj; intro y
            refine ⟨0, Fin.ext ?_⟩
            have h1 := y.isLt; have h2 := (φ.toOrderHom 0).isLt
            simp only [SimplexCategory.len_mk] at h1 h2; omega
          | succ m =>
            obtain ⟨i, φ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective φ hsurj
            exact hcomp φ' (SimplexCategory.δ i)
              (ih (by dsimp at hlen ⊢; omega) φ') (hδ m i)
      · cases a with | mk al =>
        cases al with
        | zero =>
          exfalso; apply hinj; intro x y _
          apply Fin.ext
          have h1 := x.isLt; have h2 := y.isLt
          simp only [SimplexCategory.len_mk] at h1 h2; omega
        | succ n =>
          obtain ⟨i, φ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective φ hinj
          exact hcomp (SimplexCategory.σ i) φ'
            (hσ n i) (ih (by dsimp at hlen ⊢; omega) φ')
  intro a b φ; exact hstrong (a.len + b.len) le_rfl φ

private def cyclicToDihedralHom {n m : ℕ}
    (c : CyclicCategory.mk n ⟶ CyclicCategory.mk m) :
    DihedralCategory.mk n ⟶ DihedralCategory.mk m :=
  ⟨false, c⟩

private lemma cyclicToDihedralHom_reflect {n m : ℕ}
    (c : CyclicCategory.mk n ⟶ CyclicCategory.mk m) :
    (cyclicToDihedralHom c).reflect = false := rfl

private lemma cyclicToDihedralHom_cyclic {n m : ℕ}
    (c : CyclicCategory.mk n ⟶ CyclicCategory.mk m) :
    (cyclicToDihedralHom c).cyclic = c := rfl

private lemma cyclicToDihedral_map_eq_hom {n m : ℕ}
    (c : CyclicCategory.mk n ⟶ CyclicCategory.mk m) :
    (DihedralCategory.cyclicToDihedral.map c :
      DihedralCategory.mk n ⟶ DihedralCategory.mk m) = cyclicToDihedralHom c := rfl

private lemma dihedral_dualHom_toDihedral {a b : SimplexCategory} (φ : a ⟶ b) :
    DihedralCategory.dualHom (DihedralCategory.toDihedral.map φ) =
      DihedralCategory.cyclicToDihedral.map
        (CyclicCategory.dualHom (CyclicCategory.toCyclic.map φ)) := by
  refine simplex_hom_induction
    (fun {x y} ψ => DihedralCategory.dualHom (DihedralCategory.toDihedral.map ψ) =
      DihedralCategory.cyclicToDihedral.map
        (CyclicCategory.dualHom (CyclicCategory.toCyclic.map ψ)))
    (fun n => by
      rw [DihedralCategory.toDihedral.map_id, CyclicCategory.toCyclic.map_id,
        DihedralCategory.dualHom_id, CyclicCategory.dualHom_id,
        DihedralCategory.cyclicToDihedral.map_id]; rfl)
    (fun n i => by
      cases i using Fin.lastCases with
      | last =>
        have hd : (DihedralCategory.toDihedral.map (SimplexCategory.δ (Fin.last (n + 1))) :
            DihedralCategory.mk n ⟶ DihedralCategory.mk (n + 1)) =
            DihedralCategory.δ (Fin.last (n + 1)) := by
          apply DihedralCategory.hom_ext
          · simp [DihedralCategory.toDihedral_map_def]
          · simp [DihedralCategory.toDihedral_map_def, ← CyclicCategory.toCyclic_map_def,
              CyclicCategory.toCyclic_map_δ]; rfl
        have hc : (CyclicCategory.toCyclic.map (SimplexCategory.δ (Fin.last (n + 1))) :
            CyclicCategory.mk n ⟶ CyclicCategory.mk (n + 1)) =
            CyclicCategory.δ (Fin.last (n + 1)) := CyclicCategory.toCyclic_map_δ _
        refine (congrArg (DihedralCategory.dualHom
            (n := DihedralCategory.mk n) (m := DihedralCategory.mk (n + 1))) hd).trans ?_
        refine .trans ?_ (congrArg (DihedralCategory.cyclicToDihedral.map
            (X := CyclicCategory.mk (n + 1)) (Y := CyclicCategory.mk n))
          (congrArg (CyclicCategory.dualHom
            (n := CyclicCategory.mk n) (m := CyclicCategory.mk (n + 1))) hc)).symm
        rw [DihedralCategory.dualHom_δ_last, CyclicCategory.dualHom_δ_last,
          DihedralCategory.cyclicToDihedral.map_comp,
          cyclicToDihedral_map_eq_hom, cyclicToDihedral_map_eq_hom]
        apply DihedralCategory.hom_ext <;>
          simp [DihedralCategory.comp_reflect, DihedralCategory.comp_cyclic] <;> rfl
      | cast i =>
        have hd : (DihedralCategory.toDihedral.map (SimplexCategory.δ i.castSucc) :
            DihedralCategory.mk n ⟶ DihedralCategory.mk (n + 1)) =
            DihedralCategory.δ i.castSucc := by
          apply DihedralCategory.hom_ext
          · simp [DihedralCategory.toDihedral_map_def]
          · simp [DihedralCategory.toDihedral_map_def, ← CyclicCategory.toCyclic_map_def,
              CyclicCategory.toCyclic_map_δ]; rfl
        have hc : (CyclicCategory.toCyclic.map (SimplexCategory.δ i.castSucc) :
            CyclicCategory.mk n ⟶ CyclicCategory.mk (n + 1)) =
            CyclicCategory.δ i.castSucc := CyclicCategory.toCyclic_map_δ _
        refine (congrArg (DihedralCategory.dualHom
            (n := DihedralCategory.mk n) (m := DihedralCategory.mk (n + 1))) hd).trans ?_
        refine .trans ?_ (congrArg (DihedralCategory.cyclicToDihedral.map
            (X := CyclicCategory.mk (n + 1)) (Y := CyclicCategory.mk n))
          (congrArg (CyclicCategory.dualHom
            (n := CyclicCategory.mk n) (m := CyclicCategory.mk (n + 1))) hc)).symm
        rw [DihedralCategory.dualHom_δ_castSucc, CyclicCategory.dualHom_δ_castSucc,
          cyclicToDihedral_map_eq_hom]
        apply DihedralCategory.hom_ext <;>
          simp [cyclicToDihedralHom_reflect, cyclicToDihedralHom_cyclic])
    (fun n i => by
      have hd : (DihedralCategory.toDihedral.map (SimplexCategory.σ i) :
          DihedralCategory.mk (n + 1) ⟶ DihedralCategory.mk n) =
          DihedralCategory.σ i := by
        apply DihedralCategory.hom_ext
        · simp [DihedralCategory.toDihedral_map_def]
        · simp [DihedralCategory.toDihedral_map_def, ← CyclicCategory.toCyclic_map_def,
            CyclicCategory.toCyclic_map_σ]; rfl
      have hc : (CyclicCategory.toCyclic.map (SimplexCategory.σ i) :
          CyclicCategory.mk (n + 1) ⟶ CyclicCategory.mk n) =
          CyclicCategory.σ i := CyclicCategory.toCyclic_map_σ _
      refine (congrArg (DihedralCategory.dualHom
          (n := DihedralCategory.mk (n + 1)) (m := DihedralCategory.mk n)) hd).trans ?_
      refine .trans ?_ (congrArg (DihedralCategory.cyclicToDihedral.map
          (X := CyclicCategory.mk n) (Y := CyclicCategory.mk (n + 1)))
        (congrArg (CyclicCategory.dualHom
          (n := CyclicCategory.mk (n + 1)) (m := CyclicCategory.mk n)) hc)).symm
      rw [DihedralCategory.dualHom_σ, CyclicCategory.dualHom_σ, cyclicToDihedral_map_eq_hom]
      apply DihedralCategory.hom_ext <;>
        simp [cyclicToDihedralHom_reflect, cyclicToDihedralHom_cyclic])
    (fun f g hf hg => by
      rw [DihedralCategory.toDihedral.map_comp, DihedralCategory.dualHom_comp,
        CyclicCategory.toCyclic.map_comp, CyclicCategory.dualHom_comp,
        DihedralCategory.cyclicToDihedral.map_comp, hf, hg]; rfl)
    φ

private lemma dihedral_dualHom_cyclicToDihedral {n m : ℕ}
    (c : CyclicCategory.mk n ⟶ CyclicCategory.mk m) :
    DihedralCategory.dualHom (DihedralCategory.cyclicToDihedral.map c) =
      DihedralCategory.cyclicToDihedral.map (CyclicCategory.dualHom c) := by
  have hτnat (k : ℕ) :
      DihedralCategory.dualHom (DihedralCategory.τPow n (k : ℤ)).hom =
        DihedralCategory.cyclicToDihedral.map
          (CyclicCategory.dualHom (CyclicCategory.τPow n (k : ℤ)).hom) := by
    induction k with
    | zero =>
      have h0 : (DihedralCategory.τPow n (0 : ℤ)).hom = 𝟙 (DihedralCategory.mk n) := by
        rw [← DihedralCategory.τZMod_intCast, Int.cast_zero]
        apply DihedralCategory.hom_ext <;> simp
      have h0c : (CyclicCategory.τPow n (0 : ℤ)).hom = 𝟙 (CyclicCategory.mk n) := by
        rw [CyclicCategory.τPow_zero]; rfl
      change DihedralCategory.dualHom (DihedralCategory.τPow n (0 : ℤ)).hom =
        DihedralCategory.cyclicToDihedral.map
          (CyclicCategory.dualHom (CyclicCategory.τPow n (0 : ℤ)).hom)
      rw [h0, h0c, DihedralCategory.dualHom_id, CyclicCategory.dualHom_id,
        DihedralCategory.cyclicToDihedral.map_id]; rfl
    | succ k ih =>
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      have hτd : (DihedralCategory.τPow n ((k : ℤ) + 1)).hom =
          (DihedralCategory.τPow n (k : ℤ)).hom ≫ (DihedralCategory.τ n).hom := by
        rw [← DihedralCategory.τPow_hom_comp]; rfl
      have hτc : (CyclicCategory.τPow n ((k : ℤ) + 1)).hom =
          (CyclicCategory.τPow n (k : ℤ)).hom ≫ (CyclicCategory.τ n).hom := by
        rw [← CyclicCategory.τPow_hom_comp]; rfl
      rw [hk1, hτd, hτc, DihedralCategory.dualHom_comp, CyclicCategory.dualHom_comp,
        DihedralCategory.cyclicToDihedral.map_comp, ih, DihedralCategory.dualHom_τ_hom,
        CyclicCategory.dualHom_τ_hom]
      congr 1
  let k := CyclicCategory.cyclicShift c
  let ψ := CyclicCategory.simplexPart c
  have hc : c = (CyclicCategory.τZMod n k).hom ≫ CyclicCategory.ofSimplexHom ψ :=
    CyclicCategory.eq_τZMod_comp_toCyclic c
  have hτz : (CyclicCategory.τZMod n k).hom = (CyclicCategory.τPow n (k.val : ℤ)).hom := by
    rw [← CyclicCategory.τZMod_intCast]; simp
  have heq : (DihedralCategory.cyclicToDihedral.map c :
        DihedralCategory.mk n ⟶ DihedralCategory.mk m) =
      (DihedralCategory.τPow n (k.val : ℤ)).hom ≫
        (DihedralCategory.ofSimplexHom ψ : DihedralCategory.mk n ⟶ DihedralCategory.mk m) := by
    rw [hc, hτz, DihedralCategory.cyclicToDihedral.map_comp]; rfl
  refine (congrArg (DihedralCategory.dualHom
      (n := DihedralCategory.mk n) (m := DihedralCategory.mk m)) heq).trans ?_
  have hd2 : DihedralCategory.dualHom
        (DihedralCategory.ofSimplexHom ψ : DihedralCategory.mk n ⟶ DihedralCategory.mk m) =
      DihedralCategory.cyclicToDihedral.map
        (CyclicCategory.dualHom
          (CyclicCategory.ofSimplexHom ψ : CyclicCategory.mk n ⟶ CyclicCategory.mk m)) :=
    dihedral_dualHom_toDihedral ψ
  rw [DihedralCategory.dualHom_comp, hτnat k.val]
  have hrhs : DihedralCategory.cyclicToDihedral.map
        (CyclicCategory.dualHom
          (CyclicCategory.ofSimplexHom ψ : CyclicCategory.mk n ⟶ CyclicCategory.mk m)) ≫
      DihedralCategory.cyclicToDihedral.map
        (CyclicCategory.dualHom (CyclicCategory.τPow n (k.val : ℤ)).hom) =
      DihedralCategory.cyclicToDihedral.map (CyclicCategory.dualHom c) := by
    rw [← DihedralCategory.cyclicToDihedral.map_comp, ← CyclicCategory.dualHom_comp,
      ← hτz, ← hc]
  exact (congrArg (· ≫ DihedralCategory.cyclicToDihedral.map
    (CyclicCategory.dualHom (CyclicCategory.τPow n (k.val : ℤ)).hom)) hd2).trans hrhs

private lemma cyclicToDihedralHom_comp_r {n m : ℕ}
    (c : CyclicCategory.mk n ⟶ CyclicCategory.mk m) :
    cyclicToDihedralHom c ≫ (DihedralCategory.r m).hom =
      (DihedralCategory.r n).hom ≫ cyclicToDihedralHom (CyclicCategory.conjRev c) := by
  apply DihedralCategory.hom_ext
  · rw [DihedralCategory.comp_reflect, DihedralCategory.comp_reflect,
      cyclicToDihedralHom_reflect, cyclicToDihedralHom_reflect,
      DihedralCategory.r_hom_reflect, DihedralCategory.r_hom_reflect,
      Bool.false_xor, Bool.xor_false]
  · rw [DihedralCategory.comp_cyclic, DihedralCategory.comp_cyclic,
      cyclicToDihedralHom_reflect, cyclicToDihedralHom_cyclic, cyclicToDihedralHom_cyclic,
      DihedralCategory.r_hom_reflect, DihedralCategory.r_hom_cyclic]
    simp

private lemma dihedral_dualHom_r_comp_cyclic {n m : ℕ}
    (c : CyclicCategory.mk n ⟶ CyclicCategory.mk m) :
    DihedralCategory.dualHom ((DihedralCategory.r n).hom ≫ cyclicToDihedralHom c) =
      (DihedralCategory.r m).hom ≫
        cyclicToDihedralHom
          ((CyclicCategory.τ m).inv ≫ CyclicCategory.dualHom (CyclicCategory.conjRev c)) := by
  have hs : DihedralCategory.dualHom (DihedralCategory.r n).hom =
      (DihedralCategory.r n).hom ≫ cyclicToDihedralHom (CyclicCategory.τ n).inv := by
    rw [DihedralCategory.dualHom_r, ← DihedralCategory.s_hom_eq, DihedralCategory.s_hom_eq_inv]
    apply DihedralCategory.hom_ext
    · rw [DihedralCategory.comp_reflect, DihedralCategory.r_hom_reflect,
        cyclicToDihedralHom_reflect]; rfl
    · rw [DihedralCategory.comp_cyclic, DihedralCategory.r_hom_cyclic,
        cyclicToDihedralHom_reflect, cyclicToDihedralHom_cyclic]; simp
  have hd : DihedralCategory.dualHom (cyclicToDihedralHom c) =
      cyclicToDihedralHom (CyclicCategory.dualHom c) :=
    dihedral_dualHom_cyclicToDihedral c
  rw [DihedralCategory.dualHom_comp, hd, hs, ← Category.assoc,
    cyclicToDihedralHom_comp_r, Category.assoc]
  apply DihedralCategory.hom_ext
  · rw [DihedralCategory.comp_reflect, DihedralCategory.comp_reflect,
      DihedralCategory.comp_reflect, cyclicToDihedralHom_reflect,
      cyclicToDihedralHom_reflect, cyclicToDihedralHom_reflect,
      DihedralCategory.r_hom_reflect]
    simp
  · simp only [DihedralCategory.comp_cyclic, DihedralCategory.comp_reflect,
      cyclicToDihedralHom_reflect, cyclicToDihedralHom_cyclic, DihedralCategory.r_hom_cyclic,
      Bool.false_xor, Bool.false_eq_true, ↓reduceIte, Category.id_comp]
    exact CyclicCategory.conjRev_dualHom_comp_τ_inv c

/-- Contravariant orientation of Dunn's dihedral self-duality `ΔDᵒᵖ ≌ ΔD`. -/
@[expose] def dihedralOpEquiv : DihedralCategoryᵒᵖ ≌ DihedralCategory where
  functor :=
    { obj := fun x => x.unop
      map := fun f => DihedralCategory.dualHom f.unop
      map_id := fun _ => DihedralCategory.dualHom_id _
      map_comp := fun _ _ => DihedralCategory.dualHom_comp _ _ }
  inverse :=
    { obj := fun x => op x
      map := fun f => (DihedralCategory.dualInvHom f).op
      map_id := fun _ => by simp
      map_comp := fun _ _ => by simp }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun f => Quiver.Hom.unop_inj (by
    simp [DihedralCategory.dualInvHom_dualHom])
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    change DihedralCategory.dualHom (DihedralCategory.dualInvHom f) ≫ 𝟙 _ = 𝟙 _ ≫ f
    simp
  functor_unitIso_comp x := by
    change DihedralCategory.dualHom (𝟙 x.unop) ≫ 𝟙 x.unop = 𝟙 x.unop
    simp

@[simp] theorem dihedralOpEquiv_functor_obj (x : DihedralCategoryᵒᵖ) :
    dihedralOpEquiv.functor.obj x = x.unop := rfl
@[simp] theorem dihedralOpEquiv_functor_map {x y : DihedralCategoryᵒᵖ} (f : x ⟶ y) :
    dihedralOpEquiv.functor.map f = DihedralCategory.dualHom f.unop := rfl

/-- Faithful inclusion `i : ΔDᵒᵖ ⥤ IF(as)` via Dunn's dihedral duality. -/
@[expose] def dihedralOpToIFas : DihedralCategoryᵒᵖ ⥤ InvolutiveNonCommSetCat :=
  dihedralOpEquiv.functor ⋙ dihedralToIFas

@[simp] theorem dihedralOpToIFas_obj (x : DihedralCategoryᵒᵖ) :
    dihedralOpToIFas.obj x = InvolutiveNonCommSetCat.mk x.unop.len := rfl

instance instFaithfulDihedralOpToIFas : dihedralOpToIFas.Faithful :=
  Functor.Faithful.comp dihedralOpEquiv.functor dihedralToIFas

theorem dihedralOpToIFas_comp_cyclic :
    DihedralCategory.cyclicToDihedral.op ⋙ dihedralOpToIFas =
      cyclicOpToNonComm ⋙ InvolutiveNonCommSetCat.nonCommToInvolutive :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun {a b} f => by
    cases a with | op a => cases b with | op b =>
    cases a with | mk ma => cases b with | mk mb =>
    change dihedralToIFas.map (DihedralCategory.dualHom
        (DihedralCategory.cyclicToDihedral.map f.unop)) =
      eqToHom rfl ≫
        InvolutiveNonCommSetCat.nonCommToInvolutive.map (cyclicOpToNonComm.map f) ≫
        eqToHom rfl
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rw [dihedral_dualHom_cyclicToDihedral, dihedralToIFas_map_cyclic_mk]; rfl

private noncomputable def hypDToDihedralHom {n m : ℕ} (d : dihedralSubgroup n)
    (φ : ⦋n⦌ ⟶ ⦋m⦌) : DihedralCategory.mk n ⟶ DihedralCategory.mk m :=
  match (dihedralSubgroupEquiv n).symm d with
  | .r k => ⟨false, (CyclicCategory.τZMod n (-k)).hom ≫ CyclicCategory.ofSimplexHom φ⟩
  | .sr k => ⟨true, (CyclicCategory.τZMod n k).hom ≫ CyclicCategory.ofSimplexHom φ⟩

private lemma dihedralToIFas_hypDToDihedralHom {n m : ℕ} (d : dihedralSubgroup n)
    (φ : ⦋n⦌ ⟶ ⦋m⦌) :
    dihedralToIFas.map (hypDToDihedralHom d φ) =
      InvolutiveNonCommSetCat.ofHypHom (d : Hyperoctahedral (n + 1)) ≫
        InvolutiveNonCommSetCat.ofSimplexHom φ := by
  have hd : (d : Hyperoctahedral (n + 1)) =
      dihedralToHyperoctahedral n ((dihedralSubgroupEquiv n).symm d) := by
    rw [← coe_dihedralSubgroupEquiv_apply, (dihedralSubgroupEquiv n).apply_symm_apply]
  dsimp only [hypDToDihedralHom]
  cases hsym : (dihedralSubgroupEquiv n).symm d with
  | r k =>
    rw [dihedralToIFas_factor]; simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    change InvolutiveNonCommSetCat.ofHypHom (Hyperoctahedral.inclPerm (n + 1)
          (cycleSubPerm n (CyclicCategory.cyclicShift
            ((CyclicCategory.τZMod n (-k)).hom ≫ CyclicCategory.ofSimplexHom φ)))) ≫
        InvolutiveNonCommSetCat.ofSimplexHom (CyclicCategory.simplexPart
          ((CyclicCategory.τZMod n (-k)).hom ≫ CyclicCategory.ofSimplexHom φ)) = _
    have hsh := CyclicCategory.cyclicShift_τZMod_comp_toCyclic (-k) φ
    have hsp := CyclicCategory.simplexPart_τZMod_comp_toCyclic (-k) φ
    rw [CyclicCategory.toCyclic_map_def] at hsh hsp
    rw [hsh, hsp, inclPerm_cycleSubPerm_eq_cycleGen_pow, neg_neg,
      ← dihedralToHyperoctahedral_r, ← hsym, ← hd]
  | sr k =>
    rw [dihedralToIFas_factor]; simp only [↓reduceIte]
    change InvolutiveNonCommSetCat.ofHypHom (Hyperoctahedral.inclPerm (n + 1)
          (cycleSubPerm n (CyclicCategory.cyclicShift
            ((CyclicCategory.τZMod n k).hom ≫ CyclicCategory.ofSimplexHom φ))) * reflGen n) ≫
        InvolutiveNonCommSetCat.ofSimplexHom (CyclicCategory.simplexPart
          ((CyclicCategory.τZMod n k).hom ≫ CyclicCategory.ofSimplexHom φ)) = _
    have hsh := CyclicCategory.cyclicShift_τZMod_comp_toCyclic k φ
    have hsp := CyclicCategory.simplexPart_τZMod_comp_toCyclic k φ
    rw [CyclicCategory.toCyclic_map_def] at hsh hsp
    have hinv : (cycleGen n ^ (-k).val)⁻¹ = cycleGen n ^ k.val := by
      rw [inv_eq_iff_mul_eq_one, ← pow_add,
        ← Nat.div_add_mod ((-k).val + k.val) (n + 1), pow_add, pow_mul,
        cycleGen_pow_succ, one_pow, one_mul, ← ZMod.val_add, neg_add_cancel,
        ZMod.val_zero, pow_zero]
    rw [hsh, hsp, inclPerm_cycleSubPerm_eq_cycleGen_pow, cycleGen_pow_mul_reflGen,
      hinv, ← dihedralToHyperoctahedral_sr, ← hsym, ← hd]

private lemma ifasDihedral_invFun_eq {n m : ℕ} (h : HyperoctahedralPosSubgroup n)
    (a : DihedralCategory.mk n ⟶ DihedralCategory.mk m)
    (h1 : InvolutiveNonCommSetCat.mk n =
      hypPosToInvolutiveNonComm.obj (HyperoctahedralPosGroupoid.mk n))
    (h2 : hypPosToInvolutiveNonComm.obj (HyperoctahedralPosGroupoid.mk n) =
      InvolutiveNonCommSetCat.mk n)
    (h3 : InvolutiveNonCommSetCat.mk n = dihedralToIFas.obj (DihedralCategory.mk n))
    (h4 : dihedralToIFas.obj (DihedralCategory.mk m) = InvolutiveNonCommSetCat.mk m) :
    (eqToHom h1 ≫ hypPosToInvolutiveNonComm.map (HyperoctahedralPosGroupoid.mkHom h) ≫
        eqToHom h2) ≫
      (eqToHom h3 ≫ dihedralToIFas.map a ≫ eqToHom h4) =
      InvolutiveNonCommSetCat.ofHypHom (h : Hyperoctahedral (n + 1)) ≫
        dihedralToIFas.map a := by
  have hf1 : (hypPosToInvolutiveNonComm.map (HyperoctahedralPosGroupoid.mkHom h) :
      InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk n) =
      InvolutiveNonCommSetCat.ofHypHom (h : Hyperoctahedral (n + 1)) := by
    apply InvolutiveNonCommSetCat.hom_ext
    · funext j; apply Fin.ext
      change (Fin.cast rfl ((Hyperoctahedral.equivSignedPerm (n + 1)
        (h : Hyperoctahedral (n + 1))).perm j)).val = _
      simp
    · funext j; rfl
    · intro _ _; rfl
  let f1 : InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk n :=
    hypPosToInvolutiveNonComm.map (HyperoctahedralPosGroupoid.mkHom h)
  let f2 : InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m := dihedralToIFas.map a
  change (𝟙 _ ≫ f1 ≫ 𝟙 _) ≫ (𝟙 _ ≫ f2 ≫ 𝟙 _) = InvolutiveNonCommSetCat.ofHypHom _ ≫ f2
  simp only [Category.id_comp, Category.comp_id, f1, hf1]

private noncomputable def ifasDihedralFactorEquiv (X Y : InvolutiveNonCommSetCat) :
    (X ⟶ Y) ≃ Σ Z : InvolutiveNonCommSetCat,
      (HyperoctahedralPosGroupoid.mk X.len ⟶ HyperoctahedralPosGroupoid.mk Z.len) ×
        (DihedralCategory.mk Z.len ⟶ DihedralCategory.mk Y.len) where
  toFun f :=
    let g := InvolutiveNonCommSetCat.ifasHyp f
    let φ := InvolutiveNonCommSetCat.ifasSimplex f
    ⟨X, (HyperoctahedralPosGroupoid.mkHom (hypPosPart g), hypDToDihedralHom (hypDPart g) φ)⟩
  invFun p :=
    (eqToHom (hypPosToInvolutiveNonComm_obj (HyperoctahedralPosGroupoid.mk X.len)).symm ≫
        hypPosToInvolutiveNonComm.map p.2.1 ≫
        eqToHom (hypPosToInvolutiveNonComm_obj (HyperoctahedralPosGroupoid.mk p.1.len))) ≫
      (eqToHom (dihedralToIFas_obj (DihedralCategory.mk p.1.len)).symm ≫
        dihedralToIFas.map p.2.2 ≫
        eqToHom (dihedralToIFas_obj (DihedralCategory.mk Y.len)))
  left_inv f := by
    cases X with | mk n => cases Y with | mk m =>
    dsimp only
    have h1 := ifasDihedral_invFun_eq (hypPosPart (InvolutiveNonCommSetCat.ifasHyp f))
      (hypDToDihedralHom (hypDPart (InvolutiveNonCommSetCat.ifasHyp f))
        (InvolutiveNonCommSetCat.ifasSimplex f))
      (hypPosToInvolutiveNonComm_obj (HyperoctahedralPosGroupoid.mk n)).symm
      (hypPosToInvolutiveNonComm_obj (HyperoctahedralPosGroupoid.mk n))
      (dihedralToIFas_obj (DihedralCategory.mk n)).symm
      (dihedralToIFas_obj (DihedralCategory.mk m))
    have h2 : InvolutiveNonCommSetCat.ofHypHom
          ((hypPosPart (InvolutiveNonCommSetCat.ifasHyp f) : HyperoctahedralPosSubgroup n) :
            Hyperoctahedral (n + 1)) ≫
          dihedralToIFas.map (hypDToDihedralHom (hypDPart (InvolutiveNonCommSetCat.ifasHyp f))
            (InvolutiveNonCommSetCat.ifasSimplex f)) =
        InvolutiveNonCommSetCat.ofHypHom
            ((hypPosPart (InvolutiveNonCommSetCat.ifasHyp f) : HyperoctahedralPosSubgroup n) :
              Hyperoctahedral (n + 1)) ≫
          (InvolutiveNonCommSetCat.ofHypHom
              ((hypDPart (InvolutiveNonCommSetCat.ifasHyp f) : dihedralSubgroup n) :
                Hyperoctahedral (n + 1)) ≫
            InvolutiveNonCommSetCat.ofSimplexHom (InvolutiveNonCommSetCat.ifasSimplex f)) := by
      congr 1; exact dihedralToIFas_hypDToDihedralHom _ _
    have h3 : InvolutiveNonCommSetCat.ofHypHom
          ((hypPosPart (InvolutiveNonCommSetCat.ifasHyp f) : HyperoctahedralPosSubgroup n) :
            Hyperoctahedral (n + 1)) ≫
          (InvolutiveNonCommSetCat.ofHypHom
              ((hypDPart (InvolutiveNonCommSetCat.ifasHyp f) : dihedralSubgroup n) :
                Hyperoctahedral (n + 1)) ≫
            InvolutiveNonCommSetCat.ofSimplexHom (InvolutiveNonCommSetCat.ifasSimplex f)) = f := by
      rw [← Category.assoc, ← InvolutiveNonCommSetCat.ofHypHom_comp,
        hypDPart_mul_hypPosPart (InvolutiveNonCommSetCat.ifasHyp f)]
      exact (InvolutiveNonCommSetCat.ifas_eq_factor f).symm
    exact h1.trans (h2.trans h3)
  right_inv p := by
    rcases p with ⟨Z, b, a⟩
    cases X with | mk n => cases Y with | mk m => cases Z with | mk l =>
    dsimp only at *
    rcases b with ⟨hb, h⟩; dsimp only at hb; subst hb; dsimp only at *
    have hmap : dihedralToIFas.map a =
        InvolutiveNonCommSetCat.ofHypHom (Hyperoctahedral.inclPerm (n + 1)
            (cycleSubPerm n (CyclicCategory.cyclicShift a.cyclic)) *
          (if a.reflect then reflGen n else 1)) ≫
        InvolutiveNonCommSetCat.ofSimplexHom (CyclicCategory.simplexPart a.cyclic) :=
      dihedralToIFas_factor a
    let d_a : Hyperoctahedral (n + 1) :=
      Hyperoctahedral.inclPerm (n + 1) (cycleSubPerm n (CyclicCategory.cyclicShift a.cyclic)) *
        (if a.reflect then reflGen n else 1)
    have hd_mem : d_a ∈ dihedralSubgroup n := by
      have hc : Hyperoctahedral.inclPerm (n + 1)
          (cycleSubPerm n (CyclicCategory.cyclicShift a.cyclic)) ∈ dihedralSubgroup n := by
        rw [mem_dihedralSubgroup_iff]
        refine ⟨.r (-CyclicCategory.cyclicShift a.cyclic), ?_⟩
        rw [dihedralToHyperoctahedral_r, inclPerm_cycleSubPerm_eq_cycleGen_pow]
      cases hε : a.reflect
      · simp [d_a, hε, hc]
      · simp only [d_a, hε, ↓reduceIte]
        exact Subgroup.mul_mem _ hc (reflGen_mem_dihedralSubgroup n)
    have hcomp :
        (eqToHom (hypPosToInvolutiveNonComm_obj (HyperoctahedralPosGroupoid.mk n)).symm ≫
            hypPosToInvolutiveNonComm.map (HyperoctahedralPosGroupoid.mkHom h) ≫
            eqToHom (hypPosToInvolutiveNonComm_obj (HyperoctahedralPosGroupoid.mk n))) ≫
          (eqToHom (dihedralToIFas_obj (DihedralCategory.mk n)).symm ≫
            dihedralToIFas.map a ≫ eqToHom (dihedralToIFas_obj (DihedralCategory.mk m))) =
        InvolutiveNonCommSetCat.ofHypHom (d_a * (h : Hyperoctahedral (n + 1))) ≫
          InvolutiveNonCommSetCat.ofSimplexHom (CyclicCategory.simplexPart a.cyclic) := by
      refine (ifasDihedral_invFun_eq h a _ _ _ _).trans ?_
      have h' : InvolutiveNonCommSetCat.ofHypHom (h : Hyperoctahedral (n + 1)) ≫
            dihedralToIFas.map a =
          InvolutiveNonCommSetCat.ofHypHom (h : Hyperoctahedral (n + 1)) ≫
            (InvolutiveNonCommSetCat.ofHypHom d_a ≫
              InvolutiveNonCommSetCat.ofSimplexHom (CyclicCategory.simplexPart a.cyclic)) := by
        congr 1
      refine h'.trans ?_
      rw [← Category.assoc, ← InvolutiveNonCommSetCat.ofHypHom_comp]
    let f_p := (eqToHom (hypPosToInvolutiveNonComm_obj (HyperoctahedralPosGroupoid.mk n)).symm ≫
          hypPosToInvolutiveNonComm.map (HyperoctahedralPosGroupoid.mkHom h) ≫
          eqToHom (hypPosToInvolutiveNonComm_obj (HyperoctahedralPosGroupoid.mk n))) ≫
        (eqToHom (dihedralToIFas_obj (DihedralCategory.mk n)).symm ≫
          dihedralToIFas.map a ≫ eqToHom (dihedralToIFas_obj (DihedralCategory.mk m)))
    have hifasH : InvolutiveNonCommSetCat.ifasHyp f_p = d_a * (h : Hyperoctahedral (n + 1)) :=
      (congrArg (InvolutiveNonCommSetCat.ifasHyp
          (X := InvolutiveNonCommSetCat.mk n) (Y := InvolutiveNonCommSetCat.mk ⦋m⦌.len))
        hcomp).trans (InvolutiveNonCommSetCat.ifasHyp_of_factor _ _)
    have hifasS : InvolutiveNonCommSetCat.ifasSimplex f_p =
        CyclicCategory.simplexPart a.cyclic :=
      (congrArg (InvolutiveNonCommSetCat.ifasSimplex
          (X := InvolutiveNonCommSetCat.mk n) (Y := InvolutiveNonCommSetCat.mk ⦋m⦌.len))
        hcomp).trans (InvolutiveNonCommSetCat.ifasSimplex_of_factor _ _)
    let prodVal := d_a * (h : Hyperoctahedral (n + 1))
    let pair : dihedralSubgroup n × HyperoctahedralPosSubgroup n := (⟨d_a, hd_mem⟩, h)
    have hprod : (pair.1 : Hyperoctahedral (n + 1)) * (pair.2 : Hyperoctahedral (n + 1)) =
        prodVal := rfl
    have huniq := @ExistsUnique.unique _ _
      (existsUnique_dihedral_mul_hyperoctahedralPos prodVal)
      (hypDPart prodVal, hypPosPart prodVal) pair (hypDPart_mul_hypPosPart prodVal) hprod
    have hdp : hypDPart (InvolutiveNonCommSetCat.ifasHyp f_p) = ⟨d_a, hd_mem⟩ := by
      rw [hifasH]; exact congrArg Prod.fst huniq
    have hpp : hypPosPart (InvolutiveNonCommSetCat.ifasHyp f_p) = h := by
      rw [hifasH]; exact congrArg Prod.snd huniq
    refine Sigma.ext rfl (heq_of_eq (Prod.ext (congrArg HyperoctahedralPosGroupoid.mkHom hpp) ?_))
    change hypDToDihedralHom (hypDPart (InvolutiveNonCommSetCat.ifasHyp f_p))
      (InvolutiveNonCommSetCat.ifasSimplex f_p) = a
    rw [hdp, hifasS]
    apply dihedralToIFas.map_injective
    exact (dihedralToIFas_hypDToDihedralHom ⟨d_a, hd_mem⟩
      (CyclicCategory.simplexPart a.cyclic)).trans hmap.symm

/-- Exact category factorization `IF(as) = ΔD ∘ H⁺`. -/
noncomputable def ifasDihedralFactorization :
    FunctorHomology.CategoryFactorization dihedralToIFas hypPosToInvolutiveNonComm where
  toA := ⟨fun X => DihedralCategory.mk X.len, fun a => InvolutiveNonCommSetCat.mk a.len,
    fun _ => rfl, fun _ => rfl⟩
  toB := ⟨fun X => HyperoctahedralPosGroupoid.mk X.len,
    fun b => InvolutiveNonCommSetCat.mk b.len, fun _ => rfl, fun _ => rfl⟩
  i_obj_toA _ := rfl
  j_obj_toB _ := rfl
  homEquiv X Y := ifasDihedralFactorEquiv X Y
  homEquiv_symm_eq p := by rcases p with ⟨Z, b, a⟩; rfl

private noncomputable def ifasDihedralOpHomEquiv (X Y : InvolutiveNonCommSetCat) :
    (X ⟶ Y) ≃ Σ Z : InvolutiveNonCommSetCat,
      (HyperoctahedralPosGroupoid.mk X.len ⟶ HyperoctahedralPosGroupoid.mk Z.len) ×
        (op (DihedralCategory.mk Z.len) ⟶ op (DihedralCategory.mk Y.len)) :=
  (ifasDihedralFactorEquiv X Y).trans
    { toFun := fun p => ⟨p.1, (p.2.1, (DihedralCategory.dualInvHom p.2.2).op)⟩
      invFun := fun p => ⟨p.1, (p.2.1, DihedralCategory.dualHom p.2.2.unop)⟩
      left_inv := fun ⟨Z, b, a⟩ => by
        dsimp only; rw [Quiver.Hom.unop_op, DihedralCategory.dualHom_dualInvHom]
      right_inv := fun ⟨Z, b, a⟩ =>
        Sigma.ext rfl (heq_of_eq (Prod.ext rfl
          (Quiver.Hom.unop_inj (DihedralCategory.dualInvHom_dualHom _)))) }

/-- Exact category factorization `IF(as) = ΔDᵒᵖ ∘ H⁺` via Dunn duality. -/
noncomputable def ifasDihedralOpFactorization :
    FunctorHomology.CategoryFactorization dihedralOpToIFas hypPosToInvolutiveNonComm where
  toA := ⟨fun X => op (DihedralCategory.mk X.len),
    fun a => InvolutiveNonCommSetCat.mk a.unop.len, fun _ => rfl, fun a => by cases a; rfl⟩
  toB := ⟨fun X => HyperoctahedralPosGroupoid.mk X.len,
    fun b => InvolutiveNonCommSetCat.mk b.len, fun _ => rfl, fun _ => rfl⟩
  i_obj_toA _ := rfl
  j_obj_toB _ := rfl
  homEquiv X Y := ifasDihedralOpHomEquiv X Y
  homEquiv_symm_eq p := by rcases p with ⟨Z, b, a⟩; rfl

/-! ### 4. Reflexive Embedding `ΔRᵒᵖ ⥤ IΓ(as)` and Factorization `IΓ(as) = ΔRᵒᵖ ∘ H⁺` (Sec. 8) -/

theorem dihedralOpToIFas_map_toFun_zero {m n : ℕ}
    (f : DihedralCategory.mk m ⟶ DihedralCategory.mk n) :
    (dihedralOpToIFas.map f.op :
        InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m).toFun 0 =
      if f.reflect then finOfZMod m (-CyclicCategory.cyclicShift f.cyclic)
      else finOfZMod m (CyclicCategory.cyclicShift f.cyclic) := by
  let c : CyclicCategory.mk m ⟶ CyclicCategory.mk n := f.cyclic
  cases hε : f.reflect
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hf_eq : f = DihedralCategory.cyclicToDihedral.map c :=
      DihedralCategory.hom_ext hε rfl
    have hd : DihedralCategory.dualHom f =
        DihedralCategory.cyclicToDihedral.map (CyclicCategory.dualHom c) :=
      (congrArg (DihedralCategory.dualHom
          (n := DihedralCategory.mk m) (m := DihedralCategory.mk n)) hf_eq).trans
        (dihedral_dualHom_cyclicToDihedral c)
    have hmap : (dihedralOpToIFas.map f.op :
          InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m) =
        InvolutiveNonCommSetCat.nonCommToInvolutive.map (cyclicOpToNonComm.map c.op) := by
      refine (congrArg (dihedralToIFas.map
          (X := DihedralCategory.mk n) (Y := DihedralCategory.mk m)) hd).trans ?_
      exact dihedralToIFas_map_cyclic_mk (CyclicCategory.dualHom c)
    rw [hmap, InvolutiveNonCommSetCat.nonCommToInvolutive_map_toFun]
    exact cyclicOpToNonComm_map_toFun_zero c
  · simp only [↓reduceIte]
    have hf_eq : f = (DihedralCategory.r m).hom ≫ cyclicToDihedralHom c := by
      apply DihedralCategory.hom_ext
      · rw [DihedralCategory.comp_reflect, DihedralCategory.r_hom_reflect,
          cyclicToDihedralHom_reflect]; simp [hε]
      · rw [DihedralCategory.comp_cyclic, DihedralCategory.r_hom_cyclic,
          cyclicToDihedralHom_reflect, cyclicToDihedralHom_cyclic]; simp [c]
    have hd : DihedralCategory.dualHom f =
        (DihedralCategory.r n).hom ≫ DihedralCategory.cyclicToDihedral.map
          ((CyclicCategory.τ n).inv ≫ CyclicCategory.dualHom (CyclicCategory.conjRev c)) :=
      (congrArg (DihedralCategory.dualHom
          (n := DihedralCategory.mk m) (m := DihedralCategory.mk n)) hf_eq).trans
        (dihedral_dualHom_r_comp_cyclic c)
    have hmap : (dihedralOpToIFas.map f.op :
          InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m) =
        InvolutiveNonCommSetCat.ofHypHom (reflGen n) ≫
          (InvolutiveNonCommSetCat.nonCommToInvolutive.map (cyclicToNonComm.map
            ((CyclicCategory.τ n).inv ≫
              CyclicCategory.dualHom (CyclicCategory.conjRev c))) :
            InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m) := by
      refine (congrArg (dihedralToIFas.map
          (X := DihedralCategory.mk n) (Y := DihedralCategory.mk m)) hd).trans ?_
      refine (dihedralToIFas.map_comp _ _).trans ?_
      congr 1
      · exact dihedralToIFas_map_r n
      · exact dihedralToIFas_map_cyclic_mk _
    let f₁ : InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk n :=
      InvolutiveNonCommSetCat.nonCommToInvolutive.map
        (cyclicToNonComm.map (CyclicCategory.τ n).inv)
    let f₂ : InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m :=
      InvolutiveNonCommSetCat.nonCommToInvolutive.map
        (cyclicToNonComm.map (CyclicCategory.dualHom (CyclicCategory.conjRev c)))
    have hmap2 : (InvolutiveNonCommSetCat.nonCommToInvolutive.map (cyclicToNonComm.map
          ((CyclicCategory.τ n).inv ≫ CyclicCategory.dualHom (CyclicCategory.conjRev c))) :
          InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m) = f₁ ≫ f₂ := by
      refine (congrArg (InvolutiveNonCommSetCat.nonCommToInvolutive.map
          (X := NonCommSetCat.mk n) (Y := NonCommSetCat.mk m))
        (cyclicToNonComm.map_comp _ _)).trans ?_
      exact InvolutiveNonCommSetCat.nonCommToInvolutive.map_comp _ _
    have htop : (dihedralOpToIFas.map f.op :
          InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m) =
        InvolutiveNonCommSetCat.ofHypHom (reflGen n) ≫ f₁ ≫ f₂ := by
      refine hmap.trans ?_
      congr 1
    change (dihedralOpToIFas.map f.op :
        InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m).toFun (0 : Fin (n + 1)) = _
    rw [htop]
    change f₂.toFun (f₁.toFun ((InvolutiveNonCommSetCat.ofHypHom (reflGen n)).toFun
      (0 : Fin (n + 1)))) = _
    rw [InvolutiveNonCommSetCat.ofHypHom_toFun, Hyperoctahedral.equivSignedPerm_perm,
      reflGen_right, finRevPerm_apply]
    change (cyclicToNonComm.map (CyclicCategory.dualHom (CyclicCategory.conjRev c))).toFun
      ((cyclicToNonComm.map (CyclicCategory.τ n).inv).toFun (Fin.rev (0 : Fin (n + 1)))) = _
    have hτ : (cyclicToNonComm.map (CyclicCategory.τ n).inv).toFun (Fin.rev (0 : Fin (n + 1))) =
        (0 : Fin (n + 1)) := by
      have hτinv : (CyclicCategory.τ n).inv = (CyclicCategory.τZMod n (-1)).hom := by
        rw [← CyclicCategory.τZMod_one]
        change (CyclicCategory.τZMod n 1).symm.hom = _; rw [CyclicCategory.τZMod_symm]
      rw [hτinv, cyclicToNonComm_map_τZMod]
      change (NonCommSetCat.ofPermHom (cycleSubPerm n (-1))).toFun (Fin.rev (0 : Fin (n + 1))) = 0
      rw [NonCommSetCat.ofPermHom_toFun, cycleSubPerm_apply,
        finOfZMod_neg, sub_neg_eq_add, fin_rev_eq_last_sub, sub_zero]
      apply Fin.ext
      have hl : (Fin.last n : Fin (n + 1)).val = n := Fin.val_last n
      cases n with
      | zero => simp
      | succ n' =>
        have h1 : (finOfZMod (n' + 1) 1).val = 1 := by
          rw [finOfZMod_val]; exact @ZMod.val_one (n' + 2) ⟨by omega⟩
        rw [Fin.val_add, hl, h1, Nat.mod_self, Fin.val_zero]
    have hc : (cyclicToNonComm.map (CyclicCategory.dualHom
          (CyclicCategory.conjRev c))).toFun (0 : Fin (n + 1)) =
        finOfZMod m (-CyclicCategory.cyclicShift c) := by
      have h0 := cyclicOpToNonComm_map_toFun_zero (CyclicCategory.conjRev c)
      rwa [cyclicOpToNonComm_map_def, Quiver.Hom.unop_op,
        CyclicCategory.cyclicShift_conjRev] at h0
    rw [hτ, hc]

theorem dihedralOpToIFas_map_toFun_zero_eq_zero_iff {m n : ℕ}
    (f : DihedralCategory.mk m ⟶ DihedralCategory.mk n) :
    (dihedralOpToIFas.map f.op :
        InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m).toFun 0 = 0 ↔
      CyclicCategory.cyclicShift f.cyclic = 0 := by
  rw [dihedralOpToIFas_map_toFun_zero]
  cases f.reflect
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => ZMod.val_injective (m + 1) (by simpa using congrArg Fin.val h),
      fun h => by rw [h, finOfZMod_zero]; rfl⟩
  · simp only [↓reduceIte]
    exact ⟨fun h => neg_eq_zero.mp (ZMod.val_injective (m + 1)
        (by simpa using congrArg Fin.val h)),
      fun h => by rw [h, neg_zero, finOfZMod_zero]; rfl⟩

private theorem dihedralToIFas_dualHom_toFun_zero_eq_zero_iff {m n : ℕ}
    (f : DihedralCategory.mk m ⟶ DihedralCategory.mk n) :
    (dihedralToIFas.map (DihedralCategory.dualHom f) :
        InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m).toFun 0 = 0 ↔
      CyclicCategory.cyclicShift f.cyclic = 0 :=
  dihedralOpToIFas_map_toFun_zero_eq_zero_iff f

/-- Faithful inclusion `ΔRᵒᵖ ⥤ IΓ(as)` preserving basepoint `0`. -/
@[expose] def reflexiveOpToBasedIFas :
    ReflexiveCategoryᵒᵖ ⥤ BasedInvolutiveNonCommSetCat where
  obj X := BasedInvolutiveNonCommSetCat.mk X.unop.len
  map {X Y} f :=
    let d : DihedralCategory.mk Y.unop.len ⟶ DihedralCategory.mk X.unop.len :=
      ⟨f.unop.reflect, CyclicCategory.ofSimplexHom f.unop.simplex⟩
    { val := dihedralToIFas.map (DihedralCategory.dualHom d)
      zero_eq := by
        have h0 : (dihedralToIFas.map (DihedralCategory.dualHom d) :
            InvolutiveNonCommSetCat.mk X.unop.len ⟶
              InvolutiveNonCommSetCat.mk Y.unop.len).toFun 0 = 0 := by
          rw [dihedralToIFas_dualHom_toFun_zero_eq_zero_iff]
          have := CyclicCategory.cyclicShift_τZMod_comp_toCyclic
            (0 : ZMod (Y.unop.len + 1)) f.unop.simplex
          simpa [d, CyclicCategory.toCyclic_map_def] using this
        exact h0 }
  map_id X := BasedInvolutiveNonCommSetCat.Hom.ext (by
    cases X with | op X => cases X with | mk n =>
    have hid : (⟨(𝟙 (op (ReflexiveCategory.mk n))).unop.reflect,
          CyclicCategory.ofSimplexHom (𝟙 (op (ReflexiveCategory.mk n))).unop.simplex⟩ :
          DihedralCategory.mk n ⟶ DihedralCategory.mk n) = 𝟙 (DihedralCategory.mk n) := by
      apply DihedralCategory.hom_ext <;> simp
    change dihedralToIFas.map (DihedralCategory.dualHom
      (⟨(𝟙 (op (ReflexiveCategory.mk n))).unop.reflect,
        CyclicCategory.ofSimplexHom (𝟙 (op (ReflexiveCategory.mk n))).unop.simplex⟩ :
          DihedralCategory.mk n ⟶ DihedralCategory.mk n)) = _
    rw [hid, DihedralCategory.dualHom_id, dihedralToIFas.map_id,
      BasedInvolutiveNonCommSetCat.id_val]; rfl)
  map_comp {X Y Z} f g := BasedInvolutiveNonCommSetCat.Hom.ext (by
    let d₁ : DihedralCategory.mk Y.unop.len ⟶ DihedralCategory.mk X.unop.len :=
      ⟨f.unop.reflect, CyclicCategory.ofSimplexHom f.unop.simplex⟩
    let d₂ : DihedralCategory.mk Z.unop.len ⟶ DihedralCategory.mk Y.unop.len :=
      ⟨g.unop.reflect, CyclicCategory.ofSimplexHom g.unop.simplex⟩
    let d₁₂ : DihedralCategory.mk Z.unop.len ⟶ DihedralCategory.mk X.unop.len :=
      ⟨(g.unop ≫ f.unop).reflect, CyclicCategory.ofSimplexHom (g.unop ≫ f.unop).simplex⟩
    have hd12 : d₁₂ = d₂ ≫ d₁ := by
      apply DihedralCategory.hom_ext
      · rfl
      · cases hf : f.unop.reflect <;> simp [d₁, d₂, d₁₂, hf]
    change dihedralToIFas.map (DihedralCategory.dualHom d₁₂) =
      dihedralToIFas.map (DihedralCategory.dualHom d₁) ≫
        dihedralToIFas.map (DihedralCategory.dualHom d₂)
    rw [hd12, DihedralCategory.dualHom_comp, dihedralToIFas.map_comp])

@[simp] theorem reflexiveOpToBasedIFas_obj (X : ReflexiveCategoryᵒᵖ) :
    reflexiveOpToBasedIFas.obj X = BasedInvolutiveNonCommSetCat.mk X.unop.len := rfl

theorem reflexiveOpToBasedIFas_comp_basedToInvolutive :
    reflexiveOpToBasedIFas ⋙ BasedInvolutiveNonCommSetCat.basedToInvolutive =
      DihedralCategory.reflexiveToDihedral.op ⋙ dihedralOpToIFas :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun {X Y} f => by
    cases X with | op X => cases Y with | op Y =>
    cases X with | mk n => cases Y with | mk m =>
    change (reflexiveOpToBasedIFas.map f).val =
      eqToHom rfl ≫
        (DihedralCategory.reflexiveToDihedral.op ⋙ dihedralOpToIFas).map f ≫
        eqToHom rfl
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; rfl

instance instFaithfulReflexiveOpToBasedIFas : reflexiveOpToBasedIFas.Faithful where
  map_injective {X Y} f₁ f₂ h := by
    have hv := congrArg BasedInvolutiveNonCommSetCat.Hom.val h
    have hd : DihedralCategory.dualHom
        (⟨f₁.unop.reflect, CyclicCategory.ofSimplexHom f₁.unop.simplex⟩ :
          DihedralCategory.mk Y.unop.len ⟶ DihedralCategory.mk X.unop.len) =
      DihedralCategory.dualHom
        (⟨f₂.unop.reflect, CyclicCategory.ofSimplexHom f₂.unop.simplex⟩ :
          DihedralCategory.mk Y.unop.len ⟶ DihedralCategory.mk X.unop.len) :=
      dihedralToIFas.map_injective hv
    have hinv := congrArg DihedralCategory.dualInvHom hd
    rw [DihedralCategory.dualInvHom_dualHom, DihedralCategory.dualInvHom_dualHom] at hinv
    exact Quiver.Hom.unop_inj (ReflexiveCategory.hom_ext
      (CyclicCategory.toCyclic.map_injective (congrArg DihedralCategory.Hom.cyclic hinv))
      (congrArg DihedralCategory.Hom.reflect hinv))

theorem reflexiveOpToBasedIFas_map_refl (n : ℕ) :
    let u : InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk n :=
      (reflexiveOpToBasedIFas.map (ReflexiveCategory.refl n).hom.op).val
    (∀ j : Fin (n + 1), u.toFun j = DihedralCategory.dunnREval n j) ∧
      (∀ j : Fin (n + 1), u.sign j = true) ∧
      (∀ j₁ j₂ : Fin (n + 1), ¬ u.lt j₁ j₂) := by
  intro u
  have hu : u = InvolutiveNonCommSetCat.ofHypHom (reflGen n) ≫
      InvolutiveNonCommSetCat.ofHypHom
        (Hyperoctahedral.inclPerm (n + 1) (cycleSubPerm n (-1))) := by
    have hr : (⟨(ReflexiveCategory.refl n).hom.op.unop.reflect,
          CyclicCategory.ofSimplexHom (ReflexiveCategory.refl n).hom.op.unop.simplex⟩ :
          DihedralCategory.mk n ⟶ DihedralCategory.mk n) = (DihedralCategory.r n).hom := by
      apply DihedralCategory.hom_ext <;> simp
    have hs : DihedralCategory.dualHom (DihedralCategory.r n).hom =
        (DihedralCategory.r n).hom ≫
          (⟨false, (CyclicCategory.τ n).inv⟩ :
            DihedralCategory.mk n ⟶ DihedralCategory.mk n) := by
      rw [DihedralCategory.dualHom_r, ← DihedralCategory.s_hom_eq, DihedralCategory.s_hom_eq_inv]
      apply DihedralCategory.hom_ext <;> simp
    have hτinv : (CyclicCategory.τ n).inv = (CyclicCategory.τZMod n (-1)).hom := by
      rw [← CyclicCategory.τZMod_one]
      change (CyclicCategory.τZMod n 1).symm.hom = _; rw [CyclicCategory.τZMod_symm]
    have hu_eq : u = dihedralToIFas.map (DihedralCategory.dualHom (DihedralCategory.r n).hom) := by
      change dihedralToIFas.map (DihedralCategory.dualHom _) = _
      exact congrArg (dihedralToIFas.map ∘ DihedralCategory.dualHom) hr
    have hcyc : (DihedralCategory.r n).hom ≫
          (⟨false, (CyclicCategory.τ n).inv⟩ : DihedralCategory.mk n ⟶ DihedralCategory.mk n) =
        (DihedralCategory.r n).hom ≫
          DihedralCategory.cyclicToDihedral.map (CyclicCategory.τ n).inv := rfl
    have hu_comp : dihedralToIFas.map (DihedralCategory.dualHom (DihedralCategory.r n).hom) =
        InvolutiveNonCommSetCat.ofHypHom (reflGen n) ≫
          (InvolutiveNonCommSetCat.nonCommToInvolutive.map
            (cyclicToNonComm.map (CyclicCategory.τ n).inv) :
            InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk n) := by
      refine (congrArg dihedralToIFas.map (hs.trans hcyc)).trans ?_
      refine (dihedralToIFas.map_comp _ _).trans ?_
      congr 1
      · exact dihedralToIFas_map_r n
      · exact dihedralToIFas_map_cyclic_mk (CyclicCategory.τ n).inv
    rw [hu_eq, hu_comp, hτinv, cyclicToNonComm_map_τZMod]
    congr 1
    refine InvolutiveNonCommSetCat.hom_ext ?_ ?_ ?_
    · funext j
      exact (fun k : Fin (n + 1) => by simp :
        ∀ k : Fin (n + 1), (NonCommSetCat.ofPermHom (cycleSubPerm n (-1))).toFun k =
          (InvolutiveNonCommSetCat.ofHypHom
            (Hyperoctahedral.inclPerm (n + 1) (cycleSubPerm n (-1)))).toFun k) j
    · funext j
      exact (fun k : Fin (n + 1) => by simp :
        ∀ k : Fin (n + 1), false = (InvolutiveNonCommSetCat.ofHypHom
          (Hyperoctahedral.inclPerm (n + 1) (cycleSubPerm n (-1)))).sign k) j
    · intro j₁ j₂
      exact (fun k₁ k₂ : Fin (n + 1) => by simp :
        ∀ k₁ k₂ : Fin (n + 1),
          (NonCommSetCat.ofPermHom (cycleSubPerm n (-1))).lt k₁ k₂ ↔
            (InvolutiveNonCommSetCat.ofHypHom
              (Hyperoctahedral.inclPerm (n + 1) (cycleSubPerm n (-1)))).lt k₁ k₂) j₁ j₂
  refine ⟨fun j => ?_, fun j => ?_, fun j₁ j₂ => ?_⟩
  · rw [hu, InvolutiveNonCommSetCat.comp_toFun, Function.comp_apply,
      InvolutiveNonCommSetCat.ofHypHom_toFun, InvolutiveNonCommSetCat.ofHypHom_toFun,
      Hyperoctahedral.equivSignedPerm_perm, Hyperoctahedral.equivSignedPerm_perm, reflGen_right,
      Hyperoctahedral.right_inclPerm, finRevPerm_apply, cycleSubPerm_apply, finOfZMod_neg,
      sub_neg_eq_add]
    by_cases hj : j = 0
    · subst hj; rw [DihedralCategory.dunnREval_zero, fin_rev_eq_last_sub, sub_zero]
      apply Fin.ext; cases n with
      | zero => simp
      | succ n' =>
        have h1 : (finOfZMod (n' + 1) 1).val = 1 := by
          rw [finOfZMod_val]; exact @ZMod.val_one (n' + 2) ⟨by omega⟩
        rw [Fin.val_add, Fin.val_last, h1, Nat.mod_self, Fin.val_zero]
    · have hpos : 0 < j.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
      apply Fin.ext; rw [DihedralCategory.dunnREval_of_pos hpos]
      cases n with
      | zero => omega
      | succ n' =>
        have h1 : (finOfZMod (n' + 1) 1).val = 1 := by
          rw [finOfZMod_val]; exact @ZMod.val_one (n' + 2) ⟨by omega⟩
        have hlt := j.isLt
        rw [Fin.val_add, Fin.val_rev, h1, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [hu]; simp only [InvolutiveNonCommSetCat.comp_sign, InvolutiveNonCommSetCat.ofHypHom_sign,
      Hyperoctahedral.equivSignedPerm_sign, reflGen_left, Hyperoctahedral.left_inclPerm,
      Pi.one_apply]; simp
  · rw [hu, InvolutiveNonCommSetCat.comp_lt]
    simp [InvolutiveNonCommSetCat.ofHypHom_lt]

private lemma igamma_invFun_eq {n m : ℕ} (h : HyperoctahedralPosSubgroup n)
    (a : op (ReflexiveCategory.mk n) ⟶ op (ReflexiveCategory.mk m))
    (h1 : BasedInvolutiveNonCommSetCat.mk n =
      BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive.obj (HyperoctahedralPosGroupoid.mk n))
    (h2 : BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive.obj
        (HyperoctahedralPosGroupoid.mk n) =
      BasedInvolutiveNonCommSetCat.mk n)
    (h3 : BasedInvolutiveNonCommSetCat.mk n =
      reflexiveOpToBasedIFas.obj (op (ReflexiveCategory.mk n)))
    (h4 : reflexiveOpToBasedIFas.obj (op (ReflexiveCategory.mk m)) =
      BasedInvolutiveNonCommSetCat.mk m) :
    ((eqToHom h1 ≫
        BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive.map
          (HyperoctahedralPosGroupoid.mkHom h) ≫ eqToHom h2) ≫
      (eqToHom h3 ≫ reflexiveOpToBasedIFas.map a ≫ eqToHom h4)).val =
      InvolutiveNonCommSetCat.ofHypHom (h : Hyperoctahedral (n + 1)) ≫
        (reflexiveOpToBasedIFas.map a).val := by
  have hf1 : (BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive.map
        (HyperoctahedralPosGroupoid.mkHom h)).val =
      InvolutiveNonCommSetCat.ofHypHom (h : Hyperoctahedral (n + 1)) := by
    apply InvolutiveNonCommSetCat.hom_ext
    · funext j; apply Fin.ext
      change (Fin.cast rfl ((Hyperoctahedral.equivSignedPerm (n + 1)
        (h : Hyperoctahedral (n + 1))).perm j)).val = _
      simp
    · funext j; rfl
    · intro _ _; rfl
  let f1 : BasedInvolutiveNonCommSetCat.mk n ⟶ BasedInvolutiveNonCommSetCat.mk n :=
    BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive.map (HyperoctahedralPosGroupoid.mkHom h)
  let f2 : BasedInvolutiveNonCommSetCat.mk n ⟶ BasedInvolutiveNonCommSetCat.mk m :=
    reflexiveOpToBasedIFas.map a
  have hcomp : (eqToHom h1 ≫ f1 ≫ eqToHom h2) ≫ (eqToHom h3 ≫ f2 ≫ eqToHom h4) = f1 ≫ f2 := by
    change (𝟙 _ ≫ f1 ≫ 𝟙 _) ≫ (𝟙 _ ≫ f2 ≫ 𝟙 _) = f1 ≫ f2
    simp only [Category.id_comp, Category.comp_id]
  change ((eqToHom h1 ≫ f1 ≫ eqToHom h2) ≫ (eqToHom h3 ≫ f2 ≫ eqToHom h4)).val = _
  rw [hcomp, BasedInvolutiveNonCommSetCat.comp_val, hf1]; rfl

private lemma igamma_left_aux {n m : ℕ}
    (u : BasedInvolutiveNonCommSetCat.mk n ⟶ BasedInvolutiveNonCommSetCat.mk m)
    (Z : InvolutiveNonCommSetCat)
    (b : HyperoctahedralPosGroupoid.mk n ⟶ HyperoctahedralPosGroupoid.mk Z.len)
    (a : op (DihedralCategory.mk Z.len) ⟶ op (DihedralCategory.mk m))
    (hfac : u.val =
      (eqToHom (hypPosToInvolutiveNonComm_obj (HyperoctahedralPosGroupoid.mk n)).symm ≫
          hypPosToInvolutiveNonComm.map b ≫
          eqToHom (hypPosToInvolutiveNonComm_obj (HyperoctahedralPosGroupoid.mk Z.len))) ≫
        (eqToHom (dihedralToIFas_obj (DihedralCategory.mk Z.len)).symm ≫
          dihedralToIFas.map (DihedralCategory.dualHom a.unop) ≫
          eqToHom (dihedralToIFas_obj (DihedralCategory.mk m)))) :
    ((eqToHom (BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive_obj
          (HyperoctahedralPosGroupoid.mk n)).symm ≫
          BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive.map b ≫
          eqToHom (BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive_obj
            (HyperoctahedralPosGroupoid.mk Z.len))) ≫
        (eqToHom (reflexiveOpToBasedIFas_obj (op (ReflexiveCategory.mk Z.len))).symm ≫
          reflexiveOpToBasedIFas.map
            (Quiver.Hom.op (⟨CyclicCategory.simplexPart a.unop.cyclic, a.unop.reflect⟩ :
              ReflexiveCategory.mk m ⟶ ReflexiveCategory.mk Z.len)) ≫
          eqToHom (reflexiveOpToBasedIFas_obj (op (ReflexiveCategory.mk m))))).val = u.val := by
  cases Z with | mk l =>
  rcases b with ⟨hl, hmem⟩
  dsimp only [InvolutiveNonCommSetCat.len_mk, HyperoctahedralPosGroupoid.len_mk] at hl
  subst hl
  dsimp only [InvolutiveNonCommSetCat.len_mk] at hmem a hfac
  have hrew := ifasDihedral_invFun_eq hmem (DihedralCategory.dualHom a.unop)
    (hypPosToInvolutiveNonComm_obj (HyperoctahedralPosGroupoid.mk n)).symm
    (hypPosToInvolutiveNonComm_obj (HyperoctahedralPosGroupoid.mk n))
    (dihedralToIFas_obj (DihedralCategory.mk n)).symm
    (dihedralToIFas_obj (DihedralCategory.mk m))
  have hfac_simp : u.val =
      InvolutiveNonCommSetCat.ofHypHom (hmem : Hyperoctahedral (n + 1)) ≫
        (dihedralOpToIFas.map a :
          InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m) :=
    hfac.trans hrew
  have ha0 : (dihedralOpToIFas.map a :
      InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m).toFun 0 = 0 := by
    have hz1 : (InvolutiveNonCommSetCat.ofHypHom (hmem : Hyperoctahedral (n + 1)) ≫
        (dihedralOpToIFas.map a :
          InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m)).toFun
        (0 : Fin (n + 1)) = 0 := by
      rw [← hfac_simp]; exact u.zero_eq
    change (dihedralOpToIFas.map a :
        InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m).toFun
      ((InvolutiveNonCommSetCat.ofHypHom (hmem : Hyperoctahedral (n + 1))).toFun
        (0 : Fin (n + 1))) = 0 at hz1
    rw [InvolutiveNonCommSetCat.ofHypHom_toFun, Hyperoctahedral.equivSignedPerm_perm,
      (mem_hyperoctahedralPosSubgroup_iff.mp hmem.prop).1] at hz1
    exact hz1
  have hsh : CyclicCategory.cyclicShift a.unop.cyclic = 0 :=
    (dihedralOpToIFas_map_toFun_zero_eq_zero_iff a.unop).mp ha0
  have ha_refl : (⟨a.unop.reflect,
        CyclicCategory.ofSimplexHom (CyclicCategory.simplexPart a.unop.cyclic)⟩ :
        DihedralCategory.mk m ⟶ DihedralCategory.mk n) = a.unop := by
    apply DihedralCategory.hom_ext
    · rfl
    · change CyclicCategory.ofSimplexHom (CyclicCategory.simplexPart a.unop.cyclic) = _
      have hcyc := CyclicCategory.eq_τZMod_comp_toCyclic a.unop.cyclic
      rw [hsh, CyclicCategory.τZMod_zero, Iso.refl_hom] at hcyc
      change a.unop.cyclic = 𝟙 (CyclicCategory.mk m) ≫
        CyclicCategory.ofSimplexHom (CyclicCategory.simplexPart a.unop.cyclic) at hcyc
      rw [Category.id_comp] at hcyc
      exact hcyc.symm
  let r_op : op (ReflexiveCategory.mk n) ⟶ op (ReflexiveCategory.mk m) :=
    Quiver.Hom.op (⟨CyclicCategory.simplexPart a.unop.cyclic, a.unop.reflect⟩ :
      ReflexiveCategory.mk m ⟶ ReflexiveCategory.mk n)
  have hmap : (reflexiveOpToBasedIFas.map r_op).val =
      (dihedralOpToIFas.map a :
        InvolutiveNonCommSetCat.mk n ⟶ InvolutiveNonCommSetCat.mk m) := by
    change dihedralToIFas.map (DihedralCategory.dualHom
      (⟨a.unop.reflect, CyclicCategory.ofSimplexHom
        (CyclicCategory.simplexPart a.unop.cyclic)⟩ :
          DihedralCategory.mk m ⟶ DihedralCategory.mk n)) = _
    rw [ha_refl]; rfl
  have hinv_eq := igamma_invFun_eq hmem r_op
    (BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive_obj
      (HyperoctahedralPosGroupoid.mk n)).symm
    (BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive_obj
      (HyperoctahedralPosGroupoid.mk n))
    (reflexiveOpToBasedIFas_obj (op (ReflexiveCategory.mk n))).symm
    (reflexiveOpToBasedIFas_obj (op (ReflexiveCategory.mk m)))
  exact hinv_eq.trans ((congrArg
    (InvolutiveNonCommSetCat.ofHypHom (hmem : Hyperoctahedral (n + 1)) ≫ ·) hmap).trans
    hfac_simp.symm)

private noncomputable def igammaHomEquiv (X Y : BasedInvolutiveNonCommSetCat) :
    (X ⟶ Y) ≃ Σ Z : BasedInvolutiveNonCommSetCat,
      (HyperoctahedralPosGroupoid.mk X.len ⟶ HyperoctahedralPosGroupoid.mk Z.len) ×
        (op (ReflexiveCategory.mk Z.len) ⟶ op (ReflexiveCategory.mk Y.len)) where
  toFun u :=
    let p := ifasDihedralOpHomEquiv
      (InvolutiveNonCommSetCat.mk X.len) (InvolutiveNonCommSetCat.mk Y.len) u.val
    ⟨BasedInvolutiveNonCommSetCat.mk p.1.len, (p.2.1,
      Quiver.Hom.op (⟨CyclicCategory.simplexPart p.2.2.unop.cyclic, p.2.2.unop.reflect⟩ :
        ReflexiveCategory.mk Y.len ⟶ ReflexiveCategory.mk p.1.len))⟩
  invFun p :=
    (eqToHom (BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive_obj
        (HyperoctahedralPosGroupoid.mk X.len)).symm ≫
        BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive.map p.2.1 ≫
        eqToHom (BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive_obj
          (HyperoctahedralPosGroupoid.mk p.1.len))) ≫
      (eqToHom (reflexiveOpToBasedIFas_obj (op (ReflexiveCategory.mk p.1.len))).symm ≫
        reflexiveOpToBasedIFas.map p.2.2 ≫
        eqToHom (reflexiveOpToBasedIFas_obj (op (ReflexiveCategory.mk Y.len))))
  left_inv u := by
    cases X with | mk n => cases Y with | mk m =>
    apply BasedInvolutiveNonCommSetCat.Hom.ext; dsimp only
    let q := ifasDihedralOpHomEquiv
      (InvolutiveNonCommSetCat.mk n) (InvolutiveNonCommSetCat.mk m) u.val
    exact igamma_left_aux u q.1 q.2.1 q.2.2 ((ifasDihedralOpHomEquiv
      (InvolutiveNonCommSetCat.mk n) (InvolutiveNonCommSetCat.mk m)).left_inv u.val).symm
  right_inv p := by
    rcases p with ⟨Z, b, a⟩
    cases X with | mk n => cases Y with | mk m => cases Z with | mk l =>
    rcases b with ⟨hb, h⟩
    dsimp only [BasedInvolutiveNonCommSetCat.len_mk, HyperoctahedralPosGroupoid.len_mk] at hb
    subst hb
    dsimp only [BasedInvolutiveNonCommSetCat.len_mk, ReflexiveCategory.len_mk] at h a
    let da : op (DihedralCategory.mk n) ⟶ op (DihedralCategory.mk m) :=
      Quiver.Hom.op (⟨a.unop.reflect, CyclicCategory.ofSimplexHom a.unop.simplex⟩ :
        DihedralCategory.mk m ⟶ DihedralCategory.mk n)
    have h_ifas := (ifasDihedralOpHomEquiv
      (InvolutiveNonCommSetCat.mk n) (InvolutiveNonCommSetCat.mk m)).right_inv
      ⟨InvolutiveNonCommSetCat.mk n, (HyperoctahedralPosGroupoid.mkHom h, da)⟩
    let u0 : BasedInvolutiveNonCommSetCat.mk n ⟶ BasedInvolutiveNonCommSetCat.mk m :=
      (eqToHom (BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive_obj
          (HyperoctahedralPosGroupoid.mk n)).symm ≫
        BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive.map
          (HyperoctahedralPosGroupoid.mkHom h) ≫
        eqToHom (BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive_obj
          (HyperoctahedralPosGroupoid.mk n))) ≫
      (eqToHom (reflexiveOpToBasedIFas_obj (op (ReflexiveCategory.mk n))).symm ≫
        reflexiveOpToBasedIFas.map a ≫
        eqToHom (reflexiveOpToBasedIFas_obj (op (ReflexiveCategory.mk m))))
    have h_val : u0.val =
        (ifasDihedralOpHomEquiv
          (InvolutiveNonCommSetCat.mk n) (InvolutiveNonCommSetCat.mk m)).symm
          ⟨InvolutiveNonCommSetCat.mk n, (HyperoctahedralPosGroupoid.mkHom h, da)⟩ :=
      (igamma_invFun_eq h a _ _ _ _).trans
        (ifasDihedral_invFun_eq h (DihedralCategory.dualHom da.unop) _ _ _ _).symm
    have h_p : ifasDihedralOpHomEquiv
        (InvolutiveNonCommSetCat.mk n) (InvolutiveNonCommSetCat.mk m) u0.val =
        ⟨InvolutiveNonCommSetCat.mk n, (HyperoctahedralPosGroupoid.mkHom h, da)⟩ :=
      (congrArg (ifasDihedralOpHomEquiv
        (InvolutiveNonCommSetCat.mk n) (InvolutiveNonCommSetCat.mk m)) h_val).trans h_ifas
    let q := ifasDihedralOpHomEquiv
      (InvolutiveNonCommSetCat.mk n) (InvolutiveNonCommSetCat.mk m) u0.val
    let lhs : Σ Z : BasedInvolutiveNonCommSetCat,
        (HyperoctahedralPosGroupoid.mk n ⟶ HyperoctahedralPosGroupoid.mk Z.len) ×
          (op (ReflexiveCategory.mk Z.len) ⟶ op (ReflexiveCategory.mk m)) :=
      ⟨BasedInvolutiveNonCommSetCat.mk q.1.len, (q.2.1,
        Quiver.Hom.op (⟨CyclicCategory.simplexPart q.2.2.unop.cyclic, q.2.2.unop.reflect⟩ :
          ReflexiveCategory.mk m ⟶ ReflexiveCategory.mk q.1.len))⟩
    let rhs : Σ Z : BasedInvolutiveNonCommSetCat,
        (HyperoctahedralPosGroupoid.mk n ⟶ HyperoctahedralPosGroupoid.mk Z.len) ×
          (op (ReflexiveCategory.mk Z.len) ⟶ op (ReflexiveCategory.mk m)) :=
      ⟨BasedInvolutiveNonCommSetCat.mk n, (HyperoctahedralPosGroupoid.mkHom h, a)⟩
    change lhs = rhs
    dsimp only [lhs, rhs, q]; rw [h_p]
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
    apply Quiver.Hom.unop_inj; apply ReflexiveCategory.hom_ext
    · change CyclicCategory.simplexPart (CyclicCategory.ofSimplexHom a.unop.simplex) = _
      have hsp := CyclicCategory.simplexPart_τZMod_comp_toCyclic
        (0 : ZMod (m + 1)) a.unop.simplex
      simpa [CyclicCategory.toCyclic_map_def] using hsp
    · rfl

/-- Exact category factorization `IΓ(as) = ΔRᵒᵖ ∘ H⁺` of based involutive
non-commutative sets. -/
noncomputable def igammaFactorization :
    FunctorHomology.CategoryFactorization
      reflexiveOpToBasedIFas BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive where
  toA := ⟨fun X => op (ReflexiveCategory.mk X.len),
    fun a => BasedInvolutiveNonCommSetCat.mk a.unop.len, fun _ => rfl, fun a => by cases a; rfl⟩
  toB := ⟨fun X => HyperoctahedralPosGroupoid.mk X.len,
    fun b => BasedInvolutiveNonCommSetCat.mk b.len, fun _ => rfl, fun _ => rfl⟩
  i_obj_toA _ := rfl
  j_obj_toB _ := rfl
  homEquiv X Y := igammaHomEquiv X Y
  homEquiv_symm_eq p := by rcases p with ⟨Z, b, a⟩; rfl

end Papers.arxiv_2401_12884
