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

public import Papers.arxiv_2401_12884.DihedralLodayAndBridges
public import PaperLib.AlgebraicTopology.SimplexCategory.PirashviliRichter
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Pirashvili--Richter-Type Theorems for Dihedral and Reflexive Homology (Sections 5, 7, 9, 10)

This module formalizes the remaining definitions and main theorems of Graves (`arXiv:2401.12884`):
* **Section 5** (`pirashviliRichter_fas_iso`, `pirashviliRichter_gamma_iso`): Pirashvili
  and Richter's theorems (`[PR02, 1.3]`) identifying cyclic/Hochschild homology over `F(as)` and
  `Γ(as)`.
* **Lemma 7.1** (`ifasSimplicialFactorization`): `IF(as) = Δ ∘ H` via `ΔH ≅ IF(as)`.
* **Section 9** (`functorB`, `functorBDeltaH`, `dihedralHomology_iso_ifas`,
  `dihedralHomology_iso_deltaH`, `dihedralHomologyAlg_iso_ifas`, `dihedralHomologyAlg_iso_deltaH`):
  Definition 9.1, Theorem 9.2, and Corollary 9.3.
* **Section 10** (`functorBPrime`, `reflexiveHomology_iso_igamma`,
  `reflexiveHomologyAlg_iso_igamma`): Theorem 10.1 and Corollary 10.2.
* Non-vacuity witness on the noncommutative involutive `ℤ`-algebra `Matrix (Fin 2) (Fin 2) ℤ`
  with conjugate transpose (transpose).
-/

public section

namespace Papers.arxiv_2401_12884

open CategoryTheory Opposite PaperLib.CategoryTheory

/-! ### 1. Pirashvili--Richter Theorems and `IF(as) = Δ ∘ H` (Section 5, Lemma 7.1) -/

section PirashviliRichterAndLemma71

universe r w

open scoped CategoryTheory.FunctorHomology in
/-- Pirashvili--Richter functor homology isomorphism for `F(as)`:
`Tor_n^{ΔCᵒᵖ}(k*, T ∘ i₁) ≅ Tor_n^{F(as)}(b, T)`. -/
noncomputable def pirashviliRichter_fas_iso (k : Type w) [CommRing k] [Small.{r} k]
    (n : ℕ) (T : FunctorHomology.CMod.{r} NonCommSetCat k) :
    (FunctorHomology.functorTor.{r} CyclicCategoryᵒᵖ k n
        (FunctorHomology.constFunctor.{r} CyclicCategoryᵒᵖ k)).obj
        ((FunctorHomology.restrictLeft.{r} k cyclicOpToNonComm).obj T) ≅
      (FunctorHomology.functorTor.{r} NonCommSetCat k n
        (pirashviliRichterRightModule.{r} k)).obj T :=
  (pirashviliRichterFasIso.{r} k n T).symm

open scoped CategoryTheory.FunctorHomology in
/-- Pirashvili--Richter functor homology isomorphism for `Γ(as)`:
`Tor_n^{Δᵒᵖ}(k*, F ∘ i₂) ≅ Tor_n^{Γ(as)}(b̄, F)`. -/
noncomputable def pirashviliRichter_gamma_iso (k : Type w) [CommRing k] [Small.{r} k]
    (n : ℕ) (F : FunctorHomology.CMod.{r} BasedNonCommSetCat k) :
    (FunctorHomology.functorTor.{r} SimplexCategoryᵒᵖ k n
        (FunctorHomology.constFunctor.{r} SimplexCategoryᵒᵖ k)).obj
        ((FunctorHomology.restrictLeft.{r} k simplexOpToBasedNonComm).obj F) ≅
      (FunctorHomology.functorTor.{r} BasedNonCommSetCat k n
        (pirashviliRichterBasedRightModule.{r} k)).obj F :=
  (pirashviliRichterGammaIso.{r} k n F).symm

/-- Exact category factorization `IF(as) = Δ ∘ H`. -/
@[expose] noncomputable def ifasSimplicialFactorization :
    FunctorHomology.CategoryFactorization
      InvolutiveNonCommSetCat.toInvolutiveNonComm
      InvolutiveNonCommSetCat.hypToInvolutiveNonComm :=
  InvolutiveNonCommSetCat.ifasFactorization

end PirashviliRichterAndLemma71

/-! ### 2. The Right Module `B` and Dihedral Homology Theorems (Section 9) -/

section DihedralTheorems

universe r w

private lemma ifas_toB_eq (Z : InvolutiveNonCommSetCat) :
    ifasDihedralOpFactorization.toB Z = HyperoctahedralPosGroupoid.mk Z.len := by
  have hobj : hypPosToInvolutiveNonComm.obj (HyperoctahedralPosGroupoid.mk Z.len) = Z := by
    rw [hypPosToInvolutiveNonComm_obj]
  rw [← hobj]
  exact ifasDihedralOpFactorization.toB_j_obj_eq (HyperoctahedralPosGroupoid.mk Z.len)

private lemma igamma_toB_eq (Z : BasedInvolutiveNonCommSetCat) :
    igammaFactorization.toB Z = HyperoctahedralPosGroupoid.mk Z.len := by
  have hobj : BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive.obj
      (HyperoctahedralPosGroupoid.mk Z.len) = Z := by
    rw [BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive_obj]
  rw [← hobj]
  exact igammaFactorization.toB_j_obj_eq (HyperoctahedralPosGroupoid.mk Z.len)

private lemma ifas_toA_eq (Z : InvolutiveNonCommSetCat) :
    ifasDihedralOpFactorization.toA Z = op (DihedralCategory.mk Z.len) := by
  have hobj : dihedralOpToIFas.obj (op (DihedralCategory.mk Z.len)) = Z := by
    rw [dihedralOpToIFas_obj]
  rw [← hobj]
  exact ifasDihedralOpFactorization.toA_i_obj_eq (op (DihedralCategory.mk Z.len))

private lemma igamma_toA_eq (Z : BasedInvolutiveNonCommSetCat) :
    igammaFactorization.toA Z = op (ReflexiveCategory.mk Z.len) := by
  have hobj : reflexiveOpToBasedIFas.obj (op (ReflexiveCategory.mk Z.len)) = Z := by
    rw [reflexiveOpToBasedIFas_obj]
  rw [← hobj]
  exact igammaFactorization.toA_i_obj_eq (op (ReflexiveCategory.mk Z.len))

open scoped CategoryTheory.FunctorHomology in
/-- Right `IF(as)`-module `B : IF(as)ᵒᵖ ⥤ Mod_k` with `B([n]) = k[⨆_m Hom_{H⁺}([m], [n])]`
and pre-composition action induced by `IF(as) = ΔDᵒᵖ ∘ H⁺`. -/
@[expose] noncomputable def functorB (k : Type w) [CommRing k] [Small.{r} k] :
    FunctorHomology.ModC.{r} InvolutiveNonCommSetCat k :=
  ifasDihedralOpFactorization.groupoidRightModule.{r} k

open scoped CategoryTheory.FunctorHomology in
/-- Right `ΔH`-module `B : ΔHᵒᵖ ⥤ Mod_k` obtained by pre-composing `functorB k` with the
opposite of `ΔH ≌ IF(as)`. -/
@[expose] noncomputable def functorBDeltaH (k : Type w) [CommRing k] [Small.{r} k] :
    FunctorHomology.ModC.{r} HyperoctahedralCategory k :=
  HyperoctahedralCategory.hyperoctahedralEquivIFas.functor.op ⋙ functorB.{r} k

private noncomputable def sigmaPosEquiv (n : ℕ) :
    (Σ Z : InvolutiveNonCommSetCat,
        ifasDihedralOpFactorization.toB Z ⟶
          ifasDihedralOpFactorization.toB (InvolutiveNonCommSetCat.mk n)) ≃
      (Σ m : ℕ, HyperoctahedralPosGroupoid.mk m ⟶ HyperoctahedralPosGroupoid.mk n) where
  toFun p :=
    ⟨p.1.len,
      eqToHom (ifas_toB_eq p.1).symm ≫ p.2 ≫
        eqToHom (ifas_toB_eq (InvolutiveNonCommSetCat.mk n))⟩
  invFun q :=
    ⟨InvolutiveNonCommSetCat.mk q.1,
      eqToHom (ifas_toB_eq (InvolutiveNonCommSetCat.mk q.1)) ≫ q.2 ≫
        eqToHom (ifas_toB_eq (InvolutiveNonCommSetCat.mk n)).symm⟩
  left_inv p := by
    cases p with | mk Z h => cases Z with | mk l =>
    refine Sigma.ext rfl (heq_of_eq ?_)
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  right_inv q := by
    cases q with | mk m h =>
    dsimp only
    refine Sigma.ext rfl (heq_of_eq ?_)
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

private noncomputable def finsuppLCongr {α β : Type*} {k : Type w} {M N : Type*}
    [CommRing k] [AddCommMonoid M] [AddCommMonoid N] [Module k M] [Module k N]
    (eα : α ≃ β) (eM : M ≃ₗ[k] N) : (α →₀ M) ≃ₗ[k] (β →₀ N) :=
  (Finsupp.domLCongr (R := k) (M := M) eα).trans (Finsupp.mapRange.linearEquiv eM)

/-- Explicit presentation `B([n]) ≃ₗ[k] k[⨆_m Hom_{H⁺}([m], [n])]` for `functorB`. -/
noncomputable def functorB_obj_equiv (k : Type w) [CommRing k] [Small.{r} k] (n : ℕ) :
    (functorB.{r} k).obj (op (InvolutiveNonCommSetCat.mk n)) ≃ₗ[k]
      ((Σ m : ℕ, HyperoctahedralPosGroupoid.mk m ⟶ HyperoctahedralPosGroupoid.mk n) →₀ k) :=
  finsuppLCongr
    ((@equivShrink _ (ifasDihedralOpFactorization.smallSigmaBGroupoid.{r}
        (InvolutiveNonCommSetCat.mk n))).symm.trans (sigmaPosEquiv n))
    (Shrink.linearEquiv k k : Shrink.{r} k ≃ₗ[k] k)

theorem functorB_map_single (k : Type w) [CommRing k] [Small.{r} k]
    {X Y : InvolutiveNonCommSetCatᵒᵖ} (f : X ⟶ Y)
    (s : @Shrink.{r} (Σ Z : InvolutiveNonCommSetCat,
        ifasDihedralOpFactorization.toB Z ⟶ ifasDihedralOpFactorization.toB X.unop)
      (ifasDihedralOpFactorization.smallSigmaBGroupoid.{r} X.unop))
    (a : Shrink.{r} k) :
    (functorB.{r} k).map f (Finsupp.single s a) =
      Finsupp.single
        (@equivShrink _ (ifasDihedralOpFactorization.smallSigmaBGroupoid.{r} Y.unop)
          ⟨ifasDihedralOpFactorization.midObj (f.unop ≫ ifasDihedralOpFactorization.jLift
              (CategoryTheory.inv ((@equivShrink _
                (ifasDihedralOpFactorization.smallSigmaBGroupoid.{r} X.unop)).symm s).2)),
            CategoryTheory.inv (ifasDihedralOpFactorization.bPart
              (f.unop ≫ ifasDihedralOpFactorization.jLift (CategoryTheory.inv ((@equivShrink _
                (ifasDihedralOpFactorization.smallSigmaBGroupoid.{r} X.unop)).symm s).2)))⟩)
        a :=
  ifasDihedralOpFactorization.groupoidRightModule_map_single.{r} k f s a

open scoped CategoryTheory.FunctorHomology in
/-- For any `F : IF(as) ⥤ Mod_k`, `HD_n(F ∘ i ∘ D) ≅ Tor_n^{IF(as)}(B, F)`. -/
noncomputable def dihedralHomology_iso_ifas (k : Type w) [CommRing k] [Small.{r} k]
    (n : ℕ) (F : FunctorHomology.CMod.{r} InvolutiveNonCommSetCat k) :
    dihedralHomology.{r} k n (dihedralOpToIFas ⋙ F) ≅
      (FunctorHomology.functorTor.{r} InvolutiveNonCommSetCat k n (functorB.{r} k)).obj F :=
  (ifasDihedralOpFactorization.torGroupoidIso.{r} k n F).symm

open scoped CategoryTheory.FunctorHomology in
/-- For any `F : IF(as) ⥤ Mod_k`, `Tor_n^{IF(as)}(B, F) ≅ Tor_n^{ΔH}(B, F)`. -/
noncomputable def dihedralHomology_iso_deltaH (k : Type w) [CommRing k] [Small.{r} k]
    (n : ℕ) (F : FunctorHomology.CMod.{r} InvolutiveNonCommSetCat k) :
    (FunctorHomology.functorTor.{r} InvolutiveNonCommSetCat k n (functorB.{r} k)).obj F ≅
      (FunctorHomology.functorTor.{r} HyperoctahedralCategory k n (functorBDeltaH.{r} k)).obj
        (HyperoctahedralCategory.hyperoctahedralEquivIFas.functor ⋙ F) :=
  (FunctorHomology.functorTorIsoOfEquivalence.{r} k n
    HyperoctahedralCategory.hyperoctahedralEquivIFas (functorB.{r} k) F).symm

open scoped CategoryTheory.FunctorHomology in
/-- For any `F : IF(as) ⥤ Mod_k`, `HD_n(F ∘ i ∘ D) ≅ Tor_n^{ΔH}(B, F)`. -/
noncomputable def dihedralHomology_iso_deltaH_full (k : Type w) [CommRing k] [Small.{r} k]
    (n : ℕ) (F : FunctorHomology.CMod.{r} InvolutiveNonCommSetCat k) :
    dihedralHomology.{r} k n (dihedralOpToIFas ⋙ F) ≅
      (FunctorHomology.functorTor.{r} HyperoctahedralCategory k n (functorBDeltaH.{r} k)).obj
        (HyperoctahedralCategory.hyperoctahedralEquivIFas.functor ⋙ F) :=
  dihedralHomology_iso_ifas.{r} k n F ≪≫ dihedralHomology_iso_deltaH.{r} k n F

open scoped CategoryTheory.FunctorHomology in
/-- For any involutive `k`-algebra `A`, `HD_n(A) ≅ Tor_n^{IF(as)}(B, H_A)`. -/
noncomputable def dihedralHomologyAlg_iso_ifas (k A : Type w) [CommRing k] [Ring A]
    [Algebra k A] [StarRing A] [InvolutiveAlgebra k A] (n : ℕ) :
    dihedralHomologyAlg.{w} k A n ≅
      (FunctorHomology.functorTor.{w} InvolutiveNonCommSetCat k n (functorB.{w} k)).obj
        (hyperoctahedralBarIFas k A) :=
  ((FunctorHomology.functorTor.{w} DihedralCategoryᵒᵖ k n
      (FunctorHomology.constFunctor.{w} DihedralCategoryᵒᵖ k)).mapIso
    (dihedralOp_comp_hyperoctahedralBarIFas_iso k A)).symm ≪≫
    dihedralHomology_iso_ifas.{w} k n (hyperoctahedralBarIFas k A)

open scoped CategoryTheory.FunctorHomology in
/-- For any involutive `k`-algebra `A`, `Tor_n^{IF(as)}(B, H_A) ≅ Tor_n^{ΔH}(B, H_A)`. -/
noncomputable def dihedralHomologyAlg_iso_deltaH (k A : Type w) [CommRing k] [Ring A]
    [Algebra k A] [StarRing A] [InvolutiveAlgebra k A] (n : ℕ) :
    (FunctorHomology.functorTor.{w} InvolutiveNonCommSetCat k n (functorB.{w} k)).obj
        (hyperoctahedralBarIFas k A) ≅
      (FunctorHomology.functorTor.{w} HyperoctahedralCategory k n (functorBDeltaH.{w} k)).obj
        (hyperoctahedralBar k A) :=
  dihedralHomology_iso_deltaH.{w} k n (hyperoctahedralBarIFas k A)

open scoped CategoryTheory.FunctorHomology in
/-- For any involutive `k`-algebra `A`, `HD_n(A) ≅ Tor_n^{ΔH}(B, H_A)`. -/
noncomputable def dihedralHomologyAlg_iso_deltaH_full (k A : Type w) [CommRing k] [Ring A]
    [Algebra k A] [StarRing A] [InvolutiveAlgebra k A] (n : ℕ) :
    dihedralHomologyAlg.{w} k A n ≅
      (FunctorHomology.functorTor.{w} HyperoctahedralCategory k n (functorBDeltaH.{w} k)).obj
        (hyperoctahedralBar k A) :=
  dihedralHomologyAlg_iso_ifas k A n ≪≫ dihedralHomologyAlg_iso_deltaH k A n

end DihedralTheorems

/-! ### 3. The Restricted Module `B'` and Reflexive Homology Theorems (Section 10) -/

section ReflexiveTheorems

universe r w

private lemma basedToInvolutive_toB_eq (X : BasedInvolutiveNonCommSetCat) :
    ifasDihedralOpFactorization.toB (BasedInvolutiveNonCommSetCat.basedToInvolutive.obj X) =
      igammaFactorization.toB X :=
  (ifas_toB_eq (BasedInvolutiveNonCommSetCat.basedToInvolutive.obj X)).trans (igamma_toB_eq X).symm

private lemma basedToInvolutive_map_jLift {X Y : BasedInvolutiveNonCommSetCat}
    (b : igammaFactorization.toB X ⟶ igammaFactorization.toB Y) :
    BasedInvolutiveNonCommSetCat.basedToInvolutive.map (igammaFactorization.jLift b) =
      ifasDihedralOpFactorization.jLift
        (eqToHom (basedToInvolutive_toB_eq X) ≫ b ≫
          eqToHom (basedToInvolutive_toB_eq Y).symm) := by
  rw [igammaFactorization.jLift_def, ifasDihedralOpFactorization.jLift_def]
  simp only [Functor.map_comp, eqToHom_map, hypPosToInvolutiveNonComm.map_comp]
  change eqToHom _ ≫
      (BasedInvolutiveNonCommSetCat.hypPosToBasedInvolutive ⋙
        BasedInvolutiveNonCommSetCat.basedToInvolutive).map b ≫
      eqToHom _ = _
  rw [Functor.congr_hom hypPosToInvolutiveNonComm_eq_comp.symm b]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

private lemma basedToInvolutive_map_iLift {Z W : BasedInvolutiveNonCommSetCat}
    (a : igammaFactorization.toA Z ⟶ igammaFactorization.toA W) :
    ∃ a' : ifasDihedralOpFactorization.toA (BasedInvolutiveNonCommSetCat.basedToInvolutive.obj Z) ⟶
        ifasDihedralOpFactorization.toA (BasedInvolutiveNonCommSetCat.basedToInvolutive.obj W),
      BasedInvolutiveNonCommSetCat.basedToInvolutive.map (igammaFactorization.iLift a) =
        ifasDihedralOpFactorization.iLift a' := by
  have hA (U : BasedInvolutiveNonCommSetCat) :
      DihedralCategory.reflexiveToDihedral.op.obj (igammaFactorization.toA U) =
        ifasDihedralOpFactorization.toA (BasedInvolutiveNonCommSetCat.basedToInvolutive.obj U) := by
    rw [igamma_toA_eq U, ifas_toA_eq (BasedInvolutiveNonCommSetCat.basedToInvolutive.obj U)]
    change op (DihedralCategory.reflexiveToDihedral.obj (ReflexiveCategory.mk U.len)) =
      op (DihedralCategory.mk (BasedInvolutiveNonCommSetCat.basedToInvolutive.obj U).len)
    rw [DihedralCategory.reflexiveToDihedral_obj,
      BasedInvolutiveNonCommSetCat.basedToInvolutive_obj]
  refine ⟨eqToHom (hA Z).symm ≫ DihedralCategory.reflexiveToDihedral.op.map a ≫ eqToHom (hA W),
    ?_⟩
  rw [igammaFactorization.iLift_def, ifasDihedralOpFactorization.iLift_def]
  simp only [Functor.map_comp, eqToHom_map, dihedralOpToIFas.map_comp]
  change eqToHom _ ≫
      (reflexiveOpToBasedIFas ⋙ BasedInvolutiveNonCommSetCat.basedToInvolutive).map a ≫
      eqToHom _ = _
  rw [Functor.congr_hom reflexiveOpToBasedIFas_comp_basedToInvolutive a]
  change eqToHom _ ≫ (eqToHom _ ≫ dihedralOpToIFas.map
      (DihedralCategory.reflexiveToDihedral.op.map a) ≫ eqToHom _) ≫ eqToHom _ = _
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

private lemma bPart_of_homEquiv_eq {A B C : Type*} [Category A] [Category B] [Category C]
    {i : A ⥤ C} {j : B ⥤ C} (F : FunctorHomology.CategoryFactorization i j)
    {X Y Z : C} {f : X ⟶ Y} {b : F.toB X ⟶ F.toB Z} {a : F.toA Z ⟶ F.toA Y}
    (h : F.homEquiv X Y f = ⟨Z, (b, a)⟩) :
    F.bPart f ≫ eqToHom (congrArg F.toB (congrArg Sigma.fst h)) = b := by
  change (F.homEquiv X Y f).2.1 ≫ eqToHom (congrArg F.toB (congrArg Sigma.fst h)) = b
  generalize F.homEquiv X Y f = q at h ⊢
  cases h; simp

private lemma basedToInvolutive_homEquiv_eq {X Y : BasedInvolutiveNonCommSetCat} (f' : X ⟶ Y) :
    ∃ a' : ifasDihedralOpFactorization.toA
        (BasedInvolutiveNonCommSetCat.basedToInvolutive.obj (igammaFactorization.midObj f')) ⟶
        ifasDihedralOpFactorization.toA (BasedInvolutiveNonCommSetCat.basedToInvolutive.obj Y),
      ifasDihedralOpFactorization.homEquiv
          (BasedInvolutiveNonCommSetCat.basedToInvolutive.obj X)
          (BasedInvolutiveNonCommSetCat.basedToInvolutive.obj Y)
          (BasedInvolutiveNonCommSetCat.basedToInvolutive.map f') =
        ⟨BasedInvolutiveNonCommSetCat.basedToInvolutive.obj (igammaFactorization.midObj f'),
          (eqToHom (basedToInvolutive_toB_eq X) ≫ igammaFactorization.bPart f' ≫
            eqToHom (basedToInvolutive_toB_eq (igammaFactorization.midObj f')).symm, a')⟩ := by
  obtain ⟨a', ha'⟩ := basedToInvolutive_map_iLift (igammaFactorization.aPart f')
  refine ⟨a', ?_⟩
  have hfac : BasedInvolutiveNonCommSetCat.basedToInvolutive.map f' =
      ifasDihedralOpFactorization.jLift (eqToHom (basedToInvolutive_toB_eq X) ≫
        igammaFactorization.bPart f' ≫
        eqToHom (basedToInvolutive_toB_eq (igammaFactorization.midObj f')).symm) ≫
      ifasDihedralOpFactorization.iLift a' := by
    conv_lhs => rw [igammaFactorization.eq_jLift_comp_iLift f', Functor.map_comp,
      basedToInvolutive_map_jLift, ha']
  rw [hfac, ifasDihedralOpFactorization.homEquiv_jLift_comp_iLift]

open scoped CategoryTheory.FunctorHomology in
/-- Restriction `B' : IΓ(as)ᵒᵖ ⥤ Mod_k` of `B` along the subcategory inclusion
`IΓ(as) ⥤ IF(as)`. -/
@[expose] noncomputable def functorBPrime (k : Type w) [CommRing k] [Small.{r} k] :
    FunctorHomology.ModC.{r} BasedInvolutiveNonCommSetCat k :=
  BasedInvolutiveNonCommSetCat.basedToInvolutive.op ⋙ functorB.{r} k

open scoped CategoryTheory.FunctorHomology in
/-- Restricting `B` along `IΓ(as) ⥤ IF(as)` yields the groupoid right module of the
subfactorization `IΓ(as) = ΔRᵒᵖ ∘ H⁺`. -/
noncomputable def functorBPrime_iso (k : Type w) [CommRing k] [Small.{r} k] :
    functorBPrime.{r} k ≅ igammaFactorization.groupoidRightModule.{r} k :=
  ifasDihedralOpFactorization.subfactorizationRightModuleIso.{r} k
    igammaFactorization BasedInvolutiveNonCommSetCat.basedToInvolutive
    basedToInvolutive_toB_eq
    basedToInvolutive_map_jLift
    (fun {X Y} f' => by
      obtain ⟨_, heq⟩ := basedToInvolutive_homEquiv_eq f'
      exact congrArg Sigma.fst heq)
    (fun {X Y} f' => by
      obtain ⟨_, heq⟩ := basedToInvolutive_homEquiv_eq f'
      have hb1 := bPart_of_homEquiv_eq ifasDihedralOpFactorization heq
      have hb2 := congrArg (· ≫ eqToHom (basedToInvolutive_toB_eq (igammaFactorization.midObj f')))
        hb1
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hb2
      simpa [Category.assoc] using hb2)

open scoped CategoryTheory.FunctorHomology in
/-- For any `F : IΓ(as) ⥤ Mod_k`, `HR_n(F ∘ i) ≅ Tor_n^{IΓ(as)}(B', F)`. -/
noncomputable def reflexiveHomology_iso_igamma (k : Type w) [CommRing k] [Small.{r} k]
    (n : ℕ) (F : FunctorHomology.CMod.{r} BasedInvolutiveNonCommSetCat k) :
    reflexiveHomology.{r} k n (reflexiveOpToBasedIFas ⋙ F) ≅
      (FunctorHomology.functorTor.{r} BasedInvolutiveNonCommSetCat k n
        (functorBPrime.{r} k)).obj F :=
  (igammaFactorization.torGroupoidIso.{r} k n F).symm ≪≫
    (FunctorHomology.natIsoFunctorTor.{r} BasedInvolutiveNonCommSetCat k n
      (functorBPrime_iso.{r} k).symm).app F

open scoped CategoryTheory.FunctorHomology in
/-- For any involutive `k`-algebra `A` and involutive `A`-bimodule `M`,
`HR_n(A, M) ≅ Tor_n^{IΓ(as)}(B', R(A, M))`. -/
noncomputable def reflexiveHomologyAlg_iso_igamma (k A M : Type w) [CommRing k]
    [Ring A] [Algebra k A] [StarRing A] [InvolutiveAlgebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [StarAddMonoid M]
    [InvolutiveBimodule A M] (n : ℕ) :
    reflexiveHomologyAlg.{w} k A M n ≅
      (FunctorHomology.functorTor.{w} BasedInvolutiveNonCommSetCat k n
        (functorBPrime.{w} k)).obj (reflexiveBar k A M) :=
  ((FunctorHomology.functorTor.{w} ReflexiveCategoryᵒᵖ k n
      (FunctorHomology.constFunctor.{w} ReflexiveCategoryᵒᵖ k)).mapIso
    (reflexiveOp_comp_reflexiveBar_iso k A M)).symm ≪≫
    reflexiveHomology_iso_igamma.{w} k n (reflexiveBar k A M)

end ReflexiveTheorems

/-! ### 4. Joint Non-Vacuity Witness -/

section NonVacuity

private lemma mat2_star_algebraMap (c : ℤ) :
    star (algebraMap ℤ (Matrix (Fin 2) (Fin 2) ℤ) c) =
      algebraMap ℤ (Matrix (Fin 2) (Fin 2) ℤ) c := by
  rw [Matrix.star_eq_conjTranspose, Algebra.algebraMap_eq_smul_one,
    Matrix.conjTranspose_zsmul, Matrix.conjTranspose_one]

open scoped CategoryTheory.FunctorHomology in
/-- Joint non-vacuity witness: `Matrix (Fin 2) (Fin 2) ℤ` with conjugate transpose (transpose)
is a noncommutative `ℤ`-algebra with a nontrivial order-reversing involution fixing scalars,
realizing `InvolutiveAlgebra`, `InvolutiveBimodule`, and the dihedral and reflexive homology
`Tor` isomorphisms simultaneously for every homological degree `n`. -/
theorem nonvacuity_matrix_involutive_homology (n : ℕ) :
    ∃ (instIA : InvolutiveAlgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ))
      (_ : InvolutiveBimodule (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)),
      (∃ x y : Matrix (Fin 2) (Fin 2) ℤ, x * y ≠ y * x ∧ star x ≠ x) ∧
      Nonempty (@dihedralHomologyAlg ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _ _ instIA n ≅
        (FunctorHomology.functorTor.{0} InvolutiveNonCommSetCat ℤ n (functorB.{0} ℤ)).obj
          (@hyperoctahedralBarIFas ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _ _ instIA)) ∧
      Nonempty (@dihedralHomologyAlg ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _ _ instIA n ≅
        (FunctorHomology.functorTor.{0} HyperoctahedralCategory ℤ n (functorBDeltaH.{0} ℤ)).obj
          (@hyperoctahedralBar ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _ _ instIA)) ∧
      Nonempty (@reflexiveHomologyAlg ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)
          _ _ _ _ instIA _ _ _ _ _ _ _ _ _ n ≅
        (FunctorHomology.functorTor.{0} BasedInvolutiveNonCommSetCat ℤ n (functorBPrime.{0} ℤ)).obj
          (@reflexiveBar ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)
            _ _ _ _ instIA _ _ _ _ _ _ _ _ _)) := by
  let instIA : InvolutiveAlgebra ℤ (Matrix (Fin 2) (Fin 2) ℤ) := ⟨mat2_star_algebraMap⟩
  let e₀₁ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![0, 0]]
  let e₁₀ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 0], ![1, 0]]
  refine ⟨instIA, inferInstance, ⟨e₀₁, e₁₀, ?_, ?_⟩,
    ⟨@dihedralHomologyAlg_iso_ifas ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _ _ instIA n⟩,
    ⟨@dihedralHomologyAlg_iso_deltaH_full ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _ _ instIA n⟩,
    ⟨@reflexiveHomologyAlg_iso_igamma ℤ (Matrix (Fin 2) (Fin 2) ℤ)
      (Matrix (Fin 2) (Fin 2) ℤ) _ _ _ _ instIA _ _ _ _ _ _ _ _ _ n⟩⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
    revert h00; decide
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
    revert h01; decide

end NonVacuity

end Papers.arxiv_2401_12884
