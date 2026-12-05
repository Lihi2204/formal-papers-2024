module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier García-Martínez, Andrea Montoli,
   Diana Rodelo, Tim Van der Linden, "A comparison between weakly protomodular and protomodular
   objects in unital categories", arXiv:2409.19076, https://arxiv.org/abs/2409.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.LeftLoop
public import PaperLib.CategoryTheory.Exact.Unital.ProtomodularObject
public import Papers.arxiv_2409_19076.DivisionChain
public import Papers.arxiv_2409_19076.LPMCategory

import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

/-!
# Characterization of Weakly Protomodular and Protomodular Objects in `LPMCat` (`arXiv:2409.19076`)

Main structural theorems of Section 2 of `arXiv:2409.19076`:
1. Categorical coproduct certification of `CoprodFreeOneLPM X` as `F(z) + X` in `LPMCat`
   (`coprodFreeOneLPM_isColimit`).
2. Characterization of weakly protomodular objects in `LPMCat`: `X` is weakly
   protomodular iff every `x : X` admits a finite sequence `x₁, ..., xₙ` in `X` with
   `x₁ \ (... \ (xₙ \ x)...) = 1`, together with its specialization to left loops.
3. Subalgebra and monomorphism-subobject inheritance: every subalgebra (and
   more generally every subobject `[Mono m]`) of a protomodular object in `LPMCat` is weakly
   protomodular.
4. Sufficient criterion `x \ x = 1` for protomodularity
   and corollary for all left loops.

## Main declarations

- `Papers.arxiv_2409_19076.coprodFreeOneLPM_isColimit`: `CoprodFreeOneLPM X` is the categorical
  coproduct `F(1) ⨿ X` in `LPMCat`.
- `Papers.arxiv_2409_19076.lpmCat_isWeaklyProtomodularObj_iff`,
  `Papers.arxiv_2409_19076.lpmCat_isWeaklyProtomodularObj_iff_nonempty_chain`,
  `Papers.arxiv_2409_19076.leftLoop_isWeaklyProtomodularObj`: chain characterization of weak
  protomodularity in `LPMCat`.
- `Papers.arxiv_2409_19076.lpmCat_isWeaklyProtomodularObj_subalgebra`,
  `Papers.arxiv_2409_19076.lpmCat_isWeaklyProtomodularObj_of_mono`: subobjects of protomodular
  objects in `LPMCat` are weakly protomodular.
- `Papers.arxiv_2409_19076.lpmCat_isProtomodularObj_of_ldiv_self`,
  `Papers.arxiv_2409_19076.leftLoop_isProtomodularObj`: diagonal-zero criterion and left-loop
  protomodularity.

## Source correspondence

`Weakly_protomodular.tex` (`arXiv:2409.19076`):
- `\label{T:wprot}` (L241–322): `coprodFreeOneLPM_isColimit`,
  `lpmCat_isWeaklyProtomodularObj_iff`, `lpmCat_isWeaklyProtomodularObj_iff_nonempty_chain`.
- Corollary (L324–326): `leftLoop_isWeaklyProtomodularObj`.
- `\label{T:prot}` (L361–379): `lpmCat_isWeaklyProtomodularObj_subalgebra`,
  `lpmCat_isWeaklyProtomodularObj_of_mono`.
- `\label{if x div x=e then protomodular}` (L381–404): `lpmCat_isProtomodularObj_of_ldiv_self`.
- Corollary (L406–408): `leftLoop_isProtomodularObj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19076

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open PaperLib.CategoryTheory
open scoped _root_.Papers.arxiv_2409_19076.LPMHom

universe u

section CategoricalCoproduct

/-- The free-generator coproduct `CoprodFreeOneLPM X` realizes the categorical binary coproduct
`FreeLPM (ULift PUnit) ⨿ X` in `LPMCat.{u}`. -/
noncomputable def coprodFreeOneLPM_isColimit (X : Type u) [LeftPseudocancellativeMagma X] :
    IsColimit (BinaryCofan.mk
      (LPMCat.ofHom (FreeLPM.lift (fun _ : ULift.{u} PUnit ↦ (CoprodFreeOneLPM.gen :
        CoprodFreeOneLPM X))))
      (LPMCat.ofHom (CoprodFreeOneLPM.inr (X := X)))) :=
  BinaryCofan.isColimitMk
    (fun s ↦ LPMCat.ofHom
      (CoprodFreeOneLPM.coprodDesc
        (FreeLPM.lift fun _ ↦ s.inl.hom (FreeLPM.of (ULift.up PUnit.unit))) s.inr.hom))
    (fun s ↦ by
      apply LPMCat.hom_ext
      refine DFunLike.congr_fun (FreeLPM.hom_ext fun a ↦ ?_)
      rcases a with ⟨⟨⟩⟩
      change CoprodFreeOneLPM.coprodDesc
          (FreeLPM.lift fun _ ↦ s.inl.hom (FreeLPM.of (ULift.up PUnit.unit))) s.inr.hom
          (FreeLPM.lift (fun _ : ULift.{u} PUnit ↦ CoprodFreeOneLPM.gen)
            (FreeLPM.of (ULift.up PUnit.unit))) =
        s.inl.hom (FreeLPM.of (ULift.up PUnit.unit))
      simp only [FreeLPM.lift_of, CoprodFreeOneLPM.coprodDesc_gen])
    (fun s ↦ LPMCat.hom_ext fun x ↦ CoprodFreeOneLPM.coprodDesc_inr _ _ x)
    (fun s m h1 h2 ↦ LPMCat.hom_ext fun q ↦ by
      have hm : m.hom =
          CoprodFreeOneLPM.coprodDesc
            (FreeLPM.lift fun _ ↦ s.inl.hom (FreeLPM.of (ULift.up PUnit.unit))) s.inr.hom := by
        refine CoprodFreeOneLPM.coprodHom_ext ?_ (fun x ↦ ?_)
        · have hm1 := ConcreteCategory.congr_hom h1 (FreeLPM.of (ULift.up PUnit.unit))
          simpa only [LPMCat.hom_comp, LPMHom.comp_apply, LPMCat.hom_ofHom,
            FreeLPM.lift_of, CoprodFreeOneLPM.coprodDesc_gen] using hm1
        · have hm2 := ConcreteCategory.congr_hom h2 x
          simpa only [LPMCat.hom_comp, LPMHom.comp_apply, LPMCat.hom_ofHom,
            CoprodFreeOneLPM.coprodDesc_inr] using hm2
      exact DFunLike.congr_fun hm q)

end CategoricalCoproduct

section WeakProtomodularity

private lemma mem_of_foldr_ldiv_mem {Y : Type*} [LeftPseudocancellativeMagma Y]
    (S : LPMSubalgebra Y) :
    ∀ {zs : List Y} {y : Y}, (∀ z ∈ zs, z ∈ S) →
      zs.foldr LeftPseudocancellativeMagma.ldiv y ∈ S → y ∈ S
  | [], _, _, hy => hy
  | z :: zs, y, hzs, hy => by
    have hz : z ∈ S := hzs z List.mem_cons_self
    have hw : zs.foldr LeftPseudocancellativeMagma.ldiv y ∈ S := by
      rw [← LeftPseudocancellativeMagma.mul_ldiv_cancel z
        (zs.foldr LeftPseudocancellativeMagma.ldiv y)]
      exact S.mul_mem' hz hy
    exact mem_of_foldr_ldiv_mem S (fun a ha ↦ hzs a (List.mem_cons_of_mem z ha)) hw

private lemma isWeaklyProtomodularObj_of_forall_ldiv_chain {X : Type u}
    [LeftPseudocancellativeMagma X]
    (h : ∀ x : X, ∃ xs : List X, xs.foldr LeftPseudocancellativeMagma.ldiv x = 1) :
    IsWeaklyProtomodularObj (LPMCat.of X) := by
  intro P
  refine (isStrongPoint_iff_of_isKernel P (LPMCat.kernelIsLimit P.p)).mpr ?_
  rw [LPMCat.isJointlyStronglyEpi_iff_closure_eq_top]
  let S : LPMSubalgebra P.obj :=
    LPMSubalgebra.closure (Set.range (LPMCat.kernelι P.p) ∪ Set.range P.s)
  ext y
  simp only [LPMSubalgebra.mem_top, iff_true]
  obtain ⟨xs, hxs⟩ := h (P.p y)
  have hmem_s : ∀ z ∈ xs.map P.s, z ∈ S := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    exact LPMSubalgebra.subset_closure (Or.inr ⟨x, rfl⟩)
  have hker : P.p ((xs.map P.s).foldr LeftPseudocancellativeMagma.ldiv y) = 1 := by
    have hmap : ∀ (us : List X) (w : P.obj),
        P.p ((us.map P.s).foldr LeftPseudocancellativeMagma.ldiv w) =
          us.foldr LeftPseudocancellativeMagma.ldiv (P.p w) := by
      intro us
      induction us with
      | nil => intro w; rfl
      | cons a tl ih =>
        intro w
        simp only [List.map_cons, List.foldr_cons, LPMHom.map_ldiv, ih w]
        have hps : P.p (P.s a) = a := ConcreteCategory.congr_hom P.sec a
        rw [hps]
    rw [hmap xs y, hxs]
  have hfold_mem : (xs.map P.s).foldr LeftPseudocancellativeMagma.ldiv y ∈ S :=
    LPMSubalgebra.subset_closure (Or.inl ⟨⟨_, hker⟩, rfl⟩)
  exact mem_of_foldr_ldiv_mem S hmem_s hfold_mem

private noncomputable def explicitPullbackPt {X E : LPMCat.{u}} (P : PtCat X) (g : E ⟶ X) :
    PtCat E where
  obj := LPMCat.of (LPMCat.pullbackSubalgebra P.p g)
  p := LPMCat.pullbackSnd P.p g
  s := LPMCat.ofHom
    { toFun := fun y ↦ ⟨(P.s (g y), y), show P.p (P.s (g y)) = g y by
        rw [← comp_apply, P.sec, id_apply]⟩
      map_one' := by
        apply Subtype.ext; apply Prod.ext
        · change P.s (g 1) = 1
          rw [map_one g.hom, map_one P.s.hom]
        · rfl
      map_mul' := fun a b ↦ by
        apply Subtype.ext; apply Prod.ext
        · change P.s (g (a * b)) = P.s (g a) * P.s (g b)
          rw [map_mul g.hom, map_mul P.s.hom]
        · rfl
      map_ldiv' := fun a b ↦ by
        apply Subtype.ext; apply Prod.ext
        · change P.s (g (LeftPseudocancellativeMagma.ldiv a b)) =
            LeftPseudocancellativeMagma.ldiv (P.s (g a)) (P.s (g b))
          rw [LPMHom.map_ldiv g.hom, LPMHom.map_ldiv P.s.hom]
        · rfl }
  sec := LPMCat.hom_ext fun _ ↦ rfl

private noncomputable def explicitPullbackIso {X E : LPMCat.{u}} (P : PtCat X) (g : E ⟶ X) :
    (PtCat.pullback g).obj P ≅ explicitPullbackPt P g := by
  let Q := (PtCat.pullback g).obj P
  let Q₀ := explicitPullbackPt P g
  let eCone := IsLimit.conePointUniqueUpToIso (limit.isLimit _) (LPMCat.pullbackIsLimit P.p g)
  let eObj : Q.obj ≅ Q₀.obj := eqToIso (PtCat.pullback_obj_obj g P) ≪≫ eCone
  have hCompL : eCone.hom ≫ LPMCat.pullbackFst P.p g = pullback.fst P.p g := by
    have h := IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
      (LPMCat.pullbackIsLimit P.p g) WalkingCospan.left
    simp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_left] at h
    exact h
  have hCompR : eCone.hom ≫ LPMCat.pullbackSnd P.p g = pullback.snd P.p g := by
    have h := IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
      (LPMCat.pullbackIsLimit P.p g) WalkingCospan.right
    simp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_right] at h
    exact h
  have hHomP : eObj.hom ≫ Q₀.p = Q.p := by
    have h : eObj.hom ≫ Q₀.p =
        eqToHom (PtCat.pullback_obj_obj g P) ≫ eCone.hom ≫ LPMCat.pullbackSnd P.p g := rfl
    rw [h, hCompR]
    exact eq_of_heq ((eqToHom_comp_heq (pullback.snd P.p g) (PtCat.pullback_obj_obj g P)).trans
      (heq_of_eq (PtCat.pullback_obj_p g P).symm))
  have hsQ : Q.s ≫ eqToHom (PtCat.pullback_obj_obj g P) =
      pullback.lift (g ≫ P.s) (𝟙 E) (by simp) :=
    eq_of_heq ((comp_eqToHom_heq Q.s (PtCat.pullback_obj_obj g P)).trans
      (heq_of_eq (PtCat.pullback_obj_s g P).symm))
  have hHomS : Q.s ≫ eObj.hom = Q₀.s := by
    refine PullbackCone.IsLimit.hom_ext (LPMCat.pullbackIsLimit P.p g) ?_ ?_
    · change (Q.s ≫ eObj.hom) ≫ LPMCat.pullbackFst P.p g = Q₀.s ≫ LPMCat.pullbackFst P.p g
      have h1 : (Q.s ≫ eObj.hom) ≫ LPMCat.pullbackFst P.p g =
          ((Q.s ≫ eqToHom (PtCat.pullback_obj_obj g P)) ≫ eCone.hom) ≫
            LPMCat.pullbackFst P.p g := rfl
      rw [h1, assoc _ eCone.hom, hCompL, hsQ, pullback.lift_fst]
      exact LPMCat.hom_ext fun _ ↦ rfl
    · change (Q.s ≫ eObj.hom) ≫ LPMCat.pullbackSnd P.p g = Q₀.s ≫ LPMCat.pullbackSnd P.p g
      have h2 : (Q.s ≫ eObj.hom) ≫ LPMCat.pullbackSnd P.p g =
          ((Q.s ≫ eqToHom (PtCat.pullback_obj_obj g P)) ≫ eCone.hom) ≫
            LPMCat.pullbackSnd P.p g := rfl
      rw [h2, assoc _ eCone.hom, hCompR, hsQ, pullback.lift_snd]
      exact LPMCat.hom_ext fun _ ↦ rfl
  exact PtCat.isoMk eObj hHomP hHomS

/-- Characterization of weakly protomodular objects in `LPMCat`: an LPM `X` is weakly
protomodular if and only if for every `x : X` there exists a finite list `xs : List X` with
`xs.foldr LeftPseudocancellativeMagma.ldiv x = 1`. -/
theorem lpmCat_isWeaklyProtomodularObj_iff {X : Type u} [LeftPseudocancellativeMagma X] :
    IsWeaklyProtomodularObj (LPMCat.of X) ↔
      ∀ x : X, ∃ xs : List X, xs.foldr LeftPseudocancellativeMagma.ldiv x = 1 := by
  refine ⟨fun hX x ↦ ?_, isWeaklyProtomodularObj_of_forall_ldiv_chain⟩
  let P : PtCat (LPMCat.of X) :=
    { obj := LPMCat.of (CoprodFreeOneLPM X)
      p := LPMCat.ofHom (CoprodFreeOneLPM.fold x)
      s := LPMCat.ofHom CoprodFreeOneLPM.inr
      sec := LPMCat.hom_ext (CoprodFreeOneLPM.fold_inr x) }
  have hJSE : IsJointlyStronglyEpi (LPMCat.kernelι P.p) P.s :=
    (isStrongPoint_iff_of_isKernel P (LPMCat.kernelIsLimit P.p)).mp (hX P)
  have hcl : LPMSubalgebra.closure (Set.range (LPMCat.kernelι P.p) ∪ Set.range P.s) = ⊤ :=
    (LPMCat.isJointlyStronglyEpi_iff_closure_eq_top (LPMCat.kernelι P.p) P.s).mp hJSE
  have hgen : (CoprodFreeOneLPM.gen : CoprodFreeOneLPM X) ∈
      LPMSubalgebra.closure
        ((LPMHom.ker (CoprodFreeOneLPM.fold x) : Set (CoprodFreeOneLPM X)) ∪
          (CoprodFreeOneLPM.inr '' ((⊤ : LPMSubalgebra X) : Set X))) := by
    have hsub : Set.range (LPMCat.kernelι P.p) ∪ Set.range P.s ⊆
        (LPMHom.ker (CoprodFreeOneLPM.fold x) : Set (CoprodFreeOneLPM X)) ∪
          (CoprodFreeOneLPM.inr '' ((⊤ : LPMSubalgebra X) : Set X)) := by
      refine Set.union_subset ?_ ?_
      · rintro _ ⟨⟨q, hq⟩, rfl⟩
        exact Or.inl hq
      · rintro _ ⟨y, rfl⟩
        exact Or.inr ⟨y, trivial, rfl⟩
    exact LPMSubalgebra.closure_mono hsub (hcl ▸ LPMSubalgebra.mem_top _)
  obtain ⟨xs, _, hxs⟩ := exists_ldiv_chain_of_subalgebra ⊤ x hgen
  exact ⟨xs, hxs⟩

/-- Equivalent nonempty-chain formulation of weak protomodularity in `LPMCat` (`n ≥ 1`), obtained
from `1 \ x = x`. -/
theorem lpmCat_isWeaklyProtomodularObj_iff_nonempty_chain {X : Type u}
    [LeftPseudocancellativeMagma X] :
    IsWeaklyProtomodularObj (LPMCat.of X) ↔
      ∀ x : X, ∃ xs : List X, xs ≠ [] ∧ xs.foldr LeftPseudocancellativeMagma.ldiv x = 1 := by
  rw [lpmCat_isWeaklyProtomodularObj_iff]
  constructor
  · intro h x
    obtain ⟨xs, hxs⟩ := h x
    cases xs with
    | nil =>
      refine ⟨[1], List.cons_ne_nil _ _, ?_⟩
      simp only [List.foldr_nil] at hxs
      simp only [List.foldr_cons, List.foldr_nil, LeftPseudocancellativeMagma.one_ldiv, hxs]
    | cons a tl => exact ⟨a :: tl, List.cons_ne_nil _ _, hxs⟩
  · intro h x
    obtain ⟨xs, _, hxs⟩ := h x
    exact ⟨xs, hxs⟩

/-- Every `LeftLoop` is a weakly protomodular object in `LPMCat`. -/
theorem leftLoop_isWeaklyProtomodularObj (Q : Type u) [LeftLoop Q] :
    IsWeaklyProtomodularObj (LPMCat.of Q) :=
  lpmCat_isWeaklyProtomodularObj_iff.mpr fun x ↦ ⟨[x], LeftLoop.ldiv_self x⟩

/-- Every `LPMSubalgebra` of a protomodular object in `LPMCat` is weakly protomodular. -/
theorem lpmCat_isWeaklyProtomodularObj_subalgebra {Y : Type u} [LeftPseudocancellativeMagma Y]
    (hY : IsProtomodularObj (LPMCat.of Y)) (S : LPMSubalgebra Y) :
    IsWeaklyProtomodularObj (LPMCat.of S) := by
  rw [lpmCat_isWeaklyProtomodularObj_iff]
  intro x
  let P : PtCat (LPMCat.of Y) :=
    { obj := LPMCat.of (CoprodFreeOneLPM Y)
      p := LPMCat.ofHom (CoprodFreeOneLPM.fold x.1)
      s := LPMCat.ofHom CoprodFreeOneLPM.inr
      sec := LPMCat.hom_ext (CoprodFreeOneLPM.fold_inr x.1) }
  let g : LPMCat.of S ⟶ LPMCat.of Y := LPMCat.ofHom S.subtype
  let Q₀ := explicitPullbackPt P g
  have hPullStrong : IsStrongPoint Q₀ := (hY P g).of_iso (explicitPullbackIso P g)
  have hJSE : IsJointlyStronglyEpi (LPMCat.kernelι Q₀.p) Q₀.s :=
    (isStrongPoint_iff_of_isKernel Q₀ (LPMCat.kernelIsLimit Q₀.p)).mp hPullStrong
  have hcl : LPMSubalgebra.closure (Set.range (LPMCat.kernelι Q₀.p) ∪ Set.range Q₀.s) = ⊤ :=
    (LPMCat.isJointlyStronglyEpi_iff_closure_eq_top (LPMCat.kernelι Q₀.p) Q₀.s).mp hJSE
  let w₀ : Q₀.obj := ⟨(CoprodFreeOneLPM.gen, x), CoprodFreeOneLPM.fold_gen x.1⟩
  have hw₀ : w₀ ∈ LPMSubalgebra.closure (Set.range (LPMCat.kernelι Q₀.p) ∪ Set.range Q₀.s) :=
    hcl ▸ LPMSubalgebra.mem_top w₀
  let π₁ : Q₀.obj →ₗₚₘ CoprodFreeOneLPM Y :=
    { toFun := fun w ↦ w.1.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_ldiv' := fun _ _ ↦ rfl }
  let T : LPMSubalgebra (CoprodFreeOneLPM Y) :=
    LPMSubalgebra.closure
      ((LPMHom.ker (CoprodFreeOneLPM.fold x.1) : Set (CoprodFreeOneLPM Y)) ∪
        (CoprodFreeOneLPM.inr '' (S : Set Y)))
  let preT : LPMSubalgebra Q₀.obj :=
    { carrier := {w : Q₀.obj | π₁ w ∈ T}
      one_mem' := T.one_mem'
      mul_mem' := fun {_ _} ha hb ↦ T.mul_mem' ha hb
      ldiv_mem' := fun {_ _} ha hb ↦ T.ldiv_mem ha hb }
  have hpre : LPMSubalgebra.closure (Set.range (LPMCat.kernelι Q₀.p) ∪ Set.range Q₀.s) ≤ preT := by
    refine LPMSubalgebra.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨⟨⟨⟨q, u⟩, hqu⟩, hu1⟩, rfl⟩
      refine LPMSubalgebra.subset_closure (Or.inl ?_)
      change CoprodFreeOneLPM.fold x.1 q = 1
      have hqu' : CoprodFreeOneLPM.fold x.1 q = u.1 := hqu
      have hu1' : u = 1 := hu1
      calc
        CoprodFreeOneLPM.fold x.1 q = u.1 := hqu'
        _ = ((1 : S) : Y) := congrArg Subtype.val hu1'
        _ = 1 := rfl
    · rintro _ ⟨u, rfl⟩
      exact LPMSubalgebra.subset_closure (Or.inr ⟨u.1, u.2, rfl⟩)
  have hgen : (CoprodFreeOneLPM.gen : CoprodFreeOneLPM Y) ∈ T := hpre hw₀
  obtain ⟨ys, hys_S, hys_fold⟩ := exists_ldiv_chain_of_subalgebra S x.1 hgen
  have hattach : ∀ (us : List Y) (hus : ∀ y ∈ us, y ∈ S) (w : S),
      ((us.attachWith (· ∈ S) hus).map fun y ↦ (⟨y.1, y.2⟩ : S)).foldr
        LeftPseudocancellativeMagma.ldiv w =
        ⟨us.foldr LeftPseudocancellativeMagma.ldiv w.1,
          by
            induction us generalizing w with
            | nil => exact w.2
            | cons a tl ih =>
              simp only [List.foldr_cons]
              exact S.ldiv_mem (hus a List.mem_cons_self)
                (ih (fun b hb ↦ hus b (List.mem_cons_of_mem a hb)) w)⟩ := by
    intro us
    induction us with
    | nil =>
      intro _ w
      ext; rfl
    | cons a tl ih =>
      intro hus w
      simp only [List.attachWith_cons, List.map_cons, List.foldr_cons,
        ih (fun b hb ↦ hus b (List.mem_cons_of_mem a hb)) w]
      rfl
  refine ⟨(ys.attachWith (· ∈ S) hys_S).map fun y ↦ (⟨y.1, y.2⟩ : S), ?_⟩
  rw [hattach ys hys_S x]
  exact Subtype.ext hys_fold

/-- Categorical subobject formulation of subalgebra inheritance: for any monomorphism
`m : X ⟶ Y` in `LPMCat`, if `Y` is protomodular then `X` is weakly protomodular. -/
theorem lpmCat_isWeaklyProtomodularObj_of_mono {X Y : LPMCat.{u}} (m : X ⟶ Y) [Mono m]
    (hY : IsProtomodularObj Y) : IsWeaklyProtomodularObj X := by
  classical
  have hinj : Function.Injective m := (LPMCat.mono_iff_injective m).mp inferInstance
  let S : LPMSubalgebra Y := m.hom.range
  let invFun : S → X := fun s ↦ (LPMHom.mem_range.mp s.2).choose
  have hinvSpec : ∀ s : S, m (invFun s) = s.1 := fun s ↦ (LPMHom.mem_range.mp s.2).choose_spec
  let e : LPMCat.of S ≅ X :=
    { hom := LPMCat.ofHom
        { toFun := invFun
          map_one' := hinj ((hinvSpec 1).trans (map_one m.hom).symm)
          map_mul' := fun a b ↦ hinj (by
            rw [hinvSpec (a * b), LPMSubalgebra.coe_mul, map_mul m.hom, hinvSpec a, hinvSpec b])
          map_ldiv' := fun a b ↦ hinj (by
            rw [hinvSpec (LeftPseudocancellativeMagma.ldiv a b), LPMSubalgebra.coe_ldiv,
              LPMHom.map_ldiv m.hom, hinvSpec a, hinvSpec b]) }
      inv := LPMCat.ofHom
        { toFun := fun x ↦ ⟨m x, x, rfl⟩
          map_one' := Subtype.ext (map_one m.hom)
          map_mul' := fun a b ↦ Subtype.ext (map_mul m.hom a b)
          map_ldiv' := fun a b ↦ Subtype.ext (LPMHom.map_ldiv m.hom a b) }
      hom_inv_id := LPMCat.hom_ext fun s ↦ Subtype.ext (hinvSpec s)
      inv_hom_id := LPMCat.hom_ext fun x ↦ hinj (hinvSpec ⟨m x, x, rfl⟩) }
  exact (lpmCat_isWeaklyProtomodularObj_subalgebra hY S).of_iso e

/-- Any left pseudocancellative magma `X` satisfying `ldiv x x = 1` for all `x : X` is a
protomodular object in `LPMCat`. -/
theorem lpmCat_isProtomodularObj_of_ldiv_self {X : Type u} [LeftPseudocancellativeMagma X]
    (hdiag : ∀ x : X, LeftPseudocancellativeMagma.ldiv x x = 1) :
    IsProtomodularObj (LPMCat.of X) := by
  intro P E g
  let Q₀ := explicitPullbackPt P g
  refine IsStrongPoint.of_iso (explicitPullbackIso P g).symm ?_
  refine (isStrongPoint_iff_of_isKernel Q₀ (LPMCat.kernelIsLimit Q₀.p)).mpr ?_
  rw [LPMCat.isJointlyStronglyEpi_iff_closure_eq_top]
  ext w
  simp only [LPMSubalgebra.mem_top, iff_true]
  rcases w with ⟨⟨z, y⟩, hyz⟩
  let k₀ : P.obj := LeftPseudocancellativeMagma.ldiv (P.s (g y)) z
  have hk₀_ker : P.p k₀ = 1 := by
    dsimp [k₀]
    rw [LPMHom.map_ldiv P.p.hom, ← comp_apply P.s P.p, P.sec, id_apply, ← hyz, hdiag]
  let wk : Q₀.obj := ⟨(k₀, 1), hk₀_ker.trans (map_one g.hom).symm⟩
  have hwk_mem :
      wk ∈ LPMSubalgebra.closure (Set.range (LPMCat.kernelι Q₀.p) ∪ Set.range Q₀.s) :=
    LPMSubalgebra.subset_closure (Or.inl ⟨⟨wk, rfl⟩, rfl⟩)
  have hws_mem :
      Q₀.s y ∈ LPMSubalgebra.closure (Set.range (LPMCat.kernelι Q₀.p) ∪ Set.range Q₀.s) :=
    LPMSubalgebra.subset_closure (Or.inr ⟨y, rfl⟩)
  have hdecomp : Q₀.s y * wk = ⟨(z, y), hyz⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · exact LeftPseudocancellativeMagma.mul_ldiv_cancel (P.s (g y)) z
    · exact mul_one y
  rw [← hdecomp]
  exact mul_mem hws_mem hwk_mem

/-- Every `LeftLoop` is a protomodular object in `LPMCat`. -/
theorem leftLoop_isProtomodularObj (Q : Type u) [LeftLoop Q] :
    IsProtomodularObj (LPMCat.of Q) :=
  lpmCat_isProtomodularObj_of_ldiv_self LeftLoop.ldiv_self

end WeakProtomodularity

end Papers.arxiv_2409_19076
