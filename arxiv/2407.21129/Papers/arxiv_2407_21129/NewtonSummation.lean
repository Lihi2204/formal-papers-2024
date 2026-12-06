module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21129.IteratedDifferences
public import Papers.arxiv_2407_21129.SoftAnalyticFunctors

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The Newton Summation Theorem for Taut Functors

Formalization of the Newton summation theorem, its convergence corollary, and the infinite-power
counterexample (`Section5.tex`, lines 1009–1243) of Robert Paré,
*Taut functors and the difference operator* (`arXiv:2407.21129`):

- **Newton Summation I** (`softAnalyticUnit_mem_range_deltaStarIncl`, `newtonSummationUnitApp`,
  `isIso_newtonSummationUnitApp`, `newtonSummationUnitIso`): for every soft species `G`, the
  unit of the left Kan extension `G ⟶ J ⋙ G̃` lifts into `Δ*[G̃]` as a natural isomorphism
  `G ≅ Δ*[G̃]`.
- **Newton Summation II** (`isTautNatTrans_lanDesc_iff`, `softAnalyticDeltaStarAdjunction`,
  `isIso_softAnalyticDeltaStarAdjunction_unit`): the soft analytic functor construction
  `softAnalyticTautFunctor : SoftSpecies ⥤ TautEndo (Type u)` is left adjoint to the iterated
  difference functor `deltaStarFunctor : TautEndo (Type u) ⥤ SoftSpecies`, with isomorphism unit.
- **Convergence Corollary** (`counitIsoOfUnitIso`, `newtonSeriesIsoOfSoftAnalyticIso`,
  `newtonSeriesIsoSoftAnalytic`, `newtonSeriesIsoPowerSeries`, `newtonSeriesIsoAnalytic`,
  `deltaStarObjIsoDeltaIter`, `newtonSeriesObjIsoCoend`): any soft analytic functor (in
  particular any power series functor or classical analytic functor) is naturally isomorphic to
  the Newton series of its iterated differences `∫^{n ∈ Surj} X^n × Δ^n[F](0)`.
- **Infinite-power example** (`finImagePowerFunctor`, `isTaut_finImagePowerFunctor`,
  `finImagePowerInclusion`, `newtonSeriesPowerFunctorIsoFinImage`,
  `newtonSeriesPowerFunctor_counit_factor`, `not_iso_newtonSeriesPowerFunctor_self_of_infinite`):
  for a power functor `X ↦ X^A`, the Newton series converges to the finite-image subfunctor
  `{ f : A → X // (Set.range f).Finite }`, which is taut and differs from `X^A` whenever `A`
  is infinite.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits

section NewtonSummationPartI
universe u

/-- Every component of `softAnalyticUnit G` factors through
`deltaStarIncl (softAnalyticTautFunctor.obj G)` (`Section5.tex:1036–1072`). -/
theorem softAnalyticUnit_mem_range_deltaStarIncl (G : SoftSpecies.{u}) (n : FiniteSurjection)
    (a : G.obj n) :
    (softAnalyticUnit G).app n a ∈
      Set.range ((deltaStarIncl (softAnalyticTautFunctor.{u}.obj G)).app n) := by
  refine (mem_range_deltaStarIncl_app_iff_properMono
    (softAnalyticTautFunctor.{u}.obj G) n ((softAnalyticUnit G).app n a)).mpr ?_
  intro n₀ m hm_inj hm_notbij ⟨z, hz⟩
  let φ : FiniteSurjection.toType.{u}.obj n₀ ⟶ FiniteSurjection.toType.{u}.obj n :=
    ↾fun x ↦ ULift.up (m x.down)
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ ULift.ext (hm_inj (congrArg ULift.down h))
  have hnat := NatTrans.naturality_apply (softAnalyticIsoQuot G).hom φ z
  have hunit : (softAnalyticIsoQuot G).hom.app (FiniteSurjection.toType.{u}.obj n)
      ((softAnalyticUnit G).app n a) = softMk n a ULift.up :=
    ConcreteCategory.congr_hom (congr_app (softAnalyticUnit_comp_softAnalyticIsoQuot_hom G) n) a
  have hmem : softMk n a ULift.up ∈ Set.range ((softAnalyticQuotFunctor G).map φ) := by
    refine ⟨(softAnalyticIsoQuot G).hom.app (FiniteSurjection.toType.{u}.obj n₀) z, ?_⟩
    exact hnat.symm.trans ((congrArg ((softAnalyticIsoQuot G).hom.app _) hz).trans hunit)
  have hsub := (mem_range_softAnalyticQuotFunctor_map_iff_range_subset hφ_inj a
    ULift.up_injective).mp hmem
  apply hm_notbij
  refine ⟨hm_inj, fun j ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsub (Set.mem_range_self j)
  exact ⟨x.down, congrArg ULift.down hx⟩

/-- Component of the unit `η : G ⟶ Δ*[G̃]` in Newton Summation Part I
(`Section5.tex:1084–1091`). -/
noncomputable def newtonSummationUnitApp (G : SoftSpecies.{u}) :
    G ⟶ deltaStarFunctor.{u}.obj (softAnalyticTautFunctor.{u}.obj G) :=
  deltaStarInclLift (softAnalyticTautFunctor.{u}.obj G) (softAnalyticUnit G)
    (softAnalyticUnit_mem_range_deltaStarIncl G)

/-- Composing `newtonSummationUnitApp G` with `deltaStarIncl` recovers `softAnalyticUnit G`. -/
@[reassoc (attr := simp)]
lemma newtonSummationUnitApp_comp_deltaStarIncl (G : SoftSpecies.{u}) :
    newtonSummationUnitApp G ≫ deltaStarIncl (softAnalyticTautFunctor.{u}.obj G) =
      softAnalyticUnit G :=
  deltaStarInclLift_comp_deltaStarIncl (softAnalyticTautFunctor.{u}.obj G)
    (softAnalyticUnit G) (softAnalyticUnit_mem_range_deltaStarIncl G)

/-- Naturality of `newtonSummationUnitApp` in the soft species `G`. -/
lemma newtonSummationUnitApp_naturality {G H : SoftSpecies.{u}} (t : G ⟶ H) :
    t ≫ newtonSummationUnitApp H =
      newtonSummationUnitApp G ≫
        deltaStarFunctor.{u}.map (softAnalyticTautFunctor.{u}.map t) := by
  have : Mono (deltaStarIncl (softAnalyticTautFunctor.{u}.obj H)) := inferInstance
  rw [← cancel_mono (deltaStarIncl (softAnalyticTautFunctor.{u}.obj H)), Category.assoc,
    Category.assoc, newtonSummationUnitApp_comp_deltaStarIncl,
    deltaStarFunctor_map_comp_deltaStarIncl, ← Category.assoc,
    newtonSummationUnitApp_comp_deltaStarIncl]
  ext n a
  have hnat := ConcreteCategory.congr_hom
    (congr_app ((FiniteSurjection.toType.{u}).lanUnit.naturality t) n) a
  simp only [NatTrans.comp_app, Functor.comp_map, whiskeringLeft_obj_map,
    whiskerLeft_app, Functor.id_map, types_comp_apply] at hnat
  exact hnat

/-- Each component `newtonSummationUnitApp G` is an isomorphism in `SoftSpecies.{u}`
(`Section5.tex:1072–1083`). -/
theorem isIso_newtonSummationUnitApp (G : SoftSpecies.{u}) : IsIso (newtonSummationUnitApp G) := by
  refine (NatTrans.isIso_iff_isIso_app (newtonSummationUnitApp G)).mpr fun n ↦ ?_
  rw [isIso_iff_bijective]
  constructor
  · intro a b hab
    have hcomp := congrArg ((deltaStarIncl (softAnalyticTautFunctor.{u}.obj G)).app n) hab
    have hunit : (softAnalyticUnit G).app n a = (softAnalyticUnit G).app n b := by
      have hc := ConcreteCategory.congr_hom
        (congr_app (newtonSummationUnitApp_comp_deltaStarIncl G) n)
      exact (hc a).symm.trans (hcomp.trans (hc b))
    have hq : softMk n a ULift.up = softMk n b ULift.up := by
      have ha := ConcreteCategory.congr_hom
        (congr_app (softAnalyticUnit_comp_softAnalyticIsoQuot_hom G) n) a
      have hb := ConcreteCategory.congr_hom
        (congr_app (softAnalyticUnit_comp_softAnalyticIsoQuot_hom G) n) b
      exact ha.symm.trans ((congrArg ((softAnalyticIsoQuot G).hom.app _) hunit).trans hb)
    obtain ⟨_, σ, hcomp, hba⟩ :=
      (softMk_eq_iff_of_injective a b ULift.up_injective ULift.up_injective).mp hq
    have hσ : σ = Equiv.refl (Fin n.len) :=
      Equiv.ext fun i ↦ (ULift.up_injective (congrFun hcomp i)).symm
    have hIso : (FiniteSurjection.equivEquivIso σ).hom = 𝟙 n := by
      subst hσ; rfl
    rw [hba, hIso, G.map_id]; rfl
  · intro y
    let z := (deltaStarIncl (softAnalyticTautFunctor.{u}.obj G)).app n y
    let q := (softAnalyticIsoQuot G).hom.app (FiniteSurjection.toType.{u}.obj n) z
    obtain ⟨k, b, f, hf_inj, hq⟩ := exists_injective_rep G (FiniteSurjection.toType.{u}.obj n) q
    let m : Fin k.len → Fin n.len := fun i ↦ (f i).down
    have hm_inj : Function.Injective m := fun _ _ h ↦ hf_inj (ULift.ext h)
    have hm_bij : Function.Bijective m := by
      by_contra hm_notbij
      have hnot := (mem_range_deltaStarIncl_app_iff_properMono
        (softAnalyticTautFunctor.{u}.obj G) n z).mp ⟨y, rfl⟩ k m hm_inj hm_notbij
      let φ : FiniteSurjection.toType.{u}.obj k ⟶ FiniteSurjection.toType.{u}.obj n :=
        ↾fun x ↦ ULift.up (m x.down)
      let upK : Fin k.len → FiniteSurjection.toType.{u}.obj k := ULift.up
      have hq' : (softAnalyticQuotFunctor G).map φ (softMk k b upK) = q := by
        change softMk k b (fun i ↦ ULift.up (m i)) = q
        exact hq.symm
      have hinv := NatTrans.naturality_apply (softAnalyticIsoQuot G).inv φ (softMk k b upK)
      have hinv_u : (softAnalyticIsoQuot G).inv.app (FiniteSurjection.toType.{u}.obj k)
          (softMk k b upK) = (softAnalyticUnit G).app k b :=
        ConcreteCategory.congr_hom
          (congr_app (softAnalyticQuotUnit_comp_softAnalyticIsoQuot_inv G) k) b
      have hhi : (softAnalyticIsoQuot G).inv.app (FiniteSurjection.toType.{u}.obj n) q = z :=
        ConcreteCategory.congr_hom ((softAnalyticIsoQuot G).hom_inv_id_app _) z
      have hz_mem : (softAnalyticFunctor G).map φ ((softAnalyticUnit G).app k b) = z :=
        (congrArg ((softAnalyticFunctor G).map φ) hinv_u.symm).trans
          (hinv.symm.trans ((congrArg ((softAnalyticIsoQuot G).inv.app _) hq').trans hhi))
      exact hnot ⟨(softAnalyticUnit G).app k b, hz_mem⟩
    let e : Fin k.len ≃ Fin n.len := Equiv.ofBijective m hm_bij
    let σ : k ⟶ n := (FiniteSurjection.equivEquivIso e).hom
    let upN : Fin n.len → FiniteSurjection.toType.{u}.obj n := ULift.up
    have hfσ : f = upN ∘ σ := funext fun _ ↦ rfl
    have hq_unit : q = (softAnalyticQuotUnit G).app n (G.map σ b) := by
      rw [hq, hfσ]
      exact softMk_comp_surj σ b upN
    have hinv_u : (softAnalyticIsoQuot G).inv.app (FiniteSurjection.toType.{u}.obj n)
        ((softAnalyticQuotUnit G).app n (G.map σ b)) = (softAnalyticUnit G).app n (G.map σ b) :=
      ConcreteCategory.congr_hom
        (congr_app (softAnalyticQuotUnit_comp_softAnalyticIsoQuot_inv G) n) (G.map σ b)
    have hhi : (softAnalyticIsoQuot G).inv.app (FiniteSurjection.toType.{u}.obj n) q = z :=
      ConcreteCategory.congr_hom ((softAnalyticIsoQuot G).hom_inv_id_app _) z
    have hz_unit : z = (softAnalyticUnit G).app n (G.map σ b) :=
      hhi.symm.trans ((congrArg ((softAnalyticIsoQuot G).inv.app _) hq_unit).trans hinv_u)
    have hfac : (deltaStarIncl (softAnalyticTautFunctor.{u}.obj G)).app n
        ((newtonSummationUnitApp G).app n (G.map σ b)) =
        (softAnalyticUnit G).app n (G.map σ b) :=
      ConcreteCategory.congr_hom
        (congr_app (newtonSummationUnitApp_comp_deltaStarIncl G) n) (G.map σ b)
    have hincl : (deltaStarIncl (softAnalyticTautFunctor.{u}.obj G)).app n y =
        (deltaStarIncl (softAnalyticTautFunctor.{u}.obj G)).app n
          ((newtonSummationUnitApp G).app n (G.map σ b)) :=
      hz_unit.trans hfac.symm
    exact ⟨G.map σ b,
      (injective_deltaStarIncl_app (softAnalyticTautFunctor.{u}.obj G) n hincl).symm⟩

/-- Typeclass instance witnessing that `newtonSummationUnitApp G` is an isomorphism. -/
noncomputable instance instIsIsoNewtonSummationUnitApp (G : SoftSpecies.{u}) :
    IsIso (newtonSummationUnitApp G) :=
  isIso_newtonSummationUnitApp G

/-- Newton Summation Theorem, Part I (`Section5.tex:1021–1025`): for soft species, summing and
then taking iterated differences gives a natural isomorphism `G ≅ Δ*[G̃]`. -/
noncomputable def newtonSummationUnitIso :
    𝟭 SoftSpecies.{u} ≅ softAnalyticTautFunctor.{u} ⋙ deltaStarFunctor.{u} :=
  NatIso.ofComponents
    (fun G ↦ have : IsIso (newtonSummationUnitApp G) := isIso_newtonSummationUnitApp G
      asIso (newtonSummationUnitApp G))
    fun f ↦ newtonSummationUnitApp_naturality f

/-- Component evaluation of `newtonSummationUnitIso.hom`. -/
@[simp] lemma newtonSummationUnitIso_hom_app (G : SoftSpecies.{u}) :
    newtonSummationUnitIso.{u}.hom.app G = newtonSummationUnitApp G := rfl

end NewtonSummationPartI

section NewtonSummationPartII
universe u

private lemma natTrans_softAnalyticQuot_apply {G : SoftSpecies.{u}} {F : Type u ⥤ Type u}
    (t : softAnalyticFunctor G ⟶ F) (X : Type u) (n : FiniteSurjection) (a : G.obj n)
    (f : Fin n.len → X) :
    ((softAnalyticIsoQuot G).inv ≫ t).app X (softMk n a f) =
      F.map (↾fun i : FiniteSurjection.toType.{u}.obj n ↦ f i.down)
        ((softAnalyticUnit G ≫ whiskerLeft FiniteSurjection.toType.{u} t).app n a) := by
  let ψ : FiniteSurjection.toType.{u}.obj n ⟶ X := ↾fun i ↦ f i.down
  let upN : Fin n.len → FiniteSurjection.toType.{u}.obj n := ULift.up
  have hmk : softMk n a f = (softAnalyticQuotFunctor G).map ψ (softMk n a upN) := rfl
  have hinv_nat := NatTrans.naturality_apply (softAnalyticIsoQuot G).inv ψ (softMk n a upN)
  have hunit : (softAnalyticIsoQuot G).inv.app (FiniteSurjection.toType.{u}.obj n)
      (softMk n a upN) = (softAnalyticUnit G).app n a :=
    ConcreteCategory.congr_hom
      (congr_app (softAnalyticQuotUnit_comp_softAnalyticIsoQuot_inv G) n) a
  have ht_nat := NatTrans.naturality_apply t ψ ((softAnalyticUnit G).app n a)
  calc
    ((softAnalyticIsoQuot G).inv ≫ t).app X (softMk n a f)
        = t.app X ((softAnalyticIsoQuot G).inv.app X
            ((softAnalyticQuotFunctor G).map ψ (softMk n a upN))) := by rw [hmk]; rfl
    _ = t.app X ((softAnalyticFunctor G).map ψ
          ((softAnalyticIsoQuot G).inv.app _ (softMk n a upN))) := by rw [hinv_nat]
    _ = t.app X ((softAnalyticFunctor G).map ψ ((softAnalyticUnit G).app n a)) := by rw [hunit]
    _ = F.map ψ (t.app (FiniteSurjection.toType.{u}.obj n) ((softAnalyticUnit G).app n a)) :=
        ht_nat
    _ = F.map ψ ((softAnalyticUnit G ≫ whiskerLeft FiniteSurjection.toType.{u} t).app n a) := rfl

/-- Tautness bridge (`Section5.tex:1102–1216`): a natural transformation `t : G̃ ⟶ F` is taut
if and only if its Kan-extension transpose `u : G ⟶ F ∘ J` factors through `Δ*[F] ↣ F ∘ J`. -/
theorem isTautNatTrans_lanDesc_iff {G : SoftSpecies.{u}} (F : TautEndo (Type u))
    (t : softAnalyticFunctor G ⟶ F.1) :
    IsTautNatTrans t ↔
      ∀ (n : FiniteSurjection) (a : G.obj n),
        (softAnalyticUnit G ≫ whiskerLeft FiniteSurjection.toType.{u} t).app n a ∈
          Set.range ((deltaStarIncl F).app n) := by
  have : IsTaut F.1 := F.2
  let u := softAnalyticUnit G ≫ whiskerLeft FiniteSurjection.toType.{u} t
  constructor
  · intro ht n a
    refine (mem_range_deltaStarIncl_app_iff_properMono F n (u.app n a)).mpr ?_
    intro n₀ m hm_inj hm_notbij ⟨x, hx⟩
    let φ : FiniteSurjection.toType.{u}.obj n₀ ⟶ FiniteSurjection.toType.{u}.obj n :=
      ↾fun i ↦ ULift.up (m i.down)
    have hφ_inj : Function.Injective φ :=
      fun _ _ h ↦ ULift.ext (hm_inj (congrArg ULift.down h))
    have : Mono φ := (ofHom_mono_iff_injective _).2 hφ_inj
    have hcomm : F.1.map φ x = t.app (FiniteSurjection.toType.{u}.obj n)
        ((softAnalyticUnit G).app n a) := hx
    obtain ⟨w, _, hwg⟩ := Types.exists_of_isPullback (ht.isPullback φ) x
      ((softAnalyticUnit G).app n a) hcomm
    let q := (softAnalyticIsoQuot G).hom.app (FiniteSurjection.toType.{u}.obj n₀) w
    obtain ⟨k, b, g, hg_inj, hqg⟩ :=
      exists_injective_rep G (FiniteSurjection.toType.{u}.obj n₀) q
    have hnat := NatTrans.naturality_apply (softAnalyticIsoQuot G).hom φ w
    have hunit : (softAnalyticIsoQuot G).hom.app (FiniteSurjection.toType.{u}.obj n)
        ((softAnalyticUnit G).app n a) = softMk n a ULift.up :=
      ConcreteCategory.congr_hom (congr_app (softAnalyticUnit_comp_softAnalyticIsoQuot_hom G) n) a
    have hq_eq : softMk k b (φ ∘ g) = softMk n a ULift.up := by
      have h1 : softMk k b (φ ∘ g) = (softAnalyticQuotFunctor G).map φ (softMk k b g) := rfl
      have h2 : (softAnalyticQuotFunctor G).map φ (softMk k b g) =
          (softAnalyticQuotFunctor G).map φ q :=
        congrArg ((softAnalyticQuotFunctor G).map φ) hqg.symm
      have h3 : (softAnalyticIsoQuot G).hom.app _ ((softAnalyticFunctor G).map φ w) =
          (softAnalyticIsoQuot G).hom.app _ ((softAnalyticUnit G).app n a) :=
        congrArg ((softAnalyticIsoQuot G).hom.app _) hwg
      exact h1.trans (h2.trans (hnat.symm.trans (h3.trans hunit)))
    have hφg_inj : Function.Injective (φ ∘ g) := hφ_inj.comp hg_inj
    obtain ⟨_, σ, hcomp, -⟩ :=
      (softMk_eq_iff_of_injective b a hφg_inj ULift.up_injective).mp hq_eq
    apply hm_notbij
    refine ⟨hm_inj, fun j ↦ ⟨(g (σ.symm j)).down, ?_⟩⟩
    have hj := congrArg ULift.down (congrFun hcomp (σ.symm j))
    change m (g (σ.symm j)).down = σ (σ.symm j) at hj
    rw [σ.apply_symm_apply] at hj
    exact hj
  · intro hu
    let t' : softAnalyticQuotFunctor G ⟶ F.1 := (softAnalyticIsoQuot G).inv ≫ t
    have hcomp : t' ≫ (Iso.refl F.1).hom = (softAnalyticIsoQuot G).inv ≫ t := Category.comp_id t'
    refine IsTautNatTrans.of_iso (softAnalyticIsoQuot G).symm (Iso.refl F.1) hcomp ?_
    have : IsTaut (softAnalyticQuotFunctor G) :=
      (isTaut_iff_of_iso (softAnalyticIsoQuot G)).mp (isTaut_softAnalyticFunctor G)
    refine (isTautNatTrans_types_iff_of_preservesMonomorphisms t').mpr fun Y s ↦ Set.ext fun q ↦ ?_
    let ι : ↥s ⟶ Y := ↾(Subtype.val : s → Y)
    refine ⟨?_, ?_⟩
    · rintro ⟨q₀, rfl⟩
      exact ⟨t'.app (↥s) q₀, (NatTrans.naturality_apply t' ι q₀).symm⟩
    · rintro ⟨y, hy⟩
      obtain ⟨n, a, g, hg_inj, rfl⟩ := exists_injective_rep G Y q
      have ht'q : t'.app Y (softMk n a g) =
          F.1.map (↾fun i : FiniteSurjection.toType.{u}.obj n ↦ g i.down) (u.app n a) :=
        natTrans_softAnalyticQuot_apply t Y n a g
      have hEq : F.1.map (↾fun i : FiniteSurjection.toType.{u}.obj n ↦ g i.down) (u.app n a) =
          F.1.map ι y := ht'q.symm.trans hy.symm
      have : Mono ι := (ofHom_mono_iff_injective Subtype.val).2 Subtype.val_injective
      let incl : s → Y := Subtype.val
      have hpbF := IsTaut.map_isPullback (F := F.1)
        (FiniteSurjection.isPullback_pullbackFin.{u} g
          (Subtype.val_injective : Function.Injective incl))
      obtain ⟨x, hx₁, _⟩ := Types.exists_of_isPullback hpbF (u.app n a) y hEq
      have hnotproper : ¬¬ Function.Bijective (FiniteSurjection.pullbackIncl g incl) := by
        intro hnb
        exact (mem_range_deltaStarIncl_app_iff_properMono F n (u.app n a)).mp (hu n a)
          (FiniteSurjection.pullbackObj g incl)
          (FiniteSurjection.pullbackIncl g incl)
          (FiniteSurjection.injective_pullbackIncl g incl) hnb ⟨x, hx₁⟩
      have hbij : Function.Bijective (FiniteSurjection.pullbackIncl g incl) :=
        not_not.mp hnotproper
      have hsub := (FiniteSurjection.bijective_pullbackIncl_iff_range_subset g incl).mp hbij
      exact (mem_range_softAnalyticQuotFunctor_map_iff_range_subset Subtype.val_injective a
        hg_inj).mpr hsub

/-- Newton Summation Theorem, Part II (`Section5.tex:1028–1031`): `softAnalyticTautFunctor` is
left adjoint to `deltaStarFunctor`. -/
noncomputable def softAnalyticDeltaStarAdjunction :
    softAnalyticTautFunctor.{u} ⊣ deltaStarFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F ↦
        { toFun := fun t ↦
            deltaStarInclLift F
              (softAnalyticUnit G ≫ whiskerLeft FiniteSurjection.toType.{u} t.1)
              ((isTautNatTrans_lanDesc_iff F t.1).mp t.2)
          invFun := fun v ↦
            let t := (softAnalyticFunctor G).descOfIsLeftKanExtension
              (softAnalyticUnit G) F.1 (v ≫ deltaStarIncl F)
            have ht : IsTautNatTrans t := (isTautNatTrans_lanDesc_iff F t).mpr fun n a ↦ by
              have hfac := ConcreteCategory.congr_hom (congr_app
                ((softAnalyticFunctor G).descOfIsLeftKanExtension_fac
                  (softAnalyticUnit G) F.1 (v ≫ deltaStarIncl F)) n) a
              rw [hfac]
              exact ⟨v.app n a, rfl⟩
            ⟨t, ht⟩
          left_inv := fun t ↦ by
            apply TautFunctorCat.hom_ext
            refine (softAnalyticFunctor G).hom_ext_of_isLeftKanExtension
              (softAnalyticUnit G) _ _ ?_
            have h1 := (softAnalyticFunctor G).descOfIsLeftKanExtension_fac
              (softAnalyticUnit G) F.1
              (deltaStarInclLift F
                (softAnalyticUnit G ≫ whiskerLeft FiniteSurjection.toType.{u} t.1)
                ((isTautNatTrans_lanDesc_iff F t.1).mp t.2) ≫ deltaStarIncl F)
            have h2 := deltaStarInclLift_comp_deltaStarIncl F
              (softAnalyticUnit G ≫ whiskerLeft FiniteSurjection.toType.{u} t.1)
              ((isTautNatTrans_lanDesc_iff F t.1).mp t.2)
            exact h1.trans h2
          right_inv := fun v ↦ by
            have : Mono (deltaStarIncl F) := inferInstance
            rw [← cancel_mono (deltaStarIncl F)]
            dsimp only
            rw [deltaStarInclLift_comp_deltaStarIncl, Functor.descOfIsLeftKanExtension_fac] }
      homEquiv_naturality_left_symm := fun {G' G F} f v ↦ by
        apply TautFunctorCat.hom_ext
        refine (softAnalyticFunctor G').hom_ext_of_isLeftKanExtension
          (softAnalyticUnit G') _ _ ?_
        have hL := fun n a ↦ ConcreteCategory.congr_hom (congr_app
          ((softAnalyticFunctor G').descOfIsLeftKanExtension_fac
            (softAnalyticUnit G') F.1 ((f ≫ v) ≫ deltaStarIncl F)) n) a
        have hR := fun n a ↦ ConcreteCategory.congr_hom (congr_app
          ((softAnalyticFunctor G).descOfIsLeftKanExtension_fac
            (softAnalyticUnit G) F.1 (v ≫ deltaStarIncl F)) n) a
        ext n a
        have hnat := ConcreteCategory.congr_hom
          (congr_app ((FiniteSurjection.toType.{u}).lanUnit.naturality f) n) a
        simp only [NatTrans.comp_app, Functor.comp_map, whiskeringLeft_obj_map,
          whiskerLeft_app, Functor.id_map, types_comp_apply] at hnat
        have hnat' : (softAnalyticUnit G).app n (f.app n a) =
            ((FiniteSurjection.toType.{u}).lan.map f).app
              (FiniteSurjection.toType.{u}.obj n) ((softAnalyticUnit G').app n a) := hnat
        have hL' : ((softAnalyticFunctor G').descOfIsLeftKanExtension
            (softAnalyticUnit G') F.1 ((f ≫ v) ≫ deltaStarIncl F)).app
            (FiniteSurjection.toType.{u}.obj n) ((softAnalyticUnit G').app n a) =
            (deltaStarIncl F).app n (v.app n (f.app n a)) := hL n a
        have hR' : ((softAnalyticFunctor G).descOfIsLeftKanExtension
            (softAnalyticUnit G) F.1 (v ≫ deltaStarIncl F)).app
            (FiniteSurjection.toType.{u}.obj n) ((softAnalyticUnit G).app n (f.app n a)) =
            (deltaStarIncl F).app n (v.app n (f.app n a)) := hR n (f.app n a)
        exact hL'.trans (hR'.symm.trans (congrArg _ hnat'))
      homEquiv_naturality_right := fun {G F F'} t g ↦ by
        have : Mono (deltaStarIncl F') := inferInstance
        rw [← cancel_mono (deltaStarIncl F')]
        simp only [Equiv.coe_fn_mk, Category.assoc, deltaStarFunctor_map_comp_deltaStarIncl]
        rw [← Category.assoc]
        have hL := deltaStarInclLift_comp_deltaStarIncl F'
          (softAnalyticUnit G ≫ whiskerLeft FiniteSurjection.toType.{u} (t ≫ g).1)
          ((isTautNatTrans_lanDesc_iff F' (t ≫ g).1).mp (t ≫ g).2)
        have hR := deltaStarInclLift_comp_deltaStarIncl F
          (softAnalyticUnit G ≫ whiskerLeft FiniteSurjection.toType.{u} t.1)
          ((isTautNatTrans_lanDesc_iff F t.1).mp t.2)
        change deltaStarInclLift F' _ _ ≫ deltaStarIncl F' =
          (deltaStarInclLift F _ _ ≫ deltaStarIncl F) ≫
            whiskerLeft FiniteSurjection.toType.{u} g.1
        rw [hL, hR]
        rfl }

/-- The unit of `softAnalyticDeltaStarAdjunction` agrees with `newtonSummationUnitApp`. -/
@[simp]
lemma softAnalyticDeltaStarAdjunction_unit_app (G : SoftSpecies.{u}) :
    softAnalyticDeltaStarAdjunction.{u}.unit.app G = newtonSummationUnitApp G := by
  have : Mono (deltaStarIncl (softAnalyticTautFunctor.{u}.obj G)) := inferInstance
  rw [← cancel_mono (deltaStarIncl (softAnalyticTautFunctor.{u}.obj G))]
  dsimp only [softAnalyticDeltaStarAdjunction]
  rw [Adjunction.mkOfHomEquiv_unit_app]
  dsimp only [Equiv.coe_fn_mk]
  rw [deltaStarInclLift_comp_deltaStarIncl]
  refine Eq.trans ?_ (newtonSummationUnitApp_comp_deltaStarIncl G).symm
  ext n a; rfl

/-- The unit natural transformation of `softAnalyticDeltaStarAdjunction` equals
`newtonSummationUnitIso.hom`. -/
lemma softAnalyticDeltaStarAdjunction_unit_eq :
    softAnalyticDeltaStarAdjunction.{u}.unit = newtonSummationUnitIso.{u}.hom := by
  ext G n a
  exact ConcreteCategory.congr_hom (congr_app (softAnalyticDeltaStarAdjunction_unit_app G) n) a

/-- The unit of `softAnalyticDeltaStarAdjunction` is a natural isomorphism. -/
theorem isIso_softAnalyticDeltaStarAdjunction_unit :
    IsIso softAnalyticDeltaStarAdjunction.{u}.unit := by
  rw [softAnalyticDeltaStarAdjunction_unit_eq]
  infer_instance

/-- Typeclass instance witnessing that `softAnalyticDeltaStarAdjunction.unit` is an iso. -/
noncomputable instance instIsIsoSoftAnalyticDeltaStarAdjunctionUnit :
    IsIso softAnalyticDeltaStarAdjunction.{u}.unit :=
  isIso_softAnalyticDeltaStarAdjunction_unit

/-- Unfolding the underlying natural transformation of the counit of
`softAnalyticDeltaStarAdjunction`. -/
lemma softAnalyticDeltaStarAdjunction_counit_app_val (F : TautEndo (Type u)) :
    (softAnalyticDeltaStarAdjunction.{u}.counit.app F).1 =
      (softAnalyticFunctor (deltaStarFunctor.{u}.obj F)).descOfIsLeftKanExtension
        (softAnalyticUnit (deltaStarFunctor.{u}.obj F)) F.1 (deltaStarIncl F) := by
  dsimp only [softAnalyticDeltaStarAdjunction]
  rw [Adjunction.mkOfHomEquiv_counit_app]
  change (softAnalyticFunctor (deltaStarFunctor.{u}.obj F)).descOfIsLeftKanExtension
    (softAnalyticUnit (deltaStarFunctor.{u}.obj F)) F.1 (𝟙 _ ≫ deltaStarIncl F) = _
  rw [Category.id_comp]

/-- Universal property of the counit of `softAnalyticDeltaStarAdjunction` under precomposition
with `softAnalyticUnit`. -/
@[reassoc (attr := simp)]
lemma softAnalyticUnit_comp_counit (F : TautEndo (Type u)) :
    softAnalyticUnit (deltaStarFunctor.{u}.obj F) ≫
        whiskerLeft FiniteSurjection.toType.{u}
          (softAnalyticDeltaStarAdjunction.{u}.counit.app F).1 =
      deltaStarIncl F := by
  rw [softAnalyticDeltaStarAdjunction_counit_app_val]
  exact (softAnalyticFunctor (deltaStarFunctor.{u}.obj F)).descOfIsLeftKanExtension_fac
    (softAnalyticUnit (deltaStarFunctor.{u}.obj F)) F.1 (deltaStarIncl F)

end NewtonSummationPartII

section ConvergenceCorollary
universe u

/-- On objects in the essential image of `softAnalyticTautFunctor`, the counit of
`softAnalyticDeltaStarAdjunction` is an isomorphism (by the left triangle identity and
invertibility of the unit). -/
theorem isIso_counit_of_softAnalyticTautFunctor (G : SoftSpecies.{u}) :
    IsIso (softAnalyticDeltaStarAdjunction.{u}.counit.app (softAnalyticTautFunctor.{u}.obj G)) := by
  have hid : IsIso (𝟙 (softAnalyticTautFunctor.{u}.obj G)) := inferInstance
  have : IsIso (softAnalyticTautFunctor.{u}.map (softAnalyticDeltaStarAdjunction.{u}.unit.app G) ≫
      softAnalyticDeltaStarAdjunction.{u}.counit.app (softAnalyticTautFunctor.{u}.obj G)) :=
    (softAnalyticDeltaStarAdjunction.{u}.left_triangle_components G).symm ▸ hid
  exact IsIso.of_isIso_comp_left
    (softAnalyticTautFunctor.{u}.map (softAnalyticDeltaStarAdjunction.{u}.unit.app G))
    (softAnalyticDeltaStarAdjunction.{u}.counit.app (softAnalyticTautFunctor.{u}.obj G))

/-- Counit isomorphism `softAnalyticTautFunctor (deltaStarFunctor (softAnalyticTautFunctor G)) ≅
softAnalyticTautFunctor G` induced by the invertible unit (`Section5.tex:1219–1226`). -/
noncomputable def counitIsoOfUnitIso (G : SoftSpecies.{u}) :
    softAnalyticTautFunctor.{u}.obj
        (deltaStarFunctor.{u}.obj (softAnalyticTautFunctor.{u}.obj G)) ≅
      softAnalyticTautFunctor.{u}.obj G :=
  have : IsIso (softAnalyticDeltaStarAdjunction.{u}.counit.app
      (softAnalyticTautFunctor.{u}.obj G)) :=
    isIso_counit_of_softAnalyticTautFunctor G
  asIso (softAnalyticDeltaStarAdjunction.{u}.counit.app (softAnalyticTautFunctor.{u}.obj G))

/-- For any taut functor `F` isomorphic to some `softAnalyticFunctor G`, the counit
`softAnalyticTautFunctor (deltaStarFunctor ⟨F, _⟩) ⟶ ⟨F, _⟩` is an isomorphism. -/
theorem isIso_counit_of_softAnalyticIso {G : SoftSpecies.{u}} {F : Type u ⥤ Type u} [hF : IsTaut F]
    (e : softAnalyticFunctor G ≅ F) :
    IsIso (softAnalyticDeltaStarAdjunction.{u}.counit.app ⟨F, hF⟩) := by
  let e' : softAnalyticTautFunctor.{u}.obj G ≅ ⟨F, hF⟩ := TautFunctorCat.isoMk e
  have hnat : softAnalyticTautFunctor.{u}.map (deltaStarFunctor.{u}.map e'.hom) ≫
      softAnalyticDeltaStarAdjunction.{u}.counit.app ⟨F, hF⟩ =
      softAnalyticDeltaStarAdjunction.{u}.counit.app (softAnalyticTautFunctor.{u}.obj G) ≫
        e'.hom :=
    softAnalyticDeltaStarAdjunction.{u}.counit.naturality e'.hom
  have : IsIso (softAnalyticDeltaStarAdjunction.{u}.counit.app
      (softAnalyticTautFunctor.{u}.obj G)) :=
    isIso_counit_of_softAnalyticTautFunctor G
  have : IsIso (softAnalyticTautFunctor.{u}.map (deltaStarFunctor.{u}.map e'.hom) ≫
      softAnalyticDeltaStarAdjunction.{u}.counit.app ⟨F, hF⟩) := by
    rw [hnat]
    infer_instance
  exact IsIso.of_isIso_comp_left
    (softAnalyticTautFunctor.{u}.map (deltaStarFunctor.{u}.map e'.hom))
    (softAnalyticDeltaStarAdjunction.{u}.counit.app ⟨F, hF⟩)

/-- Newton series convergence (`Section5.tex:1219–1226`): any functor `F` isomorphic to a soft
analytic functor `softAnalyticFunctor G` is naturally isomorphic to the soft analytic functor
of its difference soft species `Δ*[F]`. -/
noncomputable def newtonSeriesIsoOfSoftAnalyticIso {G : SoftSpecies.{u}} {F : Type u ⥤ Type u}
    [hF : IsTaut F] (e : softAnalyticFunctor G ≅ F) :
    softAnalyticFunctor (deltaStarFunctor.{u}.obj ⟨F, hF⟩) ≅ F :=
  have : IsIso (softAnalyticDeltaStarAdjunction.{u}.counit.app ⟨F, hF⟩) :=
    isIso_counit_of_softAnalyticIso e
  TautFunctorCat.forget.mapIso
    (asIso (softAnalyticDeltaStarAdjunction.{u}.counit.app ⟨F, hF⟩))

/-- Newton series convergence for a soft analytic functor `softAnalyticFunctor G`. -/
noncomputable def newtonSeriesIsoSoftAnalytic (G : SoftSpecies.{u}) :
    softAnalyticFunctor (deltaStarFunctor.{u}.obj (softAnalyticTautFunctor.{u}.obj G)) ≅
      softAnalyticFunctor G :=
  newtonSeriesIsoOfSoftAnalyticIso (Iso.refl (softAnalyticFunctor G))

/-- Newton series convergence for a power series functor `powerSeriesFunctor C`
(`Section5.tex:1221–1225`). -/
noncomputable def newtonSeriesIsoPowerSeries (C : ℕ → Type u) :
    softAnalyticFunctor
        (deltaStarFunctor.{u}.obj ⟨powerSeriesFunctor C, isTaut_powerSeriesFunctor C⟩) ≅
      powerSeriesFunctor C :=
  have : IsTaut (powerSeriesFunctor C) := isTaut_powerSeriesFunctor C
  newtonSeriesIsoOfSoftAnalyticIso (softAnalyticPowerSeriesIso C)

/-- Newton series convergence for a classical analytic functor `analyticFunctor S`
(`Section5.tex:1221–1225`). -/
noncomputable def newtonSeriesIsoAnalytic (S : Species.{u}) :
    softAnalyticFunctor (deltaStarFunctor.{u}.obj ⟨analyticFunctor S, isTaut_analyticFunctor S⟩)
      ≅ analyticFunctor S :=
  have : IsTaut (analyticFunctor S) := isTaut_analyticFunctor S
  newtonSeriesIsoOfSoftAnalyticIso (softAnalyticSoftenIso S)

/-- Coefficient identification `(Δ*[F])(n) ≅ Δ^n[F](0)` (`Section5.tex:1224`). -/
def deltaStarObjIsoDeltaIter (F : Type u ⥤ Type u) [hF : IsTaut F] (n : ℕ) :
    (deltaStarFunctor.{u}.obj ⟨F, hF⟩).obj (.mk n) ≅ (deltaIter n F).obj PEmpty.{u + 1} :=
  deltaStarAtObjIsoDeltaIter PEmpty.{u + 1} F (.mk n)

/-- Coend form of Newton series convergence (`Section5.tex:1224`): for any functor `F` isomorphic
to a soft analytic functor, `F.obj X ≅ ∫^{n ∈ Surj} X^n × Δ^n[F](0)`. -/
noncomputable def newtonSeriesObjIsoCoend {G : SoftSpecies.{u}} {F : Type u ⥤ Type u}
    [hF : IsTaut F] (e : softAnalyticFunctor G ≅ F) (X : Type u) :
    F.obj X ≅
      Limits.Types.coend
        (softAnalyticBifunctor (deltaStarFunctor.{u}.obj ⟨F, hF⟩) X) :=
  (newtonSeriesIsoOfSoftAnalyticIso e).symm.app X ≪≫
    softAnalyticObjIsoCoend (deltaStarFunctor.{u}.obj ⟨F, hF⟩) X

/-- Coend Newton series expansion of a power series functor. -/
noncomputable def newtonSeriesObjIsoCoend_powerSeries (C : ℕ → Type u) (X : Type u) :
    (powerSeriesFunctor C).obj X ≅
      Limits.Types.coend (softAnalyticBifunctor
        (deltaStarFunctor.{u}.obj ⟨powerSeriesFunctor C, isTaut_powerSeriesFunctor C⟩) X) :=
  have : IsTaut (powerSeriesFunctor C) := isTaut_powerSeriesFunctor C
  newtonSeriesObjIsoCoend (softAnalyticPowerSeriesIso C) X

/-- Coend Newton series expansion of a classical analytic functor. -/
noncomputable def newtonSeriesObjIsoCoend_analytic (S : Species.{u}) (X : Type u) :
    (analyticFunctor S).obj X ≅
      Limits.Types.coend (softAnalyticBifunctor
        (deltaStarFunctor.{u}.obj ⟨analyticFunctor S, isTaut_analyticFunctor S⟩) X) :=
  have : IsTaut (analyticFunctor S) := isTaut_analyticFunctor S
  newtonSeriesObjIsoCoend (softAnalyticSoftenIso S) X

end ConvergenceCorollary

section InfinitePowerExample
universe u

/-- The finite-image subfunctor `X ↦ { f : A → X // (Set.range f).Finite }` of `X ↦ X^A`
(`Section5.tex:1240–1242`). -/
def finImagePowerFunctor (A : Type u) : Type u ⥤ Type u where
  obj X := { f : A → X // (Set.range f).Finite }
  map g := ↾fun f ↦ ⟨g ∘ f.1, Set.range_comp g f.1 ▸ f.2.image g⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object evaluation of `finImagePowerFunctor`. -/
lemma finImagePowerFunctor_obj (A X : Type u) :
    (finImagePowerFunctor A).obj X = { f : A → X // (Set.range f).Finite } := rfl

/-- Morphism evaluation of `finImagePowerFunctor` on underlying maps. -/
@[simp, grind =] lemma finImagePowerFunctor_map_apply (A : Type u) {X Y : Type u} (g : X ⟶ Y)
    (f : (finImagePowerFunctor A).obj X) :
    ((finImagePowerFunctor A).map g f).1 = g ∘ f.1 := rfl

/-- Extensionality for elements of `(finImagePowerFunctor A).obj X`. -/
@[ext] lemma finImagePowerFunctor_ext {A X : Type u} {f g : (finImagePowerFunctor A).obj X}
    (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- The finite-image power functor `finImagePowerFunctor A` is taut. -/
theorem isTaut_finImagePowerFunctor (A : Type u) : IsTaut (finImagePowerFunctor A) := by
  refine (isTaut_types_iff (finImagePowerFunctor A)).mpr ⟨?_, fun X Z f s ↦ ?_⟩
  · intro X Y g hg h₁ h₂ heq
    exact Subtype.ext (funext fun a ↦ hg (congrFun (congrArg Subtype.val heq) a))
  · ext h
    refine ⟨?_, ?_⟩
    · rintro ⟨h₀, rfl⟩
      have hfin : (Set.range fun a ↦ (⟨f (h₀.1 a).1, (h₀.1 a).2⟩ : ↥s)).Finite := by
        have himg : (Subtype.val '' Set.range fun a ↦
            (⟨f (h₀.1 a).1, (h₀.1 a).2⟩ : ↥s)).Finite := by
          have heq : Subtype.val '' Set.range (fun a ↦ (⟨f (h₀.1 a).1, (h₀.1 a).2⟩ : ↥s)) =
              Set.range (f ∘ Subtype.val ∘ h₀.1) := by
            ext z; simp [Set.mem_image, Set.mem_range]
          rw [heq]
          exact Set.range_comp f (Subtype.val ∘ h₀.1) ▸
            ((Set.range_comp Subtype.val h₀.1 ▸ h₀.2.image Subtype.val).image f)
        exact Set.Finite.of_finite_image himg Subtype.val_injective.injOn
      exact ⟨⟨fun a ↦ ⟨f (h₀.1 a).1, (h₀.1 a).2⟩, hfin⟩, rfl⟩
    · rintro ⟨k, hk⟩
      have hk_eq : f ∘ h.1 = Subtype.val ∘ k.1 := (congrArg Subtype.val hk).symm
      have hmem : ∀ a : A, h.1 a ∈ f ⁻¹' s := fun a ↦ by
        change f (h.1 a) ∈ s
        have ha : f (h.1 a) = (k.1 a).1 := congrFun hk_eq a
        rw [ha]
        exact (k.1 a).2
      have hfin : (Set.range fun a ↦ (⟨h.1 a, hmem a⟩ : ↥(f ⁻¹' s))).Finite := by
        have himg : (Subtype.val '' Set.range fun a ↦
            (⟨h.1 a, hmem a⟩ : ↥(f ⁻¹' s))).Finite := by
          have heq : Subtype.val '' Set.range (fun a ↦ (⟨h.1 a, hmem a⟩ : ↥(f ⁻¹' s))) =
              Set.range h.1 := by
            ext x; simp [Set.mem_image, Set.mem_range]
          rw [heq]
          exact h.2
        exact Set.Finite.of_finite_image himg Subtype.val_injective.injOn
      exact ⟨⟨fun a ↦ ⟨h.1 a, hmem a⟩, hfin⟩, rfl⟩

/-- Canonical inclusion `finImagePowerFunctor A ⟶ powerFunctor A`. -/
def finImagePowerInclusion (A : Type u) : finImagePowerFunctor A ⟶ powerFunctor.{u, u} A where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

/-- Component evaluation of `finImagePowerInclusion`. -/
@[grind =] lemma finImagePowerInclusion_app_apply (A X : Type u)
    (f : (finImagePowerFunctor A).obj X) :
    (finImagePowerInclusion A).app X f = f.1 := rfl

/-- The inclusion `finImagePowerInclusion A` is taut. -/
theorem isTautNatTrans_finImagePowerInclusion (A : Type u) :
    IsTautNatTrans (finImagePowerInclusion A) := by
  have : IsTaut (finImagePowerFunctor A) := isTaut_finImagePowerFunctor A
  have : IsTaut (powerFunctor.{u, u} A) := isTaut_powerFunctor A
  refine (isTautNatTrans_types_iff_of_preservesMonomorphisms (finImagePowerInclusion A)).mpr ?_
  intro Y s
  ext f
  refine ⟨?_, ?_⟩
  · rintro ⟨f₀, rfl⟩
    exact ⟨fun a ↦ ⟨f₀.1 a, (f₀.1 a).2⟩, rfl⟩
  · rintro ⟨g, hg⟩
    have hmem : ∀ a : A, f.1 a ∈ s := fun a ↦ by
      have ha : (g a).1 = f.1 a := congrFun hg a
      rw [← ha]
      exact (g a).2
    have himg : (Subtype.val '' Set.range fun a ↦ (⟨f.1 a, hmem a⟩ : ↥s)).Finite := by
      have heq : Subtype.val '' Set.range (fun a ↦ (⟨f.1 a, hmem a⟩ : ↥s)) = Set.range f.1 := by
        ext x; simp [Set.mem_image, Set.mem_range]
      rw [heq]
      exact f.2
    exact ⟨⟨fun a ↦ ⟨f.1 a, hmem a⟩, Set.Finite.of_finite_image himg Subtype.val_injective.injOn⟩,
      rfl⟩

/-- Elements of `Δ*[X^A](n)` inside `A → ULift (Fin n)` are precisely the surjective maps
`A → Fin n`. -/
theorem mem_range_deltaStarIncl_powerFunctor_iff (A : Type u) (n : FiniteSurjection)
    (φ : A → FiniteSurjection.toType.{u}.obj n) :
    φ ∈ Set.range ((deltaStarIncl ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩).app n) ↔
      Function.Surjective (fun a ↦ (φ a).down) := by
  have hmem := mem_range_deltaStarIncl_app_iff
    ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩ n φ
  refine hmem.trans ⟨?_, ?_⟩
  · intro h i
    by_contra hnot
    have hne : Set.range φ ≠ Set.univ := fun huniv ↦ by
      obtain ⟨a, ha⟩ := Set.eq_univ_iff_forall.mp huniv (ULift.up i)
      exact hnot ⟨a, congrArg ULift.down ha⟩
    exact h (Set.range φ) hne ⟨fun a ↦ ⟨φ a, Set.mem_range_self a⟩, rfl⟩
  · intro hsurj A₀ hA₀ ⟨ψ, hψ⟩
    apply hA₀
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨a, ha⟩ := hsurj x.down
    have hxa : x = φ a := ULift.ext ha.symm
    rw [hxa, ← congrFun hψ a]
    exact (ψ a).2

private noncomputable def deltaStarPowerCoord {A : Type u} {n : FiniteSurjection}
    (c : (deltaStarFunctor.{u}.obj ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩).obj n) :
    A → Fin n.len :=
  fun a ↦ ((deltaStarIncl ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩).app n c a).down

private lemma surjective_deltaStarPowerCoord {A : Type u} {n : FiniteSurjection}
    (c : (deltaStarFunctor.{u}.obj ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩).obj n) :
    Function.Surjective (deltaStarPowerCoord c) :=
  (mem_range_deltaStarIncl_powerFunctor_iff A n _).mp ⟨c, rfl⟩

private lemma deltaStarPowerCoord_inj {A : Type u} {n : FiniteSurjection}
    {c₁ c₂ : (deltaStarFunctor.{u}.obj ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩).obj n}
    (h : deltaStarPowerCoord c₁ = deltaStarPowerCoord c₂) : c₁ = c₂ := by
  apply injective_deltaStarIncl_app ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩ n
  refine funext fun a ↦ ?_
  exact ULift.ext (congrFun h a)

private lemma deltaStarPowerCoord_map {A : Type u} {n m : FiniteSurjection} (σ : n ⟶ m)
    (c : (deltaStarFunctor.{u}.obj ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩).obj n) :
    deltaStarPowerCoord ((deltaStarFunctor.{u}.obj
      ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩).map σ c) = σ ∘ deltaStarPowerCoord c := by
  funext a
  have hnat := NatTrans.naturality_apply
    (deltaStarIncl ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩) σ c
  have ha := congrArg ULift.down (congrFun hnat a)
  exact ha

private noncomputable def deltaStarPowerToFinImg (A X : Type u) :
    SoftAnalyticQuot
        (deltaStarFunctor.{u}.obj ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩) X →
      (finImagePowerFunctor A).obj X :=
  Quotient.lift
    (fun t ↦ ⟨t.f ∘ deltaStarPowerCoord t.a,
      (Set.finite_range t.f).subset (Set.range_comp_subset_range (deltaStarPowerCoord t.a) t.f)⟩)
    fun x y h ↦ by
      refine @Relation.EqvGen.rec _ SoftAnalyticStep
        (fun a b _ ↦ (⟨a.f ∘ deltaStarPowerCoord a.a,
          (Set.finite_range a.f).subset
            (Set.range_comp_subset_range (deltaStarPowerCoord a.a) a.f)⟩ :
          (finImagePowerFunctor A).obj X) =
          ⟨b.f ∘ deltaStarPowerCoord b.a,
          (Set.finite_range b.f).subset
            (Set.range_comp_subset_range (deltaStarPowerCoord b.a) b.f)⟩)
        (fun p q ⟨σ, hf, ha⟩ ↦ Subtype.ext <| by
          change p.f ∘ deltaStarPowerCoord p.a = q.f ∘ deltaStarPowerCoord q.a
          rw [ha, deltaStarPowerCoord_map σ p.a, hf]; rfl)
        (fun _ ↦ rfl) (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
        x y ((monoEquivRel_iff_eqvGen_step x y).mp h)

/-- The Newton series of the power functor `X ↦ X^A` converges to `finImagePowerFunctor A`
(`Section5.tex:1238–1242`). -/
@[no_expose]
noncomputable def newtonSeriesPowerFunctorIsoFinImage (A : Type u) :
    softAnalyticFunctor (deltaStarFunctor.{u}.obj ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩)
      ≅ finImagePowerFunctor A := by
  let P : TautEndo (Type u) := ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩
  let G : SoftSpecies.{u} := deltaStarFunctor.{u}.obj P
  let ofFinImg (X : Type u) (h : (finImagePowerFunctor A).obj X) : SoftAnalyticQuot G X := by
    classical
    let S : Set X := Set.range h.1
    let instFin : Fintype S := h.2.fintype
    let n : FiniteSurjection := FiniteSurjection.mk S.ncard
    let e : Fin n.len ≃ S := (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard S)).symm
    let φ : A → FiniteSurjection.toType.{u}.obj n :=
      fun a ↦ ULift.up (e.symm ⟨h.1 a, Set.mem_range_self a⟩)
    have hφ_surj : Function.Surjective (fun a ↦ (φ a).down) := fun j ↦ by
      obtain ⟨a, ha⟩ := (e j).2
      exact ⟨a, e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext ha)⟩
    have hc : φ ∈ Set.range ((deltaStarIncl P).app n) :=
      (mem_range_deltaStarIncl_powerFunctor_iff A n φ).mpr hφ_surj
    exact softMk n hc.choose (fun j ↦ (e j).1)
  have hQuotIso : softAnalyticQuotFunctor G ≅ finImagePowerFunctor A :=
    NatIso.ofComponents
      (fun X ↦
        ({ toFun := deltaStarPowerToFinImg A X
           invFun := ofFinImg X
           left_inv := fun q ↦ by
             classical
             obtain ⟨n, c, f, hf_inj, rfl⟩ := exists_injective_rep G X q
             let h : (finImagePowerFunctor A).obj X := deltaStarPowerToFinImg A X (softMk n c f)
             let S : Set X := Set.range h.1
             let instFin : Fintype S := h.2.fintype
             let m : FiniteSurjection := FiniteSurjection.mk S.ncard
             let e : Fin m.len ≃ S :=
               (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard S)).symm
             let φ : A → FiniteSurjection.toType.{u}.obj m :=
               fun a ↦ ULift.up (e.symm ⟨h.1 a, Set.mem_range_self a⟩)
             have hφ_surj : Function.Surjective (fun a ↦ (φ a).down) := fun j ↦ by
               obtain ⟨a, ha⟩ := (e j).2
               exact ⟨a, e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext ha)⟩
             have hc : φ ∈ Set.range ((deltaStarIncl P).app m) :=
               (mem_range_deltaStarIncl_powerFunctor_iff A m φ).mpr hφ_surj
             let c' : G.obj m := hc.choose
             let f' : Fin m.len → X := fun j ↦ (e j).1
             have hf'_inj : Function.Injective f' := Subtype.val_injective.comp e.injective
             have hrange_h : Set.range h.1 = Set.range f := by
               change Set.range (f ∘ deltaStarPowerCoord c) = Set.range f
               rw [Set.range_comp, (surjective_deltaStarPowerCoord c).range_eq, Set.image_univ]
             have hrange_f' : Set.range f' = Set.range f := by
               rw [← hrange_h]
               ext x
               refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hx ↦ ?_⟩
               exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
             let σ : Fin m.len ≃ Fin n.len :=
               FiniteSurjection.equivFinOfInjective hf'_inj hf_inj hrange_f'
             let σHom : m ⟶ n := (FiniteSurjection.equivEquivIso σ).hom
             have hf_σ : f ∘ σHom = f' :=
               FiniteSurjection.comp_equivFinOfInjective hf'_inj hf_inj hrange_f'
             have hc'_eq : deltaStarPowerCoord c' =
                 fun a ↦ e.symm ⟨h.1 a, Set.mem_range_self a⟩ :=
               funext fun a ↦ congrArg ULift.down (congrFun hc.choose_spec a)
             have hf'c' : f' ∘ deltaStarPowerCoord c' = h.1 := funext fun a ↦ by
               change (e (deltaStarPowerCoord c' a)).1 = h.1 a
               rw [hc'_eq, e.apply_symm_apply]
             have hcoord : G.map σHom c' = c := by
               apply deltaStarPowerCoord_inj
               rw [deltaStarPowerCoord_map]
               funext a
               apply hf_inj
               calc
                 f (σHom (deltaStarPowerCoord c' a)) =
                     (f ∘ σHom) (deltaStarPowerCoord c' a) := rfl
                 _ = f' (deltaStarPowerCoord c' a) := congrFun hf_σ _
                 _ = h.1 a := congrFun hf'c' a
                 _ = f (deltaStarPowerCoord c a) := rfl
             have hsoft : softMk m c' f' = softMk n c f := by
               rw [← hf_σ, softMk_comp_surj σHom c' f, hcoord]
             exact hsoft
           right_inv := fun h ↦ Subtype.ext <| funext fun a ↦ by
             classical
             let S : Set X := Set.range h.1
             let instFin : Fintype S := h.2.fintype
             let n : FiniteSurjection := FiniteSurjection.mk S.ncard
             let e : Fin n.len ≃ S :=
               (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard S)).symm
             let φ : A → FiniteSurjection.toType.{u}.obj n :=
               fun a ↦ ULift.up (e.symm ⟨h.1 a, Set.mem_range_self a⟩)
             have hφ_surj : Function.Surjective (fun a ↦ (φ a).down) := fun j ↦ by
               obtain ⟨a, ha⟩ := (e j).2
               exact ⟨a, e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext ha)⟩
             have hc : φ ∈ Set.range ((deltaStarIncl P).app n) :=
               (mem_range_deltaStarIncl_powerFunctor_iff A n φ).mpr hφ_surj
             have hspec := congrArg ULift.down (congrFun hc.choose_spec a)
             change (e ((deltaStarPowerCoord hc.choose) a)).1 = h.1 a
             change (deltaStarPowerCoord hc.choose) a =
                 e.symm ⟨h.1 a, Set.mem_range_self a⟩ at hspec
             rw [hspec, e.apply_symm_apply] } :
          SoftAnalyticQuot G X ≃ (finImagePowerFunctor A).obj X).toIso)
      fun {X Y} φ ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
        induction q using Quotient.inductionOn' with | h t => rfl
  exact softAnalyticIsoQuot G ≪≫ hQuotIso

private lemma newtonSeriesPowerFunctorIsoFinImage_hom_app_softMk (A X : Type u)
    (n : FiniteSurjection)
    (c : (deltaStarFunctor.{u}.obj ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩).obj n)
    (f : Fin n.len → X) :
    ((newtonSeriesPowerFunctorIsoFinImage A).hom.app X
      ((softAnalyticIsoQuot _).inv.app X (softMk n c f))).1 = f ∘ deltaStarPowerCoord c := by
  let P : TautEndo (Type u) := ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩
  let G : SoftSpecies.{u} := deltaStarFunctor.{u}.obj P
  have hL : (softAnalyticIsoQuot G).hom.app X ((softAnalyticIsoQuot G).inv.app X (softMk n c f)) =
      softMk n c f :=
    ConcreteCategory.congr_hom ((softAnalyticIsoQuot G).inv_hom_id_app X) (softMk n c f)
  change (deltaStarPowerToFinImg A X ((softAnalyticIsoQuot G).hom.app X
      ((softAnalyticIsoQuot G).inv.app X (softMk n c f)))).1 = f ∘ deltaStarPowerCoord c
  rw [hL]
  rfl

/-- The Newton series comparison `counit` on `powerFunctor A` factors through
`newtonSeriesPowerFunctorIsoFinImage A` followed by `finImagePowerInclusion A`. -/
theorem newtonSeriesPowerFunctor_counit_factor (A : Type u) :
    (newtonSeriesPowerFunctorIsoFinImage A).hom ≫ finImagePowerInclusion A =
      (softAnalyticDeltaStarAdjunction.{u}.counit.app
        ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩).1 := by
  let P : TautEndo (Type u) := ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩
  let G : SoftSpecies.{u} := deltaStarFunctor.{u}.obj P
  refine (softAnalyticFunctor G).hom_ext_of_isLeftKanExtension (softAnalyticUnit G) _ _ ?_
  ext n c
  have hfac := ConcreteCategory.congr_hom (congr_app (softAnalyticUnit_comp_counit P) n) c
  have hunit : (softAnalyticUnit G).app n c = (softAnalyticIsoQuot G).inv.app
      (FiniteSurjection.toType.{u}.obj n) (softMk n c ULift.up) :=
    (ConcreteCategory.congr_hom
      (congr_app (softAnalyticQuotUnit_comp_softAnalyticIsoQuot_inv G) n) c).symm
  have hhom := newtonSeriesPowerFunctorIsoFinImage_hom_app_softMk A
    (FiniteSurjection.toType.{u}.obj n) n c ULift.up
  have hLHS : ((finImagePowerInclusion A).app (FiniteSurjection.toType.{u}.obj n))
      ((newtonSeriesPowerFunctorIsoFinImage A).hom.app
        (FiniteSurjection.toType.{u}.obj n) ((softAnalyticUnit G).app n c)) =
      (deltaStarIncl P).app n c := by
    rw [finImagePowerInclusion_app_apply, hunit, hhom]
    funext a
    exact ULift.ext rfl
  change ((finImagePowerInclusion A).app (FiniteSurjection.toType.{u}.obj n))
      ((newtonSeriesPowerFunctorIsoFinImage A).hom.app
        (FiniteSurjection.toType.{u}.obj n) ((softAnalyticUnit G).app n c)) =
      ((softAnalyticDeltaStarAdjunction.{u}.counit.app P).1.app
        (FiniteSurjection.toType.{u}.obj n)) ((softAnalyticUnit G).app n c)
  have hfac' : ((softAnalyticDeltaStarAdjunction.{u}.counit.app P).1.app
      (FiniteSurjection.toType.{u}.obj n)) ((softAnalyticUnit G).app n c) =
      (deltaStarIncl P).app n c := hfac
  exact hLHS.trans hfac'.symm

private lemma not_iso_finImagePowerFunctor_self_of_infinite (A : Type u) [Infinite A] :
    IsEmpty (finImagePowerFunctor A ≅ powerFunctor.{u, u} A) := by
  classical
  refine ⟨fun α ↦ ?_⟩
  let h₀ : (finImagePowerFunctor A).obj A := α.inv.app A (id : A → A)
  let N : ℕ := (Set.range h₀.1).ncard
  let emb : ℕ ↪ A := Infinite.natEmbedding A
  let g : A → A := fun a ↦ if ∃ i : Fin (N + 1), emb i.1 = a then a else emb 0
  have hrange : Set.range g = Set.range (fun i : Fin (N + 1) ↦ emb i.1) := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      dsimp only [g]
      split_ifs with h
      · obtain ⟨i, hi⟩ := h
        exact ⟨i, hi⟩
      · exact ⟨⟨0, Nat.zero_lt_succ N⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨emb i.1, ?_⟩
      dsimp only [g]
      split_ifs with h
      · rfl
      · exact False.elim (h ⟨i, rfl⟩)
  have hg_fin : (Set.range g).Finite := by
    rw [hrange]
    exact Set.finite_range _
  have hinj : Function.Injective (fun i : Fin (N + 1) ↦ emb i.1) :=
    fun _ _ h ↦ Fin.ext (emb.injective h)
  have hg_card : (Set.range g).ncard = N + 1 := by
    rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  let g₀ : (finImagePowerFunctor A).obj A := ⟨g, hg_fin⟩
  let k : A → A := α.hom.app A g₀
  have hinv_k : α.inv.app A k = g₀ :=
    ConcreteCategory.congr_hom (α.hom_inv_id_app A) g₀
  have hnat_k := NatTrans.naturality_apply α.inv (↾k) (id : A → A)
  have hmap_pow : (powerFunctor.{u, u} A).map (↾k) (id : A → A) = k := rfl
  have hk_comp : g = k ∘ h₀.1 := by
    calc
      g = g₀.1 := rfl
      _ = (α.inv.app A k).1 := by rw [hinv_k]
      _ = (α.inv.app A ((powerFunctor.{u, u} A).map (↾k) (id : A → A))).1 := by rw [hmap_pow]
      _ = ((finImagePowerFunctor A).map (↾k) h₀).1 := congrArg Subtype.val hnat_k
      _ = k ∘ h₀.1 := rfl
  have hle : (Set.range g).ncard ≤ N := by
    rw [hk_comp, Set.range_comp]
    exact Set.ncard_image_le h₀.2
  omega

/-- For an infinite type `A`, the Newton series of `powerFunctor A` is not naturally isomorphic
to `powerFunctor A` itself (`Section5.tex:1234–1242`). -/
theorem not_iso_newtonSeriesPowerFunctor_self_of_infinite (A : Type u) [Infinite A] :
    IsEmpty (softAnalyticFunctor (deltaStarFunctor.{u}.obj
      ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩) ≅ powerFunctor.{u, u} A) :=
  ⟨fun e ↦ (not_iso_finImagePowerFunctor_self_of_infinite A).false
    ((newtonSeriesPowerFunctorIsoFinImage A).symm ≪≫ e)⟩

/-- For an infinite type `A`, the Newton series counit comparison on `powerFunctor A` is not an
isomorphism (`Section5.tex:1234–1242`). -/
theorem not_isIso_counit_powerFunctor_of_infinite (A : Type u) [Infinite A] :
    ¬ IsIso (softAnalyticDeltaStarAdjunction.{u}.counit.app
      ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩) := fun _ ↦
  (not_iso_newtonSeriesPowerFunctor_self_of_infinite A).false
    (TautFunctorCat.forget.mapIso (asIso (softAnalyticDeltaStarAdjunction.{u}.counit.app
      ⟨powerFunctor.{u, u} A, isTaut_powerFunctor A⟩)))

end InfinitePowerExample

end Papers.arxiv_2407_21129
