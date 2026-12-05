module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Gimenez, G. Pelaitay, W. Zuluaga, "A
   Stone-type duality for semilattices with adjunctions", arXiv:2412.02063v1,
   https://arxiv.org/abs/2412.02063v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02063.SLataDuality
public import PaperLib.Order.Lattice.MonotoneSemilatticeVietoris

/-!
# Congruences and SLata-Vietoris Families

Formalizes Section 4 of `arXiv:2412.02063v1` (`main.tex` L405–672),
covering one-to-one SLata-relations, the Lower-Vietoris representation of surjective SLata
morphisms, SLata-Vietoris families, and the bijective correspondence with `SLataCon`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence & formalization notes
- L415–431 (Def 4.1, Thm 4.1, Cor 4.1): `IsOneToOneSLataRelation`, `theorem_4_1`, `corollary_4_1`.
- L433–485 (Rmk 4.1, Thm 4.2): `remark_4_1`, `theorem_4_2_counterexample_bool` (Thm 4.2 omits
  "SLata" on `h`), `vietorisInducedSLataSpace`, `vietorisInducedSLataSpaceIso`, `theorem_4_2`.
- L528–626 (Def 4.2, Props 4.1–4.2, Thms 4.3–4.4, Cor 4.2): `vietorisHatRel`,
  `IsSLataVietorisFamily` (L539 typo `s ∈ S`), `IsProperSLataVietorisFamily`, `prop_4_1`,
  `prop_4_2`, `theorem_4_3`, `theorem_4_4`, `corollary_4_2_counterexample_bool` (`θ = ⊤` empty),
  `corollary_4_2` (`θ ≠ ⊤`).
- L631–672 (Thm 4.5): `vietorisFamilyCon`, `vietorisFamilyCon_eq_ker`, `theorem_4_5_part1`,
  `theorem_4_5_part2`, `theorem_4_5_equiv`, `theorem_4_5_proper_equiv`.
-/

public section

namespace Papers.arxiv_2412_02063

open CategoryTheory
open Order (SemilatticeSpectrum LowerVietoris vietorisHit vietorisSubbase relImage relHitImage
  dualHomRel boxOp subbasicIntersections hitSubbasicIntersections vietorisCanonMultirel
  vietorisCanonRel vietorisRangeMap vietorisInducedMultirel)
open Order.SemilatticeSpectrum (beta subbasicOpens)

universe u v

/-! ### One-to-one SLata-relations and surjective SLata morphisms -/

section OneToOne
variable {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- An SLata-relation `T` whose underlying meet-relation is one-to-one. -/
def IsOneToOneSLataRelation (M₁ : SLataSpace X₁) (M₂ : SLataSpace X₂) (T : Set (X₁ × X₂)) :
    Prop := IsSLataRelation M₁ M₂ T ∧ Order.IsOneToOneMeetRelation M₁.toSSpace M₂.toSSpace T
/-- Definitional unfolding of `IsOneToOneSLataRelation`. -/
theorem isOneToOneSLataRelation_def (M₁ : SLataSpace X₁) (M₂ : SLataSpace X₂)
    (T : Set (X₁ × X₂)) : IsOneToOneSLataRelation M₁ M₂ T =
      (IsSLataRelation M₁ M₂ T ∧ Order.IsOneToOneMeetRelation M₁.toSSpace M₂.toSSpace T) := by rfl
@[simp] theorem isOneToOneSLataRelation_iff {M₁ : SLataSpace X₁} {M₂ : SLataSpace X₂}
    {T : Set (X₁ × X₂)} : IsOneToOneSLataRelation M₁ M₂ T ↔
      IsSLataRelation M₁ M₂ T ∧ Order.IsOneToOneMeetRelation M₁.toSSpace M₂.toSSpace T := by rfl
theorem IsOneToOneSLataRelation.isSLataRelation {M₁ : SLataSpace X₁} {M₂ : SLataSpace X₂}
    {T : Set (X₁ × X₂)} (hT : IsOneToOneSLataRelation M₁ M₂ T) : IsSLataRelation M₁ M₂ T := hT.1
theorem IsOneToOneSLataRelation.isOneToOneMeetRelation {M₁ : SLataSpace X₁} {M₂ : SLataSpace X₂}
    {T : Set (X₁ × X₂)} (hT : IsOneToOneSLataRelation M₁ M₂ T) :
    Order.IsOneToOneMeetRelation M₁.toSSpace M₂.toSSpace T := hT.2

/-- For an SLata-relation `T`, `hT.boxHom` is surjective iff `T` is one-to-one. -/
theorem boxHom_surjective_iff_isOneToOneSLataRelation {M₁ : SLataSpace X₁} {M₂ : SLataSpace X₂}
    {T : Set (X₁ × X₂)} (hT : IsSLataRelation M₁ M₂ T) :
    Function.Surjective hT.boxHom ↔ IsOneToOneSLataRelation M₁ M₂ T := by
  have hbox : Function.Surjective hT.boxHom ↔ Function.Surjective hT.isMeetRelation.boxHom := by
    constructor <;> exact fun hs U ↦ let ⟨V, hV⟩ := hs U
      ⟨V, Subtype.ext (by simpa [hT.coe_boxHom_apply] using congrArg Subtype.val hV)⟩
  rw [hbox, Order.boxHom_surjective_iff_isOneToOneMeetRelation hT.isMeetRelation,
    isOneToOneSLataRelation_iff, and_iff_right hT]

/-- For an SLata-relation `T`, `hT.boxHom` is surjective iff `T` is a one-to-one
SLata-relation. -/
theorem theorem_4_1 {M₁ : SLataSpace X₁} {M₂ : SLataSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsSLataRelation M₁ M₂ T) :
    Function.Surjective hT.boxHom ↔ IsOneToOneSLataRelation M₁ M₂ T :=
  boxHom_surjective_iff_isOneToOneSLataRelation hT

end OneToOne

section DualHom
variable {A₁ A₂ : Type*} [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
  {L₁ : SLata A₁} {L₂ : SLata A₂}

/-- An SLata morphism `h` is surjective iff `Order.dualHomRel h.toInfTopHom` is a one-to-one
SLata-relation. -/
theorem surjective_iff_isOneToOneSLataRelation_dualHomRel (h : SLataHom L₁ L₂) :
    Function.Surjective h ↔
      IsOneToOneSLataRelation L₂.dualSLataSpace L₁.dualSLataSpace (dualHomRel h.toInfTopHom) := by
  have hrel := (slataHom_iff_isSLataRelation_dualHomRel L₁ L₂ h.toInfTopHom).mp ⟨h.map_i, h.map_d⟩
  change Function.Surjective h.toInfTopHom ↔ _
  rw [Order.surjective_iff_isOneToOneMeetRelation_dualHomRel h.toInfTopHom,
    isOneToOneSLataRelation_iff, SLata.dualSLataSpace_toSSpace, SLata.dualSLataSpace_toSSpace,
    and_iff_right hrel]

/-- An SLata morphism `h` is surjective iff its dual relation is a one-to-one SLata-relation. -/
theorem corollary_4_1 (h : SLataHom L₁ L₂) : Function.Surjective h ↔
    IsOneToOneSLataRelation L₂.dualSLataSpace L₁.dualSLataSpace (dualHomRel h.toInfTopHom) :=
  surjective_iff_isOneToOneSLataRelation_dualHomRel h

end DualHom

/-! ### Lower-Vietoris representation of surjective SLata morphisms -/

/-- Subbasic hit set `{Y ∈ F | (Y ∩ (beta a)ᶜ).Nonempty}` in `LowerVietoris`. -/
def vietorisComplBetaHit {A : Type*} [SemilatticeInf A] [OrderTop A]
    (F : Set (Set (SemilatticeSpectrum A))) (a : A) :
    Set (LowerVietoris (subbasicOpens A) F) := vietorisHit (subbasicOpens A) F (beta a)ᶜ
/-- Definitional unfolding of `vietorisComplBetaHit`. -/
theorem vietorisComplBetaHit_def {A : Type*} [SemilatticeInf A] [OrderTop A]
    (F : Set (Set (SemilatticeSpectrum A))) (a : A) :
    vietorisComplBetaHit F a = vietorisHit (subbasicOpens A) F (beta a)ᶜ := by rfl
@[simp] theorem mem_vietorisComplBetaHit_iff {A : Type*} [SemilatticeInf A] [OrderTop A]
    {F : Set (Set (SemilatticeSpectrum A))} {a : A} {Y : LowerVietoris (subbasicOpens A) F} :
    Y ∈ vietorisComplBetaHit F a ↔ (Y.1 ∩ (beta a)ᶜ).Nonempty := by rfl

/-- Membership of `T(x)` in `vietorisComplBetaHit` equals `x ∉ Order.boxOp T (beta a)`. -/
theorem remark_4_1 {X A : Type*} [SemilatticeInf A] [OrderTop A]
    (T : Set (X × SemilatticeSpectrum A)) (x : X) (a : A) :
    (⟨relImage T x, x, rfl⟩ : LowerVietoris (subbasicOpens A) (Set.range (relImage T))) ∈
        vietorisComplBetaHit (Set.range (relImage T)) a ↔ x ∉ boxOp T (beta a) :=
  Order.relImage_mem_vietorisHit_compl_beta_iff (F := Set.range (relImage T)) ⟨x, rfl⟩ a

/-- Counterexample on `Bool` showing the hit-image equivalence fails for an onto `InfTopHom`
between SLatas that does not preserve `i`. -/
theorem theorem_4_2_counterexample_bool :
    let L₁ := idSLata Bool; let L₂ := botTopSLata Bool; let h := InfTopHom.id Bool
    Function.Surjective h ∧ ∃ P : SemilatticeSpectrum Bool,
      ¬ ((beta true)ᶜ ∈ relHitImage L₁.dualSLataSpace.toMSpaceI (relImage (dualHomRel h) P) ↔
        (vietorisRangeMap h P, vietorisComplBetaHit (Set.range (relImage (dualHomRel h))) true) ∈
          vietorisInducedMultirel h L₂.dualSLataSpace.relI) := by
  intro L₁ L₂ h; refine ⟨fun b ↦ ⟨b, rfl⟩, ?_⟩
  obtain ⟨P⟩ := Order.nonempty_semilatticeSpectrum_bool; refine ⟨P, fun heq ↦ ?_⟩
  have hfalse : false ∉ P := fun hf ↦
    let ⟨b, hb⟩ := P.exists_notMem; hb (P.mem_of_le (Bool.false_le b) hf)
  have htop : (beta (true : Bool))ᶜ = ∅ := by
    rw [show (true : Bool) = ⊤ from rfl, SemilatticeSpectrum.beta_top, Set.compl_univ]
  have hrhs : (vietorisRangeMap h P, vietorisComplBetaHit _ true) ∈
      vietorisInducedMultirel h L₂.dualSLataSpace.relI := by
    rw [Order.vietorisRangeMap_mem_vietorisInducedMultirel_iff (fun b ↦ ⟨b, rfl⟩),
      vietorisComplBetaHit_def, Order.vietorisRangeMap_preimage_hit_compl_beta,
      SLata.dualSLataSpace_relI, Order.mem_dualMultirel_iff]
    refine ⟨htop ▸ Order.subset_subbasicIntersections _
        ((SemilatticeSpectrum.mem_subbasicOpens_iff Bool).mpr ⟨true, htop⟩),
      Set.disjoint_left.mpr fun _ hx _ ↦ hfalse (by simpa [L₂] using hx)⟩
  obtain ⟨_, Q, hPQ, hQL⟩ := Order.mem_relHitImage_iff.mp (heq.mpr hrhs)
  rw [SLataSpace.toMSpaceI_rel, SLata.dualSLataSpace_relI, Order.mem_dualMultirel_iff] at hQL
  exact Set.disjoint_left.mp hQL.2 (by simpa [L₁, h] using hPQ P.top_mem)
    (by rw [Order.mem_specIdeal_iff, htop]; exact disjoint_bot_right)

private lemma dualSLataSpace_subbase_eq {A : Type*} [SemilatticeInf A] [OrderTop A]
    (L : SLata A) : L.dualSLataSpace.toSSpace.subbase = subbasicOpens A := by
  rw [SLata.dualSLataSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase]

section InducedSpace
variable {A₁ : Type u} {A₂ : Type v} [SemilatticeInf A₁] [OrderTop A₁]
  [SemilatticeInf A₂] [OrderTop A₂]

private lemma vietorisSubbase_range_dualHomRel_eq' (h : InfTopHom A₁ A₂)
    (hh : Function.Surjective h) :
    vietorisSubbase (subbasicOpens A₁) (Set.range (relImage (dualHomRel h))) =
      (fun V ↦ vietorisRangeMap h '' V) '' subbasicOpens A₂ := by
  ext W; refine ⟨fun ⟨U, hU, hUW⟩ ↦ ?_, fun ⟨V, hV, hVW⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := (SemilatticeSpectrum.mem_subbasicOpens_iff A₁).mp hU
    exact ⟨(beta (h a))ᶜ, ⟨h a, rfl⟩, hUW ▸ Order.vietorisRangeMap_image_compl_beta hh a⟩
  · obtain ⟨b, rfl⟩ := (SemilatticeSpectrum.mem_subbasicOpens_iff A₂).mp hV
    obtain ⟨a, rfl⟩ := hh b; refine ⟨(beta a)ᶜ, ⟨a, rfl⟩, ?_⟩
    rw [← hVW]; dsimp only; exact Order.vietorisRangeMap_image_compl_beta hh a

private noncomputable def vietorisRangeEquiv (h : InfTopHom A₁ A₂) (hh : Function.Surjective h) :
    SemilatticeSpectrum A₂ ≃
      LowerVietoris (subbasicOpens A₁) (Set.range (relImage (dualHomRel h))) :=
  Equiv.ofBijective (vietorisRangeMap h) (Order.vietorisRangeMap_bijective hh)

private lemma vietorisRangeEquiv_hrel (h : InfTopHom A₁ A₂) (hh : Function.Surjective h)
    (R : Set (SemilatticeSpectrum A₂ × Set (SemilatticeSpectrum A₂)))
    (x : SemilatticeSpectrum A₂) (Z : Set (SemilatticeSpectrum A₂)) : (x, Z) ∈ R ↔
      (vietorisRangeEquiv h hh x, vietorisRangeEquiv h hh '' Z) ∈
        vietorisInducedMultirel h R := by
  change _ ↔ (vietorisRangeMap h x, vietorisRangeMap h '' Z) ∈ _
  rw [Order.vietorisRangeMap_mem_vietorisInducedMultirel_iff hh,
    Set.preimage_image_eq _ (Order.vietorisRangeMap_bijective hh).injective]

/-- Induced SLata-space on `Set.range (Order.relImage (dualHomRel h))` for a surjective SLata
morphism `h : SLataHom L₁ L₂`. -/
noncomputable def vietorisInducedSLataSpace {L₁ : SLata A₁} {L₂ : SLata A₂}
    (h : SLataHom L₁ L₂) (hh : Function.Surjective h) : SLataSpace
      (LowerVietoris (subbasicOpens A₁) (Set.range (relImage (dualHomRel h.toInfTopHom)))) := by
  let h0 := h.toInfTopHom; let e := vietorisRangeEquiv h0 hh
  let M_I := Order.vietorisInducedMSpace h0 hh L₂.dualSLataSpace.toMSpaceI
    (by rw [SLataSpace.toMSpaceI_toSSpace, dualSLataSpace_subbase_eq L₂])
  have hK : M_I.toSSpace.subbase = (fun V ↦ e '' V) '' L₂.dualSLataSpace.toSSpace.subbase := by
    rw [show M_I.toSSpace.subbase = _ from Order.vietorisInducedMSpace_subbase h0 hh _ _,
      dualSLataSpace_subbase_eq L₂]; exact vietorisSubbase_range_dualHomRel_eq' h0 hh
  have hSL := isSLataSpace_ofBijectiveMSpace L₂.dualSLataSpace M_I e hK fun x Z _ ↦ by
    rw [show M_I.rel = _ from Order.vietorisInducedMSpace_rel h0 hh _ _]
    exact vietorisRangeEquiv_hrel h0 hh _ x Z
  have hrelD : {p | (e.symm p.1, e ⁻¹' p.2) ∈ L₂.dualSLataSpace.relD} =
      vietorisInducedMultirel h0 L₂.dualSLataSpace.relD := by
    ext ⟨Y, Z⟩
    have he : e (Classical.choose Y.2) = Y := LowerVietoris.ext
      ((congrArg Subtype.val (Order.vietorisRangeMap_apply h0 _)).trans
        (Classical.choose_spec Y.2))
    rw [Set.mem_ofPred_eq, Order.mem_vietorisInducedMultirel_iff, e.symm_apply_eq.mpr he.symm]
    rfl
  rw [show M_I.rel = _ from Order.vietorisInducedMSpace_rel h0 hh _ _, hrelD] at hSL
  exact ⟨M_I.toSSpace, vietorisInducedMultirel h0 L₂.dualSLataSpace.relI,
    vietorisInducedMultirel h0 L₂.dualSLataSpace.relD, hSL⟩

@[simp] theorem vietorisInducedSLataSpace_subbase {L₁ : SLata A₁} {L₂ : SLata A₂}
    (h : SLataHom L₁ L₂) (hh : Function.Surjective h) :
    (vietorisInducedSLataSpace h hh).toSSpace.subbase =
      vietorisSubbase (subbasicOpens A₁) (Set.range (relImage (dualHomRel h.toInfTopHom))) :=
  Order.vietorisInducedMSpace_subbase h.toInfTopHom hh L₂.dualSLataSpace.toMSpaceI _
@[simp] theorem vietorisInducedSLataSpace_relI {L₁ : SLata A₁} {L₂ : SLata A₂}
    (h : SLataHom L₁ L₂) (hh : Function.Surjective h) : (vietorisInducedSLataSpace h hh).relI =
      vietorisInducedMultirel h.toInfTopHom L₂.dualSLataSpace.relI := by rfl
@[simp] theorem vietorisInducedSLataSpace_relD {L₁ : SLata A₁} {L₂ : SLata A₂}
    (h : SLataHom L₁ L₂) (hh : Function.Surjective h) : (vietorisInducedSLataSpace h hh).relD =
      vietorisInducedMultirel h.toInfTopHom L₂.dualSLataSpace.relD := by rfl

/-- Hit-image equivalence for the left adjoint relation in `vietorisInducedSLataSpace`. -/
theorem mem_relHitImageI_iff_mem_vietorisInducedSLataSpace_relI {L₁ : SLata A₁} {L₂ : SLata A₂}
    (h : SLataHom L₁ L₂) (hh : Function.Surjective h) (a : A₁) (P : SemilatticeSpectrum A₂) :
    (beta a)ᶜ ∈ relHitImage L₁.dualSLataSpace.toMSpaceI (relImage (dualHomRel h.toInfTopHom) P) ↔
      (vietorisRangeMap h.toInfTopHom P, vietorisComplBetaHit _ a) ∈
        (vietorisInducedSLataSpace h hh).relI := by
  simpa [vietorisComplBetaHit_def] using
    Order.subbasicOpen_mem_relHitImage_iff_compl_mem_vietorisInducedMultirel
      (⟨h.toInfTopHom, h.map_i⟩ : Order.MonotoneSemilatticeHom ⟨L₁.i, L₁.monotone_i⟩
        ⟨L₂.i, L₂.monotone_i⟩) hh a P

/-- Hit-image equivalence for the right adjoint relation in `vietorisInducedSLataSpace`. -/
theorem mem_relHitImageD_iff_mem_vietorisInducedSLataSpace_relD {L₁ : SLata A₁} {L₂ : SLata A₂}
    (h : SLataHom L₁ L₂) (hh : Function.Surjective h) (a : A₁) (P : SemilatticeSpectrum A₂) :
    (beta a)ᶜ ∈ relHitImage L₁.dualSLataSpace.toMSpaceD (relImage (dualHomRel h.toInfTopHom) P) ↔
      (vietorisRangeMap h.toInfTopHom P, vietorisComplBetaHit _ a) ∈
        (vietorisInducedSLataSpace h hh).relD := by
  simpa [vietorisComplBetaHit_def] using
    Order.subbasicOpen_mem_relHitImage_iff_compl_mem_vietorisInducedMultirel
      (⟨h.toInfTopHom, h.map_d⟩ : Order.MonotoneSemilatticeHom ⟨L₁.d, L₁.monotone_d⟩
        ⟨L₂.d, L₂.monotone_d⟩) hh a P

end InducedSpace

/-- Isomorphism in `SLataSpCat` between `vietorisInducedSLataSpace h hh` and
`L₂.dualSLataSpace`. -/
noncomputable def vietorisInducedSLataSpaceIso {A₁ A₂ : Type u} [SemilatticeInf A₁] [OrderTop A₁]
    [SemilatticeInf A₂] [OrderTop A₂] {L₁ : SLata A₁} {L₂ : SLata A₂}
    (h : SLataHom L₁ L₂) (hh : Function.Surjective h) :
    SLataSpCat.of _ (vietorisInducedSLataSpace h hh) ≅
      SLataSpCat.of (SemilatticeSpectrum A₂) L₂.dualSLataSpace :=
  let e := vietorisRangeEquiv h.toInfTopHom hh
  have hK : (vietorisInducedSLataSpace h hh).toSSpace.subbase =
      (fun V ↦ e '' V) '' L₂.dualSLataSpace.toSSpace.subbase := by
    rw [vietorisInducedSLataSpace_subbase, dualSLataSpace_subbase_eq L₂]
    exact vietorisSubbase_range_dualHomRel_eq' h.toInfTopHom hh
  (SLataSpace.isoOfBijective L₂.dualSLataSpace (vietorisInducedSLataSpace h hh) e hK
    (fun x Z _ ↦ by rw [vietorisInducedSLataSpace_relI]; exact vietorisRangeEquiv_hrel _ hh _ x Z)
    (fun x Z _ ↦ by
      rw [vietorisInducedSLataSpace_relD]; exact vietorisRangeEquiv_hrel _ hh _ x Z)).symm

/-- Sharp Vietoris isomorphism theorem for a surjective SLata morphism `h : SLataHom L₁ L₂`. -/
theorem theorem_4_2 {A₁ A₂ : Type u} [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂]
    [OrderTop A₂] {L₁ : SLata A₁} {L₂ : SLata A₂} (h : SLataHom L₁ L₂)
    (hh : Function.Surjective h) :
    Nonempty (SLataSpCat.of _ (vietorisInducedSLataSpace h hh) ≅
        SLataSpCat.of (SemilatticeSpectrum A₂) L₂.dualSLataSpace) ∧
      (∀ (a : A₁) (P : SemilatticeSpectrum A₂),
        (beta a)ᶜ ∈ relHitImage L₁.dualSLataSpace.toMSpaceI
            (relImage (dualHomRel h.toInfTopHom) P) ↔
          (vietorisRangeMap h.toInfTopHom P, vietorisComplBetaHit _ a) ∈
            (vietorisInducedSLataSpace h hh).relI) ∧
      (∀ (a : A₁) (P : SemilatticeSpectrum A₂),
        (beta a)ᶜ ∈ relHitImage L₁.dualSLataSpace.toMSpaceD
            (relImage (dualHomRel h.toInfTopHom) P) ↔
          (vietorisRangeMap h.toInfTopHom P, vietorisComplBetaHit _ a) ∈
            (vietorisInducedSLataSpace h hh).relD) :=
  ⟨⟨vietorisInducedSLataSpaceIso h hh⟩,
    mem_relHitImageI_iff_mem_vietorisInducedSLataSpace_relI h hh,
    mem_relHitImageD_iff_mem_vietorisInducedSLataSpace_relD h hh⟩

/-! ### SLata-Vietoris families and canonical Vietoris SLata-spaces -/

section VietorisFamilies
variable {X : Type u} [TopologicalSpace X]

/-- Canonical Vietoris multirelation defined by intersecting `L_{(U_F^-)ᶜ}` over subbasic
`U ∈ K` missing `R[Y]`. -/
def vietorisHatRel (M : Order.MSpace X) (F : Set (Set X)) :
    Set (LowerVietoris M.toSSpace.subbase F × Set (LowerVietoris M.toSSpace.subbase F)) :=
  {p | p.2 ∈ subbasicIntersections (vietorisSubbase M.toSSpace.subbase F) ∧
    p.2 ∈ ⋂ U ∈ {U ∈ M.toSSpace.subbase | U ∉ relHitImage M p.1.1},
      hitSubbasicIntersections (vietorisSubbase M.toSSpace.subbase F)
        (vietorisHit M.toSSpace.subbase F U)ᶜ}
/-- Definitional unfolding of `vietorisHatRel`. -/
theorem vietorisHatRel_def (M : Order.MSpace X) (F : Set (Set X)) : vietorisHatRel M F =
    {p | p.2 ∈ subbasicIntersections (vietorisSubbase M.toSSpace.subbase F) ∧
      p.2 ∈ ⋂ U ∈ {U ∈ M.toSSpace.subbase | U ∉ relHitImage M p.1.1},
        hitSubbasicIntersections (vietorisSubbase M.toSSpace.subbase F)
          (vietorisHit M.toSSpace.subbase F U)ᶜ} := by rfl
@[simp] theorem mem_vietorisHatRel_iff {M : Order.MSpace X} {F : Set (Set X)}
    {p : LowerVietoris M.toSSpace.subbase F × Set (LowerVietoris M.toSSpace.subbase F)} :
    p ∈ vietorisHatRel M F ↔ p.2 ∈ subbasicIntersections (vietorisSubbase M.toSSpace.subbase F) ∧
      p.2 ∈ ⋂ U ∈ {U ∈ M.toSSpace.subbase | U ∉ relHitImage M p.1.1},
        hitSubbasicIntersections (vietorisSubbase M.toSSpace.subbase F)
          (vietorisHit M.toSSpace.subbase F U)ᶜ := by rfl

/-- `vietorisHatRel M F` coincides with `Order.vietorisCanonMultirel M F`. -/
theorem vietorisHatRel_eq_vietorisCanonMultirel (M : Order.MSpace X) (F : Set (Set X)) :
    vietorisHatRel M F = vietorisCanonMultirel M F := by
  ext ⟨Y, Z⟩; rw [mem_vietorisHatRel_iff, Order.mem_vietorisCanonMultirel_iff]
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Order.mem_hitSubbasicIntersections_iff]
  exact ⟨fun ⟨hZ, h⟩ ↦ ⟨hZ, fun U hU hUn ↦ (h U ⟨hU, hUn⟩).2⟩,
    fun ⟨hZ, h⟩ ↦ ⟨hZ, fun U hU ↦ ⟨hZ, h U hU.1 hU.2⟩⟩⟩

/-- Predicate expressing that `F` is an SLata-Vietoris family of an SLata-space `M`. -/
def IsSLataVietorisFamily (M : SLataSpace X) (F : Set (Set X)) : Prop :=
  Order.IsLowerVietorisFamily M.toSSpace F ∧ (∀ Y ∈ F,
      Order.IsHitIncreasing M.toSSpace.subbase F (relHitImage M.toMSpaceI Y) ∧
      Order.IsHitIncreasing M.toSSpace.subbase F (relHitImage M.toMSpaceD Y)) ∧
    ∃ hF : Order.IsLowerVietorisFamily M.toSSpace F,
      IsSLataSpace hF.2.toSSpace (vietorisHatRel M.toMSpaceI F) (vietorisHatRel M.toMSpaceD F)
/-- Definitional unfolding of `IsSLataVietorisFamily`. -/
theorem isSLataVietorisFamily_def (M : SLataSpace X) (F : Set (Set X)) :
    IsSLataVietorisFamily M F = (Order.IsLowerVietorisFamily M.toSSpace F ∧ (∀ Y ∈ F,
        Order.IsHitIncreasing M.toSSpace.subbase F (relHitImage M.toMSpaceI Y) ∧
        Order.IsHitIncreasing M.toSSpace.subbase F (relHitImage M.toMSpaceD Y)) ∧
      ∃ hF : Order.IsLowerVietorisFamily M.toSSpace F, IsSLataSpace hF.2.toSSpace
        (vietorisHatRel M.toMSpaceI F) (vietorisHatRel M.toMSpaceD F)) := by rfl
@[simp] theorem isSLataVietorisFamily_iff {M : SLataSpace X} {F : Set (Set X)} :
    IsSLataVietorisFamily M F ↔ Order.IsLowerVietorisFamily M.toSSpace F ∧ (∀ Y ∈ F,
        Order.IsHitIncreasing M.toSSpace.subbase F (relHitImage M.toMSpaceI Y) ∧
        Order.IsHitIncreasing M.toSSpace.subbase F (relHitImage M.toMSpaceD Y)) ∧
      ∃ hF : Order.IsLowerVietorisFamily M.toSSpace F, IsSLataSpace hF.2.toSSpace
        (vietorisHatRel M.toMSpaceI F) (vietorisHatRel M.toMSpaceD F) := by rfl

/-- Proper (nonempty) SLata-Vietoris family, corresponding to proper congruences `θ ≠ ⊤`. -/
def IsProperSLataVietorisFamily (M : SLataSpace X) (F : Set (Set X)) : Prop :=
  IsSLataVietorisFamily M F ∧ F.Nonempty
/-- Definitional unfolding of `IsProperSLataVietorisFamily`. -/
theorem isProperSLataVietorisFamily_def (M : SLataSpace X) (F : Set (Set X)) :
    IsProperSLataVietorisFamily M F = (IsSLataVietorisFamily M F ∧ F.Nonempty) := by rfl
@[simp] theorem isProperSLataVietorisFamily_iff {M : SLataSpace X} {F : Set (Set X)} :
    IsProperSLataVietorisFamily M F ↔ IsSLataVietorisFamily M F ∧ F.Nonempty := by rfl

namespace IsSLataVietorisFamily
theorem isLowerVietorisFamily {M : SLataSpace X} {F : Set (Set X)}
    (hF : IsSLataVietorisFamily M F) : Order.IsLowerVietorisFamily M.toSSpace F := hF.1
theorem isMonotoneLowerVietorisFamilyI {M : SLataSpace X} {F : Set (Set X)}
    (hF : IsSLataVietorisFamily M F) : Order.IsMonotoneLowerVietorisFamily M.toMSpaceI F :=
  Order.isMonotoneLowerVietorisFamily_iff.mpr ⟨hF.1, fun Y hY ↦ (hF.2.1 Y hY).1⟩
theorem isMonotoneLowerVietorisFamilyD {M : SLataSpace X} {F : Set (Set X)}
    (hF : IsSLataVietorisFamily M F) : Order.IsMonotoneLowerVietorisFamily M.toMSpaceD F :=
  Order.isMonotoneLowerVietorisFamily_iff.mpr ⟨hF.1, fun Y hY ↦ (hF.2.1 Y hY).2⟩

/-- Canonical `SLataSpace` structure on `LowerVietoris M.toSSpace.subbase F`. -/
noncomputable def toSLataSpace {M : SLataSpace X} {F : Set (Set X)}
    (hF : IsSLataVietorisFamily M F) : SLataSpace (LowerVietoris M.toSSpace.subbase F) where
  toSSpace := hF.isLowerVietorisFamily.2.toSSpace
  relI := vietorisHatRel M.toMSpaceI F; relD := vietorisHatRel M.toMSpaceD F
  isSLataSpace := by obtain ⟨_, hSL⟩ := hF.2.2; exact hSL
@[simp] theorem toSLataSpace_subbase {M : SLataSpace X} {F : Set (Set X)}
    (hF : IsSLataVietorisFamily M F) : hF.toSLataSpace.toSSpace.subbase =
      vietorisSubbase M.toSSpace.subbase F := hF.isLowerVietorisFamily.2.toSSpace_subbase
@[simp] theorem toSLataSpace_relI {M : SLataSpace X} {F : Set (Set X)}
    (hF : IsSLataVietorisFamily M F) :
    hF.toSLataSpace.relI = vietorisHatRel M.toMSpaceI F := by rfl
@[simp] theorem toSLataSpace_relD {M : SLataSpace X} {F : Set (Set X)}
    (hF : IsSLataVietorisFamily M F) :
    hF.toSLataSpace.relD = vietorisHatRel M.toMSpaceD F := by rfl
end IsSLataVietorisFamily

/-- Characterization of `IsSLataVietorisFamily` via monotone Lower-Vietoris-type families for
`M.toMSpaceI` and `M.toMSpaceD`. -/
theorem isSLataVietorisFamily_iff_monotone {M : SLataSpace X} {F : Set (Set X)} :
    IsSLataVietorisFamily M F ↔
      ∃ hI : Order.IsMonotoneLowerVietorisFamily M.toMSpaceI F,
        Order.IsMonotoneLowerVietorisFamily M.toMSpaceD F ∧
          IsSLataSpace hI.isLowerVietorisFamily.2.toSSpace
            (vietorisHatRel M.toMSpaceI F) (vietorisHatRel M.toMSpaceD F) :=
  ⟨fun hF ↦ ⟨hF.isMonotoneLowerVietorisFamilyI, hF.isMonotoneLowerVietorisFamilyD,
      hF.toSLataSpace.isSLataSpace⟩,
    fun ⟨hI, hD, hSL⟩ ↦ isSLataVietorisFamily_iff.mpr ⟨hI.isLowerVietorisFamily, fun Y hY ↦
      ⟨(Order.isMonotoneLowerVietorisFamily_iff.mp hI).2 Y hY,
       (Order.isMonotoneLowerVietorisFamily_iff.mp hD).2 Y hY⟩,
      hI.isLowerVietorisFamily, hSL⟩⟩

private lemma mspace_eq_of_eq {M₁ M₂ : Order.MSpace X} (hS : M₁.toSSpace = M₂.toSSpace)
    (hR : M₁.rel = M₂.rel) : M₁ = M₂ := by cases M₁; cases M₂; cases hS; cases hR; rfl

end VietorisFamilies

section Prop41AndCongruences
variable {A : Type u} [SemilatticeInf A] [OrderTop A]

/-- Canonical left adjoint Vietoris multirelation `I_F` indexed by elements `a : A`. -/
def prop_4_1_relI (L : SLata A) (F : Set (Set (SemilatticeSpectrum A))) :
    Set (LowerVietoris (subbasicOpens A) F × Set (LowerVietoris (subbasicOpens A) F)) :=
  {p | p.2 ∈ subbasicIntersections (vietorisSubbase (subbasicOpens A) F) ∧
    p.2 ∈ ⋂ a ∈ {a : A | (beta a)ᶜ ∉ relHitImage L.dualSLataSpace.toMSpaceI p.1.1},
      hitSubbasicIntersections (vietorisSubbase (subbasicOpens A) F) (vietorisComplBetaHit F a)ᶜ}
theorem prop_4_1_relI_def (L : SLata A) (F : Set (Set (SemilatticeSpectrum A))) :
    prop_4_1_relI L F = {p | p.2 ∈ subbasicIntersections (vietorisSubbase (subbasicOpens A) F) ∧
      p.2 ∈ ⋂ a ∈ {a : A | (beta a)ᶜ ∉ relHitImage L.dualSLataSpace.toMSpaceI p.1.1},
        hitSubbasicIntersections (vietorisSubbase (subbasicOpens A) F)
          (vietorisComplBetaHit F a)ᶜ} := by rfl

/-- Canonical right adjoint Vietoris multirelation `D_F` indexed by elements `a : A`. -/
def prop_4_1_relD (L : SLata A) (F : Set (Set (SemilatticeSpectrum A))) :
    Set (LowerVietoris (subbasicOpens A) F × Set (LowerVietoris (subbasicOpens A) F)) :=
  {p | p.2 ∈ subbasicIntersections (vietorisSubbase (subbasicOpens A) F) ∧
    p.2 ∈ ⋂ a ∈ {a : A | (beta a)ᶜ ∉ relHitImage L.dualSLataSpace.toMSpaceD p.1.1},
      hitSubbasicIntersections (vietorisSubbase (subbasicOpens A) F) (vietorisComplBetaHit F a)ᶜ}
theorem prop_4_1_relD_def (L : SLata A) (F : Set (Set (SemilatticeSpectrum A))) :
    prop_4_1_relD L F = {p | p.2 ∈ subbasicIntersections (vietorisSubbase (subbasicOpens A) F) ∧
      p.2 ∈ ⋂ a ∈ {a : A | (beta a)ᶜ ∉ relHitImage L.dualSLataSpace.toMSpaceD p.1.1},
        hitSubbasicIntersections (vietorisSubbase (subbasicOpens A) F)
          (vietorisComplBetaHit F a)ᶜ} := by rfl

private lemma prop_4_1_rel_eq_aux (M : Order.MSpace (SemilatticeSpectrum A))
    (hsub : M.toSSpace.subbase = subbasicOpens A) {K : Set (Set (SemilatticeSpectrum A))}
    (hK : M.toSSpace.subbase = K) (F : Set (Set (SemilatticeSpectrum A))) :
    {p : LowerVietoris K F × Set (LowerVietoris K F) |
      p.2 ∈ subbasicIntersections (vietorisSubbase K F) ∧
        p.2 ∈ ⋂ a ∈ {a : A | (beta a)ᶜ ∉ relHitImage M p.1.1},
          hitSubbasicIntersections (vietorisSubbase K F) (vietorisHit K F (beta a)ᶜ)ᶜ} =
      vietorisCanonMultirel M F := by
  subst hK; refine Set.ext fun ⟨Y, Z⟩ ↦ ?_; rw [Order.mem_vietorisCanonMultirel_iff]
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Order.mem_hitSubbasicIntersections_iff]
  refine and_congr_right fun hZ ↦ ⟨fun h U hU hUn ↦ ?_, fun h a ha ↦ ⟨hZ, ?_⟩⟩
  · obtain ⟨a, rfl⟩ := (SemilatticeSpectrum.mem_subbasicOpens_iff A).mp (hsub ▸ hU)
    exact (h a hUn).2
  · exact h _ (hsub.symm ▸ (SemilatticeSpectrum.mem_subbasicOpens_iff A).mpr ⟨a, rfl⟩) ha

theorem prop_4_1_relI_eq_vietorisCanonMultirel (L : SLata A)
    (F : Set (Set (SemilatticeSpectrum A))) :
    prop_4_1_relI L F = vietorisCanonMultirel L.dualSLataSpace.toMSpaceI F :=
  prop_4_1_rel_eq_aux _ (dualSLataSpace_subbase_eq L) (dualSLataSpace_subbase_eq L) F
theorem prop_4_1_relD_eq_vietorisCanonMultirel (L : SLata A)
    (F : Set (Set (SemilatticeSpectrum A))) :
    prop_4_1_relD L F = vietorisCanonMultirel L.dualSLataSpace.toMSpaceD F :=
  prop_4_1_rel_eq_aux _ (dualSLataSpace_subbase_eq L) (dualSLataSpace_subbase_eq L) F

private lemma hat_eq_prop_4_1_relI (L : SLata A) (F : Set (Set (SemilatticeSpectrum A))) :
    vietorisHatRel L.dualSLataSpace.toMSpaceI F = prop_4_1_relI L F :=
  (vietorisHatRel_eq_vietorisCanonMultirel _ F).trans
    (prop_4_1_relI_eq_vietorisCanonMultirel L F).symm
private lemma hat_eq_prop_4_1_relD (L : SLata A) (F : Set (Set (SemilatticeSpectrum A))) :
    vietorisHatRel L.dualSLataSpace.toMSpaceD F = prop_4_1_relD L F :=
  (vietorisHatRel_eq_vietorisCanonMultirel _ F).trans
    (prop_4_1_relD_eq_vietorisCanonMultirel L F).symm

private lemma slataSpace_lv_transfer {X : Type u} [TopologicalSpace X] {K₁ K₂ F : Set (Set X)}
    (hK : K₁ = K₂) {h₁ : Order.IsSSpaceSubbase (vietorisSubbase K₁ F)}
    {h₂ : Order.IsSSpaceSubbase (vietorisSubbase K₂ F)}
    {R₁ R₂ : Set (LowerVietoris K₁ F × Set (LowerVietoris K₁ F))}
    {R₁' R₂' : Set (LowerVietoris K₂ F × Set (LowerVietoris K₂ F))} (hR₁ : R₁ = R₁')
    (hR₂ : R₂ = R₂') (hSL : IsSLataSpace h₁.toSSpace R₁ R₂) :
    IsSLataSpace h₂.toSSpace R₁' R₂' ∧
      ∀ {hSL₂ : IsSLataSpace h₂.toSSpace R₁' R₂'} {M₂ : SLataSpace X},
        IsOneToOneSLataRelation ⟨h₁.toSSpace, R₁, R₂, hSL⟩ M₂ (vietorisCanonRel K₁ F) →
        IsOneToOneSLataRelation ⟨h₂.toSSpace, R₁', R₂', hSL₂⟩ M₂ (vietorisCanonRel K₂ F) := by
  subst hK hR₁ hR₂; exact ⟨hSL, fun h ↦ h⟩

/-- Canonical `SLataSpace` on `LowerVietoris (subbasicOpens A) F` induced by an
SLata-Vietoris family `F`. -/
noncomputable def prop_4_1_SLataSpace {L : SLata A} {F : Set (Set (SemilatticeSpectrum A))}
    (hF : IsSLataVietorisFamily L.dualSLataSpace F) :
    SLataSpace (LowerVietoris (subbasicOpens A) F) :=
  let hSub : Order.IsSSpaceSubbase (vietorisSubbase (subbasicOpens A) F) :=
    dualSLataSpace_subbase_eq L ▸ hF.isLowerVietorisFamily.2
  { toSSpace := hSub.toSSpace, relI := prop_4_1_relI L F, relD := prop_4_1_relD L F,
    isSLataSpace := (slataSpace_lv_transfer (dualSLataSpace_subbase_eq L)
      (hat_eq_prop_4_1_relI L F) (hat_eq_prop_4_1_relD L F) hF.toSLataSpace.isSLataSpace).1 }
@[simp] theorem prop_4_1_SLataSpace_subbase {L : SLata A} {F : Set (Set (SemilatticeSpectrum A))}
    (hF : IsSLataVietorisFamily L.dualSLataSpace F) : (prop_4_1_SLataSpace hF).toSSpace.subbase =
      vietorisSubbase (subbasicOpens A) F := Order.IsSSpaceSubbase.toSSpace_subbase _
@[simp] theorem prop_4_1_SLataSpace_relI {L : SLata A} {F : Set (Set (SemilatticeSpectrum A))}
    (hF : IsSLataVietorisFamily L.dualSLataSpace F) :
    (prop_4_1_SLataSpace hF).relI = prop_4_1_relI L F := by rfl
@[simp] theorem prop_4_1_SLataSpace_relD {L : SLata A} {F : Set (Set (SemilatticeSpectrum A))}
    (hF : IsSLataVietorisFamily L.dualSLataSpace F) :
    (prop_4_1_SLataSpace hF).relD = prop_4_1_relD L F := by rfl

/-- For an SLata-Vietoris family `F` of `L.dualSLataSpace`, `prop_4_1_SLataSpace hF` is an
SLata-space and `Order.vietorisCanonRel` is a one-to-one SLata-relation. -/
theorem prop_4_1 {L : SLata A} {F : Set (Set (SemilatticeSpectrum A))}
    (hF : IsSLataVietorisFamily L.dualSLataSpace F) :
    IsSLataSpace (prop_4_1_SLataSpace hF).toSSpace (prop_4_1_relI L F) (prop_4_1_relD L F) ∧
      IsOneToOneSLataRelation (prop_4_1_SLataSpace hF) L.dualSLataSpace
        (vietorisCanonRel (subbasicOpens A) F) := by
  refine ⟨(prop_4_1_SLataSpace hF).isSLataSpace, ?_⟩
  have hI := hF.isMonotoneLowerVietorisFamilyI; have hD := hF.isMonotoneLowerVietorisFamilyD
  have hMI_eq : hF.toSLataSpace.toMSpaceI = hI.toMSpace := mspace_eq_of_eq hI.toSSpace_eq.symm
    ((vietorisHatRel_eq_vietorisCanonMultirel _ _).trans hI.rel_eq.symm)
  have hMD_eq : hF.toSLataSpace.toMSpaceD = hD.toMSpace := mspace_eq_of_eq hD.toSSpace_eq.symm
    ((vietorisHatRel_eq_vietorisCanonMultirel _ _).trans hD.rel_eq.symm)
  exact (slataSpace_lv_transfer (dualSLataSpace_subbase_eq L) (hat_eq_prop_4_1_relI L F)
      (hat_eq_prop_4_1_relD L F) hF.toSLataSpace.isSLataSpace).2
    (isOneToOneSLataRelation_iff.mpr ⟨isSLataRelation_iff.mpr
      ⟨hMI_eq ▸ Order.isMonotoneMeetRelation_vietorisCanonRel hI,
       hMD_eq ▸ Order.isMonotoneMeetRelation_vietorisCanonRel hD⟩,
      Order.isOneToOneMeetRelation_vietorisCanonRel hF.isLowerVietorisFamily⟩)

/-- Antitonicity of `vietorisComplBetaHit F` in `A`. -/
theorem prop_4_2 (F : Set (Set (SemilatticeSpectrum A))) {a b : A} (hab : a ≤ b) :
    vietorisComplBetaHit F b ⊆ vietorisComplBetaHit F a :=
  Order.vietorisHit_compl_beta_antitone hab

end Prop41AndCongruences

private lemma dualSLataSpace_toMSpaceI_eq {A : Type*} [SemilatticeInf A] [OrderTop A]
    (L : SLata A) :
    L.dualSLataSpace.toMSpaceI = Order.MonotoneSemilattice.dualMSpace ⟨L.i, L.monotone_i⟩ :=
  mspace_eq_of_eq (by rw [SLataSpace.toMSpaceI_toSSpace, SLata.dualSLataSpace_toSSpace,
    Order.MonotoneSemilattice.dualMSpace_toSSpace]) (by rw [SLataSpace.toMSpaceI_rel,
    SLata.dualSLataSpace_relI, Order.MonotoneSemilattice.dualMSpace_rel])
private lemma dualSLataSpace_toMSpaceD_eq {A : Type*} [SemilatticeInf A] [OrderTop A]
    (L : SLata A) :
    L.dualSLataSpace.toMSpaceD = Order.MonotoneSemilattice.dualMSpace ⟨L.d, L.monotone_d⟩ :=
  mspace_eq_of_eq (by rw [SLataSpace.toMSpaceD_toSSpace, SLata.dualSLataSpace_toSSpace,
    Order.MonotoneSemilattice.dualMSpace_toSSpace]) (by rw [SLataSpace.toMSpaceD_rel,
    SLata.dualSLataSpace_relD, Order.MonotoneSemilattice.dualMSpace_rel])

/-- For any one-to-one SLata-relation `T` from `M` to `L.dualSLataSpace`,
`Set.range (Order.relImage T)` is an SLata-Vietoris family of `L.dualSLataSpace`. -/
theorem theorem_4_3 {X : Type u} [TopologicalSpace X] {M : SLataSpace X} {A : Type v}
    [SemilatticeInf A] [OrderTop A] {L : SLata A} {T : Set (X × SemilatticeSpectrum A)}
    (hT : IsOneToOneSLataRelation M L.dualSLataSpace T) :
    IsSLataVietorisFamily L.dualSLataSpace (Set.range (relImage T)) := by
  let F := Set.range (relImage T); let sub0 := L.dualSLataSpace.toSSpace.subbase
  let H : A → Set (LowerVietoris sub0 F) := fun b ↦ (vietorisHit sub0 F (beta b)ᶜ)ᶜ
  have hLv := Order.isLowerVietorisFamily_range_relImage hT.isOneToOneMeetRelation
  have hLvSS : Order.IsSSpaceSubbase (vietorisSubbase sub0 F) := (hLv : _ ∧ _).2
  have hIncI := (Order.isMonotoneLowerVietorisFamily_iff.mp
    (Order.isMonotoneLowerVietorisFamily_range_relImage
      (isSLataRelation_iff.mp hT.isSLataRelation).1 hT.isOneToOneMeetRelation)).2
  have hIncD := (Order.isMonotoneLowerVietorisFamily_iff.mp
    (Order.isMonotoneLowerVietorisFamily_range_relImage
      (isSLataRelation_iff.mp hT.isSLataRelation).2 hT.isOneToOneMeetRelation)).2
  have hhatI := vietorisHatRel_eq_vietorisCanonMultirel L.dualSLataSpace.toMSpaceI F
  have hhatD := vietorisHatRel_eq_vietorisCanonMultirel L.dualSLataSpace.toMSpaceD F
  have hIsI : Order.IsMSpace hLvSS.toSSpace (vietorisHatRel L.dualSLataSpace.toMSpaceI F) :=
    hhatI ▸ Order.isMSpace_vietorisCanonMultirel hLv hIncI
  have hIsD : Order.IsMSpace hLvSS.toSSpace (vietorisHatRel L.dualSLataSpace.toMSpaceD F) :=
    hhatD ▸ Order.isMSpace_vietorisCanonMultirel hLv hIncD
  refine isSLataVietorisFamily_iff.mpr ⟨hLv, fun Y hY ↦ ⟨hIncI Y hY, hIncD Y hY⟩, hLv, ?_⟩
  rw [isSLataSpace_iff_galoisConnection_of_isMSpace _ _ _ hIsI hIsD,
    galoisConnection_iff_monotone_and_unit_counit]
  refine ⟨fun _ _ h ↦ Order.modalOp_mono _ _ h, fun _ _ h ↦ Order.modalOp_mono _ _ h, fun U ↦ ?_⟩
  obtain ⟨V, hV, hUV⟩ := (congrArg (fun S ↦ U.1ᶜ ∈ S) hLvSS.toSSpace_subbase).mp
    (Order.mem_subbasicCompls_iff.mp U.2)
  dsimp only [sub0] at hV
  rw [dualSLataSpace_subbase_eq L, SemilatticeSpectrum.mem_subbasicOpens_iff] at hV
  obtain ⟨a, rfl⟩ := hV; have hUeq : U.1 = H a := by dsimp only [H]; rw [← hUV, compl_compl]
  have hMI := dualSLataSpace_toMSpaceI_eq L; have hMD := dualSLataSpace_toMSpaceD_eq L
  let modI := Order.modalOp hLvSS.toSSpace.subbase (vietorisHatRel L.dualSLataSpace.toMSpaceI F)
  let modD := Order.modalOp hLvSS.toSSpace.subbase (vietorisHatRel L.dualSLataSpace.toMSpaceD F)
  have hmodI (b : A) : modI (H b) = H (L.i b) := by
    dsimp only [modI, H]; rw [hLvSS.toSSpace_subbase, hhatI, hMI]
    exact Order.modalOp_vietorisCanonMultirel_dualMSpace ⟨L.i, L.monotone_i⟩ (hMI ▸ hIncI) b
  have hmodD (b : A) : modD (H b) = H (L.d b) := by
    dsimp only [modD, H]; rw [hLvSS.toSSpace_subbase, hhatD, hMD]
    exact Order.modalOp_vietorisCanonMultirel_dualMSpace ⟨L.d, L.monotone_d⟩ (hMD ▸ hIncD) b
  refine ⟨?_, ?_⟩
  · have hC := (congrArg modI ((congrArg modD hUeq).trans (hmodD a))).trans (hmodI (L.d a))
    exact hC.subset.trans ((Set.compl_subset_compl.mpr
      (Order.vietorisHit_compl_beta_antitone (L.i_d_le a))).trans hUeq.symm.subset)
  · have hC := (congrArg modD ((congrArg modI hUeq).trans (hmodI a))).trans (hmodD (L.i a))
    exact hUeq.subset.trans ((Set.compl_subset_compl.mpr
      (Order.vietorisHit_compl_beta_antitone (L.le_d_i a))).trans hC.symm.subset)

/-- When `X` is nonempty, `Set.range (Order.relImage T)` is a proper SLata-Vietoris family. -/
theorem theorem_4_3_proper {X : Type u} [TopologicalSpace X] [Nonempty X] {M : SLataSpace X}
    {A : Type v} [SemilatticeInf A] [OrderTop A] {L : SLata A}
    {T : Set (X × SemilatticeSpectrum A)} (hT : IsOneToOneSLataRelation M L.dualSLataSpace T) :
    IsProperSLataVietorisFamily L.dualSLataSpace (Set.range (relImage T)) :=
  ⟨theorem_4_3 hT, ⟨relImage T (Classical.arbitrary X), Classical.arbitrary X, rfl⟩⟩

private lemma nonempty_spectrum_of_nontrivial {A : Type u} [SemilatticeInf A] [OrderTop A]
    [Nontrivial A] : Nonempty (SemilatticeSpectrum A) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  rcases not_and_or.mp (fun ⟨h1, h2⟩ ↦ hab (le_antisymm h1 h2)) with h | h <;>
    · obtain ⟨P, hP, _, _⟩ := Order.exists_infIrred_pfilter_separating h; exact ⟨⟨P, hP⟩⟩

/-- For a surjective SLata morphism `h : SLataHom L₁ L₂`,
`Set.range (Order.relImage (Order.dualHomRel h.toInfTopHom))` is an SLata-Vietoris family of
`L₁.dualSLataSpace`. -/
theorem theorem_4_4 {A₁ : Type u} {A₂ : Type v} [SemilatticeInf A₁] [OrderTop A₁]
    [SemilatticeInf A₂] [OrderTop A₂] {L₁ : SLata A₁} {L₂ : SLata A₂}
    (h : SLataHom L₁ L₂) (hh : Function.Surjective h) :
    IsSLataVietorisFamily L₁.dualSLataSpace (Set.range (relImage (dualHomRel h.toInfTopHom))) :=
  theorem_4_3 ((corollary_4_1 h).mp hh)

/-- When `A₂` is nontrivial, the SLata-Vietoris family of a surjective SLata morphism is
proper. -/
theorem theorem_4_4_proper {A₁ : Type u} {A₂ : Type v} [SemilatticeInf A₁] [OrderTop A₁]
    [SemilatticeInf A₂] [OrderTop A₂] [Nontrivial A₂] {L₁ : SLata A₁} {L₂ : SLata A₂}
    (h : SLataHom L₁ L₂) (hh : Function.Surjective h) : IsProperSLataVietorisFamily
      L₁.dualSLataSpace (Set.range (relImage (dualHomRel h.toInfTopHom))) :=
  have := nonempty_spectrum_of_nontrivial (A := A₂)
  theorem_4_3_proper ((corollary_4_1 h).mp hh)

/-! ### Correspondence between SLata congruences and SLata-Vietoris families -/

section CongruenceCorrespondence
variable {A : Type u} [SemilatticeInf A] [OrderTop A]

/-- The SLata-Vietoris family associated to an SLata congruence `θ : SLataCon L`. -/
def slataConVietorisFamily {L : SLata A} (θ : SLataCon L) : Set (Set (SemilatticeSpectrum A)) :=
  Set.range (relImage (dualHomRel θ.mkHom.toInfTopHom))
/-- Definitional unfolding of `slataConVietorisFamily`. -/
theorem slataConVietorisFamily_def {L : SLata A} (θ : SLataCon L) :
    slataConVietorisFamily θ = Set.range (relImage (dualHomRel θ.mkHom.toInfTopHom)) := by rfl

/-- `slataConVietorisFamily θ` is an SLata-Vietoris family of `L.dualSLataSpace`. -/
theorem corollary_4_2_isSLataVietorisFamily {L : SLata A} (θ : SLataCon L) :
    IsSLataVietorisFamily L.dualSLataSpace (slataConVietorisFamily θ) :=
  theorem_4_4 θ.mkHom θ.mkHom_surjective

/-- `slataConVietorisFamily θ` is an SLata-Vietoris family, and it is nonempty iff `θ ≠ ⊤`. -/
theorem corollary_4_2 {L : SLata A} (θ : SLataCon L) :
    IsSLataVietorisFamily L.dualSLataSpace (slataConVietorisFamily θ) ∧
      ((slataConVietorisFamily θ).Nonempty ↔ θ ≠ ⊤) := by
  refine ⟨corollary_4_2_isSLataVietorisFamily θ, ⟨fun ⟨_, Q, _⟩ htop ↦ ?_, fun hne ↦ ?_⟩⟩
  · subst htop
    have hss : Subsingleton (⊤ : SLataCon L).Quotient :=
      SLataCon.subsingleton_quotient_iff_eq_top.mpr rfl
    obtain ⟨q, hq⟩ := Q.exists_notMem; exact hq ((@Subsingleton.elim _ hss q ⊤).symm ▸ Q.top_mem)
  · have : Nontrivial θ.Quotient := not_subsingleton_iff_nontrivial.mp
      (mt SLataCon.subsingleton_quotient_iff_eq_top.mp hne)
    obtain ⟨Q⟩ := nonempty_spectrum_of_nontrivial (A := θ.Quotient); exact ⟨_, Q, rfl⟩

private lemma vietorisComplBetaHit_inf (F : Set (Set (SemilatticeSpectrum A))) (a b : A) :
    vietorisComplBetaHit F (a ⊓ b) = vietorisComplBetaHit F a ∪ vietorisComplBetaHit F b := by
  ext Y; simp only [mem_vietorisComplBetaHit_iff, Set.mem_union, SemilatticeSpectrum.beta_inf,
    Set.compl_inter, Set.inter_union_distrib_left, Set.union_nonempty]

/-- SLata congruence associated to an SLata-Vietoris family `F` of `L.dualSLataSpace`. -/
def vietorisFamilyCon {L : SLata A} {F : Set (Set (SemilatticeSpectrum A))}
    (hF : IsSLataVietorisFamily L.dualSLataSpace F) : SLataCon L where
  r a b := vietorisComplBetaHit F a = vietorisComplBetaHit F b
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  inf' {a₁ b₁ a₂ b₂} h₁ h₂ := by rw [vietorisComplBetaHit_inf, vietorisComplBetaHit_inf, h₁, h₂]
  i' {a b} h := Order.op_vietorisHit_compl_beta_eq_of_isMonotoneLowerVietorisFamily
    (M := ⟨L.i, L.monotone_i⟩)
    (dualSLataSpace_toMSpaceI_eq L ▸ hF.isMonotoneLowerVietorisFamilyI) h
  d' {a b} h := Order.op_vietorisHit_compl_beta_eq_of_isMonotoneLowerVietorisFamily
    (M := ⟨L.d, L.monotone_d⟩)
    (dualSLataSpace_toMSpaceD_eq L ▸ hF.isMonotoneLowerVietorisFamilyD) h
@[simp] theorem vietorisFamilyCon_apply {L : SLata A} {F : Set (Set (SemilatticeSpectrum A))}
    (hF : IsSLataVietorisFamily L.dualSLataSpace F) (a b : A) :
    vietorisFamilyCon hF a b ↔ vietorisComplBetaHit F a = vietorisComplBetaHit F b := by rfl

/-- `vietorisFamilyCon hF` coincides with the kernel of `□_{T_F} ∘ β`. -/
theorem vietorisFamilyCon_eq_ker {L : SLata A} {F : Set (Set (SemilatticeSpectrum A))}
    (hF : IsSLataVietorisFamily L.dualSLataSpace F) : vietorisFamilyCon hF =
      ((prop_4_1 hF).2.isSLataRelation.boxHom.comp L.betaEquiv.toSLataHom).ker := by
  ext a b; rw [vietorisFamilyCon_apply, SLataHom.ker_apply]
  have hval (x : A) : (((((prop_4_1 hF).2.isSLataRelation.boxHom.comp L.betaEquiv.toSLataHom) x :
      (prop_4_1_SLataSpace hF).toSSpace.DualSemilattice) :
        Set (LowerVietoris (subbasicOpens A) F))) = (vietorisComplBetaHit F x)ᶜ := by
    rw [SLataHom.comp_apply, SLataEquiv.toSLataHom_apply, IsSLataRelation.coe_boxHom_apply,
      L.coe_betaEquiv_apply]; ext Y
    simp only [Order.mem_boxOp, Set.mem_compl_iff, mem_vietorisComplBetaHit_iff,
      Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff]
    exact ⟨fun h p ⟨hpY, hp⟩ ↦ hp (h hpY), fun h p hpY ↦ by_contra fun hp ↦ h p ⟨hpY, hp⟩⟩
  exact ⟨fun h ↦ Subtype.ext (by rw [hval a, hval b, h]),
    fun h ↦ compl_injective (by rw [← hval a, ← hval b]; exact congrArg Subtype.val h)⟩

/-- Round-trip equality from SLata congruences to SLata-Vietoris families and back. -/
theorem theorem_4_5_part1 {L : SLata A} (θ : SLataCon L) :
    vietorisFamilyCon (corollary_4_2_isSLataVietorisFamily θ) = θ := by
  ext a b; simp only [vietorisFamilyCon_apply, vietorisComplBetaHit_def, slataConVietorisFamily_def]
  rw [Order.vietorisHit_compl_beta_eq_iff_of_surjective θ.mkHom_surjective a b]
  exact θ.mkHom_eq_iff

/-- Round-trip equality from SLata-Vietoris families to SLata congruences and back. -/
theorem theorem_4_5_part2 {L : SLata A} {F : Set (Set (SemilatticeSpectrum A))}
    (hF : IsSLataVietorisFamily L.dualSLataSpace F) :
    slataConVietorisFamily (vietorisFamilyCon hF) = F :=
  Order.surjective_range_dualHomRel_eq_of_hit_eq
    (by simpa [SLata.dualSLataSpace_toSSpace] using hF.isLowerVietorisFamily)
    (vietorisFamilyCon hF).mkHom_surjective fun a b ↦
    (SLataCon.mkHom_eq_iff _).trans (vietorisFamilyCon_apply hF a b)

/-- Bijective correspondence between `SLataCon L` and SLata-Vietoris families of
`L.dualSLataSpace`. -/
noncomputable def theorem_4_5_equiv (L : SLata A) : SLataCon L ≃
    {F : Set (Set (SemilatticeSpectrum A)) // IsSLataVietorisFamily L.dualSLataSpace F} where
  toFun θ := ⟨slataConVietorisFamily θ, corollary_4_2_isSLataVietorisFamily θ⟩
  invFun F := vietorisFamilyCon F.2
  left_inv := theorem_4_5_part1; right_inv F := Subtype.ext (theorem_4_5_part2 F.2)
@[simp] theorem theorem_4_5_equiv_apply (L : SLata A) (θ : SLataCon L) :
    (theorem_4_5_equiv L θ).1 = slataConVietorisFamily θ := by rfl
@[simp] theorem theorem_4_5_equiv_symm_apply (L : SLata A)
    (F : {F : Set (Set (SemilatticeSpectrum A)) // IsSLataVietorisFamily L.dualSLataSpace F}) :
    (theorem_4_5_equiv L).symm F = vietorisFamilyCon F.2 := by rfl

/-- Bijective correspondence between proper congruences `θ ≠ ⊤` and proper (nonempty)
SLata-Vietoris families of `L.dualSLataSpace`. -/
noncomputable def theorem_4_5_proper_equiv (L : SLata A) : {θ : SLataCon L // θ ≠ ⊤} ≃
    {F : Set (Set (SemilatticeSpectrum A)) //
      IsProperSLataVietorisFamily L.dualSLataSpace F} where
  toFun θ := ⟨slataConVietorisFamily θ.1,
    corollary_4_2_isSLataVietorisFamily θ.1, (corollary_4_2 θ.1).2.mpr θ.2⟩
  invFun F := ⟨vietorisFamilyCon F.2.1, fun htop ↦
    (corollary_4_2 (⊤ : SLataCon L)).2.mp ((htop ▸ theorem_4_5_part2 F.2.1) ▸ F.2.2) rfl⟩
  left_inv θ := Subtype.ext (theorem_4_5_part1 θ.1)
  right_inv F := Subtype.ext (theorem_4_5_part2 F.2.1)
@[simp] theorem theorem_4_5_proper_equiv_apply (L : SLata A) (θ : {θ : SLataCon L // θ ≠ ⊤}) :
    (theorem_4_5_proper_equiv L θ).1 = slataConVietorisFamily θ.1 := by rfl
@[simp] theorem theorem_4_5_proper_equiv_symm_apply (L : SLata A)
    (F : {F : Set (Set (SemilatticeSpectrum A)) //
      IsProperSLataVietorisFamily L.dualSLataSpace F}) : ((theorem_4_5_proper_equiv L).symm F).1 =
      vietorisFamilyCon (isProperSLataVietorisFamily_iff.mp F.2).1 := by rfl

end CongruenceCorrespondence

/-- Counterexample showing `slataConVietorisFamily ⊤` is empty on `idSLata Bool`. -/
theorem corollary_4_2_counterexample_bool :
    let L := idSLata Bool
    slataConVietorisFamily (⊤ : SLataCon L) = ∅ ∧
      ¬ (slataConVietorisFamily (⊤ : SLataCon L)).Nonempty := by
  intro L
  have hsub := SLataCon.subsingleton_quotient_iff_eq_top.mpr (rfl : (⊤ : SLataCon L) = ⊤)
  have : IsEmpty (SemilatticeSpectrum (⊤ : SLataCon L).Quotient) := ⟨fun Q ↦
    let ⟨q, hq⟩ := Q.exists_notMem; hq ((@Subsingleton.elim _ hsub q ⊤).symm ▸ Q.top_mem)⟩
  have hrange : slataConVietorisFamily (⊤ : SLataCon L) = ∅ := Set.range_eq_empty _
  exact ⟨hrange, hrange ▸ Set.not_nonempty_empty⟩

/-- Nontrivial proper congruence on `boolPowersetDiffUnionSLata` identifying sets having the
same membership of `true`. -/
def boolProjCon : SLataCon boolPowersetDiffUnionSLata where
  r S T := true ∈ S ↔ true ∈ T
  iseqv := ⟨fun _ ↦ Iff.rfl, Iff.symm, Iff.trans⟩
  inf' {S₁ T₁ S₂ T₂} h₁ h₂ := by simp only [Set.mem_inter_iff, h₁, h₂]
  i' {S T} _ := by simp [boolPowersetDiffUnionSLata_i]
  d' {S T} _ := by simp [boolPowersetDiffUnionSLata_d]
@[simp] theorem boolProjCon_apply (S T : Set Bool) :
    boolProjCon S T ↔ (true ∈ S ↔ true ∈ T) := by rfl

/-- Non-vacuity witness: `boolPowersetDiffUnionSLata` admits a proper nontrivial congruence with
nonempty SLata-Vietoris family. -/
theorem exists_proper_nontrivial_congruence_boolPowersetDiffUnion :
    ∃ θ : SLataCon boolPowersetDiffUnionSLata,
      θ ≠ ⊥ ∧ θ ≠ ⊤ ∧ (slataConVietorisFamily θ).Nonempty := by
  have hne : boolProjCon ≠ ⊤ := fun htop ↦
    absurd (show boolProjCon (∅ : Set Bool) {true} from htop ▸ trivial) (by simp)
  refine ⟨boolProjCon, fun hbot ↦ ?_, hne, (corollary_4_2 boolProjCon).2.mpr hne⟩
  have hmem : boolProjCon (∅ : Set Bool) {false} := by simp
  rw [hbot, SLataCon.bot_apply] at hmem
  exact Set.notMem_empty false (hmem.symm ▸ Set.mem_singleton false)

end Papers.arxiv_2412_02063
