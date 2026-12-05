module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley G. Lautenschlaeger, Thaísa
   Tamusiunas, "Globalization of Partial Actions of Ordered Groupoids on Rings",
   arXiv:2402.16758, https://arxiv.org/abs/2402.16758. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16758.Defs
public import PaperLib.CategoryTheory.Groupoid.InductiveGroupoid
public import Mathlib.RingTheory.NonUnitalSubring.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

/-!
# Restrictions, Strong Actions, and Ordered Globalizations

Formalizes the restriction constructions, strong partial ordered actions, ordered globalizations,
and the necessary condition of Theorem 3.6 from Section 3 of Lautenschlaeger and Tamusiunas
(`arXiv:2402.16758`).

## Main declarations
- `Papers.arxiv_2402_16758.PartialOrderedAction.IsStrong`: strong partial ordered action
  ($A_{(e \mid g)} = A_e \cap A_g$ for $e \le r(g)$).
- `Papers.arxiv_2402_16758.generalRestriction`,
  `Papers.arxiv_2402_16758.standardRestriction`,
  `Papers.arxiv_2402_16758.iSup_idealInfCarrier_eq_of_hasLocalUnits`,
  `Papers.arxiv_2402_16758.isStrong_standardRestriction`: general and standard restrictions of
  ordered global actions and strongness of every standard restriction.
- `Papers.arxiv_2402_16758.IsGlobalization`: ordered globalization of a partial ordered action.
- `Papers.arxiv_2402_16758.isUnital_of_isGlobalization`: every globalizable preunital P.O.
  action is unital.

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Section 3, standard restriction & Remark 3.2 (lines 160–193): `standardRestriction`,
    `iSup_idealInfCarrier_eq_of_hasLocalUnits`, `isStrong_standardRestriction`.
  - Section 3, Definition 3.3 (`\label{defacaoparcforte}`, lines 195–197):
    `PartialOrderedAction.IsStrong`.
  - Section 3, restriction (lines 199–201): `generalRestriction`.
  - Section 3, Definition 3.5 (`\label{globalnotunique}`, lines 224–235): `IsGlobalization`.
  - Section 3, Theorem 3.6 (`\label{teoglob}`, forward direction, lines 241–246):
    `isUnital_of_isGlobalization`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid

universe u v w

/-! ### Strong P.O. Actions and Restrictions -/

namespace PartialOrderedAction

variable {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G] {A : Type v} [NonUnitalRing A]

/-- A partial ordered action $\alpha$ of an ordered groupoid $\mathcal{G}$ on $A$ is *strong* if
$A_{(e \mid g)} = A_e \cap A_g$ for all $g \in \mathcal{G}$ and all identities $e \le r(g)$. -/
@[expose] def IsStrong (hOG : 𝒢.IsOrderedGroupoid) (α : PartialOrderedAction 𝒢 A) : Prop :=
  ∀ (g e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.ran g),
    α.carrier (hOG.corestrict g e he hle) = α.carrier e ⊓ α.carrier g

lemma isStrong_def (hOG : 𝒢.IsOrderedGroupoid) (α : PartialOrderedAction 𝒢 A) :
    α.IsStrong hOG =
      ∀ (g e : G) (he : 𝒢.IsIdentity e) (hle : e ≤ 𝒢.ran g),
        α.carrier (hOG.corestrict g e he hle) = α.carrier e ⊓ α.carrier g :=
  rfl

/-- Every global ordered action is strong. -/
theorem IsGlobal.isStrong {α : PartialOrderedAction 𝒢 A} (hOG : 𝒢.IsOrderedGroupoid)
    (hg : α.IsGlobal) : α.IsStrong hOG := by
  intro g e he hle
  apply le_antisymm
  · refine le_inf ?_ (α.carrier_mono (hOG.corestrict_le g e he hle))
    have hr : 𝒢.ran (hOG.corestrict g e he hle) = e := hOG.ran_corestrict g e he hle
    calc
      α.carrier (hOG.corestrict g e he hle) ≤ α.carrier (𝒢.ran (hOG.corestrict g e he hle)) :=
        α.le_ran _
      _ = α.carrier e := by rw [hr]
  · intro x hx
    rw [hg (hOG.corestrict g e he hle), hOG.ran_corestrict]
    exact hx.1

end PartialOrderedAction

section Restrictions

/-- Underlying `NonUnitalSubring` of a `TwoSidedIdeal`. -/
def idealToSubring {B : Type v} [NonUnitalRing B] (I : TwoSidedIdeal B) : NonUnitalSubring B where
  carrier := (I : Set B)
  zero_mem' := I.zero_mem
  add_mem' ha hb := I.add_mem ha hb
  neg_mem' ha := I.neg_mem ha
  mul_mem' {a b} _ hb := I.mul_mem_left a b hb

@[simp] lemma mem_idealToSubring {B : Type v} [NonUnitalRing B] (I : TwoSidedIdeal B) (b : B) :
    b ∈ idealToSubring I ↔ b ∈ I := Iff.rfl

lemma mem_inv_of_mem_dom_id {G : Type u} {𝒢 : PartialGroupoid G} {B : Type w}
    [NonUnitalRing B] (β : PartialGroupoidAction 𝒢 B) (hβ : β.IsGlobal) (g : G)
    {b : B} (hb : b ∈ β.carrier (⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ : 𝒢.identities).1) :
    b ∈ β.carrier (𝒢.inv g) := by
  rw [hβ (𝒢.inv g), 𝒢.ran_inv]
  exact hb

/-- General restriction of an ordered global action $\beta$ on $B$ to a monotone family of ideals
$I_e \triangleleft B$ ($e \in \mathcal{G}_0$) with $I_e \subseteq B_e$:
$A_g = I_{r(g)} \cap \beta_g(I_{d(g)})$ and $\alpha_g = \beta_g|_{A_{g^{-1}}}$ on
$A = \sum_{e \in \mathcal{G}_0} I_e$. -/
noncomputable def generalRestriction {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
    (hOG : 𝒢.IsOrderedGroupoid) {B : Type v} [NonUnitalRing B]
    (β : PartialOrderedAction 𝒢 B) (hβ : β.IsGlobal)
    (I : 𝒢.identities → TwoSidedIdeal B)
    (hI_le : ∀ e : 𝒢.identities, ∀ x ∈ I e, x ∈ β.carrier e.1)
    (hI_mono : ∀ ⦃e f : 𝒢.identities⦄, e.1 ≤ f.1 → I e ≤ I f) :
    PartialOrderedAction 𝒢 ↥(⨆ e : 𝒢.identities, idealToSubring (I e)) := by
  let A := ⨆ e : 𝒢.identities, idealToSubring (I e)
  have hI_le_A : ∀ e : 𝒢.identities, idealToSubring (I e) ≤ A :=
    fun e ↦ le_iSup (fun e' : 𝒢.identities ↦ idealToSubring (I e')) e
  let C : G → NonUnitalSubring A := fun g ↦
    { carrier := {x : A |
        x.1 ∈ I ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ ∧
        ∃ (y : B) (hy : y ∈ I ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩),
          β.actVal g y (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g
            (hI_le ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ y hy)) = x.1}
      zero_mem' := ⟨(I _).zero_mem, 0, (I _).zero_mem, β.actVal_zero g⟩
      add_mem' := fun {a b} ⟨ha1, ya, hya, hya_eq⟩ ⟨hb1, yb, hyb, hyb_eq⟩ ↦
        ⟨(I _).add_mem ha1 hb1, ya + yb, (I _).add_mem hya hyb, by
          have hya_m : ya ∈ β.carrier (𝒢.inv g) :=
            mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g (hI_le _ ya hya)
          have hyb_m : yb ∈ β.carrier (𝒢.inv g) :=
            mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g (hI_le _ yb hyb)
          rw [β.actVal_add g hya_m hyb_m, hya_eq, hyb_eq]; rfl⟩
      neg_mem' := fun {a} ⟨ha1, ya, hya, hya_eq⟩ ↦
        ⟨(I _).neg_mem ha1, -ya, (I _).neg_mem hya, by
          have hya_m : ya ∈ β.carrier (𝒢.inv g) :=
            mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g (hI_le _ ya hya)
          rw [β.actVal_neg g hya_m, hya_eq]; rfl⟩
      mul_mem' := fun {a b} ⟨ha1, ya, hya, hya_eq⟩ ⟨hb1, yb, hyb, hyb_eq⟩ ↦
        ⟨(I _).mul_mem_left _ _ hb1, ya * yb, (I _).mul_mem_left _ _ hyb, by
          have hya_m : ya ∈ β.carrier (𝒢.inv g) :=
            mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g (hI_le _ ya hya)
          have hyb_m : yb ∈ β.carrier (𝒢.inv g) :=
            mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g (hI_le _ yb hyb)
          rw [β.actVal_mul g hya_m hyb_m, hya_eq, hyb_eq]; rfl⟩ }
  have hC_inv : ∀ (g : G) (x : A) (hx : x ∈ C (𝒢.inv g)),
      (⟨β.actVal g x.1 (by
          have hdom : x.1 ∈ I ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ := by
            simpa only [𝒢.ran_inv] using hx.1
          exact mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g
            (hI_le ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ x.1 hdom)),
        by
          have hdom : x.1 ∈ I ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ := by
            simpa only [𝒢.ran_inv] using hx.1
          obtain ⟨y, hy_dom, hy_eq⟩ := hx.2
          have hy_ran : y ∈ I ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ := by
            simpa only [𝒢.dom_inv] using hy_dom
          have hmem_inv := mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g
            (hI_le ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ x.1 hdom)
          have hy_g : y ∈ β.carrier g := by rw [hβ g]; exact hI_le _ y hy_ran
          have hy_inv_inv : y ∈ β.carrier (𝒢.inv (𝒢.inv g)) := β.mem_inv_inv hy_g
          have hact_eq : β.actVal g x.1 hmem_inv = y :=
            (β.actVal_congr hy_eq.symm hmem_inv (β.actVal_mem _ y hy_inv_inv)).trans
              (β.actVal_actVal_inv g y hy_g)
          exact hI_le_A ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ (hact_eq ▸ hy_ran)⟩ : A) ∈ C g := by
    intro g x hx
    have hdom : x.1 ∈ I ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ := by
      simpa only [𝒢.ran_inv] using hx.1
    have hmem_inv : x.1 ∈ β.carrier (𝒢.inv g) :=
      mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g
        (hI_le ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ x.1 hdom)
    obtain ⟨y, hy_dom, hy_eq⟩ := hx.2
    have hy_ran : y ∈ I ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ := by
      simpa only [𝒢.dom_inv] using hy_dom
    have hy_g : y ∈ β.carrier g := by rw [hβ g]; exact hI_le _ y hy_ran
    have hy_inv_inv : y ∈ β.carrier (𝒢.inv (𝒢.inv g)) := β.mem_inv_inv hy_g
    have hact_eq : β.actVal g x.1 hmem_inv = y :=
      (β.actVal_congr hy_eq.symm hmem_inv (β.actVal_mem _ y hy_inv_inv)).trans
        (β.actVal_actVal_inv g y hy_g)
    refine ⟨?_, x.1, hdom, rfl⟩
    change β.actVal g x.1 hmem_inv ∈ I ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩
    rw [hact_eq]
    exact hy_ran
  have hC_e : ∀ (e : G) (he : 𝒢.IsIdentity e) (x : A),
      x ∈ C e ↔ x.1 ∈ I ⟨e, he⟩ := by
    intro e he x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hr := hx.1
      have her : (⟨𝒢.ran e, 𝒢.isIdentity_ran e⟩ : 𝒢.identities) = ⟨e, he⟩ :=
        Subtype.ext (𝒢.ran_eq_of_isIdentity he)
      rwa [her] at hr
    · have her : (⟨𝒢.ran e, 𝒢.isIdentity_ran e⟩ : 𝒢.identities) = ⟨e, he⟩ :=
        Subtype.ext (𝒢.ran_eq_of_isIdentity he)
      have hed : (⟨𝒢.dom e, 𝒢.isIdentity_dom e⟩ : 𝒢.identities) = ⟨e, he⟩ :=
        Subtype.ext (𝒢.dom_eq_of_isIdentity he)
      refine ⟨her ▸ hx, x.1, hed ▸ hx, ?_⟩
      exact β.actVal_id he x.1 _
  have hC_mono : ∀ ⦃g h : G⦄, g ≤ h → C g ≤ C h := by
    intro g h hgh x hx
    refine ⟨hI_mono (hOG.ran_mono hgh) hx.1, ?_⟩
    obtain ⟨y, hy_dom, hy_eq⟩ := hx.2
    refine ⟨y, hI_mono (hOG.dom_mono hgh) hy_dom, ?_⟩
    rw [← hy_eq]
    exact (β.actVal_eq_of_le hOG hgh y _ _).symm
  refine
    { carrier := C
      ran_ideal := fun g {x a} ha ↦ by
        have ha1 : a.1 ∈ I ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ :=
          (hC_e (𝒢.ran g) (𝒢.isIdentity_ran g) a).mp ha
        have hxa_ran : (x * a).1 ∈ I ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ :=
          (I _).mul_mem_left x.1 a.1 ha1
        have hax_ran : (a * x).1 ∈ I ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ :=
          (I _).mul_mem_right a.1 x.1 ha1
        refine ⟨(hC_e (𝒢.ran g) (𝒢.isIdentity_ran g) (x * a)).mpr hxa_ran,
          (hC_e (𝒢.ran g) (𝒢.isIdentity_ran g) (a * x)).mpr hax_ran⟩
      le_ran := fun g {a} ha ↦
        (hC_e (𝒢.ran g) (𝒢.isIdentity_ran g) a).mpr ha.1
      ideal_ran := fun g {x a} hx ha ↦ by
        have hx_ran : x.1 ∈ I ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ :=
          (hC_e (𝒢.ran g) (𝒢.isIdentity_ran g) x).mp hx
        have hx_B : x.1 ∈ β.carrier g := by rw [hβ g]; exact hI_le _ x.1 hx_ran
        set yx := β.actVal (𝒢.inv g) x.1 (β.mem_inv_inv hx_B)
        have hyx_inv : yx ∈ β.carrier (𝒢.inv g) := β.actVal_mem _ _ _
        have hyx_act : β.actVal g yx hyx_inv = x.1 := β.actVal_actVal_inv g x.1 hx_B
        obtain ⟨ha1, ya, hya, hya_eq⟩ := ha
        have hya_inv : ya ∈ β.carrier (𝒢.inv g) :=
          mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g (hI_le _ ya hya)
        refine ⟨⟨(I _).mul_mem_left x.1 a.1 ha1, yx * ya, (I _).mul_mem_left yx ya hya, ?_⟩,
          ⟨(I _).mul_mem_right a.1 x.1 ha1, ya * yx, (I _).mul_mem_right ya yx hya, ?_⟩⟩
        · rw [β.actVal_mul g hyx_inv hya_inv, hyx_act, hya_eq]; rfl
        · rw [β.actVal_mul g hya_inv hyx_inv, hya_eq, hyx_act]; rfl
      act := fun g ↦
        { toFun := fun x ↦
            ⟨_, hC_inv g x.1 x.2⟩
          invFun := fun y ↦
            ⟨_, hC_inv (𝒢.inv g) y.1 (by rw [𝒢.inv_inv]; exact y.2)⟩
          left_inv := fun x ↦ Subtype.ext (Subtype.ext (β.actVal_inv_actVal g x.1.1 _))
          right_inv := fun y ↦ Subtype.ext (Subtype.ext
            (β.actVal_actVal_inv g y.1.1 (by rw [hβ g]; exact hI_le _ y.1.1 y.2.1)))
          map_mul' := fun x₁ x₂ ↦ Subtype.ext (Subtype.ext (β.actVal_mul g _ _))
          map_add' := fun x₁ x₂ ↦ Subtype.ext (Subtype.ext (β.actVal_add g _ _)) }
      act_id := fun {e} he x ↦ Subtype.ext (β.actVal_id he x.1.1 _)
      iSup_identities := by
        apply le_antisymm le_top
        intro x _
        obtain ⟨x, hx⟩ := x
        let S_add : AddSubgroup B := ⨆ e : 𝒢.identities, (idealToSubring (I e)).toAddSubgroup
        let S_ring : NonUnitalSubring B :=
          { carrier := (S_add : Set B)
            zero_mem' := S_add.zero_mem
            add_mem' := fun ha hb ↦ S_add.add_mem ha hb
            neg_mem' := fun ha ↦ S_add.neg_mem ha
            mul_mem' := fun {a b} _ hb ↦
              AddSubgroup.iSup_induction (fun e ↦ (idealToSubring (I e)).toAddSubgroup) hb
                (C := fun z ↦ a * z ∈ S_add)
                (fun e y hy ↦ AddSubgroup.mem_iSup_of_mem e ((I e).mul_mem_left a y hy))
                (by rw [mul_zero]; exact S_add.zero_mem)
                (fun u v ihu ihv ↦ by rw [_root_.mul_add]; exact S_add.add_mem ihu ihv) }
        have hA_le : A ≤ S_ring := iSup_le fun e y hy ↦ AddSubgroup.mem_iSup_of_mem e hy
        have hx_add : x ∈ S_add := hA_le hx
        exact (AddSubgroup.iSup_induction (fun e ↦ (idealToSubring (I e)).toAddSubgroup) hx_add
          (C := fun z ↦ ∃ (hz : z ∈ A),
            (⟨z, hz⟩ : A) ∈ ⨆ (e : G) (_ : 𝒢.IsIdentity e), (C e).toAddSubgroup)
          (fun e y hy ↦ ⟨hI_le_A e hy, AddSubgroup.mem_iSup_of_mem e.1
            (AddSubgroup.mem_iSup_of_mem e.2 ((hC_e e.1 e.2 ⟨y, hI_le_A e hy⟩).mpr hy))⟩)
          ⟨A.zero_mem, AddSubgroup.zero_mem _⟩
          (fun u v ⟨hu, ihu⟩ ⟨hv, ihv⟩ ↦ ⟨A.add_mem hu hv, AddSubgroup.add_mem _ ihu ihv⟩)).2
      preimage_subset := fun {g h} hgh {a} ha hact ↦ by
        have ha_inv : a.1 ∈ β.carrier (𝒢.inv h) :=
          mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ h
            (hI_le _ a.1 (by simpa only [𝒢.ran_inv] using ha.1))
        have hact1 : β.actVal h a.1 ha_inv ∈ I ⟨𝒢.ran (𝒢.inv g), 𝒢.isIdentity_ran _⟩ := hact.1
        have hact_inv : β.actVal h a.1 ha_inv ∈ β.carrier (𝒢.inv g) :=
          mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g
            (hI_le _ _ (by simpa only [𝒢.ran_inv] using hact1))
        have hpre := β.preimage_subset hgh ha_inv hact_inv
        have hdom_gh : a.1 ∈ I ⟨𝒢.dom (𝒢.mul g h hgh), 𝒢.isIdentity_dom _⟩ := by
          have hdom_eq : (⟨𝒢.ran (𝒢.inv h), 𝒢.isIdentity_ran _⟩ : 𝒢.identities) =
              ⟨𝒢.dom (𝒢.mul g h hgh), 𝒢.isIdentity_dom _⟩ :=
            Subtype.ext ((𝒢.ran_inv h).trans (𝒢.dom_mul hgh).symm)
          rw [← hdom_eq]
          exact ha.1
        have hran_inv : a.1 ∈ I ⟨𝒢.ran (𝒢.inv (𝒢.mul g h hgh)), 𝒢.isIdentity_ran _⟩ := by
          simpa only [𝒢.ran_inv] using hdom_gh
        set ya := β.actVal (𝒢.mul g h hgh) a.1 hpre
        have hya_dom : ya ∈ I ⟨𝒢.dom (𝒢.inv (𝒢.mul g h hgh)), 𝒢.isIdentity_dom _⟩ := by
          obtain ⟨_, ya', hya', hya'_eq⟩ := hact
          have hc := β.act_comp hgh ha_inv hact_inv hpre
          have hya'_g : ya' ∈ β.carrier g := by
            rw [hβ g]
            exact hI_le _ ya' (by simpa only [𝒢.dom_inv] using hya')
          have hya'_act : β.actVal g (β.actVal h a.1 ha_inv) hact_inv = ya' :=
            (β.actVal_congr hya'_eq.symm hact_inv (β.actVal_mem _ ya' (β.mem_inv_inv hya'_g))).trans
              (β.actVal_actVal_inv g ya' hya'_g)
          have hya_eq_ya' : ya = ya' := hc.symm.trans hya'_act
          have hdom_eq : (⟨𝒢.dom (𝒢.inv g), 𝒢.isIdentity_dom _⟩ : 𝒢.identities) =
              ⟨𝒢.dom (𝒢.inv (𝒢.mul g h hgh)), 𝒢.isIdentity_dom _⟩ :=
            Subtype.ext ((𝒢.dom_inv g).trans ((𝒢.ran_mul hgh).symm.trans
              (𝒢.dom_inv (𝒢.mul g h hgh)).symm))
          rw [hya_eq_ya', ← hdom_eq]
          exact hya'
        refine ⟨hran_inv, ya, hya_dom, ?_⟩
        exact β.actVal_inv_actVal (𝒢.mul g h hgh) a.1 hpre
      act_comp := fun {g h} hgh {a} ha hact hpre ↦ by
        have ha_inv : a.1 ∈ β.carrier (𝒢.inv h) :=
          mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ h
            (hI_le _ a.1 (by simpa only [𝒢.ran_inv] using ha.1))
        have hact1 : β.actVal h a.1 ha_inv ∈ I ⟨𝒢.ran (𝒢.inv g), 𝒢.isIdentity_ran _⟩ := hact.1
        have hact_inv : β.actVal h a.1 ha_inv ∈ β.carrier (𝒢.inv g) :=
          mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g
            (hI_le _ _ (by simpa only [𝒢.ran_inv] using hact1))
        have hpre_inv : a.1 ∈ β.carrier (𝒢.inv (𝒢.mul g h hgh)) :=
          mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ (𝒢.mul g h hgh)
            (hI_le _ a.1 (by simpa only [𝒢.ran_inv] using hpre.1))
        exact Subtype.ext (β.act_comp hgh ha_inv hact_inv hpre_inv)
      carrier_mono := hC_mono
      act_mono := fun {g h} hgh {a} ha hah ↦
        Subtype.ext (β.actVal_eq_of_le hOG hgh a.1 _ _) }

/-- Two-sided ideal $I \cap B_e$ of $B$ for $e \in \mathcal{G}_0$ and $I \triangleleft B$. -/
def idealInfCarrier {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G] {B : Type v}
    [NonUnitalRing B] (β : PartialOrderedAction 𝒢 B) (I : TwoSidedIdeal B) (e : 𝒢.identities) :
    TwoSidedIdeal B :=
  TwoSidedIdeal.mk' {b : B | b ∈ I ∧ b ∈ β.carrier e.1}
    ⟨I.zero_mem, (β.carrier e.1).zero_mem⟩
    (fun ha hb ↦ ⟨I.add_mem ha.1 hb.1, (β.carrier e.1).add_mem ha.2 hb.2⟩)
    (fun ha ↦ ⟨I.neg_mem ha.1, (β.carrier e.1).neg_mem ha.2⟩)
    (fun {r b} hb ↦
      ⟨I.mul_mem_left r b hb.1, by
        have h2 := hb.2
        rw [← 𝒢.ran_eq_of_isIdentity e.2] at h2 ⊢
        exact (β.ran_ideal e.1 h2).1⟩)
    (fun {b r} hb ↦
      ⟨I.mul_mem_right b r hb.1, by
        have h2 := hb.2
        rw [← 𝒢.ran_eq_of_isIdentity e.2] at h2 ⊢
        exact (β.ran_ideal e.1 h2).2⟩)

@[simp] lemma mem_idealInfCarrier {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
    {B : Type v} [NonUnitalRing B] (β : PartialOrderedAction 𝒢 B) (I : TwoSidedIdeal B)
    (e : 𝒢.identities) (b : B) :
    b ∈ idealInfCarrier β I e ↔ b ∈ I ∧ b ∈ β.carrier e.1 := by
  change b - 0 ∈ I ∧ b - 0 ∈ β.carrier e.1 ↔ _
  rw [sub_zero]

/-- Whenever `B` has local units (for instance when $\beta$ is preunital), the ambient subring
$\sum_{e \in \mathcal{G}_0} (I \cap B_e)$ coincides with the full ideal $I \triangleleft B$. -/
theorem iSup_idealInfCarrier_eq_of_hasLocalUnits {G : Type u} {𝒢 : PartialGroupoid G}
    [PartialOrder G] {B : Type v} [NonUnitalRing B] (β : PartialOrderedAction 𝒢 B)
    (hloc : PartialGroupoidAction.HasLocalUnits B) (I : TwoSidedIdeal B) :
    (⨆ e : 𝒢.identities, idealToSubring (idealInfCarrier β I e)) = idealToSubring I := by
  apply le_antisymm
  · exact iSup_le fun e x hx ↦ ((mem_idealInfCarrier β I e x).mp hx).1
  · intro a ha
    obtain ⟨E, hE, hcov⟩ := hloc
    obtain ⟨u, huE, hua⟩ := hcov a
    have hu_top : u ∈ ⨆ (e : G) (_ : 𝒢.IsIdentity e), (β.carrier e).toAddSubgroup := by
      rw [β.iSup_identities]; trivial
    have hmul_mem : ∀ z ∈ ⨆ (e : G) (_ : 𝒢.IsIdentity e), (β.carrier e).toAddSubgroup,
        z * a ∈ (⨆ e : 𝒢.identities, idealToSubring (idealInfCarrier β I e)) := fun z hz ↦
      AddSubgroup.iSup_induction (fun e : G ↦ ⨆ (_ : 𝒢.IsIdentity e), (β.carrier e).toAddSubgroup)
        hz (C := fun w ↦ w * a ∈ ⨆ e : 𝒢.identities, idealToSubring (idealInfCarrier β I e))
        (fun e w hw ↦ AddSubgroup.iSup_induction
          (fun _ : 𝒢.IsIdentity e ↦ (β.carrier e).toAddSubgroup) hw
          (C := fun y ↦ y * a ∈ ⨆ e : 𝒢.identities, idealToSubring (idealInfCarrier β I e))
          (fun he y hy ↦ by
            refine le_iSup (fun e' : 𝒢.identities ↦ idealToSubring (idealInfCarrier β I e'))
              ⟨e, he⟩ ((mem_idealInfCarrier β I ⟨e, he⟩ (y * a)).mpr ⟨I.mul_mem_left y a ha, ?_⟩)
            have hy' : y ∈ β.carrier (𝒢.ran e) := by rwa [𝒢.ran_eq_of_isIdentity he]
            have hya := (β.ran_ideal e (x := a) hy').2
            rwa [𝒢.ran_eq_of_isIdentity he] at hya)
          (by rw [zero_mul]; exact NonUnitalSubring.zero_mem _)
          (fun x₁ x₂ ih₁ ih₂ ↦ by
            rw [_root_.add_mul]; exact NonUnitalSubring.add_mem _ ih₁ ih₂))
        (by rw [zero_mul]; exact NonUnitalSubring.zero_mem _)
        (fun x₁ x₂ ih₁ ih₂ ↦ by
          rw [_root_.add_mul]; exact NonUnitalSubring.add_mem _ ih₁ ih₂)
    simpa only [hua] using hmul_mem u hu_top

/-- Standard restriction of an ordered global action $\beta$ to a two-sided ideal
$I \triangleleft B$: $A_e = I \cap B_e$ and $A_g = A_{r(g)} \cap \beta_g(A_{d(g)})$. -/
noncomputable def standardRestriction {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
    (hOG : 𝒢.IsOrderedGroupoid) {B : Type v} [NonUnitalRing B]
    (β : PartialOrderedAction 𝒢 B) (hβ : β.IsGlobal) (I : TwoSidedIdeal B) :
    PartialOrderedAction 𝒢
      ↥(⨆ e : 𝒢.identities, idealToSubring (idealInfCarrier β I e)) :=
  generalRestriction hOG β hβ (idealInfCarrier β I)
    (fun e x hb ↦ ((mem_idealInfCarrier β I e x).mp hb).2)
    (fun e f hef x hb ↦ (mem_idealInfCarrier β I f x).mpr
      ⟨((mem_idealInfCarrier β I e x).mp hb).1,
       β.carrier_mono hef ((mem_idealInfCarrier β I e x).mp hb).2⟩)

lemma mem_standardRestriction_carrier {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
    (hOG : 𝒢.IsOrderedGroupoid) {B : Type v} [NonUnitalRing B]
    (β : PartialOrderedAction 𝒢 B) (hβ : β.IsGlobal) (I : TwoSidedIdeal B)
    (g : G) (x : ↥(⨆ e : 𝒢.identities, idealToSubring (idealInfCarrier β I e))) :
    x ∈ (standardRestriction hOG β hβ I).carrier g ↔
      (x.1 ∈ I ∧ x.1 ∈ β.carrier (𝒢.ran g)) ∧
      ∃ (y : B) (hy : y ∈ I ∧ y ∈ β.carrier (𝒢.dom g)),
        β.actVal g y (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g hy.2) = x.1 := by
  unfold standardRestriction generalRestriction
  simp only [NonUnitalSubring.mem_mk, mem_idealInfCarrier]
  exact ⟨fun ⟨h1, y, hy, hyeq⟩ ↦ ⟨h1, y, hy, (β.actVal_congr rfl _ _).trans hyeq⟩,
    fun ⟨h1, y, hy, hyeq⟩ ↦ ⟨h1, y, hy, (β.actVal_congr rfl _ _).trans hyeq⟩⟩

lemma standardRestriction_actVal_val {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
    (hOG : 𝒢.IsOrderedGroupoid) {B : Type v} [NonUnitalRing B]
    (β : PartialOrderedAction 𝒢 B) (hβ : β.IsGlobal) (I : TwoSidedIdeal B)
    (g : G) (x : ↥(⨆ e : 𝒢.identities, idealToSubring (idealInfCarrier β I e)))
    (hx : x ∈ (standardRestriction hOG β hβ I).carrier (𝒢.inv g)) :
    ((standardRestriction hOG β hβ I).actVal g x hx).1 =
      β.actVal g x.1
        (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g
          (by
            have h1 := ((mem_standardRestriction_carrier hOG β hβ I (𝒢.inv g) x).mp hx).1.2
            rwa [𝒢.ran_inv] at h1)) := by
  rw [PartialGroupoidAction.actVal_def]
  unfold standardRestriction generalRestriction
  exact β.actVal_congr rfl _ _

/-- Every standard restriction of an ordered global action is a strong P.O. action
($A_{(e \mid g)} = A_e \cap A_g$ for all $g \in \mathcal{G}$ and $e \le r(g)$). -/
theorem isStrong_standardRestriction {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
    (hOG : 𝒢.IsOrderedGroupoid) {B : Type v} [NonUnitalRing B]
    (β : PartialOrderedAction 𝒢 B) (hβ : β.IsGlobal) (I : TwoSidedIdeal B) :
    (standardRestriction hOG β hβ I).IsStrong hOG := by
  intro g e he hle
  apply le_antisymm
  · refine le_inf ?_
      ((standardRestriction hOG β hβ I).carrier_mono (hOG.corestrict_le g e he hle))
    have hr : 𝒢.ran (hOG.corestrict g e he hle) = e := hOG.ran_corestrict g e he hle
    calc
      (standardRestriction hOG β hβ I).carrier (hOG.corestrict g e he hle) ≤
          (standardRestriction hOG β hβ I).carrier (𝒢.ran (hOG.corestrict g e he hle)) :=
        (standardRestriction hOG β hβ I).le_ran _
      _ = (standardRestriction hOG β hβ I).carrier e := by rw [hr]
  · intro x hx
    unfold standardRestriction generalRestriction at hx ⊢
    obtain ⟨hxe, hxg⟩ := hx
    have hxg1 := (mem_idealInfCarrier β I ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ x.1).mp hxg.1
    have hx_I : x.1 ∈ I := hxg1.1
    have hx_e : x.1 ∈ β.carrier e := by
      have her : (⟨𝒢.ran e, 𝒢.isIdentity_ran e⟩ : 𝒢.identities) = ⟨e, he⟩ :=
        Subtype.ext (𝒢.ran_eq_of_isIdentity he)
      have hxe1 : x.1 ∈ idealInfCarrier β I ⟨𝒢.ran e, 𝒢.isIdentity_ran e⟩ := hxe.1
      rw [her] at hxe1
      exact ((mem_idealInfCarrier β I ⟨e, he⟩ x.1).mp hxe1).2
    have hx_eg_ran : x.1 ∈ idealInfCarrier β I
        ⟨𝒢.ran (hOG.corestrict g e he hle), 𝒢.isIdentity_ran _⟩ := by
      have her : (⟨𝒢.ran (hOG.corestrict g e he hle), 𝒢.isIdentity_ran _⟩ : 𝒢.identities) =
          ⟨e, he⟩ := Subtype.ext (hOG.ran_corestrict g e he hle)
      rw [her]
      exact (mem_idealInfCarrier β I ⟨e, he⟩ x.1).mpr ⟨hx_I, hx_e⟩
    have hxg2 : ∃ (y : B) (hy : y ∈ idealInfCarrier β I ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩),
        β.actVal g y (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g
          ((mem_idealInfCarrier β I _ y).mp hy).2) = x.1 := hxg.2
    obtain ⟨y, hy_dom, hy_eq⟩ := hxg2
    set eg := hOG.corestrict g e he hle
    have hy_dom' := (mem_idealInfCarrier β I ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ y).mp hy_dom
    have hx_g : x.1 ∈ β.carrier g := by rw [hβ g]; exact hxg1.2
    let hy_m : y ∈ β.carrier (𝒢.inv g) :=
      mem_inv_of_mem_dom_id β.toPartialGroupoidAction hβ g hy_dom'.2
    have hy_eq' : β.actVal g y hy_m = x.1 := hy_eq
    have hy_inv_eq : y = β.actVal (𝒢.inv g) x.1 (β.mem_inv_inv hx_g) :=
      (β.actVal_inv_actVal g y hy_m).symm.trans
        (β.actVal_congr hy_eq' (β.mem_inv_inv (β.actVal_mem g y hy_m)) (β.mem_inv_inv hx_g))
    have hx_eg : x.1 ∈ β.carrier eg := by rw [hβ eg, hOG.ran_corestrict]; exact hx_e
    have hy_dom_eg : y ∈ β.carrier (𝒢.dom eg) := by
      have hinv_le : 𝒢.inv eg ≤ 𝒢.inv g := hOG.inv_mono (hOG.corestrict_le g e he hle)
      have hy_eg_inv : β.actVal (𝒢.inv eg) x.1 (β.mem_inv_inv hx_eg) = y := by
        rw [hy_inv_eq]
        exact β.actVal_eq_of_le hOG hinv_le x.1 _ _
      rw [← hy_eg_inv, ← 𝒢.ran_inv]
      exact β.le_ran (𝒢.inv eg) (β.actVal_mem (𝒢.inv eg) x.1 (β.mem_inv_inv hx_eg))
    have hy_dom_eg_pair : y ∈ idealInfCarrier β I ⟨𝒢.dom eg, 𝒢.isIdentity_dom eg⟩ :=
      (mem_idealInfCarrier β I ⟨𝒢.dom eg, 𝒢.isIdentity_dom eg⟩ y).mpr ⟨hy_dom'.1, hy_dom_eg⟩
    refine ⟨hx_eg_ran, y, hy_dom_eg_pair, ?_⟩
    have heg_le : eg ≤ g := hOG.corestrict_le g e he hle
    exact (β.actVal_eq_of_le hOG heg_le y _ _).trans hy_eq

end Restrictions

/-! ### Ordered Globalization -/

/-- An ordered global action $\beta = (B_g, \beta_g)_{g \in \mathcal{G}}$ of an ordered groupoid
$\mathcal{G}$ on a ring $B$ is a *globalization* of a P.O. action
$\alpha = (A_g, \alpha_g)_{g \in \mathcal{G}}$ on $A$ if there exist injective ring homomorphisms
$\varphi_e : A_e \to B_e$ ($e \in \mathcal{G}_0$) satisfying the ideal, intersection,
equivariance, and additive generation axioms. -/
structure IsGlobalization {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
    (_hOG : 𝒢.IsOrderedGroupoid) {A : Type v} [NonUnitalRing A]
    (α : PartialOrderedAction 𝒢 A) (B : Type w) [NonUnitalRing B]
    (β : PartialOrderedAction 𝒢 B) where
  /-- $\beta$ is a global action ($B_g = B_{r(g)}$). -/
  isGlobal : β.IsGlobal
  /-- Ring embeddings $\varphi_e : A_e \to B_e$ for each $e \in \mathcal{G}_0$. -/
  emb : ∀ e : 𝒢.identities, α.carrier e.1 →ₙ+* β.carrier e.1
  /-- Injectivity of $\varphi_e$ for every $e \in \mathcal{G}_0$. -/
  emb_injective : ∀ e : 𝒢.identities, Function.Injective (emb e)
  /-- $\varphi_e(A_e)$ is a two-sided ideal of $B_e$. -/
  emb_ideal : ∀ (e : 𝒢.identities) (b : β.carrier e.1) (a : α.carrier e.1),
    (b * emb e a ∈ Set.range (emb e)) ∧ (emb e a * b ∈ Set.range (emb e))
  /-- Intersection recovery $\varphi_{r(g)}(A_g) = \varphi_{r(g)}(A_{r(g)}) \cap
  \beta_g(\varphi_{d(g)}(A_{d(g)}))$. -/
  emb_carrier : ∀ g : G,
    Set.image (emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩) {a : α.carrier (𝒢.ran g) | a.1 ∈ α.carrier g} =
      Set.range (emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩) ∩
        {b : β.carrier (𝒢.ran g) | ∃ d : α.carrier (𝒢.dom g),
          β.actVal g (emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).1
            (mem_inv_of_mem_dom_id β.toPartialGroupoidAction isGlobal g
              (emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).2) = b.1}
  /-- Equivariance $\beta_g(\varphi_{d(g)}(a)) = \varphi_{r(g)}(\alpha_g(a))$ on $A_{g^{-1}}$. -/
  emb_equivariant : ∀ (g : G) (a : A) (ha : a ∈ α.carrier (𝒢.inv g)),
    β.actVal g (emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ ⟨a, α.le_dom g ha⟩).1
      (mem_inv_of_mem_dom_id β.toPartialGroupoidAction isGlobal g
        (emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ ⟨a, α.le_dom g ha⟩).2) =
      (emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩
        ⟨α.actVal g a ha, α.le_ran g (α.actVal_mem g a ha)⟩).1
  /-- Additive generation $B_g = \sum_{r(h) \le r(g)} \beta_h(\varphi_{d(h)}(A_{d(h)}))$. -/
  span_eq : ∀ g : G,
    (β.carrier g).toAddSubgroup = AddSubgroup.closure
      {b : B | ∃ (h : G) (_ : 𝒢.ran h ≤ 𝒢.ran g) (d : α.carrier (𝒢.dom h)),
        b = β.actVal h (emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction isGlobal h
            (emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).2)}

/-- Subring closure formulation implied by `IsGlobalization.span_eq`. -/
lemma IsGlobalization.carrier_eq_closure {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
    {hOG : 𝒢.IsOrderedGroupoid} {A : Type v} [NonUnitalRing A]
    {α : PartialOrderedAction 𝒢 A} {B : Type w} [NonUnitalRing B]
    {β : PartialOrderedAction 𝒢 B} (hglob : IsGlobalization hOG α B β) (g : G) :
    β.carrier g = NonUnitalSubring.closure
      {b : B | ∃ (h : G) (_ : 𝒢.ran h ≤ 𝒢.ran g) (d : α.carrier (𝒢.dom h)),
        b = β.actVal h (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal h
            (hglob.emb ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).2)} := by
  apply le_antisymm
  · intro x hx
    have hx_add : x ∈ (β.carrier g).toAddSubgroup := hx
    clear hx
    rw [hglob.span_eq g] at hx_add
    induction hx_add using AddSubgroup.closure_induction with
    | mem b hb => exact NonUnitalSubring.subset_closure hb
    | zero => exact NonUnitalSubring.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => exact NonUnitalSubring.add_mem _ ih₁ ih₂
    | neg _ _ ih => exact NonUnitalSubring.neg_mem _ ih
  · refine NonUnitalSubring.closure_le.mpr fun b hb ↦ ?_
    have hb_add : b ∈ AddSubgroup.closure _ := AddSubgroup.subset_closure hb
    rwa [← hglob.span_eq g] at hb_add

/-! ### Necessary Condition for Globalization -/

/-- If a preunital partial ordered action $\alpha$ of an ordered groupoid $\mathcal{G}$ on a ring
$A$ admits a globalization, then $\alpha$ is unital. -/
theorem isUnital_of_isGlobalization {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
    (hOG : 𝒢.IsOrderedGroupoid) {A : Type v} [NonUnitalRing A]
    {α : PartialOrderedAction 𝒢 A} (hp : α.IsPreunital)
    {B : Type w} [NonUnitalRing B] {β : PartialOrderedAction 𝒢 B}
    (hglob : IsGlobalization hOG α B β) : α.IsUnital := by
  intro g
  set er : 𝒢.identities := ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩
  set ed : 𝒢.identities := ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩
  obtain ⟨ur, hur⟩ := hp er.1 er.2
  obtain ⟨ud, hud⟩ := hp ed.1 ed.2
  have hprod_mem : hglob.emb er ⟨ur, hur.1⟩ *
      ⟨β.actVal g (hglob.emb ed ⟨ud, hud.1⟩).1
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
            (hglob.emb ed ⟨ud, hud.1⟩).2),
        by
          have hm := β.actVal_mem g (hglob.emb ed ⟨ud, hud.1⟩).1
            (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
              (hglob.emb ed ⟨ud, hud.1⟩).2)
          rwa [hglob.isGlobal g] at hm⟩ ∈
      Set.range (hglob.emb er) ∩
        {b : β.carrier (𝒢.ran g) | ∃ d : α.carrier (𝒢.dom g),
          β.actVal g (hglob.emb ed d).1
            (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
              (hglob.emb ed d).2) = b.1} := by
    refine ⟨(hglob.emb_ideal er _ ⟨ur, hur.1⟩).2, ?_⟩
    have hur_g : (hglob.emb er ⟨ur, hur.1⟩).1 ∈ β.carrier g := by
      rw [hglob.isGlobal g]; exact (hglob.emb er ⟨ur, hur.1⟩).2
    have hdom_ideal := hglob.emb_ideal ed
      ⟨β.actVal (𝒢.inv g) (hglob.emb er ⟨ur, hur.1⟩).1 (β.mem_inv_inv hur_g),
        by
          have hm := β.actVal_mem (𝒢.inv g) (hglob.emb er ⟨ur, hur.1⟩).1 (β.mem_inv_inv hur_g)
          rwa [hglob.isGlobal (𝒢.inv g), 𝒢.ran_inv] at hm⟩
      ⟨ud, hud.1⟩
    obtain ⟨d', hd'⟩ := hdom_ideal.1
    refine ⟨d', ?_⟩
    have hact := congrArg (fun z : β.carrier (𝒢.dom g) ↦
      β.actVal g z.1 (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g z.2))
      hd'.symm
    change β.actVal g
        ((β.actVal (𝒢.inv g) (hglob.emb er ⟨ur, hur.1⟩).1 _) * (hglob.emb ed ⟨ud, hud.1⟩).1)
        _ = β.actVal g (hglob.emb ed d').1 _ at hact
    rw [β.actVal_mul g (β.actVal_mem _ _ _)
      (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g (hglob.emb ed _).2),
      β.actVal_actVal_inv g (hglob.emb er ⟨ur, hur.1⟩).1 hur_g] at hact
    exact hact.symm
  rw [← hglob.emb_carrier g] at hprod_mem
  obtain ⟨⟨u_g, hu_g_ran⟩, hu_g_mem, hu_g_eq⟩ := hprod_mem
  have hmul_l : ∀ {a : A}, a ∈ α.carrier g → u_g * a = a := by
    intro a ha
    have hinj := hglob.emb_injective er
    have ha_img : hglob.emb er ⟨a, α.le_ran g ha⟩ ∈
        Set.image (hglob.emb er) {x : α.carrier (𝒢.ran g) | x.1 ∈ α.carrier g} :=
      ⟨⟨a, α.le_ran g ha⟩, ha, rfl⟩
    rw [hglob.emb_carrier g] at ha_img
    obtain ⟨_, hb2⟩ := ha_img
    obtain ⟨d, hd⟩ := hb2
    have hsub : hglob.emb er ⟨u_g * a, (α.carrier (𝒢.ran g)).mul_mem hu_g_ran (α.le_ran g ha)⟩ =
        hglob.emb er ⟨a, α.le_ran g ha⟩ := by
      have hm : hglob.emb er ⟨u_g * a, (α.carrier (𝒢.ran g)).mul_mem hu_g_ran (α.le_ran g ha)⟩ =
          hglob.emb er ⟨u_g, hu_g_ran⟩ * hglob.emb er ⟨a, α.le_ran g ha⟩ :=
        map_mul (hglob.emb er) ⟨u_g, hu_g_ran⟩ ⟨a, α.le_ran g ha⟩
      rw [hm, hu_g_eq]
      apply Subtype.ext
      change (hglob.emb er ⟨ur, hur.1⟩).1 *
        β.actVal g (hglob.emb ed ⟨ud, hud.1⟩).1 _ *
        (hglob.emb er ⟨a, α.le_ran g ha⟩).1 = (hglob.emb er ⟨a, α.le_ran g ha⟩).1
      rw [← hd, _root_.mul_assoc, ← β.actVal_mul g
        (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g (hglob.emb ed _).2)
        (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g (hglob.emb ed _).2)]
      have hud_mul : hglob.emb ed ⟨ud, hud.1⟩ * hglob.emb ed d = hglob.emb ed d := by
        rw [← map_mul (hglob.emb ed)]; congr 1; exact Subtype.ext ((hud.2 d.1 d.2).1)
      have hud_val : (hglob.emb ed ⟨ud, hud.1⟩).1 * (hglob.emb ed d).1 = (hglob.emb ed d).1 :=
        congrArg Subtype.val hud_mul
      rw [β.actVal_congr hud_val _
        (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g (hglob.emb ed d).2), hd]
      have hur_mul : hglob.emb er ⟨ur, hur.1⟩ * hglob.emb er ⟨a, α.le_ran g ha⟩ =
          hglob.emb er ⟨a, α.le_ran g ha⟩ := by
        rw [← map_mul (hglob.emb er)]; congr 1
        exact Subtype.ext ((hur.2 a (α.le_ran g ha)).1)
      exact congrArg Subtype.val hur_mul
    exact congrArg Subtype.val (hinj hsub)
  have hmul_r : ∀ {a : A}, a ∈ α.carrier g → a * u_g = a := by
    intro a ha
    have hinj := hglob.emb_injective er
    have ha_img : hglob.emb er ⟨a, α.le_ran g ha⟩ ∈
        Set.image (hglob.emb er) {x : α.carrier (𝒢.ran g) | x.1 ∈ α.carrier g} :=
      ⟨⟨a, α.le_ran g ha⟩, ha, rfl⟩
    rw [hglob.emb_carrier g] at ha_img
    obtain ⟨_, hb2⟩ := ha_img
    obtain ⟨d, hd⟩ := hb2
    have hsub : hglob.emb er ⟨a * u_g, (α.carrier (𝒢.ran g)).mul_mem (α.le_ran g ha) hu_g_ran⟩ =
        hglob.emb er ⟨a, α.le_ran g ha⟩ := by
      have hm : hglob.emb er ⟨a * u_g, (α.carrier (𝒢.ran g)).mul_mem (α.le_ran g ha) hu_g_ran⟩ =
          hglob.emb er ⟨a, α.le_ran g ha⟩ * hglob.emb er ⟨u_g, hu_g_ran⟩ :=
        map_mul (hglob.emb er) ⟨a, α.le_ran g ha⟩ ⟨u_g, hu_g_ran⟩
      rw [hm, hu_g_eq]
      apply Subtype.ext
      change (hglob.emb er ⟨a, α.le_ran g ha⟩).1 *
        ((hglob.emb er ⟨ur, hur.1⟩).1 * β.actVal g (hglob.emb ed ⟨ud, hud.1⟩).1 _) =
        (hglob.emb er ⟨a, α.le_ran g ha⟩).1
      have hur_mul : hglob.emb er ⟨a, α.le_ran g ha⟩ * hglob.emb er ⟨ur, hur.1⟩ =
          hglob.emb er ⟨a, α.le_ran g ha⟩ := by
        rw [← map_mul (hglob.emb er)]; congr 1
        exact Subtype.ext ((hur.2 a (α.le_ran g ha)).2)
      have hur_val : (hglob.emb er ⟨a, α.le_ran g ha⟩).1 * (hglob.emb er ⟨ur, hur.1⟩).1 =
          (hglob.emb er ⟨a, α.le_ran g ha⟩).1 := congrArg Subtype.val hur_mul
      rw [← _root_.mul_assoc, hur_val, ← hd,
        ← β.actVal_mul g
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g (hglob.emb ed _).2)
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g (hglob.emb ed _).2)]
      have hud_mul : hglob.emb ed d * hglob.emb ed ⟨ud, hud.1⟩ = hglob.emb ed d := by
        rw [← map_mul (hglob.emb ed)]; congr 1; exact Subtype.ext ((hud.2 d.1 d.2).2)
      have hud_val : (hglob.emb ed d).1 * (hglob.emb ed ⟨ud, hud.1⟩).1 = (hglob.emb ed d).1 :=
        congrArg Subtype.val hud_mul
      rw [β.actVal_congr hud_val _
        (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g (hglob.emb ed d).2), hd]
    exact congrArg Subtype.val (hinj hsub)
  refine ⟨u_g, hu_g_mem, fun a ha ↦ ⟨hmul_l ha, hmul_r ha⟩⟩

end Papers.arxiv_2402_16758
