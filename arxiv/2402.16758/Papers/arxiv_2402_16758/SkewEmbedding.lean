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

public import Papers.arxiv_2402_16758.SkewRing
public import Papers.arxiv_2402_16758.Globalization

/-!
# Skew Ordered Groupoid Ring Homomorphisms and Corner Ideal Identities

Formalizes the canonical non-unital ring homomorphisms induced by an ordered globalization and the
valid corner and fullness identities from Subsection 5.1 of Lautenschlaeger and Tamusiunas
(`arXiv:2402.16758`, lines 680–703):
- `embSkew` ($A \ltimes_\alpha \mathcal{G} \to B \ltimes_\beta \mathcal{G}$), `embSkewOrdered`
  ($R = A \ltimes_\alpha^o \mathcal{G} \to T = B \ltimes_\beta^o \mathcal{G}$), and the embedded
  idempotent $e_R = \psi(1_R) \in T$ (`embeddedOneR`) when $\mathcal{G}_0$ is finite.
- Left ideal identity
  $T e_R = \sum_{g \in \mathcal{G}} \overline{\beta_g(\varphi_{d(g)}(A_{d(g)})) \delta_g}$
  (`skewMorita_left_ideal`), right ideal identity
  $e_R T = \sum_{g \in \mathcal{G}} \overline{\varphi_{r(g)}(A_{r(g)}) \delta_g}$
  (`skewMorita_right_ideal`), surjectivity of `embSkewOrdered` onto the corner $e_R T e_R$
  (`embSkewOrdered_range_eq_corner`), fullness $T e_R T = T$ (`skewMorita_full_ideal`), and
  idempotency $T^2 = T$ (`isIdempotentRing_skewOrderedGlobal`).

## Main declarations
- `Papers.arxiv_2402_16758.embSkew`, `Papers.arxiv_2402_16758.embSkewOrdered`,
  `Papers.arxiv_2402_16758.embeddedOneR`
- `Papers.arxiv_2402_16758.skewMorita_left_ideal`,
  `Papers.arxiv_2402_16758.skewMorita_right_ideal`,
  `Papers.arxiv_2402_16758.embSkewOrdered_range_eq_corner`,
  `Papers.arxiv_2402_16758.skewMorita_full_ideal`,
  `Papers.arxiv_2402_16758.isIdempotentRing_skewOrderedGlobal`

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Subsection 5.1 (line 682): `embSkew`, `embSkewOrdered`, `embeddedOneR`.
  - Subsection 5.1, Proposition 5.1 (`\label{propmorita}`, lines 684–702), items (i), (ii), (iv)
    and surjectivity onto $e_R T e_R$: `skewMorita_left_ideal`, `skewMorita_right_ideal`,
    `embSkewOrdered_range_eq_corner`, `skewMorita_full_ideal`, `isIdempotentRing_skewOrderedGlobal`.

## Formalization Notes
- Proposition 5.1(iii) (`main.tex:691`, $1_R T 1_R = R$, i.e. injectivity of `embSkewOrdered`)
  and Theorem 5.2 (`main.tex:716–718`) do not hold in general; see `SkewMorita.lean` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid

universe u v w

/-! ### 1. Canonical Skew Ring Homomorphisms and Embedded Unit -/

section SkewEmbedding

variable {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
  {hOG : 𝒢.IsOrderedGroupoid} {A : Type v} [NonUnitalRing A]
  {α : PartialOrderedAction 𝒢 A} {B : Type w} [NonUnitalRing B]
  {β : PartialOrderedAction 𝒢 B}

/-- Image of $a \in A_g \subseteq A_{r(g)}$ inside $B_{r(g)} = B_g$ under $\varphi_{r(g)}$. -/
noncomputable def embVal (hglob : IsGlobalization hOG α B β) (g : G) (a : A)
    (ha : a ∈ α.carrier g) : B :=
  (hglob.emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ ⟨a, α.le_ran g ha⟩).1

lemma embVal_mem (hglob : IsGlobalization hOG α B β) (g : G) (a : A)
    (ha : a ∈ α.carrier g) : embVal hglob g a ha ∈ β.carrier g := by
  rw [hglob.isGlobal g]
  exact (hglob.emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ ⟨a, α.le_ran g ha⟩).2

private lemma embVal_zero (hglob : IsGlobalization hOG α B β) (g : G) :
    embVal hglob g 0 (α.carrier g).zero_mem = 0 := by
  simp only [embVal]
  exact congrArg Subtype.val (map_zero (hglob.emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩))

private lemma embVal_add (hglob : IsGlobalization hOG α B β) (g : G) {a b : A}
    (ha : a ∈ α.carrier g) (hb : b ∈ α.carrier g) :
    embVal hglob g (a + b) ((α.carrier g).add_mem ha hb) =
      embVal hglob g a ha + embVal hglob g b hb := by
  simp only [embVal]
  exact congrArg Subtype.val
    (map_add (hglob.emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩) ⟨a, α.le_ran g ha⟩ ⟨b, α.le_ran g hb⟩)

private lemma emb_val_congr' (hglob : IsGlobalization hOG α B β)
    {e₁ e₂ : 𝒢.identities} (he : e₁ = e₂)
    {a₁ : α.carrier e₁.1} {a₂ : α.carrier e₂.1} (ha : a₁.1 = a₂.1) :
    (hglob.emb e₁ a₁).1 = (hglob.emb e₂ a₂).1 := by
  rcases e₁ with ⟨x₁, hx₁⟩
  rcases e₂ with ⟨x₂, hx₂⟩
  have hx : x₁ = x₂ := congrArg Subtype.val he
  subst hx
  have ha_sub : a₁ = a₂ := Subtype.ext ha
  subst ha_sub
  rfl

private lemma embVal_actVal_inv (hglob : IsGlobalization hOG α B β) (g : G) {a : A}
    (ha : a ∈ α.carrier g) :
    embVal hglob (𝒢.inv g) (α.actVal (𝒢.inv g) a (α.mem_inv_inv ha))
        (α.actVal_mem (𝒢.inv g) a (α.mem_inv_inv ha)) =
      β.actVal (𝒢.inv g) (embVal hglob g a ha)
        (β.mem_inv_inv (embVal_mem hglob g a ha)) := by
  have heq := hglob.emb_equivariant (𝒢.inv g) a (α.mem_inv_inv ha)
  have h1 : (hglob.emb ⟨𝒢.dom (𝒢.inv g), 𝒢.isIdentity_dom (𝒢.inv g)⟩
        ⟨a, α.le_dom (𝒢.inv g) (α.mem_inv_inv ha)⟩).1 = embVal hglob g a ha :=
    emb_val_congr' hglob (Subtype.ext (𝒢.dom_inv g)) rfl
  exact heq.symm.trans (β.actVal_congr h1 _ _)

private noncomputable def embSkewAddHom (hglob : IsGlobalization hOG α B β) :
    PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction →+
      PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction := by
  classical
  exact DFinsupp.sumAddHom fun g ↦
    { toFun := fun a ↦
        PartialSkewGroupoidRing.single g (embVal hglob g a.1 a.2) (embVal_mem hglob g a.1 a.2)
      map_zero' :=
        (PartialSkewGroupoidRing.single_congr (embVal_zero hglob g) _
          (β.carrier g).zero_mem).trans (PartialSkewGroupoidRing.single_zero g)
      map_add' := fun a b ↦
        (PartialSkewGroupoidRing.single_congr (embVal_add hglob g a.2 b.2) _
          ((β.carrier g).add_mem (embVal_mem hglob g a.1 a.2)
            (embVal_mem hglob g b.1 b.2))).trans
          (PartialSkewGroupoidRing.single_add g _ _) }

private lemma embSkewAddHom_single (hglob : IsGlobalization hOG α B β)
    (g : G) (a : A) (ha : a ∈ α.carrier g) :
    embSkewAddHom hglob (PartialSkewGroupoidRing.single g a ha) =
      PartialSkewGroupoidRing.single g (embVal hglob g a ha) (embVal_mem hglob g a ha) := by
  rw [PartialSkewGroupoidRing.single_eq_dfinsupp]
  unfold embSkewAddHom
  simp only [DFinsupp.sumAddHom_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]

/-- Canonical non-unital ring homomorphism $A \ltimes_\alpha \mathcal{G} \to
B \ltimes_\beta \mathcal{G}$ sending $a \delta_g \mapsto \varphi_{r(g)}(a) \delta_g$. -/
noncomputable def embSkew (hglob : IsGlobalization hOG α B β) (huα : α.IsUnital) :
    @NonUnitalRingHom (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction)
      (PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction)
      (PartialSkewGroupoidRing.nonUnitalRingOfIsUnital
        (α := α.toPartialGroupoidAction) huα).toNonUnitalNonAssocSemiring
      (PartialSkewGroupoidRing.nonUnitalRingOfIsGlobal
        (α := β.toPartialGroupoidAction) hglob.isGlobal).toNonUnitalNonAssocSemiring where
  toFun := embSkewAddHom hglob
  map_zero' := map_zero (embSkewAddHom hglob)
  map_add' := map_add (embSkewAddHom hglob)
  map_mul' x y := by
    classical
    induction x using DFinsupp.induction generalizing y with
    | h0 =>
      rw [PartialSkewGroupoidRing.zero_mul_left, map_zero, PartialSkewGroupoidRing.zero_mul_left]
    | ha g a x' _ _ ihx =>
      rw [PartialSkewGroupoidRing.add_mul_left, map_add, map_add,
        PartialSkewGroupoidRing.add_mul_left, ihx]
      congr 1
      induction y using DFinsupp.induction with
      | h0 =>
        rw [PartialSkewGroupoidRing.mul_zero_right, map_zero,
          PartialSkewGroupoidRing.mul_zero_right]
      | ha h b y' _ _ ihy =>
        rw [PartialSkewGroupoidRing.mul_add_right, map_add, map_add,
          PartialSkewGroupoidRing.mul_add_right, ihy]
        congr 1
        have hsg : DFinsupp.single g a = PartialSkewGroupoidRing.single g a.1 a.2 := by
          rw [PartialSkewGroupoidRing.single_eq_dfinsupp]
        have hsh : DFinsupp.single h b = PartialSkewGroupoidRing.single h b.1 b.2 := by
          rw [PartialSkewGroupoidRing.single_eq_dfinsupp]
        rw [hsg, hsh, embSkewAddHom_single, embSkewAddHom_single]
        by_cases hgh : 𝒢.Comp g h
        · rw [PartialSkewGroupoidRing.single_mul_single_of_comp hgh,
            PartialSkewGroupoidRing.single_mul_single_of_comp hgh, embSkewAddHom_single]
          refine PartialSkewGroupoidRing.single_congr ?_ _ _
          rw [PartialSkewGroupoidRing.mulCoeff_of_isGlobal hglob.isGlobal hgh]
          have hb_dom : b.1 ∈ α.carrier (𝒢.dom g) := by
            rw [𝒢.comp_iff_dom_eq_ran.mp hgh]; exact α.le_ran h b.2
          have hb_emb : (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ ⟨b.1, hb_dom⟩).1 =
              embVal hglob h b.1 b.2 :=
            emb_val_congr' hglob (Subtype.ext (𝒢.comp_iff_dom_eq_ran.mp hgh)) rfl
          have ha_inv_mem := α.actVal_mem (𝒢.inv g) a.1 (α.mem_inv_inv a.2)
          have hmul_emb : (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩
                ⟨α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv a.2) * b.1,
                  (α.carrier (𝒢.dom g)).mul_mem (α.le_dom g ha_inv_mem) hb_dom⟩).1 =
              β.actVal (𝒢.inv g) (embVal hglob g a.1 a.2)
                  (β.mem_inv_inv (embVal_mem hglob g a.1 a.2)) *
                embVal hglob h b.1 b.2 := by
            have hpair : (⟨α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv a.2) * b.1,
                (α.carrier (𝒢.dom g)).mul_mem (α.le_dom g ha_inv_mem) hb_dom⟩ :
                α.carrier (𝒢.dom g)) =
                ⟨α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv a.2), α.le_dom g ha_inv_mem⟩ *
                  ⟨b.1, hb_dom⟩ := rfl
            have hm := congrArg Subtype.val
              (map_mul (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩)
                ⟨α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv a.2), α.le_dom g ha_inv_mem⟩
                ⟨b.1, hb_dom⟩)
            have ha_emb1 : (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩
                ⟨α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv a.2), α.le_dom g ha_inv_mem⟩).1 =
              embVal hglob (𝒢.inv g) (α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv a.2)) ha_inv_mem :=
              emb_val_congr' hglob (Subtype.ext (𝒢.ran_inv g).symm) rfl
            have ha_emb := ha_emb1.trans (embVal_actVal_inv hglob g a.2)
            exact (congrArg Subtype.val
              (congrArg (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩) hpair)).trans
              (hm.trans (congrArg₂ (· * ·) ha_emb hb_emb))
          have hprod_inv : α.actVal (𝒢.inv g) a.1 (α.mem_inv_inv a.2) * b.1 ∈
              α.carrier (𝒢.inv g) :=
            (α.ideal_ran (𝒢.inv g)
              (by rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh]; exact α.le_ran h b.2)
              ha_inv_mem).2
          have heq_act := hglob.emb_equivariant g _ hprod_inv
          have hlhs : embVal hglob (𝒢.mul g h hgh)
                (PartialSkewGroupoidRing.mulCoeff hgh a b).1
                (PartialSkewGroupoidRing.mulCoeff hgh a b).2 =
              (hglob.emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩
                ⟨α.actVal g _ hprod_inv, α.le_ran g (α.actVal_mem g _ hprod_inv)⟩).1 :=
            emb_val_congr' hglob (Subtype.ext (𝒢.ran_mul hgh))
              (PartialSkewGroupoidRing.mulCoeff_val hgh a b hprod_inv)
          have hb_inv_β : embVal hglob h b.1 b.2 ∈ β.carrier (𝒢.inv g) := by
            rw [hglob.isGlobal (𝒢.inv g), 𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh]
            exact β.le_ran h (embVal_mem hglob h b.1 b.2)
          have hrhs : β.actVal g
                (β.actVal (𝒢.inv g) (embVal hglob g a.1 a.2)
                    (β.mem_inv_inv (embVal_mem hglob g a.1 a.2)) *
                  embVal hglob h b.1 b.2)
                ((β.carrier (𝒢.inv g)).mul_mem
                  (β.actVal_mem (𝒢.inv g) (embVal hglob g a.1 a.2) _) hb_inv_β) =
              embVal hglob g a.1 a.2 * β.actVal g (embVal hglob h b.1 b.2) hb_inv_β :=
            (β.actVal_mul g (β.actVal_mem (𝒢.inv g) (embVal hglob g a.1 a.2) _) hb_inv_β).trans
              (congrArg (· * β.actVal g (embVal hglob h b.1 b.2) hb_inv_β)
                (β.actVal_actVal_inv g (embVal hglob g a.1 a.2) (embVal_mem hglob g a.1 a.2)))
          rw [hlhs, ← heq_act, ← hrhs]
          exact β.actVal_congr hmul_emb _ _
        · rw [PartialSkewGroupoidRing.single_mul_single_of_not_comp hgh,
            PartialSkewGroupoidRing.single_mul_single_of_not_comp hgh, map_zero]

@[simp] lemma embSkew_single (hglob : IsGlobalization hOG α B β)
    (huα : α.IsUnital) (g : G) (a : A) (ha : a ∈ α.carrier g) :
    embSkew hglob huα (PartialSkewGroupoidRing.single g a ha) =
      PartialSkewGroupoidRing.single g (embVal hglob g a ha) (embVal_mem hglob g a ha) :=
  embSkewAddHom_single hglob g a ha

private lemma embSkew_zero (hglob : IsGlobalization hOG α B β) (huα : α.IsUnital) :
    embSkew hglob huα 0 = 0 :=
  map_zero (embSkewAddHom hglob)

private lemma embSkew_add (hglob : IsGlobalization hOG α B β) (huα : α.IsUnital)
    (x y : PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction) :
    embSkew hglob huα (x + y) = embSkew hglob huα x + embSkew hglob huα y :=
  map_add (embSkewAddHom hglob) x y

private lemma embSkew_neg (hglob : IsGlobalization hOG α B β) (huα : α.IsUnital)
    (x : PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction) :
    embSkew hglob huα (-x) = -embSkew hglob huα x :=
  map_neg (embSkewAddHom hglob) x

private lemma embSkew_mul (hglob : IsGlobalization hOG α B β) (huα : α.IsUnital)
    (x y : PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction) :
    embSkew hglob huα (x * y) = embSkew hglob huα x * embSkew hglob huα y :=
  (embSkew hglob huα).map_mul' x y

section OrderedQuotient

/-- Canonical non-unital ring homomorphism $A \ltimes_\alpha^o \mathcal{G} \to
B \ltimes_\beta^o \mathcal{G}$ induced by `embSkew` when $\varphi_e$ is order-compatible
(such as literal inclusion $\varphi_e = \iota_e : A_e \hookrightarrow B_e$). -/
noncomputable def embSkewOrdered (hglob : IsGlobalization hOG α B β)
    (hemb_mono : ∀ ⦃e f : 𝒢.identities⦄ (hef : e.1 ≤ f.1) ⦃a : A⦄ (ha : a ∈ α.carrier e.1),
      (hglob.emb e ⟨a, ha⟩).1 = (hglob.emb f ⟨a, α.carrier_mono hef ha⟩).1)
    (huα : α.IsUnital) :
    PartialSkewOrderedGroupoidRing 𝒢 α huα →ₙ+*
      PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal := by
  let qβ := PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal
  let f : @NonUnitalRingHom (PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction)
      (PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal)
      (PartialSkewGroupoidRing.nonUnitalRingOfIsUnital
        (α := α.toPartialGroupoidAction) huα).toNonUnitalNonAssocSemiring
      inferInstance :=
    @NonUnitalRingHom.comp _ _ _
      (PartialSkewGroupoidRing.nonUnitalRingOfIsUnital
        (α := α.toPartialGroupoidAction) huα).toNonUnitalNonAssocSemiring
      (PartialSkewGroupoidRing.nonUnitalRingOfIsGlobal
        (α := β.toPartialGroupoidAction) hglob.isGlobal).toNonUnitalNonAssocSemiring
      inferInstance qβ (embSkew hglob huα)
  refine PartialSkewOrderedGroupoidRing.lift 𝒢 α huα f fun x hx ↦ ?_
  change qβ (embSkew hglob huα x) = 0
  rw [PartialSkewOrderedGroupoidRingOfIsGlobal.eq_zero_iff_mem]
  induction hx using TwoSidedIdeal.span_induction with
  | mem y hy =>
    obtain ⟨g, h, hle, a, ha, rfl⟩ := hy
    rw [sub_eq_add_neg, embSkew_add, embSkew_neg, ← sub_eq_add_neg, embSkew_single, embSkew_single]
    have hval : embVal hglob g a ha = embVal hglob h a (α.carrier_mono hle ha) :=
      hemb_mono (hOG.ran_mono hle) (α.le_ran g ha)
    have hsingle_h : PartialSkewGroupoidRing.single h
        (embVal hglob h a (α.carrier_mono hle ha))
        (embVal_mem hglob h a (α.carrier_mono hle ha)) =
      PartialSkewGroupoidRing.single h (embVal hglob g a ha)
        (β.carrier_mono hle (embVal_mem hglob g a ha)) :=
      PartialSkewGroupoidRing.single_congr hval.symm _ _
    rw [hsingle_h]
    exact TwoSidedIdeal.subset_span
      ⟨g, h, hle, embVal hglob g a ha, embVal_mem hglob g a ha, rfl⟩
  | zero =>
    rw [embSkew_zero]
    exact (skewOrderIdealOfIsGlobal 𝒢 β hglob.isGlobal).zero_mem
  | add _ _ _ _ ih₁ ih₂ =>
    rw [embSkew_add]
    exact (skewOrderIdealOfIsGlobal 𝒢 β hglob.isGlobal).add_mem ih₁ ih₂
  | neg u _ ih =>
    rw [embSkew_neg]
    exact (skewOrderIdealOfIsGlobal 𝒢 β hglob.isGlobal).neg_mem ih
  | left_absorb u v _ ih =>
    rw [embSkew_mul]
    exact (skewOrderIdealOfIsGlobal 𝒢 β hglob.isGlobal).mul_mem_left
      (embSkew hglob huα u) (embSkew hglob huα v) ih
  | right_absorb u v _ ih =>
    rw [embSkew_mul]
    exact (skewOrderIdealOfIsGlobal 𝒢 β hglob.isGlobal).mul_mem_right
      (embSkew hglob huα v) (embSkew hglob huα u) ih

lemma embSkewOrdered_mk (hglob : IsGlobalization hOG α B β)
    (hemb_mono : ∀ ⦃e f : 𝒢.identities⦄ (hef : e.1 ≤ f.1) ⦃a : A⦄ (ha : a ∈ α.carrier e.1),
      (hglob.emb e ⟨a, ha⟩).1 = (hglob.emb f ⟨a, α.carrier_mono hef ha⟩).1)
    (huα : α.IsUnital) (x : PartialSkewGroupoidRing 𝒢 α.toPartialGroupoidAction) :
    embSkewOrdered hglob hemb_mono huα (PartialSkewOrderedGroupoidRing.mk 𝒢 α huα x) =
      PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal
        (embSkew hglob huα x) :=
  PartialSkewOrderedGroupoidRing.lift_mk 𝒢 α huα _ _ x

private noncomputable def unitEmb (hglob : IsGlobalization hOG α B β)
    (huα : α.IsUnital) (e : 𝒢.identities) : B :=
  (hglob.emb e ⟨α.unit huα e.1, α.unit_mem huα e.1⟩).1

private lemma unitEmb_mem (hglob : IsGlobalization hOG α B β)
    (huα : α.IsUnital) (e : 𝒢.identities) : unitEmb hglob huα e ∈ β.carrier e.1 :=
  (hglob.emb e ⟨α.unit huα e.1, α.unit_mem huα e.1⟩).2

private lemma unitEmb_idem (hglob : IsGlobalization hOG α B β)
    (huα : α.IsUnital) (e : 𝒢.identities) :
    unitEmb hglob huα e * unitEmb hglob huα e = unitEmb hglob huα e := by
  have hm := congrArg Subtype.val
    (map_mul (hglob.emb e) ⟨α.unit huα e.1, α.unit_mem huα e.1⟩
      ⟨α.unit huα e.1, α.unit_mem huα e.1⟩)
  have hu2 : (⟨α.unit huα e.1, α.unit_mem huα e.1⟩ : α.carrier e.1) *
      ⟨α.unit huα e.1, α.unit_mem huα e.1⟩ = ⟨α.unit huα e.1, α.unit_mem huα e.1⟩ :=
    Subtype.ext (α.unit_mul_of_mem huα (α.unit_mem huα e.1))
  rw [hu2] at hm
  exact hm.symm

/-- Pre-quotient representative $\sum_{e \in \mathcal{G}_0} \varphi_e(1_e) \delta_e$ of $1_R$ in
$B \ltimes_\beta \mathcal{G}$ when $\mathcal{G}_0$ is finite. -/
private noncomputable def embeddedOneRaw [Fintype 𝒢.identities]
    (hglob : IsGlobalization hOG α B β) (huα : α.IsUnital) :
    PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction :=
  ∑ e : 𝒢.identities,
    PartialSkewGroupoidRing.single e.1 (unitEmb hglob huα e) (unitEmb_mem hglob huα e)

/-- Embedded image $e_R = \overline{\sum_{e \in \mathcal{G}_0} \varphi_e(1_e) \delta_e} \in
B \ltimes_\beta^o \mathcal{G}$ of $1_R$ when $\mathcal{G}_0$ is finite. -/
noncomputable def embeddedOneR [Fintype 𝒢.identities]
    (hglob : IsGlobalization hOG α B β) (huα : α.IsUnital) :
    PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal :=
  PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal
    (embeddedOneRaw hglob huα)

lemma embSkewOrdered_one [Fintype 𝒢.identities] (hglob : IsGlobalization hOG α B β)
    (hemb_mono : ∀ ⦃e f : 𝒢.identities⦄ (hef : e.1 ≤ f.1) ⦃a : A⦄ (ha : a ∈ α.carrier e.1),
      (hglob.emb e ⟨a, ha⟩).1 = (hglob.emb f ⟨a, α.carrier_mono hef ha⟩).1)
    (huα : α.IsUnital) :
    embSkewOrdered hglob hemb_mono huα 1 = embeddedOneR hglob huα := by
  rw [PartialSkewOrderedGroupoidRing.one_eq_mk, embSkewOrdered_mk,
    PartialSkewGroupoidRing.oneOfFinite_eq]
  unfold embeddedOneR embeddedOneRaw
  congr 1
  change embSkewAddHom hglob (∑ e : 𝒢.identities, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [embSkewAddHom_single]
  refine PartialSkewGroupoidRing.single_congr ?_ _ _
  exact emb_val_congr' hglob (Subtype.ext (𝒢.ran_eq_of_isIdentity e.2)) rfl

private lemma single_mul_sum_identities [Fintype 𝒢.identities]
    (x : PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction)
    (f : 𝒢.identities → PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction) :
    x * (∑ e : 𝒢.identities, f e) = ∑ e : 𝒢.identities, x * f e :=
  map_sum (PartialSkewGroupoidRing.mulBilin x) f Finset.univ

private lemma sum_identities_mul_single [Fintype 𝒢.identities]
    (f : 𝒢.identities → PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction)
    (x : PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction) :
    (∑ e : 𝒢.identities, f e) * x = ∑ e : 𝒢.identities, f e * x := by
  let mulL : PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction →+
      PartialSkewGroupoidRing 𝒢 β.toPartialGroupoidAction :=
    { toFun := fun z ↦ z * x
      map_zero' := PartialSkewGroupoidRing.zero_mul_left x
      map_add' := fun z₁ z₂ ↦ PartialSkewGroupoidRing.add_mul_left z₁ z₂ x }
  exact map_sum mulL f Finset.univ

private lemma single_mul_embeddedOneRaw [Fintype 𝒢.identities]
    (hglob : IsGlobalization hOG α B β) (huα : α.IsUnital) (g : G) (b : B)
    (hb : b ∈ β.carrier g) :
    PartialSkewGroupoidRing.single g b hb * embeddedOneRaw hglob huα =
      PartialSkewGroupoidRing.single g
        (b * β.actVal g (unitEmb hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩)
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
            (unitEmb_mem hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩)))
        ((β.carrier g).mul_mem hb (β.actVal_mem g _ _)) := by
  classical
  let eDom : 𝒢.identities := ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩
  unfold embeddedOneRaw
  rw [single_mul_sum_identities]
  rw [Finset.sum_eq_single eDom]
  · rw [PartialSkewGroupoidRing.single_mul_single_of_comp (𝒢.comp_dom g)]
    have hval := PartialSkewGroupoidRing.mulCoeff_of_isGlobal hglob.isGlobal (𝒢.comp_dom g)
      ⟨b, hb⟩ ⟨unitEmb hglob huα eDom, unitEmb_mem hglob huα eDom⟩
    have hm : 𝒢.mul g eDom.1 (𝒢.comp_dom g) = g := 𝒢.mul_dom g (𝒢.comp_dom g)
    exact PartialSkewGroupoidRing.single_heq hm hval _ _
  · intro e _ hne
    by_cases hc : 𝒢.Comp g e.1
    · exact False.elim (hne (Subtype.ext (𝒢.dom_unique e.2 hc)))
    · exact PartialSkewGroupoidRing.single_mul_single_of_not_comp hc _ _ _ _
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma embeddedOneRaw_mul_single [Fintype 𝒢.identities]
    (hglob : IsGlobalization hOG α B β) (huα : α.IsUnital) (g : G) (b : B)
    (hb : b ∈ β.carrier g) :
    embeddedOneRaw hglob huα * PartialSkewGroupoidRing.single g b hb =
      PartialSkewGroupoidRing.single g
        (unitEmb hglob huα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ * b)
        ((β.carrier g).mul_mem
          (by rw [hglob.isGlobal g]
              exact unitEmb_mem hglob huα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩) hb) := by
  classical
  let eRan : 𝒢.identities := ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩
  unfold embeddedOneRaw
  rw [sum_identities_mul_single]
  rw [Finset.sum_eq_single eRan]
  · rw [PartialSkewGroupoidRing.single_mul_single_of_comp (𝒢.comp_ran g)]
    have hval := PartialSkewGroupoidRing.mulCoeff_of_isGlobal hglob.isGlobal (𝒢.comp_ran g)
      ⟨unitEmb hglob huα eRan, unitEmb_mem hglob huα eRan⟩ ⟨b, hb⟩
    have hact_id : β.actVal eRan.1 b
        (by rw [hglob.isGlobal (𝒢.inv eRan.1), 𝒢.ran_inv,
              𝒢.comp_iff_dom_eq_ran.mp (𝒢.comp_ran g)]
            exact β.le_ran g hb) = b :=
      β.actVal_id (𝒢.isIdentity_ran g) b _
    have hm : 𝒢.mul eRan.1 g (𝒢.comp_ran g) = g := 𝒢.mul_ran g (𝒢.comp_ran g)
    have hval' := hval.trans (congrArg (unitEmb hglob huα eRan * ·) hact_id)
    exact PartialSkewGroupoidRing.single_heq hm hval' _ _
  · intro e _ hne
    by_cases hc : 𝒢.Comp e.1 g
    · exact False.elim (hne (Subtype.ext (𝒢.ran_unique e.2 hc)))
    · exact PartialSkewGroupoidRing.single_mul_single_of_not_comp hc _ _ _ _
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

lemma embeddedOneR_mul_self [Fintype 𝒢.identities]
    (hglob : IsGlobalization hOG α B β) (huα : α.IsUnital) :
    embeddedOneR hglob huα * embeddedOneR hglob huα = embeddedOneR hglob huα := by
  unfold embeddedOneR
  rw [← PartialSkewOrderedGroupoidRingOfIsGlobal.mk_mul]
  congr 1
  conv_lhs => rw [show embeddedOneRaw hglob huα = ∑ e : 𝒢.identities,
    PartialSkewGroupoidRing.single e.1 (unitEmb hglob huα e) (unitEmb_mem hglob huα e) from rfl]
  rw [sum_identities_mul_single]
  unfold embeddedOneRaw
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change PartialSkewGroupoidRing.single e.1 (unitEmb hglob huα e) (unitEmb_mem hglob huα e) *
    embeddedOneRaw hglob huα = _
  rw [single_mul_embeddedOneRaw]
  refine PartialSkewGroupoidRing.single_congr ?_ _ _
  have hdom : (⟨𝒢.dom e.1, 𝒢.isIdentity_dom e.1⟩ : 𝒢.identities) = e :=
    Subtype.ext (𝒢.dom_eq_of_isIdentity e.2)
  have hu_eq : unitEmb hglob huα ⟨𝒢.dom e.1, 𝒢.isIdentity_dom e.1⟩ = unitEmb hglob huα e :=
    congrArg (unitEmb hglob huα) hdom
  rw [β.actVal_id e.2, hu_eq, unitEmb_idem hglob huα e]

/-! ### 2. Valid Corner Identities and Fullness of the Embedded Idempotent -/

/-- Element $\beta_g(\varphi_{d(g)}(d)) \in B_g$ appearing in $T 1_R$. -/
noncomputable def globDomGenVal (hglob : IsGlobalization hOG α B β) (g : G)
    (d : α.carrier (𝒢.dom g)) : B :=
  β.actVal g (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).1
    (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
      (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).2)

lemma globDomGenVal_mem (hglob : IsGlobalization hOG α B β) (g : G)
    (d : α.carrier (𝒢.dom g)) : globDomGenVal hglob g d ∈ β.carrier g :=
  β.actVal_mem g _ _

/-- Left ideal identity
$T e_R = \sum_{g \in \mathcal{G}} \overline{\beta_g(\varphi_{d(g)}(A_{d(g)})) \delta_g}$ inside
$T = B \ltimes_\beta^o \mathcal{G}$. -/
theorem skewMorita_left_ideal [Fintype 𝒢.identities]
    (hglob : IsGlobalization hOG α B β) (huα : α.IsUnital) :
    {t : PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal |
      ∃ s, t = s * embeddedOneR hglob huα} =
      (AddSubgroup.closure
        {t : PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal |
          ∃ (g : G) (d : α.carrier (𝒢.dom g)),
            t = PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal
              (PartialSkewGroupoidRing.single g (globDomGenVal hglob g d)
                (globDomGenVal_mem hglob g d))} : Set _) := by
  let T := PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal
  let qβ := PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal
  let S := AddSubgroup.closure
    {t : T | ∃ (g : G) (d : α.carrier (𝒢.dom g)),
      t = qβ (PartialSkewGroupoidRing.single g (globDomGenVal hglob g d)
        (globDomGenVal_mem hglob g d))}
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨x, rfl⟩ := PartialSkewOrderedGroupoidRingOfIsGlobal.mk_surjective 𝒢 β hglob.isGlobal s
    change qβ x * embeddedOneR hglob huα ∈ S
    dsimp only [qβ]
    rw [show embeddedOneR hglob huα =
      PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal (embeddedOneRaw hglob huα)
      from rfl, ← PartialSkewOrderedGroupoidRingOfIsGlobal.mk_mul]
    classical
    induction x using DFinsupp.induction with
    | h0 =>
      rw [PartialSkewGroupoidRing.zero_mul_left, PartialSkewOrderedGroupoidRingOfIsGlobal.mk_zero]
      exact S.zero_mem
    | ha g b x' _ _ ih =>
      rw [PartialSkewGroupoidRing.add_mul_left, PartialSkewOrderedGroupoidRingOfIsGlobal.mk_add]
      refine S.add_mem ?_ ih
      have hsg : DFinsupp.single g b = PartialSkewGroupoidRing.single g b.1 b.2 := by
        rw [PartialSkewGroupoidRing.single_eq_dfinsupp]
      rw [hsg, single_mul_embeddedOneRaw]
      have hb_inv : β.actVal (𝒢.inv g) b.1 (β.mem_inv_inv b.2) ∈ β.carrier (𝒢.dom g) := by
        have hm := β.actVal_mem (𝒢.inv g) b.1 (β.mem_inv_inv b.2)
        rwa [hglob.isGlobal (𝒢.inv g), 𝒢.ran_inv] at hm
      obtain ⟨d, hd⟩ := (hglob.emb_ideal ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩
        ⟨_, hb_inv⟩ ⟨α.unit huα (𝒢.dom g), α.unit_mem huα (𝒢.dom g)⟩).1
      have hd_val : (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).1 =
          β.actVal (𝒢.inv g) b.1 (β.mem_inv_inv b.2) *
            unitEmb hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ :=
        congrArg Subtype.val hd
      have hpush : globDomGenVal hglob g d =
          b.1 * β.actVal g (unitEmb hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩)
            (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
              (unitEmb_mem hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩)) := by
        unfold globDomGenVal
        have h1 := β.actVal_congr hd_val
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
            (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).2)
          ((β.carrier (𝒢.inv g)).mul_mem (β.actVal_mem (𝒢.inv g) b.1 (β.mem_inv_inv b.2))
            (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
              (unitEmb_mem hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩)))
        rw [β.actVal_mul g (β.actVal_mem (𝒢.inv g) b.1 (β.mem_inv_inv b.2))
            (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
              (unitEmb_mem hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩)),
          β.actVal_actVal_inv g b.1 b.2] at h1
        exact h1
      rw [PartialSkewGroupoidRing.single_congr hpush.symm _ (globDomGenVal_mem hglob g d)]
      exact AddSubgroup.subset_closure ⟨g, d, rfl⟩
  · intro ht
    have hfix : t * embeddedOneR hglob huα = t := by
      induction ht using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨g, d, rfl⟩ := hy
        rw [show embeddedOneR hglob huα =
          PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal (embeddedOneRaw hglob huα)
          from rfl, ← PartialSkewOrderedGroupoidRingOfIsGlobal.mk_mul, single_mul_embeddedOneRaw]
        congr 1
        refine PartialSkewGroupoidRing.single_congr ?_ _ _
        unfold globDomGenVal
        rw [← β.actVal_mul g
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
            (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).2)
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
            (unitEmb_mem hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩))]
        unfold unitEmb
        have hmul_emb : (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).1 *
            (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩
              ⟨α.unit huα (𝒢.dom g), α.unit_mem huα (𝒢.dom g)⟩).1 =
            (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).1 := by
          have hm := (congrArg Subtype.val
            (map_mul (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩) d
              ⟨α.unit huα (𝒢.dom g), α.unit_mem huα (𝒢.dom g)⟩)).symm
          have hdu : d * ⟨α.unit huα (𝒢.dom g), α.unit_mem huα (𝒢.dom g)⟩ = d :=
            Subtype.ext (α.mul_unit_of_mem huα d.2)
          rwa [hdu] at hm
        exact β.actVal_congr hmul_emb _ _
      | zero => exact zero_mul _
      | add _ _ _ _ ih₁ ih₂ => rw [add_mul, ih₁, ih₂]
      | neg _ _ ih => rw [neg_mul, ih]
    exact ⟨t, hfix.symm⟩

/-- Right ideal identity
$e_R T = \sum_{g \in \mathcal{G}} \overline{\varphi_{r(g)}(A_{r(g)}) \delta_g}$ inside
$T = B \ltimes_\beta^o \mathcal{G}$. -/
theorem skewMorita_right_ideal [Fintype 𝒢.identities]
    (hglob : IsGlobalization hOG α B β) (huα : α.IsUnital) :
    {t : PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal |
      ∃ s, t = embeddedOneR hglob huα * s} =
      (AddSubgroup.closure
        {t : PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal |
          ∃ (g : G) (a : α.carrier (𝒢.ran g)),
            t = PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal
              (PartialSkewGroupoidRing.single g
                (hglob.emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a).1
                (by rw [hglob.isGlobal g]
                    exact (hglob.emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a).2))} : Set _) := by
  let T := PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal
  let qβ := PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal
  let S := AddSubgroup.closure
    {t : T | ∃ (g : G) (a : α.carrier (𝒢.ran g)),
      t = qβ (PartialSkewGroupoidRing.single g
        (hglob.emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a).1
        (by rw [hglob.isGlobal g]
            exact (hglob.emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a).2))}
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨x, rfl⟩ := PartialSkewOrderedGroupoidRingOfIsGlobal.mk_surjective 𝒢 β hglob.isGlobal s
    change embeddedOneR hglob huα * qβ x ∈ S
    dsimp only [qβ]
    rw [show embeddedOneR hglob huα =
      PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal (embeddedOneRaw hglob huα)
      from rfl, ← PartialSkewOrderedGroupoidRingOfIsGlobal.mk_mul]
    classical
    induction x using DFinsupp.induction with
    | h0 =>
      rw [PartialSkewGroupoidRing.mul_zero_right, PartialSkewOrderedGroupoidRingOfIsGlobal.mk_zero]
      exact S.zero_mem
    | ha g b x' _ _ ih =>
      rw [PartialSkewGroupoidRing.mul_add_right, PartialSkewOrderedGroupoidRingOfIsGlobal.mk_add]
      refine S.add_mem ?_ ih
      have hsg : DFinsupp.single g b = PartialSkewGroupoidRing.single g b.1 b.2 := by
        rw [PartialSkewGroupoidRing.single_eq_dfinsupp]
      rw [hsg, embeddedOneRaw_mul_single]
      have hb_ran : b.1 ∈ β.carrier (𝒢.ran g) := β.le_ran g b.2
      obtain ⟨a, ha⟩ := (hglob.emb_ideal ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩
        ⟨b.1, hb_ran⟩ ⟨α.unit huα (𝒢.ran g), α.unit_mem huα (𝒢.ran g)⟩).2
      have ha_val : unitEmb hglob huα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ * b.1 =
          (hglob.emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a).1 :=
        (congrArg Subtype.val ha).symm
      rw [PartialSkewGroupoidRing.single_congr ha_val _
        (by rw [hglob.isGlobal g]; exact (hglob.emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a).2)]
      exact AddSubgroup.subset_closure ⟨g, a, rfl⟩
  · intro ht
    have hfix : embeddedOneR hglob huα * t = t := by
      induction ht using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨g, a, rfl⟩ := hy
        rw [show embeddedOneR hglob huα =
          PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal (embeddedOneRaw hglob huα)
          from rfl, ← PartialSkewOrderedGroupoidRingOfIsGlobal.mk_mul, embeddedOneRaw_mul_single]
        congr 1
        refine PartialSkewGroupoidRing.single_congr ?_ _ _
        have hm := (congrArg Subtype.val
          (map_mul (hglob.emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩)
            ⟨α.unit huα (𝒢.ran g), α.unit_mem huα (𝒢.ran g)⟩ a)).symm
        have hua : ⟨α.unit huα (𝒢.ran g), α.unit_mem huα (𝒢.ran g)⟩ * a = a :=
          Subtype.ext (α.unit_mul_of_mem huα a.2)
        rwa [hua] at hm
      | zero => exact mul_zero _
      | add _ _ _ _ ih₁ ih₂ => rw [mul_add, ih₁, ih₂]
      | neg _ _ ih => rw [mul_neg, ih]
    exact ⟨t, hfix.symm⟩

/-- Surjectivity of `embSkewOrdered` onto the corner $e_R T e_R$: the image of $R =
A \ltimes_\alpha^o \mathcal{G}$ in $T = B \ltimes_\beta^o \mathcal{G}$ is precisely $e_R T e_R$. -/
theorem embSkewOrdered_range_eq_corner [Fintype 𝒢.identities]
    (hglob : IsGlobalization hOG α B β)
    (hemb_mono : ∀ ⦃e f : 𝒢.identities⦄ (hef : e.1 ≤ f.1) ⦃a : A⦄ (ha : a ∈ α.carrier e.1),
      (hglob.emb e ⟨a, ha⟩).1 = (hglob.emb f ⟨a, α.carrier_mono hef ha⟩).1)
    (huα : α.IsUnital) :
    Set.range (embSkewOrdered hglob hemb_mono huα) =
      {t : PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal |
        ∃ s, t = embeddedOneR hglob huα * s * embeddedOneR hglob huα} := by
  let qα := PartialSkewOrderedGroupoidRing.mk 𝒢 α huα
  let qβ := PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal
  ext t
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨embSkewOrdered hglob hemb_mono huα r, ?_⟩
    rw [← embSkewOrdered_one hglob hemb_mono huα, ← map_mul, ← map_mul, one_mul, mul_one]
  · rintro ⟨s, rfl⟩
    obtain ⟨x, rfl⟩ := PartialSkewOrderedGroupoidRingOfIsGlobal.mk_surjective 𝒢 β hglob.isGlobal s
    change embeddedOneR hglob huα * qβ x * embeddedOneR hglob huα ∈
      Set.range (embSkewOrdered hglob hemb_mono huα)
    dsimp only [qβ]
    rw [show embeddedOneR hglob huα =
      PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal (embeddedOneRaw hglob huα)
      from rfl, ← PartialSkewOrderedGroupoidRingOfIsGlobal.mk_mul,
      ← PartialSkewOrderedGroupoidRingOfIsGlobal.mk_mul]
    classical
    induction x using DFinsupp.induction with
    | h0 =>
      rw [PartialSkewGroupoidRing.mul_zero_right, PartialSkewGroupoidRing.zero_mul_left,
        PartialSkewOrderedGroupoidRingOfIsGlobal.mk_zero]
      exact ⟨0, map_zero _⟩
    | ha g b x' _ _ ih =>
      obtain ⟨r', hr'⟩ := ih
      rw [PartialSkewGroupoidRing.mul_add_right, PartialSkewGroupoidRing.add_mul_left,
        PartialSkewOrderedGroupoidRingOfIsGlobal.mk_add, ← hr']
      have hsg : DFinsupp.single g b = PartialSkewGroupoidRing.single g b.1 b.2 := by
        rw [PartialSkewGroupoidRing.single_eq_dfinsupp]
      rw [hsg, embeddedOneRaw_mul_single, single_mul_embeddedOneRaw]
      let u_ran := unitEmb hglob huα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩
      let u_dom := unitEmb hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩
      let wVal := (u_ran * b.1) *
        β.actVal g u_dom
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
            (unitEmb_mem hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩))
      have hw_mem_g : wVal ∈ β.carrier g :=
        (β.carrier g).mul_mem
          ((β.carrier g).mul_mem
            (by rw [hglob.isGlobal g]
                exact unitEmb_mem hglob huα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩) b.2)
          (β.actVal_mem g _ _)
      have hw_mem_ran : wVal ∈ β.carrier (𝒢.ran g) := β.le_ran g hw_mem_g
      let w : β.carrier (𝒢.ran g) := ⟨wVal, hw_mem_ran⟩
      have hw_range : w ∈ Set.range (hglob.emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩) := by
        have hbu_mem : b.1 * β.actVal g u_dom
            (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
              (unitEmb_mem hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩)) ∈ β.carrier (𝒢.ran g) :=
          β.le_ran g ((β.carrier g).mul_mem b.2 (β.actVal_mem g _ _))
        obtain ⟨a₁, ha₁⟩ := (hglob.emb_ideal ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩
          ⟨_, hbu_mem⟩ ⟨α.unit huα (𝒢.ran g), α.unit_mem huα (𝒢.ran g)⟩).2
        refine ⟨a₁, Subtype.ext ?_⟩
        exact (congrArg Subtype.val ha₁).trans (_root_.mul_assoc _ _ _).symm
      have hw_im : ∃ d' : α.carrier (𝒢.dom g),
          β.actVal g (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d').1
            (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
              (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d').2) = w.1 := by
        have hub_mem : u_ran * b.1 ∈ β.carrier g :=
          (β.carrier g).mul_mem
            (by rw [hglob.isGlobal g]
                exact unitEmb_mem hglob huα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩) b.2
        have hub_inv : β.actVal (𝒢.inv g) (u_ran * b.1) (β.mem_inv_inv hub_mem) ∈
            β.carrier (𝒢.dom g) := by
          have hm := β.actVal_mem (𝒢.inv g) (u_ran * b.1) (β.mem_inv_inv hub_mem)
          rwa [hglob.isGlobal (𝒢.inv g), 𝒢.ran_inv] at hm
        obtain ⟨d', hd'⟩ := (hglob.emb_ideal ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩
          ⟨_, hub_inv⟩ ⟨α.unit huα (𝒢.dom g), α.unit_mem huα (𝒢.dom g)⟩).1
        refine ⟨d', ?_⟩
        have hd'_val : (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d').1 =
            β.actVal (𝒢.inv g) (u_ran * b.1) (β.mem_inv_inv hub_mem) * u_dom :=
          congrArg Subtype.val hd'
        have h1 := β.actVal_congr hd'_val
          (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
            (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d').2)
          ((β.carrier (𝒢.inv g)).mul_mem
            (β.actVal_mem (𝒢.inv g) (u_ran * b.1) (β.mem_inv_inv hub_mem))
            (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
              (unitEmb_mem hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩)))
        rw [β.actVal_mul g
            (β.actVal_mem (𝒢.inv g) (u_ran * b.1) (β.mem_inv_inv hub_mem))
            (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
              (unitEmb_mem hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩)),
          β.actVal_actVal_inv g (u_ran * b.1) hub_mem] at h1
        exact h1
      have hw_inter : w ∈ Set.range (hglob.emb ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩) ∩
          {z : β.carrier (𝒢.ran g) | ∃ d' : α.carrier (𝒢.dom g),
            β.actVal g (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d').1
              (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
                (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d').2) = z.1} := ⟨hw_range, hw_im⟩
      rw [← hglob.emb_carrier g] at hw_inter
      obtain ⟨a, ha_g, ha_eq⟩ := hw_inter
      have ha_val : embVal hglob g a ha_g = wVal := congrArg Subtype.val ha_eq
      refine ⟨qα (PartialSkewGroupoidRing.single g a ha_g) + r', ?_⟩
      rw [map_add, embSkewOrdered_mk, embSkew_single,
        PartialSkewGroupoidRing.single_congr ha_val _ hw_mem_g]

/-- Fullness identity $T e_R T = T$ inside $T = B \ltimes_\beta^o \mathcal{G}$ when
$\mathcal{G}_0$ is finite. -/
theorem skewMorita_full_ideal [Fintype 𝒢.identities]
    (hglob : IsGlobalization hOG α B β) (huα : α.IsUnital) :
    AddSubgroup.closure
      {t : PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal |
        ∃ x y : PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal,
          t = x * embeddedOneR hglob huα * y} = ⊤ := by
  let T := PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal
  let qβ := PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal
  let S := AddSubgroup.closure
    {t : T | ∃ x y : T, t = x * embeddedOneR hglob huα * y}
  refine eq_top_iff.mpr fun t ht_top ↦ ?_
  clear ht_top
  obtain ⟨z, rfl⟩ := PartialSkewOrderedGroupoidRingOfIsGlobal.mk_surjective 𝒢 β hglob.isGlobal t
  classical
  induction z using DFinsupp.induction with
  | h0 => rw [PartialSkewOrderedGroupoidRingOfIsGlobal.mk_zero]; exact S.zero_mem
  | ha h b z' _ _ ih =>
    rw [PartialSkewOrderedGroupoidRingOfIsGlobal.mk_add]
    refine S.add_mem ?_ ih
    have hsh : DFinsupp.single h b = PartialSkewGroupoidRing.single h b.1 b.2 := by
      rw [PartialSkewGroupoidRing.single_eq_dfinsupp]
    rw [hsh]
    have hb_add : b.1 ∈ (β.carrier h).toAddSubgroup := b.2
    rw [hglob.span_eq h] at hb_add
    have h_ind : ∀ y, y ∈ AddSubgroup.closure
        {y : B | ∃ (g : G) (_ : 𝒢.ran g ≤ 𝒢.ran h) (d : α.carrier (𝒢.dom g)),
          y = globDomGenVal hglob g d} →
        ∃ hy : y ∈ β.carrier h,
          qβ (PartialSkewGroupoidRing.single h y hy) ∈ S := by
      intro y hy
      induction hy using AddSubgroup.closure_induction with
      | mem c hc =>
        obtain ⟨g, hrh, d, rfl⟩ := hc
        let k := hOG.corestrict h (𝒢.ran g) (𝒢.isIdentity_ran g) hrh
        have hk_le : k ≤ h := hOG.corestrict_le h (𝒢.ran g) (𝒢.isIdentity_ran g) hrh
        have hk_ran : 𝒢.ran k = 𝒢.ran g :=
          hOG.ran_corestrict h (𝒢.ran g) (𝒢.isIdentity_ran g) hrh
        have hc_k : globDomGenVal hglob g d ∈ β.carrier k := by
          rw [hglob.isGlobal k, hk_ran, ← hglob.isGlobal g]
          exact globDomGenVal_mem hglob g d
        have hc_h : globDomGenVal hglob g d ∈ β.carrier h := β.carrier_mono hk_le hc_k
        refine ⟨hc_h, ?_⟩
        have hq_eq : qβ (PartialSkewGroupoidRing.single h (globDomGenVal hglob g d) hc_h) =
            qβ (PartialSkewGroupoidRing.single k (globDomGenVal hglob g d) hc_k) := by
          symm
          rw [PartialSkewOrderedGroupoidRingOfIsGlobal.mk_eq_mk_iff]
          exact TwoSidedIdeal.subset_span ⟨k, h, hk_le, globDomGenVal hglob g d, hc_k, rfl⟩
        rw [hq_eq]
        have hcomp_gk : 𝒢.Comp (𝒢.inv g) k :=
          𝒢.comp_iff_dom_eq_ran.mpr ((𝒢.dom_inv g).trans hk_ran.symm)
        let m := 𝒢.mul (𝒢.inv g) k hcomp_gk
        have hm_ran : 𝒢.ran m = 𝒢.dom g := (𝒢.ran_mul hcomp_gk).trans (𝒢.ran_inv g)
        have hcomp_gm : 𝒢.Comp g m := 𝒢.comp_mul_right (𝒢.comp_self_inv g) hcomp_gk
        have hmul_gm : 𝒢.mul g m hcomp_gm = k := by
          have ha1 := 𝒢.mul_assoc (𝒢.comp_self_inv g) hcomp_gk
          have h1 : 𝒢.Comp (𝒢.mul g (𝒢.inv g) (𝒢.comp_self_inv g)) k :=
            𝒢.comp_mul_left (𝒢.comp_self_inv g) hcomp_gk
          have hrg_id := 𝒢.isIdentity_ran g
          have hmul_eq : ∀ {x₁ x₂ : G} (hx : x₁ = x₂) (hc₁ : 𝒢.Comp x₁ k) (hc₂ : 𝒢.Comp x₂ k),
              𝒢.mul x₁ k hc₁ = 𝒢.mul x₂ k hc₂ := by
            rintro x₁ _ rfl _ _; rfl
          have heq_rg := 𝒢.mul_self_inv g
          have hcomp_rg : 𝒢.Comp (𝒢.ran g) k := heq_rg ▸ h1
          exact ha1.trans ((hmul_eq heq_rg h1 hcomp_rg).trans
            (𝒢.mul_left_of_isIdentity hrg_id hcomp_rg))
        let x₀ := PartialSkewGroupoidRing.single g (globDomGenVal hglob g d)
          (globDomGenVal_mem hglob g d)
        have hu_m : unitEmb hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ ∈ β.carrier m := by
          rw [hglob.isGlobal m, hm_ran]
          exact unitEmb_mem hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩
        let y₀ := PartialSkewGroupoidRing.single m
          (unitEmb hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩) hu_m
        have hx₀_fix : qβ x₀ * embeddedOneR hglob huα = qβ x₀ := by
          have hmem_left : qβ x₀ ∈ {t : T | ∃ s, t = s * embeddedOneR hglob huα} := by
            rw [skewMorita_left_ideal]
            exact AddSubgroup.subset_closure ⟨g, d, rfl⟩
          obtain ⟨s, hs⟩ := hmem_left
          rw [hs, _root_.mul_assoc, embeddedOneR_mul_self]
        have hprod_xy : x₀ * y₀ =
            PartialSkewGroupoidRing.single k (globDomGenVal hglob g d) hc_k := by
          dsimp only [x₀, y₀]
          rw [PartialSkewGroupoidRing.single_mul_single_of_comp hcomp_gm]
          have hval := PartialSkewGroupoidRing.mulCoeff_of_isGlobal hglob.isGlobal hcomp_gm
            ⟨globDomGenVal hglob g d, globDomGenVal_mem hglob g d⟩
            ⟨unitEmb hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩, hu_m⟩
          have hcoeff : globDomGenVal hglob g d *
              β.actVal g (unitEmb hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩)
                (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
                  (unitEmb_mem hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩)) =
              globDomGenVal hglob g d := by
            unfold globDomGenVal
            rw [← β.actVal_mul g
              (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
                (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).2)
              (mem_inv_of_mem_dom_id β.toPartialGroupoidAction hglob.isGlobal g
                (unitEmb_mem hglob huα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩))]
            unfold unitEmb
            have hmul_emb : (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).1 *
                (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩
                  ⟨α.unit huα (𝒢.dom g), α.unit_mem huα (𝒢.dom g)⟩).1 =
                (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).1 := by
              have hm := (congrArg Subtype.val
                (map_mul (hglob.emb ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩) d
                  ⟨α.unit huα (𝒢.dom g), α.unit_mem huα (𝒢.dom g)⟩)).symm
              have hdu : d * ⟨α.unit huα (𝒢.dom g), α.unit_mem huα (𝒢.dom g)⟩ = d :=
                Subtype.ext (α.mul_unit_of_mem huα d.2)
              rwa [hdu] at hm
            exact β.actVal_congr hmul_emb _ _
          have hval' := hval.trans hcoeff
          exact PartialSkewGroupoidRing.single_heq hmul_gm hval' _ _
        have hq_prod : qβ (PartialSkewGroupoidRing.single k (globDomGenVal hglob g d) hc_k) =
            qβ x₀ * embeddedOneR hglob huα * qβ y₀ := by
          change PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal _ = _
          dsimp only [qβ] at hx₀_fix ⊢
          rw [hx₀_fix, ← PartialSkewOrderedGroupoidRingOfIsGlobal.mk_mul, hprod_xy]
        exact AddSubgroup.subset_closure ⟨qβ x₀, qβ y₀, hq_prod⟩
      | zero =>
        refine ⟨(β.carrier h).zero_mem, ?_⟩
        change PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal _ ∈ S
        rw [PartialSkewGroupoidRing.single_zero, PartialSkewOrderedGroupoidRingOfIsGlobal.mk_zero]
        exact S.zero_mem
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        obtain ⟨hu₁, hS₁⟩ := ih₁
        obtain ⟨hu₂, hS₂⟩ := ih₂
        refine ⟨(β.carrier h).add_mem hu₁ hu₂, ?_⟩
        change PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal _ ∈ S
        rw [PartialSkewGroupoidRing.single_add h hu₁ hu₂,
          PartialSkewOrderedGroupoidRingOfIsGlobal.mk_add]
        exact S.add_mem hS₁ hS₂
      | neg u₁ _ ih₁ =>
        obtain ⟨hu₁, hS₁⟩ := ih₁
        refine ⟨(β.carrier h).neg_mem hu₁, ?_⟩
        have hneg : PartialSkewGroupoidRing.single h (-u₁) ((β.carrier h).neg_mem hu₁) =
            -PartialSkewGroupoidRing.single h u₁ hu₁ := by
          apply eq_neg_of_add_eq_zero_left
          rw [← PartialSkewGroupoidRing.single_add h ((β.carrier h).neg_mem hu₁) hu₁]
          exact (PartialSkewGroupoidRing.single_congr (neg_add_cancel u₁) _
            (β.carrier h).zero_mem).trans (PartialSkewGroupoidRing.single_zero h)
        change PartialSkewOrderedGroupoidRingOfIsGlobal.mk 𝒢 β hglob.isGlobal _ ∈ S
        rw [hneg, PartialSkewOrderedGroupoidRingOfIsGlobal.mk_neg]
        exact S.neg_mem hS₁
    obtain ⟨hb', hS⟩ := h_ind b.1 hb_add
    rwa [PartialSkewGroupoidRing.single_congr rfl b.2 hb']

/-- Consequently $T = B \ltimes_\beta^o \mathcal{G}$ is an idempotent ring ($T^2 = T$) whenever
$\mathcal{G}_0$ is finite and $\alpha$ is unital. -/
theorem isIdempotentRing_skewOrderedGlobal [Finite 𝒢.identities]
    (hglob : IsGlobalization hOG α B β) (huα : α.IsUnital) :
    PartialGroupoidAction.IsIdempotentRing
      (PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal) := by
  have _ : Fintype 𝒢.identities := Fintype.ofFinite 𝒢.identities
  intro t
  have ht : t ∈ AddSubgroup.closure
      {z : PartialSkewOrderedGroupoidRingOfIsGlobal 𝒢 β hglob.isGlobal |
        ∃ x y, z = x * embeddedOneR hglob huα * y} := by
    rw [skewMorita_full_ideal hglob huα]; trivial
  induction ht using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, y, rfl⟩ := hz
    exact ⟨1, fun _ ↦ x * embeddedOneR hglob huα, fun _ ↦ y, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨n₁, a₁, b₁, rfl⟩ := ih₁
    obtain ⟨n₂, a₂, b₂, rfl⟩ := ih₂
    refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_⟩
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right]
  | neg _ _ ih =>
    obtain ⟨n, a, b, rfl⟩ := ih
    exact ⟨n, fun i ↦ -a i, b, by simp [neg_mul, Finset.sum_neg_distrib]⟩

end OrderedQuotient

end SkewEmbedding

end Papers.arxiv_2402_16758
