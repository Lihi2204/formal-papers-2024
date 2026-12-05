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

public import Papers.arxiv_2402_16758.CanonicalIdeal

/-!
# Canonical Ordered Globalization: Existence and Local Units

Completes the canonical globalization construction and existence equivalence for partial ordered
actions of ordered groupoids on rings, together with local-unit and non-unitality properties of
the canonical globalization ring:
- Ambient globalization ring $B = \sum_{e \in \mathcal{G}_0} B_e$ (`canonTotal`).
- Canonical ordered global action $\beta = (B_g, \beta_g)_{g \in \mathcal{G}}$ on $B$
  (`canonicalGlobalization`, `isGlobalization_canonicalGlobalization`).
- Characterization of globalizable preunital partial ordered actions
  (`exists_globalization_iff_isUnital`): a preunital P.O. action $\alpha$ of an ordered groupoid
  $\mathcal{G}$ on a ring $A$ admits an ordered globalization if and only if $\alpha$ is unital.
- Local-unit and idempotency properties (`hasLocalUnits_canonicalGlobalization`,
  `isIdempotentRing_canonicalGlobalization`) and witness that $B$ need not be unital even when $A$
  is unital (`exists_nonUnital_canonicalGlobalization`).

## Main declarations
- `Papers.arxiv_2402_16758.canonTotal`
- `Papers.arxiv_2402_16758.canonicalGlobalization`
- `Papers.arxiv_2402_16758.isGlobalization_canonicalGlobalization`
- `Papers.arxiv_2402_16758.exists_globalization_iff_isUnital`
- `Papers.arxiv_2402_16758.hasLocalUnits_canonicalGlobalization`
- `Papers.arxiv_2402_16758.isIdempotentRing_canonicalGlobalization`
- `Papers.arxiv_2402_16758.exists_nonUnital_canonicalGlobalization`

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Section 3, Theorem 3.6 (`\label{teoglob}`, lines 241–376): `canonTotal`,
    `canonicalGlobalization`, `isGlobalization_canonicalGlobalization`,
    `exists_globalization_iff_isUnital`.
  - Section 3, Remark 3.7(i) (lines 380–381): `exists_nonUnital_canonicalGlobalization`.
  - Section 3, Remark 3.7(ii) (lines 382–383): `hasLocalUnits_canonicalGlobalization`,
    `isIdempotentRing_canonicalGlobalization`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid

universe u v

section CanonicalProof

variable {G : Type u} {𝒢 : PartialGroupoid G} [PartialOrder G]
  (hOG : 𝒢.IsOrderedGroupoid) {A : Type v} [NonUnitalRing A]
  (α : PartialOrderedAction 𝒢 A) (hα : α.IsUnital)

private lemma canonTotal_addSup_mul_mem {x y : G → A}
    (hx : x ∈ ⨆ e : 𝒢.identities, (canonCarrier hOG α hα e.1).toAddSubgroup)
    (hy : y ∈ ⨆ e : 𝒢.identities, (canonCarrier hOG α hα e.1).toAddSubgroup) :
    x * y ∈ ⨆ e : 𝒢.identities, (canonCarrier hOG α hα e.1).toAddSubgroup := by
  let S := ⨆ e : 𝒢.identities, (canonCarrier hOG α hα e.1).toAddSubgroup
  refine AddSubgroup.iSup_induction
    (fun e : 𝒢.identities ↦ (canonCarrier hOG α hα e.1).toAddSubgroup) hx
    (C := fun z ↦ z * y ∈ S) ?_ ?_ ?_
  · intro e₁ a ha₁
    refine AddSubgroup.iSup_induction
      (fun e : 𝒢.identities ↦ (canonCarrier hOG α hα e.1).toAddSubgroup) hy
      (C := fun w ↦ a * w ∈ S) ?_ ?_ ?_
    · intro e₂ b hb₂
      exact AddSubgroup.mem_iSup_of_mem e₁
        (canonCarrier_mul_mem_both hOG α hα e₁.1 e₂.1 ha₁ hb₂).1
    · rw [mul_zero]; exact S.zero_mem
    · intro u v ihu ihv; rw [_root_.mul_add]; exact S.add_mem ihu ihv
  · rw [zero_mul]; exact S.zero_mem
  · intro u v ihu ihv
    rw [_root_.add_mul]
    exact S.add_mem ihu ihv

/-- Ambient globalization ring $B = \sum_{e \in \mathcal{G}_0} B_e \subseteq
\mathcal{F}(\mathcal{G}, A)$. -/
noncomputable def canonTotal : NonUnitalSubring (G → A) :=
  ⨆ e : 𝒢.identities, canonCarrier hOG α hα e.1

lemma canonCarrier_le_canonTotal (g : G) :
    canonCarrier hOG α hα g ≤ canonTotal hOG α hα := by
  rw [canonCarrier_eq_ran]
  exact le_iSup (fun e : 𝒢.identities ↦ canonCarrier hOG α hα e.1)
    ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩

lemma canonTotal_eq_addSup :
    (canonTotal hOG α hα).toAddSubgroup =
      ⨆ e : 𝒢.identities, (canonCarrier hOG α hα e.1).toAddSubgroup := by
  let S_add : AddSubgroup (G → A) :=
    ⨆ e : 𝒢.identities, (canonCarrier hOG α hα e.1).toAddSubgroup
  let S_ring : NonUnitalSubring (G → A) :=
    { carrier := (S_add : Set (G → A))
      zero_mem' := S_add.zero_mem
      add_mem' := fun ha hb ↦ S_add.add_mem ha hb
      neg_mem' := fun ha ↦ S_add.neg_mem ha
      mul_mem' := fun {a b} ha hb ↦ canonTotal_addSup_mul_mem hOG α hα ha hb }
  have h1 : canonTotal hOG α hα ≤ S_ring :=
    iSup_le fun e _ hx ↦ AddSubgroup.mem_iSup_of_mem e hx
  have h2 : S_add ≤ (canonTotal hOG α hα).toAddSubgroup :=
    iSup_le fun e _ hx ↦ canonCarrier_le_canonTotal hOG α hα e.1 hx
  exact le_antisymm h1 h2

lemma canonCarrier_ideal_of_canonTotal (g : G) {x y : G → A}
    (hx : x ∈ canonTotal hOG α hα) (hy : y ∈ canonCarrier hOG α hα g) :
    x * y ∈ canonCarrier hOG α hα g ∧ y * x ∈ canonCarrier hOG α hα g := by
  have hx_add : x ∈ ⨆ e : 𝒢.identities, (canonCarrier hOG α hα e.1).toAddSubgroup := by
    rw [← canonTotal_eq_addSup hOG α hα]; exact hx
  refine AddSubgroup.iSup_induction
    (fun e : 𝒢.identities ↦ (canonCarrier hOG α hα e.1).toAddSubgroup) hx_add
    (C := fun z ↦ z * y ∈ canonCarrier hOG α hα g ∧ y * z ∈ canonCarrier hOG α hα g) ?_ ?_ ?_
  · intro e a ha
    exact ⟨(canonCarrier_mul_mem_both hOG α hα e.1 g ha hy).2,
      (canonCarrier_mul_mem_both hOG α hα g e.1 hy ha).1⟩
  · rw [zero_mul, mul_zero]
    exact ⟨(canonCarrier hOG α hα g).zero_mem, (canonCarrier hOG α hα g).zero_mem⟩
  · intro u v ihu ihv
    rw [_root_.add_mul, _root_.mul_add]
    exact ⟨(canonCarrier hOG α hα g).add_mem ihu.1 ihv.1,
      (canonCarrier hOG α hα g).add_mem ihu.2 ihv.2⟩

/-- Lift of `canonCarrier g` to a `NonUnitalSubring` of `↥(canonTotal hOG α hα)`. -/
noncomputable def canonTotalCarrier (g : G) : NonUnitalSubring ↥(canonTotal hOG α hα) where
  carrier := {f : ↥(canonTotal hOG α hα) | f.1 ∈ canonCarrier hOG α hα g}
  zero_mem' := (canonCarrier hOG α hα g).zero_mem
  add_mem' ha hb := (canonCarrier hOG α hα g).add_mem ha hb
  neg_mem' ha := (canonCarrier hOG α hα g).neg_mem ha
  mul_mem' ha hb := (canonCarrier hOG α hα g).mul_mem ha hb

lemma mem_canonTotalCarrier (g : G) (f : ↥(canonTotal hOG α hα)) :
    f ∈ canonTotalCarrier hOG α hα g ↔ f.1 ∈ canonCarrier hOG α hα g :=
  Iff.rfl

private lemma canonTotal_iSup_identities :
    (⨆ (e : G) (_ : 𝒢.IsIdentity e), (canonTotalCarrier hOG α hα e).toAddSubgroup) = ⊤ := by
  apply le_antisymm le_top
  rintro ⟨x, hx⟩ _
  have hx_add : x ∈ ⨆ e : 𝒢.identities, (canonCarrier hOG α hα e.1).toAddSubgroup := by
    rw [← canonTotal_eq_addSup hOG α hα]; exact hx
  exact (AddSubgroup.iSup_induction
    (fun e : 𝒢.identities ↦ (canonCarrier hOG α hα e.1).toAddSubgroup)
    hx_add
    (C := fun z ↦ ∃ hz : z ∈ canonTotal hOG α hα,
      (⟨z, hz⟩ : ↥(canonTotal hOG α hα)) ∈
        ⨆ (e : G) (_ : 𝒢.IsIdentity e), (canonTotalCarrier hOG α hα e).toAddSubgroup)
    (fun e y hy ↦ ⟨canonCarrier_le_canonTotal hOG α hα e.1 hy,
      AddSubgroup.mem_iSup_of_mem e.1 (AddSubgroup.mem_iSup_of_mem e.2 hy)⟩)
    ⟨(canonTotal hOG α hα).zero_mem, AddSubgroup.zero_mem _⟩
    (fun _ _ ⟨hu, ihu⟩ ⟨hv, ihv⟩ ↦
      ⟨(canonTotal hOG α hα).add_mem hu hv, AddSubgroup.add_mem _ ihu ihv⟩)).2

private noncomputable def canonTotalActEquiv (g : G) :
    canonTotalCarrier hOG α hα (𝒢.inv g) ≃+* canonTotalCarrier hOG α hα g where
  toFun f :=
    ⟨⟨ambientActVal hOG g f.1.1,
      canonCarrier_le_canonTotal hOG α hα g
        (ambientActVal_mem_canonCarrier hOG α hα g f.2)⟩,
     ambientActVal_mem_canonCarrier hOG α hα g f.2⟩
  invFun f :=
    ⟨⟨ambientActVal hOG (𝒢.inv g) f.1.1,
      canonCarrier_le_canonTotal hOG α hα (𝒢.inv g)
        (ambientActVal_mem_canonCarrier hOG α hα (𝒢.inv g) (by rw [𝒢.inv_inv]; exact f.2))⟩,
     ambientActVal_mem_canonCarrier hOG α hα (𝒢.inv g) (by rw [𝒢.inv_inv]; exact f.2)⟩
  left_inv f := Subtype.ext (Subtype.ext
    (ambientActVal_inv_apply hOG g
      (canonCarrier_le_ambientCarrier hOG α hα (𝒢.inv g) f.2)))
  right_inv f := Subtype.ext (Subtype.ext
    (by
      have hf_amb : f.1.1 ∈ ambientCarrier 𝒢 A (𝒢.inv (𝒢.inv g)) := by
        rw [𝒢.inv_inv]; exact canonCarrier_le_ambientCarrier hOG α hα g f.2
      have h := ambientActVal_inv_apply hOG (𝒢.inv g) hf_amb
      rwa [𝒢.inv_inv] at h))
  map_mul' f₁ f₂ := Subtype.ext (Subtype.ext (ambientActVal_mul hOG g f₁.1.1 f₂.1.1))
  map_add' f₁ f₂ := Subtype.ext (Subtype.ext (ambientActVal_add hOG g f₁.1.1 f₂.1.1))

private lemma canonTotalActEquiv_val (g : G) (f : canonTotalCarrier hOG α hα (𝒢.inv g)) :
    ((canonTotalActEquiv hOG α hα g f).1 : ↥(canonTotal hOG α hα)).1 =
      ambientActVal hOG g f.1.1 := by
  unfold canonTotalActEquiv; rfl

/-- The canonical ordered global action $\beta = (B_g, \beta_g)_{g \in \mathcal{G}}$ on the ring
$B = \sum_{e \in \mathcal{G}_0} B_e \subseteq \mathcal{F}(\mathcal{G}, A)$ associated to a unital
partial ordered action $\alpha$. -/
noncomputable def canonicalGlobalization :
    PartialOrderedAction 𝒢 ↥(canonTotal hOG α hα) where
  carrier := canonTotalCarrier hOG α hα
  act := canonTotalActEquiv hOG α hα
  ran_ideal _ {x _} ha := canonCarrier_ideal_of_canonTotal hOG α hα (𝒢.ran _) x.2 ha
  le_ran g {a} ha := by
    change a.1 ∈ canonCarrier hOG α hα (𝒢.ran g)
    rw [← canonCarrier_eq_ran hOG α hα g]
    exact ha
  ideal_ran g {x _} _ ha := canonCarrier_ideal_of_canonTotal hOG α hα g x.2 ha
  act_id {e} he a := by
    apply Subtype.ext
    have h1 := canonTotalActEquiv_val hOG α hα e a
    exact h1.trans (ambientActVal_id hOG he
      (canonCarrier_le_ambientCarrier hOG α hα (𝒢.inv e) a.2))
  iSup_identities := canonTotal_iSup_identities hOG α hα
  preimage_subset {g h} hgh {a} ha _ := by
    change a.1 ∈ canonCarrier hOG α hα (𝒢.inv (𝒢.mul g h hgh))
    rw [canonCarrier_eq_ran, 𝒢.ran_inv, 𝒢.dom_mul hgh, ← 𝒢.ran_inv h, ← canonCarrier_eq_ran]
    exact ha
  act_comp {g h} hgh {a} _ _ _ := by
    apply Subtype.ext
    rw [canonTotalActEquiv_val, canonTotalActEquiv_val, canonTotalActEquiv_val]
    exact ambientActVal_mul_apply hOG hgh a.1
  carrier_mono {g h} hgh _ ha := canonCarrier_mono hOG α hα hgh ha
  act_mono {g h} hgh {a} ha _ := by
    apply Subtype.ext
    rw [canonTotalActEquiv_val, canonTotalActEquiv_val]
    exact ambientActVal_eq_of_le hOG hgh
      (canonCarrier_le_ambientCarrier hOG α hα (𝒢.inv g) ha)

lemma canonicalGlobalization_carrier (g : G) :
    (canonicalGlobalization hOG α hα).carrier g = canonTotalCarrier hOG α hα g := by
  unfold canonicalGlobalization; rfl

lemma canonicalGlobalization_isGlobal :
    (canonicalGlobalization hOG α hα).IsGlobal := by
  intro g
  ext f
  rw [canonicalGlobalization_carrier, canonicalGlobalization_carrier,
    mem_canonTotalCarrier, mem_canonTotalCarrier, canonCarrier_eq_ran]

lemma canonicalGlobalization_actVal {g : G} {x : ↥(canonTotal hOG α hα)}
    (hx : x ∈ (canonicalGlobalization hOG α hα).carrier (𝒢.inv g)) :
    ((canonicalGlobalization hOG α hα).actVal g x hx).1 = ambientActVal hOG g x.1 := by
  rw [PartialGroupoidAction.actVal_def]; unfold canonicalGlobalization canonTotalActEquiv; rfl

private noncomputable def canonTotalEmb (e : 𝒢.identities) :
    α.carrier e.1 →ₙ+* (canonicalGlobalization hOG α hα).carrier e.1 where
  toFun a :=
    ⟨⟨canonEmbFun α hα e a,
      canonCarrier_le_canonTotal hOG α hα e.1
        (canonEmbFun_mem_canonCarrier hOG α hα e a)⟩,
     by
       rw [canonicalGlobalization_carrier, mem_canonTotalCarrier]
       exact canonEmbFun_mem_canonCarrier hOG α hα e a⟩
  map_zero' := Subtype.ext (Subtype.ext (canonEmbFun_zero α hα e))
  map_add' a b := Subtype.ext (Subtype.ext (canonEmbFun_add α hα e a b))
  map_mul' a b := Subtype.ext (Subtype.ext (canonEmbFun_mul α hα e a b))

private lemma canonTotalEmb_val (e : 𝒢.identities) (a : α.carrier e.1) :
    ((canonTotalEmb hOG α hα e a).1 : ↥(canonTotal hOG α hα)).1 = canonEmbFun α hα e a := by
  unfold canonTotalEmb; rfl

/-- Canonical ordered globalization structure witnessing that `canonicalGlobalization hOG α hα`
is an ordered globalization of a unital partial ordered action $\alpha$. -/
noncomputable def isGlobalization_canonicalGlobalization :
    IsGlobalization hOG α ↥(canonTotal hOG α hα) (canonicalGlobalization hOG α hα) where
  isGlobal := canonicalGlobalization_isGlobal hOG α hα
  emb := canonTotalEmb hOG α hα
  emb_injective e _ _ hab :=
    canonEmbFun_injective α hα e (congrArg (fun z ↦ z.1.1) hab)
  emb_ideal e b a := by
    have hb : b.1.1 ∈ canonCarrier hOG α hα e.1 := b.2
    have hi := canonEmb_ideal hOG α hα e hb a
    refine ⟨?_, ?_⟩
    · obtain ⟨a', ha'⟩ := hi.1
      refine ⟨a', Subtype.ext (Subtype.ext ?_)⟩
      rw [canonTotalEmb_val]
      exact ha'
    · obtain ⟨a', ha'⟩ := hi.2
      refine ⟨a', Subtype.ext (Subtype.ext ?_)⟩
      rw [canonTotalEmb_val]
      exact ha'
  emb_carrier g := by
    ext ⟨⟨b, hb_tot⟩, hb_car⟩
    have hb_car' : b ∈ canonCarrier hOG α hα (𝒢.ran g) := hb_car
    have h0 := canonEmb_carrier hOG α hα g
    have hiff := Set.ext_iff.mp h0 ⟨b, hb_car'⟩
    constructor
    · rintro ⟨a, ha, h_eq⟩
      obtain ⟨⟨a', ha'⟩, ⟨d, hd⟩⟩ := hiff.mp ⟨a, ha, by
        apply Subtype.ext
        have h1 := congrArg (fun z ↦ z.1.1) h_eq
        rwa [canonTotalEmb_val] at h1⟩
      have ha_val : canonEmbFun α hα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a' = b :=
        congrArg Subtype.val ha'
      refine ⟨⟨a', Subtype.ext (Subtype.ext
        ((canonTotalEmb_val hOG α hα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a').trans ha_val))⟩,
        ⟨d, Subtype.ext ?_⟩⟩
      rw [canonicalGlobalization_actVal, canonTotalEmb_val, ← canonEmb_apply]
      exact hd
    · rintro ⟨⟨a', ha'⟩, ⟨d, hd⟩⟩
      have heq1 : (⟨canonEmbFun α hα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a',
          canonEmbFun_mem_canonCarrier hOG α hα ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩ a'⟩ :
            canonCarrier hOG α hα (𝒢.ran g)) = ⟨b, hb_car'⟩ := by
        apply Subtype.ext
        have h1 := congrArg (fun z ↦ z.1.1) ha'
        rwa [canonTotalEmb_val] at h1
      have heq2 : ambientActVal hOG g
          (canonEmb α hα ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩ d).1 = b := by
        have h1 := congrArg Subtype.val hd
        rwa [canonicalGlobalization_actVal, canonTotalEmb_val, ← canonEmb_apply] at h1
      obtain ⟨a, ha, ha_eq⟩ := hiff.mpr ⟨⟨a', heq1⟩, ⟨d, heq2⟩⟩
      refine ⟨a, ha, Subtype.ext (Subtype.ext ?_)⟩
      rw [canonTotalEmb_val]
      exact congrArg Subtype.val ha_eq
  emb_equivariant g a ha := by
    apply Subtype.ext
    rw [canonicalGlobalization_actVal, canonTotalEmb_val, canonTotalEmb_val,
      ← canonEmb_apply, ← canonEmb_apply]
    exact canonEmb_equivariant hOG α hα g a ha
  span_eq g := by
    let Gen : Set ↥(canonTotal hOG α hα) :=
      {b : ↥(canonTotal hOG α hα) |
        ∃ (h : G) (_ : 𝒢.ran h ≤ 𝒢.ran g) (d : α.carrier (𝒢.dom h)),
          b = (canonicalGlobalization hOG α hα).actVal h
            (canonTotalEmb hOG α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1
            (mem_inv_of_mem_dom_id
              (canonicalGlobalization hOG α hα).toPartialGroupoidAction
              (canonicalGlobalization_isGlobal hOG α hα) h
              (canonTotalEmb hOG α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).2)}
    apply le_antisymm
    · intro x hx
      have hx' : x.1 ∈ (canonCarrier hOG α hα g).toAddSubgroup := by
        change x ∈ (canonicalGlobalization hOG α hα).carrier g at hx
        rwa [canonicalGlobalization_carrier, mem_canonTotalCarrier] at hx
      rw [canonCarrier_toAddSubgroup_eq hOG α hα g] at hx'
      have h_ind : ∀ (y : G → A),
          y ∈ AddSubgroup.closure
            {f : G → A | ∃ (h : G) (_ : 𝒢.ran h ≤ 𝒢.ran g) (d : α.carrier (𝒢.dom h)),
              f = ambientActVal hOG h (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1} →
          ∃ (hy_tot : y ∈ canonTotal hOG α hα),
            (⟨y, hy_tot⟩ : ↥(canonTotal hOG α hα)) ∈ AddSubgroup.closure Gen := by
        intro y hy
        induction hy using AddSubgroup.closure_induction with
        | mem z hz =>
          obtain ⟨h, hrh, d, rfl⟩ := hz
          refine ⟨canonCarrier_le_canonTotal hOG α hα g (subset_canonCarrier hOG α hα hrh d), ?_⟩
          refine AddSubgroup.subset_closure ⟨h, hrh, d, Subtype.ext ?_⟩
          rw [canonicalGlobalization_actVal, canonTotalEmb_val, ← canonEmb_apply]
        | zero => exact ⟨(canonTotal hOG α hα).zero_mem, AddSubgroup.zero_mem _⟩
        | add u v _ _ ihu ihv =>
          obtain ⟨hu_tot, ihu'⟩ := ihu
          obtain ⟨hv_tot, ihv'⟩ := ihv
          exact ⟨(canonTotal hOG α hα).add_mem hu_tot hv_tot,
            AddSubgroup.add_mem _ ihu' ihv'⟩
        | neg u _ ihu =>
          obtain ⟨hu_tot, ihu'⟩ := ihu
          exact ⟨(canonTotal hOG α hα).neg_mem hu_tot, AddSubgroup.neg_mem _ ihu'⟩
      obtain ⟨_, hx_mem⟩ := h_ind x.1 hx'
      exact hx_mem
    · intro x hx
      induction hx using AddSubgroup.closure_induction with
      | mem b hb =>
        obtain ⟨h, hrh, d, hb_eq⟩ := hb
        change b ∈ (canonicalGlobalization hOG α hα).carrier g
        rw [canonicalGlobalization_carrier, mem_canonTotalCarrier]
        have h_eq' : b.1 = ambientActVal hOG h
            (canonEmb α hα ⟨𝒢.dom h, 𝒢.isIdentity_dom h⟩ d).1 := by
          have h1 := congrArg Subtype.val hb_eq
          rwa [canonicalGlobalization_actVal, canonTotalEmb_val, ← canonEmb_apply] at h1
        rw [h_eq']
        exact subset_canonCarrier hOG α hα hrh d
      | zero => exact ((canonicalGlobalization hOG α hα).carrier g).zero_mem
      | add _ _ _ _ ih₁ ih₂ =>
        exact ((canonicalGlobalization hOG α hα).carrier g).add_mem ih₁ ih₂
      | neg _ _ ih =>
        exact ((canonicalGlobalization hOG α hα).carrier g).neg_mem ih

/-- A preunital partial ordered action $\alpha$ of an ordered groupoid $\mathcal{G}$ on a ring $A$
admits an ordered globalization if and only if $\alpha$ is unital. -/
theorem exists_globalization_iff_isUnital (hp : α.IsPreunital) :
    (∃ (B : Type (max u v)) (_ : NonUnitalRing B) (β : PartialOrderedAction 𝒢 B),
      Nonempty (IsGlobalization hOG α B β)) ↔ α.IsUnital :=
  ⟨fun ⟨_, _, _, ⟨hglob⟩⟩ ↦ isUnital_of_isGlobalization hOG hp hglob,
   fun hu ↦ ⟨↥(canonTotal hOG α hu), inferInstance, canonicalGlobalization hOG α hu,
     ⟨isGlobalization_canonicalGlobalization hOG α hu⟩⟩⟩

private lemma join_local_units {R : Type*} [NonUnitalRing R]
    {E : Set R} (hE : ∀ e ∈ E, e * e = e ∧ ∀ a : R, e * a = a * e)
    (hjoin : ∀ u₁ ∈ E, ∀ u₂ ∈ E, u₁ + u₂ - u₁ * u₂ ∈ E)
    {x y : R} (hx : ∃ u₁ ∈ E, u₁ * x = x) (hy : ∃ u₂ ∈ E, u₂ * y = y) :
    ∃ u ∈ E, u * (x + y) = x + y := by
  obtain ⟨u₁, hu₁, huv₁⟩ := hx
  obtain ⟨u₂, hu₂, huv₂⟩ := hy
  refine ⟨u₁ + u₂ - u₁ * u₂, hjoin u₁ hu₁ u₂ hu₂, ?_⟩
  have h1c := (hE u₁ hu₁).2
  calc (u₁ + u₂ - u₁ * u₂) * (x + y)
      = (u₁ * x + u₂ * x - (u₁ * u₂) * x) + (u₁ * y + u₂ * y - u₁ * (u₂ * y)) := by
          rw [mul_add, sub_mul, add_mul, sub_mul, add_mul, _root_.mul_assoc u₁ u₂ y]
    _ = (x + u₂ * x - (u₂ * u₁) * x) + (u₁ * y + y - u₁ * y) := by
          rw [huv₁, huv₂, h1c u₂]
    _ = (x + u₂ * x - u₂ * (u₁ * x)) + (u₁ * y + y - u₁ * y) := by
          rw [_root_.mul_assoc u₂ u₁ x]
    _ = x + y := by rw [huv₁]; abel

/-- The canonical globalization ring $B = \sum_{e \in \mathcal{G}_0} B_e$ has local units. -/
theorem hasLocalUnits_canonicalGlobalization :
    PartialGroupoidAction.HasLocalUnits ↥(canonTotal hOG α hα) := by
  let E : Set ↥(canonTotal hOG α hα) :=
    {u : ↥(canonTotal hOG α hα) | u * u = u ∧ ∀ a : ↥(canonTotal hOG α hα), u * a = a * u}
  have hE_join : ∀ u₁ ∈ E, ∀ u₂ ∈ E, u₁ + u₂ - u₁ * u₂ ∈ E := by
    intro u₁ hu₁ u₂ hu₂
    have hc : u₁ * u₂ = u₂ * u₁ := hu₁.2 u₂
    refine ⟨?_, fun z ↦ ?_⟩
    · calc (u₁ + u₂ - u₁ * u₂) * (u₁ + u₂ - u₁ * u₂)
          = u₁ * u₁ + u₂ * u₁ - u₁ * (u₂ * u₁) +
            (u₁ * u₂ + u₂ * u₂ - u₁ * (u₂ * u₂)) -
            (u₁ * (u₁ * u₂) + u₂ * (u₁ * u₂) - u₁ * (u₂ * (u₁ * u₂))) := by
              simp only [sub_mul, add_mul, mul_sub, mul_add, _root_.mul_assoc]
        _ = u₁ + u₁ * u₂ - u₁ * (u₁ * u₂) +
            (u₁ * u₂ + u₂ - u₁ * u₂) -
            (u₁ * u₂ + u₁ * (u₂ * u₂) - u₁ * (u₁ * (u₂ * u₂))) := by
              rw [hu₁.1, hu₂.1, hc, ← _root_.mul_assoc u₂ u₂ u₁, hu₂.1, ← hc,
                ← _root_.mul_assoc u₁ u₁ u₂, hu₁.1]
        _ = u₁ + u₂ - u₁ * u₂ := by
              rw [hu₂.1, ← _root_.mul_assoc u₁ u₁ u₂, hu₁.1]; abel
    · calc (u₁ + u₂ - u₁ * u₂) * z = u₁ * z + u₂ * z - u₁ * (u₂ * z) := by
            rw [sub_mul, add_mul, _root_.mul_assoc]
        _ = z * u₁ + z * u₂ - (z * u₂) * u₁ := by rw [hu₁.2 z, hu₂.2 z, hu₁.2 (z * u₂)]
        _ = z * (u₁ + u₂ - u₁ * u₂) := by
            rw [mul_sub, mul_add, _root_.mul_assoc z u₂ u₁, ← hc, ← _root_.mul_assoc]
  refine ⟨E, fun _ hu ↦ hu, fun b ↦ ?_⟩
  have hb_add : b.1 ∈ ⨆ e : 𝒢.identities, (canonCarrier hOG α hα e.1).toAddSubgroup := by
    rw [← canonTotal_eq_addSup hOG α hα]; exact b.2
  have hres := AddSubgroup.iSup_induction
    (fun e : 𝒢.identities ↦ (canonCarrier hOG α hα e.1).toAddSubgroup) hb_add
    (C := fun z ↦ ∃ (hz : z ∈ canonTotal hOG α hα),
      ∃ u ∈ E, u * (⟨z, hz⟩ : ↥(canonTotal hOG α hα)) = ⟨z, hz⟩)
    (fun e x hx ↦ by
      induction hx using canonCarrier_induction hOG α hα e.1 with
      | mem h hrh d =>
        have huh_car : canonUnit hOG α hα h ∈ canonCarrier hOG α hα h :=
          canonUnit_mem_canonCarrier hOG α hα h
        let uh : ↥(canonTotal hOG α hα) :=
          ⟨canonUnit hOG α hα h, canonCarrier_le_canonTotal hOG α hα h huh_car⟩
        have huh_idem : uh * uh = uh :=
          Subtype.ext (canonUnit_mul_self hOG α hα h)
        have huh_cent : ∀ a : ↥(canonTotal hOG α hα), uh * a = a * uh := by
          intro a
          apply Subtype.ext
          ext k
          simp only [MulMemClass.coe_mul, Pi.mul_apply]
          by_cases hrk : 𝒢.ran k = 𝒢.ran h
          · have h1 := canonUnit_apply_of_ran_eq hOG α hα h hrk
            change canonUnit hOG α hα h k * a.1 k = a.1 k * canonUnit hOG α hα h k
            rw [h1]
            exact (α.unit_central_idempotent hα _).2 (a.1 k)
          · have h0 : canonUnit hOG α hα h k = 0 :=
              canonUnit_apply_of_ran_ne hOG α hα h hrk
            change canonUnit hOG α hα h k * a.1 k = a.1 k * canonUnit hOG α hα h k
            rw [h0, zero_mul, mul_zero]
        have htot := canonCarrier_le_canonTotal hOG α hα e.1
          (subset_canonCarrier hOG α hα hrh d)
        have hmul : uh * ⟨_, htot⟩ = ⟨_, htot⟩ :=
          Subtype.ext (canonUnit_mul_canonGen hOG α hα h d)
        exact ⟨htot, uh, ⟨huh_idem, huh_cent⟩, hmul⟩
      | zero =>
        exact ⟨(canonTotal hOG α hα).zero_mem, 0,
          ⟨zero_mul 0, fun a ↦ by rw [zero_mul, mul_zero]⟩, mul_zero 0⟩
      | add _ _ _ _ ihu ihv =>
        obtain ⟨hu_tot, ihu'⟩ := ihu
        obtain ⟨hv_tot, ihv'⟩ := ihv
        exact ⟨(canonTotal hOG α hα).add_mem hu_tot hv_tot,
          join_local_units (fun _ h ↦ h) hE_join ihu' ihv'⟩
      | neg u _ ihu =>
        obtain ⟨hu_tot, u₁, hu₁, huv₁⟩ := ihu
        exact ⟨(canonTotal hOG α hα).neg_mem hu_tot, u₁, hu₁,
          (mul_neg u₁ ⟨u, hu_tot⟩).trans (congrArg Neg.neg huv₁)⟩
      | mul u v _ hv ihu _ =>
        obtain ⟨hu_tot, u₁, hu₁, huv₁⟩ := ihu
        have hv_tot := canonCarrier_le_canonTotal hOG α hα e.1 hv
        exact ⟨(canonTotal hOG α hα).mul_mem hu_tot hv_tot, u₁, hu₁,
          ((_root_.mul_assoc u₁ ⟨u, hu_tot⟩ ⟨v, hv_tot⟩).symm).trans (congrArg (· * _) huv₁)⟩)
    ⟨(canonTotal hOG α hα).zero_mem, 0,
      ⟨zero_mul 0, fun a ↦ by rw [zero_mul, mul_zero]⟩, mul_zero 0⟩
    (fun _ _ ihu ihv ↦ by
      obtain ⟨hu_tot, ihu'⟩ := ihu
      obtain ⟨hv_tot, ihv'⟩ := ihv
      exact ⟨(canonTotal hOG α hα).add_mem hu_tot hv_tot,
        join_local_units (fun _ h ↦ h) hE_join ihu' ihv'⟩)
  exact hres.2

/-- Because `canonTotal hOG α hα` has local units, it is an idempotent ring ($B^2 = B$). -/
theorem isIdempotentRing_canonicalGlobalization :
    PartialGroupoidAction.IsIdempotentRing ↥(canonTotal hOG α hα) :=
  (hasLocalUnits_canonicalGlobalization hOG α hα).isIdempotentRing

end CanonicalProof

/-! ### Non-Unitality Witness for the Canonical Globalization Ring -/

section NonUnitalWitness

private structure DiscNat where
  val : ℕ
  deriving DecidableEq

private instance instPartialOrderDiscNat : PartialOrder DiscNat where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

private lemma isPartialIdentity_discNat (g : DiscNat) :
    IsPartialIdentity (fun x y : DiscNat ↦ if x = y then some x else none) g :=
  ⟨fun y hk ↦ by
     dsimp only at hk ⊢; split_ifs at hk ⊢ with h
     · exact congrArg some h
     · simp at hk,
   fun y hk ↦ by
     dsimp only at hk ⊢; split_ifs at hk ⊢ with h
     · rfl
     · simp at hk⟩

private def discNatPG : PartialGroupoid DiscNat where
  mul? x y := if x = y then some x else none
  mul?_assoc g h l := by
    by_cases hhl : h = l <;> by_cases hgh : g = h <;> simp_all
  comp_assoc_iff g h l := by
    by_cases hhl : h = l <;> by_cases hgh : g = h <;> simp_all
  exists_left_right_id g :=
    ⟨⟨g, isPartialIdentity_discNat g, by simp⟩,
     ⟨g, isPartialIdentity_discNat g, by simp⟩⟩
  exists_inv g :=
    ⟨g, ⟨g, isPartialIdentity_discNat g, by simp⟩,
        ⟨g, isPartialIdentity_discNat g, by simp⟩⟩

private lemma discNatPG_isIdentity (g : DiscNat) : discNatPG.IsIdentity g :=
  isPartialIdentity_discNat g

private lemma discNatPG_dom (g : DiscNat) : discNatPG.dom g = g :=
  discNatPG.dom_eq_of_isIdentity (discNatPG_isIdentity g)

private lemma discNatPG_ran (g : DiscNat) : discNatPG.ran g = g :=
  discNatPG.ran_eq_of_isIdentity (discNatPG_isIdentity g)

private lemma discNatPG_inv (g : DiscNat) : discNatPG.inv g = g :=
  discNatPG.inv_eq_of_isIdentity (discNatPG_isIdentity g)

private lemma discNatPG_isOrderedGroupoid : discNatPG.IsOrderedGroupoid := by
  refine ⟨fun x y hxy ↦ ?_, fun x y u v hxy huv hxu hyv ↦ ?_, fun x e _ he ↦ ?_⟩
  · change x = y at hxy; subst hxy; exact le_rfl
  · change x = u at hxu; change y = v at hyv
    subst hxu; subst hyv; exact le_rfl
  · change e = discNatPG.dom x at he
    rw [discNatPG_dom] at he; subst he
    exact ⟨e, ⟨le_rfl, discNatPG_dom e⟩, fun y hy ↦ hy.1⟩

private noncomputable def discNatAction : PartialOrderedAction discNatPG ℤ where
  carrier _ := ⊤
  act _ := RingEquiv.refl _
  ran_ideal _ := fun ⦃_ _⦄ _ ↦ ⟨trivial, trivial⟩
  le_ran _ := le_rfl
  ideal_ran _ := fun ⦃_ _⦄ _ _ ↦ ⟨trivial, trivial⟩
  act_id := fun ⦃_⦄ _ _ ↦ rfl
  iSup_identities := eq_top_iff.mpr
    (le_iSup₂_of_le ⟨0⟩ (discNatPG_isIdentity ⟨0⟩) le_rfl)
  preimage_subset := fun ⦃_ _⦄ _ ⦃_⦄ _ _ ↦ trivial
  act_comp := fun ⦃_ _⦄ _ ⦃_⦄ _ _ _ ↦ rfl
  carrier_mono := fun ⦃_ _⦄ _ ↦ le_rfl
  act_mono := fun ⦃_ _⦄ _ ⦃_⦄ _ _ ↦ rfl

private lemma discNatAction_isUnital : discNatAction.IsUnital :=
  fun _ ↦ ⟨1, trivial, fun a _ ↦ ⟨one_mul a, mul_one a⟩⟩

/-- The canonical globalization ring $B = \sum_{e \in \mathcal{G}_0} B_e$ need not have a
multiplicative identity element, even when the base ring $A$ is unital. -/
theorem exists_nonUnital_canonicalGlobalization :
    ∃ (G : Type) (𝒢 : PartialGroupoid G) (_ : PartialOrder G) (hOG : 𝒢.IsOrderedGroupoid)
      (A : Type) (_ : Ring A) (α : PartialOrderedAction 𝒢 A) (hα : α.IsUnital),
      ¬ ∃ u : ↥(canonTotal hOG α hα), ∀ x : ↥(canonTotal hOG α hα), u * x = x ∧ x * u = x := by
  refine ⟨DiscNat, discNatPG, inferInstance, discNatPG_isOrderedGroupoid, ℤ, inferInstance,
    discNatAction, discNatAction_isUnital, ?_⟩
  rintro ⟨u, hu⟩
  have hsupp : ∀ f ∈ canonTotal discNatPG_isOrderedGroupoid discNatAction discNatAction_isUnital,
      ∃ N : ℕ, ∀ k : DiscNat, N < k.val → f k = 0 := by
    intro f hf
    have hf_add : f ∈ ⨆ e : discNatPG.identities,
        (canonCarrier discNatPG_isOrderedGroupoid discNatAction
          discNatAction_isUnital e.1).toAddSubgroup := by
      rw [← canonTotal_eq_addSup]; exact hf
    refine AddSubgroup.iSup_induction
      (fun e : discNatPG.identities ↦
        (canonCarrier discNatPG_isOrderedGroupoid discNatAction
          discNatAction_isUnital e.1).toAddSubgroup)
      hf_add
      (C := fun z ↦ ∃ N : ℕ, ∀ k : DiscNat, N < k.val → z k = 0) ?_ ?_ ?_
    · intro e x hx
      refine ⟨e.1.val, ?_⟩
      induction hx using canonCarrier_induction
        discNatPG_isOrderedGroupoid discNatAction discNatAction_isUnital e.1 with
      | mem h hrh d =>
        intro k hk
        refine ambientActVal_of_not_le discNatPG_isOrderedGroupoid h _ (fun hle ↦ ?_)
        have hke : discNatPG.ran k ≤ discNatPG.ran e.1 := hle.trans hrh
        rw [discNatPG_ran, discNatPG_ran] at hke
        change k = e.1 at hke
        subst hke
        exact Nat.lt_irrefl _ hk
      | zero => exact fun _ _ ↦ rfl
      | add _ _ _ _ ih₁ ih₂ =>
        intro k hk; simp only [Pi.add_apply, ih₁ k hk, ih₂ k hk, add_zero]
      | neg _ _ ih =>
        intro k hk; simp only [Pi.neg_apply, ih k hk, neg_zero]
      | mul _ _ _ _ ih₁ _ =>
        intro k hk; simp only [Pi.mul_apply, ih₁ k hk, zero_mul]
    · exact ⟨0, fun _ _ ↦ rfl⟩
    · rintro x y ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      simp only [Pi.add_apply, hN₁ k ((le_max_left N₁ N₂).trans_lt hk),
        hN₂ k ((le_max_right N₁ N₂).trans_lt hk), add_zero]
  obtain ⟨N, hN⟩ := hsupp u.1 u.2
  let k₀ : DiscNat := ⟨N + 1⟩
  let ek₀ : discNatPG.identities := ⟨k₀, discNatPG_isIdentity k₀⟩
  let x₀ : ↥(canonTotal discNatPG_isOrderedGroupoid discNatAction discNatAction_isUnital) :=
    ⟨canonEmbFun discNatAction discNatAction_isUnital ek₀ ⟨1, trivial⟩,
     canonCarrier_le_canonTotal discNatPG_isOrderedGroupoid discNatAction
       discNatAction_isUnital k₀
       (canonEmbFun_mem_canonCarrier discNatPG_isOrderedGroupoid discNatAction
         discNatAction_isUnital ek₀ ⟨1, trivial⟩)⟩
  have hux := congrFun (congrArg Subtype.val (hu x₀).1) k₀
  simp only [MulMemClass.coe_mul, Pi.mul_apply, x₀, ek₀] at hux
  rw [hN k₀ (Nat.lt_succ_self N),
    canonEmbFun_apply_self discNatAction discNatAction_isUnital
      ⟨k₀, discNatPG_isIdentity k₀⟩ ⟨1, trivial⟩, zero_mul] at hux
  exact zero_ne_one hux

end NonUnitalWitness

end Papers.arxiv_2402_16758
