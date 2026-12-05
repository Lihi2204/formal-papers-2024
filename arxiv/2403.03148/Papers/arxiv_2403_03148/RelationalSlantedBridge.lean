module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea De Domenico, Ali Farjami, Krishna
   Manoorkar, Alessandra Palmigiano, Mattia Panettiere, Xiaolong Wang, "Obligations and
   permissions, algebraically", arXiv:2403.03148 (v1), https://arxiv.org/abs/2403.03148. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03148.ProtoRelationalAlgebras
public import Papers.arxiv_2403_03148.SlantedAlgebras

/-!
# Slanted Algebras Arising from Defined Relational Algebras

This module formalizes Section 4 of *Obligations and permissions, algebraically*
(`arXiv:2403.03148v1`), connecting defined proto-subordination, proto-precontact, and dual
proto-precontact algebras to their canonical slanted algebras on `Order.CanonicalExtension A`.

## Main declarations

- `Papers.arxiv_2403_03148.diaOfSubord`, `Papers.arxiv_2403_03148.boxOfSubord`,
  `Papers.arxiv_2403_03148.rtrOfPrecontact`, `Papers.arxiv_2403_03148.btrOfPrecontact`,
  `Papers.arxiv_2403_03148.ltrOfDualPrecontact`,
  `Papers.arxiv_2403_03148.bltrOfDualPrecontact`: Definition 4.1 slanted modal operators
  `◇, ■, ▷, ▶, ◁, ◀` associated with `S, C, D`.
- `Papers.arxiv_2403_03148.lemma_4_1_1_i` .. `Papers.arxiv_2403_03148.lemma_4_1_3_iii`:
  Lemma 4.1 equivalence between relational atoms and slanted order inequalities on `A`.
- `Papers.arxiv_2403_03148.cor_4_2_1` .. `Papers.arxiv_2403_03148.cor_4_2_3`:
  Corollary 4.2 showing defined + `(SI)` + `(WO)` implies tense and hence normal.
- `Papers.arxiv_2403_03148.lemma_4_3_1` .. `Papers.arxiv_2403_03148.lemma_4_4_6_iii`:
  Lemmas 4.3 and 4.4 translating `(⊥), (⊤), (SI), (WO), (OR), (AND)` to slanted inequalities.
- `Papers.arxiv_2403_03148.cor_4_5_1_i`, `Papers.arxiv_2403_03148.cor_4_5_1_reg_norm`,
  `Papers.arxiv_2403_03148.cor_4_5_2_anti`, `Papers.arxiv_2403_03148.cor_4_5_2_reg`,
  `Papers.arxiv_2403_03148.cor_4_5_2_reg_norm`, `Papers.arxiv_2403_03148.cor_4_5_3_anti`,
  `Papers.arxiv_2403_03148.cor_4_5_3_reg`, `Papers.arxiv_2403_03148.cor_4_5_3_reg_norm`:
  Repaired Corollary 4.5 characterizing monotone/antitone, regular, and normal relational
  algebras via their slanted counterparts (requiring `(SI)+(WO)` per Lemma 4.4; see
  `ErrataCounterexamples.lean` for counterexamples when only definedness is assumed).
- `Papers.arxiv_2403_03148.lemma_4_6_1` .. `Papers.arxiv_2403_03148.lemma_4_6_6`:
  Lemma 4.6 directed compactness and existential Ackermann characterizations of `◇^σ`, `■^π`,
  `▷^π`, `▶^π`, `◁^σ`, and `◀^σ` on `K(A^δ)` and `O(A^δ)`.
- `Papers.arxiv_2403_03148.subordSlantedLAlg`, `Papers.arxiv_2403_03148.precontactSlantedLAlg`,
  `Papers.arxiv_2403_03148.dualPrecontactSlantedLAlg`,
  `Papers.arxiv_2403_03148.isSlantedLAlg_subord`,
  `Papers.arxiv_2403_03148.isSlantedLAlg_precontact`,
  `Papers.arxiv_2403_03148.isSlantedLAlg_dualPrecontact`,
  `Papers.arxiv_2403_03148.slantedValid_subord_refl_iff`,
  `Papers.arxiv_2403_03148.slantedValid_precontact_irrefl_iff`,
  `Papers.arxiv_2403_03148.slantedValid_dualPrecontact_irrefl_iff`: canonical `SlantedLAlg`
  bundles for `S^*, C^*, D^*` and Definition 2.7 `slantedValid` correspondence bridges.

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v1`), Section 4
  (`sec: proto and slanted`): unlabelled Definition 4.1 (`manuscript.tex` lines 1245–1253), Lemma
  4.1 (`lem: diamond-output equivalence`), Corollary 4.2
  (`cor: defined+si+wo imply tense hence normal`), Lemmas 4.3–4.4 (`lem: rleation to axioms`,
  `lem: axioms to relation`), Corollary 4.5 (`cor: charact monotone reg norm`), and Lemma 4.6
  (`lem: diamond-output equivalence extended`).

## Formalization Notes

In Corollary 4.5 (`cor: charact monotone reg norm`), the slanted-to-relational converses require
`(SI)` and `(WO)` (as explicitly assumed in Lemma 4.4) rather than definedness alone; see
`README.md#formalization-notes` and `Papers.arxiv_2403_03148.cor_4_5_defined_counterexamples`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2403_03148

open Order Order.CanonicalExtension

/-! ### Definition 4.1: Slanted Algebras Associated with Defined Relational Algebras -/

section SlantedFromRelational

variable {A : Type u} [Preorder A]

/-- Definition 4.1(1): slanted possibility `◇ a := ⋀ r[a]` of a proto-subordination `(A, r)`. -/
def diaOfSubord (r : A → A → Prop) (a : A) : CanonicalExtension A :=
  ⨅ b ∈ {b : A | r a b}, toCE b

/-- Definition 4.1(1): slanted necessity `■ a := ⋁ r⁻¹[a]` of a proto-subordination `(A, r)`. -/
def boxOfSubord (r : A → A → Prop) (a : A) : CanonicalExtension A :=
  ⨆ b ∈ {b : A | r b a}, toCE b

/-- Definition 4.1(2): slanted `▷ a := ⋁ (C[a])^c` of a proto-precontact `(A, C)`. -/
def rtrOfPrecontact (C : A → A → Prop) (a : A) : CanonicalExtension A :=
  ⨆ b ∈ {b : A | ¬ C a b}, toCE b

/-- Definition 4.1(2): slanted `▶ a := ⋁ (C⁻¹[a])^c` of a proto-precontact `(A, C)`. -/
def btrOfPrecontact (C : A → A → Prop) (a : A) : CanonicalExtension A :=
  ⨆ b ∈ {b : A | ¬ C b a}, toCE b

/-- Definition 4.1(3): slanted `◁ a := ⋀ (D[a])^c` of a dual proto-precontact `(A, D)`. -/
def ltrOfDualPrecontact (D : A → A → Prop) (a : A) : CanonicalExtension A :=
  ⨅ b ∈ {b : A | ¬ D a b}, toCE b

/-- Definition 4.1(3): slanted `◀ a := ⋀ (D⁻¹[a])^c` of a dual proto-precontact `(A, D)`. -/
def bltrOfDualPrecontact (D : A → A → Prop) (a : A) : CanonicalExtension A :=
  ⨅ b ∈ {b : A | ¬ D b a}, toCE b

/-- Under `(DD)` and `(SF)`, `diaOfSubord r a` is closed in `A^δ`. -/
theorem isClosed_diaOfSubord {r : A → A → Prop} (h : IsDiaDefined r) (a : A) :
    IsClosed (diaOfSubord r a) := by
  obtain ⟨b, hb⟩ := h.2 a
  exact isClosed_iInf_of_directed (D := {x : A | r a x}) ⟨b, hb⟩ fun x hx y hy ↦ h.1 hx hy

/-- Under `(UD)` and `(SB)`, `boxOfSubord r a` is open in `A^δ`. -/
theorem isOpen_boxOfSubord {r : A → A → Prop} (h : IsBoxDefined r) (a : A) :
    IsOpen (boxOfSubord r a) := by
  obtain ⟨b, hb⟩ := h.2 a
  exact isOpen_iSup_of_directed (U := {x : A | r x a}) ⟨b, hb⟩ fun x hx y hy ↦ h.1 hx hy

/-- A defined proto-subordination algebra induces a slanted `τ_{◇,■}`-algebra. -/
theorem isSlantedDiaBox_of_isDefinedSubord {r : A → A → Prop} (h : IsDefinedSubord r) :
    IsSlantedDiaBox (diaOfSubord r) (boxOfSubord r) where
  closed_dia := isClosed_diaOfSubord h.1
  open_box := isOpen_boxOfSubord h.2

/-- Under `(DD)^▷` and `(SF)^▷`, `rtrOfPrecontact C a` is open in `A^δ`. -/
theorem isOpen_rtrOfPrecontact {C : A → A → Prop} (h : IsRTrDefined C) (a : A) :
    IsOpen (rtrOfPrecontact C a) := by
  obtain ⟨b, hb⟩ := h.2 a
  exact isOpen_iSup_of_directed (U := {x : A | ¬ C a x}) ⟨b, hb⟩ fun x hx y hy ↦ h.1 hx hy

/-- Under `(UD)^▷` and `(SB)^▷`, `btrOfPrecontact C a` is open in `A^δ`. -/
theorem isOpen_btrOfPrecontact {C : A → A → Prop} (h : IsBTrDefined C) (a : A) :
    IsOpen (btrOfPrecontact C a) := by
  obtain ⟨b, hb⟩ := h.2 a
  exact isOpen_iSup_of_directed (U := {x : A | ¬ C x a}) ⟨b, hb⟩ fun x hx y hy ↦ h.1 hx hy

/-- A defined proto-precontact algebra induces a slanted `τ_{▷,▶}`-algebra. -/
theorem isSlantedRTrBTr_of_isDefinedPrecontact {C : A → A → Prop} (h : IsDefinedPrecontact C) :
    IsSlantedRTrBTr (rtrOfPrecontact C) (btrOfPrecontact C) where
  open_rtr := isOpen_rtrOfPrecontact h.1
  open_btr := isOpen_btrOfPrecontact h.2

/-- Under `(DD)^◁` and `(SF)^◁`, `ltrOfDualPrecontact D a` is closed in `A^δ`. -/
theorem isClosed_ltrOfDualPrecontact {D : A → A → Prop} (h : IsLTrDefined D) (a : A) :
    IsClosed (ltrOfDualPrecontact D a) := by
  obtain ⟨b, hb⟩ := h.2 a
  refine isClosed_iInf_of_directed (D := {x : A | ¬ D a x}) ⟨b, hb⟩ fun x hx y hy ↦ ?_
  obtain ⟨z, hzx, hzy, hz⟩ := h.1 hx hy
  exact ⟨z, hz, hzx, hzy⟩

/-- Under `(UD)^◁` and `(SB)^◁`, `bltrOfDualPrecontact D a` is closed in `A^δ`. -/
theorem isClosed_bltrOfDualPrecontact {D : A → A → Prop} (h : IsBLTrDefined D) (a : A) :
    IsClosed (bltrOfDualPrecontact D a) := by
  obtain ⟨b, hb⟩ := h.2 a
  refine isClosed_iInf_of_directed (D := {x : A | ¬ D x a}) ⟨b, hb⟩ fun x hx y hy ↦ ?_
  obtain ⟨z, hzx, hzy, hz⟩ := h.1 hx hy
  exact ⟨z, hz, hzx, hzy⟩

/-- A defined dual proto-precontact algebra induces a slanted `τ_{◁,◀}`-algebra. -/
theorem isSlantedLTrBLTr_of_isDefinedDualPrecontact {D : A → A → Prop}
    (h : IsDefinedDualPrecontact D) :
    IsSlantedLTrBLTr (ltrOfDualPrecontact D) (bltrOfDualPrecontact D) where
  closed_ltr := isClosed_ltrOfDualPrecontact h.1
  closed_bltr := isClosed_bltrOfDualPrecontact h.2

end SlantedFromRelational

/-! ### Lemma 4.1 and Corollary 4.2: Relational-Modal Equivalence and Tense-Normality -/

section Lemma41AndCor42

variable {A : Type u} [Preorder A]

/-- Lemma 4.1(1)(i): `a ≺ b` implies `◇ a ≤ b` and `a ≤ ■ b`. -/
theorem lemma_4_1_1_i {r : A → A → Prop} {a b : A} (h : r a b) :
    diaOfSubord r a ≤ toCE b ∧ toCE a ≤ boxOfSubord r b :=
  ⟨iInf₂_le b h, le_iSup₂_of_le a h le_rfl⟩

/-- Lemma 4.1(1)(ii): for `◇`-defined `r` with `(WO)`, `◇ a ≤ b ↔ a ≺ b`. -/
theorem lemma_4_1_1_ii {r : A → A → Prop} (hdef : IsDiaDefined r) (hwo : SubordWO r)
    (a b : A) : diaOfSubord r a ≤ toCE b ↔ r a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ iInf₂_le b h⟩
  obtain ⟨c, hc⟩ := hdef.2 a
  obtain ⟨d, hcd, hdb⟩ := (iInf_le_toCE_of_directed (D := {x : A | r a x}) ⟨c, hc⟩
    fun x hx y hy ↦ hdef.1 hx hy).mp h
  exact hwo hcd hdb

/-- Lemma 4.1(1)(iii): for `■`-defined `r` with `(SI)`, `a ≤ ■ b ↔ a ≺ b`. -/
theorem lemma_4_1_1_iii {r : A → A → Prop} (hdef : IsBoxDefined r) (hsi : SubordSI r)
    (a b : A) : toCE a ≤ boxOfSubord r b ↔ r a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_iSup₂_of_le a h le_rfl⟩
  obtain ⟨c, hc⟩ := hdef.2 b
  obtain ⟨d, hdc, had⟩ := (toCE_le_iSup_of_directed (U := {x : A | r x b}) ⟨c, hc⟩
    fun x hx y hy ↦ hdef.1 hx hy).mp h
  exact hsi had hdc

/-- Lemma 4.1(2)(i): `¬ C a b` implies `b ≤ ▷ a` and `a ≤ ▶ b`. -/
theorem lemma_4_1_2_i {C : A → A → Prop} {a b : A} (h : ¬ C a b) :
    toCE b ≤ rtrOfPrecontact C a ∧ toCE a ≤ btrOfPrecontact C b :=
  ⟨le_iSup₂_of_le b h le_rfl, le_iSup₂_of_le a h le_rfl⟩

/-- Lemma 4.1(2)(ii): for `▷`-defined `C` with `(WO)^▷`, `b ≤ ▷ a ↔ ¬ C a b`. -/
theorem lemma_4_1_2_ii {C : A → A → Prop} (hdef : IsRTrDefined C) (hwo : PrecontactWO C)
    (a b : A) : toCE b ≤ rtrOfPrecontact C a ↔ ¬ C a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_iSup₂_of_le b h le_rfl⟩
  obtain ⟨c, hc⟩ := hdef.2 a
  obtain ⟨d, hcd, hbd⟩ := (toCE_le_iSup_of_directed (U := {x : A | ¬ C a x}) ⟨c, hc⟩
    fun x hx y hy ↦ hdef.1 hx hy).mp h
  exact hwo hcd hbd

/-- Lemma 4.1(2)(iii): for `▶`-defined `C` with `(SI)^▷`, `a ≤ ▶ b ↔ ¬ C a b`. -/
theorem lemma_4_1_2_iii {C : A → A → Prop} (hdef : IsBTrDefined C) (hsi : PrecontactSI C)
    (a b : A) : toCE a ≤ btrOfPrecontact C b ↔ ¬ C a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_iSup₂_of_le a h le_rfl⟩
  obtain ⟨c, hc⟩ := hdef.2 b
  obtain ⟨d, hdc, had⟩ := (toCE_le_iSup_of_directed (U := {x : A | ¬ C x b}) ⟨c, hc⟩
    fun x hx y hy ↦ hdef.1 hx hy).mp h
  exact hsi hdc had

/-- Lemma 4.1(3)(i): `¬ D a b` implies `◁ a ≤ b` and `◀ b ≤ a`. -/
theorem lemma_4_1_3_i {D : A → A → Prop} {a b : A} (h : ¬ D a b) :
    ltrOfDualPrecontact D a ≤ toCE b ∧ bltrOfDualPrecontact D b ≤ toCE a :=
  ⟨iInf₂_le b h, iInf₂_le a h⟩

/-- Lemma 4.1(3)(ii): for `◁`-defined `D` with `(WO)^◁`, `◁ a ≤ b ↔ ¬ D a b`. -/
theorem lemma_4_1_3_ii {D : A → A → Prop} (hdef : IsLTrDefined D) (hwo : DualPrecontactWO D)
    (a b : A) : ltrOfDualPrecontact D a ≤ toCE b ↔ ¬ D a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ iInf₂_le b h⟩
  obtain ⟨c, hc⟩ := hdef.2 a
  obtain ⟨d, hcd, hdb⟩ := (iInf_le_toCE_of_directed (D := {x : A | ¬ D a x}) ⟨c, hc⟩
    fun x hx y hy ↦ by obtain ⟨z, hzx, hzy, hz⟩ := hdef.1 hx hy; exact ⟨z, hz, hzx, hzy⟩).mp h
  exact hwo hcd hdb

/-- Lemma 4.1(3)(iii): for `◀`-defined `D` with `(SI)^◁`, `◀ b ≤ a ↔ ¬ D a b`. -/
theorem lemma_4_1_3_iii {D : A → A → Prop} (hdef : IsBLTrDefined D) (hsi : DualPrecontactSI D)
    (a b : A) : bltrOfDualPrecontact D b ≤ toCE a ↔ ¬ D a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ iInf₂_le a h⟩
  obtain ⟨c, hc⟩ := hdef.2 b
  obtain ⟨d, hdc, hda⟩ := (iInf_le_toCE_of_directed (D := {x : A | ¬ D x b}) ⟨c, hc⟩
    fun x hx y hy ↦ by obtain ⟨z, hzx, hzy, hz⟩ := hdef.1 hx hy; exact ⟨z, hz, hzx, hzy⟩).mp h
  exact hsi hda hdc

/-- Corollary 4.2(1): if `S` is defined and satisfies `(SI) + (WO)` on a bounded lattice, then
`S^*` is tense and hence normal. -/
theorem cor_4_2_1 {B : Type u} [Lattice B] [BoundedOrder B] {r : B → B → Prop}
    (hdef : IsDefinedSubord r) (hsi : SubordSI r) (hwo : SubordWO r) :
    IsTenseDiaBox (diaOfSubord r) (boxOfSubord r) ∧
      IsNormalDiaBox (diaOfSubord r) (boxOfSubord r) := by
  have ht : IsTenseDiaBox (diaOfSubord r) (boxOfSubord r) :=
    { toIsSlantedDiaBox := isSlantedDiaBox_of_isDefinedSubord hdef
      adj a b := by
        rw [lemma_4_1_1_ii hdef.1 hwo, lemma_4_1_1_iii hdef.2 hsi] }
  exact ⟨ht, cor_2_6_diabox ht⟩

/-- Corollary 4.2(2): if `C` is defined and satisfies `(SI)^▷ + (WO)^▷` on a bounded lattice,
then `C^*` is tense and hence normal. -/
theorem cor_4_2_2 {B : Type u} [Lattice B] [BoundedOrder B] {C : B → B → Prop}
    (hdef : IsDefinedPrecontact C) (hsi : PrecontactSI C) (hwo : PrecontactWO C) :
    IsTenseRTrBTr (rtrOfPrecontact C) (btrOfPrecontact C) ∧
      IsNormalRTrBTr (rtrOfPrecontact C) (btrOfPrecontact C) := by
  have ht : IsTenseRTrBTr (rtrOfPrecontact C) (btrOfPrecontact C) :=
    { toIsSlantedRTrBTr := isSlantedRTrBTr_of_isDefinedPrecontact hdef
      adj a b := by
        rw [lemma_4_1_2_ii hdef.1 hwo, lemma_4_1_2_iii hdef.2 hsi] }
  exact ⟨ht, cor_2_6_rtrbtr ht⟩

/-- Corollary 4.2(3): if `D` is defined and satisfies `(SI)^◁ + (WO)^◁` on a bounded lattice,
then `D^*` is tense and hence normal. -/
theorem cor_4_2_3 {B : Type u} [Lattice B] [BoundedOrder B] {D : B → B → Prop}
    (hdef : IsDefinedDualPrecontact D) (hsi : DualPrecontactSI D) (hwo : DualPrecontactWO D) :
    IsTenseLTrBLTr (ltrOfDualPrecontact D) (bltrOfDualPrecontact D) ∧
      IsNormalLTrBLTr (ltrOfDualPrecontact D) (bltrOfDualPrecontact D) := by
  have ht : IsTenseLTrBLTr (ltrOfDualPrecontact D) (bltrOfDualPrecontact D) :=
    { toIsSlantedLTrBLTr := isSlantedLTrBLTr_of_isDefinedDualPrecontact hdef
      adj a b := by
        rw [lemma_4_1_3_ii hdef.1 hwo, lemma_4_1_3_iii hdef.2 hsi] }
  exact ⟨ht, cor_2_6_ltrbltr ht⟩

end Lemma41AndCor42

/-! ### Lemmas 4.3, 4.4, and Repaired Corollary 4.5 -/

section Lemmas43And44AndCor45

variable {A : Type u}

/-- Lemma 4.3(1): `(⊥)` implies `◇ ⊥ ≤ ⊥`. -/
theorem lemma_4_3_1 [Preorder A] [OrderBot A] {r : A → A → Prop} (h : SubordBot r) :
    diaOfSubord r ⊥ ≤ ⊥ :=
  toCE_bot (A := A) ▸ iInf₂_le ⊥ h

/-- Lemma 4.3(2): `(⊤)` implies `⊤ ≤ ■ ⊤`. -/
theorem lemma_4_3_2 [Preorder A] [OrderTop A] {r : A → A → Prop} (h : SubordTop r) :
    ⊤ ≤ boxOfSubord r ⊤ :=
  toCE_top (A := A) ▸ le_iSup₂_of_le ⊤ h le_rfl

/-- Lemma 4.3(3): `(⊥)^▷` implies `⊤ ≤ ▷ ⊥`. -/
theorem lemma_4_3_3 [Preorder A] [BoundedOrder A] {C : A → A → Prop} (h : PrecontactBot C) :
    ⊤ ≤ rtrOfPrecontact C ⊥ :=
  toCE_top (A := A) ▸ le_iSup₂_of_le ⊤ h le_rfl

/-- Lemma 4.3(4): `(⊤)^▷` implies `⊤ ≤ ▶ ⊥`. -/
theorem lemma_4_3_4 [Preorder A] [BoundedOrder A] {C : A → A → Prop} (h : PrecontactTop C) :
    ⊤ ≤ btrOfPrecontact C ⊥ :=
  toCE_top (A := A) ▸ le_iSup₂_of_le ⊤ h le_rfl

/-- Lemma 4.3(5): `(⊥)^◁` implies `◁ ⊤ ≤ ⊥`. -/
theorem lemma_4_3_5 [Preorder A] [BoundedOrder A] {D : A → A → Prop} (h : DualPrecontactBot D) :
    ltrOfDualPrecontact D ⊤ ≤ ⊥ :=
  toCE_bot (A := A) ▸ iInf₂_le ⊥ h

/-- Lemma 4.3(6): `(⊤)^◁` implies `◀ ⊤ ≤ ⊥`. -/
theorem lemma_4_3_6 [Preorder A] [BoundedOrder A] {D : A → A → Prop} (h : DualPrecontactTop D) :
    bltrOfDualPrecontact D ⊤ ≤ ⊥ :=
  toCE_bot (A := A) ▸ iInf₂_le ⊥ h

/-- Lemma 4.3(7): `(SI)` implies `◇` is monotone. -/
theorem lemma_4_3_7 [Preorder A] {r : A → A → Prop} (h : SubordSI r) :
    Monotone (diaOfSubord r) := fun _ _ hab ↦
  le_iInf₂ fun x hx ↦ iInf₂_le x (h hab hx)

/-- Lemma 4.3(8): `(WO)` implies `■` is monotone. -/
theorem lemma_4_3_8 [Preorder A] {r : A → A → Prop} (h : SubordWO r) :
    Monotone (boxOfSubord r) := fun _ _ hab ↦
  iSup₂_le fun x hx ↦ le_iSup₂_of_le x (h hx hab) le_rfl

/-- Lemma 4.3(9): `(SI)^▷` implies `▷` is antitone. -/
theorem lemma_4_3_9 [Preorder A] {C : A → A → Prop} (h : PrecontactSI C) :
    Antitone (rtrOfPrecontact C) := fun _ _ hab ↦
  iSup₂_le fun x hx ↦ le_iSup₂_of_le x (h hx hab) le_rfl

/-- Lemma 4.3(10): `(WO)^▷` implies `▶` is antitone. -/
theorem lemma_4_3_10 [Preorder A] {C : A → A → Prop} (h : PrecontactWO C) :
    Antitone (btrOfPrecontact C) := fun _ _ hab ↦
  iSup₂_le fun x hx ↦ le_iSup₂_of_le x (h hx hab) le_rfl

/-- Lemma 4.3(11): `(SI)^◁` implies `◁` is antitone. -/
theorem lemma_4_3_11 [Preorder A] {D : A → A → Prop} (h : DualPrecontactSI D) :
    Antitone (ltrOfDualPrecontact D) := fun _ _ hab ↦
  le_iInf₂ fun x hx ↦ iInf₂_le x (h hab hx)

/-- Lemma 4.3(12): `(WO)^◁` implies `◀` is antitone. -/
theorem lemma_4_3_12 [Preorder A] {D : A → A → Prop} (h : DualPrecontactWO D) :
    Antitone (bltrOfDualPrecontact D) := fun _ _ hab ↦
  le_iInf₂ fun x hx ↦ iInf₂_le x (h hx hab)

/-- Lemma 4.4(1)(i): under `◇`-definedness and `(WO)`, `(SI)` iff `◇` is monotone. -/
theorem lemma_4_4_1_i [Preorder A] {r : A → A → Prop} (hdef : IsDiaDefined r) (hwo : SubordWO r) :
    SubordSI r ↔ Monotone (diaOfSubord r) :=
  ⟨lemma_4_3_7, fun hm a b x hab hbx ↦ (lemma_4_1_1_ii hdef hwo a x).mp
    ((hm hab).trans ((lemma_4_1_1_ii hdef hwo b x).mpr hbx))⟩

/-- Lemma 4.4(1)(ii): on a `∨`-SL under `◇`-definedness + `(WO)`, `(OR)` iff
`◇ (a ⊔ b) ≤ ◇ a ⊔ ◇ b`. -/
theorem lemma_4_4_1_ii [SemilatticeSup A] {r : A → A → Prop} (hdef : IsDiaDefined r)
    (hwo : SubordWO r) :
    SubordOR r ↔ ∀ a b : A, diaOfSubord r (a ⊔ b) ≤ diaOfSubord r a ⊔ diaOfSubord r b := by
  refine ⟨fun hor a b ↦ ?_, fun hle a b x ha hb ↦ ?_⟩
  · have hcl : IsClosed (diaOfSubord r a ⊔ diaOfSubord r b) :=
      (isClosed_diaOfSubord hdef a).sup (isClosed_diaOfSubord hdef b)
    refine hcl.le_isClosed_iff.mpr fun x hx ↦ ?_
    rw [sup_le_iff, lemma_4_1_1_ii hdef hwo, lemma_4_1_1_ii hdef hwo] at hx
    exact (lemma_4_1_1_ii hdef hwo (a ⊔ b) x).mpr (hor hx.1 hx.2)
  · refine (lemma_4_1_1_ii hdef hwo (a ⊔ b) x).mp ((hle a b).trans (sup_le ?_ ?_))
    · exact (lemma_4_1_1_ii hdef hwo a x).mpr ha
    · exact (lemma_4_1_1_ii hdef hwo b x).mpr hb

/-- Lemma 4.4(1)(iii): on a bounded-bot poset under `◇`-definedness + `(WO)`, `(⊥)` iff
`◇ ⊥ ≤ ⊥`. -/
theorem lemma_4_4_1_iii [Preorder A] [OrderBot A] {r : A → A → Prop} (hdef : IsDiaDefined r)
    (hwo : SubordWO r) : SubordBot r ↔ diaOfSubord r ⊥ ≤ ⊥ :=
  ⟨lemma_4_3_1, fun h ↦ (lemma_4_1_1_ii hdef hwo ⊥ ⊥).mp (h.trans (by rw [toCE_bot]))⟩

/-- Lemma 4.4(2)(i): under `■`-definedness and `(SI)`, `(WO)` iff `■` is monotone. -/
theorem lemma_4_4_2_i [Preorder A] {r : A → A → Prop} (hdef : IsBoxDefined r) (hsi : SubordSI r) :
    SubordWO r ↔ Monotone (boxOfSubord r) :=
  ⟨lemma_4_3_8, fun hm b x y hbx hxy ↦ (lemma_4_1_1_iii hdef hsi b y).mp
    (((lemma_4_1_1_iii hdef hsi b x).mpr hbx).trans (hm hxy))⟩

/-- Lemma 4.4(2)(ii): on a `∧`-SL under `■`-definedness + `(SI)`, `(AND)` iff
`■ a ⊓ ■ b ≤ ■ (a ⊓ b)`. -/
theorem lemma_4_4_2_ii [SemilatticeInf A] {r : A → A → Prop} (hdef : IsBoxDefined r)
    (hsi : SubordSI r) :
    SubordAND r ↔ ∀ a b : A, boxOfSubord r a ⊓ boxOfSubord r b ≤ boxOfSubord r (a ⊓ b) := by
  refine ⟨fun hand a b ↦ ?_, fun hle a x y hx hy ↦ ?_⟩
  · have hop : IsOpen (boxOfSubord r a ⊓ boxOfSubord r b) :=
      (isOpen_boxOfSubord hdef a).inf (isOpen_boxOfSubord hdef b)
    refine hop.le_isOpen_iff.mpr fun x hx ↦ ?_
    rw [le_inf_iff, lemma_4_1_1_iii hdef hsi, lemma_4_1_1_iii hdef hsi] at hx
    exact (lemma_4_1_1_iii hdef hsi x (a ⊓ b)).mpr (hand hx.1 hx.2)
  · refine (lemma_4_1_1_iii hdef hsi a (x ⊓ y)).mp (le_trans (le_inf ?_ ?_) (hle x y))
    · exact (lemma_4_1_1_iii hdef hsi a x).mpr hx
    · exact (lemma_4_1_1_iii hdef hsi a y).mpr hy

/-- Lemma 4.4(2)(iii): on a bounded-top poset under `■`-definedness + `(SI)`, `(⊤)` iff
`⊤ ≤ ■ ⊤`. -/
theorem lemma_4_4_2_iii [Preorder A] [OrderTop A] {r : A → A → Prop} (hdef : IsBoxDefined r)
    (hsi : SubordSI r) : SubordTop r ↔ ⊤ ≤ boxOfSubord r ⊤ :=
  ⟨lemma_4_3_2, fun h ↦ (lemma_4_1_1_iii hdef hsi ⊤ ⊤).mp (by rw [toCE_top]; exact h)⟩

/-- Lemma 4.4(3)(i): under `▷`-definedness + `(WO)^▷`, `(SI)^▷` iff `▷` is antitone. -/
theorem lemma_4_4_3_i [Preorder A] {C : A → A → Prop} (hdef : IsRTrDefined C)
    (hwo : PrecontactWO C) : PrecontactSI C ↔ Antitone (rtrOfPrecontact C) :=
  ⟨lemma_4_3_9, fun ha a b c hbc hab ↦ (lemma_4_1_2_ii hdef hwo a c).mp
    (((lemma_4_1_2_ii hdef hwo b c).mpr hbc).trans (ha hab))⟩

/-- Lemma 4.4(3)(ii): on a `∨`-SL under `▷`-definedness + `(WO)^▷`, `(OR)^▷` iff
`▷ a ⊓ ▷ b ≤ ▷ (a ⊔ b)`. -/
theorem lemma_4_4_3_ii [SemilatticeSup A] {C : A → A → Prop} (hdef : IsRTrDefined C)
    (hwo : PrecontactWO C) :
    PrecontactOR C ↔
      ∀ a b : A, rtrOfPrecontact C a ⊓ rtrOfPrecontact C b ≤ rtrOfPrecontact C (a ⊔ b) := by
  refine ⟨fun hor a b ↦ le_iff_forall_isClosed_le.mpr fun k hk hle ↦ ?_,
    fun hle a b c ha hb ↦ ?_⟩
  · rcases hk with ⟨F, rfl⟩
    have ha' : closedOfFilter F ≤ ⨆ x ∈ {x : A | ¬ C a x}, toCE x := hle.trans inf_le_left
    have hb' : closedOfFilter F ≤ ⨆ x ∈ {x : A | ¬ C b x}, toCE x := hle.trans inf_le_right
    obtain ⟨ca, hca⟩ := hdef.2 a
    obtain ⟨cb, hcb⟩ := hdef.2 b
    obtain ⟨x, hnx, hfx⟩ := ((isClosed_closedOfFilter F).le_iSup_of_directed
      ⟨ca, hca⟩ fun x₁ hx₁ x₂ hx₂ ↦ hdef.1 hx₁ hx₂).mp ha'
    obtain ⟨y, hny, hfy⟩ := ((isClosed_closedOfFilter F).le_iSup_of_directed
      ⟨cb, hcb⟩ fun y₁ hy₁ y₂ hy₂ ↦ hdef.1 hy₁ hy₂).mp hb'
    obtain ⟨z, hzF, hzx, hzy⟩ := F.directed x (closedOfFilter_le_toCE_iff.mp hfx)
      y (closedOfFilter_le_toCE_iff.mp hfy)
    exact (closedOfFilter_le_toCE_iff.mpr hzF).trans
      (le_iSup₂_of_le z (hor (hwo hnx hzx) (hwo hny hzy)) le_rfl)
  · refine (lemma_4_1_2_ii hdef hwo (a ⊔ b) c).mp (le_trans (le_inf ?_ ?_) (hle a b))
    · exact (lemma_4_1_2_ii hdef hwo a c).mpr ha
    · exact (lemma_4_1_2_ii hdef hwo b c).mpr hb

/-- Lemma 4.4(3)(iii): on a bounded poset under `▷`-definedness + `(WO)^▷`, `(⊥)^▷` iff
`⊤ ≤ ▷ ⊥`. -/
theorem lemma_4_4_3_iii [Preorder A] [BoundedOrder A] {C : A → A → Prop} (hdef : IsRTrDefined C)
    (hwo : PrecontactWO C) : PrecontactBot C ↔ ⊤ ≤ rtrOfPrecontact C ⊥ :=
  ⟨lemma_4_3_3, fun h ↦ (lemma_4_1_2_ii hdef hwo ⊥ ⊤).mp (by rw [toCE_top]; exact h)⟩

/-- Lemma 4.4(4)(i): under `▶`-definedness + `(SI)^▷`, `(WO)^▷` iff `▶` is antitone. -/
theorem lemma_4_4_4_i [Preorder A] {C : A → A → Prop} (hdef : IsBTrDefined C)
    (hsi : PrecontactSI C) : PrecontactWO C ↔ Antitone (btrOfPrecontact C) :=
  ⟨lemma_4_3_10, fun ha a b c hac hbc ↦ (lemma_4_1_2_iii hdef hsi a b).mp
    (((lemma_4_1_2_iii hdef hsi a c).mpr hac).trans (ha hbc))⟩

/-- Lemma 4.4(4)(ii): on a `∨`-SL under `▶`-definedness + `(SI)^▷`, `(AND)^▷` iff
`▶ a ⊓ ▶ b ≤ ▶ (a ⊔ b)`. -/
theorem lemma_4_4_4_ii [SemilatticeSup A] {C : A → A → Prop} (hdef : IsBTrDefined C)
    (hsi : PrecontactSI C) :
    PrecontactAND C ↔
      ∀ a b : A, btrOfPrecontact C a ⊓ btrOfPrecontact C b ≤ btrOfPrecontact C (a ⊔ b) := by
  refine ⟨fun hand a b ↦ le_iff_forall_isClosed_le.mpr fun k hk hle ↦ ?_,
    fun hle a b c hb hc ↦ ?_⟩
  · rcases hk with ⟨F, rfl⟩
    have ha' : closedOfFilter F ≤ ⨆ x ∈ {x : A | ¬ C x a}, toCE x := hle.trans inf_le_left
    have hb' : closedOfFilter F ≤ ⨆ x ∈ {x : A | ¬ C x b}, toCE x := hle.trans inf_le_right
    obtain ⟨ca, hca⟩ := hdef.2 a
    obtain ⟨cb, hcb⟩ := hdef.2 b
    obtain ⟨x, hnx, hfx⟩ := ((isClosed_closedOfFilter F).le_iSup_of_directed
      ⟨ca, hca⟩ fun x₁ hx₁ x₂ hx₂ ↦ hdef.1 hx₁ hx₂).mp ha'
    obtain ⟨y, hny, hfy⟩ := ((isClosed_closedOfFilter F).le_iSup_of_directed
      ⟨cb, hcb⟩ fun y₁ hy₁ y₂ hy₂ ↦ hdef.1 hy₁ hy₂).mp hb'
    obtain ⟨z, hzF, hzx, hzy⟩ := F.directed x (closedOfFilter_le_toCE_iff.mp hfx)
      y (closedOfFilter_le_toCE_iff.mp hfy)
    exact (closedOfFilter_le_toCE_iff.mpr hzF).trans
      (le_iSup₂_of_le z (hand (hsi hnx hzx) (hsi hny hzy)) le_rfl)
  · refine (lemma_4_1_2_iii hdef hsi a (b ⊔ c)).mp (le_trans (le_inf ?_ ?_) (hle b c))
    · exact (lemma_4_1_2_iii hdef hsi a b).mpr hb
    · exact (lemma_4_1_2_iii hdef hsi a c).mpr hc

/-- Lemma 4.4(4)(iii): on a bounded poset under `▶`-definedness + `(SI)^▷`, `(⊤)^▷` iff
`⊤ ≤ ▶ ⊥`. -/
theorem lemma_4_4_4_iii [Preorder A] [BoundedOrder A] {C : A → A → Prop} (hdef : IsBTrDefined C)
    (hsi : PrecontactSI C) : PrecontactTop C ↔ ⊤ ≤ btrOfPrecontact C ⊥ :=
  ⟨lemma_4_3_4, fun h ↦ (lemma_4_1_2_iii hdef hsi ⊤ ⊥).mp (by rw [toCE_top]; exact h)⟩

/-- Lemma 4.4(5)(i): under `◁`-definedness + `(WO)^◁`, `(SI)^◁` iff `◁` is antitone. -/
theorem lemma_4_4_5_i [Preorder A] {D : A → A → Prop} (hdef : IsLTrDefined D)
    (hwo : DualPrecontactWO D) : DualPrecontactSI D ↔ Antitone (ltrOfDualPrecontact D) :=
  ⟨lemma_4_3_11, fun ha a b c hab hna ↦ (lemma_4_1_3_ii hdef hwo b c).mp
    ((ha hab).trans ((lemma_4_1_3_ii hdef hwo a c).mpr hna))⟩

/-- Lemma 4.4(5)(ii): on a `∧`-SL (note `manuscript.tex` typo "∨-SL") under `◁`-definedness +
`(WO)^◁`, `(OR)^◁` iff `◁ (a ⊓ b) ≤ ◁ a ⊔ ◁ b`. -/
theorem lemma_4_4_5_ii [SemilatticeInf A] {D : A → A → Prop} (hdef : IsLTrDefined D)
    (hwo : DualPrecontactWO D) :
    DualPrecontactOR D ↔
      ∀ a b : A, ltrOfDualPrecontact D (a ⊓ b) ≤
        ltrOfDualPrecontact D a ⊔ ltrOfDualPrecontact D b := by
  refine ⟨fun hor a b ↦ le_iff_forall_le_isOpen.mpr fun o ho hle ↦ ?_,
    fun hle a b c ha hb ↦ ?_⟩
  · rcases ho with ⟨I, rfl⟩
    have ha' : ⨅ x ∈ {x : A | ¬ D a x}, toCE x ≤ openOfIdeal I := le_sup_left.trans hle
    have hb' : ⨅ x ∈ {x : A | ¬ D b x}, toCE x ≤ openOfIdeal I := le_sup_right.trans hle
    obtain ⟨ca, hca⟩ := hdef.2 a
    obtain ⟨cb, hcb⟩ := hdef.2 b
    obtain ⟨x, hnx, hxa⟩ :=
      ((isOpen_openOfIdeal I).iInf_le_of_directed ⟨ca, hca⟩ fun x₁ hx₁ x₂ hx₂ ↦
        let ⟨z, h1, h2, hz⟩ := hdef.1 hx₁ hx₂; ⟨z, hz, h1, h2⟩).mp ha'
    obtain ⟨y, hny, hyb⟩ :=
      ((isOpen_openOfIdeal I).iInf_le_of_directed ⟨cb, hcb⟩ fun y₁ hy₁ y₂ hy₂ ↦
        let ⟨z, h1, h2, hz⟩ := hdef.1 hy₁ hy₂; ⟨z, hz, h1, h2⟩).mp hb'
    obtain ⟨z, hzI, hxz, hyz⟩ := I.directed x (toCE_le_openOfIdeal_iff.mp hxa)
      y (toCE_le_openOfIdeal_iff.mp hyb)
    exact (iInf₂_le z (hor (hwo hnx hxz) (hwo hny hyz))).trans (toCE_le_openOfIdeal_iff.mpr hzI)
  · refine (lemma_4_1_3_ii hdef hwo (a ⊓ b) c).mp ((hle a b).trans (sup_le ?_ ?_))
    · exact (lemma_4_1_3_ii hdef hwo a c).mpr ha
    · exact (lemma_4_1_3_ii hdef hwo b c).mpr hb

/-- Lemma 4.4(5)(iii): on a bounded poset under `◁`-definedness + `(WO)^◁`, `(⊥)^◁` iff
`◁ ⊤ ≤ ⊥`. -/
theorem lemma_4_4_5_iii [Preorder A] [BoundedOrder A] {D : A → A → Prop} (hdef : IsLTrDefined D)
    (hwo : DualPrecontactWO D) : DualPrecontactBot D ↔ ltrOfDualPrecontact D ⊤ ≤ ⊥ :=
  ⟨lemma_4_3_5, fun h ↦ (lemma_4_1_3_ii hdef hwo ⊤ ⊥).mp (h.trans (by rw [toCE_bot]))⟩

/-- Lemma 4.4(6)(i): under `◀`-definedness + `(SI)^◁`, `(WO)^◁` iff `◀` is antitone. -/
theorem lemma_4_4_6_i [Preorder A] {D : A → A → Prop} (hdef : IsBLTrDefined D)
    (hsi : DualPrecontactSI D) : DualPrecontactWO D ↔ Antitone (bltrOfDualPrecontact D) :=
  ⟨lemma_4_3_12, fun ha a b c hna hcb ↦ (lemma_4_1_3_iii hdef hsi a b).mp
    ((ha hcb).trans ((lemma_4_1_3_iii hdef hsi a c).mpr hna))⟩

/-- Lemma 4.4(6)(ii): on a `∧`-SL under `◀`-definedness + `(SI)^◁`, `(AND)^◁` iff
`◀ (a ⊓ b) ≤ ◀ a ⊔ ◀ b`. -/
theorem lemma_4_4_6_ii [SemilatticeInf A] {D : A → A → Prop} (hdef : IsBLTrDefined D)
    (hsi : DualPrecontactSI D) :
    DualPrecontactAND D ↔
      ∀ a b : A, bltrOfDualPrecontact D (a ⊓ b) ≤
        bltrOfDualPrecontact D a ⊔ bltrOfDualPrecontact D b := by
  refine ⟨fun hand a b ↦ le_iff_forall_le_isOpen.mpr fun o ho hle ↦ ?_,
    fun hle a b c hb hc ↦ ?_⟩
  · rcases ho with ⟨I, rfl⟩
    have ha' : ⨅ x ∈ {x : A | ¬ D x a}, toCE x ≤ openOfIdeal I := le_sup_left.trans hle
    have hb' : ⨅ x ∈ {x : A | ¬ D x b}, toCE x ≤ openOfIdeal I := le_sup_right.trans hle
    obtain ⟨ca, hca⟩ := hdef.2 a
    obtain ⟨cb, hcb⟩ := hdef.2 b
    obtain ⟨x, hnx, hxa⟩ :=
      ((isOpen_openOfIdeal I).iInf_le_of_directed ⟨ca, hca⟩ fun x₁ hx₁ x₂ hx₂ ↦
        let ⟨z, h1, h2, hz⟩ := hdef.1 hx₁ hx₂; ⟨z, hz, h1, h2⟩).mp ha'
    obtain ⟨y, hny, hyb⟩ :=
      ((isOpen_openOfIdeal I).iInf_le_of_directed ⟨cb, hcb⟩ fun y₁ hy₁ y₂ hy₂ ↦
        let ⟨z, h1, h2, hz⟩ := hdef.1 hy₁ hy₂; ⟨z, hz, h1, h2⟩).mp hb'
    obtain ⟨z, hzI, hxz, hyz⟩ := I.directed x (toCE_le_openOfIdeal_iff.mp hxa)
      y (toCE_le_openOfIdeal_iff.mp hyb)
    exact (iInf₂_le z (hand (hsi hxz hnx) (hsi hyz hny))).trans (toCE_le_openOfIdeal_iff.mpr hzI)
  · refine (lemma_4_1_3_iii hdef hsi a (b ⊓ c)).mp ((hle b c).trans (sup_le ?_ ?_))
    · exact (lemma_4_1_3_iii hdef hsi a b).mpr hb
    · exact (lemma_4_1_3_iii hdef hsi a c).mpr hc

/-- Lemma 4.4(6)(iii): on a bounded poset under `◀`-definedness + `(SI)^◁`, `(⊤)^◁` iff
`◀ ⊤ ≤ ⊥`. -/
theorem lemma_4_4_6_iii [Preorder A] [BoundedOrder A] {D : A → A → Prop} (hdef : IsBLTrDefined D)
    (hsi : DualPrecontactSI D) : DualPrecontactTop D ↔ bltrOfDualPrecontact D ⊤ ≤ ⊥ :=
  ⟨lemma_4_3_6, fun h ↦ (lemma_4_1_3_iii hdef hsi ⊥ ⊤).mp (h.trans (by rw [toCE_bot]))⟩

/-- Repaired Corollary 4.5(1)(i) (`cor: charact monotone reg norm`): under `(◇-defined + WO)`
and `(■-defined + SI)`, `S` is monotone iff `S^*` is monotone. -/
theorem cor_4_5_1_i [Preorder A] {r : A → A → Prop}
    (hwo : IsBoxPremonotone r) (hsi : IsDiaPremonotone r) :
    IsMonotoneSubord r ↔ IsMonotoneDiaBox (diaOfSubord r) (boxOfSubord r) := by
  refine ⟨fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ ⟨isSlantedDiaBox_of_isDefinedSubord ⟨hsi.1, hwo.1⟩,
    lemma_4_3_7 hsi.2, lemma_4_3_8 hwo.2⟩, fun hm ↦ ?_⟩
  have h1 : SubordWO r := (lemma_4_4_2_i hwo.1 hsi.2).mpr hm.mono_box
  have h2 : SubordSI r := (lemma_4_4_1_i hsi.1 hwo.2).mpr hm.mono_dia
  exact ⟨⟨hsi, hwo.2⟩, ⟨hwo, hsi.2⟩⟩

/-- Repaired Corollary 4.5(1)(ii)–(iii): for a monotone proto-subordination algebra `S`
(defined + `(SI) + (WO)`), `S` is regular iff `S^*` is regular, and normal iff `S^*` is normal.
(See `ErrataCounterexamples.lean` showing definedness alone does not imply `(SI)` or `(WO)`.) -/
theorem cor_4_5_1_reg_norm {B : Type u} [Lattice B] [BoundedOrder B] {r : B → B → Prop}
    (hm : IsMonotoneSubord r) :
    (IsRegularSubord r ↔ IsRegularDiaBox (diaOfSubord r) (boxOfSubord r)) ∧
    (IsNormalSubord r ↔ IsNormalDiaBox (diaOfSubord r) (boxOfSubord r)) := by
  have hdef : IsDefinedSubord r := ⟨hm.1.1.1, hm.2.1.1⟩
  have hsi : SubordSI r := hm.1.1.2
  have hwo : SubordWO r := hm.1.2
  have hmono_dia : Monotone (diaOfSubord r) := lemma_4_3_7 hsi
  have hmono_box : Monotone (boxOfSubord r) := lemma_4_3_8 hwo
  have hreg : IsRegularSubord r ↔ IsRegularDiaBox (diaOfSubord r) (boxOfSubord r) := by
    refine ⟨fun ⟨⟨_, hor⟩, ⟨_, hand⟩⟩ ↦ ⟨isSlantedDiaBox_of_isDefinedSubord hdef, fun a b ↦
      le_antisymm ((lemma_4_4_1_ii hdef.1 hwo).mp hor a b)
        (sup_le (hmono_dia le_sup_left) (hmono_dia le_sup_right)), fun a b ↦
      le_antisymm (le_inf (hmono_box inf_le_left) (hmono_box inf_le_right))
        ((lemma_4_4_2_ii hdef.2 hsi).mp hand a b)⟩, fun hr ↦ ?_⟩
    exact ⟨⟨hm.1, (lemma_4_4_1_ii hdef.1 hwo).mpr fun a b ↦ (hr.dia_sup a b).le⟩,
      ⟨hm.2, (lemma_4_4_2_ii hdef.2 hsi).mpr fun a b ↦ (hr.box_inf a b).ge⟩⟩
  refine ⟨hreg, ⟨fun ⟨⟨h1, hbot⟩, ⟨h2, htop⟩⟩ ↦ ?_, fun hn ↦ ?_⟩⟩
  · have hr := hreg.mp ⟨h1, h2⟩
    exact ⟨hr, le_antisymm (lemma_4_3_1 hbot) bot_le, le_antisymm le_top (lemma_4_3_2 htop)⟩
  · have hr := hreg.mpr hn.toIsRegularDiaBox
    exact ⟨⟨hr.1, (lemma_4_4_1_iii hdef.1 hwo).mpr hn.dia_bot.le⟩,
      ⟨hr.2, (lemma_4_4_2_iii hdef.2 hsi).mpr hn.box_top.ge⟩⟩

/-- Repaired Corollary 4.5(2): equivalence of antitone (under `(▷-defined + WO^▷)` and
`(▶-defined + SI^▷)`), regular, and precontact/normal (under `IsAntitonePrecontact`). -/
theorem cor_4_5_2_anti [Preorder A] {C : A → A → Prop}
    (hwo : IsBTrPreantitone C) (hsi : IsRTrPreantitone C) :
    IsAntitonePrecontact C ↔ IsAntitoneRTrBTr (rtrOfPrecontact C) (btrOfPrecontact C) := by
  refine ⟨fun _ ↦ ⟨isSlantedRTrBTr_of_isDefinedPrecontact ⟨hsi.1, hwo.1⟩,
    lemma_4_3_9 hsi.2, lemma_4_3_10 hwo.2⟩, fun ha ↦ ?_⟩
  have h1 := (lemma_4_4_4_i hwo.1 hsi.2).mpr ha.anti_btr
  have h2 := (lemma_4_4_3_i hsi.1 hwo.2).mpr ha.anti_rtr
  exact ⟨⟨hsi, hwo.2⟩, ⟨hwo, hsi.2⟩⟩

theorem cor_4_5_2_reg {B : Type u} [SemilatticeSup B] {C : B → B → Prop}
    (hanti : IsAntitonePrecontact C) :
    IsRegularPrecontact C ↔ IsRegularRTrBTr (rtrOfPrecontact C) (btrOfPrecontact C) := by
  have hdef : IsDefinedPrecontact C := ⟨hanti.1.1.1, hanti.2.1.1⟩
  have hsi : PrecontactSI C := hanti.1.1.2
  have hwo : PrecontactWO C := hanti.1.2
  have har : Antitone (rtrOfPrecontact C) := lemma_4_3_9 hsi
  have hab : Antitone (btrOfPrecontact C) := lemma_4_3_10 hwo
  refine ⟨fun ⟨⟨_, hor⟩, ⟨_, hand⟩⟩ ↦ ⟨isSlantedRTrBTr_of_isDefinedPrecontact hdef, fun a b ↦
    le_antisymm (le_inf (har le_sup_left) (har le_sup_right))
      ((lemma_4_4_3_ii hdef.1 hwo).mp hor a b), fun a b ↦
    le_antisymm (le_inf (hab le_sup_left) (hab le_sup_right))
      ((lemma_4_4_4_ii hdef.2 hsi).mp hand a b)⟩, fun hr ↦ ?_⟩
  exact ⟨⟨hanti.1, (lemma_4_4_3_ii hdef.1 hwo).mpr fun a b ↦ (hr.rtr_sup a b).ge⟩,
    ⟨hanti.2, (lemma_4_4_4_ii hdef.2 hsi).mpr fun a b ↦ (hr.btr_sup a b).ge⟩⟩

theorem cor_4_5_2_reg_norm {B : Type u} [SemilatticeSup B] [BoundedOrder B] {C : B → B → Prop}
    (hanti : IsAntitonePrecontact C) :
    (IsRegularPrecontact C ↔ IsRegularRTrBTr (rtrOfPrecontact C) (btrOfPrecontact C)) ∧
    (IsNormalPrecontact C ↔ IsNormalRTrBTr (rtrOfPrecontact C) (btrOfPrecontact C)) := by
  have hdef : IsDefinedPrecontact C := ⟨hanti.1.1.1, hanti.2.1.1⟩
  have hsi : PrecontactSI C := hanti.1.1.2
  have hwo : PrecontactWO C := hanti.1.2
  have hreg := cor_4_5_2_reg hanti
  refine ⟨hreg, ⟨fun ⟨⟨h1, hbot⟩, ⟨h2, htop⟩⟩ ↦ ?_, fun hn ↦ ?_⟩⟩
  · exact ⟨hreg.mp ⟨h1, h2⟩, le_antisymm le_top (lemma_4_3_3 hbot),
      le_antisymm le_top (lemma_4_3_4 htop)⟩
  · have hr := hreg.mpr hn.toIsRegularRTrBTr
    exact ⟨⟨hr.1, (lemma_4_4_3_iii hdef.1 hwo).mpr hn.rtr_bot.ge⟩,
      ⟨hr.2, (lemma_4_4_4_iii hdef.2 hsi).mpr hn.btr_bot.ge⟩⟩

/-- Repaired Corollary 4.5(3): equivalence of antitone, regular, and dual precontact/normal. -/
theorem cor_4_5_3_anti [Preorder A] {D : A → A → Prop}
    (hwo : IsBLTrPreantitone D) (hsi : IsLTrPreantitone D) :
    IsAntitoneDualPrecontact D ↔
      IsAntitoneLTrBLTr (ltrOfDualPrecontact D) (bltrOfDualPrecontact D) := by
  refine ⟨fun _ ↦ ⟨isSlantedLTrBLTr_of_isDefinedDualPrecontact ⟨hsi.1, hwo.1⟩,
    lemma_4_3_11 hsi.2, lemma_4_3_12 hwo.2⟩, fun ha ↦ ?_⟩
  have h1 := (lemma_4_4_6_i hwo.1 hsi.2).mpr ha.anti_bltr
  have h2 := (lemma_4_4_5_i hsi.1 hwo.2).mpr ha.anti_ltr
  exact ⟨⟨hsi, hwo.2⟩, ⟨hwo, hsi.2⟩⟩

theorem cor_4_5_3_reg {B : Type u} [SemilatticeInf B] {D : B → B → Prop}
    (hanti : IsAntitoneDualPrecontact D) :
    IsRegularDualPrecontact D ↔
      IsRegularLTrBLTr (ltrOfDualPrecontact D) (bltrOfDualPrecontact D) := by
  have hdef : IsDefinedDualPrecontact D := ⟨hanti.1.1.1, hanti.2.1.1⟩
  have hsi : DualPrecontactSI D := hanti.1.1.2
  have hwo : DualPrecontactWO D := hanti.1.2
  have hal : Antitone (ltrOfDualPrecontact D) := lemma_4_3_11 hsi
  have hab : Antitone (bltrOfDualPrecontact D) := lemma_4_3_12 hwo
  refine ⟨fun ⟨⟨_, hor⟩, ⟨_, hand⟩⟩ ↦ ⟨isSlantedLTrBLTr_of_isDefinedDualPrecontact hdef,
    fun a b ↦ le_antisymm ((lemma_4_4_5_ii hdef.1 hwo).mp hor a b)
      (sup_le (hal inf_le_left) (hal inf_le_right)),
    fun a b ↦ le_antisymm ((lemma_4_4_6_ii hdef.2 hsi).mp hand a b)
      (sup_le (hab inf_le_left) (hab inf_le_right))⟩, fun hr ↦ ?_⟩
  exact ⟨⟨hanti.1, (lemma_4_4_5_ii hdef.1 hwo).mpr fun a b ↦ (hr.ltr_inf a b).le⟩,
    ⟨hanti.2, (lemma_4_4_6_ii hdef.2 hsi).mpr fun a b ↦ (hr.bltr_inf a b).le⟩⟩

theorem cor_4_5_3_reg_norm {B : Type u} [SemilatticeInf B] [BoundedOrder B] {D : B → B → Prop}
    (hanti : IsAntitoneDualPrecontact D) :
    (IsRegularDualPrecontact D ↔
      IsRegularLTrBLTr (ltrOfDualPrecontact D) (bltrOfDualPrecontact D)) ∧
    (IsNormalDualPrecontact D ↔
      IsNormalLTrBLTr (ltrOfDualPrecontact D) (bltrOfDualPrecontact D)) := by
  have hdef : IsDefinedDualPrecontact D := ⟨hanti.1.1.1, hanti.2.1.1⟩
  have hsi : DualPrecontactSI D := hanti.1.1.2
  have hwo : DualPrecontactWO D := hanti.1.2
  have hreg := cor_4_5_3_reg hanti
  refine ⟨hreg, ⟨fun ⟨⟨h1, hbot⟩, ⟨h2, htop⟩⟩ ↦ ?_, fun hn ↦ ?_⟩⟩
  · exact ⟨hreg.mp ⟨h1, h2⟩, le_antisymm (lemma_4_3_5 hbot) bot_le,
      le_antisymm (lemma_4_3_6 htop) bot_le⟩
  · have hr := hreg.mpr hn.toIsRegularLTrBLTr
    exact ⟨⟨hr.1, (lemma_4_4_5_iii hdef.1 hwo).mpr hn.ltr_top.le⟩,
      ⟨hr.2, (lemma_4_4_6_iii hdef.2 hsi).mpr hn.bltr_top.le⟩⟩

end Lemmas43And44AndCor45

/-! ### Lemma 4.6: Compactness and Existential Ackermann Reductions for `S^*, C^*, D^*` -/

section Lemma46

variable {A : Type u} [Preorder A]

/-- Lemma 4.6(1): directed image, closedness, and compactness reductions for `◇^σ` of a
`◇`-monotone proto-subordination `S`. -/
theorem lemma_4_6_1 {r : A → A → Prop} (hm : IsDiaMonotone r) :
    (∀ (D : Set A), D.Nonempty → DirectedOn (· ≥ ·) D →
      let rD : Set A := {c | ∃ a ∈ D, r a c}
      let k := ⨅ a ∈ D, toCE a
      (rD.Nonempty ∧ DirectedOn (· ≥ ·) rD) ∧
      (slantedDiaSigma (diaOfSubord r) k = ⨅ c ∈ rD, toCE c ∧
        IsClosed (slantedDiaSigma (diaOfSubord r) k))) ∧
    (∀ (k : CanonicalExtension A) (b : A), IsClosed k →
      (slantedDiaSigma (diaOfSubord r) k ≤ toCE b ↔ ∃ a : A, k ≤ toCE a ∧ r a b)) ∧
    (∀ (k o : CanonicalExtension A), IsClosed k → IsOpen o →
      (slantedDiaSigma (diaOfSubord r) k ≤ o ↔
        ∃ a b : A, k ≤ toCE a ∧ toCE b ≤ o ∧ r a b)) := by
  have h1 : ∀ (D : Set A), D.Nonempty → DirectedOn (· ≥ ·) D →
      let rD : Set A := {c | ∃ a ∈ D, r a c}
      let k := ⨅ a ∈ D, toCE a
      (rD.Nonempty ∧ DirectedOn (· ≥ ·) rD) ∧
      (slantedDiaSigma (diaOfSubord r) k = ⨅ c ∈ rD, toCE c ∧
        IsClosed (slantedDiaSigma (diaOfSubord r) k)) := by
    intro D hDne hDdir rD k
    have hrDne : rD.Nonempty :=
      let ⟨a, ha⟩ := hDne; let ⟨c, hc⟩ := hm.1.1.2 a; ⟨c, a, ha, hc⟩
    have hrDdir : DirectedOn (· ≥ ·) rD := by
      rintro c₁ ⟨a₁, ha₁, hrac₁⟩ c₂ ⟨a₂, ha₂, hrac₂⟩
      obtain ⟨a, ha, ha₁', ha₂'⟩ := hDdir a₁ ha₁ a₂ ha₂
      obtain ⟨c, hrc, hc₁, hc₂⟩ := hm.1.1.1 (hm.1.2 ha₁' hrac₁) (hm.1.2 ha₂' hrac₂)
      exact ⟨c, ⟨a, ha, hrc⟩, hc₁, hc₂⟩
    have hk : IsClosed k := isClosed_iInf_of_directed hDne hDdir
    have heq : slantedDiaSigma (diaOfSubord r) k = ⨅ c ∈ rD, toCE c := by
      rw [slantedDiaSigma_of_isClosed _ hk, slantedDiaSigmaClosed_def]
      refine le_antisymm (le_iInf₂ fun c ⟨a, ha, hrac⟩ ↦
          (iInf₂_le a (iInf₂_le a ha)).trans (iInf₂_le c hrac))
        (le_iInf₂ fun a hka ↦ le_iInf₂ fun c hrac ↦ ?_)
      obtain ⟨d, hd, hda⟩ := (iInf_le_toCE_of_directed hDne hDdir).mp hka
      exact iInf₂_le c ⟨d, hd, hm.1.2 hda hrac⟩
    exact ⟨⟨hrDne, hrDdir⟩, heq, heq ▸ isClosed_iInf_of_directed hrDne hrDdir⟩
  refine ⟨h1, fun k b hk ↦ ⟨fun h ↦ ?_, fun ⟨a, hka, hrab⟩ ↦ ?_⟩,
      fun k o hk ho ↦ ⟨fun h ↦ ?_, fun ⟨a, b, hka, hbo, hrab⟩ ↦ ?_⟩⟩
  · obtain ⟨D, hDne, hDdir, rfl⟩ := isClosed_iff_exists_directed.mp hk
    obtain ⟨⟨hrDne, hrDdir⟩, heq, _⟩ := h1 D hDne hDdir
    rw [heq] at h
    obtain ⟨c, ⟨a, ha, hrac⟩, hcb⟩ := (iInf_le_toCE_of_directed hrDne hrDdir).mp h
    exact ⟨a, iInf₂_le a ha, hm.2 hrac hcb⟩
  · exact (slantedDiaSigma_mono (diaOfSubord r) hka).trans
      ((slantedDiaSigma_toCE (lemma_4_3_7 hm.1.2) a).le.trans (iInf₂_le b hrab))
  · obtain ⟨D, hDne, hDdir, rfl⟩ := isClosed_iff_exists_directed.mp hk
    obtain ⟨U, hUne, hUdir, rfl⟩ := isOpen_iff_exists_directed.mp ho
    obtain ⟨⟨hrDne, hrDdir⟩, heq, _⟩ := h1 D hDne hDdir
    rw [heq] at h
    obtain ⟨c, ⟨a, ha, hrac⟩, b, hb, hcb⟩ :=
      (iInf_le_iSup_of_directed hrDne hrDdir hUne hUdir).mp h
    exact ⟨a, b, iInf₂_le a ha, le_iSup₂_of_le b hb le_rfl, hm.2 hrac hcb⟩
  · exact (slantedDiaSigma_mono (diaOfSubord r) hka).trans
      ((slantedDiaSigma_toCE (lemma_4_3_7 hm.1.2) a).le.trans ((iInf₂_le b hrab).trans hbo))

/-- Lemma 4.6(2): directed preimage, openness, and compactness reductions for `■^π` of a
`■`-monotone proto-subordination `S`. -/
theorem lemma_4_6_2 {r : A → A → Prop} (hm : IsBoxMonotone r) :
    (∀ (U : Set A), U.Nonempty → DirectedOn (· ≤ ·) U →
      let rU : Set A := {c | ∃ a ∈ U, r c a}
      let o := ⨆ a ∈ U, toCE a
      (rU.Nonempty ∧ DirectedOn (· ≤ ·) rU) ∧
      (slantedBoxPi (boxOfSubord r) o = ⨆ c ∈ rU, toCE c ∧
        IsOpen (slantedBoxPi (boxOfSubord r) o))) ∧
    (∀ (o : CanonicalExtension A) (a : A), IsOpen o →
      (toCE a ≤ slantedBoxPi (boxOfSubord r) o ↔ ∃ b : A, toCE b ≤ o ∧ r a b)) ∧
    (∀ (k o : CanonicalExtension A), IsClosed k → IsOpen o →
      (k ≤ slantedBoxPi (boxOfSubord r) o ↔
        ∃ a b : A, k ≤ toCE a ∧ toCE b ≤ o ∧ r a b)) := by
  have h1 : ∀ (U : Set A), U.Nonempty → DirectedOn (· ≤ ·) U →
      let rU : Set A := {c | ∃ a ∈ U, r c a}
      let o := ⨆ a ∈ U, toCE a
      (rU.Nonempty ∧ DirectedOn (· ≤ ·) rU) ∧
      (slantedBoxPi (boxOfSubord r) o = ⨆ c ∈ rU, toCE c ∧
        IsOpen (slantedBoxPi (boxOfSubord r) o)) := by
    intro U hUne hUdir rU o
    have hrUne : rU.Nonempty :=
      let ⟨a, ha⟩ := hUne; let ⟨c, hc⟩ := hm.1.1.2 a; ⟨c, a, ha, hc⟩
    have hrUdir : DirectedOn (· ≤ ·) rU := by
      rintro c₁ ⟨a₁, ha₁, hrc₁⟩ c₂ ⟨a₂, ha₂, hrc₂⟩
      obtain ⟨a, ha, ha₁', ha₂'⟩ := hUdir a₁ ha₁ a₂ ha₂
      obtain ⟨c, hrc, hc₁, hc₂⟩ := hm.1.1.1 (hm.1.2 hrc₁ ha₁') (hm.1.2 hrc₂ ha₂')
      exact ⟨c, ⟨a, ha, hrc⟩, hc₁, hc₂⟩
    have ho : IsOpen o := isOpen_iSup_of_directed hUne hUdir
    have heq : slantedBoxPi (boxOfSubord r) o = ⨆ c ∈ rU, toCE c := by
      rw [slantedBoxPi_of_isOpen _ ho, slantedBoxPiOpen_def]
      refine le_antisymm (iSup₂_le fun a hao ↦ iSup₂_le fun c hrca ↦ ?_)
        (iSup₂_le fun c ⟨a, ha, hrca⟩ ↦ le_iSup₂_of_le a (le_iSup₂_of_le a ha le_rfl)
          (le_iSup₂_of_le c hrca le_rfl))
      obtain ⟨d, hd, had⟩ := (toCE_le_iSup_of_directed hUne hUdir).mp hao
      exact le_iSup₂_of_le c ⟨d, hd, hm.1.2 hrca had⟩ le_rfl
    exact ⟨⟨hrUne, hrUdir⟩, heq, heq ▸ isOpen_iSup_of_directed hrUne hrUdir⟩
  refine ⟨h1, fun o a ho ↦ ⟨fun h ↦ ?_, fun ⟨b, hbo, hrab⟩ ↦ ?_⟩,
      fun k o hk ho ↦ ⟨fun h ↦ ?_, fun ⟨a, b, hka, hbo, hrab⟩ ↦ ?_⟩⟩
  · obtain ⟨U, hUne, hUdir, rfl⟩ := isOpen_iff_exists_directed.mp ho
    obtain ⟨⟨hrUne, hrUdir⟩, heq, _⟩ := h1 U hUne hUdir
    rw [heq] at h
    obtain ⟨c, ⟨b, hb, hrcb⟩, hac⟩ := (toCE_le_iSup_of_directed hrUne hrUdir).mp h
    exact ⟨b, le_iSup₂_of_le b hb le_rfl, hm.2 hac hrcb⟩
  · exact (le_iSup₂_of_le a hrab le_rfl).trans
      ((slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) b).ge.trans (slantedBoxPi_mono (boxOfSubord r) hbo))
  · obtain ⟨D, hDne, hDdir, rfl⟩ := isClosed_iff_exists_directed.mp hk
    obtain ⟨U, hUne, hUdir, rfl⟩ := isOpen_iff_exists_directed.mp ho
    obtain ⟨⟨hrUne, hrUdir⟩, heq, _⟩ := h1 U hUne hUdir
    rw [heq] at h
    obtain ⟨a, ha, c, ⟨b, hb, hrcb⟩, hac⟩ :=
      (iInf_le_iSup_of_directed hDne hDdir hrUne hrUdir).mp h
    exact ⟨a, b, iInf₂_le a ha, le_iSup₂_of_le b hb le_rfl, hm.2 hac hrcb⟩
  · exact hka.trans ((le_iSup₂_of_le a hrab le_rfl).trans
      ((slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) b).ge.trans
        (slantedBoxPi_mono (boxOfSubord r) hbo)))

/-- Lemma 4.6(3): directed image, openness, and compactness reductions for `▷^π` of a
`▷`-antitone proto-precontact `C`. -/
theorem lemma_4_6_3 {C : A → A → Prop} (hm : IsRTrAntitone C) :
    (∀ (D : Set A), D.Nonempty → DirectedOn (· ≥ ·) D →
      let cD : Set A := {c | ∃ a ∈ D, ¬ C a c}
      let k := ⨅ a ∈ D, toCE a
      (cD.Nonempty ∧ DirectedOn (· ≤ ·) cD) ∧
      (slantedRTrPi (rtrOfPrecontact C) k = ⨆ c ∈ cD, toCE c ∧
        IsOpen (slantedRTrPi (rtrOfPrecontact C) k))) ∧
    (∀ (k : CanonicalExtension A) (a : A), IsClosed k →
      (toCE a ≤ slantedRTrPi (rtrOfPrecontact C) k ↔ ∃ c : A, k ≤ toCE c ∧ ¬ C c a)) ∧
    (∀ (h k : CanonicalExtension A), IsClosed h → IsClosed k →
      (h ≤ slantedRTrPi (rtrOfPrecontact C) k ↔
        ∃ b c : A, h ≤ toCE b ∧ k ≤ toCE c ∧ ¬ C c b)) := by
  have h1 : ∀ (D : Set A), D.Nonempty → DirectedOn (· ≥ ·) D →
      let cD : Set A := {c | ∃ a ∈ D, ¬ C a c}
      let k := ⨅ a ∈ D, toCE a
      (cD.Nonempty ∧ DirectedOn (· ≤ ·) cD) ∧
      (slantedRTrPi (rtrOfPrecontact C) k = ⨆ c ∈ cD, toCE c ∧
        IsOpen (slantedRTrPi (rtrOfPrecontact C) k)) := by
    intro D hDne hDdir cD k
    have hcDne : cD.Nonempty :=
      let ⟨a, ha⟩ := hDne; let ⟨c, hc⟩ := hm.1.1.2 a; ⟨c, a, ha, hc⟩
    have hcDdir : DirectedOn (· ≤ ·) cD := by
      rintro c₁ ⟨a₁, ha₁, hnc₁⟩ c₂ ⟨a₂, ha₂, hnc₂⟩
      obtain ⟨a, ha, ha₁', ha₂'⟩ := hDdir a₁ ha₁ a₂ ha₂
      obtain ⟨c, hnc, hc₁, hc₂⟩ := hm.1.1.1 (hm.1.2 hnc₁ ha₁') (hm.1.2 hnc₂ ha₂')
      exact ⟨c, ⟨a, ha, hnc⟩, hc₁, hc₂⟩
    have hk : IsClosed k := isClosed_iInf_of_directed hDne hDdir
    have heq : slantedRTrPi (rtrOfPrecontact C) k = ⨆ c ∈ cD, toCE c := by
      rw [slantedRTrPi_of_isClosed _ hk, slantedRTrPiClosed_def]
      refine le_antisymm (iSup₂_le fun a hka ↦ iSup₂_le fun c hnca ↦ ?_)
        (iSup₂_le fun c ⟨a, ha, hnca⟩ ↦ le_iSup₂_of_le a (iInf₂_le a ha)
          (le_iSup₂_of_le c hnca le_rfl))
      obtain ⟨d, hd, hda⟩ := (iInf_le_toCE_of_directed hDne hDdir).mp hka
      exact le_iSup₂_of_le c ⟨d, hd, hm.1.2 hnca hda⟩ le_rfl
    exact ⟨⟨hcDne, hcDdir⟩, heq, heq ▸ isOpen_iSup_of_directed hcDne hcDdir⟩
  refine ⟨h1, fun k a hk ↦ ⟨fun h ↦ ?_, fun ⟨c, hkc, hnca⟩ ↦ ?_⟩,
      fun h k hh hk ↦ ⟨fun hle ↦ ?_, fun ⟨b, c, hhb, hkc, hncb⟩ ↦ ?_⟩⟩
  · obtain ⟨D, hDne, hDdir, rfl⟩ := isClosed_iff_exists_directed.mp hk
    obtain ⟨⟨hcDne, hcDdir⟩, heq, _⟩ := h1 D hDne hDdir
    rw [heq] at h
    obtain ⟨b, ⟨c, hc, hncc⟩, hab⟩ := (toCE_le_iSup_of_directed hcDne hcDdir).mp h
    exact ⟨c, iInf₂_le c hc, hm.2 hncc hab⟩
  · exact (le_iSup₂_of_le a hnca le_rfl).trans
      ((slantedRTrPi_toCE (lemma_4_3_9 hm.1.2) c).ge.trans
        (slantedRTrPi_anti (rtrOfPrecontact C) hkc))
  · obtain ⟨E, hEne, hEdir, rfl⟩ := isClosed_iff_exists_directed.mp hh
    obtain ⟨D, hDne, hDdir, rfl⟩ := isClosed_iff_exists_directed.mp hk
    obtain ⟨⟨hcDne, hcDdir⟩, heq, _⟩ := h1 D hDne hDdir
    rw [heq] at hle
    obtain ⟨b, hb, c', ⟨c, hc, hncc⟩, hbc'⟩ :=
      (iInf_le_iSup_of_directed hEne hEdir hcDne hcDdir).mp hle
    exact ⟨b, c, iInf₂_le b hb, iInf₂_le c hc, hm.2 hncc hbc'⟩
  · exact hhb.trans ((le_iSup₂_of_le b hncb le_rfl).trans
      ((slantedRTrPi_toCE (lemma_4_3_9 hm.1.2) c).ge.trans
        (slantedRTrPi_anti (rtrOfPrecontact C) hkc)))

/-- Lemma 4.6(4): directed preimage, openness, and compactness reductions for `▶^π` of a
`▶`-antitone proto-precontact `C`. -/
theorem lemma_4_6_4 {C : A → A → Prop} (hm : IsBTrAntitone C) :
    (∀ (D : Set A), D.Nonempty → DirectedOn (· ≥ ·) D →
      let cD : Set A := {c | ∃ a ∈ D, ¬ C c a}
      let k := ⨅ a ∈ D, toCE a
      (cD.Nonempty ∧ DirectedOn (· ≤ ·) cD) ∧
      (slantedRTrPi (btrOfPrecontact C) k = ⨆ c ∈ cD, toCE c ∧
        IsOpen (slantedRTrPi (btrOfPrecontact C) k))) ∧
    (∀ (k : CanonicalExtension A) (a : A), IsClosed k →
      (toCE a ≤ slantedRTrPi (btrOfPrecontact C) k ↔ ∃ c : A, k ≤ toCE c ∧ ¬ C a c)) ∧
    (∀ (h k : CanonicalExtension A), IsClosed h → IsClosed k →
      (h ≤ slantedRTrPi (btrOfPrecontact C) k ↔
        ∃ b c : A, h ≤ toCE b ∧ k ≤ toCE c ∧ ¬ C b c)) := by
  have hm' : IsRTrAntitone (fun x y ↦ C y x) :=
    ⟨⟨⟨fun {_ _ _} h1 h2 ↦ hm.1.1.1 h1 h2, fun a ↦ hm.1.1.2 a⟩,
      fun {_ _ _} h hab ↦ hm.1.2 h hab⟩, fun {_ _ _} h hab ↦ hm.2 h hab⟩
  have hrw : btrOfPrecontact C = rtrOfPrecontact (fun x y ↦ C y x) := rfl
  simpa only [hrw] using lemma_4_6_3 hm'

/-- Lemma 4.6(5): directed image, closedness, and compactness reductions for `◁^σ` of a
`◁`-antitone dual proto-precontact `D`. -/
theorem lemma_4_6_5 {D : A → A → Prop} (hm : IsLTrAntitone D) :
    (∀ (U : Set A), U.Nonempty → DirectedOn (· ≤ ·) U →
      let dU : Set A := {c | ∃ a ∈ U, ¬ D a c}
      let o := ⨆ a ∈ U, toCE a
      (dU.Nonempty ∧ DirectedOn (· ≥ ·) dU) ∧
      (slantedLTrSigma (ltrOfDualPrecontact D) o = ⨅ c ∈ dU, toCE c ∧
        IsClosed (slantedLTrSigma (ltrOfDualPrecontact D) o))) ∧
    (∀ (o : CanonicalExtension A) (a : A), IsOpen o →
      (slantedLTrSigma (ltrOfDualPrecontact D) o ≤ toCE a ↔ ∃ c : A, toCE c ≤ o ∧ ¬ D c a)) ∧
    (∀ (o p : CanonicalExtension A), IsOpen o → IsOpen p →
      (slantedLTrSigma (ltrOfDualPrecontact D) o ≤ p ↔
        ∃ a c : A, toCE a ≤ p ∧ toCE c ≤ o ∧ ¬ D c a)) := by
  have h1 : ∀ (U : Set A), U.Nonempty → DirectedOn (· ≤ ·) U →
      let dU : Set A := {c | ∃ a ∈ U, ¬ D a c}
      let o := ⨆ a ∈ U, toCE a
      (dU.Nonempty ∧ DirectedOn (· ≥ ·) dU) ∧
      (slantedLTrSigma (ltrOfDualPrecontact D) o = ⨅ c ∈ dU, toCE c ∧
        IsClosed (slantedLTrSigma (ltrOfDualPrecontact D) o)) := by
    intro U hUne hUdir dU o
    have hdUne : dU.Nonempty :=
      let ⟨a, ha⟩ := hUne; let ⟨c, hc⟩ := hm.1.1.2 a; ⟨c, a, ha, hc⟩
    have hdUdir : DirectedOn (· ≥ ·) dU := by
      rintro c₁ ⟨a₁, ha₁, hnd₁⟩ c₂ ⟨a₂, ha₂, hnd₂⟩
      obtain ⟨a, ha, ha₁', ha₂'⟩ := hUdir a₁ ha₁ a₂ ha₂
      obtain ⟨c, hc₁, hc₂, hnc⟩ := hm.1.1.1 (hm.1.2 ha₁' hnd₁) (hm.1.2 ha₂' hnd₂)
      exact ⟨c, ⟨a, ha, hnc⟩, hc₁, hc₂⟩
    have ho : IsOpen o := isOpen_iSup_of_directed hUne hUdir
    have heq : slantedLTrSigma (ltrOfDualPrecontact D) o = ⨅ c ∈ dU, toCE c := by
      rw [slantedLTrSigma_of_isOpen _ ho, slantedLTrSigmaOpen_def]
      refine le_antisymm (le_iInf₂ fun c ⟨a, ha, hnda⟩ ↦ ?_)
        (le_iInf₂ fun a hao ↦ le_iInf₂ fun c hnda ↦ ?_)
      · have hao : toCE a ≤ o := le_iSup₂_of_le a ha le_rfl
        exact (iInf₂_le a hao).trans (iInf₂_le c hnda)
      · obtain ⟨d, hd, had⟩ := (toCE_le_iSup_of_directed hUne hUdir).mp hao
        exact iInf₂_le c ⟨d, hd, hm.1.2 had hnda⟩
    exact ⟨⟨hdUne, hdUdir⟩, heq, heq ▸ isClosed_iInf_of_directed hdUne hdUdir⟩
  refine ⟨h1, fun o a ho ↦ ⟨fun h ↦ ?_, fun ⟨c, hco, hnca⟩ ↦ ?_⟩,
      fun o p ho hp ↦ ⟨fun h ↦ ?_, fun ⟨a, c, hap, hco, hnca⟩ ↦ ?_⟩⟩
  · obtain ⟨U, hUne, hUdir, rfl⟩ := isOpen_iff_exists_directed.mp ho
    obtain ⟨⟨hdUne, hdUdir⟩, heq, _⟩ := h1 U hUne hUdir
    rw [heq] at h
    obtain ⟨b, ⟨c, hc, hndc⟩, hba⟩ := (iInf_le_toCE_of_directed hdUne hdUdir).mp h
    exact ⟨c, le_iSup₂_of_le c hc le_rfl, hm.2 hndc hba⟩
  · exact (slantedLTrSigma_anti (ltrOfDualPrecontact D) hco).trans
      ((slantedLTrSigma_toCE (lemma_4_3_11 hm.1.2) c).le.trans (iInf₂_le a hnca))
  · obtain ⟨U, hUne, hUdir, rfl⟩ := isOpen_iff_exists_directed.mp ho
    obtain ⟨V, hVne, hVdir, rfl⟩ := isOpen_iff_exists_directed.mp hp
    obtain ⟨⟨hdUne, hdUdir⟩, heq, _⟩ := h1 U hUne hUdir
    rw [heq] at h
    obtain ⟨b, ⟨c, hc, hndc⟩, a, ha, hba⟩ :=
      (iInf_le_iSup_of_directed hdUne hdUdir hVne hVdir).mp h
    exact ⟨a, c, le_iSup₂_of_le a ha le_rfl, le_iSup₂_of_le c hc le_rfl, hm.2 hndc hba⟩
  · exact (slantedLTrSigma_anti (ltrOfDualPrecontact D) hco).trans
      ((slantedLTrSigma_toCE (lemma_4_3_11 hm.1.2) c).le.trans ((iInf₂_le a hnca).trans hap))

/-- Lemma 4.6(6): directed preimage, closedness, and compactness reductions for `◀^σ` of a
`◀`-antitone dual proto-precontact `D`. -/
theorem lemma_4_6_6 {D : A → A → Prop} (hm : IsBLTrAntitone D) :
    (∀ (U : Set A), U.Nonempty → DirectedOn (· ≤ ·) U →
      let dU : Set A := {c | ∃ a ∈ U, ¬ D c a}
      let o := ⨆ a ∈ U, toCE a
      (dU.Nonempty ∧ DirectedOn (· ≥ ·) dU) ∧
      (slantedLTrSigma (bltrOfDualPrecontact D) o = ⨅ c ∈ dU, toCE c ∧
        IsClosed (slantedLTrSigma (bltrOfDualPrecontact D) o))) ∧
    (∀ (o : CanonicalExtension A) (a : A), IsOpen o →
      (slantedLTrSigma (bltrOfDualPrecontact D) o ≤ toCE a ↔ ∃ c : A, toCE c ≤ o ∧ ¬ D a c)) ∧
    (∀ (o p : CanonicalExtension A), IsOpen o → IsOpen p →
      (slantedLTrSigma (bltrOfDualPrecontact D) o ≤ p ↔
        ∃ a c : A, toCE a ≤ p ∧ toCE c ≤ o ∧ ¬ D a c)) := by
  have hm' : IsLTrAntitone (fun x y ↦ D y x) :=
    ⟨⟨⟨fun {_ _ _} h1 h2 ↦ hm.1.1.1 h1 h2, fun a ↦ hm.1.1.2 a⟩,
      fun {_ _ _} hab h ↦ hm.1.2 h hab⟩, fun {_ _ _} h hab ↦ hm.2 hab h⟩
  have hrw : bltrOfDualPrecontact D = ltrOfDualPrecontact (fun x y ↦ D y x) := rfl
  simpa only [hrw] using lemma_4_6_5 hm'

end Lemma46

/-! ### Canonical `SlantedLAlg` Bundles for `S^*`, `C^*`, `D^*` and `slantedValid` Bridges -/

section SlantedLAlgInstances

open FirstOrder FirstOrder.Language Order.CanonicalExtension

/-- First-order algebraic signature of bounded lattices (`⊥, ⊤, ⊓, ⊔`). -/
def boundedLatticeLang : Language.{0, 0} where
  Functions
    | 0 => Bool
    | 2 => Bool
    | _ => Empty
  Relations _ := Empty

/-- Canonical `boundedLatticeLang`-structure on any bounded lattice `B` (such as
`CanonicalExtension A` for any preorder `A`). -/
@[instance_reducible]
def boundedLatticeStructure (B : Type*) [Lattice B] [BoundedOrder B] :
    boundedLatticeLang.Structure B where
  funMap {n} f args :=
    match n, f with
    | 0, false => ⊥
    | 0, true => ⊤
    | 2, false => args 0 ⊓ args 1
    | 2, true => args 0 ⊔ args 1
  RelMap r _ := Empty.elim r

/-- Unary modal term `m(t)` in `slantedLanguage boundedLatticeLang Bool` (`false` = `◇`/`▷`/`◁`,
`true` = `■`/`▶`/`◀`). -/
def slantedModalTerm {P : Type*} (b : Bool)
    (t : (slantedLanguage boundedLatticeLang Bool).Term P) :
    (slantedLanguage boundedLatticeLang Bool).Term P :=
  Term.func (L := slantedLanguage boundedLatticeLang Bool) (l := 1) (Sum.inr ⟨b⟩) ![t]

/-- Canonical `SlantedLAlg` `S^*` associated with `(A, r)` (`false` = `◇`, `true` = `■`). -/
def subordSlantedLAlg {A : Type u} [Preorder A] (r : A → A → Prop) :
    SlantedLAlg boundedLatticeLang Bool A where
  algExt := boundedLatticeStructure (CanonicalExtension A)
  mode b := if b then .oMono else .cMono
  op b := if b then boxOfSubord r else diaOfSubord r

/-- Canonical `SlantedLAlg` `C^*` associated with `(A, C)` (`false` = `▷`, `true` = `▶`). -/
def precontactSlantedLAlg {A : Type u} [Preorder A] (C : A → A → Prop) :
    SlantedLAlg boundedLatticeLang Bool A where
  algExt := boundedLatticeStructure (CanonicalExtension A)
  mode _ := .oAnti
  op b := if b then btrOfPrecontact C else rtrOfPrecontact C

/-- Canonical `SlantedLAlg` `D^*` associated with `(A, D)` (`false` = `◁`, `true` = `◀`). -/
def dualPrecontactSlantedLAlg {A : Type u} [Preorder A] (D : A → A → Prop) :
    SlantedLAlg boundedLatticeLang Bool A where
  algExt := boundedLatticeStructure (CanonicalExtension A)
  mode _ := .cAnti
  op b := if b then bltrOfDualPrecontact D else ltrOfDualPrecontact D

/-- Any monotone proto-subordination algebra `(A, r)` yields a well-formed `IsSlantedLAlg` `S^*`. -/
theorem isSlantedLAlg_subord {A : Type u} [Preorder A] {r : A → A → Prop}
    (hr : IsMonotoneSubord r) :
    IsSlantedLAlg (subordSlantedLAlg r) := by
  have hm := (cor_4_5_1_i hr.2.1 hr.1.1).mp hr
  intro b
  cases b
  · exact ⟨hm.closed_dia, hm.mono_dia⟩
  · exact ⟨hm.open_box, hm.mono_box⟩

/-- Any antitone proto-precontact algebra `(A, C)` yields a well-formed `IsSlantedLAlg` `C^*`. -/
theorem isSlantedLAlg_precontact {A : Type u} [Preorder A] {C : A → A → Prop}
    (hC : IsAntitonePrecontact C) :
    IsSlantedLAlg (precontactSlantedLAlg C) := by
  have hm := (cor_4_5_2_anti hC.2.1 hC.1.1).mp hC
  intro b
  cases b
  · exact ⟨hm.open_rtr, hm.anti_rtr⟩
  · exact ⟨hm.open_btr, hm.anti_btr⟩

/-- Any antitone dual proto-precontact algebra `(A, D)` yields a well-formed `IsSlantedLAlg` `D^*`.
-/
theorem isSlantedLAlg_dualPrecontact {A : Type u} [Preorder A] {D : A → A → Prop}
    (hD : IsAntitoneDualPrecontact D) :
    IsSlantedLAlg (dualPrecontactSlantedLAlg D) := by
  have hm := (cor_4_5_3_anti hD.2.1 hD.1.1).mp hD
  intro b
  cases b
  · exact ⟨hm.closed_ltr, hm.anti_ltr⟩
  · exact ⟨hm.closed_bltr, hm.anti_bltr⟩

/-- Definition 2.7 `slantedValid` characterization of `p ≤ ■ p` in `S^*`: for any `■`-monotone
proto-subordination algebra `(A, r)`, `S^* ⊨ p ≤ ■ p` iff `r` is reflexive. -/
theorem slantedValid_subord_refl_iff {A : Type u} [Preorder A] {r : A → A → Prop}
    (hm : IsBoxMonotone r) :
    slantedValid (subordSlantedLAlg r) (Term.var ()) (slantedModalTerm true (Term.var ())) ↔
      ∀ a : A, r a a := by
  have hreal : ∀ a : A,
      @Term.realize (slantedLanguage boundedLatticeLang Bool) _
        (slantedStructure (subordSlantedLAlg r)) Unit (toCE ∘ fun _ ↦ a)
        (slantedModalTerm true (Term.var ())) = boxOfSubord r a := fun a ↦
    slantedBoxPi_toCE (lemma_4_3_8 hm.1.2) a
  refine ⟨fun hv a ↦ ?_, fun hr v ↦ ?_⟩
  · have h := hv (fun _ ↦ a)
    rw [slantedSatisfies_iff, hreal a] at h
    exact (lemma_4_1_1_iii hm.1.1 hm.2 a a).mp h
  · rw [slantedSatisfies_iff]
    have hv_eq : v = fun _ ↦ v () := funext fun u ↦ by cases u; rfl
    rw [hv_eq, hreal (v ())]
    exact (lemma_4_1_1_iii hm.1.1 hm.2 (v ()) (v ())).mpr (hr (v ()))

/-- Definition 2.7 `slantedValid` characterization of `p ≤ ▷ p` in `C^*`: for any `▷`-antitone
proto-precontact algebra `(A, C)`, `C^* ⊨ p ≤ ▷ p` iff `C` is irreflexive. -/
theorem slantedValid_precontact_irrefl_iff {A : Type u} [Preorder A] {C : A → A → Prop}
    (hm : IsRTrAntitone C) :
    slantedValid (precontactSlantedLAlg C) (Term.var ()) (slantedModalTerm false (Term.var ())) ↔
      ∀ a : A, ¬ C a a := by
  have hreal : ∀ a : A,
      @Term.realize (slantedLanguage boundedLatticeLang Bool) _
        (slantedStructure (precontactSlantedLAlg C)) Unit (toCE ∘ fun _ ↦ a)
        (slantedModalTerm false (Term.var ())) = rtrOfPrecontact C a := fun a ↦
    slantedRTrPi_toCE (lemma_4_3_9 hm.1.2) a
  refine ⟨fun hv a ↦ ?_, fun hirr v ↦ ?_⟩
  · have h := hv (fun _ ↦ a)
    rw [slantedSatisfies_iff, hreal a] at h
    exact (lemma_4_1_2_ii hm.1.1 hm.2 a a).mp h
  · rw [slantedSatisfies_iff]
    have hv_eq : v = fun _ ↦ v () := funext fun u ↦ by cases u; rfl
    rw [hv_eq, hreal (v ())]
    exact (lemma_4_1_2_ii hm.1.1 hm.2 (v ()) (v ())).mpr (hirr (v ()))

/-- Definition 2.7 `slantedValid` characterization of `◁ p ≤ p` in `D^*`: for any `◁`-antitone
dual proto-precontact algebra `(A, D)`, `D^* ⊨ ◁ p ≤ p` iff `D` is irreflexive. -/
theorem slantedValid_dualPrecontact_irrefl_iff {A : Type u} [Preorder A] {D : A → A → Prop}
    (hm : IsLTrAntitone D) :
    slantedValid (dualPrecontactSlantedLAlg D) (slantedModalTerm false (Term.var ()))
        (Term.var ()) ↔
      ∀ a : A, ¬ D a a := by
  have hreal : ∀ a : A,
      @Term.realize (slantedLanguage boundedLatticeLang Bool) _
        (slantedStructure (dualPrecontactSlantedLAlg D)) Unit (toCE ∘ fun _ ↦ a)
        (slantedModalTerm false (Term.var ())) = ltrOfDualPrecontact D a := fun a ↦
    slantedLTrSigma_toCE (lemma_4_3_11 hm.1.2) a
  refine ⟨fun hv a ↦ ?_, fun hirr v ↦ ?_⟩
  · have h := hv (fun _ ↦ a)
    rw [slantedSatisfies_iff, hreal a] at h
    exact (lemma_4_1_3_ii hm.1.1 hm.2 a a).mp h
  · rw [slantedSatisfies_iff]
    have hv_eq : v = fun _ ↦ v () := funext fun u ↦ by cases u; rfl
    rw [hv_eq, hreal (v ())]
    exact (lemma_4_1_3_ii hm.1.1 hm.2 (v ()) (v ())).mpr (hirr (v ()))

/-- Non-degenerate joint `SlantedLAlg` witness on the 4-element Boolean algebra `Bool × Bool`:
a non-order subordination relation `r u v ↔ u.1 ≤ v.1` and its compatible precontact and dual
precontact relations yield well-formed `IsSlantedLAlg` instances satisfying `p ≤ ■ p` while
refuting `■ p ≤ p` on `(true, false)`. -/
theorem exists_nontrivial_slantedLAlg_witness :
    ∃ (r C D : Bool × Bool → Bool × Bool → Prop),
      r ≠ (· ≤ ·) ∧
      IsSlantedLAlg (subordSlantedLAlg r) ∧
      IsSlantedLAlg (precontactSlantedLAlg C) ∧
      IsSlantedLAlg (dualPrecontactSlantedLAlg D) ∧
      slantedValid (subordSlantedLAlg r) (Term.var ()) (slantedModalTerm true (Term.var ())) := by
  let r : Bool × Bool → Bool × Bool → Prop := fun u v ↦ u.1 ≤ v.1
  let C : Bool × Bool → Bool × Bool → Prop := subordToPrecontact r
  let D : Bool × Bool → Bool × Bool → Prop := subordToDualPrecontact r
  have hsub : IsSubordAlg r :=
    { s1 := ⟨le_rfl, le_rfl⟩
      s2 {_ _ _} h1 h2 := le_inf h1 h2
      s3 {_ _ _} h1 h2 := sup_le h1 h2
      s4 {_ _ _ _} hab hbc hcd := (Prod.mk_le_mk.mp hab).1.trans
        (hbc.trans (Prod.mk_le_mk.mp hcd).1) }
  have hnorm_r : IsNormalSubord r := (isNormalSubord_iff_isSubordAlg r).mpr hsub
  have hmono_r : IsMonotoneSubord r := ⟨hnorm_r.1.1.1, hnorm_r.2.1.1⟩
  obtain ⟨_, _, _, _, hSB_C, hSB_D, hSF_C, hSF_D, hSI_C, hSI_D, hWO_C, hWO_D,
    hDD_C, hDD_D, hUD_C, hUD_D, _, _, _, _⟩ := cor_3_5_boolean r
  have hanti_C : IsAntitonePrecontact C :=
    ⟨⟨⟨⟨hDD_C.mp hmono_r.1.1.1.1, hSF_C.mp hmono_r.1.1.1.2⟩,
        hSI_C.mp hmono_r.1.1.2⟩, hWO_C.mp hmono_r.1.2⟩,
      ⟨⟨⟨hUD_C.mp hmono_r.2.1.1.1, hSB_C.mp hmono_r.2.1.1.2⟩,
        hWO_C.mp hmono_r.2.1.2⟩, hSI_C.mp hmono_r.2.2⟩⟩
  have hanti_D : IsAntitoneDualPrecontact D :=
    ⟨⟨⟨⟨hDD_D.mp hmono_r.1.1.1.1, hSF_D.mp hmono_r.1.1.1.2⟩,
        hSI_D.mp hmono_r.1.1.2⟩, hWO_D.mp hmono_r.1.2⟩,
      ⟨⟨⟨hUD_D.mp hmono_r.2.1.1.1, hSB_D.mp hmono_r.2.1.1.2⟩,
        hWO_D.mp hmono_r.2.1.2⟩, hSI_D.mp hmono_r.2.2⟩⟩
  have hne : r ≠ (· ≤ ·) := fun heq ↦ by
    have hr : r (false, true) (false, false) := le_rfl
    rw [heq] at hr
    exact absurd hr.2 (by decide)
  refine ⟨r, C, D, hne, isSlantedLAlg_subord hmono_r, isSlantedLAlg_precontact hanti_C,
    isSlantedLAlg_dualPrecontact hanti_D,
    (slantedValid_subord_refl_iff hmono_r.2).mpr fun _ ↦ le_rfl⟩

end SlantedLAlgInstances

end Papers.arxiv_2403_03148
