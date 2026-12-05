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

public import PaperLib.Order.Lattice.CanonicalExtension.Distrib
public import Papers.arxiv_2403_03148.PolyCorrespondence

/-!
# Positive Bi-Subordination Algebras and Quasi-Modal Operators (Section 6.4)

This module formalizes Section 6.4 (`ssec:dunn-saxioms`) of *Obligations and permissions,
algebraically* (`arXiv:2403.03148v1`):

- Celani's quasi-modal operators `Δ_{≺₁}` (preimage ideal) and `∇_{≺₂}` (image filter);
- Filter-ideal operations `F ⊙ I` and `I ⊕ F` on a distributive lattice `A`;
- Canonical-extension counterparts `k ⊙ o` and `o ⊕ k` on `CanonicalExtension A`, together with
  their identifications `k ⊙ o = interior (k ⊔ o)` and `o ⊕ k = closure (o ⊓ k)`;
- Four-way `List.TFAE` characterizations of Dunn's positive bi-subordination conditions `(P1)` and
  `(P2)` via quasi-modal inclusions, interior/closure inequalities, and slanted modal inequalities.

## Main declarations

- `Papers.arxiv_2403_03148.subordPreimageIdeal`, `Papers.arxiv_2403_03148.subordImageFilter`:
  quasi-modal operators `Δ_r` and `∇_r`.
- `Papers.arxiv_2403_03148.filterIdealOdot`, `Papers.arxiv_2403_03148.idealFilterOplus`,
  `Papers.arxiv_2403_03148.ceOdot`, `Papers.arxiv_2403_03148.ceOplus`:
  filter-ideal operations and their canonical-extension representations.
- `Papers.arxiv_2403_03148.ceOdot_eq_interior`, `Papers.arxiv_2403_03148.ceOplus_eq_closure`:
  identifications with canonical-extension interior and closure.
- `Papers.arxiv_2403_03148.bisubord_P1_tfae`, `Papers.arxiv_2403_03148.bisubord_P2_tfae`:
  Section 6.4 main equivalence theorems for `(P1)` and `(P2)`.

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v1`), Section 6.4
  (`ssec:dunn-saxioms`): quasi-modal operators `Δ_{≺₁}`, `∇_{≺₂}`, `⊙`, `⊕`, interior/closure
  identifications, and the four-way characterizations of `(P1)` and `(P2)`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2403_03148

open Order Order.CanonicalExtension

section QuasiModalOperators

variable {A : Type u}

/-- Quasi-modal preimage ideal `Δ_r a := {x : A | r x a}` of a `■`-normal subordination `r`
(Section 6.4, line 3370). -/
def subordPreimageIdeal [Lattice A] [BoundedOrder A] (r : A → A → Prop)
    (hn : IsBoxNormal r) (a : A) : Order.Ideal A where
  carrier := {x : A | r x a}
  lower' := fun {_ _} hxy hy ↦ hn.1.1.2 hxy hy
  nonempty' := let ⟨b, hb⟩ := hn.1.1.1.1.2 a; ⟨b, hb⟩
  directed' x hx y hy :=
    ⟨x ⊔ y, ((lemma3_1_1_sup r).2 hn.1.1.2).mp hn.1.1.1.1.1 hx hy, le_sup_left, le_sup_right⟩

/-- Quasi-modal image filter `∇_r a := {x : A | r a x}` of a `◇`-normal subordination `r`
(Section 6.4, line 3370). -/
def subordImageFilter [Lattice A] [BoundedOrder A] (r : A → A → Prop)
    (hn : IsDiaNormal r) (a : A) : Order.PFilter A where
  dual :=
    { carrier := {x : Aᵒᵈ | r a (OrderDual.ofDual x)}
      lower' := fun {_ _} hxy hx ↦ hn.1.1.2 hx (OrderDual.ofDual_le_ofDual.mpr hxy)
      nonempty' := let ⟨b, hb⟩ := hn.1.1.1.1.2 a; ⟨OrderDual.toDual b, hb⟩
      directed' x hx y hy :=
        ⟨OrderDual.toDual (OrderDual.ofDual x ⊓ OrderDual.ofDual y),
          ((lemma3_1_1_inf r).2 hn.1.1.2).mp hn.1.1.1.1.1 hx hy, inf_le_left, inf_le_right⟩ }

@[simp]
theorem openOfIdeal_subordPreimageIdeal [Lattice A] [BoundedOrder A]
    (r : A → A → Prop) (hn : IsBoxNormal r) (a : A) :
    openOfIdeal (subordPreimageIdeal r hn a) = boxOfSubord r a := by
  rw [openOfIdeal_eq_iSup]
  rfl

@[simp]
theorem closedOfFilter_subordImageFilter [Lattice A] [BoundedOrder A]
    (r : A → A → Prop) (hn : IsDiaNormal r) (a : A) :
    closedOfFilter (subordImageFilter r hn a) = diaOfSubord r a := by
  rw [closedOfFilter_eq_iInf]
  exact le_antisymm (le_iInf₂ fun b hb ↦ iInf₂_le b hb) (le_iInf₂ fun b hb ↦ iInf₂_le b hb)

/-- Celani's filter-ideal operation `F ⊙ I := ⋂ {⌈I ∪ {a}⌉ | a ∈ F}` on a distributive lattice:
`b ∈ F ⊙ I ↔ ∀ a ∈ F, ∃ i ∈ I, b ≤ a ⊔ i` (Section 6.4, eq. 3372). -/
def filterIdealOdot [DistribLattice A] (F : Order.PFilter A) (I : Order.Ideal A) :
    Order.Ideal A where
  carrier := {b : A | ∀ a ∈ F, ∃ i ∈ I, b ≤ a ⊔ i}
  lower' := fun {_ _} hxy hy a ha ↦
    let ⟨i, hi, hyi⟩ := hy a ha; ⟨i, hi, hxy.trans hyi⟩
  nonempty' :=
    let ⟨i₀, hi₀⟩ := I.nonempty
    ⟨i₀, fun _ _ ↦ ⟨i₀, hi₀, le_sup_right⟩⟩
  directed' x hx y hy :=
    ⟨x ⊔ y, fun a ha ↦ by
      obtain ⟨i₁, hi₁, hxi₁⟩ := hx a ha
      obtain ⟨i₂, hi₂, hyi₂⟩ := hy a ha
      refine ⟨i₁ ⊔ i₂, I.sup_mem hi₁ hi₂, ?_⟩
      calc x ⊔ y ≤ (a ⊔ i₁) ⊔ (a ⊔ i₂) := sup_le_sup hxi₁ hyi₂
        _ = a ⊔ (i₁ ⊔ i₂) := by ac_rfl,
      le_sup_left, le_sup_right⟩

/-- Celani's ideal-filter operation `I ⊕ F := ⋂ {⌊F ∪ {a}⌋ | a ∈ I}` on a distributive lattice:
`b ∈ I ⊕ F ↔ ∀ a ∈ I, ∃ f ∈ F, a ⊓ f ≤ b` (Section 6.4, eq. 3372). -/
def idealFilterOplus [DistribLattice A] (I : Order.Ideal A) (F : Order.PFilter A) :
    Order.PFilter A where
  dual :=
    { carrier := {b : Aᵒᵈ | ∀ a ∈ I, ∃ f ∈ F, a ⊓ f ≤ OrderDual.ofDual b}
      lower' := fun {_ _} hxy hx a ha ↦
        let ⟨f, hf, haf⟩ := hx a ha
        ⟨f, hf, haf.trans (OrderDual.ofDual_le_ofDual.mpr hxy)⟩
      nonempty' :=
        let ⟨f₀, hf₀⟩ := F.nonempty
        ⟨OrderDual.toDual f₀, fun _ _ ↦ ⟨f₀, hf₀, inf_le_right⟩⟩
      directed' x hx y hy :=
        ⟨OrderDual.toDual (OrderDual.ofDual x ⊓ OrderDual.ofDual y), fun a ha ↦ by
          obtain ⟨f₁, hf₁, haf₁⟩ := hx a ha
          obtain ⟨f₂, hf₂, haf₂⟩ := hy a ha
          refine ⟨f₁ ⊓ f₂, F.inf_mem hf₁ hf₂, ?_⟩
          calc a ⊓ (f₁ ⊓ f₂) = (a ⊓ f₁) ⊓ (a ⊓ f₂) := by ac_rfl
            _ ≤ OrderDual.ofDual x ⊓ OrderDual.ofDual y := inf_le_inf haf₁ haf₂,
          inf_le_left, inf_le_right⟩ }

/-- Canonical-extension operation `k ⊙ o := ⋁ {b ∈ A | ∀ a, k ≤ a → b ≤ a ⊔ o}`
(Section 6.4, eq. 3382). -/
def ceOdot [SemilatticeSup A] (k o : CanonicalExtension A) : CanonicalExtension A :=
  ⨆ (b : A) (_ : ∀ a : A, k ≤ toCE a → toCE b ≤ toCE a ⊔ o), toCE b

/-- Canonical-extension operation `o ⊕ k := ⋀ {b ∈ A | ∀ a, a ≤ o → a ⊓ k ≤ b}`
(Section 6.4, eq. 3382). -/
def ceOplus [SemilatticeInf A] (o k : CanonicalExtension A) : CanonicalExtension A :=
  ⨅ (b : A) (_ : ∀ a : A, toCE a ≤ o → toCE a ⊓ k ≤ toCE b), toCE b

/-- Identification of `F ⊙ I` with `closedOfFilter F ⊙ openOfIdeal I` in `A^δ`
(Section 6.4, line 3380). -/
theorem openOfIdeal_filterIdealOdot [DistribLattice A]
    (F : Order.PFilter A) (I : Order.Ideal A) :
    openOfIdeal (filterIdealOdot F I) = ceOdot (closedOfFilter F) (openOfIdeal I) := by
  rw [openOfIdeal_eq_iSup, ceOdot]
  have hiff : ∀ b : A, b ∈ filterIdealOdot F I ↔
      ∀ a : A, closedOfFilter F ≤ toCE a → toCE b ≤ toCE a ⊔ openOfIdeal I := by
    intro b
    refine ⟨fun hb a ha ↦ ?_, fun hb a ha ↦ ?_⟩
    · obtain ⟨i, hi, hbi⟩ := hb a (closedOfFilter_le_toCE_iff.mp ha)
      exact (toCE_mono hbi).trans (by
        rw [toCE_sup]; exact sup_le_sup_left (toCE_le_openOfIdeal_iff.mpr hi) _)
    · have hle := hb a (closedOfFilter_le_toCE_iff.mpr ha)
      obtain ⟨x, i, hx, hi, hbx⟩ := (isClosed_le_sup_isOpen_iff (isClosed_toCE b)
        (isOpen_toCE a) ⟨I, rfl⟩).mp hle
      exact ⟨i, toCE_le_openOfIdeal_iff.mp hi, (toCE_le_toCE_iff.mp hbx).trans
        (sup_le_sup_right (toCE_le_toCE_iff.mp hx) i)⟩
  refine le_antisymm (iSup₂_le fun b hb ↦ le_iSup₂_of_le b ((hiff b).mp hb) le_rfl)
    (iSup₂_le fun b hb ↦ le_iSup₂_of_le b ((hiff b).mpr hb) le_rfl)

/-- Identification of `I ⊕ F` with `openOfIdeal I ⊕ closedOfFilter F` in `A^δ`
(Section 6.4, line 3380). -/
theorem closedOfFilter_idealFilterOplus [DistribLattice A]
    (I : Order.Ideal A) (F : Order.PFilter A) :
    closedOfFilter (idealFilterOplus I F) = ceOplus (openOfIdeal I) (closedOfFilter F) := by
  rw [closedOfFilter_eq_iInf, ceOplus]
  have hiff : ∀ b : A, b ∈ idealFilterOplus I F ↔
      ∀ a : A, toCE a ≤ openOfIdeal I → toCE a ⊓ closedOfFilter F ≤ toCE b := by
    intro b
    refine ⟨fun hb a ha ↦ ?_, fun hb a ha ↦ ?_⟩
    · obtain ⟨f, hf, haf⟩ := hb a (toCE_le_openOfIdeal_iff.mp ha)
      exact (inf_le_inf_left (toCE a) (closedOfFilter_le_toCE_iff.mpr hf)).trans
        (by rw [← toCE_inf]; exact toCE_mono haf)
    · have hle := hb a (toCE_le_openOfIdeal_iff.mpr ha)
      obtain ⟨x, f, hx, hf, hxf⟩ := (inf_isClosed_le_isOpen_iff (isClosed_toCE a)
        ⟨F, rfl⟩ (isOpen_toCE b)).mp hle
      exact ⟨f, closedOfFilter_le_toCE_iff.mp hf,
        (inf_le_inf_right f (toCE_le_toCE_iff.mp hx)).trans (toCE_le_toCE_iff.mp hxf)⟩
  refine le_antisymm (le_iInf₂ fun b hb ↦ iInf₂_le b ((hiff b).mpr hb))
    (le_iInf₂ fun b hb ↦ iInf₂_le b ((hiff b).mp hb))

/-- Section 6.4 identity `k ⊙ o = interior (k ⊔ o)` for closed `k` and arbitrary `o` in the
canonical extension of a distributive lattice (lines 3384–3395). -/
theorem ceOdot_eq_interior [DistribLattice A] {k : CanonicalExtension A} (hk : IsClosed k)
    (o : CanonicalExtension A) :
    ceOdot k o = interior (k ⊔ o) := by
  rw [ceOdot, interior_eq_iSup_toCE]
  have hcl_eq : k = ⨅ (a : A) (_ : k ≤ toCE a), toCE a :=
    (le_antisymm (hk.closure_le_iff.mpr le_rfl) (le_closure k)).symm.trans (closure_eq_iInf_toCE k)
  have hsup_eq : k ⊔ o = ⨅ (a : A) (_ : k ≤ toCE a), (toCE a ⊔ o) := by
    conv_lhs => rw [hcl_eq]
    simp_rw [iInf_sup_eq]
  have hiff : ∀ b : A, (∀ a : A, k ≤ toCE a → toCE b ≤ toCE a ⊔ o) ↔ toCE b ≤ k ⊔ o := by
    intro b; rw [hsup_eq, le_iInf₂_iff]
  refine le_antisymm (iSup₂_le fun b hb ↦ le_iSup₂_of_le b ((hiff b).mp hb) le_rfl)
    (iSup₂_le fun b hb ↦ le_iSup₂_of_le b ((hiff b).mpr hb) le_rfl)

/-- Section 6.4 identity `o ⊕ k = closure (o ⊓ k)` for open `o` and arbitrary `k` in the
canonical extension of a distributive lattice (line 3384). -/
theorem ceOplus_eq_closure [DistribLattice A] {o : CanonicalExtension A} (ho : IsOpen o)
    (k : CanonicalExtension A) :
    ceOplus o k = closure (o ⊓ k) := by
  rw [ceOplus, closure_eq_iInf_toCE]
  have hop_eq : o = ⨆ (a : A) (_ : toCE a ≤ o), toCE a :=
    (le_antisymm (interior_le o) (ho.le_interior_iff.mpr le_rfl)).symm.trans
      (interior_eq_iSup_toCE o)
  have hinf_eq : o ⊓ k = ⨆ (a : A) (_ : toCE a ≤ o), (toCE a ⊓ k) := by
    conv_lhs => rw [hop_eq]
    simp_rw [iSup_inf_eq]
  have hiff : ∀ b : A, (∀ a : A, toCE a ≤ o → toCE a ⊓ k ≤ toCE b) ↔ o ⊓ k ≤ toCE b := by
    intro b; rw [hinf_eq, iSup₂_le_iff]
  refine le_antisymm (le_iInf₂ fun b hb ↦ iInf₂_le b ((hiff b).mpr hb))
    (le_iInf₂ fun b hb ↦ iInf₂_le b ((hiff b).mp hb))

/-- Section 6.4 main characterization of `(P1)` (eqs. 3367, 3400, 3406): for any distributive
lattice bi-subordination algebra `(A, ≺₁, ≺₂)` with `■`-normal `≺₁` and `◇`-normal `≺₂`,
`(P1)` is equivalent to Celani's quasi-modal inclusion
`∀ a b, Δ_{≺₁}(a ⊔ b) ≤ ∇_{≺₂} a ⊙ Δ_{≺₁} b`, to `∀ a b, ■₁(a ⊔ b) ≤ interior(◇₂ a ⊔ ■₁ b)`,
and to `∀ a b, ■₁(a ⊔ b) ≤ ◇₂ a ⊔ ■₁ b`. -/
theorem bisubord_P1_tfae [DistribLattice A] [BoundedOrder A]
    {r₁ r₂ : A → A → Prop} (hn₁ : IsBoxNormal r₁) (hn₂ : IsDiaNormal r₂) :
    List.TFAE
      [BisubordP1 r₁ r₂,
       ∀ a b : A, subordPreimageIdeal r₁ hn₁ (a ⊔ b) ≤
         filterIdealOdot (subordImageFilter r₂ hn₂ a) (subordPreimageIdeal r₁ hn₁ b),
       ∀ a b : A, boxOfSubord r₁ (a ⊔ b) ≤ interior (diaOfSubord r₂ a ⊔ boxOfSubord r₁ b),
       ∀ a b : A, boxOfSubord r₁ (a ⊔ b) ≤ diaOfSubord r₂ a ⊔ boxOfSubord r₁ b] := by
  have hm₁ : IsBoxMonotone r₁ := hn₁.1.1
  have h14 : BisubordP1 r₁ r₂ ↔
      ∀ a b : A, boxOfSubord r₁ (a ⊔ b) ≤ diaOfSubord r₂ a ⊔ boxOfSubord r₁ b :=
    prop_5_5_3_i hm₁
  have h34 : (∀ a b : A, boxOfSubord r₁ (a ⊔ b) ≤
      interior (diaOfSubord r₂ a ⊔ boxOfSubord r₁ b)) ↔
      ∀ a b : A, boxOfSubord r₁ (a ⊔ b) ≤ diaOfSubord r₂ a ⊔ boxOfSubord r₁ b :=
    forall₂_congr fun a b ↦ (isOpen_boxOfSubord hm₁.1.1 (a ⊔ b)).le_interior_iff
  have h23 : (∀ a b : A, subordPreimageIdeal r₁ hn₁ (a ⊔ b) ≤
      filterIdealOdot (subordImageFilter r₂ hn₂ a) (subordPreimageIdeal r₁ hn₁ b)) ↔
      ∀ a b : A, boxOfSubord r₁ (a ⊔ b) ≤ interior (diaOfSubord r₂ a ⊔ boxOfSubord r₁ b) := by
    refine forall₂_congr fun a b ↦ ?_
    rw [← openOfIdeal_le_openOfIdeal_iff, openOfIdeal_subordPreimageIdeal,
      openOfIdeal_filterIdealOdot, closedOfFilter_subordImageFilter,
      openOfIdeal_subordPreimageIdeal,
      ceOdot_eq_interior (isClosed_diaOfSubord hn₂.1.1.1.1 a)]
  tfae_have 1 ↔ 4 := h14
  tfae_have 3 ↔ 4 := h34
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Section 6.4 main characterization of `(P2)` (eqs. 3368, 3401, 3407): for any distributive
lattice bi-subordination algebra `(A, ≺₁, ≺₂)` with `■`-normal `≺₁` and `◇`-normal `≺₂`,
`(P2)` is equivalent to Celani's quasi-modal inclusion
`∀ a b, ∇_{≺₂}(a ⊓ b) ≤ Δ_{≺₁} a ⊕ ∇_{≺₂} b`, to `∀ a b, closure(■₁ a ⊓ ◇₂ b) ≤ ◇₂(a ⊓ b)`,
and to `∀ a b, ■₁ a ⊓ ◇₂ b ≤ ◇₂(a ⊓ b)`. -/
theorem bisubord_P2_tfae [DistribLattice A] [BoundedOrder A]
    {r₁ r₂ : A → A → Prop} (hn₁ : IsBoxNormal r₁) (hn₂ : IsDiaNormal r₂) :
    List.TFAE
      [BisubordP2 r₁ r₂,
       ∀ a b : A, subordImageFilter r₂ hn₂ (a ⊓ b) ≤
         idealFilterOplus (subordPreimageIdeal r₁ hn₁ a) (subordImageFilter r₂ hn₂ b),
       ∀ a b : A, closure (boxOfSubord r₁ a ⊓ diaOfSubord r₂ b) ≤ diaOfSubord r₂ (a ⊓ b),
       ∀ a b : A, boxOfSubord r₁ a ⊓ diaOfSubord r₂ b ≤ diaOfSubord r₂ (a ⊓ b)] := by
  have hm₂ : IsDiaMonotone r₂ := hn₂.1.1
  have h14 : BisubordP2 r₁ r₂ ↔
      ∀ a b : A, boxOfSubord r₁ a ⊓ diaOfSubord r₂ b ≤ diaOfSubord r₂ (a ⊓ b) :=
    prop_5_5_3_ii hm₂
  have h34 : (∀ a b : A, closure (boxOfSubord r₁ a ⊓ diaOfSubord r₂ b) ≤
      diaOfSubord r₂ (a ⊓ b)) ↔
      ∀ a b : A, boxOfSubord r₁ a ⊓ diaOfSubord r₂ b ≤ diaOfSubord r₂ (a ⊓ b) :=
    forall₂_congr fun a b ↦ (isClosed_diaOfSubord hm₂.1.1 (a ⊓ b)).closure_le_iff
  have h23 : (∀ a b : A, subordImageFilter r₂ hn₂ (a ⊓ b) ≤
      idealFilterOplus (subordPreimageIdeal r₁ hn₁ a) (subordImageFilter r₂ hn₂ b)) ↔
      ∀ a b : A, closure (boxOfSubord r₁ a ⊓ diaOfSubord r₂ b) ≤ diaOfSubord r₂ (a ⊓ b) := by
    refine forall₂_congr fun a b ↦ ?_
    rw [← closedOfFilter_le_closedOfFilter_iff, closedOfFilter_subordImageFilter,
      closedOfFilter_idealFilterOplus, openOfIdeal_subordPreimageIdeal,
      closedOfFilter_subordImageFilter,
      ceOplus_eq_closure (isOpen_boxOfSubord hn₁.1.1.1.1 a)]
  tfae_have 1 ↔ 4 := h14
  tfae_have 3 ↔ 4 := h34
  tfae_have 2 ↔ 3 := h23
  tfae_finish

end QuasiModalOperators

end Papers.arxiv_2403_03148
