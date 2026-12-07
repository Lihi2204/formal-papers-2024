module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea De Domenico, Ali Farjami, Krishna
   Manoorkar, Alessandra Palmigiano, Mattia Panettiere, Xiaolong Wang, "Obligations and
   permissions, algebraically", arXiv:2403.03148 (v2), https://arxiv.org/abs/2403.03148. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.CanonicalExtension.Distrib
public import Papers.arxiv_2403_03148.RelationalSlantedBridge

/-!
# Modal Correspondence for Bi-Subordination, sp-, and sdp-Algebras

This module formalizes Propositions 5.5 (`prop:poly correspondence`) and 5.6
(`prop:poly correspondence permission`) of *Obligations and permissions, algebraically*
(`arXiv:2403.03148v2`), characterizing interaction conditions on bi-subordination algebras
`(A, ≺₁, ≺₂)`, subordination-precontact (sp-)algebras `(A, ≺, C)`, and
subordination-dual-precontact (sdp-)algebras `(A, ≺, D)`.

For Proposition 5.6(1), the paper states `(INC) ↔ ∀ a, ■ a ≤ ▷ a` on sp-algebras while its proof
verifies `(INC) ↔ ∀ a, ■ a ≤ ▶ a`; we formalize the general monotone proto-sp equivalence
`SPInc r C ↔ ∀ a, ■ a ≤ ▶ a` (`prop_5_6_1`), the swapped proto-sp equivalence for `■ a ≤ ▷ a`
(`prop_5_6_1_rtr_iff`), and the full sp-algebra equivalence `SPInc r C ↔ ∀ a, ■ a ≤ ▷ a`
(`prop_5_6_1_normal`, which holds via `⊤ ≺ ⊤`), together with a sharpness witness showing that
without `(⊤)` the inequality `■ a ≤ ▷ a` is strictly independent of `(INC)`.

## Main declarations

- `Papers.arxiv_2403_03148.BisubordP1`, `Papers.arxiv_2403_03148.BisubordP2`: Dunn positive
  modal interaction conditions `(P1)` and `(P2)`.
- `Papers.arxiv_2403_03148.SPInc`, `Papers.arxiv_2403_03148.SPCS1`,
  `Papers.arxiv_2403_03148.SPCS2`, `Papers.arxiv_2403_03148.SPCTDown`,
  `Papers.arxiv_2403_03148.SPCTRight`: sp-algebra interaction conditions `(INC)`, `(CS1)`,
  `(CS2)`, `(CT)^↓`, and `(CT)^▷`.
- `Papers.arxiv_2403_03148.prop_5_5_1` .. `Papers.arxiv_2403_03148.prop_5_5_8`:
  Proposition 5.5 bi-subordination modal correspondence.
- `Papers.arxiv_2403_03148.prop_5_6_1`, `Papers.arxiv_2403_03148.prop_5_6_1_normal`,
  `Papers.arxiv_2403_03148.prop_5_6_2_i`, `Papers.arxiv_2403_03148.prop_5_6_3_i`,
  `Papers.arxiv_2403_03148.prop_5_6_3_ii`, `Papers.arxiv_2403_03148.prop_5_6_4_i`,
  `Papers.arxiv_2403_03148.prop_5_6_5_i`:
  Proposition 5.6 sp-algebra and sdp-algebra modal correspondence.

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v2`), Section 5
  (`sec: modal charact`): Propositions 5.5 (`prop:poly correspondence`) and 5.6
  (`prop:poly correspondence permission`).

## Formalization Notes

None (Proposition 5.6(1) holds as stated on full sp-algebras via `prop_5_6_1_normal`, while
`prop_5_6_1` and `prop_5_6_1_proto_not_rtr` clarify the `▶` vs. `▷` distinction on proto
sp-algebras).
-/

@[expose] public section

universe u

namespace Papers.arxiv_2403_03148

open Order Order.CanonicalExtension

section InteractionDefs

/-- Dunn interaction condition `(P1)`: `c ≺₁ a ⊔ b → a ≺₂ d → ∃ e, e ≺₁ b ∧ c ≤ e ⊔ d`. -/
def BisubordP1 {A : Type*} [SemilatticeSup A] (r₁ r₂ : A → A → Prop) : Prop :=
  ∀ ⦃c a b d : A⦄, r₁ c (a ⊔ b) → r₂ a d → ∃ e : A, r₁ e b ∧ c ≤ e ⊔ d

/-- Dunn interaction condition `(P2)`: `a ⊓ b ≺₂ c → d ≺₁ a → ∃ e, b ≺₂ e ∧ d ⊓ e ≤ c`. -/
def BisubordP2 {A : Type*} [SemilatticeInf A] (r₁ r₂ : A → A → Prop) : Prop :=
  ∀ ⦃a b c d : A⦄, r₂ (a ⊓ b) c → r₁ d a → ∃ e : A, r₂ b e ∧ d ⊓ e ≤ c

/-- Inclusion `(INC)` on an sp-algebra: `a ≺ b → ¬ C a b`. -/
def SPInc {A : Type*} (r C : A → A → Prop) : Prop :=
  ∀ ⦃a b : A⦄, r a b → ¬ C a b

/-- Interaction condition `(CS1)`: `a ≺ x ⊔ y → ¬ C a x → a ≺ y`. -/
def SPCS1 {A : Type*} [SemilatticeSup A] (r C : A → A → Prop) : Prop :=
  ∀ ⦃a x y : A⦄, r a (x ⊔ y) → ¬ C a x → r a y

/-- Interaction condition `(CS2)`: `¬ C a (x ⊓ y) → a ≺ x → ¬ C a y`. -/
def SPCS2 {A : Type*} [SemilatticeInf A] (r C : A → A → Prop) : Prop :=
  ∀ ⦃a x y : A⦄, ¬ C a (x ⊓ y) → r a x → ¬ C a y

/-- Interaction condition `(CT)^↓`: `a ≺ b → ¬ C a (b ⊓ c) → ¬ C (a ⊓ b) c`. -/
def SPCTDown {A : Type*} [SemilatticeInf A] (r C : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, r a b → ¬ C a (b ⊓ c) → ¬ C (a ⊓ b) c

/-- Interaction condition `(CT)^▷`: `a ≺ b → ¬ C (a ⊓ b) c → ¬ C a c`. -/
def SPCTRight {A : Type*} [SemilatticeInf A] (r C : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, r a b → ¬ C (a ⊓ b) c → ¬ C a c

end InteractionDefs

section BiSubordCorrespondence

variable {A : Type u}

/-- Proposition 5.5(1): `≺₁ ⊆ ≺₂` iff `∀ a, ◇₂ a ≤ ◇₁ a`. -/
theorem prop_5_5_1 [Preorder A] {r₁ r₂ : A → A → Prop}
    (hm₁ : IsDiaMonotone r₁) (hm₂ : IsDiaMonotone r₂) :
    (∀ a b : A, r₁ a b → r₂ a b) ↔ ∀ a : A, diaOfSubord r₂ a ≤ diaOfSubord r₁ a :=
  ⟨fun h a ↦ (isClosed_diaOfSubord hm₁.1.1 a).le_isClosed_iff.mpr fun b hb ↦
      (lemma_4_1_1_ii hm₂.1.1 hm₂.2 a b).mpr
        (h a b ((lemma_4_1_1_ii hm₁.1.1 hm₁.2 a b).mp hb)),
    fun h a b hab ↦ (lemma_4_1_1_ii hm₂.1.1 hm₂.2 a b).mp
      ((h a).trans ((lemma_4_1_1_ii hm₁.1.1 hm₁.2 a b).mpr hab))⟩

/-- Proposition 5.5(2): `≺₂ ∘ ≺₁ ⊆ ≤` iff `∀ a, ■₂ a ≤ ◇₁ a`. -/
theorem prop_5_5_2 [Preorder A] {r₁ r₂ : A → A → Prop}
    (hd₁ : IsDiaDefined r₁) (hb₂ : IsBoxDefined r₂) :
    (∀ b c : A, (∃ a : A, r₂ b a ∧ r₁ a c) → b ≤ c) ↔
      ∀ a : A, boxOfSubord r₂ a ≤ diaOfSubord r₁ a := by
  constructor
  · intro h a
    refine le_iff_forall_isClosed_le.mpr fun k hk hkbox ↦
      le_iff_forall_le_isOpen.mpr fun o ho hdia ↦ ?_
    obtain ⟨b₀, hb₀⟩ := hb₂.2 a
    obtain ⟨b, hba, hkb⟩ := (hk.le_iSup_of_directed (U := {x : A | r₂ x a})
      ⟨b₀, hb₀⟩ fun x hx y hy ↦ hb₂.1 hx hy).mp hkbox
    obtain ⟨c₀, hc₀⟩ := hd₁.2 a
    obtain ⟨c, hac, hco⟩ := (ho.iInf_le_of_directed (D := {x : A | r₁ a x})
      ⟨c₀, hc₀⟩ fun x hx y hy ↦ hd₁.1 hx hy).mp hdia
    exact hkb.trans ((toCE_mono (h b c ⟨a, hba, hac⟩)).trans hco)
  · intro h b c ⟨a, hba, hac⟩
    exact toCE_le_toCE_iff.mp
      (((lemma_4_1_1_i hba).2).trans ((h a).trans (lemma_4_1_1_i hac).1))

/-- Proposition 5.5(3)(i): on a distributive lattice, `(P1)` iff
`∀ a b, ■₁ (a ⊔ b) ≤ ◇₂ a ⊔ ■₁ b`. -/
theorem prop_5_5_3_i [DistribLattice A] {r₁ r₂ : A → A → Prop}
    (hm₁ : IsBoxMonotone r₁) :
    BisubordP1 r₁ r₂ ↔
      ∀ a b : A, boxOfSubord r₁ (a ⊔ b) ≤ diaOfSubord r₂ a ⊔ boxOfSubord r₁ b := by
  constructor
  · intro hp1 a b
    have h_eq : diaOfSubord r₂ a ⊔ boxOfSubord r₁ b =
        (⨅ d ∈ {d : A | r₂ a d}, toCE d) ⊔ boxOfSubord r₁ b := rfl
    rw [h_eq]
    simp_rw [iInf_sup_eq]
    refine le_iInf₂ fun d had ↦ ?_
    change (⨆ c ∈ {c : A | r₁ c (a ⊔ b)}, toCE c) ≤ toCE d ⊔ boxOfSubord r₁ b
    refine iSup₂_le fun c hcab ↦ ?_
    obtain ⟨e, heb, hced⟩ := hp1 hcab had
    have hle : toCE c ≤ toCE e ⊔ toCE d := by
      rw [← toCE_sup]; exact toCE_mono hced
    exact hle.trans (sup_comm (toCE d) (boxOfSubord r₁ b) ▸
      sup_le_sup_right (lemma_4_1_1_i heb).2 (toCE d))
  · intro h c a b d hcab had
    have hle : toCE c ≤ toCE d ⊔ boxOfSubord r₁ b :=
      (lemma_4_1_1_i hcab).2.trans ((h a b).trans (sup_le_sup_right (lemma_4_1_1_i had).1 _))
    obtain ⟨d', e, hd', he, hce⟩ := (isClosed_le_sup_isOpen_iff (isClosed_toCE c)
      (isOpen_toCE d) (isOpen_boxOfSubord hm₁.1.1 b)).mp hle
    refine ⟨e, (lemma_4_1_1_iii hm₁.1.1 hm₁.2 e b).mp he, ?_⟩
    exact (toCE_le_toCE_iff.mp hce).trans
      ((sup_le_sup_right (toCE_le_toCE_iff.mp hd') e).trans (sup_comm d e).le)

/-- Proposition 5.5(3)(ii): on a distributive lattice, `(P2)` iff
`∀ a b, ■₁ a ⊓ ◇₂ b ≤ ◇₂ (a ⊓ b)`. -/
theorem prop_5_5_3_ii [DistribLattice A] {r₁ r₂ : A → A → Prop}
    (hm₂ : IsDiaMonotone r₂) :
    BisubordP2 r₁ r₂ ↔
      ∀ a b : A, boxOfSubord r₁ a ⊓ diaOfSubord r₂ b ≤ diaOfSubord r₂ (a ⊓ b) := by
  constructor
  · intro hp2 a b
    have h_eq : boxOfSubord r₁ a ⊓ diaOfSubord r₂ b =
        (⨆ d ∈ {d : A | r₁ d a}, toCE d) ⊓ diaOfSubord r₂ b := rfl
    rw [h_eq]
    simp_rw [iSup_inf_eq]
    refine iSup₂_le fun d hda ↦ ?_
    change toCE d ⊓ diaOfSubord r₂ b ≤ ⨅ c ∈ {c : A | r₂ (a ⊓ b) c}, toCE c
    refine le_iInf₂ fun c habc ↦ ?_
    obtain ⟨e, hbe, hdec⟩ := hp2 habc hda
    have hle : toCE d ⊓ toCE e ≤ toCE c := by
      rw [← toCE_inf]; exact toCE_mono hdec
    exact (inf_le_inf_left (toCE d) (lemma_4_1_1_i hbe).1).trans hle
  · intro h a b c d habc hda
    have hle : toCE d ⊓ diaOfSubord r₂ b ≤ toCE c :=
      (inf_le_inf_right (diaOfSubord r₂ b) (lemma_4_1_1_i hda).2).trans
        ((h a b).trans (lemma_4_1_1_i habc).1)
    obtain ⟨d', e, hd', he, hdec⟩ := (inf_isClosed_le_isOpen_iff (isClosed_toCE d)
      (isClosed_diaOfSubord hm₂.1.1 b) (isOpen_toCE c)).mp hle
    refine ⟨e, (lemma_4_1_1_ii hm₂.1.1 hm₂.2 b e).mp he, ?_⟩
    exact (inf_le_inf_right e (toCE_le_toCE_iff.mp hd')).trans (toCE_le_toCE_iff.mp hdec)

/-- Proposition 5.5(4): `≺₂ ∘ ≺₁ ⊆ ≺₁ ∘ ≺₂` iff `∀ a, ◇₁^σ (■₂ a) ≤ ■₂^π (◇₁ a)`. -/
theorem prop_5_5_4 [Preorder A] {r₁ r₂ : A → A → Prop}
    (hm₁ : IsDiaMonotone r₁) (hm₂ : IsBoxMonotone r₂) :
    (∀ b c : A, (∃ a : A, r₂ b a ∧ r₁ a c) → ∃ e : A, r₁ b e ∧ r₂ e c) ↔
      ∀ a : A, slantedDiaSigma (diaOfSubord r₁) (boxOfSubord r₂ a) ≤
        slantedBoxPi (boxOfSubord r₂) (diaOfSubord r₁ a) := by
  constructor
  · intro h a
    refine iSup₂_le fun k hk ↦ le_iInf₂ fun o ho ↦ ?_
    obtain ⟨b₀, hb₀⟩ := hm₂.1.1.2 a
    obtain ⟨b, hba, hkb⟩ := (hk.1.le_iSup_of_directed (U := {x : A | r₂ x a})
      ⟨b₀, hb₀⟩ fun x hx y hy ↦ hm₂.1.1.1 hx hy).mp hk.2
    obtain ⟨c₀, hc₀⟩ := hm₁.1.1.2 a
    obtain ⟨c, hac, hco⟩ := (ho.1.iInf_le_of_directed (D := {x : A | r₁ a x})
      ⟨c₀, hc₀⟩ fun x hx y hy ↦ hm₁.1.1.1 hx hy).mp ho.2
    obtain ⟨e, hbe, hec⟩ := h b c ⟨a, hba, hac⟩
    have h1 : slantedDiaSigmaClosed (diaOfSubord r₁) k ≤ diaOfSubord r₁ b := by
      rw [← slantedDiaSigma_of_isClosed (diaOfSubord r₁) hk.1]
      exact (slantedDiaSigma_mono (diaOfSubord r₁) hkb).trans
        (slantedDiaSigma_toCE (lemma_4_3_7 hm₁.1.2) b).le
    have h2 : boxOfSubord r₂ c ≤ slantedBoxPiOpen (boxOfSubord r₂) o := by
      rw [← slantedBoxPi_of_isOpen (boxOfSubord r₂) ho.1,
        ← slantedBoxPi_toCE (lemma_4_3_8 hm₂.1.2) c]
      exact slantedBoxPi_mono (boxOfSubord r₂) hco
    exact h1.trans ((lemma_4_1_1_i hbe).1.trans ((lemma_4_1_1_i hec).2.trans h2))
  · intro h b c ⟨a, hba, hac⟩
    have hle : diaOfSubord r₁ b ≤ boxOfSubord r₂ c := by
      have h1 : diaOfSubord r₁ b ≤ slantedDiaSigma (diaOfSubord r₁) (boxOfSubord r₂ a) := by
        simpa only [slantedDiaSigma_toCE (lemma_4_3_7 hm₁.1.2) b] using
          slantedDiaSigma_mono (diaOfSubord r₁) (lemma_4_1_1_i hba).2
      have h2 : slantedBoxPi (boxOfSubord r₂) (diaOfSubord r₁ a) ≤ boxOfSubord r₂ c := by
        simpa only [slantedBoxPi_toCE (lemma_4_3_8 hm₂.1.2) c] using
          slantedBoxPi_mono (boxOfSubord r₂) (lemma_4_1_1_i hac).1
      exact h1.trans ((h a).trans h2)
    obtain ⟨e, hbe, hec⟩ :=
      ((isClosed_diaOfSubord hm₁.1.1 b).le_isOpen_iff_exists (isOpen_boxOfSubord hm₂.1.1 c)).mp hle
    exact ⟨e, (lemma_4_1_1_ii hm₁.1.1 hm₁.2 b e).mp hbe,
      (lemma_4_1_1_iii hm₂.1.1 hm₂.2 e c).mp hec⟩

/-- Proposition 5.5(5): `≺₁ ∘ ≺₂ ⊆ ≺₁` iff `∀ a, ◇₁ a ≤ ◇₂^σ (◇₁ a)`. -/
theorem prop_5_5_5 [Preorder A] {r₁ r₂ : A → A → Prop}
    (hm₁ : IsDiaMonotone r₁) (hm₂ : IsDiaMonotone r₂) :
    (∀ a c : A, (∃ b : A, r₁ a b ∧ r₂ b c) → r₁ a c) ↔
      ∀ a : A, diaOfSubord r₁ a ≤ slantedDiaSigma (diaOfSubord r₂) (diaOfSubord r₁ a) := by
  have h46 := (lemma_4_6_1 hm₂).2.1
  constructor
  · intro h a
    obtain ⟨D, hDne, hDdir, heq⟩ := isClosed_iff_exists_directed.mp (isClosed_diaOfSubord hm₁.1.1 a)
    have hcl : IsClosed (slantedDiaSigma (diaOfSubord r₂) (diaOfSubord r₁ a)) := by
      rw [heq]; exact ((lemma_4_6_1 hm₂).1 D hDne hDdir).2.2
    refine hcl.le_isClosed_iff.mpr fun c hc ↦ ?_
    obtain ⟨b, hba, hbc⟩ := (h46 (diaOfSubord r₁ a) c (isClosed_diaOfSubord hm₁.1.1 a)).mp hc
    exact (lemma_4_1_1_i (h a c ⟨b, (lemma_4_1_1_ii hm₁.1.1 hm₁.2 a b).mp hba, hbc⟩)).1
  · intro h a c ⟨b, hab, hbc⟩
    have h2 : slantedDiaSigma (diaOfSubord r₂) (diaOfSubord r₁ a) ≤ diaOfSubord r₂ b := by
      simpa only [slantedDiaSigma_toCE (lemma_4_3_7 hm₂.1.2) b] using
        slantedDiaSigma_mono (diaOfSubord r₂) (lemma_4_1_1_i hab).1
    exact (lemma_4_1_1_ii hm₁.1.1 hm₁.2 a c).mp
      ((h a).trans (h2.trans (lemma_4_1_1_i hbc).1))

/-- Proposition 5.5(6): on a `∨`-semilattice with `⊤`,
`(∀ a b, a ≺₁ b ∧ a ≺₂ b → b = ⊤) ↔ ∀ a, ◇₁ a ⊔ ◇₂ a = ⊤`. -/
theorem prop_5_5_6 [SemilatticeSup A] [OrderTop A] {r₁ r₂ : A → A → Prop}
    (hm₁ : IsDiaMonotone r₁) (hm₂ : IsDiaMonotone r₂) :
    (∀ a b : A, r₁ a b ∧ r₂ a b → b = ⊤) ↔
      ∀ a : A, diaOfSubord r₁ a ⊔ diaOfSubord r₂ a = ⊤ := by
  constructor
  · intro h a
    have hcl : IsClosed (diaOfSubord r₁ a ⊔ diaOfSubord r₂ a) :=
      (isClosed_diaOfSubord hm₁.1.1 a).sup (isClosed_diaOfSubord hm₂.1.1 a)
    refine top_unique (hcl.le_isClosed_iff.mpr fun b hb ↦ ?_)
    rw [sup_le_iff, lemma_4_1_1_ii hm₁.1.1 hm₁.2, lemma_4_1_1_ii hm₂.1.1 hm₂.2] at hb
    rw [h a b hb, toCE_top]
  · intro h a b ⟨h1, h2⟩
    have hsup : (⊤ : CanonicalExtension A) ≤ toCE b := by
      rw [← h a]; exact sup_le (lemma_4_1_1_i h1).1 (lemma_4_1_1_i h2).1
    have htop : toCE (⊤ : A) ≤ toCE b := by rw [toCE_top]; exact hsup
    exact top_unique (toCE_le_toCE_iff.mp htop)

/-- Proposition 5.5(7): on a poset with `⊤`,
`(∀ b, (∀ a, a ≺₁ b) → (∀ a, a ≺₂ b)) ↔ ◇₂ ⊤ ≤ ◇₁ ⊤`. -/
theorem prop_5_5_7 [Preorder A] [OrderTop A] {r₁ r₂ : A → A → Prop}
    (hm₁ : IsDiaMonotone r₁) (hm₂ : IsDiaMonotone r₂) :
    (∀ b : A, (∀ a : A, r₁ a b) → (∀ a : A, r₂ a b)) ↔
      diaOfSubord r₂ (⊤ : A) ≤ diaOfSubord r₁ (⊤ : A) := by
  constructor
  · intro h
    refine (isClosed_diaOfSubord hm₁.1.1 ⊤).le_isClosed_iff.mpr fun b hb ↦ ?_
    have htop1 : r₁ ⊤ b := (lemma_4_1_1_ii hm₁.1.1 hm₁.2 ⊤ b).mp hb
    have hall1 : ∀ a : A, r₁ a b := fun a ↦ hm₁.1.2 le_top htop1
    exact (lemma_4_1_1_i (h b hall1 ⊤)).1
  · intro h b h1 a
    have htop2 : r₂ ⊤ b := (lemma_4_1_1_ii hm₂.1.1 hm₂.2 ⊤ b).mp
      (h.trans (lemma_4_1_1_i (h1 ⊤)).1)
    exact hm₂.1.2 le_top htop2

/-- Proposition 5.5(8): on a poset with `⊥`,
`(∀ a, (∃ b, a ≺₁ b ∧ b ≺₂ ⊥) → a = ⊥) ↔ ■₁^π (■₂ ⊥) = ⊥`. -/
theorem prop_5_5_8 [PartialOrder A] [OrderBot A] {r₁ r₂ : A → A → Prop}
    (hm₁ : IsBoxMonotone r₁) (hm₂ : IsBoxMonotone r₂) :
    (∀ a : A, (∃ b : A, r₁ a b ∧ r₂ b ⊥) → a = ⊥) ↔
      slantedBoxPi (boxOfSubord r₁) (boxOfSubord r₂ (⊥ : A)) = ⊥ := by
  have h46 := (lemma_4_6_2 hm₁).2.1
  constructor
  · intro h
    obtain ⟨U, hUne, hUdir, heq⟩ := isOpen_iff_exists_directed.mp (isOpen_boxOfSubord hm₂.1.1 ⊥)
    have hop : IsOpen (slantedBoxPi (boxOfSubord r₁) (boxOfSubord r₂ (⊥ : A))) := by
      rw [heq]; exact ((lemma_4_6_2 hm₁).1 U hUne hUdir).2.2
    refine bot_unique (hop.le_isOpen_iff.mpr fun a ha ↦ ?_)
    obtain ⟨b, hb, hab⟩ := (h46 (boxOfSubord r₂ ⊥) a (isOpen_boxOfSubord hm₂.1.1 ⊥)).mp ha
    have hbot : a = ⊥ := h a ⟨b, hab, (lemma_4_1_1_iii hm₂.1.1 hm₂.2 b ⊥).mp hb⟩
    rw [hbot, toCE_bot]
  · intro h a ⟨b, hab, hb0⟩
    have hle : toCE a ≤ slantedBoxPi (boxOfSubord r₁) (boxOfSubord r₂ (⊥ : A)) :=
      (h46 (boxOfSubord r₂ ⊥) a (isOpen_boxOfSubord hm₂.1.1 ⊥)).mpr
        ⟨b, (lemma_4_1_1_i hb0).2, hab⟩
    rw [h, ← toCE_bot] at hle
    exact bot_unique (toCE_le_toCE_iff.mp hle)

end BiSubordCorrespondence

section SPAndSDPCorrespondence

variable {A : Type u}

/-- Proposition 5.6(1) (repaired from `■ a ≤ ▷ a` in the text): `(INC)` iff `∀ a, ■ a ≤ ▶ a`. -/
theorem prop_5_6_1 [Preorder A] {r C : A → A → Prop}
    (hm_r : IsBoxMonotone r) (hm_C : IsBTrAntitone C) :
    SPInc r C ↔ ∀ a : A, boxOfSubord r a ≤ btrOfPrecontact C a :=
  ⟨fun hinc a ↦ (isOpen_boxOfSubord hm_r.1.1 a).le_isOpen_iff.mpr fun b hb ↦
      (lemma_4_1_2_i (hinc ((lemma_4_1_1_iii hm_r.1.1 hm_r.2 b a).mp hb))).2,
    fun h a b hab ↦ (lemma_4_1_2_iii hm_C.1.1 hm_C.2 a b).mp
      (((lemma_4_1_1_i hab).2).trans (h b))⟩

/-- Companion characterization of the swapped inequality `∀ a, ■ a ≤ ▷ a` on proto sp-algebras. -/
theorem prop_5_6_1_rtr_iff [Preorder A] {r C : A → A → Prop}
    (hm_r : IsBoxMonotone r) (hm_C : IsRTrAntitone C) :
    (∀ a b : A, r b a → ¬ C a b) ↔ ∀ a : A, boxOfSubord r a ≤ rtrOfPrecontact C a :=
  ⟨fun h a ↦ (isOpen_boxOfSubord hm_r.1.1 a).le_isOpen_iff.mpr fun b hb ↦
      (lemma_4_1_2_i (h a b ((lemma_4_1_1_iii hm_r.1.1 hm_r.2 b a).mp hb))).1,
    fun h a b hba ↦ (lemma_4_1_2_ii hm_C.1.1 hm_C.2 a b).mp
      (((lemma_4_1_1_i hba).2).trans (h a))⟩

/-- Proposition 5.6(1) on full sp-algebras (`IsNormalSubord r` and `IsNormalPrecontact C`):
because `⊤ ≺ ⊤` forces both `(INC)` and `∀ a, ■ a ≤ ▷ a` to collapse to `∀ a b, ¬ C a b`, the
literal equivalence `SPInc r C ↔ ∀ a, ■ a ≤ ▷ a` holds unconditionally on sp-algebras. -/
theorem prop_5_6_1_normal [Lattice A] [BoundedOrder A] {r C : A → A → Prop}
    (hn_r : IsNormalSubord r) (hn_C : IsNormalPrecontact C) :
    SPInc r C ↔ ∀ a : A, boxOfSubord r a ≤ rtrOfPrecontact C a := by
  rw [← prop_5_6_1_rtr_iff hn_r.2.1.1 hn_C.1.1.1]
  have htop : r ⊤ ⊤ := hn_r.2.2
  have hsi : PrecontactSI C := hn_C.1.1.1.1.2
  have hwo : PrecontactWO C := hn_C.1.1.1.2
  exact ⟨fun hinc a b _ ↦ hwo (hsi (hinc htop) le_top) le_top,
    fun h a b _ ↦ hwo (hsi (h ⊤ ⊤ htop) le_top) le_top⟩

/-- Sharpness of `(⊤)` in `prop_5_6_1_normal`: on the bounded distributive lattice `Fin 3`, there
exist a `■`-regular proto-subordination `r` (omitting only `⊤ ≺ ⊤`) and normal precontact
relations `C₁, C₂` such that `SPInc r C₁` holds while `∀ a, ■ a ≤ ▷₁ a` fails, and
`∀ a, ■ a ≤ ▷₂ a` holds while `SPInc r C₂` fails. -/
theorem prop_5_6_1_proto_not_rtr :
    ∃ (r C₁ C₂ : Fin 3 → Fin 3 → Prop),
      IsBoxRegular r ∧ IsNormalPrecontact C₁ ∧ IsNormalPrecontact C₂ ∧
      (SPInc r C₁ ∧ ¬ ∀ a : Fin 3, boxOfSubord r a ≤ rtrOfPrecontact C₁ a) ∧
      ((∀ a : Fin 3, boxOfSubord r a ≤ rtrOfPrecontact C₂ a) ∧ ¬ SPInc r C₂) := by
  let r : Fin 3 → Fin 3 → Prop := fun x _ ↦ x ≤ 1
  let C₁ : Fin 3 → Fin 3 → Prop := fun x y ↦ x = 2 ∧ 1 ≤ y
  let C₂ : Fin 3 → Fin 3 → Prop := fun x y ↦ 1 ≤ x ∧ y = 2
  have hr : IsBoxRegular r :=
    ⟨⟨⟨⟨fun {_ _ _} h1 h2 ↦ ⟨_, sup_le h1 h2, le_sup_left, le_sup_right⟩,
        fun _ ↦ ⟨0, by decide⟩⟩, fun {_ _ _} h _ ↦ h⟩,
      fun {_ _ _} hab h ↦ hab.trans h⟩, fun {_ _ _} h _ ↦ h⟩
  have hC₁ : IsNormalPrecontact C₁ := by
    have hsi : PrecontactSI C₁ :=
      show ∀ a b c : Fin 3, ¬ (b = 2 ∧ 1 ≤ c) → a ≤ b → ¬ (a = 2 ∧ 1 ≤ c) by decide
    have hwo : PrecontactWO C₁ :=
      show ∀ a b c : Fin 3, ¬ (a = 2 ∧ 1 ≤ c) → b ≤ c → ¬ (a = 2 ∧ 1 ≤ b) by decide
    have hor : PrecontactOR C₁ :=
      show ∀ a b c : Fin 3, ¬ (a = 2 ∧ 1 ≤ c) → ¬ (b = 2 ∧ 1 ≤ c) → ¬ (a ⊔ b = 2 ∧ 1 ≤ c) by
        decide
    have hand : PrecontactAND C₁ :=
      show ∀ a b c : Fin 3, ¬ (a = 2 ∧ 1 ≤ b) → ¬ (a = 2 ∧ 1 ≤ c) → ¬ (a = 2 ∧ 1 ≤ b ⊔ c) by
        decide
    have htop : PrecontactTop C₁ := show ¬ ((⊤ : Fin 3) = 2 ∧ 1 ≤ (⊥ : Fin 3)) by decide
    have hbot : PrecontactBot C₁ := show ¬ ((⊥ : Fin 3) = 2 ∧ 1 ≤ (⊤ : Fin 3)) by decide
    have hdefR : IsRTrDefined C₁ := ⟨(lemma3_2_1 C₁).2.1 hand, (lemma3_2_2 C₁).1 hsi |>.1 htop⟩
    have hdefB : IsBTrDefined C₁ := ⟨(lemma3_2_1 C₁).1 hor, (lemma3_2_2 C₁).2 hwo |>.1 hbot⟩
    exact ⟨⟨⟨⟨⟨hdefR, hsi⟩, hwo⟩, hor⟩, hbot⟩, ⟨⟨⟨⟨hdefB, hwo⟩, hsi⟩, hand⟩, htop⟩⟩
  have hC₂ : IsNormalPrecontact C₂ := by
    have hsi : PrecontactSI C₂ :=
      show ∀ a b c : Fin 3, ¬ (1 ≤ b ∧ c = 2) → a ≤ b → ¬ (1 ≤ a ∧ c = 2) by decide
    have hwo : PrecontactWO C₂ :=
      show ∀ a b c : Fin 3, ¬ (1 ≤ a ∧ c = 2) → b ≤ c → ¬ (1 ≤ a ∧ b = 2) by decide
    have hor : PrecontactOR C₂ :=
      show ∀ a b c : Fin 3, ¬ (1 ≤ a ∧ c = 2) → ¬ (1 ≤ b ∧ c = 2) → ¬ (1 ≤ a ⊔ b ∧ c = 2) by
        decide
    have hand : PrecontactAND C₂ :=
      show ∀ a b c : Fin 3, ¬ (1 ≤ a ∧ b = 2) → ¬ (1 ≤ a ∧ c = 2) → ¬ (1 ≤ a ∧ b ⊔ c = 2) by
        decide
    have htop : PrecontactTop C₂ := show ¬ (1 ≤ (⊤ : Fin 3) ∧ (⊥ : Fin 3) = 2) by decide
    have hbot : PrecontactBot C₂ := show ¬ (1 ≤ (⊥ : Fin 3) ∧ (⊤ : Fin 3) = 2) by decide
    have hdefR : IsRTrDefined C₂ := ⟨(lemma3_2_1 C₂).2.1 hand, (lemma3_2_2 C₂).1 hsi |>.1 htop⟩
    have hdefB : IsBTrDefined C₂ := ⟨(lemma3_2_1 C₂).1 hor, (lemma3_2_2 C₂).2 hwo |>.1 hbot⟩
    exact ⟨⟨⟨⟨⟨hdefR, hsi⟩, hwo⟩, hor⟩, hbot⟩, ⟨⟨⟨⟨hdefB, hwo⟩, hsi⟩, hand⟩, htop⟩⟩
  refine ⟨r, C₁, C₂, hr, hC₁, hC₂, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact show ∀ a b : Fin 3, a ≤ 1 → ¬ (a = 2 ∧ 1 ≤ b) by decide
  · rw [← prop_5_6_1_rtr_iff hr.1 hC₁.1.1.1]
    intro hall
    exact hall 2 1 (by decide) ⟨rfl, le_rfl⟩
  · rw [← prop_5_6_1_rtr_iff hr.1 hC₂.1.1.1]
    exact show ∀ a b : Fin 3, b ≤ 1 → ¬ (1 ≤ a ∧ b = 2) by decide
  · intro hinc
    exact hinc (a := 1) (b := 2) le_rfl ⟨le_rfl, rfl⟩

/-- Proposition 5.6(2)(i): on a `∧`-semilattice, `(CT)^▷` iff `∀ a, ▷^π (a ⊓ ◇ a) ≤ ▷ a`. -/
theorem prop_5_6_2_i [SemilatticeInf A] {r C : A → A → Prop}
    (hm_r : IsDiaMonotone r) (hm_C : IsRTrAntitone C) :
    SPCTRight r C ↔
      ∀ a : A, slantedRTrPi (rtrOfPrecontact C) (toCE a ⊓ diaOfSubord r a) ≤
        rtrOfPrecontact C a := by
  have h46 := (lemma_4_6_3 hm_C).2.1
  constructor
  · intro hct a
    have hcl_arg : IsClosed (toCE a ⊓ diaOfSubord r a) :=
      (isClosed_toCE a).inf (isClosed_diaOfSubord hm_r.1.1 a)
    obtain ⟨D, hDne, hDdir, heq⟩ := isClosed_iff_exists_directed.mp hcl_arg
    have hop : IsOpen (slantedRTrPi (rtrOfPrecontact C) (toCE a ⊓ diaOfSubord r a)) := by
      rw [heq]; exact ((lemma_4_6_3 hm_C).1 D hDne hDdir).2.2
    refine hop.le_isOpen_iff.mpr fun c hc ↦ ?_
    obtain ⟨d, hle, hndc⟩ := (h46 (toCE a ⊓ diaOfSubord r a) c hcl_arg).mp hc
    obtain ⟨a', b, ha', hrb, hinf⟩ := (inf_isClosed_le_isOpen_iff (isClosed_toCE a)
      (isClosed_diaOfSubord hm_r.1.1 a) (isOpen_toCE d)).mp hle
    have hab : r a b := (lemma_4_1_1_ii hm_r.1.1 hm_r.2 a b).mp hrb
    have hle_d : a ⊓ b ≤ d :=
      (inf_le_inf_right b (toCE_le_toCE_iff.mp ha')).trans (toCE_le_toCE_iff.mp hinf)
    exact (lemma_4_1_2_i (hct hab (hm_C.1.2 hndc hle_d))).1
  · intro h a b c hab hnbc
    have hle_inf : toCE a ⊓ diaOfSubord r a ≤ toCE (a ⊓ b) := by
      rw [toCE_inf]; exact inf_le_inf_left _ (lemma_4_1_1_i hab).1
    have hmono : rtrOfPrecontact C (a ⊓ b) ≤
        slantedRTrPi (rtrOfPrecontact C) (toCE a ⊓ diaOfSubord r a) := by
      simpa only [slantedRTrPi_toCE (lemma_4_3_9 hm_C.1.2) (a ⊓ b)] using
        slantedRTrPi_anti (rtrOfPrecontact C) hle_inf
    exact (lemma_4_1_2_ii hm_C.1.1 hm_C.2 a c).mp
      (((lemma_4_1_2_i hnbc).1).trans (hmono.trans (h a)))

/-- Proposition 5.6(3)(i): on a Heyting algebra, `(CS2)` iff `∀ a, ◇ a ⇨ ▷ a ≤ ▷ a`. -/
theorem prop_5_6_3_i [HeytingAlgebra A] {r C : A → A → Prop}
    (hm_r : IsDiaMonotone r) (hm_C : IsRTrAntitone C) :
    SPCS2 r C ↔ ∀ a : A, diaOfSubord r a ⇨ rtrOfPrecontact C a ≤ rtrOfPrecontact C a := by
  constructor
  · intro hcs2 a
    refine le_iff_forall_isClosed_le.mpr fun k hk hle ↦ ?_
    have hinf : k ⊓ diaOfSubord r a ≤ rtrOfPrecontact C a := le_himp_iff.mp hle
    obtain ⟨c, b, hkc, hrb, hncb⟩ := (inf_isClosed_le_isOpen_iff hk
      (isClosed_diaOfSubord hm_r.1.1 a) (isOpen_rtrOfPrecontact hm_C.1.1 a)).mp hinf
    have hab : r a b := (lemma_4_1_1_ii hm_r.1.1 hm_r.2 a b).mp hrb
    have hnc : ¬ C a (b ⊓ c) := by
      rw [inf_comm]; exact (lemma_4_1_2_ii hm_C.1.1 hm_C.2 a (c ⊓ b)).mp hncb
    exact hkc.trans (lemma_4_1_2_i (hcs2 hnc hab)).1
  · intro h a b c hnabc hab
    have hinf : toCE c ⊓ diaOfSubord r a ≤ rtrOfPrecontact C a := by
      have hle : toCE (c ⊓ b) ≤ rtrOfPrecontact C a := by
        rw [inf_comm]; exact (lemma_4_1_2_i hnabc).1
      rw [toCE_inf] at hle
      exact (inf_le_inf_left _ (lemma_4_1_1_i hab).1).trans hle
    exact (lemma_4_1_2_ii hm_C.1.1 hm_C.2 a c).mp ((le_himp_iff.mpr hinf).trans (h a))

/-- Proposition 5.6(3)(ii): on a Heyting algebra, `(CT)^↓` iff
`∀ b c, ■ b ⊓ ▶ (b ⊓ c) ≤ b ⇨ ▶ c`. -/
theorem prop_5_6_3_ii [HeytingAlgebra A] {r C : A → A → Prop}
    (hm_r : IsBoxMonotone r) (hm_C : IsBTrAntitone C) :
    SPCTDown r C ↔ ∀ b c : A,
      boxOfSubord r b ⊓ btrOfPrecontact C (b ⊓ c) ≤ toCE b ⇨ btrOfPrecontact C c := by
  constructor
  · intro hct b c
    refine le_iff_forall_isClosed_le.mpr fun k hk hle ↦ ?_
    obtain ⟨a₁₀, ha₁₀⟩ := hm_r.1.1.2 b
    obtain ⟨a₁, ha₁b, hka₁⟩ := (hk.le_iSup_of_directed (U := {x : A | r x b})
      ⟨a₁₀, ha₁₀⟩ fun x hx y hy ↦ hm_r.1.1.1 hx hy).mp (hle.trans inf_le_left)
    obtain ⟨a₂₀, ha₂₀⟩ := hm_C.1.1.2 (b ⊓ c)
    obtain ⟨a₂, ha₂c, hka₂⟩ := (hk.le_iSup_of_directed (U := {x : A | ¬ C x (b ⊓ c)})
      ⟨a₂₀, ha₂₀⟩ fun x hx y hy ↦ hm_C.1.1.1 hx hy).mp (hle.trans inf_le_right)
    have hrb : r (a₁ ⊓ a₂) b := hm_r.2 inf_le_left ha₁b
    have hnc : ¬ C (a₁ ⊓ a₂) (b ⊓ c) := hm_C.2 ha₂c inf_le_right
    have hk_inf : k ≤ toCE (a₁ ⊓ a₂) := by rw [toCE_inf]; exact le_inf hka₁ hka₂
    refine le_himp_iff.mpr ((inf_le_inf_right (toCE b) hk_inf).trans ?_)
    rw [← toCE_inf]
    exact (lemma_4_1_2_i (hct hrb hnc)).2
  · intro h a b c hab hnabc
    have hle : toCE a ≤ toCE b ⇨ btrOfPrecontact C c :=
      (le_inf (lemma_4_1_1_i hab).2 (lemma_4_1_2_i hnabc).2).trans (h b c)
    have hinf : toCE (a ⊓ b) ≤ btrOfPrecontact C c := by
      rw [toCE_inf]; exact le_himp_iff.mp hle
    exact (lemma_4_1_2_iii hm_C.1.1 hm_C.2 (a ⊓ b) c).mp hinf

/-- Proposition 5.6(4)(i): on a co-Heyting algebra, `(CS1)` iff `∀ a, ◇ a ≤ ◇ a \ ▷ a`. -/
theorem prop_5_6_4_i [CoheytingAlgebra A] {r C : A → A → Prop}
    (hm_r : IsDiaMonotone r) (hm_C : IsRTrAntitone C) :
    SPCS1 r C ↔ ∀ a : A, diaOfSubord r a ≤ diaOfSubord r a \ rtrOfPrecontact C a := by
  constructor
  · intro hcs1 a
    refine le_iff_forall_le_isOpen.mpr fun o ho hle ↦ ?_
    have hsup : diaOfSubord r a ≤ rtrOfPrecontact C a ⊔ o := sdiff_le_iff.mp hle
    obtain ⟨b, c, hnb, hco, hsup'⟩ := (isClosed_le_sup_isOpen_iff
      (isClosed_diaOfSubord hm_r.1.1 a) (isOpen_rtrOfPrecontact hm_C.1.1 a) ho).mp hsup
    have hrac : r a c :=
      hcs1 ((lemma_4_1_1_ii hm_r.1.1 hm_r.2 a (b ⊔ c)).mp hsup')
        ((lemma_4_1_2_ii hm_C.1.1 hm_C.2 a b).mp hnb)
    exact ((lemma_4_1_1_i hrac).1).trans hco
  · intro h a x y hr hnx
    have hsup : diaOfSubord r a ≤ rtrOfPrecontact C a ⊔ toCE y := by
      have h1 : diaOfSubord r a ≤ toCE (x ⊔ y) := (lemma_4_1_1_i hr).1
      rw [toCE_sup] at h1
      exact h1.trans (sup_le_sup_right (lemma_4_1_2_i hnx).1 _)
    exact (lemma_4_1_1_ii hm_r.1.1 hm_r.2 a y).mp ((h a).trans (sdiff_le_iff.mpr hsup))

/-- Proposition 5.6(5)(i): on a co-Heyting algebra, `(CT)^◁` iff
`∀ a, ◁ a ≤ ◇^σ (◁ a \ a)`. -/
theorem prop_5_6_5_i [CoheytingAlgebra A] {r D : A → A → Prop}
    (hm_r : IsDiaMonotone r) (hm_D : IsLTrAntitone D) :
    DualPrecontactCT (· \ ·) r D ↔
      ∀ a : A, ltrOfDualPrecontact D a ≤
        slantedDiaSigma (diaOfSubord r) (ltrOfDualPrecontact D a \ toCE a) := by
  have h46 := (lemma_4_6_1 hm_r).2.1
  constructor
  · intro hct a
    have hcl_arg : IsClosed (ltrOfDualPrecontact D a \ toCE a) :=
      isClosed_sdiff_toCE (isClosed_ltrOfDualPrecontact hm_D.1.1 a) a
    obtain ⟨D', hDne, hDdir, heq⟩ := isClosed_iff_exists_directed.mp hcl_arg
    have hcl : IsClosed (slantedDiaSigma (diaOfSubord r)
        (ltrOfDualPrecontact D a \ toCE a)) := by
      rw [heq]; exact ((lemma_4_6_1 hm_r).1 D' hDne hDdir).2.2
    refine hcl.le_isClosed_iff.mpr fun c hc ↦ ?_
    obtain ⟨d, hle_d, hrdc⟩ := (h46 (ltrOfDualPrecontact D a \ toCE a) c hcl_arg).mp hc
    have hsup : ltrOfDualPrecontact D a ≤ toCE (a ⊔ d) := by
      rw [toCE_sup]; exact sdiff_le_iff.mp hle_d
    have hnd : ¬ D a (a ⊔ d) := (lemma_4_1_3_ii hm_D.1.1 hm_D.2 a (a ⊔ d)).mp hsup
    have hsdiff : (a ⊔ d) \ a ≤ d := sdiff_le_iff.mpr le_rfl
    exact (lemma_4_1_3_i (hct hnd (hm_r.1.2 hsdiff hrdc))).1
  · intro h a b c hnd hrbc
    have hle : ltrOfDualPrecontact D a \ toCE a ≤ toCE (b \ a) := by
      rw [toCE_sdiff]; exact sdiff_le_sdiff_right (lemma_4_1_3_i hnd).1
    have hmono : slantedDiaSigma (diaOfSubord r) (ltrOfDualPrecontact D a \ toCE a) ≤
        diaOfSubord r (b \ a) := by
      simpa only [slantedDiaSigma_toCE (lemma_4_3_7 hm_r.1.2) (b \ a)] using
        slantedDiaSigma_mono (diaOfSubord r) hle
    exact (lemma_4_1_3_ii hm_D.1.1 hm_D.2 a c).mp
      ((h a).trans (hmono.trans (lemma_4_1_1_i hrbc).1))

end SPAndSDPCorrespondence

end Papers.arxiv_2403_03148
