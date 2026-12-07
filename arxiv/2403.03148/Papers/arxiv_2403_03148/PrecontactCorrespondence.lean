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
# Modal Correspondence for Proto-Precontact and Dual Proto-Precontact Algebras

This module formalizes Propositions 5.3 (`prop:precontact correspondence`) and 5.4
(`prop:postcontact correspondence`) of *Obligations and permissions, algebraically*
(`arXiv:2403.03148v2`), characterizing first-order conditions on proto-precontact algebras
`(A, C)` and dual proto-precontact algebras `(A, D)` via slanted modal inequalities for
`▷, ▶` and `◁, ◀`.

## Main declarations

- `Papers.arxiv_2403_03148.prop_5_3_1_i` .. `Papers.arxiv_2403_03148.prop_5_3_6_i`:
  Proposition 5.3 characterizations of order inclusions, `(NS)`, `(SFN)`, composition
  inclusions, symmetry, `(CMO)`, `(ALT)^▷`, `(ALT)^▶`, and `(∨∧)`.
- `Papers.arxiv_2403_03148.prop_5_4_1_i` .. `Papers.arxiv_2403_03148.prop_5_4_4_ii`:
  Proposition 5.4 dual characterizations of order inclusions, `(SFN)^◁`, `(SR)`, composition
  inclusions, symmetry, `(CMO)^◁`, and `(ALT)^◁`, `(ALT)^◀`.

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v2`), Section 5
  (`sec: modal charact`): Propositions 5.3 (`prop:precontact correspondence`) and 5.4
  (`prop:postcontact correspondence`).

## Formalization Notes

None (note that Proposition 5.3(2)(ii) holds on normal precontact algebras via `⊥ ¬C ⊤`, while
`prop_5_3_2_antitone` records the sharp `⊤`-free version on antitone proto-precontact algebras).
-/

@[expose] public section

universe u

namespace Papers.arxiv_2403_03148

open Order Order.CanonicalExtension

section PrecontactCorrespondence

variable {A : Type u}

section PrecontactHelpers

variable [Preorder A]

private lemma op_le_slantedRTrPi_op_iff
    {op₁ op₂ op₃ : A → CanonicalExtension A} {P₁ P₂ P₃ : A → A → Prop}
    (hP₁ : ∀ x y : A, toCE y ≤ op₁ x ↔ ¬ P₁ x y)
    (hP₂ : ∀ x y : A, toCE y ≤ op₂ x ↔ ¬ P₂ x y)
    (hP₃ : ∀ x y : A, toCE y ≤ op₃ x ↔ ¬ P₃ x y)
    (hop₁ : ∀ a : A, ∃ x₀, ¬ P₁ a x₀ ∧ DirectedOn (· ≤ ·) {x : A | ¬ P₁ a x} ∧
      op₁ a = ⨆ x ∈ {x : A | ¬ P₁ a x}, toCE x)
    (hop₃ : ∀ a : A, ∃ x₀, ¬ P₃ a x₀ ∧ DirectedOn (· ≤ ·) {x : A | ¬ P₃ a x} ∧
      op₃ a = ⨆ x ∈ {x : A | ¬ P₃ a x}, toCE x)
    (hop₂_anti : Antitone op₂) :
    (∀ a : A, op₃ a ≤ slantedRTrPi op₂ (op₁ a)) ↔
      ∀ a b c : A, ¬ P₃ a b → ¬ P₁ a c → ¬ P₂ c b := by
  constructor
  · intro h a b c h3 h1
    have hb : toCE b ≤ op₃ a := (hP₃ a b).mpr h3
    have hc : toCE c ≤ op₁ a := (hP₁ a c).mpr h1
    have hle := hb.trans ((h a).trans (iInf₂_le (toCE c) ⟨isClosed_toCE c, hc⟩))
    have heq : slantedRTrPiClosed op₂ (toCE c) = op₂ c := by
      rw [← slantedRTrPi_of_isClosed op₂ (isClosed_toCE c), slantedRTrPi_toCE hop₂_anti c]
    rw [heq] at hle
    exact (hP₂ c b).mp hle
  · intro h a
    obtain ⟨y₀, hy₀, hdir3, heq3⟩ := hop₃ a
    have hop3_open : IsOpen (op₃ a) := heq3 ▸ isOpen_iSup_of_directed ⟨y₀, hy₀⟩ hdir3
    refine hop3_open.le_isOpen_iff.mpr fun b hb ↦ ?_
    have h3 : ¬ P₃ a b := (hP₃ a b).mp hb
    refine le_iInf₂ fun k hk ↦ ?_
    obtain ⟨x₀, hx₀, hdir1, heq1⟩ := hop₁ a
    have hk' : k ≤ ⨆ x ∈ {x : A | ¬ P₁ a x}, toCE x := heq1 ▸ hk.2
    obtain ⟨c, h1, hkc⟩ := ((hk.1).le_iSup_of_directed ⟨x₀, hx₀⟩ hdir1).mp hk'
    exact ((hP₂ c b).mpr (h a b c h3 h1)).trans (le_iSup₂_of_le c hkc le_rfl)

private lemma rtr_pair_comm_antitone {C : A → A → Prop} (hanti : IsAntitonePrecontact C) :
    (∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C b c) ↔
      ∀ a b c : A, ¬ C b a → ¬ C c a → ¬ C b c := by
  have hdd := hanti.1.1.1.1
  have hsf := hanti.1.1.1.2
  have hsi := hanti.1.1.2
  have hud := hanti.2.1.1.1
  have hsb := hanti.2.1.1.2
  have hwo := hanti.1.2
  refine ⟨fun h a b c hba hca ↦ ?_, fun h a b c hab hac ↦ ?_⟩
  · obtain ⟨t, hta, hbt, hct⟩ := hud hba hca
    obtain ⟨d, hdt⟩ := hsb t
    exact h d b c (hwo hdt hbt) (hwo hdt hct)
  · obtain ⟨t, hat, hbt, hct⟩ := hdd hab hac
    obtain ⟨d, htd⟩ := hsf t
    exact h d b c (hsi htd hbt) (hsi htd hct)

private lemma rtr_sup_rep {C : A → A → Prop} (hdef : IsRTrDefined C) (a : A) :
    ∃ x₀, ¬ C a x₀ ∧ DirectedOn (· ≤ ·) {x : A | ¬ C a x} ∧
      rtrOfPrecontact C a = ⨆ x ∈ {x : A | ¬ C a x}, toCE x :=
  let ⟨x₀, hx₀⟩ := hdef.2 a
  ⟨x₀, hx₀, fun _ h₁ _ h₂ ↦ hdef.1 h₁ h₂, rfl⟩

private lemma btr_sup_rep {C : A → A → Prop} (hdef : IsBTrDefined C) (a : A) :
    ∃ x₀, ¬ C x₀ a ∧ DirectedOn (· ≤ ·) {x : A | ¬ C x a} ∧
      btrOfPrecontact C a = ⨆ x ∈ {x : A | ¬ C x a}, toCE x :=
  let ⟨x₀, hx₀⟩ := hdef.2 a
  ⟨x₀, hx₀, fun _ h₁ _ h₂ ↦ hdef.1 h₁ h₂, rfl⟩

private def pcOp (isBTr : Bool) (C : A → A → Prop) : A → CanonicalExtension A :=
  if isBTr then btrOfPrecontact C else rtrOfPrecontact C

private def pcRel (isBTr : Bool) (C : A → A → Prop) (x y : A) : Prop :=
  if isBTr then C y x else C x y

private lemma pcOp_iff {isBTr : Bool} {C : A → A → Prop} (hanti : IsAntitonePrecontact C)
    (x y : A) : toCE y ≤ pcOp isBTr C x ↔ ¬ pcRel isBTr C x y := by
  cases isBTr
  · exact lemma_4_1_2_ii hanti.1.1.1 hanti.1.2 x y
  · exact lemma_4_1_2_iii hanti.2.1.1 hanti.1.1.2 y x

private lemma pcOp_sup_rep {isBTr : Bool} {C : A → A → Prop} (hanti : IsAntitonePrecontact C)
    (a : A) : ∃ x₀, ¬ pcRel isBTr C a x₀ ∧ DirectedOn (· ≤ ·) {x : A | ¬ pcRel isBTr C a x} ∧
      pcOp isBTr C a = ⨆ x ∈ {x : A | ¬ pcRel isBTr C a x}, toCE x := by
  cases isBTr
  · exact rtr_sup_rep hanti.1.1.1 a
  · exact btr_sup_rep hanti.2.1.1 a

private lemma pcOp_anti {isBTr : Bool} {C : A → A → Prop} (hanti : IsAntitonePrecontact C) :
    Antitone (pcOp isBTr C) := by
  cases isBTr
  · exact lemma_4_3_9 hanti.1.1.2
  · exact lemma_4_3_10 hanti.1.2

private lemma pcOp_le_slantedRTrPi_iff {C : A → A → Prop} (hanti : IsAntitonePrecontact C)
    (b₃ b₂ b₁ : Bool) :
    (∀ a : A, pcOp b₃ C a ≤ slantedRTrPi (pcOp b₂ C) (pcOp b₁ C a)) ↔
      ∀ a b c : A, ¬ pcRel b₃ C a b → ¬ pcRel b₁ C a c → ¬ pcRel b₂ C c b :=
  op_le_slantedRTrPi_op_iff (pcOp_iff hanti) (pcOp_iff hanti) (pcOp_iff hanti)
    (pcOp_sup_rep hanti) (pcOp_sup_rep hanti) (pcOp_anti hanti)

end PrecontactHelpers

section Prop53Poset

variable [Preorder A] {C : A → A → Prop}

private lemma discreteness_of_not_precontact_sub_le (hanti : IsAntitonePrecontact C)
    (hsub : ∀ a b : A, ¬ C a b → a ≤ b) : ∀ x y : A, x ≤ y → y ≤ x := fun x y hxy ↦ by
  obtain ⟨z, hyz⟩ := hanti.1.1.1.2 y
  exact hsub y x (hanti.1.2 hyz (hxy.trans (hsub y z hyz)))

private lemma discreteness_of_not_precontact_sub_ge (hanti : IsAntitonePrecontact C)
    (hsub : ∀ a b : A, ¬ C a b → b ≤ a) : ∀ x y : A, x ≤ y → y ≤ x := fun x y hxy ↦ by
  obtain ⟨a, hay⟩ := hanti.2.1.1.2 y
  exact hsub x y (hanti.1.1.2 hay (hxy.trans (hsub a y hay)))

/-- Proposition 5.3(1)(i): for antitone `C`, `C^c ⊆ ≤` iff `∀ a, ▷ a ≤ a`. -/
theorem prop_5_3_1_i (hanti : IsAntitonePrecontact C) :
    (∀ a b : A, ¬ C a b → a ≤ b) ↔ ∀ a : A, rtrOfPrecontact C a ≤ toCE a := by
  have hdef := hanti.1.1.1
  have hwo := hanti.1.2
  refine ⟨fun hr a ↦ (isOpen_rtrOfPrecontact hdef a).le_isOpen_iff.mpr fun b hb ↦ ?_,
    fun h a b hnc ↦ ?_⟩
  · exact toCE_mono (discreteness_of_not_precontact_sub_le hanti hr _ _
      (hr a b ((lemma_4_1_2_ii hdef hwo a b).mp hb)))
  · have hsub : ∀ x y : A, ¬ C x y → y ≤ x := fun x y hxy ↦
      toCE_le_toCE_iff.mp (((lemma_4_1_2_i hxy).1).trans (h x))
    exact discreteness_of_not_precontact_sub_ge hanti hsub _ _ (hsub a b hnc)

/-- Direct `▷` correspondence `C^c ⊆ ≥` iff `∀ a, ▷ a ≤ a` under `▷`-antitonicity. -/
theorem prop_5_3_1_i_ge (hanti : IsRTrAntitone C) :
    (∀ a b : A, ¬ C a b → b ≤ a) ↔ ∀ a : A, rtrOfPrecontact C a ≤ toCE a :=
  ⟨fun hr a ↦ (isOpen_rtrOfPrecontact hanti.1.1 a).le_isOpen_iff.mpr fun b hb ↦
      toCE_mono (hr a b ((lemma_4_1_2_ii hanti.1.1 hanti.2 a b).mp hb)),
    fun h a _ hnc ↦ toCE_le_toCE_iff.mp (((lemma_4_1_2_i hnc).1).trans (h a))⟩

/-- Proposition 5.3(1)(ii): for antitone `C`, `≤ ⊆ C^c` iff `∀ a, a ≤ ▷ a`. -/
theorem prop_5_3_1_ii (hanti : IsAntitonePrecontact C) :
    (∀ a b : A, a ≤ b → ¬ C a b) ↔ ∀ a : A, toCE a ≤ rtrOfPrecontact C a := by
  have hdef := hanti.1.1.1
  have hsi := hanti.1.1.2
  have hwo := hanti.1.2
  refine ⟨fun hr a ↦ (lemma_4_1_2_i (hr a a le_rfl)).1, fun h a b hab ↦ ?_⟩
  exact hsi ((lemma_4_1_2_ii hdef hwo b b).mp (h b)) hab

/-- Direct `▷` correspondence `≥ ⊆ C^c` iff `∀ a, a ≤ ▷ a` under `▷`-antitonicity. -/
theorem prop_5_3_1_ii_ge (hanti : IsRTrAntitone C) :
    (∀ a b : A, b ≤ a → ¬ C a b) ↔ ∀ a : A, toCE a ≤ rtrOfPrecontact C a :=
  ⟨fun hr a ↦ (lemma_4_1_2_i (hr a a le_rfl)).1,
    fun h a b hab ↦ (lemma_4_1_2_ii hanti.1.1 hanti.2 a b).mp ((toCE_mono hab).trans (h a))⟩

/-- Proposition 5.3(1)(iii): for antitone `C`, `C^c ⊆ ≥` iff `∀ a, ▶ a ≤ a`. -/
theorem prop_5_3_1_iii (hanti : IsAntitonePrecontact C) :
    (∀ a b : A, ¬ C a b → b ≤ a) ↔ ∀ a : A, btrOfPrecontact C a ≤ toCE a := by
  have hdef := hanti.2.1.1
  have hsi := hanti.2.2
  refine ⟨fun hr a ↦ (isOpen_btrOfPrecontact hdef a).le_isOpen_iff.mpr fun b hb ↦ ?_,
    fun h a b hnc ↦ ?_⟩
  · exact toCE_mono (discreteness_of_not_precontact_sub_ge hanti hr _ _
      (hr b a ((lemma_4_1_2_iii hdef hsi b a).mp hb)))
  · have hsub : ∀ x y : A, ¬ C x y → x ≤ y := fun x y hxy ↦
      toCE_le_toCE_iff.mp (((lemma_4_1_2_i hxy).2).trans (h y))
    exact discreteness_of_not_precontact_sub_le hanti hsub _ _ (hsub a b hnc)

/-- Proposition 5.3(1)(iv): for antitone `C`, `≥ ⊆ C^c` iff `∀ a, a ≤ ▶ a`. -/
theorem prop_5_3_1_iv (hanti : IsAntitonePrecontact C) :
    (∀ a b : A, b ≤ a → ¬ C a b) ↔ ∀ a : A, toCE a ≤ btrOfPrecontact C a := by
  have hdef := hanti.2.1.1
  have hsi := hanti.2.2
  have hwo := hanti.1.2
  refine ⟨fun hr a ↦ (lemma_4_1_2_i (hr a a le_rfl)).2, fun h a b hab ↦ ?_⟩
  exact hwo ((lemma_4_1_2_iii hdef hsi a a).mp (h a)) hab

/-- Proposition 5.3(1)(v): for antitone `C` on a bounded-below poset, `(NS)` iff
`∀ a, a ⊓ ▷ a ≤ ⊥`. -/
theorem prop_5_3_1_v [OrderBot A] (hanti : IsAntitonePrecontact C) :
    PrecontactNS C ↔ ∀ a : A, toCE a ⊓ rtrOfPrecontact C a ≤ ⊥ := by
  have hdef := hanti.1.1.1
  have hsi := hanti.1.1.2
  have hwo := hanti.1.2
  refine ⟨fun hns a ↦ le_iff_forall_isClosed_le.mpr fun k hk hle ↦ ?_, fun h a hna ↦ ?_⟩
  · obtain ⟨D, hDne, hDdir, rfl⟩ := isClosed_iff_exists_directed.mp hk
    obtain ⟨x₁, hx₁, hx₁a⟩ := (iInf_le_toCE_of_directed hDne hDdir).mp (hle.trans inf_le_left)
    obtain ⟨b, hnb, hkb⟩ := ((isClosed_iInf_of_directed hDne hDdir).le_iSup_of_directed
      (U := {x : A | ¬ C a x}) (hdef.2 a) fun x hx y hy ↦ hdef.1 hx hy).mp
      (hle.trans inf_le_right)
    obtain ⟨x₂, hx₂, hx₂b⟩ := (iInf_le_toCE_of_directed hDne hDdir).mp hkb
    obtain ⟨x, hx, hxx₁, hxx₂⟩ := hDdir x₁ hx₁ x₂ hx₂
    have hnxx : ¬ C x x := hsi (hwo hnb (hxx₂.trans hx₂b)) (hxx₁.trans hx₁a)
    exact (iInf₂_le x hx).trans (toCE_bot (A := A) ▸ toCE_mono (hns hnxx))
  · have hle : toCE a ≤ toCE a ⊓ rtrOfPrecontact C a := le_inf le_rfl (lemma_4_1_2_i hna).1
    exact toCE_le_toCE_iff.mp ((hle.trans (h a)).trans (by rw [toCE_bot]))

/-- Proposition 5.3(2)(i) (general antitone form): `(C^c)⁻¹ ∘ C^c ⊆ C^c` iff
`∀ a, ▷ a ≤ ▷^π (▷ a)` iff `∀ a, ▷ a ≤ ▶^π (▷ a)` iff `(C^c)⁻¹ ∘ C^c ⊆ (C^c)⁻¹`. -/
theorem prop_5_3_2_i_antitone (hanti : IsAntitonePrecontact C) :
    ((∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C c b) ↔
      ∀ a : A, rtrOfPrecontact C a ≤
        slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a)) ∧
    ((∀ a : A, rtrOfPrecontact C a ≤
        slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a)) ↔
      ∀ a : A, rtrOfPrecontact C a ≤
        slantedRTrPi (btrOfPrecontact C) (rtrOfPrecontact C a)) ∧
    ((∀ a : A, rtrOfPrecontact C a ≤
        slantedRTrPi (btrOfPrecontact C) (rtrOfPrecontact C a)) ↔
      (∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C b c)) ∧
    ((∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C b c) ↔
      (∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C c b)) := by
  have h1 := pcOp_le_slantedRTrPi_iff hanti false false false
  have h2 := pcOp_le_slantedRTrPi_iff hanti false true false
  simp only [pcOp, pcRel, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have hsymm : (∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C c b) ↔
      (∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C b c) :=
    ⟨fun h a b c hab hac ↦ h a c b hac hab, fun h a b c hab hac ↦ h a c b hac hab⟩
  exact ⟨h1.symm, h1.trans (hsymm.trans h2.symm), h2, hsymm.symm⟩

/-- Proposition 5.3(2)(ii) (general antitone form): `(C^c)⁻¹ ∘ C^c ⊆ C^c` iff
`∀ a, ▶ a ≤ ▶^π (▶ a)` iff `∀ a, ▶ a ≤ ▷^π (▶ a)` iff `(C^c)⁻¹ ∘ C^c ⊆ (C^c)⁻¹`. -/
theorem prop_5_3_2_ii_antitone (hanti : IsAntitonePrecontact C) :
    ((∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C c b) ↔
      ∀ a : A, btrOfPrecontact C a ≤
        slantedRTrPi (btrOfPrecontact C) (btrOfPrecontact C a)) ∧
    ((∀ a : A, btrOfPrecontact C a ≤
        slantedRTrPi (btrOfPrecontact C) (btrOfPrecontact C a)) ↔
      ∀ a : A, btrOfPrecontact C a ≤
        slantedRTrPi (rtrOfPrecontact C) (btrOfPrecontact C a)) ∧
    ((∀ a : A, btrOfPrecontact C a ≤
        slantedRTrPi (rtrOfPrecontact C) (btrOfPrecontact C a)) ↔
      (∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C b c)) := by
  have h1 := pcOp_le_slantedRTrPi_iff hanti true true true
  have h2 := pcOp_le_slantedRTrPi_iff hanti true false true
  simp only [pcOp, pcRel, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have hswap := rtr_pair_comm_antitone hanti
  have hcomm1 : (∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C c b) ↔
      (∀ a b c : A, ¬ C b a → ¬ C c a → ¬ C b c) :=
    (⟨fun h a b c hab hac ↦ h a c b hac hab,
      fun h a b c hab hac ↦ h a c b hac hab⟩ :
      (∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C c b) ↔
        (∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C b c)).trans hswap
  have hmid : (∀ a b c : A, ¬ C b a → ¬ C c a → ¬ C b c) ↔
      (∀ a b c : A, ¬ C b a → ¬ C c a → ¬ C c b) :=
    ⟨fun h a b c hba hca ↦ h a c b hca hba, fun h a b c hba hca ↦ h a c b hca hba⟩
  have hcomm2 : (∀ a b c : A, ¬ C b a → ¬ C c a → ¬ C c b) ↔
      (∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C b c) :=
    hmid.symm.trans hswap.symm
  exact ⟨hcomm1.trans h1.symm, h1.trans (hmid.trans h2.symm), h2.trans hcomm2⟩

/-- Proposition 5.3(2)(iii) (general antitone form): `C^c ∘ C^c ⊆ C^c` iff
`∀ a, ▶ a ≤ ▶^π (▷ a)` iff `∀ a, ▷ a ≤ ▷^π (▶ a)` iff `(C^c)⁻¹ ∘ (C^c)⁻¹ ⊆ (C^c)⁻¹`. -/
theorem prop_5_3_2_iii_antitone (hanti : IsAntitonePrecontact C) :
    ((∀ a b c : A, ¬ C b a → ¬ C a c → ¬ C b c) ↔
      ∀ a : A, btrOfPrecontact C a ≤
        slantedRTrPi (btrOfPrecontact C) (rtrOfPrecontact C a)) ∧
    ((∀ a : A, btrOfPrecontact C a ≤
        slantedRTrPi (btrOfPrecontact C) (rtrOfPrecontact C a)) ↔
      ∀ a : A, rtrOfPrecontact C a ≤
        slantedRTrPi (rtrOfPrecontact C) (btrOfPrecontact C a)) ∧
    ((∀ a : A, rtrOfPrecontact C a ≤
        slantedRTrPi (rtrOfPrecontact C) (btrOfPrecontact C a)) ↔
      (∀ a b c : A, ¬ C c a → ¬ C a b → ¬ C c b)) := by
  have h1 := pcOp_le_slantedRTrPi_iff hanti true true false
  have h2 := pcOp_le_slantedRTrPi_iff hanti false false true
  simp only [pcOp, pcRel, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have hmid : (∀ a b c : A, ¬ C b a → ¬ C a c → ¬ C b c) ↔
      (∀ a b c : A, ¬ C a b → ¬ C c a → ¬ C c b) :=
    ⟨fun h a b c hab hca ↦ h a c b hca hab, fun h a b c hba hac ↦ h a c b hac hba⟩
  have heq : (∀ a b c : A, ¬ C a b → ¬ C c a → ¬ C c b) ↔
      (∀ a b c : A, ¬ C c a → ¬ C a b → ¬ C c b) :=
    ⟨fun h a b c hca hab ↦ h a b c hab hca, fun h a b c hab hca ↦ h a b c hca hab⟩
  exact ⟨h1.symm, h1.trans (hmid.trans h2.symm), h2.trans heq⟩

/-- Proposition 5.3(2)(iv) (general antitone form): `C^c ∘ C^c ⊆ (C^c)⁻¹` iff
`∀ a, ▷ a ≤ ▶^π (▶ a)` iff `∀ a, ▶ a ≤ ▷^π (▷ a)` iff `(C^c)⁻¹ ∘ (C^c)⁻¹ ⊆ C^c`. -/
theorem prop_5_3_2_iv_antitone (hanti : IsAntitonePrecontact C) :
    ((∀ a b c : A, ¬ C b a → ¬ C a c → ¬ C c b) ↔
      ∀ a : A, rtrOfPrecontact C a ≤
        slantedRTrPi (btrOfPrecontact C) (btrOfPrecontact C a)) ∧
    ((∀ a : A, rtrOfPrecontact C a ≤
        slantedRTrPi (btrOfPrecontact C) (btrOfPrecontact C a)) ↔
      ∀ a : A, btrOfPrecontact C a ≤
        slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a)) ∧
    ((∀ a : A, btrOfPrecontact C a ≤
        slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a)) ↔
      (∀ a b c : A, ¬ C a b → ¬ C c a → ¬ C b c)) := by
  have h1 := pcOp_le_slantedRTrPi_iff hanti false true true
  have h2 := pcOp_le_slantedRTrPi_iff hanti true false false
  simp only [pcOp, pcRel, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have heq : (∀ a b c : A, ¬ C b a → ¬ C a c → ¬ C c b) ↔
      (∀ a b c : A, ¬ C a b → ¬ C c a → ¬ C b c) :=
    ⟨fun h a b c hab hca ↦ h a c b hca hab, fun h a b c hba hac ↦ h a c b hac hba⟩
  exact ⟨heq.trans h1.symm, h1.trans (heq.symm.trans h2.symm), h2.trans heq⟩

/-- Proposition 5.3(3)(i) (general antitone form): symmetry `C^c ⊆ (C^c)⁻¹` iff
`(C^c)⁻¹ ⊆ C^c` iff `▷ a ≤ ▶ a` iff `a ≤ ▷^π (▷ a)` iff `▶ a ≤ ▷ a` iff `a ≤ ▶^π (▶ a)`. -/
theorem prop_5_3_3_i_antitone (hanti : IsAntitonePrecontact C) :
    ((∀ a b : A, ¬ C a b → ¬ C b a) ↔ (∀ a b : A, ¬ C b a → ¬ C a b)) ∧
    ((∀ a b : A, ¬ C a b → ¬ C b a) ↔
      ∀ a : A, rtrOfPrecontact C a ≤ btrOfPrecontact C a) ∧
    ((∀ a b : A, ¬ C a b → ¬ C b a) ↔
      ∀ a : A, toCE a ≤ slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a)) ∧
    ((∀ a b : A, ¬ C a b → ¬ C b a) ↔
      ∀ a : A, btrOfPrecontact C a ≤ rtrOfPrecontact C a) ∧
    ((∀ a b : A, ¬ C a b → ¬ C b a) ↔
      ∀ a : A, toCE a ≤ slantedRTrPi (btrOfPrecontact C) (btrOfPrecontact C a)) := by
  have hdef1 := hanti.1.1.1
  have hdef2 := hanti.2.1.1
  have hwo := hanti.1.2
  have hsi := hanti.1.1.2
  have hsymm : (∀ a b : A, ¬ C a b → ¬ C b a) ↔ (∀ a b : A, ¬ C b a → ¬ C a b) :=
    ⟨fun h a b hba ↦ h b a hba, fun h a b hab ↦ h b a hab⟩
  have hrb : (∀ a b : A, ¬ C a b → ¬ C b a) ↔
      ∀ a : A, rtrOfPrecontact C a ≤ btrOfPrecontact C a :=
    ⟨fun h a ↦ (isOpen_rtrOfPrecontact hdef1 a).le_isOpen_iff.mpr fun b hb ↦
        (lemma_4_1_2_i (h a b ((lemma_4_1_2_ii hdef1 hwo a b).mp hb))).2,
      fun h a b hab ↦ (lemma_4_1_2_iii hdef2 hsi b a).mp ((lemma_4_1_2_i hab).1.trans (h a))⟩
  have hbr : (∀ a b : A, ¬ C a b → ¬ C b a) ↔
      ∀ a : A, btrOfPrecontact C a ≤ rtrOfPrecontact C a :=
    ⟨fun h a ↦ (isOpen_btrOfPrecontact hdef2 a).le_isOpen_iff.mpr fun b hb ↦
        (lemma_4_1_2_i (h b a ((lemma_4_1_2_iii hdef2 hsi b a).mp hb))).1,
      fun h a b hab ↦ (lemma_4_1_2_ii hdef1 hwo b a).mp ((lemma_4_1_2_i hab).2.trans (h b))⟩
  have hrr : (∀ a b : A, ¬ C a b → ¬ C b a) ↔
      ∀ a : A, toCE a ≤ slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a) := by
    constructor
    · intro h a
      refine le_iInf₂ fun k hk ↦ ?_
      obtain ⟨b, hnb, hkb⟩ := ((hk.1).le_iSup_of_directed (U := {x : A | ¬ C a x})
        (hdef1.2 a) fun x hx y hy ↦ hdef1.1 hx hy).mp hk.2
      exact ((lemma_4_1_2_i (h a b hnb)).1).trans (le_iSup₂_of_le b hkb le_rfl)
    · intro h a b hab
      have heq : slantedRTrPiClosed (rtrOfPrecontact C) (toCE b) = rtrOfPrecontact C b := by
        rw [← slantedRTrPi_of_isClosed (rtrOfPrecontact C) (isClosed_toCE b),
          slantedRTrPi_toCE (lemma_4_3_9 hsi) b]
      have hle := (h a).trans (iInf₂_le (toCE b) ⟨isClosed_toCE b, (lemma_4_1_2_i hab).1⟩)
      rw [heq] at hle
      exact (lemma_4_1_2_ii hdef1 hwo b a).mp hle
  have hbb : (∀ a b : A, ¬ C a b → ¬ C b a) ↔
      ∀ a : A, toCE a ≤ slantedRTrPi (btrOfPrecontact C) (btrOfPrecontact C a) := by
    constructor
    · intro h a
      refine le_iInf₂ fun k hk ↦ ?_
      obtain ⟨b, hnb, hkb⟩ := ((hk.1).le_iSup_of_directed (U := {x : A | ¬ C x a})
        (hdef2.2 a) fun x hx y hy ↦ hdef2.1 hx hy).mp hk.2
      exact ((lemma_4_1_2_i (h b a hnb)).2).trans (le_iSup₂_of_le b hkb le_rfl)
    · intro h a b hab
      have heq : slantedRTrPiClosed (btrOfPrecontact C) (toCE a) = btrOfPrecontact C a := by
        rw [← slantedRTrPi_of_isClosed (btrOfPrecontact C) (isClosed_toCE a),
          slantedRTrPi_toCE (lemma_4_3_10 hwo) a]
      have hle := (h b).trans (iInf₂_le (toCE a) ⟨isClosed_toCE a, (lemma_4_1_2_i hab).2⟩)
      rw [heq] at hle
      exact (lemma_4_1_2_iii hdef2 hsi b a).mp hle
  exact ⟨hsymm, hrb, hrr, hbr, hbb⟩

end Prop53Poset

section Prop53NormalAndSL

/-- Proposition 5.3(1)(vi): for antitone `C` on a `∨`-semilattice with `⊤`, `(SFN)` iff
`∀ a, ⊤ ≤ a ⊔ ▷ a`. -/
theorem prop_5_3_1_vi [SemilatticeSup A] [OrderTop A] {C : A → A → Prop}
    (hanti : IsAntitonePrecontact C) :
    PrecontactSFN C ↔ ∀ a : A, ⊤ ≤ toCE a ⊔ rtrOfPrecontact C a := by
  have hdef := hanti.1.1.1
  have hwo := hanti.1.2
  refine ⟨fun hsfn a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨b, hnb, htop⟩ := hsfn a
    have hle : toCE (⊤ : A) ≤ toCE (a ⊔ b) := toCE_mono htop
    rw [toCE_top, toCE_sup] at hle
    exact hle.trans (sup_le_sup_left (lemma_4_1_2_i hnb).1 _)
  · have ha' : toCE ⊤ ≤ toCE a ⊔ rtrOfPrecontact C a := by rw [toCE_top]; exact h a
    obtain ⟨c, b, hca, hbr, htop⟩ := (isClosed_le_sup_isOpen_iff (isClosed_toCE ⊤)
      (isOpen_toCE a) (isOpen_rtrOfPrecontact hdef a)).mp ha'
    exact ⟨b, (lemma_4_1_2_ii hdef hwo a b).mp hbr,
      (toCE_le_toCE_iff.mp htop).trans (sup_le_sup_right (toCE_le_toCE_iff.mp hca) b)⟩

/-- Proposition 5.3(2)(i)–(iv) on normal precontact algebras. -/
theorem prop_5_3_2 [SemilatticeSup A] [BoundedOrder A] {C : A → A → Prop}
    (hn : IsNormalPrecontact C) :
    (((∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C c b) ↔
        ∀ a : A, rtrOfPrecontact C a ≤ slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a)) ∧
      ((∀ a : A, rtrOfPrecontact C a ≤ slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a)) ↔
        ∀ a : A, rtrOfPrecontact C a ≤ slantedRTrPi (btrOfPrecontact C) (rtrOfPrecontact C a)) ∧
      ((∀ a : A, rtrOfPrecontact C a ≤ slantedRTrPi (btrOfPrecontact C) (rtrOfPrecontact C a)) ↔
        (∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C b c)) ∧
      ((∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C b c) ↔
        (∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C c b))) ∧
    (((∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C c b) ↔
        ∀ a : A, btrOfPrecontact C a ≤ slantedRTrPi (btrOfPrecontact C) (btrOfPrecontact C a)) ∧
      ((∀ a : A, btrOfPrecontact C a ≤ slantedRTrPi (btrOfPrecontact C) (btrOfPrecontact C a)) ↔
        ∀ a : A, btrOfPrecontact C a ≤ slantedRTrPi (rtrOfPrecontact C) (btrOfPrecontact C a)) ∧
      ((∀ a : A, btrOfPrecontact C a ≤ slantedRTrPi (rtrOfPrecontact C) (btrOfPrecontact C a)) ↔
        (∀ a b c : A, ¬ C a b → ¬ C a c → ¬ C b c))) ∧
    (((∀ a b c : A, ¬ C b a → ¬ C a c → ¬ C b c) ↔
        ∀ a : A, btrOfPrecontact C a ≤ slantedRTrPi (btrOfPrecontact C) (rtrOfPrecontact C a)) ∧
      ((∀ a : A, btrOfPrecontact C a ≤ slantedRTrPi (btrOfPrecontact C) (rtrOfPrecontact C a)) ↔
        ∀ a : A, rtrOfPrecontact C a ≤ slantedRTrPi (rtrOfPrecontact C) (btrOfPrecontact C a)) ∧
      ((∀ a : A, rtrOfPrecontact C a ≤ slantedRTrPi (rtrOfPrecontact C) (btrOfPrecontact C a)) ↔
        (∀ a b c : A, ¬ C c a → ¬ C a b → ¬ C c b))) ∧
    (((∀ a b c : A, ¬ C b a → ¬ C a c → ¬ C c b) ↔
        ∀ a : A, rtrOfPrecontact C a ≤ slantedRTrPi (btrOfPrecontact C) (btrOfPrecontact C a)) ∧
      ((∀ a : A, rtrOfPrecontact C a ≤ slantedRTrPi (btrOfPrecontact C) (btrOfPrecontact C a)) ↔
        ∀ a : A, btrOfPrecontact C a ≤ slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a)) ∧
      ((∀ a : A, btrOfPrecontact C a ≤ slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a)) ↔
        (∀ a b c : A, ¬ C a b → ¬ C c a → ¬ C b c))) :=
  let ha : IsAntitonePrecontact C := ⟨hn.1.1.1, hn.2.1.1⟩
  ⟨prop_5_3_2_i_antitone ha, prop_5_3_2_ii_antitone ha,
    prop_5_3_2_iii_antitone ha, prop_5_3_2_iv_antitone ha⟩

/-- Proposition 5.3(3)(i) on lattice-based precontact algebras. -/
theorem prop_5_3_3 [Lattice A] [BoundedOrder A] {C : A → A → Prop}
    (hn : IsNormalPrecontact C) :
    ((∀ a b : A, ¬ C a b → ¬ C b a) ↔ (∀ a b : A, ¬ C b a → ¬ C a b)) ∧
    ((∀ a b : A, ¬ C a b → ¬ C b a) ↔
      ∀ a : A, rtrOfPrecontact C a ≤ btrOfPrecontact C a) ∧
    ((∀ a b : A, ¬ C a b → ¬ C b a) ↔
      ∀ a : A, toCE a ≤ slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a)) ∧
    ((∀ a b : A, ¬ C a b → ¬ C b a) ↔
      ∀ a : A, btrOfPrecontact C a ≤ rtrOfPrecontact C a) ∧
    ((∀ a b : A, ¬ C a b → ¬ C b a) ↔
      ∀ a : A, toCE a ≤ slantedRTrPi (btrOfPrecontact C) (btrOfPrecontact C a)) :=
  prop_5_3_3_i_antitone ⟨hn.1.1.1, hn.2.1.1⟩

/-- Proposition 5.3(4)(i): on a `∧`-semilattice with `▷`-antitone `C`, `(CMO)` iff
`∀ a, ▷ a ≤ ▷^π (a ⊓ ▷ a)`. -/
theorem prop_5_3_4_i [SemilatticeInf A] {C : A → A → Prop} (hanti : IsRTrAntitone C) :
    PrecontactCMO C ↔
      ∀ a : A, rtrOfPrecontact C a ≤
        slantedRTrPi (rtrOfPrecontact C) (toCE a ⊓ rtrOfPrecontact C a) := by
  have hdef := hanti.1.1
  have hsi := hanti.1.2
  have hwo := hanti.2
  refine ⟨fun hcmo a ↦ (isOpen_rtrOfPrecontact hdef a).le_isOpen_iff.mpr fun b hb ↦ ?_,
    fun h a b c hab hac ↦ ?_⟩
  · have hnb : ¬ C a b := (lemma_4_1_2_ii hdef hwo a b).mp hb
    refine le_iInf₂ fun k hk ↦ ?_
    obtain ⟨c, hnc, hkc⟩ := ((hk.1).le_iSup_of_directed (U := {x : A | ¬ C a x})
      (hdef.2 a) fun x hx y hy ↦ hdef.1 hx hy).mp (hk.2.trans inf_le_right)
    have hka : k ≤ toCE (a ⊓ c) := by
      rw [toCE_inf]
      exact le_inf (hk.2.trans inf_le_left) hkc
    exact ((lemma_4_1_2_i (hcmo hnb hnc)).1).trans (le_iSup₂_of_le (a ⊓ c) hka le_rfl)
  · have hle_inf : toCE (a ⊓ c) ≤ toCE a ⊓ rtrOfPrecontact C a :=
      le_inf (toCE_mono inf_le_left) ((toCE_mono inf_le_right).trans (lemma_4_1_2_i hac).1)
    have hle := ((lemma_4_1_2_i hab).1).trans
      ((h a).trans (iInf₂_le (toCE (a ⊓ c)) ⟨isClosed_toCE _, hle_inf⟩))
    have heq : slantedRTrPiClosed (rtrOfPrecontact C) (toCE (a ⊓ c)) =
        rtrOfPrecontact C (a ⊓ c) := by
      rw [← slantedRTrPi_of_isClosed (rtrOfPrecontact C) (isClosed_toCE _),
        slantedRTrPi_toCE (lemma_4_3_9 hsi) (a ⊓ c)]
    rw [heq] at hle
    exact (lemma_4_1_2_ii hdef hwo (a ⊓ c) b).mp hle

/-- Proposition 5.3(5)(i): on a bounded distributive lattice with `▷`-antitone `C`,
`(ALT)^▷` iff `∀ a, ⊤ ≤ ▷ a ⊔ ▷^π (▷ a)`. -/
theorem prop_5_3_5_i [DistribLattice A] [BoundedOrder A] {C : A → A → Prop}
    (hanti : IsRTrAntitone C) :
    PrecontactALTRight C ↔
      ∀ a : A, ⊤ ≤ rtrOfPrecontact C a ⊔
        slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a) := by
  have hdef := hanti.1.1
  have hsi := hanti.1.2
  have hwo := hanti.2
  constructor
  · intro halt a
    rw [slantedRTrPi_def]
    simp_rw [sup_iInf_eq]
    refine le_iInf₂ fun k hk ↦ ?_
    obtain ⟨b, hnb, hkb⟩ := ((hk.1).le_iSup_of_directed (U := {x : A | ¬ C a x})
      (hdef.2 a) fun x hx y hy ↦ hdef.1 hx hy).mp hk.2
    obtain ⟨c, d, htop, hnc, hnd⟩ := halt hnb
    have hc : toCE c ≤ rtrOfPrecontact C a := (lemma_4_1_2_i hnc).1
    have hd : toCE d ≤ slantedRTrPiClosed (rtrOfPrecontact C) k :=
      ((lemma_4_1_2_i hnd).1).trans (le_iSup₂_of_le b hkb le_rfl)
    have hle : toCE (⊤ : A) ≤ toCE (c ⊔ d) := toCE_mono htop
    rw [toCE_top, toCE_sup] at hle
    exact hle.trans (sup_le_sup hc hd)
  · intro h a b hnb
    have hle : slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a) ≤
        rtrOfPrecontact C b := by
      simpa only [slantedRTrPi_toCE (lemma_4_3_9 hsi)] using
        slantedRTrPi_anti (rtrOfPrecontact C) (lemma_4_1_2_i hnb).1
    have ha' : toCE (⊤ : A) ≤ rtrOfPrecontact C a ⊔
        slantedRTrPi (rtrOfPrecontact C) (rtrOfPrecontact C a) := by rw [toCE_top]; exact h a
    have hsup : toCE ⊤ ≤ rtrOfPrecontact C a ⊔ rtrOfPrecontact C b :=
      ha'.trans (sup_le_sup_left hle _)
    obtain ⟨c, d, hc, hd, htop⟩ := (isClosed_le_sup_isOpen_iff (isClosed_toCE ⊤)
      (isOpen_rtrOfPrecontact hdef a) (isOpen_rtrOfPrecontact hdef b)).mp hsup
    exact ⟨c, d, toCE_le_toCE_iff.mp htop, (lemma_4_1_2_ii hdef hwo a c).mp hc,
      (lemma_4_1_2_ii hdef hwo b d).mp hd⟩

/-- Proposition 5.3(5)(ii): on a bounded distributive lattice with `▶`-antitone `C`,
`(ALT)^▶` iff `∀ a, ⊤ ≤ ▶ a ⊔ ▶^π (▶ a)`. -/
theorem prop_5_3_5_ii [DistribLattice A] [BoundedOrder A] {C : A → A → Prop}
    (hanti : IsBTrAntitone C) :
    PrecontactALTLeft C ↔
      ∀ a : A, ⊤ ≤ btrOfPrecontact C a ⊔
        slantedRTrPi (btrOfPrecontact C) (btrOfPrecontact C a) := by
  have hdef := hanti.1.1
  have hwo := hanti.1.2
  have hsi := hanti.2
  constructor
  · intro halt a
    rw [slantedRTrPi_def]
    simp_rw [sup_iInf_eq]
    refine le_iInf₂ fun k hk ↦ ?_
    obtain ⟨b, hnb, hkb⟩ := ((hk.1).le_iSup_of_directed (U := {x : A | ¬ C x a})
      (hdef.2 a) fun x hx y hy ↦ hdef.1 hx hy).mp hk.2
    obtain ⟨c, d, htop, hnc, hnd⟩ := halt hnb
    have hc : toCE c ≤ btrOfPrecontact C a := (lemma_4_1_2_i hnc).2
    have hd : toCE d ≤ slantedRTrPiClosed (btrOfPrecontact C) k :=
      ((lemma_4_1_2_i hnd).2).trans (le_iSup₂_of_le b hkb le_rfl)
    have hle : toCE (⊤ : A) ≤ toCE (c ⊔ d) := toCE_mono htop
    rw [toCE_top, toCE_sup] at hle
    exact hle.trans (sup_le_sup hc hd)
  · intro h a b hnb
    have hle : slantedRTrPi (btrOfPrecontact C) (btrOfPrecontact C a) ≤
        btrOfPrecontact C b := by
      simpa only [slantedRTrPi_toCE (lemma_4_3_10 hwo)] using
        slantedRTrPi_anti (btrOfPrecontact C) (lemma_4_1_2_i hnb).2
    have ha' : toCE (⊤ : A) ≤ btrOfPrecontact C a ⊔
        slantedRTrPi (btrOfPrecontact C) (btrOfPrecontact C a) := by rw [toCE_top]; exact h a
    have hsup : toCE ⊤ ≤ btrOfPrecontact C a ⊔ btrOfPrecontact C b :=
      ha'.trans (sup_le_sup_left hle _)
    obtain ⟨c, d, hc, hd, htop⟩ := (isClosed_le_sup_isOpen_iff (isClosed_toCE ⊤)
      (isOpen_btrOfPrecontact hdef a) (isOpen_btrOfPrecontact hdef b)).mp hsup
    exact ⟨c, d, toCE_le_toCE_iff.mp htop, (lemma_4_1_2_iii hdef hsi c a).mp hc,
      (lemma_4_1_2_iii hdef hsi d b).mp hd⟩

/-- Proposition 5.3(6)(i): on a Heyting algebra with antitone `C`, `(∨∧)` iff
`∀ a b, ▷ (a ⊔ b) ⊓ (b ⇨ ▷ a) ≤ a ⇨ ▶ b`. -/
theorem prop_5_3_6_i [HeytingAlgebra A] {C : A → A → Prop} (hanti : IsAntitonePrecontact C) :
    PrecontactJoinMeet C ↔ ∀ a b : A,
      rtrOfPrecontact C (a ⊔ b) ⊓ (toCE b ⇨ rtrOfPrecontact C a) ≤
        toCE a ⇨ btrOfPrecontact C b := by
  have hdef1 := hanti.1.1.1
  have hdef2 := hanti.2.1.1
  have hwo := hanti.1.2
  have hsi := hanti.2.2
  constructor
  · intro hjm a b
    refine le_iff_forall_isClosed_le.mpr fun k hk hle ↦ ?_
    obtain ⟨c₁, hkc₁, hc₁r⟩ := (hk.le_isOpen_iff_exists (isOpen_rtrOfPrecontact hdef1 (a ⊔ b))).mp
      (hle.trans inf_le_left)
    have hkb : k ⊓ toCE b ≤ rtrOfPrecontact C a := le_himp_iff.mp (hle.trans inf_le_right)
    obtain ⟨x, _, hkx, hbx, hx⟩ :=
      (inf_isClosed_le_isOpen_iff hk (isClosed_toCE b) (isOpen_rtrOfPrecontact hdef1 a)).mp hkb
    have hxba : toCE (x ⊓ b) ≤ rtrOfPrecontact C a :=
      (toCE_mono (inf_le_inf_left x (toCE_le_toCE_iff.mp hbx))).trans hx
    let c := c₁ ⊓ x
    have hkc : k ≤ toCE c := by rw [toCE_inf]; exact le_inf hkc₁ hkx
    have hc₁' : ¬ C (a ⊔ b) c :=
      hwo ((lemma_4_1_2_ii hdef1 hwo (a ⊔ b) c₁).mp hc₁r) inf_le_left
    have hc₂' : ¬ C a (c ⊓ b) :=
      hwo ((lemma_4_1_2_ii hdef1 hwo a (x ⊓ b)).mp hxba) (inf_le_inf_right b inf_le_right)
    have hres : ¬ C (a ⊓ c) b := hjm hc₁' hc₂'
    have hres' : toCE (c ⊓ a) ≤ btrOfPrecontact C b := by
      rw [inf_comm]; exact (lemma_4_1_2_i hres).2
    refine hkc.trans (le_himp_iff.mpr ?_)
    rwa [← toCE_inf]
  · intro h a c b h1 h2
    have hle1 : toCE c ≤ rtrOfPrecontact C (a ⊔ b) := (lemma_4_1_2_i h1).1
    have hle2 : toCE c ≤ toCE b ⇨ rtrOfPrecontact C a := by
      refine le_himp_iff.mpr ?_
      rw [← toCE_inf]
      exact (lemma_4_1_2_i h2).1
    have hres := le_himp_iff.mp ((le_inf hle1 hle2).trans (h a b))
    rw [← toCE_inf, inf_comm c a] at hres
    exact (lemma_4_1_2_iii hdef2 hsi (a ⊓ c) b).mp hres

end Prop53NormalAndSL

end PrecontactCorrespondence

section DualPrecontactCorrespondence

variable {A : Type u}

section DualHelpers

variable [Preorder A]

private lemma slantedLTrSigma_op_le_op_iff
    {op₁ op₂ op₃ : A → CanonicalExtension A} {Q₁ Q₂ Q₃ : A → A → Prop}
    (hQ₁ : ∀ x y : A, op₁ x ≤ toCE y ↔ ¬ Q₁ x y)
    (hQ₂ : ∀ x y : A, op₂ x ≤ toCE y ↔ ¬ Q₂ x y)
    (hQ₃ : ∀ x y : A, op₃ x ≤ toCE y ↔ ¬ Q₃ x y)
    (hop₁ : ∀ a : A, ∃ x₀, ¬ Q₁ a x₀ ∧ DirectedOn (· ≥ ·) {x : A | ¬ Q₁ a x} ∧
      op₁ a = ⨅ x ∈ {x : A | ¬ Q₁ a x}, toCE x)
    (hop₃ : ∀ a : A, ∃ x₀, ¬ Q₃ a x₀ ∧ DirectedOn (· ≥ ·) {x : A | ¬ Q₃ a x} ∧
      op₃ a = ⨅ x ∈ {x : A | ¬ Q₃ a x}, toCE x)
    (hop₂_anti : Antitone op₂) :
    (∀ a : A, slantedLTrSigma op₂ (op₁ a) ≤ op₃ a) ↔
      ∀ a b c : A, ¬ Q₃ a c → ¬ Q₁ a b → ¬ Q₂ b c := by
  constructor
  · intro h a b c h3 h1
    have hc : op₃ a ≤ toCE c := (hQ₃ a c).mpr h3
    have hb : op₁ a ≤ toCE b := (hQ₁ a b).mpr h1
    have heq : slantedLTrSigma op₂ (toCE b) = op₂ b := slantedLTrSigma_toCE hop₂_anti b
    have hle : op₂ b ≤ toCE c :=
      heq ▸ ((slantedLTrSigma_anti op₂ hb).trans ((h a).trans hc))
    exact (hQ₂ b c).mp hle
  · intro h a
    obtain ⟨y₀, hy₀, hdir3, heq3⟩ := hop₃ a
    have hop3_cl : IsClosed (op₃ a) := heq3 ▸ isClosed_iInf_of_directed ⟨y₀, hy₀⟩ hdir3
    refine hop3_cl.le_isClosed_iff.mpr fun c hc ↦ ?_
    have h3 : ¬ Q₃ a c := (hQ₃ a c).mp hc
    refine iSup₂_le fun o ho ↦ ?_
    obtain ⟨x₀, hx₀, hdir1, heq1⟩ := hop₁ a
    have ho' : (⨅ x ∈ {x : A | ¬ Q₁ a x}, toCE x) ≤ o := heq1 ▸ ho.2
    obtain ⟨b, h1, hbo⟩ := ((ho.1).iInf_le_of_directed ⟨x₀, hx₀⟩ hdir1).mp ho'
    exact (iInf₂_le b hbo).trans ((hQ₂ b c).mpr (h a b c h3 h1))

private lemma ltr_pair_comm_antitone {D : A → A → Prop} (hanti : IsAntitoneDualPrecontact D) :
    (∀ a b c : A, ¬ D a b → ¬ D a c → ¬ D b c) ↔
      ∀ a b c : A, ¬ D b a → ¬ D c a → ¬ D b c := by
  have hdd := hanti.1.1.1.1
  have hsf := hanti.1.1.1.2
  have hsi := hanti.1.1.2
  have hud := hanti.2.1.1.1
  have hsb := hanti.2.1.1.2
  have hwo := hanti.1.2
  refine ⟨fun h a b c hba hca ↦ ?_, fun h a b c hab hac ↦ ?_⟩
  · obtain ⟨t, htb, htc, hta⟩ := hud hba hca
    obtain ⟨d, hdt⟩ := hsb t
    exact h d b c (hwo hdt htb) (hwo hdt htc)
  · obtain ⟨t, htb, htc, hat⟩ := hdd hab hac
    obtain ⟨d, htd⟩ := hsf t
    exact h d b c (hsi htb htd) (hsi htc htd)

private lemma ltr_inf_rep {D : A → A → Prop} (hdef : IsLTrDefined D) (a : A) :
    ∃ x₀, ¬ D a x₀ ∧ DirectedOn (· ≥ ·) {x : A | ¬ D a x} ∧
      ltrOfDualPrecontact D a = ⨅ x ∈ {x : A | ¬ D a x}, toCE x :=
  let ⟨x₀, hx₀⟩ := hdef.2 a
  ⟨x₀, hx₀, fun _ h₁ _ h₂ ↦
    let ⟨z, hz1, hz2, hz⟩ := hdef.1 h₁ h₂; ⟨z, hz, hz1, hz2⟩, rfl⟩

private lemma bltr_inf_rep {D : A → A → Prop} (hdef : IsBLTrDefined D) (a : A) :
    ∃ x₀, ¬ D x₀ a ∧ DirectedOn (· ≥ ·) {x : A | ¬ D x a} ∧
      bltrOfDualPrecontact D a = ⨅ x ∈ {x : A | ¬ D x a}, toCE x :=
  let ⟨x₀, hx₀⟩ := hdef.2 a
  ⟨x₀, hx₀, fun _ h₁ _ h₂ ↦
    let ⟨z, hz1, hz2, hz⟩ := hdef.1 h₁ h₂; ⟨z, hz, hz1, hz2⟩, rfl⟩

private def dpOp (isBLTr : Bool) (D : A → A → Prop) : A → CanonicalExtension A :=
  if isBLTr then bltrOfDualPrecontact D else ltrOfDualPrecontact D

private def dpRel (isBLTr : Bool) (D : A → A → Prop) (x y : A) : Prop :=
  if isBLTr then D y x else D x y

private lemma dpOp_iff {isBLTr : Bool} {D : A → A → Prop} (hanti : IsAntitoneDualPrecontact D)
    (x y : A) : dpOp isBLTr D x ≤ toCE y ↔ ¬ dpRel isBLTr D x y := by
  cases isBLTr
  · exact lemma_4_1_3_ii hanti.1.1.1 hanti.1.2 x y
  · exact lemma_4_1_3_iii hanti.2.1.1 hanti.2.2 y x

private lemma dpOp_inf_rep {isBLTr : Bool} {D : A → A → Prop} (hanti : IsAntitoneDualPrecontact D)
    (a : A) : ∃ x₀, ¬ dpRel isBLTr D a x₀ ∧ DirectedOn (· ≥ ·) {x : A | ¬ dpRel isBLTr D a x} ∧
      dpOp isBLTr D a = ⨅ x ∈ {x : A | ¬ dpRel isBLTr D a x}, toCE x := by
  cases isBLTr
  · exact ltr_inf_rep hanti.1.1.1 a
  · exact bltr_inf_rep hanti.2.1.1 a

private lemma dpOp_anti {isBLTr : Bool} {D : A → A → Prop} (hanti : IsAntitoneDualPrecontact D) :
    Antitone (dpOp isBLTr D) := by
  cases isBLTr
  · exact lemma_4_3_11 hanti.1.1.2
  · exact lemma_4_3_12 hanti.1.2

private lemma dpOp_le_slantedLTrSigma_iff {D : A → A → Prop} (hanti : IsAntitoneDualPrecontact D)
    (b₃ b₂ b₁ : Bool) :
    (∀ a : A, slantedLTrSigma (dpOp b₂ D) (dpOp b₁ D a) ≤ dpOp b₃ D a) ↔
      ∀ a b c : A, ¬ dpRel b₃ D a c → ¬ dpRel b₁ D a b → ¬ dpRel b₂ D b c :=
  slantedLTrSigma_op_le_op_iff (dpOp_iff hanti) (dpOp_iff hanti) (dpOp_iff hanti)
    (dpOp_inf_rep hanti) (dpOp_inf_rep hanti) (dpOp_anti hanti)

end DualHelpers

section Prop54Poset

variable [Preorder A] {D : A → A → Prop}

/-- Proposition 5.4(1)(i): for antitone `D`, `≤ ⊆ D^c` iff `∀ a, ◁ a ≤ a`. -/
theorem prop_5_4_1_i (hanti : IsAntitoneDualPrecontact D) :
    (∀ a b : A, a ≤ b → ¬ D a b) ↔ ∀ a : A, ltrOfDualPrecontact D a ≤ toCE a :=
  ⟨fun hr a ↦ (lemma_4_1_3_i (hr a a le_rfl)).1,
    fun h a b hab ↦ (lemma_4_1_3_ii hanti.1.1.1 hanti.1.2 a b).mp ((h a).trans (toCE_mono hab))⟩

/-- Proposition 5.4(1)(ii): for antitone `D`, `D^c ⊆ ≤` iff `∀ a, a ≤ ◁ a`. -/
theorem prop_5_4_1_ii (hanti : IsAntitoneDualPrecontact D) :
    (∀ a b : A, ¬ D a b → a ≤ b) ↔ ∀ a : A, toCE a ≤ ltrOfDualPrecontact D a :=
  ⟨fun hr a ↦ (isClosed_ltrOfDualPrecontact hanti.1.1.1 a).le_isClosed_iff.mpr fun b hb ↦
      toCE_mono (hr a b ((lemma_4_1_3_ii hanti.1.1.1 hanti.1.2 a b).mp hb)),
    fun h a _ hnd ↦ toCE_le_toCE_iff.mp ((h a).trans (lemma_4_1_3_i hnd).1)⟩

/-- Proposition 5.4(1)(iii): for antitone `D`, `≥ ⊆ D^c` iff `∀ a, ◀ a ≤ a`. -/
theorem prop_5_4_1_iii (hanti : IsAntitoneDualPrecontact D) :
    (∀ a b : A, b ≤ a → ¬ D a b) ↔ ∀ a : A, bltrOfDualPrecontact D a ≤ toCE a :=
  ⟨fun hr a ↦ (lemma_4_1_3_i (hr a a le_rfl)).2,
    fun h a b hba ↦
      (lemma_4_1_3_iii hanti.2.1.1 hanti.2.2 a b).mp ((h b).trans (toCE_mono hba))⟩

/-- Proposition 5.4(1)(iv): for antitone `D`, `D^c ⊆ ≥` iff `∀ a, a ≤ ◀ a`. -/
theorem prop_5_4_1_iv (hanti : IsAntitoneDualPrecontact D) :
    (∀ a b : A, ¬ D a b → b ≤ a) ↔ ∀ a : A, toCE a ≤ bltrOfDualPrecontact D a :=
  ⟨fun hr a ↦ (isClosed_bltrOfDualPrecontact hanti.2.1.1 a).le_isClosed_iff.mpr fun b hb ↦
      toCE_mono (hr b a ((lemma_4_1_3_iii hanti.2.1.1 hanti.2.2 b a).mp hb)),
    fun h _ b hnd ↦ toCE_le_toCE_iff.mp ((h b).trans (lemma_4_1_3_i hnd).2)⟩

/-- Proposition 5.4(1)(vi): for antitone `D` on a poset with `⊤`, `(SR)` iff
`∀ a, ⊤ ≤ a ⊔ ◁ a`. -/
theorem prop_5_4_1_vi [OrderTop A] (hanti : IsAntitoneDualPrecontact D) :
    DualPrecontactSR D ↔ ∀ a : A, ⊤ ≤ toCE a ⊔ ltrOfDualPrecontact D a := by
  have hdef := hanti.1.1.1
  have hsi := hanti.1.1.2
  have hwo := hanti.1.2
  refine ⟨fun hsr a ↦ le_iff_forall_le_isOpen.mpr fun o ho hle ↦ ?_, fun h a hnd ↦ ?_⟩
  · rcases ho with ⟨I, rfl⟩
    have ha : a ∈ I := toCE_le_openOfIdeal_iff.mp (le_sup_left.trans hle)
    obtain ⟨x₀, hx₀, hdir, _⟩ := ltr_inf_rep hdef a
    obtain ⟨b, hnb, hbI⟩ := ((isOpen_openOfIdeal I).iInf_le_of_directed
      (D := {x : A | ¬ D a x}) ⟨x₀, hx₀⟩ hdir).mp (le_sup_right.trans hle)
    obtain ⟨c, hcI, hac, hbc⟩ := I.directed a ha b (toCE_le_openOfIdeal_iff.mp hbI)
    have htop : ⊤ ≤ c := hsr (hwo (hsi hac hnb) hbc)
    have htop_ce : (⊤ : CanonicalExtension A) ≤ toCE ⊤ := by rw [toCE_top]
    exact htop_ce.trans ((toCE_mono htop).trans (toCE_le_openOfIdeal_iff.mpr hcI))
  · have ha' : toCE ⊤ ≤ toCE a ⊔ ltrOfDualPrecontact D a := by rw [toCE_top]; exact h a
    have hle : toCE ⊤ ≤ toCE a ⊔ toCE a :=
      ha'.trans (sup_le_sup_left (lemma_4_1_3_i hnd).1 _)
    rw [sup_idem] at hle
    exact toCE_le_toCE_iff.mp hle

/-- Proposition 5.4(2)(i) (general antitone form): `D^c ∘ (D^c)⁻¹ ⊆ D^c` iff
`∀ a, ◁^σ (◁ a) ≤ ◁ a` iff `∀ a, ◀^σ (◁ a) ≤ ◁ a` iff `D^c ∘ (D^c)⁻¹ ⊆ (D^c)⁻¹`. -/
theorem prop_5_4_2_i_antitone (hanti : IsAntitoneDualPrecontact D) :
    ((∀ a b c : A, ¬ D b a → ¬ D c a → ¬ D b c) ↔
      ∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
        ltrOfDualPrecontact D a) ∧
    ((∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
        ltrOfDualPrecontact D a) ↔
      ∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
        ltrOfDualPrecontact D a) ∧
    ((∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
        ltrOfDualPrecontact D a) ↔
      (∀ a b c : A, ¬ D b a → ¬ D c a → ¬ D c b)) := by
  have h1 := dpOp_le_slantedLTrSigma_iff hanti false false false
  have h2 := dpOp_le_slantedLTrSigma_iff hanti false true false
  simp only [dpOp, dpRel, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have hswap := ltr_pair_comm_antitone hanti
  have hcomm1 : (∀ a b c : A, ¬ D b a → ¬ D c a → ¬ D b c) ↔
      (∀ a b c : A, ¬ D a c → ¬ D a b → ¬ D b c) :=
    hswap.symm.trans ⟨fun h a b c hac hab ↦ h a b c hab hac,
      fun h a b c hab hac ↦ h a b c hac hab⟩
  have hmid : (∀ a b c : A, ¬ D a c → ¬ D a b → ¬ D b c) ↔
      (∀ a b c : A, ¬ D a c → ¬ D a b → ¬ D c b) :=
    ⟨fun h a b c hac hab ↦ h a c b hab hac, fun h a b c hac hab ↦ h a c b hab hac⟩
  have hcomm2 : (∀ a b c : A, ¬ D a c → ¬ D a b → ¬ D c b) ↔
      (∀ a b c : A, ¬ D b a → ¬ D c a → ¬ D c b) :=
    (⟨fun h a b c hab hac ↦ h a c b hab hac,
      fun h a b c hac hab ↦ h a c b hac hab⟩ :
      (∀ a b c : A, ¬ D a c → ¬ D a b → ¬ D c b) ↔
        (∀ a b c : A, ¬ D a b → ¬ D a c → ¬ D b c)).trans
      (hswap.trans ⟨fun h a b c hba hca ↦ h a c b hca hba,
        fun h a b c hba hca ↦ h a c b hca hba⟩)
  exact ⟨hcomm1.trans h1.symm, h1.trans (hmid.trans h2.symm), h2.trans hcomm2⟩

/-- Proposition 5.4(2)(ii) (general antitone form): `(D^c)⁻¹ ∘ D^c ⊆ D^c` iff
`∀ a, ◁^σ (◀ a) ≤ ◀ a` iff `∀ a, ◀^σ (◀ a) ≤ ◀ a` iff `(D^c)⁻¹ ∘ D^c ⊆ (D^c)⁻¹`. -/
theorem prop_5_4_2_ii_antitone (hanti : IsAntitoneDualPrecontact D) :
    ((∀ a b c : A, ¬ D a b → ¬ D a c → ¬ D b c) ↔
      ∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
        bltrOfDualPrecontact D a) ∧
    ((∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
        bltrOfDualPrecontact D a) ↔
      ∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
        bltrOfDualPrecontact D a) ∧
    ((∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
        bltrOfDualPrecontact D a) ↔
      (∀ a b c : A, ¬ D a b → ¬ D a c → ¬ D c b)) := by
  have h1 := dpOp_le_slantedLTrSigma_iff hanti true false true
  have h2 := dpOp_le_slantedLTrSigma_iff hanti true true true
  simp only [dpOp, dpRel, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have hswap := ltr_pair_comm_antitone hanti
  have hcomm1 : (∀ a b c : A, ¬ D a b → ¬ D a c → ¬ D b c) ↔
      (∀ a b c : A, ¬ D c a → ¬ D b a → ¬ D b c) :=
    hswap.trans ⟨fun h a b c hca hba ↦ h a b c hba hca, fun h a b c hba hca ↦ h a b c hca hba⟩
  have hmid : (∀ a b c : A, ¬ D c a → ¬ D b a → ¬ D b c) ↔
      (∀ a b c : A, ¬ D c a → ¬ D b a → ¬ D c b) :=
    ⟨fun h a b c hca hba ↦ h a c b hba hca, fun h a b c hca hba ↦ h a c b hba hca⟩
  have hcomm2 : (∀ a b c : A, ¬ D c a → ¬ D b a → ¬ D c b) ↔
      (∀ a b c : A, ¬ D a b → ¬ D a c → ¬ D c b) :=
    (⟨fun h a b c hba hca ↦ h a c b hba hca,
      fun h a b c hca hba ↦ h a c b hca hba⟩ :
      (∀ a b c : A, ¬ D c a → ¬ D b a → ¬ D c b) ↔
        (∀ a b c : A, ¬ D b a → ¬ D c a → ¬ D b c)).trans
      (hswap.symm.trans ⟨fun h a b c hab hac ↦ h a c b hac hab,
        fun h a b c hab hac ↦ h a c b hac hab⟩)
  exact ⟨hcomm1.trans h1.symm, h1.trans (hmid.trans h2.symm), h2.trans hcomm2⟩

/-- Proposition 5.4(2)(iii) (general antitone form): `D^c ∘ D^c ⊆ D^c` iff
`∀ a, ◁^σ (◀ a) ≤ ◁ a` iff `∀ a, ◀^σ (◁ a) ≤ ◀ a` iff `(D^c)⁻¹ ∘ (D^c)⁻¹ ⊆ (D^c)⁻¹`. -/
theorem prop_5_4_2_iii_antitone (hanti : IsAntitoneDualPrecontact D) :
    ((∀ a b c : A, ¬ D b a → ¬ D a c → ¬ D b c) ↔
      ∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
        ltrOfDualPrecontact D a) ∧
    ((∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
        ltrOfDualPrecontact D a) ↔
      ∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
        bltrOfDualPrecontact D a) ∧
    ((∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
        bltrOfDualPrecontact D a) ↔
      (∀ a b c : A, ¬ D c a → ¬ D a b → ¬ D c b)) := by
  have h1 := dpOp_le_slantedLTrSigma_iff hanti false false true
  have h2 := dpOp_le_slantedLTrSigma_iff hanti true true false
  simp only [dpOp, dpRel, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have heq1 : (∀ a b c : A, ¬ D b a → ¬ D a c → ¬ D b c) ↔
      (∀ a b c : A, ¬ D a c → ¬ D b a → ¬ D b c) :=
    ⟨fun h a b c hac hba ↦ h a b c hba hac, fun h a b c hba hac ↦ h a b c hac hba⟩
  have hmid : (∀ a b c : A, ¬ D a c → ¬ D b a → ¬ D b c) ↔
      (∀ a b c : A, ¬ D c a → ¬ D a b → ¬ D c b) :=
    ⟨fun h a b c hca hab ↦ h a c b hab hca, fun h a b c hac hba ↦ h a c b hba hac⟩
  exact ⟨heq1.trans h1.symm, h1.trans (hmid.trans h2.symm), h2⟩

/-- Proposition 5.4(2)(iv) (general antitone form): `D^c ∘ D^c ⊆ (D^c)⁻¹` iff
`∀ a, ◁^σ (◁ a) ≤ ◀ a` iff `∀ a, ◀^σ (◀ a) ≤ ◁ a` iff `(D^c)⁻¹ ∘ (D^c)⁻¹ ⊆ D^c`. -/
theorem prop_5_4_2_iv_antitone (hanti : IsAntitoneDualPrecontact D) :
    ((∀ a b c : A, ¬ D b a → ¬ D a c → ¬ D c b) ↔
      ∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
        bltrOfDualPrecontact D a) ∧
    ((∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
        bltrOfDualPrecontact D a) ↔
      ∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
        ltrOfDualPrecontact D a) ∧
    ((∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
        ltrOfDualPrecontact D a) ↔
      (∀ a b c : A, ¬ D a b → ¬ D c a → ¬ D b c)) := by
  have h1 := dpOp_le_slantedLTrSigma_iff hanti true false false
  have h2 := dpOp_le_slantedLTrSigma_iff hanti false true true
  simp only [dpOp, dpRel, Bool.false_eq_true, ↓reduceIte] at h1 h2
  have heq1 : (∀ a b c : A, ¬ D b a → ¬ D a c → ¬ D c b) ↔
      (∀ a b c : A, ¬ D c a → ¬ D a b → ¬ D b c) :=
    ⟨fun h a b c hca hab ↦ h a c b hca hab, fun h a b c hba hac ↦ h a c b hba hac⟩
  have hmid : (∀ a b c : A, ¬ D c a → ¬ D a b → ¬ D b c) ↔
      (∀ a b c : A, ¬ D a c → ¬ D b a → ¬ D c b) :=
    ⟨fun h a b c hac hba ↦ h a c b hba hac, fun h a b c hca hab ↦ h a c b hab hca⟩
  have heq2 : (∀ a b c : A, ¬ D a c → ¬ D b a → ¬ D c b) ↔
      (∀ a b c : A, ¬ D a b → ¬ D c a → ¬ D b c) :=
    ⟨fun h a b c hab hca ↦ h a c b hab hca, fun h a b c hac hba ↦ h a c b hac hba⟩
  exact ⟨heq1.trans h1.symm, h1.trans (hmid.trans h2.symm), h2.trans heq2⟩

/-- Proposition 5.4(2)(v) (general antitone form): `D^c ⊆ (D^c)⁻¹` iff `(D^c)⁻¹ ⊆ D^c` iff
`◁ a ≤ ◀ a` iff `◀^σ (◀ a) ≤ a` iff `◀ a ≤ ◁ a` iff `◁^σ (◁ a) ≤ a`. -/
theorem prop_5_4_2_v_antitone (hanti : IsAntitoneDualPrecontact D) :
    ((∀ a b : A, ¬ D a b → ¬ D b a) ↔ (∀ a b : A, ¬ D b a → ¬ D a b)) ∧
    ((∀ a b : A, ¬ D a b → ¬ D b a) ↔
      ∀ a : A, ltrOfDualPrecontact D a ≤ bltrOfDualPrecontact D a) ∧
    ((∀ a b : A, ¬ D a b → ¬ D b a) ↔
      ∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤ toCE a) ∧
    ((∀ a b : A, ¬ D a b → ¬ D b a) ↔
      ∀ a : A, bltrOfDualPrecontact D a ≤ ltrOfDualPrecontact D a) ∧
    ((∀ a b : A, ¬ D a b → ¬ D b a) ↔
      ∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤ toCE a) := by
  have hdef1 := hanti.1.1.1
  have hdef2 := hanti.2.1.1
  have hsi := hanti.1.1.2
  have hwo := hanti.1.2
  have hsymm : (∀ a b : A, ¬ D a b → ¬ D b a) ↔ (∀ a b : A, ¬ D b a → ¬ D a b) :=
    ⟨fun h a b hba ↦ h b a hba, fun h a b hab ↦ h b a hab⟩
  have hlb : (∀ a b : A, ¬ D a b → ¬ D b a) ↔
      ∀ a : A, ltrOfDualPrecontact D a ≤ bltrOfDualPrecontact D a :=
    ⟨fun h a ↦ (isClosed_bltrOfDualPrecontact hdef2 a).le_isClosed_iff.mpr fun b hb ↦
        (lemma_4_1_3_i (h b a ((lemma_4_1_3_iii hdef2 hsi b a).mp hb))).1,
      fun h a b hab ↦ (lemma_4_1_3_ii hdef1 hwo b a).mp ((h b).trans (lemma_4_1_3_i hab).2)⟩
  have hbl : (∀ a b : A, ¬ D a b → ¬ D b a) ↔
      ∀ a : A, bltrOfDualPrecontact D a ≤ ltrOfDualPrecontact D a :=
    ⟨fun h a ↦ (isClosed_ltrOfDualPrecontact hdef1 a).le_isClosed_iff.mpr fun b hb ↦
        (lemma_4_1_3_i (h a b ((lemma_4_1_3_ii hdef1 hwo a b).mp hb))).2,
      fun h a b hab ↦ (lemma_4_1_3_iii hdef2 hsi b a).mp ((h a).trans (lemma_4_1_3_i hab).1)⟩
  have hbb : (∀ a b : A, ¬ D a b → ¬ D b a) ↔
      ∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤ toCE a := by
    constructor
    · intro h a
      refine iSup₂_le fun o ho ↦ ?_
      obtain ⟨x₀, hx₀, hdir, _⟩ := bltr_inf_rep hdef2 a
      obtain ⟨b, hnb, hbo⟩ := ((ho.1).iInf_le_of_directed
        (D := {x : A | ¬ D x a}) ⟨x₀, hx₀⟩ hdir).mp ho.2
      exact (iInf₂_le b hbo).trans (lemma_4_1_3_i (h b a hnb)).2
    · intro h a b hab
      have hle : bltrOfDualPrecontact D a ≤
          slantedLTrSigma (bltrOfDualPrecontact D) (bltrOfDualPrecontact D b) := by
        simpa only [slantedLTrSigma_toCE (lemma_4_3_12 hwo)] using
          slantedLTrSigma_anti (bltrOfDualPrecontact D) (lemma_4_1_3_i hab).2
      exact (lemma_4_1_3_iii hdef2 hsi b a).mp (hle.trans (h b))
  have hll : (∀ a b : A, ¬ D a b → ¬ D b a) ↔
      ∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤ toCE a := by
    constructor
    · intro h a
      refine iSup₂_le fun o ho ↦ ?_
      obtain ⟨x₀, hx₀, hdir, _⟩ := ltr_inf_rep hdef1 a
      obtain ⟨b, hnb, hbo⟩ := ((ho.1).iInf_le_of_directed
        (D := {x : A | ¬ D a x}) ⟨x₀, hx₀⟩ hdir).mp ho.2
      exact (iInf₂_le b hbo).trans (lemma_4_1_3_i (h a b hnb)).1
    · intro h a b hab
      have hle : ltrOfDualPrecontact D b ≤
          slantedLTrSigma (ltrOfDualPrecontact D) (ltrOfDualPrecontact D a) := by
        simpa only [slantedLTrSigma_toCE (lemma_4_3_11 hsi)] using
          slantedLTrSigma_anti (ltrOfDualPrecontact D) (lemma_4_1_3_i hab).1
      exact (lemma_4_1_3_ii hdef1 hwo b a).mp (hle.trans (h a))
  exact ⟨hsymm, hlb, hbb, hbl, hll⟩

end Prop54Poset

section Prop54NormalAndSL

/-- Proposition 5.4(1)(v): for antitone `D` on a `∧`-semilattice with `⊥`, `(SFN)^◁` iff
`∀ a, a ⊓ ◁ a ≤ ⊥`. -/
theorem prop_5_4_1_v [SemilatticeInf A] [OrderBot A] {D : A → A → Prop}
    (hanti : IsAntitoneDualPrecontact D) :
    DualPrecontactSFN D ↔ ∀ a : A, toCE a ⊓ ltrOfDualPrecontact D a ≤ ⊥ := by
  have hdef := hanti.1.1.1
  have hwo := hanti.1.2
  refine ⟨fun hsfn a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨b, hnd, hbot⟩ := hsfn a
    have hle : toCE (a ⊓ b) ≤ toCE ⊥ := toCE_mono hbot
    rw [toCE_inf, toCE_bot] at hle
    exact (inf_le_inf_left _ (lemma_4_1_3_i hnd).1).trans hle
  · have hle : toCE a ⊓ ltrOfDualPrecontact D a ≤ toCE ⊥ := by rw [toCE_bot]; exact h a
    obtain ⟨c, b, hac, hbl, hcb⟩ := (inf_isClosed_le_isOpen_iff (isClosed_toCE a)
      (isClosed_ltrOfDualPrecontact hdef a) (isOpen_toCE ⊥)).mp hle
    exact ⟨b, (lemma_4_1_3_ii hdef hwo a b).mp hbl,
      (inf_le_inf_right b (toCE_le_toCE_iff.mp hac)).trans (toCE_le_toCE_iff.mp hcb)⟩

/-- Proposition 5.4(2)(i)–(v) on normal dual precontact algebras. -/
theorem prop_5_4_2 [SemilatticeInf A] [BoundedOrder A] {D : A → A → Prop}
    (hn : IsNormalDualPrecontact D) :
    (((∀ a b c : A, ¬ D b a → ¬ D c a → ¬ D b c) ↔
        ∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
          ltrOfDualPrecontact D a) ∧
      ((∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
          ltrOfDualPrecontact D a) ↔
        ∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
          ltrOfDualPrecontact D a) ∧
      ((∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
          ltrOfDualPrecontact D a) ↔
        (∀ a b c : A, ¬ D b a → ¬ D c a → ¬ D c b))) ∧
    (((∀ a b c : A, ¬ D a b → ¬ D a c → ¬ D b c) ↔
        ∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
          bltrOfDualPrecontact D a) ∧
      ((∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
          bltrOfDualPrecontact D a) ↔
        ∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
          bltrOfDualPrecontact D a) ∧
      ((∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
          bltrOfDualPrecontact D a) ↔
        (∀ a b c : A, ¬ D a b → ¬ D a c → ¬ D c b))) ∧
    (((∀ a b c : A, ¬ D b a → ¬ D a c → ¬ D b c) ↔
        ∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
          ltrOfDualPrecontact D a) ∧
      ((∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
          ltrOfDualPrecontact D a) ↔
        ∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
          bltrOfDualPrecontact D a) ∧
      ((∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
          bltrOfDualPrecontact D a) ↔
        (∀ a b c : A, ¬ D c a → ¬ D a b → ¬ D c b))) ∧
    (((∀ a b c : A, ¬ D b a → ¬ D a c → ¬ D c b) ↔
        ∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
          bltrOfDualPrecontact D a) ∧
      ((∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤
          bltrOfDualPrecontact D a) ↔
        ∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
          ltrOfDualPrecontact D a) ∧
      ((∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤
          ltrOfDualPrecontact D a) ↔
        (∀ a b c : A, ¬ D a b → ¬ D c a → ¬ D b c))) ∧
    (((∀ a b : A, ¬ D a b → ¬ D b a) ↔ (∀ a b : A, ¬ D b a → ¬ D a b)) ∧
      ((∀ a b : A, ¬ D a b → ¬ D b a) ↔
        ∀ a : A, ltrOfDualPrecontact D a ≤ bltrOfDualPrecontact D a) ∧
      ((∀ a b : A, ¬ D a b → ¬ D b a) ↔
        ∀ a : A, slantedLTrSigma (bltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ≤ toCE a) ∧
      ((∀ a b : A, ¬ D a b → ¬ D b a) ↔
        ∀ a : A, bltrOfDualPrecontact D a ≤ ltrOfDualPrecontact D a) ∧
      ((∀ a b : A, ¬ D a b → ¬ D b a) ↔
        ∀ a : A, slantedLTrSigma (ltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ≤ toCE a)) :=
  let ha : IsAntitoneDualPrecontact D := ⟨hn.1.1.1, hn.2.1.1⟩
  ⟨prop_5_4_2_i_antitone ha, prop_5_4_2_ii_antitone ha,
    prop_5_4_2_iii_antitone ha, prop_5_4_2_iv_antitone ha, prop_5_4_2_v_antitone ha⟩

/-- Proposition 5.4(3)(i): on a `∨`-semilattice with `◁`-antitone `D`, `(CMO)^◁` iff
`∀ a, ◁^σ (a ⊔ ◁ a) ≤ ◁ a`. -/
theorem prop_5_4_3_i [SemilatticeSup A] {D : A → A → Prop} (hanti : IsLTrAntitone D) :
    DualPrecontactCMO D ↔ ∀ a : A,
      slantedLTrSigma (ltrOfDualPrecontact D) (toCE a ⊔ ltrOfDualPrecontact D a) ≤
        ltrOfDualPrecontact D a := by
  have hdef := hanti.1.1
  have hsi := hanti.1.2
  have hwo := hanti.2
  refine ⟨fun hcmo a ↦ (isClosed_ltrOfDualPrecontact hdef a).le_isClosed_iff.mpr fun c hc ↦ ?_,
    fun h a b c hab hac ↦ ?_⟩
  · have hnc : ¬ D a c := (lemma_4_1_3_ii hdef hwo a c).mp hc
    refine iSup₂_le fun o ho ↦ ?_
    obtain ⟨x₀, hx₀, hdir, _⟩ := ltr_inf_rep hdef a
    obtain ⟨b, hnb, hbo⟩ := ((ho.1).iInf_le_of_directed
      (D := {x : A | ¬ D a x}) ⟨x₀, hx₀⟩ hdir).mp (le_sup_right.trans ho.2)
    have hsup : toCE (a ⊔ b) ≤ o := by
      rw [toCE_sup]
      exact sup_le (le_sup_left.trans ho.2) hbo
    exact (iInf₂_le (a ⊔ b) hsup).trans (lemma_4_1_3_i (hcmo hnb hnc)).1
  · have hle_sup : toCE a ⊔ ltrOfDualPrecontact D a ≤ toCE (a ⊔ b) := by
      rw [toCE_sup]
      exact sup_le_sup_left (lemma_4_1_3_i hab).1 _
    have hle : ltrOfDualPrecontact D (a ⊔ b) ≤ ltrOfDualPrecontact D a := by
      simpa only [slantedLTrSigma_toCE (lemma_4_3_11 hsi)] using
        (slantedLTrSigma_anti (ltrOfDualPrecontact D) hle_sup).trans (h a)
    exact (lemma_4_1_3_ii hdef hwo (a ⊔ b) c).mp (hle.trans (lemma_4_1_3_i hac).1)

/-- Proposition 5.4(4)(i): on a bounded distributive lattice with `◁`-antitone `D`,
`(ALT)^◁` iff `∀ a, ◁^σ (◁ a) ⊓ ◁ a ≤ ⊥`. -/
theorem prop_5_4_4_i [DistribLattice A] [BoundedOrder A] {D : A → A → Prop}
    (hanti : IsLTrAntitone D) :
    DualPrecontactALTRight D ↔ ∀ a : A,
      slantedLTrSigma (ltrOfDualPrecontact D) (ltrOfDualPrecontact D a) ⊓
        ltrOfDualPrecontact D a ≤ ⊥ := by
  have hdef := hanti.1.1
  have hsi := hanti.1.2
  have hwo := hanti.2
  constructor
  · intro halt a
    rw [slantedLTrSigma_def]
    simp_rw [iSup_inf_eq]
    refine iSup₂_le fun o ho ↦ ?_
    obtain ⟨x₀, hx₀, hdir, _⟩ := ltr_inf_rep hdef a
    obtain ⟨b, hnb, hbo⟩ := ((ho.1).iInf_le_of_directed
      (D := {x : A | ¬ D a x}) ⟨x₀, hx₀⟩ hdir).mp ho.2
    obtain ⟨c, d, hbot, hnc, hnd⟩ := halt hnb
    have hd : slantedLTrSigmaOpen (ltrOfDualPrecontact D) o ≤ toCE d :=
      (iInf₂_le b hbo).trans (lemma_4_1_3_i hnd).1
    have hc : ltrOfDualPrecontact D a ≤ toCE c := (lemma_4_1_3_i hnc).1
    have hcd : toCE (d ⊓ c) ≤ toCE (⊥ : A) := by
      rw [inf_comm]; exact toCE_mono hbot
    rw [toCE_inf, toCE_bot] at hcd
    exact (inf_le_inf hd hc).trans hcd
  · intro h a b hnb
    have hle : ltrOfDualPrecontact D b ≤
        slantedLTrSigma (ltrOfDualPrecontact D) (ltrOfDualPrecontact D a) := by
      simpa only [slantedLTrSigma_toCE (lemma_4_3_11 hsi)] using
        slantedLTrSigma_anti (ltrOfDualPrecontact D) (lemma_4_1_3_i hnb).1
    have hinf : ltrOfDualPrecontact D b ⊓ ltrOfDualPrecontact D a ≤ toCE ⊥ :=
      (inf_le_inf_right _ hle).trans (by rw [toCE_bot]; exact h a)
    obtain ⟨d, c, hd, hc, hbot⟩ := (inf_isClosed_le_isOpen_iff
      (isClosed_ltrOfDualPrecontact hdef b) (isClosed_ltrOfDualPrecontact hdef a)
      (isOpen_toCE ⊥)).mp hinf
    exact ⟨c, d, by rw [inf_comm]; exact toCE_le_toCE_iff.mp hbot,
      (lemma_4_1_3_ii hdef hwo a c).mp hc, (lemma_4_1_3_ii hdef hwo b d).mp hd⟩

/-- Proposition 5.4(4)(ii): on a bounded distributive lattice with `◀`-antitone `D`,
`(ALT)^◀` iff `∀ a, ◀^σ (◀ a) ⊓ ◀ a ≤ ⊥`. -/
theorem prop_5_4_4_ii [DistribLattice A] [BoundedOrder A] {D : A → A → Prop}
    (hanti : IsBLTrAntitone D) :
    DualPrecontactALTLeft D ↔ ∀ a : A,
      slantedLTrSigma (bltrOfDualPrecontact D) (bltrOfDualPrecontact D a) ⊓
        bltrOfDualPrecontact D a ≤ ⊥ := by
  have hdef := hanti.1.1
  have hwo := hanti.1.2
  have hsi := hanti.2
  constructor
  · intro halt a
    rw [slantedLTrSigma_def]
    simp_rw [iSup_inf_eq]
    refine iSup₂_le fun o ho ↦ ?_
    obtain ⟨x₀, hx₀, hdir, _⟩ := bltr_inf_rep hdef a
    obtain ⟨b, hnb, hbo⟩ := ((ho.1).iInf_le_of_directed
      (D := {x : A | ¬ D x a}) ⟨x₀, hx₀⟩ hdir).mp ho.2
    obtain ⟨c, d, hbot, hnc, hnd⟩ := halt hnb
    have hd : slantedLTrSigmaOpen (bltrOfDualPrecontact D) o ≤ toCE d :=
      (iInf₂_le b hbo).trans (lemma_4_1_3_i hnd).2
    have hc : bltrOfDualPrecontact D a ≤ toCE c := (lemma_4_1_3_i hnc).2
    have hcd : toCE (d ⊓ c) ≤ toCE (⊥ : A) := by
      rw [inf_comm]; exact toCE_mono hbot
    rw [toCE_inf, toCE_bot] at hcd
    exact (inf_le_inf hd hc).trans hcd
  · intro h a b hnb
    have hle : bltrOfDualPrecontact D b ≤
        slantedLTrSigma (bltrOfDualPrecontact D) (bltrOfDualPrecontact D a) := by
      simpa only [slantedLTrSigma_toCE (lemma_4_3_12 hwo)] using
        slantedLTrSigma_anti (bltrOfDualPrecontact D) (lemma_4_1_3_i hnb).2
    have hinf : bltrOfDualPrecontact D b ⊓ bltrOfDualPrecontact D a ≤ toCE ⊥ :=
      (inf_le_inf_right _ hle).trans (by rw [toCE_bot]; exact h a)
    obtain ⟨d, c, hd, hc, hbot⟩ := (inf_isClosed_le_isOpen_iff
      (isClosed_bltrOfDualPrecontact hdef b) (isClosed_bltrOfDualPrecontact hdef a)
      (isOpen_toCE ⊥)).mp hinf
    exact ⟨c, d, by rw [inf_comm]; exact toCE_le_toCE_iff.mp hbot,
      (lemma_4_1_3_iii hdef hsi c a).mp hc, (lemma_4_1_3_iii hdef hsi d b).mp hd⟩

end Prop54NormalAndSL

end DualPrecontactCorrespondence

end Papers.arxiv_2403_03148
