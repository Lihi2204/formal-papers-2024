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

public import Papers.arxiv_2403_03148.DualSpacesAndQuasiModal
public import Papers.arxiv_2403_03148.LogicErrataCounterexamples
public import Papers.arxiv_2403_03148.OutputOperators
public import Papers.arxiv_2403_03148.QuasiModalOperators

/-!
# Algebraic, Modal, and Dual-Space Counterexamples (`README.md#formalization-notes`)

Together with `LogicErrataCounterexamples.lean`, this module constructs self-contained
counterexamples on genuine lattices, Boolean algebras, Heyting/co-Heyting algebras, canonical
extensions, and dual relational spaces satisfying all standing and local assumptions of
*Obligations and permissions, algebraically* (`arXiv:2403.03148v2`):

1. `Papers.arxiv_2403_03148.subord_SL2_literal_counterexample`: refutes Proposition 5.1(2)(ii)
   and Proposition 6.10(iv) under Definition 3.1's literal `(SL2)` orientation on `Bool × Bool`.
2. `Papers.arxiv_2403_03148.cor_4_5_defined_counterexamples`: refutes Corollary 4.5(1)–(3) when
   only definedness (`IsDefinedSubord`, `IsDefinedPrecontact`, `IsDefinedDualPrecontact`) is
   assumed rather than monotonicity/antitonicity.
3. `Papers.arxiv_2403_03148.prop_5_1_4_5_noninvol_counterexamples`: refutes equality in
   Proposition 5.1(4)(i) and Proposition 5.1(5)(i) on co-Heyting and Heyting subordination
   lattices without involutive negation.
4. `Papers.arxiv_2403_03148.prop_6_1_5_6_literal_counterexample`: refutes `(DD)` and modal
   regularity/normality in Proposition 6.1(5)–(6) for the literal Section 6.1 closures `prec_5`
   and `prec_6` (without `(AND)`) on the 5-element bounded modular lattice `M_3`.
5. `Papers.arxiv_2403_03148.prop_6_11_ii_iii_literal_counterexamples`: refutes both directions
   of the literal dual-space formulas in Proposition 6.11(ii) and Proposition 6.11(iii) on
   precontact distributive lattices.

## Main declarations

- `Papers.arxiv_2403_03148.subord_SL2_literal_counterexample`
- `Papers.arxiv_2403_03148.cor_4_5_defined_counterexamples`
- `Papers.arxiv_2403_03148.prop_5_1_4_5_noninvol_counterexamples`
- `Papers.arxiv_2403_03148.prop_6_1_5_6_literal_counterexample`
- `Papers.arxiv_2403_03148.prop_6_11_ii_iii_literal_counterexamples`

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v2`): counterexample witnesses
  accompanying Definition 3.1 (`def: subordination algebra`), Corollary 4.5
  (`cor: charact monotone reg norm`), Proposition 5.1 (`prop:characteriz`), Proposition 6.1
  (`prop:output`), Proposition 6.10 (`prop:more dual charact subordination`), and Proposition 6.11
  (`prop: precontact space`).

## Formalization Notes

See `README.md#formalization-notes` for full mathematical statements and repaired theorems.
-/

@[expose] public section

namespace Papers.arxiv_2403_03148

open Order Order.CanonicalExtension

/-! ### 1. Definition 3.1 `(SL2)` vs. Proposition 5.1(2)(ii) and Proposition 6.10(iv) -/

section SL2Counterexample

/-- Counterexample to Proposition 5.1(2)(ii) (`manuscript.tex` line 1732) and Proposition 6.10(iv)
(`manuscript.tex` line 3237) under Definition 3.1's literal `(SL2)` (`manuscript.tex` line 890):
on the Boolean algebra `Bool × Bool`, `r x y ↔ x = ⊥ ∨ y = ⊤` is a full subordination algebra
(`IsSubordAlg r` and `IsNormalSubord r`) satisfying `SubordSL2Literal r`, yet failing `SubordSL2 r`,
the slanted modal inequality `∀ a b, ◇^σ (◇ a ⊓ ◇ b) ≤ ◇ (a ⊓ b)`, and the dual subordination-space
condition of Proposition 6.10(iv). -/
theorem subord_SL2_literal_counterexample :
    ∃ r : Bool × Bool → Bool × Bool → Prop,
      IsSubordAlg r ∧
      IsNormalSubord r ∧
      SubordSL2Literal r ∧
      ¬ SubordSL2 r ∧
      (¬ ∀ a b : Bool × Bool,
        slantedDiaSigma (diaOfSubord r) (diaOfSubord r a ⊓ diaOfSubord r b) ≤
          diaOfSubord r (a ⊓ b)) ∧
      (¬ ∀ i j k i' : {j : CanonicalExtension (Bool × Bool) // CompleteSupIrred j},
        subordSpaceRel r i' k → subordSpaceRel r i i' → subordSpaceRel r j i' →
        ∃ j', subordSpaceRel r j' k ∧ subordSpaceSqsubset i j' ∧ subordSpaceSqsubset j j') := by
  let r : Bool × Bool → Bool × Bool → Prop := fun x y ↦ x = ⊥ ∨ y = ⊤
  have hsub : IsSubordAlg r := by
    refine ⟨⟨Or.inl rfl, Or.inr rfl⟩, ?_, ?_, ?_⟩
    · intro a x y hax hay
      rcases hax with rfl | rfl
      · exact Or.inl rfl
      · rcases hay with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (top_inf_eq ⊤)
    · intro a b x hax hbx
      rcases hax with rfl | rfl
      · rcases hbx with rfl | rfl
        · exact Or.inl (bot_sup_eq ⊥)
        · exact Or.inr rfl
      · exact Or.inr rfl
    · intro a b c d hab hbc hcd
      rcases hbc with rfl | rfl
      · exact Or.inl (le_bot_iff.mp hab)
      · exact Or.inr (top_le_iff.mp hcd)
  have hn : IsNormalSubord r := (isNormalSubord_iff_isSubordAlg r).mpr hsub
  have hm : IsMonotoneSubord r := ⟨hn.1.1.1, hn.2.1.1⟩
  have hsl_lit : SubordSL2Literal r := fun {_ _ _} _ ↦
    ⟨⊥, ⊥, Or.inl rfl, Or.inl rfl, Or.inl (inf_idem ⊥)⟩
  have hnot_sl : ¬ SubordSL2 r := by
    intro hsl
    obtain ⟨b', c', hb', hc', hbc'⟩ :=
      hsl (a := (false, false)) (b := (true, false)) (c := (false, true)) (Or.inl rfl)
    have hb'_top : b' = ⊤ := hb'.resolve_left (by decide)
    have hc'_top : c' = ⊤ := hc'.resolve_left (by decide)
    rw [hb'_top, hc'_top, inf_idem] at hbc'
    exact absurd hbc' (by decide)
  exact ⟨r, hsub, hn, hsl_lit, hnot_sl,
    fun hmod ↦ hnot_sl ((prop_5_1_2_ii hm).mpr hmod),
    fun hdual ↦ hnot_sl ((prop_6_10_more_dual_subord hn).2.2.2.mpr hdual)⟩

end SL2Counterexample

/-! ### 2. Corollary 4.5(1)–(3) under Definedness Alone -/

section Cor45Counterexamples

/-- Counterexamples to Corollary 4.5(1)–(3) (`manuscript.tex` lines 1590–1616) under definedness
alone on the Boolean algebra `Bool`:
- (1) `r x y ↔ x = true ∨ y = false` satisfies `IsDefinedSubord r` and
  `IsNormalDiaBox (diaOfSubord r) (boxOfSubord r)`, yet fails `IsMonotoneSubord r`,
  `IsRegularSubord r`, and `IsNormalSubord r`.
- (2) `C x y ↔ x = false ∧ y = false` satisfies `IsDefinedPrecontact C` and
  `IsNormalRTrBTr (rtrOfPrecontact C) (btrOfPrecontact C)`, yet fails `IsAntitonePrecontact C`,
  `IsRegularPrecontact C`, and `IsNormalPrecontact C`.
- (3) `D x y ↔ x = true ∧ y = true` satisfies `IsDefinedDualPrecontact D` and
  `IsNormalLTrBLTr (ltrOfDualPrecontact D) (bltrOfDualPrecontact D)`, yet fails
  `IsAntitoneDualPrecontact D`, `IsRegularDualPrecontact D`, and `IsNormalDualPrecontact D`. -/
theorem cor_4_5_defined_counterexamples :
    (∃ r : Bool → Bool → Prop,
      IsDefinedSubord r ∧
      IsNormalDiaBox (diaOfSubord r) (boxOfSubord r) ∧
      ¬ IsMonotoneSubord r ∧ ¬ IsRegularSubord r ∧ ¬ IsNormalSubord r) ∧
    (∃ C : Bool → Bool → Prop,
      IsDefinedPrecontact C ∧
      IsNormalRTrBTr (rtrOfPrecontact C) (btrOfPrecontact C) ∧
      ¬ IsAntitonePrecontact C ∧ ¬ IsRegularPrecontact C ∧ ¬ IsNormalPrecontact C) ∧
    (∃ D : Bool → Bool → Prop,
      IsDefinedDualPrecontact D ∧
      IsNormalLTrBLTr (ltrOfDualPrecontact D) (bltrOfDualPrecontact D) ∧
      ¬ IsAntitoneDualPrecontact D ∧ ¬ IsRegularDualPrecontact D ∧ ¬ IsNormalDualPrecontact D) := by
  refine ⟨?_, ?_, ?_⟩
  · let r : Bool → Bool → Prop := fun x y ↦ x = true ∨ y = false
    have hdef : IsDefinedSubord r :=
      ⟨⟨fun {_ _ _} _ _ ↦ ⟨false, Or.inr rfl, bot_le, bot_le⟩, fun _ ↦ ⟨false, Or.inr rfl⟩⟩,
       ⟨fun {_ _ _} _ _ ↦ ⟨true, Or.inl rfl, le_top, le_top⟩, fun _ ↦ ⟨true, Or.inl rfl⟩⟩⟩
    have hdia_bot : ∀ a : Bool, diaOfSubord r a = ⊥ := fun a ↦
      le_bot_iff.mp ((iInf₂_le false (Or.inr rfl)).trans toCE_bot.le)
    have hbox_top : ∀ a : Bool, boxOfSubord r a = ⊤ := fun a ↦
      top_le_iff.mp (toCE_top.symm.le.trans (le_iSup₂_of_le true (Or.inl rfl) le_rfl))
    have hnorm : IsNormalDiaBox (diaOfSubord r) (boxOfSubord r) :=
      { closed_dia := isClosed_diaOfSubord hdef.1
        open_box := isOpen_boxOfSubord hdef.2
        dia_sup := fun a b ↦ by rw [hdia_bot, hdia_bot, hdia_bot, bot_sup_eq]
        box_inf := fun a b ↦ by rw [hbox_top, hbox_top, hbox_top, top_inf_eq]
        dia_bot := hdia_bot false
        box_top := hbox_top true }
    have hnot_si : ¬ SubordSI r := fun hsi ↦
      absurd (hsi (a := false) (b := true) (x := true) bot_le (Or.inl rfl)) (by decide)
    exact ⟨r, hdef, hnorm,
      fun hm ↦ hnot_si hm.1.1.2,
      fun hreg ↦ hnot_si hreg.1.1.1.2,
      fun hn ↦ hnot_si hn.1.1.1.1.2⟩
  · let C : Bool → Bool → Prop := fun x y ↦ x = false ∧ y = false
    have hnc_true_r : ∀ a : Bool, ¬ C a true := by decide
    have hnc_true_l : ∀ a : Bool, ¬ C true a := by decide
    have hdef : IsDefinedPrecontact C :=
      ⟨⟨fun {a _ _} _ _ ↦ ⟨true, hnc_true_r a, le_top, le_top⟩, fun a ↦ ⟨true, hnc_true_r a⟩⟩,
       ⟨fun {_ _ x} _ _ ↦ ⟨true, hnc_true_l x, le_top, le_top⟩, fun a ↦ ⟨true, hnc_true_l a⟩⟩⟩
    have hrtr_top : ∀ a : Bool, rtrOfPrecontact C a = ⊤ := fun a ↦
      top_le_iff.mp (toCE_top.symm.le.trans (le_iSup₂_of_le true (hnc_true_r a) le_rfl))
    have hbtr_top : ∀ a : Bool, btrOfPrecontact C a = ⊤ := fun a ↦
      top_le_iff.mp (toCE_top.symm.le.trans (le_iSup₂_of_le true (hnc_true_l a) le_rfl))
    have hnorm : IsNormalRTrBTr (rtrOfPrecontact C) (btrOfPrecontact C) :=
      { open_rtr := isOpen_rtrOfPrecontact hdef.1
        open_btr := isOpen_btrOfPrecontact hdef.2
        rtr_sup := fun a b ↦ by rw [hrtr_top, hrtr_top, hrtr_top, top_inf_eq]
        btr_sup := fun a b ↦ by rw [hbtr_top, hbtr_top, hbtr_top, top_inf_eq]
        rtr_bot := hrtr_top false
        btr_bot := hbtr_top false }
    have hnot_si : ¬ PrecontactSI C := fun hsi ↦
      hsi (a := false) (b := true) (c := false) (by decide) bot_le ⟨rfl, rfl⟩
    exact ⟨C, hdef, hnorm,
      fun ha ↦ hnot_si ha.1.1.2,
      fun hreg ↦ hnot_si hreg.1.1.1.2,
      fun hn ↦ hnot_si hn.1.1.1.1.2⟩
  · let D : Bool → Bool → Prop := fun x y ↦ x = true ∧ y = true
    have hnd_false_r : ∀ a : Bool, ¬ D a false := by decide
    have hnd_false_l : ∀ a : Bool, ¬ D false a := by decide
    have hdef : IsDefinedDualPrecontact D :=
      ⟨⟨fun {a _ _} _ _ ↦ ⟨false, bot_le, bot_le, hnd_false_r a⟩,
          fun a ↦ ⟨false, hnd_false_r a⟩⟩,
       ⟨fun {_ _ x} _ _ ↦ ⟨false, bot_le, bot_le, hnd_false_l x⟩,
          fun a ↦ ⟨false, hnd_false_l a⟩⟩⟩
    have hltr_bot : ∀ a : Bool, ltrOfDualPrecontact D a = ⊥ := fun a ↦
      le_bot_iff.mp ((iInf₂_le false (hnd_false_r a)).trans toCE_bot.le)
    have hbltr_bot : ∀ a : Bool, bltrOfDualPrecontact D a = ⊥ := fun a ↦
      le_bot_iff.mp ((iInf₂_le false (hnd_false_l a)).trans toCE_bot.le)
    have hnorm : IsNormalLTrBLTr (ltrOfDualPrecontact D) (bltrOfDualPrecontact D) :=
      { closed_ltr := isClosed_ltrOfDualPrecontact hdef.1
        closed_bltr := isClosed_bltrOfDualPrecontact hdef.2
        ltr_inf := fun a b ↦ by rw [hltr_bot, hltr_bot, hltr_bot, bot_sup_eq]
        bltr_inf := fun a b ↦ by rw [hbltr_bot, hbltr_bot, hbltr_bot, bot_sup_eq]
        ltr_top := hltr_bot true
        bltr_top := hbltr_bot true }
    have hnot_si : ¬ DualPrecontactSI D := fun hsi ↦
      hsi (a := false) (b := true) (c := true) bot_le (by decide) ⟨rfl, rfl⟩
    exact ⟨D, hdef, hnorm,
      fun ha ↦ hnot_si ha.1.1.2,
      fun hreg ↦ hnot_si hreg.1.1.1.2,
      fun hn ↦ hnot_si hn.1.1.1.1.2⟩

end Cor45Counterexamples

/-! ### 3. Proposition 5.1(4)(i) & 5.1(5)(i) without Involutive Negation -/

section Prop5145Counterexamples

/-- Counterexamples to equality in Proposition 5.1(4)(i) and Proposition 5.1(5)(i)
(`manuscript.tex` lines 1743–1750) on the bounded distributive lattice `Fin 3` (which is both a
co-Heyting and a Heyting algebra): `r x y ↔ x = 0 ∨ y = 2` satisfies `IsNormalSubord r`, the
co-Heyting supplement `negL x = if x ≤ 1 then 2 else 0` satisfies `∀ a b, negL a ≤ b ↔ negL b ≤ a`
and `SubordS6 negL r` yet `antiSigma negL (diaOfSubord r 1) < boxOfSubord r (negL 1)`, and the
Heyting pseudocomplement `negR x = if x = 0 then 2 else 0` satisfies
`∀ a b, a ≤ negR b ↔ b ≤ negR a` and `SubordS6 negR r` yet
`diaOfSubord r (negR 1) < antiPi negR (boxOfSubord r 1)`. -/
theorem prop_5_1_4_5_noninvol_counterexamples :
    ∃ (r : Fin 3 → Fin 3 → Prop) (negL negR : Fin 3 → Fin 3),
      IsNormalSubord r ∧
      (∀ a b : Fin 3, negL a ≤ b ↔ negL b ≤ a) ∧
      SubordS6 negL r ∧
      antiSigma negL (diaOfSubord r 1) ≠ boxOfSubord r (negL 1) ∧
      (∀ a b : Fin 3, a ≤ negR b ↔ b ≤ negR a) ∧
      SubordS6 negR r ∧
      diaOfSubord r (negR 1) ≠ antiPi negR (boxOfSubord r 1) := by
  let r : Fin 3 → Fin 3 → Prop := fun x y ↦ x = 0 ∨ y = 2
  let negL : Fin 3 → Fin 3 := fun x ↦ if x ≤ 1 then 2 else 0
  let negR : Fin 3 → Fin 3 := fun x ↦ if x = 0 then 2 else 0
  have hsi : SubordSI r := show ∀ a b x : Fin 3, a ≤ b → (b = 0 ∨ x = 2) → (a = 0 ∨ x = 2) by
    decide
  have hwo : SubordWO r := show ∀ b x y : Fin 3, (b = 0 ∨ x = 2) → x ≤ y → (b = 0 ∨ y = 2) by
    decide
  have hand : SubordAND r :=
    show ∀ a x y : Fin 3, (a = 0 ∨ x = 2) → (a = 0 ∨ y = 2) → (a = 0 ∨ x ⊓ y = 2) by decide
  have hor : SubordOR r :=
    show ∀ a b x : Fin 3, (a = 0 ∨ x = 2) → (b = 0 ∨ x = 2) → (a ⊔ b = 0 ∨ x = 2) by decide
  have hbot : SubordBot r := Or.inl rfl
  have htop : SubordTop r := Or.inr rfl
  have hn : IsNormalSubord r :=
    ⟨⟨⟨⟨⟨⟨(lemma3_1_1_inf r).1 hand, (lemma3_1_2 r).1 hsi |>.1 htop⟩, hsi⟩, hwo⟩, hor⟩, hbot⟩,
     ⟨⟨⟨⟨⟨(lemma3_1_1_sup r).1 hor, (lemma3_1_2 r).2 hwo |>.1 hbot⟩, hwo⟩, hsi⟩, hand⟩, htop⟩⟩
  have hadjL : ∀ a b : Fin 3, negL a ≤ b ↔ negL b ≤ a := by decide
  have hadjR : ∀ a b : Fin 3, a ≤ negR b ↔ b ≤ negR a := by decide
  have hs6L : SubordS6 negL r :=
    show ∀ a b : Fin 3, (a = 0 ∨ b = 2) → (negL b = 0 ∨ negL a = 2) by decide
  have hs6R : SubordS6 negR r :=
    show ∀ a b : Fin 3, (a = 0 ∨ b = 2) → (negR b = 0 ∨ negR a = 2) by decide
  have hantiL : Antitone negL := show ∀ a b : Fin 3, a ≤ b → negL b ≤ negL a by decide
  have hantiR : Antitone negR := show ∀ a b : Fin 3, a ≤ b → negR b ≤ negR a by decide
  have hdia1 : diaOfSubord r 1 = toCE (2 : Fin 3) :=
    le_antisymm (iInf₂_le (2 : Fin 3) (Or.inr rfl))
      (le_iInf₂ fun y hy ↦ by
        rcases hy with h | h
        · exact absurd h (by decide)
        · rw [h])
  have hdia0 : diaOfSubord r 0 = toCE (0 : Fin 3) :=
    le_antisymm (iInf₂_le (0 : Fin 3) (Or.inl rfl))
      (le_iInf₂ fun y _ ↦ toCE_mono (bot_le : (0 : Fin 3) ≤ y))
  have hbox1 : boxOfSubord r 1 = toCE (0 : Fin 3) :=
    le_antisymm
      (iSup₂_le fun x hx ↦ by
        rcases hx with h | h
        · rw [h]
        · exact absurd h (by decide))
      (le_iSup₂_of_le (0 : Fin 3) (Or.inl rfl) le_rfl)
  have hbox2 : boxOfSubord r 2 = toCE (2 : Fin 3) :=
    le_antisymm (iSup₂_le fun x _ ↦ toCE_mono (le_top : x ≤ (2 : Fin 3)))
      (le_iSup₂_of_le (2 : Fin 3) (Or.inr rfl) le_rfl)
  have hne02 : toCE (0 : Fin 3) ≠ toCE (2 : Fin 3) := fun heq ↦
    absurd (toCE_le_toCE_iff.mp heq.symm.le) (by decide)
  refine ⟨r, negL, negR, hn, hadjL, hs6L, ?_, hadjR, hs6R, ?_⟩
  · rw [hdia1, antiSigma_toCE hantiL 2]
    change toCE (0 : Fin 3) ≠ boxOfSubord r 2
    rw [hbox2]
    exact hne02
  · change diaOfSubord r 0 ≠ antiPi negR (boxOfSubord r 1)
    rw [hdia0, hbox1, antiPi_toCE hantiR 0]
    exact hne02

end Prop5145Counterexamples

/-! ### 4. Section 6.1 Table `prec_5, prec_6` and Proposition 6.1(5)–(6) on `M_3` -/

section Prop615Counterexample

private inductive M3
  | bot | e1 | e2 | e3 | top
  deriving DecidableEq

private def m3Le : M3 → M3 → Bool
  | .bot, _ => true
  | _, .top => true
  | x, y => decide (x = y)

private def m3Sup : M3 → M3 → M3
  | .bot, y => y
  | x, .bot => x
  | x, y => if x = y then x else .top

private def m3Inf : M3 → M3 → M3
  | .top, y => y
  | x, .top => x
  | x, y => if x = y then x else .bot

private local instance instLatticeM3 : Lattice M3 where
  le x y := m3Le x y = true
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := m3Sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := m3Inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

private local instance instDecidableLEM3 : DecidableLE M3 :=
  fun x y ↦ inferInstanceAs (Decidable (m3Le x y = true))

private local instance instBoundedM3 : BoundedOrder M3 where
  top := .top
  le_top x := by cases x <;> decide
  bot := .bot
  bot_le x := by cases x <;> decide

private def m3Inv : M3 → M3
  | .bot => .bot
  | .e1 => .e1
  | .e2 => .e2
  | .e3 => .top
  | .top => .e3

private def m3ClosedRel (x y : M3) : Prop :=
  x = .bot ∨ y = .e3 ∨ y = .top ∨ (x = .e1 ∧ y = .e1) ∨ (x = .e2 ∧ y = .e2)

private local instance instDecidableM3ClosedRel : DecidableRel m3ClosedRel :=
  fun x y ↦ by unfold m3ClosedRel; infer_instance

private lemma subordOut5_to_6 {r : M3 → M3 → Prop} {p : M3 × M3}
    (h : SubordOutClosure false true false true false false r p) :
    SubordOutClosure false true false true false true r p := by
  induction h with
  | base hb => exact .base hb
  | top_rule ht => exact Bool.noConfusion ht
  | bot_rule hb => exact .bot_rule hb
  | si hle _ ih => exact .si hle ih
  | wo _ hle ih => exact .wo ih hle
  | and_rule ha => exact Bool.noConfusion ha
  | or_rule ho _ _ ih1 ih2 => exact .or_rule ho ih1 ih2
  | ct hc => exact Bool.noConfusion hc
  | dct hd => exact Bool.noConfusion hd

/-- Counterexample to Section 6.1's literal closures `prec_5` and `prec_6` (without `(AND)`) and
Proposition 6.1(5)–(6) (`manuscript.tex` lines 2696–2697 and 2713–2715): on the 5-element bounded
modular lattice `M_3`, `r x y ↔ y = m3Inv x` is a defined proto-subordination (`IsDefinedSubord r`)
whose literal closures `prec_5` (`subordOut5Literal r`) and `prec_6` (`SubordOutClosure false true
false true false true r`) coincide, fail downward-directedness `(DD)`, and yield a slanted operator
`◇ = diaOfSubord (subordOut5Literal r)` violating `◇(x ⊔ y) = ◇ x ⊔ ◇ y`. -/
theorem prop_6_1_5_6_literal_counterexample :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (r : L → L → Prop) (x y : L),
      IsDefinedSubord r ∧
      (∀ u v : L,
        SubordOutClosure false true false true false true r (u, v) ↔
          subordOut5Literal r u v) ∧
      ¬ SubordDD (subordOut5Literal r) ∧
      diaOfSubord (subordOut5Literal r) (x ⊔ y) ≠
        diaOfSubord (subordOut5Literal r) x ⊔ diaOfSubord (subordOut5Literal r) y := by
  let r : M3 → M3 → Prop := fun x y ↦ y = m3Inv x
  have hinv : Function.Involutive m3Inv := fun x ↦ by cases x <;> rfl
  have hdef : IsDefinedSubord r :=
    ⟨⟨fun {_ _ _} h1 h2 ↦ ⟨_, h1, le_rfl, h1 ▸ h2 ▸ le_rfl⟩, fun x ↦ ⟨m3Inv x, rfl⟩⟩,
     ⟨fun {x₁ x₂ y} h1 h2 ↦
        have hx₁ : x₁ = m3Inv y := by rw [← hinv x₁, ← h1]
        have hx₂ : x₂ = m3Inv y := by rw [← hinv x₂, ← h2]
        ⟨m3Inv y, (hinv y).symm, hx₁ ▸ le_rfl, hx₂ ▸ le_rfl⟩,
      fun y ↦ ⟨m3Inv y, (hinv y).symm⟩⟩⟩
  have hbase_cl : ∀ u : M3, m3ClosedRel u (m3Inv u) := fun u ↦ by cases u <;> decide
  have hsi_cl : SubordSI m3ClosedRel := fun x y z ↦ by cases x <;> cases y <;> cases z <;> decide
  have hwo_cl : SubordWO m3ClosedRel := fun x y z ↦ by cases x <;> cases y <;> cases z <;> decide
  have hor_cl : SubordOR m3ClosedRel := fun x y z ↦ by cases x <;> cases y <;> cases z <;> decide
  have hdct_cl : SubordDCT m3ClosedRel := fun x y z ↦ by cases x <;> cases y <;> cases z <;> decide
  have hsub6 : ∀ p : M3 × M3,
      SubordOutClosure false true false true false true r p → m3ClosedRel p.1 p.2 := by
    intro p hp
    induction hp with
    | @base u v hb => subst hb; exact hbase_cl u
    | top_rule ht => exact Bool.noConfusion ht
    | bot_rule _ => exact Or.inl rfl
    | si hle _ ih => exact hsi_cl hle ih
    | wo _ hle ih => exact hwo_cl ih hle
    | and_rule ha => exact Bool.noConfusion ha
    | or_rule _ _ _ ih₁ ih₂ => exact hor_cl ih₁ ih₂
    | ct hc => exact Bool.noConfusion hc
    | dct _ _ _ ih₁ ih₂ => exact hdct_cl ih₁ ih₂
  have hsup5 : ∀ u v : M3, m3ClosedRel u v → subordOut5Literal r u v := by
    intro u v huv
    have htop_c : subordOut5Literal r .top .e3 := SubordOutClosure.base rfl
    have hall_c : ∀ w : M3, subordOut5Literal r w .e3 := fun w ↦ SubordOutClosure.si le_top htop_c
    have hall_top : ∀ w : M3, subordOut5Literal r w .top := fun w ↦
      SubordOutClosure.wo (hall_c w) le_top
    have hbot_all : ∀ w : M3, subordOut5Literal r .bot w := fun w ↦
      SubordOutClosure.wo (SubordOutClosure.bot_rule rfl) bot_le
    rcases huv with rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbot_all v
    · exact hall_c u
    · exact hall_top u
    · exact SubordOutClosure.base rfl
    · exact SubordOutClosure.base rfl
  have heq5 : ∀ u v : M3, subordOut5Literal r u v ↔ m3ClosedRel u v :=
    fun u v ↦ ⟨fun h ↦ hsub6 (u, v) (subordOut5_to_6 h), hsup5 u v⟩
  have heq6 : ∀ u v : M3,
      SubordOutClosure false true false true false true r (u, v) ↔ subordOut5Literal r u v :=
    fun u v ↦ ⟨fun h ↦ hsup5 u v (hsub6 (u, v) h), fun h ↦ subordOut5_to_6 h⟩
  have hnot_dd : ¬ SubordDD (subordOut5Literal r) := by
    intro hdd
    obtain ⟨z, haz, hza, hzc⟩ := hdd (a := .e1) (x₁ := .e1) (x₂ := .e3)
      ((heq5 .e1 .e1).mpr (by decide)) ((heq5 .e1 .e3).mpr (by decide))
    have hz_bot : z = .bot := by
      have hle : z ≤ M3.e1 ⊓ M3.e3 := le_inf hza hzc
      cases z <;> [rfl; exact absurd hle (by decide); exact absurd hle (by decide);
        exact absurd hle (by decide); exact absurd hle (by decide)]
    subst hz_bot
    exact absurd ((heq5 .e1 .bot).mp haz) (by decide)
  have hdia_a : diaOfSubord (subordOut5Literal r) .e1 = ⊥ := by
    refine le_bot_iff.mp ?_
    have haa : subordOut5Literal r M3.e1 M3.e1 := (heq5 .e1 .e1).mpr (by decide)
    have hac : subordOut5Literal r M3.e1 M3.e3 := (heq5 .e1 .e3).mpr (by decide)
    have hle : diaOfSubord (subordOut5Literal r) M3.e1 ≤ toCE M3.e1 ⊓ toCE M3.e3 :=
      le_inf (iInf₂_le M3.e1 haa) (iInf₂_le M3.e3 hac)
    rw [← toCE_inf] at hle
    exact hle.trans (show toCE (M3.e1 ⊓ M3.e3) ≤ ⊥ from toCE_bot.le)
  have hdia_b : diaOfSubord (subordOut5Literal r) .e2 = ⊥ := by
    refine le_bot_iff.mp ?_
    have hbb : subordOut5Literal r M3.e2 M3.e2 := (heq5 .e2 .e2).mpr (by decide)
    have hbc : subordOut5Literal r M3.e2 M3.e3 := (heq5 .e2 .e3).mpr (by decide)
    have hle : diaOfSubord (subordOut5Literal r) M3.e2 ≤ toCE M3.e2 ⊓ toCE M3.e3 :=
      le_inf (iInf₂_le M3.e2 hbb) (iInf₂_le M3.e3 hbc)
    rw [← toCE_inf] at hle
    exact hle.trans (show toCE (M3.e2 ⊓ M3.e3) ≤ ⊥ from toCE_bot.le)
  have hdia_top : diaOfSubord (subordOut5Literal r) (M3.e1 ⊔ M3.e2) = toCE M3.e3 := by
    have hsup_eq : (M3.e1 ⊔ M3.e2) = M3.top := rfl
    rw [hsup_eq]
    refine le_antisymm (iInf₂_le M3.e3 ((heq5 .top .e3).mpr (by decide)))
      (le_iInf₂ fun z hz ↦ toCE_mono ?_)
    have hm := (heq5 .top z).mp hz
    revert hm
    cases z <;> decide
  have hne : diaOfSubord (subordOut5Literal r) (M3.e1 ⊔ M3.e2) ≠
      diaOfSubord (subordOut5Literal r) M3.e1 ⊔ diaOfSubord (subordOut5Literal r) M3.e2 := by
    rw [hdia_top, hdia_a, hdia_b, bot_sup_eq, ← toCE_bot]
    intro heq
    exact absurd (toCE_le_toCE_iff.mp heq.le) (by decide)
  exact ⟨M3, instLatticeM3, instBoundedM3, r, .e1, .e2, hdef, heq6, hnot_dd, hne⟩

end Prop615Counterexample

/-! ### 5. Proposition 6.11(ii)–(iii) Literal Dual-Space Formulas -/

section Prop611Counterexamples

private lemma isNormalPrecontact_of_fin3 (C : Fin 3 → Fin 3 → Prop)
    (hsi : PrecontactSI C) (hwo : PrecontactWO C)
    (hor : PrecontactOR C) (hand : PrecontactAND C)
    (htop : PrecontactTop C) (hbot : PrecontactBot C) :
    IsNormalPrecontact C :=
  let hdefR : IsRTrDefined C := ⟨(lemma3_2_1 C).2.1 hand, (lemma3_2_2 C).1 hsi |>.1 htop⟩
  let hdefB : IsBTrDefined C := ⟨(lemma3_2_1 C).1 hor, (lemma3_2_2 C).2 hwo |>.1 hbot⟩
  ⟨⟨⟨⟨⟨hdefR, hsi⟩, hwo⟩, hor⟩, hbot⟩, ⟨⟨⟨⟨hdefB, hwo⟩, hsi⟩, hand⟩, htop⟩⟩

private lemma closedOfFilter_principal_eq {A : Type*} [Lattice A] (a : A) :
    closedOfFilter (Order.PFilter.principal a) = toCE a :=
  le_antisymm (closedOfFilter_le_toCE_iff.mpr (Order.PFilter.mem_principal.mpr le_rfl))
    ((isClosed_closedOfFilter _).le_isClosed_iff.mpr fun _ hx ↦
      toCE_mono (Order.PFilter.mem_principal.mp (closedOfFilter_le_toCE_iff.mp hx)))

private lemma supIrred_fin3_cases
    (x : {j : CanonicalExtension (Fin 3) // CompleteSupIrred j}) :
    x.1 = toCE (1 : Fin 3) ∨ x.1 = toCE (2 : Fin 3) := by
  let P := primeFilterOfCompleteSupIrred x.1 x.2
  have hx : closedOfFilter P.1 = x.1 := closedOfFilter_primeFilterOfCompleteSupIrred x.2
  have hnot_bot : ¬ x.1 ≤ ⊥ := fun hle ↦ by
    obtain ⟨_, hm, _⟩ := x.2 ∅ (le_antisymm hle bot_le ▸ sSup_empty.symm)
  have h0not : (0 : Fin 3) ∉ P.1 := fun h0 ↦
    hnot_bot ((hx ▸ closedOfFilter_le_toCE_iff.mpr h0).trans toCE_bot.le)
  have h2mem : (2 : Fin 3) ∈ P.1 := Order.PFilter.top_mem
  by_cases h1 : (1 : Fin 3) ∈ P.1
  · left
    have hP : P.1 = Order.PFilter.principal 1 := by
      ext z
      rw [SetLike.mem_coe, SetLike.mem_coe, Order.PFilter.mem_principal]
      fin_cases z <;> simp [h0not, h1, h2mem]
    rw [← hx, hP, closedOfFilter_principal_eq]
  · right
    have hP : P.1 = Order.PFilter.principal 2 := by
      ext z
      rw [SetLike.mem_coe, SetLike.mem_coe, Order.PFilter.mem_principal]
      fin_cases z <;> simp [h0not, h1, h2mem]
    rw [← hx, hP, closedOfFilter_principal_eq]

/-- Counterexamples to both directions of Proposition 6.11(ii) (`manuscript.tex` line 3305) and
Proposition 6.11(iii) (`manuscript.tex` line 3307) on the bounded distributive lattice `Fin 3`:
- For (ii), `C₁ x y ↔ 1 ≤ x ∧ 1 ≤ y` satisfies `∀ j, R_{C₁^c}(j, j)` while failing `(SFN)`, and
  `C₁' x y ↔ x = 2 ∧ y = 2` satisfies `(SFN)` while failing `∀ j, R_{C₁'^c}(j, j)`.
- For (iii), `C₂ x y ↔ x = 2 ∧ 1 ≤ y` satisfies `(ALT)^▷` while failing
  `∀ j k i, R_{C₂^c}(i, j) → R_{C₂^c}(i, k) → R_{C₂^c}(k, j)`, and `C₂' x y ↔ 1 ≤ x ∧ y = 2`
  satisfies `∀ j k i, R_{C₂'^c}(i, j) → R_{C₂'^c}(i, k) → R_{C₂'^c}(k, j)` while failing
  `(ALT)^▷`. -/
theorem prop_6_11_ii_iii_literal_counterexamples :
    (∃ C₁ C₁' : Fin 3 → Fin 3 → Prop,
      IsNormalPrecontact C₁ ∧ IsNormalPrecontact C₁' ∧
      ((∀ j, precontactSpaceRel C₁ j j) ∧ ¬ PrecontactSFN C₁) ∧
      (PrecontactSFN C₁' ∧ ¬ ∀ j, precontactSpaceRel C₁' j j)) ∧
    (∃ C₂ C₂' : Fin 3 → Fin 3 → Prop,
      IsNormalPrecontact C₂ ∧ IsNormalPrecontact C₂' ∧
      (PrecontactALTRight C₂ ∧
        ¬ ∀ j k i, precontactSpaceRel C₂ i j → precontactSpaceRel C₂ i k →
          precontactSpaceRel C₂ k j) ∧
      ((∀ j k i, precontactSpaceRel C₂' i j → precontactSpaceRel C₂' i k →
          precontactSpaceRel C₂' k j) ∧ ¬ PrecontactALTRight C₂')) := by
  refine ⟨?_, ?_⟩
  · let C₁ : Fin 3 → Fin 3 → Prop := fun x y ↦ 1 ≤ x ∧ 1 ≤ y
    let C₁' : Fin 3 → Fin 3 → Prop := fun x y ↦ x = 2 ∧ y = 2
    have hn₁ : IsNormalPrecontact C₁ := isNormalPrecontact_of_fin3 C₁
      (show ∀ a b c : Fin 3, ¬ (1 ≤ b ∧ 1 ≤ c) → a ≤ b → ¬ (1 ≤ a ∧ 1 ≤ c) by decide)
      (show ∀ a b c : Fin 3, ¬ (1 ≤ a ∧ 1 ≤ c) → b ≤ c → ¬ (1 ≤ a ∧ 1 ≤ b) by decide)
      (show ∀ a b c : Fin 3, ¬ (1 ≤ a ∧ 1 ≤ c) → ¬ (1 ≤ b ∧ 1 ≤ c) → ¬ (1 ≤ a ⊔ b ∧ 1 ≤ c) by
        decide)
      (show ∀ a b c : Fin 3, ¬ (1 ≤ a ∧ 1 ≤ b) → ¬ (1 ≤ a ∧ 1 ≤ c) → ¬ (1 ≤ a ∧ 1 ≤ b ⊔ c) by
        decide)
      (show ¬ (1 ≤ (⊤ : Fin 3) ∧ 1 ≤ (⊥ : Fin 3)) by decide)
      (show ¬ (1 ≤ (⊥ : Fin 3) ∧ 1 ≤ (⊤ : Fin 3)) by decide)
    have hn₁' : IsNormalPrecontact C₁' := isNormalPrecontact_of_fin3 C₁'
      (show ∀ a b c : Fin 3, ¬ (b = 2 ∧ c = 2) → a ≤ b → ¬ (a = 2 ∧ c = 2) by decide)
      (show ∀ a b c : Fin 3, ¬ (a = 2 ∧ c = 2) → b ≤ c → ¬ (a = 2 ∧ b = 2) by decide)
      (show ∀ a b c : Fin 3, ¬ (a = 2 ∧ c = 2) → ¬ (b = 2 ∧ c = 2) → ¬ (a ⊔ b = 2 ∧ c = 2) by
        decide)
      (show ∀ a b c : Fin 3, ¬ (a = 2 ∧ b = 2) → ¬ (a = 2 ∧ c = 2) → ¬ (a = 2 ∧ b ⊔ c = 2) by
        decide)
      (show ¬ ((⊤ : Fin 3) = 2 ∧ (⊥ : Fin 3) = 2) by decide)
      (show ¬ ((⊥ : Fin 3) = 2 ∧ (⊤ : Fin 3) = 2) by decide)
    have hns₁ : PrecontactNS C₁ := show ∀ a : Fin 3, ¬ (1 ≤ a ∧ 1 ≤ a) → a ≤ 0 by decide
    have hnot_sfn₁ : ¬ PrecontactSFN C₁ :=
      show ¬ ∀ a : Fin 3, ∃ b : Fin 3, ¬ (1 ≤ a ∧ 1 ≤ b) ∧ 2 ≤ a ⊔ b by decide
    have hsfn₁' : PrecontactSFN C₁' :=
      show ∀ a : Fin 3, ∃ b : Fin 3, ¬ (a = 2 ∧ b = 2) ∧ 2 ≤ a ⊔ b by decide
    have hnot_ns₁' : ¬ PrecontactNS C₁' :=
      show ¬ ∀ a : Fin 3, ¬ (a = 2 ∧ a = 2) → a ≤ 0 by decide
    exact ⟨C₁, C₁', hn₁, hn₁',
      ⟨(prop_6_11_precontact_space hn₁).1.mp hns₁, hnot_sfn₁⟩,
      ⟨hsfn₁', fun hrefl ↦ hnot_ns₁' ((prop_6_11_precontact_space hn₁').1.mpr hrefl)⟩⟩
  · let C₂ : Fin 3 → Fin 3 → Prop := fun x y ↦ x = 2 ∧ 1 ≤ y
    let C₂' : Fin 3 → Fin 3 → Prop := fun x y ↦ 1 ≤ x ∧ y = 2
    have hn₂ : IsNormalPrecontact C₂ := isNormalPrecontact_of_fin3 C₂
      (show ∀ a b c : Fin 3, ¬ (b = 2 ∧ 1 ≤ c) → a ≤ b → ¬ (a = 2 ∧ 1 ≤ c) by decide)
      (show ∀ a b c : Fin 3, ¬ (a = 2 ∧ 1 ≤ c) → b ≤ c → ¬ (a = 2 ∧ 1 ≤ b) by decide)
      (show ∀ a b c : Fin 3, ¬ (a = 2 ∧ 1 ≤ c) → ¬ (b = 2 ∧ 1 ≤ c) → ¬ (a ⊔ b = 2 ∧ 1 ≤ c) by
        decide)
      (show ∀ a b c : Fin 3, ¬ (a = 2 ∧ 1 ≤ b) → ¬ (a = 2 ∧ 1 ≤ c) → ¬ (a = 2 ∧ 1 ≤ b ⊔ c) by
        decide)
      (show ¬ ((⊤ : Fin 3) = 2 ∧ 1 ≤ (⊥ : Fin 3)) by decide)
      (show ¬ ((⊥ : Fin 3) = 2 ∧ 1 ≤ (⊤ : Fin 3)) by decide)
    have hn₂' : IsNormalPrecontact C₂' := isNormalPrecontact_of_fin3 C₂'
      (show ∀ a b c : Fin 3, ¬ (1 ≤ b ∧ c = 2) → a ≤ b → ¬ (1 ≤ a ∧ c = 2) by decide)
      (show ∀ a b c : Fin 3, ¬ (1 ≤ a ∧ c = 2) → b ≤ c → ¬ (1 ≤ a ∧ b = 2) by decide)
      (show ∀ a b c : Fin 3, ¬ (1 ≤ a ∧ c = 2) → ¬ (1 ≤ b ∧ c = 2) → ¬ (1 ≤ a ⊔ b ∧ c = 2) by
        decide)
      (show ∀ a b c : Fin 3, ¬ (1 ≤ a ∧ b = 2) → ¬ (1 ≤ a ∧ c = 2) → ¬ (1 ≤ a ∧ b ⊔ c = 2) by
        decide)
      (show ¬ (1 ≤ (⊤ : Fin 3) ∧ (⊥ : Fin 3) = 2) by decide)
      (show ¬ (1 ≤ (⊥ : Fin 3) ∧ (⊤ : Fin 3) = 2) by decide)
    have halt₂ : PrecontactALTRight C₂ :=
      show ∀ a b : Fin 3, ¬ (a = 2 ∧ 1 ≤ b) →
        ∃ c d : Fin 3, 2 ≤ c ⊔ d ∧ ¬ (a = 2 ∧ 1 ≤ c) ∧ ¬ (b = 2 ∧ 1 ≤ d) by decide
    have hnot_alt₂' : ¬ PrecontactALTRight C₂' :=
      show ¬ ∀ a b : Fin 3, ¬ (1 ≤ a ∧ b = 2) →
        ∃ c d : Fin 3, 2 ≤ c ⊔ d ∧ ¬ (1 ≤ a ∧ c = 2) ∧ ¬ (1 ≤ b ∧ d = 2) by decide
    obtain ⟨P₁, hP₁_le, _⟩ := exists_isPrime_closedOfFilter_le_not_le
      (u := toCE (1 : Fin 3)) (v := toCE (0 : Fin 3)) (by rw [toCE_le_toCE_iff]; decide)
    obtain ⟨P₂, _, hP₂_not⟩ := exists_isPrime_closedOfFilter_le_not_le
      (u := toCE (2 : Fin 3)) (v := toCE (1 : Fin 3)) (by rw [toCE_le_toCE_iff]; decide)
    let j₁ : {j : CanonicalExtension (Fin 3) // CompleteSupIrred j} :=
      ⟨closedOfFilter P₁.1, completeSupIrred_closedOfFilter P₁⟩
    let j₂ : {j : CanonicalExtension (Fin 3) // CompleteSupIrred j} :=
      ⟨closedOfFilter P₂.1, completeSupIrred_closedOfFilter P₂⟩
    have hj₁_eq : j₁.1 = toCE (1 : Fin 3) := by
      rcases supIrred_fin3_cases j₁ with h | h
      · exact h
      · exact False.elim ((by rw [toCE_le_toCE_iff]; decide : ¬ toCE (2 : Fin 3) ≤ toCE 1)
          (h ▸ hP₁_le))
    have hj₂_eq : j₂.1 = toCE (2 : Fin 3) := by
      rcases supIrred_fin3_cases j₂ with h | h
      · exact False.elim (hP₂_not h.le)
      · exact h
    have hrtr₂_1 : rtrOfPrecontact C₂ 1 = ⊤ :=
      top_le_iff.mp (toCE_top.symm.le.trans (le_iSup₂_of_le (2 : Fin 3) (by decide) le_rfl))
    have hrtr₂_2 : rtrOfPrecontact C₂ 2 = ⊥ :=
      le_bot_iff.mp ((iSup₂_le fun y hy ↦ by
        have hy0 : y = ⊥ := by
          fin_cases y <;> [rfl; exact False.elim (hy ⟨rfl, by decide⟩);
            exact False.elim (hy ⟨rfl, by decide⟩)]
        rw [hy0, toCE_bot]))
    have hnot_rel₂ : ¬ ∀ j k i, precontactSpaceRel C₂ i j → precontactSpaceRel C₂ i k →
        precontactSpaceRel C₂ k j := by
      intro hall
      have h22 : precontactSpaceRel C₂ j₂ j₂ := by
        rw [precontactSpaceRel_iff, hj₂_eq, slantedRTrPi_toCE (lemma_4_3_9 hn₂.1.1.1.1.2) 2,
          hrtr₂_2]
        exact bot_le
      have h21 : precontactSpaceRel C₂ j₂ j₁ := by
        rw [precontactSpaceRel_iff, hj₂_eq, slantedRTrPi_toCE (lemma_4_3_9 hn₂.1.1.1.1.2) 2,
          hrtr₂_2]
        exact bot_le
      have h12 : precontactSpaceRel C₂ j₁ j₂ := hall j₂ j₁ j₂ h22 h21
      rw [precontactSpaceRel_iff, hj₁_eq, slantedRTrPi_toCE (lemma_4_3_9 hn₂.1.1.1.1.2) 1,
        hrtr₂_1] at h12
      obtain ⟨_, hm, _⟩ := (completeInfIrred_kappa j₂.2) ∅
        (le_antisymm le_top h12 ▸ sInf_empty.symm)
    have hle₂' : ∀ a y : Fin 3, 1 ≤ a → ¬ (1 ≤ a ∧ y = 2) → y ≤ 1 := by decide
    have hrtr₂'_eq : ∀ a : Fin 3, 1 ≤ a → rtrOfPrecontact C₂' a = toCE (1 : Fin 3) := fun a ha ↦
      le_antisymm
        (iSup₂_le fun y hy ↦ toCE_mono (hle₂' a y ha hy))
        (le_iSup₂_of_le (1 : Fin 3) (fun ⟨_, h2⟩ ↦ absurd h2 (by decide)) le_rfl)
    have hrel₂'_const : ∀ x y : {j : CanonicalExtension (Fin 3) // CompleteSupIrred j},
        precontactSpaceRel C₂' x y ↔ toCE (1 : Fin 3) ≤ kappa y.1 := fun x y ↦ by
      rcases supIrred_fin3_cases x with hx | hx <;>
        [rw [precontactSpaceRel_iff, hx, slantedRTrPi_toCE (lemma_4_3_9 hn₂'.1.1.1.1.2) 1,
          hrtr₂'_eq 1 le_rfl];
         rw [precontactSpaceRel_iff, hx, slantedRTrPi_toCE (lemma_4_3_9 hn₂'.1.1.1.1.2) 2,
          hrtr₂'_eq 2 (by decide)]]
    have hrel₂' : ∀ j k i, precontactSpaceRel C₂' i j → precontactSpaceRel C₂' i k →
        precontactSpaceRel C₂' k j := fun j k i hij _ ↦
      (hrel₂'_const k j).mpr ((hrel₂'_const i j).mp hij)
    exact ⟨C₂, C₂', hn₂, hn₂', ⟨halt₂, hnot_rel₂⟩, ⟨hrel₂', hnot_alt₂'⟩⟩

end Prop611Counterexamples

end Papers.arxiv_2403_03148
