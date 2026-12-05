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

public import Papers.arxiv_2403_03148.NormativeSystems
public import Papers.arxiv_2403_03148.RelationalAlgebras

/-!
# Proto-Subordination, Proto-Precontact, and Dual Proto-Precontact Algebras

This module formalizes Sections 3.1–3.4 of *Obligations and permissions, algebraically*
(`arXiv:2403.03148v1`), covering the full hierarchies of proto-subordination algebras,
proto-precontact algebras, and dual proto-precontact algebras, Lemmas 3.1–3.3, I/O models
`(\mathbb{S}, h)`, compatible negative and dual negative precontacts `\mathcal{C}_\prec` and
`\mathcal{D}_\prec`, Proposition 3.4, Corollary 3.5 (with repaired involutive/De Morgan
hypotheses), and internal coherence of algebraic normative models.

## Main declarations

- `Papers.arxiv_2403_03148.SubordBot`, ..., `Papers.arxiv_2403_03148.IsNormalSubord`,
  `Papers.arxiv_2403_03148.SubordSL2`, `Papers.arxiv_2403_03148.lemma3_1_1_inf`,
  `Papers.arxiv_2403_03148.lemma3_1_1_sup`, `Papers.arxiv_2403_03148.lemma3_1_2`,
  `Papers.arxiv_2403_03148.isNormalSubord_iff_isSubordAlg`,
  `Papers.arxiv_2403_03148.isStrongProximityLattice_iff_proto`,
  `Papers.arxiv_2403_03148.isCompingentAlg_iff_proto`,
  `Papers.arxiv_2403_03148.IsSubordIOModel`: proto-subordination hierarchy (with repaired
  `(SL2)`), equivalence with strong proximity and compingent algebras, and I/O models.
- `Papers.arxiv_2403_03148.PrecontactBot`, ..., `Papers.arxiv_2403_03148.IsNormalPrecontact`,
  `Papers.arxiv_2403_03148.lemma3_2_1`, `Papers.arxiv_2403_03148.lemma3_2_2`:
  proto-precontact hierarchy and additional conditions `(NS)`, `(SFN)`, `(ALT)^▷`, `(ALT)^▶`,
  `(CMO)`, `(∨∧)`.
- `Papers.arxiv_2403_03148.DualPrecontactBot`, ...,
  `Papers.arxiv_2403_03148.IsNormalDualPrecontact`, `Papers.arxiv_2403_03148.lemma3_3_1`,
  `Papers.arxiv_2403_03148.lemma3_3_2`: dual proto-precontact hierarchy and additional
  conditions `(SR)`, `(SFN)^◁`, `(CMO)^◁`, `(CT)^◁`.
- `Papers.arxiv_2403_03148.algLe`, `Papers.arxiv_2403_03148.compatPrecontact`,
  `Papers.arxiv_2403_03148.compatDualPrecontact`, `Papers.arxiv_2403_03148.prop_3_4`,
  `Papers.arxiv_2403_03148.cor_3_5_invol`, `Papers.arxiv_2403_03148.cor_3_5_boolean`,
  `Papers.arxiv_2403_03148.IsAlgSubordCoherent`: algebraic negative and dual negative
  permission projections and coherence.

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v1`), Sections 3.1–3.4:
  Definition 3.1 (`def: subordination algebra`), Lemmas 3.1–3.3, Definition 3.2
  (`def:compatible P`), Proposition 3.4 (`prop: projection negative and dual negative`), and
  unlabelled Corollary 3.5 (`manuscript.tex` lines 1219–1228).

## Formalization Notes

1. Definition 3.1's literal `(SL2)` (`b ⊓ c ≺ a → ∃ b' c', b' ≺ b ∧ c' ≺ c ∧ b' ⊓ c' ≺ a`,
   preserved as `SubordSL2Literal`) leaves `b' ≺ b` and `c' ≺ c` unreversed instead of the
   orientation needed for `(P5)`, Proposition 5.1(2)(ii), and Proposition 6.10(iv) (`SubordSL2`:
   `b ⊓ c ≺ a → ∃ b' c', b ≺ b' ∧ c ≺ c' ∧ b' ⊓ c' ≺ a`); see
   `Papers.arxiv_2403_03148.subord_SL2_literal_counterexample`.
2. Unlabelled Corollary 3.5 (`manuscript.tex` lines 1219–1228) requires an involutive De Morgan
   negation on `A` (`cor_3_5_invol`, `cor_3_5_boolean`); see
   `Papers.arxiv_2403_03148.cor_3_5_noninvol_counterexamples` and
   `README.md#formalization-notes`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2403_03148

open FirstOrder FirstOrder.Language MatrixLogic
open CategoryTheory (Bundled)

/-! ### Section 3.1: (Proto-)subordination Algebras and I/O Models -/

section ProtoSubordination

/-- `(⊥)`: `⊥ ≺ ⊥`. -/
def SubordBot {A : Type*} [Preorder A] [OrderBot A] (r : A → A → Prop) : Prop := r ⊥ ⊥

/-- `(⊤)`: `⊤ ≺ ⊤`. -/
def SubordTop {A : Type*} [Preorder A] [OrderTop A] (r : A → A → Prop) : Prop := r ⊤ ⊤

/-- `(SB)` (serial backward): `∀ a, ∃ b, b ≺ a`. -/
def SubordSB {A : Type*} (r : A → A → Prop) : Prop := ∀ a : A, ∃ b : A, r b a

/-- `(SF)` (serial forward): `∀ a, ∃ b, a ≺ b`. -/
def SubordSF {A : Type*} (r : A → A → Prop) : Prop := ∀ a : A, ∃ b : A, r a b

/-- `(SI)` (strengthening the input): `a ≤ b → b ≺ x → a ≺ x`. -/
def SubordSI {A : Type*} [Preorder A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b x : A⦄, a ≤ b → r b x → r a x

/-- `(WO)` (weakening the output): `b ≺ x → x ≤ y → b ≺ y`. -/
def SubordWO {A : Type*} [Preorder A] (r : A → A → Prop) : Prop :=
  ∀ ⦃b x y : A⦄, r b x → x ≤ y → r b y

/-- `(AND)`: `a ≺ x → a ≺ y → a ≺ x ⊓ y`. -/
def SubordAND {A : Type*} [SemilatticeInf A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a x y : A⦄, r a x → r a y → r a (x ⊓ y)

/-- `(OR)`: `a ≺ x → b ≺ x → a ⊔ b ≺ x`. -/
def SubordOR {A : Type*} [SemilatticeSup A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b x : A⦄, r a x → r b x → r (a ⊔ b) x

/-- `(DD)`: `r[a]` is downward-directed. -/
def SubordDD {A : Type*} [Preorder A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a x₁ x₂ : A⦄, r a x₁ → r a x₂ → ∃ x : A, r a x ∧ x ≤ x₁ ∧ x ≤ x₂

/-- `(UD)`: `r⁻¹[x]` is upward-directed. -/
def SubordUD {A : Type*} [Preorder A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a₁ a₂ x : A⦄, r a₁ x → r a₂ x → ∃ a : A, r a x ∧ a₁ ≤ a ∧ a₂ ≤ a

/-- `◇`-defined: `(DD) ∧ (SF)`. -/
def IsDiaDefined {A : Type*} [Preorder A] (r : A → A → Prop) : Prop :=
  SubordDD r ∧ SubordSF r

/-- `■`-defined: `(UD) ∧ (SB)`. -/
def IsBoxDefined {A : Type*} [Preorder A] (r : A → A → Prop) : Prop :=
  SubordUD r ∧ SubordSB r

/-- Defined proto-subordination algebra: `◇`-defined and `■`-defined. -/
def IsDefinedSubord {A : Type*} [Preorder A] (r : A → A → Prop) : Prop :=
  IsDiaDefined r ∧ IsBoxDefined r

/-- `◇`-premonotone: `◇`-defined + `(SI)`. -/
def IsDiaPremonotone {A : Type*} [Preorder A] (r : A → A → Prop) : Prop :=
  IsDiaDefined r ∧ SubordSI r

/-- `■`-premonotone: `■`-defined + `(WO)`. -/
def IsBoxPremonotone {A : Type*} [Preorder A] (r : A → A → Prop) : Prop :=
  IsBoxDefined r ∧ SubordWO r

/-- `◇`-monotone: `◇`-premonotone + `(WO)`. -/
def IsDiaMonotone {A : Type*} [Preorder A] (r : A → A → Prop) : Prop :=
  IsDiaPremonotone r ∧ SubordWO r

/-- `■`-monotone: `■`-premonotone + `(SI)`. -/
def IsBoxMonotone {A : Type*} [Preorder A] (r : A → A → Prop) : Prop :=
  IsBoxPremonotone r ∧ SubordSI r

/-- Monotone proto-subordination algebra: `◇`-monotone and `■`-monotone. -/
def IsMonotoneSubord {A : Type*} [Preorder A] (r : A → A → Prop) : Prop :=
  IsDiaMonotone r ∧ IsBoxMonotone r

/-- `◇`-regular: `◇`-monotone + `(OR)`. -/
def IsDiaRegular {A : Type*} [SemilatticeSup A] (r : A → A → Prop) : Prop :=
  IsDiaMonotone r ∧ SubordOR r

/-- `■`-regular: `■`-monotone + `(AND)`. -/
def IsBoxRegular {A : Type*} [SemilatticeInf A] (r : A → A → Prop) : Prop :=
  IsBoxMonotone r ∧ SubordAND r

/-- Regular proto-subordination algebra: `◇`-regular and `■`-regular. -/
def IsRegularSubord {A : Type*} [Lattice A] (r : A → A → Prop) : Prop :=
  IsDiaRegular r ∧ IsBoxRegular r

/-- `◇`-normal: `◇`-regular + `(⊥)`. -/
def IsDiaNormal {A : Type*} [SemilatticeSup A] [OrderBot A] (r : A → A → Prop) : Prop :=
  IsDiaRegular r ∧ SubordBot r

/-- `■`-normal: `■`-regular + `(⊤)`. -/
def IsBoxNormal {A : Type*} [SemilatticeInf A] [OrderTop A] (r : A → A → Prop) : Prop :=
  IsBoxRegular r ∧ SubordTop r

/-- Normal proto-subordination algebra: `◇`-normal and `■`-normal. -/
def IsNormalSubord {A : Type*} [Lattice A] [BoundedOrder A] (r : A → A → Prop) : Prop :=
  IsDiaNormal r ∧ IsBoxNormal r

/-- Additional property `(D)` (density / interpolation): `a ≺ c → ∃ b, a ≺ b ∧ b ≺ c`. -/
def SubordD {A : Type*} (r : A → A → Prop) : Prop :=
  ∀ ⦃a c : A⦄, r a c → ∃ b : A, r a b ∧ r b c

/-- Additional property `(S6)` relative to `neg`: `a ≺ b → neg b ≺ neg a`. -/
def SubordS6 {A : Type*} (neg : A → A) (r : A → A → Prop) : Prop :=
  ∀ ⦃a b : A⦄, r a b → r (neg b) (neg a)

/-- Additional property `(CT)` (cumulative transitivity): `a ≺ b → a ⊓ b ≺ c → a ≺ c`. -/
def SubordCT {A : Type*} [SemilatticeInf A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, r a b → r (a ⊓ b) c → r a c

/-- Additional property `(T)` (transitivity): `a ≺ b → b ≺ c → a ≺ c`. -/
def SubordT {A : Type*} (r : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, r a b → r b c → r a c

/-- Additional property `(DCT)` (dual cumulative transitivity): `c ≺ a ⊔ b → b ≺ a → c ≺ a`. -/
def SubordDCT {A : Type*} [SemilatticeSup A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, r c (a ⊔ b) → r b a → r c a

/-- Forward direction `(S9 ⇒)`. -/
def SubordS9Fwd {A : Type*} [SemilatticeSup A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b x : A⦄, (∃ c : A, r c b ∧ r x (a ⊔ c)) →
    ∃ a' b' : A, r a' a ∧ r b' b ∧ x ≤ a' ⊔ b'

/-- Backward direction `(S9 ⇐)`. -/
def SubordS9Bwd {A : Type*} [SemilatticeSup A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b x : A⦄, (∃ a' b' : A, r a' a ∧ r b' b ∧ x ≤ a' ⊔ b') →
    ∃ c : A, r c b ∧ r x (a ⊔ c)

/-- Property `(S9)`: `(S9 ⇒) ∧ (S9 ⇐)`. -/
def SubordS9 {A : Type*} [SemilatticeSup A] (r : A → A → Prop) : Prop :=
  SubordS9Fwd r ∧ SubordS9Bwd r

/-- Property `(SL1)`: `a ≺ b ⊔ c → ∃ b' c', b' ≺ b ∧ c' ≺ c ∧ a ≺ b' ⊔ c'`. -/
def SubordSL1 {A : Type*} [SemilatticeSup A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, r a (b ⊔ c) → ∃ b' c' : A, r b' b ∧ r c' c ∧ r a (b' ⊔ c')

/-- Repaired property `(SL2)`: `b ⊓ c ≺ a → ∃ b' c', b ≺ b' ∧ c ≺ c' ∧ b' ⊓ c' ≺ a`.
(The paper's Def 3.1 writes `b' ≺ b` and `c' ≺ c` in error; see `ErrataCounterexamples.lean`.) -/
def SubordSL2 {A : Type*} [SemilatticeInf A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, r (b ⊓ c) a → ∃ b' c' : A, r b b' ∧ r c c' ∧ r (b' ⊓ c') a

/-- Literal Def 3.1 `(SL2)` statement (included solely for counterexample testing). -/
def SubordSL2Literal {A : Type*} [SemilatticeInf A] (r : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, r (b ⊓ c) a → ∃ b' c' : A, r b' b ∧ r c' c ∧ r (b' ⊓ c') a

/-- Lemma 3.1(1)–(2) (Section 3.1, line 897): equivalences among `(OR)/(UD)` and `(AND)/(DD)`. -/
theorem lemma3_1_1_sup {A : Type*} [SemilatticeSup A] (r : A → A → Prop) :
    (SubordOR r → SubordUD r) ∧ (SubordSI r → (SubordUD r ↔ SubordOR r)) := by
  refine ⟨fun hor a₁ a₂ x h1 h2 ↦ ⟨a₁ ⊔ a₂, hor h1 h2, le_sup_left, le_sup_right⟩,
    fun hsi ↦ ⟨fun hud a b x ha hb ↦ ?_, fun hor a₁ a₂ x h1 h2 ↦
      ⟨a₁ ⊔ a₂, hor h1 h2, le_sup_left, le_sup_right⟩⟩⟩
  obtain ⟨c, hcx, hac, hbc⟩ := hud ha hb
  exact hsi (sup_le hac hbc) hcx

/-- Lemma 3.1(2) (`∧`-semilattice part): `(AND) → (DD)`, and `(DD) ↔ (AND)` under `(WO)`. -/
theorem lemma3_1_1_inf {A : Type*} [SemilatticeInf A] (r : A → A → Prop) :
    (SubordAND r → SubordDD r) ∧ (SubordWO r → (SubordDD r ↔ SubordAND r)) := by
  refine ⟨fun hand a x₁ x₂ h1 h2 ↦ ⟨x₁ ⊓ x₂, hand h1 h2, inf_le_left, inf_le_right⟩,
    fun hwo ↦ ⟨fun hdd a x y hx hy ↦ ?_, fun hand a x₁ x₂ h1 h2 ↦
      ⟨x₁ ⊓ x₂, hand h1 h2, inf_le_left, inf_le_right⟩⟩⟩
  obtain ⟨c, hac, hcx, hcy⟩ := hdd hx hy
  exact hwo hac (le_inf hcx hcy)

/-- Lemma 3.1(1)–(2) (Section 3.1, line 919): relations among `(⊥), (⊤), (SB), (SF)` under
`(SI)` and `(WO)`. -/
theorem lemma3_1_2 {A : Type*} [PartialOrder A] [BoundedOrder A] (r : A → A → Prop) :
    (SubordSI r → (SubordTop r → SubordSF r) ∧ (SubordSB r → SubordBot r)) ∧
    (SubordWO r → (SubordBot r → SubordSB r) ∧ (SubordSF r → SubordTop r)) := by
  refine ⟨fun hsi ↦ ⟨fun htop a ↦ ⟨⊤, hsi le_top htop⟩, fun hsb ↦ ?_⟩,
    fun hwo ↦ ⟨fun hbot a ↦ ⟨⊥, hwo hbot bot_le⟩, fun hsf ↦ ?_⟩⟩
  · obtain ⟨b, hb⟩ := hsb ⊥
    exact hsi bot_le hb
  · obtain ⟨b, hb⟩ := hsf ⊤
    exact hwo hb le_top

/-- On a Boolean algebra, `IsNormalSubord` coincides with `IsSubordAlg`. -/
theorem isNormalSubord_iff_isSubordAlg {A : Type*} [BooleanAlgebra A] (r : A → A → Prop) :
    IsNormalSubord r ↔ IsSubordAlg r := by
  constructor
  · rintro ⟨hDia, hBox⟩
    rcases hDia with ⟨⟨⟨⟨⟨_, _⟩, hsi⟩, hwo⟩, hor⟩, hbot⟩
    rcases hBox with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hand⟩, htop⟩
    refine ⟨⟨hbot, htop⟩, hand, hor, fun {a b c d} hab hbc hcd ↦ hwo (hsi hab hbc) hcd⟩
  · intro hr
    have hsi : SubordSI r := fun {_ _ _} hab hbc ↦ hr.s4 hab hbc le_rfl
    have hwo : SubordWO r := fun {_ _ _} hbx hxy ↦ hr.s4 le_rfl hbx hxy
    have hsb : SubordSB r := (lemma3_1_2 r).2 hwo |>.1 hr.s1.1
    have hsf : SubordSF r := (lemma3_1_2 r).1 hsi |>.1 hr.s1.2
    have hdd : SubordDD r := (lemma3_1_1_inf r).1 hr.s2
    have hud : SubordUD r := (lemma3_1_1_sup r).1 hr.s3
    have hDia : IsDiaNormal r := ⟨⟨⟨⟨⟨hdd, hsf⟩, hsi⟩, hwo⟩, hr.s3⟩, hr.s1.1⟩
    have hBox : IsBoxNormal r := ⟨⟨⟨⟨⟨hud, hsb⟩, hwo⟩, hsi⟩, hr.s2⟩, hr.s1.2⟩
    exact ⟨hDia, hBox⟩

/-- Bridge between Section 2.3's `IsStrongProximityLattice` (`(P0)–(P5)`) and Section 3.1's
proto-subordination axioms on a bounded distributive lattice `L`: a binary relation `r` forms a
strong proximity lattice iff it is a normal proto-subordination relation satisfying `(D)`, `(T)`,
`(SL1)`, and repaired `(SL2)`. -/
theorem isStrongProximityLattice_iff_proto {L : Type*} [DistribLattice L] [BoundedOrder L]
    (r : L → L → Prop) :
    IsStrongProximityLattice r ↔
      IsNormalSubord r ∧ SubordD r ∧ SubordT r ∧ SubordSL1 r ∧ SubordSL2 r := by
  constructor
  · intro hp
    have hsi : SubordSI r := fun {a b c} hab hbc ↦ by
      rw [← sup_eq_right.mpr hab] at hbc
      exact ((hp.p2 a b c).mpr hbc).1
    have hwo : SubordWO r := fun {a b c} hab hbc ↦ by
      rw [← inf_eq_left.mpr hbc] at hab
      exact ((hp.p3 a b c).mpr hab).2
    have hbot : SubordBot r := (hp.p0 ⊥).1
    have htop : SubordTop r := (hp.p0 ⊤).2
    have hor : SubordOR r := fun {a b x} ha hb ↦ (hp.p2 a b x).mp ⟨ha, hb⟩
    have hand : SubordAND r := fun {a x y} hx hy ↦ (hp.p3 a x y).mp ⟨hx, hy⟩
    have hsb : SubordSB r := (lemma3_1_2 r).2 hwo |>.1 hbot
    have hsf : SubordSF r := (lemma3_1_2 r).1 hsi |>.1 htop
    have hdd : SubordDD r := (lemma3_1_1_inf r).1 hand
    have hud : SubordUD r := (lemma3_1_1_sup r).1 hor
    exact ⟨⟨⟨⟨⟨⟨⟨hdd, hsf⟩, hsi⟩, hwo⟩, hor⟩, hbot⟩,
        ⟨⟨⟨⟨⟨hud, hsb⟩, hwo⟩, hsi⟩, hand⟩, htop⟩⟩,
      fun {a c} hac ↦ (hp.p1 a c).mpr hac,
      fun {a b c} hab hbc ↦ (hp.p1 a c).mp ⟨b, hab, hbc⟩,
      hp.p4, fun {_ _ _} h ↦ hp.p5 h⟩
  · rintro ⟨⟨hDia, hBox⟩, hD, hT, hSL1, hSL2⟩
    rcases hDia with ⟨⟨⟨⟨⟨_, _⟩, hsi⟩, hwo⟩, hor⟩, hbot⟩
    rcases hBox with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hand⟩, htop⟩
    refine
      { p0 a := ⟨hwo hbot bot_le, hsi le_top htop⟩
        p1 a c := ⟨fun ⟨_, hab, hbc⟩ ↦ hT hab hbc, fun hac ↦ hD hac⟩
        p2 x y a := ⟨fun ⟨hx, hy⟩ ↦ hor hx hy,
          fun hxy ↦ ⟨hsi le_sup_left hxy, hsi le_sup_right hxy⟩⟩
        p3 a x y := ⟨fun ⟨hx, hy⟩ ↦ hand hx hy,
          fun hxy ↦ ⟨hwo hxy inf_le_left, hwo hxy inf_le_right⟩⟩
        p4 {_ _ _} h := hSL1 h
        p5 {_ _ _} h := hSL2 h }

/-- Bridge between Section 2.3's `IsCompingentAlg` (`(S1)–(S8)`) and Section 3.1's
proto-subordination axioms on a Boolean algebra `A`. -/
theorem isCompingentAlg_iff_proto {A : Type*} [BooleanAlgebra A] (r : A → A → Prop) :
    IsCompingentAlg r ↔
      IsNormalSubord r ∧ (∀ ⦃a b : A⦄, r a b → a ≤ b) ∧ SubordS6 compl r ∧ SubordD r ∧
        (∀ ⦃a : A⦄, a ≠ ⊥ → ∃ b : A, b ≠ ⊥ ∧ r b a) := by
  refine ⟨fun hc ↦ ⟨(isNormalSubord_iff_isSubordAlg r).mpr hc.toIsSubordAlg,
      hc.s5, hc.s6, hc.s7, hc.s8⟩,
    fun ⟨hn, hs5, hs6, hs7, hs8⟩ ↦
      { toIsSubordAlg := (isNormalSubord_iff_isSubordAlg r).mp hn
        s5 := hs5
        s6 := hs6
        s7 := hs7
        s8 := hs8 }⟩

/-- Definition 3.1/3.2 (line 948): A proto-subordination model `(S, h)` for `(L, N)` has
`A ∈ Alg(L)` and an `L`-homomorphism `h : Fm → A` mapping every `(φ, ψ) ∈ N` to `h φ ≺ h ψ`. -/
def IsSubordIOModel {L : Language.{u, v}} {P : Type w} (R : SetFmlaRelation L P)
    (N : NormativeSystem L P) (A : Bundled.{max u w} L.Structure) (r : A → A → Prop)
    (h : L.Term P →[L] A) : Prop :=
  A ∈ algClass R ∧ ∀ ⦃φ ψ : L.Term P⦄, (φ, ψ) ∈ N → r (h φ) (h ψ)

end ProtoSubordination

/-! ### Section 3.2: (Proto-)precontact Algebras -/

section ProtoPrecontact

/-- `(⊥)^▷`: `¬ C ⊥ ⊤`. -/
def PrecontactBot {A : Type*} [Preorder A] [BoundedOrder A] (C : A → A → Prop) : Prop := ¬ C ⊥ ⊤

/-- `(⊤)^▷`: `¬ C ⊤ ⊥`. -/
def PrecontactTop {A : Type*} [Preorder A] [BoundedOrder A] (C : A → A → Prop) : Prop := ¬ C ⊤ ⊥

/-- `(SB)^▷`: `∀ a, ∃ b, ¬ C b a`. -/
def PrecontactSB {A : Type*} (C : A → A → Prop) : Prop := ∀ a : A, ∃ b : A, ¬ C b a

/-- `(SF)^▷`: `∀ a, ∃ b, ¬ C a b`. -/
def PrecontactSF {A : Type*} (C : A → A → Prop) : Prop := ∀ a : A, ∃ b : A, ¬ C a b

/-- `(SI)^▷`: `¬ C b c → a ≤ b → ¬ C a c`. -/
def PrecontactSI {A : Type*} [Preorder A] (C : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, ¬ C b c → a ≤ b → ¬ C a c

/-- `(WO)^▷`: `¬ C a c → b ≤ c → ¬ C a b`. -/
def PrecontactWO {A : Type*} [Preorder A] (C : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, ¬ C a c → b ≤ c → ¬ C a b

/-- `(AND)^▷`: `¬ C a b → ¬ C a c → ¬ C a (b ⊔ c)`. -/
def PrecontactAND {A : Type*} [SemilatticeSup A] (C : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, ¬ C a b → ¬ C a c → ¬ C a (b ⊔ c)

/-- `(OR)^▷`: `¬ C a c → ¬ C b c → ¬ C (a ⊔ b) c`. -/
def PrecontactOR {A : Type*} [SemilatticeSup A] (C : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, ¬ C a c → ¬ C b c → ¬ C (a ⊔ b) c

/-- `(DD)^▷`: `(C[a])^c` is upward-directed:
`¬ C a x₁ → ¬ C a x₂ → ∃ x, ¬ C a x ∧ x₁ ≤ x ∧ x₂ ≤ x`. -/
def PrecontactDD {A : Type*} [Preorder A] (C : A → A → Prop) : Prop :=
  ∀ ⦃a x₁ x₂ : A⦄, ¬ C a x₁ → ¬ C a x₂ → ∃ x : A, ¬ C a x ∧ x₁ ≤ x ∧ x₂ ≤ x

/-- `(UD)^▷`: `(C⁻¹[x])^c` is upward-directed:
`¬ C a₁ x → ¬ C a₂ x → ∃ a, ¬ C a x ∧ a₁ ≤ a ∧ a₂ ≤ a`. -/
def PrecontactUD {A : Type*} [Preorder A] (C : A → A → Prop) : Prop :=
  ∀ ⦃a₁ a₂ x : A⦄, ¬ C a₁ x → ¬ C a₂ x → ∃ a : A, ¬ C a x ∧ a₁ ≤ a ∧ a₂ ≤ a

/-- `▷`-defined: `(DD)^▷ ∧ (SF)^▷`. -/
def IsRTrDefined {A : Type*} [Preorder A] (C : A → A → Prop) : Prop :=
  PrecontactDD C ∧ PrecontactSF C

/-- `▶`-defined: `(UD)^▷ ∧ (SB)^▷`. -/
def IsBTrDefined {A : Type*} [Preorder A] (C : A → A → Prop) : Prop :=
  PrecontactUD C ∧ PrecontactSB C

/-- Defined proto-precontact algebra. -/
def IsDefinedPrecontact {A : Type*} [Preorder A] (C : A → A → Prop) : Prop :=
  IsRTrDefined C ∧ IsBTrDefined C

/-- `▷`-preantitone: `▷`-defined + `(SI)^▷`. -/
def IsRTrPreantitone {A : Type*} [Preorder A] (C : A → A → Prop) : Prop :=
  IsRTrDefined C ∧ PrecontactSI C

/-- `▶`-preantitone: `▶`-defined + `(WO)^▷`. -/
def IsBTrPreantitone {A : Type*} [Preorder A] (C : A → A → Prop) : Prop :=
  IsBTrDefined C ∧ PrecontactWO C

/-- `▷`-antitone: `▷`-preantitone + `(WO)^▷`. -/
def IsRTrAntitone {A : Type*} [Preorder A] (C : A → A → Prop) : Prop :=
  IsRTrPreantitone C ∧ PrecontactWO C

/-- `▶`-antitone: `▶`-preantitone + `(SI)^▷`. -/
def IsBTrAntitone {A : Type*} [Preorder A] (C : A → A → Prop) : Prop :=
  IsBTrPreantitone C ∧ PrecontactSI C

/-- Antitone proto-precontact algebra. -/
def IsAntitonePrecontact {A : Type*} [Preorder A] (C : A → A → Prop) : Prop :=
  IsRTrAntitone C ∧ IsBTrAntitone C

/-- `▷`-regular: `▷`-antitone + `(OR)^▷`. -/
def IsRTrRegular {A : Type*} [SemilatticeSup A] (C : A → A → Prop) : Prop :=
  IsRTrAntitone C ∧ PrecontactOR C

/-- `▶`-regular: `▶`-antitone + `(AND)^▷`. -/
def IsBTrRegular {A : Type*} [SemilatticeSup A] (C : A → A → Prop) : Prop :=
  IsBTrAntitone C ∧ PrecontactAND C

/-- Regular proto-precontact algebra. -/
def IsRegularPrecontact {A : Type*} [SemilatticeSup A] (C : A → A → Prop) : Prop :=
  IsRTrRegular C ∧ IsBTrRegular C

/-- `▷`-normal: `▷`-regular + `(⊥)^▷`. -/
def IsRTrNormal {A : Type*} [SemilatticeSup A] [BoundedOrder A]
    (C : A → A → Prop) : Prop :=
  IsRTrRegular C ∧ PrecontactBot C

/-- `▶`-normal: `▶`-regular + `(⊤)^▷`. -/
def IsBTrNormal {A : Type*} [SemilatticeSup A] [BoundedOrder A]
    (C : A → A → Prop) : Prop :=
  IsBTrRegular C ∧ PrecontactTop C

/-- Normal proto-precontact algebra. -/
def IsNormalPrecontact {A : Type*} [SemilatticeSup A] [BoundedOrder A]
    (C : A → A → Prop) : Prop :=
  IsRTrNormal C ∧ IsBTrNormal C

/-- `(NS)`: `¬ C a a → a ≤ ⊥`. -/
def PrecontactNS {A : Type*} [Preorder A] [OrderBot A] (C : A → A → Prop) : Prop :=
  ∀ ⦃a : A⦄, ¬ C a a → a ≤ ⊥

/-- `(SFN)`: `∀ a, ∃ b, ¬ C a b ∧ ⊤ ≤ a ⊔ b`. -/
def PrecontactSFN {A : Type*} [SemilatticeSup A] [OrderTop A] (C : A → A → Prop) : Prop :=
  ∀ a : A, ∃ b : A, ¬ C a b ∧ ⊤ ≤ a ⊔ b

/-- `(ALT)^▷`: `¬ C a b → ∃ c d, ⊤ ≤ c ⊔ d ∧ ¬ C a c ∧ ¬ C b d`. -/
def PrecontactALTRight {A : Type*} [SemilatticeSup A] [OrderTop A] (C : A → A → Prop) : Prop :=
  ∀ ⦃a b : A⦄, ¬ C a b → ∃ c d : A, ⊤ ≤ c ⊔ d ∧ ¬ C a c ∧ ¬ C b d

/-- `(ALT)^▶`: `¬ C b a → ∃ c d, ⊤ ≤ c ⊔ d ∧ ¬ C c a ∧ ¬ C d b`. -/
def PrecontactALTLeft {A : Type*} [SemilatticeSup A] [OrderTop A] (C : A → A → Prop) : Prop :=
  ∀ ⦃a b : A⦄, ¬ C b a → ∃ c d : A, ⊤ ≤ c ⊔ d ∧ ¬ C c a ∧ ¬ C d b

/-- `(CMO)`: `¬ C a b → ¬ C a c → ¬ C (a ⊓ c) b`. -/
def PrecontactCMO {A : Type*} [SemilatticeInf A] (C : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, ¬ C a b → ¬ C a c → ¬ C (a ⊓ c) b

/-- `(∨∧)`: `¬ C (a ⊔ y) x → ¬ C a (x ⊓ y) → ¬ C (a ⊓ x) y`. -/
def PrecontactJoinMeet {A : Type*} [Lattice A] (C : A → A → Prop) : Prop :=
  ∀ ⦃a x y : A⦄, ¬ C (a ⊔ y) x → ¬ C a (x ⊓ y) → ¬ C (a ⊓ x) y

/-- Lemma 3.2 (first unnumbered lemma, line 1028): `(OR)^▷/(UD)^▷` and `(AND)^▷/(DD)^▷`. -/
theorem lemma3_2_1 {A : Type*} [SemilatticeSup A] (C : A → A → Prop) :
    (PrecontactOR C → PrecontactUD C) ∧
    (PrecontactAND C → PrecontactDD C) ∧
    (PrecontactSI C → (PrecontactUD C ↔ PrecontactOR C)) ∧
    (PrecontactWO C → (PrecontactDD C ↔ PrecontactAND C)) := by
  refine ⟨fun hor a₁ a₂ x h1 h2 ↦ ⟨a₁ ⊔ a₂, hor h1 h2, le_sup_left, le_sup_right⟩,
    fun hand a x₁ x₂ h1 h2 ↦ ⟨x₁ ⊔ x₂, hand h1 h2, le_sup_left, le_sup_right⟩,
    fun hsi ↦ ⟨fun hud a b c ha hb ↦ ?_,
      fun hor a₁ a₂ x h1 h2 ↦ ⟨a₁ ⊔ a₂, hor h1 h2, le_sup_left, le_sup_right⟩⟩,
    fun hwo ↦ ⟨fun hdd a b c hb hc ↦ ?_,
      fun hand a x₁ x₂ h1 h2 ↦ ⟨x₁ ⊔ x₂, hand h1 h2, le_sup_left, le_sup_right⟩⟩⟩
  · obtain ⟨d, hdc, had, hbd⟩ := hud ha hb
    exact hsi hdc (sup_le had hbd)
  · obtain ⟨d, had, hbd, hcd⟩ := hdd hb hc
    exact hwo had (sup_le hbd hcd)

/-- Lemma 3.2 (second unnumbered lemma, line 1041): `(⊥)^▷, (⊤)^▷, (SB)^▷, (SF)^▷` under
`(SI)^▷` and `(WO)^▷`. -/
theorem lemma3_2_2 {A : Type*} [PartialOrder A] [BoundedOrder A] (C : A → A → Prop) :
    (PrecontactSI C → (PrecontactTop C → PrecontactSF C) ∧
      (PrecontactSB C → PrecontactBot C)) ∧
    (PrecontactWO C → (PrecontactBot C → PrecontactSB C) ∧
      (PrecontactSF C → PrecontactTop C)) := by
  refine ⟨fun hsi ↦ ⟨fun htop a ↦ ⟨⊥, hsi htop le_top⟩, fun hsb ↦ ?_⟩,
    fun hwo ↦ ⟨fun hbot a ↦ ⟨⊥, hwo hbot le_top⟩, fun hsf ↦ ?_⟩⟩
  · obtain ⟨b, hb⟩ := hsb ⊤
    exact hsi hb bot_le
  · obtain ⟨b, hb⟩ := hsf ⊤
    exact hwo hb bot_le

end ProtoPrecontact

/-! ### Section 3.3: Dual (Proto-)precontact Algebras -/

section DualProtoPrecontact

/-- `(⊥)^◁`: `¬ D ⊤ ⊥`. -/
def DualPrecontactBot {A : Type*} [Preorder A] [BoundedOrder A] (D : A → A → Prop) : Prop :=
  ¬ D ⊤ ⊥

/-- `(⊤)^◁`: `¬ D ⊥ ⊤`. -/
def DualPrecontactTop {A : Type*} [Preorder A] [BoundedOrder A] (D : A → A → Prop) : Prop :=
  ¬ D ⊥ ⊤

/-- `(SB)^◁`: `∀ a, ∃ b, ¬ D b a`. -/
def DualPrecontactSB {A : Type*} (D : A → A → Prop) : Prop := ∀ a : A, ∃ b : A, ¬ D b a

/-- `(SF)^◁`: `∀ a, ∃ b, ¬ D a b`. -/
def DualPrecontactSF {A : Type*} (D : A → A → Prop) : Prop := ∀ a : A, ∃ b : A, ¬ D a b

/-- `(SI)^◁`: `a ≤ b → ¬ D a c → ¬ D b c`. -/
def DualPrecontactSI {A : Type*} [Preorder A] (D : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, a ≤ b → ¬ D a c → ¬ D b c

/-- `(WO)^◁`: `¬ D a c → c ≤ b → ¬ D a b`. -/
def DualPrecontactWO {A : Type*} [Preorder A] (D : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, ¬ D a c → c ≤ b → ¬ D a b

/-- `(AND)^◁`: `¬ D a b → ¬ D a c → ¬ D a (b ⊓ c)`. -/
def DualPrecontactAND {A : Type*} [SemilatticeInf A] (D : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, ¬ D a b → ¬ D a c → ¬ D a (b ⊓ c)

/-- `(OR)^◁`: `¬ D a c → ¬ D b c → ¬ D (a ⊓ b) c`. -/
def DualPrecontactOR {A : Type*} [SemilatticeInf A] (D : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, ¬ D a c → ¬ D b c → ¬ D (a ⊓ b) c

/-- `(DD)^◁`: `(D[a])^c` is downward-directed. -/
def DualPrecontactDD {A : Type*} [Preorder A] (D : A → A → Prop) : Prop :=
  ∀ ⦃a x₁ x₂ : A⦄, ¬ D a x₁ → ¬ D a x₂ → ∃ x : A, x ≤ x₁ ∧ x ≤ x₂ ∧ ¬ D a x

/-- `(UD)^◁`: `(D⁻¹[x])^c` is downward-directed. -/
def DualPrecontactUD {A : Type*} [Preorder A] (D : A → A → Prop) : Prop :=
  ∀ ⦃a₁ a₂ x : A⦄, ¬ D a₁ x → ¬ D a₂ x → ∃ a : A, a ≤ a₁ ∧ a ≤ a₂ ∧ ¬ D a x

/-- `◁`-defined: `(DD)^◁ ∧ (SF)^◁`. -/
def IsLTrDefined {A : Type*} [Preorder A] (D : A → A → Prop) : Prop :=
  DualPrecontactDD D ∧ DualPrecontactSF D

/-- `◀`-defined: `(UD)^◁ ∧ (SB)^◁`. -/
def IsBLTrDefined {A : Type*} [Preorder A] (D : A → A → Prop) : Prop :=
  DualPrecontactUD D ∧ DualPrecontactSB D

/-- Defined dual proto-precontact algebra. -/
def IsDefinedDualPrecontact {A : Type*} [Preorder A] (D : A → A → Prop) : Prop :=
  IsLTrDefined D ∧ IsBLTrDefined D

/-- `◁`-preantitone: `◁`-defined + `(SI)^◁`. -/
def IsLTrPreantitone {A : Type*} [Preorder A] (D : A → A → Prop) : Prop :=
  IsLTrDefined D ∧ DualPrecontactSI D

/-- `◀`-preantitone: `◀`-defined + `(WO)^◁`. -/
def IsBLTrPreantitone {A : Type*} [Preorder A] (D : A → A → Prop) : Prop :=
  IsBLTrDefined D ∧ DualPrecontactWO D

/-- `◁`-antitone: `◁`-preantitone + `(WO)^◁`. -/
def IsLTrAntitone {A : Type*} [Preorder A] (D : A → A → Prop) : Prop :=
  IsLTrPreantitone D ∧ DualPrecontactWO D

/-- `◀`-antitone: `◀`-preantitone + `(SI)^◁`. -/
def IsBLTrAntitone {A : Type*} [Preorder A] (D : A → A → Prop) : Prop :=
  IsBLTrPreantitone D ∧ DualPrecontactSI D

/-- Antitone dual proto-precontact algebra. -/
def IsAntitoneDualPrecontact {A : Type*} [Preorder A] (D : A → A → Prop) : Prop :=
  IsLTrAntitone D ∧ IsBLTrAntitone D

/-- `◁`-regular: `◁`-antitone + `(OR)^◁`. -/
def IsLTrRegular {A : Type*} [SemilatticeInf A] (D : A → A → Prop) : Prop :=
  IsLTrAntitone D ∧ DualPrecontactOR D

/-- `◀`-regular: `◀`-antitone + `(AND)^◁`. -/
def IsBLTrRegular {A : Type*} [SemilatticeInf A] (D : A → A → Prop) : Prop :=
  IsBLTrAntitone D ∧ DualPrecontactAND D

/-- Regular dual proto-precontact algebra. -/
def IsRegularDualPrecontact {A : Type*} [SemilatticeInf A] (D : A → A → Prop) : Prop :=
  IsLTrRegular D ∧ IsBLTrRegular D

/-- `◁`-normal: `◁`-regular + `(⊥)^◁`. -/
def IsLTrNormal {A : Type*} [SemilatticeInf A] [BoundedOrder A] (D : A → A → Prop) : Prop :=
  IsLTrRegular D ∧ DualPrecontactBot D

/-- `◀`-normal: `◀`-regular + `(⊤)^◁`. -/
def IsBLTrNormal {A : Type*} [SemilatticeInf A] [BoundedOrder A] (D : A → A → Prop) : Prop :=
  IsBLTrRegular D ∧ DualPrecontactTop D

/-- Normal dual proto-precontact algebra. -/
def IsNormalDualPrecontact {A : Type*} [SemilatticeInf A] [BoundedOrder A]
    (D : A → A → Prop) : Prop :=
  IsLTrNormal D ∧ IsBLTrNormal D

/-- `(SR)`: `¬ D a a → ⊤ ≤ a`. -/
def DualPrecontactSR {A : Type*} [Preorder A] [OrderTop A] (D : A → A → Prop) : Prop :=
  ∀ ⦃a : A⦄, ¬ D a a → ⊤ ≤ a

/-- `(SFN)^◁`: `∀ a, ∃ b, ¬ D a b ∧ a ⊓ b ≤ ⊥`. -/
def DualPrecontactSFN {A : Type*} [SemilatticeInf A] [OrderBot A] (D : A → A → Prop) : Prop :=
  ∀ a : A, ∃ b : A, ¬ D a b ∧ a ⊓ b ≤ ⊥

/-- `(CMO)^◁`: `¬ D a b → ¬ D a c → ¬ D (a ⊔ b) c`. -/
def DualPrecontactCMO {A : Type*} [SemilatticeSup A] (D : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, ¬ D a b → ¬ D a c → ¬ D (a ⊔ b) c

/-- `(CT)^◁`: `¬ D a b → r (coimp b a) c → ¬ D a c`. -/
def DualPrecontactCT {A : Type*} (coimp : A → A → A) (r D : A → A → Prop) : Prop :=
  ∀ ⦃a b c : A⦄, ¬ D a b → r (coimp b a) c → ¬ D a c

/-- Order-dual `(ALT)^◁` (repaired explicit definition for Prop 5.3.4(i)):
`¬ D a b → ∃ c d, c ⊓ d ≤ ⊥ ∧ ¬ D a c ∧ ¬ D b d`. -/
def DualPrecontactALTRight {A : Type*} [SemilatticeInf A] [OrderBot A]
    (D : A → A → Prop) : Prop :=
  ∀ ⦃a b : A⦄, ¬ D a b → ∃ c d : A, c ⊓ d ≤ ⊥ ∧ ¬ D a c ∧ ¬ D b d

/-- Order-dual `(ALT)^◀` (repaired explicit definition for Prop 5.3.4(ii)):
`¬ D b a → ∃ c d, c ⊓ d ≤ ⊥ ∧ ¬ D c a ∧ ¬ D d b`. -/
def DualPrecontactALTLeft {A : Type*} [SemilatticeInf A] [OrderBot A]
    (D : A → A → Prop) : Prop :=
  ∀ ⦃a b : A⦄, ¬ D b a → ∃ c d : A, c ⊓ d ≤ ⊥ ∧ ¬ D c a ∧ ¬ D d b

/-- Lemma 3.3 (first unnumbered lemma, line 1142): `(OR)^◁/(UD)^◁` and `(AND)^◁/(DD)^◁`. -/
theorem lemma3_3_1 {A : Type*} [SemilatticeInf A] (D : A → A → Prop) :
    (DualPrecontactOR D → DualPrecontactUD D) ∧
    (DualPrecontactAND D → DualPrecontactDD D) ∧
    (DualPrecontactSI D → (DualPrecontactUD D ↔ DualPrecontactOR D)) ∧
    (DualPrecontactWO D → (DualPrecontactDD D ↔ DualPrecontactAND D)) := by
  refine ⟨fun hor a₁ a₂ x h1 h2 ↦ ⟨a₁ ⊓ a₂, inf_le_left, inf_le_right, hor h1 h2⟩,
    fun hand a x₁ x₂ h1 h2 ↦ ⟨x₁ ⊓ x₂, inf_le_left, inf_le_right, hand h1 h2⟩,
    fun hsi ↦ ⟨fun hud a b c ha hb ↦ ?_,
      fun hor a₁ a₂ x h1 h2 ↦ ⟨a₁ ⊓ a₂, inf_le_left, inf_le_right, hor h1 h2⟩⟩,
    fun hwo ↦ ⟨fun hdd a b c hb hc ↦ ?_,
      fun hand a x₁ x₂ h1 h2 ↦ ⟨x₁ ⊓ x₂, inf_le_left, inf_le_right, hand h1 h2⟩⟩⟩
  · obtain ⟨d, hda, hdb, hdc⟩ := hud ha hb
    exact hsi (le_inf hda hdb) hdc
  · obtain ⟨d, hdb, hdc, had⟩ := hdd hb hc
    exact hwo had (le_inf hdb hdc)

/-- Lemma 3.3 (second unnumbered lemma, line 1154): `(⊥)^◁, (⊤)^◁, (SB)^◁, (SF)^◁` under
`(SI)^◁` and `(WO)^◁`. -/
theorem lemma3_3_2 {A : Type*} [PartialOrder A] [BoundedOrder A] (D : A → A → Prop) :
    (DualPrecontactSI D → (DualPrecontactTop D → DualPrecontactSF D) ∧
      (DualPrecontactSB D → DualPrecontactBot D)) ∧
    (DualPrecontactWO D → (DualPrecontactBot D → DualPrecontactSB D) ∧
      (DualPrecontactSF D → DualPrecontactTop D)) := by
  refine ⟨fun hsi ↦ ⟨fun htop a ↦ ⟨⊤, hsi bot_le htop⟩, fun hsb ↦ ?_⟩,
    fun hwo ↦ ⟨fun hbot a ↦ ⟨⊤, hwo hbot bot_le⟩, fun hsf ↦ ?_⟩⟩
  · obtain ⟨b, hb⟩ := hsb ⊥
    exact hsi le_top hb
  · obtain ⟨b, hb⟩ := hsf ⊥
    exact hwo hb le_top

end DualProtoPrecontact

/-! ### Section 3.4: Algebraizing Negative and Dual Negative Permission Systems -/

section AlgebraizedPermissions

variable {L : Language.{u, v}} {P : Type w}

/-- Specialization preorder `a ≤ b ↔ ∀ F ∈ Fi_L(A), a ∈ F → b ∈ F` on an `L`-algebra `A`. -/
def algLe (R : SetFmlaRelation L P) (A : Type*) [L.Structure A] (a b : A) : Prop :=
  ∀ F ∈ lFilters R A, a ∈ F → b ∈ F

/-- `algLe R A` is a preorder on any `L`-algebra `A`. -/
@[instance_reducible]
def algPreorder (R : SetFmlaRelation L P) (A : Type*) [L.Structure A] : Preorder A where
  le := algLe R A
  le_refl _ _ _ h := h
  le_trans _ _ _ h1 h2 F hF ha := h2 F hF (h1 F hF ha)

/-- When `A ∈ Alg(L)`, `algLe R A` is a partial order. -/
@[instance_reducible]
def algPartialOrder (R : SetFmlaRelation L P) {A : Bundled.{max u w} L.Structure}
    (hA : A ∈ algClass R) : PartialOrder A where
  le := algLe R A
  le_refl _ _ _ h := h
  le_trans _ _ _ h1 h2 F hF ha := h2 F hF (h1 F hF ha)
  le_antisymm a b hab hba := hA a b fun F hF ↦ ⟨hab F hF, hba F hF⟩

/-- Every principal `algLe`-upset `↑c` is an `R`-filter on `A`. -/
theorem principal_algLe_mem_lFilters (R : SetFmlaRelation L P) (A : Type*) [L.Structure A]
    (c : A) : {x : A | algLe R A c x} ∈ lFilters R A := by
  intro Γ φ h hΓ hsub F hF hc
  exact hF h hΓ fun _ ⟨γ, hγ, heq⟩ ↦ heq ▸ hsub ⟨γ, hγ, rfl⟩ F hF hc

/-- The `R`-filter `F(X)` generated by a subset `X ⊆ A`. -/
def genLFilter (R : SetFmlaRelation L P) (A : Type*) [L.Structure A] (X : Set A) : Set A :=
  ⋂₀ {F ∈ lFilters R A | X ⊆ F}

/-- `genLFilter R A X` is always an `R`-filter on `A`. -/
theorem genLFilter_mem_lFilters (R : SetFmlaRelation L P) (A : Type*) [L.Structure A]
    (X : Set A) : genLFilter R A X ∈ lFilters R A :=
  isClosureSystem_lFilters R A _ fun _ h ↦ h.1

/-- `genLFilter R A {a, b} = univ` iff every `R`-filter containing `a` and `b` equals `univ`. -/
theorem genLFilter_pair_eq_univ_iff (R : SetFmlaRelation L P) (A : Type*) [L.Structure A]
    (a b : A) :
    genLFilter R A {a, b} = Set.univ ↔
      ∀ F ∈ lFilters R A, a ∈ F → b ∈ F → F = Set.univ := by
  constructor
  · intro h F hF ha hb
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hx : x ∈ genLFilter R A {a, b} := h ▸ Set.mem_univ x
    exact hx F ⟨hF, fun y hy ↦ by rcases hy with rfl | rfl <;> assumption⟩
  · intro h
    refine Set.eq_univ_iff_forall.mpr fun x F hFsub ↦ ?_
    have hF := h F hFsub.1 (hFsub.2 (Set.mem_insert _ _))
      (hFsub.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact hF ▸ Set.mem_univ x

/-- Definition 3.2 (`def:compatible P`, line 1185): compatible precontact `C_≺` and dual
precontact `D_≺` on an `Alg(L)`-based proto-subordination algebra `(A, ≺)`. -/
def compatPrecontact (R : SetFmlaRelation L P) (A : Type*) [L.Structure A] (r : A → A → Prop)
    (a b : A) : Prop :=
  ∀ c : A, r a c → genLFilter R A {b, c} ≠ Set.univ

/-- Compatible dual precontact `D_≺`: `∃ c, ¬ c ≺ b ∧ F(a, c) = A`. -/
def compatDualPrecontact (R : SetFmlaRelation L P) (A : Type*) [L.Structure A]
    (r : A → A → Prop) (a b : A) : Prop :=
  ∃ c : A, ¬ r c b ∧ genLFilter R A {a, c} = Set.univ

/-- Helper: in any `A ∈ Alg(L)` when `L` has `∧_P`, `⊥_P`, `¬_A`, `¬_S`, we have `F(a, ¬a) = A`
and `F(a, b) = A → b ≤ ¬a`. -/
private lemma alg_neg_filter_facts [Nontrivial P] {R : SetFmlaRelation L P}
    [IsConsequenceRelation R] {botT : L.Term Empty} {andT : L.Term (Fin 2)} {negT : L.Term Unit}
    (hand : HasConjProp R andT) (hbot : HasBotProp R botT)
    (habs : HasAbsurdNeg R negT) (hstrong : HasStrongNeg R negT)
    {A : Bundled.{max u w} L.Structure} (hA : A ∈ algClass R) :
    let negOp : A → A := fun x ↦ negT.realize (fun _ ↦ x)
    (∀ a : A, genLFilter R A {a, negOp a} = Set.univ) ∧
    (∀ a b : A, genLFilter R A {a, b} = Set.univ → algLe R A b (negOp a)) := by
  classical
  intro negOp
  let andOp : A → A → A := fun x y ↦ andT.realize ![x, y]
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  have hneg_eval : ∀ (v : P → A) (t : L.Term P),
      Term.evalHom v (negT.applyUnary t) = negOp (Term.evalHom v t) := fun v t ↦ by
    simp only [Term.evalHom_apply, Term.applyUnary_def, Term.realize_subst]
    rfl
  have hand_eval : ∀ (v : P → A) (s t : L.Term P),
      Term.evalHom v (andT.applyBin s t) = andOp (Term.evalHom v s) (Term.evalHom v t) :=
    fun v s t ↦ by
      simp only [Term.evalHom_apply, Term.applyBin_def, Term.realize_subst]
      congr 1; ext i; fin_cases i <;> rfl
  have hbot_eval : ∀ (v : P → A),
      Term.evalHom v (applyNullary botT) = botT.realize Empty.elim := fun v ↦ by
    simp only [Term.evalHom_apply, realize_applyNullary]
  let botA : A := botT.realize Empty.elim
  have hbot_le : ∀ x : A, algLe R A botA x := fun x F hF hb ↦ by
    let v : P → A := fun y ↦ if y = p then botA else x
    have hderiv : R {applyNullary botT} (Term.var q) := by
      change Term.var q ∈ cn R {applyNullary botT}
      rw [hbot]; exact Set.mem_univ _
    have him : Term.evalHom v '' {applyNullary botT} ⊆ F := by
      rintro _ ⟨u, hu, rfl⟩
      rcases Set.mem_singleton_iff.mp hu with rfl
      simpa only [hbot_eval] using hb
    have hmem := hF (Term.evalHom v) hderiv him
    simpa only [Term.evalHom_apply, Term.realize_var, v,
      ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm] using hmem
  have hand_le : ∀ x y : A, algLe R A (andOp x y) x ∧ algLe R A (andOp x y) y := fun x y ↦ by
    have h1 : R {andT.applyBin (Term.var p) (Term.var q)} (Term.var p) := by
      change Term.var p ∈ cn R {andT.applyBin (Term.var p) (Term.var q)}
      rw [hand]; exact subset_cn R _ (Set.mem_insert _ _)
    have h2 : R {andT.applyBin (Term.var p) (Term.var q)} (Term.var q) := by
      change Term.var q ∈ cn R {andT.applyBin (Term.var p) (Term.var q)}
      rw [hand]; exact subset_cn R _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    let v : P → A := fun z ↦ if z = p then x else y
    have hv_p : Term.evalHom v (Term.var p : L.Term P) = x := by
      simp only [Term.evalHom_apply, Term.realize_var, v, ↓reduceIte]
    have hv_q : Term.evalHom v (Term.var q : L.Term P) = y := by
      simp only [Term.evalHom_apply, Term.realize_var, v,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm]
    refine ⟨fun F hF hxy ↦ ?_, fun F hF hxy ↦ ?_⟩
    · have him : Term.evalHom v '' {andT.applyBin (Term.var p) (Term.var q)} ⊆ F := by
        rintro _ ⟨u, hu, rfl⟩
        rcases Set.mem_singleton_iff.mp hu with rfl
        rw [hand_eval, hv_p, hv_q]; exact hxy
      simpa only [hv_p] using hF (Term.evalHom v) h1 him
    · have him : Term.evalHom v '' {andT.applyBin (Term.var p) (Term.var q)} ⊆ F := by
        rintro _ ⟨u, hu, rfl⟩
        rcases Set.mem_singleton_iff.mp hu with rfl
        rw [hand_eval, hv_p, hv_q]; exact hxy
      simpa only [hv_q] using hF (Term.evalHom v) h2 him
  have hand_pair : ∀ x y : A, ∀ F ∈ lFilters R A, x ∈ F → y ∈ F → andOp x y ∈ F := by
    intro x y F hF hx hy
    have hderiv : R {Term.var p, Term.var q} (andT.applyBin (Term.var p) (Term.var q)) := by
      change andT.applyBin (Term.var p) (Term.var q) ∈ cn R {Term.var p, Term.var q}
      rw [← hand]; exact subset_cn R _ (Set.mem_singleton _)
    let v : P → A := fun z ↦ if z = p then x else y
    have hv_p : Term.evalHom v (Term.var p : L.Term P) = x := by
      simp only [Term.evalHom_apply, Term.realize_var, v, ↓reduceIte]
    have hv_q : Term.evalHom v (Term.var q : L.Term P) = y := by
      simp only [Term.evalHom_apply, Term.realize_var, v,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm]
    have him : Term.evalHom (L := L) v '' {Term.var p, Term.var q} ⊆ F := by
      rintro _ ⟨u, hu, rfl⟩
      rcases hu with rfl | hu
      · rwa [hv_p]
      · rcases Set.mem_singleton_iff.mp hu with rfl; rwa [hv_q]
    have hmem := hF (Term.evalHom v) hderiv him
    rwa [hand_eval, hv_p, hv_q] at hmem
  constructor
  · intro a
    refine (genLFilter_pair_eq_univ_iff R A a (negOp a)).mpr fun F hF ha hna ↦ ?_
    refine Set.eq_univ_iff_forall.mpr fun c ↦ ?_
    let v : P → A := fun z ↦ if z = p then a else c
    have hv_p : Term.evalHom v (Term.var p : L.Term P) = a := by
      simp only [Term.evalHom_apply, Term.realize_var, v, ↓reduceIte]
    have hv_q : Term.evalHom v (Term.var q : L.Term P) = c := by
      simp only [Term.evalHom_apply, Term.realize_var, v,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm]
    have hderiv : R {Term.var p, negT.applyUnary (Term.var p)} (Term.var q) := by
      change Term.var q ∈ cn R {Term.var p, negT.applyUnary (Term.var p)}
      rw [habs (Term.var p)]; exact Set.mem_univ _
    have him : Term.evalHom v '' {Term.var p, negT.applyUnary (Term.var p)} ⊆ F := by
      rintro _ ⟨u, hu, rfl⟩
      rcases hu with rfl | hu
      · rwa [hv_p]
      · rcases Set.mem_singleton_iff.mp hu with rfl
        rw [hneg_eval, hv_p]; exact hna
    simpa only [hv_q] using hF (Term.evalHom v) hderiv him
  · intro a b hab F hF hb
    have hbot_eq : andOp a b = botA := by
      let K := {x : A | algLe R A (andOp a b) x}
      have hK_filt : K ∈ lFilters R A := principal_algLe_mem_lFilters R A (andOp a b)
      have haK : a ∈ K := (hand_le a b).1
      have hbK : b ∈ K := (hand_le a b).2
      have hK_univ : K = Set.univ := (genLFilter_pair_eq_univ_iff R A a b).mp hab K hK_filt haK hbK
      have h_le_bot : algLe R A (andOp a b) botA := by
        change botA ∈ K; rw [hK_univ]; exact Set.mem_univ botA
      exact hA (andOp a b) botA fun M hM ↦ ⟨h_le_bot M hM, hbot_le (andOp a b) M hM⟩
    have htop_negbot : R {Term.var q} (negT.applyUnary (applyNullary botT)) := by
      have hsub := cn_mono R (Set.subset_insert (Term.var q) {applyNullary botT})
      rw [hbot] at hsub
      exact hstrong _ _ (Set.eq_univ_of_univ_subset hsub)
    have hneg_bot_mem : negOp botA ∈ F := by
      let v : P → A := fun _ ↦ b
      have hmem := hF (Term.evalHom v) htop_negbot (by
        rintro _ ⟨u, hu, rfl⟩; rcases Set.mem_singleton_iff.mp hu with rfl
        simpa only [Term.evalHom_apply, Term.realize_var] using hb)
      simpa only [hneg_eval, hbot_eval] using hmem
    let lhs := andT.applyBin (Term.var q)
      (negT.applyUnary (andT.applyBin (Term.var p) (Term.var q)))
    have hkey_syn : R {lhs} (negT.applyUnary (Term.var p)) := by
      have hcn : cn R {lhs, Term.var p} = Set.univ := by
        let G := cn R {lhs, Term.var p}
        have hp_mem : R {lhs, Term.var p} (Term.var p) :=
          subset_cn R _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have hconj_mem : R {lhs, Term.var p} lhs := subset_cn R _ (Set.mem_insert _ _)
        have hq_rule : R {lhs} (Term.var q) := by
          change Term.var q ∈ cn R {lhs}
          dsimp only [lhs]; rw [hand]; exact subset_cn R _ (Set.mem_insert _ _)
        have hq_mem : R {lhs, Term.var p} (Term.var q) :=
          IsConsequenceRelation.trans (R := R) hq_rule fun u hu ↦ by
            rcases Set.mem_singleton_iff.mp hu with rfl; exact hconj_mem
        have hneg_rule : R {lhs} (negT.applyUnary (andT.applyBin (Term.var p) (Term.var q))) := by
          change negT.applyUnary _ ∈ cn R {lhs}
          dsimp only [lhs]; rw [hand]
          exact subset_cn R _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have hneg_mem :
            R {lhs, Term.var p} (negT.applyUnary (andT.applyBin (Term.var p) (Term.var q))) :=
          IsConsequenceRelation.trans (R := R) hneg_rule fun u hu ↦ by
            rcases Set.mem_singleton_iff.mp hu with rfl; exact hconj_mem
        have hpq_rule : R {Term.var p, Term.var q} (andT.applyBin (Term.var p) (Term.var q)) := by
          change andT.applyBin (Term.var p) (Term.var q) ∈ cn R {Term.var p, Term.var q}
          rw [← hand]; exact subset_cn R _ (Set.mem_singleton _)
        have hpq_mem : R {lhs, Term.var p} (andT.applyBin (Term.var p) (Term.var q)) :=
          IsConsequenceRelation.trans (R := R) hpq_rule fun u hu ↦ by
            rcases hu with rfl | hu
            · exact hp_mem
            · rcases Set.mem_singleton_iff.mp hu with rfl; exact hq_mem
        have hsub : Set.univ ⊆ G := by
          rw [← habs (andT.applyBin (Term.var p) (Term.var q))]
          refine cn_subset_of_subset_cn R fun u hu ↦ ?_
          rcases hu with rfl | hu
          · exact hpq_mem
          · rcases Set.mem_singleton_iff.mp hu with rfl; exact hneg_mem
        exact Set.eq_univ_of_univ_subset hsub
      exact hstrong _ _ hcn
    let v : P → A := fun z ↦ if z = p then a else b
    have hv_p : Term.evalHom v (Term.var p : L.Term P) = a := by
      simp only [Term.evalHom_apply, Term.realize_var, v, ↓reduceIte]
    have hv_q : Term.evalHom v (Term.var q : L.Term P) = b := by
      simp only [Term.evalHom_apply, Term.realize_var, v,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm]
    have hconj_mem : andOp b (negOp (andOp a b)) ∈ F := by
      rw [hbot_eq]
      exact hand_pair b (negOp botA) F hF hb hneg_bot_mem
    have him : Term.evalHom v '' {lhs} ⊆ F := by
      rintro _ ⟨u, hu, rfl⟩
      rcases Set.mem_singleton_iff.mp hu with rfl
      dsimp only [lhs]
      rw [hand_eval, hv_q, hneg_eval, hand_eval, hv_p, hv_q]
      exact hconj_mem
    have hmem := hF (Term.evalHom v) hkey_syn him
    rwa [hneg_eval, hv_p] at hmem

/-- Proposition 3.4 (`prop: projection negative and dual negative`, line 1195): On any
`Alg(L)`-based proto-subordination algebra `(A, ≺)` for a logic with `∧_P`, `⊥_P`, `¬_A`, `¬_S`:
1. If `≺` satisfies `(WO)` wrt `algLe R A`, then `C_≺ a b ↔ ¬ r a (¬ b)`.
2. If `≺` satisfies `(SI)` wrt `algLe R A`, then `D_≺ a b ↔ ¬ r (¬ a) b`. -/
theorem prop_3_4 [Nontrivial P] {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    {botT : L.Term Empty} {andT : L.Term (Fin 2)} {negT : L.Term Unit}
    (hand : HasConjProp R andT) (hbot : HasBotProp R botT)
    (habs : HasAbsurdNeg R negT) (hstrong : HasStrongNeg R negT)
    {A : Bundled.{max u w} L.Structure} (hA : A ∈ algClass R) (r : A → A → Prop) :
    let _ := algPartialOrder R hA
    let negOp : A → A := fun x ↦ negT.realize (fun _ ↦ x)
    (SubordWO r → ∀ a b : A, compatPrecontact R A r a b ↔ ¬ r a (negOp b)) ∧
    (SubordSI r → ∀ a b : A, compatDualPrecontact R A r a b ↔ ¬ r (negOp a) b) := by
  intro _ negOp
  obtain ⟨habs_alg, hstrong_alg⟩ := alg_neg_filter_facts hand hbot habs hstrong hA
  refine ⟨fun hwo a b ↦ ⟨fun hc hr ↦ hc (negOp b) hr (habs_alg b), fun hnr c hrc hgen ↦ ?_⟩,
    fun hsi a b ↦ ⟨fun ⟨c, hnc, hgen⟩ hr ↦ ?_, fun hnr ↦ ⟨negOp a, hnr, habs_alg a⟩⟩⟩
  · exact hnr (hwo hrc (hstrong_alg b c hgen))
  · exact hnc (hsi (hstrong_alg a c hgen) hr)

/-- Corollary 3.5 (repaired with involutive De Morgan negation on `A`, e.g. Boolean algebras):
for all 10 properties `(⊤), (⊥), (SB), (SF), (SI), (WO), (DD), (UD), (AND), (OR)`, `S ⊨ (X)` iff
`S_▷ ⊨ (X)^▷` iff `S_◁ ⊨ (X)^◁`. (See `LogicErrataCounterexamples.lean` showing
`(AND) ↔ (AND)^▷` and `(OR) ↔ (OR)^◁` fail for non-involutive logics satisfying all hypotheses of
Proposition 3.4.) -/
theorem cor_3_5_invol {A : Type*} [Lattice A] [BoundedOrder A] (neg : A → A)
    (hanti : Antitone neg) (hinvol : Function.Involutive neg)
    (hsup : ∀ a b : A, neg (a ⊔ b) = neg a ⊓ neg b)
    (hinf : ∀ a b : A, neg (a ⊓ b) = neg a ⊔ neg b)
    (htop : neg ⊤ = ⊥) (hbot : neg ⊥ = ⊤) (r : A → A → Prop) :
    let C : A → A → Prop := fun a b ↦ ¬ r a (neg b)
    let D : A → A → Prop := fun a b ↦ ¬ r (neg a) b
    (SubordTop r ↔ PrecontactTop C) ∧ (SubordTop r ↔ DualPrecontactTop D) ∧
    (SubordBot r ↔ PrecontactBot C) ∧ (SubordBot r ↔ DualPrecontactBot D) ∧
    (SubordSB r ↔ PrecontactSB C) ∧ (SubordSB r ↔ DualPrecontactSB D) ∧
    (SubordSF r ↔ PrecontactSF C) ∧ (SubordSF r ↔ DualPrecontactSF D) ∧
    (SubordSI r ↔ PrecontactSI C) ∧ (SubordSI r ↔ DualPrecontactSI D) ∧
    (SubordWO r ↔ PrecontactWO C) ∧ (SubordWO r ↔ DualPrecontactWO D) ∧
    (SubordDD r ↔ PrecontactDD C) ∧ (SubordDD r ↔ DualPrecontactDD D) ∧
    (SubordUD r ↔ PrecontactUD C) ∧ (SubordUD r ↔ DualPrecontactUD D) ∧
    (SubordAND r ↔ PrecontactAND C) ∧ (SubordAND r ↔ DualPrecontactAND D) ∧
    (SubordOR r ↔ PrecontactOR C) ∧ (SubordOR r ↔ DualPrecontactOR D) := by
  intro C D
  have hle_iff : ∀ x y : A, x ≤ y ↔ neg y ≤ neg x := fun x y ↦
    ⟨fun h ↦ hanti h, fun h ↦ by simpa only [hinvol x, hinvol y] using hanti h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [SubordTop, PrecontactTop, C, hbot]
  · simp [SubordTop, DualPrecontactTop, D, hbot]
  · simp [SubordBot, PrecontactBot, C, htop]
  · simp [SubordBot, DualPrecontactBot, D, htop]
  · simp only [SubordSB, PrecontactSB, C, not_not]
    exact ⟨fun h a ↦ h (neg a), fun h a ↦ by simpa only [hinvol a] using h (neg a)⟩
  · simp only [SubordSB, DualPrecontactSB, D, not_not]
    exact ⟨fun h a ↦ let ⟨b, hb⟩ := h a; ⟨neg b, by simpa only [hinvol b] using hb⟩,
      fun h a ↦ let ⟨b, hb⟩ := h a; ⟨neg b, hb⟩⟩
  · simp only [SubordSF, PrecontactSF, C, not_not]
    exact ⟨fun h a ↦ let ⟨b, hb⟩ := h a; ⟨neg b, by simpa only [hinvol b] using hb⟩,
      fun h a ↦ let ⟨b, hb⟩ := h a; ⟨neg b, hb⟩⟩
  · simp only [SubordSF, DualPrecontactSF, D, not_not]
    exact ⟨fun h a ↦ h (neg a), fun h a ↦ by simpa only [hinvol a] using h (neg a)⟩
  · simp only [SubordSI, PrecontactSI, C, not_not]
    refine ⟨fun h a b c hbc hab ↦ h hab hbc, fun h a b x hab hbx ↦ ?_⟩
    have hbx' : r b (neg (neg x)) := by simpa only [hinvol x] using hbx
    simpa only [hinvol x] using h hbx' hab
  · simp only [SubordSI, DualPrecontactSI, D, not_not]
    refine ⟨fun h a b c hab hna ↦ h (hanti hab) hna, fun h a b x hab hbx ↦ ?_⟩
    have hna : r (neg (neg b)) x := by simpa only [hinvol b] using hbx
    simpa only [hinvol a] using h ((hle_iff _ _).mp hab) hna
  · simp only [SubordWO, PrecontactWO, C, not_not]
    refine ⟨fun h a b c hnc hbc ↦ h hnc (hanti hbc), fun h b x y hbx hxy ↦ ?_⟩
    have hnc : r b (neg (neg x)) := by simpa only [hinvol x] using hbx
    simpa only [hinvol y] using h hnc ((hle_iff _ _).mp hxy)
  · simp only [SubordWO, DualPrecontactWO, D, not_not]
    refine ⟨fun h a b c hnc hcb ↦ h hnc hcb, fun h b x y hbx hxy ↦ ?_⟩
    have hbx' : r (neg (neg b)) x := by simpa only [hinvol b] using hbx
    simpa only [hinvol b] using h hbx' hxy
  · simp only [SubordDD, PrecontactDD, C, not_not]
    refine ⟨fun h a x₁ x₂ h1 h2 ↦ ?_, fun h a x₁ x₂ h1 h2 ↦ ?_⟩
    · obtain ⟨y, hry, hy1, hy2⟩ := h h1 h2
      refine ⟨neg y, by simpa only [hinvol y] using hry, ?_, ?_⟩
      · exact (hle_iff x₁ (neg y)).mpr (by simpa only [hinvol y] using hy1)
      · exact (hle_iff x₂ (neg y)).mpr (by simpa only [hinvol y] using hy2)
    · have h1' : r a (neg (neg x₁)) := by simpa only [hinvol x₁] using h1
      have h2' : r a (neg (neg x₂)) := by simpa only [hinvol x₂] using h2
      obtain ⟨x, hrx, hx1, hx2⟩ := h h1' h2'
      refine ⟨neg x, hrx, ?_, ?_⟩
      · exact (hle_iff (neg x) x₁).mpr (by simpa only [hinvol x] using hx1)
      · exact (hle_iff (neg x) x₂).mpr (by simpa only [hinvol x] using hx2)
  · simp only [SubordDD, DualPrecontactDD, D, not_not]
    refine ⟨fun h a x₁ x₂ h1 h2 ↦ ?_, fun h a x₁ x₂ h1 h2 ↦ ?_⟩
    · obtain ⟨x, hrx, hx1, hx2⟩ := h h1 h2
      exact ⟨x, hx1, hx2, hrx⟩
    · have h1' : r (neg (neg a)) x₁ := by simpa only [hinvol a] using h1
      have h2' : r (neg (neg a)) x₂ := by simpa only [hinvol a] using h2
      obtain ⟨x, hx1, hx2, hrx⟩ := h h1' h2'
      exact ⟨x, by simpa only [hinvol a] using hrx, hx1, hx2⟩
  · simp only [SubordUD, PrecontactUD, C, not_not]
    refine ⟨fun h a₁ a₂ x h1 h2 ↦ h h1 h2, fun h a₁ a₂ x h1 h2 ↦ ?_⟩
    have h1' : r a₁ (neg (neg x)) := by simpa only [hinvol x] using h1
    have h2' : r a₂ (neg (neg x)) := by simpa only [hinvol x] using h2
    simpa only [hinvol x] using h h1' h2'
  · simp only [SubordUD, DualPrecontactUD, D, not_not]
    refine ⟨fun h a₁ a₂ x h1 h2 ↦ ?_, fun h a₁ a₂ x h1 h2 ↦ ?_⟩
    · obtain ⟨y, hry, hy1, hy2⟩ := h h1 h2
      refine ⟨neg y, ?_, ?_, by simpa only [hinvol y] using hry⟩
      · exact (hle_iff (neg y) a₁).mpr (by simpa only [hinvol y] using hy1)
      · exact (hle_iff (neg y) a₂).mpr (by simpa only [hinvol y] using hy2)
    · have h1' : r (neg (neg a₁)) x := by simpa only [hinvol a₁] using h1
      have h2' : r (neg (neg a₂)) x := by simpa only [hinvol a₂] using h2
      obtain ⟨a, ha1, ha2, hax⟩ := h h1' h2'
      refine ⟨neg a, hax, ?_, ?_⟩
      · exact (hle_iff a₁ (neg a)).mpr (by simpa only [hinvol a] using ha1)
      · exact (hle_iff a₂ (neg a)).mpr (by simpa only [hinvol a] using ha2)
  · simp only [SubordAND, PrecontactAND, C, not_not]
    refine ⟨fun h a b c hb hc ↦ ?_, fun h a x y hx hy ↦ ?_⟩
    · rw [hsup]; exact h hb hc
    · have hx' : r a (neg (neg x)) := by simpa only [hinvol x] using hx
      have hy' : r a (neg (neg y)) := by simpa only [hinvol y] using hy
      have h1 := h hx' hy'
      rwa [hsup, hinvol x, hinvol y] at h1
  · simp only [SubordAND, DualPrecontactAND, D, not_not]
    refine ⟨fun h a b c hb hc ↦ h hb hc, fun h a x y hx hy ↦ ?_⟩
    have hx' : r (neg (neg a)) x := by simpa only [hinvol a] using hx
    have hy' : r (neg (neg a)) y := by simpa only [hinvol a] using hy
    simpa only [hinvol a] using h hx' hy'
  · simp only [SubordOR, PrecontactOR, C, not_not]
    refine ⟨fun h a b c ha hb ↦ h ha hb, fun h a b x ha hb ↦ ?_⟩
    have ha' : r a (neg (neg x)) := by simpa only [hinvol x] using ha
    have hb' : r b (neg (neg x)) := by simpa only [hinvol x] using hb
    simpa only [hinvol x] using h ha' hb'
  · simp only [SubordOR, DualPrecontactOR, D, not_not]
    refine ⟨fun h a b c ha hb ↦ ?_, fun h a b x ha hb ↦ ?_⟩
    · rw [hinf]; exact h ha hb
    · have ha' : r (neg (neg a)) x := by simpa only [hinvol a] using ha
      have hb' : r (neg (neg b)) x := by simpa only [hinvol b] using hb
      have h1 := h ha' hb'
      rwa [hinf, hinvol a, hinvol b] at h1

/-- Boolean-algebra specialization of Corollary 3.5 for `subordToPrecontact` (`S_▷`) and
`subordToDualPrecontact` (`S_◁`). -/
theorem cor_3_5_boolean {A : Type*} [BooleanAlgebra A] (r : A → A → Prop) :
    (SubordTop r ↔ PrecontactTop (subordToPrecontact r)) ∧
    (SubordTop r ↔ DualPrecontactTop (subordToDualPrecontact r)) ∧
    (SubordBot r ↔ PrecontactBot (subordToPrecontact r)) ∧
    (SubordBot r ↔ DualPrecontactBot (subordToDualPrecontact r)) ∧
    (SubordSB r ↔ PrecontactSB (subordToPrecontact r)) ∧
    (SubordSB r ↔ DualPrecontactSB (subordToDualPrecontact r)) ∧
    (SubordSF r ↔ PrecontactSF (subordToPrecontact r)) ∧
    (SubordSF r ↔ DualPrecontactSF (subordToDualPrecontact r)) ∧
    (SubordSI r ↔ PrecontactSI (subordToPrecontact r)) ∧
    (SubordSI r ↔ DualPrecontactSI (subordToDualPrecontact r)) ∧
    (SubordWO r ↔ PrecontactWO (subordToPrecontact r)) ∧
    (SubordWO r ↔ DualPrecontactWO (subordToDualPrecontact r)) ∧
    (SubordDD r ↔ PrecontactDD (subordToPrecontact r)) ∧
    (SubordDD r ↔ DualPrecontactDD (subordToDualPrecontact r)) ∧
    (SubordUD r ↔ PrecontactUD (subordToPrecontact r)) ∧
    (SubordUD r ↔ DualPrecontactUD (subordToDualPrecontact r)) ∧
    (SubordAND r ↔ PrecontactAND (subordToPrecontact r)) ∧
    (SubordAND r ↔ DualPrecontactAND (subordToDualPrecontact r)) ∧
    (SubordOR r ↔ PrecontactOR (subordToPrecontact r)) ∧
    (SubordOR r ↔ DualPrecontactOR (subordToDualPrecontact r)) :=
  cor_3_5_invol compl compl_anti compl_involutive (fun _ _ ↦ compl_sup)
    (fun _ _ ↦ compl_inf) compl_top compl_bot r

/-- Internal incoherence of an `Alg(L)`-based proto-subordination algebra `(A, ≺)` (line 1236):
`∃ a b c, a ≺ b ∧ a ≺ c ∧ F(a) ≠ A ∧ F(b, c) = A`. -/
def IsAlgSubordIncoherent (R : SetFmlaRelation L P) (A : Type*) [L.Structure A]
    (r : A → A → Prop) : Prop :=
  ∃ a b c : A, r a b ∧ r a c ∧ genLFilter R A {a} ≠ Set.univ ∧ genLFilter R A {b, c} = Set.univ

/-- Internal coherence of `(A, ≺)`. -/
def IsAlgSubordCoherent (R : SetFmlaRelation L P) (A : Type*) [L.Structure A]
    (r : A → A → Prop) : Prop :=
  ¬ IsAlgSubordIncoherent R A r

end AlgebraizedPermissions

end Papers.arxiv_2403_03148
