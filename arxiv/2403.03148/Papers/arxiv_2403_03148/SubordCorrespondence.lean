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

public import Papers.arxiv_2403_03148.RelationalSlantedBridge

/-!
# Modal Correspondence for Proto-Subordination Algebras

This module formalizes Proposition 5.1 (`prop:characteriz`) and Remark 5.2 of
*Obligations and permissions, algebraically* (`arXiv:2403.03148v1`), characterizing first-order
subordination properties on monotone proto-subordination algebras via slanted modal inequalities
for `◇ = diaOfSubord r` and `■ = boxOfSubord r`.

For Proposition 5.1(4)(i) and 5.1(5)(i), the sharp equivalence for `(S6)` under Galois-adjoint
negation is the single inequality (`¬^σ ◇ a ≤ ■ ¬ a` and `◇ ¬ a ≤ ¬^π ■ a`), upgrading to
equality under involutivity `¬¬ a = a` (see `ErrataCounterexamples.lean` for strict counterexamples
without involutivity).

## Main declarations

- `Papers.arxiv_2403_03148.prop_5_1_1_i` .. `Papers.arxiv_2403_03148.prop_5_1_1_iv`:
  Proposition 5.1(1) modal characterizations of `≺ ⊆ ≤`, `≤ ⊆ ≺`, `(T)`, and `(D)`.
- `Papers.arxiv_2403_03148.prop_5_1_2_i`, `Papers.arxiv_2403_03148.prop_5_1_2_ii`,
  `Papers.arxiv_2403_03148.remark_5_2`: Proposition 5.1(2) for `(CT)` and repaired `(SL2)`,
  plus Remark 5.2 (`≺ ⊆ ≤ → (CT)`).
- `Papers.arxiv_2403_03148.prop_5_1_3_i` .. `Papers.arxiv_2403_03148.prop_5_1_3_iv`:
  Proposition 5.1(3) modal characterizations of `(SL1)`, `(S9 ⇐)`, `(S9 ⇒)`, and `(DCT)`.
- `Papers.arxiv_2403_03148.prop_5_1_4_i`, `Papers.arxiv_2403_03148.prop_5_1_5_i`:
  Proposition 5.1(4)–(5) sharp and involutive modal characterizations of `(S6)`.

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v1`), Section 5
  (`sec: modal charact`): Proposition 5.1 (`prop:characteriz`) and Remark 5.2.

## Formalization Notes

1. Proposition 5.1(2)(ii) (`prop:characteriz`) corresponds to `SubordSL2` rather than Definition
   3.1's literal `SubordSL2Literal`; see
   `Papers.arxiv_2403_03148.subord_SL2_literal_counterexample`.
2. In Proposition 5.1(4)(i) and 5.1(5)(i), `(S6)` under Galois-adjoint negation characterizes the
   one-way inequality rather than equality unless `¬` is involutive; see
   `Papers.arxiv_2403_03148.prop_5_1_4_5_noninvol_counterexamples` and
   `README.md#formalization-notes`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2403_03148

open Order Order.CanonicalExtension

section SubordCorrespondence

variable {A : Type u}

section MonotonePoset

variable [Preorder A] {r : A → A → Prop}

/-- Proposition 5.1(1)(i): for monotone `r`, `r ⊆ ≤` iff `∀ a, a ≤ ◇ a` iff `∀ a, ■ a ≤ a`. -/
theorem prop_5_1_1_i (hm : IsMonotoneSubord r) :
    ((∀ a b : A, r a b → a ≤ b) ↔ ∀ a : A, toCE a ≤ diaOfSubord r a) ∧
    ((∀ a b : A, r a b → a ≤ b) ↔ ∀ a : A, boxOfSubord r a ≤ toCE a) := by
  have h1 := hm.1.1.1
  have h2 := hm.2.1.1
  have hsi := hm.1.1.2
  have hwo := hm.1.2
  refine ⟨⟨fun hr a ↦ (isClosed_diaOfSubord h1 a).le_isClosed_iff.mpr fun b hb ↦
      toCE_mono (hr a b ((lemma_4_1_1_ii h1 hwo a b).mp hb)),
      fun h a b hab ↦ toCE_le_toCE_iff.mp ((h a).trans ((lemma_4_1_1_ii h1 hwo a b).mpr hab))⟩,
    ⟨fun hr a ↦ (isOpen_boxOfSubord h2 a).le_isOpen_iff.mpr fun b hb ↦
      toCE_mono (hr b a ((lemma_4_1_1_iii h2 hsi b a).mp hb)),
      fun h a b hab ↦ toCE_le_toCE_iff.mp (((lemma_4_1_1_iii h2 hsi a b).mpr hab).trans (h b))⟩⟩

/-- Proposition 5.1(1)(ii): for monotone `r`, `≤ ⊆ r` iff `∀ a, ◇ a ≤ a` iff `∀ a, a ≤ ■ a`. -/
theorem prop_5_1_1_ii (hm : IsMonotoneSubord r) :
    ((∀ a b : A, a ≤ b → r a b) ↔ ∀ a : A, diaOfSubord r a ≤ toCE a) ∧
    ((∀ a b : A, a ≤ b → r a b) ↔ ∀ a : A, toCE a ≤ boxOfSubord r a) := by
  have h1 := hm.1.1.1
  have h2 := hm.2.1.1
  have hsi := hm.1.1.2
  have hwo := hm.1.2
  refine ⟨⟨fun hr a ↦ (lemma_4_1_1_ii h1 hwo a a).mpr (hr a a le_rfl),
      fun h a b hab ↦ (lemma_4_1_1_ii h1 hwo a b).mp ((h a).trans (toCE_mono hab))⟩,
    ⟨fun hr a ↦ (lemma_4_1_1_iii h2 hsi a a).mpr (hr a a le_rfl),
      fun h a b hab ↦ (lemma_4_1_1_iii h2 hsi a b).mp ((toCE_mono hab).trans (h b))⟩⟩

/-- Proposition 5.1(1)(iii): for monotone `r`, `(T)` iff `∀ a, ◇ a ≤ ◇^σ (◇ a)`. -/
theorem prop_5_1_1_iii (hm : IsMonotoneSubord r) :
    SubordT r ↔
      ∀ a : A, diaOfSubord r a ≤ slantedDiaSigma (diaOfSubord r) (diaOfSubord r a) := by
  have h1 := hm.1.1.1
  have hsi := hm.1.1.2
  have hwo := hm.1.2
  have h46 := (lemma_4_6_1 hm.1).2.1
  constructor
  · intro ht a
    obtain ⟨D, hDne, hDdir, heq⟩ := isClosed_iff_exists_directed.mp (isClosed_diaOfSubord h1 a)
    have hcl : IsClosed (slantedDiaSigma (diaOfSubord r) (diaOfSubord r a)) := by
      rw [heq]
      exact ((lemma_4_6_1 hm.1).1 D hDne hDdir).2.2
    refine hcl.le_isClosed_iff.mpr fun c hc ↦ ?_
    obtain ⟨b, hba, hbc⟩ := (h46 (diaOfSubord r a) c (isClosed_diaOfSubord h1 a)).mp hc
    exact (lemma_4_1_1_ii h1 hwo a c).mpr (ht ((lemma_4_1_1_ii h1 hwo a b).mp hba) hbc)
  · intro h a b c hab hbc
    have h1' : diaOfSubord r a ≤ toCE b := (lemma_4_1_1_ii h1 hwo a b).mpr hab
    have h2' : slantedDiaSigma (diaOfSubord r) (diaOfSubord r a) ≤ diaOfSubord r b := by
      simpa only [slantedDiaSigma_toCE (lemma_4_3_7 hsi)] using
        slantedDiaSigma_mono (diaOfSubord r) h1'
    have h3' : diaOfSubord r b ≤ toCE c := (lemma_4_1_1_ii h1 hwo b c).mpr hbc
    exact (lemma_4_1_1_ii h1 hwo a c).mp ((h a).trans (h2'.trans h3'))

/-- Proposition 5.1(1)(iv): for monotone `r`, `(D)` iff `∀ a, ◇^σ (◇ a) ≤ ◇ a`. -/
theorem prop_5_1_1_iv (hm : IsMonotoneSubord r) :
    SubordD r ↔
      ∀ a : A, slantedDiaSigma (diaOfSubord r) (diaOfSubord r a) ≤ diaOfSubord r a := by
  have h1 := hm.1.1.1
  have hwo := hm.1.2
  have h46 := (lemma_4_6_1 hm.1).2.1
  constructor
  · intro hd a
    refine (isClosed_diaOfSubord h1 a).le_isClosed_iff.mpr fun c hc ↦ ?_
    obtain ⟨b, hab, hbc⟩ := hd ((lemma_4_1_1_ii h1 hwo a c).mp hc)
    exact (h46 (diaOfSubord r a) c (isClosed_diaOfSubord h1 a)).mpr
      ⟨b, (lemma_4_1_1_ii h1 hwo a b).mpr hab, hbc⟩
  · intro h a c hac
    have hle : slantedDiaSigma (diaOfSubord r) (diaOfSubord r a) ≤ toCE c :=
      (h a).trans ((lemma_4_1_1_ii h1 hwo a c).mpr hac)
    obtain ⟨b, hab, hbc⟩ := (h46 (diaOfSubord r a) c (isClosed_diaOfSubord h1 a)).mp hle
    exact ⟨b, (lemma_4_1_1_ii h1 hwo a b).mp hab, hbc⟩

end MonotonePoset

section MonotoneMeetSL

variable [SemilatticeInf A] {r : A → A → Prop}

/-- `◇`-monotone form of Proposition 5.1(2)(i): `(CT)` iff `∀ a, ◇ a ≤ ◇^σ (a ⊓ ◇ a)`. -/
theorem prop_5_1_2_i_dia (hm : IsDiaMonotone r) :
    SubordCT r ↔ ∀ a : A,
      diaOfSubord r a ≤ slantedDiaSigma (diaOfSubord r) (toCE a ⊓ diaOfSubord r a) := by
  have h1 := hm.1.1
  have hsi := hm.1.2
  have hwo := hm.2
  have h46 := (lemma_4_6_1 hm).2.1
  constructor
  · intro hct a
    have hcl_arg : IsClosed (toCE a ⊓ diaOfSubord r a) :=
      (isClosed_toCE a).inf (isClosed_diaOfSubord h1 a)
    obtain ⟨D, hDne, hDdir, heq⟩ := isClosed_iff_exists_directed.mp hcl_arg
    have hcl : IsClosed (slantedDiaSigma (diaOfSubord r) (toCE a ⊓ diaOfSubord r a)) := by
      rw [heq]
      exact ((lemma_4_6_1 hm).1 D hDne hDdir).2.2
    refine hcl.le_isClosed_iff.mpr fun c hc ↦ ?_
    obtain ⟨d, hle_d, hdc⟩ := (h46 (toCE a ⊓ diaOfSubord r a) c hcl_arg).mp hc
    obtain ⟨x, y, hax, hdy, hxy⟩ :=
      (inf_isClosed_le_isOpen_iff (isClosed_toCE a) (isClosed_diaOfSubord h1 a)
        (isOpen_toCE d)).mp hle_d
    have hax' : a ≤ x := toCE_le_toCE_iff.mp hax
    have hxy' : x ⊓ y ≤ d := toCE_le_toCE_iff.mp hxy
    have hay : r a y := (lemma_4_1_1_ii h1 hwo a y).mp hdy
    have hyc : r (a ⊓ y) c := hsi ((inf_le_inf_right y hax').trans hxy') hdc
    exact (lemma_4_1_1_ii h1 hwo a c).mpr (hct hay hyc)
  · intro h a b c hab hbc
    have h1' : toCE a ⊓ diaOfSubord r a ≤ toCE (a ⊓ b) := by
      rw [toCE_inf]
      exact inf_le_inf le_rfl ((lemma_4_1_1_ii h1 hwo a b).mpr hab)
    have h2' : slantedDiaSigma (diaOfSubord r) (toCE a ⊓ diaOfSubord r a) ≤
        diaOfSubord r (a ⊓ b) := by
      simpa only [slantedDiaSigma_toCE (lemma_4_3_7 hsi)] using
        slantedDiaSigma_mono (diaOfSubord r) h1'
    have h3' : diaOfSubord r (a ⊓ b) ≤ toCE c := (lemma_4_1_1_ii h1 hwo (a ⊓ b) c).mpr hbc
    exact (lemma_4_1_1_ii h1 hwo a c).mp ((h a).trans (h2'.trans h3'))

/-- Proposition 5.1(2)(i): for monotone `r` on a `∧`-semilattice, `(CT)` iff
`∀ a, ◇ a ≤ ◇^σ (a ⊓ ◇ a)`. -/
theorem prop_5_1_2_i (hm : IsMonotoneSubord r) :
    SubordCT r ↔ ∀ a : A,
      diaOfSubord r a ≤ slantedDiaSigma (diaOfSubord r) (toCE a ⊓ diaOfSubord r a) :=
  prop_5_1_2_i_dia hm.1

/-- Proposition 5.1(2)(ii): for monotone `r` on a `∧`-semilattice, repaired `(SL2)`
(`b ⊓ c ≺ a → ∃ b' c', b ≺ b' ∧ c ≺ c' ∧ b' ⊓ c' ≺ a`) iff
`∀ a b, ◇^σ (◇ a ⊓ ◇ b) ≤ ◇ (a ⊓ b)`. (See `ErrataCounterexamples.lean` for the literal
Def 3.1 orientation.) -/
theorem prop_5_1_2_ii (hm : IsMonotoneSubord r) :
    SubordSL2 r ↔ ∀ a b : A,
      slantedDiaSigma (diaOfSubord r) (diaOfSubord r a ⊓ diaOfSubord r b) ≤
        diaOfSubord r (a ⊓ b) := by
  have h1 := hm.1.1.1
  have hsi := hm.1.1.2
  have hwo := hm.1.2
  have h46 := (lemma_4_6_1 hm.1).2.1
  constructor
  · intro hsl a b
    refine (isClosed_diaOfSubord h1 (a ⊓ b)).le_isClosed_iff.mpr fun c hc ↦ ?_
    obtain ⟨a', b', ha', hb', hab'⟩ := hsl ((lemma_4_1_1_ii h1 hwo (a ⊓ b) c).mp hc)
    have hle : diaOfSubord r a ⊓ diaOfSubord r b ≤ toCE (a' ⊓ b') := by
      rw [toCE_inf]
      exact inf_le_inf ((lemma_4_1_1_ii h1 hwo a a').mpr ha')
        ((lemma_4_1_1_ii h1 hwo b b').mpr hb')
    have hmono : slantedDiaSigma (diaOfSubord r) (diaOfSubord r a ⊓ diaOfSubord r b) ≤
        diaOfSubord r (a' ⊓ b') := by
      simpa only [slantedDiaSigma_toCE (lemma_4_3_7 hsi)] using
        slantedDiaSigma_mono (diaOfSubord r) hle
    exact hmono.trans ((lemma_4_1_1_ii h1 hwo (a' ⊓ b') c).mpr hab')
  · intro h c a b hcab
    have hle : slantedDiaSigma (diaOfSubord r) (diaOfSubord r a ⊓ diaOfSubord r b) ≤ toCE c :=
      (h a b).trans ((lemma_4_1_1_ii h1 hwo (a ⊓ b) c).mpr hcab)
    have hcl : IsClosed (diaOfSubord r a ⊓ diaOfSubord r b) :=
      (isClosed_diaOfSubord h1 a).inf (isClosed_diaOfSubord h1 b)
    obtain ⟨d, hd, hdc⟩ := (h46 (diaOfSubord r a ⊓ diaOfSubord r b) c hcl).mp hle
    obtain ⟨a', b', ha', hb', hab'⟩ :=
      (inf_isClosed_le_isOpen_iff (isClosed_diaOfSubord h1 a) (isClosed_diaOfSubord h1 b)
        (isOpen_toCE d)).mp hd
    exact ⟨a', b', (lemma_4_1_1_ii h1 hwo a a').mp ha', (lemma_4_1_1_ii h1 hwo b b').mp hb',
      hsi (toCE_le_toCE_iff.mp hab') hdc⟩

/-- Remark 5.2: for monotone `r` on a `∧`-semilattice, `r ⊆ ≤` implies `(CT)`. -/
theorem remark_5_2 (hm : IsMonotoneSubord r) (hr : ∀ a b : A, r a b → a ≤ b) :
    SubordCT r := by
  have h1 := (prop_5_1_1_i hm).1.mp hr
  refine (prop_5_1_2_i hm).mpr fun a ↦ ?_
  have heq : toCE a ⊓ diaOfSubord r a = toCE a := inf_of_le_left (h1 a)
  rw [heq, slantedDiaSigma_toCE (lemma_4_3_7 hm.1.1.2)]

end MonotoneMeetSL

section MonotoneJoinSL

variable [SemilatticeSup A] {r : A → A → Prop}

/-- Proposition 5.1(3)(i): for monotone `r` on a `∨`-semilattice, `(SL1)` iff
`∀ a b, ■ (a ⊔ b) ≤ ■^π (■ a ⊔ ■ b)`. -/
theorem prop_5_1_3_i (hm : IsMonotoneSubord r) :
    SubordSL1 r ↔ ∀ a b : A,
      boxOfSubord r (a ⊔ b) ≤
        slantedBoxPi (boxOfSubord r) (boxOfSubord r a ⊔ boxOfSubord r b) := by
  have h2 := hm.2.1.1
  have hsi := hm.1.1.2
  have hwo := hm.1.2
  have h46 := (lemma_4_6_2 hm.2).2.1
  constructor
  · intro hsl a b
    refine (isOpen_boxOfSubord h2 (a ⊔ b)).le_isOpen_iff.mpr fun c hc ↦ ?_
    obtain ⟨a', b', ha', hb', hcab⟩ := hsl ((lemma_4_1_1_iii h2 hsi c (a ⊔ b)).mp hc)
    have hle : toCE (a' ⊔ b') ≤ boxOfSubord r a ⊔ boxOfSubord r b := by
      rw [toCE_sup]
      exact sup_le_sup ((lemma_4_1_1_iii h2 hsi a' a).mpr ha')
        ((lemma_4_1_1_iii h2 hsi b' b).mpr hb')
    have hmono : boxOfSubord r (a' ⊔ b') ≤
        slantedBoxPi (boxOfSubord r) (boxOfSubord r a ⊔ boxOfSubord r b) := by
      simpa only [slantedBoxPi_toCE (lemma_4_3_8 hwo)] using
        slantedBoxPi_mono (boxOfSubord r) hle
    exact ((lemma_4_1_1_iii h2 hsi c (a' ⊔ b')).mpr hcab).trans hmono
  · intro h c a b hcab
    have hle : toCE c ≤ slantedBoxPi (boxOfSubord r) (boxOfSubord r a ⊔ boxOfSubord r b) :=
      ((lemma_4_1_1_iii h2 hsi c (a ⊔ b)).mpr hcab).trans (h a b)
    have hop : IsOpen (boxOfSubord r a ⊔ boxOfSubord r b) :=
      (isOpen_boxOfSubord h2 a).sup (isOpen_boxOfSubord h2 b)
    obtain ⟨d, hd, hcd⟩ := (h46 (boxOfSubord r a ⊔ boxOfSubord r b) c hop).mp hle
    obtain ⟨a', b', ha', hb', hab'⟩ :=
      (isClosed_le_sup_isOpen_iff (isClosed_toCE d) (isOpen_boxOfSubord h2 a)
        (isOpen_boxOfSubord h2 b)).mp hd
    exact ⟨a', b', (lemma_4_1_1_iii h2 hsi a' a).mp ha', (lemma_4_1_1_iii h2 hsi b' b).mp hb',
      hwo hcd (toCE_le_toCE_iff.mp hab')⟩

/-- Proposition 5.1(3)(ii): for monotone `r` on a `∨`-semilattice, `(S9 ⇐)` iff
`∀ a b, ■ a ⊔ ■ b ≤ ■^π (a ⊔ ■ b)`. -/
theorem prop_5_1_3_ii (hm : IsMonotoneSubord r) :
    SubordS9Bwd r ↔ ∀ a b : A,
      boxOfSubord r a ⊔ boxOfSubord r b ≤
        slantedBoxPi (boxOfSubord r) (toCE a ⊔ boxOfSubord r b) := by
  have h2 := hm.2.1.1
  have hsi := hm.1.1.2
  have hwo := hm.1.2
  have h46 := (lemma_4_6_2 hm.2).2.1
  constructor
  · intro hs9 a b
    have hop : IsOpen (boxOfSubord r a ⊔ boxOfSubord r b) :=
      (isOpen_boxOfSubord h2 a).sup (isOpen_boxOfSubord h2 b)
    refine hop.le_isOpen_iff.mpr fun x hx ↦ ?_
    obtain ⟨a', b', ha', hb', hle⟩ :=
      (isClosed_le_sup_isOpen_iff (isClosed_toCE x) (isOpen_boxOfSubord h2 a)
        (isOpen_boxOfSubord h2 b)).mp hx
    obtain ⟨c, hcb, hrac⟩ := hs9 ⟨a', b', (lemma_4_1_1_iii h2 hsi a' a).mp ha',
      (lemma_4_1_1_iii h2 hsi b' b).mp hb', toCE_le_toCE_iff.mp hle⟩
    have hle_sup : toCE (a ⊔ c) ≤ toCE a ⊔ boxOfSubord r b := by
      rw [toCE_sup]
      exact sup_le_sup_left ((lemma_4_1_1_iii h2 hsi c b).mpr hcb) _
    have hmono : boxOfSubord r (a ⊔ c) ≤
        slantedBoxPi (boxOfSubord r) (toCE a ⊔ boxOfSubord r b) := by
      simpa only [slantedBoxPi_toCE (lemma_4_3_8 hwo)] using
        slantedBoxPi_mono (boxOfSubord r) hle_sup
    exact ((lemma_4_1_1_iii h2 hsi x (a ⊔ c)).mpr hrac).trans hmono
  · intro h a b x ⟨a', b', ha', hb', hx⟩
    have hx_le : toCE x ≤ boxOfSubord r a ⊔ boxOfSubord r b :=
      (toCE_mono hx).trans (by
        rw [toCE_sup]
        exact sup_le_sup ((lemma_4_1_1_iii h2 hsi a' a).mpr ha')
          ((lemma_4_1_1_iii h2 hsi b' b).mpr hb'))
    have hle : toCE x ≤ slantedBoxPi (boxOfSubord r) (toCE a ⊔ boxOfSubord r b) :=
      hx_le.trans (h a b)
    have hop : IsOpen (toCE a ⊔ boxOfSubord r b) :=
      (isOpen_toCE a).sup (isOpen_boxOfSubord h2 b)
    obtain ⟨d, hd, hxd⟩ := (h46 (toCE a ⊔ boxOfSubord r b) x hop).mp hle
    obtain ⟨a₁, c, ha₁, hcb, hda⟩ :=
      (isClosed_le_sup_isOpen_iff (isClosed_toCE d) (isOpen_toCE a)
        (isOpen_boxOfSubord h2 b)).mp hd
    have hda' : d ≤ a ⊔ c := (toCE_le_toCE_iff.mp hda).trans
      (sup_le_sup_right (toCE_le_toCE_iff.mp ha₁) c)
    exact ⟨c, (lemma_4_1_1_iii h2 hsi c b).mp hcb, hwo hxd hda'⟩

/-- Proposition 5.1(3)(iii): for monotone `r` on a `∨`-semilattice, `(S9 ⇒)` iff
`∀ a b, ■^π (a ⊔ ■ b) ≤ ■ a ⊔ ■ b`. -/
theorem prop_5_1_3_iii (hm : IsMonotoneSubord r) :
    SubordS9Fwd r ↔ ∀ a b : A,
      slantedBoxPi (boxOfSubord r) (toCE a ⊔ boxOfSubord r b) ≤
        boxOfSubord r a ⊔ boxOfSubord r b := by
  have h2 := hm.2.1.1
  have hsi := hm.1.1.2
  have hwo := hm.1.2
  have h46 := (lemma_4_6_2 hm.2).2.1
  constructor
  · intro hs9 a b
    have hop_arg : IsOpen (toCE a ⊔ boxOfSubord r b) :=
      (isOpen_toCE a).sup (isOpen_boxOfSubord h2 b)
    obtain ⟨U, hUne, hUdir, heq⟩ := isOpen_iff_exists_directed.mp hop_arg
    have hop : IsOpen (slantedBoxPi (boxOfSubord r) (toCE a ⊔ boxOfSubord r b)) := by
      rw [heq]
      exact ((lemma_4_6_2 hm.2).1 U hUne hUdir).2.2
    refine hop.le_isOpen_iff.mpr fun x hx ↦ ?_
    obtain ⟨d, hd, hxd⟩ := (h46 (toCE a ⊔ boxOfSubord r b) x hop_arg).mp hx
    obtain ⟨a₁, c, ha₁, hcb, hda⟩ :=
      (isClosed_le_sup_isOpen_iff (isClosed_toCE d) (isOpen_toCE a)
        (isOpen_boxOfSubord h2 b)).mp hd
    have hda' : d ≤ a ⊔ c := (toCE_le_toCE_iff.mp hda).trans
      (sup_le_sup_right (toCE_le_toCE_iff.mp ha₁) c)
    obtain ⟨a', b', ha', hb', hxab⟩ :=
      hs9 ⟨c, (lemma_4_1_1_iii h2 hsi c b).mp hcb, hwo hxd hda'⟩
    exact (toCE_mono hxab).trans (by
      rw [toCE_sup]
      exact sup_le_sup ((lemma_4_1_1_iii h2 hsi a' a).mpr ha')
        ((lemma_4_1_1_iii h2 hsi b' b).mpr hb'))
  · intro h a b x ⟨c, hcb, hxac⟩
    have hle_sup : toCE (a ⊔ c) ≤ toCE a ⊔ boxOfSubord r b := by
      rw [toCE_sup]
      exact sup_le_sup_left ((lemma_4_1_1_iii h2 hsi c b).mpr hcb) _
    have hmono : boxOfSubord r (a ⊔ c) ≤
        slantedBoxPi (boxOfSubord r) (toCE a ⊔ boxOfSubord r b) := by
      simpa only [slantedBoxPi_toCE (lemma_4_3_8 hwo)] using
        slantedBoxPi_mono (boxOfSubord r) hle_sup
    have hx_le : toCE x ≤ boxOfSubord r a ⊔ boxOfSubord r b :=
      ((lemma_4_1_1_iii h2 hsi x (a ⊔ c)).mpr hxac).trans (hmono.trans (h a b))
    obtain ⟨a', b', ha', hb', hxab⟩ :=
      (isClosed_le_sup_isOpen_iff (isClosed_toCE x) (isOpen_boxOfSubord h2 a)
        (isOpen_boxOfSubord h2 b)).mp hx_le
    exact ⟨a', b', (lemma_4_1_1_iii h2 hsi a' a).mp ha', (lemma_4_1_1_iii h2 hsi b' b).mp hb',
      toCE_le_toCE_iff.mp hxab⟩

/-- Proposition 5.1(3)(iv): for monotone `r` on a `∨`-semilattice, `(DCT)` iff
`∀ a, ■^π (a ⊔ ■ a) ≤ ■ a`. -/
theorem prop_5_1_3_iv (hm : IsMonotoneSubord r) :
    SubordDCT r ↔ ∀ a : A,
      slantedBoxPi (boxOfSubord r) (toCE a ⊔ boxOfSubord r a) ≤ boxOfSubord r a := by
  have h2 := hm.2.1.1
  have hsi := hm.1.1.2
  have hwo := hm.1.2
  have h46 := (lemma_4_6_2 hm.2).2.1
  constructor
  · intro hdct a
    have hop_arg : IsOpen (toCE a ⊔ boxOfSubord r a) :=
      (isOpen_toCE a).sup (isOpen_boxOfSubord h2 a)
    obtain ⟨U, hUne, hUdir, heq⟩ := isOpen_iff_exists_directed.mp hop_arg
    have hop : IsOpen (slantedBoxPi (boxOfSubord r) (toCE a ⊔ boxOfSubord r a)) := by
      rw [heq]
      exact ((lemma_4_6_2 hm.2).1 U hUne hUdir).2.2
    refine hop.le_isOpen_iff.mpr fun x hx ↦ ?_
    obtain ⟨d, hd, hxd⟩ := (h46 (toCE a ⊔ boxOfSubord r a) x hop_arg).mp hx
    obtain ⟨a₁, b, ha₁, hba, hda⟩ :=
      (isClosed_le_sup_isOpen_iff (isClosed_toCE d) (isOpen_toCE a)
        (isOpen_boxOfSubord h2 a)).mp hd
    have hda' : d ≤ a ⊔ b := (toCE_le_toCE_iff.mp hda).trans
      (sup_le_sup_right (toCE_le_toCE_iff.mp ha₁) b)
    exact (lemma_4_1_1_iii h2 hsi x a).mpr
      (hdct (hwo hxd hda') ((lemma_4_1_1_iii h2 hsi b a).mp hba))
  · intro h a b c hcab hba
    have hle_sup : toCE (a ⊔ b) ≤ toCE a ⊔ boxOfSubord r a := by
      rw [toCE_sup]
      exact sup_le_sup_left ((lemma_4_1_1_iii h2 hsi b a).mpr hba) _
    have hmono : boxOfSubord r (a ⊔ b) ≤
        slantedBoxPi (boxOfSubord r) (toCE a ⊔ boxOfSubord r a) := by
      simpa only [slantedBoxPi_toCE (lemma_4_3_8 hwo)] using
        slantedBoxPi_mono (boxOfSubord r) hle_sup
    exact (lemma_4_1_1_iii h2 hsi c a).mp
      (((lemma_4_1_1_iii h2 hsi c (a ⊔ b)).mpr hcab).trans (hmono.trans (h a)))

end MonotoneJoinSL

section GaloisNegation

variable [Preorder A] {r : A → A → Prop}

private lemma antitone_of_left_galois {neg : A → A}
    (hadj : ∀ a b : A, neg a ≤ b ↔ neg b ≤ a) : Antitone neg := by
  intro a b hab
  have hnn : neg (neg a) ≤ a := (hadj a (neg a)).mp le_rfl
  exact (hadj b (neg a)).mpr (hnn.trans hab)

private lemma antitone_of_right_galois {neg : A → A}
    (hadj : ∀ a b : A, a ≤ neg b ↔ b ≤ neg a) : Antitone neg := by
  intro a b hab
  have hnn : b ≤ neg (neg b) := (hadj b (neg b)).mpr le_rfl
  exact (hadj a (neg b)).mp (hab.trans hnn)

/-- Proposition 5.1(4)(i): on a monotone proto-subordination algebra with left Galois negation
`∀ a b, ¬ a ≤ b ↔ ¬ b ≤ a`, `(S6)` iff `∀ a, ¬^σ ◇ a ≤ ■ ¬ a`. If in addition `¬` is
involutive, `(S6)` iff `∀ a, ¬^σ ◇ a = ■ ¬ a` (and hence `■ a = ¬^σ ◇ ¬ a`). -/
theorem prop_5_1_4_i (hm : IsMonotoneSubord r) {neg : A → A}
    (hadj : ∀ a b : A, neg a ≤ b ↔ neg b ≤ a) :
    (SubordS6 neg r ↔
      ∀ a : A, antiSigma neg (diaOfSubord r a) ≤ boxOfSubord r (neg a)) ∧
    (Function.Involutive neg →
      (SubordS6 neg r ↔
        ∀ a : A, antiSigma neg (diaOfSubord r a) = boxOfSubord r (neg a)) ∧
      (SubordS6 neg r → ∀ a : A, boxOfSubord r a = antiSigma neg (diaOfSubord r (neg a)))) := by
  have h1 := hm.1.1.1
  have h2 := hm.2.1.1
  have hsi := hm.1.1.2
  have hwo := hm.1.2
  have hanti : Antitone neg := antitone_of_left_galois hadj
  have hsharp : SubordS6 neg r ↔
      ∀ a : A, antiSigma neg (diaOfSubord r a) ≤ boxOfSubord r (neg a) := by
    constructor
    · intro hs6 a
      rw [antiSigma_le_iff_le hanti hadj]
      refine (isClosed_diaOfSubord h1 a).le_isClosed_iff.mpr fun b hb ↦ ?_
      rw [antiSigma_le_iff_le hanti hadj, antiSigma_toCE hanti b]
      exact (lemma_4_1_1_iii h2 hsi (neg b) (neg a)).mpr
        (hs6 ((lemma_4_1_1_ii h1 hwo a b).mp hb))
    · intro h a b hab
      have hle : antiSigma neg (boxOfSubord r (neg a)) ≤ diaOfSubord r a :=
        (antiSigma_le_iff_le hanti hadj _ _).mp (h a)
      have hle' : toCE (neg b) ≤ boxOfSubord r (neg a) := by
        rw [← antiSigma_toCE hanti b, antiSigma_le_iff_le hanti hadj]
        exact hle.trans ((lemma_4_1_1_ii h1 hwo a b).mpr hab)
      exact (lemma_4_1_1_iii h2 hsi (neg b) (neg a)).mp hle'
  refine ⟨hsharp, fun hinvol ↦ ?_⟩
  have heq_iff : SubordS6 neg r ↔
      ∀ a : A, antiSigma neg (diaOfSubord r a) = boxOfSubord r (neg a) := by
    refine ⟨fun hs6 a ↦ le_antisymm (hsharp.mp hs6 a) (iSup₂_le fun b hba ↦ ?_),
      fun h ↦ hsharp.mpr fun a ↦ (h a).le⟩
    have hnb : r a (neg b) := by
      simpa only [hinvol a] using hs6 hba
    have hle : diaOfSubord r a ≤ toCE (neg b) := (lemma_4_1_1_ii h1 hwo a (neg b)).mpr hnb
    simpa only [antiSigma_toCE hanti (neg b), hinvol b] using antiSigma_anti neg hle
  exact ⟨heq_iff, fun hs6 a ↦ by simpa only [hinvol a] using (heq_iff.mp hs6 (neg a)).symm⟩

/-- Proposition 5.1(5)(i): on a monotone proto-subordination algebra with right Galois negation
`∀ a b, a ≤ ¬ b ↔ b ≤ ¬ a`, `(S6)` iff `∀ a, ◇ ¬ a ≤ ¬^π ■ a`. If in addition `¬` is
involutive, `(S6)` iff `∀ a, ◇ ¬ a = ¬^π ■ a` (and hence `◇ a = ¬^π ■ ¬ a`). -/
theorem prop_5_1_5_i (hm : IsMonotoneSubord r) {neg : A → A}
    (hadj : ∀ a b : A, a ≤ neg b ↔ b ≤ neg a) :
    (SubordS6 neg r ↔
      ∀ a : A, diaOfSubord r (neg a) ≤ antiPi neg (boxOfSubord r a)) ∧
    (Function.Involutive neg →
      (SubordS6 neg r ↔
        ∀ a : A, diaOfSubord r (neg a) = antiPi neg (boxOfSubord r a)) ∧
      (SubordS6 neg r → ∀ a : A, diaOfSubord r a = antiPi neg (boxOfSubord r (neg a)))) := by
  have h1 := hm.1.1.1
  have h2 := hm.2.1.1
  have hsi := hm.1.1.2
  have hwo := hm.1.2
  have hanti : Antitone neg := antitone_of_right_galois hadj
  have hsharp : SubordS6 neg r ↔
      ∀ a : A, diaOfSubord r (neg a) ≤ antiPi neg (boxOfSubord r a) := by
    constructor
    · intro hs6 a
      rw [le_antiPi_iff_le hanti hadj]
      refine (isOpen_boxOfSubord h2 a).le_isOpen_iff.mpr fun b hb ↦ ?_
      rw [le_antiPi_iff_le hanti hadj, antiPi_toCE hanti b]
      exact (lemma_4_1_1_ii h1 hwo (neg a) (neg b)).mpr
        (hs6 ((lemma_4_1_1_iii h2 hsi b a).mp hb))
    · intro h b a hba
      have hle : boxOfSubord r a ≤ antiPi neg (diaOfSubord r (neg a)) :=
        (le_antiPi_iff_le hanti hadj _ _).mp (h a)
      have hle' : diaOfSubord r (neg a) ≤ toCE (neg b) := by
        rw [← antiPi_toCE hanti b, le_antiPi_iff_le hanti hadj]
        exact ((lemma_4_1_1_iii h2 hsi b a).mpr hba).trans hle
      exact (lemma_4_1_1_ii h1 hwo (neg a) (neg b)).mp hle'
  refine ⟨hsharp, fun hinvol ↦ ?_⟩
  have heq_iff : SubordS6 neg r ↔
      ∀ a : A, diaOfSubord r (neg a) = antiPi neg (boxOfSubord r a) := by
    refine ⟨fun hs6 a ↦ le_antisymm (hsharp.mp hs6 a) (le_iInf₂ fun b hnab ↦ ?_),
      fun h ↦ hsharp.mpr fun a ↦ (h a).le⟩
    have hnb : r (neg b) a := by
      simpa only [hinvol a] using hs6 hnab
    have hle : toCE (neg b) ≤ boxOfSubord r a := (lemma_4_1_1_iii h2 hsi (neg b) a).mpr hnb
    simpa only [antiPi_toCE hanti (neg b), hinvol b] using antiPi_anti neg hle
  exact ⟨heq_iff, fun hs6 a ↦ by simpa only [hinvol a] using heq_iff.mp hs6 (neg a)⟩

end GaloisNegation

end SubordCorrespondence

end Papers.arxiv_2403_03148
