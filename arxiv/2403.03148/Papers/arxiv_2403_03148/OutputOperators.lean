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

public import Papers.arxiv_2403_03148.PolyCorrespondence
public import Papers.arxiv_2403_03148.SubordCorrespondence

/-!
# Output Operators and Algebraic Static Positive Permissions (§6.1–§6.2)

This module formalizes Sections 6.1 and 6.2 of *Obligations and permissions, algebraically*
(`arXiv:2403.03148v2`):

- Section 6.1 (`ssec: characterizing output`): the smallest subordination closures
  `prec_1 .. prec_6`, precontact closures `C_1 .. C_4`, and dual precontact closures `D_1 .. D_4`,
  together with their extremal slanted characterizations (`prop:output`, `prop:output contact`,
  `prop:output dual contact`). Items `D_1` and `D_2` are proved on general bounded lattices
  (`prop_6_3_1_lattice`, `prop_6_3_2_lattice`) as well as co-Heyting algebras (`prop_6_3_1`,
  `prop_6_3_2`). For `prec_5` and `prec_6`, `(AND)` is included so that `◇_5, ◇_6` remain
  regular/normal (`subordOut5Literal` without `(AND)` is retained for the counterexample in
  `ErrataCounterexamples.lean`).
- Section 6.2 (`ssec:algebraizing static permission`): static positive permission systems
  `S^{(R)}(≺, C)`, `(R)`-cross-coherence and `(R)`-updirectedness, closure under
  `(WO), (SI), (AND), (OR)`, and the Heyting-algebra modal characterization of cross-coherence
  `∀ c, ■_s (c ⇨ ⊥) ⊓ ■ c ≤ ⊥` (`crossCoherent_heyting_iff` and
  `isCrossCoherent_heyting_modal_iff`).

## Main declarations

- `Papers.arxiv_2403_03148.SubordOutClosure`, `Papers.arxiv_2403_03148.subordOut`,
  `Papers.arxiv_2403_03148.diaOut`, `Papers.arxiv_2403_03148.boxOut`,
  `Papers.arxiv_2403_03148.prop_6_1_1` .. `Papers.arxiv_2403_03148.prop_6_1_6`.
- `Papers.arxiv_2403_03148.PrecontactComplClosure`, `Papers.arxiv_2403_03148.precontactOut`,
  `Papers.arxiv_2403_03148.rtrOut`, `Papers.arxiv_2403_03148.prop_6_2_1` ..
  `Papers.arxiv_2403_03148.prop_6_2_4`.
- `Papers.arxiv_2403_03148.DualPrecontactComplClosure`,
  `Papers.arxiv_2403_03148.dualPrecontactOutBase`, `Papers.arxiv_2403_03148.ltrOutBase`,
  `Papers.arxiv_2403_03148.prop_6_3_1_lattice`, `Papers.arxiv_2403_03148.prop_6_3_2_lattice`,
  `Papers.arxiv_2403_03148.dualPrecontactOut`, `Papers.arxiv_2403_03148.ltrOut`,
  `Papers.arxiv_2403_03148.prop_6_3_1` .. `Papers.arxiv_2403_03148.prop_6_3_4`.
- `Papers.arxiv_2403_03148.IsInterClosed`, `Papers.arxiv_2403_03148.smallestRelExt`,
  `Papers.arxiv_2403_03148.staticPosPerm`, `Papers.arxiv_2403_03148.IsCrossIncoherent`,
  `Papers.arxiv_2403_03148.IsCrossCoherent`, `Papers.arxiv_2403_03148.IsRelUpdirected`,
  `Papers.arxiv_2403_03148.staticPosPerm_closed_wo`,
  `Papers.arxiv_2403_03148.staticPosPerm_closed_si`,
  `Papers.arxiv_2403_03148.staticPosPerm_closed_and`,
  `Papers.arxiv_2403_03148.staticPosPerm_closed_or`,
  `Papers.arxiv_2403_03148.crossCoherent_heyting_iff`,
  `Papers.arxiv_2403_03148.isCrossCoherent_heyting_modal_iff`.

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v2`), Sections 6.1–6.2
  (`ssec: characterizing output`, `ssec:algebraizing static permission`): Proposition 6.1
  (`prop:output`), Proposition 6.2 (`prop:output contact`), Proposition 6.3
  (`prop:output dual contact`), Definitions 6.4–6.5 (`def:cross-coherent`), Proposition 6.6, and
  the Heyting-algebra cross-coherence characterization.

## Formalization Notes

In Section 6.1's closure table (`manuscript.tex` lines 2696–2697) and Proposition 6.1(5)–(6)
(`prop:output`), the literal definitions of `prec_5` and `prec_6` omit `(AND)` (replacing `(AND)`
with `(OR)`), breaking `(DD)` and `◇(x ⊔ y) = ◇ x ⊔ ◇ y` on general bounded lattices; `subordOut`
includes `(AND)` in `prec_5, prec_6`, while `subordOut5Literal` and
`Papers.arxiv_2403_03148.prop_6_1_5_6_literal_counterexample` witness the literal failure on
`M_3` (see `README.md#formalization-notes`).
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2403_03148

open Order Order.CanonicalExtension FirstOrder FirstOrder.Language MatrixLogic

/-! ### Section 6.1: Characterizing Output Operators for Subordination Algebras -/

section SubordOutputs

/-- Inductive closure defining the smallest extension `prec_i` of `r` closed under
`(SI), (WO)` and selected rules `(⊤), (⊥), (AND), (OR), (CT), (DCT)`. -/
inductive SubordOutClosure {A : Type*} [Lattice A] [BoundedOrder A]
    (useTop useBot useAND useOR useCT useDCT : Bool) (r : A → A → Prop) : A × A → Prop
  | base {a b : A} : r a b → SubordOutClosure useTop useBot useAND useOR useCT useDCT r (a, b)
  | top_rule (h : useTop = true) :
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (⊤, ⊤)
  | bot_rule (h : useBot = true) :
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (⊥, ⊥)
  | si {a b x : A} : a ≤ b →
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (b, x) →
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (a, x)
  | wo {b x y : A} :
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (b, x) → x ≤ y →
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (b, y)
  | and_rule (h : useAND = true) {a x y : A} :
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (a, x) →
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (a, y) →
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (a, x ⊓ y)
  | or_rule (h : useOR = true) {a b x : A} :
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (a, x) →
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (b, x) →
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (a ⊔ b, x)
  | ct (h : useCT = true) {a b c : A} :
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (a, b) →
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (a ⊓ b, c) →
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (a, c)
  | dct (h : useDCT = true) {a b c : A} :
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (c, a ⊔ b) →
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (b, a) →
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (c, a)

/-- The six subordination closures `prec_1 .. prec_6` (repaired `prec_5, prec_6` include
`(AND)` so that `(DD)` holds and `◇_5, ◇_6` are normal). -/
def subordOut {A : Type*} [Lattice A] [BoundedOrder A] (i : Fin 6) (r : A → A → Prop) :
    A → A → Prop :=
  match i with
  | 0 => fun a b ↦ SubordOutClosure true false true false false false r (a, b)
  | 1 => fun a b ↦ SubordOutClosure true false true true false false r (a, b)
  | 2 => fun a b ↦ SubordOutClosure true false true false true false r (a, b)
  | 3 => fun a b ↦ SubordOutClosure true false true true true false r (a, b)
  | 4 => fun a b ↦ SubordOutClosure false true true true false false r (a, b)
  | 5 => fun a b ↦ SubordOutClosure false true true true false true r (a, b)

/-- Literal §6.1 table version of `prec_5` without `(AND)` (for counterexample verification). -/
def subordOut5Literal {A : Type*} [Lattice A] [BoundedOrder A] (r : A → A → Prop) :
    A → A → Prop :=
  fun a b ↦ SubordOutClosure false true false true false false r (a, b)

/-- Slanted `◇_i` associated with `subordOut i r`. -/
def diaOut {A : Type u} [Lattice A] [BoundedOrder A] (i : Fin 6) (r : A → A → Prop) :
    A → CanonicalExtension A :=
  diaOfSubord (subordOut i r)

/-- Slanted `■_i` associated with `subordOut i r`. -/
def boxOut {A : Type u} [Lattice A] [BoundedOrder A] (i : Fin 6) (r : A → A → Prop) :
    A → CanonicalExtension A :=
  boxOfSubord (subordOut i r)

section ClosureLemmas

variable {A : Type u} [Lattice A] [BoundedOrder A]

private lemma subordOutClosure_subset {useTop useBot useAND useOR useCT useDCT : Bool}
    {r s : A → A → Prop} (hsub : ∀ a b, r a b → s a b)
    (htop : useTop = true → SubordTop s) (hbot : useBot = true → SubordBot s)
    (hsi : SubordSI s) (hwo : SubordWO s)
    (hand : useAND = true → SubordAND s) (hor : useOR = true → SubordOR s)
    (hct : useCT = true → SubordCT s) (hdct : useDCT = true → SubordDCT s)
    {p : A × A} (h : SubordOutClosure useTop useBot useAND useOR useCT useDCT r p) :
    s p.1 p.2 := by
  induction h with
  | base hb => exact hsub _ _ hb
  | top_rule ht => exact htop ht
  | bot_rule hb => exact hbot hb
  | si hle _ ih => exact hsi hle ih
  | wo _ hle ih => exact hwo ih hle
  | and_rule ha _ _ ih₁ ih₂ => exact hand ha ih₁ ih₂
  | or_rule ho _ _ ih₁ ih₂ => exact hor ho ih₁ ih₂
  | ct hc _ _ ih₁ ih₂ => exact hct hc ih₁ ih₂
  | dct hd _ _ ih₁ ih₂ => exact hdct hd ih₁ ih₂

private lemma isDiaMonotone_subordOut_top {r : A → A → Prop} (i : Fin 6)
    (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) : IsDiaMonotone (subordOut i r) := by
  have hsi : SubordSI (subordOut i r) := fun _ _ _ hle h ↦ by
    rcases hi with rfl | rfl | rfl | rfl <;> exact SubordOutClosure.si hle h
  have hwo : SubordWO (subordOut i r) := fun _ _ _ h hle ↦ by
    rcases hi with rfl | rfl | rfl | rfl <;> exact SubordOutClosure.wo h hle
  have hand : SubordAND (subordOut i r) := fun _ _ _ h₁ h₂ ↦ by
    rcases hi with rfl | rfl | rfl | rfl <;> exact SubordOutClosure.and_rule rfl h₁ h₂
  have htop : SubordTop (subordOut i r) := by
    rcases hi with rfl | rfl | rfl | rfl <;> exact SubordOutClosure.top_rule rfl
  exact ⟨⟨⟨(lemma3_1_1_inf _).1 hand, (lemma3_1_2 _).1 hsi |>.1 htop⟩, hsi⟩, hwo⟩

private lemma isNormalSubord_subordOut_bot {r : A → A → Prop} (hsf : SubordSF r)
    (i : Fin 6) (hi : i = 4 ∨ i = 5) : IsNormalSubord (subordOut i r) := by
  have hsi : SubordSI (subordOut i r) := fun _ _ _ hle h ↦ by
    rcases hi with rfl | rfl <;> exact SubordOutClosure.si hle h
  have hwo : SubordWO (subordOut i r) := fun _ _ _ h hle ↦ by
    rcases hi with rfl | rfl <;> exact SubordOutClosure.wo h hle
  have hand : SubordAND (subordOut i r) := fun _ _ _ h₁ h₂ ↦ by
    rcases hi with rfl | rfl <;> exact SubordOutClosure.and_rule rfl h₁ h₂
  have hor : SubordOR (subordOut i r) := fun _ _ _ h₁ h₂ ↦ by
    rcases hi with rfl | rfl <;> exact SubordOutClosure.or_rule rfl h₁ h₂
  have hbot : SubordBot (subordOut i r) := by
    rcases hi with rfl | rfl <;> exact SubordOutClosure.bot_rule rfl
  have hsf' : SubordSF (subordOut i r) := fun a ↦
    let ⟨b, hb⟩ := hsf a
    ⟨b, by rcases hi with rfl | rfl <;> exact SubordOutClosure.base hb⟩
  have htop : SubordTop (subordOut i r) := (lemma3_1_2 _).2 hwo |>.2 hsf'
  have hsb : SubordSB (subordOut i r) := (lemma3_1_2 _).2 hwo |>.1 hbot
  exact ⟨⟨⟨⟨⟨⟨(lemma3_1_1_inf _).1 hand, hsf'⟩, hsi⟩, hwo⟩, hor⟩, hbot⟩,
    ⟨⟨⟨⟨⟨(lemma3_1_1_sup _).1 hor, hsb⟩, hwo⟩, hsi⟩, hand⟩, htop⟩⟩

private def relOfCSlanted (f : A → CanonicalExtension A) : A → A → Prop :=
  fun a b ↦ f a ≤ toCE b

private lemma relOfCSlanted_top (f : A → CanonicalExtension A) : SubordTop (relOfCSlanted f) := by
  change f ⊤ ≤ toCE (⊤ : A)
  rw [toCE_top]
  exact le_top

private lemma relOfCSlanted_isDiaMonotone {f : A → CanonicalExtension A}
    (hcl : ∀ a, IsClosed (f a)) (hmono : Monotone f) :
    IsDiaMonotone (relOfCSlanted f) ∧ diaOfSubord (relOfCSlanted f) = f := by
  have htop : SubordTop (relOfCSlanted f) := relOfCSlanted_top f
  have hsi : SubordSI (relOfCSlanted f) := fun _ _ _ hle h ↦ (hmono hle).trans h
  have hwo : SubordWO (relOfCSlanted f) := fun _ _ _ h hle ↦ h.trans (toCE_mono hle)
  have hand : SubordAND (relOfCSlanted f) := fun _ _ _ h₁ h₂ ↦ by
    simp only [relOfCSlanted, toCE_inf, le_inf_iff]; exact ⟨h₁, h₂⟩
  have hm : IsDiaMonotone (relOfCSlanted f) :=
    ⟨⟨⟨(lemma3_1_1_inf _).1 hand, (lemma3_1_2 _).1 hsi |>.1 htop⟩, hsi⟩, hwo⟩
  have heq : diaOfSubord (relOfCSlanted f) = f := funext fun a ↦ le_antisymm
    ((hcl a).le_isClosed_iff.mpr fun b hb ↦ (lemma_4_1_1_i (r := relOfCSlanted f) hb).1)
    (le_iInf₂ fun _ hb ↦ hb)
  exact ⟨hm, heq⟩

private lemma diaOut_le_dia {r : A → A → Prop} {i : Fin 6}
    (hbase : ∀ a b, r a b → subordOut i r a b) (a : A) :
    diaOut i r a ≤ diaOfSubord r a :=
  le_iInf₂ fun b hb ↦ (lemma_4_1_1_i (hbase a b hb)).1

private lemma cSlanted_le_diaOut_closure (useTop useBot useAND useOR useCT useDCT : Bool)
    {r : A → A → Prop} (i : Fin 6)
    (hm : IsDiaMonotone (subordOut i r))
    (hsub : ∀ a b, subordOut i r a b →
      SubordOutClosure useTop useBot useAND useOR useCT useDCT r (a, b))
    {f : A → CanonicalExtension A} (hmono : Monotone f) (hle : ∀ a, f a ≤ diaOfSubord r a)
    (htop : useTop = true → SubordTop (relOfCSlanted f))
    (hbot : useBot = true → SubordBot (relOfCSlanted f))
    (hor : useOR = true → SubordOR (relOfCSlanted f))
    (hct : useCT = true → SubordCT (relOfCSlanted f))
    (hdct : useDCT = true → SubordDCT (relOfCSlanted f)) :
    ∀ a, f a ≤ diaOut i r a := fun a ↦
  (isClosed_diaOfSubord hm.1.1 a).le_isClosed_iff.mpr fun b hb ↦
    subordOutClosure_subset (s := relOfCSlanted f)
      (fun x y hxy ↦ (hle x).trans (lemma_4_1_1_i hxy).1) htop hbot
      (fun _ _ _ hle' h' ↦ (hmono hle').trans h')
      (fun _ _ _ h' hle' ↦ h'.trans (toCE_mono hle'))
      (fun _ _ _ _ h₁ h₂ ↦ by simp only [relOfCSlanted, toCE_inf, le_inf_iff]; exact ⟨h₁, h₂⟩)
      hor hct hdct (hsub a b ((lemma_4_1_1_ii hm.1.1 hm.2 a b).mp hb))

omit [BoundedOrder A] in
private lemma mono_of_sup_eq {f : A → CanonicalExtension A}
    (hreg : ∀ a b, f (a ⊔ b) = f a ⊔ f b) : Monotone f := fun a b hab ↦ by
  have h : f b = f a ⊔ f b := by rw [← hreg, sup_eq_right.mpr hab]
  exact h ▸ le_sup_left

private lemma relOfCSlanted_bot {f : A → CanonicalExtension A} (hbot : f ⊥ = ⊥) :
    SubordBot (relOfCSlanted f) := by
  change f (⊥ : A) ≤ toCE (⊥ : A)
  rw [hbot]
  exact bot_le

omit [BoundedOrder A] in
private lemma relOfCSlanted_or {f : A → CanonicalExtension A}
    (hreg : ∀ a b, f (a ⊔ b) = f a ⊔ f b) : SubordOR (relOfCSlanted f) := fun _ _ _ hx hy ↦ by
  simp only [relOfCSlanted, hreg]; exact sup_le hx hy

/-- Proposition 6.1(1) (`prop:output`): `◇_1` is the largest c-slanted monotone map dominated
by `◇`. -/
theorem prop_6_1_1 {r : A → A → Prop} :
    (∀ a : A, IsClosed (diaOut 0 r a)) ∧ Monotone (diaOut 0 r) ∧
      (∀ a : A, diaOut 0 r a ≤ diaOfSubord r a) ∧
      (∀ f : A → CanonicalExtension A, (∀ a, IsClosed (f a)) → Monotone f →
        (∀ a, f a ≤ diaOfSubord r a) → ∀ a, f a ≤ diaOut 0 r a) := by
  have hm := isDiaMonotone_subordOut_top (r := r) 0 (Or.inl rfl)
  refine ⟨isClosed_diaOfSubord hm.1.1, lemma_4_3_7 hm.1.2,
    diaOut_le_dia fun _ _ h ↦ SubordOutClosure.base h, fun f _ hmono hle ↦
      cSlanted_le_diaOut_closure true false true false false false 0 hm (fun _ _ h ↦ h) hmono hle
        (fun _ ↦ relOfCSlanted_top f) (fun h ↦ Bool.noConfusion h) (fun h ↦ Bool.noConfusion h)
        (fun h ↦ Bool.noConfusion h) (fun h ↦ Bool.noConfusion h)⟩

/-- Proposition 6.1(2): `◇_2` is the largest c-slanted regular map dominated by `◇`. -/
theorem prop_6_1_2 {r : A → A → Prop} :
    (∀ a : A, IsClosed (diaOut 1 r a)) ∧
      (∀ a b : A, diaOut 1 r (a ⊔ b) = diaOut 1 r a ⊔ diaOut 1 r b) ∧
      (∀ a : A, diaOut 1 r a ≤ diaOfSubord r a) ∧
      (∀ f : A → CanonicalExtension A, (∀ a, IsClosed (f a)) →
        (∀ a b, f (a ⊔ b) = f a ⊔ f b) → (∀ a, f a ≤ diaOfSubord r a) →
        ∀ a, f a ≤ diaOut 1 r a) := by
  have hm := isDiaMonotone_subordOut_top (r := r) 1 (Or.inr (Or.inl rfl))
  have hor : SubordOR (subordOut 1 r) := fun _ _ _ h₁ h₂ ↦ SubordOutClosure.or_rule rfl h₁ h₂
  have hmono_out := lemma_4_3_7 hm.1.2
  refine ⟨isClosed_diaOfSubord hm.1.1, fun a b ↦ le_antisymm
      ((lemma_4_4_1_ii hm.1.1 hm.2).mp hor a b)
      (sup_le (hmono_out le_sup_left) (hmono_out le_sup_right)),
    diaOut_le_dia fun _ _ h ↦ SubordOutClosure.base h, fun f _ hreg hle ↦
      cSlanted_le_diaOut_closure true false true true false false 1 hm (fun _ _ h ↦ h)
        (mono_of_sup_eq hreg) hle (fun _ ↦ relOfCSlanted_top f) (fun h ↦ Bool.noConfusion h)
        (fun _ ↦ relOfCSlanted_or hreg) (fun h ↦ Bool.noConfusion h)
        (fun h ↦ Bool.noConfusion h)⟩

/-- Proposition 6.1(3): `◇_3` is the largest c-slanted monotone map satisfying
`f a ≤ f^σ (a ⊓ f a)` and dominated by `◇`. -/
theorem prop_6_1_3 {r : A → A → Prop} :
    (∀ a : A, IsClosed (diaOut 2 r a)) ∧ Monotone (diaOut 2 r) ∧
      (∀ a : A, diaOut 2 r a ≤ slantedDiaSigma (diaOut 2 r) (toCE a ⊓ diaOut 2 r a)) ∧
      (∀ a : A, diaOut 2 r a ≤ diaOfSubord r a) ∧
      (∀ f : A → CanonicalExtension A, (∀ a, IsClosed (f a)) → Monotone f →
        (∀ a, f a ≤ slantedDiaSigma f (toCE a ⊓ f a)) → (∀ a, f a ≤ diaOfSubord r a) →
        ∀ a, f a ≤ diaOut 2 r a) := by
  have hm := isDiaMonotone_subordOut_top (r := r) 2 (Or.inr (Or.inr (Or.inl rfl)))
  have hct : SubordCT (subordOut 2 r) := fun _ _ _ h₁ h₂ ↦ SubordOutClosure.ct rfl h₁ h₂
  refine ⟨isClosed_diaOfSubord hm.1.1, lemma_4_3_7 hm.1.2, (prop_5_1_2_i_dia hm).mp hct,
    diaOut_le_dia fun _ _ h ↦ SubordOutClosure.base h, fun f hcl hmono hfct hle ↦ ?_⟩
  obtain ⟨hm_f, heq_f⟩ := relOfCSlanted_isDiaMonotone hcl hmono
  have hct_f : SubordCT (relOfCSlanted f) := (prop_5_1_2_i_dia hm_f).mpr (by simpa only [heq_f])
  exact cSlanted_le_diaOut_closure true false true false true false 2 hm (fun _ _ h ↦ h)
    hmono hle (fun _ ↦ relOfCSlanted_top f) (fun h ↦ Bool.noConfusion h)
    (fun h ↦ Bool.noConfusion h) (fun _ ↦ hct_f) (fun h ↦ Bool.noConfusion h)

/-- Proposition 6.1(4): `◇_4` is the largest c-slanted regular map satisfying
`f a ≤ f^σ (a ⊓ f a)` and dominated by `◇`. -/
theorem prop_6_1_4 {r : A → A → Prop} :
    (∀ a : A, IsClosed (diaOut 3 r a)) ∧
      (∀ a b : A, diaOut 3 r (a ⊔ b) = diaOut 3 r a ⊔ diaOut 3 r b) ∧
      (∀ a : A, diaOut 3 r a ≤ slantedDiaSigma (diaOut 3 r) (toCE a ⊓ diaOut 3 r a)) ∧
      (∀ a : A, diaOut 3 r a ≤ diaOfSubord r a) ∧
      (∀ f : A → CanonicalExtension A, (∀ a, IsClosed (f a)) →
        (∀ a b, f (a ⊔ b) = f a ⊔ f b) →
        (∀ a, f a ≤ slantedDiaSigma f (toCE a ⊓ f a)) → (∀ a, f a ≤ diaOfSubord r a) →
        ∀ a, f a ≤ diaOut 3 r a) := by
  have hm := isDiaMonotone_subordOut_top (r := r) 3 (Or.inr (Or.inr (Or.inr rfl)))
  have hor : SubordOR (subordOut 3 r) := fun _ _ _ h₁ h₂ ↦ SubordOutClosure.or_rule rfl h₁ h₂
  have hct : SubordCT (subordOut 3 r) := fun _ _ _ h₁ h₂ ↦ SubordOutClosure.ct rfl h₁ h₂
  have hmono_out := lemma_4_3_7 hm.1.2
  refine ⟨isClosed_diaOfSubord hm.1.1, fun a b ↦ le_antisymm
      ((lemma_4_4_1_ii hm.1.1 hm.2).mp hor a b)
      (sup_le (hmono_out le_sup_left) (hmono_out le_sup_right)),
    (prop_5_1_2_i_dia hm).mp hct,
    diaOut_le_dia fun _ _ h ↦ SubordOutClosure.base h, fun f hcl hreg hfct hle ↦ ?_⟩
  have hmono := mono_of_sup_eq hreg
  obtain ⟨hm_f, heq_f⟩ := relOfCSlanted_isDiaMonotone hcl hmono
  have hct_f : SubordCT (relOfCSlanted f) := (prop_5_1_2_i_dia hm_f).mpr (by simpa only [heq_f])
  exact cSlanted_le_diaOut_closure true false true true true false 3 hm (fun _ _ h ↦ h)
    hmono hle (fun _ ↦ relOfCSlanted_top f) (fun h ↦ Bool.noConfusion h)
    (fun _ ↦ relOfCSlanted_or hreg) (fun _ ↦ hct_f) (fun h ↦ Bool.noConfusion h)

/-- Proposition 6.1(5) (repaired with `(AND)` in `prec_5`): for `(SF)` `r`, `◇_5` is the
largest c-slanted normal map dominated by `◇`. -/
theorem prop_6_1_5 {r : A → A → Prop} (hsf : SubordSF r) :
    IsNormalDiaBox (diaOut 4 r) (boxOut 4 r) ∧
      (∀ a : A, diaOut 4 r a ≤ diaOfSubord r a) ∧
      (∀ f : A → CanonicalExtension A, (∀ a, IsClosed (f a)) →
        (∀ a b, f (a ⊔ b) = f a ⊔ f b) → f ⊥ = ⊥ → (∀ a, f a ≤ diaOfSubord r a) →
        ∀ a, f a ≤ diaOut 4 r a) := by
  have hnorm := isNormalSubord_subordOut_bot hsf 4 (Or.inl rfl)
  have hm : IsMonotoneSubord (subordOut 4 r) := ⟨hnorm.1.1.1, hnorm.2.1.1⟩
  refine ⟨(cor_4_5_1_reg_norm hm).2.mp hnorm,
    diaOut_le_dia fun _ _ h ↦ SubordOutClosure.base h, fun f _ hreg hbot hle ↦
      cSlanted_le_diaOut_closure false true true true false false 4 hm.1 (fun _ _ h ↦ h)
        (mono_of_sup_eq hreg) hle (fun h ↦ Bool.noConfusion h)
        (fun _ ↦ relOfCSlanted_bot hbot)
        (fun _ ↦ relOfCSlanted_or hreg) (fun h ↦ Bool.noConfusion h)
        (fun h ↦ Bool.noConfusion h)⟩

/-- Proposition 6.1(6) (repaired with `(AND)` in `prec_6`): for `(SF)` `r`, `◇_6` is the
largest c-slanted normal map dominated by `◇` whose adjoint satisfies `■(a ⊔ ■a) ≤ ■a`. -/
theorem prop_6_1_6 {r : A → A → Prop} (hsf : SubordSF r) :
    IsNormalDiaBox (diaOut 5 r) (boxOut 5 r) ∧
      IsTenseDiaBox (diaOut 5 r) (boxOut 5 r) ∧
      (∀ a : A, slantedBoxPi (boxOut 5 r) (toCE a ⊔ boxOut 5 r a) ≤ boxOut 5 r a) ∧
      (∀ a : A, diaOut 5 r a ≤ diaOfSubord r a) ∧
      (∀ f g : A → CanonicalExtension A, (∀ a, IsClosed (f a)) → (∀ a, IsOpen (g a)) →
        (∀ a b, f (a ⊔ b) = f a ⊔ f b) → f ⊥ = ⊥ →
        (∀ a b, f a ≤ toCE b ↔ toCE a ≤ g b) →
        (∀ a, slantedBoxPi g (toCE a ⊔ g a) ≤ g a) →
        (∀ a, f a ≤ diaOfSubord r a) → ∀ a, f a ≤ diaOut 5 r a) := by
  have hnorm := isNormalSubord_subordOut_bot hsf 5 (Or.inr rfl)
  have hm : IsMonotoneSubord (subordOut 5 r) := ⟨hnorm.1.1.1, hnorm.2.1.1⟩
  have ht := (cor_4_2_1 ⟨hm.1.1.1, hm.2.1.1⟩ hm.1.1.2 hm.1.2).1
  have hdct : SubordDCT (subordOut 5 r) := fun _ _ _ h₁ h₂ ↦ SubordOutClosure.dct rfl h₁ h₂
  refine ⟨(cor_4_5_1_reg_norm hm).2.mp hnorm, ht, (prop_5_1_3_iv hm).mp hdct,
    diaOut_le_dia fun _ _ h ↦ SubordOutClosure.base h,
    fun f g hclf hopg hreg hbot hadj hg_dct hle ↦ ?_⟩
  have hmono_f := mono_of_sup_eq hreg
  obtain ⟨hmd_f, heq_dia⟩ := relOfCSlanted_isDiaMonotone hclf hmono_f
  have hor_f : SubordOR (relOfCSlanted f) := relOfCSlanted_or hreg
  have hbot_f : SubordBot (relOfCSlanted f) := relOfCSlanted_bot hbot
  have hsb_f : SubordSB (relOfCSlanted f) := (lemma3_1_2 _).2 hmd_f.2 |>.1 hbot_f
  have hud_f : SubordUD (relOfCSlanted f) := (lemma3_1_1_sup _).1 hor_f
  have hm_f : IsMonotoneSubord (relOfCSlanted f) :=
    ⟨hmd_f, ⟨⟨⟨hud_f, hsb_f⟩, hmd_f.2⟩, hmd_f.1.2⟩⟩
  have heq_box : boxOfSubord (relOfCSlanted f) = g := funext fun b ↦ le_antisymm
    (iSup₂_le fun a ha ↦ (hadj a b).mp ha)
    ((hopg b).le_isOpen_iff.mpr fun a ha ↦ (lemma_4_1_1_i (r := relOfCSlanted f)
      ((hadj a b).mpr ha)).2)
  have hdct_f : SubordDCT (relOfCSlanted f) :=
    (prop_5_1_3_iv hm_f).mpr (by rw [heq_box]; exact hg_dct)
  exact cSlanted_le_diaOut_closure false true true true false true 5 hm.1 (fun _ _ h ↦ h)
    hmono_f hle (fun h ↦ Bool.noConfusion h) (fun _ ↦ hbot_f) (fun _ ↦ hor_f)
    (fun h ↦ Bool.noConfusion h) (fun _ ↦ hdct_f)

end ClosureLemmas

end SubordOutputs

/-! ### Section 6.1: Output Operators for Precontact and Dual Precontact Algebras -/

section PrecontactAndDualOutputs

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨n, hn⟩
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-- Inductive closure defining the smallest extension `¬ C_i` of `¬ C` closed under
`(⊤)^▷, (SI)^▷, (WO)^▷, (AND)^▷` and optional `(OR)^▷, (CT)^▷` (wrt `r`). -/
inductive PrecontactComplClosure {A : Type*} [Lattice A] [BoundedOrder A]
    (useOR useCT : Bool) (r C : A → A → Prop) : A × A → Prop
  | base {a b : A} : ¬ C a b → PrecontactComplClosure useOR useCT r C (a, b)
  | top_rule : PrecontactComplClosure useOR useCT r C (⊤, ⊥)
  | si {a b c : A} :
      PrecontactComplClosure useOR useCT r C (b, c) → a ≤ b →
      PrecontactComplClosure useOR useCT r C (a, c)
  | wo {a b c : A} :
      PrecontactComplClosure useOR useCT r C (a, c) → b ≤ c →
      PrecontactComplClosure useOR useCT r C (a, b)
  | and_rule {a b c : A} :
      PrecontactComplClosure useOR useCT r C (a, b) →
      PrecontactComplClosure useOR useCT r C (a, c) →
      PrecontactComplClosure useOR useCT r C (a, b ⊔ c)
  | or_rule (h : useOR = true) {a b c : A} :
      PrecontactComplClosure useOR useCT r C (a, c) →
      PrecontactComplClosure useOR useCT r C (b, c) →
      PrecontactComplClosure useOR useCT r C (a ⊔ b, c)
  | ct (h : useCT = true) {a b c : A} :
      r a b → PrecontactComplClosure useOR useCT r C (a ⊓ b, c) →
      PrecontactComplClosure useOR useCT r C (a, c)

/-- The four precontact relations `C_1 .. C_4` whose complements are the smallest extensions
of `¬ C` in Section 6.1 (`prop:output contact`). -/
def precontactOut {A : Type*} [Lattice A] [BoundedOrder A] (i : Fin 4) (r C : A → A → Prop) :
    A → A → Prop :=
  match i with
  | 0 => fun a b ↦ ¬ PrecontactComplClosure false false r C (a, b)
  | 1 => fun a b ↦ ¬ PrecontactComplClosure true false r C (a, b)
  | 2 => fun a b ↦ ¬ PrecontactComplClosure false true (subordOut 2 r) C (a, b)
  | 3 => fun a b ↦ ¬ PrecontactComplClosure true true (subordOut 3 r) C (a, b)

/-- Slanted `▷_i` associated with `precontactOut i r C`. -/
def rtrOut {A : Type u} [Lattice A] [BoundedOrder A] (i : Fin 4) (r C : A → A → Prop) :
    A → CanonicalExtension A :=
  rtrOfPrecontact (precontactOut i r C)

section PrecontactOutputProofs

variable {A : Type u} [Lattice A] [BoundedOrder A]

private lemma precontactComplClosure_subset {useOR useCT : Bool}
    {r C C' : A → A → Prop} (hsub : ∀ a b, ¬ C a b → ¬ C' a b)
    (htop : PrecontactTop C') (hsi : PrecontactSI C') (hwo : PrecontactWO C')
    (hand : PrecontactAND C') (hor : useOR = true → PrecontactOR C')
    (hct : useCT = true → SPCTRight r C')
    {p : A × A} (h : PrecontactComplClosure useOR useCT r C p) : ¬ C' p.1 p.2 := by
  induction h with
  | base hb => exact hsub _ _ hb
  | top_rule => exact htop
  | si _ hle ih => exact hsi ih hle
  | wo _ hle ih => exact hwo ih hle
  | and_rule _ _ ih₁ ih₂ => exact hand ih₁ ih₂
  | or_rule ho _ _ ih₁ ih₂ => exact hor ho ih₁ ih₂
  | ct hc hr _ ih => exact hct hc hr ih

private lemma isRTrAntitone_precontactOut (i : Fin 4) (r C : A → A → Prop) :
    IsRTrAntitone (precontactOut i r C) := by
  have hsi : PrecontactSI (precontactOut i r C) := fun _ _ _ hbc hab h ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      exact h (PrecontactComplClosure.si (not_not.mp hbc) hab)
  have hwo : PrecontactWO (precontactOut i r C) := fun _ _ _ hac hbc h ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      exact h (PrecontactComplClosure.wo (not_not.mp hac) hbc)
  have hand : PrecontactAND (precontactOut i r C) := fun _ _ _ hab hac h ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      exact h (PrecontactComplClosure.and_rule (not_not.mp hab) (not_not.mp hac))
  have htop : PrecontactTop (precontactOut i r C) := fun h ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> exact h PrecontactComplClosure.top_rule
  exact ⟨⟨⟨(lemma3_2_1 _).2.1 hand, (lemma3_2_2 _).1 hsi |>.1 htop⟩, hsi⟩, hwo⟩

private def precontactOfOSlanted (g : A → CanonicalExtension A) : A → A → Prop :=
  fun a b ↦ ¬ toCE b ≤ g a

private lemma precontactOfOSlanted_top (g : A → CanonicalExtension A) :
    PrecontactTop (precontactOfOSlanted g) :=
  not_not.mpr (by rw [toCE_bot]; exact bot_le)

omit [BoundedOrder A] in
private lemma precontactOfOSlanted_or {g : A → CanonicalExtension A}
    (hreg : ∀ a b, g (a ⊔ b) = g a ⊓ g b) : PrecontactOR (precontactOfOSlanted g) :=
  fun _ _ _ h₁ h₂ ↦ by
    simp only [precontactOfOSlanted, not_not, hreg, le_inf_iff] at h₁ h₂ ⊢; exact ⟨h₁, h₂⟩

private lemma precontactOfOSlanted_isRTrAntitone {g : A → CanonicalExtension A}
    (hop : ∀ a, IsOpen (g a)) (hanti : Antitone g) :
    IsRTrAntitone (precontactOfOSlanted g) ∧ rtrOfPrecontact (precontactOfOSlanted g) = g := by
  have htop := precontactOfOSlanted_top g
  have hsi : PrecontactSI (precontactOfOSlanted g) := fun _ _ _ hbc hab ↦
    not_not.mpr ((not_not.mp hbc).trans (hanti hab))
  have hwo : PrecontactWO (precontactOfOSlanted g) := fun _ _ _ hac hbc ↦
    not_not.mpr ((toCE_mono hbc).trans (not_not.mp hac))
  have hand : PrecontactAND (precontactOfOSlanted g) := fun _ _ _ h₁ h₂ ↦ by
    simp only [precontactOfOSlanted, not_not, toCE_sup, sup_le_iff] at h₁ h₂ ⊢
    exact ⟨h₁, h₂⟩
  have hm : IsRTrAntitone (precontactOfOSlanted g) :=
    ⟨⟨⟨(lemma3_2_1 _).2.1 hand, (lemma3_2_2 _).1 hsi |>.1 htop⟩, hsi⟩, hwo⟩
  have heq : rtrOfPrecontact (precontactOfOSlanted g) = g := funext fun a ↦ le_antisymm
    (iSup₂_le fun _ hb ↦ not_not.mp hb)
    ((hop a).le_isOpen_iff.mpr fun b hb ↦
      (lemma_4_1_2_i (C := precontactOfOSlanted g) (not_not.mpr hb)).1)
  exact ⟨hm, heq⟩

private lemma rtr_le_rtrOut {r C : A → A → Prop} {i : Fin 4}
    (hbase : ∀ a b, ¬ C a b → ¬ precontactOut i r C a b) (a : A) :
    rtrOfPrecontact C a ≤ rtrOut i r C a :=
  iSup₂_le fun b hb ↦ (lemma_4_1_2_i (hbase a b hb)).1

private lemma oSlanted_le_rtrOut_closure (useOR useCT : Bool) {r_ct r C : A → A → Prop}
    (i : Fin 4) (hm : IsRTrAntitone (precontactOut i r C))
    (hsub : ∀ a b, ¬ precontactOut i r C a b →
      PrecontactComplClosure useOR useCT r_ct C (a, b))
    {g : A → CanonicalExtension A} (hanti : Antitone g) (hle : ∀ a, rtrOfPrecontact C a ≤ g a)
    (hor : useOR = true → PrecontactOR (precontactOfOSlanted g))
    (hct : useCT = true → SPCTRight r_ct (precontactOfOSlanted g)) :
    ∀ a, rtrOut i r C a ≤ g a := fun a ↦
  (isOpen_rtrOfPrecontact hm.1.1 a).le_isOpen_iff.mpr fun b hb ↦
    not_not.mp <| precontactComplClosure_subset (C' := precontactOfOSlanted g)
      (fun u _ huv ↦ not_not.mpr ((lemma_4_1_2_i huv).1.trans (hle u)))
      (precontactOfOSlanted_top g)
      (fun _ _ _ hbc hab ↦ not_not.mpr ((not_not.mp hbc).trans (hanti hab)))
      (fun _ _ _ hac hbc ↦ not_not.mpr ((toCE_mono hbc).trans (not_not.mp hac)))
      (fun _ _ _ h₁ h₂ ↦ by
        simp only [precontactOfOSlanted, not_not, toCE_sup, sup_le_iff] at h₁ h₂ ⊢
        exact ⟨h₁, h₂⟩)
      hor hct (hsub a b ((lemma_4_1_2_ii hm.1.1 hm.2 a b).mp hb))

omit [BoundedOrder A] in
private lemma anti_of_sup_inf {g : A → CanonicalExtension A}
    (hreg : ∀ a b, g (a ⊔ b) = g a ⊓ g b) : Antitone g := fun a b hab ↦ by
  have h : g b = g a ⊓ g b := by rw [← hreg, sup_eq_right.mpr hab]
  exact h ▸ inf_le_left

/-- Proposition 6.2(1) (`prop:output contact`): `▷_1` is the smallest o-slanted antitone map
dominating `▷`. -/
theorem prop_6_2_1 {r C : A → A → Prop} :
    (∀ a : A, IsOpen (rtrOut 0 r C a)) ∧ Antitone (rtrOut 0 r C) ∧
      (∀ a : A, rtrOfPrecontact C a ≤ rtrOut 0 r C a) ∧
      (∀ g : A → CanonicalExtension A, (∀ a, IsOpen (g a)) → Antitone g →
        (∀ a, rtrOfPrecontact C a ≤ g a) → ∀ a, rtrOut 0 r C a ≤ g a) := by
  have hm := isRTrAntitone_precontactOut (A := A) 0 r C
  refine ⟨isOpen_rtrOfPrecontact hm.1.1, lemma_4_3_9 hm.1.2,
    rtr_le_rtrOut fun _ _ h ↦ not_not.mpr (PrecontactComplClosure.base h),
    fun g _ hanti hle ↦ oSlanted_le_rtrOut_closure false false 0 hm
      (fun _ _ h ↦ not_not.mp h) hanti hle
      (fun h ↦ Bool.noConfusion h) (fun h ↦ Bool.noConfusion h)⟩

/-- Proposition 6.2(2): `▷_2` is the smallest o-slanted regular map dominating `▷`. -/
theorem prop_6_2_2 {r C : A → A → Prop} :
    (∀ a : A, IsOpen (rtrOut 1 r C a)) ∧
      (∀ a b : A, rtrOut 1 r C (a ⊔ b) = rtrOut 1 r C a ⊓ rtrOut 1 r C b) ∧
      (∀ a : A, rtrOfPrecontact C a ≤ rtrOut 1 r C a) ∧
      (∀ g : A → CanonicalExtension A, (∀ a, IsOpen (g a)) →
        (∀ a b, g (a ⊔ b) = g a ⊓ g b) → (∀ a, rtrOfPrecontact C a ≤ g a) →
        ∀ a, rtrOut 1 r C a ≤ g a) := by
  have hm := isRTrAntitone_precontactOut (A := A) 1 r C
  have hor : PrecontactOR (precontactOut 1 r C) := fun _ _ _ h₁ h₂ h ↦
    h (PrecontactComplClosure.or_rule rfl (not_not.mp h₁) (not_not.mp h₂))
  have hanti_out := lemma_4_3_9 hm.1.2
  refine ⟨isOpen_rtrOfPrecontact hm.1.1, fun a b ↦ le_antisymm
      (le_inf (hanti_out le_sup_left) (hanti_out le_sup_right))
      ((lemma_4_4_3_ii hm.1.1 hm.2).mp hor a b),
    rtr_le_rtrOut fun _ _ h ↦ not_not.mpr (PrecontactComplClosure.base h),
    fun g _ hreg hle ↦ oSlanted_le_rtrOut_closure true false 1 hm
      (fun _ _ h ↦ not_not.mp h) (anti_of_sup_inf hreg) hle
      (fun _ ↦ precontactOfOSlanted_or hreg) (fun h ↦ Bool.noConfusion h)⟩

/-- Proposition 6.2(3): `▷_3` is the smallest o-slanted antitone map dominating `▷` and
satisfying `g^π (a ⊓ ◇_3 a) ≤ g a`. -/
theorem prop_6_2_3 {r C : A → A → Prop} :
    (∀ a : A, IsOpen (rtrOut 2 r C a)) ∧ Antitone (rtrOut 2 r C) ∧
      (∀ a : A, slantedRTrPi (rtrOut 2 r C) (toCE a ⊓ diaOut 2 r a) ≤ rtrOut 2 r C a) ∧
      (∀ a : A, rtrOfPrecontact C a ≤ rtrOut 2 r C a) ∧
      (∀ g : A → CanonicalExtension A, (∀ a, IsOpen (g a)) → Antitone g →
        (∀ a, slantedRTrPi g (toCE a ⊓ diaOut 2 r a) ≤ g a) →
        (∀ a, rtrOfPrecontact C a ≤ g a) → ∀ a, rtrOut 2 r C a ≤ g a) := by
  have hm_C := isRTrAntitone_precontactOut (A := A) 2 r C
  have hm_r := isDiaMonotone_subordOut_top (r := r) 2 (Or.inr (Or.inr (Or.inl rfl)))
  have hct : SPCTRight (subordOut 2 r) (precontactOut 2 r C) := fun _ _ _ hr hc h ↦
    h (PrecontactComplClosure.ct rfl hr (not_not.mp hc))
  refine ⟨isOpen_rtrOfPrecontact hm_C.1.1, lemma_4_3_9 hm_C.1.2,
    (prop_5_6_2_i hm_r hm_C).mp hct,
    rtr_le_rtrOut fun _ _ h ↦ not_not.mpr (PrecontactComplClosure.base h),
    fun g hop hanti hgct hle ↦ ?_⟩
  obtain ⟨hm_g, heq_g⟩ := precontactOfOSlanted_isRTrAntitone hop hanti
  have hct_g : SPCTRight (subordOut 2 r) (precontactOfOSlanted g) :=
    (prop_5_6_2_i hm_r hm_g).mpr (by rw [heq_g]; exact hgct)
  exact oSlanted_le_rtrOut_closure false true 2 hm_C (fun _ _ h ↦ not_not.mp h) hanti hle
    (fun h ↦ Bool.noConfusion h) (fun _ ↦ hct_g)

/-- Proposition 6.2(4): `▷_4` is the smallest o-slanted regular map dominating `▷` and
satisfying `g^π (a ⊓ ◇_4 a) ≤ g a`. -/
theorem prop_6_2_4 {r C : A → A → Prop} :
    (∀ a : A, IsOpen (rtrOut 3 r C a)) ∧
      (∀ a b : A, rtrOut 3 r C (a ⊔ b) = rtrOut 3 r C a ⊓ rtrOut 3 r C b) ∧
      (∀ a : A, slantedRTrPi (rtrOut 3 r C) (toCE a ⊓ diaOut 3 r a) ≤ rtrOut 3 r C a) ∧
      (∀ a : A, rtrOfPrecontact C a ≤ rtrOut 3 r C a) ∧
      (∀ g : A → CanonicalExtension A, (∀ a, IsOpen (g a)) →
        (∀ a b, g (a ⊔ b) = g a ⊓ g b) →
        (∀ a, slantedRTrPi g (toCE a ⊓ diaOut 3 r a) ≤ g a) →
        (∀ a, rtrOfPrecontact C a ≤ g a) → ∀ a, rtrOut 3 r C a ≤ g a) := by
  have hm_C := isRTrAntitone_precontactOut (A := A) 3 r C
  have hm_r := isDiaMonotone_subordOut_top (r := r) 3 (Or.inr (Or.inr (Or.inr rfl)))
  have hor : PrecontactOR (precontactOut 3 r C) := fun _ _ _ h₁ h₂ h ↦
    h (PrecontactComplClosure.or_rule rfl (not_not.mp h₁) (not_not.mp h₂))
  have hct : SPCTRight (subordOut 3 r) (precontactOut 3 r C) := fun _ _ _ hr hc h ↦
    h (PrecontactComplClosure.ct rfl hr (not_not.mp hc))
  have hanti_out := lemma_4_3_9 hm_C.1.2
  refine ⟨isOpen_rtrOfPrecontact hm_C.1.1, fun a b ↦ le_antisymm
      (le_inf (hanti_out le_sup_left) (hanti_out le_sup_right))
      ((lemma_4_4_3_ii hm_C.1.1 hm_C.2).mp hor a b),
    (prop_5_6_2_i hm_r hm_C).mp hct,
    rtr_le_rtrOut fun _ _ h ↦ not_not.mpr (PrecontactComplClosure.base h),
    fun g hop hreg hgct hle ↦ ?_⟩
  have hanti := anti_of_sup_inf hreg
  obtain ⟨hm_g, heq_g⟩ := precontactOfOSlanted_isRTrAntitone hop hanti
  have hct_g : SPCTRight (subordOut 3 r) (precontactOfOSlanted g) :=
    (prop_5_6_2_i hm_r hm_g).mpr (by rw [heq_g]; exact hgct)
  exact oSlanted_le_rtrOut_closure true true 3 hm_C (fun _ _ h ↦ not_not.mp h) hanti hle
    (fun _ ↦ precontactOfOSlanted_or hreg) (fun _ ↦ hct_g)

end PrecontactOutputProofs

/-- Inductive closure defining the smallest extension `¬ D_i` of `¬ D` closed under
`(⊤)^◁, (SI)^◁, (WO)^◁, (AND)^◁` and optional `(OR)^◁, (CT)^◁` (wrt `coimp` and `r`). -/
inductive DualPrecontactComplClosure {A : Type*} [Lattice A] [BoundedOrder A]
    (useOR useCT : Bool) (coimp : A → A → A) (r D : A → A → Prop) : A × A → Prop
  | base {a b : A} : ¬ D a b → DualPrecontactComplClosure useOR useCT coimp r D (a, b)
  | top_rule : DualPrecontactComplClosure useOR useCT coimp r D (⊥, ⊤)
  | si {a b c : A} : a ≤ b →
      DualPrecontactComplClosure useOR useCT coimp r D (a, c) →
      DualPrecontactComplClosure useOR useCT coimp r D (b, c)
  | wo {a b c : A} :
      DualPrecontactComplClosure useOR useCT coimp r D (a, c) → c ≤ b →
      DualPrecontactComplClosure useOR useCT coimp r D (a, b)
  | and_rule {a b c : A} :
      DualPrecontactComplClosure useOR useCT coimp r D (a, b) →
      DualPrecontactComplClosure useOR useCT coimp r D (a, c) →
      DualPrecontactComplClosure useOR useCT coimp r D (a, b ⊓ c)
  | or_rule (h : useOR = true) {a b c : A} :
      DualPrecontactComplClosure useOR useCT coimp r D (a, c) →
      DualPrecontactComplClosure useOR useCT coimp r D (b, c) →
      DualPrecontactComplClosure useOR useCT coimp r D (a ⊓ b, c)
  | ct (h : useCT = true) {a b c : A} :
      DualPrecontactComplClosure useOR useCT coimp r D (a, b) →
      r (coimp b a) c →
      DualPrecontactComplClosure useOR useCT coimp r D (a, c)

/-- Bounded-lattice dual precontact output relations `D_1` (`useOR = false`) and `D_2`
(`useOR = true`) in Section 6.1 (`prop:output dual contact`), requiring no co-implication. -/
def dualPrecontactOutBase {A : Type*} [Lattice A] [BoundedOrder A] (useOR : Bool)
    (D : A → A → Prop) : A → A → Prop :=
  fun a b ↦ ¬ DualPrecontactComplClosure useOR false (fun x _ ↦ x) D D (a, b)

/-- Slanted `◁_1` (`useOR = false`) and `◁_2` (`useOR = true`) on a bounded lattice `A`. -/
def ltrOutBase {A : Type u} [Lattice A] [BoundedOrder A] (useOR : Bool)
    (D : A → A → Prop) : A → CanonicalExtension A :=
  ltrOfDualPrecontact (dualPrecontactOutBase useOR D)

/-- The four dual precontact relations `D_1 .. D_4` in Section 6.1 (`prop:output dual contact`). -/
def dualPrecontactOut {A : Type*} [CoheytingAlgebra A] (i : Fin 4) (r D : A → A → Prop) :
    A → A → Prop :=
  match i with
  | 0 => fun a b ↦ ¬ DualPrecontactComplClosure false false (· \ ·) r D (a, b)
  | 1 => fun a b ↦ ¬ DualPrecontactComplClosure true false (· \ ·) r D (a, b)
  | 2 => fun a b ↦ ¬ DualPrecontactComplClosure false true (· \ ·) (subordOut 2 r) D (a, b)
  | 3 => fun a b ↦ ¬ DualPrecontactComplClosure true true (· \ ·) (subordOut 3 r) D (a, b)

/-- Slanted `◁_i` associated with `dualPrecontactOut i r D`. -/
def ltrOut {A : Type u} [CoheytingAlgebra A] (i : Fin 4) (r D : A → A → Prop) :
    A → CanonicalExtension A :=
  ltrOfDualPrecontact (dualPrecontactOut i r D)

section DualPrecontactOutputLatticeProofs

variable {A : Type u} [Lattice A] [BoundedOrder A]

private lemma dualPrecontactComplClosure_subset {useOR useCT : Bool}
    {coimp : A → A → A} {r D D' : A → A → Prop} (hsub : ∀ a b, ¬ D a b → ¬ D' a b)
    (htop : DualPrecontactTop D') (hsi : DualPrecontactSI D') (hwo : DualPrecontactWO D')
    (hand : DualPrecontactAND D') (hor : useOR = true → DualPrecontactOR D')
    (hct : useCT = true → DualPrecontactCT coimp r D')
    {p : A × A} (h : DualPrecontactComplClosure useOR useCT coimp r D p) : ¬ D' p.1 p.2 := by
  induction h with
  | base hb => exact hsub _ _ hb
  | top_rule => exact htop
  | si hle _ ih => exact hsi hle ih
  | wo _ hle ih => exact hwo ih hle
  | and_rule _ _ ih₁ ih₂ => exact hand ih₁ ih₂
  | or_rule ho _ _ ih₁ ih₂ => exact hor ho ih₁ ih₂
  | ct hc _ hr ih => exact hct hc ih hr

private lemma dualPrecontactComplClosure_false_iff {useOR : Bool}
    {coimp₁ coimp₂ : A → A → A} {r₁ r₂ D : A → A → Prop} {p : A × A} :
    DualPrecontactComplClosure useOR false coimp₁ r₁ D p ↔
      DualPrecontactComplClosure useOR false coimp₂ r₂ D p := by
  constructor <;>
    (intro h; induction h with
      | base hb => exact .base hb
      | top_rule => exact .top_rule
      | si hle _ ih => exact .si hle ih
      | wo _ hle ih => exact .wo ih hle
      | and_rule _ _ ih₁ ih₂ => exact .and_rule ih₁ ih₂
      | or_rule ho _ _ ih₁ ih₂ => exact .or_rule ho ih₁ ih₂
      | ct hc => exact Bool.noConfusion hc)

private def dualPrecontactOfCSlanted (f : A → CanonicalExtension A) : A → A → Prop :=
  fun a b ↦ ¬ f a ≤ toCE b

private lemma dualPrecontactOfCSlanted_top (f : A → CanonicalExtension A) :
    DualPrecontactTop (dualPrecontactOfCSlanted f) :=
  not_not.mpr (by rw [toCE_top]; exact le_top)

omit [BoundedOrder A] in
private lemma dualPrecontactOfCSlanted_or {f : A → CanonicalExtension A}
    (hreg : ∀ a b, f (a ⊓ b) = f a ⊔ f b) : DualPrecontactOR (dualPrecontactOfCSlanted f) :=
  fun _ _ _ h₁ h₂ ↦ by
    simp only [dualPrecontactOfCSlanted, not_not, hreg, sup_le_iff] at h₁ h₂ ⊢; exact ⟨h₁, h₂⟩

private lemma dualPrecontactOfCSlanted_isLTrAntitone {f : A → CanonicalExtension A}
    (hcl : ∀ a, IsClosed (f a)) (hanti : Antitone f) :
    IsLTrAntitone (dualPrecontactOfCSlanted f) ∧
      ltrOfDualPrecontact (dualPrecontactOfCSlanted f) = f := by
  have htop := dualPrecontactOfCSlanted_top f
  have hsi : DualPrecontactSI (dualPrecontactOfCSlanted f) := fun _ _ _ hab ha ↦
    not_not.mpr ((hanti hab).trans (not_not.mp ha))
  have hwo : DualPrecontactWO (dualPrecontactOfCSlanted f) := fun _ _ _ hac hcb ↦
    not_not.mpr ((not_not.mp hac).trans (toCE_mono hcb))
  have hand : DualPrecontactAND (dualPrecontactOfCSlanted f) := fun _ _ _ h₁ h₂ ↦ by
    simp only [dualPrecontactOfCSlanted, not_not, toCE_inf, le_inf_iff] at h₁ h₂ ⊢
    exact ⟨h₁, h₂⟩
  have hm : IsLTrAntitone (dualPrecontactOfCSlanted f) :=
    ⟨⟨⟨(lemma3_3_1 _).2.1 hand, (lemma3_3_2 _).1 hsi |>.1 htop⟩, hsi⟩, hwo⟩
  have heq : ltrOfDualPrecontact (dualPrecontactOfCSlanted f) = f := funext fun a ↦ le_antisymm
    ((hcl a).le_isClosed_iff.mpr fun b hb ↦
      (lemma_4_1_3_i (D := dualPrecontactOfCSlanted f) (not_not.mpr hb)).1)
    (le_iInf₂ fun _ hb ↦ not_not.mp hb)
  exact ⟨hm, heq⟩

omit [BoundedOrder A] in
private lemma anti_of_inf_sup {f : A → CanonicalExtension A}
    (hreg : ∀ a b, f (a ⊓ b) = f a ⊔ f b) : Antitone f := fun a b hab ↦ by
  have h : f a = f a ⊔ f b := by rw [← hreg, inf_eq_left.mpr hab]
  exact h ▸ le_sup_right

private lemma isLTrAntitone_dualPrecontactOutBase (useOR : Bool) (D : A → A → Prop) :
    IsLTrAntitone (dualPrecontactOutBase useOR D) := by
  have hsi : DualPrecontactSI (dualPrecontactOutBase useOR D) := fun _ _ _ hab hac h ↦
    h (DualPrecontactComplClosure.si hab (not_not.mp hac))
  have hwo : DualPrecontactWO (dualPrecontactOutBase useOR D) := fun _ _ _ hac hcb h ↦
    h (DualPrecontactComplClosure.wo (not_not.mp hac) hcb)
  have hand : DualPrecontactAND (dualPrecontactOutBase useOR D) := fun _ _ _ hab hac h ↦
    h (DualPrecontactComplClosure.and_rule (not_not.mp hab) (not_not.mp hac))
  have htop : DualPrecontactTop (dualPrecontactOutBase useOR D) := fun h ↦
    h DualPrecontactComplClosure.top_rule
  exact ⟨⟨⟨(lemma3_3_1 _).2.1 hand, (lemma3_3_2 _).1 hsi |>.1 htop⟩, hsi⟩, hwo⟩

private lemma cSlanted_le_ltrOfDualPrecontact_closure (useOR useCT : Bool)
    {coimp : A → A → A} {r_ct D D_out : A → A → Prop} (hm : IsLTrAntitone D_out)
    (hsub : ∀ a b, ¬ D_out a b → DualPrecontactComplClosure useOR useCT coimp r_ct D (a, b))
    {f : A → CanonicalExtension A} (hanti : Antitone f) (hle : ∀ a, f a ≤ ltrOfDualPrecontact D a)
    (hor : useOR = true → DualPrecontactOR (dualPrecontactOfCSlanted f))
    (hct : useCT = true → DualPrecontactCT coimp r_ct (dualPrecontactOfCSlanted f)) :
    ∀ a, f a ≤ ltrOfDualPrecontact D_out a := fun a ↦
  (isClosed_ltrOfDualPrecontact hm.1.1 a).le_isClosed_iff.mpr fun b hb ↦
    not_not.mp <| dualPrecontactComplClosure_subset (D' := dualPrecontactOfCSlanted f)
      (fun u _ huv ↦ not_not.mpr ((hle u).trans (lemma_4_1_3_i huv).1))
      (dualPrecontactOfCSlanted_top f)
      (fun _ _ _ hab ha ↦ not_not.mpr ((hanti hab).trans (not_not.mp ha)))
      (fun _ _ _ hac hcb ↦ not_not.mpr ((not_not.mp hac).trans (toCE_mono hcb)))
      (fun _ _ _ h₁ h₂ ↦ by
        simp only [dualPrecontactOfCSlanted, not_not, toCE_inf, le_inf_iff] at h₁ h₂ ⊢
        exact ⟨h₁, h₂⟩)
      hor hct (hsub a b ((lemma_4_1_3_ii hm.1.1 hm.2 a b).mp hb))

/-- Proposition 6.3(1) (`prop:output dual contact`) on any bounded lattice `A`: `◁_1` is the
largest c-slanted antitone map dominated by `◁`. -/
theorem prop_6_3_1_lattice {D : A → A → Prop} :
    (∀ a : A, IsClosed (ltrOutBase false D a)) ∧ Antitone (ltrOutBase false D) ∧
      (∀ a : A, ltrOutBase false D a ≤ ltrOfDualPrecontact D a) ∧
      (∀ f : A → CanonicalExtension A, (∀ a, IsClosed (f a)) → Antitone f →
        (∀ a, f a ≤ ltrOfDualPrecontact D a) → ∀ a, f a ≤ ltrOutBase false D a) := by
  have hm := isLTrAntitone_dualPrecontactOutBase (A := A) false D
  refine ⟨isClosed_ltrOfDualPrecontact hm.1.1, lemma_4_3_11 hm.1.2,
    fun _ ↦ le_iInf₂ fun _ hb ↦
      (lemma_4_1_3_i (not_not.mpr (DualPrecontactComplClosure.base hb))).1,
    fun _ _ hanti hle ↦ cSlanted_le_ltrOfDualPrecontact_closure false false hm
      (fun _ _ h ↦ not_not.mp h) hanti hle
      (fun h ↦ Bool.noConfusion h) (fun h ↦ Bool.noConfusion h)⟩

/-- Proposition 6.3(2) (`prop:output dual contact`) on any bounded lattice `A`: `◁_2` is the
largest c-slanted regular map dominated by `◁`. -/
theorem prop_6_3_2_lattice {D : A → A → Prop} :
    (∀ a : A, IsClosed (ltrOutBase true D a)) ∧
      (∀ a b : A, ltrOutBase true D (a ⊓ b) = ltrOutBase true D a ⊔ ltrOutBase true D b) ∧
      (∀ a : A, ltrOutBase true D a ≤ ltrOfDualPrecontact D a) ∧
      (∀ f : A → CanonicalExtension A, (∀ a, IsClosed (f a)) →
        (∀ a b, f (a ⊓ b) = f a ⊔ f b) → (∀ a, f a ≤ ltrOfDualPrecontact D a) →
        ∀ a, f a ≤ ltrOutBase true D a) := by
  have hm := isLTrAntitone_dualPrecontactOutBase (A := A) true D
  have hor : DualPrecontactOR (dualPrecontactOutBase true D) := fun _ _ _ h₁ h₂ h ↦
    h (DualPrecontactComplClosure.or_rule rfl (not_not.mp h₁) (not_not.mp h₂))
  have hanti_out := lemma_4_3_11 hm.1.2
  refine ⟨isClosed_ltrOfDualPrecontact hm.1.1, fun a b ↦ le_antisymm
      ((lemma_4_4_5_ii hm.1.1 hm.2).mp hor a b)
      (sup_le (hanti_out inf_le_left) (hanti_out inf_le_right)),
    fun _ ↦ le_iInf₂ fun _ hb ↦
      (lemma_4_1_3_i (not_not.mpr (DualPrecontactComplClosure.base hb))).1,
    fun _ _ hreg hle ↦ cSlanted_le_ltrOfDualPrecontact_closure true false hm
      (fun _ _ h ↦ not_not.mp h) (anti_of_inf_sup hreg) hle
      (fun _ ↦ dualPrecontactOfCSlanted_or hreg) (fun h ↦ Bool.noConfusion h)⟩

end DualPrecontactOutputLatticeProofs

section DualPrecontactOutputProofs

variable {A : Type u} [CoheytingAlgebra A]

@[simp]
theorem dualPrecontactOut_zero_eq (r D : A → A → Prop) :
    dualPrecontactOut 0 r D = dualPrecontactOutBase false D :=
  funext fun _ ↦ funext fun _ ↦ propext (not_congr dualPrecontactComplClosure_false_iff)

@[simp]
theorem dualPrecontactOut_one_eq (r D : A → A → Prop) :
    dualPrecontactOut 1 r D = dualPrecontactOutBase true D :=
  funext fun _ ↦ funext fun _ ↦ propext (not_congr dualPrecontactComplClosure_false_iff)

@[simp]
theorem ltrOut_zero_eq (r D : A → A → Prop) :
    ltrOut 0 r D = ltrOutBase false D := by
  simp only [ltrOut, dualPrecontactOut_zero_eq, ltrOutBase]

@[simp]
theorem ltrOut_one_eq (r D : A → A → Prop) :
    ltrOut 1 r D = ltrOutBase true D := by
  simp only [ltrOut, dualPrecontactOut_one_eq, ltrOutBase]

private lemma isLTrAntitone_dualPrecontactOut (i : Fin 4) (r D : A → A → Prop) :
    IsLTrAntitone (dualPrecontactOut i r D) := by
  have hsi : DualPrecontactSI (dualPrecontactOut i r D) := fun _ _ _ hab hac h ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      exact h (DualPrecontactComplClosure.si hab (not_not.mp hac))
  have hwo : DualPrecontactWO (dualPrecontactOut i r D) := fun _ _ _ hac hcb h ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      exact h (DualPrecontactComplClosure.wo (not_not.mp hac) hcb)
  have hand : DualPrecontactAND (dualPrecontactOut i r D) := fun _ _ _ hab hac h ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      exact h (DualPrecontactComplClosure.and_rule (not_not.mp hab) (not_not.mp hac))
  have htop : DualPrecontactTop (dualPrecontactOut i r D) := fun h ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> exact h DualPrecontactComplClosure.top_rule
  exact ⟨⟨⟨(lemma3_3_1 _).2.1 hand, (lemma3_3_2 _).1 hsi |>.1 htop⟩, hsi⟩, hwo⟩

private lemma ltrOut_le_ltr {r D : A → A → Prop} {i : Fin 4}
    (hbase : ∀ a b, ¬ D a b → ¬ dualPrecontactOut i r D a b) (a : A) :
    ltrOut i r D a ≤ ltrOfDualPrecontact D a :=
  le_iInf₂ fun b hb ↦ (lemma_4_1_3_i (hbase a b hb)).1

private lemma cSlanted_le_ltrOut_closure (useOR useCT : Bool) {r_ct r D : A → A → Prop}
    (i : Fin 4) (hm : IsLTrAntitone (dualPrecontactOut i r D))
    (hsub : ∀ a b, ¬ dualPrecontactOut i r D a b →
      DualPrecontactComplClosure useOR useCT (· \ ·) r_ct D (a, b))
    {f : A → CanonicalExtension A} (hanti : Antitone f) (hle : ∀ a, f a ≤ ltrOfDualPrecontact D a)
    (hor : useOR = true → DualPrecontactOR (dualPrecontactOfCSlanted f))
    (hct : useCT = true → DualPrecontactCT (· \ ·) r_ct (dualPrecontactOfCSlanted f)) :
    ∀ a, f a ≤ ltrOut i r D a :=
  cSlanted_le_ltrOfDualPrecontact_closure useOR useCT hm hsub hanti hle hor hct

/-- Proposition 6.3(1) (`prop:output dual contact`; see `prop_6_3_1_lattice` for the general
bounded-lattice version without `CoheytingAlgebra`): `◁_1` is the largest c-slanted antitone map
dominated by `◁`. -/
theorem prop_6_3_1 {r D : A → A → Prop} :
    (∀ a : A, IsClosed (ltrOut 0 r D a)) ∧ Antitone (ltrOut 0 r D) ∧
      (∀ a : A, ltrOut 0 r D a ≤ ltrOfDualPrecontact D a) ∧
      (∀ f : A → CanonicalExtension A, (∀ a, IsClosed (f a)) → Antitone f →
        (∀ a, f a ≤ ltrOfDualPrecontact D a) → ∀ a, f a ≤ ltrOut 0 r D a) := by
  simpa only [ltrOut_zero_eq] using prop_6_3_1_lattice (A := A) (D := D)

/-- Proposition 6.3(2) (`prop:output dual contact`; see `prop_6_3_2_lattice` for the general
bounded-lattice version without `CoheytingAlgebra`): `◁_2` is the largest c-slanted regular map
dominated by `◁`. -/
theorem prop_6_3_2 {r D : A → A → Prop} :
    (∀ a : A, IsClosed (ltrOut 1 r D a)) ∧
      (∀ a b : A, ltrOut 1 r D (a ⊓ b) = ltrOut 1 r D a ⊔ ltrOut 1 r D b) ∧
      (∀ a : A, ltrOut 1 r D a ≤ ltrOfDualPrecontact D a) ∧
      (∀ f : A → CanonicalExtension A, (∀ a, IsClosed (f a)) →
        (∀ a b, f (a ⊓ b) = f a ⊔ f b) → (∀ a, f a ≤ ltrOfDualPrecontact D a) →
        ∀ a, f a ≤ ltrOut 1 r D a) := by
  simpa only [ltrOut_one_eq] using prop_6_3_2_lattice (A := A) (D := D)

/-- Proposition 6.3(3): `◁_3` is the largest c-slanted antitone map dominated by `◁` and
satisfying `f a ≤ ◇_3^σ (f a \ a)`. -/
theorem prop_6_3_3 {r D : A → A → Prop} :
    (∀ a : A, IsClosed (ltrOut 2 r D a)) ∧ Antitone (ltrOut 2 r D) ∧
      (∀ a : A, ltrOut 2 r D a ≤ slantedDiaSigma (diaOut 2 r) (ltrOut 2 r D a \ toCE a)) ∧
      (∀ a : A, ltrOut 2 r D a ≤ ltrOfDualPrecontact D a) ∧
      (∀ f : A → CanonicalExtension A, (∀ a, IsClosed (f a)) → Antitone f →
        (∀ a, f a ≤ slantedDiaSigma (diaOut 2 r) (f a \ toCE a)) →
        (∀ a, f a ≤ ltrOfDualPrecontact D a) → ∀ a, f a ≤ ltrOut 2 r D a) := by
  have hm_D := isLTrAntitone_dualPrecontactOut (A := A) 2 r D
  have hm_r := isDiaMonotone_subordOut_top (r := r) 2 (Or.inr (Or.inr (Or.inl rfl)))
  have hct : DualPrecontactCT (· \ ·) (subordOut 2 r) (dualPrecontactOut 2 r D) :=
    fun _ _ _ hd hr h ↦ h (DualPrecontactComplClosure.ct rfl (not_not.mp hd) hr)
  refine ⟨isClosed_ltrOfDualPrecontact hm_D.1.1, lemma_4_3_11 hm_D.1.2,
    (prop_5_6_5_i hm_r hm_D).mp hct,
    ltrOut_le_ltr fun _ _ h ↦ not_not.mpr (DualPrecontactComplClosure.base h),
    fun f hcl hanti hfct hle ↦ ?_⟩
  obtain ⟨hm_f, heq_f⟩ := dualPrecontactOfCSlanted_isLTrAntitone hcl hanti
  have hct_f : DualPrecontactCT (· \ ·) (subordOut 2 r) (dualPrecontactOfCSlanted f) :=
    (prop_5_6_5_i hm_r hm_f).mpr (by rw [heq_f]; exact hfct)
  exact cSlanted_le_ltrOut_closure false true 2 hm_D (fun _ _ h ↦ not_not.mp h) hanti hle
    (fun h ↦ Bool.noConfusion h) (fun _ ↦ hct_f)

/-- Proposition 6.3(4): `◁_4` is the largest c-slanted regular map dominated by `◁` and
satisfying `f a ≤ ◇_4^σ (f a \ a)`. -/
theorem prop_6_3_4 {r D : A → A → Prop} :
    (∀ a : A, IsClosed (ltrOut 3 r D a)) ∧
      (∀ a b : A, ltrOut 3 r D (a ⊓ b) = ltrOut 3 r D a ⊔ ltrOut 3 r D b) ∧
      (∀ a : A, ltrOut 3 r D a ≤ slantedDiaSigma (diaOut 3 r) (ltrOut 3 r D a \ toCE a)) ∧
      (∀ a : A, ltrOut 3 r D a ≤ ltrOfDualPrecontact D a) ∧
      (∀ f : A → CanonicalExtension A, (∀ a, IsClosed (f a)) →
        (∀ a b, f (a ⊓ b) = f a ⊔ f b) →
        (∀ a, f a ≤ slantedDiaSigma (diaOut 3 r) (f a \ toCE a)) →
        (∀ a, f a ≤ ltrOfDualPrecontact D a) → ∀ a, f a ≤ ltrOut 3 r D a) := by
  have hm_D := isLTrAntitone_dualPrecontactOut (A := A) 3 r D
  have hm_r := isDiaMonotone_subordOut_top (r := r) 3 (Or.inr (Or.inr (Or.inr rfl)))
  have hor : DualPrecontactOR (dualPrecontactOut 3 r D) := fun _ _ _ h₁ h₂ h ↦
    h (DualPrecontactComplClosure.or_rule rfl (not_not.mp h₁) (not_not.mp h₂))
  have hct : DualPrecontactCT (· \ ·) (subordOut 3 r) (dualPrecontactOut 3 r D) :=
    fun _ _ _ hd hr h ↦ h (DualPrecontactComplClosure.ct rfl (not_not.mp hd) hr)
  have hanti_out := lemma_4_3_11 hm_D.1.2
  refine ⟨isClosed_ltrOfDualPrecontact hm_D.1.1, fun a b ↦ le_antisymm
      ((lemma_4_4_5_ii hm_D.1.1 hm_D.2).mp hor a b)
      (sup_le (hanti_out inf_le_left) (hanti_out inf_le_right)),
    (prop_5_6_5_i hm_r hm_D).mp hct,
    ltrOut_le_ltr fun _ _ h ↦ not_not.mpr (DualPrecontactComplClosure.base h),
    fun f hcl hreg hfct hle ↦ ?_⟩
  have hanti := anti_of_inf_sup hreg
  obtain ⟨hm_f, heq_f⟩ := dualPrecontactOfCSlanted_isLTrAntitone hcl hanti
  have hct_f : DualPrecontactCT (· \ ·) (subordOut 3 r) (dualPrecontactOfCSlanted f) :=
    (prop_5_6_5_i hm_r hm_f).mpr (by rw [heq_f]; exact hfct)
  exact cSlanted_le_ltrOut_closure true true 3 hm_D (fun _ _ h ↦ not_not.mp h) hanti hle
    (fun _ ↦ dualPrecontactOfCSlanted_or hreg) (fun _ ↦ hct_f)

end DualPrecontactOutputProofs

end PrecontactAndDualOutputs

/-! ### Section 6.2: Algebraizing Static Positive Permissions -/

section StaticPositivePermissions

/-- Intersection-closedness of a property `P` of binary relations (satisfied by every universal
Horn closure rule such as `(SI), (WO), (AND), (OR)`). -/
def IsInterClosed {A : Type*} (P : (A → A → Prop) → Prop) : Prop :=
  ∀ S : Set (A → A → Prop), (∀ s ∈ S, P s) → P (fun x y ↦ ∀ s ∈ S, s x y)

/-- Smallest extension `s_0^{(P)}` of `s_0` satisfying `P`. -/
def smallestRelExt {A : Type*} (P : (A → A → Prop) → Prop) (s₀ : A → A → Prop) :
    A → A → Prop :=
  fun x y ↦ ∀ s : A → A → Prop, P s → (∀ u v, s₀ u v → s u v) → s x y

theorem subset_smallestRelExt {A : Type*} (P : (A → A → Prop) → Prop) (s₀ : A → A → Prop)
    {x y : A} (h : s₀ x y) : smallestRelExt P s₀ x y :=
  fun _ _ hsub ↦ hsub x y h

theorem smallestRelExt_satisfies {A : Type*} {P : (A → A → Prop) → Prop}
    (hP : IsInterClosed P) (s₀ : A → A → Prop) : P (smallestRelExt P s₀) := by
  have heq : (fun x y ↦ ∀ s ∈ {s : A → A → Prop | P s ∧ ∀ u v, s₀ u v → s u v}, s x y) =
      smallestRelExt P s₀ :=
    funext fun _ ↦ funext fun _ ↦ propext
      ⟨fun h s hp hsub ↦ h s ⟨hp, hsub⟩, fun h s ⟨hp, hsub⟩ ↦ h s hp hsub⟩
  rw [← heq]
  exact hP {s : A → A → Prop | P s ∧ ∀ u v, s₀ u v → s u v} fun _ hs ↦ hs.1

theorem smallestRelExt_mono {A : Type*} (P : (A → A → Prop) → Prop) {s₁ s₂ : A → A → Prop}
    (hsub : ∀ x y, s₁ x y → s₂ x y) :
    ∀ x y, smallestRelExt P s₁ x y → smallestRelExt P s₂ x y :=
  fun _ _ h₁ s hs hs₂ ↦ h₁ s hs fun u v hu ↦ hs₂ u v (hsub u v hu)

/-- `r_{(a,b)}^{(P)}`: smallest extension of `r ∪ {(a, b)}` satisfying `P`. -/
def addPairExt {A : Type*} (P : (A → A → Prop) → Prop) (r : A → A → Prop) (a b : A) :
    A → A → Prop :=
  smallestRelExt P (fun u v ↦ r u v ∨ (u = a ∧ v = b))

/-- Static positive permission system `S^{(R)}(≺, C)` (Definition 6.4). -/
def staticPosPerm {A : Type*} (P : (A → A → Prop) → Prop) (r C : A → A → Prop) :
    A → A → Prop :=
  fun x y ↦ (∃ a b : A, C a b ∧ addPairExt P r a b x y) ∨
    (¬ (∃ a b : A, C a b) ∧ smallestRelExt P r x y)

/-- Definition 6.5(1): `(R)`-cross-incoherence of an `Alg(L)`-based sp-algebra `(A, r, C)`. -/
def IsCrossIncoherent {L : Language.{u, v}} {P : Type w} (R : SetFmlaRelation L P)
    (A : Type*) [L.Structure A] (Q : (A → A → Prop) → Prop) (r C : A → A → Prop) : Prop :=
  ∃ a b c : A, r a b ∧ staticPosPerm Q r C a c ∧
    genLFilter R A {a} ≠ Set.univ ∧ genLFilter R A {b, c} = Set.univ

/-- Definition 6.5(1): `(R)`-cross-coherence `¬ IsCrossIncoherent`. -/
def IsCrossCoherent {L : Language.{u, v}} {P : Type w} (R : SetFmlaRelation L P)
    (A : Type*) [L.Structure A] (Q : (A → A → Prop) → Prop) (r C : A → A → Prop) : Prop :=
  ¬ IsCrossIncoherent R A Q r C

/-- Definition 6.5(2): `(R)`-updirectedness of `(A, r, C)`. -/
def IsRelUpdirected {A : Type*} (P : (A → A → Prop) → Prop) (r C : A → A → Prop) : Prop :=
  ∀ ⦃a b c d : A⦄, C a b → C c d →
    ∃ e f : A, C e f ∧ ∀ x y : A, addPairExt P r a b x y ∨ addPairExt P r c d x y →
      addPairExt P r e f x y

theorem isInterClosed_subordWO {A : Type*} [Preorder A] :
    IsInterClosed (fun s : A → A → Prop ↦ SubordWO s) :=
  fun _ hS _ _ _ h hle s hs ↦ hS s hs (h s hs) hle

theorem isInterClosed_subordSI {A : Type*} [Preorder A] :
    IsInterClosed (fun s : A → A → Prop ↦ SubordSI s) :=
  fun _ hS _ _ _ hle h s hs ↦ hS s hs hle (h s hs)

theorem isInterClosed_subordAND {A : Type*} [SemilatticeInf A] :
    IsInterClosed (fun s : A → A → Prop ↦ SubordAND s) :=
  fun _ hS _ _ _ h₁ h₂ s hs ↦ hS s hs (h₁ s hs) (h₂ s hs)

theorem isInterClosed_subordOR {A : Type*} [SemilatticeSup A] :
    IsInterClosed (fun s : A → A → Prop ↦ SubordOR s) :=
  fun _ hS _ _ _ h₁ h₂ s hs ↦ hS s hs (h₁ s hs) (h₂ s hs)

theorem isInterClosed_subordAll {A : Type*} [Lattice A] :
    IsInterClosed (fun s : A → A → Prop ↦
      SubordSI s ∧ SubordWO s ∧ SubordAND s ∧ SubordOR s) :=
  fun _ hS ↦
    ⟨isInterClosed_subordSI _ fun s hs ↦ (hS s hs).1,
     isInterClosed_subordWO _ fun s hs ↦ (hS s hs).2.1,
     isInterClosed_subordAND _ fun s hs ↦ (hS s hs).2.2.1,
     isInterClosed_subordOR _ fun s hs ↦ (hS s hs).2.2.2⟩

/-- Unnumbered remark (line 2845): any singleton `C` is `(P)`-updirected. -/
theorem isRelUpdirected_singleton {A : Type*} (P : (A → A → Prop) → Prop) (r : A → A → Prop)
    (a₀ b₀ : A) :
    IsRelUpdirected P r (fun x y ↦ x = a₀ ∧ y = b₀) := by
  intro a b c d ⟨ha, hb⟩ ⟨hc, hd⟩
  refine ⟨a₀, b₀, ⟨rfl, rfl⟩, fun x y h ↦ ?_⟩
  rcases h with hab | hcd
  · rwa [ha, hb] at hab
  · rwa [hc, hd] at hcd

/-- Unnumbered remark (line 2845): if `C = {(a, b), (c, d), (a ⊔ c, b ⊓ d)}` and `P` enforces
`(SI)` and `(WO)` on a lattice `A`, then `(A, r, C)` is `(P)`-updirected. -/
theorem isRelUpdirected_three_pair {A : Type*} [Lattice A] (P : (A → A → Prop) → Prop)
    (hsi : ∀ s, P s → SubordSI s) (hwo : ∀ s, P s → SubordWO s)
    (r : A → A → Prop) (a b c d : A) :
    IsRelUpdirected P r
      (fun x y ↦ (x = a ∧ y = b) ∨ (x = c ∧ y = d) ∨ (x = a ⊔ c ∧ y = b ⊓ d)) := by
  intro x y z w hxy hzw
  refine ⟨a ⊔ c, b ⊓ d, Or.inr (Or.inr ⟨rfl, rfl⟩), fun u v huv ↦ ?_⟩
  have hle_ext : ∀ p q : A, p ≤ a ⊔ c → b ⊓ d ≤ q →
      ∀ s : A → A → Prop, P s → (∀ x' y', (r x' y' ∨ (x' = a ⊔ c ∧ y' = b ⊓ d)) → s x' y') →
      s p q := fun p q hp hq s hs hbase ↦
    hwo s hs (hsi s hs hp (hbase _ _ (Or.inr ⟨rfl, rfl⟩))) hq
  have sub_of_mem : ∀ x₁ y₁,
      ((x₁ = a ∧ y₁ = b) ∨ (x₁ = c ∧ y₁ = d) ∨ (x₁ = a ⊔ c ∧ y₁ = b ⊓ d)) →
      ∀ u' v', addPairExt P r x₁ y₁ u' v' → addPairExt P r (a ⊔ c) (b ⊓ d) u' v' := by
    rintro x₁ y₁ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) u' v' h s hs hbase
    · exact h s hs fun _ _ hr ↦ hr.elim (fun h' ↦ hbase _ _ (Or.inl h'))
        fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hle_ext _ _ le_sup_left inf_le_left s hs hbase
    · exact h s hs fun _ _ hr ↦ hr.elim (fun h' ↦ hbase _ _ (Or.inl h'))
        fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hle_ext _ _ le_sup_right inf_le_right s hs hbase
    · exact h s hs hbase
  exact huv.elim (sub_of_mem x y hxy u v) (sub_of_mem z w hzw u v)

/-- Proposition 6.6(1) (`WO`): `S^{(WO)}(r, C)` satisfies `(WO)`. -/
theorem staticPosPerm_closed_wo {A : Type*} [Preorder A] {P : (A → A → Prop) → Prop}
    (hP : IsInterClosed P) (hwo : ∀ s, P s → SubordWO s) (r C : A → A → Prop) :
    SubordWO (staticPosPerm P r C) := by
  rintro b x y (⟨a, c, hac, hmem⟩ | ⟨hne, hmem⟩) hxy
  · exact Or.inl ⟨a, c, hac, hwo _ (smallestRelExt_satisfies hP _) hmem hxy⟩
  · exact Or.inr ⟨hne, hwo _ (smallestRelExt_satisfies hP _) hmem hxy⟩

/-- Proposition 6.6(1) (`SI`): `S^{(SI)}(r, C)` satisfies `(SI)`. -/
theorem staticPosPerm_closed_si {A : Type*} [Preorder A] {P : (A → A → Prop) → Prop}
    (hP : IsInterClosed P) (hsi : ∀ s, P s → SubordSI s) (r C : A → A → Prop) :
    SubordSI (staticPosPerm P r C) := by
  rintro a b x hab (⟨c, d, hcd, hmem⟩ | ⟨hne, hmem⟩)
  · exact Or.inl ⟨c, d, hcd, hsi _ (smallestRelExt_satisfies hP _) hab hmem⟩
  · exact Or.inr ⟨hne, hsi _ (smallestRelExt_satisfies hP _) hab hmem⟩

/-- Proposition 6.6(2) (`AND`): under `P`-updirectedness, `S^{(P)}(r, C)` satisfies `(AND)`. -/
theorem staticPosPerm_closed_and {A : Type*} [SemilatticeInf A] {P : (A → A → Prop) → Prop}
    (hP : IsInterClosed P) (hand : ∀ s, P s → SubordAND s)
    (r C : A → A → Prop) (hup : IsRelUpdirected P r C) :
    SubordAND (staticPosPerm P r C) := by
  rintro a x y (⟨d, e, hde, h₁⟩ | ⟨hne₁, h₁⟩) (⟨d', e', hde', h₂⟩ | ⟨hne₂, h₂⟩)
  · obtain ⟨d'', e'', hde'', hsub⟩ := hup hde hde'
    exact Or.inl ⟨d'', e'', hde'', hand _ (smallestRelExt_satisfies hP _)
      (hsub a x (Or.inl h₁)) (hsub a y (Or.inr h₂))⟩
  · exact absurd ⟨d, e, hde⟩ hne₂
  · exact absurd ⟨d', e', hde'⟩ hne₁
  · exact Or.inr ⟨hne₁, hand _ (smallestRelExt_satisfies hP _) h₁ h₂⟩

/-- Proposition 6.6(2) (`OR`): under `P`-updirectedness, `S^{(P)}(r, C)` satisfies `(OR)`. -/
theorem staticPosPerm_closed_or {A : Type*} [SemilatticeSup A] {P : (A → A → Prop) → Prop}
    (hP : IsInterClosed P) (hor : ∀ s, P s → SubordOR s)
    (r C : A → A → Prop) (hup : IsRelUpdirected P r C) :
    SubordOR (staticPosPerm P r C) := by
  rintro a b x (⟨d, e, hde, h₁⟩ | ⟨hne₁, h₁⟩) (⟨d', e', hde', h₂⟩ | ⟨hne₂, h₂⟩)
  · obtain ⟨d'', e'', hde'', hsub⟩ := hup hde hde'
    exact Or.inl ⟨d'', e'', hde'', hor _ (smallestRelExt_satisfies hP _)
      (hsub a x (Or.inl h₁)) (hsub b x (Or.inr h₂))⟩
  · exact absurd ⟨d, e, hde⟩ hne₂
  · exact absurd ⟨d', e', hde'⟩ hne₁
  · exact Or.inr ⟨hne₁, hor _ (smallestRelExt_satisfies hP _) h₁ h₂⟩

/-- When `r` satisfies `(⊤)` and `(⊥)` on a bounded lattice and `C` is updirected wrt
`R = (SI) ∧ (WO) ∧ (AND) ∧ (OR)`, `S^{(R)}(r, C)` is a normal subordination relation. -/
theorem staticPosPerm_isNormalSubord {A : Type*} [Lattice A] [BoundedOrder A]
    {r C : A → A → Prop} (hbot : SubordBot r) (htop : SubordTop r)
    (hup : IsRelUpdirected (fun s : A → A → Prop ↦
      SubordSI s ∧ SubordWO s ∧ SubordAND s ∧ SubordOR s) r C) :
    IsNormalSubord (staticPosPerm (fun s : A → A → Prop ↦
      SubordSI s ∧ SubordWO s ∧ SubordAND s ∧ SubordOR s) r C) := by
  let P : (A → A → Prop) → Prop := fun s ↦ SubordSI s ∧ SubordWO s ∧ SubordAND s ∧ SubordOR s
  let S := staticPosPerm P r C
  have hsi : SubordSI S := staticPosPerm_closed_si isInterClosed_subordAll (fun _ h ↦ h.1) r C
  have hwo : SubordWO S := staticPosPerm_closed_wo isInterClosed_subordAll (fun _ h ↦ h.2.1) r C
  have hand : SubordAND S :=
    staticPosPerm_closed_and isInterClosed_subordAll (fun _ h ↦ h.2.2.1) r C hup
  have hor : SubordOR S :=
    staticPosPerm_closed_or isInterClosed_subordAll (fun _ h ↦ h.2.2.2) r C hup
  have hbase : ∀ x y, r x y → S x y := fun x y hxy ↦ by
    by_cases hne : ∃ a b : A, C a b
    · obtain ⟨a, b, hab⟩ := hne
      exact Or.inl ⟨a, b, hab, subset_smallestRelExt P _ (Or.inl hxy)⟩
    · exact Or.inr ⟨hne, subset_smallestRelExt P _ hxy⟩
  have hsbot : SubordBot S := hbase ⊥ ⊥ hbot
  have hstop : SubordTop S := hbase ⊤ ⊤ htop
  have hsf : SubordSF S := (lemma3_1_2 _).1 hsi |>.1 hstop
  have hsb : SubordSB S := (lemma3_1_2 _).2 hwo |>.1 hsbot
  exact ⟨⟨⟨⟨⟨⟨(lemma3_1_1_inf _).1 hand, hsf⟩, hsi⟩, hwo⟩, hor⟩, hsbot⟩,
    ⟨⟨⟨⟨⟨(lemma3_1_1_sup _).1 hor, hsb⟩, hwo⟩, hsi⟩, hand⟩, hstop⟩⟩

/-- Heyting-algebra modal characterization of `(R)`-cross-coherence (lines 2895–2905):
`∀ a b c, S a b → r a c → b ⊓ c ≤ ⊥ → a ≤ ⊥` iff `∀ c, ■_s (c ⇨ ⊥) ⊓ ■ c ≤ ⊥`. -/
theorem crossCoherent_heyting_iff {A : Type u} [HeytingAlgebra A] {S r : A → A → Prop}
    (hm_S : IsBoxMonotone S) (hm_r : IsBoxMonotone r) :
    (∀ a b c : A, S a b → r a c → b ⊓ c ≤ ⊥ → a ≤ ⊥) ↔
      ∀ c : A, boxOfSubord S (c ⇨ ⊥) ⊓ boxOfSubord r c ≤ ⊥ := by
  have hS_iff := fun a b ↦ lemma_4_1_1_iii hm_S.1.1 hm_S.2 a b
  have hr_iff := fun a c ↦ lemma_4_1_1_iii hm_r.1.1 hm_r.2 a c
  have hmono_S : Monotone (boxOfSubord S) := lemma_4_3_8 hm_S.1.2
  have hgen : (∀ a b c : A, S a b → r a c → b ⊓ c ≤ ⊥ → a ≤ ⊥) ↔
      ∀ b c : A, b ⊓ c ≤ ⊥ → boxOfSubord S b ⊓ boxOfSubord r c ≤ ⊥ := by
    constructor
    · intro h b c hbc
      have hop : IsOpen (boxOfSubord S b ⊓ boxOfSubord r c) :=
        (isOpen_boxOfSubord hm_S.1.1 b).inf (isOpen_boxOfSubord hm_r.1.1 c)
      refine hop.le_isOpen_iff.mpr fun a ha ↦ ?_
      rw [le_inf_iff, hS_iff, hr_iff] at ha
      rw [← toCE_bot (A := A)]
      exact toCE_mono (h a b c ha.1 ha.2 hbc)
    · intro h a b c hab hac hbc
      have hle : toCE a ≤ (⊥ : CanonicalExtension A) :=
        (le_inf ((hS_iff a b).mpr hab) ((hr_iff a c).mpr hac)).trans (h b c hbc)
      rw [← toCE_bot] at hle
      exact toCE_le_toCE_iff.mp hle
  rw [hgen]
  refine ⟨fun h c ↦ h (c ⇨ ⊥) c (by rw [inf_comm]; exact inf_himp_le),
    fun h b c hbc ↦ (inf_le_inf_right (boxOfSubord r c)
      (hmono_S (le_himp_iff.mpr hbc))).trans (h c)⟩

/-- Full bridge from `(R)`-cross-coherence `IsCrossCoherent R A Q r C` (Definition 6.5(1),
formulated via generated `R`-filters `genLFilter`) to the slanted modal inequality
`∀ c, ■_s (c ⇨ ⊥) ⊓ ■ c ≤ ⊥` (lines 2891–2905) on any Heyting algebra `A` whose order coincides
with the specialization order `algLe R A` of a consequence relation `R` with `(∧_P)`. -/
theorem isCrossCoherent_heyting_modal_iff {L : Language.{u, v}} {P : Type w} [Nontrivial P]
    {R : SetFmlaRelation L P} [IsConsequenceRelation R] {andT : L.Term (Fin 2)}
    (hand : HasConjProp R andT) {A : Type*} [HeytingAlgebra A] [L.Structure A]
    (hle : ∀ x y : A, x ≤ y ↔ algLe R A x y) {Q : (A → A → Prop) → Prop}
    {r C : A → A → Prop} (hm_S : IsBoxMonotone (staticPosPerm Q r C))
    (hm_r : IsBoxMonotone r) :
    IsCrossCoherent R A Q r C ↔
      ∀ c : A, boxOfSubord (staticPosPerm Q r C) (c ⇨ ⊥) ⊓ boxOfSubord r c ≤ ⊥ := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  let andOp : A → A → A := fun x y ↦ andT.realize ![x, y]
  have hand_eval : ∀ (v : P → A) (s t : L.Term P),
      Term.evalHom v (andT.applyBin s t) = andOp (Term.evalHom v s) (Term.evalHom v t) :=
    fun v s t ↦ by
      simp only [Term.evalHom_apply, Term.applyBin_def, Term.realize_subst]
      congr 1; ext i; fin_cases i <;> rfl
  have hand_le : ∀ x y : A, andOp x y ≤ x ⊓ y := fun x y ↦ by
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
    refine le_inf ((hle _ _).mpr fun F hF hxy ↦ ?_) ((hle _ _).mpr fun F hF hxy ↦ ?_)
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
  have hsingle_univ : ∀ a : A, genLFilter R A {a} = Set.univ ↔ a ≤ ⊥ := fun a ↦ by
    constructor
    · intro huniv
      have hmem : (⊥ : A) ∈ genLFilter R A {a} := huniv ▸ Set.mem_univ _
      exact (hle a ⊥).mpr (hmem {x : A | algLe R A a x}
        ⟨principal_algLe_mem_lFilters R A a,
          fun _ hy ↦ (Set.mem_singleton_iff.mp hy) ▸ (hle a a).mp le_rfl⟩)
    · intro ha
      refine Set.eq_univ_iff_forall.mpr fun x F ⟨hF, haF⟩ ↦ ?_
      exact (hle a x).mp (ha.trans bot_le) F hF (haF (Set.mem_singleton a))
  have hpair_univ : ∀ b c : A, genLFilter R A {b, c} = Set.univ ↔ b ⊓ c ≤ ⊥ := fun b c ↦ by
    rw [genLFilter_pair_eq_univ_iff]
    constructor
    · intro hall
      have huniv := hall {x : A | algLe R A (b ⊓ c) x}
        (principal_algLe_mem_lFilters R A (b ⊓ c))
        ((hle _ _).mp inf_le_left) ((hle _ _).mp inf_le_right)
      have hbot_mem : (⊥ : A) ∈ {x : A | algLe R A (b ⊓ c) x} := huniv ▸ Set.mem_univ _
      exact (hle _ _).mpr hbot_mem
    · intro hbc F hF hb hc
      refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
      exact (hle (andOp b c) x).mp (((hand_le b c).trans hbc).trans bot_le) F hF
        (hand_pair b c F hF hb hc)
  rw [← crossCoherent_heyting_iff hm_S hm_r]
  constructor
  · intro hcoh a b c hS hr hbc
    by_contra hna
    exact hcoh ⟨a, c, b, hr, hS, fun hu ↦ hna ((hsingle_univ a).mp hu),
      (hpair_univ c b).mpr (inf_comm b c ▸ hbc)⟩
  · rintro hall ⟨a, b, c, hr, hS, hna, hbc⟩
    exact hna ((hsingle_univ a).mpr (hall a c b hS hr (inf_comm b c ▸ (hpair_univ b c).mp hbc)))

end StaticPositivePermissions

end Papers.arxiv_2403_03148
