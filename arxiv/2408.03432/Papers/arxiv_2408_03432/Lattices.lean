module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda and Helmut Länger,
   "Algebras and varieties where Sasaki operations form an adjoint pair",
   arXiv:2408.03432 (v1), https://arxiv.org/abs/2408.03432. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import Papers.arxiv_2408_03432.Defs
public import Papers.arxiv_2408_03432.FiniteCarriers
public import Mathlib.Order.ModularLattice
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin

/-!
# Sasaki Operations on Lattices, Orthomodular Lattices, and Modular Lattices

This module formalizes the lattice-theoretic results of Sections 1 and 2 of Chajda and Länger,
*Algebras and varieties where Sasaki operations form an adjoint pair* (`arXiv:2408.03432v1`).

## Main declarations

- `Papers.arxiv_2408_03432.sasakiProj_monotone`,
  `Papers.arxiv_2408_03432.isProjection_sasakiProj`,
  `Papers.arxiv_2408_03432.range_sasakiProj`,
  `Papers.arxiv_2408_03432.dualMap_sasakiProj`,
  `Papers.arxiv_2408_03432.range_dualMap_sasakiProj`: monotonicity, idempotence, De Morgan
  duality, and interval ranges `[0, a]` and `[a', 1]` of the Sasaki projection `p_a` and its dual.
- `Papers.arxiv_2408_03432.ComplOrthomodularLattice.orthomodularIdentity`,
  `Papers.arxiv_2408_03432.complOrthomodularLatticeOfOrthomodularIdentity`,
  `Papers.arxiv_2408_03432.ComplOrthomodularLattice.isAdjointPair_sasaki`: equivalence between
  Husimi's orthomodular law and the equational identity `(OM)`, and Sasaki adjointness on
  orthomodular lattices.
- `Papers.arxiv_2408_03432.lemma1_2_i`, `Papers.arxiv_2408_03432.lemma1_2_ii`,
  `Papers.arxiv_2408_03432.lemma1_2_iii`: necessity of `x ⊔ xᶜ = ⊤` and `x ⊓ xᶜ = ⊥` when
  lattice Sasaki operations `(S1)` satisfy `(A1)`, `(A2)`, or form an adjoint pair.
- `Papers.arxiv_2408_03432.Fig1Elem.instLattice`, `Papers.arxiv_2408_03432.Fig1Elem.instCompl`,
  `Papers.arxiv_2408_03432.Fig1Elem.isModularLattice`,
  `Papers.arxiv_2408_03432.Fig1Elem.isAdjointPair_sasaki`: the 12-element complemented modular
  non-orthomodular lattice `M_4 × 2` of Figure 1 whose Sasaki operations form an adjoint pair.
- `Papers.arxiv_2408_03432.identityB1_iff_identityB2_of_antitone_involutive`,
  `Papers.arxiv_2408_03432.prop2_1_constTop_b1_not_b2`,
  `Papers.arxiv_2408_03432.prop2_1_constBot_b2_not_b1`: equivalence of `(B1)` and `(B2)` under an
  antitone involution and their independence in general (`\label{prop}` Proposition 2.1).
- `Papers.arxiv_2408_03432.th4_i`, `Papers.arxiv_2408_03432.th4_ii`,
  `Papers.arxiv_2408_03432.th4_iii`: Theorem 2.2 deriving `(A1)`, `(A2)`, and
  Sasaki adjointness from `(B1)` and `(B2)`.
- `Papers.arxiv_2408_03432.prop7_i`, `Papers.arxiv_2408_03432.prop7_ii`,
  `Papers.arxiv_2408_03432.prop7_iii`: Proposition 2.3 on modular lattices.
- `Papers.arxiv_2408_03432.finiteDistribLattice_isPseudocomplemented`,
  `Papers.arxiv_2408_03432.finiteDistribLattice_isDuallyPseudocomplemented`: Remark 2.4 on
  finite distributive lattices.
- `Papers.arxiv_2408_03432.prop8_i`, `Papers.arxiv_2408_03432.prop8_ii`,
  `Papers.arxiv_2408_03432.prop8_iii`: Proposition 2.5 on weakly orthomodular
  and dually weakly orthomodular lattices.
- `Papers.arxiv_2408_03432.PentagonN5.instLattice`,
  `Papers.arxiv_2408_03432.PentagonN5.n5Compl`,
  `Papers.arxiv_2408_03432.PentagonN5.not_isModularLattice`: Example 2.6 on the non-modular
  pentagon lattice `N_5`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.03432v1`):

- Section 1 (`(OM)`, `p_a`, `\overline{p_a}`, lines 80–95, 128–137):
  `sasakiProj_eq_ortholattice_sasakiProj`, `sasakiProj_monotone`, `isProjection_sasakiProj`,
  `range_sasakiProj`, `dualMap_sasakiProj_apply`, `dualMap_sasakiProj`,
  `isProjection_dualMap_sasakiProj`, `monotone_dualMap_sasakiProj`, `range_dualMap_sasakiProj`,
  `ComplOrthomodularLattice.orthomodularIdentity`,
  `complOrthomodularLatticeOfOrthomodularIdentity`,
  `ComplOrthomodularLattice.isAdjointPair_sasaki`.
- Figure 1 (lines 141–206): `Fig1Elem.instLattice`, `Fig1Elem.instBoundedOrder`,
  `Fig1Elem.instCompl`, `Fig1Elem.isModularLattice`, `Fig1Elem.isComplemented`,
  `Fig1Elem.compl_not_involutive`, `Fig1Elem.isAdjointPair_sasaki`.
- Lemma 1.2 (lines 213–229): `lemma1_2_i`, `lemma1_2_ii`, `lemma1_2_iii`.
- Section 2 Observation & Proposition 2.1 (lines 240–263):
  `identityB1_iff_identityB2_of_antitone_involutive`, `prop2_1_constTop_b1_not_b2`,
  `prop2_1_constBot_b2_not_b1`, `bool_constTrue_b1_not_b2`, `bool_constFalse_b2_not_b1`.
- Theorem 2.2 (`\label{th4}`, lines 267–289): `th4_i`, `th4_ii`, `th4_iii`.
- Proposition 2.3 (`\label{prop7}`, lines 293–317): `prop7_i`, `prop7_ii`, `prop7_iii`.
- Remark 2.4 (lines 321–323): `finiteDistribLattice_isPseudocomplemented`,
  `finiteDistribLattice_isDuallyPseudocomplemented`, `remark2_4_pseudocomplement_condA2`,
  `remark2_4_dualPseudocomplement_condA1`.
- Proposition 2.5 (`\label{prop8}`, lines 327–358): `prop8_i`, `prop8_ii`,
  `bool_constFalse_duallyWeaklyOrthomodular_not_condA1`, `prop8_iii`.
- Example 2.6 (lines 362–417): `PentagonN5.instLattice`, `PentagonN5.instBoundedOrder`,
  `PentagonN5.not_isModularLattice`, `PentagonN5.n5Compl`, `PentagonN5.n5Compl_isCompl`,
  `PentagonN5.n5Compl_not_involutive`, `PentagonN5.n5Compl_true_props`,
  `PentagonN5.n5Compl_false_props`.

## Formalization Notes

- In Proposition 2.5(ii) (`\label{prop8}`, `main.tex:338`), the statement concludes with
  "hence $\odot$ and $\to$ satisfy condition (A1)", whereas the proof (`main.tex:355`) establishes
  condition (A2). Theorem `prop8_ii` formalizes the valid conclusion `CondA2`, and
  `bool_constFalse_duallyWeaklyOrthomodular_not_condA1` provides a two-element counterexample to
  `CondA1`.
- In Example 2.6 (`main.tex:406`), $b \to 0$ is written as $b' \vee (b \wedge 0) = a \vee 0 = a$,
  whereas `(S1)` gives $b \to 0 = b' \vee (b \wedge 0)$ (which indeed evaluates to $a \vee 0 = a$
  when $b' = a$).
- In Example 2.6 (`main.tex:410`), $c \to a = c' \vee (c \wedge a) = b \vee a = 1$ (valid).
- In Example 2.6 (`main.tex:414`), $a \odot c = (a \vee c') \wedge c = (a \vee b) \wedge c =
  1 \wedge c = c \not\le a$ (valid).
- In Example 2.6 (`main.tex:402`), $c \odot b = (c \vee b') \wedge b = (c \vee a) \wedge b =
  c \wedge b = 0$ (valid).
-/

public section

namespace Papers.arxiv_2408_03432

/-! ### Section 1: Sasaki Projections, Dual Maps, and Orthomodular Lattices -/

section SasakiProjectionProperties

/-- On any `Ortholattice`, `sasakiProj` coincides with `Ortholattice.sasakiProj`. -/
theorem sasakiProj_eq_ortholattice_sasakiProj {L : Type*} [Ortholattice L] (a x : L) :
    sasakiProj a x = Ortholattice.sasakiProj a x := by
  rw [sasakiProj_def, Ortholattice.sasakiProj_def, inf_comm, sup_comm]

/-- On any `Ortholattice`, `sasakiImp` coincides with `Ortholattice.sasakiHook`. -/
theorem sasakiImp_eq_sasakiHook {L : Type*} [Ortholattice L] (x y : L) :
    sasakiImp x y = Ortholattice.sasakiHook x y := rfl

/-- In an ortholattice, `sasakiProj a` is monotone for every `a`. -/
theorem sasakiProj_monotone {L : Type*} [Ortholattice L] (a : L) : Monotone (sasakiProj a) := by
  intro x y hxy
  rw [sasakiProj_eq_ortholattice_sasakiProj, sasakiProj_eq_ortholattice_sasakiProj]
  exact Ortholattice.sasakiProj_mono a hxy

/-- In an ortholattice, `sasakiProj a` is a projection (`sasakiProj a (sasakiProj a x) =
sasakiProj a x`) for every `a`. -/
theorem isProjection_sasakiProj {L : Type*} [Ortholattice L] (a : L) :
    IsProjection (sasakiProj a) := by
  intro x
  rw [sasakiProj_eq_ortholattice_sasakiProj, sasakiProj_eq_ortholattice_sasakiProj,
    Ortholattice.sasakiProj_idem]

/-- In an orthomodular lattice, `sasakiProj a` fixes every element `x ≤ a`. -/
theorem sasakiProj_eq_self_of_le {L : Type*} [ComplOrthomodularLattice L] {a x : L} (hx : x ≤ a) :
    sasakiProj a x = x := by
  rw [sasakiProj_eq_ortholattice_sasakiProj, Ortholattice.sasakiProj_def, sup_comm]
  exact (ComplOrthomodularLattice.orthomodular_dual hx).symm

/-- In an orthomodular lattice, the range of `sasakiProj a` is the principal ideal `[⊥, a]`. -/
theorem range_sasakiProj {L : Type*} [ComplOrthomodularLattice L] (a : L) :
    Set.range (sasakiProj a) = Set.Iic a := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, sasakiProj_eq_self_of_le hx⟩⟩
  rintro ⟨y, rfl⟩
  exact sasakiProj_le a y

/-- On any ortholattice, the dual map of `sasakiProj a` evaluates to `sasakiImp a`. -/
theorem dualMap_sasakiProj_apply {L : Type*} [Ortholattice L] (a x : L) :
    dualMap (sasakiProj a) x = sasakiImp a x := by
  rw [dualMap_apply, sasakiProj_eq_ortholattice_sasakiProj,
    Ortholattice.compl_sasakiProj_compl, sasakiImp_eq_sasakiHook]

/-- On any ortholattice, the dual map of `sasakiProj a` equals `sasakiImp a`. -/
theorem dualMap_sasakiProj {L : Type*} [Ortholattice L] (a : L) :
    dualMap (sasakiProj a) = sasakiImp a :=
  funext (dualMap_sasakiProj_apply a)

/-- In an ortholattice, `dualMap (sasakiProj a)` is a projection for every `a`. -/
theorem isProjection_dualMap_sasakiProj {L : Type*} [Ortholattice L] (a : L) :
    IsProjection (dualMap (sasakiProj a)) :=
  (isProjection_sasakiProj a).dualMap Ortholattice.compl_involutive

/-- In an ortholattice, `dualMap (sasakiProj a)` is monotone for every `a`. -/
theorem monotone_dualMap_sasakiProj {L : Type*} [Ortholattice L] (a : L) :
    Monotone (dualMap (sasakiProj a)) :=
  Monotone.dualMap (fun _ _ h ↦ Ortholattice.compl_anti h) (sasakiProj_monotone a)

/-- In an orthomodular lattice, the range of `dualMap (sasakiProj a)` is the principal filter
`[aᶜ, ⊤]`. -/
theorem range_dualMap_sasakiProj {L : Type*} [ComplOrthomodularLattice L] (a : L) :
    Set.range (dualMap (sasakiProj a)) = Set.Ici aᶜ := by
  rw [dualMap_sasakiProj]
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    exact le_sasakiImp_left a y
  · refine ⟨x, ?_⟩
    have hom : x = aᶜ ⊔ (x ⊓ aᶜᶜ) := ComplOrthomodularLattice.orthomodular hx
    rw [Ortholattice.compl_compl, inf_comm] at hom
    rw [sasakiImp_def, ← hom]

end SasakiProjectionProperties

section OrthomodularEquivalence

/-- Every `ComplOrthomodularLattice` satisfies the equational identity `(OM)`. -/
theorem ComplOrthomodularLattice.orthomodularIdentity (L : Type*) [ComplOrthomodularLattice L] :
    OrthomodularIdentity L := by
  intro x y
  exact (ComplOrthomodularLattice.orthomodular (le_sup_left : x ≤ x ⊔ y)).symm

/-- A bounded lattice equipped with an antitone involution `ᶜ` satisfying `x ⊓ xᶜ = ⊥`,
`x ⊔ xᶜ = ⊤`, and the equational identity `(OM)` forms a `ComplOrthomodularLattice`. -/
@[instance_reducible]
def complOrthomodularLatticeOfOrthomodularIdentity {L : Type*}
    [Lattice L] [BoundedOrder L] [Compl L]
    (hinv : Function.Involutive (Compl.compl : L → L))
    (hanti : Antitone (Compl.compl : L → L))
    (hinf : ∀ x : L, x ⊓ xᶜ = ⊥)
    (hsup : ∀ x : L, x ⊔ xᶜ = ⊤)
    (hom : OrthomodularIdentity L) : ComplOrthomodularLattice L where
  compl_compl := hinv
  compl_anti h := hanti h
  inf_compl_eq_bot := hinf
  sup_compl_eq_top := hsup
  orthomodular {x y} hxy := by
    have h := hom x y
    rw [sup_eq_right.mpr hxy] at h
    exact h.symm

/-- In any orthomodular lattice, the Sasaki operations `(S1)` form an adjoint pair. -/
theorem ComplOrthomodularLattice.isAdjointPair_sasaki {L : Type*} [ComplOrthomodularLattice L] :
    IsAdjointPair (sasakiMul (L := L)) sasakiImp := by
  rw [isAdjointPair_iff_le_iff]
  intro x y z
  rw [sasakiMul_eq_sasakiProj, sasakiProj_eq_ortholattice_sasakiProj, sasakiImp_eq_sasakiHook]
  exact Ortholattice.gc_sasakiProj_sasakiHook y x z

end OrthomodularEquivalence

/-! ### Section 1 End: Lemma 1.2 -/

section Lemma1_2

/-- Lemma 1.2(i): on a lattice with `⊤` and unary `ᶜ`, if Sasaki operations `(S1)` satisfy
`(A1)`, then `x ⊔ xᶜ = ⊤` for all `x`. -/
theorem lemma1_2_i {L : Type*} [Lattice L] [Compl L] [OrderTop L]
    (hA1 : CondA1 (sasakiMul (L := L)) sasakiImp) (x : L) : x ⊔ xᶜ = ⊤ := by
  have h := hA1 ⊤ x ⊤ le_top
  rw [sasakiImp_top_right, sup_comm] at h
  exact eq_top_iff.mpr h

/-- Lemma 1.2(ii): on a lattice with `⊥` and unary `ᶜ`, if Sasaki operations `(S1)` satisfy
`(A2)`, then `x ⊓ xᶜ = ⊥` for all `x`. -/
theorem lemma1_2_ii {L : Type*} [Lattice L] [Compl L] [OrderBot L]
    (hA2 : CondA2 (sasakiMul (L := L)) sasakiImp) (x : L) : x ⊓ xᶜ = ⊥ := by
  have h := hA2 ⊥ x ⊥ bot_le
  rw [sasakiMul_bot_left, inf_comm] at h
  exact le_bot_iff.mp h

/-- Lemma 1.2(iii): on a bounded lattice with unary `ᶜ`, if Sasaki operations `(S1)` form an
adjoint pair, then `xᶜ` is a lattice complement of `x` for every `x`. -/
theorem lemma1_2_iii {L : Type*} [Lattice L] [Compl L] [BoundedOrder L]
    (hadj : IsAdjointPair (sasakiMul (L := L)) sasakiImp) (x : L) : IsCompl x xᶜ :=
  IsCompl.of_eq (lemma1_2_ii hadj.2 x) (lemma1_2_i hadj.1 x)

end Lemma1_2

/-! ### Section 2: Identities `(B1)` and `(B2)`, Theorem 2.2, and Proposition 2.3 -/

section Section2Identities

private lemma antitone_involutive_compl_sup {L : Type*} [Lattice L] [Compl L]
    (hinv : Function.Involutive (Compl.compl : L → L))
    (hanti : Antitone (Compl.compl : L → L)) (x y : L) : (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ := by
  refine le_antisymm (le_inf (hanti le_sup_left) (hanti le_sup_right)) ?_
  have h1 : x ≤ (xᶜ ⊓ yᶜ)ᶜ := by simpa only [hinv x] using hanti (inf_le_left : xᶜ ⊓ yᶜ ≤ xᶜ)
  have h2 : y ≤ (xᶜ ⊓ yᶜ)ᶜ := by simpa only [hinv y] using hanti (inf_le_right : xᶜ ⊓ yᶜ ≤ yᶜ)
  simpa only [hinv (xᶜ ⊓ yᶜ)] using hanti (sup_le h1 h2)

private lemma antitone_involutive_compl_inf {L : Type*} [Lattice L] [Compl L]
    (hinv : Function.Involutive (Compl.compl : L → L))
    (hanti : Antitone (Compl.compl : L → L)) (x y : L) : (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ := by
  have h := congrArg Compl.compl (antitone_involutive_compl_sup hinv hanti xᶜ yᶜ)
  simpa only [hinv x, hinv y, hinv (xᶜ ⊔ yᶜ)] using h.symm

/-- Section 2 Observation: if `ᶜ` is an antitone involution on a lattice `L`, then identities
`(B1)` and `(B2)` are equivalent. -/
theorem identityB1_iff_identityB2_of_antitone_involutive {L : Type*} [Lattice L] [Compl L]
    (hinv : Function.Involutive (Compl.compl : L → L))
    (hanti : Antitone (Compl.compl : L → L)) : IdentityB1 L ↔ IdentityB2 L := by
  have csup := antitone_involutive_compl_sup hinv hanti
  have cinf := antitone_involutive_compl_inf hinv hanti
  constructor
  · intro hB1 x y
    have h := congrArg Compl.compl (hB1 yᶜ x)
    simp only [csup, cinf, hinv x, hinv y] at h
    simpa only [inf_comm, sup_comm] using h
  · intro hB2 x y
    have h := congrArg Compl.compl (hB2 y xᶜ)
    simp only [csup, cinf, hinv x, hinv y] at h
    simpa only [inf_comm, sup_comm] using h

/-- Proposition 2.1 (first half): on any nontrivial bounded lattice `L`, equipping `L` with the
constant unary operation `x ↦ ⊤` satisfies `(B1)` and violates `(B2)`. -/
theorem prop2_1_constTop_b1_not_b2 (L : Type*) [Lattice L] [BoundedOrder L] [Nontrivial L] :
    @IdentityB1 L _ ⟨fun _ ↦ ⊤⟩ ∧ ¬ @IdentityB2 L _ ⟨fun _ ↦ ⊤⟩ := by
  refine ⟨fun x y ↦ ?_, fun hB2 ↦ ?_⟩
  · change (⊤ : L) ⊔ ((x ⊔ ⊤) ⊓ y) = x ⊔ ⊤
    simp only [top_sup_eq, sup_top_eq]
  · have h : ((⊤ : L) ⊔ (⊤ ⊓ ⊥)) ⊓ ⊤ = ⊤ ⊓ ⊥ := hB2 ⊤ ⊥
    simp only [top_sup_eq, top_inf_eq] at h
    exact top_ne_bot h

/-- Proposition 2.1 (second half): on any nontrivial bounded lattice `L`, equipping `L` with the
constant unary operation `x ↦ ⊥` satisfies `(B2)` and violates `(B1)`. -/
theorem prop2_1_constBot_b2_not_b1 (L : Type*) [Lattice L] [BoundedOrder L] [Nontrivial L] :
    @IdentityB2 L _ ⟨fun _ ↦ ⊥⟩ ∧ ¬ @IdentityB1 L _ ⟨fun _ ↦ ⊥⟩ := by
  refine ⟨fun x y ↦ ?_, fun hB1 ↦ ?_⟩
  · change ((⊥ : L) ⊔ (x ⊓ y)) ⊓ x = x ⊓ y
    simp only [bot_sup_eq, inf_eq_left.mpr inf_le_left]
  · have h : (⊥ : L) ⊔ ((⊤ ⊔ ⊥) ⊓ ⊥) = ⊤ ⊔ ⊥ := hB1 ⊤ ⊥
    simp only [inf_bot_eq, sup_bot_eq] at h
    exact bot_ne_top h

/-- Concrete `Bool` witness for Proposition 2.1 with constant complement `fun _ ↦ true`. -/
theorem bool_constTrue_b1_not_b2 :
    @IdentityB1 Bool _ ⟨fun _ ↦ true⟩ ∧ ¬ @IdentityB2 Bool _ ⟨fun _ ↦ true⟩ :=
  prop2_1_constTop_b1_not_b2 Bool

/-- Concrete `Bool` witness for Proposition 2.1 with constant complement `fun _ ↦ false`. -/
theorem bool_constFalse_b2_not_b1 :
    @IdentityB2 Bool _ ⟨fun _ ↦ false⟩ ∧ ¬ @IdentityB1 Bool _ ⟨fun _ ↦ false⟩ :=
  prop2_1_constBot_b2_not_b1 Bool

/-- Theorem 2.2(i): if a lattice with unary `ᶜ` satisfies `(B1)`, then the
Sasaki operations `(S1)` satisfy condition `(A1)`. -/
theorem th4_i {L : Type*} [Lattice L] [Compl L] (hB1 : IdentityB1 L) :
    CondA1 (sasakiMul (L := L)) sasakiImp := by
  intro a b c habc
  calc a
    _ ≤ a ⊔ bᶜ := le_sup_left
    _ = bᶜ ⊔ ((a ⊔ bᶜ) ⊓ b) := (hB1 a b).symm
    _ = bᶜ ⊔ (b ⊓ ((a ⊔ bᶜ) ⊓ b)) := by rw [inf_comm, ← inf_assoc, inf_idem]
    _ = bᶜ ⊔ (b ⊓ sasakiMul a b) := rfl
    _ ≤ bᶜ ⊔ (b ⊓ c) := sup_le_sup_left (inf_le_inf_left b habc) bᶜ
    _ = sasakiImp b c := rfl

/-- Theorem 2.2(ii): if a lattice with unary `ᶜ` satisfies `(B2)`, then the
Sasaki operations `(S1)` satisfy condition `(A2)`. -/
theorem th4_ii {L : Type*} [Lattice L] [Compl L] (hB2 : IdentityB2 L) :
    CondA2 (sasakiMul (L := L)) sasakiImp := by
  intro a b c habc
  have hdup : (bᶜ ⊔ (b ⊓ c)) ⊔ bᶜ = bᶜ ⊔ (b ⊓ c) := by
    rw [sup_right_comm, sup_idem]
  calc sasakiMul a b
    _ = (a ⊔ bᶜ) ⊓ b := rfl
    _ ≤ ((bᶜ ⊔ (b ⊓ c)) ⊔ bᶜ) ⊓ b := inf_le_inf_right b (sup_le_sup_right habc bᶜ)
    _ = (bᶜ ⊔ (b ⊓ c)) ⊓ b := by rw [hdup]
    _ = b ⊓ c := hB2 b c
    _ ≤ c := inf_le_right

/-- Theorem 2.2(iii): if a lattice with unary `ᶜ` satisfies `(B1)` and `(B2)`,
then the Sasaki operations `(S1)` form an adjoint pair. -/
theorem th4_iii {L : Type*} [Lattice L] [Compl L] (hB1 : IdentityB1 L) (hB2 : IdentityB2 L) :
    IsAdjointPair (sasakiMul (L := L)) sasakiImp :=
  ⟨th4_i hB1, th4_ii hB2⟩

/-- Proposition 2.3(i): if a modular lattice `L` with `⊤` and unary `ᶜ`
satisfies `x ⊔ xᶜ = ⊤`, then `L` satisfies `(B1)` and `(A1)`. -/
theorem prop7_i {L : Type*} [Lattice L] [IsModularLattice L] [Compl L] [OrderTop L]
    (htop : ∀ x : L, x ⊔ xᶜ = ⊤) : IdentityB1 L ∧ CondA1 (sasakiMul (L := L)) sasakiImp := by
  have hB1 : IdentityB1 L := by
    intro x y
    have hmod := sup_inf_assoc_of_le y (le_sup_right : yᶜ ≤ x ⊔ yᶜ)
    rw [sup_comm yᶜ y, htop y, top_inf_eq, inf_comm y (x ⊔ yᶜ)] at hmod
    exact hmod.symm
  exact ⟨hB1, th4_i hB1⟩

/-- Proposition 2.3(ii): if a modular lattice `L` with `⊥` and unary `ᶜ`
satisfies `x ⊓ xᶜ = ⊥`, then `L` satisfies `(B2)` and `(A2)`. -/
theorem prop7_ii {L : Type*} [Lattice L] [IsModularLattice L] [Compl L] [OrderBot L]
    (hbot : ∀ x : L, x ⊓ xᶜ = ⊥) : IdentityB2 L ∧ CondA2 (sasakiMul (L := L)) sasakiImp := by
  have hB2 : IdentityB2 L := by
    intro x y
    have hmod := inf_sup_assoc_of_le xᶜ (inf_le_left : x ⊓ y ≤ x)
    rw [hbot x, bot_sup_eq, inf_comm x (xᶜ ⊔ (x ⊓ y))] at hmod
    exact hmod.symm
  exact ⟨hB2, th4_ii hB2⟩

/-- Proposition 2.3(iii): if a bounded modular lattice `L` is complemented
(`x ⊔ xᶜ = ⊤` and `x ⊓ xᶜ = ⊥`), then its Sasaki operations `(S1)` form an adjoint pair. -/
theorem prop7_iii {L : Type*} [Lattice L] [IsModularLattice L] [Compl L] [BoundedOrder L]
    (hcompl : ∀ x : L, x ⊔ xᶜ = ⊤ ∧ x ⊓ xᶜ = ⊥) :
    IsAdjointPair (sasakiMul (L := L)) sasakiImp :=
  ⟨(prop7_i fun x ↦ (hcompl x).1).2, (prop7_ii fun x ↦ (hcompl x).2).2⟩

end Section2Identities

/-! ### Figure 1: 12-Element Complemented Modular Lattice `M_4 × 2` -/

namespace Fig1Elem

/-- Coordinate projection `Fig1Elem → Fin 6 × Bool` realizing Figure 1 as `M_4 × 2`. -/
@[expose] def toPair : Fig1Elem → Fin 6 × Bool
  | .zero => (0, false)
  | .a => (1, false)
  | .b => (2, false)
  | .c => (3, false)
  | .d => (4, false)
  | .f => (5, false)
  | .e => (0, true)
  | .g => (1, true)
  | .h => (2, true)
  | .i => (3, true)
  | .j => (4, true)
  | .one => (5, true)

/-- Inverse coordinate map `Fin 6 × Bool → Fig1Elem`. -/
@[expose] def ofPair : Fin 6 × Bool → Fig1Elem
  | (0, false) => .zero
  | (1, false) => .a
  | (2, false) => .b
  | (3, false) => .c
  | (4, false) => .d
  | (5, false) => .f
  | (0, true) => .e
  | (1, true) => .g
  | (2, true) => .h
  | (3, true) => .i
  | (4, true) => .j
  | (5, true) => .one

/-- Order relation on the 6-element diamond `M_4`. -/
@[expose] def m4Le (x y : Fin 6) : Bool := x == 0 || y == 5 || x == y

/-- Join operation on the 6-element diamond `M_4`. -/
@[expose] def m4Sup (x y : Fin 6) : Fin 6 :=
  if x == 0 then y else if y == 0 then x else if x == y then x else 5

/-- Meet operation on the 6-element diamond `M_4`. -/
@[expose] def m4Inf (x y : Fin 6) : Fin 6 :=
  if x == 5 then y else if y == 5 then x else if x == y then x else 0

/-- Boolean order predicate for the 12-element lattice `M_4 × 2` of Figure 1. -/
@[expose] def leBool (x y : Fig1Elem) : Bool :=
  let p := toPair x
  let q := toPair y
  m4Le p.1 q.1 && (!p.2 || q.2)

/-- Lattice structure on `Fig1Elem` (`M_4 × 2`) from Figure 1. -/
instance instLattice : Lattice Fig1Elem where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  sup x y :=
    let p := toPair x
    let q := toPair y
    ofPair (m4Sup p.1 q.1, p.2 || q.2)
  inf x y :=
    let p := toPair x
    let q := toPair y
    ofPair (m4Inf p.1 q.1, p.2 && q.2)
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidability of `≤` on `Fig1Elem`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig1Elem → Fig1Elem → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded order on `Fig1Elem` with bottom `zero` and top `one`. -/
instance instBoundedOrder : BoundedOrder Fig1Elem where
  top := .one
  bot := .zero
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl

/-- Non-involutive complementation `x'` on `Fig1Elem` defined in Section 1 (lines 200–202). -/
instance instCompl : Compl Fig1Elem where
  compl
    | .zero => .one
    | .a => .h
    | .b => .i
    | .c => .j
    | .d => .g
    | .e => .f
    | .f => .e
    | .g => .b
    | .h => .c
    | .i => .d
    | .j => .a
    | .one => .zero

lemma le_def (x y : Fig1Elem) : (x ≤ y) = (leBool x y = true) := rfl

@[simp, grind =] lemma le_iff_leBool_eq_true {x y : Fig1Elem} : x ≤ y ↔ leBool x y = true := Iff.rfl

lemma bot_def : (⊥ : Fig1Elem) = .zero := rfl
lemma top_def : (⊤ : Fig1Elem) = .one := rfl

/-- `Fig1Elem` is a modular lattice. -/
theorem isModularLattice : IsModularLattice Fig1Elem :=
  isModularLattice_iff_inf_sup_inf_assoc.mpr fun x y z ↦ by
    cases x <;> cases y <;> cases z <;> rfl

/-- Every element of `Fig1Elem` is complemented by `xᶜ`. -/
theorem isComplemented : ∀ x : Fig1Elem, x ⊔ xᶜ = ⊤ ∧ x ⊓ xᶜ = ⊥ := fun x ↦ by
  cases x <;> exact ⟨rfl, rfl⟩

/-- The complementation on `Fig1Elem` is not an involution (`(aᶜ)ᶜ = c ≠ a`). -/
theorem compl_not_involutive : (Fig1Elem.aᶜ)ᶜ ≠ Fig1Elem.a := by decide

/-- Consequently, `Fig1Elem` with `instCompl` cannot carry an `Ortholattice` structure. -/
theorem not_ortholattice : ¬ ∃ inst : Ortholattice Fig1Elem, inst.toCompl = instCompl := by
  rintro ⟨inst, hinst⟩
  have h := @Ortholattice.compl_compl Fig1Elem inst .a
  rw [hinst] at h
  exact compl_not_involutive h

/-- By Proposition 2.3(iii), the Sasaki operations `(S1)` on `Fig1Elem` form an adjoint pair. -/
theorem isAdjointPair_sasaki : IsAdjointPair (sasakiMul (L := Fig1Elem)) sasakiImp :=
  have : IsModularLattice Fig1Elem := isModularLattice
  prop7_iii isComplemented

end Fig1Elem

/-! ### Remark 2.4, Proposition 2.5, and Example 2.6 (`N_5`) -/

section Remark2_4AndProp8

/-- Remark 2.4: every finite distributive lattice is pseudocomplemented. -/
theorem finiteDistribLattice_isPseudocomplemented (L : Type*)
    [DistribLattice L] [OrderBot L] [Finite L] : IsPseudocomplemented L := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  intro x
  let S : Finset L := Finset.univ.filter fun y : L ↦ x ⊓ y = ⊥
  refine ⟨S.sup id, ?_, ?_⟩
  · change x ⊓ S.sup id = ⊥
    rw [Finset.sup_inf_distrib_left]
    exact le_bot_iff.mp (Finset.sup_le fun y hy ↦ (Finset.mem_filter.mp hy).2.le)
  · intro y hy
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)

/-- Remark 2.4: every finite distributive lattice is dually pseudocomplemented. -/
theorem finiteDistribLattice_isDuallyPseudocomplemented (L : Type*)
    [DistribLattice L] [OrderTop L] [Finite L] : IsDuallyPseudocomplemented L := by
  intro x
  obtain ⟨s, hs1, hs2⟩ := finiteDistribLattice_isPseudocomplemented Lᵒᵈ (OrderDual.toDual x)
  exact ⟨OrderDual.ofDual s, hs1, fun y hy ↦ hs2 hy⟩

/-- Remark 2.4: choosing `xᶜ` to be the pseudocomplement on a finite distributive lattice yields
condition `(A2)` for the Sasaki operations `(S1)`. -/
theorem remark2_4_pseudocomplement_condA2 (L : Type*)
    [DistribLattice L] [BoundedOrder L] [Finite L] :
    ∃ c : L → L, (∀ x : L, IsGreatest {y : L | x ⊓ y = ⊥} (c x)) ∧
      @CondA2 L _ (@sasakiMul L _ ⟨c⟩) (@sasakiImp L _ ⟨c⟩) := by
  choose c hc using finiteDistribLattice_isPseudocomplemented L
  refine ⟨c, hc, ?_⟩
  let _ : Compl L := ⟨c⟩
  exact (prop7_ii fun x ↦ (hc x).1).2

/-- Remark 2.4: choosing `xᶜ` to be the dual pseudocomplement on a finite distributive lattice
yields condition `(A1)` for the Sasaki operations `(S1)`. -/
theorem remark2_4_dualPseudocomplement_condA1 (L : Type*)
    [DistribLattice L] [BoundedOrder L] [Finite L] :
    ∃ c : L → L, (∀ x : L, IsLeast {y : L | x ⊔ y = ⊤} (c x)) ∧
      @CondA1 L _ (@sasakiMul L _ ⟨c⟩) (@sasakiImp L _ ⟨c⟩) := by
  choose c hc using finiteDistribLattice_isDuallyPseudocomplemented L
  refine ⟨c, hc, ?_⟩
  let _ : Compl L := ⟨c⟩
  exact (prop7_i fun x ↦ (hc x).1).2

/-- Proposition 2.5(i): if a lattice `L` is weakly orthomodular and `ᶜ` is an
involution, then `L` satisfies `(B1)` and `(A1)`. -/
theorem prop8_i {L : Type*} [Lattice L] [Compl L]
    (hwom : IsWeaklyOrthomodular L) (hinv : Function.Involutive (Compl.compl : L → L)) :
    IdentityB1 L ∧ CondA1 (sasakiMul (L := L)) sasakiImp := by
  have hB1 : IdentityB1 L := by
    intro x y
    have h := hwom (x ⊔ yᶜ) yᶜ
    rw [inf_eq_right.mpr (le_sup_right : yᶜ ≤ x ⊔ yᶜ), hinv y] at h
    exact h.symm
  exact ⟨hB1, th4_i hB1⟩

/-- Proposition 2.5(ii): if a lattice `L` is dually weakly orthomodular, then
`L` satisfies `(B2)` and `(A2)` (correcting the `(A1)` typo in `main.tex:338`). -/
theorem prop8_ii {L : Type*} [Lattice L] [Compl L] (hdwom : IsDuallyWeaklyOrthomodular L) :
    IdentityB2 L ∧ CondA2 (sasakiMul (L := L)) sasakiImp := by
  have hB2 : IdentityB2 L := by
    intro x y
    have h := hdwom (x ⊓ y) x
    rw [sup_eq_right.mpr (inf_le_left : x ⊓ y ≤ x), inf_comm x y, inf_comm, sup_comm] at h
    rw [inf_comm]
    exact h.symm
  exact ⟨hB2, th4_ii hB2⟩

/-- Counterexample showing that dually weakly orthomodular lattices need not satisfy `(A1)`:
on `Bool` with constant complement `fun _ ↦ false`, `IsDuallyWeaklyOrthomodular` holds while
`CondA1 sasakiMul sasakiImp` fails. -/
theorem bool_constFalse_duallyWeaklyOrthomodular_not_condA1 :
    @IsDuallyWeaklyOrthomodular Bool _ ⟨fun _ ↦ false⟩ ∧
      ¬ @CondA1 Bool _ (@sasakiMul Bool _ ⟨fun _ ↦ false⟩)
          (@sasakiImp Bool _ ⟨fun _ ↦ false⟩) := by
  refine ⟨fun x y ↦ ?_, fun hA1 ↦ ?_⟩
  · cases x <;> cases y <;> rfl
  · have h := hA1 true false false (by decide)
    revert h
    decide

/-- Proposition 2.5(iii): in any orthomodular lattice, the Sasaki operations
`(S1)` form an adjoint pair (proved via `(i)` and `(ii)`). -/
theorem prop8_iii {L : Type*} [ComplOrthomodularLattice L] :
    IsAdjointPair (sasakiMul (L := L)) sasakiImp := by
  have hwom : IsWeaklyOrthomodular L := fun x y ↦ ComplOrthomodularLattice.orthomodular inf_le_left
  have hdwom : IsDuallyWeaklyOrthomodular L :=
    fun x y ↦ ComplOrthomodularLattice.orthomodular_dual le_sup_left
  exact ⟨(prop8_i hwom Ortholattice.compl_involutive).2, (prop8_ii hdwom).2⟩

end Remark2_4AndProp8

namespace PentagonN5

/-- Boolean order predicate for the 5-element pentagon lattice `N_5` of Figure 2
(`0 < a < c < 1` and `0 < b < 1`). -/
@[expose] def leBool : PentagonN5 → PentagonN5 → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a | .a, .c | .c, .c => true
  | .b, .b => true
  | _, _ => false

/-- Lattice structure on `PentagonN5` (`N_5`). -/
instance instLattice : Lattice PentagonN5 where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  sup
    | .zero, y | y, .zero => y
    | .one, _ | _, .one => .one
    | .a, .a => .a
    | .c, .c | .a, .c | .c, .a => .c
    | .b, .b => .b
    | .a, .b | .b, .a | .c, .b | .b, .c => .one
  inf
    | .one, y | y, .one => y
    | .zero, _ | _, .zero => .zero
    | .a, .a | .a, .c | .c, .a => .a
    | .c, .c => .c
    | .b, .b => .b
    | .a, .b | .b, .a | .c, .b | .b, .c => .zero
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidability of `≤` on `PentagonN5`. -/
instance instDecidableLE : DecidableRel (· ≤ · : PentagonN5 → PentagonN5 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded order on `PentagonN5` with bottom `zero` and top `one`. -/
instance instBoundedOrder : BoundedOrder PentagonN5 where
  top := .one
  bot := .zero
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl

lemma le_def (x y : PentagonN5) : (x ≤ y) = (leBool x y = true) := rfl

@[simp, grind =] lemma le_iff_leBool_eq_true {x y : PentagonN5} : x ≤ y ↔ leBool x y = true :=
  Iff.rfl

lemma bot_def : (⊥ : PentagonN5) = .zero := rfl
lemma top_def : (⊤ : PentagonN5) = .one := rfl

/-- Example 2.6: `PentagonN5` is not modular (`a ≤ c`, yet `(a ⊔ b) ⊓ c = c ≠ a = a ⊔ (b ⊓ c)`). -/
theorem not_isModularLattice : ¬ IsModularLattice PentagonN5 := by
  intro hmod
  have h := @sup_inf_assoc_of_le PentagonN5 _ hmod .a .b .c (by decide)
  revert h
  decide

/-- Parametric complementation `x'` on `PentagonN5` from Example 2.6 (`b' = c` when
`bChoice = true`, `b' = a` when `bChoice = false`). -/
def n5Compl (bChoice : Bool) : PentagonN5 → PentagonN5
  | .zero => .one
  | .a => .b
  | .b => if bChoice then .c else .a
  | .c => .b
  | .one => .zero

/-- For both choices `bChoice : Bool`, `n5Compl bChoice` is a lattice complementation on
`PentagonN5`. -/
theorem n5Compl_isCompl (bChoice : Bool) (x : PentagonN5) :
    x ⊔ n5Compl bChoice x = ⊤ ∧ x ⊓ n5Compl bChoice x = ⊥ := by
  cases bChoice <;> cases x <;> exact ⟨rfl, rfl⟩

/-- For neither choice `bChoice : Bool` is `n5Compl bChoice` an involution. -/
theorem n5Compl_not_involutive (bChoice : Bool) : ¬ Function.Involutive (n5Compl bChoice) := by
  intro hinv
  cases bChoice
  · have hc := hinv .c
    revert hc
    decide
  · have ha := hinv .a
    revert ha
    decide

/-- Example 2.6 (`b' = c`): `(N_5, ∨, ∧, ')` satisfies `(B1)` and `(A1)` despite not being modular,
while failing `(A2)` and `(B2)`. -/
theorem n5Compl_true_props :
    @IdentityB1 PentagonN5 _ ⟨n5Compl true⟩ ∧
      @CondA1 PentagonN5 _ (@sasakiMul PentagonN5 _ ⟨n5Compl true⟩)
        (@sasakiImp PentagonN5 _ ⟨n5Compl true⟩) ∧
      ¬ @CondA2 PentagonN5 _ (@sasakiMul PentagonN5 _ ⟨n5Compl true⟩)
        (@sasakiImp PentagonN5 _ ⟨n5Compl true⟩) ∧
      ¬ @IdentityB2 PentagonN5 _ ⟨n5Compl true⟩ := by
  let _ : Compl PentagonN5 := ⟨n5Compl true⟩
  have hB1 : IdentityB1 PentagonN5 := fun x y ↦ by cases x <;> cases y <;> rfl
  have hnotA2 : ¬ CondA2 (sasakiMul (L := PentagonN5)) sasakiImp := by
    intro hA2
    have h := hA2 .a .c .a (by decide)
    revert h
    decide
  exact ⟨hB1, th4_i hB1, hnotA2, fun hB2 ↦ hnotA2 (th4_ii hB2)⟩

/-- Example 2.6 (`b' = a`): `(N_5, ∨, ∧, ')` violates `(A1)`, `(B1)`, `(A2)`, and `(B2)`. -/
theorem n5Compl_false_props :
    ¬ @CondA1 PentagonN5 _ (@sasakiMul PentagonN5 _ ⟨n5Compl false⟩)
        (@sasakiImp PentagonN5 _ ⟨n5Compl false⟩) ∧
      ¬ @IdentityB1 PentagonN5 _ ⟨n5Compl false⟩ ∧
      ¬ @CondA2 PentagonN5 _ (@sasakiMul PentagonN5 _ ⟨n5Compl false⟩)
        (@sasakiImp PentagonN5 _ ⟨n5Compl false⟩) ∧
      ¬ @IdentityB2 PentagonN5 _ ⟨n5Compl false⟩ := by
  let _ : Compl PentagonN5 := ⟨n5Compl false⟩
  have hnotA1 : ¬ CondA1 (sasakiMul (L := PentagonN5)) sasakiImp := by
    intro hA1
    have h := hA1 .c .b .zero (by decide)
    revert h
    decide
  have hnotA2 : ¬ CondA2 (sasakiMul (L := PentagonN5)) sasakiImp := by
    intro hA2
    have h := hA2 .a .c .a (by decide)
    revert h
    decide
  exact ⟨hnotA1, fun hB1 ↦ hnotA1 (th4_i hB1), hnotA2, fun hB2 ↦ hnotA2 (th4_ii hB2)⟩

end PentagonN5

end Papers.arxiv_2408_03432
