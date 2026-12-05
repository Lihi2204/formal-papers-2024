module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna B. Manoorkar, Alessandra
Palmigiano, and Mattia Panettiere, "Labelled calculi for the logics of rough concepts",
arXiv:2401.10143 (v1), https://arxiv.org/abs/2401.10143v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2401_10143.Correspondence
public import Papers.arxiv_2401_10143.ModalUndefinability

/-!
# Rough Formal Contexts and Strict-Approximation Rewritings

Formalization of Kent's rough formal contexts $\mathbb{G} = (\mathbb{P}, E)$, their lax and strict
approximation relations $R_\Box, S_\Box, S_{\Diamondblack}$, the first-order rewritings of
reflexivity and transitivity of $E$ in terms of $I$-compatible strict approximations, and compatible
rough formal contexts with their soundness for `roughAxioms`.

## Main declarations

- `Papers.arxiv_2401_10143.RoughContext`: Kent's rough formal contexts $\mathbb{G} = (A, X, I, E)$
  with dual incidence `RoughContext.J`, lax approximation `RoughContext.laxBox`, strict
  approximation `RoughContext.strictBox`, and converse strict approximation
  `RoughContext.strictBlackDia`.
- `Papers.arxiv_2401_10143.RoughContext.strictBlackDia_eq_relComp`,
  `Papers.arxiv_2401_10143.RoughContext.strictBlackDia_iff_relComp`,
  `Papers.arxiv_2401_10143.RoughContext.strictBlackDia_iff_mem_lowerPolar`: relational
  composition identity $S_{\Diamondblack} = J ; E$.
- `Papers.arxiv_2401_10143.refl_iff_strictApprox_le_of_isICompatAA`,
  `Papers.arxiv_2401_10143.trans_iff_strictApprox_le_iCompAX`,
  `Papers.arxiv_2401_10143.refl_and_trans_iff_strictApprox`,
  `Papers.arxiv_2401_10143.exists_isICompatAA_equiv_not_isICompatAX_strictApprox`,
  `Papers.arxiv_2401_10143.exists_isICompatAX_strictApprox_equiv_not_isICompatAA`: rewritings of
  reflexivity and transitivity of $E$ via `strictApprox` and independence counterexamples for
  $I$-compatibility.
- `Papers.arxiv_2401_10143.CompatibleRoughContext`,
  `Papers.arxiv_2401_10143.CompatibleRoughContext.toEnrichedContext`,
  `Papers.arxiv_2401_10143.CompatibleRoughContext.toEnrichedContext_satisfies_roughAxioms`,
  `Papers.arxiv_2401_10143.witnessRoughContext`: rough formal contexts with $I$-compatible $E$
  and $S_\Box$, their associated enriched formal contexts validating `roughAxioms`, and a concrete
  non-degenerate witness on `Fin 3` with `strictBox ⊂ I ⊂ laxBox`.

## Source correspondence

- `main.tex`, `arXiv:2401.10143v1`:
  - `\label{ssec:kentstructures}`, `\label{eq:lax approx}`: `RoughContext`, `RoughContext.J`,
    `RoughContext.laxBox`, `RoughContext.strictBox`, `RoughContext.strictBlackDia`,
    `RoughContext.strictBox_le_I`, `RoughContext.I_le_laxBox`, `CompatibleRoughContext`,
    `CompatibleRoughContext.toEnrichedContext`,
    `CompatibleRoughContext.toEnrichedContext_satisfies_roughAxioms`, `witnessRoughContext`.
  - `\label{lemma:s_as_i_e}`: `RoughContext.strictBlackDia_iff_mem_lowerPolar`,
    `RoughContext.strictBlackDia_iff_relComp`, `RoughContext.strictBlackDia_eq_relComp`.
  - `\label{thm:equivalent_s_rewriting}`: `refl_iff_strictApprox_le_of_isICompatAA`,
    `trans_iff_strictApprox_le_iCompAX`, `refl_and_trans_iff_strictApprox`,
    `exists_isICompatAA_equiv_not_isICompatAX_strictApprox`,
    `exists_isICompatAX_strictApprox_equiv_not_isICompatAA`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10143

universe u v w

section RoughFormalContexts

/-- A *rough formal context* $\mathbb{G} = (\mathbb{P}, E)$ in the sense of Kent, consisting of a
polarity $(A, X, I)$ and an equivalence relation $E \subseteq A \times A$ on objects. -/
@[ext]
structure RoughContext (A : Type u) (X : Type v) where
  /-- Incidence relation between objects `A` and features `X`. -/
  I : A → X → Prop
  /-- Indiscernibility equivalence relation on objects `A`. -/
  E : A → A → Prop
  /-- Proof that `E` is an equivalence relation. -/
  equivE : Equivalence E

namespace RoughContext

variable {A : Type u} {X : Type v}

/-- The dual incidence relation $J \subseteq X \times A$ defined by `x J a ↔ a I x`. -/
def J (G : RoughContext A X) : X → A → Prop := Function.swap G.I

/-- Definitional expansion of `RoughContext.J`. -/
lemma j_def (G : RoughContext A X) : G.J = Function.swap G.I := rfl

@[simp, grind =]
theorem j_iff {G : RoughContext A X} {x : X} {a : A} : G.J x a ↔ G.I a x := Iff.rfl

/-- Lax (upper) approximation relation $R_\Box \subseteq A \times X$ of `G.I` relative to `G.E`,
defined by `a R_□ x ↔ ∃ b, G.E a b ∧ G.I b x`. -/
def laxBox (G : RoughContext A X) : A → X → Prop := laxApprox G.I G.E

/-- Definitional expansion of `RoughContext.laxBox`. -/
lemma laxBox_def (G : RoughContext A X) : G.laxBox = laxApprox G.I G.E := rfl

@[simp, grind =]
theorem laxBox_iff {G : RoughContext A X} {a : A} {x : X} :
    G.laxBox a x ↔ ∃ b, G.E a b ∧ G.I b x :=
  laxApprox_iff

/-- Strict (lower) approximation relation $S_\Box \subseteq A \times X$ of `G.I` relative to `G.E`,
defined by `a S_□ x ↔ ∀ b, G.E a b → G.I b x`. -/
def strictBox (G : RoughContext A X) : A → X → Prop := strictApprox G.I G.E

/-- Definitional expansion of `RoughContext.strictBox`. -/
lemma strictBox_def (G : RoughContext A X) : G.strictBox = strictApprox G.I G.E := rfl

@[simp, grind =]
theorem strictBox_iff {G : RoughContext A X} {a : A} {x : X} :
    G.strictBox a x ↔ ∀ b, G.E a b → G.I b x :=
  strictApprox_iff

/-- Converse strict approximation relation $S_{\Diamondblack} \subseteq X \times A$, defined by
`x S_⧫ a ↔ a S_□ x`. -/
def strictBlackDia (G : RoughContext A X) : X → A → Prop := strictApproxConv G.I G.E

/-- Definitional expansion of `RoughContext.strictBlackDia`. -/
lemma strictBlackDia_def (G : RoughContext A X) : G.strictBlackDia = strictApproxConv G.I G.E :=
  rfl

@[simp, grind =]
theorem strictBlackDia_iff {G : RoughContext A X} {x : X} {a : A} :
    G.strictBlackDia x a ↔ G.strictBox a x :=
  Iff.rfl

/-- `G.strictBlackDia` coincides with `Function.swap G.strictBox`. -/
theorem strictBlackDia_eq_swap_strictBox (G : RoughContext A X) :
    G.strictBlackDia = Function.swap G.strictBox := by
  funext x a
  exact propext G.strictBlackDia_iff

/-- In any rough formal context `G`, `G.strictBox` is contained in `G.I` ($S_\Box \subseteq I$). -/
theorem strictBox_le_I (G : RoughContext A X) : G.strictBox ≤ G.I := by
  rw [G.strictBox_def]
  exact strictApprox_le_I_of_refl G.equivE.refl

/-- In any rough formal context `G`, `G.I` is contained in `G.laxBox` ($I \subseteq R_\Box$). -/
theorem I_le_laxBox (G : RoughContext A X) : G.I ≤ G.laxBox := by
  rw [G.laxBox_def]
  exact I_le_laxApprox_of_refl G.equivE.refl

/-- Pointwise polar characterization of $S_{\Diamondblack} = J ; E$ on a rough formal context `G`:
`G.strictBlackDia x a ↔ x ∈ lowerPolar G.J (lowerPolar G.E {a})`. -/
theorem strictBlackDia_iff_mem_lowerPolar (G : RoughContext A X) (x : X) (a : A) :
    G.strictBlackDia x a ↔ x ∈ lowerPolar G.J (lowerPolar G.E {a}) := by
  rw [G.strictBlackDia_def, G.j_def]
  exact strictApproxConv_eq_relComp_swap_I_E_of_equivalence G.equivE x a

/-- Pointwise relational composition characterization of $S_{\Diamondblack} = J ; E$ on a rough
formal context `G`. -/
theorem strictBlackDia_iff_relComp (G : RoughContext A X) (x : X) (a : A) :
    G.strictBlackDia x a ↔ relComp G.J G.E x a := by
  rw [G.strictBlackDia_iff_mem_lowerPolar, ← relComp_iff_mem_lowerPolar]

/-- In any rough formal context `G`, the converse strict approximation equals the relational
composition $S_{\Diamondblack} = J ; E$. -/
theorem strictBlackDia_eq_relComp (G : RoughContext A X) :
    G.strictBlackDia = relComp G.J G.E := by
  funext x a
  exact propext (G.strictBlackDia_iff_relComp x a)

end RoughContext

section StrictApproxRewriting

variable {A : Type u} {X : Type v}

/-- For any polarity `(A, X, I)` and any $I$-compatible object relation `E : A → A → Prop`, `E` is
reflexive if and only if `strictApprox I E` is contained in `I`. -/
theorem refl_iff_strictApprox_le_of_isICompatAA {I : A → X → Prop} {E : A → A → Prop}
    (hE : IsICompatAA I E) :
    (∀ a, E a a) ↔ ∀ a x, strictApprox I E a x → I a x :=
  refl_iff_strictApprox_subset_I (isICompatAA_iff.mp hE).2

/-- For any polarity `(A, X, I)` and any $I$-compatible object relation `E : A → A → Prop` whose
associated strict approximation `strictApprox I E` is $I$-compatible, `E` is transitive if and only
if `strictApprox I E` is contained in its $I$-composition with itself. -/
theorem trans_iff_strictApprox_le_iCompAX {I : A → X → Prop} {E : A → A → Prop}
    (hE : IsICompatAA I E) (hS : IsICompatAX I (strictApprox I E)) :
    (∀ a b c, E a b → E b c → E a c) ↔
      ∀ a x, strictApprox I E a x → iCompAX I (strictApprox I E) (strictApprox I E) a x := by
  simpa only [iCompAX_iff] using
    trans_iff_strictApprox_subset_iComp (isICompatAA_iff.mp hE).2 (isICompatAX_iff.mp hS).1

/-- Combined rewriting of reflexivity and transitivity of an $I$-compatible relation `E` in terms
of its $I$-compatible strict approximation `strictApprox I E`. -/
theorem refl_and_trans_iff_strictApprox {I : A → X → Prop} {E : A → A → Prop}
    (hE : IsICompatAA I E) (hS : IsICompatAX I (strictApprox I E)) :
    ((∀ a, E a a) ↔ ∀ a x, strictApprox I E a x → I a x) ∧
      ((∀ a b c, E a b → E b c → E a c) ↔
        ∀ a x, strictApprox I E a x → iCompAX I (strictApprox I E) (strictApprox I E) a x) :=
  ⟨refl_iff_strictApprox_le_of_isICompatAA hE, trans_iff_strictApprox_le_iCompAX hE hS⟩

/-- An $I$-compatible equivalence relation `E` on `Fin 2` need not induce an $I$-compatible strict
approximation `strictApprox I E`. -/
theorem exists_isICompatAA_equiv_not_isICompatAX_strictApprox :
    ∃ (I : Fin 2 → Fin 2 → Prop) (E : Fin 2 → Fin 2 → Prop),
      Equivalence E ∧ IsICompatAA I E ∧ ¬ IsICompatAX I (strictApprox I E) := by
  obtain ⟨I, E, heq, hE, hnot⟩ := exists_iCompat_equiv_not_iCompat_strictApprox
  exact ⟨I, E, heq, isICompatAA_iff.mpr hE, fun hS ↦ hnot ((isICompatAX_iff.mp hS).1 0)⟩

/-- Conversely, an equivalence relation `E` on `Fin 2` whose strict approximation
`strictApprox I E` is $I$-compatible need not itself be $I$-compatible. -/
theorem exists_isICompatAX_strictApprox_equiv_not_isICompatAA :
    ∃ (I : Fin 2 → Fin 2 → Prop) (E : Fin 2 → Fin 2 → Prop),
      Equivalence E ∧ IsICompatAX I (strictApprox I E) ∧ ¬ IsICompatAA I E := by
  let I : Fin 2 → Fin 2 → Prop := fun _ x ↦ x = 0
  let E : Fin 2 → Fin 2 → Prop := Eq
  have hS_eq : strictApprox I E = I := by
    funext a x
    exact propext ⟨fun h ↦ h a rfl, fun h _ hab ↦ hab ▸ h⟩
  have hS_compat : IsICompatAX I (strictApprox I E) := by
    rw [hS_eq]
    exact isICompatAX_self I
  refine ⟨I, E, eq_equivalence, hS_compat, fun hE ↦ ?_⟩
  have h0 : Order.IsExtent I (lowerPolar E {0}) := (isICompatAA_iff.mp hE).1 0
  have h1mem : (1 : Fin 2) ∈ lowerPolar I (upperPolar I (lowerPolar E {0})) := by
    intro x hx
    have h0x : I 0 x := hx (by rw [mem_lowerPolar_singleton])
    exact h0x
  rw [h0.eq, mem_lowerPolar_singleton] at h1mem
  exact absurd h1mem (by decide)

end StrictApproxRewriting

/-- A *compatible rough formal context* is a rough formal context $\mathbb{G} = (A, X, I, E)$ in
which both the equivalence relation $E$ and its strict approximation $S_\Box$ are $I$-compatible. -/
@[ext]
structure CompatibleRoughContext (A : Type u) (X : Type v) extends RoughContext A X where
  /-- $I$-compatibility of the equivalence relation `E`. -/
  eCompat : IsICompatAA I E
  /-- $I$-compatibility of the strict approximation relation `strictApprox I E`. -/
  strictBoxCompat : IsICompatAX I (strictApprox I E)

namespace CompatibleRoughContext

variable {A : Type u} {X : Type v} {PropVar : Type w}

/-- Canonical enriched formal $\mathcal{L}$-context associated with a compatible rough formal
context `G`, interpreting $\Box$ via `G.strictBox`, $\Diamond$ via `G.strictBlackDia`, and
${\rhd}$ via `G.E`. -/
def toEnrichedContext (G : CompatibleRoughContext A X) : EnrichedContext A X where
  I := G.I
  RBox := G.strictBox
  RDia := G.strictBlackDia
  RRhd := G.E
  rBox_compat := G.strictBoxCompat
  rDia_compat := G.strictBlackDia_eq_swap_strictBox ▸ isICompatXA_swap_iff.mpr G.strictBoxCompat
  rRhd_compat := G.eCompat

/-- Definitional expansion of `CompatibleRoughContext.toEnrichedContext`. -/
lemma toEnrichedContext_def (G : CompatibleRoughContext A X) :
    G.toEnrichedContext =
      { I := G.I
        RBox := G.strictBox
        RDia := G.strictBlackDia
        RRhd := G.E
        rBox_compat := G.strictBoxCompat
        rDia_compat :=
          G.strictBlackDia_eq_swap_strictBox ▸ isICompatXA_swap_iff.mpr G.strictBoxCompat
        rRhd_compat := G.eCompat } := rfl

@[simp, grind =]
theorem toEnrichedContext_I (G : CompatibleRoughContext A X) :
    G.toEnrichedContext.I = G.I := rfl

@[simp, grind =]
theorem toEnrichedContext_rBox (G : CompatibleRoughContext A X) :
    G.toEnrichedContext.RBox = G.strictBox := rfl

@[simp, grind =]
theorem toEnrichedContext_rDia (G : CompatibleRoughContext A X) :
    G.toEnrichedContext.RDia = G.strictBlackDia := rfl

@[simp, grind =]
theorem toEnrichedContext_rRhd (G : CompatibleRoughContext A X) :
    G.toEnrichedContext.RRhd = G.E := rfl

/-- In `G.toEnrichedContext`, the converse relation `RBlackDia` equals `G.strictBlackDia`. -/
@[simp, grind =]
theorem toEnrichedContext_rBlackDia (G : CompatibleRoughContext A X) :
    G.toEnrichedContext.RBlackDia = G.strictBlackDia := by
  rw [EnrichedContext.rBlackDia_def, G.toEnrichedContext_rBox, G.strictBlackDia_eq_swap_strictBox]

/-- `G.toEnrichedContext` satisfies the modal reflexivity condition `boxRefl`
($S_\Box \subseteq I$). -/
theorem toEnrichedContext_satisfies_boxRefl (G : CompatibleRoughContext A X) :
    G.toEnrichedContext.SatisfiesExtAxiom .boxRefl := by
  rw [EnrichedContext.satisfiesExtAxiom_def]
  exact fun a x hax ↦ G.strictBox_le_I a x hax

/-- `G.toEnrichedContext` satisfies the modal transitivity condition `boxTrans`
($S_\Box \subseteq S_\Box ;_I S_\Box$). -/
theorem toEnrichedContext_satisfies_boxTrans (G : CompatibleRoughContext A X) :
    G.toEnrichedContext.SatisfiesExtAxiom .boxTrans := by
  rw [EnrichedContext.satisfiesExtAxiom_def]
  exact (trans_iff_strictApprox_le_iCompAX G.eCompat G.strictBoxCompat).mp
    (fun _ _ _ hab hbc ↦ G.equivE.trans hab hbc)

/-- `G.toEnrichedContext` satisfies the modal symmetry condition `rhdSymm` ($E = E^{-1}$). -/
theorem toEnrichedContext_satisfies_rhdSymm (G : CompatibleRoughContext A X) :
    G.toEnrichedContext.SatisfiesExtAxiom .rhdSymm := by
  rw [EnrichedContext.satisfiesExtAxiom_def]
  funext a b
  exact propext ⟨fun h ↦ EnrichedContext.rBlackRhd_iff.mpr (G.equivE.symm h),
    fun h ↦ G.equivE.symm (EnrichedContext.rBlackRhd_iff.mp h)⟩

/-- For every compatible rough formal context `G`, its associated enriched formal context
`G.toEnrichedContext` satisfies all three axioms in `roughAxioms` (`boxRefl`, `boxTrans`, and
`rhdSymm`). -/
theorem toEnrichedContext_satisfies_roughAxioms (G : CompatibleRoughContext A X) :
    ∀ ax ∈ roughAxioms, G.toEnrichedContext.SatisfiesExtAxiom ax := by
  intro ax hax
  rw [mem_roughAxioms_iff] at hax
  rcases hax with rfl | rfl | rfl
  · exact G.toEnrichedContext_satisfies_boxRefl
  · exact G.toEnrichedContext_satisfies_boxTrans
  · exact G.toEnrichedContext_satisfies_rhdSymm

/-- Soundness of the logic `DerivesExt roughAxioms` with respect to every compatible rough formal
context `G`. -/
theorem validOnFrame_of_derivesExt_roughAxioms (G : CompatibleRoughContext A X)
    {φ ψ : Formula PropVar} (h : DerivesExt roughAxioms φ ψ) :
    G.toEnrichedContext.ValidOnFrame φ ψ :=
  DerivesExt.sound h G.toEnrichedContext_satisfies_roughAxioms

/-- `G.toEnrichedContext` is reflexive as an enriched formal context. -/
theorem toEnrichedContext_isReflexive (G : CompatibleRoughContext A X) :
    G.toEnrichedContext.IsReflexive :=
  EnrichedContext.isReflexive_iff.mpr
    ⟨fun a x hax ↦ G.strictBox_le_I a x hax,
      fun x a hxa ↦ EnrichedContext.j_iff.mpr (G.strictBox_le_I a x hxa)⟩

/-- `G.toEnrichedContext` is symmetric as an enriched formal context. -/
theorem toEnrichedContext_isSymmetric (G : CompatibleRoughContext A X) :
    G.toEnrichedContext.IsSymmetric :=
  EnrichedContext.isSymmetric_iff.mpr G.toEnrichedContext_rBlackDia.symm

/-- Every compatible rough formal context gives rise to a conceptual approximation space via
`G.toEnrichedContext`. -/
theorem toEnrichedContext_isConceptualApproxSpace (G : CompatibleRoughContext A X) :
    G.toEnrichedContext.IsConceptualApproxSpace := by
  rw [EnrichedContext.isConceptualApproxSpace_iff]
  intro a x hax
  rw [iCompAX_iff] at hax
  have hx : x ∈ upperPolar G.I (lowerPolar G.toEnrichedContext.RBlackBox {x}) := by
    intro b hb
    rw [mem_lowerPolar_singleton, EnrichedContext.rBlackBox_iff, G.toEnrichedContext_rDia,
      G.strictBlackDia_iff] at hb
    exact G.strictBox_le_I b x hb
  exact G.strictBox_le_I a x (hax hx)

end CompatibleRoughContext

section WitnessRoughContext

/-- Indiscernibility relation on `Fin 3` partitioning `{0, 1, 2}` into `{0, 1}` and `{2}`. -/
def witnessIndiscRel (a b : Fin 3) : Prop :=
  (a.val < 2 ∧ b.val < 2) ∨ a = b

/-- Definitional expansion of `witnessIndiscRel`. -/
lemma witnessIndiscRel_def (a b : Fin 3) :
    witnessIndiscRel a b = ((a.val < 2 ∧ b.val < 2) ∨ a = b) := rfl

@[simp, grind =]
theorem witnessIndiscRel_iff {a b : Fin 3} :
    witnessIndiscRel a b ↔ (a.val < 2 ∧ b.val < 2) ∨ a = b := Iff.rfl

/-- `witnessIndiscRel` is an equivalence relation on `Fin 3`. -/
theorem equivalence_witnessIndiscRel : Equivalence witnessIndiscRel where
  refl _ := Or.inr rfl
  symm h := by
    rcases h with ⟨ha, hb⟩ | rfl
    · exact Or.inl ⟨hb, ha⟩
    · exact Or.inr rfl
  trans h₁ h₂ := by
    rcases h₁ with ⟨ha, hb⟩ | rfl
    · rcases h₂ with ⟨_, hc⟩ | rfl
      · exact Or.inl ⟨ha, hc⟩
      · exact Or.inl ⟨ha, hb⟩
    · exact h₂

/-- Non-degenerate compatible rough formal context on `Fin 3` with incidence `neRel (Fin 3)` and
indiscernibility relation `witnessIndiscRel` (equivalence classes `{0, 1}` and `{2}`). -/
def witnessRoughContext : CompatibleRoughContext (Fin 3) (Fin 3) where
  I := neRel (Fin 3)
  E := witnessIndiscRel
  equivE := equivalence_witnessIndiscRel
  eCompat := isICompatAA_iff.mpr ⟨fun _ ↦ isExtent_neRel _, fun _ ↦ isExtent_neRel _⟩
  strictBoxCompat := isICompatAX_iff.mpr ⟨fun _ ↦ isExtent_neRel _, fun _ ↦ isIntent_neRel _⟩

/-- Non-degeneracy of `witnessRoughContext`: `E` is neither equality nor universal (`E 0 1` and
`¬ E 0 2`), `strictBox` is nonempty (`strictBox 0 2`), and both inclusions in
`strictBox ⊂ I ⊂ laxBox` are strict. -/
theorem witnessRoughContext_nontrivial :
    witnessRoughContext.E 0 1 ∧
      ¬ witnessRoughContext.E 0 2 ∧
      witnessRoughContext.strictBox 0 2 ∧
      witnessRoughContext.strictBox ≠ witnessRoughContext.I ∧
      witnessRoughContext.I ≠ witnessRoughContext.laxBox := by
  refine ⟨Or.inl ⟨by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · rintro (⟨_, h2⟩ | h02)
    · exact absurd h2 (by decide)
    · exact absurd h02 (by decide)
  · intro b hb
    change b ≠ 2
    rcases hb with ⟨_, hb2⟩ | rfl
    · intro hEq
      subst hEq
      exact absurd hb2 (by decide)
    · decide
  · intro hEq
    have h01 : witnessRoughContext.strictBox 0 1 := by
      have hiff : witnessRoughContext.strictBox 0 1 = witnessRoughContext.I 0 1 :=
        congrFun (congrFun hEq 0) 1
      exact hiff.mpr (show (0 : Fin 3) ≠ 1 by decide)
    have h11 : neRel (Fin 3) 1 1 := h01 1 (Or.inl ⟨by decide, by decide⟩)
    exact neRel_iff.mp h11 rfl
  · intro hEq
    have h00 : witnessRoughContext.I 0 0 := by
      have hiff : witnessRoughContext.I 0 0 = witnessRoughContext.laxBox 0 0 :=
        congrFun (congrFun hEq 0) 0
      exact hiff.mpr (RoughContext.laxBox_iff.mpr
        ⟨1, Or.inl ⟨by decide, by decide⟩, neRel_iff.mpr (by decide)⟩)
    exact neRel_iff.mp h00 rfl

end WitnessRoughContext

end RoughFormalContexts

end Papers.arxiv_2401_10143
