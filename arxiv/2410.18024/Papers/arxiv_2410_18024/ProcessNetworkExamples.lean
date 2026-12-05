module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adittya Chaudhuri, Ralf Köhl, Olaf
   Wolkenhauer, "A mathematical framework to study organising principles in graphical
   representations of biochemical processes", arXiv:2410.18024 (v1),
   https://arxiv.org/abs/2410.18024v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Tactic.FinCases
public import Papers.arxiv_2410_18024.ProcessNetwork

/-!
# Biochemical Process Network Examples and Petri Nets with Links

This module formalizes the concrete biochemical process network examples from Section 3 and
Subsection 4.1 of Chaudhuri, Köhl, and Wolkenhauer (`arXiv:2410.18024v1`), together with the
relation between `3`-legged process networks and Petri nets with links (Remark 4.6).

## Main declarations

* `Papers.arxiv_2410_18024.fig8ProcessNetwork`: General `n`-legged process species (`n ≥ 5`,
  Equation (3.1) / Figure 8).
* `Papers.arxiv_2410_18024.erkProcessNetwork`, `Papers.arxiv_2410_18024.fig9ProcessNetwork`:
  ERK phosphorylation (Figure 1) and two-species MAPK signaling with shared modulator and
  intermediate entities (Figure 9).
* `Papers.arxiv_2410_18024.fig10_isEmpty_hom_B_B'`,
  `Papers.arxiv_2410_18024.fig10_isEmpty_hom_Bbar_B'`,
  `Papers.arxiv_2410_18024.fig10_isEmpty_hom_B'_B`,
  `Papers.arxiv_2410_18024.fig10_isEmpty_hom_B'_Bbar`: Modulator distinction (Figure 10).
* `Papers.arxiv_2410_18024.ex36F`, `Papers.arxiv_2410_18024.ex36Fbar`,
  `Papers.arxiv_2410_18024.ex36F'`, `Papers.arxiv_2410_18024.ex36_isEmpty_hom_Bbar'_B'`:
  Zooming-out and zooming-in morphisms (Example 3.6 / Figure 11).
* `Papers.arxiv_2410_18024.fig12_embedding_eq`: Embedding `Process_2 ↪ Process_4` (Figure 12).
* `Papers.arxiv_2410_18024.SchLPetri`, `Papers.arxiv_2410_18024.LPetriNet`,
  `Papers.arxiv_2410_18024.ProcessNetwork.toLPetriNet`,
  `Papers.arxiv_2410_18024.IsGloballySrcInjectiveLPetriNet`,
  `Papers.arxiv_2410_18024.no_globallySrcInjective_lPetriNet_representing_fig9`,
  `Papers.arxiv_2410_18024.IsBioLPetriNet`,
  `Papers.arxiv_2410_18024.LPetriNet.toProcessNetwork3`,
  `Papers.arxiv_2410_18024.LPetriNet.isoToProcessNetwork3ToLPetriNet`,
  `Papers.arxiv_2410_18024.ProcessNetwork.toLPetriNetIsoEquiv`,
  `Papers.arxiv_2410_18024.processNetwork3IsoClassesEquivBioLPetriNet`:
  Schema category `Sch(LPetri)`, counterexample to global source-map injectivity in Remark 4.6,
  and the repaired fiberwise-injective functorial correspondence with `ProcessNetwork 3`.

## Source correspondence

* Equation (3.1) & Figure 8 ↔ `fig8ProcessNetwork`, `fig8_evalLegs_*`
* Subsection 3.2 (Figures 1 and 9) ↔ `erkProcessNetwork`, `fig9ProcessNetwork`
* Subsection 3.3 (Figure 10 & Example 3.6 / Figure 11) ↔ `fig10*`, `ex36*`
* Proposition 4.5 (Figure 12) ↔ `fig12B`, `fig12B'`, `fig12_embedding_eq`
* Remark 4.6 (Relation to Petri net with link, `main.tex:1382–1392`) ↔ `SchLPetri`, `LPetriNet`,
  `IsGloballySrcInjectiveLPetriNet`, `no_globallySrcInjective_lPetriNet_representing_fig9`,
  `IsBioLPetriNet`, `LPetriNet.toProcessNetwork3`, `LPetriNet.isoToProcessNetwork3ToLPetriNet`,
  `ProcessNetwork.toLPetriNetIsoEquiv`, `processNetwork3IsoClassesEquivBioLPetriNet`

## Formalization Notes

Remark 4.6 (`main.tex:1391`, `arXiv:2410.18024v1`) requires the global source maps
`P(src_I)`, `P(src_L)`, `P(src_O)` to be injective (with a minor domain typo `Input arc` for
`Output arc` on `src_O`). Global injectivity fails whenever two distinct process species share an
entity on the same leg (disproved on `fig9ProcessNetwork` in
`no_globallySrcInjective_lPetriNet_representing_fig9`). Replacing global injectivity by fiberwise
injectivity over each transition (`IsBioLPetriNet`) restores the exact correspondence with
`ProcessNetwork 3` up to natural isomorphism of arc sets. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2410_18024

open CategoryTheory

universe u

/-! ### 1. General `n`-Legged Species (Figure 8) and Biochemical Examples (Figures 1 & 9) -/

/-- The entities of the general `n`-legged process species example (`n ≥ 5`) with non-missing legs
`l_1, l_3, l_4, l_n` and missing legs `l_2, l_5, ..., l_{n-1}`. -/
inductive Fig8Entity : Type
  | e11 | e31 | e32 | e41 | e42 | e43 | en1 | en2
  deriving DecidableEq

/-- The general `n`-legged process network (`n ≥ 5`) whose single process species `b` has
evaluation function:
* `b_legs(l_1) = e^b_{11}`, `b_legs(l_2) = 0`, `b_legs(l_3) = e^b_{31} + e^b_{32}`,
* `b_legs(l_4) = e^b_{41} + e^b_{42} + e^b_{43}`, `b_legs(l_k) = 0` for `5 ≤ k + 1 ≤ n - 1`,
* `b_legs(l_n) = e^b_{n1} + e^b_{n2}`. -/
noncomputable abbrev fig8ProcessNetwork (n : ℕ) : ProcessNetwork n where
  E := Fig8Entity
  B := Unit
  leg i _ :=
    if i.val = 0 then BoolFreeMonoid.of .e11
    else if i.val = 2 then BoolFreeMonoid.of .e31 + BoolFreeMonoid.of .e32
    else if i.val = 3 then
      BoolFreeMonoid.of .e41 + BoolFreeMonoid.of .e42 + BoolFreeMonoid.of .e43
    else if i.val = n - 1 then BoolFreeMonoid.of .en1 + BoolFreeMonoid.of .en2
    else 0

theorem fig8_evalLegs_l1 (n : ℕ) (hn : 5 ≤ n) :
    (fig8ProcessNetwork n).evalLegs () ⟨0, by omega⟩ = BoolFreeMonoid.of .e11 := rfl

theorem fig8_evalLegs_l2 (n : ℕ) (hn : 5 ≤ n) :
    (fig8ProcessNetwork n).evalLegs () ⟨1, by omega⟩ = 0 := by
  rw [ProcessNetwork.evalLegs_apply]
  dsimp [fig8ProcessNetwork]
  split_ifs <;> first | rfl | omega

theorem fig8_evalLegs_l3 (n : ℕ) (hn : 5 ≤ n) :
    (fig8ProcessNetwork n).evalLegs () ⟨2, by omega⟩ =
      BoolFreeMonoid.of .e31 + BoolFreeMonoid.of .e32 := rfl

theorem fig8_evalLegs_l4 (n : ℕ) (hn : 5 ≤ n) :
    (fig8ProcessNetwork n).evalLegs () ⟨3, by omega⟩ =
      BoolFreeMonoid.of .e41 + BoolFreeMonoid.of .e42 + BoolFreeMonoid.of .e43 := rfl

theorem fig8_evalLegs_mid (n : ℕ) (k : Fin n) (hk1 : 4 ≤ k.val)
    (hk2 : k.val < n - 1) :
    (fig8ProcessNetwork n).evalLegs () k = 0 := by
  rw [ProcessNetwork.evalLegs_apply]
  dsimp [fig8ProcessNetwork]
  split_ifs <;> first | rfl | omega

theorem fig8_evalLegs_ln (n : ℕ) (hn : 5 ≤ n) :
    (fig8ProcessNetwork n).evalLegs () ⟨n - 1, by omega⟩ =
      BoolFreeMonoid.of .en1 + BoolFreeMonoid.of .en2 := by
  rw [ProcessNetwork.evalLegs_apply]
  dsimp [fig8ProcessNetwork]
  split_ifs <;> first | rfl | omega

/-- The set `M = {MEK-P, ERK, ERK-P, ATP, ADP}` of molecules in the ERK activation reaction. -/
inductive ErkMolecule : Type
  | mekP | erk | erkP | atp | adp
  deriving DecidableEq

/-- The set `T = {macromolecule, simple chemical}` of molecule glyph types in SBGN-PD. -/
inductive MoleculeType : Type
  | macromolecule | simpleChemical
  deriving DecidableEq

/-- The entity type `E = M × T` for the ERK phosphorylation example. -/
abbrev ErkEntity : Type := ErkMolecule × MoleculeType

/-- `e^b_{11} = (ATP, simple chemical)`. -/
def erk_e11 : ErkEntity := (.atp, .simpleChemical)
/-- `e^b_{12} = (ERK, macromolecule)`. -/
def erk_e12 : ErkEntity := (.erk, .macromolecule)
/-- `e^b_{21} = (MEK-P, macromolecule)`. -/
def erk_e21 : ErkEntity := (.mekP, .macromolecule)
/-- `e^b_{31} = (ERK-P, macromolecule)`. -/
def erk_e31 : ErkEntity := (.erkP, .macromolecule)
/-- `e^b_{32} = (ADP, simple chemical)`. -/
def erk_e32 : ErkEntity := (.adp, .simpleChemical)

/-- The `3`-legged process network `ℬ = (E = M × T, B = {b}, {l_1, l_2, l_3})` modeling the
MEK-P-modulated phosphorylation of ERK into ERK-P (Figure 1). -/
noncomputable abbrev erkProcessNetwork : ProcessNetwork 3 where
  E := ErkEntity
  B := Unit
  leg
    | ⟨0, _⟩, () => BoolFreeMonoid.of erk_e11 + BoolFreeMonoid.of erk_e12
    | ⟨1, _⟩, () => BoolFreeMonoid.of erk_e21
    | ⟨2, _⟩, () => BoolFreeMonoid.of erk_e31 + BoolFreeMonoid.of erk_e32

@[simp] theorem erkProcessNetwork_relevantEntities_l1 :
    erkProcessNetwork.relevantEntities 0 () = ({erk_e11, erk_e12} : Finset ErkEntity) := by
  ext e
  simp [erkProcessNetwork, ProcessNetwork.relevantEntities_eq_support, BoolFreeMonoid.support_add]

@[simp] theorem erkProcessNetwork_relevantEntities_l2 :
    erkProcessNetwork.relevantEntities 1 () = ({erk_e21} : Finset ErkEntity) := by
  ext e; simp [erkProcessNetwork, ProcessNetwork.relevantEntities_eq_support]

@[simp] theorem erkProcessNetwork_relevantEntities_l3 :
    erkProcessNetwork.relevantEntities 2 () = ({erk_e31, erk_e32} : Finset ErkEntity) := by
  ext e
  simp [erkProcessNetwork, ProcessNetwork.relevantEntities_eq_support, BoolFreeMonoid.support_add]

@[simp] theorem erkProcessNetwork_relevantEntitiesCard_l1 :
    erkProcessNetwork.relevantEntitiesCard 0 () = 2 := by
  rw [ProcessNetwork.relevantEntitiesCard_def, erkProcessNetwork_relevantEntities_l1]; decide

@[simp] theorem erkProcessNetwork_relevantEntitiesCard_l2 :
    erkProcessNetwork.relevantEntitiesCard 1 () = 1 := by
  rw [ProcessNetwork.relevantEntitiesCard_def, erkProcessNetwork_relevantEntities_l2]; decide

@[simp] theorem erkProcessNetwork_relevantEntitiesCard_l3 :
    erkProcessNetwork.relevantEntitiesCard 2 () = 2 := by
  rw [ProcessNetwork.relevantEntitiesCard_def, erkProcessNetwork_relevantEntities_l3]; decide

/-- The two process species `B = {b, b'}` of the two-step MAPK phosphorylation process network. -/
inductive Fig9Species : Type
  | b | b'
  deriving DecidableEq

/-- The entities of the two-species process network with shared modulator `e^b_{21} = e^{b'}_{21}`
and shared intermediate product/substrate `e^b_{31} = e^{b'}_{11}`. -/
inductive Fig9Entity : Type
  | eb11 | eb12 | eb21 | eb31 | eb32 | eb'12 | eb'31 | eb'32
  deriving DecidableEq

/-- In the two-species process network, `e^{b'}_{21}` is equal to `e^b_{21}`. -/
abbrev Fig9Entity.eb'21 : Fig9Entity := .eb21
/-- In the two-species process network, `e^{b'}_{11}` is equal to `e^b_{31}`. -/
abbrev Fig9Entity.eb'11 : Fig9Entity := .eb31

/-- The `3`-legged process network with two process species `B = {b, b'}` and shared entities
`e^b_{21} = e^{b'}_{21}` and `e^b_{31} = e^{b'}_{11}` (Figure 9). -/
noncomputable abbrev fig9ProcessNetwork : ProcessNetwork 3 where
  E := Fig9Entity
  B := Fig9Species
  leg
    | ⟨0, _⟩, .b => BoolFreeMonoid.of .eb11 + BoolFreeMonoid.of .eb12
    | ⟨1, _⟩, .b => BoolFreeMonoid.of .eb21
    | ⟨2, _⟩, .b => BoolFreeMonoid.of .eb31 + BoolFreeMonoid.of .eb32
    | ⟨0, _⟩, .b' => BoolFreeMonoid.of .eb'11 + BoolFreeMonoid.of .eb'12
    | ⟨1, _⟩, .b' => BoolFreeMonoid.of .eb'21
    | ⟨2, _⟩, .b' => BoolFreeMonoid.of .eb'31 + BoolFreeMonoid.of .eb'32

/-- Both reactions `b` and `b'` in `fig9ProcessNetwork` share the same modulator entity
`e^b_{21} = e^{b'}_{21}` on leg `l_2`. -/
theorem fig9ProcessNetwork_shared_modulator :
    fig9ProcessNetwork.relevantEntities 1 .b = fig9ProcessNetwork.relevantEntities 1 .b' := rfl

/-- The product of reaction `b` on leg `l_3` and the substrate of reaction `b'` on leg `l_1`
intersect in the shared intermediate entity `e^b_{31} = e^{b'}_{11}`. -/
theorem fig9ProcessNetwork_shared_intermediate :
    fig9ProcessNetwork.relevantEntities 2 .b ∩ fig9ProcessNetwork.relevantEntities 0 .b' =
      ({Fig9Entity.eb31} : Finset Fig9Entity) := by
  ext e
  simp only [fig9ProcessNetwork, ProcessNetwork.relevantEntities_eq_support, Finset.mem_inter,
    BoolFreeMonoid.support_add, BoolFreeMonoid.support_of, Finset.mem_union, Finset.mem_singleton]
  rcases e <;> decide

/-! ### 2. Modulator Distinction (Figure 10) and Zooming Morphisms (Example 3.6 / Figure 11) -/

/-- The six entities `E = {e_1, e_2, e_3, e_4, e_5, e_6}` of the process network `ℬ` in Figures
10 and 11. -/
inductive Fig10EntityB : Type
  | e1 | e2 | e3 | e4 | e5 | e6
  deriving DecidableEq

/-- The two process species `B = {b_1, b_2}` of the process network `ℬ` in Figures 10 and 11. -/
inductive Fig10SpeciesB : Type
  | b1 | b2
  deriving DecidableEq

/-- The four entities `E' = {e'_1, e'_2, e'_3, e'_4}` of the process network `ℬ'` in Figure 10. -/
inductive Fig10EntityB' : Type
  | e'1 | e'2 | e'3 | e'4
  deriving DecidableEq

/-- The two entities `Ē = {ē_1, ē_2}` of the process network `ℬ̄` in Figure 10. -/
inductive Fig10EntityBbar : Type
  | ebar1 | ebar2
  deriving DecidableEq

/-- The `3`-legged process network `ℬ` from Figure 10 with species `{b_1, b_2}` and no modulators
(`l_2(b_1) = 0`, `l_2(b_2) = 0`). -/
noncomputable abbrev fig10B : ProcessNetwork 3 where
  E := Fig10EntityB
  B := Fig10SpeciesB
  leg
    | ⟨0, _⟩, .b1 => BoolFreeMonoid.of .e3 + BoolFreeMonoid.of .e4
    | ⟨1, _⟩, .b1 => 0
    | ⟨2, _⟩, .b1 => BoolFreeMonoid.of .e1 + BoolFreeMonoid.of .e2
    | ⟨0, _⟩, .b2 => BoolFreeMonoid.of .e5
    | ⟨1, _⟩, .b2 => 0
    | ⟨2, _⟩, .b2 => BoolFreeMonoid.of .e2 + BoolFreeMonoid.of .e6

/-- The `3`-legged process network `ℬ'` from Figure 10 with a single species `b'` influenced by
modulator `e'_4` on leg `l'_2`. -/
noncomputable abbrev fig10B' : ProcessNetwork 3 where
  E := Fig10EntityB'
  B := Unit
  leg
    | ⟨0, _⟩, () => BoolFreeMonoid.of .e'1 + BoolFreeMonoid.of .e'2
    | ⟨1, _⟩, () => BoolFreeMonoid.of .e'4
    | ⟨2, _⟩, () => BoolFreeMonoid.of .e'3

/-- The `3`-legged process network `ℬ̄` from Figure 10 with a single species `b̄` and no modulator
(`l̄_2(b̄) = 0`). -/
noncomputable abbrev fig10Bbar : ProcessNetwork 3 where
  E := Fig10EntityBbar
  B := Unit
  leg
    | ⟨0, _⟩, () => BoolFreeMonoid.of .ebar1
    | ⟨1, _⟩, () => 0
    | ⟨2, _⟩, () => BoolFreeMonoid.of .ebar2

/-- There cannot exist a morphism of process networks from `ℬ` to `ℬ'` in Figure 10. -/
theorem fig10_isEmpty_hom_B_B' : IsEmpty (ProcessNetwork.Hom fig10B fig10B') :=
  ProcessNetwork.isEmpty_hom_of_missing_to_non_missing (P := fig10B) (Q := fig10B')
    1 Fig10SpeciesB.b1 rfl (fun () ↦ BoolFreeMonoid.of_ne_zero Fig10EntityB'.e'4)

/-- There cannot exist a morphism of process networks from `ℬ̄` to `ℬ'` in Figure 10. -/
theorem fig10_isEmpty_hom_Bbar_B' : IsEmpty (ProcessNetwork.Hom fig10Bbar fig10B') :=
  ProcessNetwork.isEmpty_hom_of_missing_to_non_missing (P := fig10Bbar) (Q := fig10B')
    1 () rfl (fun () ↦ BoolFreeMonoid.of_ne_zero Fig10EntityB'.e'4)

/-- There cannot exist a morphism of process networks from `ℬ'` to `ℬ` in Figure 10. -/
theorem fig10_isEmpty_hom_B'_B : IsEmpty (ProcessNetwork.Hom fig10B' fig10B) :=
  ProcessNetwork.isEmpty_hom_of_non_missing_to_missing (P := fig10B') (Q := fig10B)
    1 () (BoolFreeMonoid.of_ne_zero Fig10EntityB'.e'4) (fun | .b1 => rfl | .b2 => rfl)

/-- There cannot exist a morphism of process networks from `ℬ'` to `ℬ̄` in Figure 10. -/
theorem fig10_isEmpty_hom_B'_Bbar : IsEmpty (ProcessNetwork.Hom fig10B' fig10Bbar) :=
  ProcessNetwork.isEmpty_hom_of_non_missing_to_missing (P := fig10B') (Q := fig10Bbar)
    1 () (BoolFreeMonoid.of_ne_zero Fig10EntityB'.e'4) (fun () ↦ rfl)

/-- The three entities `Ē = {e_2, e_5, e_6}` of the zoomed-out process network `ℬ̄` in Example
3.6 (Figure 11, top right). -/
inductive Ex36EntityBbar : Type
  | e2 | e5 | e6
  deriving DecidableEq

/-- The five entities `E' = {e'_1, e'_2, e, e'_3, e'_4}` of the full ERK phosphorylation network
`ℬ'` in Example 3.6 (Figure 11, middle left). -/
inductive Ex36EntityB' : Type
  | e'1 | e'2 | e | e'3 | e'4
  deriving DecidableEq

/-- The three entities `Ē' = {e'_1, e, e'_3}` of the zoomed-out ERK phosphorylation network `ℬ̄'`
(omitting ATP and ADP) in Example 3.6 (Figure 11, middle right). -/
inductive Ex36EntityBbar' : Type
  | e'1 | e | e'3
  deriving DecidableEq

/-- The `3`-legged process network `ℬ = (E, B, {l_i}_3)` in Example 3.6 (Figure 11, top left). -/
noncomputable abbrev ex36B : ProcessNetwork 3 where
  E := Fig10EntityB
  B := Fig10SpeciesB
  leg
    | ⟨0, _⟩, .b1 => BoolFreeMonoid.of .e3 + BoolFreeMonoid.of .e4
    | ⟨1, _⟩, .b1 => BoolFreeMonoid.of .e1 + BoolFreeMonoid.of .e2
    | ⟨2, _⟩, .b1 => 0
    | ⟨0, _⟩, .b2 => BoolFreeMonoid.of .e5
    | ⟨1, _⟩, .b2 => BoolFreeMonoid.of .e2 + BoolFreeMonoid.of .e6
    | ⟨2, _⟩, .b2 => 0

/-- The zoomed-out `3`-legged process network `ℬ̄ = (Ē, B̄, {l̄_i}_3)` in Example 3.6
(Figure 11, top right). -/
noncomputable abbrev ex36Bbar : ProcessNetwork 3 where
  E := Ex36EntityBbar
  B := Unit
  leg
    | ⟨0, _⟩, () => BoolFreeMonoid.of .e5
    | ⟨1, _⟩, () => BoolFreeMonoid.of .e2 + BoolFreeMonoid.of .e6
    | ⟨2, _⟩, () => 0

/-- The entity map `α : E → Ē` of the zooming-out morphism `F : ℬ → ℬ̄` in Example 3.6:
`e_1 ↦ e_6, e_2 ↦ e_2, e_3 ↦ e_5, e_4 ↦ e_5, e_5 ↦ e_5, e_6 ↦ e_6`. -/
def ex36Alpha : Fig10EntityB → Ex36EntityBbar
  | .e1 => .e6 | .e2 => .e2 | .e3 => .e5 | .e4 => .e5 | .e5 => .e5 | .e6 => .e6

/-- The zooming-out morphism `F = (α, β) : ℬ → ℬ̄` in Example 3.6. -/
noncomputable def ex36F : ProcessNetwork.Hom ex36B ex36Bbar where
  entityMap := ex36Alpha
  speciesMap _ := ()
  comm i b := by
    fin_cases i <;> cases b <;>
      simp [ex36B, ex36Bbar, ex36Alpha, BoolFreeMonoid.add_self, add_comm]

/-- The entity map `ᾱ : Ē → E` of the zooming-in morphism `F̄ : ℬ̄ → ℬ` in Example 3.6:
`e_2 ↦ e_2, e_5 ↦ e_5, e_6 ↦ e_6`. -/
def ex36AlphaBar : Ex36EntityBbar → Fig10EntityB
  | .e2 => .e2 | .e5 => .e5 | .e6 => .e6

/-- The zooming-in morphism `F̄ = (ᾱ, β̄) : ℬ̄ → ℬ` in Example 3.6 sending `b_2 ↦ b_2`. -/
noncomputable def ex36Fbar : ProcessNetwork.Hom ex36Bbar ex36B where
  entityMap := ex36AlphaBar
  speciesMap _ := .b2
  comm i b := by fin_cases i <;> cases b <;> simp [ex36B, ex36Bbar, ex36AlphaBar]

/-- The zooming-in morphism `F̄ : ℬ̄ → ℬ` is a section (right inverse) of the zooming-out morphism
`F : ℬ → ℬ̄`. -/
theorem ex36Fbar_comp_ex36F : ex36Fbar.comp ex36F = ProcessNetwork.Hom.id ex36Bbar := by
  refine ProcessNetwork.Hom.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
  · cases x <;> rfl
  · cases x; rfl

/-- The `3`-legged process network `ℬ' = (E', B', {l'_i}_3)` in Example 3.6 (Figure 11, middle
left) modeling ERK phosphorylation with ATP and ADP. -/
noncomputable abbrev ex36B' : ProcessNetwork 3 where
  E := Ex36EntityB'
  B := Unit
  leg
    | ⟨0, _⟩, () => BoolFreeMonoid.of .e'1 + BoolFreeMonoid.of .e'2
    | ⟨1, _⟩, () => BoolFreeMonoid.of .e
    | ⟨2, _⟩, () => BoolFreeMonoid.of .e'3 + BoolFreeMonoid.of .e'4

/-- The zoomed-out `3`-legged process network `ℬ̄' = (Ē', B̄', {l̄'_i}_3)` in Example 3.6
(Figure 11, middle right) where ATP (`e'_2`) and ADP (`e'_4`) are forgotten. -/
noncomputable abbrev ex36Bbar' : ProcessNetwork 3 where
  E := Ex36EntityBbar'
  B := Unit
  leg
    | ⟨0, _⟩, () => BoolFreeMonoid.of .e'1
    | ⟨1, _⟩, () => BoolFreeMonoid.of .e
    | ⟨2, _⟩, () => BoolFreeMonoid.of .e'3

/-- The entity map `α' : E' → Ē'` in Example 3.6 forgetting ATP and ADP:
`e'_1 ↦ e'_1, e'_2 ↦ e'_1, e ↦ e, e'_3 ↦ e'_3, e'_4 ↦ e'_3`. -/
def ex36Alpha' : Ex36EntityB' → Ex36EntityBbar'
  | .e'1 => .e'1 | .e'2 => .e'1 | .e => .e | .e'3 => .e'3 | .e'4 => .e'3

/-- The zooming-out morphism `F' = (α', β') : ℬ' → ℬ̄'` in Example 3.6. -/
noncomputable def ex36F' : ProcessNetwork.Hom ex36B' ex36Bbar' where
  entityMap := ex36Alpha'
  speciesMap _ := ()
  comm i b := by
    fin_cases i <;> cases b <;> simp [ex36B', ex36Bbar', ex36Alpha', BoolFreeMonoid.add_self]

/-- As a consequence of part (c) of Lemma 3.5, there cannot exist a morphism of process networks
from `ℬ̄'` to `ℬ'` in Example 3.6 (since `|ē_{1, b'}| = 1 < 2` on leg `1`). -/
theorem ex36_isEmpty_hom_Bbar'_B' : IsEmpty (ProcessNetwork.Hom ex36Bbar' ex36B') := by
  refine ProcessNetwork.isEmpty_hom_of_card_lt (P := ex36Bbar') (Q := ex36B') 0 () (fun () ↦ ?_)
  have h1 : ex36Bbar'.relevantEntitiesCard 0 () = 1 := by
    simp [ProcessNetwork.relevantEntitiesCard_def, ProcessNetwork.relevantEntities_eq_support,
      ex36Bbar']
  have h2 : ex36B'.relevantEntitiesCard 0 () = 2 := by
    have hsupp : (BoolFreeMonoid.of Ex36EntityB'.e'1 +
        BoolFreeMonoid.of Ex36EntityB'.e'2).support = {.e'1, .e'2} := by
      ext x; simp [BoolFreeMonoid.support_add]
    rw [ProcessNetwork.relevantEntitiesCard_def, ProcessNetwork.relevantEntities_eq_support]
    change (BoolFreeMonoid.of Ex36EntityB'.e'1 +
      BoolFreeMonoid.of Ex36EntityB'.e'2).support.card = 2
    rw [hsupp]; decide
  omega

/-! ### 3. Figure 12 Example of the Full Embedding `Process_2 ↪ Process_4` -/

/-- The five entities `E = {e_1, e_2, e_3, e_4, e_5}` of the process networks `ℬ` and `ℬ'` in
Figure 12. -/
inductive Fig12Entity : Type
  | e1 | e2 | e3 | e4 | e5
  deriving DecidableEq

/-- The `2`-legged process network `ℬ = (E, {b}, {l_1, l_2})` in Figure 12 (left). -/
noncomputable abbrev fig12B : ProcessNetwork 2 where
  E := Fig12Entity
  B := Unit
  leg
    | ⟨0, _⟩, () => BoolFreeMonoid.of Fig12Entity.e1 + BoolFreeMonoid.of Fig12Entity.e2
    | ⟨1, _⟩, () =>
      BoolFreeMonoid.of Fig12Entity.e3 + BoolFreeMonoid.of Fig12Entity.e4 +
        BoolFreeMonoid.of Fig12Entity.e5

/-- The `4`-legged process network `ℬ' = (E, {b}, {l'_1, l'_2, l'_3, l'_4})` in Figure 12 (right)
with `l'_1 = l_1`, `l'_2 = l_2`, `l'_3 = 0`, and `l'_4 = 0`. -/
noncomputable abbrev fig12B' : ProcessNetwork 4 where
  E := Fig12Entity
  B := Unit
  leg
    | ⟨0, _⟩, () => BoolFreeMonoid.of Fig12Entity.e1 + BoolFreeMonoid.of Fig12Entity.e2
    | ⟨1, _⟩, () =>
      BoolFreeMonoid.of Fig12Entity.e3 + BoolFreeMonoid.of Fig12Entity.e4 +
        BoolFreeMonoid.of Fig12Entity.e5
    | ⟨2, _⟩, () => 0
    | ⟨3, _⟩, () => 0

/-- The full embedding `Process_2 ⥤ Process_4` maps `fig12B` to `fig12B'`. -/
theorem fig12_embedding_eq :
    (ProcessNetwork.embeddingFunctor 2 4 (by omega)).obj fig12B = fig12B' := by
  refine congrArg (ProcessNetwork.mk Fig12Entity Unit) ?_
  funext i b
  fin_cases i <;> cases b <;> rfl

/-! ### 4. Relation to Petri Nets with Links (Remark 4.6: Disproof & Sharp Repair) -/

/-- The five objects of the schema category `Sch(LPetri)` for Petri nets with links:
species `S`, transitions `T`, input arcs `inputArc`, output arcs `outputArc`, and modulation links
`link`. -/
inductive SchLPetri : Type
  | S | T | inputArc | outputArc | link
  deriving DecidableEq

namespace SchLPetri

/-- The morphisms of the free schema category `Sch(LPetri)` generated by the six arrows
`srcI : inputArc → S`, `tgtI : inputArc → T`, `srcO : outputArc → S`, `tgtO : outputArc → T`,
`srcL : link → S`, and `tgtL : link → T`. -/
inductive Hom : SchLPetri → SchLPetri → Type
  | id (X : SchLPetri) : Hom X X
  | srcI : Hom .inputArc .S
  | tgtI : Hom .inputArc .T
  | srcO : Hom .outputArc .S
  | tgtO : Hom .outputArc .T
  | srcL : Hom .link .S
  | tgtL : Hom .link .T
  deriving DecidableEq

/-- Composition of morphisms in `Sch(LPetri)` (since no two non-identity generators are
composable, composition is determined by the identity laws). -/
def Hom.comp : {X Y Z : SchLPetri} → Hom X Y → Hom Y Z → Hom X Z
  | _, _, _, .id _, g => g
  | _, _, _, f, .id _ => f

instance instCategory : Category SchLPetri where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

end SchLPetri

/-- A Petri net with links is a functor `P : Sch(LPetri) ⥤ Type u`. -/
abbrev LPetriNet : Type (u + 1) := SchLPetri ⥤ Type u

namespace ProcessNetwork

/-- Given a `3`-legged process network `P = (E, B, {l_1, l_2, l_3})`, `P.toLPetriNet` is the
associated Petri net with links `Sch(LPetri) ⥤ Type u` mapping:
* `S ↦ P.E`, `T ↦ P.B`,
* `inputArc ↦ Σ b : P.B, P.relevantEntities 0 b`,
* `link ↦ Σ b : P.B, P.relevantEntities 1 b`,
* `outputArc ↦ Σ b : P.B, P.relevantEntities 2 b`. -/
noncomputable abbrev toLPetriNet (P : ProcessNetwork.{u} 3) : LPetriNet.{u} where
  obj
    | .S => P.E
    | .T => P.B
    | .inputArc => Σ b : P.B, { e : P.E // e ∈ P.relevantEntities 0 b }
    | .link => Σ b : P.B, { e : P.E // e ∈ P.relevantEntities 1 b }
    | .outputArc => Σ b : P.B, { e : P.E // e ∈ P.relevantEntities 2 b }
  map
    | .id _ => 𝟙 _
    | .srcI => ↾fun x ↦ x.2.1
    | .tgtI => ↾fun x ↦ x.1
    | .srcL => ↾fun x ↦ x.2.1
    | .tgtL => ↾fun x ↦ x.1
    | .srcO => ↾fun x ↦ x.2.1
    | .tgtO => ↾fun x ↦ x.1
  map_id X := by cases X <;> rfl
  map_comp f g := by cases f <;> cases g <;> rfl

/-- On each transition fiber `tgtI⁻¹(b)` of `P.toLPetriNet`, the source map `srcI` is injective. -/
theorem toLPetriNet_srcI_injOn_fiber (P : ProcessNetwork.{u} 3) (b : P.B) :
    Set.InjOn (P.toLPetriNet.map SchLPetri.Hom.srcI)
      { x | P.toLPetriNet.map SchLPetri.Hom.tgtI x = b } := by
  rintro ⟨b₁, e₁, he₁⟩ hb₁ ⟨b₂, e₂, he₂⟩ hb₂ (h : e₁ = e₂)
  dsimp [toLPetriNet] at hb₁ hb₂; subst hb₁ hb₂ h; rfl

/-- On each transition fiber `tgtL⁻¹(b)` of `P.toLPetriNet`, the source map `srcL` is injective. -/
theorem toLPetriNet_srcL_injOn_fiber (P : ProcessNetwork.{u} 3) (b : P.B) :
    Set.InjOn (P.toLPetriNet.map SchLPetri.Hom.srcL)
      { x | P.toLPetriNet.map SchLPetri.Hom.tgtL x = b } := by
  rintro ⟨b₁, e₁, he₁⟩ hb₁ ⟨b₂, e₂, he₂⟩ hb₂ (h : e₁ = e₂)
  dsimp [toLPetriNet] at hb₁ hb₂; subst hb₁ hb₂ h; rfl

/-- On each transition fiber `tgtO⁻¹(b)` of `P.toLPetriNet`, the source map `srcO` is injective. -/
theorem toLPetriNet_srcO_injOn_fiber (P : ProcessNetwork.{u} 3) (b : P.B) :
    Set.InjOn (P.toLPetriNet.map SchLPetri.Hom.srcO)
      { x | P.toLPetriNet.map SchLPetri.Hom.tgtO x = b } := by
  rintro ⟨b₁, e₁, he₁⟩ hb₁ ⟨b₂, e₂, he₂⟩ hb₂ (h : e₁ = e₂)
  dsimp [toLPetriNet] at hb₁ hb₂; subst hb₁ hb₂ h; rfl

end ProcessNetwork

/-- The literal condition stated in Remark 4.6 (`main.tex:1391`, with `Output arc` in place of the
domain typo `Input arc` on `src_O`): finite source images over each transition `b ∈ N(T)` AND
*global* injectivity of `N(src_I)`, `N(src_L)`, and `N(src_O)`. -/
def IsGloballySrcInjectiveLPetriNet (N : LPetriNet.{u}) : Prop :=
  (∀ b : N.obj .T, (N.map SchLPetri.Hom.srcI '' { a | N.map SchLPetri.Hom.tgtI a = b }).Finite) ∧
  (∀ b : N.obj .T, (N.map SchLPetri.Hom.srcL '' { a | N.map SchLPetri.Hom.tgtL a = b }).Finite) ∧
  (∀ b : N.obj .T, (N.map SchLPetri.Hom.srcO '' { a | N.map SchLPetri.Hom.tgtO a = b }).Finite) ∧
  Function.Injective (N.map SchLPetri.Hom.srcI) ∧
  Function.Injective (N.map SchLPetri.Hom.srcL) ∧
  Function.Injective (N.map SchLPetri.Hom.srcO)

/-- Repaired biochemical Petri net with links condition (sharp repair of Remark 4.6): for every
transition `b ∈ N(T)`, the source images over the three transition fibers are finite AND the three
source maps `srcI`, `srcL`, `srcO` are *fiberwise* injective over `b`. -/
def IsBioLPetriNet (N : LPetriNet.{u}) : Prop :=
  (∀ b : N.obj .T, (N.map SchLPetri.Hom.srcI '' { a | N.map SchLPetri.Hom.tgtI a = b }).Finite) ∧
  (∀ b : N.obj .T, (N.map SchLPetri.Hom.srcL '' { a | N.map SchLPetri.Hom.tgtL a = b }).Finite) ∧
  (∀ b : N.obj .T, (N.map SchLPetri.Hom.srcO '' { a | N.map SchLPetri.Hom.tgtO a = b }).Finite) ∧
  (∀ b : N.obj .T, Set.InjOn (N.map SchLPetri.Hom.srcI) { a | N.map SchLPetri.Hom.tgtI a = b }) ∧
  (∀ b : N.obj .T, Set.InjOn (N.map SchLPetri.Hom.srcL) { a | N.map SchLPetri.Hom.tgtL a = b }) ∧
  (∀ b : N.obj .T, Set.InjOn (N.map SchLPetri.Hom.srcO) { a | N.map SchLPetri.Hom.tgtO a = b })

/-- Every `3`-legged process network induces a biochemical Petri net with links satisfying
`IsBioLPetriNet`. -/
theorem ProcessNetwork.isBioLPetriNet_toLPetriNet (P : ProcessNetwork.{u} 3) :
    IsBioLPetriNet P.toLPetriNet := by
  have himg : ∀ (k : Fin 3) (b : P.B),
      ((fun x : Σ b' : P.B, { e : P.E // e ∈ P.relevantEntities k b' } ↦ x.2.1) ''
        { x | x.1 = b }) = ↑(P.relevantEntities k b) := fun k b ↦ by
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨?_, fun he ↦ ⟨⟨b, e, he⟩, rfl, rfl⟩⟩
    rintro ⟨⟨b', e', he'⟩, rfl, rfl⟩
    exact he'
  refine ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_,
    P.toLPetriNet_srcI_injOn_fiber,
    P.toLPetriNet_srcL_injOn_fiber,
    P.toLPetriNet_srcO_injOn_fiber⟩
  · change ((fun x : Σ b' : P.B, { e : P.E // e ∈ P.relevantEntities 0 b' } ↦ x.2.1) ''
      { x | x.1 = b }).Finite
    rw [himg 0 b]; exact (P.relevantEntities 0 b).finite_toSet
  · change ((fun x : Σ b' : P.B, { e : P.E // e ∈ P.relevantEntities 1 b' } ↦ x.2.1) ''
      { x | x.1 = b }).Finite
    rw [himg 1 b]; exact (P.relevantEntities 1 b).finite_toSet
  · change ((fun x : Σ b' : P.B, { e : P.E // e ∈ P.relevantEntities 2 b' } ↦ x.2.1) ''
      { x | x.1 = b }).Finite
    rw [himg 2 b]; exact (P.relevantEntities 2 b).finite_toSet

/-- Non-vacuity witness for `IsGloballySrcInjectiveLPetriNet`: any single-species network such as
`erkProcessNetwork` satisfies the literal Remark 4.6 global-injectivity condition. -/
theorem erkProcessNetwork_toLPetriNet_isGloballySrcInjective :
    IsGloballySrcInjectiveLPetriNet erkProcessNetwork.toLPetriNet := by
  have hbio := erkProcessNetwork.isBioLPetriNet_toLPetriNet
  refine ⟨hbio.1, hbio.2.1, hbio.2.2.1, ?_, ?_, ?_⟩
  · rintro ⟨⟨⟩, e₁, he₁⟩ ⟨⟨⟩, e₂, he₂⟩ (h : e₁ = e₂); subst h; rfl
  · rintro ⟨⟨⟩, e₁, he₁⟩ ⟨⟨⟩, e₂, he₂⟩ (h : e₁ = e₂); subst h; rfl
  · rintro ⟨⟨⟩, e₁, he₁⟩ ⟨⟨⟩, e₂, he₂⟩ (h : e₁ = e₂); subst h; rfl

/-- General obstruction to global source injectivity in Remark 4.6 (`main.tex:1391`): whenever two
distinct transitions `b₁ ≠ b₂` share an entity `e` in their link-source images, `N.map .srcL`
cannot be globally injective. -/
theorem not_injective_srcL_of_shared_link_entity (N : LPetriNet.{u}) {b₁ b₂ : N.obj .T}
    (hb : b₁ ≠ b₂) {e : N.obj .S}
    (h₁ : e ∈ N.map SchLPetri.Hom.srcL '' { a | N.map SchLPetri.Hom.tgtL a = b₁ })
    (h₂ : e ∈ N.map SchLPetri.Hom.srcL '' { a | N.map SchLPetri.Hom.tgtL a = b₂ }) :
    ¬ Function.Injective (N.map SchLPetri.Hom.srcL) := by
  rcases h₁ with ⟨a₁, ha₁, hsrc₁⟩
  rcases h₂ with ⟨a₂, ha₂, hsrc₂⟩
  intro hinj
  have ha : a₁ = a₂ := hinj (hsrc₁.trans hsrc₂.symm)
  exact hb (ha₁.symm.trans ((congr_arg (N.map SchLPetri.Hom.tgtL) ha).trans ha₂))

/-- Counterexample to Remark 4.6 (`main.tex:1391`): `fig9ProcessNetwork.toLPetriNet` does not
satisfy global source-map injectivity because both species `b` and `b'` share the modulator
`eb21` on leg `l_2`. -/
theorem not_isGloballySrcInjective_fig9ProcessNetwork_toLPetriNet :
    ¬ IsGloballySrcInjectiveLPetriNet fig9ProcessNetwork.toLPetriNet := by
  intro h
  have hmem₁ : Fig9Entity.eb21 ∈ fig9ProcessNetwork.relevantEntities 1 .b := by
    simp [fig9ProcessNetwork, ProcessNetwork.relevantEntities_eq_support]
  have hmem₂ : Fig9Entity.eb21 ∈ fig9ProcessNetwork.relevantEntities 1 .b' := by
    simp [fig9ProcessNetwork, ProcessNetwork.relevantEntities_eq_support]
  exact not_injective_srcL_of_shared_link_entity fig9ProcessNetwork.toLPetriNet
    (b₁ := .b) (b₂ := .b') (fun heq ↦ Fig9Species.noConfusion heq)
    ⟨⟨.b, .eb21, hmem₁⟩, rfl, rfl⟩ ⟨⟨.b', .eb21, hmem₂⟩, rfl, rfl⟩ h.2.2.2.2.1

/-- Strong counterexample to Remark 4.6 (`main.tex:1391`): *no* Petri net with links `N` whose
species, transitions, and link fibers match `fig9ProcessNetwork` (up to any bijections `eS`, `eT`)
can satisfy global source-map injectivity `IsGloballySrcInjectiveLPetriNet N`. -/
theorem no_globallySrcInjective_lPetriNet_representing_fig9 (N : LPetriNet.{0})
    (eS : N.obj .S ≃ Fig9Entity) (eT : N.obj .T ≃ Fig9Species)
    (hlink : ∀ b : N.obj .T,
      eS '' (N.map SchLPetri.Hom.srcL '' { a | N.map SchLPetri.Hom.tgtL a = b }) =
        ↑(fig9ProcessNetwork.relevantEntities 1 (eT b))) :
    ¬ IsGloballySrcInjectiveLPetriNet N := by
  intro h
  have hbne : eT.symm .b ≠ eT.symm .b' := fun heq ↦ by
    have := congr_arg eT heq
    simp at this
  have hmem : ∀ s : Fig9Species,
      eS.symm .eb21 ∈ N.map SchLPetri.Hom.srcL '' { a | N.map SchLPetri.Hom.tgtL a = eT.symm s } :=
    fun s ↦ by
      have h1 : Fig9Entity.eb21 ∈ (fig9ProcessNetwork.relevantEntities 1 s : Set Fig9Entity) := by
        cases s <;> simp [fig9ProcessNetwork, ProcessNetwork.relevantEntities_eq_support]
      have h2 := hlink (eT.symm s)
      rw [Equiv.apply_symm_apply] at h2
      rw [← h2] at h1
      rcases h1 with ⟨x, hx, hxS⟩
      have hx' : x = eS.symm .eb21 := by rw [← hxS, Equiv.symm_apply_apply]
      exact hx' ▸ hx
  exact not_injective_srcL_of_shared_link_entity N hbne (hmem .b) (hmem .b') h.2.2.2.2.1

namespace LPetriNet

/-- Given any Petri net with links `N : LPetriNet` satisfying the fiberwise-injective finiteness
condition `IsBioLPetriNet N`, extract the corresponding `3`-legged process network with
`E = N(S)`, `B = N(T)`, and legs given by summing the finite transition-fiber source images. -/
noncomputable def toProcessNetwork3 (N : LPetriNet.{u}) (hN : IsBioLPetriNet N) :
    ProcessNetwork.{u} 3 where
  E := N.obj .S
  B := N.obj .T
  leg
    | ⟨0, _⟩, b => ∑ e ∈ (hN.1 b).toFinset, BoolFreeMonoid.of e
    | ⟨1, _⟩, b => ∑ e ∈ (hN.2.1 b).toFinset, BoolFreeMonoid.of e
    | ⟨2, _⟩, b => ∑ e ∈ (hN.2.2.1 b).toFinset, BoolFreeMonoid.of e

theorem mem_relevantEntities_toProcessNetwork3_l1 (N : LPetriNet.{u}) (hN : IsBioLPetriNet N)
    (b : N.obj .T) (e : N.obj .S) :
    e ∈ (toProcessNetwork3 N hN).relevantEntities 0 b ↔
      e ∈ N.map SchLPetri.Hom.srcI '' { a | N.map SchLPetri.Hom.tgtI a = b } := by
  change e ∈ (∑ e' ∈ (hN.1 b).toFinset, BoolFreeMonoid.of e').support ↔ _
  rw [BoolFreeMonoid.support_sum_of, Set.Finite.mem_toFinset]

theorem mem_relevantEntities_toProcessNetwork3_l2 (N : LPetriNet.{u}) (hN : IsBioLPetriNet N)
    (b : N.obj .T) (e : N.obj .S) :
    e ∈ (toProcessNetwork3 N hN).relevantEntities 1 b ↔
      e ∈ N.map SchLPetri.Hom.srcL '' { a | N.map SchLPetri.Hom.tgtL a = b } := by
  change e ∈ (∑ e' ∈ (hN.2.1 b).toFinset, BoolFreeMonoid.of e').support ↔ _
  rw [BoolFreeMonoid.support_sum_of, Set.Finite.mem_toFinset]

theorem mem_relevantEntities_toProcessNetwork3_l3 (N : LPetriNet.{u}) (hN : IsBioLPetriNet N)
    (b : N.obj .T) (e : N.obj .S) :
    e ∈ (toProcessNetwork3 N hN).relevantEntities 2 b ↔
      e ∈ N.map SchLPetri.Hom.srcO '' { a | N.map SchLPetri.Hom.tgtO a = b } := by
  change e ∈ (∑ e' ∈ (hN.2.2.1 b).toFinset, BoolFreeMonoid.of e').support ↔ _
  rw [BoolFreeMonoid.support_sum_of, Set.Finite.mem_toFinset]

/-- Round-trip identity (exact equality): converting a `3`-legged process network `P` to
`P.toLPetriNet` and back via `LPetriNet.toProcessNetwork3` recovers `P` identically. -/
theorem toProcessNetwork3_toLPetriNet (P : ProcessNetwork.{u} 3) :
    toProcessNetwork3 P.toLPetriNet P.isBioLPetriNet_toLPetriNet = P := by
  cases P with
  | mk E B leg =>
    refine congrArg (ProcessNetwork.mk E B) ?_
    funext i (b : B)
    fin_cases i
    · change (∑ e ∈ ((ProcessNetwork.mk E B leg).isBioLPetriNet_toLPetriNet.1 b).toFinset,
          BoolFreeMonoid.of e) = leg 0 b
      rw [BoolFreeMonoid.ext_support, BoolFreeMonoid.support_sum_of]
      ext e
      rw [Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨⟨b', e', he'⟩, h1, h2⟩
        dsimp [ProcessNetwork.toLPetriNet] at h1 h2
        subst h1 h2
        exact he'
      · intro he; exact ⟨⟨b, e, he⟩, rfl, rfl⟩
    · change (∑ e ∈ ((ProcessNetwork.mk E B leg).isBioLPetriNet_toLPetriNet.2.1 b).toFinset,
          BoolFreeMonoid.of e) = leg 1 b
      rw [BoolFreeMonoid.ext_support, BoolFreeMonoid.support_sum_of]
      ext e
      rw [Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨⟨b', e', he'⟩, h1, h2⟩
        dsimp [ProcessNetwork.toLPetriNet] at h1 h2
        subst h1 h2
        exact he'
      · intro he; exact ⟨⟨b, e, he⟩, rfl, rfl⟩
    · change (∑ e ∈ ((ProcessNetwork.mk E B leg).isBioLPetriNet_toLPetriNet.2.2.1 b).toFinset,
          BoolFreeMonoid.of e) = leg 2 b
      rw [BoolFreeMonoid.ext_support, BoolFreeMonoid.support_sum_of]
      ext e
      rw [Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨⟨b', e', he'⟩, h1, h2⟩
        dsimp [ProcessNetwork.toLPetriNet] at h1 h2
        subst h1 h2
        exact he'
      · intro he; exact ⟨⟨b, e, he⟩, rfl, rfl⟩

/-- Extensionality for dependent arc pairs `⟨b, ⟨e, he⟩⟩`. -/
theorem sigma_subtype_ext {T S : Type u} {P : T → Finset S}
    {x y : Σ b : T, { e : S // e ∈ P b }} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨b₁, e₁, he₁⟩
  rcases y with ⟨b₂, e₂, he₂⟩
  dsimp at h1 h2
  subst h1 h2
  rfl

/-- Bijection between an arc type `A` with fiberwise-injective `(tgt, src)` and the canonical
sigma-subtype of transition-entity pairs. -/
noncomputable def fiberEquiv {A S T : Type u} (src : A → S) (tgt : A → T)
    (hinj : ∀ b : T, Set.InjOn src { a | tgt a = b }) (P_rel : T → Finset S)
    (hmem : ∀ b e, e ∈ P_rel b ↔ e ∈ src '' { a | tgt a = b }) :
    A ≃ Σ b : T, { e : S // e ∈ P_rel b } where
  toFun a := ⟨tgt a, src a, (hmem (tgt a) (src a)).mpr ⟨a, rfl, rfl⟩⟩
  invFun x := ((hmem x.1 x.2.1).mp x.2.2).choose
  left_inv a := by
    set h := (hmem (tgt a) (src a)).mp ((hmem (tgt a) (src a)).mpr ⟨a, rfl, rfl⟩)
    exact hinj (tgt a) h.choose_spec.1 rfl h.choose_spec.2
  right_inv x := by
    rcases x with ⟨b, e, he⟩
    set h := (hmem b e).mp he
    exact sigma_subtype_ext h.choose_spec.1 h.choose_spec.2

/-- Round-trip natural isomorphism (sharp repair of Remark 4.6): every biochemical Petri net with
links `N` satisfying `IsBioLPetriNet N` is naturally isomorphic in `LPetriNet` (via an isomorphism
acting as the identity on `S` and `T`) to `(LPetriNet.toProcessNetwork3 N hN).toLPetriNet`. -/
noncomputable def isoToProcessNetwork3ToLPetriNet (N : LPetriNet.{u}) (hN : IsBioLPetriNet N) :
    N ≅ (toProcessNetwork3 N hN).toLPetriNet := by
  let eI := fiberEquiv (N.map SchLPetri.Hom.srcI) (N.map SchLPetri.Hom.tgtI) hN.2.2.2.1
    ((toProcessNetwork3 N hN).relevantEntities 0) (mem_relevantEntities_toProcessNetwork3_l1 N hN)
  let eL := fiberEquiv (N.map SchLPetri.Hom.srcL) (N.map SchLPetri.Hom.tgtL) hN.2.2.2.2.1
    ((toProcessNetwork3 N hN).relevantEntities 1) (mem_relevantEntities_toProcessNetwork3_l2 N hN)
  let eO := fiberEquiv (N.map SchLPetri.Hom.srcO) (N.map SchLPetri.Hom.tgtO) hN.2.2.2.2.2
    ((toProcessNetwork3 N hN).relevantEntities 2) (mem_relevantEntities_toProcessNetwork3_l3 N hN)
  refine NatIso.ofComponents (fun X ↦ match X with
    | .S => Iso.refl _
    | .T => Iso.refl _
    | .inputArc => Equiv.toIso eI
    | .link => Equiv.toIso eL
    | .outputArc => Equiv.toIso eO) ?_
  intro X Y f
  cases f with
  | id X =>
    change N.map (𝟙 X) ≫ _ = _ ≫ 𝟙 _
    simp
  | srcI => apply ConcreteCategory.hom_ext; intro a; rfl
  | tgtI => apply ConcreteCategory.hom_ext; intro a; rfl
  | srcO => apply ConcreteCategory.hom_ext; intro a; rfl
  | tgtO => apply ConcreteCategory.hom_ext; intro a; rfl
  | srcL => apply ConcreteCategory.hom_ext; intro a; rfl
  | tgtL => apply ConcreteCategory.hom_ext; intro a; rfl

end LPetriNet

namespace ProcessNetwork

private theorem relevantEntities_hom_of_lPetriNetIso {P Q : ProcessNetwork.{u} 3}
    (η : P.toLPetriNet ≅ Q.toLPetriNet) (arc : SchLPetri) (src : arc ⟶ .S) (tgt : arc ⟶ .T)
    (k : Fin 3)
    (eP : P.toLPetriNet.obj arc ≃ Σ b : P.B, { e : P.E // e ∈ (P.leg k b).support })
    (eQ : Q.toLPetriNet.obj arc ≃ Σ b : Q.B, { e : Q.E // e ∈ (Q.leg k b).support })
    (hsrcP : ∀ x : P.toLPetriNet.obj arc, (P.toLPetriNet.map src) x = (eP x).2.1)
    (htgtP : ∀ x : P.toLPetriNet.obj arc, (P.toLPetriNet.map tgt) x = (eP x).1)
    (hsrcQ : ∀ y : Q.toLPetriNet.obj arc, (Q.toLPetriNet.map src) y = (eQ y).2.1)
    (htgtQ : ∀ y : Q.toLPetriNet.obj arc, (Q.toLPetriNet.map tgt) y = (eQ y).1)
    (b : P.B) :
    Q.leg k ((η.hom.app .T : P.B ⟶ Q.B) b) =
      BoolFreeMonoid.map (η.hom.app .S : P.E ⟶ Q.E) (P.leg k b) := by
  classical
  rw [BoolFreeMonoid.ext_support, BoolFreeMonoid.support_map]
  ext e'
  simp only [Finset.mem_image]
  let fS : P.E → Q.E := η.hom.app .S
  let gS : Q.E → P.E := η.inv.app .S
  let fT : P.B → Q.B := η.hom.app .T
  let gT : Q.B → P.B := η.inv.app .T
  have hT_inv : gT (fT b) = b :=
    ConcreteCategory.congr_hom (congr_app η.hom_inv_id .T) b
  have hS_inv : fS (gS e') = e' :=
    ConcreteCategory.congr_hom (congr_app η.inv_hom_id .S) e'
  constructor
  · intro he'
    let y : Q.toLPetriNet.obj arc := eQ.symm ⟨fT b, e', he'⟩
    let a : Σ b : P.B, { e : P.E // e ∈ (P.leg k b).support } := eP (η.inv.app arc y)
    have hnatT := ConcreteCategory.congr_hom (η.inv.naturality tgt) y
    have hnatS := ConcreteCategory.congr_hom (η.inv.naturality src) y
    have hQyT : (Q.toLPetriNet.map tgt) y = fT b := by rw [htgtQ, Equiv.apply_symm_apply]
    have hQyS : (Q.toLPetriNet.map src) y = e' := by rw [hsrcQ, Equiv.apply_symm_apply]
    have ha1 : a.1 = b := by
      calc a.1 = (P.toLPetriNet.map tgt) (η.inv.app arc y) := (htgtP _).symm
        _ = gT ((Q.toLPetriNet.map tgt) y) := hnatT.symm
        _ = gT (fT b) := by rw [hQyT]
        _ = b := hT_inv
    have ha2 : a.2.1 = gS e' := by
      calc a.2.1 = (P.toLPetriNet.map src) (η.inv.app arc y) := (hsrcP _).symm
        _ = gS ((Q.toLPetriNet.map src) y) := hnatS.symm
        _ = gS e' := by rw [hQyS]
    refine ⟨a.2.1, ha1 ▸ a.2.2, ?_⟩
    simpa [fS, ha2] using hS_inv
  · rintro ⟨e, he, rfl⟩
    let x : P.toLPetriNet.obj arc := eP.symm ⟨b, e, he⟩
    let a' : Σ b : Q.B, { e : Q.E // e ∈ (Q.leg k b).support } := eQ (η.hom.app arc x)
    have hnatT := ConcreteCategory.congr_hom (η.hom.naturality tgt) x
    have hnatS := ConcreteCategory.congr_hom (η.hom.naturality src) x
    have hPxT : (P.toLPetriNet.map tgt) x = b := by rw [htgtP, Equiv.apply_symm_apply]
    have hPxS : (P.toLPetriNet.map src) x = e := by rw [hsrcP, Equiv.apply_symm_apply]
    have ha1 : a'.1 = fT b := by
      calc a'.1 = (Q.toLPetriNet.map tgt) (η.hom.app arc x) := (htgtQ _).symm
        _ = fT ((P.toLPetriNet.map tgt) x) := hnatT.symm
        _ = fT b := by rw [hPxT]
    have ha2 : a'.2.1 = fS e := by
      calc a'.2.1 = (Q.toLPetriNet.map src) (η.hom.app arc x) := (hsrcQ _).symm
        _ = fS ((P.toLPetriNet.map src) x) := hnatS.symm
        _ = fS e := by rw [hPxS]
    have hmem : a'.2.1 ∈ (Q.leg k (fT b)).support := ha1 ▸ a'.2.2
    simpa [fS, fT, ha2] using hmem

/-- Extract a `ProcessNetwork 3` morphism from an isomorphism `P.toLPetriNet ≅ Q.toLPetriNet`. -/
noncomputable def homOfToLPetriNetIso {P Q : ProcessNetwork.{u} 3}
    (η : P.toLPetriNet ≅ Q.toLPetriNet) : P ⟶ Q where
  entityMap := (η.hom.app .S : P.E ⟶ Q.E)
  speciesMap := (η.hom.app .T : P.B ⟶ Q.B)
  comm i b := by
    fin_cases i
    · exact relevantEntities_hom_of_lPetriNetIso η .inputArc SchLPetri.Hom.srcI SchLPetri.Hom.tgtI
        0 (Equiv.refl _) (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) b
    · exact relevantEntities_hom_of_lPetriNetIso η .link SchLPetri.Hom.srcL SchLPetri.Hom.tgtL
        1 (Equiv.refl _) (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) b
    · exact relevantEntities_hom_of_lPetriNetIso η .outputArc SchLPetri.Hom.srcO SchLPetri.Hom.tgtO
        2 (Equiv.refl _) (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) b

/-- Given an isomorphism `η : P.toLPetriNet ≅ Q.toLPetriNet` of Petri nets with links, extract the
corresponding isomorphism `P ≅ Q` in `Process_3`. -/
noncomputable def isoOfToLPetriNetIso {P Q : ProcessNetwork.{u} 3}
    (η : P.toLPetriNet ≅ Q.toLPetriNet) : P ≅ Q where
  hom := homOfToLPetriNetIso η
  inv := homOfToLPetriNetIso η.symm
  hom_inv_id := by
    ext x
    · exact ConcreteCategory.congr_hom (congr_app η.hom_inv_id .S) x
    · exact ConcreteCategory.congr_hom (congr_app η.hom_inv_id .T) x
  inv_hom_id := by
    ext x
    · exact ConcreteCategory.congr_hom (congr_app η.inv_hom_id .S) x
    · exact ConcreteCategory.congr_hom (congr_app η.inv_hom_id .T) x

/-- Given a morphism `F : P ⟶ Q` of `3`-legged process networks, induce the natural transformation
`P.toLPetriNet ⟶ Q.toLPetriNet` of Petri nets with links. -/
noncomputable def toLPetriNetMap {P Q : ProcessNetwork.{u} 3} (F : P ⟶ Q) :
    P.toLPetriNet ⟶ Q.toLPetriNet where
  app
    | .S => ↾F.entityMap
    | .T => ↾F.speciesMap
    | .inputArc => ↾fun x ↦ ⟨F.speciesMap x.1, F.entityMap x.2.1, by
        classical
        rw [F.relevantEntities_hom]
        exact Finset.mem_image_of_mem _ x.2.2⟩
    | .link => ↾fun x ↦ ⟨F.speciesMap x.1, F.entityMap x.2.1, by
        classical
        rw [F.relevantEntities_hom]
        exact Finset.mem_image_of_mem _ x.2.2⟩
    | .outputArc => ↾fun x ↦ ⟨F.speciesMap x.1, F.entityMap x.2.1, by
        classical
        rw [F.relevantEntities_hom]
        exact Finset.mem_image_of_mem _ x.2.2⟩
  naturality X Y f := by
    cases f <;> (apply ConcreteCategory.hom_ext; intro x; rfl)

/-- Isomorphisms of `3`-legged process networks correspond bijectively to natural isomorphisms of
their associated Petri nets with links. -/
noncomputable def toLPetriNetIsoEquiv (P Q : ProcessNetwork.{u} 3) :
    (P ≅ Q) ≃ (P.toLPetriNet ≅ Q.toLPetriNet) where
  toFun e :=
    { hom := toLPetriNetMap e.hom
      inv := toLPetriNetMap e.inv
      hom_inv_id := by
        ext X x
        have hS : ∀ s, e.inv.entityMap (e.hom.entityMap s) = s :=
          fun s ↦ congr_fun (congr_arg Hom.entityMap e.hom_inv_id) s
        have hT : ∀ t, e.inv.speciesMap (e.hom.speciesMap t) = t :=
          fun t ↦ congr_fun (congr_arg Hom.speciesMap e.hom_inv_id) t
        cases X with
        | S => exact hS x
        | T => exact hT x
        | inputArc => exact LPetriNet.sigma_subtype_ext (hT x.1) (hS x.2.1)
        | link => exact LPetriNet.sigma_subtype_ext (hT x.1) (hS x.2.1)
        | outputArc => exact LPetriNet.sigma_subtype_ext (hT x.1) (hS x.2.1)
      inv_hom_id := by
        ext X x
        have hS : ∀ s, e.hom.entityMap (e.inv.entityMap s) = s :=
          fun s ↦ congr_fun (congr_arg Hom.entityMap e.inv_hom_id) s
        have hT : ∀ t, e.hom.speciesMap (e.inv.speciesMap t) = t :=
          fun t ↦ congr_fun (congr_arg Hom.speciesMap e.inv_hom_id) t
        cases X with
        | S => exact hS x
        | T => exact hT x
        | inputArc => exact LPetriNet.sigma_subtype_ext (hT x.1) (hS x.2.1)
        | link => exact LPetriNet.sigma_subtype_ext (hT x.1) (hS x.2.1)
        | outputArc => exact LPetriNet.sigma_subtype_ext (hT x.1) (hS x.2.1) }
  invFun η := isoOfToLPetriNetIso η
  left_inv e := by
    apply Iso.ext
    ext x <;> rfl
  right_inv η := by
    apply Iso.ext
    ext X x
    cases X with
    | S => rfl
    | T => rfl
    | inputArc =>
      have hT := ConcreteCategory.congr_hom (η.hom.naturality SchLPetri.Hom.tgtI) x
      have hS := ConcreteCategory.congr_hom (η.hom.naturality SchLPetri.Hom.srcI) x
      exact LPetriNet.sigma_subtype_ext
        (by simpa [toLPetriNetMap, isoOfToLPetriNetIso, homOfToLPetriNetIso] using hT)
        (by simpa [toLPetriNetMap, isoOfToLPetriNetIso, homOfToLPetriNetIso] using hS)
    | link =>
      have hT := ConcreteCategory.congr_hom (η.hom.naturality SchLPetri.Hom.tgtL) x
      have hS := ConcreteCategory.congr_hom (η.hom.naturality SchLPetri.Hom.srcL) x
      exact LPetriNet.sigma_subtype_ext
        (by simpa [toLPetriNetMap, isoOfToLPetriNetIso, homOfToLPetriNetIso] using hT)
        (by simpa [toLPetriNetMap, isoOfToLPetriNetIso, homOfToLPetriNetIso] using hS)
    | outputArc =>
      have hT := ConcreteCategory.congr_hom (η.hom.naturality SchLPetri.Hom.tgtO) x
      have hS := ConcreteCategory.congr_hom (η.hom.naturality SchLPetri.Hom.srcO) x
      exact LPetriNet.sigma_subtype_ext
        (by simpa [toLPetriNetMap, isoOfToLPetriNetIso, homOfToLPetriNetIso] using hT)
        (by simpa [toLPetriNetMap, isoOfToLPetriNetIso, homOfToLPetriNetIso] using hS)

end ProcessNetwork

/-- Isomorphism equivalence relation on `3`-legged process networks. -/
def processNetwork3IsoSetoid : Setoid (ProcessNetwork.{u} 3) where
  r P Q := Nonempty (P ≅ Q)
  iseqv := ⟨fun P ↦ ⟨Iso.refl P⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Isomorphism equivalence relation on biochemical Petri nets with links
`{ N : LPetriNet // IsBioLPetriNet N }`. -/
def bioLPetriNetIsoSetoid : Setoid { N : LPetriNet.{u} // IsBioLPetriNet N } where
  r N₁ N₂ := Nonempty (N₁.1 ≅ N₂.1)
  iseqv := ⟨fun N ↦ ⟨Iso.refl N.1⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Repaired Remark 4.6 (bijection on isomorphism classes): isomorphism classes of `3`-legged
process networks are in canonical one-to-one correspondence with isomorphism classes of Petri nets
with links satisfying `IsBioLPetriNet`. -/
noncomputable def processNetwork3IsoClassesEquivBioLPetriNet :
    Quotient processNetwork3IsoSetoid.{u} ≃ Quotient bioLPetriNetIsoSetoid.{u} where
  toFun := Quotient.lift
    (fun P ↦ Quotient.mk bioLPetriNetIsoSetoid ⟨P.toLPetriNet, P.isBioLPetriNet_toLPetriNet⟩)
    (fun P Q ⟨e⟩ ↦ Quotient.sound ⟨(ProcessNetwork.toLPetriNetIsoEquiv P Q) e⟩)
  invFun := Quotient.lift
    (fun N ↦ Quotient.mk processNetwork3IsoSetoid (LPetriNet.toProcessNetwork3 N.1 N.2))
    (fun N₁ N₂ ⟨η⟩ ↦ Quotient.sound
      ⟨(ProcessNetwork.toLPetriNetIsoEquiv _ _).symm
        ((LPetriNet.isoToProcessNetwork3ToLPetriNet N₁.1 N₁.2).symm.trans
          (η.trans (LPetriNet.isoToProcessNetwork3ToLPetriNet N₂.1 N₂.2)))⟩)
  left_inv q := Quotient.inductionOn q fun P ↦ by
    change Quotient.mk _ (LPetriNet.toProcessNetwork3 P.toLPetriNet
      P.isBioLPetriNet_toLPetriNet) = Quotient.mk _ P
    rw [LPetriNet.toProcessNetwork3_toLPetriNet]
  right_inv q := Quotient.inductionOn q fun ⟨N, hN⟩ ↦
    Quotient.sound ⟨(LPetriNet.isoToProcessNetwork3ToLPetriNet N hN).symm⟩

end Papers.arxiv_2410_18024
