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
public import Papers.arxiv_2410_18024.Macroscope

/-!
# Macroscope Examples and SBGN-PD Process Network Translations

This module formalizes Example 4.30 (Figure 20), Example 4.31 (Figure 21), and Section 5
(Examples 5.1 and 5.2, Figures 22–26) of Chaudhuri, Köhl, and Wolkenhauer (`arXiv:2410.18024v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_18024.ex430Network`, `Papers.arxiv_2410_18024.ex430Subnetwork`: The
  5-species, 3-legged process network and 2-species subnetwork of Example 4.30 (Figure 20) with
  verified environment and macroscope `(e^{b_1}_{11} + e^{b_1}_{12}, e^{b_1}_{21},
  e^{b_1}_{32} + e^{b_3}_{31})`.
* `Papers.arxiv_2410_18024.SbgnEntityType`,
  `Papers.arxiv_2410_18024.muscleSignallingNetwork`: The 8 SBGN-PD entity pool node glyph types
  and 5-legged process network representation of neuronal/muscle intercellular signalling (12
  process nodes, 24 entity pool nodes, 5 compartments; Example 5.1 / Figures 22–24) with its
  `Σ_ℬ(l_1), ..., Σ_ℬ(l_5)` evaluations.
* `Papers.arxiv_2410_18024.mapkCascadeNetwork`,
  `Papers.arxiv_2410_18024.mapkMekSubnetwork`: The 3-legged MAPK phosphorylation cascade
  (5 process nodes, 19 entity pool nodes; Example 5.2 / Figures 25–26), its `Σ_ℬ` evaluations, and
  the macroscope `(0, (RAF-P, c, t_3), (MEK-2P, c, t_3))` of the MEK phosphorylation subnetwork
  (Example 4.31 / Figure 21).

## Source correspondence

* Example 4.30 (`\label{Example:Macroscope}`, Figure 20) ↔ `ex430Network`, `ex430Subnetwork`,
  `ex430_environment_eq`, `ex430_macroscope_l1`, `ex430_macroscope_l2`, `ex430_macroscope_l3`
* Section 5.1 & Example 5.1 (`\label{Example:musclesignalling}`, Figures 22–24) ↔
  `SbgnEntityType`, `MuscleCompartment`, `MuscleProcess`, `MuscleEntityPool`,
  `muscleSignallingNetwork`, `muscleSignallingNetwork_sigmaFunction_l1`..`l5`
* Example 5.2 (`\label{Example:MAPK}`, Figures 25–26) & Example 4.31
  (`\label{Example:SBGN-example-macroscope}`, Figure 21) ↔ `mapkCascadeNetwork`,
  `mapkCascadeNetwork_sigmaFunction_l1`..`l3`, `mapkMekSubnetwork`,
  `mapkMekSubnetwork_macroscope_l1`..`l3`
-/

@[expose] public section

namespace Papers.arxiv_2410_18024

/-! ### 5. Example 4.30: Macroscope of a `5`-Species, `3`-Legged Process Network (Figure 20) -/

/-- The five process species `B = {b_1, b_2, b_3, b_4, b_5}` of the `3`-legged process network
`ℬ` in Example 4.30 (Figure 20). -/
inductive Ex430Species : Type
  | b1 | b2 | b3 | b4 | b5
  deriving DecidableEq

instance instFintypeEx430Species : Fintype Ex430Species where
  elems := {.b1, .b2, .b3, .b4, .b5}
  complete x := by rcases x <;> decide

/-- The twelve distinct entities of the `3`-legged process network `ℬ` in Example 4.30
(Figure 20), incorporating the identifications
`e^{b_2}_{32} = e^{b_1}_{21}`, `e^{b_5}_{31} = e^{b_1}_{11}`, `e^{b_5}_{32} = e^{b_1}_{12}`,
`e^{b_3}_{11} = e^{b_1}_{31}`, `e^{b_4}_{11} = e^{b_1}_{32}`, and `e^{b_4}_{21} = e^{b_3}_{31}`.
-/
inductive Ex430Entity : Type
  | eb2_11 | eb2_12 | eb2_31 | eb1_21
  | eb5_11 | eb1_11 | eb1_12 | eb1_31 | eb1_32
  | eb3_21 | eb3_31 | eb4_31
  deriving DecidableEq

instance instFintypeEx430Entity : Fintype Ex430Entity where
  elems := {.eb2_11, .eb2_12, .eb2_31, .eb1_21, .eb5_11, .eb1_11, .eb1_12, .eb1_31, .eb1_32,
    .eb3_21, .eb3_31, .eb4_31}
  complete x := by rcases x <;> decide

namespace Ex430Entity

/-- The identification `e^{b_2}_{32} = e^{b_1}_{21}` in Figure 20. -/
abbrev eb2_32 : Ex430Entity := .eb1_21
/-- The identification `e^{b_5}_{31} = e^{b_1}_{11}` in Figure 20. -/
abbrev eb5_31 : Ex430Entity := .eb1_11
/-- The identification `e^{b_5}_{32} = e^{b_1}_{12}` in Figure 20. -/
abbrev eb5_32 : Ex430Entity := .eb1_12
/-- The identification `e^{b_3}_{11} = e^{b_1}_{31}` in Figure 20. -/
abbrev eb3_11 : Ex430Entity := .eb1_31
/-- The identification `e^{b_4}_{11} = e^{b_1}_{32}` in Figure 20. -/
abbrev eb4_11 : Ex430Entity := .eb1_32
/-- The identification `e^{b_4}_{21} = e^{b_3}_{31}` in Figure 20. -/
abbrev eb4_21 : Ex430Entity := .eb3_31

end Ex430Entity

/-- The `3`-legged process network `ℬ` with `5` process species `{b_1, b_2, b_3, b_4, b_5}` from
Example 4.30 (Figure 20). -/
noncomputable abbrev ex430Network : ProcessNetwork 3 where
  E := Ex430Entity
  B := Ex430Species
  leg
    | ⟨0, _⟩, .b1 => BoolFreeMonoid.of .eb1_11 + BoolFreeMonoid.of .eb1_12
    | ⟨1, _⟩, .b1 => BoolFreeMonoid.of .eb1_21
    | ⟨2, _⟩, .b1 => BoolFreeMonoid.of .eb1_31 + BoolFreeMonoid.of .eb1_32
    | ⟨0, _⟩, .b2 => BoolFreeMonoid.of .eb2_11 + BoolFreeMonoid.of .eb2_12
    | ⟨1, _⟩, .b2 => 0
    | ⟨2, _⟩, .b2 => BoolFreeMonoid.of .eb2_31 + BoolFreeMonoid.of .eb2_32
    | ⟨0, _⟩, .b3 => BoolFreeMonoid.of .eb3_11
    | ⟨1, _⟩, .b3 => BoolFreeMonoid.of .eb3_21
    | ⟨2, _⟩, .b3 => BoolFreeMonoid.of .eb3_31
    | ⟨0, _⟩, .b4 => BoolFreeMonoid.of .eb4_11
    | ⟨1, _⟩, .b4 => BoolFreeMonoid.of .eb4_21
    | ⟨2, _⟩, .b4 => BoolFreeMonoid.of .eb4_31
    | ⟨0, _⟩, .b5 => BoolFreeMonoid.of .eb5_11
    | ⟨1, _⟩, .b5 => 0
    | ⟨2, _⟩, .b5 => BoolFreeMonoid.of .eb5_31 + BoolFreeMonoid.of .eb5_32

/-- The subset `E' ⊆ E` of entities belonging to the blue process subnetwork `ℬ'` in Figure 20. -/
abbrev ex430SubnetworkEntities : Set ex430Network.E :=
  {.eb1_11, .eb1_12, .eb1_21, .eb1_31, .eb1_32, .eb3_21, .eb3_31}

/-- The subset `B' = {b_1, b_3} ⊆ B` of process species belonging to the blue process subnetwork
`ℬ'` in Figure 20. -/
abbrev ex430SubnetworkSpecies : Set ex430Network.B :=
  {.b1, .b3}

/-- The process subnetwork `ℬ'` of `ex430Network` enclosed by the blue rectangle in Figure 20,
with process species `B' = {b_1, b_3}`. -/
def ex430Subnetwork : ProcessSubnetwork ex430Network where
  entities := ex430SubnetworkEntities
  species := ex430SubnetworkSpecies
  leg_subset i b hb e he := by
    rw [Finset.mem_coe, ProcessNetwork.relevantEntities_eq_support] at he
    fin_cases i <;> rcases b <;>
      revert hb he <;>
      simp [ex430Network, ex430SubnetworkEntities, ex430SubnetworkSpecies,
        BoolFreeMonoid.support_add] <;>
      tauto

instance instDecidablePredEx430SubnetworkEntities :
    DecidablePred (· ∈ ex430Subnetwork.entities) := by
  intro e
  change Decidable (e ∈ ex430SubnetworkEntities)
  infer_instance

instance instDecidablePredEx430SubnetworkSpecies :
    DecidablePred (· ∈ ex430Subnetwork.species) := by
  intro b
  change Decidable (b ∈ ex430SubnetworkSpecies)
  infer_instance

instance instFintypeEx430SubnetworkSpecies : Fintype ex430Subnetwork.species :=
  Subtype.fintype (· ∈ ex430Subnetwork.species)

instance instFintypeEx430SubnetworkEntities : Fintype ex430Subnetwork.entities :=
  Subtype.fintype (· ∈ ex430Subnetwork.entities)

/-- The environment of `ℬ'` with respect to `ℬ` in Example 4.30 is `{b_2, b_4, b_5}`. -/
theorem ex430_environment_eq :
    ex430Subnetwork.environment = ({.b2, .b4, .b5} : Set ex430Network.B) := by
  ext b
  rw [ProcessSubnetwork.mem_environment_iff]
  change b ∉ ex430SubnetworkSpecies ↔ b ∈ ({.b2, .b4, .b5} : Set ex430Network.B)
  rcases b <;> decide

/-- The entity `e^{b_1}_{11}` inside `ex430Subnetwork.entities`. -/
def ex430_eb1_11 : ex430Subnetwork.entities := ⟨.eb1_11, by decide⟩
/-- The entity `e^{b_1}_{12}` inside `ex430Subnetwork.entities`. -/
def ex430_eb1_12 : ex430Subnetwork.entities := ⟨.eb1_12, by decide⟩
/-- The entity `e^{b_1}_{21}` inside `ex430Subnetwork.entities`. -/
def ex430_eb1_21 : ex430Subnetwork.entities := ⟨.eb1_21, by decide⟩
/-- The entity `e^{b_1}_{32}` inside `ex430Subnetwork.entities`. -/
def ex430_eb1_32 : ex430Subnetwork.entities := ⟨.eb1_32, by decide⟩
/-- The entity `e^{b_3}_{31}` inside `ex430Subnetwork.entities`. -/
def ex430_eb3_31 : ex430Subnetwork.entities := ⟨.eb3_31, by decide⟩

/-- In Example 4.30, the first macroscope coordinate (`l_1`-influence of the environment on `ℬ'`)
is `L^{ℬ, ℬ'}_1 = e^{b_1}_{11} + e^{b_1}_{12}`. -/
theorem ex430_macroscope_l1 :
    ex430Subnetwork.macroscope 0 =
      BoolFreeMonoid.of ex430_eb1_11 + BoolFreeMonoid.of ex430_eb1_12 := by
  rw [BoolFreeMonoid.ext_support]
  ext ⟨e, he⟩
  rw [ProcessSubnetwork.mem_support_macroscope_iff]
  change (ex430Subnetwork.IsMSelected (Fin.castSucc (0 : Fin 2)) ⟨e, he⟩) ↔ _
  rw [ProcessSubnetwork.isMSelected_castSucc, ex430_environment_eq]
  change (∃ b ∈ ({.b2, .b4, .b5} : Set ex430Network.B),
    ∃ b' ∈ ex430SubnetworkSpecies,
      e ∈ ex430Network.relevantEntities 2 b ∧ e ∈ ex430Network.relevantEntities 0 b') ↔ _
  simp only [ex430SubnetworkSpecies, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left]
  simp only [ProcessNetwork.relevantEntities_eq_support]
  simp only [ex430Network, BoolFreeMonoid.support_add, BoolFreeMonoid.support_of,
    Finset.mem_union, Finset.mem_singleton, Subtype.mk.injEq, ex430_eb1_11, ex430_eb1_12]
  rcases e <;> decide

/-- In Example 4.30, the second macroscope coordinate (`l_2`-influence of the environment on `ℬ'`)
is `L^{ℬ, ℬ'}_2 = e^{b_1}_{21}`. -/
theorem ex430_macroscope_l2 :
    ex430Subnetwork.macroscope 1 = BoolFreeMonoid.of ex430_eb1_21 := by
  rw [BoolFreeMonoid.ext_support]
  ext ⟨e, he⟩
  rw [ProcessSubnetwork.mem_support_macroscope_iff]
  change (ex430Subnetwork.IsMSelected (Fin.castSucc (1 : Fin 2)) ⟨e, he⟩) ↔ _
  rw [ProcessSubnetwork.isMSelected_castSucc, ex430_environment_eq]
  change (∃ b ∈ ({.b2, .b4, .b5} : Set ex430Network.B),
    ∃ b' ∈ ex430SubnetworkSpecies,
      e ∈ ex430Network.relevantEntities 2 b ∧ e ∈ ex430Network.relevantEntities 1 b') ↔ _
  simp only [ex430SubnetworkSpecies, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left]
  simp only [ProcessNetwork.relevantEntities_eq_support]
  simp only [ex430Network, BoolFreeMonoid.support_add, BoolFreeMonoid.support_of,
    Finset.mem_union, Finset.mem_singleton, Subtype.mk.injEq, ex430_eb1_21]
  rcases e <;> decide

/-- In Example 4.30, the third macroscope coordinate (influence of `ℬ'` on its environment) is
`L^{ℬ, ℬ'}_3 = e^{b_1}_{32} + e^{b_3}_{31}`. -/
theorem ex430_macroscope_l3 :
    ex430Subnetwork.macroscope 2 =
      BoolFreeMonoid.of ex430_eb1_32 + BoolFreeMonoid.of ex430_eb3_31 := by
  rw [BoolFreeMonoid.ext_support]
  ext ⟨e, he⟩
  rw [ProcessSubnetwork.mem_support_macroscope_iff]
  change (ex430Subnetwork.IsMSelected (Fin.last 2) ⟨e, he⟩) ↔ _
  rw [ProcessSubnetwork.isMSelected_last, ex430_environment_eq]
  change (∃ b ∈ ({.b2, .b4, .b5} : Set ex430Network.B),
    ∃ b' ∈ ex430SubnetworkSpecies, ∃ k : Fin 2,
      e ∈ ex430Network.relevantEntities (Fin.castSucc k) b ∧
        e ∈ ex430Network.relevantEntities 2 b') ↔ _
  simp only [Fin.exists_fin_two, Fin.castSucc_zero, Fin.castSucc_one, ex430SubnetworkSpecies,
    Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  simp only [ProcessNetwork.relevantEntities_eq_support]
  simp only [ex430Network, BoolFreeMonoid.support_add, BoolFreeMonoid.support_of,
    Finsupp.support_zero, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
    Subtype.mk.injEq, ex430_eb1_32, ex430_eb3_31]
  rcases e <;> decide

/-! ### 6. Section 5: SBGN-PD Vocabulary and Example 5.1 (Neuronal/Muscle Signalling) -/

/-- The eight SBGN-PD entity pool node glyph types `T = {t_1, ..., t_8}`:
* `t1_unspecified`: unspecified entity,
* `t2_simpleChemical`: simple chemical,
* `t3_macromolecule`: macromolecule,
* `t4_nucleicAcidFeature`: nucleic acid feature,
* `t5_perturbingAgent`: perturbing agent,
* `t6_emptySet`: empty set,
* `t7_multimer`: multimer,
* `t8_complex`: complex. -/
inductive SbgnEntityType : Type
  | t1_unspecified
  | t2_simpleChemical
  | t3_macromolecule
  | t4_nucleicAcidFeature
  | t5_perturbingAgent
  | t6_emptySet
  | t7_multimer
  | t8_complex
  deriving DecidableEq

instance instFintypeSbgnEntityType : Fintype SbgnEntityType where
  elems := {.t1_unspecified, .t2_simpleChemical, .t3_macromolecule, .t4_nucleicAcidFeature,
    .t5_perturbingAgent, .t6_emptySet, .t7_multimer, .t8_complex}
  complete x := by rcases x <;> decide

/-- The five compartments `C = {c_1, c_2, c_3, c_4, c_5}` in the SBGN-PD neuronal/muscle
signalling diagram (Example 5.1, Figures 23 & 24):
* `c1`: SYNAPTIC BUTTON,
* `c2`: SYNAPTIC VESICULE,
* `c3`: SYNAPTIC CLEFT,
* `c4`: MUSCLE CYTOSOL,
* `c5`: ER. -/
inductive MuscleCompartment : Type
  | c1 | c2 | c3 | c4 | c5
  deriving DecidableEq

instance instFintypeMuscleCompartment : Fintype MuscleCompartment where
  elems := {.c1, .c2, .c3, .c4, .c5}
  complete x := by rcases x <;> decide

/-- The twelve process nodes `B = {b_1, ..., b_{12}}` in the SBGN-PD neuronal/muscle signalling
diagram (Example 5.1, Figure 24). -/
inductive MuscleProcess : Type
  | b1 | b2 | b3 | b4 | b5 | b6 | b7 | b8 | b9 | b10 | b11 | b12
  deriving DecidableEq

instance instFintypeMuscleProcess : Fintype MuscleProcess where
  elems := {.b1, .b2, .b3, .b4, .b5, .b6, .b7, .b8, .b9, .b10, .b11, .b12}
  complete x := by rcases x <;> decide

/-- The twenty-four entity pool nodes `ℰ = {e_1, ..., e_{24}}` in the SBGN-PD neuronal/muscle
signalling diagram (Example 5.1, Figure 24). -/
inductive MuscleEntityPool : Type
  | e1 | e2 | e3 | e4 | e5 | e6 | e7 | e8
  | e9 | e10 | e11 | e12 | e13 | e14 | e15 | e16
  | e17 | e18 | e19 | e20 | e21 | e22 | e23 | e24
  deriving DecidableEq

instance instFintypeMuscleEntityPool : Fintype MuscleEntityPool where
  elems := {.e1, .e2, .e3, .e4, .e5, .e6, .e7, .e8, .e9, .e10, .e11, .e12, .e13, .e14, .e15,
    .e16, .e17, .e18, .e19, .e20, .e21, .e22, .e23, .e24}
  complete x := by rcases x <;> decide

/-- The entity type `E = ℰ × C × T` for the neuronal/muscle signalling process network
(Example 5.1). -/
abbrev MuscleEntity : Type := MuscleEntityPool × MuscleCompartment × SbgnEntityType

/-- The consumption leg `l_1 : B → 𝔹[E]` of the neuronal/muscle signalling process network. -/
noncomputable def muscleLeg1 : MuscleProcess → BoolFreeMonoid MuscleEntity
  | .b1 => BoolFreeMonoid.of (.e1, .c1, .t2_simpleChemical) +
      BoolFreeMonoid.of (.e2, .c1, .t2_simpleChemical)
  | .b2 => BoolFreeMonoid.of (.e4, .c1, .t2_simpleChemical)
  | .b3 => BoolFreeMonoid.of (.e6, .c2, .t2_simpleChemical)
  | .b4 => BoolFreeMonoid.of (.e8, .c3, .t2_simpleChemical)
  | .b5 => BoolFreeMonoid.of (.e11, .c3, .t2_simpleChemical)
  | .b6 => BoolFreeMonoid.of (.e14, .c4, .t3_macromolecule)
  | .b7 => BoolFreeMonoid.of (.e15, .c5, .t2_simpleChemical)
  | .b8 => BoolFreeMonoid.of (.e17, .c4, .t8_complex) +
      BoolFreeMonoid.of (.e20, .c4, .t3_macromolecule)
  | .b9 => BoolFreeMonoid.of (.e19, .c4, .t3_macromolecule) +
      BoolFreeMonoid.of (.e18, .c4, .t2_simpleChemical)
  | .b10 => BoolFreeMonoid.of (.e24, .c4, .t8_complex)
  | .b11 => BoolFreeMonoid.of (.e21, .c4, .t8_complex)
  | .b12 => 0

/-- The stimulation leg `l_2 : B → 𝔹[E]` of the neuronal/muscle signalling process network. -/
noncomputable def muscleLeg2 : MuscleProcess → BoolFreeMonoid MuscleEntity
  | .b6 => BoolFreeMonoid.of (.e8, .c3, .t2_simpleChemical)
  | .b8 => BoolFreeMonoid.of (.e16, .c4, .t2_simpleChemical)
  | .b12 => BoolFreeMonoid.of (.e24, .c4, .t8_complex)
  | _ => 0

/-- The catalysis leg `l_3 : B → 𝔹[E]` of the neuronal/muscle signalling process network. -/
noncomputable def muscleLeg3 : MuscleProcess → BoolFreeMonoid MuscleEntity
  | .b1 => BoolFreeMonoid.of (.e3, .c1, .t3_macromolecule)
  | .b4 => BoolFreeMonoid.of (.e9, .c3, .t3_macromolecule)
  | _ => 0

/-- The necessary stimulation leg `l_4 : B → 𝔹[E]` of the neuronal/muscle signalling process
network. -/
noncomputable def muscleLeg4 : MuscleProcess → BoolFreeMonoid MuscleEntity
  | .b2 => BoolFreeMonoid.of (.e5, .c1, .t3_macromolecule)
  | .b3 => BoolFreeMonoid.of (.e7, .c1, .t3_macromolecule)
  | .b5 => BoolFreeMonoid.of (.e12, .c1, .t3_macromolecule)
  | .b7 => BoolFreeMonoid.of (.e13, .c4, .t3_macromolecule)
  | _ => 0

/-- The production leg `l_5 : B → 𝔹[E]` of the neuronal/muscle signalling process network. -/
noncomputable def muscleLeg5 : MuscleProcess → BoolFreeMonoid MuscleEntity
  | .b1 => BoolFreeMonoid.of (.e4, .c1, .t2_simpleChemical)
  | .b2 => BoolFreeMonoid.of (.e6, .c2, .t2_simpleChemical)
  | .b3 => BoolFreeMonoid.of (.e8, .c3, .t2_simpleChemical)
  | .b4 => BoolFreeMonoid.of (.e11, .c3, .t2_simpleChemical) +
      BoolFreeMonoid.of (.e10, .c3, .t2_simpleChemical)
  | .b5 => BoolFreeMonoid.of (.e2, .c1, .t2_simpleChemical)
  | .b6 => BoolFreeMonoid.of (.e13, .c4, .t3_macromolecule)
  | .b7 => BoolFreeMonoid.of (.e16, .c4, .t2_simpleChemical)
  | .b8 => BoolFreeMonoid.of (.e21, .c4, .t8_complex)
  | .b9 => BoolFreeMonoid.of (.e17, .c4, .t8_complex)
  | .b10 => BoolFreeMonoid.of (.e19, .c4, .t3_macromolecule) +
      BoolFreeMonoid.of (.e20, .c4, .t3_macromolecule)
  | .b11 => BoolFreeMonoid.of (.e24, .c4, .t8_complex) +
      BoolFreeMonoid.of (.e23, .c4, .t2_simpleChemical) +
      BoolFreeMonoid.of (.e22, .c4, .t2_simpleChemical)
  | .b12 => 0

/-- The `5`-legged process network `(E, B, {l_1, l_2, l_3, l_4, l_5})` translating the SBGN-PD
neuronal/muscle signalling diagram (Example 5.1, Figures 23 & 24). -/
noncomputable abbrev muscleSignallingNetwork : ProcessNetwork 5 where
  E := MuscleEntity
  B := MuscleProcess
  leg
    | ⟨0, _⟩ => muscleLeg1
    | ⟨1, _⟩ => muscleLeg2
    | ⟨2, _⟩ => muscleLeg3
    | ⟨3, _⟩ => muscleLeg4
    | ⟨4, _⟩ => muscleLeg5

private theorem muscleProcess_exists_iff (P : muscleSignallingNetwork.B → Prop) :
    (∃ b, P b) ↔ P .b1 ∨ P .b2 ∨ P .b3 ∨ P .b4 ∨ P .b5 ∨ P .b6 ∨
      P .b7 ∨ P .b8 ∨ P .b9 ∨ P .b10 ∨ P .b11 ∨ P .b12 :=
  ⟨fun ⟨b, hb⟩ ↦ by rcases b <;> tauto,
   fun h ↦ by rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> exact ⟨_, h⟩⟩

/-- In Example 5.1, `Σ_ℬ(l_1)` collects the `14` entity pool nodes associated with consumption
arcs across the neuronal/muscle signalling network. -/
theorem muscleSignallingNetwork_sigmaFunction_l1 :
    (muscleSignallingNetwork.sigmaFunction 0).support =
      ({(.e1, .c1, .t2_simpleChemical), (.e2, .c1, .t2_simpleChemical),
        (.e4, .c1, .t2_simpleChemical), (.e6, .c2, .t2_simpleChemical),
        (.e8, .c3, .t2_simpleChemical), (.e11, .c3, .t2_simpleChemical),
        (.e14, .c4, .t3_macromolecule), (.e15, .c5, .t2_simpleChemical),
        (.e17, .c4, .t8_complex), (.e20, .c4, .t3_macromolecule),
        (.e19, .c4, .t3_macromolecule), (.e18, .c4, .t2_simpleChemical),
        (.e24, .c4, .t8_complex), (.e21, .c4, .t8_complex)} :
        Finset muscleSignallingNetwork.E) := by
  ext e
  rw [ProcessNetwork.mem_support_sigmaFunction_iff, muscleProcess_exists_iff]
  simp only [ProcessNetwork.relevantEntities_eq_support]
  simp only [muscleLeg1, BoolFreeMonoid.support_add, BoolFreeMonoid.support_of,
    Finsupp.support_zero, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty, or_false, or_assoc]

/-- In Example 5.1, `Σ_ℬ(l_2)` collects the `3` entity pool nodes associated with stimulation
arcs across the neuronal/muscle signalling network. -/
theorem muscleSignallingNetwork_sigmaFunction_l2 :
    muscleSignallingNetwork.sigmaFunction 1 =
      BoolFreeMonoid.of (.e8, .c3, .t2_simpleChemical) +
        BoolFreeMonoid.of (.e16, .c4, .t2_simpleChemical) +
        BoolFreeMonoid.of (.e24, .c4, .t8_complex) := by
  rw [BoolFreeMonoid.ext_support]
  ext e
  rw [ProcessNetwork.mem_support_sigmaFunction_iff, muscleProcess_exists_iff]
  simp only [ProcessNetwork.relevantEntities_eq_support]
  simp only [muscleLeg2, BoolFreeMonoid.support_add, BoolFreeMonoid.support_of,
    Finsupp.support_zero, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
    false_or, or_assoc]

/-- In Example 5.1, `Σ_ℬ(l_3)` collects the `2` entity pool nodes associated with catalysis arcs
across the neuronal/muscle signalling network. -/
theorem muscleSignallingNetwork_sigmaFunction_l3 :
    muscleSignallingNetwork.sigmaFunction 2 =
      BoolFreeMonoid.of (.e3, .c1, .t3_macromolecule) +
        BoolFreeMonoid.of (.e9, .c3, .t3_macromolecule) := by
  rw [BoolFreeMonoid.ext_support]
  ext e
  rw [ProcessNetwork.mem_support_sigmaFunction_iff, muscleProcess_exists_iff]
  simp only [ProcessNetwork.relevantEntities_eq_support]
  simp only [muscleLeg3, BoolFreeMonoid.support_add, BoolFreeMonoid.support_of,
    Finsupp.support_zero, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
    false_or, or_false]

/-- In Example 5.1, `Σ_ℬ(l_4)` collects the `4` entity pool nodes associated with necessary
stimulation arcs across the neuronal/muscle signalling network. -/
theorem muscleSignallingNetwork_sigmaFunction_l4 :
    muscleSignallingNetwork.sigmaFunction 3 =
      BoolFreeMonoid.of (.e5, .c1, .t3_macromolecule) +
        BoolFreeMonoid.of (.e7, .c1, .t3_macromolecule) +
        BoolFreeMonoid.of (.e12, .c1, .t3_macromolecule) +
        BoolFreeMonoid.of (.e13, .c4, .t3_macromolecule) := by
  rw [BoolFreeMonoid.ext_support]
  ext e
  rw [ProcessNetwork.mem_support_sigmaFunction_iff, muscleProcess_exists_iff]
  simp only [ProcessNetwork.relevantEntities_eq_support]
  simp only [muscleLeg4, BoolFreeMonoid.support_add, BoolFreeMonoid.support_of,
    Finsupp.support_zero, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
    false_or, or_false, or_assoc]

/-- In Example 5.1, `Σ_ℬ(l_5)` collects the `15` entity pool nodes associated with production
arcs across the neuronal/muscle signalling network. -/
theorem muscleSignallingNetwork_sigmaFunction_l5 :
    (muscleSignallingNetwork.sigmaFunction 4).support =
      ({(.e4, .c1, .t2_simpleChemical), (.e6, .c2, .t2_simpleChemical),
        (.e8, .c3, .t2_simpleChemical), (.e11, .c3, .t2_simpleChemical),
        (.e10, .c3, .t2_simpleChemical), (.e2, .c1, .t2_simpleChemical),
        (.e13, .c4, .t3_macromolecule), (.e16, .c4, .t2_simpleChemical),
        (.e21, .c4, .t8_complex), (.e17, .c4, .t8_complex),
        (.e19, .c4, .t3_macromolecule), (.e20, .c4, .t3_macromolecule),
        (.e24, .c4, .t8_complex), (.e23, .c4, .t2_simpleChemical),
        (.e22, .c4, .t2_simpleChemical)} : Finset muscleSignallingNetwork.E) := by
  ext e
  rw [ProcessNetwork.mem_support_sigmaFunction_iff, muscleProcess_exists_iff]
  simp only [ProcessNetwork.relevantEntities_eq_support]
  simp only [muscleLeg5, BoolFreeMonoid.support_add, BoolFreeMonoid.support_of,
    Finsupp.support_zero, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty, or_false, or_assoc]

/-! ### 7. Example 5.2 and Example 4.31: MAPK Cascade Process Network and Its Macroscope -/

/-- The single compartment `C = {c}` of the MAPK cascade SBGN-PD diagram (Example 5.2). -/
inductive MapkCompartment : Type
  | c
  deriving DecidableEq

instance instFintypeMapkCompartment : Fintype MapkCompartment where
  elems := {.c}
  complete x := by rcases x; decide

/-- The five process nodes `B = {b_1, b_2, b_3, b_4, b_5}` of the MAPK cascade SBGN-PD diagram
(Example 5.2, Figure 26). -/
inductive MapkProcess : Type
  | b1 | b2 | b3 | b4 | b5
  deriving DecidableEq

instance instFintypeMapkProcess : Fintype MapkProcess where
  elems := {.b1, .b2, .b3, .b4, .b5}
  complete x := by rcases x <;> decide

/-- The nineteen entity pool nodes `ℰ = {e_1, ..., e_{19}}` of the MAPK cascade SBGN-PD diagram
(Example 5.2, Figure 26), where:
* `e1 = RAF`, `e2 = RAS`, `e3 = RAF-P`,
* `e4 = MEK`, `e5 = MEK-P`, `e6 = MEK-2P`,
* `e7 = ERK`, `e8 = ERK-P`, `e9 = ERK-2P`,
* `e10, e12, e14, e16, e18 = ATP` (distinguished clone markers),
* `e11, e13, e15, e17, e19 = ADP` (distinguished clone markers). -/
inductive MapkEntityPool : Type
  | e1 | e2 | e3 | e4 | e5 | e6 | e7 | e8 | e9
  | e10 | e11 | e12 | e13 | e14 | e15 | e16 | e17 | e18 | e19
  deriving DecidableEq

instance instFintypeMapkEntityPool : Fintype MapkEntityPool where
  elems := {.e1, .e2, .e3, .e4, .e5, .e6, .e7, .e8, .e9, .e10, .e11, .e12, .e13, .e14, .e15,
    .e16, .e17, .e18, .e19}
  complete x := by rcases x <;> decide

/-- The entity type `E = ℰ × C × T` for the MAPK cascade process network (Example 5.2). -/
abbrev MapkEntity : Type := MapkEntityPool × MapkCompartment × SbgnEntityType

/-- The consumption leg `l_1 : B → 𝔹[E]` of the MAPK cascade process network. -/
noncomputable def mapkLeg1 : MapkProcess → BoolFreeMonoid MapkEntity
  | .b1 => BoolFreeMonoid.of (.e1, .c, .t3_macromolecule) +
      BoolFreeMonoid.of (.e10, .c, .t2_simpleChemical)
  | .b2 => BoolFreeMonoid.of (.e4, .c, .t3_macromolecule) +
      BoolFreeMonoid.of (.e12, .c, .t2_simpleChemical)
  | .b3 => BoolFreeMonoid.of (.e5, .c, .t3_macromolecule) +
      BoolFreeMonoid.of (.e14, .c, .t2_simpleChemical)
  | .b4 => BoolFreeMonoid.of (.e7, .c, .t3_macromolecule) +
      BoolFreeMonoid.of (.e16, .c, .t2_simpleChemical)
  | .b5 => BoolFreeMonoid.of (.e8, .c, .t3_macromolecule) +
      BoolFreeMonoid.of (.e18, .c, .t2_simpleChemical)

/-- The catalysis leg `l_2 : B → 𝔹[E]` of the MAPK cascade process network. -/
noncomputable def mapkLeg2 : MapkProcess → BoolFreeMonoid MapkEntity
  | .b1 => BoolFreeMonoid.of (.e2, .c, .t3_macromolecule)
  | .b2 => BoolFreeMonoid.of (.e3, .c, .t3_macromolecule)
  | .b3 => BoolFreeMonoid.of (.e3, .c, .t3_macromolecule)
  | .b4 => BoolFreeMonoid.of (.e6, .c, .t3_macromolecule)
  | .b5 => BoolFreeMonoid.of (.e6, .c, .t3_macromolecule)

/-- The production leg `l_3 : B → 𝔹[E]` of the MAPK cascade process network. -/
noncomputable def mapkLeg3 : MapkProcess → BoolFreeMonoid MapkEntity
  | .b1 => BoolFreeMonoid.of (.e3, .c, .t3_macromolecule) +
      BoolFreeMonoid.of (.e11, .c, .t2_simpleChemical)
  | .b2 => BoolFreeMonoid.of (.e5, .c, .t3_macromolecule) +
      BoolFreeMonoid.of (.e13, .c, .t2_simpleChemical)
  | .b3 => BoolFreeMonoid.of (.e6, .c, .t3_macromolecule) +
      BoolFreeMonoid.of (.e15, .c, .t2_simpleChemical)
  | .b4 => BoolFreeMonoid.of (.e8, .c, .t3_macromolecule) +
      BoolFreeMonoid.of (.e17, .c, .t2_simpleChemical)
  | .b5 => BoolFreeMonoid.of (.e9, .c, .t3_macromolecule) +
      BoolFreeMonoid.of (.e19, .c, .t2_simpleChemical)

/-- The `3`-legged process network `(E, B, {l_1, l_2, l_3})` translating the SBGN-PD MAPK cascade
diagram (Example 5.2, Figures 25 & 26). -/
noncomputable abbrev mapkCascadeNetwork : ProcessNetwork 3 where
  E := MapkEntity
  B := MapkProcess
  leg
    | ⟨0, _⟩ => mapkLeg1
    | ⟨1, _⟩ => mapkLeg2
    | ⟨2, _⟩ => mapkLeg3

private theorem mapkProcess_exists_iff (P : mapkCascadeNetwork.B → Prop) :
    (∃ b, P b) ↔ P .b1 ∨ P .b2 ∨ P .b3 ∨ P .b4 ∨ P .b5 :=
  ⟨fun ⟨b, hb⟩ ↦ by rcases b <;> tauto,
   fun h ↦ by rcases h with h | h | h | h | h <;> exact ⟨_, h⟩⟩

/-- In Example 5.2, `Σ_ℬ(l_1)` collects the `10` substrate entity pool nodes consumed across the
`5` phosphorylation steps of the MAPK cascade. -/
theorem mapkCascadeNetwork_sigmaFunction_l1 :
    (mapkCascadeNetwork.sigmaFunction 0).support =
      ({(.e1, .c, .t3_macromolecule), (.e10, .c, .t2_simpleChemical),
        (.e4, .c, .t3_macromolecule), (.e12, .c, .t2_simpleChemical),
        (.e5, .c, .t3_macromolecule), (.e14, .c, .t2_simpleChemical),
        (.e7, .c, .t3_macromolecule), (.e16, .c, .t2_simpleChemical),
        (.e8, .c, .t3_macromolecule), (.e18, .c, .t2_simpleChemical)} :
        Finset mapkCascadeNetwork.E) := by
  ext e
  rw [ProcessNetwork.mem_support_sigmaFunction_iff, mapkProcess_exists_iff]
  simp only [ProcessNetwork.relevantEntities_eq_support]
  simp only [mapkLeg1, BoolFreeMonoid.support_add, BoolFreeMonoid.support_of,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]

/-- In Example 5.2, `Σ_ℬ(l_2)` collects the `3` catalyst macromolecules `(RAS, c, t_3)`,
`(RAF-P, c, t_3)`, and `(MEK-2P, c, t_3)` across the MAPK cascade. -/
theorem mapkCascadeNetwork_sigmaFunction_l2 :
    mapkCascadeNetwork.sigmaFunction 1 =
      BoolFreeMonoid.of (.e2, .c, .t3_macromolecule) +
        BoolFreeMonoid.of (.e3, .c, .t3_macromolecule) +
        BoolFreeMonoid.of (.e6, .c, .t3_macromolecule) := by
  rw [BoolFreeMonoid.ext_support]
  ext e
  rw [ProcessNetwork.mem_support_sigmaFunction_iff, mapkProcess_exists_iff]
  simp only [ProcessNetwork.relevantEntities_eq_support]
  simp only [mapkLeg2, BoolFreeMonoid.support_add, BoolFreeMonoid.support_of,
    Finset.mem_union, Finset.mem_singleton, or_self_left, or_self, or_assoc]

/-- In Example 5.2, `Σ_ℬ(l_3)` collects the `10` product entity pool nodes produced across the
`5` phosphorylation steps of the MAPK cascade. -/
theorem mapkCascadeNetwork_sigmaFunction_l3 :
    (mapkCascadeNetwork.sigmaFunction 2).support =
      ({(.e3, .c, .t3_macromolecule), (.e11, .c, .t2_simpleChemical),
        (.e5, .c, .t3_macromolecule), (.e13, .c, .t2_simpleChemical),
        (.e6, .c, .t3_macromolecule), (.e15, .c, .t2_simpleChemical),
        (.e8, .c, .t3_macromolecule), (.e17, .c, .t2_simpleChemical),
        (.e9, .c, .t3_macromolecule), (.e19, .c, .t2_simpleChemical)} :
        Finset mapkCascadeNetwork.E) := by
  ext e
  rw [ProcessNetwork.mem_support_sigmaFunction_iff, mapkProcess_exists_iff]
  simp only [ProcessNetwork.relevantEntities_eq_support]
  simp only [mapkLeg3, BoolFreeMonoid.support_add, BoolFreeMonoid.support_of,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]

/-- The subset `E' ⊆ E` of entities belonging to the blue MEK phosphorylation subnetwork `ℬ'` in
Example 4.31 (Figure 21). -/
abbrev mapkMekSubnetworkEntities : Set mapkCascadeNetwork.E :=
  {(.e3, .c, .t3_macromolecule), (.e4, .c, .t3_macromolecule),
   (.e5, .c, .t3_macromolecule), (.e6, .c, .t3_macromolecule),
   (.e12, .c, .t2_simpleChemical), (.e13, .c, .t2_simpleChemical),
   (.e14, .c, .t2_simpleChemical), (.e15, .c, .t2_simpleChemical)}

/-- The subset `B' = {b_2, b_3} ⊆ B` of process species belonging to the blue MEK phosphorylation
subnetwork `ℬ'` in Example 4.31 (Figure 21). -/
abbrev mapkMekSubnetworkSpecies : Set mapkCascadeNetwork.B :=
  {.b2, .b3}

/-- The MEK phosphorylation process subnetwork `ℬ'` (marked in blue in Figure 21, Example 4.31)
of the MAPK cascade process network `ℬ`, consisting of reactions `B' = {b_2, b_3}`. -/
def mapkMekSubnetwork : ProcessSubnetwork mapkCascadeNetwork where
  entities := mapkMekSubnetworkEntities
  species := mapkMekSubnetworkSpecies
  leg_subset i b hb e he := by
    rw [Finset.mem_coe, ProcessNetwork.relevantEntities_eq_support] at he
    fin_cases i <;> rcases b <;>
      revert hb he <;>
      simp [mapkCascadeNetwork, mapkLeg1, mapkLeg2, mapkLeg3, mapkMekSubnetworkEntities,
        mapkMekSubnetworkSpecies, BoolFreeMonoid.support_add] <;>
      tauto

instance instDecidablePredMapkMekSubnetworkSpecies :
    DecidablePred (· ∈ mapkMekSubnetwork.species) := by
  intro b
  change Decidable (b ∈ mapkMekSubnetworkSpecies)
  infer_instance

instance instFintypeMapkMekSubnetworkSpecies : Fintype mapkMekSubnetwork.species :=
  Subtype.fintype (· ∈ mapkMekSubnetwork.species)

/-- The environment of the MEK phosphorylation subnetwork `ℬ'` in the MAPK cascade is
`{b_1, b_4, b_5}` (the RAF phosphorylation step `b_1` and the two ERK phosphorylation steps
`b_4, b_5`). -/
theorem mapkMekSubnetwork_environment_eq :
    mapkMekSubnetwork.environment = ({.b1, .b4, .b5} : Set mapkCascadeNetwork.B) := by
  ext b
  rw [ProcessSubnetwork.mem_environment_iff]
  change b ∉ mapkMekSubnetworkSpecies ↔ b ∈ ({.b1, .b4, .b5} : Set mapkCascadeNetwork.B)
  rcases b <;> decide

/-- The phosphorylated RAF entity `(RAF-P, c, macromolecule) = (e_3, c, t_3)` inside
`mapkMekSubnetwork.entities`. -/
def mapk_rafP : mapkMekSubnetwork.entities :=
  ⟨(.e3, .c, .t3_macromolecule), by simp [mapkMekSubnetwork, mapkMekSubnetworkEntities]⟩

/-- The double-phosphorylated MEK entity `(MEK-2P, c, macromolecule) = (e_6, c, t_3)` inside
`mapkMekSubnetwork.entities`. -/
def mapk_mek2P : mapkMekSubnetwork.entities :=
  ⟨(.e6, .c, .t3_macromolecule), by simp [mapkMekSubnetwork, mapkMekSubnetworkEntities]⟩

/-- In Example 4.31 (Figure 21), the first coordinate (`l_1`-influence of the environment on `ℬ'`)
of the macroscope `M(ℬ, ℬ')` is `0`. -/
theorem mapkMekSubnetwork_macroscope_l1 :
    mapkMekSubnetwork.macroscope 0 = 0 := by
  rw [BoolFreeMonoid.ext_support]
  ext ⟨e, _⟩
  rw [ProcessSubnetwork.mem_support_macroscope_iff]
  change (mapkMekSubnetwork.IsMSelected (Fin.castSucc (0 : Fin 2)) ⟨e, _⟩) ↔ _
  rw [ProcessSubnetwork.isMSelected_castSucc, mapkMekSubnetwork_environment_eq]
  change (∃ b ∈ ({.b1, .b4, .b5} : Set mapkCascadeNetwork.B),
    ∃ b' ∈ mapkMekSubnetworkSpecies,
      e ∈ mapkCascadeNetwork.relevantEntities 2 b ∧
        e ∈ mapkCascadeNetwork.relevantEntities 0 b') ↔ _
  simp only [mapkMekSubnetworkSpecies, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, ProcessNetwork.relevantEntities_eq_support,
    mapkCascadeNetwork, mapkLeg1, mapkLeg3, BoolFreeMonoid.support_add, BoolFreeMonoid.support_of,
    Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, Finsupp.support_zero]
  rcases e with ⟨ep, ⟨⟩, et⟩
  rcases ep <;> rcases et <;> simp

/-- In Example 4.31 (Figure 21), the second coordinate (`l_2`-influence of the environment on `ℬ'`)
of the macroscope `M(ℬ, ℬ')` is `(RAF-P, c, macromolecule) = (e_3, c, t_3)`: the environment
modulates `ℬ'` via phosphorylated RAF. -/
theorem mapkMekSubnetwork_macroscope_l2 :
    mapkMekSubnetwork.macroscope 1 = BoolFreeMonoid.of mapk_rafP := by
  rw [BoolFreeMonoid.ext_support]
  ext ⟨e, _⟩
  rw [ProcessSubnetwork.mem_support_macroscope_iff]
  change (mapkMekSubnetwork.IsMSelected (Fin.castSucc (1 : Fin 2)) ⟨e, _⟩) ↔ _
  rw [ProcessSubnetwork.isMSelected_castSucc, mapkMekSubnetwork_environment_eq]
  change (∃ b ∈ ({.b1, .b4, .b5} : Set mapkCascadeNetwork.B),
    ∃ b' ∈ mapkMekSubnetworkSpecies,
      e ∈ mapkCascadeNetwork.relevantEntities 2 b ∧
        e ∈ mapkCascadeNetwork.relevantEntities 1 b') ↔ _
  simp only [mapkMekSubnetworkSpecies, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, ProcessNetwork.relevantEntities_eq_support,
    mapkCascadeNetwork, mapkLeg2, mapkLeg3, BoolFreeMonoid.support_add, BoolFreeMonoid.support_of,
    Finset.mem_union, Finset.mem_singleton, mapk_rafP, Subtype.mk.injEq]
  rcases e with ⟨ep, ⟨⟩, et⟩
  rcases ep <;> rcases et <;> simp

/-- In Example 4.31 (Figure 21), the third coordinate (influence of `ℬ'` on its environment) of
the macroscope `M(ℬ, ℬ')` is `(MEK-2P, c, macromolecule) = (e_6, c, t_3)`: the MEK phosphorylation
subnetwork `ℬ'` modulates its environment via double-phosphorylated MEK. -/
theorem mapkMekSubnetwork_macroscope_l3 :
    mapkMekSubnetwork.macroscope 2 = BoolFreeMonoid.of mapk_mek2P := by
  rw [BoolFreeMonoid.ext_support]
  ext ⟨e, _⟩
  rw [ProcessSubnetwork.mem_support_macroscope_iff]
  change (mapkMekSubnetwork.IsMSelected (Fin.last 2) ⟨e, _⟩) ↔ _
  rw [ProcessSubnetwork.isMSelected_last, mapkMekSubnetwork_environment_eq]
  change (∃ b ∈ ({.b1, .b4, .b5} : Set mapkCascadeNetwork.B),
    ∃ b' ∈ mapkMekSubnetworkSpecies, ∃ k : Fin 2,
      e ∈ mapkCascadeNetwork.relevantEntities (Fin.castSucc k) b ∧
        e ∈ mapkCascadeNetwork.relevantEntities 2 b') ↔ _
  simp only [Fin.exists_fin_two, Fin.castSucc_zero, Fin.castSucc_one, mapkMekSubnetworkSpecies,
    Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    ProcessNetwork.relevantEntities_eq_support, mapkCascadeNetwork, mapkLeg1, mapkLeg2, mapkLeg3,
    BoolFreeMonoid.support_add, BoolFreeMonoid.support_of, Finset.mem_union, Finset.mem_singleton,
    mapk_mek2P, Subtype.mk.injEq]
  rcases e with ⟨ep, ⟨⟩, et⟩
  rcases ep <;> rcases et <;> simp


end Papers.arxiv_2410_18024
