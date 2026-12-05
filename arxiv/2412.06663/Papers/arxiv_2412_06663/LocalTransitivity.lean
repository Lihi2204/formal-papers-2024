module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pietruszczak, "Different Theories
   of Parts", arXiv:2412.06663, https://arxiv.org/abs/2412.06663, DOI:
   https://doi.org/10.24425/pfns.2023.146786. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.PartialOrder.Mereology.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Order.Zorn

/-!
# Acyclicity, Local Transitivity, and Maximally Transitively Closed Sets

This module formalizes Section 6 ("A problem related to the transitivity of the part-relation")
of Andrzej Pietruszczak's *Different Theories of Parts* (`arXiv:2412.06663`).

When proper parthood `P` is interpreted via direct functional contribution rather than
spatiotemporal inclusion, global transitivity can fail even though `P` remains acyclic (`ac-PP`)
and locally transitive along every finite chain connecting `x` to `y`. We establish general
properties of acyclicity, local transitivity (showing equivalence with the `l ≠ []` formulation),
and maximally transitively closed subsets (Zorn existence and `Set.univ` uniqueness under global
transitivity), and instantiate them on:
1. John Lyons' semantic parthood model (`LyonsEntity`, 5 elements),
2. The extended non-transitive semantic/anatomical model (`LyonsExtendedEntity`, 7 elements)
   exhibiting `IsAcyclic ∧ IsLocallyTransitive ∧ ¬ IsTrans`, its three maximally transitively
   closed subsets, and the non-vacuous length-3 chain `finger ⊏ rightHand ⊏ rightArm ⊏ violinist`,
3. The four-element orchestral chain (`OrchestraSectionEntity`).

All definitions and theorems are stated on shared `Mereology` primitives (`IsAcyclic`,
`IsLocallyTransitive`, `IsTransitivelyClosed`) from `PaperLib.Order.Mereology.Basic`.

## Main declarations

- General acyclicity, local transitivity, and maximally transitively closed sets:
  `Papers.arxiv_2412_06663.isLocallyTransitive_iff_nonempty_chain`,
  `Papers.arxiv_2412_06663.ne_of_isChain_cons_append_singleton`,
  `Papers.arxiv_2412_06663.exists_maximal_isTransitivelyClosed_superset`,
  `Papers.arxiv_2412_06663.exists_maximal_isTransitivelyClosed`.
- Lyons' semantic functional-parthood model (5 elements):
  `Papers.arxiv_2412_06663.LyonsEntity`,
  `Papers.arxiv_2412_06663.lyonsPart`,
  `Papers.arxiv_2412_06663.isAcyclic_lyonsPart`,
  `Papers.arxiv_2412_06663.not_isTrans_lyonsPart`,
  `Papers.arxiv_2412_06663.isLocallyTransitive_lyonsPart`,
  `Papers.arxiv_2412_06663.lyonsOrchestraLevel`,
  `Papers.arxiv_2412_06663.lyonsNonOrchestraLevel`,
  `Papers.arxiv_2412_06663.lyonsNonViolinistLevel`,
  `Papers.arxiv_2412_06663.maximal_isTransitivelyClosed_lyonsOrchestraLevel`,
  `Papers.arxiv_2412_06663.maximal_isTransitivelyClosed_lyonsNonOrchestraLevel`,
  `Papers.arxiv_2412_06663.maximal_isTransitivelyClosed_lyonsNonViolinistLevel`,
  `Papers.arxiv_2412_06663.lyonsOrchestraLevel_ne_and_union_eq_univ`.
- Extended non-transitive model with anatomical chain (7 elements):
  `Papers.arxiv_2412_06663.LyonsExtendedEntity`,
  `Papers.arxiv_2412_06663.lyonsExtendedPart`,
  `Papers.arxiv_2412_06663.isAcyclic_lyonsExtendedPart`,
  `Papers.arxiv_2412_06663.not_isTrans_lyonsExtendedPart`,
  `Papers.arxiv_2412_06663.isLocallyTransitive_lyonsExtendedPart`,
  `Papers.arxiv_2412_06663.lyonsExtOrchestraLevel`,
  `Papers.arxiv_2412_06663.lyonsExtNonOrchestraLevel`,
  `Papers.arxiv_2412_06663.lyonsExtNonViolinistLevel`,
  `Papers.arxiv_2412_06663.maximal_isTransitivelyClosed_lyonsExtOrchestraLevel`,
  `Papers.arxiv_2412_06663.maximal_isTransitivelyClosed_lyonsExtNonOrchestraLevel`,
  `Papers.arxiv_2412_06663.maximal_isTransitivelyClosed_lyonsExtNonViolinistLevel`,
  `Papers.arxiv_2412_06663.lyonsExtended_chain_trans`.
- Concrete four-element orchestral chain:
  `Papers.arxiv_2412_06663.OrchestraSectionEntity`,
  `Papers.arxiv_2412_06663.orchestraSectionPart`,
  `Papers.arxiv_2412_06663.isAcyclic_orchestraSectionPart`,
  `Papers.arxiv_2412_06663.isTrans_orchestraSectionPart`,
  `Papers.arxiv_2412_06663.isLocallyTransitive_orchestraSectionPart`,
  `Papers.arxiv_2412_06663.orchestraSection_chain_trans`.

## Source correspondence

- `main.tex` (`sec6`, lines 560–582):
  - Acyclicity (`\eqref{ac-PP}`), local transitivity along paths `x ⊏ z₁ ⊏ ⋯ ⊏ zₙ ⊏ y`, and
    maximally transitively closed sets (lines 575, 579):
    `isLocallyTransitive_iff_nonempty_chain`, `ne_of_isChain_cons_append_singleton`,
    `exists_maximal_isTransitivelyClosed_superset`, `exists_maximal_isTransitivelyClosed`
    (with `Mereology.isLocallyTransitive_of_isTrans`, `Mereology.IsAcyclic.nodup_of_isChain`,
    `Mereology.isTransitivelyClosed_univ_iff`,
    `Mereology.maximal_isTransitivelyClosed_iff_eq_univ`).
  - John Lyons' semantic parthood example (`y` has `x`, lines 562–574, 579):
    `LyonsEntity`, `lyonsPart`, `isAcyclic_lyonsPart`, `not_isTrans_lyonsPart`,
    `isLocallyTransitive_lyonsPart`, `maximal_isTransitivelyClosed_lyonsOrchestraLevel`,
    `maximal_isTransitivelyClosed_lyonsNonOrchestraLevel`,
    `maximal_isTransitivelyClosed_lyonsNonViolinistLevel`,
    `lyonsOrchestraLevel_ne_and_union_eq_univ`.
  - Concrete chain examples (`x ⊏ z₁ ⊏ z₂ ⊏ y` with `x ⊏ z₂` and `z₁ ⊏ y`, line 577):
    `LyonsExtendedEntity`, `lyonsExtendedPart`, `lyonsExtended_chain_trans`,
    `OrchestraSectionEntity`, `orchestraSectionPart`, `orchestraSection_chain_trans`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06663

open PaperLib.Mereology

section GeneralProperties

variable {U : Type*} {P : U → U → Prop}

private lemma trans_cycle_two_of_nonempty_chain {U : Type*} {P : U → U → Prop}
    (h : ∀ x y : U, ∀ l : List U, l ≠ [] → P x y → List.IsChain P (x :: l ++ [y]) →
      ∀ a ∈ (x :: l ++ [y]), ∀ b ∈ (x :: l ++ [y]), ∀ c ∈ (x :: l ++ [y]),
        P a b → P b c → P a c)
    {u v : U} (huv : P u v) (hvu : P v u) : P u u := by
  have hch : List.IsChain P (u :: [v, u] ++ [v]) := by
    simp [List.isChain_cons_cons, huv, hvu]
  exact h u v [v, u] (by simp) huv hch u (by simp) v (by simp) u (by simp) huv hvu

/-- Equivalence between `IsLocallyTransitive P` and its specialization to chains with at least
one intermediate node `l ≠ []` (`x ⊏ z₁ ⊏ ⋯ ⊏ zₙ ⊏ y`, `n ≥ 1`, `main.tex:575`). -/
theorem isLocallyTransitive_iff_nonempty_chain (P : U → U → Prop) :
    IsLocallyTransitive P ↔
      ∀ x y : U, ∀ l : List U, l ≠ [] → P x y → List.IsChain P (x :: l ++ [y]) →
        ∀ a ∈ (x :: l ++ [y]), ∀ b ∈ (x :: l ++ [y]), ∀ c ∈ (x :: l ++ [y]),
          P a b → P b c → P a c := by
  rw [isLocallyTransitive_def]
  refine ⟨fun h x y l _ hxy hch a ha b hb c hc hab hbc ↦ h x y l hxy hch a ha b hb c hc hab hbc,
    fun h x y l hxy hch a ha b hb c hc hab hbc ↦ ?_⟩
  cases l with
  | cons z zs => exact h x y (z :: zs) (by simp) hxy hch a ha b hb c hc hab hbc
  | nil =>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      first | exact hab | exact hbc | exact trans_cycle_two_of_nonempty_chain h hab hbc

/-- Under acyclicity of `P`, no finite `P`-chain `x :: l ++ [y]` leads from an object `x` back to
itself. -/
theorem ne_of_isChain_cons_append_singleton (hac : IsAcyclic P) {x y : U} {l : List U}
    (hch : List.IsChain P (x :: l ++ [y])) : x ≠ y := by
  rintro rfl
  have hnd := hac.nodup_of_isChain _ hch
  rw [List.cons_append, List.nodup_cons] at hnd
  exact hnd.1 (List.mem_append_right l (by simp))

private lemma exists_superset_three_of_isChain {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) {s₁ s₂ s₃ : Set α}
    (hs₁ : s₁ ∈ c) (hs₂ : s₂ ∈ c) (hs₃ : s₃ ∈ c) :
    ∃ s ∈ c, s₁ ⊆ s ∧ s₂ ⊆ s ∧ s₃ ⊆ s := by
  have h12 : ∃ s₁₂ ∈ c, s₁ ⊆ s₁₂ ∧ s₂ ⊆ s₁₂ := by
    rcases eq_or_ne s₁ s₂ with rfl | hne
    · exact ⟨s₁, hs₁, Set.Subset.rfl, Set.Subset.rfl⟩
    · rcases hc hs₁ hs₂ hne with h | h
      · exact ⟨s₂, hs₂, h, Set.Subset.rfl⟩
      · exact ⟨s₁, hs₁, Set.Subset.rfl, h⟩
  rcases h12 with ⟨s₁₂, hs₁₂, h1, h2⟩
  rcases eq_or_ne s₁₂ s₃ with rfl | hne
  · exact ⟨s₁₂, hs₁₂, h1, h2, Set.Subset.rfl⟩
  · rcases hc hs₁₂ hs₃ hne with h | h
    · exact ⟨s₃, hs₃, h1.trans h, h2.trans h, Set.Subset.rfl⟩
    · exact ⟨s₁₂, hs₁₂, h1, h2, h⟩

/-- By Zorn's lemma, every transitively closed subset `M₀` is contained in a maximally
transitively closed subset `M` of `U`. -/
theorem exists_maximal_isTransitivelyClosed_superset {M₀ : Set U}
    (hM₀ : IsTransitivelyClosed P M₀) :
    ∃ M : Set U, M₀ ⊆ M ∧ Maximal (IsTransitivelyClosed P) M := by
  refine zorn_subset_nonempty {C : Set U | IsTransitivelyClosed P C} ?_ M₀ hM₀
  intro c hcs hc _
  refine ⟨⋃₀ c, (isTransitivelyClosed_def P _).2 ?_, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
  rintro x ⟨sx, hsx, hxs⟩ y ⟨sy, hsy, hys⟩ z ⟨sz, hsz, hzs⟩ hxy hyz
  rcases exists_superset_three_of_isChain hc hsx hsy hsz with ⟨s, hsc, hs₁, hs₂, hs₃⟩
  exact (isTransitivelyClosed_def P s).1 (hcs hsc) x (hs₁ hxs) y (hs₂ hys) z (hs₃ hzs) hxy hyz

/-- Every binary relation `P` admits at least one maximally transitively closed subset of `U`. -/
theorem exists_maximal_isTransitivelyClosed (P : U → U → Prop) :
    ∃ M : Set U, Maximal (IsTransitivelyClosed P) M :=
  let ⟨M, _, hmax⟩ := exists_maximal_isTransitivelyClosed_superset
    ((isTransitivelyClosed_def P ∅).2 fun (_ : U) h ↦ False.elim h)
  ⟨M, hmax⟩

end GeneralProperties

section LyonsModel

/-- Five-element universe illustrating John Lyons' semantic analysis of functional parthood
(`y` has `x`): an orchestra, its violin section, a violinist, the violinist's heart, and the
violinist's arm. -/
inductive LyonsEntity : Type
  | orchestra
  | violinSection
  | violinist
  | heart
  | arm
  deriving DecidableEq

instance instFintypeLyonsEntity : Fintype LyonsEntity :=
  Fintype.ofList [.orchestra, .violinSection, .violinist, .heart, .arm]
    (fun x ↦ by cases x <;> simp)

/-- Lyons' direct functional parthood relation on `LyonsEntity`:
- `violinSection ⊏ orchestra` ("the orchestra has a violin section"),
- `violinist ⊏ orchestra` ("the orchestra has a violinist"),
- `heart ⊏ violinist` ("the violinist has a heart"),
- `arm ⊏ violinist` ("the violinist has an arm"). -/
def lyonsPart : LyonsEntity → LyonsEntity → Prop
  | .violinSection, .orchestra => True
  | .violinist, .orchestra => True
  | .heart, .violinist => True
  | .arm, .violinist => True
  | _, _ => False

@[simp]
theorem lyonsPart_violinSection_orchestra : lyonsPart .violinSection .orchestra := trivial

@[simp]
theorem lyonsPart_violinist_orchestra : lyonsPart .violinist .orchestra := trivial

@[simp]
theorem lyonsPart_heart_violinist : lyonsPart .heart .violinist := trivial

@[simp]
theorem lyonsPart_arm_violinist : lyonsPart .arm .violinist := trivial

@[simp]
theorem not_lyonsPart_arm_orchestra : ¬ lyonsPart .arm .orchestra := not_false

@[simp]
theorem not_lyonsPart_heart_orchestra : ¬ lyonsPart .heart .orchestra := not_false

@[simp]
theorem not_lyonsPart_heart_violinSection : ¬ lyonsPart .heart .violinSection := not_false

private def lyonsRank : LyonsEntity → ℕ
  | .heart => 0
  | .arm => 0
  | .violinist => 1
  | .violinSection => 1
  | .orchestra => 2

private lemma lyonsRank_succ_of_lyonsPart {x y : LyonsEntity} (h : lyonsPart x y) :
    lyonsRank y = lyonsRank x + 1 := by
  cases x <;> cases y <;> simp [lyonsPart, lyonsRank] at h ⊢

private lemma lyonsRank_lt_of_transGen {x y : LyonsEntity}
    (h : Relation.TransGen lyonsPart x y) : lyonsRank x < lyonsRank y := by
  induction h with
  | single hxy =>
    have hsucc := lyonsRank_succ_of_lyonsPart hxy
    omega
  | tail _ hbc ih =>
    have hsucc := lyonsRank_succ_of_lyonsPart hbc
    omega

/-- Lyons' functional parthood relation `lyonsPart` is acyclic (satisfies `ac-PP`). -/
theorem isAcyclic_lyonsPart : IsAcyclic lyonsPart :=
  (isAcyclic_def _).2 fun x hxx ↦ Nat.lt_irrefl (lyonsRank x) (lyonsRank_lt_of_transGen hxx)

/-- Lyons' functional parthood relation `lyonsPart` fails global transitivity: neither the
violinist's arm nor the violinist's heart is a functional part of the orchestra. -/
theorem not_isTrans_lyonsPart : ¬ IsTrans LyonsEntity lyonsPart := by
  intro htr
  exact not_lyonsPart_arm_orchestra
    (htr.trans .arm .violinist .orchestra
      lyonsPart_arm_violinist lyonsPart_violinist_orchestra)

private lemma transGen_of_isChain_cons_mem_lyons :
    ∀ {a : LyonsEntity} {l : List LyonsEntity},
      List.IsChain lyonsPart (a :: l) → ∀ b ∈ l, Relation.TransGen lyonsPart a b
  | _, [], _, _, hb => by simp at hb
  | a, c :: l, hch, b, hb => by
    rw [List.isChain_cons_cons] at hch
    rcases List.mem_cons.1 hb with rfl | hbl
    · exact Relation.TransGen.single hch.1
    · exact Relation.TransGen.head hch.1 (transGen_of_isChain_cons_mem_lyons hch.2 b hbl)

/-- Lyons' functional parthood relation `lyonsPart` is locally transitive: whenever
`lyonsPart x y` holds, no chain from `x` to `y` spans two composable steps. -/
theorem isLocallyTransitive_lyonsPart : IsLocallyTransitive lyonsPart := by
  rw [isLocallyTransitive_def]
  intro x y l hxy hch a ha b hb c hc hab hbc
  have hxy_rank := lyonsRank_succ_of_lyonsPart hxy
  have hab_rank := lyonsRank_succ_of_lyonsPart hab
  have hbc_rank := lyonsRank_succ_of_lyonsPart hbc
  cases l with
  | nil =>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha hc
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> omega
  | cons z zs =>
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hch
    have hxz_rank := lyonsRank_succ_of_lyonsPart hch.1
    have hzy_lt := lyonsRank_lt_of_transGen
      (transGen_of_isChain_cons_mem_lyons hch.2 y (List.mem_append_right zs (by simp)))
    omega

/-- The orchestra-level functional subsystem `{orchestra, violinSection, violinist}` (excluding
anatomical sub-parts of the violinist). -/
def lyonsOrchestraLevel : Set LyonsEntity :=
  {.orchestra, .violinSection, .violinist}

/-- The non-orchestra subsystem `{violinSection, violinist, heart, arm}` extending the
violinist's anatomical subsystem `{violinist, heart, arm}`. -/
def lyonsNonOrchestraLevel : Set LyonsEntity :=
  {.violinSection, .violinist, .heart, .arm}

/-- The subsystem `{orchestra, violinSection, heart, arm}` omitting the mediating `violinist`. -/
def lyonsNonViolinistLevel : Set LyonsEntity :=
  {.orchestra, .violinSection, .heart, .arm}

/-- `lyonsOrchestraLevel` is a maximally transitively closed subset of `LyonsEntity`. -/
theorem maximal_isTransitivelyClosed_lyonsOrchestraLevel :
    Maximal (IsTransitivelyClosed lyonsPart) lyonsOrchestraLevel := by
  refine ⟨(isTransitivelyClosed_def _ _).2 ?_, fun D hD hsub u hu ↦ ?_⟩
  · intro x hx y hy z hz hxy hyz
    cases x <;> cases y <;> cases z <;>
      simp [lyonsOrchestraLevel, lyonsPart] at hx hy hz hxy hyz
  · rw [isTransitivelyClosed_def] at hD
    cases u with
    | orchestra => simp [lyonsOrchestraLevel]
    | violinSection => simp [lyonsOrchestraLevel]
    | violinist => simp [lyonsOrchestraLevel]
    | heart =>
      exact (not_lyonsPart_heart_orchestra
        (hD .heart hu .violinist (hsub (a := .violinist) (by simp [lyonsOrchestraLevel]))
          .orchestra (hsub (a := .orchestra) (by simp [lyonsOrchestraLevel]))
          lyonsPart_heart_violinist lyonsPart_violinist_orchestra)).elim
    | arm =>
      exact (not_lyonsPart_arm_orchestra
        (hD .arm hu .violinist (hsub (a := .violinist) (by simp [lyonsOrchestraLevel]))
          .orchestra (hsub (a := .orchestra) (by simp [lyonsOrchestraLevel]))
          lyonsPart_arm_violinist lyonsPart_violinist_orchestra)).elim

/-- `lyonsNonOrchestraLevel` is a maximally transitively closed subset of `LyonsEntity`. -/
theorem maximal_isTransitivelyClosed_lyonsNonOrchestraLevel :
    Maximal (IsTransitivelyClosed lyonsPart) lyonsNonOrchestraLevel := by
  refine ⟨(isTransitivelyClosed_def _ _).2 ?_, fun D hD hsub u hu ↦ ?_⟩
  · intro x hx y hy z hz hxy hyz
    cases x <;> cases y <;> cases z <;>
      simp [lyonsNonOrchestraLevel, lyonsPart] at hx hy hz hxy hyz
  · rw [isTransitivelyClosed_def] at hD
    cases u with
    | orchestra =>
      exact (not_lyonsPart_arm_orchestra
        (hD .arm (hsub (a := .arm) (by simp [lyonsNonOrchestraLevel]))
          .violinist (hsub (a := .violinist) (by simp [lyonsNonOrchestraLevel]))
          .orchestra hu lyonsPart_arm_violinist lyonsPart_violinist_orchestra)).elim
    | violinSection => simp [lyonsNonOrchestraLevel]
    | violinist => simp [lyonsNonOrchestraLevel]
    | heart => simp [lyonsNonOrchestraLevel]
    | arm => simp [lyonsNonOrchestraLevel]

/-- `lyonsNonViolinistLevel` is a maximally transitively closed subset of `LyonsEntity`. -/
theorem maximal_isTransitivelyClosed_lyonsNonViolinistLevel :
    Maximal (IsTransitivelyClosed lyonsPart) lyonsNonViolinistLevel := by
  refine ⟨(isTransitivelyClosed_def _ _).2 ?_, fun D hD hsub u hu ↦ ?_⟩
  · intro x hx y hy z hz hxy hyz
    cases x <;> cases y <;> cases z <;>
      simp [lyonsNonViolinistLevel, lyonsPart] at hx hy hz hxy hyz
  · rw [isTransitivelyClosed_def] at hD
    cases u with
    | orchestra => simp [lyonsNonViolinistLevel]
    | violinSection => simp [lyonsNonViolinistLevel]
    | violinist =>
      exact (not_lyonsPart_arm_orchestra
        (hD .arm (hsub (a := .arm) (by simp [lyonsNonViolinistLevel]))
          .violinist hu .orchestra (hsub (a := .orchestra) (by simp [lyonsNonViolinistLevel]))
          lyonsPart_arm_violinist lyonsPart_violinist_orchestra)).elim
    | heart => simp [lyonsNonViolinistLevel]
    | arm => simp [lyonsNonViolinistLevel]

/-- `lyonsOrchestraLevel` and `lyonsNonOrchestraLevel` are distinct maximally transitively
closed subsystems whose union covers `LyonsEntity`. -/
theorem lyonsOrchestraLevel_ne_and_union_eq_univ :
    lyonsOrchestraLevel ≠ lyonsNonOrchestraLevel ∧
      lyonsOrchestraLevel ∪ lyonsNonOrchestraLevel = Set.univ := by
  constructor
  · intro h
    have horch : LyonsEntity.orchestra ∈ lyonsOrchestraLevel := by simp [lyonsOrchestraLevel]
    rw [h] at horch
    simp [lyonsNonOrchestraLevel] at horch
  · ext u
    cases u <;> simp [lyonsOrchestraLevel, lyonsNonOrchestraLevel]

end LyonsModel

section LyonsExtendedAndOrchestraChains

/-- Seven-element universe combining John Lyons' orchestra/violinist functional hierarchy with the
anatomical chain `finger ⊏ rightHand ⊏ rightArm ⊏ violinist` (`main.tex:577`). -/
inductive LyonsExtendedEntity : Type
  | orchestra
  | violinSection
  | violinist
  | heart
  | rightArm
  | rightHand
  | finger
  deriving DecidableEq

instance instFintypeLyonsExtendedEntity : Fintype LyonsExtendedEntity :=
  Fintype.ofList
    [.orchestra, .violinSection, .violinist, .heart, .rightArm, .rightHand, .finger]
    (fun x ↦ by cases x <;> simp)

/-- Direct functional parthood on `LyonsExtendedEntity`: transitive along the anatomical chain
`finger ⊏ rightHand ⊏ rightArm ⊏ violinist`, with `violinSection ⊏ orchestra`,
`violinist ⊏ orchestra`, and `heart ⊏ violinist`, while anatomical sub-parts of the violinist
are not functional parts of the orchestra. -/
def lyonsExtendedPart : LyonsExtendedEntity → LyonsExtendedEntity → Prop
  | .violinSection, .orchestra => True
  | .violinist, .orchestra => True
  | .heart, .violinist => True
  | .rightArm, .violinist => True
  | .rightHand, .rightArm => True
  | .rightHand, .violinist => True
  | .finger, .rightHand => True
  | .finger, .rightArm => True
  | .finger, .violinist => True
  | _, _ => False

private def lyonsExtendedRank : LyonsExtendedEntity → ℕ
  | .finger => 0
  | .rightHand => 1
  | .heart => 1
  | .rightArm => 2
  | .violinist => 3
  | .violinSection => 3
  | .orchestra => 4

private lemma lyonsExtendedRank_lt_of_part {x y : LyonsExtendedEntity}
    (h : lyonsExtendedPart x y) : lyonsExtendedRank x < lyonsExtendedRank y := by
  cases x <;> cases y <;> simp [lyonsExtendedPart, lyonsExtendedRank] at h ⊢

private lemma lyonsExtendedRank_lt_of_transGen {x y : LyonsExtendedEntity}
    (h : Relation.TransGen lyonsExtendedPart x y) :
    lyonsExtendedRank x < lyonsExtendedRank y := by
  induction h with
  | single hxy => exact lyonsExtendedRank_lt_of_part hxy
  | tail _ hbc ih => exact lt_trans ih (lyonsExtendedRank_lt_of_part hbc)

/-- `lyonsExtendedPart` is acyclic (satisfies `ac-PP`). -/
theorem isAcyclic_lyonsExtendedPart : IsAcyclic lyonsExtendedPart :=
  (isAcyclic_def _).2 fun x hxx ↦
    Nat.lt_irrefl (lyonsExtendedRank x) (lyonsExtendedRank_lt_of_transGen hxx)

/-- `lyonsExtendedPart` fails global transitivity: `rightArm ⊏ violinist` and
`violinist ⊏ orchestra`, while `¬ (rightArm ⊏ orchestra)`. -/
theorem not_isTrans_lyonsExtendedPart : ¬ IsTrans LyonsExtendedEntity lyonsExtendedPart := by
  intro htr
  exact not_false (htr.trans .rightArm .violinist .orchestra trivial trivial)

private lemma transGen_of_isChain_cons_mem_lyonsExt :
    ∀ {a : LyonsExtendedEntity} {l : List LyonsExtendedEntity},
      List.IsChain lyonsExtendedPart (a :: l) → ∀ b ∈ l, Relation.TransGen lyonsExtendedPart a b
  | _, [], _, _, hb => by simp at hb
  | a, c :: l, hch, b, hb => by
    rw [List.isChain_cons_cons] at hch
    rcases List.mem_cons.1 hb with rfl | hbl
    · exact Relation.TransGen.single hch.1
    · exact Relation.TransGen.head hch.1 (transGen_of_isChain_cons_mem_lyonsExt hch.2 b hbl)

private lemma lyonsExtendedPart_trans_of_ne_orchestra {a b c : LyonsExtendedEntity}
    (hc : c ≠ .orchestra) (hab : lyonsExtendedPart a b) (hbc : lyonsExtendedPart b c) :
    lyonsExtendedPart a c := by
  cases a <;> cases b <;> cases c <;> simp [lyonsExtendedPart] at hc hab hbc ⊢

private lemma ne_orchestra_of_isChain_append {y : LyonsExtendedEntity} :
    ∀ {l : List LyonsExtendedEntity},
      List.IsChain lyonsExtendedPart (l ++ [y]) → ∀ u ∈ l, u ≠ .orchestra
  | [], _, _, hu => by simp at hu
  | [a], hch, u, hu => by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true, List.mem_singleton] at hch hu
    rintro rfl; subst hu; simp [lyonsExtendedPart] at hch
  | a :: b :: t, hch, u, hu => by
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hch
    rcases List.mem_cons.1 hu with rfl | hut
    · have h1 := hch.1; rintro rfl; simp [lyonsExtendedPart] at h1
    · have h2 := hch.2; rw [← List.cons_append] at h2
      exact ne_orchestra_of_isChain_append h2 u hut

/-- `lyonsExtendedPart` is locally transitive: if `lyonsExtendedPart x y`, then `y = .orchestra`
admits no intermediate step `z` (`l = []`), while `y ≠ .orchestra` confines any chain from `x` to
`y` inside the transitively closed subsystem `{u | u ≠ .orchestra}`. -/
theorem isLocallyTransitive_lyonsExtendedPart : IsLocallyTransitive lyonsExtendedPart := by
  rw [isLocallyTransitive_def]
  intro x y l hxy hch a ha b hb c hc hab hbc
  by_cases hy : y = .orchestra
  · subst hy
    have hxy' : x = .violinSection ∨ x = .violinist := by
      cases x <;> simp [lyonsExtendedPart] at hxy ⊢
    cases l with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ha hb hc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        cases hxy' <;> simp_all [lyonsExtendedPart]
    | cons z zs =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hch
      have hxz := lyonsExtendedRank_lt_of_part hch.1
      have hzy := lyonsExtendedRank_lt_of_transGen
        (transGen_of_isChain_cons_mem_lyonsExt hch.2 .orchestra
          (List.mem_append_right zs (by simp)))
      have hxr : lyonsExtendedRank x = 3 := by rcases hxy' with rfl | rfl <;> rfl
      have hor : lyonsExtendedRank .orchestra = 4 := rfl
      omega
  · have h_not_orch : c ≠ .orchestra := by
      rcases List.mem_append.1 hc with hcx | hcy
      · exact ne_orchestra_of_isChain_append hch c hcx
      · simp only [List.mem_singleton] at hcy
        exact hcy ▸ hy
    exact lyonsExtendedPart_trans_of_ne_orchestra h_not_orch hab hbc

/-- The orchestra-level subsystem of `LyonsExtendedEntity`. -/
def lyonsExtOrchestraLevel : Set LyonsExtendedEntity :=
  {.orchestra, .violinSection, .violinist}

/-- The non-orchestra subsystem of `LyonsExtendedEntity` (containing the full anatomical chain). -/
def lyonsExtNonOrchestraLevel : Set LyonsExtendedEntity :=
  {.violinSection, .violinist, .heart, .rightArm, .rightHand, .finger}

/-- The subsystem of `LyonsExtendedEntity` omitting `violinist`. -/
def lyonsExtNonViolinistLevel : Set LyonsExtendedEntity :=
  {.orchestra, .violinSection, .heart, .rightArm, .rightHand, .finger}

/-- `lyonsExtOrchestraLevel` is maximally transitively closed in `LyonsExtendedEntity`. -/
theorem maximal_isTransitivelyClosed_lyonsExtOrchestraLevel :
    Maximal (IsTransitivelyClosed lyonsExtendedPart) lyonsExtOrchestraLevel := by
  refine ⟨(isTransitivelyClosed_def _ _).2 ?_, fun D hD hsub u hu ↦ ?_⟩
  · intro x hx y hy z hz hxy hyz
    cases x <;> cases y <;> cases z <;>
      simp [lyonsExtOrchestraLevel, lyonsExtendedPart] at hx hy hz hxy hyz
  · rw [isTransitivelyClosed_def] at hD
    have hv : LyonsExtendedEntity.violinist ∈ D :=
      hsub (a := .violinist) (by simp [lyonsExtOrchestraLevel])
    have ho : LyonsExtendedEntity.orchestra ∈ D :=
      hsub (a := .orchestra) (by simp [lyonsExtOrchestraLevel])
    cases u with
    | orchestra | violinSection | violinist => simp [lyonsExtOrchestraLevel]
    | heart => exact (not_false (hD .heart hu .violinist hv .orchestra ho trivial trivial)).elim
    | rightArm =>
      exact (not_false (hD .rightArm hu .violinist hv .orchestra ho trivial trivial)).elim
    | rightHand =>
      exact (not_false (hD .rightHand hu .violinist hv .orchestra ho trivial trivial)).elim
    | finger => exact (not_false (hD .finger hu .violinist hv .orchestra ho trivial trivial)).elim

/-- `lyonsExtNonOrchestraLevel` is maximally transitively closed in `LyonsExtendedEntity`. -/
theorem maximal_isTransitivelyClosed_lyonsExtNonOrchestraLevel :
    Maximal (IsTransitivelyClosed lyonsExtendedPart) lyonsExtNonOrchestraLevel := by
  refine ⟨(isTransitivelyClosed_def _ _).2 ?_, fun D hD hsub u hu ↦ ?_⟩
  · intro x _ y _ z hz hxy hyz
    have hzc : z ≠ .orchestra := by
      intro h; subst h; simp [lyonsExtNonOrchestraLevel] at hz
    exact lyonsExtendedPart_trans_of_ne_orchestra hzc hxy hyz
  · rw [isTransitivelyClosed_def] at hD
    cases u with
    | orchestra =>
      exact (not_false (hD .rightArm (hsub (a := .rightArm) (by simp [lyonsExtNonOrchestraLevel]))
        .violinist (hsub (a := .violinist) (by simp [lyonsExtNonOrchestraLevel]))
        .orchestra hu trivial trivial)).elim
    | violinSection | violinist | heart | rightArm | rightHand | finger =>
      simp [lyonsExtNonOrchestraLevel]

/-- `lyonsExtNonViolinistLevel` is maximally transitively closed in `LyonsExtendedEntity`. -/
theorem maximal_isTransitivelyClosed_lyonsExtNonViolinistLevel :
    Maximal (IsTransitivelyClosed lyonsExtendedPart) lyonsExtNonViolinistLevel := by
  refine ⟨(isTransitivelyClosed_def _ _).2 ?_, fun D hD hsub u hu ↦ ?_⟩
  · intro x hx y hy z hz hxy hyz
    cases x <;> cases y <;> cases z <;>
      simp [lyonsExtNonViolinistLevel, lyonsExtendedPart] at hx hy hz hxy hyz ⊢
  · rw [isTransitivelyClosed_def] at hD
    cases u with
    | violinist =>
      exact (not_false (hD .rightArm (hsub (a := .rightArm) (by simp [lyonsExtNonViolinistLevel]))
        .violinist hu .orchestra (hsub (a := .orchestra) (by simp [lyonsExtNonViolinistLevel]))
        trivial trivial)).elim
    | orchestra | violinSection | heart | rightArm | rightHand | finger =>
      simp [lyonsExtNonViolinistLevel]

/-- Non-vacuous local transitivity on `LyonsExtendedEntity` (`main.tex:577`): `lyonsExtendedPart`
is acyclic, locally transitive, and fails global transitivity, while realizing the non-vacuous
length-3 chain `finger ⊏ rightHand ⊏ rightArm ⊏ violinist` with `finger ⊏ violinist`,
`finger ⊏ rightArm`, and `rightHand ⊏ violinist`. -/
theorem lyonsExtended_chain_trans :
    IsAcyclic lyonsExtendedPart ∧ IsLocallyTransitive lyonsExtendedPart ∧
      ¬ IsTrans LyonsExtendedEntity lyonsExtendedPart ∧
      lyonsExtendedPart .finger .violinist ∧
      List.IsChain lyonsExtendedPart [.finger, .rightHand, .rightArm, .violinist] ∧
      lyonsExtendedPart .finger .rightArm ∧
      lyonsExtendedPart .rightHand .violinist := by
  refine ⟨isAcyclic_lyonsExtendedPart, isLocallyTransitive_lyonsExtendedPart,
    not_isTrans_lyonsExtendedPart, trivial, ?_, trivial, trivial⟩
  simp [lyonsExtendedPart]

/-- Four-element orchestral chain from Section 6: a violinist in the first violin section (`x`),
the first violin section (`z₁`), the string section (`z₂`), and the orchestra (`y`). -/
inductive OrchestraSectionEntity : Type
  | firstViolinist
  | firstViolinSection
  | stringSection
  | orchestra
  deriving DecidableEq

instance instFintypeOrchestraSectionEntity : Fintype OrchestraSectionEntity :=
  Fintype.ofList [.firstViolinist, .firstViolinSection, .stringSection, .orchestra]
    (fun x ↦ by cases x <;> simp)

/-- Strict parthood along `firstViolinist ⊏ firstViolinSection ⊏ stringSection ⊏ orchestra`
together with its transitive closures (`firstViolinist ⊏ stringSection`,
`firstViolinist ⊏ orchestra`, `firstViolinSection ⊏ orchestra`). -/
def orchestraSectionPart : OrchestraSectionEntity → OrchestraSectionEntity → Prop
  | .firstViolinist, .firstViolinSection => True
  | .firstViolinSection, .stringSection => True
  | .stringSection, .orchestra => True
  | .firstViolinist, .stringSection => True
  | .firstViolinist, .orchestra => True
  | .firstViolinSection, .orchestra => True
  | _, _ => False

private def orchestraSectionRank : OrchestraSectionEntity → ℕ
  | .firstViolinist => 0
  | .firstViolinSection => 1
  | .stringSection => 2
  | .orchestra => 3

private lemma orchestraSectionRank_lt_of_part {x y : OrchestraSectionEntity}
    (h : orchestraSectionPart x y) :
    orchestraSectionRank x < orchestraSectionRank y := by
  cases x <;> cases y <;> simp [orchestraSectionPart, orchestraSectionRank] at h ⊢

/-- `orchestraSectionPart` is acyclic. -/
theorem isAcyclic_orchestraSectionPart : IsAcyclic orchestraSectionPart := by
  rw [isAcyclic_def]
  intro x hxx
  have hlt : ∀ {a b : OrchestraSectionEntity}, Relation.TransGen orchestraSectionPart a b →
      orchestraSectionRank a < orchestraSectionRank b := by
    intro a b hab
    induction hab with
    | single h => exact orchestraSectionRank_lt_of_part h
    | tail _ hbc ih => exact lt_trans ih (orchestraSectionRank_lt_of_part hbc)
  exact Nat.lt_irrefl (orchestraSectionRank x) (hlt hxx)

/-- `orchestraSectionPart` is transitive. -/
theorem isTrans_orchestraSectionPart : IsTrans OrchestraSectionEntity orchestraSectionPart :=
  ⟨fun x y z hxy hyz ↦ by
    cases x <;> cases y <;> cases z <;> simp [orchestraSectionPart] at hxy hyz ⊢⟩

/-- `orchestraSectionPart` is locally transitive. -/
theorem isLocallyTransitive_orchestraSectionPart : IsLocallyTransitive orchestraSectionPart :=
  isLocallyTransitive_of_isTrans isTrans_orchestraSectionPart

/-- Transitivity holds along the full path
`firstViolinist ⊏ firstViolinSection ⊏ stringSection ⊏ orchestra`. -/
theorem orchestraSection_chain_trans :
    orchestraSectionPart .firstViolinist .orchestra ∧
      List.IsChain orchestraSectionPart
        [.firstViolinist, .firstViolinSection, .stringSection, .orchestra] ∧
      orchestraSectionPart .firstViolinist .stringSection ∧
      orchestraSectionPart .firstViolinSection .orchestra := by
  refine ⟨trivial, ?_, trivial, trivial⟩
  simp [orchestraSectionPart]

end LyonsExtendedAndOrchestraChains

end Papers.arxiv_2412_06663
