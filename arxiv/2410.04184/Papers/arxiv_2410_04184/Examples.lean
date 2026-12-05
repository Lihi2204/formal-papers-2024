module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Carr, Nicholas Leisegang, Thomas
   Meyer, Sebastian Rudolph, "Non-monotonic Extensions to Formal Concept Analysis via Object
   Preferences", arXiv:2410.04184, https://arxiv.org/abs/2410.04184. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04184.TypicalConcepts

/-!
# Examples, Figures, Counterexamples, and Non-vacuity Witnesses

This module formalizes all concrete examples and lattice diagrams in *Non-monotonic Extensions to
Formal Concept Analysis via Object Preferences* (`arXiv:2410.04184`), together with concrete
finite non-degenerate non-vacuity witnesses for the main theorems:

## Main definitions and results

* **Example 1** (`Example-running`, `fig:example-formal-context`, `main.tex:106-124`, `149-150`,
  `222`, `299`, `384`, `555`):
  - `animalContext` on `Animal` and `AnimalAttr`, verifying the two derived concepts
    (`animalContext_concept_duck_penguin`, `animalContext_concept_antarctic`) and failure of
    classical `{bird} → {flies}` (`animalContext_not_respectsImp_bird_flies`).
  - `animalExtContextRobin` (`robin ⪯ penguin`, `main.tex:299`), verifying the paper's exact
    non-monotonicity proof for Theorem 1 (`animalExtContextRobin_not_monotone`).
  - `animalExtContext` (`duck, robin ⪯ penguin`, `main.tex:384` and Figure 2 `fig:example_lattice`,
    `main.tex:555`), verifying the typical bird concept (`animalExtContext_typicalConcept_bird`),
    valid partial order (`animalExtContext_isValidOrder`), failure of Rational Monotonicity on
    the running example (`animalExtContext_not_rationalMonotonicity`), and failure of join
    closure and absence of a `⊤` typical concept under a valid partial order
    (`animalExtContext_not_supClosed`, `animalExtContext_top_notMem_typicalConcepts`).
  - `animalExtContextModular` (`orca, duck, robin ⪯ penguin`), serving as a concrete
    non-degenerate joint witness satisfying both `IsModular` (repaired Theorem 2) and
    `IsValidOrder` (Theorem 4).
* **Example 2** (`example: nixon diamon variation`, `main.tex:319-337`): `mythExtContext`,
  verifying `¬({hero} → {demigod})`, `{hero} ⇝ {demigod}`, and `IsModular`.
* **Figure 1a** (`fig:lattice1`, `main.tex:408-439`, `478-489`): `fig1aExtContext`, proving that
  typical concepts are not closed under meets in general (`fig1aExtContext_not_infClosed`,
  `exists_typicalConcepts_not_infClosed`).
* **Figure 1b** (`fig:lattice2`, `main.tex:441-472`, `489-504`, `574`): `fig1bExtContext`,
  proving failure of join closure (`fig1bExtContext_not_supClosed`), `⊤ ∉ 𝔗`
  (`fig1bExtContext_top_notMem_typicalConcepts`), absence of a common upper bound
  (`fig1bExtContext_no_upperBound`), and that `fig1bExtContext` itself is not a valid partial
  order (`fig1bExtContext_not_isValidOrder`), while `exists_isValidOrder_not_supClosed_and_no_top`
  confirms the underlying valid-order claim via Figure 2 (`animalExtContext`).
-/

public section

namespace Papers.arxiv_2410_04184

/-! ### Example 1: Animal Species Formal Context (`Example-running`) -/

/-- The four animal objects of Example 1 (`Example-running`, `main.tex:112-118`). -/
inductive Animal where
  /-- Orca. -/
  | orca
  /-- Duck. -/
  | duck
  /-- Robin. -/
  | robin
  /-- Penguin. -/
  | penguin
  deriving DecidableEq

/-- The five animal attributes of Example 1 (`Example-running`, `main.tex:112-118`). -/
inductive AnimalAttr where
  /-- Found in the northern hemisphere. -/
  | northern
  /-- Found in the southern hemisphere. -/
  | southern
  /-- Capable of flight. -/
  | flies
  /-- Found in the antarctic. -/
  | antarctic
  /-- Is a bird. -/
  | bird
  deriving DecidableEq

instance instNonemptyAnimal : Nonempty Animal := ⟨.orca⟩

instance instNonemptyAnimalAttr : Nonempty AnimalAttr := ⟨.northern⟩

instance instFiniteAnimal : Finite Animal :=
  Finite.of_equiv (Fin 4)
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => .orca
        | ⟨1, _⟩ => .duck
        | ⟨2, _⟩ => .robin
        | ⟨3, _⟩ => .penguin
      invFun := fun a ↦ match a with
        | .orca => 0
        | .duck => 1
        | .robin => 2
        | .penguin => 3
      left_inv := fun ⟨i, hi⟩ ↦ by
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      right_inv := fun a ↦ by cases a <;> rfl }

instance instFiniteAnimalAttr : Finite AnimalAttr :=
  Finite.of_equiv (Fin 5)
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => .northern
        | ⟨1, _⟩ => .southern
        | ⟨2, _⟩ => .flies
        | ⟨3, _⟩ => .antarctic
        | ⟨4, _⟩ => .bird
      invFun := fun m ↦ match m with
        | .northern => 0
        | .southern => 1
        | .flies => 2
        | .antarctic => 3
        | .bird => 4
      left_inv := fun ⟨i, hi⟩ ↦ by
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      right_inv := fun m ↦ by cases m <;> rfl }

/-- Decidable incidence table of Example 1 (`fig:example-formal-context`, `main.tex:112-118`). -/
private def animalRel : Animal → AnimalAttr → Bool
  | .orca, .northern | .orca, .southern | .orca, .antarctic => true
  | .duck, .northern | .duck, .southern | .duck, .flies | .duck, .bird => true
  | .robin, .northern | .robin, .southern | .robin, .flies | .robin, .bird => true
  | .penguin, .southern | .penguin, .antarctic | .penguin, .bird => true
  | _, _ => false

/-- The formal context of Example 1 (`Example-running`, `main.tex:106-124`). -/
def animalContext : FormalContext Animal AnimalAttr where
  incidence g m := animalRel g m = true

/-- First example concept computation (`main.tex:149`):
`({duck, penguin}'', {duck, penguin}') = ({duck, robin, penguin}, {southern, bird})`. -/
theorem animalContext_concept_duck_penguin :
    (Concept.ofObjects animalContext.incidence {.duck, .penguin}).extent =
        {.duck, .robin, .penguin} ∧
    (Concept.ofObjects animalContext.incidence {.duck, .penguin}).intent =
        {.southern, .bird} := by
  have hIntent : animalContext.objDeriv {.duck, .penguin} = {.southern, .bird} := by
    ext m
    simp only [animalContext.mem_objDeriv_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    cases m
    · constructor
      · intro h; exact Bool.noConfusion (h (Or.inr rfl))
      · rintro (h | h) <;> exact absurd h (by decide)
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ g hg ↦ by rcases hg with rfl | rfl <;> rfl⟩
    · constructor
      · intro h; exact Bool.noConfusion (h (Or.inr rfl))
      · rintro (h | h) <;> exact absurd h (by decide)
    · constructor
      · intro h; exact Bool.noConfusion (h (Or.inl rfl))
      · rintro (h | h) <;> exact absurd h (by decide)
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ g hg ↦ by rcases hg with rfl | rfl <;> rfl⟩
  refine ⟨?_, hIntent⟩
  change animalContext.attrDeriv (animalContext.objDeriv {.duck, .penguin}) = _
  rw [hIntent]
  ext g
  simp only [animalContext.mem_attrDeriv_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  cases g
  · constructor
    · intro h; exact Bool.noConfusion (h (Or.inr rfl))
    · rintro (h | h | h) <;> exact absurd h (by decide)
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ m hm ↦ by rcases hm with rfl | rfl <;> rfl⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ m hm ↦ by rcases hm with rfl | rfl <;> rfl⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ m hm ↦ by rcases hm with rfl | rfl <;> rfl⟩

/-- Second example concept computation (`main.tex:150`):
`({antarctic}', {antarctic}'') = ({penguin, orca}, {southern, antarctic})`. -/
theorem animalContext_concept_antarctic :
    (Concept.ofAttributes animalContext.incidence {.antarctic}).extent = {.penguin, .orca} ∧
    (Concept.ofAttributes animalContext.incidence {.antarctic}).intent =
        {.southern, .antarctic} := by
  have hExtent : animalContext.attrDeriv {.antarctic} = {.penguin, .orca} := by
    ext g
    simp only [animalContext.mem_attrDeriv_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    cases g
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ m hm ↦ hm ▸ rfl⟩
    · constructor
      · intro h; exact Bool.noConfusion (h rfl)
      · rintro (h | h) <;> exact absurd h (by decide)
    · constructor
      · intro h; exact Bool.noConfusion (h rfl)
      · rintro (h | h) <;> exact absurd h (by decide)
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ m hm ↦ hm ▸ rfl⟩
  refine ⟨hExtent, ?_⟩
  change animalContext.objDeriv (animalContext.attrDeriv {.antarctic}) = _
  rw [hExtent]
  ext m
  simp only [animalContext.mem_objDeriv_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  cases m
  · constructor
    · intro h; exact Bool.noConfusion (h (Or.inl rfl))
    · rintro (h | h) <;> exact absurd h (by decide)
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ g hg ↦ by rcases hg with rfl | rfl <;> rfl⟩
  · constructor
    · intro h; exact Bool.noConfusion (h (Or.inl rfl))
    · rintro (h | h) <;> exact absurd h (by decide)
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ g hg ↦ by rcases hg with rfl | rfl <;> rfl⟩
  · constructor
    · intro h; exact Bool.noConfusion (h (Or.inr rfl))
    · rintro (h | h) <;> exact absurd h (by decide)

/-- Failure of the classical implication `{bird} → {flies}` in Example 1 (`main.tex:87, 222`). -/
theorem animalContext_not_respectsImp_bird_flies :
    ¬ animalContext.RespectsImp {.bird} {.flies} := by
  rw [animalContext.respectsImp_iff_attrDeriv_subset]
  intro hSub
  have hPeng : Animal.penguin ∈ animalContext.attrDeriv {.bird} := fun m hm ↦ by
    simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl
  exact Bool.noConfusion (hSub hPeng rfl)

/-- Example 1 extended with the partial order `robin ⪯ penguin` (Theorem 1 proof,
`main.tex:299`). -/
def animalExtContextRobin : ExtendedFormalContext Animal AnimalAttr where
  toFormalContext := animalContext
  order :=
    { le := fun x y ↦ x = y ∨ (x = .robin ∧ y = .penguin)
      lt := fun x y ↦ x = .robin ∧ y = .penguin
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun x y z hxy hyz ↦ by
        rcases hxy with rfl | ⟨rfl, rfl⟩
        · exact hyz
        · rcases hyz with rfl | ⟨h, _⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd h (by decide)
      le_antisymm := fun x y hxy hyx ↦ by
        rcases hxy with rfl | ⟨rfl, rfl⟩
        · rfl
        · rcases hyx with h | ⟨h, _⟩ <;> exact absurd h (by decide)
      lt_iff_le_not_ge := fun x y ↦ by
        constructor
        · rintro ⟨rfl, rfl⟩
          refine ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
          rintro (h | ⟨h, _⟩) <;> exact absurd h (by decide)
        · rintro ⟨rfl | h, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact h }

/-- Verification of `({bird}̲')' = {bird, flies, southern, northern}` in `animalExtContextRobin`
(`main.tex:299`). -/
theorem animalExtContextRobin_minReturn_bird :
    animalExtContextRobin.minReturn {.bird} = {.bird, .flies, .southern, .northern} := by
  have hMin : animalExtContextRobin.minDeriv {.bird} = {.duck, .robin} := by
    ext g
    rw [animalExtContextRobin.mem_minDeriv_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    cases g
    · constructor
      · intro ⟨h, _⟩; exact Bool.noConfusion (h rfl)
      · rintro (h | h) <;> exact absurd h (by decide)
    · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨fun m hm ↦ ?_, fun h _ hlt ↦ ?_⟩⟩
      · simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl
      · exact absurd hlt.2 (by decide)
    · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨fun m hm ↦ ?_, fun h _ hlt ↦ ?_⟩⟩
      · simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl
      · exact absurd hlt.2 (by decide)
    · constructor
      · intro ⟨_, hMin⟩
        have hRob : Animal.robin ∈ animalExtContextRobin.attrDeriv {.bird} := fun m hm ↦ by
          simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl
        exact absurd ⟨rfl, rfl⟩ (hMin .robin hRob)
      · rintro (h | h) <;> exact absurd h (by decide)
  ext m
  rw [animalExtContextRobin.mem_minReturn_iff, hMin]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  cases m
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr rfl)), fun _ g hg ↦ by rcases hg with rfl | rfl <;> rfl⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)), fun _ g hg ↦ by rcases hg with rfl | rfl <;> rfl⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ g hg ↦ by rcases hg with rfl | rfl <;> rfl⟩
  · constructor
    · intro h; exact Bool.noConfusion (h .duck (Or.inl rfl))
    · rintro (h | h | h | h) <;> exact absurd h (by decide)
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ g hg ↦ by rcases hg with rfl | rfl <;> rfl⟩

/-- Verification of `({bird, antarctic}̲')' = {bird, antarctic, southern}` in
`animalExtContextRobin` (`main.tex:299`). -/
theorem animalExtContextRobin_minReturn_bird_antarctic :
    animalExtContextRobin.minReturn {.bird, .antarctic} = {.bird, .antarctic, .southern} := by
  have hMin : animalExtContextRobin.minDeriv {.bird, .antarctic} = {.penguin} := by
    ext g
    rw [animalExtContextRobin.mem_minDeriv_iff]
    simp only [Set.mem_singleton_iff]
    cases g
    · constructor
      · intro ⟨h, _⟩; exact Bool.noConfusion (h (Or.inl rfl))
      · intro h; exact absurd h (by decide)
    · constructor
      · intro ⟨h, _⟩; exact Bool.noConfusion (h (Or.inr rfl))
      · intro h; exact absurd h (by decide)
    · constructor
      · intro ⟨h, _⟩; exact Bool.noConfusion (h (Or.inr rfl))
      · intro h; exact absurd h (by decide)
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨fun m hm ↦ ?_, fun h hh hlt ↦ ?_⟩⟩
      · rcases hm with rfl | rfl <;> rfl
      · have hr : h = .robin := hlt.1
        subst hr
        exact Bool.noConfusion (hh (Or.inr rfl))
  ext m
  rw [animalExtContextRobin.mem_minReturn_iff, hMin]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  cases m
  · constructor
    · intro h; exact Bool.noConfusion (h .penguin rfl)
    · rintro (h | h | h) <;> exact absurd h (by decide)
  · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ g hg ↦ hg ▸ rfl⟩
  · constructor
    · intro h; exact Bool.noConfusion (h .penguin rfl)
    · rintro (h | h | h) <;> exact absurd h (by decide)
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ g hg ↦ hg ▸ rfl⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ g hg ↦ hg ▸ rfl⟩

/-- Non-monotonicity of the minimised-return operator on the paper's exact Example 1 witness
(`main.tex:299`). -/
theorem animalExtContextRobin_not_monotone :
    ({AnimalAttr.bird} : Set AnimalAttr) ⊆ {.bird, .antarctic} ∧
    ¬ animalExtContextRobin.minReturn {.bird} ⊆
        animalExtContextRobin.minReturn {.bird, .antarctic} := by
  refine ⟨Set.singleton_subset_iff.2 (Or.inl rfl), ?_⟩
  rw [animalExtContextRobin_minReturn_bird, animalExtContextRobin_minReturn_bird_antarctic]
  intro hSub
  have hFlies : AnimalAttr.flies ∈ ({AnimalAttr.bird, .antarctic, .southern} : Set AnimalAttr) :=
    hSub (Or.inr (Or.inl rfl))
  rcases hFlies with h | h | h <;> exact absurd h (by decide)

/-- Example 1 extended with the preference order `duck ⪯ penguin` and `robin ⪯ penguin`
(`main.tex:384` and Figure 2 `fig:example_lattice`, `main.tex:555`). -/
def animalExtContext : ExtendedFormalContext Animal AnimalAttr where
  toFormalContext := animalContext
  order :=
    { le := fun x y ↦ x = y ∨ ((x = .duck ∨ x = .robin) ∧ y = .penguin)
      lt := fun x y ↦ (x = .duck ∨ x = .robin) ∧ y = .penguin
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun x y z hxy hyz ↦ by
        rcases hxy with rfl | ⟨hx, rfl⟩
        · exact hyz
        · rcases hyz with rfl | ⟨hy, _⟩
          · exact Or.inr ⟨hx, rfl⟩
          · rcases hy with h | h <;> exact absurd h (by decide)
      le_antisymm := fun x y hxy hyx ↦ by
        rcases hxy with rfl | ⟨hx, rfl⟩
        · rfl
        · rcases hyx with rfl | ⟨hy, _⟩
          · rcases hx with h | h <;> exact absurd h (by decide)
          · rcases hy with h | h <;> exact absurd h (by decide)
      lt_iff_le_not_ge := fun x y ↦ by
        constructor
        · rintro ⟨hx, rfl⟩
          refine ⟨Or.inr ⟨hx, rfl⟩, ?_⟩
          rintro (rfl | ⟨hy, _⟩)
          · rcases hx with h | h <;> exact absurd h (by decide)
          · rcases hy with h | h <;> exact absurd h (by decide)
        · rintro ⟨rfl | h, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact h }

/-- Verification of the typical bird concept (`main.tex:384`):
`typicalConceptOf {bird} = ({duck, robin}, {northern, southern, flies, bird})`. -/
theorem animalExtContext_typicalConcept_bird :
    (animalExtContext.typicalConceptOf {.bird}).extent = {.duck, .robin} ∧
    (animalExtContext.typicalConceptOf {.bird}).intent =
        {.northern, .southern, .flies, .bird} := by
  have hMin : animalExtContext.minDeriv {.bird} = {.duck, .robin} := by
    ext g
    rw [animalExtContext.mem_minDeriv_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    cases g
    · constructor
      · intro ⟨h, _⟩; exact Bool.noConfusion (h rfl)
      · rintro (h | h) <;> exact absurd h (by decide)
    · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨fun m hm ↦ ?_, fun _ _ hlt ↦ ?_⟩⟩
      · simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl
      · exact absurd hlt.2 (by decide)
    · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨fun m hm ↦ ?_, fun _ _ hlt ↦ ?_⟩⟩
      · simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl
      · exact absurd hlt.2 (by decide)
    · constructor
      · intro ⟨_, hMin⟩
        have hDuck : Animal.duck ∈ animalExtContext.attrDeriv {.bird} := fun m hm ↦ by
          simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl
        exact absurd ⟨Or.inl rfl, rfl⟩ (hMin .duck hDuck)
      · rintro (h | h) <;> exact absurd h (by decide)
  have hRet : animalExtContext.minReturn {.bird} = {.northern, .southern, .flies, .bird} := by
    ext m
    rw [animalExtContext.mem_minReturn_iff, hMin]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    cases m
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ g hg ↦ by rcases hg with rfl | rfl <;> rfl⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ g hg ↦ by rcases hg with rfl | rfl <;> rfl⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)), fun _ g hg ↦ by rcases hg with rfl | rfl <;> rfl⟩
    · constructor
      · intro h; exact Bool.noConfusion (h .duck (Or.inl rfl))
      · rintro (h | h | h | h) <;> exact absurd h (by decide)
    · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr rfl)), fun _ g hg ↦ by rcases hg with rfl | rfl <;> rfl⟩
  refine ⟨?_, ?_⟩
  · rw [animalExtContext.extent_typicalConceptOf, hRet]
    ext g
    simp only [animalExtContext.toFormalContext.mem_attrDeriv_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    cases g
    · constructor
      · intro h; exact Bool.noConfusion (h (Or.inr (Or.inr (Or.inl rfl))))
      · rintro (h | h) <;> exact absurd h (by decide)
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ m hm ↦ by rcases hm with rfl | rfl | rfl | rfl <;> rfl⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ m hm ↦ by rcases hm with rfl | rfl | rfl | rfl <;> rfl⟩
    · constructor
      · intro h; exact Bool.noConfusion (h (Or.inl rfl))
      · rintro (h | h) <;> exact absurd h (by decide)
  · rw [animalExtContext.intent_typicalConceptOf, hRet]

/-- Non-monotonic conditional `{bird} ⇝ {flies}` holds in Example 1 (`main.tex:87, 384`). -/
theorem animalExtContext_respectsNonMonCond_bird_flies :
    animalExtContext.RespectsNonMonCond {.bird} {.flies} := by
  rw [animalExtContext.respectsNonMonCond_iff_subset_minReturn,
    ← animalExtContext.intent_typicalConceptOf, animalExtContext_typicalConcept_bird.2]
  intro m hm
  simp only [Set.mem_singleton_iff] at hm
  exact hm ▸ Or.inr (Or.inr (Or.inl rfl))

/-- Figure 2 (`fig:example_lattice`, `main.tex:555`) satisfies the valid partial order condition
(Definition 15, `def:valid-order`). -/
theorem animalExtContext_isValidOrder : animalExtContext.IsValidOrder := by
  rw [animalExtContext.isValidOrder_iff]
  intro A
  apply Set.Subset.antisymm (subset_lowerPolar_upperPolar _ _)
  intro g hg
  cases g
  · refine animalExtContext.mem_minDeriv_iff.2
      ⟨lowerPolar_anti _ (animalExtContext.minReturn_extensive A) hg, fun _ _ hlt ↦
        absurd hlt.2 (by decide)⟩
  · refine animalExtContext.mem_minDeriv_iff.2
      ⟨lowerPolar_anti _ (animalExtContext.minReturn_extensive A) hg, fun _ _ hlt ↦
        absurd hlt.2 (by decide)⟩
  · refine animalExtContext.mem_minDeriv_iff.2
      ⟨lowerPolar_anti _ (animalExtContext.minReturn_extensive A) hg, fun _ _ hlt ↦
        absurd hlt.2 (by decide)⟩
  · by_cases hp : Animal.penguin ∈ animalExtContext.minDeriv A
    · exact hp
    · exfalso
      have hNorth : AnimalAttr.northern ∈ animalExtContext.minReturn A := by
        intro u hu
        cases u
        · rfl
        · rfl
        · rfl
        · exact absurd hu hp
      exact Bool.noConfusion (hg hNorth)

/-- The paper's own running example (`animalExtContext`, Figure 2) also refutes unguarded
Rational Monotonicity: `{southern} ⇝ {northern}` and `¬({southern} ⇝ ¬{antarctic})`, yet
`¬({southern, antarctic} ⇝ {northern})`. -/
theorem animalExtContext_not_rationalMonotonicity :
    animalExtContext.RespectsNonMonCond {.southern} {.northern} ∧
    ¬ animalExtContext.RespectsNegNonMonCond {.southern} {.antarctic} ∧
    ¬ animalExtContext.RespectsNonMonCond ({.southern} ∪ {.antarctic}) {.northern} := by
  have hSouthAll : ∀ g : Animal, g ∈ animalExtContext.attrDeriv {.southern} := by
    intro g m hm
    simp only [Set.mem_singleton_iff] at hm
    subst hm
    cases g <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [animalExtContext.respectsNonMonCond_iff_minDeriv_subset]
    intro g hg m hm
    simp only [Set.mem_singleton_iff] at hm
    subst hm
    cases g
    · rfl
    · rfl
    · rfl
    · exact absurd ⟨Or.inl rfl, rfl⟩
        ((animalExtContext.mem_minDeriv_iff.1 hg).2 .duck (hSouthAll _))
  · rw [animalExtContext.respectsNegNonMonCond_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    push Not
    refine ⟨.orca, animalExtContext.mem_minDeriv_iff.2 ⟨hSouthAll .orca, fun _ _ hlt ↦
      absurd hlt.2 (by decide)⟩, fun m hm ↦ ?_⟩
    simp only [Set.mem_singleton_iff] at hm
    exact hm ▸ rfl
  · rw [animalExtContext.respectsNonMonCond_iff_minDeriv_subset]
    intro hSub
    have hPengMin : Animal.penguin ∈ animalExtContext.minDeriv ({.southern} ∪ {.antarctic}) := by
      refine animalExtContext.mem_minDeriv_iff.2 ⟨fun m hm ↦ ?_, fun h hh hlt ↦ ?_⟩
      · rcases hm with rfl | rfl <;> rfl
      · rcases hlt.1 with rfl | rfl <;> exact Bool.noConfusion (hh (Or.inr rfl))
    exact Bool.noConfusion (hSub hPengMin rfl)

/-- Even under a valid partial order (`animalExtContext`, Figure 2), the top concept `⊤` is not
typical (`main.tex:574`). -/
theorem animalExtContext_top_notMem_typicalConcepts :
    (⊤ : animalExtContext.FormalConcept) ∉ animalExtContext.typicalConcepts := by
  rw [animalExtContext.mem_typicalConcepts_iff_minDeriv_eq_extent animalExtContext_isValidOrder]
  intro hEq
  have hPengTop : Animal.penguin ∈ (⊤ : animalExtContext.FormalConcept).extent := trivial
  rw [← hEq] at hPengTop
  have hDuckTop :
      Animal.duck ∈ animalExtContext.attrDeriv (⊤ : animalExtContext.FormalConcept).intent := by
    rw [animalExtContext.toFormalContext.attrDeriv_intent]; trivial
  exact (animalExtContext.mem_minDeriv_iff.1 hPengTop).2 .duck hDuckTop ⟨Or.inl rfl, rfl⟩

/-- Even under a valid partial order (`animalExtContext`, Figure 2), `𝔗(𝕂^⪯)` is not closed under
joins (`SupClosed`): the join of the typical concepts of `{antarctic}` and `{northern}` is `⊤`,
which is not typical (`main.tex:574`). -/
theorem animalExtContext_not_supClosed : ¬ SupClosed animalExtContext.typicalConcepts := by
  intro hSup
  let c₁ := animalExtContext.typicalConceptOf {.antarctic}
  let c₂ := animalExtContext.typicalConceptOf {.northern}
  have hc₁ : c₁ ∈ animalExtContext.typicalConcepts :=
    animalExtContext.mem_typicalConcepts_iff.2 ⟨{.antarctic}, rfl⟩
  have hc₂ : c₂ ∈ animalExtContext.typicalConcepts :=
    animalExtContext.mem_typicalConcepts_iff.2 ⟨{.northern}, rfl⟩
  have hJoinTop : c₁ ⊔ c₂ = ⊤ := by
    apply Concept.ext
    ext g
    simp only [Concept.extent_top, Set.mem_univ, iff_true]
    have hSub : c₁.extent ∪ c₂.extent ⊆ (c₁ ⊔ c₂).extent :=
      Set.union_subset (Concept.extent_subset_extent_iff.2 le_sup_left)
        (Concept.extent_subset_extent_iff.2 le_sup_right)
    apply hSub
    rw [animalExtContext.extent_typicalConceptOf_of_isValidOrder animalExtContext_isValidOrder,
      animalExtContext.extent_typicalConceptOf_of_isValidOrder animalExtContext_isValidOrder]
    cases g
    · exact Or.inl (animalExtContext.mem_minDeriv_iff.2 ⟨fun m hm ↦ by
        simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl, fun _ _ hlt ↦
        absurd hlt.2 (by decide)⟩)
    · exact Or.inr (animalExtContext.mem_minDeriv_iff.2 ⟨fun m hm ↦ by
        simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl, fun _ _ hlt ↦
        absurd hlt.2 (by decide)⟩)
    · exact Or.inr (animalExtContext.mem_minDeriv_iff.2 ⟨fun m hm ↦ by
        simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl, fun _ _ hlt ↦
        absurd hlt.2 (by decide)⟩)
    · refine Or.inl (animalExtContext.mem_minDeriv_iff.2 ⟨fun m hm ↦ by
        simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl, fun h hh hlt ↦ ?_⟩)
      rcases hlt.1 with rfl | rfl <;> exact Bool.noConfusion (hh rfl)
  exact animalExtContext_top_notMem_typicalConcepts (hJoinTop ▸ hSup hc₁ hc₂)

/-- **Joint non-degenerate non-vacuity witness** for both repaired Theorem 2 (`IsModular`) and
Theorem 4 (`IsValidOrder`): Example 1 equipped with the two-rank modular partial order
`orca, duck, robin ⪯ penguin`. -/
def animalExtContextModular : ExtendedFormalContext Animal AnimalAttr where
  toFormalContext := animalContext
  order :=
    { le := fun x y ↦ x = y ∨ (x ≠ .penguin ∧ y = .penguin)
      lt := fun x y ↦ x ≠ .penguin ∧ y = .penguin
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun x y z hxy hyz ↦ by
        rcases hxy with rfl | ⟨hx, rfl⟩
        · exact hyz
        · rcases hyz with rfl | ⟨hy, _⟩
          · exact Or.inr ⟨hx, rfl⟩
          · exact absurd rfl hy
      le_antisymm := fun x y hxy hyx ↦ by
        rcases hxy with rfl | ⟨hx, rfl⟩
        · rfl
        · rcases hyx with rfl | ⟨hy, _⟩
          · exact absurd rfl hx
          · exact absurd rfl hy
      lt_iff_le_not_ge := fun x y ↦ by
        constructor
        · rintro ⟨hx, rfl⟩
          refine ⟨Or.inr ⟨hx, rfl⟩, ?_⟩
          rintro (rfl | ⟨hy, _⟩)
          · exact absurd rfl hx
          · exact absurd rfl hy
        · rintro ⟨rfl | h, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact h }

/-- Joint non-vacuity verification: `animalExtContextModular` is simultaneously finite, nonempty,
non-total, non-monotonic, modular (satisfying all seven postulates of repaired Theorem 2), and
valid (satisfying Theorem 4's meet-subsemilattice closure). -/
theorem animalExtContextModular_joint_witness :
    animalExtContextModular.IsModular ∧
    animalExtContextModular.IsValidOrder ∧
    (¬ animalExtContextModular.order.le .duck .orca ∧
      ¬ animalExtContextModular.order.le .orca .duck) ∧
    animalExtContextModular.RespectsNonMonCond {.bird} {.flies} ∧
    ¬ animalExtContextModular.RespectsImp {.bird} {.flies} ∧
    ExtendedFormalContext.IsRationalAttrConsequenceStar
      animalExtContextModular.toFormalContext
      animalExtContextModular.RespectsNonMonCond
      animalExtContextModular.RespectsNegNonMonCond ∧
    InfClosed animalExtContextModular.typicalConcepts := by
  have hMod : animalExtContextModular.IsModular := by
    rw [animalExtContextModular.isModular_iff]
    intro x y z ⟨hx, hy⟩
    by_cases hz : z = .penguin
    · exact Or.inl ⟨hx, hz⟩
    · exact Or.inr ⟨hz, hy⟩
  have hValid : animalExtContextModular.IsValidOrder := by
    rw [animalExtContextModular.isValidOrder_iff]
    intro A
    apply Set.Subset.antisymm (subset_lowerPolar_upperPolar _ _)
    intro g hg
    cases g
    · refine animalExtContextModular.mem_minDeriv_iff.2
        ⟨lowerPolar_anti _ (animalExtContextModular.minReturn_extensive A) hg, fun _ _ hlt ↦
          absurd hlt.2 (by decide)⟩
    · refine animalExtContextModular.mem_minDeriv_iff.2
        ⟨lowerPolar_anti _ (animalExtContextModular.minReturn_extensive A) hg, fun _ _ hlt ↦
          absurd hlt.2 (by decide)⟩
    · refine animalExtContextModular.mem_minDeriv_iff.2
        ⟨lowerPolar_anti _ (animalExtContextModular.minReturn_extensive A) hg, fun _ _ hlt ↦
          absurd hlt.2 (by decide)⟩
    · by_cases hp : Animal.penguin ∈ animalExtContextModular.minDeriv A
      · exact hp
      · exfalso
        have hNorth : AnimalAttr.northern ∈ animalExtContextModular.minReturn A := by
          intro u hu
          cases u
          · rfl
          · rfl
          · rfl
          · exact absurd hu hp
        exact Bool.noConfusion (hg hNorth)
  have hNonTotal : ¬ animalExtContextModular.order.le .duck .orca ∧
      ¬ animalExtContextModular.order.le .orca .duck := by
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨_, h⟩) <;> exact absurd h (by decide)
    · rintro (h | ⟨_, h⟩) <;> exact absurd h (by decide)
  have hBirdFlies : animalExtContextModular.RespectsNonMonCond {.bird} {.flies} := by
    rw [animalExtContextModular.respectsNonMonCond_iff_minDeriv_subset]
    intro g hg m hm
    simp only [Set.mem_singleton_iff] at hm
    subst hm
    have hgBird : animalExtContextModular.incidence g .bird :=
      (animalExtContextModular.mem_minDeriv_iff.1 hg).1 rfl
    cases g
    · exact Bool.noConfusion hgBird
    · rfl
    · rfl
    · have hDuck : Animal.duck ∈ animalExtContextModular.attrDeriv {.bird} := fun a ha ↦ by
        simp only [Set.mem_singleton_iff] at ha; exact ha ▸ rfl
      exact absurd ⟨by decide, rfl⟩
        ((animalExtContextModular.mem_minDeriv_iff.1 hg).2 .duck hDuck)
  exact ⟨hMod, hValid, hNonTotal, hBirdFlies, animalContext_not_respectsImp_bird_flies,
    animalExtContextModular.respectsNonMonCond_isRationalStar_of_isModular hMod,
    animalExtContextModular.infClosed_typicalConcepts_of_isValidOrder hValid⟩

/-! ### Example 2: Greek Mythology Extended Context (`example: nixon diamon variation`) -/

/-- The three mythological figures of Example 2 (`main.tex:319-337`). -/
inductive MythFigure where
  /-- Jason. -/
  | jason
  /-- Achilles. -/
  | achilles
  /-- Minos. -/
  | minos
  deriving DecidableEq

/-- The three attributes of Example 2 (`main.tex:319-337`). -/
inductive MythAttr where
  /-- Warrior. -/
  | warrior
  /-- Demigod. -/
  | demigod
  /-- Hero. -/
  | hero
  deriving DecidableEq

instance instNonemptyMythFigure : Nonempty MythFigure := ⟨.achilles⟩

instance instNonemptyMythAttr : Nonempty MythAttr := ⟨.warrior⟩

instance instFiniteMythFigure : Finite MythFigure :=
  Finite.of_equiv (Fin 3)
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => .jason
        | ⟨1, _⟩ => .achilles
        | ⟨2, _⟩ => .minos
      invFun := fun x ↦ match x with
        | .jason => 0
        | .achilles => 1
        | .minos => 2
      left_inv := fun ⟨i, hi⟩ ↦ by match i, hi with | 0, _ | 1, _ | 2, _ => rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance instFiniteMythAttr : Finite MythAttr :=
  Finite.of_equiv (Fin 3)
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => .warrior
        | ⟨1, _⟩ => .demigod
        | ⟨2, _⟩ => .hero
      invFun := fun m ↦ match m with
        | .warrior => 0
        | .demigod => 1
        | .hero => 2
      left_inv := fun ⟨i, hi⟩ ↦ by match i, hi with | 0, _ | 1, _ | 2, _ => rfl
      right_inv := fun m ↦ by cases m <;> rfl }

/-- Decidable incidence table for Example 2 (`main.tex:325-330`). -/
private def mythRel : MythFigure → MythAttr → Bool
  | .jason, .warrior | .jason, .hero => true
  | .achilles, .warrior | .achilles, .demigod | .achilles, .hero => true
  | .minos, .demigod => true
  | _, _ => false

/-- The extended formal context of Example 2 (`main.tex:319-337`), with
`achilles ⪯ jason` and `achilles ⪯ minos`. -/
def mythExtContext : ExtendedFormalContext MythFigure MythAttr where
  incidence g m := mythRel g m = true
  order :=
    { le := fun x y ↦ x = y ∨ (x = .achilles ∧ y ≠ .achilles)
      lt := fun x y ↦ x = .achilles ∧ y ≠ .achilles
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun x y z hxy hyz ↦ by
        rcases hxy with rfl | ⟨rfl, hy⟩
        · exact hyz
        · rcases hyz with rfl | ⟨h, _⟩
          · exact Or.inr ⟨rfl, hy⟩
          · exact absurd h hy
      le_antisymm := fun x y hxy hyx ↦ by
        rcases hxy with rfl | ⟨rfl, hy⟩
        · rfl
        · rcases hyx with h | ⟨h, _⟩
          · exact absurd h hy
          · exact absurd h hy
      lt_iff_le_not_ge := fun x y ↦ by
        constructor
        · rintro ⟨rfl, hy⟩
          refine ⟨Or.inr ⟨rfl, hy⟩, ?_⟩
          rintro (h | ⟨h, _⟩)
          · exact absurd h hy
          · exact absurd h hy
        · rintro ⟨rfl | h, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact h }

/-- Verification of Example 2 (`main.tex:336`): classical `{hero} → {demigod}` fails (due to
Jason), non-monotonic `{hero} ⇝ {demigod}` holds, and the preference order is modular. -/
theorem mythExtContext_properties :
    ¬ mythExtContext.RespectsImp {.hero} {.demigod} ∧
    mythExtContext.RespectsNonMonCond {.hero} {.demigod} ∧
    mythExtContext.IsModular := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mythExtContext.respectsImp_iff_attrDeriv_subset]
    intro hSub
    have hJason : MythFigure.jason ∈ mythExtContext.attrDeriv {.hero} := fun m hm ↦ by
      simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl
    exact Bool.noConfusion (hSub hJason rfl)
  · rw [mythExtContext.respectsNonMonCond_iff_minDeriv_subset]
    intro g hg m hm
    simp only [Set.mem_singleton_iff] at hm
    subst hm
    have hgHero : mythExtContext.incidence g .hero := (mythExtContext.mem_minDeriv_iff.1 hg).1 rfl
    cases g
    · have hAch : MythFigure.achilles ∈ mythExtContext.attrDeriv {.hero} := fun a ha ↦ by
        simp only [Set.mem_singleton_iff] at ha; exact ha ▸ rfl
      exact absurd ⟨rfl, by decide⟩ ((mythExtContext.mem_minDeriv_iff.1 hg).2 .achilles hAch)
    · rfl
    · exact Bool.noConfusion hgHero
  · rw [mythExtContext.isModular_iff]
    intro x y z ⟨hx, hy⟩
    by_cases hz : z = .achilles
    · exact Or.inr ⟨hz, hy⟩
    · exact Or.inl ⟨hx, hz⟩

/-! ### Figures 1a and 1b: Failure of Meet-Closure and Join-Closure (`fig:concept-lattices`) -/

/-- The four objects `{a, b, c, d}` of Figures 1a and 1b (`main.tex:408-476`). -/
inductive FigObj where
  /-- Object `a`. -/
  | a
  /-- Object `b`. -/
  | b
  /-- Object `c`. -/
  | c
  /-- Object `d`. -/
  | d
  deriving DecidableEq

/-- The three attributes `{X, Y, Z}` of Figures 1a and 1b (`main.tex:408-476`). -/
inductive FigAttr where
  /-- Attribute `X`. -/
  | X
  /-- Attribute `Y`. -/
  | Y
  /-- Attribute `Z`. -/
  | Z
  deriving DecidableEq

instance instNonemptyFigObj : Nonempty FigObj := ⟨.a⟩

instance instNonemptyFigAttr : Nonempty FigAttr := ⟨.X⟩

instance instFiniteFigObj : Finite FigObj :=
  Finite.of_equiv (Fin 4)
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => .a
        | ⟨1, _⟩ => .b
        | ⟨2, _⟩ => .c
        | ⟨3, _⟩ => .d
      invFun := fun x ↦ match x with
        | .a => 0
        | .b => 1
        | .c => 2
        | .d => 3
      left_inv := fun ⟨i, hi⟩ ↦ by match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance instFiniteFigAttr : Finite FigAttr :=
  Finite.of_equiv (Fin 3)
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => .X
        | ⟨1, _⟩ => .Y
        | ⟨2, _⟩ => .Z
      invFun := fun m ↦ match m with
        | .X => 0
        | .Y => 1
        | .Z => 2
      left_inv := fun ⟨i, hi⟩ ↦ by match i, hi with | 0, _ | 1, _ | 2, _ => rfl
      right_inv := fun m ↦ by cases m <;> rfl }

/-- Incidence relation of Figure 1a (`fig:lattice1`, `main.tex:412-438`, `478-489`):
`a' = {X}`, `b' = {X, Y}`, `c' = {X, Y, Z}`, `d' = {Y}`. -/
private def fig1aRel : FigObj → FigAttr → Bool
  | .a, .X => true
  | .b, .X | .b, .Y => true
  | .c, .X | .c, .Y | .c, .Z => true
  | .d, .Y => true
  | _, _ => false

/-- Strict preference relation of Figure 1a: `a, d ≺ c ≺ b`. -/
private def fig1aLt : FigObj → FigObj → Bool
  | .a, .c | .a, .b | .d, .c | .d, .b | .c, .b => true
  | _, _ => false

/-- The extended formal context of Figure 1a (`fig:lattice1`, `main.tex:408-439`, `478-489`). -/
def fig1aExtContext : ExtendedFormalContext FigObj FigAttr where
  incidence g m := fig1aRel g m = true
  order :=
    { le := fun x y ↦ x = y ∨ fig1aLt x y = true
      lt := fun x y ↦ fig1aLt x y = true
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun x y z hxy hyz ↦ by
        cases x <;> cases y <;> cases z <;> simp_all [fig1aLt]
      le_antisymm := fun x y hxy hyx ↦ by
        cases x <;> cases y <;> simp_all [fig1aLt]
      lt_iff_le_not_ge := fun x y ↦ by
        cases x <;> cases y <;> simp [fig1aLt] }

/-- Verification of Figure 1a (`main.tex:478-489`): the meet of the typical concepts
`C₁ = ({a, b, c}, {X})` and `C₂ = ({b, c, d}, {Y})` is `({b, c}, {X, Y})`, which is not typical.
Hence `𝔗(𝕂^⪯)` is not closed under meets in general. -/
theorem fig1aExtContext_not_infClosed : ¬ InfClosed fig1aExtContext.typicalConcepts := by
  intro hInf
  let c₁ := fig1aExtContext.typicalConceptOf {.X}
  let c₂ := fig1aExtContext.typicalConceptOf {.Y}
  have hc₁ : c₁ ∈ fig1aExtContext.typicalConcepts :=
    fig1aExtContext.mem_typicalConcepts_iff.2 ⟨{.X}, rfl⟩
  have hc₂ : c₂ ∈ fig1aExtContext.typicalConcepts :=
    fig1aExtContext.mem_typicalConcepts_iff.2 ⟨{.Y}, rfl⟩
  have hMeetMem : c₁ ⊓ c₂ ∈ fig1aExtContext.typicalConcepts := hInf hc₁ hc₂
  -- Show b ∈ (c₁ ⊓ c₂).extent.
  have hb_c₁ : FigObj.b ∈ c₁.extent := by
    rw [fig1aExtContext.extent_typicalConceptOf]
    intro m hm
    have haMin : FigObj.a ∈ fig1aExtContext.minDeriv {.X} :=
      fig1aExtContext.mem_minDeriv_iff.2 ⟨fun a ha ↦ by
        simp only [Set.mem_singleton_iff] at ha; exact ha ▸ rfl, fun h _ hlt ↦ by
        cases h <;> exact Bool.noConfusion hlt⟩
    have hmA : fig1aExtContext.incidence .a m := hm haMin
    cases m
    · rfl
    · exact Bool.noConfusion hmA
    · exact Bool.noConfusion hmA
  have hb_c₂ : FigObj.b ∈ c₂.extent := by
    rw [fig1aExtContext.extent_typicalConceptOf]
    intro m hm
    have hdMin : FigObj.d ∈ fig1aExtContext.minDeriv {.Y} :=
      fig1aExtContext.mem_minDeriv_iff.2 ⟨fun a ha ↦ by
        simp only [Set.mem_singleton_iff] at ha; exact ha ▸ rfl, fun h _ hlt ↦ by
        cases h <;> exact Bool.noConfusion hlt⟩
    have hmD : fig1aExtContext.incidence .d m := hm hdMin
    cases m
    · exact Bool.noConfusion hmD
    · rfl
    · exact Bool.noConfusion hmD
  have hb_meet : FigObj.b ∈ (c₁ ⊓ c₂).extent := ⟨hb_c₁, hb_c₂⟩
  -- Also X, Y ∈ (c₁ ⊓ c₂).intent.
  have hX_meet : FigAttr.X ∈ (c₁ ⊓ c₂).intent := by
    have hX_c₁ : FigAttr.X ∈ c₁.intent := by
      rw [fig1aExtContext.intent_typicalConceptOf]
      exact fig1aExtContext.minReturn_extensive {.X} rfl
    exact (Concept.intent_subset_intent_iff.2 inf_le_left) hX_c₁
  have hY_meet : FigAttr.Y ∈ (c₁ ⊓ c₂).intent := by
    have hY_c₂ : FigAttr.Y ∈ c₂.intent := by
      rw [fig1aExtContext.intent_typicalConceptOf]
      exact fig1aExtContext.minReturn_extensive {.Y} rfl
    exact (Concept.intent_subset_intent_iff.2 inf_le_right) hY_c₂
  -- Every object in minDeriv (c₁ ⊓ c₂).intent must be c, so Z ∈ minReturn (c₁ ⊓ c₂).intent.
  have hZ_ret : FigAttr.Z ∈ fig1aExtContext.minReturn (c₁ ⊓ c₂).intent := by
    intro g hg
    have hgX : fig1aExtContext.incidence g .X := (fig1aExtContext.mem_minDeriv_iff.1 hg).1 hX_meet
    have hgY : fig1aExtContext.incidence g .Y := (fig1aExtContext.mem_minDeriv_iff.1 hg).1 hY_meet
    cases g
    · exact Bool.noConfusion hgY
    · have hcIn : FigObj.c ∈ fig1aExtContext.attrDeriv (c₁ ⊓ c₂).intent := fun m _ ↦ by
        cases m <;> rfl
      exact absurd rfl ((fig1aExtContext.mem_minDeriv_iff.1 hg).2 .c hcIn)
    · rfl
    · exact Bool.noConfusion hgX
  -- By Theorem 3, b ∈ attrDeriv (minReturn (c₁ ⊓ c₂).intent), contradicting ¬ incidence b Z.
  have hEq : fig1aExtContext.attrDeriv (fig1aExtContext.minReturn (c₁ ⊓ c₂).intent) =
      (c₁ ⊓ c₂).extent :=
    fig1aExtContext.mem_typicalConcepts_iff_extent.1 hMeetMem
  rw [← hEq] at hb_meet
  exact Bool.noConfusion (hb_meet hZ_ret)

/-- General existential statement of Figure 1a (`main.tex:489`): without the valid-order
restriction, the typical concepts of a finite extended formal context need not be closed under
meets (`InfClosed`). -/
theorem exists_typicalConcepts_not_infClosed :
    ∃ (G M : Type) (_ : Finite G) (_ : Nonempty G) (_ : Finite M) (_ : Nonempty M)
      (K : ExtendedFormalContext G M), ¬ InfClosed K.typicalConcepts :=
  ⟨FigObj, FigAttr, inferInstance, inferInstance, inferInstance, inferInstance,
    fig1aExtContext, fig1aExtContext_not_infClosed⟩

/-- Incidence relation of Figure 1b (`fig:lattice2`, `main.tex:443-471`, `489-504`):
`a' = {X, Z}`, `b' = {Y, Z}`, `c' = {X, Y, Z}`, `d' = {Y}`. -/
private def fig1bRel : FigObj → FigAttr → Bool
  | .a, .X | .a, .Z => true
  | .b, .Y | .b, .Z => true
  | .c, .X | .c, .Y | .c, .Z => true
  | .d, .Y => true
  | _, _ => false

/-- The extended formal context of Figure 1b (`fig:lattice2`, `main.tex:441-472`), with
`a ⪯ b, c, d`. -/
def fig1bExtContext : ExtendedFormalContext FigObj FigAttr where
  incidence g m := fig1bRel g m = true
  order :=
    { le := fun x y ↦ x = y ∨ (x = .a ∧ y ≠ .a)
      lt := fun x y ↦ x = .a ∧ y ≠ .a
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun x y z hxy hyz ↦ by
        rcases hxy with rfl | ⟨rfl, hy⟩
        · exact hyz
        · rcases hyz with rfl | ⟨h, _⟩
          · exact Or.inr ⟨rfl, hy⟩
          · exact absurd h hy
      le_antisymm := fun x y hxy hyx ↦ by
        rcases hxy with rfl | ⟨rfl, hy⟩
        · rfl
        · rcases hyx with h | ⟨h, _⟩
          · exact absurd h hy
          · exact absurd h hy
      lt_iff_le_not_ge := fun x y ↦ by
        constructor
        · rintro ⟨rfl, hy⟩
          refine ⟨Or.inr ⟨rfl, hy⟩, ?_⟩
          rintro (h | ⟨h, _⟩)
          · exact absurd h hy
          · exact absurd h hy
        · rintro ⟨rfl | h, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact h }

/-- Verification of Figure 1b (`main.tex:489-504`): `𝔗(𝕂^⪯)` is not closed under joins
(`SupClosed`). -/
theorem fig1bExtContext_not_supClosed : ¬ SupClosed fig1bExtContext.typicalConcepts := by
  intro hSup
  let c₁ := fig1bExtContext.typicalConceptOf {.X}
  let c₂ := fig1bExtContext.typicalConceptOf {.Y, .Z}
  have hc₁ : c₁ ∈ fig1bExtContext.typicalConcepts :=
    fig1bExtContext.mem_typicalConcepts_iff.2 ⟨{.X}, rfl⟩
  have hc₂ : c₂ ∈ fig1bExtContext.typicalConcepts :=
    fig1bExtContext.mem_typicalConcepts_iff.2 ⟨{.Y, .Z}, rfl⟩
  have hJoinMem : c₁ ⊔ c₂ ∈ fig1bExtContext.typicalConcepts := hSup hc₁ hc₂
  -- Show b ∈ (c₁ ⊔ c₂).extent (since b ∈ c₂.extent).
  have hb_c₂ : FigObj.b ∈ c₂.extent := by
    rw [fig1bExtContext.extent_typicalConceptOf]
    have hbMin : FigObj.b ∈ fig1bExtContext.minDeriv {.Y, .Z} :=
      fig1bExtContext.mem_minDeriv_iff.2 ⟨fun m hm ↦ by rcases hm with rfl | rfl <;> rfl,
        fun h hh hlt ↦ by
          have ha : h = .a := hlt.1
          subst ha
          exact Bool.noConfusion (hh (Or.inl rfl))⟩
    exact subset_lowerPolar_upperPolar _ _ hbMin
  have hb_join : FigObj.b ∈ (c₁ ⊔ c₂).extent :=
    (Concept.extent_subset_extent_iff.2 le_sup_right) hb_c₂
  -- Show a ∈ (c₁ ⊔ c₂).extent (since a ∈ c₁.extent).
  have ha_c₁ : FigObj.a ∈ c₁.extent := by
    rw [fig1bExtContext.extent_typicalConceptOf]
    have haMin : FigObj.a ∈ fig1bExtContext.minDeriv {.X} :=
      fig1bExtContext.mem_minDeriv_iff.2 ⟨fun m hm ↦ by
        simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl, fun _ _ hlt ↦
        absurd rfl hlt.2⟩
    exact subset_lowerPolar_upperPolar _ _ haMin
  have ha_join : FigObj.a ∈ (c₁ ⊔ c₂).extent :=
    (Concept.extent_subset_extent_iff.2 le_sup_left) ha_c₁
  -- Since a ∈ (c₁ ⊔ c₂).extent and a < b, c, d, minDeriv (c₁ ⊔ c₂).intent = {a}.
  have hX_ret : FigAttr.X ∈ fig1bExtContext.minReturn (c₁ ⊔ c₂).intent := by
    intro g hg
    have haIn : FigObj.a ∈ fig1bExtContext.attrDeriv (c₁ ⊔ c₂).intent := by
      rw [fig1bExtContext.toFormalContext.attrDeriv_intent]; exact ha_join
    cases g
    · rfl
    · exact absurd ⟨rfl, by decide⟩ ((fig1bExtContext.mem_minDeriv_iff.1 hg).2 .a haIn)
    · exact absurd ⟨rfl, by decide⟩ ((fig1bExtContext.mem_minDeriv_iff.1 hg).2 .a haIn)
    · exact absurd ⟨rfl, by decide⟩ ((fig1bExtContext.mem_minDeriv_iff.1 hg).2 .a haIn)
  have hEq : fig1bExtContext.attrDeriv (fig1bExtContext.minReturn (c₁ ⊔ c₂).intent) =
      (c₁ ⊔ c₂).extent :=
    fig1bExtContext.mem_typicalConcepts_iff_extent.1 hJoinMem
  rw [← hEq] at hb_join
  exact Bool.noConfusion (hb_join hX_ret)

/-- Verification of Figure 1b (`main.tex:503`): `⊤ ∉ 𝔗(𝕂^⪯)`. -/
theorem fig1bExtContext_top_notMem_typicalConcepts :
    (⊤ : fig1bExtContext.FormalConcept) ∉ fig1bExtContext.typicalConcepts := by
  rw [fig1bExtContext.mem_typicalConcepts_iff_extent]
  intro hEq
  have hbTop : FigObj.b ∈ (⊤ : fig1bExtContext.FormalConcept).extent := trivial
  rw [← hEq] at hbTop
  have hX_ret :
      FigAttr.X ∈ fig1bExtContext.minReturn (⊤ : fig1bExtContext.FormalConcept).intent := by
    intro g hg
    have haIn :
        FigObj.a ∈ fig1bExtContext.attrDeriv (⊤ : fig1bExtContext.FormalConcept).intent := by
      rw [fig1bExtContext.toFormalContext.attrDeriv_intent]; trivial
    cases g
    · rfl
    · exact absurd ⟨rfl, by decide⟩ ((fig1bExtContext.mem_minDeriv_iff.1 hg).2 .a haIn)
    · exact absurd ⟨rfl, by decide⟩ ((fig1bExtContext.mem_minDeriv_iff.1 hg).2 .a haIn)
    · exact absurd ⟨rfl, by decide⟩ ((fig1bExtContext.mem_minDeriv_iff.1 hg).2 .a haIn)
  exact Bool.noConfusion (hbTop hX_ret)

/-- Verification of Figure 1b (`main.tex:503`): the set of typical concepts has no upper bound in
`𝔗(𝕂^⪯)` (specifically, `typicalConceptOf {X}` and `typicalConceptOf {Y}` have no common upper
bound in `𝔗(𝕂^⪯)`). -/
theorem fig1bExtContext_no_upperBound :
    ¬ ∃ u ∈ fig1bExtContext.typicalConcepts,
      fig1bExtContext.typicalConceptOf {.X} ≤ u ∧
      fig1bExtContext.typicalConceptOf {.Y} ≤ u := by
  rintro ⟨u, huTyp, hXu, hYu⟩
  have ha_u : FigObj.a ∈ u.extent := by
    apply Concept.extent_subset_extent_iff.2 hXu
    rw [fig1bExtContext.extent_typicalConceptOf]
    have haMin : FigObj.a ∈ fig1bExtContext.minDeriv {.X} :=
      fig1bExtContext.mem_minDeriv_iff.2 ⟨fun m hm ↦ by
        simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl, fun _ _ hlt ↦
        absurd rfl hlt.2⟩
    exact subset_lowerPolar_upperPolar _ _ haMin
  have hd_u : FigObj.d ∈ u.extent := by
    apply Concept.extent_subset_extent_iff.2 hYu
    rw [fig1bExtContext.extent_typicalConceptOf]
    have hdMin : FigObj.d ∈ fig1bExtContext.minDeriv {.Y} :=
      fig1bExtContext.mem_minDeriv_iff.2 ⟨fun m hm ↦ by
        simp only [Set.mem_singleton_iff] at hm; exact hm ▸ rfl, fun h hh hlt ↦ by
          have ha : h = .a := hlt.1
          subst ha
          exact Bool.noConfusion (hh rfl)⟩
    exact subset_lowerPolar_upperPolar _ _ hdMin
  have hX_ret : FigAttr.X ∈ fig1bExtContext.minReturn u.intent := by
    intro g hg
    have haIn : FigObj.a ∈ fig1bExtContext.attrDeriv u.intent := by
      rw [fig1bExtContext.toFormalContext.attrDeriv_intent]; exact ha_u
    cases g
    · rfl
    · exact absurd ⟨rfl, by decide⟩ ((fig1bExtContext.mem_minDeriv_iff.1 hg).2 .a haIn)
    · exact absurd ⟨rfl, by decide⟩ ((fig1bExtContext.mem_minDeriv_iff.1 hg).2 .a haIn)
    · exact absurd ⟨rfl, by decide⟩ ((fig1bExtContext.mem_minDeriv_iff.1 hg).2 .a haIn)
  have hEq : fig1bExtContext.attrDeriv (fig1bExtContext.minReturn u.intent) = u.extent :=
    fig1bExtContext.mem_typicalConcepts_iff_extent.1 huTyp
  rw [← hEq] at hd_u
  exact Bool.noConfusion (hd_u hX_ret)

/-- Formalization note on `main.tex:574`: Figure 1b (`fig1bExtContext`) does **not** actually
satisfy Definition 15 (`def:valid-order`), because for `A = ∅` we have `∅̲' = {a}` while
`(∅̲')'' = {a, c}` (object `c` shares all attributes `{X, Z}` of `a` yet `a ≺ c`). -/
theorem fig1bExtContext_not_isValidOrder : ¬ fig1bExtContext.IsValidOrder := by
  rw [fig1bExtContext.isValidOrder_iff]
  intro hValid
  have hEq := hValid ∅
  have hc_clos : FigObj.c ∈ fig1bExtContext.attrDeriv (fig1bExtContext.minReturn ∅) := by
    intro m _
    cases m <;> rfl
  rw [← hEq] at hc_clos
  have ha_empty : FigObj.a ∈ fig1bExtContext.attrDeriv ∅ := fun _ hm ↦ False.elim hm
  exact (fig1bExtContext.mem_minDeriv_iff.1 hc_clos).2 .a ha_empty ⟨rfl, by decide⟩

/-- Confirmed mathematical claim of `main.tex:574`: even when a finite extended formal context
**does** satisfy Definition 15 (`IsValidOrder`), its typical concepts still need not preserve
joins (`SupClosed`) and need not contain `⊤` (witnessed by Figure 2, `animalExtContext`). -/
theorem exists_isValidOrder_not_supClosed_and_no_top :
    ∃ (G M : Type) (_ : Finite G) (_ : Nonempty G) (_ : Finite M) (_ : Nonempty M)
      (K : ExtendedFormalContext G M),
      K.IsValidOrder ∧ ¬ SupClosed K.typicalConcepts ∧
      (⊤ : K.FormalConcept) ∉ K.typicalConcepts :=
  ⟨Animal, AnimalAttr, inferInstance, inferInstance, inferInstance, inferInstance,
    animalExtContext, animalExtContext_isValidOrder, animalExtContext_not_supClosed,
    animalExtContext_top_notMem_typicalConcepts⟩

end Papers.arxiv_2410_04184

end
