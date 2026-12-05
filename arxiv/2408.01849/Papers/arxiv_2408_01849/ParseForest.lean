module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Breandan Considine, "A Tree Sampler for
   Bounded Context-Free Languages", arXiv:2408.01849, https://arxiv.org/abs/2408.01849. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01849.Defs

/-!
# Packed Parse-Forest Matrix Algebra and Soundness / Completeness

This module formalizes Section 2 (`main.tex:579-606,635,645,692-700,746`) of Breandan Considine,
*A Tree Sampler for Bounded Context-Free Languages* (`arXiv:2408.01849`): the `(𝕋₂, 𝕋₃, ⊕, ⊗, Λ)`
parse-forest algebra, the bottom-up / `M = M⁰ ⊕ M²` matrix fixed point `M_∞`, and full soundness,
completeness, disjointness (duplicate-freeness), exact-width, and exact tree-counting theorems.

It also proves a concrete counterexample (`naiveForestIter_catalan_overcounts`) showing why over
`𝕋₃` the fixed point must be computed bottom-up / via `M ↦ M⁰ ⊕ M²` (`main.tex:645`) rather than
by naive accumulating iteration `M ↦ M ⊕ M²` (`main.tex:552`), which retains stale partial `𝕋₂`
subtrees at length `n = 5` and overcounts `16 ≠ 14 = C₄`.

## Main definitions

* `Papers.arxiv_2408_01849.forestMatAdd`, `forestMatMul`, `forestMatInit`, `forestMatStep`,
  `forestIter`, `forestFix`, `forestTopRight`, `bcflForest`: matrix parse-forest fixed point
  `M_∞` and start-symbol forest `Λ*_σ ∘ S` (`main.tex:592-606`).
* `Papers.arxiv_2408_01849.naiveForestStep`, `naiveForestIter`, `catalanCNF`: naive
  accumulating iteration and Catalan grammar `S → S S | a` witnessing stale-subtree overcounting.

## Main results

* `Papers.arxiv_2408_01849.forestInitHole_equiv_fold_alphabet`: equivalence of `Λ(_)` with
  `⨁_{a ∈ Σ} Λ(a)` (`main.tex:586`).
* `Papers.arxiv_2408_01849.forestFix_eq_init_add_sq` and `forestFix_eq_add_sq`: `M_∞` satisfies
  both `M_∞ = M⁰ ⊕ M_∞²` and `M_∞ = M_∞ ⊕ M_∞²`.
* `Papers.arxiv_2408_01849.bcflForest_isSome_iff`, `bcflForest_sound_and_complete`,
  `bcflForest_exact_width`, `bcflForest_card_eq_treeCount`: exact soundness, completeness,
  disjointness, uniform yield width `n` (`main.tex:635`), and exact tree count (`main.tex:692-700`).
* `Papers.arxiv_2408_01849.bcflForest_unambiguous_allHoles_card`: for an unambiguous CNF grammar
  and an all-holes template, `T.treeCount` equals `|L(G) ∩ Σⁿ|` (`main.tex:746`).
* `Papers.arxiv_2408_01849.naiveForestIter_catalan_overcounts`: counterexample on `S → S S | a`
  of length `5` where naive `M ↦ M ⊕ M²` yields count `16` and duplicate trees versus exact `14`.
-/

public section

namespace Papers.arxiv_2408_01849

open Cslib

/-! ### Algebraic API for `forestAdd`, `forestMul`, and `forestInit` -/

/-- Helper characterizing well-formedness when folding `forestAdd` over a list. -/
theorem foldl_forestAdd_wellFormed {α T N : Type*} [DecidableEq T] [DecidableEq N]
    (f : α → ForestMap T N) (xs : List α)
    (hf : ∀ x ∈ xs, ForestMapWellFormed (f x))
    {init : ForestMap T N} (hinit : ForestMapWellFormed init) :
    ForestMapWellFormed (xs.foldl (fun acc x ↦ forestAdd acc (f x)) init) := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact ih (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy))
      (hinit.add (hf x List.mem_cons_self))

/-- Characterization of lookup presence for a fold of `forestAdd`. -/
theorem foldl_forestAdd_isSome_iff {α T N : Type*} [DecidableEq T] [DecidableEq N]
    (f : α → ForestMap T N) (xs : List α) (init : ForestMap T N) (k : N) :
    (xs.foldl (fun acc x ↦ forestAdd acc (f x)) init k).isSome ↔
      (init k).isSome ∨ ∃ x ∈ xs, (f x k).isSome := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, forestAdd_isSome_iff]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

/-- Characterization of child-pair membership for a fold of `forestAdd`. -/
theorem mem_children_foldl_forestAdd_iff {α T N : Type*} [DecidableEq T] [DecidableEq N]
    (f : α → ForestMap T N) (xs : List α) (init : ForestMap T N) (k : N)
    {t : ParseForest (ForestSym T N)}
    (ht : xs.foldl (fun acc x ↦ forestAdd acc (f x)) init k = some t)
    {p : ParseForest (ForestSym T N) × ParseForest (ForestSym T N)} :
    p ∈ t.children ↔
      (∃ t₀, init k = some t₀ ∧ p ∈ t₀.children) ∨
      ∃ x ∈ xs, ∃ tx, f x k = some tx ∧ p ∈ tx.children := by
  induction xs generalizing init t with
  | nil =>
    simp only [List.foldl_nil] at ht
    simp [ht]
  | cons x xs ih =>
    rw [List.foldl_cons] at ht
    rw [ih (forestAdd init (f x)) ht]
    constructor
    · rintro (⟨t₀, ht₀, hp⟩ | ⟨y, hy, ty, hty, hp⟩)
      · rcases (mem_children_forestAdd_iff ht₀).mp hp with h1 | h2
        · exact Or.inl h1
        · rcases h2 with ⟨tx, htx, hpx⟩
          exact Or.inr ⟨x, List.mem_cons_self, tx, htx, hpx⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, ty, hty, hp⟩
    · rintro (⟨t₀, ht₀, hp⟩ | ⟨y, hy, ty, hty, hp⟩)
      · have hsome : (forestAdd init (f x) k).isSome :=
          (forestAdd_isSome_iff init (f x) k).mpr (Or.inl (by simp [ht₀]))
        obtain ⟨t₁, ht₁⟩ := Option.isSome_iff_exists.mp hsome
        exact Or.inl ⟨t₁, ht₁, (mem_children_forestAdd_iff ht₁).mpr (Or.inl ⟨t₀, ht₀, hp⟩)⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · have hsome : (forestAdd init (f y) k).isSome :=
            (forestAdd_isSome_iff init (f y) k).mpr (Or.inr (by simp [hty]))
          obtain ⟨t₁, ht₁⟩ := Option.isSome_iff_exists.mp hsome
          exact Or.inl ⟨t₁, ht₁, (mem_children_forestAdd_iff ht₁).mpr (Or.inr ⟨ty, hty, hp⟩)⟩
        · exact Or.inr ⟨y, hy', ty, hty, hp⟩

private def mulRuleMap {T : Type*}
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT]
    (X Z : ForestMap T G.NT) : ChomskyNormalFormRule T G.NT → ForestMap T G.NT
  | .leaf _ _ => emptyForestMap
  | .node w x z =>
      match X x, Z z with
      | some tx, some tz => forestSingleton w [(tx, tz)]
      | _, _ => emptyForestMap

private theorem forestMul_eq_foldl {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT]
    (X Z : ForestMap T G.NT) :
    forestMul G X Z =
      G.rules.foldl (fun acc r ↦ forestAdd acc (mulRuleMap G X Z r)) emptyForestMap := by
  have haux : ∀ (rs : List (ChomskyNormalFormRule T G.NT)) (init : ForestMap T G.NT),
      rs.foldl (fun acc r ↦
        match r with
        | .leaf _ _ => acc
        | .node w x z =>
            match X x, Z z with
            | some tx, some tz => forestAdd acc (forestSingleton w [(tx, tz)])
            | _, _ => acc) init =
      rs.foldl (fun acc r ↦ forestAdd acc (mulRuleMap G X Z r)) init := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro init
      cases r with
      | leaf _ _ => simp [mulRuleMap, ih]
      | node w x z =>
        cases hX : X x <;> cases hZ : Z z <;> simp [mulRuleMap, hX, hZ, ih]
  exact haux G.rules emptyForestMap

/-- `forestMul G X Z` is always well-formed. -/
theorem forestMul_wellFormed {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT]
    (X Z : ForestMap T G.NT) :
    ForestMapWellFormed (forestMul G X Z) := by
  rw [forestMul_eq_foldl]
  refine foldl_forestAdd_wellFormed (mulRuleMap G X Z) G.rules ?_ forestMapWellFormed_empty
  intro r _
  cases r with
  | leaf _ _ => exact forestMapWellFormed_empty
  | node w x z =>
    simp only [mulRuleMap]
    cases X x <;> cases Z z
    · exact forestMapWellFormed_empty
    · exact forestMapWellFormed_empty
    · exact forestMapWellFormed_empty
    · exact forestSingleton_wellFormed w (List.cons_ne_nil _ _) (List.nodup_singleton _)

/-- Lookup presence in `forestMul G X Z`. -/
theorem forestMul_isSome_iff {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT]
    (X Z : ForestMap T G.NT) (w : G.NT) :
    (forestMul G X Z w).isSome ↔
      ∃ x z tx tz, .node w x z ∈ G.rules ∧ X x = some tx ∧ Z z = some tz := by
  rw [forestMul_eq_foldl, foldl_forestAdd_isSome_iff]
  simp only [emptyForestMap_lookup, Option.isSome_none, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨r, hr, hsome⟩
    cases r with
    | leaf _ _ => simp [mulRuleMap] at hsome
    | node w' x z =>
      simp only [mulRuleMap] at hsome
      cases hX : X x with
      | none => simp [hX] at hsome
      | some tx =>
        cases hZ : Z z with
        | none => simp [hX, hZ] at hsome
        | some tz =>
          rw [hX, hZ, forestSingleton_isSome_iff] at hsome
          subst hsome
          exact ⟨x, z, tx, tz, hr, hX, hZ⟩
  · rintro ⟨x, z, tx, tz, hr, hX, hZ⟩
    refine ⟨.node w x z, hr, ?_⟩
    simp [mulRuleMap, hX, hZ]

/-- Exact child-pair characterization of `forestMul G X Z` (`main.tex:602`). -/
theorem mem_children_forestMul_iff {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT]
    {X Z : ForestMap T G.NT} {w : G.NT} {t : ParseForest (ForestSym T G.NT)}
    (ht : forestMul G X Z w = some t)
    {p : ParseForest (ForestSym T G.NT) × ParseForest (ForestSym T G.NT)} :
    p ∈ t.children ↔
      ∃ x z tx tz, .node w x z ∈ G.rules ∧ X x = some tx ∧ Z z = some tz ∧ p = (tx, tz) := by
  rw [forestMul_eq_foldl] at ht
  rw [mem_children_foldl_forestAdd_iff (mulRuleMap G X Z) G.rules emptyForestMap w ht]
  simp only [emptyForestMap_lookup, reduceCtorEq, false_and, exists_false, false_or]
  constructor
  · rintro ⟨r, hr, tr, htr, hp⟩
    cases r with
    | leaf _ _ => simp [mulRuleMap] at htr
    | node w' x z =>
      simp only [mulRuleMap] at htr
      cases hX : X x with
      | none => simp [hX] at htr
      | some tx =>
        cases hZ : Z z with
        | none => simp [hX, hZ] at htr
        | some tz =>
          rw [hX, hZ, forestSingleton_eq_some_iff] at htr
          rcases htr with ⟨rfl, rfl⟩
          simp only [ParseForest.children_mk, List.mem_singleton] at hp
          exact ⟨x, z, tx, tz, hr, hX, hZ, hp⟩
  · rintro ⟨x, z, tx, tz, hr, hX, hZ, rfl⟩
    refine ⟨.node w x z, hr, .mk (.nonterminal w) [(tx, tz)], ?_, by simp⟩
    simp [mulRuleMap, hX, hZ]

/-- `forestMul` with an empty left or right operand yields `emptyForestMap`. -/
@[simp] theorem forestMul_empty_left {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] (Z : ForestMap T G.NT) :
    forestMul G emptyForestMap Z = emptyForestMap := by
  funext w
  cases h : forestMul G emptyForestMap Z w with
  | none => rfl
  | some t =>
    have hsome : (forestMul G emptyForestMap Z w).isSome := by simp [h]
    rcases (forestMul_isSome_iff G emptyForestMap Z w).mp hsome with ⟨_, _, _, _, _, hX, _⟩
    simp at hX

/-- `forestMul` with an empty right operand yields `emptyForestMap`. -/
@[simp] theorem forestMul_empty_right {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] (X : ForestMap T G.NT) :
    forestMul G X emptyForestMap = emptyForestMap := by
  funext w
  cases h : forestMul G X emptyForestMap w with
  | none => rfl
  | some t =>
    have hsome : (forestMul G X emptyForestMap w).isSome := by simp [h]
    rcases (forestMul_isSome_iff G X emptyForestMap w).mp hsome with ⟨_, _, _, _, _, _, hZ⟩
    simp at hZ

private def initRuleMap {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT]
    (s : Option T) : ChomskyNormalFormRule T G.NT → ForestMap T G.NT
  | .node _ _ _ => emptyForestMap
  | .leaf w a =>
      match s with
      | some a₀ =>
          if a = a₀ then forestSingleton w [(.leaf (.terminal a₀), .leaf .eps)]
          else emptyForestMap
      | none => forestSingleton w [(.leaf (.terminal a), .leaf .eps)]

private theorem forestInit_eq_foldl {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] (s : Option T) :
    forestInit G s =
      G.rules.foldl (fun acc r ↦ forestAdd acc (initRuleMap G s r)) emptyForestMap := by
  cases s with
  | some a₀ =>
    have haux : ∀ (rs : List (ChomskyNormalFormRule T G.NT)) (init : ForestMap T G.NT),
        rs.foldl (fun acc r ↦
          match r with
          | .leaf w a' =>
              if a' = a₀ then
                forestAdd acc (forestSingleton w [(.leaf (.terminal a₀), .leaf .eps)])
              else acc
          | .node _ _ _ => acc) init =
        rs.foldl (fun acc r ↦ forestAdd acc (initRuleMap G (some a₀) r)) init := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons r rs ih =>
        intro init
        cases r with
        | node _ _ _ => simp [initRuleMap, ih]
        | leaf w a' =>
          by_cases h : a' = a₀ <;> simp [initRuleMap, h, ih]
    exact haux G.rules emptyForestMap
  | none =>
    have haux : ∀ (rs : List (ChomskyNormalFormRule T G.NT)) (init : ForestMap T G.NT),
        rs.foldl (fun acc r ↦
          match r with
          | .leaf w a =>
              forestAdd acc (forestSingleton w [(.leaf (.terminal a), .leaf .eps)])
          | .node _ _ _ => acc) init =
        rs.foldl (fun acc r ↦ forestAdd acc (initRuleMap G none r)) init := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons r rs ih =>
        intro init
        cases r with
        | node _ _ _ => simp [initRuleMap, ih]
        | leaf w a => simp [initRuleMap, ih]
    exact haux G.rules emptyForestMap

/-- `forestInit G s` is well-formed for every `s : Option T`. -/
theorem forestInit_wellFormed {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] (s : Option T) :
    ForestMapWellFormed (forestInit G s) := by
  rw [forestInit_eq_foldl]
  refine foldl_forestAdd_wellFormed (initRuleMap G s) G.rules ?_ forestMapWellFormed_empty
  intro r _
  cases r with
  | node _ _ _ => exact forestMapWellFormed_empty
  | leaf w a =>
    cases s with
    | none => exact forestSingleton_wellFormed w (List.cons_ne_nil _ _) (List.nodup_singleton _)
    | some a₀ =>
      simp only [initRuleMap]
      split_ifs
      · exact forestSingleton_wellFormed w (List.cons_ne_nil _ _) (List.nodup_singleton _)
      · exact forestMapWellFormed_empty

/-- Lookup presence in `forestInit G s`. -/
theorem forestInit_isSome_iff {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] (s : Option T) (w : G.NT) :
    (forestInit G s w).isSome ↔
      ∃ a, .leaf w a ∈ G.rules ∧ (∀ b, s = some b → a = b) := by
  rw [forestInit_eq_foldl, foldl_forestAdd_isSome_iff]
  simp only [emptyForestMap_lookup, Option.isSome_none, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨r, hr, hsome⟩
    cases r with
    | node _ _ _ => simp [initRuleMap] at hsome
    | leaf w' a =>
      cases s with
      | none =>
        simp only [initRuleMap] at hsome
        rw [forestSingleton_isSome_iff] at hsome
        subst hsome
        exact ⟨a, hr, fun _ h ↦ by cases h⟩
      | some a₀ =>
        simp only [initRuleMap] at hsome
        split_ifs at hsome with ha
        · subst ha
          rw [forestSingleton_isSome_iff] at hsome
          subst hsome
          exact ⟨a, hr, fun b hb ↦ Option.some.inj hb⟩
        · simp at hsome
  · rintro ⟨a, hr, hs⟩
    refine ⟨.leaf w a, hr, ?_⟩
    cases s with
    | none => simp [initRuleMap]
    | some a₀ =>
      have ha : a = a₀ := hs a₀ rfl
      subst ha
      simp [initRuleMap]

/-- Exact child-pair characterization of `forestInit G s` (`main.tex:585-588`). -/
theorem mem_children_forestInit_iff {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {s : Option T} {w : G.NT}
    {t : ParseForest (ForestSym T G.NT)} (ht : forestInit G s w = some t)
    {p : ParseForest (ForestSym T G.NT) × ParseForest (ForestSym T G.NT)} :
    p ∈ t.children ↔
      ∃ a, .leaf w a ∈ G.rules ∧ (∀ b, s = some b → a = b) ∧
        p = (.leaf (.terminal a), .leaf .eps) := by
  rw [forestInit_eq_foldl] at ht
  rw [mem_children_foldl_forestAdd_iff (initRuleMap G s) G.rules emptyForestMap w ht]
  simp only [emptyForestMap_lookup, reduceCtorEq, false_and, exists_false, false_or]
  constructor
  · rintro ⟨r, hr, tr, htr, hp⟩
    cases r with
    | node _ _ _ => simp [initRuleMap] at htr
    | leaf w' a =>
      cases s with
      | none =>
        simp only [initRuleMap] at htr
        rcases forestSingleton_eq_some_iff.mp htr with ⟨rfl, rfl⟩
        simp only [ParseForest.children_mk, List.mem_singleton] at hp
        exact ⟨a, hr, (fun _ h ↦ by cases h), hp⟩
      | some a₀ =>
        simp only [initRuleMap] at htr
        split_ifs at htr with ha
        · subst ha
          rcases forestSingleton_eq_some_iff.mp htr with ⟨rfl, rfl⟩
          simp only [ParseForest.children_mk, List.mem_singleton] at hp
          exact ⟨a, hr, (fun b hb ↦ Option.some.inj hb), hp⟩
        · cases htr
  · rintro ⟨a, hr, hs, rfl⟩
    refine ⟨.leaf w a, hr, .mk (.nonterminal w) [(.leaf (.terminal a), .leaf .eps)],
      ?_, by simp⟩
    cases s with
    | none => simp [initRuleMap]
    | some a₀ =>
      have ha : a = a₀ := hs a₀ rfl
      subst ha
      simp [initRuleMap]

/-- Equivalence of `forestInitHole G` with `⨁_{a ∈ alphabet} Λ(a)` (`main.tex:586`) for any
terminal list `alphabet : List T` covering all terminal rules of `G`. -/
theorem forestInitHole_equiv_fold_alphabet {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] (alphabet : List T)
    (hcov : ∀ w a, .leaf w a ∈ G.rules → a ∈ alphabet) (w : G.NT) :
    let F := alphabet.foldl (fun acc a ↦ forestAdd acc (forestInitTerminal G a)) emptyForestMap
    ((F w).isSome ↔ (forestInitHole G w).isSome) ∧
      ∀ t₁ t₂, F w = some t₁ → forestInitHole G w = some t₂ →
        t₁.root = t₂.root ∧ ∀ p, p ∈ t₁.children ↔ p ∈ t₂.children := by
  intro F
  have hFwf : ForestMapWellFormed F :=
    foldl_forestAdd_wellFormed (forestInitTerminal G) alphabet
      (fun a _ ↦ forestInit_wellFormed G (some a)) forestMapWellFormed_empty
  have hHwf : ForestMapWellFormed (forestInitHole G) := forestInit_wellFormed G none
  constructor
  · rw [foldl_forestAdd_isSome_iff]
    simp only [emptyForestMap_lookup, Option.isSome_none, Bool.false_eq_true, false_or]
    change (∃ a ∈ alphabet, (forestInit G (some a) w).isSome) ↔ (forestInit G none w).isSome
    rw [forestInit_isSome_iff]
    constructor
    · rintro ⟨a, -, hsome⟩
      rcases (forestInit_isSome_iff G (some a) w).mp hsome with ⟨a', hr, heq⟩
      exact ⟨a', hr, fun _ h ↦ by cases h⟩
    · rintro ⟨a, hr, -⟩
      refine ⟨a, hcov w a hr, (forestInit_isSome_iff G (some a) w).mpr ?_⟩
      exact ⟨a, hr, fun b hb ↦ Option.some.inj hb⟩
  · intro t₁ t₂ ht₁ ht₂
    refine ⟨(hFwf.spec ht₁).1.trans (hHwf.spec ht₂).1.symm, fun p ↦ ?_⟩
    rw [mem_children_foldl_forestAdd_iff (forestInitTerminal G) alphabet emptyForestMap w ht₁]
    simp only [emptyForestMap_lookup, reduceCtorEq, false_and, exists_false, false_or]
    have ht₂' : forestInit G none w = some t₂ := ht₂
    rw [mem_children_forestInit_iff G ht₂']
    constructor
    · rintro ⟨a, -, ta, hta, hp⟩
      have hta' : forestInit G (some a) w = some ta := hta
      rcases (mem_children_forestInit_iff G hta').mp hp with ⟨a', hr, -, rfl⟩
      exact ⟨a', hr, (fun _ h ↦ by cases h), rfl⟩
    · rintro ⟨a, hr, -, rfl⟩
      have hsome : (forestInit G (some a) w).isSome :=
        (forestInit_isSome_iff G (some a) w).mpr ⟨a, hr, fun b hb ↦ Option.some.inj hb⟩
      obtain ⟨ta, hta⟩ := Option.isSome_iff_exists.mp hsome
      refine ⟨a, hcov w a hr, ta, hta, (mem_children_forestInit_iff G hta).mpr ?_⟩
      exact ⟨a, hr, (fun b hb ↦ Option.some.inj hb), rfl⟩

/-! ### Matrix Algebra over `𝕋₃` and Bottom-Up / `M⁰ ⊕ M²` Fixed Point (`main.tex:592-606,645`) -/

/-- Entrywise matrix addition `A ⊕ B` over `𝕋₃` dictionaries. -/
@[expose] def forestMatAdd {T N : Type*} [DecidableEq T] [DecidableEq N] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) (ForestMap T N)) :
    Matrix (Fin m) (Fin m) (ForestMap T N) :=
  fun i j ↦ forestAdd (A i j) (B i j)

/-- Matrix multiplication `A · B` over `(𝕋₃, ∅, ⊕, ⊗)`. -/
@[expose] def forestMatMul {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) (ForestMap T G.NT)) :
    Matrix (Fin m) (Fin m) (ForestMap T G.NT) :=
  fun i j ↦
    (List.finRange m).foldl (fun acc k ↦ forestAdd acc (forestMul G (A i k) (B k j)))
      emptyForestMap

/-- Superdiagonal initial `𝕋₃` matrix `M⁰` for a porous string `σ : Fin n → Option T`
(`main.tex:585-592`). -/
@[expose] def forestMatInit {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (σ : Fin n → Option T) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ForestMap T G.NT) :=
  fun i j ↦
    if h : i.val + 1 = j.val then
      forestInit G (σ ⟨i.val, by omega⟩)
    else
      emptyForestMap

/-- One fixed-point refinement step `M ↦ M⁰ ⊕ M²` over `𝕋₃` (equivalent to bottom-up diagonal
construction, `main.tex:592,645`). -/
@[expose] def forestMatStep {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (σ : Fin n → Option T)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ForestMap T G.NT)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ForestMap T G.NT) :=
  forestMatAdd (forestMatInit G σ) (forestMatMul G M M)

/-- The `t`-th iterate of `M ↦ M⁰ ⊕ M²` starting from `M⁰`. -/
@[expose] def forestIter {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (σ : Fin n → Option T) (t : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ForestMap T G.NT) :=
  (forestMatStep G σ)^[t] (forestMatInit G σ)

/-- The fixed-point parse-forest matrix `M_∞` over `𝕋₃` (`main.tex:592`). -/
@[expose] def forestFix {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (σ : Fin n → Option T) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ForestMap T G.NT) :=
  forestIter G σ n

/-- The top-right dictionary `Λ*_σ = (M_∞)_{0, n} : 𝕋₃` (`main.tex:606`). -/
@[expose] def forestTopRight {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (σ : Fin n → Option T) :
    ForestMap T G.NT :=
  forestFix G σ 0 (Fin.last n)

/-- The start-symbol parse forest `Λ*_σ ∘ S : Option 𝕋₂` for the BCFL `H(σ) ∩ L(G)`
(`main.tex:606`). -/
@[expose] def bcflForest {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (σ : Fin n → Option T) :
    Option (ParseForest (ForestSym T G.NT)) :=
  forestTopRight G σ G.initial

/-! ### Soundness, Completeness, Disjointness, and Exact Counting of `forestFix` -/

/-- Specification asserting that a `ForestMap` cell `X` at span `[i, j)` is well-formed,
disjoint, and represents the exact set of valid CNF parse trees completing `σ[i..j)`. -/
def CellCorrect {T : Type*} (G : ChomskyNormalFormGrammar T) {n : ℕ}
    (σ : Fin n → Option T) (i j : Fin (n + 1)) (X : ForestMap T G.NT) : Prop :=
  ForestMapWellFormed X ∧
    (j ≤ i → X = emptyForestMap) ∧
    (i < j → ∀ A : G.NT,
      ((X A).isSome ↔ ∃ b, IsParseTree G A b ∧ CompletesSlice b.yield σ i.val j.val) ∧
      ∀ t, X A = some t →
        t.IsDisjointForest ∧
        ∀ b, b ∈ t.allTrees ↔ IsParseTree G A b ∧ CompletesSlice b.yield σ i.val j.val)

private theorem forestMatMul_eq_empty_of_upper {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (ForestMap T G.NT))
    (hupper : ∀ i j, j ≤ i → M i j = emptyForestMap)
    {i j : Fin m} (hij : j.val ≤ i.val + 1) :
    forestMatMul G M M i j = emptyForestMap := by
  have hzero : ∀ k : Fin m, forestMul G (M i k) (M k j) = emptyForestMap := by
    intro k
    by_cases hki : k ≤ i
    · rw [hupper i k hki, forestMul_empty_left]
    · have hjk : j ≤ k := by
        have hik : i.val < k.val := lt_of_not_ge hki
        change j.val ≤ k.val
        omega
      rw [hupper k j hjk, forestMul_empty_right]
  have hfold : ∀ (ks : List (Fin m)),
      ks.foldl (fun acc k ↦ forestAdd acc (forestMul G (M i k) (M k j))) emptyForestMap =
        emptyForestMap := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      rw [List.foldl_cons, hzero k, forestAdd_empty_right, ih]
  exact hfold (List.finRange m)

/-- Every iterate `forestIter G σ t` is strictly upper-triangular. -/
theorem forestIter_eq_empty_of_le {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (σ : Fin n → Option T)
    (t : ℕ) {i j : Fin (n + 1)} (hij : j ≤ i) :
    forestIter G σ t i j = emptyForestMap := by
  induction t generalizing i j with
  | zero =>
    simp only [forestIter, Function.iterate_zero, id_eq, forestMatInit]
    have hne : ¬ (i.val + 1 = j.val) := by
      have : j.val ≤ i.val := hij
      omega
    simp [hne]
  | succ t ih =>
    rw [forestIter, Function.iterate_succ_apply']
    change forestAdd (forestMatInit G σ i j)
      (forestMatMul G (forestIter G σ t) (forestIter G σ t) i j) = emptyForestMap
    have hinit : forestMatInit G σ i j = emptyForestMap := by
      simp only [forestMatInit]
      have hne : ¬ (i.val + 1 = j.val) := by have : j.val ≤ i.val := hij; omega
      simp [hne]
    have hmul : forestMatMul G (forestIter G σ t) (forestIter G σ t) i j = emptyForestMap :=
      forestMatMul_eq_empty_of_upper G (forestIter G σ t) (fun _ _ h ↦ ih h)
        (by have : j.val ≤ i.val := hij; omega)
    rw [hinit, hmul, forestAdd_empty_left]

private theorem cellCorrect_init_step {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (σ : Fin n → Option T)
    {i j : Fin (n + 1)} (h1 : i.val + 1 = j.val) :
    CellCorrect G σ i j (forestMatInit G σ i j) := by
  have hiLt : i.val < n := by omega
  have hcell : forestMatInit G σ i j = forestInit G (σ ⟨i.val, hiLt⟩) := by
    simp only [forestMatInit, dite_eq_left h1]
  rw [hcell]
  refine ⟨forestInit_wellFormed G _, ?_, ?_⟩
  · intro hle
    have : j.val ≤ i.val := hle
    omega
  · intro _ A
    have h1parse : ∀ b : BTree (ForestSym T G.NT),
        (IsParseTree G A b ∧ CompletesSlice b.yield σ i.val j.val) ↔
        ∃ a, .leaf A a ∈ G.rules ∧ (∀ c, σ ⟨i.val, hiLt⟩ = some c → a = c) ∧
          b = .branch (.nonterminal A) (.leaf (.terminal a)) (.leaf .eps) := by
      intro b
      constructor
      · rintro ⟨ht, hcomp⟩
        cases ht with
        | leaf hr =>
          rename_i a
          have hy : (BTree.branch (.nonterminal A) (.leaf (.terminal a)) (.leaf .eps)).yield =
              [a] := by simp
          rw [hy, ← h1, completesSlice_singleton_iff hiLt] at hcomp
          exact ⟨a, hr, hcomp, rfl⟩
        | node _ h₁ h₂ =>
          have hlen := hcomp.length_eq
          simp only [BTree.yield_branch, List.length_append] at hlen
          have := List.length_pos_of_ne_nil h₁.yield_ne_nil
          have := List.length_pos_of_ne_nil h₂.yield_ne_nil
          omega
      · rintro ⟨a, hr, hmatch, rfl⟩
        refine ⟨.leaf hr, ?_⟩
        rw [← h1]
        simpa [completesSlice_singleton_iff hiLt] using hmatch
    constructor
    · rw [forestInit_isSome_iff]
      constructor
      · rintro ⟨a, hr, hmatch⟩
        exact ⟨_, (h1parse _).mpr ⟨a, hr, hmatch, rfl⟩⟩
      · rintro ⟨b, hb⟩
        rcases (h1parse b).mp hb with ⟨a, hr, hmatch, -⟩
        exact ⟨a, hr, hmatch⟩
    · intro t ht
      obtain ⟨hroot, hne, hnd⟩ := (forestInit_wellFormed G (σ ⟨i.val, hiLt⟩)).spec ht
      cases t with
      | mk r cs =>
        simp only [ParseForest.root_mk, ParseForest.children_mk] at hroot hne hnd ⊢
        subst hroot
        refine ⟨?_, ?_⟩
        · refine ParseForest.isDisjointForest_mk ?_ ?_
          · intro p hp
            rcases (mem_children_forestInit_iff G ht).mp hp with ⟨a, -, -, rfl⟩
            exact ⟨ParseForest.isDisjointForest_leaf _, ParseForest.isDisjointForest_leaf _⟩
          · intro idx₁ idx₂ hidx₁ hidx₂ hneq b₁ b₂ hb₁ hb₂ hb₁' hb₂'
            rcases (mem_children_forestInit_iff G ht).mp (List.getElem_mem hidx₁) with
              ⟨a₁, -, -, hp₁⟩
            rcases (mem_children_forestInit_iff G ht).mp (List.getElem_mem hidx₂) with
              ⟨a₂, -, -, hp₂⟩
            rw [hp₁] at hb₁
            rw [hp₂] at hb₁'
            simp only [ParseForest.allTrees_leaf, List.mem_singleton] at hb₁ hb₁'
            have haEq : a₁ = a₂ := by
              have : BTree.leaf (ForestSym.terminal (N := G.NT) a₁) =
                  BTree.leaf (.terminal a₂) := hb₁.symm.trans hb₁'
              cases this
              rfl
            subst haEq
            have hgetEq : cs[idx₁]'hidx₁ = cs[idx₂]'hidx₂ := hp₁.trans hp₂.symm
            exact hneq ((List.Nodup.getElem_inj_iff hnd).mp hgetEq)
        · intro b
          rw [ParseForest.mem_allTrees_mk_of_ne_nil hne, h1parse b]
          constructor
          · rintro ⟨p, hp, b₁, hb₁, b₂, hb₂, rfl⟩
            rcases (mem_children_forestInit_iff G ht).mp hp with ⟨a, hr, hmatch, rfl⟩
            simp only [ParseForest.allTrees_leaf, List.mem_singleton] at hb₁ hb₂
            subst hb₁ hb₂
            exact ⟨a, hr, hmatch, rfl⟩
          · rintro ⟨a, hr, hmatch, rfl⟩
            refine ⟨(.leaf (.terminal a), .leaf .eps),
              (mem_children_forestInit_iff G ht).mpr ⟨a, hr, hmatch, rfl⟩,
              .leaf (.terminal a), by simp, .leaf .eps, by simp, rfl⟩

/-- Key bottom-up stabilization and exactness theorem: after `t` steps of `M ↦ M⁰ ⊕ M²`, every cell
`(i, j)` of span `j - i ≤ t + 1` is both frozen (equal to its value at step `j - i - 1`) and
exact (`CellCorrect`). -/
theorem forestIter_stabilizes_and_correct {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (σ : Fin n → Option T) :
    ∀ t (i j : Fin (n + 1)), i < j → j.val - i.val ≤ t + 1 →
      forestIter G σ t i j = forestIter G σ (j.val - i.val - 1) i j ∧
      CellCorrect G σ i j (forestIter G σ t i j)
  | 0, i, j, hij, hspan => by
    have hijv : i.val < j.val := hij
    have h1 : i.val + 1 = j.val := by omega
    have h0 : j.val - i.val - 1 = 0 := by omega
    rw [h0]
    exact ⟨rfl, cellCorrect_init_step G σ h1⟩
  | t + 1, i, j, hij, hspan => by
    have hijv : i.val < j.val := hij
    by_cases h1 : i.val + 1 = j.val
    · have h0 : j.val - i.val - 1 = 0 := by omega
      have hmul : forestMatMul G (forestIter G σ t) (forestIter G σ t) i j = emptyForestMap :=
        forestMatMul_eq_empty_of_upper G (forestIter G σ t)
          (fun _ _ h ↦ forestIter_eq_empty_of_le G σ t h) (by omega)
      have hstep : forestIter G σ (t + 1) i j = forestMatInit G σ i j := by
        rw [forestIter, Function.iterate_succ_apply']
        change forestAdd (forestMatInit G σ i j)
          (forestMatMul G (forestIter G σ t) (forestIter G σ t) i j) = forestMatInit G σ i j
        rw [hmul, forestAdd_empty_right]
      rw [h0, hstep]
      exact ⟨rfl, cellCorrect_init_step G σ h1⟩
    · have hge2 : 2 ≤ j.val - i.val := by omega
      have hinit : forestMatInit G σ i j = emptyForestMap := by
        simp only [forestMatInit, h1, ↓reduceDIte]
      have hstepEq : forestIter G σ (t + 1) i j =
          forestMatMul G (forestIter G σ t) (forestIter G σ t) i j := by
        rw [forestIter, Function.iterate_succ_apply']
        change forestAdd (forestMatInit G σ i j)
          (forestMatMul G (forestIter G σ t) (forestIter G σ t) i j) = _
        rw [hinit, forestAdd_empty_left]
      -- Every strictly intermediate split `k` already stabilized at `t` and at `j - i - 2`.
      set d := j.val - i.val - 2 with hdDef
      have hprevStep : forestIter G σ (j.val - i.val - 1) i j =
          forestMatMul G (forestIter G σ d) (forestIter G σ d) i j := by
        have hsucc : j.val - i.val - 1 = d + 1 := by omega
        rw [hsucc, forestIter, Function.iterate_succ_apply']
        change forestAdd (forestMatInit G σ i j)
          (forestMatMul G (forestIter G σ d) (forestIter G σ d) i j) = _
        rw [hinit, forestAdd_empty_left]
      have htermEq : ∀ k : Fin (n + 1),
          forestMul G (forestIter G σ t i k) (forestIter G σ t k j) =
          forestMul G (forestIter G σ d i k) (forestIter G σ d k j) := by
        intro k
        by_cases hik : i < k
        · by_cases hkj : k < j
          · have hikv : i.val < k.val := hik
            have hkjv : k.val < j.val := hkj
            have hL1 := (forestIter_stabilizes_and_correct G σ t i k hik (by omega)).1
            have hR1 := (forestIter_stabilizes_and_correct G σ t k j hkj (by omega)).1
            have hL2 := (forestIter_stabilizes_and_correct G σ d i k hik (by omega)).1
            have hR2 := (forestIter_stabilizes_and_correct G σ d k j hkj (by omega)).1
            rw [hL1, hR1, hL2, hR2]
          · rw [forestIter_eq_empty_of_le G σ t (le_of_not_gt hkj),
              forestIter_eq_empty_of_le G σ d (le_of_not_gt hkj),
              forestMul_empty_right, forestMul_empty_right]
        · rw [forestIter_eq_empty_of_le G σ t (le_of_not_gt hik),
            forestIter_eq_empty_of_le G σ d (le_of_not_gt hik),
            forestMul_empty_left, forestMul_empty_left]
      have hstab : forestIter G σ (t + 1) i j = forestIter G σ (j.val - i.val - 1) i j := by
        rw [hstepEq, hprevStep]
        simp only [forestMatMul, htermEq]
      refine ⟨hstab, ?_⟩
      -- Prove `CellCorrect` for `forestIter G σ (t + 1) i j`.
      rw [hstepEq]
      have hwf : ForestMapWellFormed
          (forestMatMul G (forestIter G σ t) (forestIter G σ t) i j) :=
        foldl_forestAdd_wellFormed
          (fun k ↦ forestMul G (forestIter G σ t i k) (forestIter G σ t k j))
          (List.finRange (n + 1))
          (fun k _ ↦ forestMul_wellFormed G _ _)
          forestMapWellFormed_empty
      refine ⟨hwf, ?_, ?_⟩
      · intro hle
        exact absurd hij (not_lt_of_ge hle)
      · intro _ A
        -- Split characterization of valid parse trees on span `[i, j)` of length `≥ 2`.
        have hparseSplit : ∀ b : BTree (ForestSym T G.NT),
            (IsParseTree G A b ∧ CompletesSlice b.yield σ i.val j.val) ↔
            ∃ k : Fin (n + 1), i < k ∧ k < j ∧
              ∃ B C b₁ b₂, .node A B C ∈ G.rules ∧
                IsParseTree G B b₁ ∧ CompletesSlice b₁.yield σ i.val k.val ∧
                IsParseTree G C b₂ ∧ CompletesSlice b₂.yield σ k.val j.val ∧
                b = .branch (.nonterminal A) b₁ b₂ := by
          intro b
          constructor
          · rintro ⟨ht, hcomp⟩
            cases ht with
            | leaf _ =>
              have hlen := hcomp.length_eq
              simp at hlen
              omega
            | @node _ B C b₁ b₂ hr h₁ h₂ =>
              rw [BTree.yield_branch, completesSlice_append_iff (le_of_lt hijv)] at hcomp
              rcases hcomp with ⟨kv, hikv, hkvj, hc₁, hc₂⟩
              have hb₁Pos : 0 < b₁.yield.length := List.length_pos_of_ne_nil h₁.yield_ne_nil
              have hb₂Pos : 0 < b₂.yield.length := List.length_pos_of_ne_nil h₂.yield_ne_nil
              have hkLt : kv < n + 1 := by omega
              let k : Fin (n + 1) := ⟨kv, hkLt⟩
              refine ⟨k, ?_, ?_, B, C, b₁, b₂, hr, h₁, hc₁, h₂, hc₂, rfl⟩
              · change i.val < kv; have := hc₁.length_eq; omega
              · change kv < j.val; have := hc₂.length_eq; omega
          · rintro ⟨k, hik, hkj, B, C, b₁, b₂, hr, h₁, hc₁, h₂, hc₂, rfl⟩
            refine ⟨.node hr h₁ h₂, ?_⟩
            rw [BTree.yield_branch, completesSlice_append_iff (le_of_lt hijv)]
            exact ⟨k.val, le_of_lt hik, le_of_lt hkj, hc₁, hc₂⟩
        -- Helper: every child pair in `(forestMatMul M M i j) A` comes from a unique `(k, B, C)`.
        have hchildSpec : ∀ {T₀ : ParseForest (ForestSym T G.NT)},
            forestMatMul G (forestIter G σ t) (forestIter G σ t) i j A = some T₀ →
            ∀ p, p ∈ T₀.children ↔
              ∃ k : Fin (n + 1), i < k ∧ k < j ∧
                ∃ B C tx tz, .node A B C ∈ G.rules ∧
                  forestIter G σ t i k B = some tx ∧
                  forestIter G σ t k j C = some tz ∧ p = (tx, tz) := by
          intro T₀ hT₀ p
          have hT₀' :
              (List.finRange (n + 1)).foldl
                (fun acc k ↦ forestAdd acc (forestMul G (forestIter G σ t i k)
                  (forestIter G σ t k j))) emptyForestMap A = some T₀ := hT₀
          rw [mem_children_foldl_forestAdd_iff _ _ _ _ hT₀']
          simp only [emptyForestMap_lookup, reduceCtorEq, false_and, exists_false, false_or,
            List.mem_finRange, true_and]
          constructor
          · rintro ⟨k, tk, htk, hp⟩
            rcases (mem_children_forestMul_iff G htk).mp hp with ⟨B, C, tx, tz, hr, hX, hZ, rfl⟩
            have hik : i < k := by
              by_contra h
              rw [forestIter_eq_empty_of_le G σ t (le_of_not_gt h)] at hX
              cases hX
            have hkj : k < j := by
              by_contra h
              rw [forestIter_eq_empty_of_le G σ t (le_of_not_gt h)] at hZ
              cases hZ
            exact ⟨k, hik, hkj, B, C, tx, tz, hr, hX, hZ, rfl⟩
          · rintro ⟨k, _, _, B, C, tx, tz, hr, hX, hZ, rfl⟩
            have hsome : (forestMul G (forestIter G σ t i k) (forestIter G σ t k j) A).isSome :=
              (forestMul_isSome_iff G _ _ A).mpr ⟨B, C, tx, tz, hr, hX, hZ⟩
            obtain ⟨tk, htk⟩ := Option.isSome_iff_exists.mp hsome
            exact ⟨k, tk, htk,
              (mem_children_forestMul_iff G htk).mpr ⟨B, C, tx, tz, hr, hX, hZ, rfl⟩⟩
        constructor
        · rw [forestMatMul, foldl_forestAdd_isSome_iff]
          simp only [emptyForestMap_lookup, Option.isSome_none, Bool.false_eq_true, false_or,
            List.mem_finRange, true_and]
          constructor
          · rintro ⟨k, hsome⟩
            rcases (forestMul_isSome_iff G _ _ A).mp hsome with ⟨B, C, tx, tz, hr, hX, hZ⟩
            have hik : i < k := by
              by_contra h
              rw [forestIter_eq_empty_of_le G σ t (le_of_not_gt h)] at hX
              cases hX
            have hkj : k < j := by
              by_contra h
              rw [forestIter_eq_empty_of_le G σ t (le_of_not_gt h)] at hZ
              cases hZ
            have hcorrL := (forestIter_stabilizes_and_correct G σ t i k hik
              (by have : i.val < k.val := hik; have : k.val < j.val := hkj; omega)).2
            have hcorrR := (forestIter_stabilizes_and_correct G σ t k j hkj
              (by have : i.val < k.val := hik; have : k.val < j.val := hkj; omega)).2
            obtain ⟨b₁, hb₁⟩ := (hcorrL.2.2 hik B).1.mp (by simp [hX])
            obtain ⟨b₂, hb₂⟩ := (hcorrR.2.2 hkj C).1.mp (by simp [hZ])
            exact ⟨.branch (.nonterminal A) b₁ b₂,
              (hparseSplit _).mpr ⟨k, hik, hkj, B, C, b₁, b₂, hr, hb₁.1, hb₁.2, hb₂.1, hb₂.2, rfl⟩⟩
          · rintro ⟨b, hb⟩
            rcases (hparseSplit b).mp hb with
              ⟨k, hik, hkj, B, C, b₁, b₂, hr, h₁, hc₁, h₂, hc₂, -⟩
            have hcorrL := (forestIter_stabilizes_and_correct G σ t i k hik
              (by have : i.val < k.val := hik; have : k.val < j.val := hkj; omega)).2
            have hcorrR := (forestIter_stabilizes_and_correct G σ t k j hkj
              (by have : i.val < k.val := hik; have : k.val < j.val := hkj; omega)).2
            obtain ⟨tx, hX⟩ := Option.isSome_iff_exists.mp
              ((hcorrL.2.2 hik B).1.mpr ⟨b₁, h₁, hc₁⟩)
            obtain ⟨tz, hZ⟩ := Option.isSome_iff_exists.mp
              ((hcorrR.2.2 hkj C).1.mpr ⟨b₂, h₂, hc₂⟩)
            exact ⟨k, (forestMul_isSome_iff G _ _ A).mpr ⟨B, C, tx, tz, hr, hX, hZ⟩⟩
        · intro T₀ hT₀
          obtain ⟨hroot, hne, hnd⟩ := hwf.spec hT₀
          cases T₀ with
          | mk r cs =>
            simp only [ParseForest.root_mk, ParseForest.children_mk] at hroot hne hnd ⊢
            subst hroot
            refine ⟨?_, ?_⟩
            · refine ParseForest.isDisjointForest_mk ?_ ?_
              · intro p hp
                rcases (hchildSpec hT₀ p).mp hp with
                  ⟨k, hik, hkj, B, C, tx, tz, -, hX, hZ, rfl⟩
                have hcorrL := (forestIter_stabilizes_and_correct G σ t i k hik
                  (by have : i.val < k.val := hik; have : k.val < j.val := hkj; omega)).2
                have hcorrR := (forestIter_stabilizes_and_correct G σ t k j hkj
                  (by have : i.val < k.val := hik; have : k.val < j.val := hkj; omega)).2
                exact ⟨((hcorrL.2.2 hik B).2 tx hX).1, ((hcorrR.2.2 hkj C).2 tz hZ).1⟩
              · intro idx₁ idx₂ hidx₁ hidx₂ hneq b₁ b₂ hb₁ hb₂ hb₁' hb₂'
                rcases (hchildSpec hT₀ _).mp (List.getElem_mem hidx₁) with
                  ⟨k₁, hik₁, hk₁j, B₁, C₁, tx₁, tz₁, -, hX₁, hZ₁, hp₁⟩
                rcases (hchildSpec hT₀ _).mp (List.getElem_mem hidx₂) with
                  ⟨k₂, hik₂, hk₂j, B₂, C₂, tx₂, tz₂, -, hX₂, hZ₂, hp₂⟩
                rw [hp₁] at hb₁ hb₂
                rw [hp₂] at hb₁' hb₂'
                have hcorrL₁ := (forestIter_stabilizes_and_correct G σ t i k₁ hik₁
                  (by have : i.val < k₁.val := hik₁; have : k₁.val < j.val := hk₁j; omega)).2
                have hcorrR₁ := (forestIter_stabilizes_and_correct G σ t k₁ j hk₁j
                  (by have : i.val < k₁.val := hik₁; have : k₁.val < j.val := hk₁j; omega)).2
                have hcorrL₂ := (forestIter_stabilizes_and_correct G σ t i k₂ hik₂
                  (by have : i.val < k₂.val := hik₂; have : k₂.val < j.val := hk₂j; omega)).2
                have hcorrR₂ := (forestIter_stabilizes_and_correct G σ t k₂ j hk₂j
                  (by have : i.val < k₂.val := hik₂; have : k₂.val < j.val := hk₂j; omega)).2
                obtain ⟨hparseB₁, hsliceB₁⟩ := ((hcorrL₁.2.2 hik₁ B₁).2 tx₁ hX₁).2 b₁ |>.mp hb₁
                obtain ⟨hparseB₂, hsliceB₂⟩ := ((hcorrL₂.2.2 hik₂ B₂).2 tx₂ hX₂).2 b₁ |>.mp hb₁'
                obtain ⟨hparseC₁, -⟩ := ((hcorrR₁.2.2 hk₁j C₁).2 tz₁ hZ₁).2 b₂ |>.mp hb₂
                obtain ⟨hparseC₂, -⟩ := ((hcorrR₂.2.2 hk₂j C₂).2 tz₂ hZ₂).2 b₂ |>.mp hb₂'
                have hBEq : B₁ = B₂ := by
                  have := hparseB₁.root_eq.symm.trans hparseB₂.root_eq
                  cases this; rfl
                have hCEq : C₁ = C₂ := by
                  have := hparseC₁.root_eq.symm.trans hparseC₂.root_eq
                  cases this; rfl
                have hkEq : k₁ = k₂ := by
                  apply Fin.ext
                  have hlen₁ := hsliceB₁.length_eq
                  have hlen₂ := hsliceB₂.length_eq
                  have : i.val < k₁.val := hik₁
                  have : i.val < k₂.val := hik₂
                  omega
                subst hBEq hCEq hkEq
                have htxEq : tx₁ = tx₂ := Option.some.inj (hX₁.symm.trans hX₂)
                have htzEq : tz₁ = tz₂ := Option.some.inj (hZ₁.symm.trans hZ₂)
                subst htxEq htzEq
                exact hneq ((List.Nodup.getElem_inj_iff hnd).mp (hp₁.trans hp₂.symm))
            · intro b
              rw [ParseForest.mem_allTrees_mk_of_ne_nil hne, hparseSplit b]
              constructor
              · rintro ⟨p, hp, b₁, hb₁, b₂, hb₂, rfl⟩
                rcases (hchildSpec hT₀ p).mp hp with
                  ⟨k, hik, hkj, B, C, tx, tz, hr, hX, hZ, rfl⟩
                have hcorrL := (forestIter_stabilizes_and_correct G σ t i k hik
                  (by have : i.val < k.val := hik; have : k.val < j.val := hkj; omega)).2
                have hcorrR := (forestIter_stabilizes_and_correct G σ t k j hkj
                  (by have : i.val < k.val := hik; have : k.val < j.val := hkj; omega)).2
                obtain ⟨h₁, hc₁⟩ := ((hcorrL.2.2 hik B).2 tx hX).2 b₁ |>.mp hb₁
                obtain ⟨h₂, hc₂⟩ := ((hcorrR.2.2 hkj C).2 tz hZ).2 b₂ |>.mp hb₂
                exact ⟨k, hik, hkj, B, C, b₁, b₂, hr, h₁, hc₁, h₂, hc₂, rfl⟩
              · rintro ⟨k, hik, hkj, B, C, b₁, b₂, hr, h₁, hc₁, h₂, hc₂, rfl⟩
                have hcorrL := (forestIter_stabilizes_and_correct G σ t i k hik
                  (by have : i.val < k.val := hik; have : k.val < j.val := hkj; omega)).2
                have hcorrR := (forestIter_stabilizes_and_correct G σ t k j hkj
                  (by have : i.val < k.val := hik; have : k.val < j.val := hkj; omega)).2
                obtain ⟨tx, hX⟩ := Option.isSome_iff_exists.mp
                  ((hcorrL.2.2 hik B).1.mpr ⟨b₁, h₁, hc₁⟩)
                obtain ⟨tz, hZ⟩ := Option.isSome_iff_exists.mp
                  ((hcorrR.2.2 hkj C).1.mpr ⟨b₂, h₂, hc₂⟩)
                have hb₁ : b₁ ∈ tx.allTrees :=
                  ((hcorrL.2.2 hik B).2 tx hX).2 b₁ |>.mpr ⟨h₁, hc₁⟩
                have hb₂ : b₂ ∈ tz.allTrees :=
                  ((hcorrR.2.2 hkj C).2 tz hZ).2 b₂ |>.mpr ⟨h₂, hc₂⟩
                exact ⟨(tx, tz),
                  (hchildSpec hT₀ _).mpr ⟨k, hik, hkj, B, C, tx, tz, hr, hX, hZ, rfl⟩,
                  b₁, hb₁, b₂, hb₂, rfl⟩

/-- Every entry of `forestFix G σ` satisfies `CellCorrect`. -/
theorem forestFix_cellCorrect {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (σ : Fin n → Option T)
    (i j : Fin (n + 1)) :
    CellCorrect G σ i j (forestFix G σ i j) := by
  by_cases hij : i < j
  · exact (forestIter_stabilizes_and_correct G σ n i j hij (by omega)).2
  · have hle : j ≤ i := le_of_not_gt hij
    have hempty : forestFix G σ i j = emptyForestMap := forestIter_eq_empty_of_le G σ n hle
    rw [hempty]
    exact ⟨forestMapWellFormed_empty, fun _ ↦ rfl, fun h ↦ absurd h hij⟩

/-- Fixed-point equation `M_∞ = M⁰ ⊕ M_∞²` for `forestFix` (`main.tex:592,645`). -/
theorem forestFix_eq_init_add_sq {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (σ : Fin n → Option T) :
    forestFix G σ = forestMatStep G σ (forestFix G σ) := by
  have hsucc : forestMatStep G σ (forestFix G σ) = forestIter G σ (n + 1) :=
    (Function.iterate_succ_apply' (forestMatStep G σ) n (forestMatInit G σ)).symm
  rw [hsucc]
  funext i j
  by_cases hij : i < j
  · have h1 := (forestIter_stabilizes_and_correct G σ n i j hij (by omega)).1
    have h2 := (forestIter_stabilizes_and_correct G σ (n + 1) i j hij (by omega)).1
    exact h1.trans h2.symm
  · have hle : j ≤ i := le_of_not_gt hij
    exact (forestIter_eq_empty_of_le G σ n hle).trans
      (forestIter_eq_empty_of_le G σ (n + 1) hle).symm

/-- Fixed-point equation `M_∞ = M_∞ ⊕ M_∞²` for `forestFix` (`main.tex:552,592`). -/
theorem forestFix_eq_add_sq {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (σ : Fin n → Option T) :
    forestMatAdd (forestFix G σ) (forestMatMul G (forestFix G σ) (forestFix G σ)) =
      forestFix G σ := by
  funext i j
  change forestAdd (forestFix G σ i j)
    (forestMatMul G (forestFix G σ) (forestFix G σ) i j) = forestFix G σ i j
  by_cases h1 : j.val ≤ i.val + 1
  · have hmul : forestMatMul G (forestFix G σ) (forestFix G σ) i j = emptyForestMap :=
      forestMatMul_eq_empty_of_upper G (forestFix G σ)
        (fun _ _ h ↦ forestIter_eq_empty_of_le G σ n h) h1
    rw [hmul, forestAdd_empty_right]
  · have hinit : forestMatInit G σ i j = emptyForestMap := by
      simp only [forestMatInit]
      have hne : ¬ (i.val + 1 = j.val) := by omega
      simp [hne]
    have hfix : forestFix G σ i j = forestMatMul G (forestFix G σ) (forestFix G σ) i j := by
      have hstep := congrFun (congrFun (forestFix_eq_init_add_sq G σ) i) j
      change forestFix G σ i j =
        forestAdd (forestMatInit G σ i j)
          (forestMatMul G (forestFix G σ) (forestFix G σ) i j) at hstep
      rwa [hinit, forestAdd_empty_left] at hstep
    rw [← hfix, (forestFix_cellCorrect G σ i j).1.add_self]

/-- Nonemptiness equivalence (`main.tex:606`): for a nonempty porous string `σ : Fin n → Option T`,
the top-right start-symbol entry `Λ*_σ ∘ S` is present iff the BCFL `H(σ) ∩ L(G)` is nonempty. -/
theorem bcflForest_isSome_iff {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (hn : 0 < n)
    (σ : Fin n → Option T) :
    (bcflForest G σ).isSome ↔ (bcfl G σ).Nonempty := by
  have hlt : (0 : Fin (n + 1)) < Fin.last n := by change 0 < n; exact hn
  have hcorr := (forestFix_cellCorrect G σ 0 (Fin.last n)).2.2 hlt G.initial
  rw [bcflForest, forestTopRight, hcorr.1]
  constructor
  · rintro ⟨b, hb, hcomp⟩
    refine ⟨b.yield, (mem_bcfl_iff).mpr ⟨?_, hcomp⟩⟩
    rw [ContextFreeGrammar.mem_language_iff, G.toCFG_initial]
    exact hb.derives_yield
  · rintro ⟨w, hw⟩
    have hw' : w ∈ bcfl G σ := hw
    rw [mem_bcfl_iff, ContextFreeGrammar.mem_language_iff, G.toCFG_initial] at hw'
    have hwNe : w ≠ [] :=
      List.ne_nil_of_length_pos (by have := hw'.2.length_eq; simpa using this.symm ▸ hn)
    obtain ⟨b, hb, rfl⟩ := exists_isParseTree_of_derives hwNe hw'.1
    exact ⟨b, hb, hw'.2⟩

/-- Main soundness, completeness, and duplicate-freeness theorem for `bcflForest`
(`main.tex:592-606,752`): when `Λ*_σ ∘ S = some T`, `T` is a disjoint parse forest whose decoded
trees are *exact*ly the valid CNF parse trees of `G` whose yields complete `σ`. -/
theorem bcflForest_sound_and_complete {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (hn : 0 < n)
    (σ : Fin n → Option T) {F : ParseForest (ForestSym T G.NT)}
    (hF : bcflForest G σ = some F) :
    F.IsDisjointForest ∧
      ∀ b, b ∈ F.allTrees ↔
        IsParseTree G G.initial b ∧ ∃ σ' ∈ completionSet σ, b.yield = List.ofFn σ' := by
  have hlt : (0 : Fin (n + 1)) < Fin.last n := by change 0 < n; exact hn
  have hcorr := ((forestFix_cellCorrect G σ 0 (Fin.last n)).2.2 hlt G.initial).2 F hF
  refine ⟨hcorr.1, fun b ↦ ?_⟩
  rw [hcorr.2 b]
  simp only [Fin.val_zero, Fin.val_last, completesSlice_zero_iff]
  constructor
  · rintro ⟨ht, σ', hσ', hy⟩
    exact ⟨ht, σ', hσ', hy.symm⟩
  · rintro ⟨ht, σ', hσ', hy⟩
    exact ⟨ht, σ', hσ', hy.symm⟩

/-- Exact-width property (`main.tex:635`): every tree contained in `bcflForest G σ = some F`
necessarily has yield length `n`. -/
theorem bcflForest_exact_width {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (hn : 0 < n)
    (σ : Fin n → Option T) {F : ParseForest (ForestSym T G.NT)}
    (hF : bcflForest G σ = some F) {b : BTree (ForestSym T G.NT)} (hb : b ∈ F.allTrees) :
    b.yield.length = n := by
  obtain ⟨-, σ', -, hy⟩ := ((bcflForest_sound_and_complete G hn σ hF).2 b).mp hb
  simp [hy]

/-- Exact tree-counting theorem (`main.tex:692-700`): `F.treeCount` equals the cardinality of the
finite set of all valid CNF parse trees completing `σ`. -/
theorem bcflForest_card_eq_treeCount {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (hn : 0 < n)
    (σ : Fin n → Option T) {F : ParseForest (ForestSym T G.NT)}
    (hF : bcflForest G σ = some F) :
    F.allTrees.toFinset.card = F.treeCount :=
  (bcflForest_sound_and_complete G hn σ hF).1.card_toFinset

/-- Chomsky–Schützenberger enumeration special case (`main.tex:746`): when `G` is unambiguous
(each yield admits at most one parse tree rooted at `G.initial`) and `σ` consists solely of holes,
`F.treeCount` equals the exact number of length-`n` words in `L(G)`. -/
theorem bcflForest_unambiguous_allHoles_card {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (hn : 0 < n)
    (hunambig : ∀ t₁ t₂, IsParseTree G G.initial t₁ → IsParseTree G G.initial t₂ →
      t₁.yield = t₂.yield → t₁ = t₂)
    {F : ParseForest (ForestSym T G.NT)}
    (hF : bcflForest G (fun _ : Fin n ↦ none) = some F) :
    (F.allTrees.map BTree.yield).Nodup ∧
      (∀ w, w ∈ F.allTrees.map BTree.yield ↔ w ∈ G.toCFG.language ∧ w.length = n) ∧
      (F.allTrees.map BTree.yield).toFinset.card = F.treeCount := by
  obtain ⟨hnd, hmem⟩ := bcflForest_sound_and_complete G hn (fun _ : Fin n ↦ none) hF
  have hmapNd : (F.allTrees.map BTree.yield).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd.nodup]
    intro t₁ ht₁ t₂ ht₂ hy
    exact hunambig t₁ t₂ ((hmem t₁).mp ht₁).1 ((hmem t₂).mp ht₂).1 hy
  refine ⟨hmapNd, ?_, ?_⟩
  · intro w
    simp only [List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨hparse, σ', -, hy⟩ := (hmem t).mp ht
      refine ⟨?_, by simp [hy]⟩
      rw [ContextFreeGrammar.mem_language_iff, G.toCFG_initial]
      exact hparse.derives_yield
    · rintro ⟨hw, hlen⟩
      have hwNe : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [ContextFreeGrammar.mem_language_iff, G.toCFG_initial] at hw
      obtain ⟨t, ht, hy⟩ := exists_isParseTree_of_derives hwNe hw
      refine ⟨t, (hmem t).mpr ⟨ht, fun i ↦ w[i.val]'(by omega), by simp, ?_⟩, hy⟩
      rw [hy]
      apply List.ext_getElem
      · simp [hlen]
      · intro k hk₁ hk₂
        simp
  · rw [List.toFinset_card_of_nodup hmapNd, List.length_map, ParseForest.allTrees_length]

/-! ### Formalization Note: Naive Accumulating `M ↦ M ⊕ M²` Iteration Over `𝕋₃` Overcounts -/

/-- Naive accumulating matrix step `M ↦ M ⊕ M²` applied directly over `𝕋₃`. -/
@[expose] def naiveForestStep {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (ForestMap T G.NT)) :
    Matrix (Fin m) (Fin m) (ForestMap T G.NT) :=
  forestMatAdd M (forestMatMul G M M)

/-- The `t`-th iterate of naive `M ↦ M ⊕ M²` over `𝕋₃` starting from `M⁰`. -/
@[expose] def naiveForestIter {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] {n : ℕ} (σ : Fin n → Option T) (t : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ForestMap T G.NT) :=
  (naiveForestStep G)^[t] (forestMatInit G σ)

/-- The standard Catalan binary-tree CNF grammar `S → S S | a` over a singleton alphabet `Unit`. -/
abbrev catalanCNF : ChomskyNormalFormGrammar Unit where
  NT := Unit
  initial := ()
  rules := [.node () () (), .leaf () ()]
  nilRule := false
  initial_notMem_output := by intro h; cases h

/-- Concrete counterexample for naive `M ↦ M ⊕ M²` iteration over `𝕋₃` (`main.tex:552,592` vs
bottom-up construction `main.tex:645`): on the Catalan CNF grammar `S → S S | a` and the length-5
string `aaaaa`, the bottom-up / `M ↦ M⁰ ⊕ M²` fixed point `bcflForest` gives the exact Catalan tree
count `C₄ = 14` with zero duplicate trees, whereas naive `M ↦ M ⊕ M²` retains partial intermediate
`𝕋₂` subtrees at step `t = 2, 3`, yielding count `16 ≠ 14` and violating `IsDisjointForest`. -/
theorem naiveForestIter_catalan_overcounts :
    let σ₅ : Fin 5 → Option Unit := fun _ ↦ some ()
    ∃ F_exact F_naive : ParseForest (ForestSym Unit Unit),
      bcflForest catalanCNF σ₅ = some F_exact ∧
      naiveForestIter catalanCNF σ₅ 5 0 (Fin.last 5) () = some F_naive ∧
      F_exact.treeCount = 14 ∧
      F_exact.IsDisjointForest ∧
      F_naive.treeCount = 16 ∧
      ¬ F_naive.IsDisjointForest := by
  intro σ₅
  have hExSome : (bcflForest catalanCNF σ₅).isSome := by
    refine (bcflForest_isSome_iff catalanCNF (by omega) σ₅).mpr ?_
    refine ⟨List.replicate 5 (), (mem_bcfl_iff).mpr ⟨?_, ?_⟩⟩
    · have h1 : catalanCNF.toCFG.Derives [.nonterminal ()] ([()].map .terminal) :=
        (catalanCNF.derives_iff_of_ne_nil (by simp)).mpr (Or.inl ⟨(), rfl, by simp⟩)
      have h2 : catalanCNF.toCFG.Derives [.nonterminal ()] (([(), ()] : List Unit).map .terminal) :=
        (catalanCNF.derives_iff_of_ne_nil (by simp)).mpr
          (Or.inr ⟨(), (), [()], [()], by simp, by simp, by simp, rfl, h1, h1⟩)
      have h3 : catalanCNF.toCFG.Derives [.nonterminal ()]
          (([(), (), ()] : List Unit).map .terminal) :=
        (catalanCNF.derives_iff_of_ne_nil (by simp)).mpr
          (Or.inr ⟨(), (), [()], [(), ()], by simp, by simp, by simp, rfl, h1, h2⟩)
      have h5 : catalanCNF.toCFG.Derives [.nonterminal ()]
          ((List.replicate 5 ()).map .terminal) :=
        (catalanCNF.derives_iff_of_ne_nil (by simp)).mpr
          (Or.inr ⟨(), (), [(), ()], [(), (), ()], by simp, by simp, by simp, rfl, h2, h3⟩)
      exact h5
    · rw [completesSlice_iff]
      refine ⟨by simp, ?_⟩
      intro _ _ _ a _
      exact Subsingleton.elim _ _
  obtain ⟨F_exact, hF_exact⟩ := Option.isSome_iff_exists.mp hExSome
  have hNaiveEq : ∃ F_naive, naiveForestIter catalanCNF σ₅ 5 0 (Fin.last 5) () = some F_naive ∧
      F_naive.treeCount = 16 ∧ ¬ F_naive.IsDisjointForest := by
    cases hN : naiveForestIter catalanCNF σ₅ 5 0 (Fin.last 5) () with
    | none =>
      have h16 : (naiveForestIter catalanCNF σ₅ 5 0 (Fin.last 5) ()).map ParseForest.treeCount =
          some 16 := by decide
      rw [hN] at h16
      cases h16
    | some F_naive =>
      refine ⟨F_naive, rfl, ?_, ?_⟩
      · have h16 : (naiveForestIter catalanCNF σ₅ 5 0 (Fin.last 5) ()).map ParseForest.treeCount =
            some 16 := by decide
        rw [hN] at h16
        exact Option.some.inj h16
      · intro hnd
        let leafTree : BTree (ForestSym Unit Unit) :=
          .branch (.nonterminal ()) (.leaf (.terminal ())) (.leaf .eps)
        let pairTree : BTree (ForestSym Unit Unit) :=
          .branch (.nonterminal ()) leafTree leafTree
        let dupTree : BTree (ForestSym Unit Unit) :=
          .branch (.nonterminal ()) leafTree (.branch (.nonterminal ()) pairTree pairTree)
        have hcnt2 :
            ((naiveForestIter catalanCNF σ₅ 5 0 (Fin.last 5) ()).map
              (fun t ↦ t.allTrees.count dupTree)) = some 2 := by decide
        rw [hN] at hcnt2
        have h2 : F_naive.allTrees.count dupTree = 2 := Option.some.inj hcnt2
        have hle1 : F_naive.allTrees.count dupTree ≤ 1 := List.nodup_iff_count_le_one.mp hnd.nodup _
        omega
  obtain ⟨F_naive, hF_naive, hNaiveCnt, hNaiveNotDisj⟩ := hNaiveEq
  have hExCnt : F_exact.treeCount = 14 := by
    have h14 : (bcflForest catalanCNF σ₅).map ParseForest.treeCount = some 14 := by decide
    rw [hF_exact] at h14
    exact Option.some.inj h14
  exact ⟨F_exact, F_naive, hF_exact, hF_naive, hExCnt,
    (bcflForest_sound_and_complete catalanCNF (by omega) σ₅ hF_exact).1,
    hNaiveCnt, hNaiveNotDisj⟩

end Papers.arxiv_2408_01849
