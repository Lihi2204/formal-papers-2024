module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Shirmohammadzadeh Maleki, "Natural
   Deduction systems for some weak Subintuitionistic Logics", arXiv:2412.00459,
   https://arxiv.org/abs/2412.00459. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00459.NatDed

/-!
# Segments and Formula Occurrences in Natural Deduction Trees

Formalizes Definition 4.4 (segments of formula occurrences in a natural deduction derivation) of
Fatemeh Shirmohammadzadeh Maleki, *Natural Deduction systems for some weak Subintuitionistic
Logics* (`arXiv:2412.00459v1`), under standard Lean axioms over an arbitrary propositional variable
carrier `P : Type u`.

Every formula occurrence in a derivation tree `d : NatDedDeriv L Δ B` corresponds to a unique
tree-position `NatDedDeriv.Occurrence d` addressed by its child-index path from the root `d`.
Using tree positions rather than bare subderivation values distinguishes occurrences of identical
subtrees appearing in both minor-premise and non-minor positions of `(\vee E)`.

## Main declarations

- `Papers.arxiv_2412_00459.SubderivNode`, `Papers.arxiv_2412_00459.NatDedDeriv.toNode`,
  `Papers.arxiv_2412_00459.NatDedDeriv.children`,
  `Papers.arxiv_2412_00459.NatDedDeriv.subderivAt`.
- `Papers.arxiv_2412_00459.NatDedDeriv.Occurrence` with `.node`, `.ctx`, `.formula`, `.deriv`,
  `.root`, `.step`, `.mapSub`, `.orElimMaj`, `.orElimMinLeft`, `.orElimMinRight`.
- `Papers.arxiv_2412_00459.NatDedDeriv.Occurrence.IsMinorPremiseOf`,
  `Papers.arxiv_2412_00459.NatDedDeriv.Occurrence.IsMinorPremiseIn`,
  `Papers.arxiv_2412_00459.NatDedDeriv.IsSegment`.
- API and duplicated-subtree checks: `NatDedDeriv.isSegment_singleton_iff`,
  `NatDedDeriv.isSegment_singleton_root`, `NatDedDeriv.isSegment_pair_orElim_left`,
  `NatDedDeriv.isSegment_pair_orElim_right`, `NatDedDeriv.isSegment_map_step`, and unit tests
  distinguishing identical subderivations across minor and non-minor positions.

## Source correspondence

- `Final-natural_deduction.tex` (Section 4, Definition 4.4,
  lines 807–816): `NatDedDeriv.Occurrence`, `NatDedDeriv.Occurrence.IsMinorPremiseOf`,
  `NatDedDeriv.Occurrence.IsMinorPremiseIn`, `NatDedDeriv.IsSegment`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_00459

universe u

/-- Sigma-bundled subderivation node `(Δ, C, d)` in subintuitionistic logic `L` over `P`. -/
abbrev SubderivNode (L : SubintLogic) (P : Type u) : Type u :=
  Σ (Δ : Set (IntFormula P)) (C : IntFormula P), NatDedDeriv L Δ C

namespace NatDedDeriv
variable {P : Type u} {L : SubintLogic}

/-- Bundles `d : NatDedDeriv L Δ C` as a `SubderivNode L P`. -/
@[expose] def toNode {Δ : Set (IntFormula P)} {C : IntFormula P} (d : NatDedDeriv L Δ C) :
    SubderivNode L P := ⟨Δ, C, d⟩
/-- Definitional unfolding of `NatDedDeriv.toNode`. -/
lemma toNode_def {Δ : Set (IntFormula P)} {C : IntFormula P} (d : NatDedDeriv L Δ C) :
    d.toNode = ⟨Δ, C, d⟩ := rfl

/-- `orElim` satisfies `IsOrElim`. -/
@[simp, grind =] lemma isOrElim_orElim {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : (maj.orElim min₁ min₂).IsOrElim ↔ True := Iff.rfl
/-- `hyp` does not satisfy `IsOrElim`. -/
@[simp, grind =] lemma isOrElim_hyp (A : IntFormula P) :
    (NatDedDeriv.hyp (L := L) A).IsOrElim ↔ False := Iff.rfl
/-- `andIntro` does not satisfy `IsOrElim`. -/
@[simp, grind =] lemma isOrElim_andIntro {Δ₁ Δ₂ : Set (IntFormula P)} {A B : IntFormula P}
    (d₁ : NatDedDeriv L Δ₁ A) (d₂ : NatDedDeriv L Δ₂ B) :
    (d₁.andIntro d₂).IsOrElim ↔ False := Iff.rfl
/-- `andElimLeft` does not satisfy `IsOrElim`. -/
@[simp, grind =] lemma isOrElim_andElimLeft {Δ : Set (IntFormula P)} {A B : IntFormula P}
    (maj : NatDedDeriv L Δ (A.and B)) : maj.andElimLeft.IsOrElim ↔ False := Iff.rfl
/-- `andElimRight` does not satisfy `IsOrElim`. -/
@[simp, grind =] lemma isOrElim_andElimRight {Δ : Set (IntFormula P)} {A B : IntFormula P}
    (maj : NatDedDeriv L Δ (A.and B)) : maj.andElimRight.IsOrElim ↔ False := Iff.rfl
/-- `orIntroLeft` does not satisfy `IsOrElim`. -/
@[simp, grind =] lemma isOrElim_orIntroLeft {Δ : Set (IntFormula P)} {A : IntFormula P}
    (B : IntFormula P) (d : NatDedDeriv L Δ A) : (d.orIntroLeft B).IsOrElim ↔ False := Iff.rfl
/-- `orIntroRight` does not satisfy `IsOrElim`. -/
@[simp, grind =] lemma isOrElim_orIntroRight {Δ : Set (IntFormula P)} (A : IntFormula P)
    {B : IntFormula P} (d : NatDedDeriv L Δ B) : (d.orIntroRight A).IsOrElim ↔ False := Iff.rfl
/-- `botElim` does not satisfy `IsOrElim`. -/
@[simp, grind =] lemma isOrElim_botElim {Δ : Set (IntFormula P)} (A : IntFormula P)
    (d : NatDedDeriv L Δ .bot) : (d.botElim A).IsOrElim ↔ False := Iff.rfl
/-- `impIntro` does not satisfy `IsOrElim`. -/
@[simp, grind =] lemma isOrElim_impIntro {Δ : Set (IntFormula P)} (A : IntFormula P)
    {B : IntFormula P} (d : NatDedDeriv L Δ B) (h : Δ ⊆ {A}) :
    (NatDedDeriv.impIntro A d h).IsOrElim ↔ False := Iff.rfl
/-- `impElim` does not satisfy `IsOrElim`. -/
@[simp, grind =] lemma isOrElim_impElim {Δ : Set (IntFormula P)} {A B : IntFormula P}
    (maj : NatDedDeriv L ∅ (A.imp B)) (min : NatDedDeriv L Δ A) :
    (maj.impElim min).IsOrElim ↔ False := Iff.rfl

/-- Immediate premise subderivations of `d` in left-to-right rule order; for `orElim`, child `0`
is the major premise and children `1` and `2` are the two minor premises. -/
@[expose] def children : {Δ : Set (IntFormula P)} → {C : IntFormula P} →
    NatDedDeriv L Δ C → List (SubderivNode L P)
  | _, _, .hyp _ => []
  | _, _, .andIntro d₁ d₂ | _, _, .impElim d₁ d₂
  | _, _, .impIntro1 _ _ d₁ d₂ _ _ | _, _, .impIntro2 _ _ d₁ d₂ _ _
  | _, _, .impIntroN2 _ d₁ d₂ _ _ | _, _, .impAndIntro _ d₁ d₂
  | _, _, .impOrIntro _ d₁ d₂ | _, _, .impTrIntro _ d₁ d₂ => [d₁.toNode, d₂.toNode]
  | _, _, .andElimLeft d | _, _, .andElimRight d | _, _, .orIntroLeft _ d
  | _, _, .orIntroRight _ d | _, _, .botElim _ d | _, _, .impIntro _ d _
  | _, _, .impIntroHatC _ _ d _ | _, _, .impIntroHatD _ _ d _ => [d.toNode]
  | _, _, .orElim maj min₁ min₂ => [maj.toNode, min₁.toNode, min₂.toNode]
  | _, _, .impIntroN _ d₀ d₁ d₂ d₃ _ _ _ _ => [d₀.toNode, d₁.toNode, d₂.toNode, d₃.toNode]

/-- Looks up the subderivation node reached by following child-index path `pos` from root `d`. -/
@[expose] def subderivAt : {Δ : Set (IntFormula P)} → {C : IntFormula P} →
    NatDedDeriv L Δ C → List ℕ → Option (SubderivNode L P)
  | _, _, d, [] => some d.toNode
  | _, _, d, i :: ps => (d.children[i]?).bind fun ⟨_, _, ch⟩ ↦ ch.subderivAt ps

/-- Empty path `[]` returns the root node `d.toNode`. -/
@[simp, grind =] lemma subderivAt_nil {Δ : Set (IntFormula P)} {C : IntFormula P}
    (d : NatDedDeriv L Δ C) : d.subderivAt [] = some d.toNode := rfl
/-- Cons path lookup reduces via `d.children[i]?`. -/
@[simp] lemma subderivAt_cons {Δ : Set (IntFormula P)} {C : IntFormula P}
    (d : NatDedDeriv L Δ C) (i : ℕ) (ps : List ℕ) :
    d.subderivAt (i :: ps) = (d.children[i]?).bind fun ⟨_, _, ch⟩ ↦ ch.subderivAt ps := rfl
/-- Appended-path lookup composes sequentially along `p` and `q`. -/
theorem subderivAt_append {Δ : Set (IntFormula P)} {C : IntFormula P}
    (d : NatDedDeriv L Δ C) (p q : List ℕ) :
    d.subderivAt (p ++ q) = (d.subderivAt p).bind fun n ↦ n.2.2.subderivAt q := by
  induction p generalizing Δ C with
  | nil => rfl
  | cons i ps ih =>
    cases h : d.children[i]? with
    | none => simp [h]
    | some ch => simp [h, ih]

/-- A concrete subderivation / conclusion-formula occurrence inside `d : NatDedDeriv L Δ B`,
identified uniquely by its child-index path `path` from the root of `d`. -/
@[ext]
structure Occurrence {Δ : Set (IntFormula P)} {B : IntFormula P}
    (d : NatDedDeriv L Δ B) : Type where
  /-- Path of child indices from the root of `d` to this occurrence. -/
  path : List ℕ
  /-- Validity proof that `path` addresses a subderivation node in `d`. -/
  isValid : (d.subderivAt path).isSome = true

namespace Occurrence
/-- The subderivation node `(Δ', C', sub)` sitting at `o.path` in `d`. -/
@[expose] def node {Δ : Set (IntFormula P)} {B : IntFormula P} {d : NatDedDeriv L Δ B}
    (o : d.Occurrence) : SubderivNode L P :=
  (d.subderivAt o.path).get o.isValid
/-- The open-assumption set at occurrence `o`. -/
@[expose] def ctx {Δ : Set (IntFormula P)} {B : IntFormula P} {d : NatDedDeriv L Δ B}
    (o : d.Occurrence) : Set (IntFormula P) := o.node.1
/-- The formula concluded at occurrence `o`. -/
@[expose] def formula {Δ : Set (IntFormula P)} {B : IntFormula P} {d : NatDedDeriv L Δ B}
    (o : d.Occurrence) : IntFormula P := o.node.2.1
/-- The subderivation rooted at occurrence `o`. -/
@[expose] def deriv {Δ : Set (IntFormula P)} {B : IntFormula P} {d : NatDedDeriv L Δ B}
    (o : d.Occurrence) : NatDedDeriv L o.ctx o.formula := o.node.2.2

/-- Lookup at `o.path` equals `some o.node`. -/
theorem subderivAt_eq_some_node {Δ : Set (IntFormula P)} {B : IntFormula P}
    {d : NatDedDeriv L Δ B} (o : d.Occurrence) : d.subderivAt o.path = some o.node :=
  (Option.some_get o.isValid).symm

/-- Root occurrence `[]` of `d`. -/
@[expose] def root {Δ : Set (IntFormula P)} {B : IntFormula P} (d : NatDedDeriv L Δ B) :
    d.Occurrence :=
  ⟨[], rfl⟩
/-- Path of the root occurrence is `[]`. -/
@[simp, grind =] lemma path_root {Δ : Set (IntFormula P)} {B : IntFormula P}
    (d : NatDedDeriv L Δ B) : (root d).path = [] := rfl
/-- Node of the root occurrence is `d.toNode`. -/
@[simp, grind =] lemma node_root {Δ : Set (IntFormula P)} {B : IntFormula P}
    (d : NatDedDeriv L Δ B) : (root d).node = d.toNode := rfl
/-- Formula concluded at the root occurrence of `d : NatDedDeriv L Δ B` is `B`. -/
@[simp, grind =] lemma formula_root {Δ : Set (IntFormula P)} {B : IntFormula P}
    (d : NatDedDeriv L Δ B) : (root d).formula = B := rfl

/-- Lifts an occurrence `o` in the `i`-th immediate child `ch` of `d` to an occurrence in `d`. -/
@[expose] def step {Δ Δc : Set (IntFormula P)} {B Cc : IntFormula P} (d : NatDedDeriv L Δ B)
    {i : ℕ} {ch : NatDedDeriv L Δc Cc} (hi : d.children[i]? = some ch.toNode)
    (o : ch.Occurrence) : d.Occurrence :=
  ⟨i :: o.path, by simp only [subderivAt_cons, hi, toNode, Option.bind_some]; exact o.isValid⟩
/-- Path of `step d hi o` is `i :: o.path`. -/
@[simp, grind =] lemma path_step {Δ Δc : Set (IntFormula P)} {B Cc : IntFormula P}
    (d : NatDedDeriv L Δ B) {i : ℕ} {ch : NatDedDeriv L Δc Cc}
    (hi : d.children[i]? = some ch.toNode) (o : ch.Occurrence) :
    (step d hi o).path = i :: o.path := rfl
/-- Lifting via `step` preserves the underlying subderivation node. -/
@[simp] lemma node_step {Δ Δc : Set (IntFormula P)} {B Cc : IntFormula P}
    (d : NatDedDeriv L Δ B) {i : ℕ} {ch : NatDedDeriv L Δc Cc}
    (hi : d.children[i]? = some ch.toNode) (o : ch.Occurrence) :
    (step d hi o).node = o.node := by
  apply Option.some.inj
  calc
    some (step d hi o).node = d.subderivAt (i :: o.path) :=
      (step d hi o).subderivAt_eq_some_node.symm
    _ = ch.subderivAt o.path := by simp [subderivAt_cons, hi, toNode]
    _ = some o.node := o.subderivAt_eq_some_node
/-- Lifting via `step` preserves the concluded formula. -/
@[simp] lemma formula_step {Δ Δc : Set (IntFormula P)} {B Cc : IntFormula P}
    (d : NatDedDeriv L Δ B) {i : ℕ} {ch : NatDedDeriv L Δc Cc}
    (hi : d.children[i]? = some ch.toNode) (o : ch.Occurrence) :
    (step d hi o).formula = o.formula :=
  congrArg (fun n : SubderivNode L P ↦ n.2.1) (node_step d hi o)

/-- Appends an occurrence `o'` inside `o.deriv` onto `o : d.Occurrence`. -/
@[expose] def mapSub {Δ : Set (IntFormula P)} {B : IntFormula P} {d : NatDedDeriv L Δ B}
    (o : d.Occurrence) (o' : o.deriv.Occurrence) : d.Occurrence :=
  ⟨o.path ++ o'.path, by
    simp only [subderivAt_append, o.subderivAt_eq_some_node, Option.bind_some]
    exact o'.isValid⟩
/-- Path of `mapSub o o'` is `o.path ++ o'.path`. -/
@[simp, grind =] lemma path_mapSub {Δ : Set (IntFormula P)} {B : IntFormula P}
    {d : NatDedDeriv L Δ B} (o : d.Occurrence) (o' : o.deriv.Occurrence) :
    (o.mapSub o').path = o.path ++ o'.path := rfl
/-- `mapSub o o'` preserves the node of `o'`. -/
@[simp] lemma node_mapSub {Δ : Set (IntFormula P)} {B : IntFormula P} {d : NatDedDeriv L Δ B}
    (o : d.Occurrence) (o' : o.deriv.Occurrence) : (o.mapSub o').node = o'.node := by
  apply Option.some.inj
  calc
    some (o.mapSub o').node = d.subderivAt (o.path ++ o'.path) :=
      (o.mapSub o').subderivAt_eq_some_node.symm
    _ = o.deriv.subderivAt o'.path := by simp [subderivAt_append, o.subderivAt_eq_some_node]; rfl
    _ = some o'.node := o'.subderivAt_eq_some_node

/-- Major-premise occurrence `[0]` in `maj.orElim min₁ min₂`. -/
@[expose] def orElimMaj {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : (maj.orElim min₁ min₂).Occurrence := ⟨[0], rfl⟩
/-- First minor-premise occurrence `[1]` in `maj.orElim min₁ min₂`. -/
@[expose] def orElimMinLeft {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : (maj.orElim min₁ min₂).Occurrence := ⟨[1], rfl⟩
/-- Second minor-premise occurrence `[2]` in `maj.orElim min₁ min₂`. -/
@[expose] def orElimMinRight {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : (maj.orElim min₁ min₂).Occurrence := ⟨[2], rfl⟩

/-- `orElimMaj` has path `[0]`. -/
@[simp, grind =] lemma path_orElimMaj {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : (orElimMaj maj min₁ min₂).path = [0] := rfl
/-- `orElimMinLeft` has path `[1]`. -/
@[simp, grind =] lemma path_orElimMinLeft {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : (orElimMinLeft maj min₁ min₂).path = [1] := rfl
/-- `orElimMinRight` has path `[2]`. -/
@[simp, grind =] lemma path_orElimMinRight {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : (orElimMinRight maj min₁ min₂).path = [2] := rfl
/-- `orElimMaj` has node `maj.toNode`. -/
@[simp, grind =] lemma node_orElimMaj {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : (orElimMaj maj min₁ min₂).node = maj.toNode := rfl
/-- `orElimMinLeft` has node `min₁.toNode`. -/
@[simp, grind =] lemma node_orElimMinLeft {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : (orElimMinLeft maj min₁ min₂).node = min₁.toNode := rfl
/-- `orElimMinRight` has node `min₂.toNode`. -/
@[simp, grind =] lemma node_orElimMinRight {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : (orElimMinRight maj min₁ min₂).node = min₂.toNode := rfl
/-- `orElimMinLeft` concludes `C`. -/
@[simp, grind =] lemma formula_orElimMinLeft {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : (orElimMinLeft maj min₁ min₂).formula = C := rfl
/-- `orElimMinRight` concludes `C`. -/
@[simp, grind =] lemma formula_orElimMinRight {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)}
    {A B C : IntFormula P} (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : (orElimMinRight maj min₁ min₂).formula = C := rfl

private lemma isOrElim_of_node_eq :
    ∀ {n₁ n₂ : SubderivNode L P}, n₁ = n₂ → n₁.2.2.IsOrElim → n₂.2.2.IsOrElim
  | _, _, rfl, h => h

/-- `oChild.IsMinorPremiseOf oParent` holds when `oParent` is an occurrence of `(\vee E)` in `d`
and `oChild` is its first (`[1]`) or second (`[2]`) minor premise occurrence. -/
def IsMinorPremiseOf {Δ : Set (IntFormula P)} {B : IntFormula P} {d : NatDedDeriv L Δ B}
    (oChild oParent : d.Occurrence) : Prop :=
  oParent.deriv.IsOrElim ∧
    (oChild.path = oParent.path ++ [1] ∨ oChild.path = oParent.path ++ [2])
/-- Definitional unfolding of `Occurrence.IsMinorPremiseOf`. -/
lemma isMinorPremiseOf_def {Δ : Set (IntFormula P)} {B : IntFormula P} {d : NatDedDeriv L Δ B}
    (oChild oParent : d.Occurrence) :
    oChild.IsMinorPremiseOf oParent =
      (oParent.deriv.IsOrElim ∧
        (oChild.path = oParent.path ++ [1] ∨ oChild.path = oParent.path ++ [2])) := by
  rw [IsMinorPremiseOf]

private lemma formula_eq_aux {Δ : Set (IntFormula P)} {B : IntFormula P}
    {d : NatDedDeriv L Δ B} {oChild oParent : d.Occurrence}
    (n : SubderivNode L P) (hn : oParent.node = n) (hOr : n.2.2.IsOrElim)
    (hPath : oChild.path = oParent.path ++ [1] ∨ oChild.path = oParent.path ++ [2]) :
    oChild.formula = oParent.formula := by
  rcases n with ⟨Δp, Cp, dp⟩
  have hPar : d.subderivAt oParent.path = some ⟨Δp, Cp, dp⟩ := by
    simpa [hn] using oParent.subderivAt_eq_some_node
  have hFormPar : oParent.formula = Cp := congrArg (fun x : SubderivNode L P ↦ x.2.1) hn
  rw [hFormPar]
  cases dp with
  | orElim maj min₁ min₂ =>
    rcases hPath with h1 | h2
    · have hCh : d.subderivAt oChild.path = some min₁.toNode := by
        rw [h1, subderivAt_append, hPar]; rfl
      have hNodeCh : oChild.node = min₁.toNode :=
        Option.some.inj (oChild.subderivAt_eq_some_node.symm.trans hCh)
      exact congrArg (fun x : SubderivNode L P ↦ x.2.1) hNodeCh
    · have hCh : d.subderivAt oChild.path = some min₂.toNode := by
        rw [h2, subderivAt_append, hPar]; rfl
      have hNodeCh : oChild.node = min₂.toNode :=
        Option.some.inj (oChild.subderivAt_eq_some_node.symm.trans hCh)
      exact congrArg (fun x : SubderivNode L P ↦ x.2.1) hNodeCh
  | hyp _ | andIntro _ _ | andElimLeft _ | andElimRight _ | orIntroLeft _ _ | orIntroRight _ _
  | botElim _ _ | impIntro _ _ _ | impElim _ _ | impIntro1 _ _ _ _ _ _ | impIntro2 _ _ _ _ _ _
  | impIntroN _ _ _ _ _ _ _ _ _ | impIntroN2 _ _ _ _ _ | impIntroHatC _ _ _ _
  | impIntroHatD _ _ _ _ | impAndIntro _ _ _ | impOrIntro _ _ _ | impTrIntro _ _ _ =>
    exact False.elim hOr

/-- If `oChild` is a minor premise of an `(\vee E)` occurrence `oParent`, then both conclude the
same formula. -/
theorem IsMinorPremiseOf.formula_eq {Δ : Set (IntFormula P)} {B : IntFormula P}
    {d : NatDedDeriv L Δ B} {oChild oParent : d.Occurrence}
    (h : oChild.IsMinorPremiseOf oParent) : oChild.formula = oParent.formula :=
  formula_eq_aux oParent.node rfl h.1 h.2

/-- `o.IsMinorPremiseIn` asserts that occurrence `o` is a minor premise of an `(\vee E)`
occurrence in `d`. -/
def IsMinorPremiseIn {Δ : Set (IntFormula P)} {B : IntFormula P} {d : NatDedDeriv L Δ B}
    (o : d.Occurrence) : Prop :=
  ∃ oParent : d.Occurrence, o.IsMinorPremiseOf oParent
/-- Definitional unfolding of `Occurrence.IsMinorPremiseIn`. -/
lemma isMinorPremiseIn_def {Δ : Set (IntFormula P)} {B : IntFormula P} {d : NatDedDeriv L Δ B}
    (o : d.Occurrence) : o.IsMinorPremiseIn = ∃ oParent, o.IsMinorPremiseOf oParent := by
  rw [IsMinorPremiseIn]

/-- The root occurrence of `d` is never a minor premise of an `(\vee E)` rule in `d`. -/
@[simp] theorem not_isMinorPremiseIn_root {Δ : Set (IntFormula P)} {B : IntFormula P}
    (d : NatDedDeriv L Δ B) : ¬ (root d).IsMinorPremiseIn := by
  rintro ⟨p, _, h1 | h2⟩
  · have hlen := congrArg List.length h1; simp at hlen
  · have hlen := congrArg List.length h2; simp at hlen

/-- A child root occurrence `step d hi (root ch)` is a minor premise in `d` iff `d` is `(\vee E)`
and `i = 1` or `i = 2`. -/
theorem isMinorPremiseIn_step_root_iff {Δ Δc : Set (IntFormula P)} {B Cc : IntFormula P}
    (d : NatDedDeriv L Δ B) {i : ℕ} {ch : NatDedDeriv L Δc Cc}
    (hi : d.children[i]? = some ch.toNode) :
    (step d hi (root ch)).IsMinorPremiseIn ↔ d.IsOrElim ∧ (i = 1 ∨ i = 2) := by
  constructor
  · rintro ⟨p, hpOr, hEq⟩
    have hpNil : p.path = [] := by
      rcases hEq with h1 | h2
      · have hl := congrArg List.length h1
        simp only [path_step, path_root, List.length_cons, List.length_append,
          List.length_nil] at hl
        exact List.length_eq_zero_iff.mp (by omega)
      · have hl := congrArg List.length h2
        simp only [path_step, path_root, List.length_cons, List.length_append,
          List.length_nil] at hl
        exact List.length_eq_zero_iff.mp (by omega)
    have hproot : p = root d := Occurrence.ext hpNil
    subst hproot
    refine ⟨hpOr, ?_⟩
    rcases hEq with h1 | h2
    · simp only [path_step, path_root, List.nil_append, List.cons.injEq, and_true] at h1
      exact Or.inl h1
    · simp only [path_step, path_root, List.nil_append, List.cons.injEq, and_true] at h2
      exact Or.inr h2
  · rintro ⟨hdOr, hi12⟩
    refine ⟨root d, hdOr, ?_⟩
    rcases hi12 with rfl | rfl <;> simp

/-- For a strictly interior occurrence `o` in child `ch` (`o.path ≠ []`), being a minor premise in
`d` via `step d hi o` coincides with being a minor premise inside `ch`. -/
theorem isMinorPremiseIn_step_of_path_ne_nil {Δ Δc : Set (IntFormula P)} {B Cc : IntFormula P}
    (d : NatDedDeriv L Δ B) {i : ℕ} {ch : NatDedDeriv L Δc Cc}
    (hi : d.children[i]? = some ch.toNode) {o : ch.Occurrence} (hne : o.path ≠ []) :
    (step d hi o).IsMinorPremiseIn ↔ o.IsMinorPremiseIn := by
  constructor
  · rintro ⟨p, hpOr, hEq⟩
    cases hp : p.path with
    | nil =>
      rcases hEq with h1 | h2
      · have hnil : o.path = [] := by
          have ht := congrArg List.tail h1
          simpa [hp] using ht
        exact absurd hnil hne
      · have hnil : o.path = [] := by
          have ht := congrArg List.tail h2
          simpa [hp] using ht
        exact absurd hnil hne
    | cons j qp =>
      have hj : i = j ∧ (o.path = qp ++ [1] ∨ o.path = qp ++ [2]) := by
        rcases hEq with h1 | h2
        · simp only [hp, path_step, List.cons_append, List.cons.injEq] at h1
          exact ⟨h1.1, Or.inl h1.2⟩
        · simp only [hp, path_step, List.cons_append, List.cons.injEq] at h2
          exact ⟨h2.1, Or.inr h2.2⟩
      rcases hj with ⟨rfl, hqp⟩
      have hvalid : (ch.subderivAt qp).isSome = true := by
        have hv := p.isValid
        rw [hp, subderivAt_cons, hi] at hv
        exact hv
      let q : ch.Occurrence := ⟨qp, hvalid⟩
      have hsub : d.subderivAt p.path = ch.subderivAt qp := by
        rw [hp, subderivAt_cons, hi]; rfl
      have hnode : p.node = q.node :=
        Option.some.inj ((Option.some_get p.isValid).trans
          (hsub.trans (Option.some_get hvalid).symm))
      exact ⟨q, isOrElim_of_node_eq hnode hpOr, hqp⟩
  · rintro ⟨q, hqOr, hEq⟩
    refine ⟨step d hi q, isOrElim_of_node_eq (node_step d hi q).symm hqOr, ?_⟩
    rcases hEq with h1 | h2
    · exact Or.inl (by simp [h1])
    · exact Or.inr (by simp [h2])

/-- The major premise of a root `(\vee E)` is not a minor premise in that derivation. -/
@[simp] theorem not_isMinorPremiseIn_orElimMaj {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)}
    {A B C : IntFormula P} (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : ¬ (orElimMaj maj min₁ min₂).IsMinorPremiseIn := by
  have h := isMinorPremiseIn_step_root_iff (maj.orElim min₁ min₂) (i := 0) (ch := maj) rfl
  have hstep : step (maj.orElim min₁ min₂) rfl (root maj) = orElimMaj maj min₁ min₂ := rfl
  rw [hstep] at h
  simp [h]

/-- The first minor premise of a root `(\vee E)` is a minor premise in that derivation. -/
@[simp] theorem isMinorPremiseIn_orElimMinLeft {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)}
    {A B C : IntFormula P} (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : (orElimMinLeft maj min₁ min₂).IsMinorPremiseIn :=
  ⟨root (maj.orElim min₁ min₂), trivial, Or.inl rfl⟩

/-- The second minor premise of a root `(\vee E)` is a minor premise in that derivation. -/
@[simp] theorem isMinorPremiseIn_orElimMinRight {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)}
    {A B C : IntFormula P} (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) : (orElimMinRight maj min₁ min₂).IsMinorPremiseIn :=
  ⟨root (maj.orElim min₁ min₂), trivial, Or.inr rfl⟩
end Occurrence

/-- `d.IsSegment A seg` asserts that `seg` is a segment of formula `A` in `d` (Definition 4.4):
`seg` is a nonempty list of positioned occurrences in `d`, each concluding `A`, such that:
1. the first occurrence `seg.head hne` is not the conclusion of `(\vee E)`,
2. the last occurrence `seg.getLast hne` is not a minor premise of `(\vee E)` in `d`, and
3. every `seg[i]` (`i + 1 < seg.length`) is a minor premise of `(\vee E)` leading to `seg[i + 1]`.
-/
def IsSegment {Δ : Set (IntFormula P)} {B : IntFormula P} (d : NatDedDeriv L Δ B)
    (A : IntFormula P) (seg : List d.Occurrence) : Prop :=
  ∃ hne : seg ≠ [],
    (∀ o ∈ seg, o.formula = A) ∧
    ¬ (seg.head hne).deriv.IsOrElim ∧
    ¬ (seg.getLast hne).IsMinorPremiseIn ∧
    (∀ (i : ℕ) (hi : i + 1 < seg.length), seg[i].IsMinorPremiseOf seg[i + 1])

/-- Definitional unfolding of `NatDedDeriv.IsSegment`. -/
lemma isSegment_def {Δ : Set (IntFormula P)} {B : IntFormula P} (d : NatDedDeriv L Δ B)
    (A : IntFormula P) (seg : List d.Occurrence) :
    d.IsSegment A seg =
      ∃ hne : seg ≠ [],
        (∀ o ∈ seg, o.formula = A) ∧
        ¬ (seg.head hne).deriv.IsOrElim ∧
        ¬ (seg.getLast hne).IsMinorPremiseIn ∧
        (∀ (i : ℕ) (hi : i + 1 < seg.length), seg[i].IsMinorPremiseOf seg[i + 1]) := by
  rw [IsSegment]

/-- Characterization of singleton segments `[o]` in `d`. -/
@[simp, grind =] theorem isSegment_singleton_iff {Δ : Set (IntFormula P)} {A B : IntFormula P}
    (d : NatDedDeriv L Δ B) (o : d.Occurrence) :
    d.IsSegment A [o] ↔ o.formula = A ∧ ¬ o.deriv.IsOrElim ∧ ¬ o.IsMinorPremiseIn := by
  refine ⟨fun ⟨_, hmem, hhead, hlast, _⟩ ↦ ?_, fun ⟨hconcl, hnot, hlast⟩ ↦ ?_⟩
  · exact ⟨hmem o List.mem_cons_self, hhead, hlast⟩
  · exact ⟨List.cons_ne_nil o [], fun m hm ↦ (List.mem_singleton.mp hm) ▸ hconcl,
      hnot, hlast, fun i hi ↦ absurd hi (by simp)⟩

/-- Every derivation `d : NatDedDeriv L Δ A` whose root rule is not `(\vee E)` forms a singleton
segment `[Occurrence.root d]` of `A` in `d`. -/
theorem isSegment_singleton_root {Δ : Set (IntFormula P)} {A : IntFormula P}
    (d : NatDedDeriv L Δ A) (hd : ¬ d.IsOrElim) : d.IsSegment A [Occurrence.root d] :=
  (d.isSegment_singleton_iff (Occurrence.root d)).mpr
    ⟨rfl, hd, Occurrence.not_isMinorPremiseIn_root d⟩

/-- In a root `(\vee E)` derivation `maj.orElim min₁ min₂`, if `min₁` is not itself an `(\vee E)`
application, then `[Occurrence.orElimMinLeft maj min₁ min₂, Occurrence.root ...]` is a
two-element segment. -/
theorem isSegment_pair_orElim_left {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) (hmin₁ : ¬ min₁.IsOrElim) :
    (maj.orElim min₁ min₂).IsSegment C
      [Occurrence.orElimMinLeft maj min₁ min₂, Occurrence.root (maj.orElim min₁ min₂)] := by
  refine ⟨List.cons_ne_nil _ _, ?_, hmin₁, Occurrence.not_isMinorPremiseIn_root _, ?_⟩
  · intro o ho
    rcases List.mem_cons.mp ho with rfl | ho'
    · rfl
    · rw [List.mem_singleton.mp ho']; rfl
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact ⟨trivial, Or.inl rfl⟩

/-- In a root `(\vee E)` derivation `maj.orElim min₁ min₂`, if `min₂` is not itself an `(\vee E)`
application, then `[Occurrence.orElimMinRight maj min₁ min₂, Occurrence.root ...]` is a
two-element segment. -/
theorem isSegment_pair_orElim_right {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (A.or B)) (min₁ : NatDedDeriv L Δ₁ C)
    (min₂ : NatDedDeriv L Δ₂ C) (hmin₂ : ¬ min₂.IsOrElim) :
    (maj.orElim min₁ min₂).IsSegment C
      [Occurrence.orElimMinRight maj min₁ min₂, Occurrence.root (maj.orElim min₁ min₂)] := by
  refine ⟨List.cons_ne_nil _ _, ?_, hmin₂, Occurrence.not_isMinorPremiseIn_root _, ?_⟩
  · intro o ho
    rcases List.mem_cons.mp ho with rfl | ho'
    · rfl
    · rw [List.mem_singleton.mp ho']; rfl
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact ⟨trivial, Or.inr rfl⟩

/-- Any segment in immediate child `ch` of `d` lifts to a segment in `d` via `Occurrence.step`,
provided that `ch` itself is not a minor premise of an `(\vee E)` at `d`. -/
theorem isSegment_map_step {Δ Δc : Set (IntFormula P)} {A B Cc : IntFormula P}
    (d : NatDedDeriv L Δ B) {i : ℕ} {ch : NatDedDeriv L Δc Cc}
    (hi : d.children[i]? = some ch.toNode) (hnot : ¬ (d.IsOrElim ∧ (i = 1 ∨ i = 2)))
    {seg : List ch.Occurrence} (hseg : ch.IsSegment A seg) :
    d.IsSegment A (seg.map (Occurrence.step d hi)) := by
  rcases hseg with ⟨hne, hmem, hhead, hlast, hstep⟩
  have hne' : seg.map (Occurrence.step d hi) ≠ [] := by simp [hne]
  refine ⟨hne', ?_, ?_, ?_, ?_⟩
  · intro o ho
    rcases List.mem_map.mp ho with ⟨o₀, ho₀, rfl⟩
    simp [hmem o₀ ho₀]
  · rw [List.head_map]
    intro hOr
    exact hhead (Occurrence.isOrElim_of_node_eq (Occurrence.node_step d hi _) hOr)
  · rw [List.getLast_map]
    by_cases hpath : (seg.getLast hne).path = []
    · have hroot : seg.getLast hne = Occurrence.root ch := Occurrence.ext hpath
      rw [hroot, Occurrence.isMinorPremiseIn_step_root_iff d hi]
      exact hnot
    · rw [Occurrence.isMinorPremiseIn_step_of_path_ne_nil d hi hpath]
      exact hlast
  · intro j hj
    have hj' : j + 1 < seg.length := by simpa using hj
    simp only [List.getElem_map]
    rcases hstep j hj' with ⟨hOr, h1 | h2⟩
    · exact ⟨Occurrence.isOrElim_of_node_eq (Occurrence.node_step d hi _).symm hOr,
        Or.inl (by simp [h1])⟩
    · exact ⟨Occurrence.isOrElim_of_node_eq (Occurrence.node_step d hi _).symm hOr,
        Or.inr (by simp [h2])⟩

/-! ### Unit Checks for Positional Occurrences and Duplicated Subtrees -/

section DuplicatedSubtreeChecks

/-- Even when the major premise and both minor premises of `(\vee E)` are definitionally equal
hypotheses `hyp (A.or B)`, the major-premise occurrence `[0]` is a valid singleton segment. -/
theorem isSegment_orElim_same_maj_min_pos (A B : IntFormula P) :
    let h := NatDedDeriv.hyp (L := L) (A.or B)
    (h.orElim h h).IsSegment (A.or B) [Occurrence.orElimMaj h h h] := by
  intro h
  rw [isSegment_singleton_iff]
  exact ⟨rfl, fun hOr ↦ hOr, Occurrence.not_isMinorPremiseIn_orElimMaj _ _ _⟩

/-- In the same derivation, the minor-premise occurrence `[1]` is NOT a singleton segment, even
though it has the same subderivation value as the major premise `[0]`. -/
theorem not_isSegment_orElim_same_maj_min_singleton_min (A B : IntFormula P) :
    let h := NatDedDeriv.hyp (L := L) (A.or B)
    ¬ (h.orElim h h).IsSegment (A.or B) [Occurrence.orElimMinLeft h h h] := by
  intro h hseg
  exact (((h.orElim h h).isSegment_singleton_iff _).mp hseg).2.2
    (Occurrence.isMinorPremiseIn_orElimMinLeft _ _ _)

/-- Even when the two minor premises of `(\vee E)` are identical subderivations, their occurrences
`orElimMinLeft` (`[1]`) and `orElimMinRight` (`[2]`) are distinct and form distinct segments. -/
theorem orElimMinLeft_ne_orElimMinRight {Δ₀ Δ₁ : Set (IntFormula P)} {A B C : IntFormula P}
    (maj : NatDedDeriv L Δ₀ (A.or B)) (min : NatDedDeriv L Δ₁ C) :
    Occurrence.orElimMinLeft maj min min ≠ Occurrence.orElimMinRight maj min min := by
  intro h
  have hp := congrArg Occurrence.path h
  simp at hp

/-- When `hyp A` occurs both as a non-minor branch of `andIntro` and as a minor premise of a
sibling `orElim`, `[0]` forms a valid singleton segment while `[1, 1]` does not. -/
theorem isSegment_andIntro_hyp_and_orElim_pos (A B C : IntFormula P) :
    let hA := NatDedDeriv.hyp (L := L) A
    let hBC := NatDedDeriv.hyp (L := L) (B.or C)
    let d := hA.andIntro (hBC.orElim hA hA)
    d.IsSegment A [⟨[0], rfl⟩] ∧ ¬ d.IsSegment A [⟨[1, 1], rfl⟩] := by
  intro hA hBC d
  constructor
  · exact d.isSegment_map_step (i := 0) (ch := hA) rfl (fun ⟨h, _⟩ ↦ h)
      (hA.isSegment_singleton_root (fun h ↦ h))
  · intro hseg
    exact ((d.isSegment_singleton_iff ⟨[1, 1], rfl⟩).mp hseg).2.2
      ⟨⟨[1], rfl⟩, trivial, Or.inl rfl⟩

/-- When an identical `(\vee E)` cut segment `[topAnd, inner]` appears both under `andElimLeft` (as
a valid 2-element cut segment `[0, 0, 1] -> [0, 0]`) and as a minor premise inside a nested right
`orElim` (`outer`), positional paths accept the left segment, accept the full 3-element right
segment `[1, 1, 1] -> [1, 1] -> [1]`, and reject both the truncated prefix `[1, 1, 1] -> [1, 1]`
and the `(\vee E)`-concluded singleton `[1]`. -/
theorem isSegment_nested_orElim_duplicated_subderiv (A B C D : IntFormula P) :
    let topAnd := (NatDedDeriv.hyp (L := L) A).andIntro (NatDedDeriv.hyp (L := L) B)
    let hCD := NatDedDeriv.hyp (L := L) (C.or D)
    let inner := hCD.orElim topAnd topAnd
    let outer := hCD.orElim inner topAnd
    let d := inner.andElimLeft.andIntro outer
    d.IsSegment (A.and B) [⟨[0, 0, 1], rfl⟩, ⟨[0, 0], rfl⟩] ∧
      d.IsSegment (A.and B) [⟨[1, 1, 1], rfl⟩, ⟨[1, 1], rfl⟩, ⟨[1], rfl⟩] ∧
      ¬ d.IsSegment (A.and B) [⟨[1, 1, 1], rfl⟩, ⟨[1, 1], rfl⟩] ∧
      ¬ d.IsSegment (A.and B) [⟨[1], rfl⟩] := by
  intro topAnd hCD inner outer d
  have hinnerPair : inner.IsSegment (A.and B)
      [Occurrence.orElimMinLeft _ _ _, Occurrence.root inner] :=
    isSegment_pair_orElim_left hCD topAnd topAnd (fun h ↦ h)
  have hAndElimLeftSeg : inner.andElimLeft.IsSegment (A.and B)
      [⟨[0, 1], rfl⟩, ⟨[0], rfl⟩] :=
    inner.andElimLeft.isSegment_map_step (i := 0) (ch := inner) rfl (fun ⟨h, _⟩ ↦ h) hinnerPair
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact d.isSegment_map_step (i := 0) (ch := inner.andElimLeft) rfl (fun ⟨h, _⟩ ↦ h)
      hAndElimLeftSeg
  · refine ⟨List.cons_ne_nil _ _, ?_, fun h ↦ h, ?_, ?_⟩
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | ho'
      · rfl
      · rcases List.mem_cons.mp ho' with rfl | ho''
        · rfl
        · rw [List.mem_singleton.mp ho'']; rfl
    · have hnot := (Occurrence.isMinorPremiseIn_step_root_iff d (i := 1) (ch := outer) rfl).not.mpr
        (fun ⟨h, _⟩ ↦ h)
      exact hnot
    · intro i hi
      rcases i with _ | _ | k
      · exact ⟨trivial, Or.inl rfl⟩
      · exact ⟨trivial, Or.inl rfl⟩
      · exact absurd (by simpa using hi : k + 3 < 3) (by omega)
  · intro hseg
    rcases hseg with ⟨hne, _, _, hlast, _⟩
    exact hlast ⟨⟨[1], rfl⟩, trivial, Or.inl rfl⟩
  · intro hseg
    exact ((d.isSegment_singleton_iff ⟨[1], rfl⟩).mp hseg).2.1 trivial

end DuplicatedSubtreeChecks

end NatDedDeriv

end Papers.arxiv_2412_00459
