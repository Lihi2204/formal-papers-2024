module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Logical Dynamics of Knowing and Forgetting", arXiv:2410.22763,
   https://arxiv.org/abs/2410.22763, DOI: https://doi.org/10.4204/EPTCS.409.12. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22763.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Refutation of Algorithm 3 and Exponential Fresh-Skill Lower Bound for Field Knowledge

Formalizes an unconditional refutation of Algorithm 3 (`alg:val-box`, `example.tex:917-977`)
and its polynomial fresh-skill pool claim when field knowledge `F_G` interacts with upskilling
quantification `⊞` or reskilling quantification `□`:

* `alg3_counterexample_boxplus`: on the 1-world empty-edge model, the `L_{F⊞}` formula
  `◇+_a ◇+_c ◇+_d (F_{a,c} ⊥ ∧ F_{a,d} ⊥ ∧ ¬F_{c,d} ⊥)` is satisfied under the true semantics
  (by choosing two distinct fresh skills `t₁ ≠ t₂`), yet false whenever quantifiers are restricted
  to a pool `S₂ = S₁ ∪ {s}` containing only one fresh skill `s` (as in Algorithm 3).
* `alg3_counterexample_box`: the analogous `L_{F□}` formula is satisfied in true semantics yet
  false under any single-fresh-skill pool.
* `alg3_counterexample_learn`: the `L_{F≡⊞⊟}` formula
  `◇+_a (≡_a)_b ◇-_a ◇-_b (K_a ⊥ ∧ K_b ⊥ ∧ ¬F_{a,b} ⊥)` is satisfied in true semantics yet false
  under any single-fresh-skill pool.
* `gamma_satisfies_iff_card_ge`: the family `γ_n(d)` in `L_{F□}` has linear symbol length
  `O(n)` and holds on the 1-world empty-edge model iff `2^n ≤ (C d).ncard` (for finite `C d`).
  Hence **no** finite pool of fewer than `2^n` fresh skills makes Algorithm 3 sound for `L_{F□}`
  or `L_{CDEF+-=≡⊞⊟□}`.

## Main definitions

* `Papers.arxiv_2410_22763.emptyOneWorldModel`: the 1-world model with empty edges, empty
  capabilities, and empty valuation.
* `Papers.arxiv_2410_22763.SatisfiesBounded`: semantics restricting all quantifiers `⊞`, `⊟`,
  `□` to nonempty subsets of a finite skill pool `pool : Finset Skill` (modeling Algorithm 3).
* `Papers.arxiv_2410_22763.alg3FormulaBoxplus`, `alg3FormulaBox`, `alg3FormulaLearn`: concrete
  counterexample formulas.
* `Papers.arxiv_2410_22763.subsetFormula`, `gammaFormula`: linear-size formulas enforcing
  `C(x) ⊆ C(y)` and `|C(d)| ≥ 2^n` respectively.

## Main results

* `Papers.arxiv_2410_22763.alg3_counterexample_boxplus`, `alg3_counterexample_box`,
  `alg3_counterexample_learn`: unconditional disproofs of single-fresh-skill Algorithm 3.
* `Papers.arxiv_2410_22763.gammaFormula_satisfies_iff_card_ge`,
  `Papers.arxiv_2410_22763.gammaFormula_length_le`,
  `Papers.arxiv_2410_22763.no_subexp_skill_pool_sound`: exponential fresh-skill lower bound.
-/

public section

namespace Papers.arxiv_2410_22763

/-! ### One-world empty model and bounded-pool semantics (Algorithm 3) -/

/-- The 1-world model with `E(0, 0) = ∅`, `C(a) = ∅`, `β(0) = ∅` over skills `ℕ`. -/
@[expose]
def emptyOneWorldModel : Model (Fin 1) ℕ ℕ ℕ where
  nonempty := ⟨0⟩
  edge _ _ := ∅
  cap _ := ∅
  val _ := ∅
  positivity := by
    intro _ _ h
    have : (0 : ℕ) ∈ (∅ : Set ℕ) := by rw [h]; trivial
    exact False.elim this
  symmetry := fun _ _ => rfl

/-- Model semantics restricting all quantifiers `⊞`, `⊟`, `□` to nonempty subsets of a finite
skill pool `pool : Finset Skill` (faithfully modeling the finite-pool search of Algorithm 3). -/
@[expose]
def SatisfiesBounded {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) : Model World Atom Agent Skill → World →
    Formula Atom Agent Skill → Prop
  | M, w, .atom p => p ∈ M.val w
  | M, w, .neg φ => ¬ SatisfiesBounded pool M w φ
  | M, w, .imp φ ψ => SatisfiesBounded pool M w φ → SatisfiesBounded pool M w ψ
  | M, w, .know a φ => ∀ u, M.cap a ⊆ M.edge w u → SatisfiesBounded pool M u φ
  | M, w, .common G _ φ =>
      ∀ u, Relation.TransGen (fun x y => ∃ a ∈ G, M.cap a ⊆ M.edge x y) w u →
        SatisfiesBounded pool M u φ
  | M, w, .distrib G _ φ =>
      ∀ u, (⋃ a ∈ G, M.cap a) ⊆ M.edge w u → SatisfiesBounded pool M u φ
  | M, w, .everybody G _ φ =>
      ∀ a ∈ G, ∀ u, M.cap a ⊆ M.edge w u → SatisfiesBounded pool M u φ
  | M, w, .field G _ φ =>
      ∀ u, (⋂ a ∈ G, M.cap a) ⊆ M.edge w u → SatisfiesBounded pool M u φ
  | M, w, .upskill S _ a φ => SatisfiesBounded pool (M.updateAdd a (S : Set Skill)) w φ
  | M, w, .downskill S _ a φ => SatisfiesBounded pool (M.updateSub a (S : Set Skill)) w φ
  | M, w, .reskill S _ a φ => SatisfiesBounded pool (M.updateAssign a (S : Set Skill)) w φ
  | M, w, .learn b a φ => SatisfiesBounded pool (M.updateLearn a b) w φ
  | M, w, .boxplus a φ =>
      ∀ S : Finset Skill, S.Nonempty → S ⊆ pool →
        SatisfiesBounded pool (M.updateAdd a (S : Set Skill)) w φ
  | M, w, .boxminus a φ =>
      ∀ S : Finset Skill, S.Nonempty → S ⊆ pool →
        SatisfiesBounded pool (M.updateSub a (S : Set Skill)) w φ
  | M, w, .box a φ =>
      ∀ S : Finset Skill, S.Nonempty → S ⊆ pool →
        SatisfiesBounded pool (M.updateAssign a (S : Set Skill)) w φ

theorem satisfiesBounded_atom {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World) (p : Atom) :
    SatisfiesBounded pool M w (.atom p) ↔ p ∈ M.val w := Iff.rfl
theorem satisfiesBounded_neg {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World)
    (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (.neg φ) ↔ ¬ SatisfiesBounded pool M w φ := Iff.rfl
theorem satisfiesBounded_imp {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World)
    (φ ψ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (.imp φ ψ) ↔
      (SatisfiesBounded pool M w φ → SatisfiesBounded pool M w ψ) := Iff.rfl
theorem satisfiesBounded_know {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World) (a : Agent)
    (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (.know a φ) ↔
      ∀ u, M.cap a ⊆ M.edge w u → SatisfiesBounded pool M u φ := Iff.rfl
theorem satisfiesBounded_common {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World)
    (G : Finset Agent) (hG : G.Nonempty) (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (.common G hG φ) ↔
      ∀ u, Relation.TransGen (fun x y => ∃ a ∈ G, M.cap a ⊆ M.edge x y) w u →
        SatisfiesBounded pool M u φ := Iff.rfl
theorem satisfiesBounded_distrib {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World)
    (G : Finset Agent) (hG : G.Nonempty) (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (.distrib G hG φ) ↔
      ∀ u, (⋃ a ∈ G, M.cap a) ⊆ M.edge w u → SatisfiesBounded pool M u φ := Iff.rfl
theorem satisfiesBounded_everybody {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World)
    (G : Finset Agent) (hG : G.Nonempty) (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (.everybody G hG φ) ↔
      ∀ a ∈ G, ∀ u, M.cap a ⊆ M.edge w u → SatisfiesBounded pool M u φ := Iff.rfl
theorem satisfiesBounded_field {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World)
    (G : Finset Agent) (hG : G.Nonempty) (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (.field G hG φ) ↔
      ∀ u, (⋂ a ∈ G, M.cap a) ⊆ M.edge w u → SatisfiesBounded pool M u φ := Iff.rfl
theorem satisfiesBounded_upskill {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World)
    (S : Finset Skill) (hS : S.Nonempty) (a : Agent) (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (.upskill S hS a φ) ↔
      SatisfiesBounded pool (M.updateAdd a (S : Set Skill)) w φ := Iff.rfl
theorem satisfiesBounded_downskill {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World)
    (S : Finset Skill) (hS : S.Nonempty) (a : Agent) (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (.downskill S hS a φ) ↔
      SatisfiesBounded pool (M.updateSub a (S : Set Skill)) w φ := Iff.rfl
theorem satisfiesBounded_reskill {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World)
    (S : Finset Skill) (hS : S.Nonempty) (a : Agent) (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (.reskill S hS a φ) ↔
      SatisfiesBounded pool (M.updateAssign a (S : Set Skill)) w φ := Iff.rfl
theorem satisfiesBounded_learn {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World) (b a : Agent)
    (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (.learn b a φ) ↔
      SatisfiesBounded pool (M.updateLearn a b) w φ := Iff.rfl
theorem satisfiesBounded_boxplus {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World) (a : Agent)
    (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (.boxplus a φ) ↔
      ∀ S : Finset Skill, S.Nonempty → S ⊆ pool →
        SatisfiesBounded pool (M.updateAdd a (S : Set Skill)) w φ := Iff.rfl
theorem satisfiesBounded_boxminus {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World) (a : Agent)
    (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (.boxminus a φ) ↔
      ∀ S : Finset Skill, S.Nonempty → S ⊆ pool →
        SatisfiesBounded pool (M.updateSub a (S : Set Skill)) w φ := Iff.rfl
theorem satisfiesBounded_box {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World) (a : Agent)
    (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (.box a φ) ↔
      ∀ S : Finset Skill, S.Nonempty → S ⊆ pool →
        SatisfiesBounded pool (M.updateAssign a (S : Set Skill)) w φ := Iff.rfl

private theorem satisfiesBounded_and {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World)
    (φ ψ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (φ.and ψ) ↔
      SatisfiesBounded pool M w φ ∧ SatisfiesBounded pool M w ψ := by
  simp only [Formula.and_eq, SatisfiesBounded]; tauto

private theorem satisfiesBounded_or {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World)
    (φ ψ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (φ.or ψ) ↔
      SatisfiesBounded pool M w φ ∨ SatisfiesBounded pool M w ψ := by
  simp only [Formula.or_eq, SatisfiesBounded]; tauto

private theorem satisfiesBounded_bot {World Atom Agent Skill : Type*} [DecidableEq Agent]
    {p₀ : Atom} (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World) :
    SatisfiesBounded pool M w (Formula.bot p₀) ↔ False := by
  simp [Formula.bot_eq, Formula.top_eq, SatisfiesBounded]

private theorem satisfiesBounded_diamondplus {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World)
    (a : Agent) (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (Formula.diamondplus a φ) ↔
      ∃ S : Finset Skill, S.Nonempty ∧ S ⊆ pool ∧
        SatisfiesBounded pool (M.updateAdd a (S : Set Skill)) w φ := by
  simp [Formula.diamondplus_eq, SatisfiesBounded]

private theorem satisfiesBounded_diamondminus {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World)
    (a : Agent) (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (Formula.diamondminus a φ) ↔
      ∃ S : Finset Skill, S.Nonempty ∧ S ⊆ pool ∧
        SatisfiesBounded pool (M.updateSub a (S : Set Skill)) w φ := by
  simp [Formula.diamondminus_eq, SatisfiesBounded]

private theorem satisfiesBounded_diamond {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (pool : Finset Skill) (M : Model World Atom Agent Skill) (w : World)
    (a : Agent) (φ : Formula Atom Agent Skill) :
    SatisfiesBounded pool M w (Formula.diamond a φ) ↔
      ∃ S : Finset Skill, S.Nonempty ∧ S ⊆ pool ∧
        SatisfiesBounded pool (M.updateAssign a (S : Set Skill)) w φ := by
  simp [Formula.diamond_eq, SatisfiesBounded]

/-! ### Helper: `K_a ⊥` and `F_{a,b} ⊥` on the 1-world empty-edge model -/

private theorem empty_know_bot_iff (C : ℕ → Set ℕ) (a : ℕ) :
    Satisfies { emptyOneWorldModel with cap := C } (0 : Fin 1) (.know a (.bot 0)) ↔
      (C a).Nonempty := by
  simp only [satisfies_know, satisfies_bot, emptyOneWorldModel, Set.subset_empty_iff]
  constructor
  · intro h
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact h 0 hne
  · rintro ⟨s, hs⟩ _ hempty
    rw [hempty] at hs
    exact hs

private theorem empty_field_bot_iff (C : ℕ → Set ℕ) (a b : ℕ) :
    Satisfies { emptyOneWorldModel with cap := C } (0 : Fin 1)
        (.field {a, b} (by simp) (.bot 0)) ↔
      (C a ∩ C b).Nonempty := by
  simp only [satisfies_field, satisfies_bot, emptyOneWorldModel, Set.subset_empty_iff]
  have hinter : (⋂ x ∈ ({a, b} : Finset ℕ), C x) = C a ∩ C b := by
    ext s; simp
  rw [hinter]
  constructor
  · intro h
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact h 0 hne
  · rintro ⟨s, hs⟩ _ hempty
    rw [hempty] at hs
    exact hs

private theorem empty_bounded_field_bot_iff (pool : Finset ℕ) (C : ℕ → Set ℕ) (a b : ℕ) :
    SatisfiesBounded pool { emptyOneWorldModel with cap := C } (0 : Fin 1)
        (.field {a, b} (by simp) (.bot 0)) ↔
      (C a ∩ C b).Nonempty := by
  simp only [SatisfiesBounded, satisfiesBounded_bot, emptyOneWorldModel, Set.subset_empty_iff]
  have hinter : (⋂ x ∈ ({a, b} : Finset ℕ), C x) = C a ∩ C b := by
    ext s; simp
  rw [hinter]
  constructor
  · intro h
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact h 0 hne
  · rintro ⟨s, hs⟩ _ hempty
    rw [hempty] at hs
    exact hs

private theorem empty_bounded_know_bot_iff (pool : Finset ℕ) (C : ℕ → Set ℕ) (a : ℕ) :
    SatisfiesBounded pool { emptyOneWorldModel with cap := C } (0 : Fin 1) (.know a (.bot 0)) ↔
      (C a).Nonempty := by
  simp only [SatisfiesBounded, satisfiesBounded_bot, emptyOneWorldModel, Set.subset_empty_iff]
  constructor
  · intro h
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact h 0 hne
  · rintro ⟨s, hs⟩ _ hempty
    rw [hempty] at hs
    exact hs

/-! ### Counterexamples to single-fresh-skill Algorithm 3 -/

/-- `L_{F⊞}` counterexample to Algorithm 3:
`◇+_0 ◇+_1 ◇+_2 (F_{0,1} ⊥ ∧ F_{0,2} ⊥ ∧ ¬F_{1,2} ⊥)`. -/
@[expose]
def alg3FormulaBoxplus : Formula ℕ ℕ ℕ :=
  Formula.diamondplus 0 (Formula.diamondplus 1 (Formula.diamondplus 2
    ((Formula.field {0, 1} (by simp) (.bot 0)).and
      ((Formula.field {0, 2} (by simp) (.bot 0)).and
        (.neg (Formula.field {1, 2} (by simp) (.bot 0)))))))

/-- `L_{F□}` counterexample to Algorithm 3:
`◇_0 ◇_1 ◇_2 (F_{0,1} ⊥ ∧ F_{0,2} ⊥ ∧ ¬F_{1,2} ⊥)`. -/
@[expose]
def alg3FormulaBox : Formula ℕ ℕ ℕ :=
  Formula.diamond 0 (Formula.diamond 1 (Formula.diamond 2
    ((Formula.field {0, 1} (by simp) (.bot 0)).and
      ((Formula.field {0, 2} (by simp) (.bot 0)).and
        (.neg (Formula.field {1, 2} (by simp) (.bot 0)))))))

/-- `L_{F≡⊞⊟}` counterexample to Algorithm 3:
`◇+_0 (≡_0)_1 ◇-_0 ◇-_1 (K_0 ⊥ ∧ K_1 ⊥ ∧ ¬F_{0,1} ⊥)`. -/
@[expose]
def alg3FormulaLearn : Formula ℕ ℕ ℕ :=
  Formula.diamondplus 0 (Formula.learn 0 1 (Formula.diamondminus 0 (Formula.diamondminus 1
    ((Formula.know 0 (.bot 0)).and
      ((Formula.know 1 (.bot 0)).and
        (.neg (Formula.field {0, 1} (by simp) (.bot 0))))))))

theorem alg3FormulaBoxplus_inSublanguage :
    alg3FormulaBoxplus.InSublanguage {.F, .boxplus} := by
  simp [alg3FormulaBoxplus, Formula.diamondplus_eq, Formula.and_eq, Formula.bot_eq, Formula.top_eq,
    Formula.inSublanguage_imp, Formula.inSublanguage_field, Formula.inSublanguage_boxplus]

theorem alg3FormulaBox_inSublanguage :
    alg3FormulaBox.InSublanguage {.F, .box} := by
  simp [alg3FormulaBox, Formula.diamond_eq, Formula.and_eq, Formula.bot_eq, Formula.top_eq,
    Formula.inSublanguage_imp, Formula.inSublanguage_field, Formula.inSublanguage_box]

theorem alg3FormulaLearn_inSublanguage :
    alg3FormulaLearn.InSublanguage {.F, .learn, .boxplus, .boxminus} := by
  simp [alg3FormulaLearn, Formula.diamondplus_eq, Formula.diamondminus_eq, Formula.and_eq,
    Formula.bot_eq, Formula.top_eq, Formula.inSublanguage_imp, Formula.inSublanguage_field,
    Formula.inSublanguage_learn, Formula.inSublanguage_boxplus, Formula.inSublanguage_boxminus]

/-- **Disproof of Algorithm 3 in `L_{F⊞}`**: `alg3FormulaBoxplus` is true in `emptyOneWorldModel`
under the true semantics,
  yet false under `SatisfiesBounded {s}` for every single fresh skill `s`. -/
theorem alg3_counterexample_boxplus :
    Satisfies emptyOneWorldModel (0 : Fin 1) alg3FormulaBoxplus ∧
    ∀ s : ℕ, ¬ SatisfiesBounded {s} emptyOneWorldModel (0 : Fin 1) alg3FormulaBoxplus := by
  constructor
  · simp only [alg3FormulaBoxplus, satisfies_diamondplus, satisfies_and, satisfies_neg]
    refine ⟨{0, 1}, by simp, {0}, by simp, {1}, by simp, ?_, ?_, ?_⟩
    · change Satisfies { emptyOneWorldModel with cap := _ } (0 : Fin 1) _
      rw [empty_field_bot_iff]
      exact ⟨0, by simp [capAdd_apply, emptyOneWorldModel]⟩
    · change Satisfies { emptyOneWorldModel with cap := _ } (0 : Fin 1) _
      rw [empty_field_bot_iff]
      exact ⟨1, by simp [capAdd_apply, emptyOneWorldModel]⟩
    · change ¬ Satisfies { emptyOneWorldModel with cap := _ } (0 : Fin 1) _
      rw [empty_field_bot_iff]
      rintro ⟨t, ht1, ht2⟩
      simp [capAdd_apply, emptyOneWorldModel] at ht1 ht2
      omega
  · intro s
    simp only [alg3FormulaBoxplus, satisfiesBounded_diamondplus, satisfiesBounded_and,
      satisfiesBounded_neg, not_exists, not_and]
    intro S₀ hS₀ne hS₀ S₁ hS₁ne hS₁ S₂ hS₂ne hS₂ h01 h02
    have hS₁eq : S₁ = {s} := Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨hS₁ne, fun t ht => Finset.mem_singleton.1 (hS₁ ht)⟩
    have hS₂eq : S₂ = {s} := Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨hS₂ne, fun t ht => Finset.mem_singleton.1 (hS₂ ht)⟩
    intro hnot
    refine hnot ?_
    change SatisfiesBounded {s} { emptyOneWorldModel with cap := _ } (0 : Fin 1) _
    rw [empty_bounded_field_bot_iff]
    exact ⟨s, by simp [capAdd_apply, hS₁eq, hS₂eq, emptyOneWorldModel]⟩

/-- **Disproof of Algorithm 3 in `L_{F□}`**: `alg3FormulaBox` is true under true semantics yet
false under every single-skill pool `{s}`. -/
theorem alg3_counterexample_box :
    Satisfies emptyOneWorldModel (0 : Fin 1) alg3FormulaBox ∧
    ∀ s : ℕ, ¬ SatisfiesBounded {s} emptyOneWorldModel (0 : Fin 1) alg3FormulaBox := by
  constructor
  · simp only [alg3FormulaBox, satisfies_diamond, satisfies_and, satisfies_neg]
    refine ⟨{0, 1}, by simp, {0}, by simp, {1}, by simp, ?_, ?_, ?_⟩
    · change Satisfies { emptyOneWorldModel with cap := _ } (0 : Fin 1) _
      rw [empty_field_bot_iff]
      exact ⟨0, by simp [capAssign_apply]⟩
    · change Satisfies { emptyOneWorldModel with cap := _ } (0 : Fin 1) _
      rw [empty_field_bot_iff]
      exact ⟨1, by simp [capAssign_apply]⟩
    · change ¬ Satisfies { emptyOneWorldModel with cap := _ } (0 : Fin 1) _
      rw [empty_field_bot_iff]
      rintro ⟨t, ht1, ht2⟩
      simp [capAssign_apply] at ht1 ht2
      omega
  · intro s
    simp only [alg3FormulaBox, satisfiesBounded_diamond, satisfiesBounded_and,
      satisfiesBounded_neg, not_exists, not_and]
    intro S₀ hS₀ne hS₀ S₁ hS₁ne hS₁ S₂ hS₂ne hS₂ h01 h02
    have hS₁eq : S₁ = {s} := Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨hS₁ne, fun t ht => Finset.mem_singleton.1 (hS₁ ht)⟩
    have hS₂eq : S₂ = {s} := Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨hS₂ne, fun t ht => Finset.mem_singleton.1 (hS₂ ht)⟩
    intro hnot
    refine hnot ?_
    change SatisfiesBounded {s} { emptyOneWorldModel with cap := _ } (0 : Fin 1) _
    rw [empty_bounded_field_bot_iff]
    exact ⟨s, by simp [capAssign_apply, hS₁eq, hS₂eq]⟩

/-- **Disproof of Algorithm 3 in `L_{F≡⊞⊟}`**: `alg3FormulaLearn` is true under true semantics yet
false under every single-skill pool `{s}`. -/
theorem alg3_counterexample_learn :
    Satisfies emptyOneWorldModel (0 : Fin 1) alg3FormulaLearn ∧
    ∀ s : ℕ, ¬ SatisfiesBounded {s} emptyOneWorldModel (0 : Fin 1) alg3FormulaLearn := by
  constructor
  · simp only [alg3FormulaLearn, satisfies_diamondplus, satisfies_learn, satisfies_diamondminus,
      satisfies_and, satisfies_neg]
    refine ⟨{0, 1}, by simp, {1}, by simp, {0}, by simp, ?_, ?_, ?_⟩
    · change Satisfies { emptyOneWorldModel with cap := _ } (0 : Fin 1) _
      rw [empty_know_bot_iff]
      exact ⟨0, by simp [capSub_apply, capLearn_apply, capAdd_apply, emptyOneWorldModel]⟩
    · change Satisfies { emptyOneWorldModel with cap := _ } (0 : Fin 1) _
      rw [empty_know_bot_iff]
      exact ⟨1, by simp [capSub_apply, capLearn_apply, capAdd_apply, emptyOneWorldModel]⟩
    · change ¬ Satisfies { emptyOneWorldModel with cap := _ } (0 : Fin 1) _
      rw [empty_field_bot_iff]
      rintro ⟨t, ht1, ht2⟩
      simp [capSub_apply, capLearn_apply, capAdd_apply, emptyOneWorldModel] at ht1 ht2
      omega
  · intro s
    simp only [alg3FormulaLearn, satisfiesBounded_diamondplus, satisfiesBounded_learn,
      satisfiesBounded_diamondminus, satisfiesBounded_and, satisfiesBounded_neg,
      not_exists, not_and]
    intro S₀ hS₀ne hS₀ S₁ hS₁ne hS₁ S₂ hS₂ne hS₂ h0 h1
    have hS₁eq : S₁ = {s} := Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨hS₁ne, fun t ht => Finset.mem_singleton.1 (hS₁ ht)⟩
    have hS₂eq : S₂ = {s} := Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨hS₂ne, fun t ht => Finset.mem_singleton.1 (hS₂ ht)⟩
    change SatisfiesBounded {s} { emptyOneWorldModel with cap := _ } (0 : Fin 1) _ at h0
    rw [empty_bounded_know_bot_iff] at h0
    obtain ⟨t, ht⟩ := h0
    have ht' : t ∈ S₀ ∧ t ≠ s := by
      simpa [capSub_apply, capLearn_apply, capAdd_apply, hS₁eq, emptyOneWorldModel] using ht
    exact False.elim (ht'.2 (Finset.mem_singleton.1 (hS₀ ht'.1)))

/-! ### Exponential fresh-skill lower bound (`|γ_n| = O(n)` forces `|C(d)| ≥ 2^n`) -/

/-- `Sub(x, y) := □_z (F_{x,z} ⊥ → F_{y,z} ⊥)` in `L_{F□}` (using fresh auxiliary agent `z`).
On `emptyOneWorldModel` with capability `C`, `Sub(x, y)` holds iff `C x ⊆ C y`! -/
@[expose]
def subsetFormula (x y z : ℕ) : Formula ℕ ℕ ℕ :=
  .box z (.imp (.field {x, z} (by simp) (.bot 0)) (.field {y, z} (by simp) (.bot 0)))

theorem subsetFormula_satisfies_iff (C : ℕ → Set ℕ) {x y z : ℕ}
    (hzx : z ≠ x) (hzy : z ≠ y) :
    Satisfies { emptyOneWorldModel with cap := C } (0 : Fin 1) (subsetFormula x y z) ↔
      C x ⊆ C y := by
  simp only [subsetFormula, satisfies_box, satisfies_imp]
  constructor
  · intro h s hs
    have h1 := h {s} (Finset.singleton_nonempty s)
    have h1' : Satisfies { emptyOneWorldModel with cap := capAssign C z (({s} : Finset ℕ) : Set ℕ) }
          (0 : Fin 1) (.field {x, z} (by simp) (.bot 0)) →
        Satisfies { emptyOneWorldModel with cap := capAssign C z (({s} : Finset ℕ) : Set ℕ) }
          (0 : Fin 1) (.field {y, z} (by simp) (.bot 0)) := h1
    rw [empty_field_bot_iff, empty_field_bot_iff] at h1'
    have hne : (capAssign C z (({s} : Finset ℕ) : Set ℕ) x ∩
        capAssign C z (({s} : Finset ℕ) : Set ℕ) z).Nonempty :=
      ⟨s, by simp [capAssign_apply, hzx.symm, hs], by simp [capAssign_apply]⟩
    obtain ⟨t, ht1, ht2⟩ := h1' hne
    simp only [capAssign_apply, hzy.symm, ↓reduceIte, Finset.coe_singleton,
      Set.mem_singleton_iff] at ht1 ht2
    exact ht2 ▸ ht1
  · intro hsub S hSne
    change Satisfies { emptyOneWorldModel with cap := capAssign C z (S : Set ℕ) } (0 : Fin 1)
          (.field {x, z} (by simp) (.bot 0)) →
        Satisfies { emptyOneWorldModel with cap := capAssign C z (S : Set ℕ) } (0 : Fin 1)
          (.field {y, z} (by simp) (.bot 0))
    rw [empty_field_bot_iff, empty_field_bot_iff]
    rintro ⟨s, hs1, hs2⟩
    simp only [capAssign_apply, hzx.symm, hzy.symm, ↓reduceIte] at hs1 hs2 ⊢
    exact ⟨s, hsub hs1, hs2⟩

/-- Linear-size formula family `γ_n(d)` in `L_{F□}` (using auxiliary agents `a, b, z` distinct
from `d` and each other) forcing `|C(d)| ≥ 2^n` on `emptyOneWorldModel`. -/
@[expose]
def gammaFormula (d a b z : ℕ) : ℕ → Formula ℕ ℕ ℕ
  | 0 => .know d (.bot 0)
  | n + 1 =>
      Formula.diamond a (Formula.diamond b
        ((subsetFormula a d z).and ((subsetFormula b d z).and
          ((Formula.neg (.field {a, b} (by simp) (.bot 0))).and
            (.box d (.imp (.or (subsetFormula a d z) (subsetFormula b d z))
              (gammaFormula d a b z n)))))))

theorem gammaFormula_inSublanguage (d a b z n : ℕ) :
    (gammaFormula d a b z n).InSublanguage {.F, .box} := by
  induction n with
  | zero => simp [gammaFormula, Formula.bot_eq, Formula.top_eq, Formula.inSublanguage_imp]
  | succ n ih =>
    simp [gammaFormula, subsetFormula, Formula.diamond_eq, Formula.and_eq, Formula.or_eq,
      Formula.bot_eq, Formula.top_eq, Formula.inSublanguage_imp, Formula.inSublanguage_field,
      Formula.inSublanguage_box, ih]

theorem gammaFormula_length_le (d a b z n : ℕ) :
    (gammaFormula d a b z n).length ≤ 200 * (n + 1) := by
  have hsub : (subsetFormula a d z).length ≤ 30 := by
    have hcard : ({a, z} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have hcard' : ({d, z} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    simp [subsetFormula, Formula.bot_eq, Formula.top_eq]
    omega
  have hsub' : (subsetFormula b d z).length ≤ 30 := by
    have hcard : ({b, z} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have hcard' : ({d, z} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    simp [subsetFormula, Formula.bot_eq, Formula.top_eq]
    omega
  induction n with
  | zero =>
    simp [gammaFormula, Formula.bot_eq, Formula.top_eq]
  | succ n ih =>
    have hcard : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    simp only [gammaFormula, Formula.diamond_eq, Formula.and_eq, Formula.or_eq,
      Formula.length_neg, Formula.length_imp, Formula.length_box, Formula.length_field,
      Formula.length_atom, Formula.bot_eq, Formula.top_eq]
    omega

/-- **Exact exponential cardinality characterization**: for any finite capability set `S_d` on
`emptyOneWorldModel`, `γ_n(d)` holds iff `2^n ≤ S_d.card`. -/
theorem gammaFormula_satisfies_iff_card_ge {d a b z : ℕ}
    (hda : d ≠ a) (hdb : d ≠ b) (hdz : d ≠ z) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    ∀ (n : ℕ) (C : ℕ → Set ℕ) (S_d : Finset ℕ), C d = (S_d : Set ℕ) →
      (Satisfies { emptyOneWorldModel with cap := C } (0 : Fin 1) (gammaFormula d a b z n) ↔
        2 ^ n ≤ S_d.card) := by
  intro n
  induction n with
  | zero =>
    intro C S_d hCd
    rw [gammaFormula, empty_know_bot_iff, hCd, Finset.coe_nonempty, ← Finset.one_le_card, pow_zero]
  | succ n ih =>
    intro C S_d hCd
    simp only [gammaFormula, satisfies_diamond, satisfies_and, satisfies_neg, satisfies_box,
      satisfies_imp, satisfies_or]
    constructor
    · rintro ⟨A, hAne, B, hBne, hAd, hBd, hdisj, hbox⟩
      -- Unpack `A ⊆ S_d`, `B ⊆ S_d`, `A ∩ B = ∅`, and `2^n ≤ A.card`, `2^n ≤ B.card`!
      set C₁ := capAssign C a (A : Set ℕ)
      set C₂ := capAssign C₁ b (B : Set ℕ)
      have hC₂d : C₂ d = (S_d : Set ℕ) := by
        simp [C₂, C₁, capAssign_apply, hdb, hda, hCd]
      have hC₂a : C₂ a = (A : Set ℕ) := by simp [C₂, C₁, capAssign_apply, hab]
      have hC₂b : C₂ b = (B : Set ℕ) := by simp [C₂, capAssign_apply]
      change Satisfies { emptyOneWorldModel with cap := C₂ } 0 _ at hAd hBd
      change ¬ Satisfies { emptyOneWorldModel with cap := C₂ } 0 _ at hdisj
      rw [subsetFormula_satisfies_iff C₂ haz.symm hdz.symm, hC₂a, hC₂d, Finset.coe_subset] at hAd
      rw [subsetFormula_satisfies_iff C₂ hbz.symm hdz.symm, hC₂b, hC₂d, Finset.coe_subset] at hBd
      rw [empty_field_bot_iff, hC₂a, hC₂b] at hdisj
      have hdisj' : Disjoint A B := by
        rw [Finset.disjoint_iff_ne]
        intro x hx y hy hxy
        subst hxy
        exact hdisj ⟨x, hx, hy⟩
      have hAcard : 2 ^ n ≤ A.card := by
        have hboxA := hbox A hAne
        change (Satisfies { emptyOneWorldModel with cap := capAssign C₂ d A } 0 _ ∨
            Satisfies { emptyOneWorldModel with cap := capAssign C₂ d A } 0 _) →
          Satisfies { emptyOneWorldModel with cap := capAssign C₂ d A } 0 _ at hboxA
        have hsubA : Satisfies { emptyOneWorldModel with cap := capAssign C₂ d (A : Set ℕ) } 0
            (subsetFormula a d z) := by
          rw [subsetFormula_satisfies_iff _ haz.symm hdz.symm]
          simp [capAssign_apply, hda.symm, hC₂a]
        exact (ih (capAssign C₂ d (A : Set ℕ)) A (by simp [capAssign_apply])).1
          (hboxA (Or.inl hsubA))
      have hBcard : 2 ^ n ≤ B.card := by
        have hboxB := hbox B hBne
        change (Satisfies { emptyOneWorldModel with cap := capAssign C₂ d B } 0 _ ∨
            Satisfies { emptyOneWorldModel with cap := capAssign C₂ d B } 0 _) →
          Satisfies { emptyOneWorldModel with cap := capAssign C₂ d B } 0 _ at hboxB
        have hsubB : Satisfies { emptyOneWorldModel with cap := capAssign C₂ d (B : Set ℕ) } 0
            (subsetFormula b d z) := by
          rw [subsetFormula_satisfies_iff _ hbz.symm hdz.symm]
          simp [capAssign_apply, hdb.symm, hC₂b]
        exact (ih (capAssign C₂ d (B : Set ℕ)) B (by simp [capAssign_apply])).1
          (hboxB (Or.inr hsubB))
      have hunion : A.card + B.card ≤ S_d.card := by
        rw [← Finset.card_union_of_disjoint hdisj']
        exact Finset.card_le_card (Finset.union_subset hAd hBd)
      rw [pow_succ]
      omega
    · intro hcard
      -- Split `S_d` into two disjoint subsets `A, B` each of size `2^n`!
      have hleA : 2 ^ n ≤ S_d.card := by rw [pow_succ] at hcard; omega
      obtain ⟨A, hAd, hAcard⟩ := Finset.exists_subset_card_eq hleA
      have hleB : 2 ^ n ≤ (S_d \ A).card := by
        rw [Finset.card_sdiff_of_subset hAd, pow_succ] at *; omega
      obtain ⟨B, hBsdiff, hBcard⟩ := Finset.exists_subset_card_eq hleB
      have hBd : B ⊆ S_d := hBsdiff.trans Finset.sdiff_subset
      have hdisj : Disjoint A B := Finset.disjoint_sdiff.mono_right hBsdiff
      have hAne : A.Nonempty := Finset.card_pos.1 (by rw [hAcard]; exact Nat.pow_pos (by omega))
      have hBne : B.Nonempty := Finset.card_pos.1 (by rw [hBcard]; exact Nat.pow_pos (by omega))
      refine ⟨A, hAne, B, hBne, ?_, ?_, ?_, ?_⟩
      · change Satisfies { emptyOneWorldModel with cap := capAssign (capAssign C a A) b B } 0 _
        rw [subsetFormula_satisfies_iff _ haz.symm hdz.symm]
        simp [capAssign_apply, hab, hdb, hda, hCd, hAd]
      · change Satisfies { emptyOneWorldModel with cap := capAssign (capAssign C a A) b B } 0 _
        rw [subsetFormula_satisfies_iff _ hbz.symm hdz.symm]
        simp [capAssign_apply, hdb, hda, hCd, hBd]
      · change ¬ Satisfies { emptyOneWorldModel with cap := capAssign (capAssign C a A) b B } 0 _
        rw [empty_field_bot_iff]
        rintro ⟨s, hs1, hs2⟩
        simp only [capAssign_apply, hab, ↓reduceIte, Finset.mem_coe] at hs1 hs2
        exact Finset.disjoint_left.1 hdisj hs1 hs2
      · intro S hSne hsub
        change Satisfies { emptyOneWorldModel with
            cap := capAssign (capAssign (capAssign C a A) b B) d S } 0 _ ∨
          Satisfies { emptyOneWorldModel with
            cap := capAssign (capAssign (capAssign C a A) b B) d S } 0 _ at hsub
        change Satisfies { emptyOneWorldModel with
            cap := capAssign (capAssign (capAssign C a A) b B) d S } 0 _
        rw [ih _ S (by simp [capAssign_apply])]
        rcases hsub with hAsub | hBsub
        · rw [subsetFormula_satisfies_iff _ haz.symm hdz.symm] at hAsub
          simp only [capAssign_apply, hda.symm, hab, ↓reduceIte, Finset.coe_subset] at hAsub
          exact hAcard ▸ Finset.card_le_card hAsub
        · rw [subsetFormula_satisfies_iff _ hbz.symm hdz.symm] at hBsub
          simp only [capAssign_apply, hdb.symm, ↓reduceIte, Finset.coe_subset] at hBsub
          exact hBcard ▸ Finset.card_le_card hBsub

/-- Bounded-pool `subsetFormula` implies inclusion on elements inside `pool`. -/
private theorem subsetFormula_bounded_imp (pool : Finset ℕ) (C : ℕ → Set ℕ) {x y z : ℕ}
    (hzx : z ≠ x) (hzy : z ≠ y)
    (h : SatisfiesBounded pool { emptyOneWorldModel with cap := C } (0 : Fin 1)
      (subsetFormula x y z)) :
    ∀ s ∈ pool, s ∈ C x → s ∈ C y := by
  intro s hspool hsx
  have h1 := h {s} (Finset.singleton_nonempty s) (Finset.singleton_subset_iff.2 hspool)
  have h1' : SatisfiesBounded pool
        { emptyOneWorldModel with cap := capAssign C z (({s} : Finset ℕ) : Set ℕ) } 0
        (.field {x, z} (by simp) (.bot 0)) →
      SatisfiesBounded pool
        { emptyOneWorldModel with cap := capAssign C z (({s} : Finset ℕ) : Set ℕ) } 0
        (.field {y, z} (by simp) (.bot 0)) := h1
  rw [empty_bounded_field_bot_iff, empty_bounded_field_bot_iff] at h1'
  have hne : (capAssign C z (({s} : Finset ℕ) : Set ℕ) x ∩
      capAssign C z (({s} : Finset ℕ) : Set ℕ) z).Nonempty :=
    ⟨s, by simp [capAssign_apply, hzx.symm, hsx], by simp [capAssign_apply]⟩
  obtain ⟨t, ht1, ht2⟩ := h1' hne
  simp only [capAssign_apply, hzy.symm, ↓reduceIte, Finset.coe_singleton,
    Set.mem_singleton_iff] at ht1 ht2
  exact ht2 ▸ ht1

private theorem gammaFormula_bounded_card_le (pool : Finset ℕ) {d a b z : ℕ}
    (hda : d ≠ a) (hdb : d ≠ b) (hdz : d ≠ z) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    ∀ (n : ℕ) (C : ℕ → Set ℕ) (S_d : Finset ℕ), C d = (S_d : Set ℕ) → S_d ⊆ pool →
      SatisfiesBounded pool { emptyOneWorldModel with cap := C } (0 : Fin 1)
        (gammaFormula d a b z n) →
      2 ^ n ≤ S_d.card := by
  intro n
  induction n with
  | zero =>
    intro C S_d hCd _ hsat
    rw [gammaFormula, empty_bounded_know_bot_iff, hCd, Finset.coe_nonempty,
      ← Finset.one_le_card] at hsat
    simpa using hsat
  | succ n ih =>
    intro C S_d hCd hSpool hsat
    simp only [gammaFormula, satisfiesBounded_diamond, satisfiesBounded_and,
      satisfiesBounded_neg, satisfiesBounded_box, satisfiesBounded_imp,
      satisfiesBounded_or] at hsat
    obtain ⟨A, hAne, hApool, B, hBne, hBpool, hAd, hBd, hdisj, hbox⟩ := hsat
    set C₁ := capAssign C a (A : Set ℕ)
    set C₂ := capAssign C₁ b (B : Set ℕ)
    have hC₂d : C₂ d = (S_d : Set ℕ) := by simp [C₂, C₁, capAssign_apply, hdb, hda, hCd]
    have hC₂a : C₂ a = (A : Set ℕ) := by simp [C₂, C₁, capAssign_apply, hab]
    have hC₂b : C₂ b = (B : Set ℕ) := by simp [C₂, capAssign_apply]
    change SatisfiesBounded pool { emptyOneWorldModel with cap := C₂ } 0 _ at hAd hBd
    change ¬ SatisfiesBounded pool { emptyOneWorldModel with cap := C₂ } 0 _ at hdisj
    have hAd' : A ⊆ S_d := fun s hs => by
      have := subsetFormula_bounded_imp pool C₂ haz.symm hdz.symm hAd s (hApool hs)
        (hC₂a ▸ hs)
      rwa [hC₂d] at this
    have hBd' : B ⊆ S_d := fun s hs => by
      have := subsetFormula_bounded_imp pool C₂ hbz.symm hdz.symm hBd s (hBpool hs)
        (hC₂b ▸ hs)
      rwa [hC₂d] at this
    rw [empty_bounded_field_bot_iff, hC₂a, hC₂b] at hdisj
    have hdisj' : Disjoint A B := by
      rw [Finset.disjoint_iff_ne]
      intro x hx y hy hxy; subst hxy; exact hdisj ⟨x, hx, hy⟩
    have hAcard : 2 ^ n ≤ A.card := by
      have hboxA := hbox A hAne hApool
      change (SatisfiesBounded pool { emptyOneWorldModel with cap := capAssign C₂ d A } 0 _ ∨
          SatisfiesBounded pool { emptyOneWorldModel with cap := capAssign C₂ d A } 0 _) →
        SatisfiesBounded pool { emptyOneWorldModel with cap := capAssign C₂ d A } 0 _ at hboxA
      have hsubA : SatisfiesBounded pool
          { emptyOneWorldModel with cap := capAssign C₂ d (A : Set ℕ) } 0
          (subsetFormula a d z) := by
        intro S _ _
        change SatisfiesBounded pool
            { emptyOneWorldModel with cap := capAssign (capAssign C₂ d A) z S } 0
            (.field {a, z} (by simp) (.bot 0)) →
          SatisfiesBounded pool
            { emptyOneWorldModel with cap := capAssign (capAssign C₂ d A) z S } 0
            (.field {d, z} (by simp) (.bot 0))
        rw [empty_bounded_field_bot_iff, empty_bounded_field_bot_iff]
        rintro ⟨s, hs1, hs2⟩
        simp only [capAssign_apply, haz, hdz, hda.symm, ↓reduceIte, hC₂a] at hs1 hs2 ⊢
        exact ⟨s, hs1, hs2⟩
      exact ih _ A (by simp [capAssign_apply]) hApool (hboxA (Or.inl hsubA))
    have hBcard : 2 ^ n ≤ B.card := by
      have hboxB := hbox B hBne hBpool
      change (SatisfiesBounded pool { emptyOneWorldModel with cap := capAssign C₂ d B } 0 _ ∨
          SatisfiesBounded pool { emptyOneWorldModel with cap := capAssign C₂ d B } 0 _) →
        SatisfiesBounded pool { emptyOneWorldModel with cap := capAssign C₂ d B } 0 _ at hboxB
      have hsubB : SatisfiesBounded pool
          { emptyOneWorldModel with cap := capAssign C₂ d (B : Set ℕ) } 0
          (subsetFormula b d z) := by
        intro S _ _
        change SatisfiesBounded pool
            { emptyOneWorldModel with cap := capAssign (capAssign C₂ d B) z S } 0
            (.field {b, z} (by simp) (.bot 0)) →
          SatisfiesBounded pool
            { emptyOneWorldModel with cap := capAssign (capAssign C₂ d B) z S } 0
            (.field {d, z} (by simp) (.bot 0))
        rw [empty_bounded_field_bot_iff, empty_bounded_field_bot_iff]
        rintro ⟨s, hs1, hs2⟩
        simp only [capAssign_apply, hbz, hdz, hdb.symm, ↓reduceIte, hC₂b] at hs1 hs2 ⊢
        exact ⟨s, hs1, hs2⟩
      exact ih _ B (by simp [capAssign_apply]) hBpool (hboxB (Or.inr hsubB))
    have hunion : A.card + B.card ≤ S_d.card := by
      rw [← Finset.card_union_of_disjoint hdisj']
      exact Finset.card_le_card (Finset.union_subset hAd' hBd')
    rw [pow_succ]; omega

/-- **No sub-exponential finite skill pool makes Algorithm 3 sound**: for every `n` and every
finite pool `pool` of size `< 2^n`, `◇_0 (γ_n 0)` is true in `emptyOneWorldModel` under the true
semantics, yet FALSE under `SatisfiesBounded pool`. -/
theorem no_subexp_skill_pool_sound (n : ℕ) (pool : Finset ℕ) (hpool : pool.card < 2 ^ n) :
    Satisfies emptyOneWorldModel (0 : Fin 1) (Formula.diamond 0 (gammaFormula 0 1 2 3 n)) ∧
    ¬ SatisfiesBounded pool emptyOneWorldModel (0 : Fin 1)
        (Formula.diamond 0 (gammaFormula 0 1 2 3 n)) := by
  constructor
  · rw [satisfies_diamond]
    refine ⟨Finset.range (2 ^ n), Finset.nonempty_of_ne_empty (by simp), ?_⟩
    change Satisfies { emptyOneWorldModel with cap := capAssign emptyOneWorldModel.cap 0 _ } 0 _
    rw [gammaFormula_satisfies_iff_card_ge (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) n _ (Finset.range (2 ^ n)) (by simp [capAssign_apply])]
    simp
  · rw [satisfiesBounded_diamond]
    rintro ⟨S, -, hSpool, hsat⟩
    change SatisfiesBounded pool
        { emptyOneWorldModel with cap := capAssign emptyOneWorldModel.cap 0 S } 0 _ at hsat
    have hge := gammaFormula_bounded_card_le pool (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) n _ S (by simp [capAssign_apply]) hSpool hsat
    have hle := Finset.card_le_card hSpool
    omega

end Papers.arxiv_2410_22763
