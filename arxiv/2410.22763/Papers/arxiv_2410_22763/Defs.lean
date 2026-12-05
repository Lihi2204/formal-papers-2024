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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.SetNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Equiv.Basic

/-!
# Syntax and Semantics of Epistemic Skill Logics

Formalizes Section 2.1 (Syntax) and Section 2.2 (Semantics, Definitions `def:models` and
`def:semantics`) of Xiaolong Liang and Yì N. Wáng, *Epistemic Skills: Logical Dynamics of Knowing
and Forgetting* (`arXiv:2410.22763`, EPTCS 409, 2024).

## Main definitions

* `Papers.arxiv_2410_22763.Op`: the 11 optional modalities generating the 2048 sublanguages.
* `Papers.arxiv_2410_22763.Formula`: formulas of `L_{CDEF+-=≡⊞⊟□}` over arbitrary atom,
  agent, and skill types.
* `Papers.arxiv_2410_22763.InSublanguage`: membership of a formula in a sublanguage.
* `Papers.arxiv_2410_22763.formulaLength`: symbol length `|φ|` (Section 3.1).
* `Papers.arxiv_2410_22763.Model`: weighted skill models `(W, E, C, β)` satisfying positivity
  and symmetry (`def:models`).
* `Papers.arxiv_2410_22763.Satisfies`: satisfaction relation `M, w ⊨ φ` (`def:semantics`).

## Main results

* `Papers.arxiv_2410_22763.satisfies_congr_cap`: satisfaction of `φ` depends only on the
  capabilities of agents occurring in `φ`.
* `Papers.arxiv_2410_22763.satisfies_common_iff_transGen`: characterization of common knowledge
  `C_G φ` via transitive closure of group accessibility.
* `Papers.arxiv_2410_22763.satisfies_skillEquiv`: invariance of satisfaction under skill
  bijections.
-/

public section

namespace Papers.arxiv_2410_22763

/-- The 11 optional modal operators beyond the basic epistemic logic `L`:
group knowledge (`C, D, E, F`), skill updates (`+, -, =, ≡`), and skill quantifiers
(`⊞, ⊟, □`). -/
inductive Op : Type
  | C | D | E | F | add | sub | assign | learn | boxplus | boxminus | box
  deriving DecidableEq, Repr, Inhabited

/-- Formulas of the full epistemic skill language `L_{CDEF+-=≡⊞⊟□}` (Section 2.1).
Group parameters `G` and skill-set parameters `S` are finite and nonempty. -/
inductive Formula (Atom Agent Skill : Type*) : Type _
  | atom (p : Atom)
  | neg (φ : Formula Atom Agent Skill)
  | imp (φ ψ : Formula Atom Agent Skill)
  | know (a : Agent) (φ : Formula Atom Agent Skill)
  | common (G : Finset Agent) (hG : G.Nonempty) (φ : Formula Atom Agent Skill)
  | distrib (G : Finset Agent) (hG : G.Nonempty) (φ : Formula Atom Agent Skill)
  | everybody (G : Finset Agent) (hG : G.Nonempty) (φ : Formula Atom Agent Skill)
  | field (G : Finset Agent) (hG : G.Nonempty) (φ : Formula Atom Agent Skill)
  | upskill (S : Finset Skill) (hS : S.Nonempty) (a : Agent) (φ : Formula Atom Agent Skill)
  | downskill (S : Finset Skill) (hS : S.Nonempty) (a : Agent) (φ : Formula Atom Agent Skill)
  | reskill (S : Finset Skill) (hS : S.Nonempty) (a : Agent) (φ : Formula Atom Agent Skill)
  | learn (b a : Agent) (φ : Formula Atom Agent Skill)
  | boxplus (a : Agent) (φ : Formula Atom Agent Skill)
  | boxminus (a : Agent) (φ : Formula Atom Agent Skill)
  | box (a : Agent) (φ : Formula Atom Agent Skill)

namespace Formula

variable {Atom Agent Skill : Type*}

/-- Classical truth `⊤` (encoded using a reference atom `p₀`). -/
@[expose]
def top (p₀ : Atom) : Formula Atom Agent Skill :=
  .imp (.atom p₀) (.atom p₀)

/-- Classical falsity `⊥` (encoded using a reference atom `p₀`). -/
@[expose]
def bot (p₀ : Atom) : Formula Atom Agent Skill :=
  .neg (top p₀)

/-- Classical conjunction `φ ∧ ψ`. -/
@[expose]
def and (φ ψ : Formula Atom Agent Skill) : Formula Atom Agent Skill :=
  .neg (.imp φ (.neg ψ))

/-- Classical disjunction `φ ∨ ψ`. -/
@[expose]
def or (φ ψ : Formula Atom Agent Skill) : Formula Atom Agent Skill :=
  .imp (.neg φ) ψ

/-- Classical biconditional `φ ↔ ψ`. -/
@[expose]
def iff (φ ψ : Formula Atom Agent Skill) : Formula Atom Agent Skill :=
  and (.imp φ ψ) (.imp ψ φ)

/-- Dual individual knowledge modality `K̂_a φ := ¬ K_a ¬ φ`. -/
@[expose]
def kHat (a : Agent) (φ : Formula Atom Agent Skill) : Formula Atom Agent Skill :=
  .neg (.know a (.neg φ))

/-- Existential upskilling quantifier `◇+_a φ := ¬ ⊞_a ¬ φ`. -/
@[expose]
def diamondplus (a : Agent) (φ : Formula Atom Agent Skill) : Formula Atom Agent Skill :=
  .neg (.boxplus a (.neg φ))

/-- Existential downskilling quantifier `◇-_a φ := ¬ ⊟_a ¬ φ`. -/
@[expose]
def diamondminus (a : Agent) (φ : Formula Atom Agent Skill) : Formula Atom Agent Skill :=
  .neg (.boxminus a (.neg φ))

/-- Existential reskilling quantifier `◇_a φ := ¬ □_a ¬ φ`. -/
@[expose]
def diamond (a : Agent) (φ : Formula Atom Agent Skill) : Formula Atom Agent Skill :=
  .neg (.box a (.neg φ))

/-- Finite conjunction over a list of formulas. -/
@[expose]
def conj (p₀ : Atom) : List (Formula Atom Agent Skill) → Formula Atom Agent Skill
  | [] => top p₀
  | [φ] => φ
  | φ :: ψ :: rest => and φ (conj p₀ (ψ :: rest))

/-- Finite disjunction over a list of formulas. -/
@[expose]
def disj (p₀ : Atom) : List (Formula Atom Agent Skill) → Formula Atom Agent Skill
  | [] => bot p₀
  | [φ] => φ
  | φ :: ψ :: rest => or φ (disj p₀ (ψ :: rest))

/-- Iterated mutual knowledge `E_G^n φ` (`E_G^0 φ := φ`, `E_G^{n+1} φ := E_G (E_G^n φ)`). -/
@[expose]
def mutualIter (G : Finset Agent) (hG : G.Nonempty) :
    ℕ → Formula Atom Agent Skill → Formula Atom Agent Skill
  | 0, φ => φ
  | n + 1, φ => .everybody G hG (mutualIter G hG n φ)

/-- Membership of a formula in the sublanguage permitting exactly the operators in `ops`
beyond the basic language `L`. -/
@[expose]
def InSublanguage (ops : Finset Op) : Formula Atom Agent Skill → Prop
  | .atom _ => True
  | .neg φ => InSublanguage ops φ
  | .imp φ ψ => InSublanguage ops φ ∧ InSublanguage ops ψ
  | .know _ φ => InSublanguage ops φ
  | .common _ _ φ => Op.C ∈ ops ∧ InSublanguage ops φ
  | .distrib _ _ φ => Op.D ∈ ops ∧ InSublanguage ops φ
  | .everybody _ _ φ => Op.E ∈ ops ∧ InSublanguage ops φ
  | .field _ _ φ => Op.F ∈ ops ∧ InSublanguage ops φ
  | .upskill _ _ _ φ => Op.add ∈ ops ∧ InSublanguage ops φ
  | .downskill _ _ _ φ => Op.sub ∈ ops ∧ InSublanguage ops φ
  | .reskill _ _ _ φ => Op.assign ∈ ops ∧ InSublanguage ops φ
  | .learn _ _ φ => Op.learn ∈ ops ∧ InSublanguage ops φ
  | .boxplus _ φ => Op.boxplus ∈ ops ∧ InSublanguage ops φ
  | .boxminus _ φ => Op.boxminus ∈ ops ∧ InSublanguage ops φ
  | .box _ φ => Op.box ∈ ops ∧ InSublanguage ops φ

instance instDecidableInSublanguage (ops : Finset Op) :
    (φ : Formula Atom Agent Skill) → Decidable (InSublanguage ops φ)
  | .atom _ => inferInstanceAs (Decidable True)
  | .neg φ => instDecidableInSublanguage ops φ
  | .imp φ ψ =>
      @instDecidableAnd _ _ (instDecidableInSublanguage ops φ) (instDecidableInSublanguage ops ψ)
  | .know _ φ => instDecidableInSublanguage ops φ
  | .common _ _ φ =>
      @instDecidableAnd _ _ inferInstance (instDecidableInSublanguage ops φ)
  | .distrib _ _ φ =>
      @instDecidableAnd _ _ inferInstance (instDecidableInSublanguage ops φ)
  | .everybody _ _ φ =>
      @instDecidableAnd _ _ inferInstance (instDecidableInSublanguage ops φ)
  | .field _ _ φ =>
      @instDecidableAnd _ _ inferInstance (instDecidableInSublanguage ops φ)
  | .upskill _ _ _ φ =>
      @instDecidableAnd _ _ inferInstance (instDecidableInSublanguage ops φ)
  | .downskill _ _ _ φ =>
      @instDecidableAnd _ _ inferInstance (instDecidableInSublanguage ops φ)
  | .reskill _ _ _ φ =>
      @instDecidableAnd _ _ inferInstance (instDecidableInSublanguage ops φ)
  | .learn _ _ φ =>
      @instDecidableAnd _ _ inferInstance (instDecidableInSublanguage ops φ)
  | .boxplus _ φ =>
      @instDecidableAnd _ _ inferInstance (instDecidableInSublanguage ops φ)
  | .boxminus _ φ =>
      @instDecidableAnd _ _ inferInstance (instDecidableInSublanguage ops φ)
  | .box _ φ =>
      @instDecidableAnd _ _ inferInstance (instDecidableInSublanguage ops φ)

/-- Sublanguage monotonicity under adding operators. -/
theorem InSublanguage.mono {ops ops' : Finset Op} (h : ops ⊆ ops')
    {φ : Formula Atom Agent Skill} (hφ : InSublanguage ops φ) : InSublanguage ops' φ := by
  induction φ with
  | atom _ => trivial
  | neg _ ih => exact ih hφ
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | know _ _ ih => exact ih hφ
  | common _ _ _ ih | distrib _ _ _ ih | everybody _ _ _ ih | field _ _ _ ih
  | upskill _ _ _ _ ih | downskill _ _ _ _ ih | reskill _ _ _ _ ih | learn _ _ _ ih
  | boxplus _ _ ih | boxminus _ _ ih | box _ _ ih => exact ⟨h hφ.1, ih hφ.2⟩

/-- Symbol length `|φ|` of a formula (Section 3.1, `example.tex:511-520`). -/
@[expose]
def length : Formula Atom Agent Skill → ℕ
  | .atom _ => 1
  | .neg φ => φ.length + 1
  | .imp φ ψ => φ.length + ψ.length + 3
  | .know _ φ => φ.length + 2
  | .common G _ φ => φ.length + 2 * G.card + 2
  | .distrib G _ φ => φ.length + 2 * G.card + 2
  | .everybody G _ φ => φ.length + 2 * G.card + 2
  | .field G _ φ => φ.length + 2 * G.card + 2
  | .upskill S _ _ φ => 2 * S.card + φ.length + 5
  | .downskill S _ _ φ => 2 * S.card + φ.length + 5
  | .reskill S _ _ φ => 2 * S.card + φ.length + 5
  | .learn _ _ φ => φ.length + 5
  | .boxplus _ φ => φ.length + 2
  | .boxminus _ φ => φ.length + 2
  | .box _ φ => φ.length + 2

/-- Whether agent `a` occurs anywhere in formula `φ`. -/
@[expose]
def agentOccurs (a : Agent) : Formula Atom Agent Skill → Prop
  | .atom _ => False
  | .neg φ => agentOccurs a φ
  | .imp φ ψ => agentOccurs a φ ∨ agentOccurs a ψ
  | .know b φ => a = b ∨ agentOccurs a φ
  | .common G _ φ => a ∈ G ∨ agentOccurs a φ
  | .distrib G _ φ => a ∈ G ∨ agentOccurs a φ
  | .everybody G _ φ => a ∈ G ∨ agentOccurs a φ
  | .field G _ φ => a ∈ G ∨ agentOccurs a φ
  | .upskill _ _ b φ => a = b ∨ agentOccurs a φ
  | .downskill _ _ b φ => a = b ∨ agentOccurs a φ
  | .reskill _ _ b φ => a = b ∨ agentOccurs a φ
  | .learn b c φ => a = b ∨ a = c ∨ agentOccurs a φ
  | .boxplus b φ => a = b ∨ agentOccurs a φ
  | .boxminus b φ => a = b ∨ agentOccurs a φ
  | .box b φ => a = b ∨ agentOccurs a φ

/-- Whether skill `s` occurs explicitly in an update modality of `φ`. -/
@[expose]
def skillOccurs (s : Skill) : Formula Atom Agent Skill → Prop
  | .atom _ => False
  | .neg φ => skillOccurs s φ
  | .imp φ ψ => skillOccurs s φ ∨ skillOccurs s ψ
  | .know _ φ | .common _ _ φ | .distrib _ _ φ | .everybody _ _ φ | .field _ _ φ
  | .learn _ _ φ | .boxplus _ φ | .boxminus _ φ | .box _ φ => skillOccurs s φ
  | .upskill S _ _ φ | .downskill S _ _ φ | .reskill S _ _ φ => s ∈ S ∨ skillOccurs s φ

/-- Map all skills appearing in a formula along a bijection `e : Skill ≃ Skill'`. -/
@[expose]
def mapSkill {Skill' : Type*} (e : Skill ≃ Skill') :
    Formula Atom Agent Skill → Formula Atom Agent Skill'
  | .atom p => .atom p
  | .neg φ => .neg (φ.mapSkill e)
  | .imp φ ψ => .imp (φ.mapSkill e) (ψ.mapSkill e)
  | .know a φ => .know a (φ.mapSkill e)
  | .common G hG φ => .common G hG (φ.mapSkill e)
  | .distrib G hG φ => .distrib G hG (φ.mapSkill e)
  | .everybody G hG φ => .everybody G hG (φ.mapSkill e)
  | .field G hG φ => .field G hG (φ.mapSkill e)
  | .upskill S hS a φ => .upskill (S.map e.toEmbedding) hS.map a (φ.mapSkill e)
  | .downskill S hS a φ => .downskill (S.map e.toEmbedding) hS.map a (φ.mapSkill e)
  | .reskill S hS a φ => .reskill (S.map e.toEmbedding) hS.map a (φ.mapSkill e)
  | .learn b a φ => .learn b a (φ.mapSkill e)
  | .boxplus a φ => .boxplus a (φ.mapSkill e)
  | .boxminus a φ => .boxminus a (φ.mapSkill e)
  | .box a φ => .box a (φ.mapSkill e)

end Formula

/-- A **weighted skill model** `(W, E, C, β)` (Definition `def:models`, `example.tex:273-286`). -/
@[ext]
structure Model (World Atom Agent Skill : Type*) where
  /-- The set of possible worlds is nonempty. -/
  nonempty : Nonempty World
  /-- Edge function assigning each pair of worlds a skill set. -/
  edge : World → World → Set Skill
  /-- Capability function assigning each agent a skill set. -/
  cap : Agent → Set Skill
  /-- Valuation assigning each world a set of atomic propositions. -/
  val : World → Set Atom
  /-- Positivity: if `E(w, u) = S`, then `w = u`. -/
  positivity : ∀ w u, edge w u = Set.univ → w = u
  /-- Symmetry: `E(w, u) = E(u, w)` for all worlds `w, u`. -/
  symmetry : ∀ w u, edge w u = edge u w

/-- Update capability function by adding skill set `S` to agent `a` (`C^{a+S}`). -/
@[expose]
def capAdd {Agent Skill : Type*} [DecidableEq Agent] (C : Agent → Set Skill) (a : Agent)
    (S : Set Skill) : Agent → Set Skill :=
  fun x => if x = a then C a ∪ S else C x

/-- Update capability function by removing skill set `S` from agent `a` (`C^{a-S}`). -/
@[expose]
def capSub {Agent Skill : Type*} [DecidableEq Agent] (C : Agent → Set Skill) (a : Agent)
    (S : Set Skill) : Agent → Set Skill :=
  fun x => if x = a then C a \ S else C x

/-- Update capability function by assigning skill set `S` to agent `a` (`C^{a=S}`). -/
@[expose]
def capAssign {Agent Skill : Type*} [DecidableEq Agent] (C : Agent → Set Skill) (a : Agent)
    (S : Set Skill) : Agent → Set Skill :=
  fun x => if x = a then S else C x

/-- Update capability function by copying agent `b`'s skills to agent `a` (`C^{a≡b}`). -/
@[expose]
def capLearn {Agent Skill : Type*} [DecidableEq Agent] (C : Agent → Set Skill) (a b : Agent) :
    Agent → Set Skill :=
  fun x => if x = a then C b else C x

theorem capAdd_apply {Agent Skill : Type*} [DecidableEq Agent] (C : Agent → Set Skill)
    (a : Agent) (S : Set Skill) (x : Agent) :
    capAdd C a S x = if x = a then C a ∪ S else C x := rfl

theorem capSub_apply {Agent Skill : Type*} [DecidableEq Agent] (C : Agent → Set Skill)
    (a : Agent) (S : Set Skill) (x : Agent) :
    capSub C a S x = if x = a then C a \ S else C x := rfl

theorem capAssign_apply {Agent Skill : Type*} [DecidableEq Agent] (C : Agent → Set Skill)
    (a : Agent) (S : Set Skill) (x : Agent) :
    capAssign C a S x = if x = a then S else C x := rfl

theorem capLearn_apply {Agent Skill : Type*} [DecidableEq Agent] (C : Agent → Set Skill)
    (a b x : Agent) :
    capLearn C a b x = if x = a then C b else C x := rfl

theorem Formula.top_eq {Atom Agent Skill : Type*} (p₀ : Atom) :
    (Formula.top p₀ : Formula Atom Agent Skill) = .imp (.atom p₀) (.atom p₀) := rfl

theorem Formula.bot_eq {Atom Agent Skill : Type*} (p₀ : Atom) :
    (Formula.bot p₀ : Formula Atom Agent Skill) = .neg (Formula.top p₀) := rfl

theorem Formula.and_eq {Atom Agent Skill : Type*} (φ ψ : Formula Atom Agent Skill) :
    φ.and ψ = .neg (.imp φ (.neg ψ)) := rfl

theorem Formula.or_eq {Atom Agent Skill : Type*} (φ ψ : Formula Atom Agent Skill) :
    φ.or ψ = .imp (.neg φ) ψ := rfl

theorem Formula.kHat_eq {Atom Agent Skill : Type*} (a : Agent) (φ : Formula Atom Agent Skill) :
    Formula.kHat a φ = .neg (.know a (.neg φ)) := rfl

theorem Formula.diamondplus_eq {Atom Agent Skill : Type*} (a : Agent)
    (φ : Formula Atom Agent Skill) :
    Formula.diamondplus a φ = .neg (.boxplus a (.neg φ)) := rfl

theorem Formula.diamondminus_eq {Atom Agent Skill : Type*} (a : Agent)
    (φ : Formula Atom Agent Skill) :
    Formula.diamondminus a φ = .neg (.boxminus a (.neg φ)) := rfl

theorem Formula.diamond_eq {Atom Agent Skill : Type*} (a : Agent)
    (φ : Formula Atom Agent Skill) :
    Formula.diamond a φ = .neg (.box a (.neg φ)) := rfl

@[simp] theorem Formula.disj_nil {Atom Agent Skill : Type*} (p₀ : Atom) :
    (Formula.disj p₀ [] : Formula Atom Agent Skill) = Formula.bot p₀ := rfl

@[simp] theorem Formula.disj_singleton {Atom Agent Skill : Type*} (p₀ : Atom)
    (φ : Formula Atom Agent Skill) : Formula.disj p₀ [φ] = φ := rfl

@[simp] theorem Formula.disj_cons_cons {Atom Agent Skill : Type*} (p₀ : Atom)
    (φ ψ : Formula Atom Agent Skill) (rest : List (Formula Atom Agent Skill)) :
    Formula.disj p₀ (φ :: ψ :: rest) = φ.or (Formula.disj p₀ (ψ :: rest)) := rfl

@[simp] theorem Formula.inSublanguage_atom {Atom Agent Skill : Type*} (ops : Finset Op)
    (p : Atom) : (Formula.atom p : Formula Atom Agent Skill).InSublanguage ops := trivial

@[simp] theorem Formula.inSublanguage_neg {Atom Agent Skill : Type*} (ops : Finset Op)
    (φ : Formula Atom Agent Skill) :
    (Formula.neg φ).InSublanguage ops ↔ φ.InSublanguage ops := Iff.rfl

theorem Formula.inSublanguage_imp {Atom Agent Skill : Type*} (ops : Finset Op)
    (φ ψ : Formula Atom Agent Skill) :
    (Formula.imp φ ψ).InSublanguage ops ↔ φ.InSublanguage ops ∧ ψ.InSublanguage ops := Iff.rfl

@[simp] theorem Formula.inSublanguage_know {Atom Agent Skill : Type*} (ops : Finset Op)
    (a : Agent) (φ : Formula Atom Agent Skill) :
    (Formula.know a φ).InSublanguage ops ↔ φ.InSublanguage ops := Iff.rfl

theorem Formula.inSublanguage_common {Atom Agent Skill : Type*} (ops : Finset Op)
    (G : Finset Agent) (hG : G.Nonempty) (φ : Formula Atom Agent Skill) :
    (Formula.common G hG φ).InSublanguage ops ↔ Op.C ∈ ops ∧ φ.InSublanguage ops := Iff.rfl

theorem Formula.inSublanguage_distrib {Atom Agent Skill : Type*} (ops : Finset Op)
    (G : Finset Agent) (hG : G.Nonempty) (φ : Formula Atom Agent Skill) :
    (Formula.distrib G hG φ).InSublanguage ops ↔ Op.D ∈ ops ∧ φ.InSublanguage ops := Iff.rfl

theorem Formula.inSublanguage_everybody {Atom Agent Skill : Type*} (ops : Finset Op)
    (G : Finset Agent) (hG : G.Nonempty) (φ : Formula Atom Agent Skill) :
    (Formula.everybody G hG φ).InSublanguage ops ↔ Op.E ∈ ops ∧ φ.InSublanguage ops := Iff.rfl

theorem Formula.inSublanguage_field {Atom Agent Skill : Type*} (ops : Finset Op)
    (G : Finset Agent) (hG : G.Nonempty) (φ : Formula Atom Agent Skill) :
    (Formula.field G hG φ).InSublanguage ops ↔ Op.F ∈ ops ∧ φ.InSublanguage ops := Iff.rfl

theorem Formula.inSublanguage_upskill {Atom Agent Skill : Type*} (ops : Finset Op)
    (S : Finset Skill) (hS : S.Nonempty) (a : Agent) (φ : Formula Atom Agent Skill) :
    (Formula.upskill S hS a φ).InSublanguage ops ↔ Op.add ∈ ops ∧ φ.InSublanguage ops := Iff.rfl

theorem Formula.inSublanguage_downskill {Atom Agent Skill : Type*} (ops : Finset Op)
    (S : Finset Skill) (hS : S.Nonempty) (a : Agent) (φ : Formula Atom Agent Skill) :
    (Formula.downskill S hS a φ).InSublanguage ops ↔ Op.sub ∈ ops ∧ φ.InSublanguage ops := Iff.rfl

theorem Formula.inSublanguage_reskill {Atom Agent Skill : Type*} (ops : Finset Op)
    (S : Finset Skill) (hS : S.Nonempty) (a : Agent) (φ : Formula Atom Agent Skill) :
    (Formula.reskill S hS a φ).InSublanguage ops ↔ Op.assign ∈ ops ∧ φ.InSublanguage ops := Iff.rfl

theorem Formula.inSublanguage_learn {Atom Agent Skill : Type*} (ops : Finset Op)
    (b a : Agent) (φ : Formula Atom Agent Skill) :
    (Formula.learn b a φ).InSublanguage ops ↔ Op.learn ∈ ops ∧ φ.InSublanguage ops := Iff.rfl

theorem Formula.inSublanguage_boxplus {Atom Agent Skill : Type*} (ops : Finset Op)
    (a : Agent) (φ : Formula Atom Agent Skill) :
    (Formula.boxplus a φ).InSublanguage ops ↔ Op.boxplus ∈ ops ∧ φ.InSublanguage ops := Iff.rfl

theorem Formula.inSublanguage_boxminus {Atom Agent Skill : Type*} (ops : Finset Op)
    (a : Agent) (φ : Formula Atom Agent Skill) :
    (Formula.boxminus a φ).InSublanguage ops ↔ Op.boxminus ∈ ops ∧ φ.InSublanguage ops := Iff.rfl

theorem Formula.inSublanguage_box {Atom Agent Skill : Type*} (ops : Finset Op)
    (a : Agent) (φ : Formula Atom Agent Skill) :
    (Formula.box a φ).InSublanguage ops ↔ Op.box ∈ ops ∧ φ.InSublanguage ops := Iff.rfl

@[simp] theorem Formula.length_atom {Atom Agent Skill : Type*} (p : Atom) :
    (Formula.atom p : Formula Atom Agent Skill).length = 1 := rfl
@[simp] theorem Formula.length_neg {Atom Agent Skill : Type*} (φ : Formula Atom Agent Skill) :
    (Formula.neg φ).length = φ.length + 1 := rfl
@[simp] theorem Formula.length_imp {Atom Agent Skill : Type*} (φ ψ : Formula Atom Agent Skill) :
    (Formula.imp φ ψ).length = φ.length + ψ.length + 3 := rfl
@[simp] theorem Formula.length_know {Atom Agent Skill : Type*} (a : Agent)
    (φ : Formula Atom Agent Skill) : (Formula.know a φ).length = φ.length + 2 := rfl
@[simp] theorem Formula.length_common {Atom Agent Skill : Type*} (G : Finset Agent)
    (hG : G.Nonempty) (φ : Formula Atom Agent Skill) :
    (Formula.common G hG φ).length = φ.length + 2 * G.card + 2 := rfl
@[simp] theorem Formula.length_distrib {Atom Agent Skill : Type*} (G : Finset Agent)
    (hG : G.Nonempty) (φ : Formula Atom Agent Skill) :
    (Formula.distrib G hG φ).length = φ.length + 2 * G.card + 2 := rfl
@[simp] theorem Formula.length_everybody {Atom Agent Skill : Type*} (G : Finset Agent)
    (hG : G.Nonempty) (φ : Formula Atom Agent Skill) :
    (Formula.everybody G hG φ).length = φ.length + 2 * G.card + 2 := rfl
@[simp] theorem Formula.length_field {Atom Agent Skill : Type*} (G : Finset Agent)
    (hG : G.Nonempty) (φ : Formula Atom Agent Skill) :
    (Formula.field G hG φ).length = φ.length + 2 * G.card + 2 := rfl
@[simp] theorem Formula.length_upskill {Atom Agent Skill : Type*} (S : Finset Skill)
    (hS : S.Nonempty) (a : Agent) (φ : Formula Atom Agent Skill) :
    (Formula.upskill S hS a φ).length = 2 * S.card + φ.length + 5 := rfl
@[simp] theorem Formula.length_downskill {Atom Agent Skill : Type*} (S : Finset Skill)
    (hS : S.Nonempty) (a : Agent) (φ : Formula Atom Agent Skill) :
    (Formula.downskill S hS a φ).length = 2 * S.card + φ.length + 5 := rfl
@[simp] theorem Formula.length_reskill {Atom Agent Skill : Type*} (S : Finset Skill)
    (hS : S.Nonempty) (a : Agent) (φ : Formula Atom Agent Skill) :
    (Formula.reskill S hS a φ).length = 2 * S.card + φ.length + 5 := rfl
@[simp] theorem Formula.length_learn {Atom Agent Skill : Type*} (b a : Agent)
    (φ : Formula Atom Agent Skill) : (Formula.learn b a φ).length = φ.length + 5 := rfl
@[simp] theorem Formula.length_boxplus {Atom Agent Skill : Type*} (a : Agent)
    (φ : Formula Atom Agent Skill) : (Formula.boxplus a φ).length = φ.length + 2 := rfl
@[simp] theorem Formula.length_boxminus {Atom Agent Skill : Type*} (a : Agent)
    (φ : Formula Atom Agent Skill) : (Formula.boxminus a φ).length = φ.length + 2 := rfl
@[simp] theorem Formula.length_box {Atom Agent Skill : Type*} (a : Agent)
    (φ : Formula Atom Agent Skill) : (Formula.box a φ).length = φ.length + 2 := rfl

theorem Formula.agentOccurs_atom {Atom Agent Skill : Type*} (a : Agent) (p : Atom) :
    (Formula.atom p : Formula Atom Agent Skill).agentOccurs a ↔ False := Iff.rfl
theorem Formula.agentOccurs_neg {Atom Agent Skill : Type*} (a : Agent)
    (φ : Formula Atom Agent Skill) : (Formula.neg φ).agentOccurs a ↔ φ.agentOccurs a := Iff.rfl
theorem Formula.agentOccurs_imp {Atom Agent Skill : Type*} (a : Agent)
    (φ ψ : Formula Atom Agent Skill) :
    (Formula.imp φ ψ).agentOccurs a ↔ φ.agentOccurs a ∨ ψ.agentOccurs a := Iff.rfl
theorem Formula.agentOccurs_know {Atom Agent Skill : Type*} (a b : Agent)
    (φ : Formula Atom Agent Skill) :
    (Formula.know b φ).agentOccurs a ↔ a = b ∨ φ.agentOccurs a := Iff.rfl
theorem Formula.agentOccurs_learn {Atom Agent Skill : Type*} (a b c : Agent)
    (φ : Formula Atom Agent Skill) :
    (Formula.learn b c φ).agentOccurs a ↔ a = b ∨ a = c ∨ φ.agentOccurs a := Iff.rfl

namespace Model

variable {World Atom Agent Skill : Type*}

/-- Abbreviation for `capAdd` inside `namespace Model`. -/
abbrev capAdd := @Papers.arxiv_2410_22763.capAdd

/-- Abbreviation for `capSub` inside `namespace Model`. -/
abbrev capSub := @Papers.arxiv_2410_22763.capSub

/-- Abbreviation for `capAssign` inside `namespace Model`. -/
abbrev capAssign := @Papers.arxiv_2410_22763.capAssign

/-- Abbreviation for `capLearn` inside `namespace Model`. -/
abbrev capLearn := @Papers.arxiv_2410_22763.capLearn

/-- Updated model `(W, E, C^{a+S}, β)`. -/
@[expose]
def updateAdd [DecidableEq Agent] (M : Model World Atom Agent Skill) (a : Agent)
    (S : Set Skill) : Model World Atom Agent Skill :=
  { M with cap := Papers.arxiv_2410_22763.capAdd M.cap a S }

/-- Updated model `(W, E, C^{a-S}, β)`. -/
@[expose]
def updateSub [DecidableEq Agent] (M : Model World Atom Agent Skill) (a : Agent)
    (S : Set Skill) : Model World Atom Agent Skill :=
  { M with cap := Papers.arxiv_2410_22763.capSub M.cap a S }

/-- Updated model `(W, E, C^{a=S}, β)`. -/
@[expose]
def updateAssign [DecidableEq Agent] (M : Model World Atom Agent Skill) (a : Agent)
    (S : Set Skill) : Model World Atom Agent Skill :=
  { M with cap := Papers.arxiv_2410_22763.capAssign M.cap a S }

/-- Updated model `(W, E, C^{a≡b}, β)`. -/
@[expose]
def updateLearn [DecidableEq Agent] (M : Model World Atom Agent Skill) (a b : Agent) :
    Model World Atom Agent Skill :=
  { M with cap := Papers.arxiv_2410_22763.capLearn M.cap a b }

@[simp] theorem updateAdd_edge [DecidableEq Agent] (M : Model World Atom Agent Skill) (a : Agent)
    (S : Set Skill) : (M.updateAdd a S).edge = M.edge := rfl

@[simp] theorem updateAdd_val [DecidableEq Agent] (M : Model World Atom Agent Skill) (a : Agent)
    (S : Set Skill) : (M.updateAdd a S).val = M.val := rfl

@[simp] theorem updateAdd_cap [DecidableEq Agent] (M : Model World Atom Agent Skill) (a : Agent)
    (S : Set Skill) : (M.updateAdd a S).cap = Papers.arxiv_2410_22763.capAdd M.cap a S := rfl

@[simp] theorem updateSub_edge [DecidableEq Agent] (M : Model World Atom Agent Skill) (a : Agent)
    (S : Set Skill) : (M.updateSub a S).edge = M.edge := rfl

@[simp] theorem updateSub_val [DecidableEq Agent] (M : Model World Atom Agent Skill) (a : Agent)
    (S : Set Skill) : (M.updateSub a S).val = M.val := rfl

@[simp] theorem updateSub_cap [DecidableEq Agent] (M : Model World Atom Agent Skill) (a : Agent)
    (S : Set Skill) : (M.updateSub a S).cap = Papers.arxiv_2410_22763.capSub M.cap a S := rfl

@[simp] theorem updateAssign_edge [DecidableEq Agent] (M : Model World Atom Agent Skill)
    (a : Agent) (S : Set Skill) : (M.updateAssign a S).edge = M.edge := rfl

@[simp] theorem updateAssign_val [DecidableEq Agent] (M : Model World Atom Agent Skill)
    (a : Agent) (S : Set Skill) : (M.updateAssign a S).val = M.val := rfl

@[simp] theorem updateAssign_cap [DecidableEq Agent] (M : Model World Atom Agent Skill)
    (a : Agent) (S : Set Skill) :
    (M.updateAssign a S).cap = Papers.arxiv_2410_22763.capAssign M.cap a S := rfl

@[simp] theorem updateLearn_edge [DecidableEq Agent] (M : Model World Atom Agent Skill)
    (a b : Agent) : (M.updateLearn a b).edge = M.edge := rfl

@[simp] theorem updateLearn_val [DecidableEq Agent] (M : Model World Atom Agent Skill)
    (a b : Agent) : (M.updateLearn a b).val = M.val := rfl

@[simp] theorem updateLearn_cap [DecidableEq Agent] (M : Model World Atom Agent Skill)
    (a b : Agent) :
    (M.updateLearn a b).cap = Papers.arxiv_2410_22763.capLearn M.cap a b := rfl

/-- Transport a model along a bijection of skills `e : Skill ≃ Skill'`. -/
@[expose]
def mapSkill {Skill' : Type*} (e : Skill ≃ Skill') (M : Model World Atom Agent Skill) :
    Model World Atom Agent Skill' where
  nonempty := M.nonempty
  edge w u := e '' M.edge w u
  cap a := e '' M.cap a
  val := M.val
  positivity w u h := by
    apply M.positivity w u
    ext s
    have hmem : e s ∈ e '' M.edge w u := by rw [h]; exact Set.mem_univ _
    rcases hmem with ⟨t, ht, hst⟩
    simpa [e.injective hst] using ht
  symmetry w u := by rw [M.symmetry w u]

end Model

/-- **Satisfaction relation** `M, w ⊨ φ` (Definition `def:semantics`, `example.tex:290-318`). -/
@[expose]
def Satisfies {World Atom Agent Skill : Type*} [DecidableEq Agent]
    (M : Model World Atom Agent Skill) (w : World) : Formula Atom Agent Skill → Prop
  | .atom p => p ∈ M.val w
  | .neg ψ => ¬Satisfies M w ψ
  | .imp ψ χ => Satisfies M w ψ → Satisfies M w χ
  | .know a ψ => ∀ u, M.cap a ⊆ M.edge w u → Satisfies M u ψ
  | .everybody G _ ψ => ∀ a ∈ G, ∀ u, M.cap a ⊆ M.edge w u → Satisfies M u ψ
  | .common G _ ψ =>
      ∀ u, Relation.TransGen (fun x y => ∃ a ∈ G, M.cap a ⊆ M.edge x y) w u → Satisfies M u ψ
  | .distrib G _ ψ => ∀ u, (⋃ a ∈ G, M.cap a) ⊆ M.edge w u → Satisfies M u ψ
  | .field G _ ψ => ∀ u, (⋂ a ∈ G, M.cap a) ⊆ M.edge w u → Satisfies M u ψ
  | .upskill S _ a ψ => Satisfies (M.updateAdd a (S : Set Skill)) w ψ
  | .downskill S _ a ψ => Satisfies (M.updateSub a (S : Set Skill)) w ψ
  | .reskill S _ a ψ => Satisfies (M.updateAssign a (S : Set Skill)) w ψ
  | .learn b a ψ => Satisfies (M.updateLearn a b) w ψ
  | .boxplus a ψ => ∀ (S : Finset Skill), S.Nonempty → Satisfies (M.updateAdd a (S : Set Skill)) w ψ
  | .boxminus a ψ => ∀ (S : Finset Skill), S.Nonempty →
    Satisfies (M.updateSub a (S : Set Skill)) w ψ
  | .box a ψ => ∀ (S : Finset Skill), S.Nonempty → Satisfies (M.updateAssign a (S : Set Skill)) w ψ

section SemanticAPI

variable {World Atom Agent Skill : Type*} [DecidableEq Agent]

theorem satisfies_atom (M : Model World Atom Agent Skill) (w : World) (p : Atom) :
    Satisfies M w (.atom p) ↔ p ∈ M.val w := Iff.rfl
theorem satisfies_neg (M : Model World Atom Agent Skill) (w : World)
    (ψ : Formula Atom Agent Skill) : Satisfies M w (.neg ψ) ↔ ¬Satisfies M w ψ := Iff.rfl
theorem satisfies_imp (M : Model World Atom Agent Skill) (w : World)
    (ψ χ : Formula Atom Agent Skill) :
    Satisfies M w (.imp ψ χ) ↔ (Satisfies M w ψ → Satisfies M w χ) := Iff.rfl
theorem satisfies_know (M : Model World Atom Agent Skill) (w : World) (a : Agent)
    (ψ : Formula Atom Agent Skill) :
    Satisfies M w (.know a ψ) ↔ ∀ u, M.cap a ⊆ M.edge w u → Satisfies M u ψ := Iff.rfl
theorem satisfies_everybody (M : Model World Atom Agent Skill) (w : World)
    (G : Finset Agent) (hG : G.Nonempty) (ψ : Formula Atom Agent Skill) :
    Satisfies M w (.everybody G hG ψ) ↔ ∀ a ∈ G, ∀ u, M.cap a ⊆ M.edge w u → Satisfies M u ψ :=
  Iff.rfl
theorem satisfies_common (M : Model World Atom Agent Skill) (w : World)
    (G : Finset Agent) (hG : G.Nonempty) (ψ : Formula Atom Agent Skill) :
    Satisfies M w (.common G hG ψ) ↔
      ∀ u, Relation.TransGen (fun x y => ∃ a ∈ G, M.cap a ⊆ M.edge x y) w u → Satisfies M u ψ :=
  Iff.rfl
theorem satisfies_distrib (M : Model World Atom Agent Skill) (w : World)
    (G : Finset Agent) (hG : G.Nonempty) (ψ : Formula Atom Agent Skill) :
    Satisfies M w (.distrib G hG ψ) ↔ ∀ u, (⋃ a ∈ G, M.cap a) ⊆ M.edge w u → Satisfies M u ψ :=
  Iff.rfl
theorem satisfies_field (M : Model World Atom Agent Skill) (w : World)
    (G : Finset Agent) (hG : G.Nonempty) (ψ : Formula Atom Agent Skill) :
    Satisfies M w (.field G hG ψ) ↔ ∀ u, (⋂ a ∈ G, M.cap a) ⊆ M.edge w u → Satisfies M u ψ :=
  Iff.rfl
theorem satisfies_upskill (M : Model World Atom Agent Skill) (w : World)
    (S : Finset Skill) (hS : S.Nonempty) (a : Agent) (ψ : Formula Atom Agent Skill) :
    Satisfies M w (.upskill S hS a ψ) ↔ Satisfies (M.updateAdd a (S : Set Skill)) w ψ := Iff.rfl
theorem satisfies_downskill (M : Model World Atom Agent Skill) (w : World)
    (S : Finset Skill) (hS : S.Nonempty) (a : Agent) (ψ : Formula Atom Agent Skill) :
    Satisfies M w (.downskill S hS a ψ) ↔ Satisfies (M.updateSub a (S : Set Skill)) w ψ := Iff.rfl
theorem satisfies_reskill (M : Model World Atom Agent Skill) (w : World)
    (S : Finset Skill) (hS : S.Nonempty) (a : Agent) (ψ : Formula Atom Agent Skill) :
    Satisfies M w (.reskill S hS a ψ) ↔ Satisfies (M.updateAssign a (S : Set Skill)) w ψ :=
  Iff.rfl
theorem satisfies_learn (M : Model World Atom Agent Skill) (w : World) (b a : Agent)
    (ψ : Formula Atom Agent Skill) :
    Satisfies M w (.learn b a ψ) ↔ Satisfies (M.updateLearn a b) w ψ := Iff.rfl
theorem satisfies_boxplus (M : Model World Atom Agent Skill) (w : World) (a : Agent)
    (ψ : Formula Atom Agent Skill) :
    Satisfies M w (.boxplus a ψ) ↔
      ∀ S : Finset Skill, S.Nonempty → Satisfies (M.updateAdd a (S : Set Skill)) w ψ := Iff.rfl
theorem satisfies_boxminus (M : Model World Atom Agent Skill) (w : World) (a : Agent)
    (ψ : Formula Atom Agent Skill) :
    Satisfies M w (.boxminus a ψ) ↔
      ∀ S : Finset Skill, S.Nonempty → Satisfies (M.updateSub a (S : Set Skill)) w ψ := Iff.rfl
theorem satisfies_box (M : Model World Atom Agent Skill) (w : World) (a : Agent)
    (ψ : Formula Atom Agent Skill) :
    Satisfies M w (.box a ψ) ↔
      ∀ S : Finset Skill, S.Nonempty → Satisfies (M.updateAssign a (S : Set Skill)) w ψ := Iff.rfl

theorem Model.updateAdd_eq (M : Model World Atom Agent Skill) (a : Agent) (S : Set Skill) :
    M.updateAdd a S = { M with cap := Papers.arxiv_2410_22763.capAdd M.cap a S } := rfl
theorem Model.updateSub_eq (M : Model World Atom Agent Skill) (a : Agent) (S : Set Skill) :
    M.updateSub a S = { M with cap := Papers.arxiv_2410_22763.capSub M.cap a S } := rfl
theorem Model.updateAssign_eq (M : Model World Atom Agent Skill) (a : Agent) (S : Set Skill) :
    M.updateAssign a S = { M with cap := Papers.arxiv_2410_22763.capAssign M.cap a S } := rfl
theorem Model.updateLearn_eq (M : Model World Atom Agent Skill) (a b : Agent) :
    M.updateLearn a b = { M with cap := Papers.arxiv_2410_22763.capLearn M.cap a b } := rfl

/-- Direct equivalence between `Satisfies M w (.common G hG ψ)` and iterated mutual knowledge
`∀ n ≥ 1, Satisfies M w (Formula.mutualIter G hG n ψ)` (`example.tex:300`). -/
theorem satisfies_common_iff_forall_mutualIter (M : Model World Atom Agent Skill)
    (G : Finset Agent) (hG : G.Nonempty) (ψ : Formula Atom Agent Skill) (w : World) :
    Satisfies M w (.common G hG ψ) ↔
      ∀ n : ℕ, Satisfies M w (Formula.mutualIter G hG (n + 1) ψ) := by
  let R : World → World → Prop := fun x y => ∃ a ∈ G, M.cap a ⊆ M.edge x y
  have hstep : ∀ (n : ℕ) (x : World),
      Satisfies M x (Formula.mutualIter G hG (n + 1) ψ) ↔
        ∀ y, R x y → Satisfies M y (Formula.mutualIter G hG n ψ) := by
    intro n x
    simp only [Formula.mutualIter, Satisfies, R]
    constructor
    · rintro h y ⟨a, ha, hsub⟩
      exact h a ha y hsub
    · intro h a ha y hsub
      exact h y ⟨a, ha, hsub⟩
  constructor
  · intro h n
    induction n generalizing w with
    | zero =>
      rw [hstep]
      intro y hy
      exact h y (.single hy)
    | succ n ih =>
      rw [hstep]
      intro y hy
      exact ih y fun z hz => h z (.head hy hz)
  · intro h u hu
    induction hu using Relation.TransGen.head_induction_on with
    | single hxy => exact (hstep 0 _).1 (h 0) _ hxy
    | head hxy _ ih =>
      have hsucc : ∀ n, Satisfies M _ (Formula.mutualIter G hG (n + 1) ψ) :=
        fun n => (hstep (n + 1) _).1 (h (n + 1)) _ hxy
      exact ih hsucc

/-- Satisfaction of derived connectives. -/
@[simp]
theorem satisfies_top {p₀ : Atom} (M : Model World Atom Agent Skill) (w : World) :
    Satisfies M w (Formula.top p₀) ↔ True := by
  simp [Formula.top, Satisfies]

@[simp]
theorem satisfies_bot {p₀ : Atom} (M : Model World Atom Agent Skill) (w : World) :
    Satisfies M w (Formula.bot p₀) ↔ False := by
  simp [Formula.bot, Formula.top, Satisfies]

@[simp]
theorem satisfies_and (M : Model World Atom Agent Skill) (w : World)
    (φ ψ : Formula Atom Agent Skill) :
    Satisfies M w (φ.and ψ) ↔ Satisfies M w φ ∧ Satisfies M w ψ := by
  simp only [Formula.and, Satisfies]
  tauto

@[simp]
theorem satisfies_or (M : Model World Atom Agent Skill) (w : World)
    (φ ψ : Formula Atom Agent Skill) :
    Satisfies M w (φ.or ψ) ↔ Satisfies M w φ ∨ Satisfies M w ψ := by
  simp only [Formula.or, Satisfies]
  tauto

@[simp]
theorem satisfies_iff (M : Model World Atom Agent Skill) (w : World)
    (φ ψ : Formula Atom Agent Skill) :
    Satisfies M w (φ.iff ψ) ↔ (Satisfies M w φ ↔ Satisfies M w ψ) := by
  simp only [Formula.iff, satisfies_and, Satisfies]
  tauto

@[simp]
theorem satisfies_kHat (M : Model World Atom Agent Skill) (w : World)
    (a : Agent) (φ : Formula Atom Agent Skill) :
    Satisfies M w (Formula.kHat a φ) ↔ ∃ u, M.cap a ⊆ M.edge w u ∧ Satisfies M u φ := by
  simp [Formula.kHat, Satisfies]

@[simp]
theorem satisfies_diamondplus (M : Model World Atom Agent Skill) (w : World)
    (a : Agent) (φ : Formula Atom Agent Skill) :
    Satisfies M w (Formula.diamondplus a φ) ↔
      ∃ S : Finset Skill, S.Nonempty ∧ Satisfies (M.updateAdd a (S : Set Skill)) w φ := by
  simp [Formula.diamondplus, Satisfies]

@[simp]
theorem satisfies_diamondminus (M : Model World Atom Agent Skill) (w : World)
    (a : Agent) (φ : Formula Atom Agent Skill) :
    Satisfies M w (Formula.diamondminus a φ) ↔
      ∃ S : Finset Skill, S.Nonempty ∧ Satisfies (M.updateSub a (S : Set Skill)) w φ := by
  simp [Formula.diamondminus, Satisfies]

@[simp]
theorem satisfies_diamond (M : Model World Atom Agent Skill) (w : World)
    (a : Agent) (φ : Formula Atom Agent Skill) :
    Satisfies M w (Formula.diamond a φ) ↔
      ∃ S : Finset Skill, S.Nonempty ∧ Satisfies (M.updateAssign a (S : Set Skill)) w φ := by
  simp [Formula.diamond, Satisfies]

theorem satisfies_conj_iff {p₀ : Atom} (M : Model World Atom Agent Skill) (w : World) :
    ∀ l : List (Formula Atom Agent Skill),
      Satisfies M w (Formula.conj p₀ l) ↔ ∀ φ ∈ l, Satisfies M w φ
  | [] => by simp [Formula.conj]
  | [φ] => by simp [Formula.conj]
  | φ :: ψ :: rest => by
      simp only [Formula.conj, satisfies_and, satisfies_conj_iff M w (ψ :: rest), List.mem_cons]
      constructor
      · rintro ⟨hφ, hrest⟩ χ (rfl | hχ)
        · exact hφ
        · exact hrest χ hχ
      · intro h
        exact ⟨h φ (Or.inl rfl), fun χ hχ => h χ (Or.inr hχ)⟩

theorem satisfies_disj_iff {p₀ : Atom} (M : Model World Atom Agent Skill) (w : World) :
    ∀ l : List (Formula Atom Agent Skill),
      Satisfies M w (Formula.disj p₀ l) ↔ ∃ φ ∈ l, Satisfies M w φ
  | [] => by simp [Formula.disj]
  | [φ] => by simp [Formula.disj]
  | φ :: ψ :: rest => by
      simp only [Formula.disj, satisfies_or, satisfies_disj_iff M w (ψ :: rest), List.mem_cons]
      constructor
      · rintro (hφ | ⟨χ, hχ, hsat⟩)
        · exact ⟨φ, Or.inl rfl, hφ⟩
        · exact ⟨χ, Or.inr hχ, hsat⟩
      · rintro ⟨χ, rfl | hχ, hsat⟩
        · exact Or.inl hsat
        · exact Or.inr ⟨χ, hχ, hsat⟩

/-- **Agent-locality of satisfaction**: two models sharing worlds, edges, and valuation that
agree on `cap` for every agent occurring in `φ` satisfy `φ` at the same worlds. -/
theorem satisfies_congr_cap {M₁ M₂ : Model World Atom Agent Skill}
    (hedge : M₁.edge = M₂.edge) (hval : M₁.val = M₂.val)
    {φ : Formula Atom Agent Skill}
    (hcap : ∀ a, φ.agentOccurs a → M₁.cap a = M₂.cap a) :
    ∀ w, Satisfies M₁ w φ ↔ Satisfies M₂ w φ := by
  induction φ generalizing M₁ M₂ with
  | atom p =>
    intro w
    simp [Satisfies, hval]
  | neg ψ ih =>
    intro w
    exact not_congr (ih hedge hval hcap w)
  | imp ψ χ ih₁ ih₂ =>
    intro w
    exact imp_congr (ih₁ hedge hval (fun a ha => hcap a (Or.inl ha)) w)
      (ih₂ hedge hval (fun a ha => hcap a (Or.inr ha)) w)
  | know a ψ ih =>
    intro w
    simp only [Satisfies, hedge, hcap a (Or.inl rfl)]
    exact forall_congr' fun u => imp_congr_right fun _ =>
      ih hedge hval (fun b hb => hcap b (Or.inr hb)) u
  | everybody G hG ψ ih =>
    intro w
    simp only [Satisfies, hedge]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    rw [hcap a (Or.inl ha)]
    exact forall_congr' fun u => imp_congr_right fun _ =>
      ih hedge hval (fun b hb => hcap b (Or.inr hb)) u
  | common G hG ψ ih =>
    intro w
    have hrel : (fun x y => ∃ a ∈ G, M₁.cap a ⊆ M₁.edge x y) =
        (fun x y => ∃ a ∈ G, M₂.cap a ⊆ M₂.edge x y) := by
      ext x y
      refine exists_congr fun a => and_congr_right fun ha => ?_
      rw [hedge, hcap a (Or.inl ha)]
    simp only [Satisfies, hrel]
    exact forall_congr' fun u => imp_congr_right fun _ =>
      ih hedge hval (fun b hb => hcap b (Or.inr hb)) u
  | distrib G hG ψ ih =>
    intro w
    have hunion : (⋃ a ∈ G, M₁.cap a) = (⋃ a ∈ G, M₂.cap a) := by
      ext s
      simp only [Set.mem_iUnion]
      exact exists_congr fun a => exists_congr fun ha => by rw [hcap a (Or.inl ha)]
    simp only [Satisfies, hedge, hunion]
    exact forall_congr' fun u => imp_congr_right fun _ =>
      ih hedge hval (fun b hb => hcap b (Or.inr hb)) u
  | field G hG ψ ih =>
    intro w
    have hinter : (⋂ a ∈ G, M₁.cap a) = (⋂ a ∈ G, M₂.cap a) := by
      ext s
      simp only [Set.mem_iInter]
      exact forall_congr' fun a => forall_congr' fun ha => by rw [hcap a (Or.inl ha)]
    simp only [Satisfies, hedge, hinter]
    exact forall_congr' fun u => imp_congr_right fun _ =>
      ih hedge hval (fun b hb => hcap b (Or.inr hb)) u
  | upskill S hS a ψ ih =>
    intro w
    simp only [Satisfies]
    refine ih (M₁ := M₁.updateAdd a (S : Set Skill)) (M₂ := M₂.updateAdd a (S : Set Skill))
      hedge hval (fun b hb => ?_) w
    simp only [Model.updateAdd, capAdd]
    split_ifs with hba
    · subst hba; rw [hcap b (Or.inl rfl)]
    · exact hcap b (Or.inr hb)
  | downskill S hS a ψ ih =>
    intro w
    simp only [Satisfies]
    refine ih (M₁ := M₁.updateSub a (S : Set Skill)) (M₂ := M₂.updateSub a (S : Set Skill))
      hedge hval (fun b hb => ?_) w
    simp only [Model.updateSub, capSub]
    split_ifs with hba
    · subst hba; rw [hcap b (Or.inl rfl)]
    · exact hcap b (Or.inr hb)
  | reskill S hS a ψ ih =>
    intro w
    simp only [Satisfies]
    refine ih (M₁ := M₁.updateAssign a (S : Set Skill)) (M₂ := M₂.updateAssign a (S : Set Skill))
      hedge hval (fun b hb => ?_) w
    simp only [Model.updateAssign, capAssign]
    split_ifs with hba
    · rfl
    · exact hcap b (Or.inr hb)
  | learn b a ψ ih =>
    intro w
    simp only [Satisfies]
    refine ih (M₁ := M₁.updateLearn a b) (M₂ := M₂.updateLearn a b)
      hedge hval (fun c hc => ?_) w
    simp only [Model.updateLearn, capLearn]
    split_ifs with hca
    · exact hcap b (Or.inl rfl)
    · exact hcap c (Or.inr (Or.inr hc))
  | boxplus a ψ ih =>
    intro w
    simp only [Satisfies]
    refine forall_congr' fun S => forall_congr' fun _ =>
      ih (M₁ := M₁.updateAdd a (S : Set Skill)) (M₂ := M₂.updateAdd a (S : Set Skill))
        hedge hval (fun b hb => ?_) w
    simp only [Model.updateAdd, capAdd]
    split_ifs with hba
    · subst hba; rw [hcap b (Or.inl rfl)]
    · exact hcap b (Or.inr hb)
  | boxminus a ψ ih =>
    intro w
    simp only [Satisfies]
    refine forall_congr' fun S => forall_congr' fun _ =>
      ih (M₁ := M₁.updateSub a (S : Set Skill)) (M₂ := M₂.updateSub a (S : Set Skill))
        hedge hval (fun b hb => ?_) w
    simp only [Model.updateSub, capSub]
    split_ifs with hba
    · subst hba; rw [hcap b (Or.inl rfl)]
    · exact hcap b (Or.inr hb)
  | box a ψ ih =>
    intro w
    simp only [Satisfies]
    refine forall_congr' fun S => forall_congr' fun _ =>
      ih (M₁ := M₁.updateAssign a (S : Set Skill)) (M₂ := M₂.updateAssign a (S : Set Skill))
        hedge hval (fun b hb => ?_) w
    simp only [Model.updateAssign, capAssign]
    split_ifs with hba
    · rfl
    · exact hcap b (Or.inr hb)

/-- **Skill-bijection invariance**: applying any bijection `e : Skill ≃ Skill'` to a model and
formula preserves satisfaction. -/
theorem satisfies_mapSkill {Skill' : Type*} (e : Skill ≃ Skill')
    (M : Model World Atom Agent Skill) (φ : Formula Atom Agent Skill) :
    ∀ w, Satisfies (M.mapSkill e) w (φ.mapSkill e) ↔ Satisfies M w φ := by
  have hsub : ∀ {s t : Set Skill}, e '' s ⊆ e '' t ↔ s ⊆ t :=
    fun {_ _} => Set.image_subset_image_iff e.injective
  have himg_coe : ∀ S : Finset Skill, ((S.map e.toEmbedding : Finset Skill') : Set Skill') =
      e '' (S : Set Skill) := by
    intro S; ext x; simp
  induction φ generalizing M with
  | atom p => intro w; rfl
  | neg ψ ih => intro w; exact not_congr (ih M w)
  | imp ψ χ ih₁ ih₂ => intro w; exact imp_congr (ih₁ M w) (ih₂ M w)
  | know a ψ ih =>
    intro w
    simp only [Formula.mapSkill, Satisfies, Model.mapSkill, hsub]
    exact forall_congr' fun u => imp_congr_right fun _ => ih M u
  | everybody G hG ψ ih =>
    intro w
    simp only [Formula.mapSkill, Satisfies, Model.mapSkill, hsub]
    exact forall_congr' fun a => forall_congr' fun _ => forall_congr' fun u =>
      imp_congr_right fun _ => ih M u
  | common G hG ψ ih =>
    intro w
    simp only [Formula.mapSkill, Satisfies, Model.mapSkill, hsub]
    exact forall_congr' fun u => imp_congr_right fun _ => ih M u
  | distrib G hG ψ ih =>
    intro w
    have hun : (⋃ a ∈ G, e '' M.cap a) = e '' (⋃ a ∈ G, M.cap a) := by
      ext x; simp
    simp only [Formula.mapSkill, Satisfies, Model.mapSkill, hun, hsub]
    exact forall_congr' fun u => imp_congr_right fun _ => ih M u
  | field G hG ψ ih =>
    intro w
    have hint : (⋂ a ∈ G, e '' M.cap a) = e '' (⋂ a ∈ G, M.cap a) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_image]
      constructor
      · intro h
        refine ⟨e.symm x, fun a ha => ?_, e.apply_symm_apply x⟩
        obtain ⟨y, hy, hyx⟩ := h a ha
        simpa [← hyx] using hy
      · rintro ⟨y, hy, rfl⟩ a ha
        exact ⟨y, hy a ha, rfl⟩
    simp only [Formula.mapSkill, Satisfies, Model.mapSkill, hint, hsub]
    exact forall_congr' fun u => imp_congr_right fun _ => ih M u
  | upskill S hS a ψ ih =>
    intro w
    have hupd : (M.mapSkill e).updateAdd a ((S.map e.toEmbedding : Finset Skill') : Set Skill') =
        (M.updateAdd a (S : Set Skill)).mapSkill e := by
      ext x y
      · rfl
      · simp only [Model.updateAdd, Model.mapSkill, capAdd, himg_coe]
        split_ifs <;> simp [Set.image_union]
      · rfl
    simp only [Formula.mapSkill, Satisfies, hupd]
    exact ih _ w
  | downskill S hS a ψ ih =>
    intro w
    have hupd : (M.mapSkill e).updateSub a ((S.map e.toEmbedding : Finset Skill') : Set Skill') =
        (M.updateSub a (S : Set Skill)).mapSkill e := by
      ext x y
      · rfl
      · simp only [Model.updateSub, Model.mapSkill, capSub, himg_coe]
        split_ifs <;> simp [Set.image_sdiff e.injective]
      · rfl
    simp only [Formula.mapSkill, Satisfies, hupd]
    exact ih _ w
  | reskill S hS a ψ ih =>
    intro w
    have hupd : (M.mapSkill e).updateAssign a ((S.map e.toEmbedding : Finset Skill') : Set Skill') =
        (M.updateAssign a (S : Set Skill)).mapSkill e := by
      ext x y
      · rfl
      · simp only [Model.updateAssign, Model.mapSkill, capAssign, himg_coe]
        split_ifs <;> rfl
      · rfl
    simp only [Formula.mapSkill, Satisfies, hupd]
    exact ih _ w
  | learn b a ψ ih =>
    intro w
    have hupd : (M.mapSkill e).updateLearn a b = (M.updateLearn a b).mapSkill e := by
      ext x y
      · rfl
      · simp only [Model.updateLearn, Model.mapSkill, capLearn]
        split_ifs <;> rfl
      · rfl
    simp only [Formula.mapSkill, Satisfies, hupd]
    exact ih _ w
  | boxplus a ψ ih =>
    intro w
    simp only [Formula.mapSkill, Satisfies]
    constructor
    · intro h S hS
      have hupd : (M.mapSkill e).updateAdd a ((S.map e.toEmbedding : Finset Skill') : Set Skill') =
          (M.updateAdd a (S : Set Skill)).mapSkill e := by
        ext x y
        · rfl
        · simp only [Model.updateAdd, Model.mapSkill, capAdd, himg_coe]
          split_ifs <;> simp [Set.image_union]
        · rfl
      exact (ih _ w).1 (hupd ▸ h (S.map e.toEmbedding) hS.map)
    · intro h S' hS'
      let S : Finset Skill := S'.map e.symm.toEmbedding
      have hS : S.Nonempty := hS'.map
      have hS_eq : S.map e.toEmbedding = S' := by
        ext x; simp [S]
      have hupd : (M.mapSkill e).updateAdd a (S' : Set Skill') =
          (M.updateAdd a (S : Set Skill)).mapSkill e := by
        rw [← hS_eq]
        ext x y
        · rfl
        · simp only [Model.updateAdd, Model.mapSkill, capAdd, himg_coe]
          split_ifs <;> simp [Set.image_union]
        · rfl
      rw [hupd]
      exact (ih _ w).2 (h S hS)
  | boxminus a ψ ih =>
    intro w
    simp only [Formula.mapSkill, Satisfies]
    constructor
    · intro h S hS
      have hupd : (M.mapSkill e).updateSub a ((S.map e.toEmbedding : Finset Skill') : Set Skill') =
          (M.updateSub a (S : Set Skill)).mapSkill e := by
        ext x y
        · rfl
        · simp only [Model.updateSub, Model.mapSkill, capSub, himg_coe]
          split_ifs <;> simp [Set.image_sdiff e.injective]
        · rfl
      exact (ih _ w).1 (hupd ▸ h (S.map e.toEmbedding) hS.map)
    · intro h S' hS'
      let S : Finset Skill := S'.map e.symm.toEmbedding
      have hS : S.Nonempty := hS'.map
      have hS_eq : S.map e.toEmbedding = S' := by
        ext x; simp [S]
      have hupd : (M.mapSkill e).updateSub a (S' : Set Skill') =
          (M.updateSub a (S : Set Skill)).mapSkill e := by
        rw [← hS_eq]
        ext x y
        · rfl
        · simp only [Model.updateSub, Model.mapSkill, capSub, himg_coe]
          split_ifs <;> simp [Set.image_sdiff e.injective]
        · rfl
      rw [hupd]
      exact (ih _ w).2 (h S hS)
  | box a ψ ih =>
    intro w
    simp only [Formula.mapSkill, Satisfies]
    constructor
    · intro h S hS
      have hupd :
          (M.mapSkill e).updateAssign a ((S.map e.toEmbedding : Finset Skill') : Set Skill') =
            (M.updateAssign a (S : Set Skill)).mapSkill e := by
        ext x y
        · rfl
        · simp only [Model.updateAssign, Model.mapSkill, capAssign, himg_coe]
          split_ifs <;> rfl
        · rfl
      exact (ih _ w).1 (hupd ▸ h (S.map e.toEmbedding) hS.map)
    · intro h S' hS'
      let S : Finset Skill := S'.map e.symm.toEmbedding
      have hS : S.Nonempty := hS'.map
      have hS_eq : S.map e.toEmbedding = S' := by
        ext x; simp [S]
      have hupd : (M.mapSkill e).updateAssign a (S' : Set Skill') =
          (M.updateAssign a (S : Set Skill)).mapSkill e := by
        rw [← hS_eq]
        ext x y
        · rfl
        · simp only [Model.updateAssign, Model.mapSkill, capAssign, himg_coe]
          split_ifs <;> rfl
        · rfl
      rw [hupd]
      exact (ih _ w).2 (h S hS)

end SemanticAPI

end Papers.arxiv_2410_22763
