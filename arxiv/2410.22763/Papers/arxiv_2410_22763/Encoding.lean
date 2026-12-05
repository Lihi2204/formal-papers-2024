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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic

/-!
# Finite Model/Formula Encodings and Group-Knowledge Model Transformation

Formalizes Section 3.1 (finite inputs for model checking, `example.tex:509-533`) and the
group-knowledge model transformation of Section 3.2.2 (Definition `def:trans-e`, Proposition
`example.tex:605`, and Lemma `lem:trans-e`, `example.tex:595-633`) of Xiaolong Liang and
Yì N. Wáng, *Epistemic Skills: Logical Dynamics of Knowing and Forgetting*
(`arXiv:2410.22763`, EPTCS 409, 2024).

## Main definitions

* `Papers.arxiv_2410_22763.FinModel`, `encFinModel`: finite weighted skill models and their
  binary encoding.
* `Papers.arxiv_2410_22763.FinFormula`, `encFinFormula`: concrete finite formulas over `ℕ` and
  their prefix-token binary encoding.
* `Papers.arxiv_2410_22763.ModelCheckingInstance`, `encModelCheckingInstance`,
  `ModelChecking`: the model checking problem for any sublanguage `ops ⊆ Op`.
* `Papers.arxiv_2410_22763.edgeE`, `edgeEPlus`, `modelPlus`: the group-knowledge transformed
  edge function and model `M_χ^+` (Definition `def:trans-e`).

## Main results

* `Papers.arxiv_2410_22763.modelPlus`: `M_χ^+` is a well-defined `Model` (Proposition,
  `example.tex:605`).
* `Papers.arxiv_2410_22763.satisfies_modelPlus_iff`: Lemma `lem:trans-e`, clause 1
  (`example.tex:612`), for all `φ ∈ L_{CDEF+-=≡}` avoiding the fresh skills.
* `Papers.arxiv_2410_22763.satisfies_common_iff_mem_edgeEPlus`: Lemma `lem:trans-e`, clause 2
  (`example.tex:613`).
* `Papers.arxiv_2410_22763.satisfies_modelPlus_counterexample_quantifier`: witness showing
  clause 1 does not extend to quantified formulas.
-/

public section

namespace Papers.arxiv_2410_22763

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 3.1: Finite Models, Finite Formulas, and Binary Encodings -/

/-- A finite weighted skill model over atoms, agents, and skills in `ℕ` (Section 3.1,
`example.tex:522-530`). The domain of worlds is `Fin (numWorlds + 1)`, so it is always finite
and nonempty; `edges` stores triples `(w, u, S)`, `caps` stores pairs `(a, S)`, and `vals` stores
pairs `(w, Φ)`. -/
@[ext]
structure FinModel where
  /-- One less than the number of worlds `|W| = numWorlds + 1`. -/
  numWorlds : ℕ
  /-- Edge triples `(w, u, S)` representing `S ⊆ E(w, u)` (symmetrized). -/
  edges : List (ℕ × ℕ × List ℕ)
  /-- Capability pairs `(a, S)` representing `S ⊆ C(a)`. -/
  caps : List (ℕ × List ℕ)
  /-- Valuation pairs `(w, Φ)` representing `Φ ⊆ β(w)`. -/
  vals : List (ℕ × List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `FinModel` with `numWorlds` in unary (matching `|W|` in the input size)
and `edges`, `caps`, `vals` in binary. -/
enc_structure encFinModel : FinModel where
  numWorlds : encUnary,
  edges : (encList (encPair encNat (encPair encNat (encList encNat)))),
  caps : (encList (encPair encNat (encList encNat))),
  vals : (encList (encPair encNat (encList encNat)))

/-- The `Model` semantics of a `FinModel`: edge sets are finite and symmetrized, hence
automatically satisfy positivity (over the infinite skill set `ℕ`) and symmetry. -/
@[expose]
def FinModel.toModel (M : FinModel) : Model (Fin (M.numWorlds + 1)) ℕ ℕ ℕ where
  nonempty := ⟨0⟩
  edge w u :=
    { s | ∃ t ∈ M.edges, ((t.1 = w.val ∧ t.2.1 = u.val) ∨ (t.1 = u.val ∧ t.2.1 = w.val)) ∧
      s ∈ t.2.2 }
  cap a := { s | ∃ p ∈ M.caps, p.1 = a ∧ s ∈ p.2 }
  val w := { q | ∃ p ∈ M.vals, p.1 = w.val ∧ q ∈ p.2 }
  positivity := by
    intro w u h
    exfalso
    let S : Finset ℕ := (M.edges.flatMap fun t => t.2.2).toFinset
    have hsub : ∀ s : ℕ, s ∈ S := by
      intro s
      have hs : s ∈ { s | ∃ t ∈ M.edges,
          ((t.1 = w.val ∧ t.2.1 = u.val) ∨ (t.1 = u.val ∧ t.2.1 = w.val)) ∧ s ∈ t.2.2 } := by
        rw [h]; trivial
      obtain ⟨t, ht, -, hst⟩ := hs
      exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨t, ht, hst⟩)
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset S
    exact hm (hsub m)
  symmetry := by
    intro w u
    ext s
    simp only [Set.mem_ofPred_eq]
    exact exists_congr fun t => and_congr_right fun _ => and_congr_left fun _ => Or.comm

theorem FinModel.toModel_edge_eq (M : FinModel) (w u : Fin (M.numWorlds + 1)) :
    M.toModel.edge w u = { s | ∃ t ∈ M.edges,
      ((t.1 = w.val ∧ t.2.1 = u.val) ∨ (t.1 = u.val ∧ t.2.1 = w.val)) ∧ s ∈ t.2.2 } := rfl

theorem FinModel.toModel_cap_eq (M : FinModel) (a : ℕ) :
    M.toModel.cap a = { s | ∃ p ∈ M.caps, p.1 = a ∧ s ∈ p.2 } := rfl

theorem FinModel.toModel_val_eq (M : FinModel) (w : Fin (M.numWorlds + 1)) :
    M.toModel.val w = { q | ∃ p ∈ M.vals, p.1 = w.val ∧ q ∈ p.2 } := rfl

/-- Concrete finite formulas over atoms, agents, and skills in `ℕ`, with nonempty group and
skill-set parameters represented as `(head, tail)` pairs `ℕ × List ℕ`. -/
inductive FinFormula : Type
  | atom (p : ℕ)
  | neg (φ : FinFormula)
  | imp (φ ψ : FinFormula)
  | know (a : ℕ) (φ : FinFormula)
  | common (G : ℕ × List ℕ) (φ : FinFormula)
  | distrib (G : ℕ × List ℕ) (φ : FinFormula)
  | everybody (G : ℕ × List ℕ) (φ : FinFormula)
  | field (G : ℕ × List ℕ) (φ : FinFormula)
  | upskill (S : ℕ × List ℕ) (a : ℕ) (φ : FinFormula)
  | downskill (S : ℕ × List ℕ) (a : ℕ) (φ : FinFormula)
  | reskill (S : ℕ × List ℕ) (a : ℕ) (φ : FinFormula)
  | learn (b a : ℕ) (φ : FinFormula)
  | boxplus (a : ℕ) (φ : FinFormula)
  | boxminus (a : ℕ) (φ : FinFormula)
  | box (a : ℕ) (φ : FinFormula)
  deriving DecidableEq, Repr, Inhabited

/-- Interpret a `FinFormula` as a `Formula ℕ ℕ ℕ`. -/
@[expose]
def FinFormula.toFormula : FinFormula → Formula ℕ ℕ ℕ
  | .atom p => .atom p
  | .neg φ => .neg φ.toFormula
  | .imp φ ψ => .imp φ.toFormula ψ.toFormula
  | .know a φ => .know a φ.toFormula
  | .common G φ => .common (G.1 :: G.2).toFinset (by simp) φ.toFormula
  | .distrib G φ => .distrib (G.1 :: G.2).toFinset (by simp) φ.toFormula
  | .everybody G φ => .everybody (G.1 :: G.2).toFinset (by simp) φ.toFormula
  | .field G φ => .field (G.1 :: G.2).toFinset (by simp) φ.toFormula
  | .upskill S a φ => .upskill (S.1 :: S.2).toFinset (by simp) a φ.toFormula
  | .downskill S a φ => .downskill (S.1 :: S.2).toFinset (by simp) a φ.toFormula
  | .reskill S a φ => .reskill (S.1 :: S.2).toFinset (by simp) a φ.toFormula
  | .learn b a φ => .learn b a φ.toFormula
  | .boxplus a φ => .boxplus a φ.toFormula
  | .boxminus a φ => .boxminus a φ.toFormula
  | .box a φ => .box a φ.toFormula

/-! Derived connectives on `FinFormula`, commuting with `FinFormula.toFormula`. -/
namespace FinFormula

/-- Classical truth `⊤`. -/
@[expose] def top (p₀ : ℕ) : FinFormula := .imp (.atom p₀) (.atom p₀)

/-- Classical falsity `⊥`. -/
@[expose] def bot (p₀ : ℕ) : FinFormula := .neg (top p₀)

/-- Classical conjunction `φ ∧ ψ`. -/
@[expose] def and (φ ψ : FinFormula) : FinFormula := .neg (.imp φ (.neg ψ))

/-- Classical disjunction `φ ∨ ψ`. -/
@[expose] def or (φ ψ : FinFormula) : FinFormula := .imp (.neg φ) ψ

/-- Dual individual knowledge `K̂_a φ`. -/
@[expose] def kHat (a : ℕ) (φ : FinFormula) : FinFormula := .neg (.know a (.neg φ))

/-- Existential upskilling `◇+_a φ`. -/
@[expose] def diamondplus (a : ℕ) (φ : FinFormula) : FinFormula := .neg (.boxplus a (.neg φ))

/-- Existential downskilling `◇-_a φ`. -/
@[expose] def diamondminus (a : ℕ) (φ : FinFormula) : FinFormula := .neg (.boxminus a (.neg φ))

/-- Existential reskilling `◇_a φ`. -/
@[expose] def diamond (a : ℕ) (φ : FinFormula) : FinFormula := .neg (.box a (.neg φ))

/-- Disjunction of a list of `FinFormula`s. -/
@[expose] def disj (p₀ : ℕ) : List FinFormula → FinFormula
  | [] => bot p₀
  | [φ] => φ
  | φ :: ψ :: rest => or φ (disj p₀ (ψ :: rest))

/-- Conjunction of a list of `FinFormula`s. -/
@[expose] def conj (p₀ : ℕ) : List FinFormula → FinFormula
  | [] => top p₀
  | [φ] => φ
  | φ :: ψ :: rest => and φ (conj p₀ (ψ :: rest))

@[simp] theorem toFormula_atom (p : ℕ) : (FinFormula.atom p).toFormula = .atom p := rfl
@[simp] theorem toFormula_neg (φ : FinFormula) : (FinFormula.neg φ).toFormula = .neg φ.toFormula :=
  rfl
@[simp] theorem toFormula_imp (φ ψ : FinFormula) :
    (FinFormula.imp φ ψ).toFormula = .imp φ.toFormula ψ.toFormula := rfl
@[simp] theorem toFormula_know (a : ℕ) (φ : FinFormula) :
    (FinFormula.know a φ).toFormula = .know a φ.toFormula := rfl
@[simp] theorem toFormula_common (G : ℕ × List ℕ) (φ : FinFormula) :
    (FinFormula.common G φ).toFormula =
      .common (G.1 :: G.2).toFinset (by simp) φ.toFormula := rfl
@[simp] theorem toFormula_distrib (G : ℕ × List ℕ) (φ : FinFormula) :
    (FinFormula.distrib G φ).toFormula =
      .distrib (G.1 :: G.2).toFinset (by simp) φ.toFormula := rfl
@[simp] theorem toFormula_everybody (G : ℕ × List ℕ) (φ : FinFormula) :
    (FinFormula.everybody G φ).toFormula =
      .everybody (G.1 :: G.2).toFinset (by simp) φ.toFormula := rfl
@[simp] theorem toFormula_field (G : ℕ × List ℕ) (φ : FinFormula) :
    (FinFormula.field G φ).toFormula =
      .field (G.1 :: G.2).toFinset (by simp) φ.toFormula := rfl
@[simp] theorem toFormula_upskill (S : ℕ × List ℕ) (a : ℕ) (φ : FinFormula) :
    (FinFormula.upskill S a φ).toFormula =
      .upskill (S.1 :: S.2).toFinset (by simp) a φ.toFormula := rfl
@[simp] theorem toFormula_downskill (S : ℕ × List ℕ) (a : ℕ) (φ : FinFormula) :
    (FinFormula.downskill S a φ).toFormula =
      .downskill (S.1 :: S.2).toFinset (by simp) a φ.toFormula := rfl
@[simp] theorem toFormula_reskill (S : ℕ × List ℕ) (a : ℕ) (φ : FinFormula) :
    (FinFormula.reskill S a φ).toFormula =
      .reskill (S.1 :: S.2).toFinset (by simp) a φ.toFormula := rfl
@[simp] theorem toFormula_learn (b a : ℕ) (φ : FinFormula) :
    (FinFormula.learn b a φ).toFormula = .learn b a φ.toFormula := rfl
@[simp] theorem toFormula_boxplus (a : ℕ) (φ : FinFormula) :
    (FinFormula.boxplus a φ).toFormula = .boxplus a φ.toFormula := rfl
@[simp] theorem toFormula_boxminus (a : ℕ) (φ : FinFormula) :
    (FinFormula.boxminus a φ).toFormula = .boxminus a φ.toFormula := rfl
@[simp] theorem toFormula_box (a : ℕ) (φ : FinFormula) :
    (FinFormula.box a φ).toFormula = .box a φ.toFormula := rfl

theorem top_eq (p₀ : ℕ) : top p₀ = .imp (.atom p₀) (.atom p₀) := rfl
theorem bot_eq (p₀ : ℕ) : bot p₀ = .neg (top p₀) := rfl
theorem and_eq (φ ψ : FinFormula) : φ.and ψ = .neg (.imp φ (.neg ψ)) := rfl
theorem or_eq (φ ψ : FinFormula) : φ.or ψ = .imp (.neg φ) ψ := rfl
theorem kHat_eq (a : ℕ) (φ : FinFormula) : kHat a φ = .neg (.know a (.neg φ)) := rfl
theorem diamondplus_eq (a : ℕ) (φ : FinFormula) :
    diamondplus a φ = .neg (.boxplus a (.neg φ)) := rfl
theorem diamondminus_eq (a : ℕ) (φ : FinFormula) :
    diamondminus a φ = .neg (.boxminus a (.neg φ)) := rfl
theorem diamond_eq (a : ℕ) (φ : FinFormula) : diamond a φ = .neg (.box a (.neg φ)) := rfl

@[simp] theorem toFormula_top (p₀ : ℕ) : (top p₀).toFormula = Formula.top p₀ := rfl
@[simp] theorem toFormula_bot (p₀ : ℕ) : (bot p₀).toFormula = Formula.bot p₀ := rfl
@[simp] theorem toFormula_and (φ ψ : FinFormula) :
    (φ.and ψ).toFormula = φ.toFormula.and ψ.toFormula := rfl
@[simp] theorem toFormula_or (φ ψ : FinFormula) :
    (φ.or ψ).toFormula = φ.toFormula.or ψ.toFormula := rfl
@[simp] theorem toFormula_kHat (a : ℕ) (φ : FinFormula) :
    (kHat a φ).toFormula = Formula.kHat a φ.toFormula := rfl
@[simp] theorem toFormula_diamondplus (a : ℕ) (φ : FinFormula) :
    (diamondplus a φ).toFormula = Formula.diamondplus a φ.toFormula := rfl
@[simp] theorem toFormula_diamondminus (a : ℕ) (φ : FinFormula) :
    (diamondminus a φ).toFormula = Formula.diamondminus a φ.toFormula := rfl
@[simp] theorem toFormula_diamond (a : ℕ) (φ : FinFormula) :
    (diamond a φ).toFormula = Formula.diamond a φ.toFormula := rfl

theorem toFormula_disj (p₀ : ℕ) : ∀ l : List FinFormula,
    (disj p₀ l).toFormula = Formula.disj p₀ (l.map toFormula)
  | [] => rfl
  | [_] => rfl
  | φ :: ψ :: rest => by
      simp only [disj, List.map_cons, Formula.disj, toFormula_or]
      rw [toFormula_disj p₀ (ψ :: rest), List.map_cons]

theorem toFormula_conj (p₀ : ℕ) : ∀ l : List FinFormula,
    (conj p₀ l).toFormula = Formula.conj p₀ (l.map toFormula)
  | [] => rfl
  | [_] => rfl
  | φ :: ψ :: rest => by
      simp only [conj, List.map_cons, Formula.conj, toFormula_and]
      rw [toFormula_conj p₀ (ψ :: rest), List.map_cons]

/-- Prefix token type for `FinFormula`: tag in `Fin 15`, two primary `ℕ` parameters, and an
auxiliary `List ℕ` for group/skill tails. -/
abbrev FinToken : Type := Fin 15 × ℕ × ℕ × List ℕ

/-- Prefix token stream of a `FinFormula`. -/
@[expose]
def tokens : FinFormula → List FinToken
  | .atom p => [(0, p, 0, [])]
  | .neg φ => (1, 0, 0, []) :: φ.tokens
  | .imp φ ψ => (2, 0, 0, []) :: (φ.tokens ++ ψ.tokens)
  | .know a φ => (3, a, 0, []) :: φ.tokens
  | .common G φ => (4, G.1, 0, G.2) :: φ.tokens
  | .distrib G φ => (5, G.1, 0, G.2) :: φ.tokens
  | .everybody G φ => (6, G.1, 0, G.2) :: φ.tokens
  | .field G φ => (7, G.1, 0, G.2) :: φ.tokens
  | .upskill S a φ => (8, S.1, a, S.2) :: φ.tokens
  | .downskill S a φ => (9, S.1, a, S.2) :: φ.tokens
  | .reskill S a φ => (10, S.1, a, S.2) :: φ.tokens
  | .learn b a φ => (11, b, a, []) :: φ.tokens
  | .boxplus a φ => (12, a, 0, []) :: φ.tokens
  | .boxminus a φ => (13, a, 0, []) :: φ.tokens
  | .box a φ => (14, a, 0, []) :: φ.tokens

@[simp] theorem tokens_atom (p : ℕ) : (FinFormula.atom p).tokens = [(0, p, 0, [])] := rfl
@[simp] theorem tokens_neg (φ : FinFormula) : (FinFormula.neg φ).tokens =
  (1, 0, 0, []) :: φ.tokens :=
  rfl
@[simp] theorem tokens_imp (φ ψ : FinFormula) :
    (FinFormula.imp φ ψ).tokens = (2, 0, 0, []) :: (φ.tokens ++ ψ.tokens) := rfl
@[simp] theorem tokens_know (a : ℕ) (φ : FinFormula) :
    (FinFormula.know a φ).tokens = (3, a, 0, []) :: φ.tokens := rfl
@[simp] theorem tokens_common (G : ℕ × List ℕ) (φ : FinFormula) :
    (FinFormula.common G φ).tokens = (4, G.1, 0, G.2) :: φ.tokens := rfl
@[simp] theorem tokens_distrib (G : ℕ × List ℕ) (φ : FinFormula) :
    (FinFormula.distrib G φ).tokens = (5, G.1, 0, G.2) :: φ.tokens := rfl
@[simp] theorem tokens_everybody (G : ℕ × List ℕ) (φ : FinFormula) :
    (FinFormula.everybody G φ).tokens = (6, G.1, 0, G.2) :: φ.tokens := rfl
@[simp] theorem tokens_field (G : ℕ × List ℕ) (φ : FinFormula) :
    (FinFormula.field G φ).tokens = (7, G.1, 0, G.2) :: φ.tokens := rfl
@[simp] theorem tokens_upskill (S : ℕ × List ℕ) (a : ℕ) (φ : FinFormula) :
    (FinFormula.upskill S a φ).tokens = (8, S.1, a, S.2) :: φ.tokens := rfl
@[simp] theorem tokens_downskill (S : ℕ × List ℕ) (a : ℕ) (φ : FinFormula) :
    (FinFormula.downskill S a φ).tokens = (9, S.1, a, S.2) :: φ.tokens := rfl
@[simp] theorem tokens_reskill (S : ℕ × List ℕ) (a : ℕ) (φ : FinFormula) :
    (FinFormula.reskill S a φ).tokens = (10, S.1, a, S.2) :: φ.tokens := rfl
@[simp] theorem tokens_learn (b a : ℕ) (φ : FinFormula) :
    (FinFormula.learn b a φ).tokens = (11, b, a, []) :: φ.tokens := rfl
@[simp] theorem tokens_boxplus (a : ℕ) (φ : FinFormula) :
    (FinFormula.boxplus a φ).tokens = (12, a, 0, []) :: φ.tokens := rfl
@[simp] theorem tokens_boxminus (a : ℕ) (φ : FinFormula) :
    (FinFormula.boxminus a φ).tokens = (13, a, 0, []) :: φ.tokens := rfl
@[simp] theorem tokens_box (a : ℕ) (φ : FinFormula) :
    (FinFormula.box a φ).tokens = (14, a, 0, []) :: φ.tokens := rfl

private theorem tokens_append_inj : ∀ (φ₁ φ₂ : FinFormula) (r₁ r₂ : List FinToken),
    φ₁.tokens ++ r₁ = φ₂.tokens ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂
  | .atom p₁, .atom p₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at h
      exact ⟨congrArg FinFormula.atom h.1.2.1, h.2⟩
  | .neg φ₁, .neg φ₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hr⟩ := tokens_append_inj φ₁ φ₂ r₁ r₂ h.2
      exact ⟨rfl, hr⟩
  | .imp φ₁ ψ₁, .imp φ₂ ψ₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.cons.injEq, List.append_assoc] at h
      obtain ⟨rfl, hr⟩ := tokens_append_inj φ₁ φ₂ (ψ₁.tokens ++ r₁) (ψ₂.tokens ++ r₂) h.2
      obtain ⟨rfl, hr'⟩ := tokens_append_inj ψ₁ ψ₂ r₁ r₂ hr
      exact ⟨rfl, hr'⟩
  | .know a₁ φ₁, .know a₂ φ₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hr⟩ := tokens_append_inj φ₁ φ₂ r₁ r₂ h.2
      rw [h.1.2.1]; exact ⟨rfl, hr⟩
  | .common G₁ φ₁, .common G₂ φ₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hr⟩ := tokens_append_inj φ₁ φ₂ r₁ r₂ h.2
      have hG : G₁ = G₂ := Prod.ext h.1.2.1 h.1.2.2.2
      rw [hG]; exact ⟨rfl, hr⟩
  | .distrib G₁ φ₁, .distrib G₂ φ₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hr⟩ := tokens_append_inj φ₁ φ₂ r₁ r₂ h.2
      have hG : G₁ = G₂ := Prod.ext h.1.2.1 h.1.2.2.2
      rw [hG]; exact ⟨rfl, hr⟩
  | .everybody G₁ φ₁, .everybody G₂ φ₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hr⟩ := tokens_append_inj φ₁ φ₂ r₁ r₂ h.2
      have hG : G₁ = G₂ := Prod.ext h.1.2.1 h.1.2.2.2
      rw [hG]; exact ⟨rfl, hr⟩
  | .field G₁ φ₁, .field G₂ φ₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hr⟩ := tokens_append_inj φ₁ φ₂ r₁ r₂ h.2
      have hG : G₁ = G₂ := Prod.ext h.1.2.1 h.1.2.2.2
      rw [hG]; exact ⟨rfl, hr⟩
  | .upskill S₁ a₁ φ₁, .upskill S₂ a₂ φ₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hr⟩ := tokens_append_inj φ₁ φ₂ r₁ r₂ h.2
      have hS : S₁ = S₂ := Prod.ext h.1.2.1 h.1.2.2.2
      rw [hS, h.1.2.2.1]; exact ⟨rfl, hr⟩
  | .downskill S₁ a₁ φ₁, .downskill S₂ a₂ φ₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hr⟩ := tokens_append_inj φ₁ φ₂ r₁ r₂ h.2
      have hS : S₁ = S₂ := Prod.ext h.1.2.1 h.1.2.2.2
      rw [hS, h.1.2.2.1]; exact ⟨rfl, hr⟩
  | .reskill S₁ a₁ φ₁, .reskill S₂ a₂ φ₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hr⟩ := tokens_append_inj φ₁ φ₂ r₁ r₂ h.2
      have hS : S₁ = S₂ := Prod.ext h.1.2.1 h.1.2.2.2
      rw [hS, h.1.2.2.1]; exact ⟨rfl, hr⟩
  | .learn b₁ a₁ φ₁, .learn b₂ a₂ φ₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hr⟩ := tokens_append_inj φ₁ φ₂ r₁ r₂ h.2
      rw [h.1.2.1, h.1.2.2.1]; exact ⟨rfl, hr⟩
  | .boxplus a₁ φ₁, .boxplus a₂ φ₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hr⟩ := tokens_append_inj φ₁ φ₂ r₁ r₂ h.2
      rw [h.1.2.1]; exact ⟨rfl, hr⟩
  | .boxminus a₁ φ₁, .boxminus a₂ φ₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hr⟩ := tokens_append_inj φ₁ φ₂ r₁ r₂ h.2
      rw [h.1.2.1]; exact ⟨rfl, hr⟩
  | .box a₁ φ₁, .box a₂ φ₂, r₁, r₂, h => by
      simp only [tokens, List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hr⟩ := tokens_append_inj φ₁ φ₂ r₁ r₂ h.2
      rw [h.1.2.1]; exact ⟨rfl, hr⟩
  | .atom _, .neg _, _, _, h | .atom _, .imp _ _, _, _, h | .atom _, .know _ _, _, _, h
  | .atom _, .common _ _, _, _, h | .atom _, .distrib _ _, _, _, h
  | .atom _, .everybody _ _, _, _, h
  | .atom _, .field _ _, _, _, h | .atom _, .upskill _ _ _, _, _, h
  | .atom _, .downskill _ _ _, _, _, h | .atom _, .reskill _ _ _, _, _, h
  | .atom _, .learn _ _ _, _, _, h | .atom _, .boxplus _ _, _, _, h
  | .atom _, .boxminus _ _, _, _, h | .atom _, .box _ _, _, _, h
  | .neg _, .atom _, _, _, h | .neg _, .imp _ _, _, _, h | .neg _, .know _ _, _, _, h
  | .neg _, .common _ _, _, _, h | .neg _, .distrib _ _, _, _, h
  | .neg _, .everybody _ _, _, _, h
  | .neg _, .field _ _, _, _, h | .neg _, .upskill _ _ _, _, _, h
  | .neg _, .downskill _ _ _, _, _, h | .neg _, .reskill _ _ _, _, _, h
  | .neg _, .learn _ _ _, _, _, h | .neg _, .boxplus _ _, _, _, h
  | .neg _, .boxminus _ _, _, _, h | .neg _, .box _ _, _, _, h
  | .imp _ _, .atom _, _, _, h | .imp _ _, .neg _, _, _, h | .imp _ _, .know _ _, _, _, h
  | .imp _ _, .common _ _, _, _, h | .imp _ _, .distrib _ _, _, _, h
  | .imp _ _, .everybody _ _, _, _, h
  | .imp _ _, .field _ _, _, _, h | .imp _ _, .upskill _ _ _, _, _, h
  | .imp _ _, .downskill _ _ _, _, _, h | .imp _ _, .reskill _ _ _, _, _, h
  | .imp _ _, .learn _ _ _, _, _, h | .imp _ _, .boxplus _ _, _, _, h
  | .imp _ _, .boxminus _ _, _, _, h | .imp _ _, .box _ _, _, _, h
  | .know _ _, .atom _, _, _, h | .know _ _, .neg _, _, _, h | .know _ _, .imp _ _, _, _, h
  | .know _ _, .common _ _, _, _, h | .know _ _, .distrib _ _, _, _, h
  | .know _ _, .everybody _ _, _, _, h
  | .know _ _, .field _ _, _, _, h | .know _ _, .upskill _ _ _, _, _, h
  | .know _ _, .downskill _ _ _, _, _, h | .know _ _, .reskill _ _ _, _, _, h
  | .know _ _, .learn _ _ _, _, _, h | .know _ _, .boxplus _ _, _, _, h
  | .know _ _, .boxminus _ _, _, _, h | .know _ _, .box _ _, _, _, h
  | .common _ _, .atom _, _, _, h | .common _ _, .neg _, _, _, h | .common _ _, .imp _ _, _, _, h
  | .common _ _, .know _ _, _, _, h | .common _ _, .distrib _ _, _, _, h
  | .common _ _, .everybody _ _, _, _, h
  | .common _ _, .field _ _, _, _, h | .common _ _, .upskill _ _ _, _, _, h
  | .common _ _, .downskill _ _ _, _, _, h | .common _ _, .reskill _ _ _, _, _, h
  | .common _ _, .learn _ _ _, _, _, h | .common _ _, .boxplus _ _, _, _, h
  | .common _ _, .boxminus _ _, _, _, h | .common _ _, .box _ _, _, _, h
  | .distrib _ _, .atom _, _, _, h | .distrib _ _, .neg _, _, _, h | .distrib _ _, .imp _ _, _, _, h
  | .distrib _ _, .know _ _, _, _, h | .distrib _ _, .common _ _, _, _, h | .distrib _ _,
    .everybody _ _, _, _, h
  | .distrib _ _, .field _ _, _, _, h | .distrib _ _, .upskill _ _ _, _, _, h
  | .distrib _ _, .downskill _ _ _, _, _, h | .distrib _ _, .reskill _ _ _, _, _, h
  | .distrib _ _, .learn _ _ _, _, _, h | .distrib _ _, .boxplus _ _, _, _, h
  | .distrib _ _, .boxminus _ _, _, _, h | .distrib _ _, .box _ _, _, _, h
  | .everybody _ _, .atom _, _, _, h | .everybody _ _, .neg _, _, _, h
  | .everybody _ _, .imp _ _, _, _, h
  | .everybody _ _, .know _ _, _, _, h | .everybody _ _, .common _ _, _, _, h
  | .everybody _ _, .distrib _ _, _, _, h
  | .everybody _ _, .field _ _, _, _, h | .everybody _ _, .upskill _ _ _, _, _, h
  | .everybody _ _, .downskill _ _ _, _, _, h | .everybody _ _, .reskill _ _ _, _, _, h
  | .everybody _ _, .learn _ _ _, _, _, h | .everybody _ _, .boxplus _ _, _, _, h
  | .everybody _ _, .boxminus _ _, _, _, h | .everybody _ _, .box _ _, _, _, h
  | .field _ _, .atom _, _, _, h | .field _ _, .neg _, _, _, h | .field _ _, .imp _ _, _, _, h
  | .field _ _, .know _ _, _, _, h | .field _ _, .common _ _, _, _, h | .field _ _, .distrib _ _, _,
    _, h
  | .field _ _, .everybody _ _, _, _, h | .field _ _, .upskill _ _ _, _, _, h
  | .field _ _, .downskill _ _ _, _, _, h | .field _ _, .reskill _ _ _, _, _, h
  | .field _ _, .learn _ _ _, _, _, h | .field _ _, .boxplus _ _, _, _, h
  | .field _ _, .boxminus _ _, _, _, h | .field _ _, .box _ _, _, _, h
  | .upskill _ _ _, .atom _, _, _, h | .upskill _ _ _, .neg _, _, _, h | .upskill _ _ _, .imp _ _,
    _, _, h
  | .upskill _ _ _, .know _ _, _, _, h | .upskill _ _ _, .common _ _, _, _, h | .upskill _ _ _,
    .distrib _ _, _, _, h
  | .upskill _ _ _, .everybody _ _, _, _, h | .upskill _ _ _, .field _ _, _, _, h
  | .upskill _ _ _, .downskill _ _ _, _, _, h | .upskill _ _ _, .reskill _ _ _, _, _, h
  | .upskill _ _ _, .learn _ _ _, _, _, h | .upskill _ _ _, .boxplus _ _, _, _, h
  | .upskill _ _ _, .boxminus _ _, _, _, h | .upskill _ _ _, .box _ _, _, _, h
  | .downskill _ _ _, .atom _, _, _, h | .downskill _ _ _, .neg _, _, _, h | .downskill _ _ _,
    .imp _ _, _, _, h
  | .downskill _ _ _, .know _ _, _, _, h | .downskill _ _ _, .common _ _, _, _,
    h | .downskill _ _ _, .distrib _ _, _, _, h
  | .downskill _ _ _, .everybody _ _, _, _, h | .downskill _ _ _, .field _ _, _, _, h
  | .downskill _ _ _, .upskill _ _ _, _, _, h | .downskill _ _ _, .reskill _ _ _, _, _, h
  | .downskill _ _ _, .learn _ _ _, _, _, h | .downskill _ _ _, .boxplus _ _, _, _, h
  | .downskill _ _ _, .boxminus _ _, _, _, h | .downskill _ _ _, .box _ _, _, _, h
  | .reskill _ _ _, .atom _, _, _, h | .reskill _ _ _, .neg _, _, _, h | .reskill _ _ _, .imp _ _,
    _, _, h
  | .reskill _ _ _, .know _ _, _, _, h | .reskill _ _ _, .common _ _, _, _, h | .reskill _ _ _,
    .distrib _ _, _, _, h
  | .reskill _ _ _, .everybody _ _, _, _, h | .reskill _ _ _, .field _ _, _, _, h
  | .reskill _ _ _, .upskill _ _ _, _, _, h | .reskill _ _ _, .downskill _ _ _, _, _, h
  | .reskill _ _ _, .learn _ _ _, _, _, h | .reskill _ _ _, .boxplus _ _, _, _, h
  | .reskill _ _ _, .boxminus _ _, _, _, h | .reskill _ _ _, .box _ _, _, _, h
  | .learn _ _ _, .atom _, _, _, h | .learn _ _ _, .neg _, _, _, h | .learn _ _ _, .imp _ _, _, _, h
  | .learn _ _ _, .know _ _, _, _, h | .learn _ _ _, .common _ _, _, _, h | .learn _ _ _,
    .distrib _ _, _, _, h
  | .learn _ _ _, .everybody _ _, _, _, h | .learn _ _ _, .field _ _, _, _, h
  | .learn _ _ _, .upskill _ _ _, _, _, h | .learn _ _ _, .downskill _ _ _, _, _, h
  | .learn _ _ _, .reskill _ _ _, _, _, h | .learn _ _ _, .boxplus _ _, _, _, h
  | .learn _ _ _, .boxminus _ _, _, _, h | .learn _ _ _, .box _ _, _, _, h
  | .boxplus _ _, .atom _, _, _, h | .boxplus _ _, .neg _, _, _, h | .boxplus _ _, .imp _ _, _, _, h
  | .boxplus _ _, .know _ _, _, _, h | .boxplus _ _, .common _ _, _, _, h | .boxplus _ _,
    .distrib _ _, _, _, h
  | .boxplus _ _, .everybody _ _, _, _, h | .boxplus _ _, .field _ _, _, _, h
  | .boxplus _ _, .upskill _ _ _, _, _, h | .boxplus _ _, .downskill _ _ _, _, _, h
  | .boxplus _ _, .reskill _ _ _, _, _, h | .boxplus _ _, .learn _ _ _, _, _, h
  | .boxplus _ _, .boxminus _ _, _, _, h | .boxplus _ _, .box _ _, _, _, h
  | .boxminus _ _, .atom _, _, _, h | .boxminus _ _, .neg _, _, _, h | .boxminus _ _, .imp _ _, _,
    _, h
  | .boxminus _ _, .know _ _, _, _, h | .boxminus _ _, .common _ _, _, _, h | .boxminus _ _,
    .distrib _ _, _, _, h
  | .boxminus _ _, .everybody _ _, _, _, h | .boxminus _ _, .field _ _, _, _, h
  | .boxminus _ _, .upskill _ _ _, _, _, h | .boxminus _ _, .downskill _ _ _, _, _, h
  | .boxminus _ _, .reskill _ _ _, _, _, h | .boxminus _ _, .learn _ _ _, _, _, h
  | .boxminus _ _, .boxplus _ _, _, _, h | .boxminus _ _, .box _ _, _, _, h
  | .box _ _, .atom _, _, _, h | .box _ _, .neg _, _, _, h | .box _ _, .imp _ _, _, _, h
  | .box _ _, .know _ _, _, _, h | .box _ _, .common _ _, _, _, h | .box _ _, .distrib _ _, _, _, h
  | .box _ _, .everybody _ _, _, _, h | .box _ _, .field _ _, _, _, h
  | .box _ _, .upskill _ _ _, _, _, h | .box _ _, .downskill _ _ _, _, _, h
  | .box _ _, .reskill _ _ _, _, _, h | .box _ _, .learn _ _ _, _, _, h
  | .box _ _, .boxplus _ _, _, _, h | .box _ _, .boxminus _ _, _, _, h => by
      simp [tokens] at h

/-- Prefix token serialization is injective. -/
theorem tokens_injective : Function.Injective tokens := by
  intro φ₁ φ₂ h
  exact (tokens_append_inj φ₁ φ₂ [] [] (by simpa using h)).1

/-- Encoding of a single `FinToken`. -/
@[expose]
def encFinToken : FinToken ↪ List Bool :=
  encPair (encFinEnum (Fin 15)) (encPair encNat (encPair encNat (encList encNat)))

theorem encFinToken_eq (t : FinToken) :
    encFinToken t =
      encPair (encFinEnum (Fin 15)) (encPair encNat (encPair encNat (encList encNat))) t := rfl

/-- Binary encoding of `FinFormula` via its prefix token list. -/
@[expose]
def encFinFormula : FinFormula ↪ List Bool :=
  ⟨fun φ => encList encFinToken φ.tokens,
    (encList encFinToken).injective.comp tokens_injective⟩

theorem encFinFormula_apply (φ : FinFormula) :
    encFinFormula φ = encList encFinToken φ.tokens := rfl

section PolyTimeConstructors

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The prefix token list of a formula is the identity on encoded formulas. -/
@[fun_prop]
theorem computableInPolyTime_tokens :
    ComputableInPolyTime tokens encFinFormula (encList encFinToken) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- A formula-valued function is polynomial-time whenever its token stream is. -/
theorem computableInPolyTime_of_tokens {f : γ → FinFormula} {l : γ → List FinToken}
    (hl : ComputableInPolyTime l encIn (encList encFinToken))
    (h : ∀ x, (f x).tokens = l x) :
    ComputableInPolyTime f encIn encFinFormula :=
  hl.of_enc_eq fun x => by rw [encFinFormula_apply, h]

@[fun_prop]
theorem computableInPolyTime_atom {p : γ → ℕ} (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun x => FinFormula.atom (p x)) encIn encFinFormula :=
  computableInPolyTime_of_tokens (l := fun x => [((0 : Fin 15), p x, 0, [])])
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_neg {φ : γ → FinFormula}
    (hφ : ComputableInPolyTime φ encIn encFinFormula) :
    ComputableInPolyTime (fun x => FinFormula.neg (φ x)) encIn encFinFormula :=
  computableInPolyTime_of_tokens (l := fun x => ((1 : Fin 15), 0, 0, []) :: (φ x).tokens)
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_imp {φ ψ : γ → FinFormula}
    (hφ : ComputableInPolyTime φ encIn encFinFormula)
    (hψ : ComputableInPolyTime ψ encIn encFinFormula) :
    ComputableInPolyTime (fun x => FinFormula.imp (φ x) (ψ x)) encIn encFinFormula :=
  computableInPolyTime_of_tokens
    (l := fun x => ((2 : Fin 15), 0, 0, []) :: ((φ x).tokens ++ (ψ x).tokens))
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_know {a : γ → ℕ} {φ : γ → FinFormula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFinFormula) :
    ComputableInPolyTime (fun x => FinFormula.know (a x) (φ x)) encIn encFinFormula :=
  computableInPolyTime_of_tokens (l := fun x => ((3 : Fin 15), a x, 0, []) :: (φ x).tokens)
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_boxplus {a : γ → ℕ} {φ : γ → FinFormula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFinFormula) :
    ComputableInPolyTime (fun x => FinFormula.boxplus (a x) (φ x)) encIn encFinFormula :=
  computableInPolyTime_of_tokens (l := fun x => ((12 : Fin 15), a x, 0, []) :: (φ x).tokens)
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_boxminus {a : γ → ℕ} {φ : γ → FinFormula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFinFormula) :
    ComputableInPolyTime (fun x => FinFormula.boxminus (a x) (φ x)) encIn encFinFormula :=
  computableInPolyTime_of_tokens (l := fun x => ((13 : Fin 15), a x, 0, []) :: (φ x).tokens)
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_box {a : γ → ℕ} {φ : γ → FinFormula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFinFormula) :
    ComputableInPolyTime (fun x => FinFormula.box (a x) (φ x)) encIn encFinFormula :=
  computableInPolyTime_of_tokens (l := fun x => ((14 : Fin 15), a x, 0, []) :: (φ x).tokens)
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_and {φ ψ : γ → FinFormula}
    (hφ : ComputableInPolyTime φ encIn encFinFormula)
    (hψ : ComputableInPolyTime ψ encIn encFinFormula) :
    ComputableInPolyTime (fun x => FinFormula.and (φ x) (ψ x)) encIn encFinFormula := by
  unfold FinFormula.and; fun_prop

@[fun_prop]
theorem computableInPolyTime_or {φ ψ : γ → FinFormula}
    (hφ : ComputableInPolyTime φ encIn encFinFormula)
    (hψ : ComputableInPolyTime ψ encIn encFinFormula) :
    ComputableInPolyTime (fun x => FinFormula.or (φ x) (ψ x)) encIn encFinFormula := by
  unfold FinFormula.or; fun_prop

@[fun_prop]
theorem computableInPolyTime_kHat {a : γ → ℕ} {φ : γ → FinFormula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFinFormula) :
    ComputableInPolyTime (fun x => FinFormula.kHat (a x) (φ x)) encIn encFinFormula := by
  unfold FinFormula.kHat; fun_prop

@[fun_prop]
theorem computableInPolyTime_diamondplus {a : γ → ℕ} {φ : γ → FinFormula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFinFormula) :
    ComputableInPolyTime (fun x => FinFormula.diamondplus (a x) (φ x)) encIn encFinFormula := by
  unfold FinFormula.diamondplus; fun_prop

@[fun_prop]
theorem computableInPolyTime_diamondminus {a : γ → ℕ} {φ : γ → FinFormula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFinFormula) :
    ComputableInPolyTime (fun x => FinFormula.diamondminus (a x) (φ x)) encIn encFinFormula := by
  unfold FinFormula.diamondminus; fun_prop

@[fun_prop]
theorem computableInPolyTime_diamond {a : γ → ℕ} {φ : γ → FinFormula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFinFormula) :
    ComputableInPolyTime (fun x => FinFormula.diamond (a x) (φ x)) encIn encFinFormula := by
  unfold FinFormula.diamond; fun_prop

end PolyTimeConstructors

end FinFormula

/-- A model-checking instance `(model, world, formula)` (Section 3.1, `example.tex:532`). -/
@[ext]
structure ModelCheckingInstance where
  /-- The finite weighted skill model `M`. -/
  model : FinModel
  /-- The designated world `w` (valid when `w < model.numWorlds + 1`). -/
  world : ℕ
  /-- The formula `φ` to check. -/
  formula : FinFormula
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ModelCheckingInstance` as `(model, world, formula)`. -/
enc_structure encModelCheckingInstance : ModelCheckingInstance where
  model : encFinModel,
  world : encNat,
  formula : FinFormula.encFinFormula

/-- **The model checking problem for a sublanguage `ops`** (Section 3.1, `example.tex:507`):
`(M, w, φ)` belongs to `ModelChecking ops` iff `w` is a world of `M`, `φ` belongs to the
sublanguage generated by `ops`, and `M, w ⊨ φ`. -/
@[expose]
def ModelChecking (ops : Finset Op) : Set ModelCheckingInstance :=
  { x | ∃ hw : x.world < x.model.numWorlds + 1,
      x.formula.toFormula.InSublanguage ops ∧
      Satisfies x.model.toModel ⟨x.world, hw⟩ x.formula.toFormula }

theorem mem_ModelChecking_iff {ops : Finset Op} {x : ModelCheckingInstance} :
    x ∈ ModelChecking ops ↔
      ∃ hw : x.world < x.model.numWorlds + 1,
        x.formula.toFormula.InSublanguage ops ∧
        Satisfies x.model.toModel ⟨x.world, hw⟩ x.formula.toFormula :=
  Iff.rfl

/-! ### Section 3.2.2: Group-Knowledge Model Transformation (`def:trans-e`, `lem:trans-e`) -/

section GroupTransform

variable {World Atom Agent Skill : Type*} [DecidableEq Agent]

/-- The set `A_φ` of groups `G` such that `E_G` or `C_G` appears in `φ` (Definition `def:trans-e`,
`example.tex:596`). -/
@[expose]
def appearingGroups : Formula Atom Agent Skill → Finset (Finset Agent)
  | .atom _ => ∅
  | .neg φ => appearingGroups φ
  | .imp φ ψ => appearingGroups φ ∪ appearingGroups ψ
  | .know _ φ | .distrib _ _ φ | .field _ _ φ | .upskill _ _ _ φ | .downskill _ _ _ φ
  | .reskill _ _ _ φ | .learn _ _ φ | .boxplus _ φ | .boxminus _ φ | .box _ φ =>
      appearingGroups φ
  | .everybody G _ φ | .common G _ φ => insert G (appearingGroups φ)

/-- The set of groups `G` such that `C_G` appears in `φ`. -/
@[expose]
def appearingCommonGroups : Formula Atom Agent Skill → Finset (Finset Agent)
  | .atom _ => ∅
  | .neg φ => appearingCommonGroups φ
  | .imp φ ψ => appearingCommonGroups φ ∪ appearingCommonGroups ψ
  | .know _ φ | .distrib _ _ φ | .everybody _ _ φ | .field _ _ φ | .upskill _ _ _ φ
  | .downskill _ _ _ φ | .reskill _ _ _ φ | .learn _ _ φ | .boxplus _ φ
  | .boxminus _ φ | .box _ φ => appearingCommonGroups φ
  | .common G _ φ => insert G (appearingCommonGroups φ)

theorem appearingCommonGroups_subset_appearingGroups (φ : Formula Atom Agent Skill) :
    appearingCommonGroups φ ⊆ appearingGroups φ := by
  induction φ with
  | atom _ => exact Finset.Subset.refl _
  | neg _ ih => exact ih
  | imp _ _ ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
  | common G _ _ ih => exact Finset.insert_subset_insert G ih
  | everybody G _ _ ih => exact ih.trans (Finset.subset_insert G _)
  | know _ _ ih | distrib _ _ _ ih | field _ _ _ ih | upskill _ _ _ _ ih
  | downskill _ _ _ _ ih | reskill _ _ _ _ ih | learn _ _ _ ih | boxplus _ _ ih
  | boxminus _ _ ih | box _ _ ih => exact ih

/-- The extended edge function `E_χ` (Definition `def:trans-e`, `example.tex:598`), using an
injective encoding `ι : Finset Agent ↪ Skill` of groups as fresh skills (`example.tex:603`). -/
@[expose]
def edgeE (M : Model World Atom Agent Skill) (χ : Formula Atom Agent Skill)
    (ι : Finset Agent ↪ Skill) (w u : World) : Set Skill :=
  M.edge w u ∪ { s | ∃ G ∈ appearingGroups χ, ι G = s ∧ ∃ a ∈ G, M.cap a ⊆ M.edge w u }

/-- The transitively closed extended edge function `E_χ^+` (Definition `def:trans-e`,
`example.tex:599`). -/
@[expose]
def edgeEPlus (M : Model World Atom Agent Skill) (χ : Formula Atom Agent Skill)
    (ι : Finset Agent ↪ Skill) (w u : World) : Set Skill :=
  edgeE M χ ι w u ∪
    { s | ∃ G ∈ appearingGroups χ, ι G = s ∧
        Relation.TransGen (fun x y => ι G ∈ edgeE M χ ι x y) w u }

theorem edgeE_symm (M : Model World Atom Agent Skill) (χ : Formula Atom Agent Skill)
    (ι : Finset Agent ↪ Skill) (w u : World) :
    edgeE M χ ι w u = edgeE M χ ι u w := by
  simp only [edgeE, M.symmetry w u]

theorem edgeEPlus_symm (M : Model World Atom Agent Skill) (χ : Formula Atom Agent Skill)
    (ι : Finset Agent ↪ Skill) (w u : World) :
    edgeEPlus M χ ι w u = edgeEPlus M χ ι u w := by
  ext s
  simp only [edgeEPlus, Set.mem_union, Set.mem_ofPred_eq, edgeE_symm M χ ι w u]
  refine or_congr_right (exists_congr fun G => and_congr_right fun _ => and_congr_right fun _ => ?_)
  constructor <;> intro h
  · induction h using Relation.TransGen.head_induction_on with
    | single hxy => exact .single (by rwa [edgeE_symm])
    | head hxy _ ih => exact .tail ih (by rwa [edgeE_symm])
  · induction h using Relation.TransGen.head_induction_on with
    | single hxy => exact .single (by rwa [edgeE_symm])
    | head hxy _ ih => exact .tail ih (by rwa [edgeE_symm])

/-- **Proposition (`example.tex:605`)**: `M_χ^+ = (W, E_χ^+, C, β)` is a well-defined `Model`
whenever the fresh skills `ι(A_χ)` do not make any off-diagonal edge set equal to `Set.univ`
(which holds automatically for every finite model over an infinite skill set `Skill`). -/
@[expose]
def modelPlus (M : Model World Atom Agent Skill) (χ : Formula Atom Agent Skill)
    (ι : Finset Agent ↪ Skill)
    (hpos : ∀ w u, edgeEPlus M χ ι w u = Set.univ → w = u) :
    Model World Atom Agent Skill where
  nonempty := M.nonempty
  edge := edgeEPlus M χ ι
  cap := M.cap
  val := M.val
  positivity := hpos
  symmetry := edgeEPlus_symm M χ ι

/-- **Positivity holds automatically** when `M.edge w u` is finite and `Skill` is infinite. -/
theorem edgeEPlus_positivity_of_finite [Infinite Skill]
    (M : Model World Atom Agent Skill) (χ : Formula Atom Agent Skill)
    (ι : Finset Agent ↪ Skill) (hfin : ∀ w u, (M.edge w u).Finite) :
    ∀ w u, edgeEPlus M χ ι w u = Set.univ → w = u := by
  classical
  intro w u h
  exfalso
  have hsub : edgeEPlus M χ ι w u ⊆ M.edge w u ∪ ((appearingGroups χ).image ι : Set Skill) := by
    intro s hs
    rcases hs with (hs | ⟨G, hG, rfl, -⟩) | ⟨G, hG, rfl, -⟩
    · exact Or.inl hs
    · exact Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem ι hG))
    · exact Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem ι hG))
  have hfin_tot : (M.edge w u ∪ ((appearingGroups χ).image ι : Set Skill)).Finite :=
    (hfin w u).union (Finset.finite_toSet _)
  have huniv : (Set.univ : Set Skill).Finite := hfin_tot.subset (h ▸ hsub)
  exact Set.infinite_univ huniv

/-- **Lemma `lem:trans-e`, clause 1 (`example.tex:612`)**:
for any formula `φ ∈ L_{CDEF+-=≡}` whose explicit skill updates avoid `ι(A_χ)`, and any model `M`
whose agent capabilities avoid `ι(A_χ)`, `M, w ⊨ φ ↔ M_χ^+, w ⊨ φ`. -/
theorem satisfies_modelPlus_iff
    (M : Model World Atom Agent Skill) (χ : Formula Atom Agent Skill)
    (ι : Finset Agent ↪ Skill)
    (hpos : ∀ w u, edgeEPlus M χ ι w u = Set.univ → w = u)
    (hfresh : ∀ a G, G ∈ appearingGroups χ → ι G ∉ M.cap a)
    {φ : Formula Atom Agent Skill}
    (hqf : φ.InSublanguage {.C, .D, .E, .F, .add, .sub, .assign, .learn})
    (hφ : ∀ s, φ.skillOccurs s → ∀ G ∈ appearingGroups χ, ι G ≠ s) :
    ∀ w, Satisfies M w φ ↔ Satisfies (modelPlus M χ ι hpos) w φ := by
  have hcap_sub : ∀ (C : Agent → Set Skill) (hC : ∀ a G, G ∈ appearingGroups χ → ι G ∉ C a)
      (a : Agent) (w u : World), C a ⊆ edgeEPlus M χ ι w u ↔ C a ⊆ M.edge w u := by
    intro C hC a w u
    constructor
    · intro h s hs
      have := h hs
      rcases this with (h1 | ⟨G, hG, rfl, -⟩) | ⟨G, hG, rfl, -⟩
      · exact h1
      · exact absurd hs (hC a G hG)
      · exact absurd hs (hC a G hG)
    · intro h s hs
      exact Or.inl (Or.inl (h hs))
  -- Generalize over `C` by induction on `φ`
  suffices ∀ (C : Agent → Set Skill),
      (∀ a G, G ∈ appearingGroups χ → ι G ∉ C a) →
      ∀ w, Satisfies { M with cap := C } w φ ↔
        Satisfies { modelPlus M χ ι hpos with cap := C } w φ from
    this M.cap hfresh
  induction φ with
  | atom p => intro C _ w; rfl
  | neg ψ ih =>
    intro C hC w
    exact not_congr (ih hqf hφ C hC w)
  | imp ψ θ ih₁ ih₂ =>
    intro C hC w
    exact imp_congr (ih₁ hqf.1 (fun s hs => hφ s (Or.inl hs)) C hC w)
      (ih₂ hqf.2 (fun s hs => hφ s (Or.inr hs)) C hC w)
  | know a ψ ih =>
    intro C hC w
    simp only [satisfies_know, modelPlus, hcap_sub C hC]
    exact forall_congr' fun u => imp_congr_right fun _ => ih hqf hφ C hC u
  | everybody G hG ψ ih =>
    intro C hC w
    simp only [satisfies_everybody, modelPlus, hcap_sub C hC]
    exact forall_congr' fun a => forall_congr' fun _ => forall_congr' fun u =>
      imp_congr_right fun _ => ih hqf.2 hφ C hC u
  | common G hG ψ ih =>
    intro C hC w
    simp only [satisfies_common, modelPlus, hcap_sub C hC]
    exact forall_congr' fun u => imp_congr_right fun _ => ih hqf.2 hφ C hC u
  | distrib G hG ψ ih =>
    intro C hC w
    have hun : ∀ u, (⋃ a ∈ G, C a) ⊆ edgeEPlus M χ ι w u ↔ (⋃ a ∈ G, C a) ⊆ M.edge w u := by
      intro u
      simp only [Set.iUnion_subset_iff, hcap_sub C hC]
    simp only [satisfies_distrib, modelPlus, hun]
    exact forall_congr' fun u => imp_congr_right fun _ => ih hqf.2 hφ C hC u
  | field G hG ψ ih =>
    intro C hC w
    have hint : ∀ u, (⋂ a ∈ G, C a) ⊆ edgeEPlus M χ ι w u ↔ (⋂ a ∈ G, C a) ⊆ M.edge w u := by
      intro u
      constructor
      · intro h s hs
        rcases h hs with (h1 | ⟨H, hH, rfl, -⟩) | ⟨H, hH, rfl, -⟩
        · exact h1
        · obtain ⟨a, ha⟩ := hG
          exact absurd (Set.mem_iInter₂.1 hs a ha) (hC a H hH)
        · obtain ⟨a, ha⟩ := hG
          exact absurd (Set.mem_iInter₂.1 hs a ha) (hC a H hH)
      · intro h s hs
        exact Or.inl (Or.inl (h hs))
    simp only [satisfies_field, modelPlus, hint]
    exact forall_congr' fun u => imp_congr_right fun _ => ih hqf.2 hφ C hC u
  | upskill S hS a ψ ih =>
    intro C hC w
    refine ih hqf.2 (fun s hs => hφ s (Or.inr hs)) (capAdd C a (S : Set Skill)) ?_ w
    intro b H hH
    simp only [capAdd_apply]
    split_ifs
    · rintro (hc | hs)
      · exact hC a H hH hc
      · exact hφ (ι H) (Or.inl (Finset.mem_coe.1 hs)) H hH rfl
    · exact hC b H hH
  | downskill S hS a ψ ih =>
    intro C hC w
    refine ih hqf.2 (fun s hs => hφ s (Or.inr hs)) (capSub C a (S : Set Skill)) ?_ w
    intro b H hH
    simp only [capSub_apply]
    split_ifs
    · intro h; exact hC a H hH h.1
    · exact hC b H hH
  | reskill S hS a ψ ih =>
    intro C hC w
    refine ih hqf.2 (fun s hs => hφ s (Or.inr hs)) (capAssign C a (S : Set Skill)) ?_ w
    intro b H hH
    simp only [capAssign_apply]
    split_ifs
    · intro hs; exact hφ (ι H) (Or.inl (Finset.mem_coe.1 hs)) H hH rfl
    · exact hC b H hH
  | learn b a ψ ih =>
    intro C hC w
    refine ih hqf.2 hφ (capLearn C a b) ?_ w
    intro c H hH
    simp only [capLearn_apply]
    split_ifs
    · exact hC b H hH
    · exact hC c H hH
  | boxplus _ _ => simp [Formula.inSublanguage_boxplus] at hqf
  | boxminus _ _ => simp [Formula.inSublanguage_boxminus] at hqf
  | box _ _ => simp [Formula.inSublanguage_box] at hqf

/-- **Lemma `lem:trans-e`, clause 2 (`example.tex:613`)**:
if `C_G` appears in `χ` and `ι(G)` is fresh for `M.edge`, then `M, w ⊨ C_G φ` iff
`M, u ⊨ φ` for every world `u` with `ι(G) ∈ E_χ^+(w, u)`. -/
theorem satisfies_common_iff_mem_edgeEPlus
    (M : Model World Atom Agent Skill) (χ : Formula Atom Agent Skill)
    (ι : Finset Agent ↪ Skill)
    {G : Finset Agent} (hG : G.Nonempty) (hGχ : G ∈ appearingCommonGroups χ)
    (hfreshE : ∀ w u, ι G ∉ M.edge w u)
    (φ : Formula Atom Agent Skill) (w : World) :
    Satisfies M w (.common G hG φ) ↔
      ∀ u, ι G ∈ edgeEPlus M χ ι w u → Satisfies M u φ := by
  have hGapp : G ∈ appearingGroups χ := appearingCommonGroups_subset_appearingGroups χ hGχ
  have hstep : ∀ x y, ι G ∈ edgeE M χ ι x y ↔ ∃ a ∈ G, M.cap a ⊆ M.edge x y := by
    intro x y
    simp only [edgeE, Set.mem_union, Set.mem_ofPred_eq, hfreshE x y, false_or]
    constructor
    · rintro ⟨H, _, hH, h⟩
      rw [ι.injective hH] at h
      exact h
    · intro h
      exact ⟨G, hGapp, rfl, h⟩
  have htrans : ∀ u, ι G ∈ edgeEPlus M χ ι w u ↔
      Relation.TransGen (fun x y => ∃ a ∈ G, M.cap a ⊆ M.edge x y) w u := by
    intro u
    simp only [edgeEPlus, Set.mem_union, Set.mem_ofPred_eq, hstep]
    constructor
    · rintro (h | ⟨H, _, hH, ht⟩)
      · exact .single h
      · rw [ι.injective hH] at ht
        simpa only [hstep] using ht
    · intro ht
      right
      exact ⟨G, hGapp, rfl, by simpa only [hstep] using ht⟩
  simp only [satisfies_common, htrans]

/-- **Scope note for Lemma `lem:trans-e`, clause 1**: on quantified formulas, adding a fresh
skill `ι(G)` to `E_χ^+(w, u)` alters satisfaction of `◇+_a ¬K_a ⊥`. -/
theorem satisfies_modelPlus_counterexample_quantifier :
    ∃ (M : Model Unit Unit Unit ℕ) (χ : Formula Unit Unit ℕ) (ι : Finset Unit ↪ ℕ)
      (hpos : ∀ w u, edgeEPlus M χ ι w u = Set.univ → w = u)
      (φ : Formula Unit Unit ℕ),
      (∀ a G, G ∈ appearingGroups χ → ι G ∉ M.cap a) ∧
      ¬Satisfies M () φ ∧ Satisfies (modelPlus M χ ι hpos) () φ := by
  let M : Model Unit Unit Unit ℕ :=
    { nonempty := ⟨()⟩
      edge := fun _ _ => ∅
      cap := fun _ => ∅
      val := fun _ => ∅
      positivity := fun _ _ _ => rfl
      symmetry := fun _ _ => rfl }
  let χ : Formula Unit Unit ℕ := .common {()} (by simp) (.atom ())
  let ι : Finset Unit ↪ ℕ := ⟨fun G => G.card, fun G₁ G₂ h => by
    have hunit : ∀ G : Finset Unit, G = ∅ ∨ G = {()} := fun G => by
      by_cases he : G = ∅
      · exact Or.inl he
      · right
        ext x; cases x
        simp only [Finset.mem_singleton, iff_true]
        obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 he
        cases y; exact hy
    rcases hunit G₁ with rfl | rfl <;> rcases hunit G₂ with rfl | rfl <;> simp_all⟩
  have hpos : ∀ w u : Unit, edgeEPlus M χ ι w u = Set.univ → w = u := fun _ _ _ => rfl
  let φ : Formula Unit Unit ℕ := Formula.diamondplus () (.neg (.know () (Formula.bot ())))
  refine ⟨M, χ, ι, hpos, φ, fun _ _ _ => Set.notMem_empty _, ?_, ?_⟩
  · simp only [φ, satisfies_diamondplus, satisfies_neg, satisfies_know, satisfies_bot, not_exists,
      not_and, not_forall, not_not]
    intro S hS
    obtain ⟨s, hs⟩ := hS
    intro u hu
    have : s ∈ (∅ : Set ℕ) := hu (by simp [Model.updateAdd_eq, capAdd_apply, hs])
    exact this
  · simp only [φ, satisfies_diamondplus, satisfies_neg, satisfies_know, satisfies_bot]
    refine ⟨{1}, by simp, ?_⟩
    intro h
    have h1 : 1 ∈ edgeEPlus M χ ι () () := by
      left; right
      refine ⟨{()}, by simp [χ, appearingGroups],
        Finset.card_singleton (), (), by simp,
        by simp [M]⟩
    exact h () (by
      intro s hs
      simp only [Model.updateAdd_eq, modelPlus, capAdd_apply, ↓reduceIte, Set.mem_union,
        Finset.mem_coe,
        Finset.mem_singleton, M, Set.mem_empty_iff_false, false_or] at hs
      subst hs
      exact h1)

end GroupTransform

end Papers.arxiv_2410_22763
