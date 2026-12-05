module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhimanyu Pallavi Sudhir, Long Tran-Thanh,
   "Betting on what is neither verifiable nor falsifiable", arXiv:2402.14021,
   https://arxiv.org/abs/2402.14021. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Partrec
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Pairing
public import Papers.arxiv_2402_14021.NoGo
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Data.Nat.BitIndices

import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Primrec.FiniteSet

/-!
# Prenex First-Order Sentences, VF Games, and Constructive Truth (Sections 1.3–3)

Formalizes the prenex first-order language `Prop`, move substitution `P[N]`, the
Verification–Falsification (VF) game (`def:vfgame`), and constructive truth
(`def:constructive`) from *Betting on what is neither verifiable nor falsifiable*
(`arXiv:2402.14021`):

- Strictly alternating prenex arithmetic sentences `Sentence` partitioned into `Δ₀`, `Σ`, `Π`
  with exact involutive De Morgan negation `Sentence.neg` (`P.neg.neg = P`, `P.neg ≠ P`).
- Finite-set move substitution `Sentence.play P S` reducing `⋁_{n ∈ S} P[n]` (for `P ∈ Σ`)
  and `⋀_{n ∈ S} P[n]` (for `P ∈ Π`) to strictly alternating prenex normal form via tuple
  encoding, preserving exact duality `(play P S).neg = play P.neg S`, strict rank decrease
  `(play P S).rank < P.rank`, and exact semantics (`evalSentence_play_sigma`,
  `evalSentence_play_pi`).
- Explicit computable bijections giving `Denumerable Sentence` and `Primcodable Sentence`,
  and full representability of all `Σ⁰ₙ` and `Π⁰ₙ` (`n ≥ 1`) predicates in `Sentence`
  (`includesSigma_sentence`, `includesPi_sentence`), instantiating Lemma 1.1 (`lem:nogo`)
  directly on `Sentence` (`no_assetMechanism_sentence`, `no_scoringRuleMechanism_sentence`).
- Verification–Falsification game (`vfGameOutcome`, `def:vfgame`) and constructive truth /
  falsehood (`IsConstructivelyTrue`, `IsConstructivelyFalse`, `def:constructive`), including
  `forallTop_constructivelyTrue` (`∀ x, ⊤` is constructively true),
  `existsBot_constructivelyFalse` (`∃ x, ⊥` is constructively false), and exact equivalence with
  classical truth on `Δ₀ ∪ Σ₁` (`isConstructivelyTrue_delta0_iff`,
  `isConstructivelyTrue_sigma1_iff`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_14021

open TauCeti.ArithmeticalHierarchy

/-! ### List-to-Nat Tuple Encoding for Prenex Quantifier Contraction -/

/-- Pack a finite list of natural numbers into a single natural number via `Nat.pair`. -/
def packNatList : List ℕ → ℕ
  | [] => 0
  | a :: as => Nat.pair a (packNatList as)

/-- Extract the `i`-th entry packed by `packNatList`. -/
def unpackNatList : ℕ → ℕ → ℕ
  | 0, z => z.unpair.1
  | i + 1, z => unpackNatList i z.unpair.2

@[simp]
theorem unpackNatList_zero (i : ℕ) : unpackNatList i 0 = 0 := by
  induction i with
  | zero => rfl
  | succ j ih => simp [unpackNatList, ih]

theorem unpackNatList_packNatList (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    unpackNatList i (packNatList l) = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp [packNatList, unpackNatList]
    | succ j =>
      simp only [packNatList, unpackNatList, Nat.unpair_pair, List.getElem_cons_succ]
      exact ih j (Nat.lt_of_succ_lt_succ hi)

/-- Pack `f 0, ..., f (m - 1)` into a single `ℕ` so `unpackNatList i` recovers `f i`. -/
def packFin (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  packNatList ((List.range m).map f)

theorem unpackNatList_packFin {m i : ℕ} (f : ℕ → ℕ) (hi : i < m) :
    unpackNatList i (packFin m f) = f i := by
  unfold packFin
  have hlen : i < ((List.range m).map f).length := by simp [hi]
  rw [unpackNatList_packNatList _ i hlen]
  simp

/-! ### Quantifier-Free Terms and Matrices in Negation Normal Form -/

/-- Arithmetic terms over de Bruijn variables `var idx` with pairing/unpairing. -/
inductive MatrixTerm : Type
  | var : ℕ → MatrixTerm
  | const : ℕ → MatrixTerm
  | unpair1 : MatrixTerm → MatrixTerm
  | unpair2 : MatrixTerm → MatrixTerm
  | pair : MatrixTerm → MatrixTerm → MatrixTerm
  deriving DecidableEq

/-- Evaluate a `MatrixTerm` under a variable assignment `vars : ℕ → ℕ`. -/
def evalMatrixTerm (vars : ℕ → ℕ) : MatrixTerm → ℕ
  | .var i => vars i
  | .const n => n
  | .unpair1 t => (evalMatrixTerm vars t).unpair.1
  | .unpair2 t => (evalMatrixTerm vars t).unpair.2
  | .pair t₁ t₂ => Nat.pair (evalMatrixTerm vars t₁) (evalMatrixTerm vars t₂)

/-- Prepend a value `x` at index `0` of a variable assignment. -/
def pushVar (x : ℕ) (vars : ℕ → ℕ) : ℕ → ℕ
  | 0 => x
  | i + 1 => vars i

/-- Substitute `var 0 := const n` and shift `var (i + 1) := var i`. -/
def MatrixTerm.subst0 (n : ℕ) : MatrixTerm → MatrixTerm
  | .var 0 => .const n
  | .var (i + 1) => .var i
  | .const c => .const c
  | .unpair1 t => .unpair1 (t.subst0 n)
  | .unpair2 t => .unpair2 (t.subst0 n)
  | .pair t₁ t₂ => .pair (t₁.subst0 n) (t₂.subst0 n)

theorem evalMatrixTerm_subst0 (vars : ℕ → ℕ) (n : ℕ) (t : MatrixTerm) :
    evalMatrixTerm vars (t.subst0 n) = evalMatrixTerm (pushVar n vars) t := by
  induction t with
  | var i => cases i <;> rfl
  | const c => rfl
  | unpair1 t ih => simp [MatrixTerm.subst0, evalMatrixTerm, ih]
  | unpair2 t ih => simp [MatrixTerm.subst0, evalMatrixTerm, ih]
  | pair t₁ t₂ ih₁ ih₂ => simp [MatrixTerm.subst0, evalMatrixTerm, ih₁, ih₂]

/-- Syntactic term extracting the `i`-th entry of a packed tuple term. -/
def MatrixTerm.tupleProj : ℕ → MatrixTerm → MatrixTerm
  | 0, t => .unpair1 t
  | i + 1, t => tupleProj i (.unpair2 t)

theorem evalMatrixTerm_tupleProj (vars : ℕ → ℕ) (i : ℕ) (t : MatrixTerm) :
    evalMatrixTerm vars (MatrixTerm.tupleProj i t) = unpackNatList i (evalMatrixTerm vars t) := by
  induction i generalizing t with
  | zero => rfl
  | succ j ih =>
    simp only [MatrixTerm.tupleProj, unpackNatList]
    exact ih (.unpair2 t)

/-- Replace every variable `var j` by `tupleProj i (var j)`. -/
def MatrixTerm.reproj (i : ℕ) : MatrixTerm → MatrixTerm
  | .var j => MatrixTerm.tupleProj i (.var j)
  | .const c => .const c
  | .unpair1 t => .unpair1 (t.reproj i)
  | .unpair2 t => .unpair2 (t.reproj i)
  | .pair t₁ t₂ => .pair (t₁.reproj i) (t₂.reproj i)

theorem evalMatrixTerm_reproj (vars : ℕ → ℕ) (i : ℕ) (t : MatrixTerm) :
    evalMatrixTerm vars (t.reproj i) = evalMatrixTerm (fun j => unpackNatList i (vars j)) t := by
  induction t with
  | var j => exact evalMatrixTerm_tupleProj vars i (.var j)
  | const c => rfl
  | unpair1 t ih => simp [MatrixTerm.reproj, evalMatrixTerm, ih]
  | unpair2 t ih => simp [MatrixTerm.reproj, evalMatrixTerm, ih]
  | pair t₁ t₂ ih₁ ih₂ => simp [MatrixTerm.reproj, evalMatrixTerm, ih₁, ih₂]

theorem evalMatrixTerm_reproj_subst0 (vars : ℕ → ℕ) (i x : ℕ) (t : MatrixTerm) :
    evalMatrixTerm vars ((t.reproj i).subst0 x) =
      evalMatrixTerm vars ((t.subst0 (unpackNatList i x)).reproj i) := by
  rw [evalMatrixTerm_subst0, evalMatrixTerm_reproj, evalMatrixTerm_reproj, evalMatrixTerm_subst0]
  congr 1
  ext j
  cases j <;> rfl

/-- Quantifier-free Boolean formulas in negation normal form (NNF). -/
inductive QF : Type
  | top : QF
  | bot : QF
  | atom : ℕ → MatrixTerm → QF
  | negAtom : ℕ → MatrixTerm → QF
  | and : QF → QF → QF
  | or : QF → QF → QF
  deriving DecidableEq

/-- Exact involutive De Morgan negation on `QF`. -/
def QF.neg : QF → QF
  | .top => .bot
  | .bot => .top
  | .atom id t => .negAtom id t
  | .negAtom id t => .atom id t
  | .and φ ψ => .or φ.neg ψ.neg
  | .or φ ψ => .and φ.neg ψ.neg

@[simp]
theorem QF.neg_neg (φ : QF) : φ.neg.neg = φ := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom _ _ => rfl
  | negAtom _ _ => rfl
  | and _ _ ih₁ ih₂ => simp [QF.neg, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [QF.neg, ih₁, ih₂]

theorem QF.neg_ne_self (φ : QF) : φ.neg ≠ φ := by
  cases φ <;> simp [QF.neg]

/-- Substitute `var 0 := const n` inside a quantifier-free formula. -/
def QF.subst0 (n : ℕ) : QF → QF
  | .top => .top
  | .bot => .bot
  | .atom id t => .atom id (t.subst0 n)
  | .negAtom id t => .negAtom id (t.subst0 n)
  | .and φ ψ => .and (φ.subst0 n) (ψ.subst0 n)
  | .or φ ψ => .or (φ.subst0 n) (ψ.subst0 n)

theorem QF.neg_subst0 (n : ℕ) (φ : QF) : (φ.subst0 n).neg = φ.neg.subst0 n := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom _ _ => rfl
  | negAtom _ _ => rfl
  | and _ _ ih₁ ih₂ => simp [QF.subst0, QF.neg, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [QF.subst0, QF.neg, ih₁, ih₂]

/-- Apply `MatrixTerm.reproj i` to all terms in a quantifier-free formula. -/
def QF.reproj (i : ℕ) : QF → QF
  | .top => .top
  | .bot => .bot
  | .atom id t => .atom id (t.reproj i)
  | .negAtom id t => .negAtom id (t.reproj i)
  | .and φ ψ => .and (φ.reproj i) (ψ.reproj i)
  | .or φ ψ => .or (φ.reproj i) (ψ.reproj i)

theorem QF.neg_reproj (i : ℕ) (φ : QF) : (φ.reproj i).neg = φ.neg.reproj i := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom _ _ => rfl
  | negAtom _ _ => rfl
  | and _ _ ih₁ ih₂ => simp [QF.reproj, QF.neg, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [QF.reproj, QF.neg, ih₁, ih₂]

/-- Evaluate a quantifier-free formula given an atomic predicate environment `env` and
variable assignment `vars`. -/
def evalQF (env : ℕ → ℕ → Bool) (vars : ℕ → ℕ) : QF → Bool
  | .top => true
  | .bot => false
  | .atom id t => env id (evalMatrixTerm vars t)
  | .negAtom id t => !env id (evalMatrixTerm vars t)
  | .and φ ψ => evalQF env vars φ && evalQF env vars ψ
  | .or φ ψ => evalQF env vars φ || evalQF env vars ψ

theorem evalQF_neg (env : ℕ → ℕ → Bool) (vars : ℕ → ℕ) (φ : QF) :
    evalQF env vars φ.neg = !evalQF env vars φ := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom _ _ => rfl
  | negAtom _ _ => simp [QF.neg, evalQF]
  | and _ _ ih₁ ih₂ => simp [QF.neg, evalQF, ih₁, ih₂, Bool.not_and]
  | or _ _ ih₁ ih₂ => simp [QF.neg, evalQF, ih₁, ih₂, Bool.not_or]

theorem evalQF_subst0 (env : ℕ → ℕ → Bool) (vars : ℕ → ℕ) (n : ℕ) (φ : QF) :
    evalQF env vars (φ.subst0 n) = evalQF env (pushVar n vars) φ := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom _ _ => simp [QF.subst0, evalQF, evalMatrixTerm_subst0]
  | negAtom _ _ => simp [QF.subst0, evalQF, evalMatrixTerm_subst0]
  | and _ _ ih₁ ih₂ => simp [QF.subst0, evalQF, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [QF.subst0, evalQF, ih₁, ih₂]

theorem evalQF_reproj (env : ℕ → ℕ → Bool) (vars : ℕ → ℕ) (i : ℕ) (φ : QF) :
    evalQF env vars (φ.reproj i) = evalQF env (fun j => unpackNatList i (vars j)) φ := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom _ _ => simp [QF.reproj, evalQF, evalMatrixTerm_reproj]
  | negAtom _ _ => simp [QF.reproj, evalQF, evalMatrixTerm_reproj]
  | and _ _ ih₁ ih₂ => simp [QF.reproj, evalQF, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [QF.reproj, evalQF, ih₁, ih₂]

theorem evalQF_reproj_subst0 (env : ℕ → ℕ → Bool) (vars : ℕ → ℕ) (i x : ℕ) (φ : QF) :
    evalQF env vars ((φ.reproj i).subst0 x) =
      evalQF env vars ((φ.subst0 (unpackNatList i x)).reproj i) := by
  induction φ with
  | top => rfl
  | bot => rfl
  | atom _ t => simp [QF.reproj, QF.subst0, evalQF, evalMatrixTerm_reproj_subst0]
  | negAtom _ t => simp [QF.reproj, QF.subst0, evalQF, evalMatrixTerm_reproj_subst0]
  | and _ _ ih₁ ih₂ => simp [QF.reproj, QF.subst0, evalQF, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [QF.reproj, QF.subst0, evalQF, ih₁, ih₂]

/-! ### Strictly Alternating Prenex Sentences (`Prop` = `Δ₀ ⊔ Σ ⊔ Π`) -/

/-- Leading quantifier polarity of a non-`Δ₀` prenex sentence. -/
inductive Polarity : Type
  | sigma : Polarity
  | pi : Polarity
  deriving DecidableEq

/-- Flip quantifier polarity (`∃ ↔ ∀`). -/
def Polarity.flip : Polarity → Polarity
  | .sigma => .pi
  | .pi => .sigma

@[simp]
theorem Polarity.flip_flip (p : Polarity) : p.flip.flip = p := by
  cases p <;> rfl

theorem Polarity.flip_ne_self (p : Polarity) : p.flip ≠ p := by
  cases p <;> decide

/-- First-order arithmetic sentences in strictly alternating prenex normal form
(Section 1.3 Notation and Section 2):
- `delta0 φ` is a `Δ₀` (quantifier-free) sentence;
- `quant .sigma r body` is a `Σ_{r+1}` sentence `∃ x₀, ∀ x₁, ... body`;
- `quant .pi r body` is a `Π_{r+1}` sentence `∀ x₀, ∃ x₁, ... body`. -/
inductive Sentence : Type
  | delta0 : QF → Sentence
  | quant : Polarity → ℕ → QF → Sentence
  deriving DecidableEq

/-- Cash / tautology sentence `⊤ ∈ Δ₀`. -/
def Sentence.top : Sentence := .delta0 .top

/-- Worthless / contradiction sentence `⊥ ∈ Δ₀`. -/
def Sentence.bot : Sentence := .delta0 .bot

theorem Sentence.top_eq : Sentence.top = .delta0 .top := by rfl

theorem Sentence.bot_eq : Sentence.bot = .delta0 .bot := by rfl

theorem Sentence.top_ne_bot : Sentence.top ≠ Sentence.bot := by decide

/-- Quantifier alternation rank (`0` for `Δ₀`, `r + 1` for `Σ_{r+1}` and `Π_{r+1}`). -/
def Sentence.rank : Sentence → ℕ
  | .delta0 _ => 0
  | .quant _ r _ => r + 1

/-- Predicate testing membership in `Δ₀`. -/
@[expose] def Sentence.IsDelta0 : Sentence → Prop
  | .delta0 _ => True
  | .quant _ _ _ => False

theorem Sentence.top_isDelta0 : Sentence.top.IsDelta0 := trivial

theorem Sentence.bot_isDelta0 : Sentence.bot.IsDelta0 := trivial

/-- Predicate testing membership in `Σ = ⋃_{n ≥ 1} Σₙ`. -/
@[expose] def Sentence.IsSigma : Sentence → Prop
  | .quant .sigma _ _ => True
  | _ => False

/-- Predicate testing membership in `Π = ⋃_{n ≥ 1} Πₙ`. -/
@[expose] def Sentence.IsPi : Sentence → Prop
  | .quant .pi _ _ => True
  | _ => False

instance (P : Sentence) : Decidable P.IsDelta0 := by
  cases P with
  | delta0 _ => exact isTrue trivial
  | quant _ _ _ => exact isFalse (by simp [Sentence.IsDelta0])

instance (P : Sentence) : Decidable P.IsSigma := by
  cases P with
  | delta0 _ => exact isFalse (by simp [Sentence.IsSigma])
  | quant pol _ _ =>
    cases pol
    · exact isTrue trivial
    · exact isFalse (by simp [Sentence.IsSigma])

instance (P : Sentence) : Decidable P.IsPi := by
  cases P with
  | delta0 _ => exact isFalse (by simp [Sentence.IsPi])
  | quant pol _ _ =>
    cases pol
    · exact isFalse (by simp [Sentence.IsPi])
    · exact isTrue trivial

theorem Sentence.not_isPi_of_isSigma {P : Sentence} (hP : P.IsSigma) : ¬ P.IsPi := by
  cases P with
  | delta0 _ => cases hP
  | quant pol _ _ => cases pol <;> simp_all [Sentence.IsSigma, Sentence.IsPi]

theorem Sentence.not_isSigma_of_isPi {P : Sentence} (hP : P.IsPi) : ¬ P.IsSigma := by
  cases P with
  | delta0 _ => cases hP
  | quant pol _ _ => cases pol <;> simp_all [Sentence.IsSigma, Sentence.IsPi]

theorem Sentence.not_isDelta0_of_isSigma {P : Sentence} (hP : P.IsSigma) : ¬ P.IsDelta0 := by
  cases P with
  | delta0 _ => cases hP
  | quant _ _ _ => intro h; exact h

theorem Sentence.not_isDelta0_of_isPi {P : Sentence} (hP : P.IsPi) : ¬ P.IsDelta0 := by
  cases P with
  | delta0 _ => cases hP
  | quant _ _ _ => intro h; exact h

theorem Sentence.not_isSigma_of_isDelta0 {P : Sentence} (hP : P.IsDelta0) : ¬ P.IsSigma := by
  cases P with
  | delta0 _ => intro h; exact h
  | quant _ _ _ => cases hP

theorem Sentence.not_isPi_of_isDelta0 {P : Sentence} (hP : P.IsDelta0) : ¬ P.IsPi := by
  cases P with
  | delta0 _ => intro h; exact h
  | quant _ _ _ => cases hP

/-- Exact involutive De Morgan negation `¬ P` on `Sentence`. -/
def Sentence.neg : Sentence → Sentence
  | .delta0 φ => .delta0 φ.neg
  | .quant pol r body => .quant pol.flip r body.neg

@[simp]
theorem Sentence.neg_delta0 (φ : QF) : (Sentence.delta0 φ).neg = .delta0 φ.neg := by rfl

@[simp]
theorem Sentence.neg_quant (pol : Polarity) (r : ℕ) (body : QF) :
    (Sentence.quant pol r body).neg = .quant pol.flip r body.neg := by rfl

theorem Sentence.neg_quant_pi (r : ℕ) (body : QF) :
    (Sentence.quant .pi r body).neg = Sentence.quant .sigma r body.neg := by rfl

@[simp]
theorem Sentence.neg_neg (P : Sentence) : P.neg.neg = P := by
  cases P with
  | delta0 φ => simp [Sentence.neg]
  | quant pol r body => simp [Sentence.neg]

theorem Sentence.neg_ne_self (P : Sentence) : P.neg ≠ P := by
  cases P with
  | delta0 φ =>
    intro h
    exact φ.neg_ne_self (Sentence.delta0.inj h)
  | quant pol r body =>
    intro h
    exact pol.flip_ne_self (Sentence.quant.inj h).1

@[simp]
theorem Sentence.neg_top : Sentence.top.neg = Sentence.bot := by rfl

@[simp]
theorem Sentence.neg_bot : Sentence.bot.neg = Sentence.top := by rfl

@[simp]
theorem Sentence.rank_neg (P : Sentence) : P.neg.rank = P.rank := by
  cases P <;> rfl

theorem Sentence.isDelta0_neg_iff (P : Sentence) : P.neg.IsDelta0 ↔ P.IsDelta0 := by
  cases P <;> simp [Sentence.neg, Sentence.IsDelta0]

theorem Sentence.isSigma_neg_iff (P : Sentence) : P.neg.IsSigma ↔ P.IsPi := by
  cases P with
  | delta0 _ => simp [Sentence.neg, Sentence.IsSigma, Sentence.IsPi]
  | quant pol _ _ =>
    cases pol <;> simp [Sentence.neg, Polarity.flip, Sentence.IsSigma, Sentence.IsPi]

theorem Sentence.isPi_neg_iff (P : Sentence) : P.neg.IsPi ↔ P.IsSigma := by
  cases P with
  | delta0 _ => simp [Sentence.neg, Sentence.IsSigma, Sentence.IsPi]
  | quant pol _ _ =>
    cases pol <;> simp [Sentence.neg, Polarity.flip, Sentence.IsSigma, Sentence.IsPi]

/-! ### Tarski Semantics of Prenex Sentences (Outermost Variable = `var 0`) -/

/-- Semantics of an alternating quantifier prefix of length `r + 1` starting with `pol`,
where `var 0` is the leading quantifier variable. -/
def evalQuant (env : ℕ → ℕ → Bool) : Polarity → ℕ → QF → Prop
  | .sigma, 0, body => ∃ x : ℕ, evalQF env (fun _ => 0) (body.subst0 x) = true
  | .pi, 0, body => ∀ x : ℕ, evalQF env (fun _ => 0) (body.subst0 x) = true
  | .sigma, r + 1, body => ∃ x : ℕ, evalQuant env .pi r (body.subst0 x)
  | .pi, r + 1, body => ∀ x : ℕ, evalQuant env .sigma r (body.subst0 x)

/-- Truth semantics of a `Sentence` under an atomic predicate environment `env`. -/
def evalSentence (env : ℕ → ℕ → Bool) : Sentence → Prop
  | .delta0 φ => evalQF env (fun _ => 0) φ = true
  | .quant pol r body => evalQuant env pol r body

theorem evalQuant_congr (env : ℕ → ℕ → Bool) (pol : Polarity) (r : ℕ) {φ ψ : QF}
    (h : ∀ vars, evalQF env vars φ = evalQF env vars ψ) :
    evalQuant env pol r φ ↔ evalQuant env pol r ψ := by
  induction r generalizing pol φ ψ with
  | zero =>
    cases pol <;> simp only [evalQuant, evalQF_subst0, h]
  | succ r ih =>
    cases pol
    · exact exists_congr fun x => ih .pi fun vars => by simp only [evalQF_subst0, h]
    · exact forall_congr' fun x => ih .sigma fun vars => by simp only [evalQF_subst0, h]

theorem evalQuant_neg (env : ℕ → ℕ → Bool) (pol : Polarity) (r : ℕ) (body : QF) :
    evalQuant env pol.flip r body.neg ↔ ¬ evalQuant env pol r body := by
  induction r generalizing pol body with
  | zero =>
    cases pol <;> simp [evalQuant, Polarity.flip, ← QF.neg_subst0, evalQF_neg]
  | succ r ih =>
    cases pol
    · simp only [evalQuant, Polarity.flip, not_exists]
      exact forall_congr' fun x => by
        rw [← QF.neg_subst0]
        exact ih .pi (body.subst0 x)
    · simp only [evalQuant, Polarity.flip, not_forall]
      exact exists_congr fun x => by
        rw [← QF.neg_subst0]
        exact ih .sigma (body.subst0 x)

theorem evalSentence_delta0_iff (env : ℕ → ℕ → Bool) (φ : QF) :
    evalSentence env (.delta0 φ) ↔ evalQF env (fun _ => 0) φ = true := by rfl

theorem evalSentence_bot (env : ℕ → ℕ → Bool) : ¬ evalSentence env Sentence.bot := by
  intro h; simp [Sentence.bot, evalSentence, evalQF] at h

theorem evalSentence_neg (env : ℕ → ℕ → Bool) (P : Sentence) :
    evalSentence env P.neg ↔ ¬ evalSentence env P := by
  cases P with
  | delta0 φ => simp [Sentence.neg, evalSentence, evalQF_neg]
  | quant pol r body => exact evalQuant_neg env pol r body

/-! ### Finite-Set Move Substitution `P[S]` and Prenex Reduction -/

/-- Substitute the leading quantifier variable by a single `n : ℕ` (`P[n]` in Notation). -/
def Sentence.substLead (n : ℕ) : Sentence → Sentence
  | .delta0 φ => .delta0 φ
  | .quant _ 0 body => .delta0 (body.subst0 n)
  | .quant pol (r + 1) body => .quant pol.flip r (body.subst0 n)

theorem evalSentence_sigma_iff (env : ℕ → ℕ → Bool) (r : ℕ) (body : QF) :
    evalSentence env (.quant .sigma r body) ↔
      ∃ m, evalSentence env ((Sentence.quant .sigma r body).substLead m) := by
  cases r <;> rfl

theorem evalSentence_pi_iff (env : ℕ → ℕ → Bool) (r : ℕ) (body : QF) :
    evalSentence env (.quant .pi r body) ↔
      ∀ m, evalSentence env ((Sentence.quant .pi r body).substLead m) := by
  cases r <;> rfl

/-- Fold a list of formulas with `QF.or` starting from `QF.bot`. -/
def qfDisj : List QF → QF
  | [] => .bot
  | φ :: φs => .or φ (qfDisj φs)

/-- Fold a list of formulas with `QF.and` starting from `QF.top`. -/
def qfConj : List QF → QF
  | [] => .top
  | φ :: φs => .and φ (qfConj φs)

theorem qfDisj_neg (l : List QF) : (qfDisj l).neg = qfConj (l.map QF.neg) := by
  induction l with
  | nil => rfl
  | cons φ φs ih => simp [qfDisj, qfConj, QF.neg, ih]

theorem qfConj_neg (l : List QF) : (qfConj l).neg = qfDisj (l.map QF.neg) := by
  induction l with
  | nil => rfl
  | cons φ φs ih => simp [qfDisj, qfConj, QF.neg, ih]

theorem evalQF_qfDisj (env : ℕ → ℕ → Bool) (vars : ℕ → ℕ) (l : List QF) :
    evalQF env vars (qfDisj l) = true ↔ ∃ φ ∈ l, evalQF env vars φ = true := by
  induction l with
  | nil => simp [qfDisj, evalQF]
  | cons φ φs ih => simp [qfDisj, evalQF, ih]

theorem evalQF_qfConj (env : ℕ → ℕ → Bool) (vars : ℕ → ℕ) (l : List QF) :
    evalQF env vars (qfConj l) = true ↔ ∀ φ ∈ l, evalQF env vars φ = true := by
  induction l with
  | nil => simp [qfConj, evalQF]
  | cons φ φs ih => simp [qfConj, evalQF, ih]

theorem qfDisj_subst0 (n : ℕ) (l : List QF) :
    (qfDisj l).subst0 n = qfDisj (l.map (QF.subst0 n)) := by
  induction l with
  | nil => rfl
  | cons φ φs ih => simp [qfDisj, QF.subst0, ih]

theorem qfConj_subst0 (n : ℕ) (l : List QF) :
    (qfConj l).subst0 n = qfConj (l.map (QF.subst0 n)) := by
  induction l with
  | nil => rfl
  | cons φ φs ih => simp [qfConj, QF.subst0, ih]

private theorem mem_zipIdx_zero_iff {α : Type*} {l : List α} {a : α} {i : ℕ} :
    (a, i) ∈ l.zipIdx ↔ ∃ hi : i < l.length, l[i] = a := by
  rw [List.mem_zipIdx_iff_getElem?]
  constructor
  · intro h
    have hi : i < l.length := by
      by_contra hge
      have hnone : l[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
      simp [hnone] at h
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h
    exact ⟨hi, h⟩
  · rintro ⟨hi, rfl⟩
    exact List.getElem?_eq_getElem hi

/-- Semantic equivalence of tuple-reprojected disjunctions under alternating quantifiers. -/
theorem evalQuant_qfDisj_reproj (env : ℕ → ℕ → Bool) (pol : Polarity) (r : ℕ) (l : List QF) :
    evalQuant env pol r (qfDisj (l.zipIdx.map fun p => p.1.reproj p.2)) ↔
      ∃ φ ∈ l, evalQuant env pol r φ := by
  induction r generalizing pol l with
  | zero =>
    cases pol
    · simp only [evalQuant, qfDisj_subst0, List.map_map, evalQF_qfDisj, List.mem_map]
      constructor
      · rintro ⟨x, _, ⟨⟨φ, i⟩, hmem, rfl⟩, hx⟩
        obtain ⟨hi, rfl⟩ := mem_zipIdx_zero_iff.mp hmem
        simp only [Function.comp_apply] at hx
        rw [evalQF_reproj_subst0, evalQF_reproj] at hx
        refine ⟨l[i], List.getElem_mem hi, unpackNatList i x, ?_⟩
        simpa [unpackNatList_zero] using hx
      · rintro ⟨φ, hmem, y, hy⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        refine ⟨packFin l.length (fun _ => y),
          (l[i].reproj i).subst0 (packFin l.length fun _ => y),
          ⟨(l[i], i), mem_zipIdx_zero_iff.mpr ⟨hi, rfl⟩, rfl⟩, ?_⟩
        rw [evalQF_reproj_subst0, unpackNatList_packFin _ hi, evalQF_reproj]
        simpa [unpackNatList_zero] using hy
    · simp only [evalQuant, qfDisj_subst0, List.map_map, evalQF_qfDisj, List.mem_map]
      constructor
      · intro h
        by_contra hnone
        push Not at hnone
        have hbad : ∀ i : ℕ, ∃ y : ℕ, ∀ (hi : i < l.length),
            evalQF env (fun _ => 0) (l[i].subst0 y) ≠ true := by
          intro i
          by_cases hi : i < l.length
          · obtain ⟨y, hy⟩ := hnone l[i] (List.getElem_mem hi)
            exact ⟨y, fun _ => hy⟩
          · exact ⟨0, fun h' => absurd h' hi⟩
        choose f hf using hbad
        obtain ⟨_, ⟨⟨φ, i⟩, hmem, rfl⟩, hx⟩ := h (packFin l.length f)
        obtain ⟨hi, rfl⟩ := mem_zipIdx_zero_iff.mp hmem
        simp only [Function.comp_apply] at hx
        rw [evalQF_reproj_subst0, unpackNatList_packFin _ hi, evalQF_reproj] at hx
        exact hf i hi (by simpa [unpackNatList_zero] using hx)
      · rintro ⟨φ, hmem, hφ⟩ x
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        refine ⟨(l[i].reproj i).subst0 x,
          ⟨(l[i], i), mem_zipIdx_zero_iff.mpr ⟨hi, rfl⟩, rfl⟩, ?_⟩
        rw [evalQF_reproj_subst0, evalQF_reproj]
        simpa [unpackNatList_zero] using hφ (unpackNatList i x)
  | succ r ih =>
    have hstep : ∀ (x : ℕ) (p : Polarity),
        evalQuant env p r ((qfDisj (l.zipIdx.map fun q => q.1.reproj q.2)).subst0 x) ↔
          evalQuant env p r
            (qfDisj ((l.zipIdx.map fun q => q.1.subst0 (unpackNatList q.2 x)).zipIdx.map
              fun q => q.1.reproj q.2)) := by
      intro x p
      apply evalQuant_congr
      intro vars
      rw [qfDisj_subst0]
      have hlist : ∀ (k : ℕ) (xs : List QF),
          evalQF env vars
            (qfDisj (((xs.zipIdx k).map fun q => q.1.reproj q.2).map (QF.subst0 x))) =
          evalQF env vars
            (qfDisj ((((xs.zipIdx k).map fun q =>
              q.1.subst0 (unpackNatList q.2 x)).zipIdx k).map fun q => q.1.reproj q.2)) := by
        intro k xs
        induction xs generalizing k with
        | nil => rfl
        | cons a as iha =>
          simp only [List.zipIdx_cons, List.map_cons, qfDisj, evalQF, evalQF_reproj_subst0]
          rw [iha (k + 1)]
      exact hlist 0 l
    cases pol
    · simp only [evalQuant]
      constructor
      · rintro ⟨x, hx⟩
        rw [hstep x .pi, ih .pi] at hx
        obtain ⟨ψ, hψ, hval⟩ := hx
        rw [List.mem_map] at hψ
        obtain ⟨⟨φ, i⟩, hmem, rfl⟩ := hψ
        obtain ⟨hi, rfl⟩ := mem_zipIdx_zero_iff.mp hmem
        exact ⟨l[i], List.getElem_mem hi, unpackNatList i x, hval⟩
      · rintro ⟨φ, hmem, y, hy⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        refine ⟨packFin l.length (fun _ => y), ?_⟩
        rw [hstep _ .pi, ih .pi]
        refine ⟨l[i].subst0 (unpackNatList i (packFin l.length fun _ => y)), ?_, ?_⟩
        · exact List.mem_map.mpr ⟨(l[i], i), mem_zipIdx_zero_iff.mpr ⟨hi, rfl⟩, rfl⟩
        · rwa [unpackNatList_packFin _ hi]
    · simp only [evalQuant]
      constructor
      · intro h
        by_contra hnone
        push Not at hnone
        have hbad : ∀ i : ℕ, ∃ y : ℕ, ∀ (hi : i < l.length),
            ¬ evalQuant env .sigma r (l[i].subst0 y) := by
          intro i
          by_cases hi : i < l.length
          · obtain ⟨y, hy⟩ := hnone l[i] (List.getElem_mem hi)
            exact ⟨y, fun _ => hy⟩
          · exact ⟨0, fun h' => absurd h' hi⟩
        choose f hf using hbad
        have hx := h (packFin l.length f)
        rw [hstep _ .sigma, ih .sigma] at hx
        obtain ⟨ψ, hψ, hval⟩ := hx
        rw [List.mem_map] at hψ
        obtain ⟨⟨φ, i⟩, hmem, rfl⟩ := hψ
        obtain ⟨hi, rfl⟩ := mem_zipIdx_zero_iff.mp hmem
        rw [unpackNatList_packFin _ hi] at hval
        exact hf i hi hval
      · rintro ⟨φ, hmem, hφ⟩ x
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        rw [hstep x .sigma, ih .sigma]
        refine ⟨l[i].subst0 (unpackNatList i x), ?_, hφ (unpackNatList i x)⟩
        exact List.mem_map.mpr ⟨(l[i], i), mem_zipIdx_zero_iff.mpr ⟨hi, rfl⟩, rfl⟩

/-- Semantic equivalence of tuple-reprojected conjunctions under alternating quantifiers. -/
theorem evalQuant_qfConj_reproj (env : ℕ → ℕ → Bool) (pol : Polarity) (r : ℕ) (l : List QF) :
    evalQuant env pol r (qfConj (l.zipIdx.map fun p => p.1.reproj p.2)) ↔
      ∀ φ ∈ l, evalQuant env pol r φ := by
  have hneg := evalQuant_neg env pol.flip r
    (qfDisj ((l.map QF.neg).zipIdx.map fun p => p.1.reproj p.2))
  rw [Polarity.flip_flip, qfDisj_neg] at hneg
  have hmap : ((l.map QF.neg).zipIdx.map fun p => p.1.reproj p.2).map QF.neg =
      l.zipIdx.map fun p => p.1.reproj p.2 := by
    have haux : ∀ (k : ℕ) (xs : List QF),
        (((xs.map QF.neg).zipIdx k).map fun p => p.1.reproj p.2).map QF.neg =
        (xs.zipIdx k).map fun p => p.1.reproj p.2 := by
      intro k xs
      induction xs generalizing k with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons, List.zipIdx_cons, QF.neg_reproj, QF.neg_neg]
        congr 1
        exact ih (k + 1)
    exact haux 0 l
  rw [hmap] at hneg
  rw [hneg, evalQuant_qfDisj_reproj]
  simp only [List.mem_map, not_exists, not_and]
  constructor
  · intro h φ hφ
    have := h φ.neg ⟨φ, hφ, rfl⟩
    rwa [evalQuant_neg, not_not] at this
  · intro h ψ ⟨φ, hφ, hψ⟩
    subst hψ
    rw [evalQuant_neg, not_not]
    exact h φ hφ

/-- Finite-set move substitution `P[S]` (Notation, line 417; `def:vfgame`), reducing
`⋁_{n ∈ S} P[n]` (for `P ∈ Σ`) or `⋀_{n ∈ S} P[n]` (for `P ∈ Π`) to strictly alternating
prenex normal form. -/
def Sentence.play (P : Sentence) (S : Finset ℕ) : Sentence :=
  let ns := S.sort (· ≤ ·)
  match P with
  | .delta0 φ => .delta0 φ
  | .quant .sigma 0 body => .delta0 (qfDisj (ns.map fun n => body.subst0 n))
  | .quant .pi 0 body => .delta0 (qfConj (ns.map fun n => body.subst0 n))
  | .quant .sigma (r + 1) body =>
      .quant .pi r (qfDisj (ns.zipIdx.map fun p => (body.subst0 p.1).reproj p.2))
  | .quant .pi (r + 1) body =>
      .quant .sigma r (qfConj (ns.zipIdx.map fun p => (body.subst0 p.1).reproj p.2))

/-- Move application allowing pass `none` (`0̄` in Notation, line 417). -/
def Sentence.playMove (P : Sentence) : Option (Finset ℕ) → Sentence
  | none => P
  | some S => P.play S

/-- Exact syntactic De Morgan duality `(P[S]).neg = (P.neg)[S]`. -/
theorem Sentence.neg_play (P : Sentence) (S : Finset ℕ) :
    (P.play S).neg = P.neg.play S := by
  cases P with
  | delta0 φ => rfl
  | quant pol r body =>
    cases pol <;> cases r
    · simp only [Sentence.play, Sentence.neg, Polarity.flip, qfDisj_neg, List.map_map]
      congr 2
      apply List.map_congr_left
      intro n _
      exact QF.neg_subst0 n body
    · simp only [Sentence.play, Sentence.neg, Polarity.flip, qfDisj_neg, List.map_map]
      congr 2
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply]
      rw [QF.neg_reproj, QF.neg_subst0]
    · simp only [Sentence.play, Sentence.neg, Polarity.flip, qfConj_neg, List.map_map]
      congr 2
      apply List.map_congr_left
      intro n _
      exact QF.neg_subst0 n body
    · simp only [Sentence.play, Sentence.neg, Polarity.flip, qfConj_neg, List.map_map]
      congr 2
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply]
      rw [QF.neg_reproj, QF.neg_subst0]

theorem Sentence.neg_playMove (P : Sentence) (m : Option (Finset ℕ)) :
    (P.playMove m).neg = P.neg.playMove m := by
  cases m with
  | none => rfl
  | some S => exact Sentence.neg_play P S

/-- Every move on a non-`Δ₀` sentence strictly reduces its quantifier alternation rank. -/
theorem Sentence.rank_play_lt {P : Sentence} (h : ¬ P.IsDelta0) (S : Finset ℕ) :
    (P.play S).rank < P.rank := by
  cases P with
  | delta0 _ => exact absurd trivial h
  | quant pol r body =>
    cases pol <;> cases r <;> simp [Sentence.play, Sentence.rank]

/-- Exact semantics of `P[S]` for `P ∈ Σ`: `P[S]` holds iff `P[n]` holds for some `n ∈ S`. -/
theorem evalSentence_play_sigma (env : ℕ → ℕ → Bool) (r : ℕ) (body : QF) (S : Finset ℕ) :
    evalSentence env ((Sentence.quant .sigma r body).play S) ↔
      ∃ n ∈ S, evalSentence env ((Sentence.quant .sigma r body).substLead n) := by
  cases r with
  | zero =>
    simp only [Sentence.play, evalSentence, evalQF_qfDisj, List.mem_map, Finset.mem_sort,
      Sentence.substLead]
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, h⟩
      exact ⟨n, hn, h⟩
    · rintro ⟨n, hn, h⟩
      exact ⟨body.subst0 n, ⟨n, hn, rfl⟩, h⟩
  | succ r =>
    simp only [Sentence.play, evalSentence, Sentence.substLead, Polarity.flip]
    have hmap : ((S.sort (· ≤ ·)).zipIdx.map fun p => (body.subst0 p.1).reproj p.2) =
        (((S.sort (· ≤ ·)).map fun n => body.subst0 n).zipIdx.map fun p => p.1.reproj p.2) := by
      have haux : ∀ (k : ℕ) (xs : List ℕ),
          ((xs.zipIdx k).map fun p => (body.subst0 p.1).reproj p.2) =
          (((xs.map fun n => body.subst0 n).zipIdx k).map fun p => p.1.reproj p.2) := by
        intro k xs
        induction xs generalizing k with
        | nil => rfl
        | cons a as ih => simp [List.zipIdx_cons, ih (k + 1)]
      exact haux 0 _
    rw [hmap, evalQuant_qfDisj_reproj]
    simp only [List.mem_map, Finset.mem_sort]
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, h⟩
      exact ⟨n, hn, h⟩
    · rintro ⟨n, hn, h⟩
      exact ⟨body.subst0 n, ⟨n, hn, rfl⟩, h⟩

/-- Exact semantics of `P[S]` for `P ∈ Π`: `P[S]` holds iff `P[n]` holds for all `n ∈ S`. -/
theorem evalSentence_play_pi (env : ℕ → ℕ → Bool) (r : ℕ) (body : QF) (S : Finset ℕ) :
    evalSentence env ((Sentence.quant .pi r body).play S) ↔
      ∀ n ∈ S, evalSentence env ((Sentence.quant .pi r body).substLead n) := by
  have hneg := evalSentence_neg env ((Sentence.quant .sigma r body.neg).play S)
  rw [Sentence.neg_play] at hneg
  simp only [Sentence.neg, Polarity.flip, QF.neg_neg] at hneg
  rw [hneg, evalSentence_play_sigma]
  push Not
  refine forall_congr' fun n => imp_congr_right fun _ => ?_
  have hsubst : ((Sentence.quant .sigma r body.neg).substLead n).neg =
      (Sentence.quant .pi r body).substLead n := by
    cases r <;> simp [Sentence.substLead, Sentence.neg, Polarity.flip, QF.neg_subst0]
  rw [← hsubst, evalSentence_neg]

/-! ### Explicit Computable Bijections (`Denumerable` / `Primcodable` for `Sentence`) -/

/-- Bijective Gödel numbering `MatrixTerm → ℕ`. -/
def encodeMatrixTerm : MatrixTerm → ℕ
  | .var i => 5 * i
  | .const n => 5 * n + 1
  | .unpair1 t => 5 * encodeMatrixTerm t + 2
  | .unpair2 t => 5 * encodeMatrixTerm t + 3
  | .pair t₁ t₂ => 5 * Nat.pair (encodeMatrixTerm t₁) (encodeMatrixTerm t₂) + 4

/-- Inverse of `encodeMatrixTerm`. -/
def decodeMatrixTerm (n : ℕ) : MatrixTerm :=
  if h0 : n % 5 = 0 then .var (n / 5)
  else if h1 : n % 5 = 1 then .const (n / 5)
  else if h2 : n % 5 = 2 then .unpair1 (decodeMatrixTerm (n / 5))
  else if h3 : n % 5 = 3 then .unpair2 (decodeMatrixTerm (n / 5))
  else .pair (decodeMatrixTerm (n / 5).unpair.1) (decodeMatrixTerm (n / 5).unpair.2)
termination_by n
decreasing_by
  all_goals
    have hq : n / 5 < n := by omega
  · exact hq
  · exact hq
  · exact lt_of_le_of_lt (Nat.unpair_left_le _) hq
  · exact lt_of_le_of_lt (Nat.unpair_right_le _) hq

theorem decodeMatrixTerm_encode (t : MatrixTerm) : decodeMatrixTerm (encodeMatrixTerm t) = t := by
  induction t with
  | var i =>
    rw [decodeMatrixTerm]
    simp [encodeMatrixTerm]
  | const n =>
    rw [decodeMatrixTerm]
    have hmod : (5 * n + 1) % 5 = 1 := by omega
    have hdiv : (5 * n + 1) / 5 = n := by omega
    simp [encodeMatrixTerm, hmod, hdiv]
  | unpair1 t ih =>
    rw [decodeMatrixTerm]
    have hmod : (5 * encodeMatrixTerm t + 2) % 5 = 2 := by omega
    have hdiv : (5 * encodeMatrixTerm t + 2) / 5 = encodeMatrixTerm t := by omega
    simp [encodeMatrixTerm, hmod, hdiv, ih]
  | unpair2 t ih =>
    rw [decodeMatrixTerm]
    have hmod : (5 * encodeMatrixTerm t + 3) % 5 = 3 := by omega
    have hdiv : (5 * encodeMatrixTerm t + 3) / 5 = encodeMatrixTerm t := by omega
    simp [encodeMatrixTerm, hmod, hdiv, ih]
  | pair t₁ t₂ ih₁ ih₂ =>
    rw [decodeMatrixTerm]
    have hmod : (5 * Nat.pair (encodeMatrixTerm t₁) (encodeMatrixTerm t₂) + 4) % 5 = 4 := by omega
    have hdiv : (5 * Nat.pair (encodeMatrixTerm t₁) (encodeMatrixTerm t₂) + 4) / 5 =
        Nat.pair (encodeMatrixTerm t₁) (encodeMatrixTerm t₂) := by omega
    simp [encodeMatrixTerm, hmod, hdiv, ih₁, ih₂]

theorem encodeMatrixTerm_decode (n : ℕ) : encodeMatrixTerm (decodeMatrixTerm n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [decodeMatrixTerm]
    by_cases h0 : n % 5 = 0
    · simp only [h0, ↓reduceDIte, encodeMatrixTerm]; omega
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : n % 5 = 1
      · simp only [h1, ↓reduceDIte, encodeMatrixTerm]; omega
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : n % 5 = 2
        · have hq : n / 5 < n := by omega
          simp only [h2, ↓reduceDIte, encodeMatrixTerm, ih _ hq]; omega
        · simp only [h2, ↓reduceDIte]
          by_cases h3 : n % 5 = 3
          · have hq : n / 5 < n := by omega
            simp only [h3, ↓reduceDIte, encodeMatrixTerm, ih _ hq]; omega
          · simp only [h3, ↓reduceDIte]
            have hq : n / 5 < n := by omega
            have ha : (n / 5).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hq
            have hb : (n / 5).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hq
            simp only [encodeMatrixTerm, ih _ ha, ih _ hb, Nat.pair_unpair]
            omega

instance : Denumerable MatrixTerm where
  encode := encodeMatrixTerm
  decode := fun n => some (decodeMatrixTerm n)
  encodek := fun t => by simp [decodeMatrixTerm_encode]
  decode_inv := fun n => ⟨decodeMatrixTerm n, rfl, encodeMatrixTerm_decode n⟩

/-- Bijective Gödel numbering `QF → ℕ`. -/
def encodeQF : QF → ℕ
  | .top => 0
  | .bot => 1
  | .atom id t => 4 * Nat.pair id (encodeMatrixTerm t) + 2
  | .negAtom id t => 4 * Nat.pair id (encodeMatrixTerm t) + 3
  | .and φ ψ => 4 * Nat.pair (encodeQF φ) (encodeQF ψ) + 4
  | .or φ ψ => 4 * Nat.pair (encodeQF φ) (encodeQF ψ) + 5

/-- Inverse of `encodeQF`. -/
def decodeQF (n : ℕ) : QF :=
  if h0 : n = 0 then .top
  else if h1 : n = 1 then .bot
  else if r0 : (n - 2) % 4 = 0 then
    .atom ((n - 2) / 4).unpair.1 (decodeMatrixTerm ((n - 2) / 4).unpair.2)
  else if r1 : (n - 2) % 4 = 1 then
    .negAtom ((n - 2) / 4).unpair.1 (decodeMatrixTerm ((n - 2) / 4).unpair.2)
  else if r2 : (n - 2) % 4 = 2 then
    .and (decodeQF ((n - 2) / 4).unpair.1) (decodeQF ((n - 2) / 4).unpair.2)
  else
    .or (decodeQF ((n - 2) / 4).unpair.1) (decodeQF ((n - 2) / 4).unpair.2)
termination_by n
decreasing_by
  all_goals
    have hq : (n - 2) / 4 < n := by omega
  · exact lt_of_le_of_lt (Nat.unpair_left_le _) hq
  · exact lt_of_le_of_lt (Nat.unpair_right_le _) hq
  · exact lt_of_le_of_lt (Nat.unpair_left_le _) hq
  · exact lt_of_le_of_lt (Nat.unpair_right_le _) hq

theorem decodeQF_encode (φ : QF) : decodeQF (encodeQF φ) = φ := by
  induction φ with
  | top => rw [decodeQF]; rfl
  | bot => rw [decodeQF]; rfl
  | atom id t =>
    rw [decodeQF]
    have h0 : 4 * Nat.pair id (encodeMatrixTerm t) + 2 ≠ 0 := by omega
    have h1 : 4 * Nat.pair id (encodeMatrixTerm t) + 2 ≠ 1 := by omega
    have hmod : (4 * Nat.pair id (encodeMatrixTerm t) + 2 - 2) % 4 = 0 := by omega
    have hdiv : (4 * Nat.pair id (encodeMatrixTerm t) + 2 - 2) / 4 =
        Nat.pair id (encodeMatrixTerm t) := by omega
    simp only [encodeQF, h0, h1, hmod, hdiv, ↓reduceDIte, Nat.unpair_pair,
      decodeMatrixTerm_encode]
  | negAtom id t =>
    rw [decodeQF]
    have h0 : 4 * Nat.pair id (encodeMatrixTerm t) + 3 ≠ 0 := by omega
    have h1 : 4 * Nat.pair id (encodeMatrixTerm t) + 3 ≠ 1 := by omega
    have hmod : (4 * Nat.pair id (encodeMatrixTerm t) + 3 - 2) % 4 = 1 := by omega
    have hdiv : (4 * Nat.pair id (encodeMatrixTerm t) + 3 - 2) / 4 =
        Nat.pair id (encodeMatrixTerm t) := by omega
    simp only [encodeQF, h0, h1, hmod, hdiv, ↓reduceDIte, Nat.unpair_pair,
      decodeMatrixTerm_encode]
    rfl
  | and φ ψ ih₁ ih₂ =>
    rw [decodeQF]
    have h0 : 4 * Nat.pair (encodeQF φ) (encodeQF ψ) + 4 ≠ 0 := by omega
    have h1 : 4 * Nat.pair (encodeQF φ) (encodeQF ψ) + 4 ≠ 1 := by omega
    have hmod : (4 * Nat.pair (encodeQF φ) (encodeQF ψ) + 4 - 2) % 4 = 2 := by omega
    have hdiv : (4 * Nat.pair (encodeQF φ) (encodeQF ψ) + 4 - 2) / 4 =
        Nat.pair (encodeQF φ) (encodeQF ψ) := by omega
    simp only [encodeQF, h0, h1, hmod, hdiv, ↓reduceDIte, Nat.unpair_pair, ih₁, ih₂]
    rfl
  | or φ ψ ih₁ ih₂ =>
    rw [decodeQF]
    have h0 : 4 * Nat.pair (encodeQF φ) (encodeQF ψ) + 5 ≠ 0 := by omega
    have h1 : 4 * Nat.pair (encodeQF φ) (encodeQF ψ) + 5 ≠ 1 := by omega
    have hm0 : (4 * Nat.pair (encodeQF φ) (encodeQF ψ) + 5 - 2) % 4 ≠ 0 := by omega
    have hm1 : (4 * Nat.pair (encodeQF φ) (encodeQF ψ) + 5 - 2) % 4 ≠ 1 := by omega
    have hm2 : (4 * Nat.pair (encodeQF φ) (encodeQF ψ) + 5 - 2) % 4 ≠ 2 := by omega
    have hdiv : (4 * Nat.pair (encodeQF φ) (encodeQF ψ) + 5 - 2) / 4 =
        Nat.pair (encodeQF φ) (encodeQF ψ) := by omega
    simp only [encodeQF, h0, h1, hm0, hm1, hm2, hdiv, ↓reduceDIte, Nat.unpair_pair, ih₁, ih₂]

theorem encodeQF_decode (n : ℕ) : encodeQF (decodeQF n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [decodeQF]
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceDIte, encodeQF]
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : n = 1
      · simp only [h1, ↓reduceDIte, encodeQF]
      · simp only [h1, ↓reduceDIte]
        by_cases r0 : (n - 2) % 4 = 0
        · simp only [r0, ↓reduceDIte, encodeQF, encodeMatrixTerm_decode, Nat.pair_unpair]; omega
        · simp only [r0, ↓reduceDIte]
          by_cases r1 : (n - 2) % 4 = 1
          · simp only [r1, ↓reduceDIte, encodeQF, encodeMatrixTerm_decode, Nat.pair_unpair]; omega
          · simp only [r1, ↓reduceDIte]
            by_cases r2 : (n - 2) % 4 = 2
            · have hq : (n - 2) / 4 < n := by omega
              have ha : ((n - 2) / 4).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hq
              have hb : ((n - 2) / 4).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hq
              simp only [r2, ↓reduceDIte, encodeQF, ih _ ha, ih _ hb, Nat.pair_unpair]; omega
            · simp only [r2, ↓reduceDIte]
              have hq : (n - 2) / 4 < n := by omega
              have ha : ((n - 2) / 4).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hq
              have hb : ((n - 2) / 4).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hq
              simp only [encodeQF, ih _ ha, ih _ hb, Nat.pair_unpair]; omega

instance : Denumerable QF where
  encode := encodeQF
  decode := fun n => some (decodeQF n)
  encodek := fun φ => by simp [decodeQF_encode]
  decode_inv := fun n => ⟨decodeQF n, rfl, encodeQF_decode n⟩

/-- Bijective Gödel numbering `Sentence → ℕ`. -/
def encodeSentence : Sentence → ℕ
  | .delta0 φ => 3 * encodeQF φ
  | .quant .sigma r body => 3 * Nat.pair r (encodeQF body) + 1
  | .quant .pi r body => 3 * Nat.pair r (encodeQF body) + 2

/-- Inverse of `encodeSentence`. -/
def decodeSentence (n : ℕ) : Sentence :=
  if n % 3 = 0 then .delta0 (decodeQF (n / 3))
  else if n % 3 = 1 then .quant .sigma (n / 3).unpair.1 (decodeQF (n / 3).unpair.2)
  else .quant .pi (n / 3).unpair.1 (decodeQF (n / 3).unpair.2)

theorem decodeSentence_encode (P : Sentence) : decodeSentence (encodeSentence P) = P := by
  cases P with
  | delta0 φ =>
    simp [encodeSentence, decodeSentence, decodeQF_encode]
  | quant pol r body =>
    cases pol
    · have hmod : (3 * Nat.pair r (encodeQF body) + 1) % 3 = 1 := by omega
      have hdiv : (3 * Nat.pair r (encodeQF body) + 1) / 3 = Nat.pair r (encodeQF body) := by omega
      simp [encodeSentence, decodeSentence, hmod, hdiv, decodeQF_encode]
    · have hmod : (3 * Nat.pair r (encodeQF body) + 2) % 3 = 2 := by omega
      have hdiv : (3 * Nat.pair r (encodeQF body) + 2) / 3 = Nat.pair r (encodeQF body) := by omega
      simp [encodeSentence, decodeSentence, hmod, hdiv, decodeQF_encode]

theorem encodeSentence_decode (n : ℕ) : encodeSentence (decodeSentence n) = n := by
  unfold decodeSentence
  by_cases h0 : n % 3 = 0
  · simp only [h0, ↓reduceIte, encodeSentence, encodeQF_decode]; omega
  · simp only [h0, ↓reduceIte]
    by_cases h1 : n % 3 = 1
    · simp only [h1, ↓reduceIte, encodeSentence, encodeQF_decode, Nat.pair_unpair]; omega
    · simp only [h1, ↓reduceIte, encodeSentence, encodeQF_decode, Nat.pair_unpair]; omega

instance : Denumerable Sentence where
  encode := encodeSentence
  decode := fun n => some (decodeSentence n)
  encodek := fun P => by simp [decodeSentence_encode]
  decode_inv := fun n => ⟨decodeSentence n, rfl, encodeSentence_decode n⟩

/-! ### Full Representability of `Σ⁰ₙ` and `Π⁰ₙ` in `Sentence` and Lemma 1.1 on `Sentence` -/

/-- Canonical primitive-recursive arithmetic environment evaluating `atom c arg` as
`(Nat.Partrec.Code.evaln arg.unpair.1 (ofNat Code c) arg.unpair.2).isSome`. -/
def arithEnv (c arg : ℕ) : Bool :=
  (Nat.Partrec.Code.evaln arg.unpair.1 (Denumerable.ofNat Nat.Partrec.Code c) arg.unpair.2).isSome

/-- Left-nested pairing of `base` with `var idx, var (idx + 1), ..., var (idx + k - 1)`. -/
def buildArgFrom (base : MatrixTerm) : ℕ → ℕ → MatrixTerm
  | _, 0 => base
  | idx, k + 1 => buildArgFrom (.pair base (.var idx)) (idx + 1) k

private theorem buildArgFrom_subst0 (base : MatrixTerm) (idx k n : ℕ) :
    (buildArgFrom base (idx + 1) k).subst0 n = buildArgFrom (base.subst0 n) idx k := by
  induction k generalizing base idx with
  | zero => rfl
  | succ k ih =>
    simp only [buildArgFrom]
    rw [ih (.pair base (.var (idx + 1))) (idx + 1)]
    rfl

private theorem evalMatrixTerm_buildArgFrom_congr {t₁ t₂ : MatrixTerm}
    (h : ∀ vars, evalMatrixTerm vars t₁ = evalMatrixTerm vars t₂) (idx k : ℕ) (vars : ℕ → ℕ) :
    evalMatrixTerm vars (buildArgFrom t₁ idx k) = evalMatrixTerm vars (buildArgFrom t₂ idx k) := by
  induction k generalizing t₁ t₂ idx with
  | zero => exact h vars
  | succ k ih =>
    simp only [buildArgFrom]
    exact ih (fun v => by simp [evalMatrixTerm, h v]) (idx + 1)

/-- `QF` matrix encoding `arithEnv c (pair (var r) (buildArgFrom base 0 r))` with sign `pos`. -/
def arithMatrixFrom (c : ℕ) (base : MatrixTerm) (r : ℕ) (pos : Bool) : QF :=
  let t := MatrixTerm.pair (.var r) (buildArgFrom base 0 r)
  if pos then .atom c t else .negAtom c t

private theorem evalQF_arithMatrixFrom_subst0 (c : ℕ) (z n r : ℕ) (pos : Bool) (vars : ℕ → ℕ) :
    evalQF arithEnv vars ((arithMatrixFrom c (.const z) (r + 1) pos).subst0 n) =
      evalQF arithEnv vars (arithMatrixFrom c (.const (Nat.pair z n)) r pos) := by
  have hterm : evalMatrixTerm vars ((MatrixTerm.pair (.var (r + 1))
      (buildArgFrom (.const z) 0 (r + 1))).subst0 n) =
      evalMatrixTerm vars (MatrixTerm.pair (.var r)
        (buildArgFrom (.const (Nat.pair z n)) 0 r)) := by
    simp only [MatrixTerm.subst0, buildArgFrom, evalMatrixTerm]
    congr 1
    rw [buildArgFrom_subst0]
    exact evalMatrixTerm_buildArgFrom_congr (fun v => by simp [MatrixTerm.subst0, evalMatrixTerm])
      0 r vars
  cases pos <;>
    simp only [arithMatrixFrom, Bool.false_eq_true, ↓reduceIte, QF.subst0, evalQF, hterm]

private theorem primrec_encode_buildArgFrom {f : ℕ → MatrixTerm}
    (hf : Primrec fun x => encodeMatrixTerm (f x)) (idx k : ℕ) :
    Primrec fun x => encodeMatrixTerm (buildArgFrom (f x) idx k) := by
  induction k generalizing f idx with
  | zero => exact hf
  | succ k ih =>
    have hf' : Primrec fun x => encodeMatrixTerm (.pair (f x) (.var idx)) :=
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 5)
          (Primrec₂.natPair.comp hf (Primrec.const (encodeMatrixTerm (.var idx)))))
        (Primrec.const 4)).of_eq fun _ => rfl
    exact ih hf' (idx + 1)

private theorem primrec_arithSentence (pol : Polarity) (c r : ℕ) (pos : Bool) :
    Primrec fun x : ℕ => Sentence.quant pol r (arithMatrixFrom c (.const x) r pos) := by
  have hconst : Primrec fun x : ℕ => encodeMatrixTerm (.const x) :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id)
      (Primrec.const 1)).of_eq fun _ => rfl
  have harg := primrec_encode_buildArgFrom hconst 0 r
  have hpair : Primrec fun x : ℕ =>
      encodeMatrixTerm (MatrixTerm.pair (.var r) (buildArgFrom (.const x) 0 r)) :=
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.const (encodeMatrixTerm (.var r))) harg))
      (Primrec.const 4)).of_eq fun _ => rfl
  have hqf : Primrec fun x : ℕ => encodeQF (arithMatrixFrom c (.const x) r pos) := by
    cases pos
    · exact (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 4) (Primrec₂.natPair.comp (Primrec.const c) hpair))
        (Primrec.const 3)).of_eq fun _ => rfl
    · exact (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 4) (Primrec₂.natPair.comp (Primrec.const c) hpair))
        (Primrec.const 2)).of_eq fun _ => rfl
  have hs : Primrec fun x : ℕ =>
      encodeSentence (Sentence.quant pol r (arithMatrixFrom c (.const x) r pos)) := by
    cases pol
    · exact (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 3) (Primrec₂.natPair.comp (Primrec.const r) hqf))
        (Primrec.const 1)).of_eq fun _ => rfl
    · exact (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 3) (Primrec₂.natPair.comp (Primrec.const r) hqf))
        (Primrec.const 2)).of_eq fun _ => rfl
  exact Primrec.encode_iff.mp hs

private theorem exists_arithMatrix_rep :
    ∀ (m : ℕ) (pol : Polarity) (p : ℕ → Prop),
      (pol = .sigma → IsSigma (∅ : Set ℕ) (m + 1) p) →
      (pol = .pi → IsPi (∅ : Set ℕ) (m + 1) p) →
      ∃ (c : ℕ) (pos : Bool),
        ∀ x : ℕ, evalQuant arithEnv pol m (arithMatrixFrom c (.const x) m pos) ↔ p x := by
  intro m
  induction m with
  | zero =>
    intro pol p hS hP
    cases pol
    · have hre : REPred p := isSigma_one_empty_iff_rePred.mp (hS rfl)
      have hf : Partrec (fun x : ℕ =>
          (Part.assert (p x) fun _ => Part.some ()).bind fun _ => Part.some (0 : ℕ)) :=
        hre.bind ((Computable.const (0 : ℕ)).partrec.comp Computable.snd)
      obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf)
      refine ⟨Encodable.encode c, true, fun x => ?_⟩
      simp only [evalQuant, arithMatrixFrom, ↓reduceIte, QF.subst0, MatrixTerm.subst0,
        buildArgFrom, evalQF, evalMatrixTerm, arithEnv, Denumerable.ofNat_encode, Nat.unpair_pair]
      constructor
      · rintro ⟨k, hk⟩
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hk
        have hmem : y ∈ c.eval x := Nat.Partrec.Code.evaln_sound hy
        rw [hc] at hmem
        exact (by simpa using hmem : p x ∧ y = 0).1
      · intro hx
        have hmem : (0 : ℕ) ∈ c.eval x := by rw [hc]; simp [hx]
        obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
        exact ⟨k, Option.isSome_iff_exists.mpr ⟨0, hk⟩⟩
    · have hre : REPred (fun x => ¬ p x) :=
        isSigma_one_empty_iff_rePred.mp (isSigma_not_iff.mpr (hP rfl))
      have hf : Partrec (fun x : ℕ =>
          (Part.assert (¬ p x) fun _ => Part.some ()).bind fun _ => Part.some (0 : ℕ)) :=
        hre.bind ((Computable.const (0 : ℕ)).partrec.comp Computable.snd)
      obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf)
      refine ⟨Encodable.encode c, false, fun x => ?_⟩
      simp only [evalQuant, arithMatrixFrom, Bool.false_eq_true, ↓reduceIte, QF.subst0,
        MatrixTerm.subst0, buildArgFrom, evalQF, evalMatrixTerm, arithEnv,
        Denumerable.ofNat_encode, Nat.unpair_pair, Bool.not_eq_true', Option.isSome_eq_false_iff]
      constructor
      · intro hall
        by_contra hnp
        have hmem : (0 : ℕ) ∈ c.eval x := by rw [hc]; simp [hnp]
        obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
        have hnone : Nat.Partrec.Code.evaln k c x = none := Option.isNone_iff_eq_none.mp (hall k)
        rw [hnone] at hk
        cases hk
      · intro hx k
        cases hval : Nat.Partrec.Code.evaln k c x with
        | none => rfl
        | some y =>
          have hmem : y ∈ c.eval x := Nat.Partrec.Code.evaln_sound hval
          rw [hc] at hmem
          have hnp : ¬ p x := (by simpa using hmem : ¬ p x ∧ y = 0).1
          exact absurd hx hnp
  | succ m ih =>
    intro pol p hS hP
    cases pol
    · obtain ⟨q, hqPi, heq⟩ := isSigma_succ_iff.mp (hS rfl)
      have hq' : IsPi (∅ : Set ℕ) (m + 1) (fun z : ℕ => q z.unpair) :=
        hqPi.preimage Primrec.unpair.to_comp.computableIn
      obtain ⟨c, pos, hc⟩ := ih .pi (fun z : ℕ => q z.unpair) (fun h => by cases h) (fun _ => hq')
      refine ⟨c, pos, fun x => ?_⟩
      rw [heq x]
      simp only [evalQuant]
      refine exists_congr fun y => ?_
      rw [evalQuant_congr arithEnv .pi m (evalQF_arithMatrixFrom_subst0 c x y m pos)]
      simpa [Nat.unpair_pair] using hc (Nat.pair x y)
    · obtain ⟨q, hqSig, heq⟩ := isPi_succ_iff.mp (hP rfl)
      have hq' : IsSigma (∅ : Set ℕ) (m + 1) (fun z : ℕ => q z.unpair) :=
        hqSig.preimage Primrec.unpair.to_comp.computableIn
      obtain ⟨c, pos, hc⟩ :=
        ih .sigma (fun z : ℕ => q z.unpair) (fun _ => hq') (fun h => by cases h)
      refine ⟨c, pos, fun x => ?_⟩
      rw [heq x]
      simp only [evalQuant]
      refine forall_congr' fun y => ?_
      rw [evalQuant_congr arithEnv .sigma m (evalQF_arithMatrixFrom_subst0 c x y m pos)]
      simpa [Nat.unpair_pair] using hc (Nat.pair x y)

/-- Every `Σ⁰_{n+1}` predicate on `ℕ` is computably represented by a `Σ_{n+1}` sentence in
`(Sentence, evalSentence arithEnv)`. -/
theorem includesSigma_sentence (n : ℕ) :
    IncludesSigma (n + 1) (evalSentence arithEnv) := by
  rw [includesSigma_iff]
  intro q hq
  obtain ⟨c, pos, hc⟩ := exists_arithMatrix_rep n .sigma q (fun _ => hq) (fun h => by cases h)
  exact ⟨fun x => Sentence.quant .sigma n (arithMatrixFrom c (.const x) n pos),
    (primrec_arithSentence .sigma c n pos).to_comp, hc⟩

/-- Every `Π⁰_{n+1}` predicate on `ℕ` is computably represented by a `Π_{n+1}` sentence in
`(Sentence, evalSentence arithEnv)`. -/
theorem includesPi_sentence (n : ℕ) :
    IncludesPi (n + 1) (evalSentence arithEnv) := by
  rw [includesPi_iff]
  intro q hq
  obtain ⟨c, pos, hc⟩ := exists_arithMatrix_rep n .pi q (fun h => by cases h) (fun _ => hq)
  exact ⟨fun x => Sentence.quant .pi n (arithMatrixFrom c (.const x) n pos),
    (primrec_arithSentence .pi c n pos).to_comp, hc⟩

/-- **Lemma 1.1 instantiated on `Sentence` (`lem:nogo`, asset mechanism)**:
No computable asset mechanism exists for the prenex arithmetic language `(Sentence, arithEnv)`. -/
theorem no_assetMechanism_sentence :
    ¬ ∃ v : ℕ × Sentence → ℝ, IsAssetMechanism (evalSentence arithEnv) v :=
  no_assetMechanism (Or.inl (includesSigma_sentence 3))

/-- **Lemma 1.1 instantiated on `Sentence` (`lem:nogo`, scoring-rule mechanism)**:
No computable scoring-rule mechanism exists for the prenex arithmetic language
`(Sentence, arithEnv)`. -/
theorem no_scoringRuleMechanism_sentence :
    ¬ ∃ s : ℕ × Sentence → ℚ → ℝ, IsScoringRuleMechanism (evalSentence arithEnv) s :=
  no_scoringRuleMechanism (Or.inl (includesSigma_sentence 3))

/-! ### VF Game (`def:vfgame`) and Constructive Truth (`def:constructive`) -/

/-- A strategy `α : Sentence →. Finset ℕ` is partial computable (`α ∈ 𝒜̆ := Prop →_c finset ℕ`,
`def:constructive`) if its composition with `Finset.equivBitIndices.symm` is `Partrec`. -/
def IsPartrecStrategy (α : Sentence →. Finset ℕ) : Prop :=
  Partrec (fun P : Sentence => (α P).map Finset.equivBitIndices.symm)

theorem isPartrecStrategy_iff {α : Sentence →. Finset ℕ} :
    IsPartrecStrategy α ↔
      Partrec (fun P : Sentence => (α P).map Finset.equivBitIndices.symm) := by
  rfl

/-- Constant partial strategy always returning `S`. -/
def constStrategy (S : Finset ℕ) : Sentence →. Finset ℕ :=
  fun _ => Part.some S

/-- Verification–Falsification game outcome (`def:vfgame`, `def:constructive`):
Verifier wins on `P` against Falsifier under atomic environment `env` when:
- for `P ∈ Δ₀`: `P` is true under `env`;
- for `P ∈ Σ`: Verifier plays some `S ∈ α P` and wins on `P[S]`;
- for `P ∈ Π`: for every `S ∈ β P` played by Falsifier, Verifier wins on `P[S]`. -/
def vfGameOutcome (env : ℕ → ℕ → Bool) (P : Sentence)
    (α β : Sentence →. Finset ℕ) : Prop :=
  match P with
  | .delta0 φ => evalQF env (fun _ => 0) φ = true
  | .quant .sigma r body =>
      ∃ S : Finset ℕ, S ∈ α (.quant .sigma r body) ∧
        vfGameOutcome env ((Sentence.quant .sigma r body).play S) α β
  | .quant .pi r body =>
      ∀ S : Finset ℕ, S ∈ β (.quant .pi r body) →
        vfGameOutcome env ((Sentence.quant .pi r body).play S) α β
termination_by P.rank
decreasing_by
  all_goals
    exact Sentence.rank_play_lt (by simp [Sentence.IsDelta0]) S

theorem vfGameOutcome_delta0 (env : ℕ → ℕ → Bool) (φ : QF) (α β : Sentence →. Finset ℕ) :
    vfGameOutcome env (.delta0 φ) α β ↔ evalQF env (fun _ => 0) φ = true := by
  rw [vfGameOutcome.eq_def]

theorem vfGameOutcome_sigma (env : ℕ → ℕ → Bool) (r : ℕ) (body : QF)
    (α β : Sentence →. Finset ℕ) :
    vfGameOutcome env (.quant .sigma r body) α β ↔
      ∃ S : Finset ℕ, S ∈ α (.quant .sigma r body) ∧
        vfGameOutcome env ((Sentence.quant .sigma r body).play S) α β := by
  rw [vfGameOutcome.eq_def]

theorem vfGameOutcome_pi (env : ℕ → ℕ → Bool) (r : ℕ) (body : QF)
    (α β : Sentence →. Finset ℕ) :
    vfGameOutcome env (.quant .pi r body) α β ↔
      ∀ S : Finset ℕ, S ∈ β (.quant .pi r body) →
        vfGameOutcome env ((Sentence.quant .pi r body).play S) α β := by
  rw [vfGameOutcome.eq_def]

/-- Constructive truth (`𝒜̆`-truth, `def:constructive`): there exists a partial computable
Verifier strategy `α` winning the VF game on `P` against every partial computable Falsifier
strategy `β`. -/
def IsConstructivelyTrue (env : ℕ → ℕ → Bool) (P : Sentence) : Prop :=
  ∃ α : Sentence →. Finset ℕ, IsPartrecStrategy α ∧
    ∀ β : Sentence →. Finset ℕ, IsPartrecStrategy β → vfGameOutcome env P α β

/-- Constructive falsehood (`𝒜̆`-falsehood, `def:constructive`): there exists a partial
computable Falsifier strategy `β` defeating every partial computable Verifier strategy `α`
(equivalently, `P.neg` is constructively true). -/
def IsConstructivelyFalse (env : ℕ → ℕ → Bool) (P : Sentence) : Prop :=
  IsConstructivelyTrue env P.neg

theorem isConstructivelyFalse_iff (env : ℕ → ℕ → Bool) (P : Sentence) :
    IsConstructivelyFalse env P ↔ IsConstructivelyTrue env P.neg := by rfl

/-- Constant strategies `constStrategy S` are partial computable. -/
theorem isPartrecStrategy_const (S : Finset ℕ) :
    IsPartrecStrategy (constStrategy S) := by
  unfold IsPartrecStrategy constStrategy
  have h : (fun _ : Sentence => (Part.some S).map Finset.equivBitIndices.symm) =
      fun _ => Part.some (Finset.equivBitIndices.symm S) := by
    ext P; simp
  rw [h]
  exact (Computable.const (Finset.equivBitIndices.symm S)).partrec

/-- The `Π₁` tautology `∀ x, ⊤`. -/
def forallTop : Sentence := .quant .pi 0 .top

/-- The `Σ₁` contradiction `∃ x, ⊥ = (∀ x, ⊤).neg`. -/
def existsBot : Sentence := .quant .sigma 0 .bot

@[simp]
theorem forallTop_neg : forallTop.neg = existsBot := by rfl

@[simp]
theorem existsBot_neg : existsBot.neg = forallTop := by rfl

/-- `∀ x, ⊤` is in `Π` and distinct from `⊤` and `⊥`. -/
theorem forallTop_isPi : forallTop.IsPi := trivial

theorem forallTop_ne_top : forallTop ≠ Sentence.top := by
  decide

theorem forallTop_ne_bot : forallTop ≠ Sentence.bot := by
  decide

/-- `∃ x, ⊥` is in `Σ` and distinct from `⊤` and `⊥`. -/
theorem existsBot_isSigma : existsBot.IsSigma := trivial

theorem existsBot_ne_top : existsBot ≠ Sentence.top := by
  decide

theorem existsBot_ne_bot : existsBot ≠ Sentence.bot := by
  decide

/-- `∀ x, ⊤` is constructively true (`𝒜̆`-true) in every environment `env`. -/
theorem forallTop_constructivelyTrue (env : ℕ → ℕ → Bool) :
    IsConstructivelyTrue env forallTop := by
  refine ⟨constStrategy ∅, isPartrecStrategy_const ∅, fun β _ => ?_⟩
  unfold forallTop
  rw [vfGameOutcome_pi]
  intro S _
  rw [Sentence.play, vfGameOutcome_delta0, evalQF_qfConj]
  intro φ hφ
  rw [List.mem_map] at hφ
  obtain ⟨_, _, rfl⟩ := hφ
  rfl

/-- `∃ x, ⊥` is constructively false (`𝒜̆`-false) in every environment `env`. -/
theorem existsBot_constructivelyFalse (env : ℕ → ℕ → Bool) :
    IsConstructivelyFalse env existsBot :=
  forallTop_constructivelyTrue env

/-- On `Δ₀` sentences, constructive truth coincides with classical truth. -/
theorem isConstructivelyTrue_delta0_iff (env : ℕ → ℕ → Bool) (φ : QF) :
    IsConstructivelyTrue env (.delta0 φ) ↔ evalSentence env (.delta0 φ) := by
  constructor
  · rintro ⟨α, _, h⟩
    have h0 := h (constStrategy ∅) (isPartrecStrategy_const ∅)
    rwa [vfGameOutcome_delta0] at h0
  · intro h
    refine ⟨constStrategy ∅, isPartrecStrategy_const ∅, fun _ _ => ?_⟩
    rwa [vfGameOutcome_delta0]

/-- On `Σ₁` sentences, constructive truth coincides with classical truth. -/
theorem isConstructivelyTrue_sigma1_iff (env : ℕ → ℕ → Bool) (body : QF) :
    IsConstructivelyTrue env (.quant .sigma 0 body) ↔
      evalSentence env (.quant .sigma 0 body) := by
  constructor
  · rintro ⟨α, _, h⟩
    have h0 := h (constStrategy ∅) (isPartrecStrategy_const ∅)
    rw [vfGameOutcome_sigma] at h0
    obtain ⟨S, _, hS⟩ := h0
    rw [Sentence.play, vfGameOutcome_delta0, evalQF_qfDisj] at hS
    obtain ⟨ψ, hψ, hval⟩ := hS
    rw [List.mem_map] at hψ
    obtain ⟨n, _, rfl⟩ := hψ
    exact ⟨n, hval⟩
  · rintro ⟨n, hn⟩
    refine ⟨constStrategy {n}, isPartrecStrategy_const {n}, fun _ _ => ?_⟩
    rw [vfGameOutcome_sigma]
    refine ⟨{n}, Part.mem_some _, ?_⟩
    rw [Sentence.play, vfGameOutcome_delta0, evalQF_qfDisj]
    refine ⟨body.subst0 n, List.mem_map.mpr ⟨n, ?_, rfl⟩, hn⟩
    simp

/-- On `Π₁` sentences, constructive falsehood coincides with classical falsehood. -/
theorem isConstructivelyFalse_pi1_iff (env : ℕ → ℕ → Bool) (body : QF) :
    IsConstructivelyFalse env (.quant .pi 0 body) ↔
      ¬ evalSentence env (.quant .pi 0 body) := by
  unfold IsConstructivelyFalse
  have hneg : (Sentence.quant .pi 0 body).neg = Sentence.quant .sigma 0 body.neg := rfl
  rw [hneg, isConstructivelyTrue_sigma1_iff, ← hneg, evalSentence_neg]

theorem Sentence.play_sigma1_isDelta0 (body : QF) (S : Finset ℕ) :
    ((Sentence.quant .sigma 0 body).play S).IsDelta0 := by
  simp [Sentence.play, Sentence.IsDelta0]

theorem Sentence.play_sigma1_singleton_ne_top (body : QF) (n : ℕ) :
    (Sentence.quant .sigma 0 body).play {n} ≠ Sentence.top := by
  simp [Sentence.play, Sentence.top, qfDisj]

theorem Sentence.play_sigma1_singleton_ne_bot (body : QF) (n : ℕ) :
    (Sentence.quant .sigma 0 body).play {n} ≠ Sentence.bot := by
  simp [Sentence.play, Sentence.bot, qfDisj]

theorem Sentence.exists_play_singleton_true_of_sigma1 (env : ℕ → ℕ → Bool) (body : QF)
    (h : IsConstructivelyTrue env (.quant .sigma 0 body)) :
    ∃ n : ℕ, evalSentence env ((Sentence.quant .sigma 0 body).play {n}) := by
  obtain ⟨n, hn⟩ := (isConstructivelyTrue_sigma1_iff env body).mp h
  refine ⟨n, ?_⟩
  rw [Sentence.play, evalSentence_delta0_iff, evalQF_qfDisj]
  refine ⟨body.subst0 n, List.mem_map.mpr ⟨n, ?_, rfl⟩, hn⟩
  simp

end Papers.arxiv_2402_14021
