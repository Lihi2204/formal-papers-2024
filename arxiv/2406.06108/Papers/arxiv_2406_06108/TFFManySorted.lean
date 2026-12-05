module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoff Sutcliffe, Alexander Steen, Pascal
   Fontaine, Lydia Kondylidou, "The TPTP Format for Interpretations", arXiv:2406.06108,
   https://arxiv.org/abs/2406.06108. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Set.Basic

/-!
# Many-Sorted Tarskian Interpretations (TFF)

This module formalizes monomorphic many-sorted first-order logic (`TF0` / `TFF`) and the three
TPTP Tarskian interpretation formats (reused problem types, separate domain types with
type-promotion bijections, and infinite domains) from Geoff Sutcliffe, Alexander Steen, Pascal
Fontaine, and Lydia Kondylidou, *"The TPTP Format for Interpretations"* (`arXiv:2406.06108`,
Section 2.4.2 `main.tex:500-503`, Section 3.2 `main.tex:594-625`, Section 3.3
`main.tex:627-718`, and Section 3.4 `main.tex:721-786`).

## Main definitions

- `Papers.arxiv_2406_06108.MSSignature`, `MSStructure`, `MSEquiv`, `MSTerm`, `MSFormula`,
  `MSSentence`, `MSTheory`, `MSSigHom`: universe-polymorphic many-sorted first-order logic.
- `Papers.arxiv_2406_06108.tffReusedSig`, `tffReusedInterpTheory`: finite TFF interpretation
  reusing problem types (`main.tex:594-625`).
- `Papers.arxiv_2406_06108.tffSeparateSig`, `tffSeparateInterpTheory`: finite TFF
  interpretation with separate domain types and type-promotion bijections (`main.tex:627-718`).
- `Papers.arxiv_2406_06108.tffInfiniteSig`, `tffInfiniteInterpTheory`: syntactic infinite TFF
  interpretation with pre-interpreted domain sorts, type-promotion bijections, and universally
  quantified promoted mappings (`main.tex:721-786`).

## Main results

- `Papers.arxiv_2406_06108.MSEquiv.realize_sentence`: many-sorted isomorphism invariance.
- `Papers.arxiv_2406_06108.tffReused_verification_sound_and_complete`: soundness and
  completeness of TFF verification when reusing problem types (`main.tex:594-625`).
- `Papers.arxiv_2406_06108.tffSeparate_promotion_bijective`: surjectivity and injectivity
  axioms force every type-promotion function to be a bijection (`main.tex:669-670`).
- `Papers.arxiv_2406_06108.tffSeparate_verification_sound_and_complete`: lifts AGMV model
  verification soundness and completeness to TFF with separate domain types and type-promotion
  bijections (`main.tex:500-502`).
- `Papers.arxiv_2406_06108.tff_reused_iff_separate_entails`: exact semantic equivalence between
  the reused-type format (`§3.2`) and the separate-domain format (`§3.3`).
- `Papers.arxiv_2406_06108.tffInfinite_verification_sound_and_complete`: lifts model
  verification soundness and completeness to infinite domains (`main.tex:503`, `main.tex:721-786`).
- `Papers.arxiv_2406_06108.tff_garfield_finite_witness` and
  `Papers.arxiv_2406_06108.tff_peano_infinite_witness`: non-degenerate finite and infinite
  witnesses modeled on `main.tex:652-689` and `main.tex:736-771`.
-/

public section

namespace Papers.arxiv_2406_06108

section ManySortedLogic

universe u v u' v' w w₁ w₂

/-- A monomorphic many-sorted first-order signature over a type of sorts `S`. -/
structure MSSignature (S : Type u) : Type (max u (v + 1)) where
  /-- Function symbols indexed by argument sort tuple and result sort. -/
  Functions : ∀ {n : ℕ}, (Fin n → S) → S → Type v
  /-- Relation symbols indexed by argument sort tuple. -/
  Relations : ∀ {n : ℕ}, (Fin n → S) → Type v

/-- A many-sorted Tarskian structure assigning a nonempty domain to every sort `s : S`,
together with function and predicate interpretations (`main.tex:242-246`). -/
structure MSStructure {S : Type u} (sig : MSSignature.{u, v} S) : Type (max u v (w + 1)) where
  /-- Nonempty carrier domain for each sort. -/
  Carrier : S → Type w
  /-- Every sort domain is nonempty. -/
  nonempty : ∀ s, Nonempty (Carrier s)
  /-- Function symbol interpretation. -/
  funMap : ∀ {n : ℕ} {argSorts : Fin n → S} {res : S},
    sig.Functions argSorts res → (∀ i : Fin n, Carrier (argSorts i)) → Carrier res
  /-- Predicate symbol interpretation. -/
  relMap : ∀ {n : ℕ} {argSorts : Fin n → S},
    sig.Relations argSorts → (∀ i : Fin n, Carrier (argSorts i)) → Prop

/-- A many-sorted structure isomorphism (`I ≃ J`) preserving all sorts, functions, and
relations. -/
structure MSEquiv {S : Type u} {sig : MSSignature.{u, v} S}
    (I : MSStructure.{u, v, w₁} sig) (J : MSStructure.{u, v, w₂} sig) : Type (max u v w₁ w₂) where
  /-- Sortwise bijections between domains. -/
  toEquiv : ∀ s : S, I.Carrier s ≃ J.Carrier s
  /-- Preservation of function symbols. -/
  map_fun : ∀ {n : ℕ} {argSorts : Fin n → S} {res : S}
    (f : sig.Functions argSorts res) (xs : ∀ i : Fin n, I.Carrier (argSorts i)),
    toEquiv res (I.funMap f xs) = J.funMap f (fun i => toEquiv (argSorts i) (xs i))
  /-- Preservation of predicate symbols. -/
  map_rel : ∀ {n : ℕ} {argSorts : Fin n → S}
    (R : sig.Relations argSorts) (xs : ∀ i : Fin n, I.Carrier (argSorts i)),
    J.relMap R (fun i => toEquiv (argSorts i) (xs i)) ↔ I.relMap R xs

/-- Symmetry of many-sorted structure isomorphism. -/
def MSEquiv.symm {S : Type u} {sig : MSSignature.{u, v} S}
    {I : MSStructure.{u, v, w₁} sig} {J : MSStructure.{u, v, w₂} sig}
    (e : MSEquiv I J) : MSEquiv J I where
  toEquiv := fun s => (e.toEquiv s).symm
  map_fun := fun {n argSorts res} f xs => by
    apply (e.toEquiv res).injective
    rw [Equiv.apply_symm_apply, e.map_fun]
    congr 1
    funext i
    exact ((e.toEquiv (argSorts i)).apply_symm_apply (xs i)).symm
  map_rel := fun {n argSorts} R xs => by
    have h := e.map_rel R (fun i => (e.toEquiv (argSorts i)).symm (xs i))
    have hxs :
        (fun i => e.toEquiv (argSorts i) ((e.toEquiv (argSorts i)).symm (xs i))) = xs := by
      funext i
      exact (e.toEquiv (argSorts i)).apply_symm_apply (xs i)
    rw [hxs] at h
    exact h.symm

/-- Transitivity of many-sorted structure isomorphism. -/
def MSEquiv.trans {S : Type u} {sig : MSSignature.{u, v} S}
    {I : MSStructure.{u, v, w₁} sig} {J : MSStructure.{u, v, w₂} sig}
    {K : MSStructure.{u, v, w} sig}
    (e₁ : MSEquiv I J) (e₂ : MSEquiv J K) : MSEquiv I K where
  toEquiv := fun s => (e₁.toEquiv s).trans (e₂.toEquiv s)
  map_fun := fun f xs => by
    simp only [Equiv.trans_apply, e₁.map_fun, e₂.map_fun]
  map_rel := fun R xs => by
    simp only [Equiv.trans_apply, e₂.map_rel, e₁.map_rel]

/-- Typed de Bruijn variables in sort context `Γ : List S`. -/
inductive MSVar {S : Type u} : List S → S → Type u
  | zero {Γ : List S} {s : S} : MSVar (s :: Γ) s
  | succ {Γ : List S} {s t : S} : MSVar Γ s → MSVar (t :: Γ) s

/-- Dependent variable assignment for context `Γ`. -/
abbrev MSEnv {S : Type u} (C : S → Type w) (Γ : List S) : Type (max u w) :=
  ∀ (s : S), MSVar Γ s → C s

/-- Empty variable assignment. -/
def msEmpty {S : Type u} {C : S → Type w} : MSEnv C [] :=
  fun _ v => nomatch v

/-- Cons an element of sort `t` onto a variable assignment. -/
@[expose] def msCons {S : Type u} {C : S → Type w} {Γ : List S} {t : S}
    (a : C t) (ρ : MSEnv C Γ) : MSEnv C (t :: Γ)
  | _, .zero => a
  | s, .succ v => ρ s v

@[simp]
theorem msCons_zero {S : Type u} {C : S → Type w} {Γ : List S} {t : S}
    (a : C t) (ρ : MSEnv C Γ) : msCons a ρ t .zero = a :=
  rfl

@[simp]
theorem msCons_succ {S : Type u} {C : S → Type w} {Γ : List S} {s t : S}
    (a : C t) (ρ : MSEnv C Γ) (v : MSVar Γ s) : msCons a ρ s (.succ v) = ρ s v :=
  rfl

/-- Well-typed many-sorted terms in context `Γ`. -/
inductive MSTerm {S : Type u} (sig : MSSignature.{u, v} S) (Γ : List S) : S → Type (max u v)
  | var {s : S} : MSVar Γ s → MSTerm sig Γ s
  | func {n : ℕ} {argSorts : Fin n → S} {res : S}
      (f : sig.Functions argSorts res)
      (ts : ∀ i : Fin n, MSTerm sig Γ (argSorts i)) : MSTerm sig Γ res

/-- Well-typed many-sorted first-order formulae in context `Γ`. -/
inductive MSFormula {S : Type u} (sig : MSSignature.{u, v} S) : List S → Type (max u v)
  | bot {Γ} : MSFormula sig Γ
  | equal {Γ} {s : S} (t₁ t₂ : MSTerm sig Γ s) : MSFormula sig Γ
  | rel {Γ} {n : ℕ} {argSorts : Fin n → S}
      (R : sig.Relations argSorts)
      (ts : ∀ i : Fin n, MSTerm sig Γ (argSorts i)) : MSFormula sig Γ
  | imp {Γ} (φ ψ : MSFormula sig Γ) : MSFormula sig Γ
  | all {Γ} (s : S) (φ : MSFormula sig (s :: Γ)) : MSFormula sig Γ

/-- Negation of a many-sorted formula. -/
def MSFormula.not {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (φ : MSFormula sig Γ) : MSFormula sig Γ :=
  φ.imp .bot

/-- Disjunction of many-sorted formulae. -/
def MSFormula.or {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (φ ψ : MSFormula sig Γ) : MSFormula sig Γ :=
  φ.not.imp ψ

/-- Conjunction of many-sorted formulae. -/
def MSFormula.and {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (φ ψ : MSFormula sig Γ) : MSFormula sig Γ :=
  (φ.imp ψ.not).not

/-- Biconditional of many-sorted formulae. -/
def MSFormula.iff {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (φ ψ : MSFormula sig Γ) : MSFormula sig Γ :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Existential quantification over sort `s`. -/
def MSFormula.ex {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (s : S) (φ : MSFormula sig (s :: Γ)) : MSFormula sig Γ :=
  (MSFormula.all s φ.not).not

/-- Finite disjunction over a list of formulae. -/
def MSFormula.disjList {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S} :
    List (MSFormula sig Γ) → MSFormula sig Γ
  | [] => .bot
  | φ :: fs => φ.or (disjList fs)

/-- A closed many-sorted sentence (empty variable context). -/
abbrev MSSentence {S : Type u} (sig : MSSignature.{u, v} S) : Type (max u v) :=
  MSFormula sig []

/-- A many-sorted first-order theory (set of sentences). -/
abbrev MSTheory {S : Type u} (sig : MSSignature.{u, v} S) : Type (max u v) :=
  Set (MSSentence sig)

/-- Universal closure of a formula over all free variables in its context `Γ`. -/
def MSFormula.allClosure {S : Type u} {sig : MSSignature.{u, v} S} :
    ∀ {Γ : List S}, MSFormula sig Γ → MSSentence sig
  | [], φ => φ
  | s :: _, φ => allClosure (.all s φ)

/-- Convert an arity tuple `Fin n → S` into a sort context `List S`. -/
@[expose] def argSortList {S : Type u} : ∀ {n : ℕ}, (Fin n → S) → List S
  | 0, _ => []
  | _ + 1, f => f 0 :: argSortList (fun i => f i.succ)

/-- The `i`-th variable inside `argSortList f`. -/
def msVarAt {S : Type u} :
    ∀ {n : ℕ} (f : Fin n → S) (i : Fin n), MSVar (argSortList f) (f i)
  | _ + 1, f, i => Fin.cases .zero (fun j => .succ (msVarAt (fun k => f k.succ) j)) i

/-- Build a context environment on `argSortList f` from a dependent tuple `∀ i : Fin n, C (f i)`. -/
def msEnvOfTuple {S : Type u} {C : S → Type w} :
    ∀ {n : ℕ} {f : Fin n → S}, (∀ i : Fin n, C (f i)) → MSEnv C (argSortList f)
  | 0, _, _ => msEmpty
  | _ + 1, _, xs => msCons (xs 0) (msEnvOfTuple (fun i => xs i.succ))

/-- Evaluating `msEnvOfTuple xs` at variable `msVarAt f i` returns `xs i`. -/
@[simp]
theorem msEnvOfTuple_varAt {S : Type u} {C : S → Type w} :
    ∀ {n : ℕ} (f : Fin n → S) (xs : ∀ i : Fin n, C (f i)) (i : Fin n),
      msEnvOfTuple xs (f i) (msVarAt f i) = xs i
  | _ + 1, f, xs, i =>
    Fin.cases rfl (fun j => msEnvOfTuple_varAt (fun k => f k.succ) (fun k => xs k.succ) j) i

/-- Every context environment `ρ : MSEnv C (argSortList f)` equals `msEnvOfTuple` of its
evaluations at `msVarAt f i`. -/
theorem msEnvOfTuple_eq_self {S : Type u} {C : S → Type w} :
    ∀ {n : ℕ} (f : Fin n → S) (ρ : MSEnv C (argSortList f)),
      msEnvOfTuple (fun i => ρ (f i) (msVarAt f i)) = ρ
  | 0, _, ρ => by
    funext s v
    exact nomatch v
  | _ + 1, f, ρ => by
    funext s v
    cases v with
    | zero => rfl
    | succ v' =>
      have ih := msEnvOfTuple_eq_self (fun k => f k.succ) (fun t u => ρ t (.succ u))
      exact congrFun (congrFun ih s) v'

/-- Term evaluation in a many-sorted structure. -/
@[expose] def MSTerm.eval {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (I : MSStructure.{u, v, w} sig) (ρ : MSEnv I.Carrier Γ) :
    ∀ {s : S}, MSTerm sig Γ s → I.Carrier s
  | s, .var v => ρ s v
  | _, .func f ts => I.funMap f (fun i => (ts i).eval I ρ)

/-- Tarskian formula satisfaction in a many-sorted structure. -/
def MSFormula.Realize {S : Type u} {sig : MSSignature.{u, v} S}
    (I : MSStructure.{u, v, w} sig) : ∀ {Γ : List S}, MSEnv I.Carrier Γ → MSFormula sig Γ → Prop
  | _, _, .bot => False
  | _, ρ, .equal t₁ t₂ => t₁.eval I ρ = t₂.eval I ρ
  | _, ρ, .rel R ts => I.relMap R (fun i => (ts i).eval I ρ)
  | _, ρ, .imp φ ψ => φ.Realize I ρ → ψ.Realize I ρ
  | _, ρ, .all s φ => ∀ a : I.Carrier s, φ.Realize I (msCons a ρ)

/-- Sentence satisfaction in a many-sorted structure. -/
def MSSentence.Realize {S : Type u} {sig : MSSignature.{u, v} S}
    (I : MSStructure.{u, v, w} sig) (φ : MSSentence sig) : Prop :=
  MSFormula.Realize I msEmpty φ

/-- A structure models a many-sorted theory if it realizes every sentence in the theory. -/
def MSTheory.Models {S : Type u} {sig : MSSignature.{u, v} S}
    (T : MSTheory sig) (I : MSStructure.{u, v, w} sig) : Prop :=
  ∀ φ ∈ T, MSSentence.Realize I φ

/-- Semantic entailment of a sentence `φ` from a many-sorted theory `T` across models in universe
`w`. -/
def MSTheory.Entails {S : Type u} {sig : MSSignature.{u, v} S}
    (T : MSTheory sig) (φ : MSSentence sig) : Prop :=
  ∀ M : MSStructure.{u, v, w} sig, T.Models M → MSSentence.Realize M φ

@[simp]
theorem MSTerm.eval_var {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (I : MSStructure.{u, v, w} sig) (ρ : MSEnv I.Carrier Γ) {s : S} (v : MSVar Γ s) :
    (MSTerm.var v : MSTerm sig Γ s).eval I ρ = ρ s v :=
  rfl

@[simp]
theorem MSTerm.eval_func {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (I : MSStructure.{u, v, w} sig) (ρ : MSEnv I.Carrier Γ)
    {n : ℕ} {argSorts : Fin n → S} {res : S}
    (f : sig.Functions argSorts res) (ts : ∀ i : Fin n, MSTerm sig Γ (argSorts i)) :
    (MSTerm.func f ts).eval I ρ = I.funMap f (fun i => (ts i).eval I ρ) :=
  rfl

@[simp]
theorem MSFormula.realize_bot {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (I : MSStructure.{u, v, w} sig) (ρ : MSEnv I.Carrier Γ) :
    (MSFormula.bot : MSFormula sig Γ).Realize I ρ ↔ False :=
  Iff.rfl

@[simp]
theorem MSFormula.realize_equal {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (I : MSStructure.{u, v, w} sig) (ρ : MSEnv I.Carrier Γ) {s : S}
    (t₁ t₂ : MSTerm sig Γ s) :
    (MSFormula.equal t₁ t₂).Realize I ρ ↔ t₁.eval I ρ = t₂.eval I ρ :=
  Iff.rfl

@[simp]
theorem MSFormula.realize_rel {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (I : MSStructure.{u, v, w} sig) (ρ : MSEnv I.Carrier Γ)
    {n : ℕ} {argSorts : Fin n → S} (R : sig.Relations argSorts)
    (ts : ∀ i : Fin n, MSTerm sig Γ (argSorts i)) :
    (MSFormula.rel R ts).Realize I ρ ↔ I.relMap R (fun i => (ts i).eval I ρ) :=
  Iff.rfl

@[simp]
theorem MSFormula.realize_imp {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (I : MSStructure.{u, v, w} sig) (ρ : MSEnv I.Carrier Γ) (φ ψ : MSFormula sig Γ) :
    (MSFormula.imp φ ψ).Realize I ρ ↔ (φ.Realize I ρ → ψ.Realize I ρ) :=
  Iff.rfl

theorem MSFormula.realize_all {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (I : MSStructure.{u, v, w} sig) (ρ : MSEnv I.Carrier Γ) (s : S)
    (φ : MSFormula sig (s :: Γ)) :
    (MSFormula.all s φ).Realize I ρ ↔ ∀ a : I.Carrier s, φ.Realize I (msCons a ρ) :=
  Iff.rfl

theorem MSSentence.realize_eq_formula {S : Type u} {sig : MSSignature.{u, v} S}
    (I : MSStructure.{u, v, w} sig) (φ : MSSentence sig) :
    MSSentence.Realize I φ ↔ MSFormula.Realize I msEmpty φ :=
  Iff.rfl

theorem MSTheory.models_iff {S : Type u} {sig : MSSignature.{u, v} S}
    (T : MSTheory sig) (I : MSStructure.{u, v, w} sig) :
    T.Models I ↔ ∀ φ ∈ T, MSSentence.Realize I φ :=
  Iff.rfl

theorem MSTheory.entails_iff {S : Type u} {sig : MSSignature.{u, v} S}
    (T : MSTheory sig) (φ : MSSentence sig) :
    MSTheory.Entails.{u, v, w} T φ ↔
      ∀ M : MSStructure.{u, v, w} sig, T.Models M → MSSentence.Realize M φ :=
  Iff.rfl

@[simp]
theorem MSFormula.realize_not {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (I : MSStructure.{u, v, w} sig) (ρ : MSEnv I.Carrier Γ) (φ : MSFormula sig Γ) :
    φ.not.Realize I ρ ↔ ¬ φ.Realize I ρ :=
  Iff.rfl

@[simp]
theorem MSFormula.realize_or {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (I : MSStructure.{u, v, w} sig) (ρ : MSEnv I.Carrier Γ) (φ ψ : MSFormula sig Γ) :
    (φ.or ψ).Realize I ρ ↔ φ.Realize I ρ ∨ ψ.Realize I ρ := by
  classical
  simp only [MSFormula.or, MSFormula.Realize, MSFormula.realize_not]
  tauto

@[simp]
theorem MSFormula.realize_and {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (I : MSStructure.{u, v, w} sig) (ρ : MSEnv I.Carrier Γ) (φ ψ : MSFormula sig Γ) :
    (φ.and ψ).Realize I ρ ↔ φ.Realize I ρ ∧ ψ.Realize I ρ := by
  classical
  simp only [MSFormula.and, MSFormula.realize_not, MSFormula.Realize]
  tauto

@[simp]
theorem MSFormula.realize_iff {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (I : MSStructure.{u, v, w} sig) (ρ : MSEnv I.Carrier Γ) (φ ψ : MSFormula sig Γ) :
    (φ.iff ψ).Realize I ρ ↔ (φ.Realize I ρ ↔ ψ.Realize I ρ) := by
  simp only [MSFormula.iff, MSFormula.realize_and, MSFormula.Realize, iff_def]

@[simp]
theorem MSFormula.realize_ex {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (I : MSStructure.{u, v, w} sig) (ρ : MSEnv I.Carrier Γ) (s : S)
    (φ : MSFormula sig (s :: Γ)) :
    (MSFormula.ex s φ).Realize I ρ ↔ ∃ a : I.Carrier s, φ.Realize I (msCons a ρ) := by
  classical
  simp only [MSFormula.ex, MSFormula.realize_not, MSFormula.Realize, not_forall, not_not]

@[simp]
theorem MSFormula.realize_disjList {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    (I : MSStructure.{u, v, w} sig) (ρ : MSEnv I.Carrier Γ) (fs : List (MSFormula sig Γ)) :
    (MSFormula.disjList fs).Realize I ρ ↔ ∃ φ ∈ fs, φ.Realize I ρ := by
  induction fs with
  | nil => simp [MSFormula.disjList]
  | cons φ fs ih =>
    simp only [MSFormula.disjList, MSFormula.realize_or, ih, List.mem_cons, exists_eq_or_imp]

/-- Universal closure realizes iff the formula holds under every assignment
`ρ : MSEnv I.Carrier Γ`. -/
theorem MSFormula.realize_allClosure {S : Type u} {sig : MSSignature.{u, v} S}
    (I : MSStructure.{u, v, w} sig) :
    ∀ {Γ : List S} (φ : MSFormula sig Γ),
      MSSentence.Realize I (MSFormula.allClosure φ) ↔ ∀ ρ : MSEnv I.Carrier Γ, φ.Realize I ρ
  | [], φ => by
    constructor
    · intro h ρ
      have hρ : ρ = msEmpty := by funext s v; exact nomatch v
      rwa [hρ]
    · intro h
      exact h msEmpty
  | s :: Γ, φ => by
    rw [MSFormula.allClosure, MSFormula.realize_allClosure I (.all s φ)]
    constructor
    · intro h ρ
      have h' := h (fun t v => ρ t (.succ v)) (ρ s .zero)
      have hcons : msCons (ρ s .zero) (fun t v => ρ t (.succ v)) = ρ := by
        funext t v; cases v <;> rfl
      rwa [hcons] at h'
    · intro h ρ a
      exact h (msCons a ρ)

/-- Universal closure over `argSortList f` realizes iff `φ` holds for every dependent tuple
`xs : ∀ i : Fin n, I.Carrier (f i)`. -/
theorem MSFormula.realize_allClosure_argSortList {S : Type u} {sig : MSSignature.{u, v} S}
    (I : MSStructure.{u, v, w} sig) {n : ℕ} (f : Fin n → S)
    (φ : MSFormula sig (argSortList f)) :
    MSSentence.Realize I (MSFormula.allClosure φ) ↔
      ∀ xs : ∀ i : Fin n, I.Carrier (f i), φ.Realize I (msEnvOfTuple xs) := by
  rw [MSFormula.realize_allClosure]
  constructor
  · intro h xs
    exact h (msEnvOfTuple xs)
  · intro h ρ
    rw [← msEnvOfTuple_eq_self f ρ]
    exact h (fun i => ρ (f i) (msVarAt f i))

/-- Many-sorted isomorphism commutes with term evaluation. -/
theorem MSEquiv.eval_term {S : Type u} {sig : MSSignature.{u, v} S} {Γ : List S}
    {I : MSStructure.{u, v, w₁} sig} {J : MSStructure.{u, v, w₂} sig}
    (e : MSEquiv I J) (ρ : MSEnv I.Carrier Γ) {s : S} (t : MSTerm sig Γ s) :
    e.toEquiv s (t.eval I ρ) = t.eval J (fun s' v => e.toEquiv s' (ρ s' v)) := by
  induction t with
  | var v => rfl
  | func f ts ih =>
    simp only [MSTerm.eval, e.map_fun]
    congr 1
    funext i
    exact ih i

/-- Many-sorted isomorphism preserves formula realization. -/
theorem MSEquiv.realize_formula {S : Type u} {sig : MSSignature.{u, v} S}
    {I : MSStructure.{u, v, w₁} sig} {J : MSStructure.{u, v, w₂} sig}
    (e : MSEquiv I J) : ∀ {Γ : List S} (ρ : MSEnv I.Carrier Γ) (φ : MSFormula sig Γ),
    φ.Realize J (fun s' v => e.toEquiv s' (ρ s' v)) ↔ φ.Realize I ρ
  | _, _, .bot => Iff.rfl
  | _, ρ, .equal t₁ t₂ => by
    simp only [MSFormula.Realize, ← e.eval_term, EmbeddingLike.apply_eq_iff_eq]
  | _, ρ, .rel R ts => by
    simp only [MSFormula.Realize]
    have hts : (fun i => (ts i).eval J (fun s' v => e.toEquiv s' (ρ s' v))) =
        fun i => e.toEquiv _ ((ts i).eval I ρ) := funext fun i => (e.eval_term ρ (ts i)).symm
    rw [hts]
    exact e.map_rel R _
  | _, ρ, .imp φ ψ => by
    simp only [MSFormula.Realize, e.realize_formula ρ φ, e.realize_formula ρ ψ]
  | _, ρ, .all s φ => by
    simp only [MSFormula.Realize]
    constructor
    · intro h a
      have h' := h (e.toEquiv s a)
      have hcons :
          (msCons (e.toEquiv s a) (fun t v => e.toEquiv t (ρ t v))) =
          (fun t v => e.toEquiv t (msCons a ρ t v)) := by
        funext t v
        cases v <;> rfl
      rw [hcons] at h'
      exact (e.realize_formula (msCons a ρ) φ).1 h'
    · intro h b
      have h' := (e.realize_formula (msCons ((e.toEquiv s).symm b) ρ) φ).2 (h _)
      have hcons :
          (fun t v => e.toEquiv t (msCons ((e.toEquiv s).symm b) ρ t v)) =
          msCons b (fun t v => e.toEquiv t (ρ t v)) := by
        funext t v
        cases v with
        | zero => exact (e.toEquiv s).apply_symm_apply b
        | succ v => rfl
      rwa [hcons] at h'

/-- Isomorphic many-sorted structures realize the exact same sentences. -/
theorem MSEquiv.realize_sentence {S : Type u} {sig : MSSignature.{u, v} S}
    {I : MSStructure.{u, v, w₁} sig} {J : MSStructure.{u, v, w₂} sig}
    (e : MSEquiv I J) (φ : MSSentence sig) :
    MSSentence.Realize J φ ↔ MSSentence.Realize I φ := by
  have hemp : (fun s v => e.toEquiv s (msEmpty s v)) = msEmpty := by
    funext s v; exact nomatch v
  simpa [MSSentence.Realize, hemp] using e.realize_formula msEmpty φ

/-- A morphism between many-sorted signatures. -/
structure MSSigHom {S₁ : Type u} {S₂ : Type u'}
    (sig₁ : MSSignature.{u, v} S₁) (sig₂ : MSSignature.{u', v'} S₂) :
    Type (max u v u' v') where
  /-- Translation of sorts. -/
  onSort : S₁ → S₂
  /-- Translation of function symbols. -/
  onFun : ∀ {n : ℕ} {argSorts : Fin n → S₁} {res : S₁},
    sig₁.Functions argSorts res → sig₂.Functions (onSort ∘ argSorts) (onSort res)
  /-- Translation of predicate symbols. -/
  onRel : ∀ {n : ℕ} {argSorts : Fin n → S₁},
    sig₁.Relations argSorts → sig₂.Relations (onSort ∘ argSorts)

/-- Reduct of a `sig₂`-structure along a signature morphism `h : MSSigHom sig₁ sig₂`. -/
@[expose] def MSSigHom.reduct {S₁ : Type u} {S₂ : Type u'}
    {sig₁ : MSSignature.{u, v} S₁} {sig₂ : MSSignature.{u', v'} S₂}
    (h : MSSigHom sig₁ sig₂) (M : MSStructure.{u', v', w} sig₂) : MSStructure.{u, v, w} sig₁ where
  Carrier := fun s => M.Carrier (h.onSort s)
  nonempty := fun s => M.nonempty (h.onSort s)
  funMap := fun f xs => M.funMap (h.onFun f) xs
  relMap := fun R xs => M.relMap (h.onRel R) xs

/-- Variable translation along a signature morphism. -/
def MSSigHom.onVar {S₁ : Type u} {S₂ : Type u'}
    {sig₁ : MSSignature.{u, v} S₁} {sig₂ : MSSignature.{u', v'} S₂}
    (h : MSSigHom sig₁ sig₂) :
    ∀ {Γ : List S₁} {s : S₁}, MSVar Γ s → MSVar (Γ.map h.onSort) (h.onSort s)
  | _, _, .zero => .zero
  | _, _, .succ v => .succ (h.onVar v)

/-- Term translation along a signature morphism. -/
def MSSigHom.onTerm {S₁ : Type u} {S₂ : Type u'}
    {sig₁ : MSSignature.{u, v} S₁} {sig₂ : MSSignature.{u', v'} S₂}
    (h : MSSigHom sig₁ sig₂) {Γ : List S₁} :
    ∀ {s : S₁}, MSTerm sig₁ Γ s → MSTerm sig₂ (Γ.map h.onSort) (h.onSort s)
  | _, .var v => .var (h.onVar v)
  | _, .func f ts => .func (h.onFun f) (fun i => h.onTerm (ts i))

/-- Formula translation along a signature morphism. -/
def MSSigHom.onFormula {S₁ : Type u} {S₂ : Type u'}
    {sig₁ : MSSignature.{u, v} S₁} {sig₂ : MSSignature.{u', v'} S₂}
    (h : MSSigHom sig₁ sig₂) :
    ∀ {Γ : List S₁}, MSFormula sig₁ Γ → MSFormula sig₂ (Γ.map h.onSort)
  | _, .bot => .bot
  | _, .equal t₁ t₂ => .equal (h.onTerm t₁) (h.onTerm t₂)
  | _, .rel R ts => .rel (h.onRel R) (fun i => h.onTerm (ts i))
  | _, .imp φ ψ => .imp (h.onFormula φ) (h.onFormula ψ)
  | _, .all s φ => .all (h.onSort s) (h.onFormula φ)

/-- Sentence translation along a signature morphism. -/
def MSSigHom.onSentence {S₁ : Type u} {S₂ : Type u'}
    {sig₁ : MSSignature.{u, v} S₁} {sig₂ : MSSignature.{u', v'} S₂}
    (h : MSSigHom sig₁ sig₂) (φ : MSSentence sig₁) : MSSentence sig₂ :=
  h.onFormula φ

/-- Term evaluation commutes with signature morphisms and reducts. -/
theorem MSSigHom.eval_onTerm {S₁ : Type u} {S₂ : Type u'}
    {sig₁ : MSSignature.{u, v} S₁} {sig₂ : MSSignature.{u', v'} S₂}
    (h : MSSigHom sig₁ sig₂) (M : MSStructure.{u', v', w} sig₂) {Γ : List S₁}
    (ρ : MSEnv M.Carrier (Γ.map h.onSort)) {s : S₁} (t : MSTerm sig₁ Γ s) :
    (h.onTerm t).eval M ρ = t.eval (h.reduct M) (fun s' v => ρ (h.onSort s') (h.onVar v)) := by
  induction t with
  | var v => rfl
  | func f ts ih =>
    simp only [MSSigHom.onTerm, MSTerm.eval, MSSigHom.reduct]
    congr 1
    funext i
    exact ih i

/-- Formula realization commutes with signature morphisms and reducts. -/
theorem MSSigHom.realize_onFormula {S₁ : Type u} {S₂ : Type u'}
    {sig₁ : MSSignature.{u, v} S₁} {sig₂ : MSSignature.{u', v'} S₂}
    (h : MSSigHom sig₁ sig₂) (M : MSStructure.{u', v', w} sig₂) :
    ∀ {Γ : List S₁} (ρ : MSEnv M.Carrier (Γ.map h.onSort)) (φ : MSFormula sig₁ Γ),
    (h.onFormula φ).Realize M ρ ↔
      φ.Realize (h.reduct M) (fun s' v => ρ (h.onSort s') (h.onVar v))
  | _, _, .bot => Iff.rfl
  | _, ρ, .equal t₁ t₂ => by
    simp only [MSSigHom.onFormula, MSFormula.Realize, h.eval_onTerm]
    rfl
  | _, ρ, .rel R ts => by
    simp only [MSSigHom.onFormula, MSFormula.Realize, MSSigHom.reduct]
    have hts : (fun i => (h.onTerm (ts i)).eval M ρ) =
        fun i => (ts i).eval (h.reduct M) (fun s' v => ρ (h.onSort s') (h.onVar v)) :=
      funext fun i => h.eval_onTerm M ρ (ts i)
    rw [hts]
    rfl
  | _, ρ, .imp φ ψ => by
    simp only [MSSigHom.onFormula, MSFormula.Realize,
      h.realize_onFormula M ρ φ, h.realize_onFormula M ρ ψ]
  | Γ, ρ, .all s φ => by
    simp only [MSSigHom.onFormula, MSFormula.Realize]
    refine forall_congr' fun a => ?_
    have hcons :
        (fun t (v : MSVar (s :: Γ) t) => msCons a ρ (h.onSort t) (h.onVar v)) =
        msCons (C := (h.reduct M).Carrier) a (fun t v => ρ (h.onSort t) (h.onVar v)) := by
      funext t v
      cases v <;> rfl
    rw [h.realize_onFormula M (Γ := s :: Γ) (msCons a ρ) φ, hcons]

/-- Sentence realization commutes with signature morphisms and reducts. -/
theorem MSSigHom.realize_onSentence {S₁ : Type u} {S₂ : Type u'}
    {sig₁ : MSSignature.{u, v} S₁} {sig₂ : MSSignature.{u', v'} S₂}
    (h : MSSigHom sig₁ sig₂) (M : MSStructure.{u', v', w} sig₂) (φ : MSSentence sig₁) :
    MSSentence.Realize M (h.onSentence φ) ↔ MSSentence.Realize (h.reduct M) φ := by
  have hemp :
      (fun s (v : MSVar [] s) => msEmpty (C := M.Carrier) (h.onSort s) (h.onVar v)) =
      msEmpty (C := (h.reduct M).Carrier) := by
    funext s v; exact nomatch v
  change MSFormula.Realize M msEmpty (h.onFormula φ) ↔ MSFormula.Realize (h.reduct M) msEmpty φ
  rw [h.realize_onFormula M msEmpty φ, hemp]

end ManySortedLogic

section TFFReusingProblemTypes

universe u v w w'

variable {S : Type u} (sig : MSSignature.{u, v} S) (I : MSStructure.{u, v, w} sig)

/-- Function symbols for the reused-type TFF interpretation format (`§3.2`, `main.tex:594-625`):
original problem symbols plus one constant `domConst d` of sort `s` per domain element
`d : I.Carrier s`. -/
inductive TFFReusedFun : ∀ {n : ℕ}, (Fin n → S) → S → Type (max u v w)
  | orig {n : ℕ} {argSorts : Fin n → S} {res : S}
      (f : sig.Functions argSorts res) : TFFReusedFun argSorts res
  | domConst {s : S} (d : I.Carrier s) : TFFReusedFun Fin.elim0 s

/-- Signature extending `sig` with domain constants of the original problem sorts (`§3.2`). -/
@[expose] def tffReusedSig : MSSignature.{u, max u v w} S where
  Functions := TFFReusedFun sig I
  Relations := fun argSorts => ULift.{max u w} (sig.Relations argSorts)

/-- Canonical signature inclusion `sig → tffReusedSig sig I`. -/
@[expose] def tffReusedHom : MSSigHom sig (tffReusedSig sig I) where
  onSort := id
  onFun := fun f => .orig f
  onRel := fun R => ULift.up R

/-- Constant term denoting domain element `d : I.Carrier s` in `tffReusedSig sig I`. -/
def tffReusedConst {Γ : List S} {s : S} (d : I.Carrier s) :
    MSTerm (tffReusedSig sig I) Γ s :=
  .func (.domConst d) (fun i => i.elim0)

@[simp]
private lemma eval_tffReusedConst {Γ : List S} {s : S} (d : I.Carrier s)
    (M : MSStructure.{u, max u v w, w'} (tffReusedSig sig I)) (ρ : MSEnv M.Carrier Γ) :
    (tffReusedConst sig I d).eval M ρ = M.funMap (.domConst d) (fun i => i.elim0) := by
  simp only [tffReusedConst, MSTerm.eval]
  congr 1
  funext i
  exact i.elim0

/-- Domain coverage sentence for sort `s` in the reused-type format (`main.tex:602-604`). -/
noncomputable def tffReusedCoverage [∀ s, Fintype (I.Carrier s)] (s : S) :
    MSSentence (tffReusedSig sig I) :=
  .all s (MSFormula.disjList
    ((Finset.univ : Finset (I.Carrier s)).toList.map fun d =>
      .equal (.var .zero) (tffReusedConst sig I d)))

/-- Complete TFF interpretation-formula theory reusing problem types (`main.tex:594-625`). -/
def tffReusedInterpTheory [∀ s, Fintype (I.Carrier s)] : MSTheory (tffReusedSig sig I) :=
  { φ |
    (∃ s : S, φ = tffReusedCoverage sig I s) ∨
    (∃ (s : S) (d₁ d₂ : I.Carrier s), d₁ ≠ d₂ ∧
      φ = MSFormula.not (.equal (tffReusedConst sig I d₁) (tffReusedConst sig I d₂))) ∨
    (∃ (n : ℕ) (argSorts : Fin n → S) (res : S)
      (f : sig.Functions argSorts res) (xs : ∀ i : Fin n, I.Carrier (argSorts i)),
      φ = .equal
        (.func (.orig f) (fun i => tffReusedConst sig I (xs i)))
        (tffReusedConst sig I (I.funMap f xs))) ∨
    (∃ (n : ℕ) (argSorts : Fin n → S) (R : sig.Relations argSorts)
      (xs : ∀ i : Fin n, I.Carrier (argSorts i)),
      (I.relMap R xs ∧ φ = .rel (ULift.up R) (fun i => tffReusedConst sig I (xs i))) ∨
      (¬ I.relMap R xs ∧
        φ = MSFormula.not (.rel (ULift.up R) (fun i => tffReusedConst sig I (xs i))))) }

/-- Canonical expansion of `I` to `tffReusedSig sig I`. -/
@[expose] def tffReusedCanonicalModel : MSStructure.{u, max u v w, w} (tffReusedSig sig I) where
  Carrier := I.Carrier
  nonempty := I.nonempty
  funMap := fun f xs =>
    match f with
    | .orig f₀ => I.funMap f₀ xs
    | .domConst d => d
  relMap := fun R xs => I.relMap R.down xs

/-- The canonical expansion of `I` models `tffReusedInterpTheory sig I`. -/
theorem tffReused_canonical_model [∀ s, Fintype (I.Carrier s)] :
    (tffReusedInterpTheory sig I).Models (tffReusedCanonicalModel sig I) := by
  intro φ hφ
  rcases hφ with ⟨s, rfl⟩ | ⟨s, d₁, d₂, hne, rfl⟩ | ⟨n, argSorts, res, f, xs, rfl⟩ |
      ⟨n, argSorts, R, xs, ⟨hR, rfl⟩ | ⟨hR, rfl⟩⟩
  · intro (a : I.Carrier s)
    rw [MSFormula.realize_disjList]
    refine ⟨_, List.mem_map.2 ⟨a, Finset.mem_toList.2 (Finset.mem_univ a), rfl⟩, rfl⟩
  · exact hne
  · rfl
  · exact hR
  · exact hR

/-- Categoricity of reused-type TFF interpretations: every model `M` of
`tffReusedInterpTheory sig I` has its `sig`-reduct isomorphic to `I`. -/
noncomputable def tffReused_categoricity [∀ s, Fintype (I.Carrier s)]
    (M : MSStructure.{u, max u v w, w'} (tffReusedSig sig I))
    (hM : (tffReusedInterpTheory sig I).Models M) :
    MSEquiv I ((tffReusedHom sig I).reduct M) := by
  let den : ∀ s, I.Carrier s → M.Carrier s := fun s d =>
    M.funMap (.domConst d) (fun i => i.elim0)
  have hbij : ∀ s, Function.Bijective (den s) := by
    intro s
    constructor
    · intro d₁ d₂ heq
      by_contra hne
      have hnot := hM _ (Or.inr (Or.inl ⟨s, d₁, d₂, hne, rfl⟩))
      simp only [MSSentence.Realize, MSFormula.realize_not, MSFormula.Realize,
        eval_tffReusedConst] at hnot
      exact hnot heq
    · intro x
      have hcov := hM _ (Or.inl ⟨s, rfl⟩) x
      rw [MSFormula.realize_disjList] at hcov
      rcases hcov with ⟨_, hmem, hx⟩
      rcases List.mem_map.1 hmem with ⟨d, _, rfl⟩
      simp only [MSFormula.Realize, MSTerm.eval, msCons, eval_tffReusedConst] at hx
      exact ⟨d, hx.symm⟩
  refine ⟨fun s => Equiv.ofBijective (den s) (hbij s), ?_, ?_⟩
  · intro n argSorts res f xs
    have hfeq := hM _ (Or.inr (Or.inr (Or.inl ⟨n, argSorts, res, f, xs, rfl⟩)))
    simp only [MSSentence.Realize, MSFormula.Realize, MSTerm.eval, eval_tffReusedConst] at hfeq
    exact hfeq.symm
  · intro n argSorts R xs
    classical
    by_cases hR : I.relMap R xs
    · have hp := hM _ (Or.inr (Or.inr (Or.inr ⟨n, argSorts, R, xs, Or.inl ⟨hR, rfl⟩⟩)))
      simp only [MSSentence.Realize, MSFormula.Realize, eval_tffReusedConst] at hp
      exact ⟨fun _ => hR, fun _ => hp⟩
    · have hn := hM _ (Or.inr (Or.inr (Or.inr ⟨n, argSorts, R, xs, Or.inr ⟨hR, rfl⟩⟩)))
      simp only [MSSentence.Realize, MSFormula.realize_not, MSFormula.Realize,
        eval_tffReusedConst] at hn
      exact ⟨fun h => False.elim (hn h), fun h => False.elim (hR h)⟩

/-- Soundness and completeness of formula evaluation for reused-type TFF interpretations
(`§3.2`, `main.tex:594-625`). -/
theorem tffReused_eval_iff [∀ s, Fintype (I.Carrier s)] (ψ : MSSentence sig) :
    MSTheory.Entails.{u, max u v w, w} (tffReusedInterpTheory sig I)
        ((tffReusedHom sig I).onSentence ψ) ↔
      MSSentence.Realize I ψ := by
  constructor
  · intro hent
    have hcan := hent (tffReusedCanonicalModel sig I) (tffReused_canonical_model sig I)
    rwa [(tffReusedHom sig I).realize_onSentence] at hcan
  · intro hI M hM
    rw [(tffReusedHom sig I).realize_onSentence]
    exact (tffReused_categoricity sig I M hM).realize_sentence ψ |>.2 hI

/-- Soundness and completeness of model verification for reused-type TFF interpretations
(`§3.2`, `main.tex:594-625`). -/
theorem tffReused_verification_sound_and_complete [∀ s, Fintype (I.Carrier s)]
    (Φ : MSTheory sig) :
    (∀ φ ∈ Φ, MSTheory.Entails.{u, max u v w, w} (tffReusedInterpTheory sig I)
        ((tffReusedHom sig I).onSentence φ)) ↔
      Φ.Models I :=
  forall₂_congr fun φ _ => tffReused_eval_iff sig I φ

end TFFReusingProblemTypes

section TFFSeparateDomainTypes

universe u v w w'

variable {S : Type u} (sig : MSSignature.{u, v} S) (I : MSStructure.{u, v, w} sig)

/-- Function symbols for the separate-domain TFF format (`§3.3`, `main.tex:627-718`):
problem symbols on `Sum.inl s`, type-promotion functions `promote s : Sum.inr s → Sum.inl s`,
and domain element constants `domConst d : Sum.inr s`. -/
inductive TFFSeparateFun : ∀ {n : ℕ}, (Fin n → S ⊕ S) → S ⊕ S → Type (max u v w)
  | orig {n : ℕ} {argSorts : Fin n → S} {res : S}
      (f : sig.Functions argSorts res) : TFFSeparateFun (Sum.inl ∘ argSorts) (Sum.inl res)
  | promote (s : S) : TFFSeparateFun (fun _ : Fin 1 => Sum.inr s) (Sum.inl s)
  | domConst {s : S} (d : I.Carrier s) : TFFSeparateFun Fin.elim0 (Sum.inr s)

/-- Relation symbols for the separate-domain TFF format (`§3.3`): original problem relations on
the problem sorts `Sum.inl s`. -/
inductive TFFSeparateRel : ∀ {n : ℕ}, (Fin n → S ⊕ S) → Type (max u v)
  | orig {n : ℕ} {argSorts : Fin n → S}
      (R : sig.Relations argSorts) : TFFSeparateRel (Sum.inl ∘ argSorts)

/-- Signature over sorts `S ⊕ S` (problem sorts `inl s` and separate domain sorts `inr s`,
`§3.3`, `main.tex:627-718`). -/
@[expose] def tffSeparateSig : MSSignature.{u, max u v w} (S ⊕ S) where
  Functions := TFFSeparateFun sig I
  Relations := fun argSorts => ULift.{max u v w} (TFFSeparateRel sig argSorts)

/-- Canonical signature inclusion mapping problem sorts `s` to `Sum.inl s`. -/
@[expose] def tffSeparateHom : MSSigHom sig (tffSeparateSig sig I) where
  onSort := Sum.inl
  onFun := fun f => .orig f
  onRel := fun R => ULift.up (.orig R)

/-- Domain constant term `d : d_s` in the separate-domain signature. -/
def tffSepDomConst {Γ : List (S ⊕ S)} {s : S} (d : I.Carrier s) :
    MSTerm (tffSeparateSig sig I) Γ (Sum.inr s) :=
  .func (.domConst d) (fun i => i.elim0)

@[simp]
private lemma eval_tffSepDomConst {Γ : List (S ⊕ S)} {s : S} (d : I.Carrier s)
    (M : MSStructure.{u, max u v w, w'} (tffSeparateSig sig I)) (ρ : MSEnv M.Carrier Γ) :
    (tffSepDomConst sig I d).eval M ρ = M.funMap (.domConst d) (fun i => i.elim0) := by
  simp only [tffSepDomConst, MSTerm.eval]
  congr 1
  funext i
  exact i.elim0

/-- Type-promoted term `d2s(t)` of problem sort `inl s` (`main.tex:637-638`). -/
def tffSepPromote {Γ : List (S ⊕ S)} {s : S}
    (t : MSTerm (tffSeparateSig sig I) Γ (Sum.inr s)) :
    MSTerm (tffSeparateSig sig I) Γ (Sum.inl s) :=
  .func (.promote s) (fun _ => t)

/-- Type-promotion surjectivity axiom: `∀ x : s, ∃ y : d_s, x = d2s(y)` (`main.tex:649-656`). -/
def tffSepSurjAxiom (s : S) : MSSentence (tffSeparateSig sig I) :=
  .all (Sum.inl s)
    (.ex (Sum.inr s) (.equal (.var (.succ .zero)) (tffSepPromote sig I (.var .zero))))

/-- Type-promotion injectivity axiom: `∀ y₁ y₂ : d_s, d2s(y₁) = d2s(y₂) → y₁ = y₂`
(`main.tex:669-677`). -/
def tffSepInjAxiom (s : S) : MSSentence (tffSeparateSig sig I) :=
  .all (Sum.inr s) (.all (Sum.inr s)
    (.imp
      (.equal (tffSepPromote sig I (.var (.succ .zero))) (tffSepPromote sig I (.var .zero)))
      (.equal (.var (.succ .zero)) (.var .zero))))

/-- Domain coverage axiom on domain sort `d_s`: `∀ y : d_s, ⋁_{d ∈ D_s} y = c_d`
(`main.tex:657-664`). -/
noncomputable def tffSepCoverage [∀ s, Fintype (I.Carrier s)] (s : S) :
    MSSentence (tffSeparateSig sig I) :=
  .all (Sum.inr s) (MSFormula.disjList
    ((Finset.univ : Finset (I.Carrier s)).toList.map fun d =>
      .equal (.var .zero) (tffSepDomConst sig I d)))

/-- Complete TFF interpretation-formula theory with separate domain types and type-promotion
bijections (`§3.3`, `main.tex:647-691`). -/
def tffSeparateInterpTheory [∀ s, Fintype (I.Carrier s)] : MSTheory (tffSeparateSig sig I) :=
  { φ |
    (∃ s : S, φ = tffSepSurjAxiom sig I s) ∨
    (∃ s : S, φ = tffSepInjAxiom sig I s) ∨
    (∃ s : S, φ = tffSepCoverage sig I s) ∨
    (∃ (s : S) (d₁ d₂ : I.Carrier s), d₁ ≠ d₂ ∧
      φ = MSFormula.not (.equal (tffSepDomConst sig I d₁) (tffSepDomConst sig I d₂))) ∨
    (∃ (n : ℕ) (argSorts : Fin n → S) (res : S)
      (f : sig.Functions argSorts res) (xs : ∀ i : Fin n, I.Carrier (argSorts i)),
      φ = .equal
        (.func (.orig f) (fun i => tffSepPromote sig I (tffSepDomConst sig I (xs i))))
        (tffSepPromote sig I (tffSepDomConst sig I (I.funMap f xs)))) ∨
    (∃ (n : ℕ) (argSorts : Fin n → S) (R : sig.Relations argSorts)
      (xs : ∀ i : Fin n, I.Carrier (argSorts i)),
      (I.relMap R xs ∧
        φ = .rel (ULift.up (.orig R))
          (fun i => tffSepPromote sig I (tffSepDomConst sig I (xs i)))) ∨
      (¬ I.relMap R xs ∧
        φ = MSFormula.not (.rel (ULift.up (.orig R))
          (fun i => tffSepPromote sig I (tffSepDomConst sig I (xs i)))))) }

/-- The surjectivity and injectivity axioms force the type-promotion function `d2s` to be a
bijection from domain sort `inr s` to problem sort `inl s` (`main.tex:669-670`). -/
theorem tffSeparate_promotion_bijective
    (M : MSStructure.{u, max u v w, w'} (tffSeparateSig sig I)) (s : S)
    (hsurj : MSSentence.Realize M (tffSepSurjAxiom sig I s))
    (hinj : MSSentence.Realize M (tffSepInjAxiom sig I s)) :
    Function.Bijective (fun y : M.Carrier (Sum.inr s) =>
      M.funMap (.promote s) (fun _ : Fin 1 => y)) := by
  constructor
  · intro y₁ y₂ heq
    exact hinj y₁ y₂ heq
  · intro x
    have ⟨y, hy⟩ := (MSFormula.realize_ex M (msCons x msEmpty) (Sum.inr s) _).1 (hsurj x)
    exact ⟨y, hy.symm⟩

/-- Canonical expansion of `I` to `tffSeparateSig sig I`, setting `Carrier (inl s) = Carrier (inr s)
= I.Carrier s` and `promote s = id`. -/
@[expose] def tffSeparateCanonicalModel : MSStructure.{u, max u v w, w} (tffSeparateSig sig I) where
  Carrier := Sum.elim I.Carrier I.Carrier
  nonempty := fun s => by cases s <;> exact I.nonempty _
  funMap := fun f xs =>
    match f with
    | .orig f₀ => I.funMap f₀ xs
    | .promote _ => xs 0
    | .domConst d => d
  relMap := fun R xs =>
    match R.down with
    | .orig R₀ => I.relMap R₀ xs

/-- The canonical expansion of `I` models `tffSeparateInterpTheory sig I`. -/
theorem tffSeparate_canonical_model [∀ s, Fintype (I.Carrier s)] :
    (tffSeparateInterpTheory sig I).Models (tffSeparateCanonicalModel sig I) := by
  intro φ hφ
  rcases hφ with ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, d₁, d₂, hne, rfl⟩ |
      ⟨n, argSorts, res, f, xs, rfl⟩ | ⟨n, argSorts, R, xs, ⟨hR, rfl⟩ | ⟨hR, rfl⟩⟩
  · intro (x : I.Carrier s)
    exact (MSFormula.realize_ex (tffSeparateCanonicalModel sig I) _ (Sum.inr s) _).2 ⟨x, rfl⟩
  · intro (y₁ : I.Carrier s) (y₂ : I.Carrier s) h
    exact h
  · intro (a : I.Carrier s)
    rw [MSFormula.realize_disjList]
    refine ⟨_, List.mem_map.2 ⟨a, Finset.mem_toList.2 (Finset.mem_univ a), rfl⟩, rfl⟩
  · exact hne
  · rfl
  · exact hR
  · exact hR

/-- Categoricity of separate-domain TFF interpretations (`main.tex:500-502`, `§3.3`): every model
`M` of `tffSeparateInterpTheory sig I` has its problem-sort reduct isomorphic to `I` via the
composition of constant denotation `I.Carrier s ≃ M.Carrier (inr s)` and type-promotion
`M.Carrier (inr s) ≃ M.Carrier (inl s)`. -/
noncomputable def tffSeparate_categoricity [∀ s, Fintype (I.Carrier s)]
    (M : MSStructure.{u, max u v w, w'} (tffSeparateSig sig I))
    (hM : (tffSeparateInterpTheory sig I).Models M) :
    MSEquiv I ((tffSeparateHom sig I).reduct M) := by
  let den : ∀ s, I.Carrier s → M.Carrier (Sum.inr s) := fun s d =>
    M.funMap (.domConst d) (fun i => i.elim0)
  let prom : ∀ s, M.Carrier (Sum.inr s) → M.Carrier (Sum.inl s) := fun s y =>
    M.funMap (.promote s) (fun _ : Fin 1 => y)
  have hdenBij : ∀ s, Function.Bijective (den s) := by
    intro s
    constructor
    · intro d₁ d₂ heq
      by_contra hne
      have hnot := hM _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, d₁, d₂, hne, rfl⟩))))
      simp only [MSSentence.Realize, MSFormula.realize_not, MSFormula.Realize,
        eval_tffSepDomConst] at hnot
      exact hnot heq
    · intro y
      have hcov := hM _ (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))) y
      rw [MSFormula.realize_disjList] at hcov
      rcases hcov with ⟨_, hmem, hy⟩
      rcases List.mem_map.1 hmem with ⟨d, _, rfl⟩
      simp only [MSFormula.Realize, MSTerm.eval, msCons, eval_tffSepDomConst] at hy
      exact ⟨d, hy.symm⟩
  have hpromBij : ∀ s, Function.Bijective (prom s) := fun s =>
    tffSeparate_promotion_bijective sig I M s
      (hM _ (Or.inl ⟨s, rfl⟩))
      (hM _ (Or.inr (Or.inl ⟨s, rfl⟩)))
  refine ⟨fun s => (Equiv.ofBijective (den s) (hdenBij s)).trans
      (Equiv.ofBijective (prom s) (hpromBij s)), ?_, ?_⟩
  · intro n argSorts res f xs
    have hfeq := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, argSorts, res, f, xs, rfl⟩)))))
    simp only [MSSentence.Realize, MSFormula.Realize, tffSepPromote, MSTerm.eval,
      eval_tffSepDomConst] at hfeq
    exact hfeq.symm
  · intro n argSorts R xs
    classical
    by_cases hR : I.relMap R xs
    · have hp := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨n, argSorts, R, xs, Or.inl ⟨hR, rfl⟩⟩)))))
      simp only [MSSentence.Realize, MSFormula.Realize, tffSepPromote, MSTerm.eval,
        eval_tffSepDomConst] at hp
      exact ⟨fun _ => hR, fun _ => hp⟩
    · have hn := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨n, argSorts, R, xs, Or.inr ⟨hR, rfl⟩⟩)))))
      simp only [MSSentence.Realize, MSFormula.realize_not, MSFormula.Realize, tffSepPromote,
        MSTerm.eval, eval_tffSepDomConst] at hn
      exact ⟨fun h => False.elim (hn h), fun h => False.elim (hR h)⟩

/-- Soundness and completeness of formula evaluation for separate-domain TFF interpretations
(`main.tex:500-502`, `§3.3`). -/
theorem tffSeparate_eval_iff [∀ s, Fintype (I.Carrier s)] (ψ : MSSentence sig) :
    MSTheory.Entails.{u, max u v w, w} (tffSeparateInterpTheory sig I)
        ((tffSeparateHom sig I).onSentence ψ) ↔
      MSSentence.Realize I ψ := by
  constructor
  · intro hent
    have hcan := hent (tffSeparateCanonicalModel sig I) (tffSeparate_canonical_model sig I)
    rwa [(tffSeparateHom sig I).realize_onSentence] at hcan
  · intro hI M hM
    rw [(tffSeparateHom sig I).realize_onSentence]
    exact (tffSeparate_categoricity sig I M hM).realize_sentence ψ |>.2 hI

/-- Lifting AGMV model verification soundness and completeness to TFF with separate domain types
and type-promotion bijections (`main.tex:500-502`, `§3.3`). -/
theorem tffSeparate_verification_sound_and_complete [∀ s, Fintype (I.Carrier s)]
    (Φ : MSTheory sig) :
    (∀ φ ∈ Φ, MSTheory.Entails.{u, max u v w, w} (tffSeparateInterpTheory sig I)
        ((tffSeparateHom sig I).onSentence φ)) ↔
      Φ.Models I :=
  forall₂_congr fun φ _ => tffSeparate_eval_iff sig I φ

/-- Semantic equivalence of the reused-type TFF format (`§3.2`) and the separate-domain TFF format
(`§3.3`): both entail the exact same problem sentences. -/
theorem tff_reused_iff_separate_entails [∀ s, Fintype (I.Carrier s)] (ψ : MSSentence sig) :
    MSTheory.Entails.{u, max u v w, w} (tffReusedInterpTheory sig I)
        ((tffReusedHom sig I).onSentence ψ) ↔
      MSTheory.Entails.{u, max u v w, w} (tffSeparateInterpTheory sig I)
        ((tffSeparateHom sig I).onSentence ψ) :=
  (tffReused_eval_iff sig I ψ).trans (tffSeparate_eval_iff sig I ψ).symm

end TFFSeparateDomainTypes

section TFFInfiniteInterpretations

universe u v w w'

variable {S : Type u} (sig : MSSignature.{u, v} S)

/-- Function symbols for infinite TFF interpretations (`§3.4`, `main.tex:721-786`):
problem symbols on `Sum.inl`, corresponding domain-side operations on `Sum.inr` (representing
defined/term-generated domain operations like `$sum`, `s`, `peano_less`), and type-promotion
functions `promote s : Sum.inr s → Sum.inl s`. -/
inductive TFFInfiniteFun : ∀ {n : ℕ}, (Fin n → S ⊕ S) → S ⊕ S → Type (max u v)
  | orig {n : ℕ} {argSorts : Fin n → S} {res : S}
      (f : sig.Functions argSorts res) : TFFInfiniteFun (Sum.inl ∘ argSorts) (Sum.inl res)
  | domOp {n : ℕ} {argSorts : Fin n → S} {res : S}
      (f : sig.Functions argSorts res) : TFFInfiniteFun (Sum.inr ∘ argSorts) (Sum.inr res)
  | promote (s : S) : TFFInfiniteFun (fun _ : Fin 1 => Sum.inr s) (Sum.inl s)

/-- Relation symbols for infinite TFF interpretations (`§3.4`): problem predicates on `Sum.inl`
and domain-side predicates on `Sum.inr`. -/
inductive TFFInfiniteRel : ∀ {n : ℕ}, (Fin n → S ⊕ S) → Type (max u v)
  | orig {n : ℕ} {argSorts : Fin n → S}
      (R : sig.Relations argSorts) : TFFInfiniteRel (Sum.inl ∘ argSorts)
  | domRel {n : ℕ} {argSorts : Fin n → S}
      (R : sig.Relations argSorts) : TFFInfiniteRel (Sum.inr ∘ argSorts)

/-- Signature for infinite TFF interpretations over `S ⊕ S` (`§3.4`). -/
@[expose] def tffInfiniteSig : MSSignature.{u, max u v} (S ⊕ S) where
  Functions := TFFInfiniteFun sig
  Relations := TFFInfiniteRel sig

/-- Inclusion of the problem signature into `tffInfiniteSig sig` on `Sum.inl`. -/
@[expose] def tffInfiniteProblemHom : MSSigHom sig (tffInfiniteSig sig) where
  onSort := Sum.inl
  onFun := fun f => .orig f
  onRel := fun R => .orig R

/-- Inclusion of the pre-interpreted domain signature into `tffInfiniteSig sig` on `Sum.inr`. -/
@[expose] def tffInfiniteDomainHom : MSSigHom sig (tffInfiniteSig sig) where
  onSort := Sum.inr
  onFun := fun f => .domOp f
  onRel := fun R => .domRel R

/-- Type-promoted term `d2s(t)` in `tffInfiniteSig sig`. -/
def tffInfPromote {Γ : List (S ⊕ S)} {s : S}
    (t : MSTerm (tffInfiniteSig sig) Γ (Sum.inr s)) :
    MSTerm (tffInfiniteSig sig) Γ (Sum.inl s) :=
  .func (.promote s) (fun _ => t)

/-- Type-promotion surjectivity sentence for infinite TFF interpretations (`main.tex:734-738`). -/
def tffInfSurjAxiom (s : S) : MSSentence (tffInfiniteSig sig) :=
  .all (Sum.inl s) (.ex (Sum.inr s) (.equal (.var (.succ .zero)) (tffInfPromote sig (.var .zero))))

/-- Type-promotion injectivity sentence for infinite TFF interpretations (`main.tex:751-755`). -/
def tffInfInjAxiom (s : S) : MSSentence (tffInfiniteSig sig) :=
  .all (Sum.inr s) (.all (Sum.inr s)
    (.imp
      (.equal (tffInfPromote sig (.var (.succ .zero))) (tffInfPromote sig (.var .zero)))
      (.equal (.var (.succ .zero)) (.var .zero))))

/-- Universally quantified promoted function mapping sentence (`main.tex:758-763`):
`∀ x₁ ... xₙ : d_s, f(d2s(x₁), ..., d2s(xₙ)) = d2s(f_dom(x₁, ..., xₙ))`. -/
def tffInfFuncAxiom {n : ℕ} {argSorts : Fin n → S} {res : S}
    (f : sig.Functions argSorts res) : MSSentence (tffInfiniteSig sig) :=
  MSFormula.allClosure
    (.equal
      (.func (.orig f) (fun i => tffInfPromote sig (.var (msVarAt (Sum.inr ∘ argSorts) i))))
      (tffInfPromote sig (.func (.domOp f) (fun i => .var (msVarAt (Sum.inr ∘ argSorts) i)))))

/-- Universally quantified promoted predicate mapping sentence (`main.tex:764-771`):
`∀ x₁ ... xₙ : d_s, R(d2s(x₁), ..., d2s(xₙ)) ↔ R_dom(x₁, ..., xₙ)`. -/
def tffInfRelAxiom {n : ℕ} {argSorts : Fin n → S}
    (R : sig.Relations argSorts) : MSSentence (tffInfiniteSig sig) :=
  MSFormula.allClosure
    (.iff
      (.rel (.orig R) (fun i => tffInfPromote sig (.var (msVarAt (Sum.inr ∘ argSorts) i))))
      (.rel (.domRel R) (fun i => .var (msVarAt (Sum.inr ∘ argSorts) i))))

/-- Syntactic infinite TFF interpretation-formula theory (`§3.4`, `main.tex:732-771`). -/
def tffInfiniteInterpTheory : MSTheory (tffInfiniteSig sig) :=
  { φ |
    (∃ s : S, φ = tffInfSurjAxiom sig s) ∨
    (∃ s : S, φ = tffInfInjAxiom sig s) ∨
    (∃ (n : ℕ) (argSorts : Fin n → S) (res : S) (f : sig.Functions argSorts res),
      φ = tffInfFuncAxiom sig f) ∨
    (∃ (n : ℕ) (argSorts : Fin n → S) (R : sig.Relations argSorts),
      φ = tffInfRelAxiom sig R) }

/-- A structure `M` over `tffInfiniteSig sig` is domain-standard for `I` if its domain-sort reduct
(e.g., Peano numbers or `$int`) is isomorphic to `I`. -/
def IsDomainStandardFor (I : MSStructure.{u, v, w} sig)
    (M : MSStructure.{u, max u v, w'} (tffInfiniteSig sig)) : Prop :=
  Nonempty (MSEquiv I ((tffInfiniteDomainHom sig).reduct M))

/-- Canonical infinite interpretation model for an arbitrary (possibly infinite) structure `I`. -/
@[expose] def tffInfiniteCanonicalModel (I : MSStructure.{u, v, w} sig) :
    MSStructure.{u, max u v, w} (tffInfiniteSig sig) where
  Carrier := Sum.elim I.Carrier I.Carrier
  nonempty := fun s => by cases s <;> exact I.nonempty _
  funMap := fun f xs =>
    match f with
    | .orig f₀ => I.funMap f₀ xs
    | .domOp f₀ => I.funMap f₀ xs
    | .promote _ => xs 0
  relMap := fun R xs =>
    match R with
    | .orig R₀ => I.relMap R₀ xs
    | .domRel R₀ => I.relMap R₀ xs

/-- The canonical model of `I` models `tffInfiniteInterpTheory sig` and is domain-standard for
`I`. -/
theorem tffInfinite_canonical_model (I : MSStructure.{u, v, w} sig) :
    (tffInfiniteInterpTheory sig).Models (tffInfiniteCanonicalModel sig I) ∧
      IsDomainStandardFor sig I (tffInfiniteCanonicalModel sig I) := by
  refine ⟨?_, ⟨⟨fun _ => Equiv.refl _, fun _ _ => rfl, fun _ _ => Iff.rfl⟩⟩⟩
  intro φ hφ
  rcases hφ with ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨n, argSorts, res, f, rfl⟩ | ⟨n, argSorts, R, rfl⟩
  · intro x
    exact (MSFormula.realize_ex (tffInfiniteCanonicalModel sig I) _ (Sum.inr s) _).2 ⟨x, rfl⟩
  · intro y₁ y₂ h
    exact h
  · rw [tffInfFuncAxiom, MSFormula.realize_allClosure_argSortList]
    intro xs
    simp only [MSFormula.Realize, MSTerm.eval, tffInfPromote, tffInfiniteCanonicalModel]
    rfl
  · rw [tffInfRelAxiom, MSFormula.realize_allClosure_argSortList]
    intro xs
    simp only [MSFormula.realize_iff, MSFormula.Realize, MSTerm.eval, tffInfPromote,
      tffInfiniteCanonicalModel]
    rfl

/-- Categoricity of infinite TFF interpretations (`main.tex:503`, `§3.4`): for any model `M` of
the syntactic infinite TFF interpretation-formulae `tffInfiniteInterpTheory sig`, the
type-promotion bijections induce an isomorphism from the domain-sort reduct to the problem-sort
reduct. -/
noncomputable def tffInfinite_domain_to_problem_equiv
    (M : MSStructure.{u, max u v, w'} (tffInfiniteSig sig))
    (hM : (tffInfiniteInterpTheory sig).Models M) :
    MSEquiv ((tffInfiniteDomainHom sig).reduct M) ((tffInfiniteProblemHom sig).reduct M) := by
  have hbij : ∀ s : S,
      Function.Bijective (fun y : M.Carrier (Sum.inr s) =>
        M.funMap (.promote s) (fun _ : Fin 1 => y)) := by
    intro s
    constructor
    · intro y₁ y₂ heq
      exact hM _ (Or.inr (Or.inl ⟨s, rfl⟩)) y₁ y₂ heq
    · intro x
      have hsurj := hM _ (Or.inl ⟨s, rfl⟩) x
      have ⟨y, hy⟩ := (MSFormula.realize_ex M (msCons x msEmpty) (Sum.inr s) _).1 hsurj
      exact ⟨y, hy.symm⟩
  refine ⟨fun s => Equiv.ofBijective
    (fun y => M.funMap (.promote s) (fun _ : Fin 1 => y)) (hbij s), ?_, ?_⟩
  · intro n argSorts res f xs
    have hf := hM _ (Or.inr (Or.inr (Or.inl ⟨n, argSorts, res, f, rfl⟩)))
    rw [tffInfFuncAxiom, MSFormula.realize_allClosure_argSortList] at hf
    have hfx := hf xs
    simp only [MSFormula.Realize, MSTerm.eval, tffInfPromote] at hfx
    have hvar : ∀ i : Fin n,
        msEnvOfTuple (C := M.Carrier) xs (Sum.inr (argSorts i))
          (msVarAt (Sum.inr ∘ argSorts) i) = xs i :=
      fun i => msEnvOfTuple_varAt (Sum.inr ∘ argSorts) xs i
    have hfun :
        (fun i : Fin n =>
          msEnvOfTuple (C := M.Carrier) xs ((Sum.inr ∘ argSorts) i)
            (msVarAt (Sum.inr ∘ argSorts) i)) = xs := funext hvar
    change M.funMap (.orig f) (fun i => M.funMap (.promote (argSorts i))
        (fun _ => msEnvOfTuple (C := M.Carrier) xs (Sum.inr (argSorts i))
          (msVarAt (Sum.inr ∘ argSorts) i))) =
      M.funMap (.promote res) (fun _ => M.funMap (.domOp f)
        (fun i => msEnvOfTuple (C := M.Carrier) xs ((Sum.inr ∘ argSorts) i)
          (msVarAt (Sum.inr ∘ argSorts) i))) at hfx
    simp_rw [hvar] at hfx
    rw [hfun] at hfx
    exact hfx.symm
  · intro n argSorts R xs
    have hR := hM _ (Or.inr (Or.inr (Or.inr ⟨n, argSorts, R, rfl⟩)))
    rw [tffInfRelAxiom, MSFormula.realize_allClosure_argSortList] at hR
    have hRx := hR xs
    simp only [MSFormula.realize_iff, MSFormula.Realize, MSTerm.eval, tffInfPromote] at hRx
    have hvar : ∀ i : Fin n,
        msEnvOfTuple (C := M.Carrier) xs (Sum.inr (argSorts i))
          (msVarAt (Sum.inr ∘ argSorts) i) = xs i :=
      fun i => msEnvOfTuple_varAt (Sum.inr ∘ argSorts) xs i
    have hfun :
        (fun i : Fin n =>
          msEnvOfTuple (C := M.Carrier) xs ((Sum.inr ∘ argSorts) i)
            (msVarAt (Sum.inr ∘ argSorts) i)) = xs := funext hvar
    change M.relMap (.orig R) (fun i => M.funMap (.promote (argSorts i))
        (fun _ => msEnvOfTuple (C := M.Carrier) xs (Sum.inr (argSorts i))
          (msVarAt (Sum.inr ∘ argSorts) i))) ↔
      M.relMap (.domRel R) (fun i => msEnvOfTuple (C := M.Carrier) xs ((Sum.inr ∘ argSorts) i)
        (msVarAt (Sum.inr ∘ argSorts) i)) at hRx
    simp_rw [hvar] at hRx
    rw [hfun] at hRx
    exact hRx

/-- Extension of model verification soundness and completeness to infinite TFF interpretations
(`main.tex:503`, `main.tex:721-786`): for any (possibly infinite) many-sorted structure `I`, a
problem theory `Φ` holds in `I` iff every domain-standard model of the syntactic infinite TFF
interpretation-formulae realizes `Φ` on the problem sorts. -/
theorem tffInfinite_verification_sound_and_complete (I : MSStructure.{u, v, w} sig)
    (Φ : MSTheory sig) :
    (∀ φ ∈ Φ, ∀ M : MSStructure.{u, max u v, w} (tffInfiniteSig sig),
      (tffInfiniteInterpTheory sig).Models M → IsDomainStandardFor sig I M →
      MSSentence.Realize M ((tffInfiniteProblemHom sig).onSentence φ)) ↔
      Φ.Models I := by
  constructor
  · intro hent φ hφ
    have ⟨hcan, hstd⟩ := tffInfinite_canonical_model sig I
    have hsat := hent φ hφ (tffInfiniteCanonicalModel sig I) hcan hstd
    rwa [(tffInfiniteProblemHom sig).realize_onSentence] at hsat
  · intro hI φ hφ M hM ⟨eDom⟩
    rw [(tffInfiniteProblemHom sig).realize_onSentence]
    let e := eDom.trans (tffInfinite_domain_to_problem_equiv sig M hM)
    exact (e.realize_sentence φ).2 (hI φ hφ)

end TFFInfiniteInterpretations

section TFFWitnesses

/-- Two sorts for the Garfield/Jon TFF example (`main.tex:652-689`). -/
inductive GarfieldSort : Type
  | human
  | cat
  deriving DecidableEq

/-- Domain elements for the `cat` sort (`main.tex:661`). -/
inductive CatDom : Type
  | garfield
  | arlene
  | nermal
  deriving DecidableEq

instance : Fintype CatDom where
  elems := {.garfield, .arlene, .nermal}
  complete := fun c => by cases c <;> simp

/-- Signature of the Garfield/Jon example (`loves : cat → cat`, `owns : human × cat → $o`,
`main.tex:682-689`). -/
@[expose] def garfieldSig : MSSignature.{0, 0} GarfieldSort where
  Functions := fun {n} argSorts res =>
    match n, argSorts with
    | 1, a => PLift (a 0 = .cat ∧ res = .cat)
    | _, _ => PEmpty
  Relations := fun {n} argSorts =>
    match n, argSorts with
    | 2, a => PLift (a 0 = .human ∧ a 1 = .cat)
    | _, _ => PEmpty

/-- Carrier family for the Garfield/Jon example (`main.tex:660-661`). -/
@[expose] def garfieldCarrier : GarfieldSort → Type
  | .human => Unit
  | .cat => CatDom

/-- Finite 2-sorted Garfield/Jon structure (`d_human = {jon}`, `d_cat = {garfield, arlene, nermal}`,
`main.tex:660-689`). -/
@[expose] def garfieldStructure : MSStructure.{0, 0, 0} garfieldSig where
  Carrier := garfieldCarrier
  nonempty
    | .human => ⟨()⟩
    | .cat => ⟨.garfield⟩
  funMap := fun {n argSorts _} f _ =>
    match n, argSorts, f with
    | 1, _, ⟨⟨_, hres⟩⟩ => cast (congrArg garfieldCarrier hres.symm) CatDom.garfield
  relMap := fun {n argSorts} R xs =>
    match n, argSorts, R, xs with
    | 2, _, ⟨⟨_, h1⟩⟩, xs => cast (congrArg garfieldCarrier h1) (xs 1) = CatDom.garfield

instance : ∀ s : GarfieldSort, Fintype (garfieldStructure.Carrier s)
  | .human => inferInstanceAs (Fintype Unit)
  | .cat => inferInstanceAs (Fintype CatDom)

/-- Unconditional non-degenerate finite many-sorted TFF witness modeled on `main.tex:652-689`:
verifies a true problem sentence (`∀ c : cat, loves(c) = loves(loves(c))`) equivalently under
both the reused-type (`§3.2`) and separate-domain (`§3.3`) TFF formats. -/
theorem tff_garfield_finite_witness :
    let lovesSym : garfieldSig.Functions (fun _ : Fin 1 => GarfieldSort.cat) .cat := ⟨⟨rfl, rfl⟩⟩
    let lovesIdem : MSSentence garfieldSig :=
      .all .cat
        (.equal
          (.func lovesSym (fun _ => .var .zero))
          (.func lovesSym (fun _ => .func lovesSym (fun _ => .var .zero))))
    MSTheory.Entails.{0, 0, 0} (tffReusedInterpTheory garfieldSig garfieldStructure)
        ((tffReusedHom garfieldSig garfieldStructure).onSentence lovesIdem) ∧
      MSTheory.Entails.{0, 0, 0} (tffSeparateInterpTheory garfieldSig garfieldStructure)
        ((tffSeparateHom garfieldSig garfieldStructure).onSentence lovesIdem) := by
  let lovesSym : garfieldSig.Functions (fun _ : Fin 1 => GarfieldSort.cat) .cat := ⟨⟨rfl, rfl⟩⟩
  let lovesIdem : MSSentence garfieldSig :=
    .all .cat
      (.equal
        (.func lovesSym (fun _ => .var .zero))
        (.func lovesSym (fun _ => .func lovesSym (fun _ => .var .zero))))
  have hI : MSSentence.Realize garfieldStructure lovesIdem := fun _ => rfl
  exact ⟨(tffReused_eval_iff garfieldSig garfieldStructure lovesIdem).2 hI,
    (tffSeparate_eval_iff garfieldSig garfieldStructure lovesIdem).2 hI⟩

/-- Signature of the infinite Peano/Integer TFF example (`person`, `child_of : person → person`,
`is_descendant : person × person → $o`, `main.tex:736-771`). -/
@[expose] def peanoPersonSig : MSSignature.{0, 0} Unit where
  Functions := fun {n} _ _ =>
    match n with
    | 1 => PUnit
    | _ => PEmpty
  Relations := fun {n} _ =>
    match n with
    | 2 => PUnit
    | _ => PEmpty

/-- Infinite Peano (`ℕ`) model for `peanoPersonSig` (`child_of(n) = n + 1`,
`is_descendant(a, d) ↔ a < d`, `main.tex:761-767`). -/
@[expose] def peanoPersonStructure : MSStructure.{0, 0, 0} peanoPersonSig where
  Carrier := fun _ => ℕ
  nonempty := fun _ => ⟨0⟩
  funMap := fun {n} _ =>
    match n with
    | 1 => fun _ xs => xs 0 + 1
    | 0 => fun f _ => PEmpty.elim f
    | _ + 2 => fun f _ => PEmpty.elim f
  relMap := fun {n} _ =>
    match n with
    | 2 => fun _ xs => xs 0 < xs 1
    | 0 => fun R _ => PEmpty.elim R
    | 1 => fun R _ => PEmpty.elim R
    | _ + 3 => fun R _ => PEmpty.elim R

/-- Unconditional non-degenerate infinite TFF witness modeled on `TFF_Peano.s` (`main.tex:736-771`):
`∀ p, is_descendant(p, child_of(p))` and `∀ p, ¬ is_descendant(p, p)` hold in every
domain-standard model of the syntactic infinite TFF interpretation-formulae. -/
theorem tff_peano_infinite_witness :
    let childOf : peanoPersonSig.Functions (fun _ : Fin 1 => ()) () := PUnit.unit
    let isDesc : peanoPersonSig.Relations (fun _ : Fin 2 => ()) := PUnit.unit
    let descChild : MSSentence peanoPersonSig :=
      .all () (.rel isDesc (Fin.cases (.var .zero) (fun _ => .func childOf (fun _ => .var .zero))))
    let irreflDesc : MSSentence peanoPersonSig :=
      .all () (.not (.rel isDesc (fun _ => .var .zero)))
    ∀ φ ∈ ({descChild, irreflDesc} : MSTheory peanoPersonSig),
      ∀ M : MSStructure.{0, 0, 0} (tffInfiniteSig peanoPersonSig),
        (tffInfiniteInterpTheory peanoPersonSig).Models M →
        IsDomainStandardFor peanoPersonSig peanoPersonStructure M →
        MSSentence.Realize M ((tffInfiniteProblemHom peanoPersonSig).onSentence φ) := by
  let childOf : peanoPersonSig.Functions (fun _ : Fin 1 => ()) () := PUnit.unit
  let isDesc : peanoPersonSig.Relations (fun _ : Fin 2 => ()) := PUnit.unit
  let descChild : MSSentence peanoPersonSig :=
    .all () (.rel isDesc (Fin.cases (.var .zero) (fun _ => .func childOf (fun _ => .var .zero))))
  let irreflDesc : MSSentence peanoPersonSig :=
    .all () (.not (.rel isDesc (fun _ => .var .zero)))
  refine (tffInfinite_verification_sound_and_complete peanoPersonSig peanoPersonStructure
    {descChild, irreflDesc}).2 ?_
  intro φ hφ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl
  · intro (n : ℕ)
    exact Nat.lt_succ_self n
  · intro (n : ℕ)
    exact Nat.lt_irrefl n

end TFFWitnesses

end Papers.arxiv_2406_06108
