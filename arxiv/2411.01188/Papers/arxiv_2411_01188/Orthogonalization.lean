module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Zhang, David M. Cerna, Cezary
   Kaliszyk, "Learning Rules Explaining Interactive Theorem Proving Tactic Prediction",
   arXiv:2411.01188, https://arxiv.org/abs/2411.01188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01188.CIC
public import Papers.arxiv_2411_01188.CICConfluence
public import Papers.arxiv_2411_01188.ASTPredicates
public import Papers.arxiv_2411_01188.ILPSemantics

/-!
# Coq/CIC Tactic Hierarchy & Dataset Orthogonalization

This module formalizes Section 4.1 (`sec:ortho`, `main.tex:241-252`) together with the tactic
semantics illustrated in Sections 3.2 and 6 (`main.tex:180-191, 500-510`) of Zhang–Cerna–Kaliszyk,
*Learning Rules Explaining Interactive Theorem Proving Tactic Prediction* (`arXiv:2411.01188`).

Proof states $E \vdash g$ are modeled directly as Coq Calculus of Inductive Constructions (CIC)
sequents (`CICSequent`) over `CoqTerm` (`Papers.arxiv_2411_01188.CIC`). All five automation
tactics (`assumption`, `reflexivity`, `trivial`, `auto`, `intuition`) incorporate genuine CIC
features:

- Full $\beta\delta\iota$-conversion (`CICConv env`) in `assumption`, `reflexivity`, and
  `intuition`, alongside $\beta\iota$-conversion (`BetaIotaConv`, suppressing all $\delta$-unfolding
  such as `iff`, `not`, and user definitions) for the structural matching steps of `trivial` and
  `auto`.
- Dependent product introduction (`Π (x : A), B`) in `trivial`/`auto`/`intuition` and recursive
  non-dependent backward chaining (`applyHyp`) in `auto`/`intuition`.
- Genuine CIC inductive eliminators (`False_ind`, `False_rect`, `and_ind`, `or_ind`) in
  `intuition`, plus Leibniz equality rewriting (`eq_ind`, `eqElim`) as a modeling extension beyond
  standard Coq `intuition`.
- Full type-theoretic soundness (`closesByIntuition_sound`): every tactic-closed sequent yields an
  inhabiting CIC proof term `M` satisfying `CICDerivable env Γ M g` in `coqPTS`.

## Main results

- `closesByIntuition_sound`: every sequent in `intuitionSet env` (and hence `AS`, `R`, `T`, `AT`)
  has an explicit CIC proof term in `coqPTS`.
- `assumptionSet_ssubset_trivialSet` ($AS \subsetneq T$),
  `reflexivitySet_ssubset_trivialSet` ($R \subsetneq T$),
  `assumption_union_reflexivity_ssubset_trivial` ($AS \cup R \subsetneq T$),
  `trivialSet_ssubset_autoSet` ($T \subsetneq AT$), and
  `autoSet_ssubset_intuitionSet` ($AT \subsetneq I$) for `paperEnv`.
- `orthogonalize_idem`, `orthogonalize_eq_of_mem_autoSet`, `orthogonalize_mem_autoSet_cases`,
  `orthogonalize_disjoint_labels`: properties of `orthogonalize` (`main.tex:242-248`).
- `impEqRefl_end_to_end`, `hypOr_end_to_end`, `iffRefl_end_to_end`: end-to-end bridges connecting
  CIC tactic derivations, `orthogonalize`, and the Prolog Horn clauses in `ILPSemantics`.
-/

public section

namespace Papers.arxiv_2411_01188

open PaperLib.Computability.TypeTheory.PureTypeSystem

/-! ### CIC Sequents & Proof-State AST Translation -/

/-- A Coq/CIC named-hypothesis sequent $E \vdash g$ (`main.tex:139`) in newest-first order. -/
@[ext]
structure CICSequent : Type where
  /-- Named local hypotheses $E$. -/
  hyps : List (String × CoqTerm)
  /-- Goal type $g$. -/
  goal : CoqTerm
  deriving DecidableEq, Repr

/-- Extract the unnamed CIC typing context $\Gamma$ from a `CICSequent`. -/
@[expose]
def CICSequent.hypTypes (s : CICSequent) : List CoqTerm :=
  s.hyps.map Prod.snd

/-- Helper extracting hypothesis `0` from a 1-hypothesis sequent. -/
theorem hypTypes_singleton_get0 {n : String} {T g A : CoqTerm}
    (h : ({ hyps := [(n, T)], goal := g } : CICSequent).hypTypes[0]? = some A) :
    T = A := by
  cases h; rfl

/-- Helper ruling out out-of-bounds indices on a 1-hypothesis sequent. -/
theorem hypTypes_singleton_get_succ {n : String} {T g A : CoqTerm} {k : ℕ}
    (h : ({ hyps := [(n, T)], goal := g } : CICSequent).hypTypes[k + 1]? = some A) :
    False := by
  cases h

/-- Helper extracting hypothesis `0` from a 2-hypothesis sequent. -/
theorem hypTypes_pair_get0 {n₁ n₂ : String} {T₁ T₂ g A : CoqTerm}
    (h : ({ hyps := [(n₁, T₁), (n₂, T₂)], goal := g } : CICSequent).hypTypes[0]? = some A) :
    T₁ = A := by
  cases h; rfl

/-- Helper extracting hypothesis `1` from a 2-hypothesis sequent. -/
theorem hypTypes_pair_get1 {n₁ n₂ : String} {T₁ T₂ g A : CoqTerm}
    (h : ({ hyps := [(n₁, T₁), (n₂, T₂)], goal := g } : CICSequent).hypTypes[1]? = some A) :
    T₂ = A := by
  cases h; rfl

/-- Helper ruling out out-of-bounds indices on a 2-hypothesis sequent. -/
theorem hypTypes_pair_get_ge2 {n₁ n₂ : String} {T₁ T₂ g A : CoqTerm} {k : ℕ}
    (h : ({ hyps := [(n₁, T₁), (n₂, T₂)], goal := g } : CICSequent).hypTypes[k + 2]? = some A) :
    False := by
  cases h

/-- Exposed decimal digit string for kernel-reducible variable index rendering. -/
@[expose]
def decDigit (d : ℕ) : String :=
  match d with
  | 0 => "0"
  | 1 => "1"
  | 2 => "2"
  | 3 => "3"
  | 4 => "4"
  | 5 => "5"
  | 6 => "6"
  | 7 => "7"
  | 8 => "8"
  | _ => "9"

/-- Fuel-bounded structural decimal formatter for `ℕ`. -/
@[expose]
def decNatAux : ℕ → ℕ → String
  | 0, _ => ""
  | fuel + 1, n =>
    if n < 10 then decDigit n else decNatAux fuel (n / 10) ++ decDigit (n % 10)

/-- Exposed decimal string representation of a natural number. -/
@[expose]
def decNatString (n : ℕ) : String :=
  decNatAux (n + 1) n

/-- Translate a `CoqTerm` into a `TermAST CoqNode` matching Section 3 (`main.tex:156-203`). -/
@[expose]
def coqTermToAST : CoqTerm → TermAST CoqNode
  | .sort .prop => .node (.ident .constant "Prop") []
  | .sort (.type _) => .node (.ident .constant "Type") []
  | .var k => .node (.retainedCtor .rel) [.node (.ident .variable (decNatString k)) []]
  | .const .logicFalse => .node (.basicIdent .logicFalse) []
  | .const .logicTrue => .node (.basicIdent .logicTrue) []
  | .const .boolTrue => .node (.basicIdent .boolTrue) []
  | .const .boolFalse => .node (.basicIdent .boolFalse) []
  | .const .and => .node (.basicIdent .and) []
  | .const .or => .node (.basicIdent .or) []
  | .const .iff => .node (.basicIdent .iff) []
  | .const .not => .node (.basicIdent .not) []
  | .const .eq => .node (.basicIdent .eq) []
  | .const .bool => .node (.ident .inductiveType "bool") []
  | .const .nat => .node (.ident .inductiveType "nat") []
  | .const .natO => .node (.ident .constructor "O") []
  | .const .natS => .node (.ident .constructor "S") []
  | .const .trueI => .node (.ident .constructor "I") []
  | .const .conj => .node (.ident .constructor "conj") []
  | .const .orIntrol => .node (.ident .constructor "or_introl") []
  | .const .orIntror => .node (.ident .constructor "or_intror") []
  | .const .eqRefl => .node (.ident .constructor "eq_refl") []
  | .const .falseInd => .node (.ident .constant "False_ind") []
  | .const .falseRect => .node (.ident .constant "False_rect") []
  | .const .trueInd => .node (.ident .constant "True_ind") []
  | .const .trueRect => .node (.ident .constant "True_rect") []
  | .const .andInd => .node (.ident .constant "and_ind") []
  | .const .orInd => .node (.ident .constant "or_ind") []
  | .const .eqInd => .node (.ident .constant "eq_ind") []
  | .const .eqRect => .node (.ident .constant "eq_rect") []
  | .const .boolRect => .node (.ident .constant "bool_rect") []
  | .const .natRect => .node (.ident .constant "nat_rect") []
  | .const (.userInd s) => .node (.ident .inductiveType s) []
  | .const (.userCtor s) => .node (.ident .constructor s) []
  | .const (.userConst s) => .node (.ident .constant s) []
  | .app (.app (.app (.const .eq) _) x) y =>
    .node (.basicIdent .eq) [coqTermToAST x, coqTermToAST y]
  | .app (.app (.const .and) p) q =>
    .node (.basicIdent .and) [coqTermToAST p, coqTermToAST q]
  | .app (.app (.const .or) p) q =>
    .node (.basicIdent .or) [coqTermToAST p, coqTermToAST q]
  | .app (.app (.const .iff) p) q =>
    .node (.basicIdent .iff) [coqTermToAST p, coqTermToAST q]
  | .app (.const .not) p => .node (.basicIdent .not) [coqTermToAST p]
  | .app (.const .natS) n => .node (.ident .constructor "S") [coqTermToAST n]
  | .app M N => .node (.otherCtor "App") [coqTermToAST M, coqTermToAST N]
  | .lam A M => .node (.retainedCtor .lambda) [coqTermToAST A, coqTermToAST M]
  | .pi A B => .node (.retainedCtor .prod) [coqTermToAST A, coqTermToAST B]

/-- Translate a `CICSequent` into an AST `ProofState` with identifier `id`. -/
@[expose]
def CICSequent.toProofState (id : ℕ) (s : CICSequent) : ProofState where
  id := id
  hyps := s.hyps.map (fun h ↦ (h.1, coqTermToAST h.2))
  goal := coqTermToAST s.goal

/-! ### Operational Semantics of Coq/CIC Automation Tactics
(`main.tex:180-191, 241-252, 502-510`) -/

/-- `assumption` closes $\Gamma \vdash g$ if $g$ is well-sorted in $\Gamma$ and some context
entry $A$ at index $i$ is $\beta\delta\iota$-convertible (`CICConv env`) to $g$
(`main.tex:183, 244`). -/
@[expose]
def ClosesByAssumption (env : CoqEnv) (Γ : List CoqTerm) (g : CoqTerm) : Prop :=
  (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) ∧
  ∃ i A, Γ[i]? = some A ∧ CICConv env (shift (i + 1) 0 A) g

/-- `reflexivity` closes $\Gamma \vdash g$ if $g$ is $\beta\delta\iota$-convertible (`CICConv env`)
to `eq T lhs rhs` with `lhs` $\beta\delta\iota$-convertible to `rhs` (`main.tex:180, 244`). -/
@[expose]
def ClosesByReflexivity (env : CoqEnv) (Γ : List CoqTerm) (g : CoqTerm) : Prop :=
  (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) ∧
  ∃ T lhs rhs,
    CICDerivable env Γ T (.sort (.type 0)) ∧
    CICDerivable env Γ lhs T ∧
    CICConv env lhs rhs ∧
    CICConv env g (mkEq T lhs rhs)

/-- `trivial` introduces dependent products `Π (x : A), B` (under $\beta\iota$-conversion) and
attempts `assumption`, `reflexivity`, or `True`-introduction (`I`), without decomposing
conjunctions/disjunctions, chaining hypotheses, or unfolding `↔` (`main.tex:244-245, 502-507`). -/
inductive ClosesByTrivial (env : CoqEnv) : List CoqTerm → CoqTerm → Prop where
  /-- Close by a $\beta\delta\iota$-convertible hypothesis. -/
  | assumption {Γ g} : ClosesByAssumption env Γ g → ClosesByTrivial env Γ g
  /-- Close a $\beta\delta\iota$-convertible reflexive equality goal. -/
  | reflexivity {Γ g} : ClosesByReflexivity env Γ g → ClosesByTrivial env Γ g
  /-- Close `True` (up to $\beta\iota$-conversion). -/
  | verum {Γ g} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      BetaIotaConv g mkTrue →
      ClosesByTrivial env Γ g
  /-- Introduce a dependent product binder (`main.tex:503`). -/
  | impIntro {Γ g A B s₁ s₂ s₃} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      BetaIotaConv g (.pi A B) →
      coqPTS.rules s₁ s₂ s₃ →
      CICDerivable env Γ A (.sort s₁) →
      CICDerivable env (A :: Γ) B (.sort s₂) →
      ClosesByTrivial env (A :: Γ) B →
      ClosesByTrivial env Γ g

/-- `auto` extends `trivial` with conjunction introduction, disjunction introduction (`left`/
`right`), and recursive non-dependent backward chaining (`applyHyp`), using `BetaIotaConv`
(suppressing all $\delta$-unfolding of defined constants) (`main.tex:189-190, 244-245, 505-509`). -/
inductive ClosesByAuto (env : CoqEnv) : List CoqTerm → CoqTerm → Prop where
  /-- Close by a $\beta\delta\iota$-convertible hypothesis. -/
  | assumption {Γ g} : ClosesByAssumption env Γ g → ClosesByAuto env Γ g
  /-- Close a $\beta\delta\iota$-convertible reflexive equality goal. -/
  | reflexivity {Γ g} : ClosesByReflexivity env Γ g → ClosesByAuto env Γ g
  /-- Close `True` (up to $\beta\iota$-conversion). -/
  | verum {Γ g} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      BetaIotaConv g mkTrue →
      ClosesByAuto env Γ g
  /-- Introduce a dependent product binder. -/
  | impIntro {Γ g A B s₁ s₂ s₃} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      BetaIotaConv g (.pi A B) →
      coqPTS.rules s₁ s₂ s₃ →
      CICDerivable env Γ A (.sort s₁) →
      CICDerivable env (A :: Γ) B (.sort s₂) →
      ClosesByAuto env (A :: Γ) B →
      ClosesByAuto env Γ g
  /-- Split a conjunction goal via `conj`. -/
  | andIntro {Γ g p q} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      BetaIotaConv g (mkAnd p q) →
      CICDerivable env Γ p (.sort .prop) →
      CICDerivable env Γ q (.sort .prop) →
      ClosesByAuto env Γ p →
      ClosesByAuto env Γ q →
      ClosesByAuto env Γ g
  /-- Prove a disjunction via `or_introl` (`main.tex:506`). -/
  | orIntroL {Γ g p q} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      BetaIotaConv g (mkOr p q) →
      CICDerivable env Γ p (.sort .prop) →
      CICDerivable env Γ q (.sort .prop) →
      ClosesByAuto env Γ p →
      ClosesByAuto env Γ g
  /-- Prove a disjunction via `or_intror` (`main.tex:506`). -/
  | orIntroR {Γ g p q} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      BetaIotaConv g (mkOr p q) →
      CICDerivable env Γ p (.sort .prop) →
      CICDerivable env Γ q (.sort .prop) →
      ClosesByAuto env Γ q →
      ClosesByAuto env Γ g
  /-- Backward chaining on an implicational hypothesis (`main.tex:190`). -/
  | applyHyp {Γ g i H_ty A q} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      Γ[i]? = some H_ty →
      BetaIotaConv (shift (i + 1) 0 H_ty) (A.arrow q) →
      (∃ s' : CoqSort, CICDerivable env Γ (A.arrow q) (.sort s')) →
      BetaIotaConv q g →
      ClosesByAuto env Γ A →
      ClosesByAuto env Γ g

/-- `intuition` extends `auto` with full $\beta\delta\iota$-conversion (`CICConv`, unfolding
`iff` and `not`) and genuine CIC inductive elimination rules (`False_ind`, `False_rect`, `and_ind`,
`or_ind`), plus Leibniz equality rewriting (`eq_ind`, `eqElim`) as a modeling extension beyond
standard Coq `intuition` (`main.tex:508-509`). -/
inductive ClosesByIntuition (env : CoqEnv) : List CoqTerm → CoqTerm → Prop where
  /-- Close by a $\beta\delta\iota$-convertible hypothesis. -/
  | assumption {Γ g} : ClosesByAssumption env Γ g → ClosesByIntuition env Γ g
  /-- Close a $\beta\delta\iota$-convertible reflexive equality goal. -/
  | reflexivity {Γ g} : ClosesByReflexivity env Γ g → ClosesByIntuition env Γ g
  /-- Close `True` (up to $\beta\delta\iota$-conversion). -/
  | verum {Γ g} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      CICConv env g mkTrue →
      ClosesByIntuition env Γ g
  /-- Goal conversion under full $\beta\delta\iota$-convertibility (e.g. unfolding `iff`/`not`). -/
  | conv {Γ g g'} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      CICConv env g g' →
      ClosesByIntuition env Γ g' →
      ClosesByIntuition env Γ g
  /-- Introduce a dependent product binder. -/
  | impIntro {Γ g A B s₁ s₂ s₃} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      CICConv env g (.pi A B) →
      coqPTS.rules s₁ s₂ s₃ →
      CICDerivable env Γ A (.sort s₁) →
      CICDerivable env (A :: Γ) B (.sort s₂) →
      ClosesByIntuition env (A :: Γ) B →
      ClosesByIntuition env Γ g
  /-- Split a conjunction goal via `conj`. -/
  | andIntro {Γ g p q} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      CICConv env g (mkAnd p q) →
      CICDerivable env Γ p (.sort .prop) →
      CICDerivable env Γ q (.sort .prop) →
      ClosesByIntuition env Γ p →
      ClosesByIntuition env Γ q →
      ClosesByIntuition env Γ g
  /-- Prove a disjunction via `or_introl`. -/
  | orIntroL {Γ g p q} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      CICConv env g (mkOr p q) →
      CICDerivable env Γ p (.sort .prop) →
      CICDerivable env Γ q (.sort .prop) →
      ClosesByIntuition env Γ p →
      ClosesByIntuition env Γ g
  /-- Prove a disjunction via `or_intror`. -/
  | orIntroR {Γ g p q} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      CICConv env g (mkOr p q) →
      CICDerivable env Γ p (.sort .prop) →
      CICDerivable env Γ q (.sort .prop) →
      ClosesByIntuition env Γ q →
      ClosesByIntuition env Γ g
  /-- Backward chaining on an implicational hypothesis (up to $\beta\delta\iota$-conversion). -/
  | applyHyp {Γ g i H_ty A q} :
      (∃ s : CoqSort, CICDerivable env Γ g (.sort s)) →
      Γ[i]? = some H_ty →
      CICConv env (shift (i + 1) 0 H_ty) (A.arrow q) →
      (∃ s' : CoqSort, CICDerivable env Γ (A.arrow q) (.sort s')) →
      CICConv env q g →
      ClosesByIntuition env Γ A →
      ClosesByIntuition env Γ g
  /-- Eliminate a `False` hypothesis into `Prop` via `False_ind`. -/
  | falseInd {Γ g i H_ty} :
      CICDerivable env Γ g (.sort .prop) →
      Γ[i]? = some H_ty →
      CICConv env (shift (i + 1) 0 H_ty) mkFalse →
      ClosesByIntuition env Γ g
  /-- Eliminate a `False` hypothesis into `Type 0` via `False_rect`. -/
  | falseRect {Γ g i H_ty} :
      CICDerivable env Γ g (.sort (.type 0)) →
      Γ[i]? = some H_ty →
      CICConv env (shift (i + 1) 0 H_ty) mkFalse →
      ClosesByIntuition env Γ g
  /-- Eliminate a conjunction hypothesis `A ∧ B` via `and_ind`. -/
  | andElim {Γ g i H_ty A B} :
      CICDerivable env Γ g (.sort .prop) →
      Γ[i]? = some H_ty →
      CICConv env (shift (i + 1) 0 H_ty) (mkAnd A B) →
      CICDerivable env Γ A (.sort .prop) →
      CICDerivable env Γ B (.sort .prop) →
      ClosesByIntuition env (shift 1 0 B :: A :: Γ) (shift 2 0 g) →
      ClosesByIntuition env Γ g
  /-- Eliminate a disjunction hypothesis `A ∨ B` via `or_ind`. -/
  | orElim {Γ g i H_ty A B} :
      CICDerivable env Γ g (.sort .prop) →
      Γ[i]? = some H_ty →
      CICConv env (shift (i + 1) 0 H_ty) (mkOr A B) →
      CICDerivable env Γ A (.sort .prop) →
      CICDerivable env Γ B (.sort .prop) →
      ClosesByIntuition env (A :: Γ) (shift 1 0 g) →
      ClosesByIntuition env (B :: Γ) (shift 1 0 g) →
      ClosesByIntuition env Γ g
  /-- Rewrite along a Leibniz equality hypothesis `eq A x y` via `eq_ind` (modeling extension
  beyond standard Coq `intuition`). -/
  | eqElim {Γ g i H_ty A x y P} :
      CICDerivable env Γ g (.sort .prop) →
      Γ[i]? = some H_ty →
      CICConv env (shift (i + 1) 0 H_ty) (mkEq A x y) →
      CICDerivable env Γ A (.sort (.type 0)) →
      CICDerivable env Γ x A →
      CICDerivable env Γ y A →
      CICDerivable env Γ P (A.arrow (.sort .prop)) →
      CICConv env (.app P y) g →
      ClosesByIntuition env Γ (.app P x) →
      ClosesByIntuition env Γ g

/-- Every `ClosesByTrivial` proof is a `ClosesByAuto` proof. -/
theorem closesByAuto_of_trivial {env : CoqEnv} {Γ : List CoqTerm} {g : CoqTerm}
    (h : ClosesByTrivial env Γ g) : ClosesByAuto env Γ g := by
  induction h with
  | assumption ha => exact .assumption ha
  | reflexivity hr => exact .reflexivity hr
  | verum hs hc => exact .verum hs hc
  | impIntro hs hc hrul hA hB _ ih => exact .impIntro hs hc hrul hA hB ih

/-- Every `ClosesByAuto` proof is a `ClosesByIntuition` proof. -/
theorem closesByIntuition_of_auto {env : CoqEnv} {Γ : List CoqTerm} {g : CoqTerm}
    (h : ClosesByAuto env Γ g) : ClosesByIntuition env Γ g := by
  induction h with
  | assumption ha => exact .assumption ha
  | reflexivity hr => exact .reflexivity hr
  | verum hs hc => exact .verum hs (CICConv.of_betaIotaConv env hc)
  | impIntro hs hc hrul hA hB _ ih =>
    exact .impIntro hs (CICConv.of_betaIotaConv env hc) hrul hA hB ih
  | andIntro hs hc hp hq _ _ ih₁ ih₂ =>
    exact .andIntro hs (CICConv.of_betaIotaConv env hc) hp hq ih₁ ih₂
  | orIntroL hs hc hp hq _ ih =>
    exact .orIntroL hs (CICConv.of_betaIotaConv env hc) hp hq ih
  | orIntroR hs hc hp hq _ ih =>
    exact .orIntroR hs (CICConv.of_betaIotaConv env hc) hp hq ih
  | applyHyp hs hm hc1 hs' hc2 _ ih =>
    exact .applyHyp hs hm (CICConv.of_betaIotaConv env hc1) hs'
      (CICConv.of_betaIotaConv env hc2) ih

/-- **Full CIC Soundness Theorem**: every sequent closed by `ClosesByIntuition` (and hence by
`assumption`, `reflexivity`, `trivial`, or `auto`) admits a genuinely well-typed CIC proof term
`M` such that `CICDerivable env Γ M g`. -/
theorem closesByIntuition_sound {env : CoqEnv} {Γ : List CoqTerm} {g : CoqTerm}
    (h : ClosesByIntuition env Γ g) : ∃ M : CoqTerm, CICDerivable env Γ M g := by
  induction h with
  | assumption ha =>
    rcases ha with ⟨⟨s, hg⟩, i, A, hi, hc⟩
    exact ⟨.var i, .conv (CICValidCtx.var_idx hg.validCtx hi) hg hc⟩
  | reflexivity hr =>
    rcases hr with ⟨⟨s, hg⟩, T, lhs, rhs, hT, hlhs, hclr, hcg⟩
    have hEq_lr : CICConv env (mkEq T lhs lhs) (mkEq T lhs rhs) :=
      CompatConv.appRight hclr
    exact ⟨mkEqRefl T lhs, .conv (derivable_mkEqRefl hT hlhs) hg (hEq_lr.trans hcg.symm)⟩
  | verum hs hc =>
    rcases hs with ⟨s, hg⟩
    exact ⟨mkTrueI, .conv (derivable_mkTrueI hg.validCtx) hg hc.symm⟩
  | conv hs hc _ ih =>
    rcases hs with ⟨s, hg⟩
    rcases ih with ⟨M, hM⟩
    exact ⟨M, .conv hM hg hc.symm⟩
  | @impIntro Γ g A B s₁ s₂ s₃ hs hc hrul hA hB _ ih =>
    rcases hs with ⟨s, hg⟩
    rcases ih with ⟨M, hM⟩
    exact ⟨.lam A M, .conv (.lam hrul hA hB hM) hg hc.symm⟩
  | andIntro hs hc hp hq _ _ ih₁ ih₂ =>
    rcases hs with ⟨s, hg⟩
    rcases ih₁ with ⟨Mp, hMp⟩
    rcases ih₂ with ⟨Mq, hMq⟩
    exact ⟨mkConj _ _ Mp Mq, .conv (derivable_mkConj hp hq hMp hMq) hg hc.symm⟩
  | orIntroL hs hc hp hq _ ih =>
    rcases hs with ⟨s, hg⟩
    rcases ih with ⟨Mp, hMp⟩
    exact ⟨mkOrIntrol _ _ Mp, .conv (derivable_mkOrIntrol hp hq hMp) hg hc.symm⟩
  | orIntroR hs hc hp hq _ ih =>
    rcases hs with ⟨s, hg⟩
    rcases ih with ⟨Mq, hMq⟩
    exact ⟨mkOrIntror _ _ Mq, .conv (derivable_mkOrIntror hp hq hMq) hg hc.symm⟩
  | @applyHyp Γ g i H_ty A q hs hi hc1 hs' hc2 _ ih =>
    rcases hs with ⟨s, hg⟩
    rcases hs' with ⟨s', hAq⟩
    rcases ih with ⟨MA, hMA⟩
    have hvar := CICValidCtx.var_idx hg.validCtx hi
    have hfun := Derivable.conv hvar hAq hc1
    exact ⟨.app (.var i) MA, .conv (.arrow_app hfun hMA) hg hc2⟩
  | @falseInd Γ g i H_ty hg hi hc =>
    have hvar := CICValidCtx.var_idx hg.validCtx hi
    have hf := Derivable.conv hvar (derivable_mkFalse hg.validCtx) hc
    exact ⟨mkFalseInd g (.var i), derivable_mkFalseInd hg hf⟩
  | @falseRect Γ g i H_ty hg hi hc =>
    have hvar := CICValidCtx.var_idx hg.validCtx hi
    have hf := Derivable.conv hvar (derivable_mkFalse hg.validCtx) hc
    exact ⟨mkFalseRect g (.var i), derivable_mkFalseRect hg hf⟩
  | @andElim Γ g i H_ty A B hg hi hc hA hB _ ih =>
    rcases ih with ⟨body, hbody⟩
    have hvar := CICValidCtx.var_idx hg.validCtx hi
    have hand := Derivable.conv hvar (derivable_mkAnd hA hB) hc
    have hB₁ : CICDerivable env (A :: Γ) (shift 1 0 B) (.sort .prop) := by
      simpa using Derivable.weak hB hA
    have hg₁ : CICDerivable env (A :: Γ) (shift 1 0 g) (.sort .prop) := by
      simpa using Derivable.weak hg hA
    have hbody' :
        CICDerivable env (shift 1 0 B :: A :: Γ) body (shift 1 0 (shift 1 0 g)) := by
      simpa [shift_shift_add (Nat.zero_le _) (Nat.zero_le _)] using hbody
    have hinner := Derivable.arrow_lam (coqPTS_rules_prop .prop) hB₁ hg₁ hbody'
    have hBarrow : CICDerivable env Γ (B.arrow g) (.sort .prop) :=
      .arrow_pi (coqPTS_rules_prop .prop) hB hg
    have hinner' :
        CICDerivable env (A :: Γ) (.lam (shift 1 0 B) body) (shift 1 0 (B.arrow g)) := by
      simpa using hinner
    have hf := Derivable.arrow_lam (coqPTS_rules_prop .prop) hA hBarrow hinner'
    exact ⟨mkAndInd A B g (.lam A (.lam (shift 1 0 B) body)) (.var i),
      derivable_mkAndInd hA hB hg hf hand⟩
  | @orElim Γ g i H_ty A B hg hi hc hA hB _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨bodyL, hbodyL⟩
    rcases ih₂ with ⟨bodyR, hbodyR⟩
    have hvar := CICValidCtx.var_idx hg.validCtx hi
    have hor := Derivable.conv hvar (derivable_mkOr hA hB) hc
    have hf := Derivable.arrow_lam (coqPTS_rules_prop .prop) hA hg hbodyL
    have hgr := Derivable.arrow_lam (coqPTS_rules_prop .prop) hB hg hbodyR
    exact ⟨mkOrInd A B g (.lam A bodyL) (.lam B bodyR) (.var i),
      derivable_mkOrInd hA hB hg hf hgr hor⟩
  | @eqElim Γ g i H_ty A x y P hg hi hc hA hx hy hP hcg _ ih =>
    rcases ih with ⟨px, hpx⟩
    have hvar := CICValidCtx.var_idx hg.validCtx hi
    have heq := Derivable.conv hvar (derivable_mkEq hA hx hy) hc
    exact ⟨mkEqInd A x P px y (.var i),
      .conv (derivable_mkEqInd hA hx hP hpx hy heq) hg hcg⟩

/-! ### Tactic Sets $AS, R, T, AT, I$ (`main.tex:244-245, 502-509`) -/

/-- Set $AS$ of CIC proof states closable by `assumption` (`main.tex:244`). -/
@[expose]
def assumptionSet (env : CoqEnv) : Set CICSequent :=
  { s | ClosesByAssumption env s.hypTypes s.goal }

/-- Set $R$ of CIC proof states closable by `reflexivity` (`main.tex:244`). -/
@[expose]
def reflexivitySet (env : CoqEnv) : Set CICSequent :=
  { s | ClosesByReflexivity env s.hypTypes s.goal }

/-- Set $T$ of CIC proof states closable by `trivial` (`main.tex:244`). -/
@[expose]
def trivialSet (env : CoqEnv) : Set CICSequent :=
  { s | ClosesByTrivial env s.hypTypes s.goal }

/-- Set $AT$ of CIC proof states closable by `auto` (`main.tex:244`). -/
@[expose]
def autoSet (env : CoqEnv) : Set CICSequent :=
  { s | ClosesByAuto env s.hypTypes s.goal }

/-- Set $I$ of CIC proof states closable by `intuition` (`main.tex:508-509`). -/
@[expose]
def intuitionSet (env : CoqEnv) : Set CICSequent :=
  { s | ClosesByIntuition env s.hypTypes s.goal }

/-- Inclusion $AS \subseteq T$. -/
theorem assumptionSet_subset_trivialSet (env : CoqEnv) :
    assumptionSet env ⊆ trivialSet env :=
  fun _ hs ↦ ClosesByTrivial.assumption (env := env) hs

/-- Inclusion $R \subseteq T$. -/
theorem reflexivitySet_subset_trivialSet (env : CoqEnv) :
    reflexivitySet env ⊆ trivialSet env :=
  fun _ hs ↦ ClosesByTrivial.reflexivity (env := env) hs

/-- Inclusion $T \subseteq AT$. -/
theorem trivialSet_subset_autoSet (env : CoqEnv) :
    trivialSet env ⊆ autoSet env :=
  fun _ hs ↦ closesByAuto_of_trivial (env := env) hs

/-- Inclusion $AT \subseteq I$. -/
theorem autoSet_subset_intuitionSet (env : CoqEnv) :
    autoSet env ⊆ intuitionSet env :=
  fun _ hs ↦ closesByIntuition_of_auto (env := env) hs

/-- Soundness of $AT$: every CIC sequent in $AT$ has a well-typed CIC proof term in `coqPTS`. -/
theorem derivableIn_of_mem_autoSet {env : CoqEnv} {s : CICSequent} (hs : s ∈ autoSet env) :
    ∃ M : CoqTerm, CICDerivable env s.hypTypes M s.goal :=
  closesByIntuition_sound (closesByIntuition_of_auto hs)

/-! ### Paper Global Environment & Exact CIC Witness Sequents
(`main.tex:181, 184, 190, 502-509`) -/

/-- Canonical Coq global environment for the paper's proof states (`A, B, C : Prop`,
`x, y : nat`, `P, Q : nat → Prop`, `T : Type 0`), with no extra user $\delta$-reductions. -/
@[expose]
def paperEnv : CoqEnv where
  userIndType := fun _ ↦ none
  userCtorType := fun _ ↦ none
  userConstType := fun
    | "T" => some (.sort (.type 0))
    | "A" | "B" | "C" => some (.sort .prop)
    | "x" | "y" => some (.const .nat)
    | "P" | "Q" => some (Term.arrow (.const .nat) (.sort .prop))
    | _ => none
  userConstDef := fun _ ↦ none
  userConstDef_closed := fun _ _ h ↦ by cases h

/-- User constants in `paperEnv` have no $\delta$-unfolding rules. -/
theorem paperEnv_noDelta (s : String) (body : CoqTerm) :
    ¬ DeltaDef paperEnv (.userConst s) body := by
  intro hd
  cases hd with
  | user hu => simp [paperEnv] at hu

/-- Derive a constant `s` declared in `paperEnv` in any valid context. -/
theorem paperEnv_const {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ)
    {s : String} {T : CoqTerm} {u_s : CoqSort}
    (hsig : paperEnv.userConstType s = some T) (hT : CICDerivable paperEnv [] T (.sort u_s)) :
    CICDerivable paperEnv Γ (.const (.userConst s)) (shift Γ.length 0 T) :=
  ValidCtx.const hvc (c := .userConst s) (A := T) (s := u_s) hsig hT

/-- `Prop : Type 0` in `paperEnv`. -/
theorem paperEnv_Prop0 : CICDerivable paperEnv [] (.sort .prop) (.sort (.type 0)) :=
  .sort coqPTS_axioms_prop

/-- `nat : Type 0` in `paperEnv`. -/
theorem paperEnv_Nat0 : CICDerivable paperEnv [] (.const .nat) (.sort (.type 0)) :=
  .const (c := CoqConst.nat) (A := .sort (.type 0)) (s := CoqSort.type 1) rfl
    (.sort (coqPTS_axioms_type 0))

/-- `bool : Type 0` in `paperEnv`. -/
theorem paperEnv_Bool0 : CICDerivable paperEnv [] (.const .bool) (.sort (.type 0)) :=
  .const (c := CoqConst.bool) (A := .sort (.type 0)) (s := CoqSort.type 1) rfl
    (.sort (coqPTS_axioms_type 0))

/-- `(nat → Prop) : Type 0` in `paperEnv`. -/
theorem paperEnv_NatProp0 :
    CICDerivable paperEnv [] (Term.arrow (.const .nat) (.sort .prop)) (.sort (.type 0)) :=
  .arrow_pi (coqPTS_rules_type 0 0) paperEnv_Nat0 paperEnv_Prop0

/-- `A : Prop` in any valid `paperEnv` context. -/
theorem paperEnv_A {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.const (.userConst "A")) (.sort .prop) := by
  simpa using paperEnv_const hvc (s := "A") rfl paperEnv_Prop0

/-- `B : Prop` in any valid `paperEnv` context. -/
theorem paperEnv_B {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.const (.userConst "B")) (.sort .prop) := by
  simpa using paperEnv_const hvc (s := "B") rfl paperEnv_Prop0

/-- `x : nat` in any valid `paperEnv` context. -/
theorem paperEnv_x {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.const (.userConst "x")) (.const .nat) := by
  simpa using paperEnv_const hvc (s := "x") rfl paperEnv_Nat0

/-- `y : nat` in any valid `paperEnv` context. -/
theorem paperEnv_y {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.const (.userConst "y")) (.const .nat) := by
  simpa using paperEnv_const hvc (s := "y") rfl paperEnv_Nat0

/-- `P : nat → Prop` in any valid `paperEnv` context. -/
theorem paperEnv_P {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.const (.userConst "P"))
      (Term.arrow (.const .nat) (.sort .prop)) := by
  simpa using paperEnv_const hvc (s := "P") rfl paperEnv_NatProp0

/-- `Q : nat → Prop` in any valid `paperEnv` context. -/
theorem paperEnv_Q {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.const (.userConst "Q"))
      (Term.arrow (.const .nat) (.sort .prop)) := by
  simpa using paperEnv_const hvc (s := "Q") rfl paperEnv_NatProp0

/-- `P x : Prop` in any valid `paperEnv` context. -/
theorem paperEnv_Px {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.app (.const (.userConst "P")) (.const (.userConst "x")))
      (.sort .prop) :=
  .arrow_app (paperEnv_P hvc) (paperEnv_x hvc)

/-- `P y : Prop` in any valid `paperEnv` context. -/
theorem paperEnv_Py {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.app (.const (.userConst "P")) (.const (.userConst "y")))
      (.sort .prop) :=
  .arrow_app (paperEnv_P hvc) (paperEnv_y hvc)

/-- `Q x : Prop` in any valid `paperEnv` context. -/
theorem paperEnv_Qx {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.app (.const (.userConst "Q")) (.const (.userConst "x")))
      (.sort .prop) :=
  .arrow_app (paperEnv_Q hvc) (paperEnv_x hvc)

/-- `nat : Type 0` in any valid `paperEnv` context. -/
theorem paperEnv_nat {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.const .nat) (.sort (.type 0)) := by
  simpa using CICValidCtx.coreConst' hvc (c := .nat) (T := .sort (.type 0)) rfl

/-- `bool : Type 0` in any valid `paperEnv` context. -/
theorem paperEnv_bool {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.const .bool) (.sort (.type 0)) := by
  simpa using CICValidCtx.coreConst' hvc (c := .bool) (T := .sort (.type 0)) rfl

/-- `O : nat` in any valid `paperEnv` context. -/
theorem paperEnv_natO {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.const .natO) (.const .nat) := by
  simpa using CICValidCtx.coreConst' hvc (c := .natO) (T := .const .nat) rfl

/-- `S : nat → nat` in any valid `paperEnv` context. -/
theorem paperEnv_natS {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.const .natS) (Term.arrow (.const .nat) (.const .nat)) := by
  simpa using CICValidCtx.coreConst' hvc (c := .natS)
    (T := Term.arrow (.const .nat) (.const .nat)) rfl

/-- `true : bool` in any valid `paperEnv` context. -/
theorem paperEnv_boolTrue {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.const .boolTrue) (.const .bool) := by
  simpa using CICValidCtx.coreConst' hvc (c := .boolTrue) (T := .const .bool) rfl

/-- `false : bool` in any valid `paperEnv` context. -/
theorem paperEnv_boolFalse {Γ : List CoqTerm} (hvc : CICValidCtx paperEnv Γ) :
    CICDerivable paperEnv Γ (.const .boolFalse) (.const .bool) := by
  simpa using CICValidCtx.coreConst' hvc (c := .boolFalse) (T := .const .bool) rfl

/-- Normal-form helper for user constants in `paperEnv`. -/
theorem isNF_userConst (allowDelta : Bool) (s : String) :
    Relation.IsNormalForm (CICRed allowDelta paperEnv) (.const (.userConst s)) :=
  isNormalForm_cicRed_const (paperEnv_noDelta s)

/-- Normal-form helper for `nat` in `paperEnv`. -/
theorem isNF_nat (allowDelta : Bool) :
    Relation.IsNormalForm (CICRed allowDelta paperEnv) (.const .nat) :=
  isNormalForm_cicRed_const (fun _ hd ↦ by cases hd)

/-- Normal-form helper for `P x` in `paperEnv`. -/
theorem isNF_Px (allowDelta : Bool) :
    Relation.IsNormalForm (CICRed allowDelta paperEnv)
      (.app (.const (.userConst "P")) (.const (.userConst "x"))) :=
  isNormalForm_cicRed_app_userConst (paperEnv_noDelta "P") (isNF_userConst allowDelta "x")

/-- Normal-form helper for `P y` in `paperEnv`. -/
theorem isNF_Py (allowDelta : Bool) :
    Relation.IsNormalForm (CICRed allowDelta paperEnv)
      (.app (.const (.userConst "P")) (.const (.userConst "y"))) :=
  isNormalForm_cicRed_app_userConst (paperEnv_noDelta "P") (isNF_userConst allowDelta "y")

/-- Normal-form helper for `Q x` in `paperEnv`. -/
theorem isNF_Qx (allowDelta : Bool) :
    Relation.IsNormalForm (CICRed allowDelta paperEnv)
      (.app (.const (.userConst "Q")) (.const (.userConst "x"))) :=
  isNormalForm_cicRed_app_userConst (paperEnv_noDelta "Q") (isNF_userConst allowDelta "x")

/-- Normal-form helper for non-dependent arrows `A → B` in `paperEnv`. -/
theorem isNF_arrow (allowDelta : Bool) {A B : CoqTerm}
    (hA : Relation.IsNormalForm (CICRed allowDelta paperEnv) A)
    (hB : Relation.IsNormalForm (CICRed allowDelta paperEnv) (shift 1 0 B)) :
    Relation.IsNormalForm (CICRed allowDelta paperEnv) (Term.arrow A B) :=
  isNormalForm_cicRed_pi hA hB

/-- User proposition atom `A`. -/
abbrev uA : CoqTerm := .const (.userConst "A")
/-- User proposition atom `B`. -/
abbrev uB : CoqTerm := .const (.userConst "B")
/-- User predicate `P`. -/
abbrev uP : CoqTerm := .const (.userConst "P")
/-- User predicate `Q`. -/
abbrev uQ : CoqTerm := .const (.userConst "Q")
/-- User variable/constant `x`. -/
abbrev ux : CoqTerm := .const (.userConst "x")
/-- User variable/constant `y`. -/
abbrev uy : CoqTerm := .const (.userConst "y")
/-- Atomic application `P x`. -/
abbrev uPx : CoqTerm := .app uP ux
/-- Atomic application `P y`. -/
abbrev uPy : CoqTerm := .app uP uy
/-- Atomic application `Q x`. -/
abbrev uQx : CoqTerm := .app uQ ux

theorem shift_uA (d c : ℕ) : shift d c uA = uA := by simp [uA]
theorem shift_uB (d c : ℕ) : shift d c uB = uB := by simp [uB]
theorem shift_uP (d c : ℕ) : shift d c uP = uP := by simp [uP]
theorem shift_uQ (d c : ℕ) : shift d c uQ = uQ := by simp [uQ]
theorem shift_ux (d c : ℕ) : shift d c ux = ux := by simp [ux]
theorem shift_uy (d c : ℕ) : shift d c uy = uy := by simp [uy]
theorem shift_uPx (d c : ℕ) : shift d c uPx = uPx := by simp [uPx]
theorem shift_uPy (d c : ℕ) : shift d c uPy = uPy := by simp [uPy]
theorem shift_uQx (d c : ℕ) : shift d c uQx = uQx := by simp [uQx]

theorem uPx_ne_uQx : uPx ≠ uQx := by
  intro h
  injection h with h1 _
  injection h1 with h2
  injection h2 with h3
  exact absurd h3 (by decide)

theorem uPx_ne_uPy : uPx ≠ uPy := by
  intro h
  injection h with _ h1
  injection h1 with h2
  injection h2 with h3
  exact absurd h3 (by decide)

theorem mkAnd_uA_uB_ne : mkAnd uA uB ≠ mkAnd uB uA := by
  intro h
  injection h with _ h1
  injection h1 with h2
  injection h2 with h3
  exact absurd h3 (by decide)

theorem mkOr_uA_uB_ne : mkOr uA uB ≠ mkOr uB uA := by
  intro h
  injection h with _ h1
  injection h1 with h2
  injection h2 with h3
  exact absurd h3 (by decide)

/-- Sequent $H_1 : Q\,x, H_2 : P\,x \to Q\,x \vdash Q\,x$ (`main.tex:184`), closable by
`assumption` (and `trivial`/`auto`), not by `reflexivity`. -/
abbrev assumptionWitnessSequent : CICSequent where
  hyps := [("H1", uQx), ("H2", Term.arrow uPx uQx)]
  goal := uQx

/-- Sequent $\emptyset \vdash x =_{\mathrm{nat}} x$ (`main.tex:181`), closable by `reflexivity`
(and `trivial`/`auto`), not by `assumption`. -/
abbrev reflWitnessSequent : CICSequent where
  hyps := []
  goal := mkEq (.const .nat) ux ux

/-- Sequent $\emptyset \vdash A \to B =_{\mathrm{Prop}} B$ (`main.tex:502`), closable by `trivial`
(and `auto`), but by neither `assumption` nor `reflexivity`. -/
abbrev impEqReflSequent : CICSequent where
  hyps := []
  goal := Term.arrow uA (mkEq (.sort .prop) uB uB)

/-- Sequent $H : B \vdash A \lor B$ (`main.tex:505`), closable by `auto`, not by `trivial`. -/
abbrev hypOrSequent : CICSequent where
  hyps := [("H", uB)]
  goal := mkOr uA uB

/-- Sequent $\emptyset \vdash A \leftrightarrow A$ (`main.tex:508`), closable by `intuition`, not
by `auto`. -/
abbrev iffReflSequent : CICSequent where
  hyps := []
  goal := mkIff uA uA

/-! ### Strict Tactic Hierarchy Theorems (`main.tex:245, 502-509`) -/

private theorem isNF_emptyUserConst (s : String) :
    Relation.IsNormalForm (CICRed false emptyCoqEnv) (.const (.userConst s)) :=
  isNormalForm_cicRed_const (fun _ hd ↦ by cases hd with | user hu => cases hu)

private theorem impEqRefl_mem_trivialSet : impEqReflSequent ∈ trivialSet paperEnv := by
  have hA0 := paperEnv_A .nil
  have hvc1 : CICValidCtx paperEnv [uA] := .cons .nil hA0
  have hEqB := derivable_mkEq paperEnv_Prop0 (paperEnv_B .nil) (paperEnv_B .nil)
  have hGoal : CICDerivable paperEnv [] impEqReflSequent.goal (.sort .prop) :=
    .arrow_pi (coqPTS_rules_prop .prop) hA0 hEqB
  have hEqB1 : CICDerivable paperEnv [uA] (mkEq (.sort .prop) uB uB) (.sort .prop) := by
    simpa only [shift_mkEq, shift_sort, shift_uB] using Derivable.weak hEqB hA0
  refine .impIntro ⟨.prop, hGoal⟩ (CompatConv.refl _ _) (coqPTS_rules_prop .prop) hA0 hEqB1 ?_
  exact .reflexivity ⟨⟨.prop, hEqB1⟩, .sort .prop, uB, uB,
    (by simpa only [shift_sort] using Derivable.weak paperEnv_Prop0 hA0 :
      CICDerivable paperEnv [uA] (.sort .prop) (.sort (.type 0))),
    paperEnv_B hvc1, CompatConv.refl _ _, CompatConv.refl _ _⟩

private theorem impEqRefl_not_mem_assumptionSet :
    impEqReflSequent ∉ assumptionSet paperEnv := by
  intro ⟨_, _, _, hi, _⟩
  cases hi

private theorem impEqRefl_not_mem_reflexivitySet :
    impEqReflSequent ∉ reflexivitySet paperEnv := by
  intro ⟨_, _, _, _, _, _, _, hcg⟩
  have hnf : Relation.IsNormalForm (CICRed true paperEnv) impEqReflSequent.goal :=
    isNormalForm_cicRed_pi (isNF_userConst true "A")
      (by
        simpa only [shift_mkEq, shift_sort, shift_uB] using isNormalForm_cicRed_mkEq
          (isNormalForm_cicRed_sort true paperEnv .prop)
          (isNF_userConst true "B") (isNF_userConst true "B"))
  rcases reflTransGen_cicRed_mkEq (hcg.reflTransGen_of_isNormalForm_left hnf) with
    ⟨_, _, _, heq⟩
  cases heq

/-- **Strict inclusion $AS \subsetneq T$ (`main.tex:245`)**: `assumption` is strictly weaker than
`trivial`, witnessed by $\emptyset \vdash x =_{\mathrm{nat}} x$ (`main.tex:181`). -/
theorem assumptionSet_ssubset_trivialSet :
    assumptionSet paperEnv ⊂ trivialSet paperEnv := by
  refine ⟨assumptionSet_subset_trivialSet paperEnv, fun hsub ↦ ?_⟩
  have hR : reflWitnessSequent ∈ reflexivitySet paperEnv :=
    ⟨⟨.prop, derivable_mkEq paperEnv_Nat0 (paperEnv_x .nil) (paperEnv_x .nil)⟩,
      .const .nat, ux, ux, paperEnv_Nat0, paperEnv_x .nil, CompatConv.refl _ _,
      CompatConv.refl _ _⟩
  have hT : reflWitnessSequent ∈ trivialSet paperEnv := .reflexivity hR
  rcases hsub hT with ⟨_, _, _, hi, _⟩
  cases hi

/-- **Strict inclusion $R \subsetneq T$ (`main.tex:245`)**: `reflexivity` is strictly weaker than
`trivial`, witnessed by $H_1 : Q\,x, H_2 : P\,x \to Q\,x \vdash Q\,x$ (`main.tex:184`). -/
theorem reflexivitySet_ssubset_trivialSet :
    reflexivitySet paperEnv ⊂ trivialSet paperEnv := by
  refine ⟨reflexivitySet_subset_trivialSet paperEnv, fun hsub ↦ ?_⟩
  have hPQ0 : CICDerivable paperEnv [] (Term.arrow uPx uQx) (.sort .prop) :=
    .arrow_pi (coqPTS_rules_prop .prop) (paperEnv_Px .nil) (paperEnv_Qx .nil)
  have hvc1 : CICValidCtx paperEnv [Term.arrow uPx uQx] := .cons .nil hPQ0
  have hvc2 : CICValidCtx paperEnv [uQx, Term.arrow uPx uQx] := .cons hvc1 (paperEnv_Qx hvc1)
  have hA : assumptionWitnessSequent ∈ assumptionSet paperEnv :=
    ⟨⟨.prop, paperEnv_Qx hvc2⟩, 0, uQx, rfl, CompatConv.refl _ _⟩
  have hR : assumptionWitnessSequent ∈ reflexivitySet paperEnv := hsub (.assumption hA)
  rcases hR with ⟨_, _, _, _, _, _, _, hcg⟩
  rcases reflTransGen_cicRed_mkEq (hcg.reflTransGen_of_isNormalForm_left (isNF_Qx true)) with
    ⟨_, _, _, heq⟩
  cases heq

/-- **Stronger strict inclusion $AS \cup R \subsetneq T$**: `trivial` strictly extends the union
of `assumption` and `reflexivity`, witnessed by $\emptyset \vdash A \to B =_{\mathrm{Prop}} B$
(`main.tex:502-504`). -/
theorem assumption_union_reflexivity_ssubset_trivial :
    assumptionSet paperEnv ∪ reflexivitySet paperEnv ⊂ trivialSet paperEnv := by
  refine ⟨Set.union_subset (assumptionSet_subset_trivialSet paperEnv)
    (reflexivitySet_subset_trivialSet paperEnv), fun hsub ↦ ?_⟩
  rcases hsub impEqRefl_mem_trivialSet with hA | hR
  · exact impEqRefl_not_mem_assumptionSet hA
  · exact impEqRefl_not_mem_reflexivitySet hR

private theorem hypOr_mem_autoSet : hypOrSequent ∈ autoSet paperEnv := by
  have hB0 := paperEnv_B .nil
  have hvc1 : CICValidCtx paperEnv [uB] := .cons .nil hB0
  have hOr1 := derivable_mkOr (paperEnv_A hvc1) (paperEnv_B hvc1)
  refine .orIntroR ⟨.prop, hOr1⟩ (CompatConv.refl _ _) (paperEnv_A hvc1) (paperEnv_B hvc1) ?_
  exact .assumption ⟨⟨.prop, paperEnv_B hvc1⟩, 0, uB, rfl, CompatConv.refl _ _⟩

private theorem hypOr_not_mem_trivialSet : hypOrSequent ∉ trivialSet paperEnv := by
  intro hT
  have hnf := isNormalForm_cicRed_mkOr (isNF_emptyUserConst "A") (isNF_emptyUserConst "B")
  cases hT with
  | assumption ha =>
    rcases ha with ⟨_, i, A, hi, hc⟩
    rcases i with _ | _
    · simp only [CICSequent.hypTypes, List.map_cons, List.getElem?_cons_zero,
        Option.some.injEq] at hi
      subst hi
      have heq := CICConv.eq_of_isNormalForm hc (isNF_userConst true "B")
        (isNormalForm_cicRed_mkOr (isNF_userConst true "A") (isNF_userConst true "B"))
      cases heq
    · cases hi
  | reflexivity hr =>
    rcases hr with ⟨_, _, _, _, _, _, _, hcg⟩
    have hnf' := isNormalForm_cicRed_mkOr (isNF_userConst true "A") (isNF_userConst true "B")
    rcases reflTransGen_cicRed_mkEq (hcg.reflTransGen_of_isNormalForm_left hnf') with
      ⟨_, _, _, heq⟩
    cases heq
  | verum _ hc =>
    have heq := reflTransGen_cicRed_const_eq (fun _ hd ↦ by cases hd)
      (hc.reflTransGen_of_isNormalForm_left hnf)
    cases heq
  | impIntro _ hc _ _ _ _ =>
    rcases reflTransGen_cicRed_pi_head (hc.reflTransGen_of_isNormalForm_left hnf) with
      ⟨_, _, heq⟩
    cases heq

/-- **Strict inclusion $T \subsetneq AT$ (`main.tex:245`)**: `trivial` is strictly weaker than
`auto`, witnessed by $H : B \vdash A \lor B$ (`main.tex:505-507`). -/
theorem trivialSet_ssubset_autoSet :
    trivialSet paperEnv ⊂ autoSet paperEnv :=
  ⟨trivialSet_subset_autoSet paperEnv, fun hsub ↦ hypOr_not_mem_trivialSet (hsub hypOr_mem_autoSet)⟩

private theorem iffRefl_mem_intuitionSet : iffReflSequent ∈ intuitionSet paperEnv := by
  have hA0 := paperEnv_A .nil
  have hiffc : CICDerivable paperEnv [] (.const .iff)
      (Term.arrow (.sort .prop) (Term.arrow (.sort .prop) (.sort .prop))) := by
    simpa using CICValidCtx.coreConst' .nil (c := .iff) (T := _) rfl
  have hiffAA : CICDerivable paperEnv [] (mkIff uA uA) (.sort .prop) :=
    .arrow_app (.arrow_app hiffc hA0) hA0
  have hconv : CICConv paperEnv (mkIff uA uA) (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) :=
    cicConv_iff_mkAnd paperEnv uA uA
  have hAA : CICDerivable paperEnv [] (Term.arrow uA uA) (.sort .prop) :=
    .arrow_pi (coqPTS_rules_prop .prop) hA0 hA0
  have hvc1 : CICValidCtx paperEnv [uA] := .cons .nil hA0
  have hImp : ClosesByIntuition paperEnv [] (Term.arrow uA uA) :=
    .impIntro ⟨.prop, hAA⟩ (CompatConv.refl _ _) (coqPTS_rules_prop .prop) hA0 (paperEnv_A hvc1)
      (.assumption ⟨⟨.prop, paperEnv_A hvc1⟩, 0, uA, rfl, CompatConv.refl _ _⟩)
  exact .conv ⟨.prop, hiffAA⟩ hconv
    (.andIntro ⟨.prop, derivable_mkAnd hAA hAA⟩ (CompatConv.refl _ _) hAA hAA hImp hImp)

private theorem iffRefl_not_mem_autoSet : iffReflSequent ∉ autoSet paperEnv := by
  intro hAT
  have hnf0 : Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkIff uA uA) :=
    isNormalForm_betaIota_mkIff (isNF_emptyUserConst "A") (isNF_emptyUserConst "A")
  cases hAT with
  | assumption ha =>
    rcases ha with ⟨_, _, _, hi, _⟩
    cases hi
  | reflexivity hr =>
    rcases hr with ⟨_, _, _, _, _, _, _, hcg⟩
    have hdelta : CICConv paperEnv (mkIff uA uA)
        (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) :=
      cicConv_iff_mkAnd paperEnv uA uA
    have hnfAnd : Relation.IsNormalForm (CICRed true paperEnv)
        (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) :=
      isNormalForm_cicRed_mkAnd
        (isNF_arrow true (isNF_userConst true "A") (isNF_userConst true "A"))
        (isNF_arrow true (isNF_userConst true "A") (isNF_userConst true "A"))
    have hconvAnd : CICConv paperEnv (mkAnd (Term.arrow uA uA) (Term.arrow uA uA)) _ :=
      CompatConv.trans (CompatConv.symm hdelta) hcg
    rcases reflTransGen_cicRed_mkEq
        (CICConv.reflTransGen_of_isNormalForm_left hconvAnd hnfAnd) with
      ⟨_, _, _, heq⟩
    cases heq
  | verum _ hc =>
    have heq := reflTransGen_cicRed_const_eq (fun _ hd ↦ by cases hd)
      (hc.reflTransGen_of_isNormalForm_left hnf0)
    cases heq
  | impIntro _ hc _ _ _ _ =>
    rcases reflTransGen_cicRed_pi_head (hc.reflTransGen_of_isNormalForm_left hnf0) with
      ⟨_, _, heq⟩
    cases heq
  | andIntro _ hc _ _ _ _ =>
    rcases reflTransGen_cicRed_mkAnd (hc.reflTransGen_of_isNormalForm_left hnf0) with
      ⟨_, _, heq⟩
    cases heq
  | orIntroL _ hc _ _ _ =>
    rcases reflTransGen_cicRed_mkOr (hc.reflTransGen_of_isNormalForm_left hnf0) with
      ⟨_, _, heq⟩
    cases heq
  | orIntroR _ hc _ _ _ =>
    rcases reflTransGen_cicRed_mkOr (hc.reflTransGen_of_isNormalForm_left hnf0) with
      ⟨_, _, heq⟩
    cases heq
  | applyHyp _ hi _ _ _ _ => cases hi

/-- **Strict inclusion $AT \subsetneq I$ (`main.tex:508-509`)**: `auto` is strictly weaker than
`intuition`, witnessed by $\emptyset \vdash A \leftrightarrow A$. -/
theorem autoSet_ssubset_intuitionSet :
    autoSet paperEnv ⊂ intuitionSet paperEnv :=
  ⟨autoSet_subset_intuitionSet paperEnv,
    fun hsub ↦ iffRefl_not_mem_autoSet (hsub iffRefl_mem_intuitionSet)⟩

/-! ### Orthogonalization Procedure (`main.tex:246-248`) -/

/-- **Orthogonalization operator (`main.tex:246-248`)**: sequentially tries `assumption`,
`reflexivity`, `trivial`, and `auto` on CIC proof state `s` relative to global environment `env`;
replaces `t` with the first automation tactic that closes `s`, and preserves `t` if none of the
four tactics closes `s`. -/
noncomputable def orthogonalize (env : CoqEnv) (s : CICSequent) (t : String) : String :=
  @ite _ (s ∈ assumptionSet env) (Classical.propDecidable _) "assumption"
    (@ite _ (s ∈ reflexivitySet env) (Classical.propDecidable _) "reflexivity"
      (@ite _ (s ∈ trivialSet env) (Classical.propDecidable _) "trivial"
        (@ite _ (s ∈ autoSet env) (Classical.propDecidable _) "auto" t)))

/-- Orthogonalization maps every proof state in $AS$ to `"assumption"`. -/
theorem orthogonalize_of_mem_assumptionSet {env : CoqEnv} {s : CICSequent} (t : String)
    (h : s ∈ assumptionSet env) : orthogonalize env s t = "assumption" := by
  unfold orthogonalize
  simp only [h, ↓reduceIte]

/-- Orthogonalization maps every proof state in $R \setminus AS$ to `"reflexivity"`. -/
theorem orthogonalize_of_mem_reflexivitySet {env : CoqEnv} {s : CICSequent} (t : String)
    (hA : s ∉ assumptionSet env) (hR : s ∈ reflexivitySet env) :
    orthogonalize env s t = "reflexivity" := by
  unfold orthogonalize
  simp only [hA, hR, ↓reduceIte]

/-- Orthogonalization maps every proof state in $T \setminus (AS \cup R)$ to `"trivial"`. -/
theorem orthogonalize_of_mem_trivialSet {env : CoqEnv} {s : CICSequent} (t : String)
    (hA : s ∉ assumptionSet env) (hR : s ∉ reflexivitySet env) (hT : s ∈ trivialSet env) :
    orthogonalize env s t = "trivial" := by
  unfold orthogonalize
  simp only [hA, hR, hT, ↓reduceIte]

/-- Orthogonalization maps every proof state in $AT \setminus T$ to `"auto"`. -/
theorem orthogonalize_of_mem_autoSet {env : CoqEnv} {s : CICSequent} (t : String)
    (hT : s ∉ trivialSet env) (hAT : s ∈ autoSet env) :
    orthogonalize env s t = "auto" := by
  have hA : s ∉ assumptionSet env := fun h ↦ hT (assumptionSet_subset_trivialSet env h)
  have hR : s ∉ reflexivitySet env := fun h ↦ hT (reflexivitySet_subset_trivialSet env h)
  unfold orthogonalize
  simp only [hA, hR, hT, hAT, ↓reduceIte]

/-- Orthogonalization preserves the original tactic `t` outside $AT$ (`main.tex:248`). -/
theorem orthogonalize_of_not_mem_autoSet {env : CoqEnv} {s : CICSequent} (t : String)
    (hAT : s ∉ autoSet env) : orthogonalize env s t = t := by
  have hT : s ∉ trivialSet env := fun h ↦ hAT (trivialSet_subset_autoSet env h)
  have hA : s ∉ assumptionSet env := fun h ↦ hT (assumptionSet_subset_trivialSet env h)
  have hR : s ∉ reflexivitySet env := fun h ↦ hT (reflexivitySet_subset_trivialSet env h)
  unfold orthogonalize
  simp only [hA, hR, hT, hAT, ↓reduceIte]

/-- **Ambiguity elimination (`main.tex:242`)**: on every proof state closable by `auto` ($AT$),
`orthogonalize` assigns a canonical tactic independent of the originally recorded tactic `t`. -/
theorem orthogonalize_eq_of_mem_autoSet {env : CoqEnv} {s : CICSequent}
    (hs : s ∈ autoSet env) (t₁ t₂ : String) :
    orthogonalize env s t₁ = orthogonalize env s t₂ := by
  classical
  by_cases hA : s ∈ assumptionSet env
  · rw [orthogonalize_of_mem_assumptionSet t₁ hA, orthogonalize_of_mem_assumptionSet t₂ hA]
  · by_cases hR : s ∈ reflexivitySet env
    · rw [orthogonalize_of_mem_reflexivitySet t₁ hA hR,
        orthogonalize_of_mem_reflexivitySet t₂ hA hR]
    · by_cases hT : s ∈ trivialSet env
      · rw [orthogonalize_of_mem_trivialSet t₁ hA hR hT,
          orthogonalize_of_mem_trivialSet t₂ hA hR hT]
      · rw [orthogonalize_of_mem_autoSet t₁ hT hs, orthogonalize_of_mem_autoSet t₂ hT hs]

/-- **Idempotence of orthogonalization**: applying `orthogonalize` twice yields the same tactic
as applying it once. -/
theorem orthogonalize_idem (env : CoqEnv) (s : CICSequent) (t : String) :
    orthogonalize env s (orthogonalize env s t) = orthogonalize env s t := by
  classical
  by_cases hAT : s ∈ autoSet env
  · exact orthogonalize_eq_of_mem_autoSet hAT (orthogonalize env s t) t
  · rw [orthogonalize_of_not_mem_autoSet t hAT, orthogonalize_of_not_mem_autoSet t hAT]

/-- **Soundness & exact partition of $AT$ under orthogonalization**: for any $s \in AT$,
`orthogonalize env s t` yields the unique canonical tactic in `{"assumption", "reflexivity",
"trivial", "auto"}` whose corresponding strict region contains `s`, and that tactic genuinely
closes `s`. -/
theorem orthogonalize_mem_autoSet_cases {env : CoqEnv} {s : CICSequent} (t : String)
    (hs : s ∈ autoSet env) :
    (orthogonalize env s t = "assumption" ∧ s ∈ assumptionSet env) ∨
    (orthogonalize env s t = "reflexivity" ∧ s ∈ reflexivitySet env \ assumptionSet env) ∨
    (orthogonalize env s t = "trivial" ∧
      s ∈ trivialSet env \ (assumptionSet env ∪ reflexivitySet env)) ∨
    (orthogonalize env s t = "auto" ∧ s ∈ autoSet env \ trivialSet env) := by
  classical
  by_cases hA : s ∈ assumptionSet env
  · exact Or.inl ⟨orthogonalize_of_mem_assumptionSet t hA, hA⟩
  · by_cases hR : s ∈ reflexivitySet env
    · exact Or.inr (Or.inl ⟨orthogonalize_of_mem_reflexivitySet t hA hR, hR, hA⟩)
    · by_cases hT : s ∈ trivialSet env
      · refine Or.inr (Or.inr (Or.inl ⟨orthogonalize_of_mem_trivialSet t hA hR hT, hT, ?_⟩))
        rintro (h | h)
        · exact hA h
        · exact hR h
      · exact Or.inr (Or.inr (Or.inr ⟨orthogonalize_of_mem_autoSet t hT hs, hs, hT⟩))

/-- **Dataset disjointness after orthogonalization (`main.tex:242`)**: if two entries `(s, t₁)`
and `(s, t₂)` for the same proof state $s \in AT$ are orthogonalized, they cannot receive
different tactics. -/
theorem orthogonalize_disjoint_labels {env : CoqEnv} {s : CICSequent}
    (hs : s ∈ autoSet env) {t₁ t₂ : String}
    (hne : orthogonalize env s t₁ ≠ orthogonalize env s t₂) : False :=
  hne (orthogonalize_eq_of_mem_autoSet hs t₁ t₂)

/-! ### End-to-End Bridges Between CIC Sequents, Tactic Hierarchy & ILP Rules -/

/-- End-to-end witness for `trivial` (`main.tex:502, 513-515`): the CIC sequent `A → B = B` lies
strictly in $T \setminus (AS \cup R)$, is canonicalized to `"trivial"` by `orthogonalize`, is
inhabited by a well-typed CIC proof term in `coqPTS`, and its AST encoding satisfies `trivialRule`
in the least Herbrand model. -/
theorem impEqRefl_end_to_end (t : String) :
    impEqReflSequent.toProofState 4 = impEqReflProofState ∧
    orthogonalize paperEnv impEqReflSequent t = "trivial" ∧
    (∃ M : CoqTerm, CICDerivable paperEnv impEqReflSequent.hypTypes M impEqReflSequent.goal) ∧
    EntailsTactic [impEqReflSequent.toProofState 4] "trivial" [trivialRule]
      (impEqReflSequent.toProofState 4) := by
  have hps : impEqReflSequent.toProofState 4 = impEqReflProofState := rfl
  refine ⟨hps,
    orthogonalize_of_mem_trivialSet t impEqRefl_not_mem_assumptionSet
      impEqRefl_not_mem_reflexivitySet impEqRefl_mem_trivialSet,
    derivableIn_of_mem_autoSet (trivialSet_subset_autoSet paperEnv impEqRefl_mem_trivialSet), ?_⟩
  rw [hps]
  exact trivialRule_matches_impEqRefl

/-- End-to-end witness for `auto` (`main.tex:505, 516-518`): the CIC sequent `H : B ⊢ A ∨ B` lies
strictly in $AT \setminus T$, is canonicalized to `"auto"` by `orthogonalize`, is inhabited by a
well-typed CIC proof term in `coqPTS`, and its AST encoding satisfies `autoRule` in the least
Herbrand model. -/
theorem hypOr_end_to_end (t : String) :
    hypOrSequent.toProofState 7 = hypOrProofState ∧
    orthogonalize paperEnv hypOrSequent t = "auto" ∧
    (∃ M : CoqTerm, CICDerivable paperEnv hypOrSequent.hypTypes M hypOrSequent.goal) ∧
    EntailsTactic [hypOrSequent.toProofState 7] "auto" [autoRule]
      (hypOrSequent.toProofState 7) := by
  have hps : hypOrSequent.toProofState 7 = hypOrProofState := rfl
  refine ⟨hps, orthogonalize_of_mem_autoSet t hypOr_not_mem_trivialSet hypOr_mem_autoSet,
    derivableIn_of_mem_autoSet hypOr_mem_autoSet, ?_⟩
  rw [hps]
  exact autoRule_matches_hypOr

/-- End-to-end witness for `intuition` (`main.tex:508, 519-521`): the CIC sequent `A ↔ A` lies
strictly in $I \setminus AT$, is preserved by `orthogonalize` (since $A \leftrightarrow A \notin
AT$), is inhabited by a well-typed CIC proof term in `coqPTS`, and its AST encoding satisfies
`intuitionRule` in the least Herbrand model. -/
theorem iffRefl_end_to_end :
    iffReflSequent.toProofState 9 = iffReflProofState ∧
    orthogonalize paperEnv iffReflSequent "intuition" = "intuition" ∧
    (∃ M : CoqTerm, CICDerivable paperEnv iffReflSequent.hypTypes M iffReflSequent.goal) ∧
    EntailsTactic [iffReflSequent.toProofState 9] "intuition" [intuitionRule]
      (iffReflSequent.toProofState 9) := by
  have hps : iffReflSequent.toProofState 9 = iffReflProofState := rfl
  refine ⟨hps, orthogonalize_of_not_mem_autoSet "intuition" iffRefl_not_mem_autoSet,
    closesByIntuition_sound iffRefl_mem_intuitionSet, ?_⟩
  rw [hps]
  exact intuitionRule_matches_iffRefl

end Papers.arxiv_2411_01188
