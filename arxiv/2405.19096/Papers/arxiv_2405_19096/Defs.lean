module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Filippo De Bortoli,
   Patrick Koopmann, "The Precise Complexity of Reasoning in $\mathcal{ALC}$ with
   $\omega$-Admissible Concrete Domains (Extended Version)", arXiv:2405.19096,
   https://arxiv.org/abs/2405.19096. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Logics.FirstOrder.Encoding
public import Mathlib.ModelTheory.Fraisse
public import Mathlib.ModelTheory.Semantics

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn

/-!
# Preliminaries for $\mathcal{ALC}(\mathfrak{D})$ and $\omega$-Admissible Concrete Domains

This module formalizes Section 2 (`sec:preliminaries`) of Borgwardt, De Bortoli, and Koopmann,
*The Precise Complexity of Reasoning in $\mathcal{ALC}$ with $\omega$-Admissible Concrete Domains
(Extended Version)* (`arXiv:2405.19096`).

## Main definitions

* `Constraint`, `ConstraintSystem`, `FinConstraintSystem`, `ConstraintSystem.vars`,
  `ConstraintSystem.Satisfiable`, `CSP`: constraint systems over a relational first-order
  structure and the finite constraint satisfaction problem (`main.tex:272-289`).
* `IsJEPD`, `IsQFEqFree`, `IsJD`, `ConstraintSystem.IsComplete`, `HasAPLiteral`, `HasAP`,
  `IsPatchwork`, `IsHomOmegaCompact`, `IsOmegaAdmissible`, `IsExpTimeOmegaAdmissible`: patchwork
  properties, $\omega$-admissibility, and $\textsc{ExpTime}$-$\omega$-admissibility
  (`dfn:omega-admissible`, `main.tex:290-317`).
* `FeaturePath`, `Concept`, `GCI`, `ABoxAssertion`, `Ontology`, `Interpretation`,
  `Consistent`: syntax and semantics of $\mathcal{ALC}(\mathfrak{D})$ (`main.tex:326-357`).
* `PredAssertion`, `PredOntology`, `ConsistentPred`, `FeatAssertion`, `FeatOntology`,
  `ConsistentFeat`, `SingConcept`, `SingOntology`, `ConsistentSing`: Section 4 extensions
  with predicate assertions, feature assertions, and additional singleton predicates.
* `encConstraint`, `encConstraintSystem`: canonical injective bit-string encodings of finite
  constraint systems for $\mathrm{CSP}(\mathfrak{D})$.
* `normalizeConcept`, `normalizeOntology`: WLOG elimination of disjunction, universal role
  restrictions, and universal concrete domain restrictions (`main.tex:354-356`).

## Main results

* `modelsOntology_normalizeOntology_iff`: under `IsJEPD` and a finite relational vocabulary,
  normalization preserves all models identically.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing.MultiTapeTM

public section

namespace Papers.arxiv_2405_19096

/-! ### Concrete Domains, Constraint Systems, and $\omega$-Admissibility -/

/-- A single atomic constraint $P(v_1, \dots, v_k)$ over a relational language `L` and
variable type `V` (`main.tex:278`). -/
@[ext]
structure Constraint (L : Language.{0, 0}) (V : Type*) where
  /-- The arity of the predicate symbol. -/
  arity : ℕ
  /-- The predicate symbol of arity `arity`. -/
  pred : L.Relations arity
  /-- The tuple of variables constrained by `pred`. -/
  args : Fin arity → V

/-- A constraint system over `V` is a set of atomic constraints (`main.tex:278`). -/
abbrev ConstraintSystem (L : Language.{0, 0}) (V : Type*) : Type _ :=
  Set (Constraint L V)

/-- A finite constraint system over `ℕ`, encoded as a list of atomic constraints for `CSP(D)`
(`main.tex:286`). -/
abbrev FinConstraintSystem (L : Language.{0, 0}) : Type :=
  List (Constraint L ℕ)

/-- Convert a finite list-represented constraint system to a `ConstraintSystem`. -/
def FinConstraintSystem.toSet {L : Language.{0, 0}} (cs : FinConstraintSystem L) :
    ConstraintSystem L ℕ :=
  {c | c ∈ cs}

@[simp]
theorem FinConstraintSystem.mem_toSet {L : Language.{0, 0}} {cs : FinConstraintSystem L}
    {c : Constraint L ℕ} : c ∈ cs.toSet ↔ c ∈ cs :=
  Iff.rfl

/-- The set $V(\mathfrak{C})$ of variables occurring in a constraint system (`main.tex:280`). -/
def ConstraintSystem.vars {L : Language.{0, 0}} {V : Type*} (cs : ConstraintSystem L V) : Set V :=
  {v | ∃ c ∈ cs, ∃ i, c.args i = v}

theorem ConstraintSystem.mem_vars_iff {L : Language.{0, 0}} {V : Type*}
    {cs : ConstraintSystem L V} {v : V} :
    v ∈ cs.vars ↔ ∃ c ∈ cs, ∃ i, c.args i = v :=
  Iff.rfl

/-- A homomorphism $h : V \to D$ is a solution of `cs` in `D` if every constraint
$P(v_1, \dots, v_k) \in \mathfrak{C}$ satisfies $(h(v_1), \dots, h(v_k)) \in P^D$
(`main.tex:282-284`). When `D` is nonempty this matches homomorphisms on $V(\mathfrak{C})$. -/
def ConstraintSystem.IsSolution {L : Language.{0, 0}} {V : Type*} (D : Type*) [L.Structure D]
    (cs : ConstraintSystem L V) (h : V → D) : Prop :=
  ∀ c ∈ cs, Structure.RelMap c.pred (h ∘ c.args)

theorem ConstraintSystem.isSolution_iff {L : Language.{0, 0}} {V : Type*} {D : Type*}
    [L.Structure D] {cs : ConstraintSystem L V} {h : V → D} :
    cs.IsSolution D h ↔ ∀ c ∈ cs, Structure.RelMap c.pred (h ∘ c.args) := by
  rfl

/-- A constraint system is satisfiable in `D` if it admits a solution (`main.tex:282`). -/
def ConstraintSystem.Satisfiable {L : Language.{0, 0}} {V : Type*} (D : Type*) [L.Structure D]
    (cs : ConstraintSystem L V) : Prop :=
  ∃ h : V → D, cs.IsSolution D h

theorem ConstraintSystem.satisfiable_iff {L : Language.{0, 0}} {V : Type*} {D : Type*}
    [L.Structure D] {cs : ConstraintSystem L V} :
    cs.Satisfiable D ↔ ∃ h : V → D, cs.IsSolution D h := by
  rfl

theorem ConstraintSystem.IsSolution.mono {L : Language.{0, 0}} {V : Type*} {D : Type*}
    [L.Structure D] {cs₁ cs₂ : ConstraintSystem L V} {h : V → D}
    (hsub : cs₁ ⊆ cs₂) (hsol : cs₂.IsSolution D h) : cs₁.IsSolution D h :=
  fun c hc => hsol c (hsub hc)

theorem ConstraintSystem.Satisfiable.mono {L : Language.{0, 0}} {V : Type*} {D : Type*}
    [L.Structure D] {cs₁ cs₂ : ConstraintSystem L V}
    (hsub : cs₁ ⊆ cs₂) (hsat : cs₂.Satisfiable D) : cs₁.Satisfiable D :=
  let ⟨h, hh⟩ := hsat
  ⟨h, hh.mono hsub⟩

/-- The image of a constraint system under renaming variables along `f : V → W`. -/
def ConstraintSystem.mapVars {L : Language.{0, 0}} {V W : Type*} (f : V → W)
    (cs : ConstraintSystem L V) : ConstraintSystem L W :=
  (fun c => ⟨c.arity, c.pred, f ∘ c.args⟩) '' cs

theorem ConstraintSystem.mem_mapVars_iff {L : Language.{0, 0}} {V W : Type*} {f : V → W}
    {cs : ConstraintSystem L V} {c : Constraint L W} :
    c ∈ cs.mapVars f ↔ ∃ c' ∈ cs, Constraint.mk c'.arity c'.pred (f ∘ c'.args) = c := by
  rfl

theorem ConstraintSystem.vars_mapVars {L : Language.{0, 0}} {V W : Type*} {f : V → W}
    {cs : ConstraintSystem L V} : (cs.mapVars f).vars = f '' cs.vars := by
  ext w
  simp only [ConstraintSystem.vars, Set.mem_ofPred_eq, ConstraintSystem.mapVars, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, i, rfl⟩
    exact ⟨c.args i, ⟨c, hc, i, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨c, hc, i, rfl⟩, rfl⟩
    exact ⟨⟨c.arity, c.pred, f ∘ c.args⟩, ⟨c, hc, rfl⟩, i, rfl⟩

theorem ConstraintSystem.mapVars_union {L : Language.{0, 0}} {V W : Type*} {f : V → W}
    {cs₁ cs₂ : ConstraintSystem L V} :
    (cs₁ ∪ cs₂).mapVars f = cs₁.mapVars f ∪ cs₂.mapVars f := by
  exact Set.image_union _ cs₁ cs₂

theorem ConstraintSystem.satisfiable_mapVars_of_injective {L : Language.{0, 0}} {V W : Type*}
    {D : Type*} [L.Structure D] [Nonempty D] {f : V → W} (hf : Function.Injective f)
    {cs : ConstraintSystem L V} :
    (cs.mapVars f).Satisfiable D ↔ cs.Satisfiable D := by
  classical
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h ∘ f, fun c hc => ?_⟩
    exact hh ⟨c.arity, c.pred, f ∘ c.args⟩ ⟨c, hc, rfl⟩
  · rintro ⟨h, hh⟩
    let d₀ : D := Classical.arbitrary D
    let g : W → D := fun w => if hw : ∃ v, f v = w then h hw.choose else d₀
    refine ⟨g, fun c' hc' => ?_⟩
    rcases hc' with ⟨c, hc, rfl⟩
    have hcomp : g ∘ (f ∘ c.args) = h ∘ c.args := by
      funext i
      have hex : ∃ v, f v = f (c.args i) := ⟨c.args i, rfl⟩
      simp only [Function.comp_apply, g, hex, ↓reduceDIte]
      exact congrArg h (hf hex.choose_spec)
    simpa only [hcomp] using hh c hc

/-- The constraint satisfaction problem $\mathrm{CSP}(\mathfrak{D})$: the set of finite constraint
systems over `ℕ` that are satisfiable in `D` (`main.tex:286`). -/
def CSP {L : Language.{0, 0}} (D : Type*) [L.Structure D] : Set (FinConstraintSystem L) :=
  {cs | cs.toSet.Satisfiable D}

theorem mem_CSP_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    {cs : FinConstraintSystem L} : cs ∈ CSP D ↔ cs.toSet.Satisfiable D := by
  rfl

/-- Jointly exhaustive and pairwise disjoint (`JEPD`, `main.tex:295`): for every $k \ge 1$, either
`L` has no $k$-ary relations or the interpretations of the $k$-ary relations partition $D^k$. -/
def IsJEPD (L : Language.{0, 0}) (D : Type*) [L.Structure D] : Prop :=
  ∀ k ≥ 1, IsEmpty (L.Relations k) ∨ ∀ x : Fin k → D, ∃! P : L.Relations k, Structure.RelMap P x

theorem isJEPD_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D] :
    IsJEPD L D ↔
      ∀ k ≥ 1, IsEmpty (L.Relations k) ∨
        ∀ x : Fin k → D, ∃! P : L.Relations k, Structure.RelMap P x := by
  rfl

/-- Predicate asserting that a Mathlib `FirstOrder.Language.BoundedFormula` is both
quantifier-free and equality-free (`main.tex:296`). -/
inductive IsQFEqFree {L : Language.{0, 0}} {α : Type*} : ∀ {n}, L.BoundedFormula α n → Prop
  | falsum {n} : IsQFEqFree (.falsum : L.BoundedFormula α n)
  | rel {n l} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      IsQFEqFree (.rel R ts)
  | imp {n} {f₁ f₂ : L.BoundedFormula α n} :
      IsQFEqFree f₁ → IsQFEqFree f₂ → IsQFEqFree (.imp f₁ f₂)

/-- Jointly diagonal (`JD`, `main.tex:296`): there exists a quantifier-free, equality-free
first-order formula $\varphi(x, y)$ over `L` that defines equality on `D`. -/
def IsJD (L : Language.{0, 0}) (D : Type*) [L.Structure D] : Prop :=
  ∃ φ : L.Formula (Fin 2), IsQFEqFree φ ∧
    ∀ x y : D, φ.Realize ![x, y] ↔ x = y

theorem isJD_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D] :
    IsJD L D ↔ ∃ φ : L.Formula (Fin 2), IsQFEqFree φ ∧ ∀ x y : D, φ.Realize ![x, y] ↔ x = y := by
  rfl

/-- Two constraint systems agree on their shared variables (`main.tex:297`). -/
def ConstraintSystem.AgreesOnShared {L : Language.{0, 0}} {V : Type*}
    (cs₁ cs₂ : ConstraintSystem L V) : Prop :=
  ∀ (k : ℕ) (P : L.Relations k) (args : Fin k → V),
    (∀ i, args i ∈ cs₁.vars ∩ cs₂.vars) →
    (⟨k, P, args⟩ ∈ cs₁ ↔ ⟨k, P, args⟩ ∈ cs₂)

theorem ConstraintSystem.agreesOnShared_iff {L : Language.{0, 0}} {V : Type*}
    {cs₁ cs₂ : ConstraintSystem L V} :
    cs₁.AgreesOnShared cs₂ ↔
      ∀ (k : ℕ) (P : L.Relations k) (args : Fin k → V),
        (∀ i, args i ∈ cs₁.vars ∩ cs₂.vars) →
        (⟨k, P, args⟩ ∈ cs₁ ↔ ⟨k, P, args⟩ ∈ cs₂) := by
  rfl

/-- A constraint system is *complete* if for every $k \in \mathbb{N}$, either `L` has no $k$-ary
predicates or every $k$-tuple of variables occurring in `cs` is constrained by a unique $k$-ary
predicate (`main.tex:300`). -/
def ConstraintSystem.IsComplete {L : Language.{0, 0}} {V : Type*}
    (cs : ConstraintSystem L V) : Prop :=
  ∀ k : ℕ, IsEmpty (L.Relations k) ∨
    ∀ args : Fin k → V, (∀ i, args i ∈ cs.vars) → ∃! P : L.Relations k, ⟨k, P, args⟩ ∈ cs

theorem ConstraintSystem.isComplete_iff {L : Language.{0, 0}} {V : Type*}
    {cs : ConstraintSystem L V} :
    cs.IsComplete ↔
      ∀ k : ℕ, IsEmpty (L.Relations k) ∨
        ∀ args : Fin k → V, (∀ i, args i ∈ cs.vars) → ∃! P : L.Relations k, ⟨k, P, args⟩ ∈ cs := by
  rfl

/-- Literal unguarded amalgamation property (`main.tex:297`), omitting the completeness precondition
on `cs₁` and `cs₂` (see `HasAP` and `main.tex:886-905`). Kept to state the counterexample for
$\mathfrak{Q} = (\mathbb{Q}, <, =, >)$. -/
def HasAPLiteral (L : Language.{0, 0}) (D : Type*) [L.Structure D] : Prop :=
  ∀ cs₁ cs₂ : ConstraintSystem L ℕ, cs₁.AgreesOnShared cs₂ →
    (cs₁.Satisfiable D ∧ cs₂.Satisfiable D ↔ (cs₁ ∪ cs₂).Satisfiable D)

theorem hasAPLiteral_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D] :
    HasAPLiteral L D ↔
      ∀ cs₁ cs₂ : ConstraintSystem L ℕ, cs₁.AgreesOnShared cs₂ →
        (cs₁.Satisfiable D ∧ cs₂.Satisfiable D ↔ (cs₁ ∪ cs₂).Satisfiable D) := by
  rfl

/-- Amalgamation property (`AP`, `main.tex:297` with completeness as used in `main.tex:886-905`):
if two *complete* constraint systems over a countably infinite variable set `ℕ` agree on all
constraints over their shared variables, then both are satisfiable iff their union is satisfiable.
-/
def HasAP (L : Language.{0, 0}) (D : Type*) [L.Structure D] : Prop :=
  ∀ cs₁ cs₂ : ConstraintSystem L ℕ, cs₁.IsComplete → cs₂.IsComplete →
    cs₁.AgreesOnShared cs₂ →
    (cs₁.Satisfiable D ∧ cs₂.Satisfiable D ↔ (cs₁ ∪ cs₂).Satisfiable D)

theorem hasAP_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D] :
    HasAP L D ↔
      ∀ cs₁ cs₂ : ConstraintSystem L ℕ, cs₁.IsComplete → cs₂.IsComplete →
        cs₁.AgreesOnShared cs₂ →
        (cs₁.Satisfiable D ∧ cs₂.Satisfiable D ↔ (cs₁ ∪ cs₂).Satisfiable D) := by
  rfl

/-- A concrete domain is a *patchwork* if it satisfies `JEPD`, `JD`, and `AP`
(`main.tex:292-298`). -/
structure IsPatchwork (L : Language.{0, 0}) (D : Type*) [L.Structure D] : Prop where
  /-- Jointly exhaustive and pairwise disjoint relations. -/
  jepd : IsJEPD L D
  /-- Equality is definable by a quantifier-free equality-free formula. -/
  jd : IsJD L D
  /-- Amalgamation property for complete constraint systems. -/
  ap : HasAP L D

/-- Homomorphism $\omega$-compactness (`main.tex:302`): a countable constraint system over `ℕ` is
satisfiable whenever every finite subsystem is satisfiable. -/
def IsHomOmegaCompact (L : Language.{0, 0}) (D : Type*) [L.Structure D] : Prop :=
  ∀ cs : ConstraintSystem L ℕ,
    (∀ cs' : FinConstraintSystem L, cs'.toSet ⊆ cs → cs'.toSet.Satisfiable D) →
    cs.Satisfiable D

theorem isHomOmegaCompact_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D] :
    IsHomOmegaCompact L D ↔
      ∀ cs : ConstraintSystem L ℕ,
        (∀ cs' : FinConstraintSystem L, cs'.toSet ⊆ cs → cs'.toSet.Satisfiable D) →
        cs.Satisfiable D := by
  rfl

/-- Positive-arity relational concrete domain signature assumptions (`main.tex:274, 295, 312`):
`L` is a purely relational, non-empty finite signature whose predicates all have arity $\ge 1$,
and `D` is nonempty. -/
structure IsConcreteDomainSig (L : Language.{0, 0}) (D : Type*) [L.Structure D] : Prop where
  /-- `L` is purely relational (no function symbols). -/
  isRelational : L.IsRelational
  /-- The domain `D` is nonempty. -/
  nonemptyDomain : Nonempty D
  /-- Every predicate has arity $\ge 1$. -/
  noNullary : IsEmpty (L.Relations 0)
  /-- The signature is nonempty. -/
  nonemptySig : Nonempty (Σ k, L.Relations k)

/-! ### Canonical Encodings for Concrete Constraints and Vocabulary -/

/-- Canonical encoding of a single finite constraint over `ℕ` given a finite vocabulary `v`. -/
def encConstraint {L : Language.{0, 0}} (v : Vocabulary L) : Constraint L ℕ ↪ List Bool where
  toFun c := encPair encNat (encList encNat) (v.index ⟨c.arity, c.pred⟩, List.ofFn c.args)
  inj' c₁ c₂ h := by
    have hp := (encPair encNat (encList encNat)).injective h
    rw [Prod.mk.injEq] at hp
    obtain ⟨hidx, hargs⟩ := hp
    have hsym : (⟨c₁.arity, c₁.pred⟩ : Σ n, L.Relations n) = ⟨c₂.arity, c₂.pred⟩ := by
      apply v.symbol.symm.injective
      exact Fin.ext hidx
    rcases c₁ with ⟨k₁, P₁, a₁⟩
    rcases c₂ with ⟨k₂, P₂, a₂⟩
    cases hsym
    simp only [Constraint.mk.injEq, heq_eq_eq, true_and]
    funext i
    have hl := congrArg (fun l => l[i.val]?) hargs
    simpa only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.some.injEq] using hl

theorem encConstraint_apply {L : Language.{0, 0}} (v : Vocabulary L) (c : Constraint L ℕ) :
    encConstraint v c =
      encPair encNat (encList encNat) (v.index ⟨c.arity, c.pred⟩, List.ofFn c.args) := by
  rfl

/-- Canonical encoding of finite constraint systems over `ℕ` given a finite vocabulary `v`. -/
def encConstraintSystem {L : Language.{0, 0}} (v : Vocabulary L) :
    FinConstraintSystem L ↪ List Bool :=
  encList (encConstraint v)

theorem encConstraintSystem_apply {L : Language.{0, 0}} (v : Vocabulary L)
    (cs : FinConstraintSystem L) :
    encConstraintSystem v cs = encList (encConstraint v) cs := by
  rfl

/-- An $\omega$-admissible concrete domain (`dfn:omega-admissible` without the `EXP` bound,
`main.tex:306-317`). -/
structure IsOmegaAdmissible {L : Language.{0, 0}} (v : Vocabulary L) (D : Type*)
    [L.Structure D] : Prop where
  /-- Well-formed relational concrete domain signature with nonempty domain and positive arities. -/
  sig : IsConcreteDomainSig L D
  /-- `D` is a patchwork (`JEPD`, `JD`, `AP`). -/
  patchwork : IsPatchwork L D
  /-- `D` is homomorphism $\omega$-compact. -/
  omegaCompact : IsHomOmegaCompact L D

/-- An $\textsc{ExpTime}$-$\omega$-admissible concrete domain (`dfn:omega-admissible`,
`main.tex:306-317`): an $\omega$-admissible concrete domain whose finite CSP is in `EXP`. -/
structure IsExpTimeOmegaAdmissible {L : Language.{0, 0}} (v : Vocabulary L) (D : Type*)
    [L.Structure D] : Prop extends IsOmegaAdmissible v D where
  /-- $\mathrm{CSP}(\mathfrak{D})$ is decidable in exponential time. -/
  cspMemEXP : CSP D ∈ EXP (encConstraintSystem v)

/-! ### Syntax and Semantics of $\mathcal{ALC}(\mathfrak{D})$ -/

/-- A feature path of length $\le 2$: either a single feature $f$ or a role-feature pair $rf$
(`main.tex:332, 351`). -/
inductive FeaturePath : Type
  | feat (f : ℕ)
  | roleFeat (r f : ℕ)
  deriving DecidableEq, Inhabited

/-- Equivalence between `FeaturePath` and `ℕ ⊕ (ℕ × ℕ)` for canonical bit-string encoding. -/
def featurePathEquiv : FeaturePath ≃ ℕ ⊕ (ℕ × ℕ) where
  toFun
    | .feat f => .inl f
    | .roleFeat r f => .inr (r, f)
  invFun
    | .inl f => .feat f
    | .inr (r, f) => .roleFeat r f
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

@[simp]
theorem featurePathEquiv_feat (f : ℕ) : featurePathEquiv (.feat f) = .inl f := by rfl

@[simp]
theorem featurePathEquiv_roleFeat (r f : ℕ) :
    featurePathEquiv (.roleFeat r f) = .inr (r, f) := by rfl

@[simp]
theorem featurePathEquiv_symm_inl (f : ℕ) : featurePathEquiv.symm (.inl f) = .feat f := by rfl

@[simp]
theorem featurePathEquiv_symm_inr (r f : ℕ) :
    featurePathEquiv.symm (.inr (r, f)) = .roleFeat r f := by rfl

/-- Canonical bit-string encoding of `FeaturePath`. -/
def encFeaturePath : FeaturePath ↪ List Bool :=
  encOfEquiv featurePathEquiv (encSum encNat (encPair encNat encNat))

theorem encFeaturePath_apply (p : FeaturePath) :
    encFeaturePath p = encSum encNat (encPair encNat encNat) (featurePathEquiv p) := by
  rfl

/-- An $\mathcal{ALC}(\mathfrak{D})$ concept over relational signature `L` (`main.tex:343-356`). -/
inductive Concept (L : Language.{0, 0}) : Type
  | top
  | atom (A : ℕ)
  | neg (C : Concept L)
  | and (C₁ C₂ : Concept L)
  | or (C₁ C₂ : Concept L)
  | existsRole (r : ℕ) (C : Concept L)
  | forallRole (r : ℕ) (C : Concept L)
  | existsCD (k : ℕ) (P : L.Relations k) (ps : Fin k → FeaturePath)
  | forallCD (k : ℕ) (P : L.Relations k) (ps : Fin k → FeaturePath)

instance {L : Language.{0, 0}} : Inhabited (Concept L) := ⟨.top⟩

/-- General concept inclusion $C \sqsubseteq D$ (`main.tex:349`). -/
@[ext]
structure GCI (L : Language.{0, 0}) : Type where
  /-- Left-hand concept. -/
  lhs : Concept L
  /-- Right-hand concept. -/
  rhs : Concept L

/-- An ABox assertion: either a concept assertion $C(a)$ or a role assertion $r(a, b)$
(`main.tex:349`). -/
inductive ABoxAssertion (L : Language.{0, 0}) : Type
  | concept (C : Concept L) (a : ℕ)
  | role (r a b : ℕ)

/-- An $\mathcal{ALC}(\mathfrak{D})$ ontology $\mathcal{O} = \mathcal{A} \cup \mathcal{T}$
(`main.tex:349`). -/
@[ext]
structure Ontology (L : Language.{0, 0}) : Type where
  /-- The ABox assertions. -/
  abox : List (ABoxAssertion L)
  /-- The TBox general concept inclusions. -/
  tbox : List (GCI L)

/-- An interpretation $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ of
$\mathcal{ALC}(\mathfrak{D})$ over concrete domain carrier `D` (`main.tex:330-349`). -/
structure Interpretation (D : Type*) where
  /-- The abstract domain $\Delta^{\mathcal{I}}$. -/
  Dom : Type
  /-- Standard DL requirement that $\Delta^{\mathcal{I}}$ is nonempty. -/
  nonemptyDom : Nonempty Dom
  /-- Interpretation of individual names $a^{\mathcal{I}} \in \Delta^{\mathcal{I}}$. -/
  interpInd : ℕ → Dom
  /-- Interpretation of concept names $A^{\mathcal{I}} \subseteq \Delta^{\mathcal{I}}$. -/
  interpConcept : ℕ → Set Dom
  /-- Interpretation of role names $r^{\mathcal{I}} \subseteq \Delta^{\mathcal{I}} \times
  \Delta^{\mathcal{I}}$. -/
  interpRole : ℕ → Dom → Dom → Prop
  /-- Interpretation of concrete features as partial functions $f^{\mathcal{I}} :
  \Delta^{\mathcal{I}} \rightharpoonup D$. -/
  interpFeat : ℕ → Dom → Option D

/-- Semantics of a feature path $p^{\mathcal{I}}(d) \subseteq D$ (`main.tex:336-341`). -/
def evalPath {D : Type*} (I : Interpretation D) : FeaturePath → I.Dom → Set D
  | .feat f, d => {c | I.interpFeat f d = some c}
  | .roleFeat r f, d => {c | ∃ e, I.interpRole r d e ∧ I.interpFeat f e = some c}

@[simp]
theorem mem_evalPath_feat {D : Type*} (I : Interpretation D) (f : ℕ) (d : I.Dom) (c : D) :
    c ∈ evalPath I (.feat f) d ↔ I.interpFeat f d = some c :=
  Iff.rfl

@[simp]
theorem mem_evalPath_roleFeat {D : Type*} (I : Interpretation D) (r f : ℕ) (d : I.Dom) (c : D) :
    c ∈ evalPath I (.roleFeat r f) d ↔ ∃ e, I.interpRole r d e ∧ I.interpFeat f e = some c :=
  Iff.rfl

/-- Semantics $C^{\mathcal{I}} \subseteq \Delta^{\mathcal{I}}$ of an
$\mathcal{ALC}(\mathfrak{D})$ concept (`main.tex:343-347`). -/
def evalConcept {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) : Concept L → Set I.Dom
  | .top => Set.univ
  | .atom A => I.interpConcept A
  | .neg C => (evalConcept I C)ᶜ
  | .and C₁ C₂ => evalConcept I C₁ ∩ evalConcept I C₂
  | .or C₁ C₂ => evalConcept I C₁ ∪ evalConcept I C₂
  | .existsRole r C => {d | ∃ e, I.interpRole r d e ∧ e ∈ evalConcept I C}
  | .forallRole r C => {d | ∀ e, I.interpRole r d e → e ∈ evalConcept I C}
  | .existsCD _ P ps =>
      {d | ∃ cs : Fin _ → D, (∀ i, cs i ∈ evalPath I (ps i) d) ∧ Structure.RelMap P cs}
  | .forallCD _ P ps =>
      {d | ∀ cs : Fin _ → D, (∀ i, cs i ∈ evalPath I (ps i) d) → Structure.RelMap P cs}

@[simp]
theorem evalConcept_top {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) : evalConcept (L := L) I .top = Set.univ := by
  rfl

@[simp]
theorem evalConcept_atom {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (A : ℕ) :
    evalConcept (L := L) I (.atom A) = I.interpConcept A := by
  rfl

@[simp]
theorem evalConcept_neg {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (C : Concept L) :
    evalConcept I (.neg C) = (evalConcept I C)ᶜ := by
  rfl

@[simp]
theorem evalConcept_and {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (C₁ C₂ : Concept L) :
    evalConcept I (.and C₁ C₂) = evalConcept I C₁ ∩ evalConcept I C₂ := by
  rfl

@[simp]
theorem evalConcept_or {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (C₁ C₂ : Concept L) :
    evalConcept I (.or C₁ C₂) = evalConcept I C₁ ∪ evalConcept I C₂ := by
  rfl

@[simp]
theorem mem_evalConcept_existsRole {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (r : ℕ) (C : Concept L) (d : I.Dom) :
    d ∈ evalConcept I (.existsRole r C) ↔
      ∃ e, I.interpRole r d e ∧ e ∈ evalConcept I C := by
  rfl

@[simp]
theorem mem_evalConcept_forallRole {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (r : ℕ) (C : Concept L) (d : I.Dom) :
    d ∈ evalConcept I (.forallRole r C) ↔
      ∀ e, I.interpRole r d e → e ∈ evalConcept I C := by
  rfl

@[simp]
theorem mem_evalConcept_existsCD {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) {k : ℕ} (P : L.Relations k) (ps : Fin k → FeaturePath) (d : I.Dom) :
    d ∈ evalConcept I (.existsCD k P ps) ↔
      ∃ cs : Fin k → D, (∀ i, cs i ∈ evalPath I (ps i) d) ∧ Structure.RelMap P cs := by
  rfl

@[simp]
theorem mem_evalConcept_forallCD {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) {k : ℕ} (P : L.Relations k) (ps : Fin k → FeaturePath) (d : I.Dom) :
    d ∈ evalConcept I (.forallCD k P ps) ↔
      ∀ cs : Fin k → D, (∀ i, cs i ∈ evalPath I (ps i) d) → Structure.RelMap P cs := by
  rfl

/-- An interpretation satisfies a GCI $C \sqsubseteq D$ if $C^{\mathcal{I}} \subseteq
D^{\mathcal{I}}$. -/
def ModelsGCI {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (g : GCI L) : Prop :=
  evalConcept I g.lhs ⊆ evalConcept I g.rhs

theorem modelsGCI_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    {I : Interpretation D} {g : GCI L} :
    ModelsGCI I g ↔ evalConcept I g.lhs ⊆ evalConcept I g.rhs := by
  rfl

/-- An interpretation satisfies an ABox assertion. -/
def ModelsABoxAssertion {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) : ABoxAssertion L → Prop
  | .concept C a => I.interpInd a ∈ evalConcept I C
  | .role r a b => I.interpRole r (I.interpInd a) (I.interpInd b)

@[simp]
theorem modelsABoxAssertion_concept {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (C : Concept L) (a : ℕ) :
    ModelsABoxAssertion I (.concept C a) ↔ I.interpInd a ∈ evalConcept I C := by
  rfl

@[simp]
theorem modelsABoxAssertion_role {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (r a b : ℕ) :
    ModelsABoxAssertion I (.role (L := L) r a b) ↔
      I.interpRole r (I.interpInd a) (I.interpInd b) := by
  rfl

/-- An interpretation is a model of an $\mathcal{ALC}(\mathfrak{D})$ ontology (`main.tex:349`). -/
structure ModelsOntology {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (O : Ontology L) : Prop where
  /-- Every ABox assertion holds in `I`. -/
  abox_models : ∀ α ∈ O.abox, ModelsABoxAssertion I α
  /-- Every TBox GCI holds in `I`. -/
  tbox_models : ∀ g ∈ O.tbox, ModelsGCI I g

/-- The consistency problem for $\mathcal{ALC}(\mathfrak{D})$ ontologies (`main.tex:349`). -/
def Consistent {L : Language.{0, 0}} (D : Type*) [L.Structure D] : Set (Ontology L) :=
  {O | ∃ I : Interpretation D, ModelsOntology I O}

theorem mem_consistent_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D] {O : Ontology L} :
    O ∈ Consistent D ↔ ∃ I : Interpretation D, ModelsOntology I O := by
  rfl

/-! ### Normalization of $\mathcal{ALC}(\mathfrak{D})$ Concepts (`main.tex:354-356`) -/

/-- A concept is *normalized* if it uses only $\top$, concept names, negation, conjunction,
existential role restrictions, and existential CD-restrictions (`main.tex:354-356`). -/
def Concept.IsNormalized {L : Language.{0, 0}} : Concept L → Prop
  | .top => True
  | .atom _ => True
  | .neg C => C.IsNormalized
  | .and C₁ C₂ => C₁.IsNormalized ∧ C₂.IsNormalized
  | .or _ _ => False
  | .existsRole _ C => C.IsNormalized
  | .forallRole _ _ => False
  | .existsCD _ _ _ => True
  | .forallCD _ _ _ => False

@[simp]
theorem Concept.isNormalized_top {L : Language.{0, 0}} :
    (Concept.top : Concept L).IsNormalized := by
  trivial

@[simp]
theorem Concept.isNormalized_atom {L : Language.{0, 0}} (A : ℕ) :
    (Concept.atom A : Concept L).IsNormalized := by
  trivial

@[simp]
theorem Concept.isNormalized_neg {L : Language.{0, 0}} (C : Concept L) :
    (Concept.neg C).IsNormalized ↔ C.IsNormalized := by
  rfl

@[simp]
theorem Concept.isNormalized_and {L : Language.{0, 0}} (C₁ C₂ : Concept L) :
    (Concept.and C₁ C₂).IsNormalized ↔ C₁.IsNormalized ∧ C₂.IsNormalized := by
  rfl

@[simp]
theorem Concept.not_isNormalized_or {L : Language.{0, 0}} (C₁ C₂ : Concept L) :
    ¬ (Concept.or C₁ C₂).IsNormalized := by
  exact id

@[simp]
theorem Concept.isNormalized_existsRole {L : Language.{0, 0}} (r : ℕ) (C : Concept L) :
    (Concept.existsRole r C).IsNormalized ↔ C.IsNormalized := by
  rfl

@[simp]
theorem Concept.not_isNormalized_forallRole {L : Language.{0, 0}} (r : ℕ) (C : Concept L) :
    ¬ (Concept.forallRole r C).IsNormalized := by
  exact id

@[simp]
theorem Concept.isNormalized_existsCD {L : Language.{0, 0}} {k : ℕ} (P : L.Relations k)
    (ps : Fin k → FeaturePath) : (Concept.existsCD k P ps).IsNormalized := by
  trivial

@[simp]
theorem Concept.not_isNormalized_forallCD {L : Language.{0, 0}} {k : ℕ} (P : L.Relations k)
    (ps : Fin k → FeaturePath) : ¬ (Concept.forallCD k P ps).IsNormalized := by
  exact id

/-- An ontology is normalized if every concept occurring in its ABox and TBox is normalized. -/
structure Ontology.IsNormalized {L : Language.{0, 0}} (O : Ontology L) : Prop where
  /-- Every concept assertion in the ABox uses a normalized concept. -/
  abox_norm : ∀ α ∈ O.abox, match α with | .concept C _ => C.IsNormalized | .role _ _ _ => True
  /-- Both sides of every TBox GCI are normalized. -/
  tbox_norm : ∀ g ∈ O.tbox, g.lhs.IsNormalized ∧ g.rhs.IsNormalized

/-- Big conjunction of a list of concepts (empty list maps to $\top$). -/
def bigAnd {L : Language.{0, 0}} : List (Concept L) → Concept L
  | [] => .top
  | [C] => C
  | C :: rest => .and C (bigAnd rest)

theorem evalConcept_bigAnd {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (cs : List (Concept L)) (d : I.Dom) :
    d ∈ evalConcept I (bigAnd cs) ↔ ∀ C ∈ cs, d ∈ evalConcept I C := by
  induction cs with
  | nil => simp [bigAnd]
  | cons C rest ih =>
    cases rest with
    | nil => simp [bigAnd]
    | cons C' rest' =>
      simp only [bigAnd, evalConcept_and, Set.mem_inter_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem isNormalized_bigAnd {L : Language.{0, 0}} {cs : List (Concept L)}
    (h : ∀ C ∈ cs, C.IsNormalized) : (bigAnd cs).IsNormalized := by
  induction cs with
  | nil => trivial
  | cons C rest ih =>
    cases rest with
    | nil => exact h C List.mem_cons_self
    | cons C' rest' =>
      exact ⟨h C List.mem_cons_self, ih fun D hD => h D (List.mem_cons_of_mem C hD)⟩

/-- Big disjunction of a list of concepts (empty list maps to $\neg \top$). -/
def bigOr {L : Language.{0, 0}} : List (Concept L) → Concept L
  | [] => .neg .top
  | [C] => C
  | C :: rest => .or C (bigOr rest)

theorem evalConcept_bigOr {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (cs : List (Concept L)) (d : I.Dom) :
    d ∈ evalConcept I (bigOr cs) ↔ ∃ C ∈ cs, d ∈ evalConcept I C := by
  induction cs with
  | nil => simp [bigOr]
  | cons C rest ih =>
    cases rest with
    | nil => simp [bigOr]
    | cons C' rest' =>
      simp only [bigOr, evalConcept_or, Set.mem_union, ih, List.mem_cons, exists_eq_or_imp]

/-- List all relation symbols of arity `k` in a finite vocabulary `v` in index order. -/
def relationsOfArity {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ) :
    List (L.Relations k) :=
  (List.finRange v.count).filterMap fun i =>
    if h : (v.symbol i).1 = k then some (h ▸ (v.symbol i).2) else none

theorem mem_relationsOfArity {L : Language.{0, 0}} (v : Vocabulary L) {k : ℕ}
    (P : L.Relations k) : P ∈ relationsOfArity v k := by
  unfold relationsOfArity
  rw [List.mem_filterMap]
  refine ⟨v.symbol.symm ⟨k, P⟩, List.mem_finRange _, ?_⟩
  have hsym : v.symbol (v.symbol.symm ⟨k, P⟩) = ⟨k, P⟩ := v.symbol.apply_symm_apply ⟨k, P⟩
  have h1 : (v.symbol (v.symbol.symm ⟨k, P⟩)).1 = k := congrArg Sigma.fst hsym
  simp only [h1, ↓reduceDIte, Option.some.injEq]
  exact eq_of_heq ((eqRec_heq h1 _).trans (by rw [hsym]))

/-- Normalize an $\mathcal{ALC}(\mathfrak{D})$ concept by eliminating $\sqcup$, $\forall r.C$,
and $\forall p_1, \dots, p_k.P$ using `JEPD` and the finite vocabulary `v` (`main.tex:354-356`). -/
def normalizeConcept {L : Language.{0, 0}} (v : Vocabulary L) : Concept L → Concept L
  | .top => .top
  | .atom A => .atom A
  | .neg C => .neg (normalizeConcept v C)
  | .and C₁ C₂ => .and (normalizeConcept v C₁) (normalizeConcept v C₂)
  | .or C₁ C₂ => .neg (.and (.neg (normalizeConcept v C₁)) (.neg (normalizeConcept v C₂)))
  | .existsRole r C => .existsRole r (normalizeConcept v C)
  | .forallRole r C => .neg (.existsRole r (.neg (normalizeConcept v C)))
  | .existsCD k P ps => .existsCD k P ps
  | .forallCD k P ps =>
      let others := (List.finRange v.count).filterMap fun i =>
        if h : (v.symbol i).1 = k then
          if i.val == v.index ⟨k, P⟩ then none
          else some (Concept.neg (.existsCD k (h ▸ (v.symbol i).2) ps))
        else none
      bigAnd others

@[simp]
theorem normalizeConcept_top {L : Language.{0, 0}} (v : Vocabulary L) :
    normalizeConcept v .top = .top := by rfl

@[simp]
theorem normalizeConcept_atom {L : Language.{0, 0}} (v : Vocabulary L) (A : ℕ) :
    normalizeConcept v (.atom A) = .atom A := by rfl

@[simp]
theorem normalizeConcept_neg {L : Language.{0, 0}} (v : Vocabulary L) (C : Concept L) :
    normalizeConcept v (.neg C) = .neg (normalizeConcept v C) := by rfl

@[simp]
theorem normalizeConcept_and {L : Language.{0, 0}} (v : Vocabulary L) (C₁ C₂ : Concept L) :
    normalizeConcept v (.and C₁ C₂) = .and (normalizeConcept v C₁) (normalizeConcept v C₂) := by rfl

@[simp]
theorem normalizeConcept_or {L : Language.{0, 0}} (v : Vocabulary L) (C₁ C₂ : Concept L) :
    normalizeConcept v (.or C₁ C₂) =
      .neg (.and (.neg (normalizeConcept v C₁)) (.neg (normalizeConcept v C₂))) := by rfl

@[simp]
theorem normalizeConcept_existsRole {L : Language.{0, 0}} (v : Vocabulary L) (r : ℕ)
    (C : Concept L) :
    normalizeConcept v (.existsRole r C) = .existsRole r (normalizeConcept v C) := by rfl

@[simp]
theorem normalizeConcept_forallRole {L : Language.{0, 0}} (v : Vocabulary L) (r : ℕ)
    (C : Concept L) :
    normalizeConcept v (.forallRole r C) = .neg (.existsRole r (.neg (normalizeConcept v C))) := by
  rfl

@[simp]
theorem normalizeConcept_existsCD {L : Language.{0, 0}} (v : Vocabulary L) {k : ℕ}
    (P : L.Relations k) (ps : Fin k → FeaturePath) :
    normalizeConcept v (.existsCD k P ps) = .existsCD k P ps := by rfl

theorem normalizeConcept_forallCD {L : Language.{0, 0}} (v : Vocabulary L) {k : ℕ}
    (P : L.Relations k) (ps : Fin k → FeaturePath) :
    normalizeConcept v (.forallCD k P ps) =
      bigAnd ((List.finRange v.count).filterMap fun i =>
        if h : (v.symbol i).1 = k then
          if i.val == v.index ⟨k, P⟩ then none
          else some (Concept.neg (.existsCD k (h ▸ (v.symbol i).2) ps))
        else none) := by
  rfl

@[simp]
theorem bigAnd_nil {L : Language.{0, 0}} : (bigAnd [] : Concept L) = .top := by rfl

@[simp]
theorem bigAnd_singleton {L : Language.{0, 0}} (C : Concept L) : bigAnd [C] = C := by rfl

@[simp]
theorem bigAnd_cons_cons {L : Language.{0, 0}} (C₁ C₂ : Concept L) (rest : List (Concept L)) :
    bigAnd (C₁ :: C₂ :: rest) = .and C₁ (bigAnd (C₂ :: rest)) := by rfl

@[simp]
theorem bigOr_nil {L : Language.{0, 0}} : (bigOr [] : Concept L) = .neg .top := by rfl

@[simp]
theorem bigOr_singleton {L : Language.{0, 0}} (C : Concept L) : bigOr [C] = C := by rfl

@[simp]
theorem bigOr_cons_cons {L : Language.{0, 0}} (C₁ C₂ : Concept L) (rest : List (Concept L)) :
    bigOr (C₁ :: C₂ :: rest) = .or C₁ (bigOr (C₂ :: rest)) := by rfl

theorem isNormalized_normalizeConcept {L : Language.{0, 0}} (v : Vocabulary L) (C : Concept L) :
    (normalizeConcept v C).IsNormalized := by
  induction C with
  | top | atom _ | existsCD _ _ _ => trivial
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | existsRole _ _ ih => exact ih
  | forallRole _ _ ih => exact ih
  | forallCD k P ps =>
    apply isNormalized_bigAnd
    intro D hD
    rw [List.mem_filterMap] at hD
    rcases hD with ⟨i, _, hi⟩
    split_ifs at hi with h1 h2
    simp only [Option.some.injEq] at hi
    subst hi
    trivial

theorem evalConcept_normalizeConcept {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    [L.Structure D] (hsig : IsConcreteDomainSig L D) (hjepd : IsJEPD L D)
    (I : Interpretation D) (C : Concept L) :
    evalConcept I (normalizeConcept v C) = evalConcept I C := by
  induction C with
  | top | atom _ | existsCD _ _ _ => rfl
  | neg _ ih => simp [normalizeConcept, ih]
  | and _ _ ih₁ ih₂ => simp [normalizeConcept, ih₁, ih₂]
  | or _ _ ih₁ ih₂ =>
    ext d
    simp [normalizeConcept, ih₁, ih₂]
  | existsRole _ _ ih =>
    ext d
    simp [normalizeConcept, ih]
  | forallRole _ _ ih =>
    ext d
    simp [normalizeConcept, ih]
  | forallCD k P ps =>
    have hk : 1 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 := by omega
      subst hk0
      exact hsig.noNullary.false P
    have hpart : ∀ x : Fin k → D, ∃! Q : L.Relations k, Structure.RelMap Q x := by
      rcases hjepd k hk with hemp | huniq
      · exact (hemp.false P).elim
      · exact huniq
    ext d
    simp only [normalizeConcept, evalConcept_bigAnd, mem_evalConcept_forallCD]
    constructor
    · intro hall cs hcs
      obtain ⟨Q, hQ, _⟩ := hpart cs
      by_contra hnotP
      have hne : Q ≠ P := fun heq => hnotP (heq ▸ hQ)
      let i : Fin v.count := v.symbol.symm ⟨k, Q⟩
      have hsym : v.symbol i = ⟨k, Q⟩ := v.symbol.apply_symm_apply ⟨k, Q⟩
      have h1 : (v.symbol i).1 = k := congrArg Sigma.fst hsym
      have hQeq : (h1 ▸ (v.symbol i).2 : L.Relations k) = Q :=
        eq_of_heq ((eqRec_heq h1 _).trans (by rw [hsym]))
      have hidxne : (i.val == v.index ⟨k, P⟩) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have hi : i = v.symbol.symm ⟨k, P⟩ := Fin.ext heq
        have hsig_eq : (⟨k, Q⟩ : Σ n, L.Relations n) = ⟨k, P⟩ := by
          simpa [i] using congrArg v.symbol hi
        exact hne (eq_of_heq (Sigma.mk.inj hsig_eq).2)
      have hmem : Concept.neg (.existsCD k (h1 ▸ (v.symbol i).2) ps) ∈
          (List.finRange v.count).filterMap (fun j =>
            if h : (v.symbol j).1 = k then
              if j.val == v.index ⟨k, P⟩ then none
              else some (Concept.neg (.existsCD k (h ▸ (v.symbol j).2) ps))
            else none) := by
        rw [List.mem_filterMap]
        exact ⟨i, List.mem_finRange i, by simp [h1, hidxne]⟩
      have hneg := hall _ hmem
      simp only [evalConcept_neg, Set.mem_compl_iff, mem_evalConcept_existsCD, hQeq] at hneg
      exact hneg ⟨cs, hcs, hQ⟩
    · intro hP D' hD'
      rw [List.mem_filterMap] at hD'
      rcases hD' with ⟨i, _, hi⟩
      split_ifs at hi with h1 h2
      simp only [Option.some.injEq] at hi
      subst hi
      simp only [evalConcept_neg, Set.mem_compl_iff, mem_evalConcept_existsCD]
      rintro ⟨cs, hcs, hQ⟩
      have hPcs := hP cs hcs
      obtain ⟨_, _, huniq⟩ := hpart cs
      have hQP : (h1 ▸ (v.symbol i).2 : L.Relations k) = P :=
        (huniq _ hQ).trans (huniq _ hPcs).symm
      have hsym : v.symbol i = ⟨k, P⟩ := by
        refine Sigma.ext h1 ?_
        exact (eqRec_heq h1 (v.symbol i).2).symm.trans (heq_of_eq hQP)
      have hidx : i.val = v.index ⟨k, P⟩ := by
        unfold Vocabulary.index
        have : i = v.symbol.symm ⟨k, P⟩ := by rw [← hsym, Equiv.symm_apply_apply]
        exact congrArg Fin.val this
      exact h2 (beq_iff_eq.mpr hidx)

/-- Normalize an entire ontology (`main.tex:354-356`). -/
def normalizeOntology {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) : Ontology L where
  abox := O.abox.map fun
    | .concept C a => .concept (normalizeConcept v C) a
    | .role r a b => .role r a b
  tbox := O.tbox.map fun g => ⟨normalizeConcept v g.lhs, normalizeConcept v g.rhs⟩

@[simp]
theorem normalizeOntology_abox {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (normalizeOntology v O).abox = O.abox.map fun
      | .concept C a => .concept (normalizeConcept v C) a
      | .role r a b => .role r a b := by
  rfl

@[simp]
theorem normalizeOntology_tbox {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (normalizeOntology v O).tbox =
      O.tbox.map fun g => ⟨normalizeConcept v g.lhs, normalizeConcept v g.rhs⟩ := by
  rfl

theorem isNormalized_normalizeOntology {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (normalizeOntology v O).IsNormalized := by
  constructor
  · intro α hα
    rw [normalizeOntology, List.mem_map] at hα
    rcases hα with ⟨β, _, rfl⟩
    cases β with
    | concept C a => exact isNormalized_normalizeConcept v C
    | role r a b => trivial
  · intro g hg
    rw [normalizeOntology, List.mem_map] at hg
    rcases hg with ⟨g', _, rfl⟩
    exact ⟨isNormalized_normalizeConcept v g'.lhs, isNormalized_normalizeConcept v g'.rhs⟩

theorem modelsOntology_normalizeOntology_iff {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    [L.Structure D] (hsig : IsConcreteDomainSig L D) (hjepd : IsJEPD L D)
    (I : Interpretation D) (O : Ontology L) :
    ModelsOntology I (normalizeOntology v O) ↔ ModelsOntology I O := by
  constructor
  · rintro ⟨hab, htb⟩
    refine ⟨fun α hα => ?_, fun g hg => ?_⟩
    · have h := hab _ (List.mem_map_of_mem hα)
      cases α with
      | concept C a =>
        simpa [evalConcept_normalizeConcept v hsig hjepd] using h
      | role r a b => exact h
    · have h := htb _ (List.mem_map_of_mem hg)
      simpa [ModelsGCI, evalConcept_normalizeConcept v hsig hjepd] using h
  · rintro ⟨hab, htb⟩
    refine ⟨fun α hα => ?_, fun g hg => ?_⟩
    · rw [normalizeOntology, List.mem_map] at hα
      rcases hα with ⟨β, hβ, rfl⟩
      have h := hab β hβ
      cases β with
      | concept C a =>
        simpa [evalConcept_normalizeConcept v hsig hjepd] using h
      | role r a b => exact h
    · rw [normalizeOntology, List.mem_map] at hg
      rcases hg with ⟨g', hg', rfl⟩
      simpa [ModelsGCI, evalConcept_normalizeConcept v hsig hjepd] using htb g' hg'

/-! ### Section 4 Extensions: Predicate, Feature, and Singleton Assertions (`main.tex:673-755`) -/

/-- A predicate assertion $P(f_1(a_1), \dots, f_k(a_k))$ (`main.tex:676`). -/
@[ext]
structure PredAssertion (L : Language.{0, 0}) : Type where
  /-- Arity of the predicate. -/
  arity : ℕ
  /-- The predicate symbol. -/
  pred : L.Relations arity
  /-- The feature names $f_1, \dots, f_k$. -/
  feats : Fin arity → ℕ
  /-- The individual names $a_1, \dots, a_k$. -/
  inds : Fin arity → ℕ

/-- An $\mathcal{ALC}(\mathfrak{D})$ ontology with predicate assertions (`main.tex:676-682`). -/
@[ext]
structure PredOntology (L : Language.{0, 0}) : Type where
  /-- The underlying $\mathcal{ALC}(\mathfrak{D})$ ontology. -/
  base : Ontology L
  /-- Additional predicate assertions in the ABox. -/
  preds : List (PredAssertion L)

/-- Semantics of a predicate assertion (`main.tex:676`). -/
def ModelsPredAssertion {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (p : PredAssertion L) : Prop :=
  ∃ cs : Fin p.arity → D,
    (∀ i, I.interpFeat (p.feats i) (I.interpInd (p.inds i)) = some (cs i)) ∧
    Structure.RelMap p.pred cs

theorem modelsPredAssertion_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    {I : Interpretation D} {p : PredAssertion L} :
    ModelsPredAssertion I p ↔
      ∃ cs : Fin p.arity → D,
        (∀ i, I.interpFeat (p.feats i) (I.interpInd (p.inds i)) = some (cs i)) ∧
        Structure.RelMap p.pred cs := by
  rfl

/-- Model relation for ontologies with predicate assertions. -/
structure ModelsPredOntology {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (O : PredOntology L) : Prop where
  /-- `I` models the underlying ontology. -/
  base_models : ModelsOntology I O.base
  /-- `I` satisfies every predicate assertion. -/
  preds_models : ∀ p ∈ O.preds, ModelsPredAssertion I p

/-- Consistency problem for $\mathcal{ALC}(\mathfrak{D})$ with predicate assertions
(`thm:cd-assertions`, `main.tex:680-682`). -/
def ConsistentPred {L : Language.{0, 0}} (D : Type*) [L.Structure D] : Set (PredOntology L) :=
  {O | ∃ I : Interpretation D, ModelsPredOntology I O}

theorem mem_consistentPred_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    {O : PredOntology L} :
    O ∈ ConsistentPred D ↔ ∃ I : Interpretation D, ModelsPredOntology I O := by
  rfl

/-- A feature assertion $f(a, c)$ specifying $f^{\mathcal{I}}(a^{\mathcal{I}}) = c$
(`main.tex:676`). -/
@[ext]
structure FeatAssertion (D : Type*) where
  /-- The concrete feature name. -/
  feat : ℕ
  /-- The individual name. -/
  ind : ℕ
  /-- The concrete domain value. -/
  val : D

/-- An $\mathcal{ALC}(\mathfrak{D})$ ontology with feature assertions (`main.tex:676, 713-721`). -/
@[ext]
structure FeatOntology (L : Language.{0, 0}) (D : Type*) where
  /-- The underlying $\mathcal{ALC}(\mathfrak{D})$ ontology. -/
  base : Ontology L
  /-- Additional feature assertions in the ABox. -/
  feats : List (FeatAssertion D)

/-- Semantics of a feature assertion (`main.tex:676`). -/
def ModelsFeatAssertion {D : Type*} (I : Interpretation D) (fa : FeatAssertion D) : Prop :=
  I.interpFeat fa.feat (I.interpInd fa.ind) = some fa.val

theorem modelsFeatAssertion_iff {D : Type*} {I : Interpretation D} {fa : FeatAssertion D} :
    ModelsFeatAssertion I fa ↔ I.interpFeat fa.feat (I.interpInd fa.ind) = some fa.val := by
  rfl

/-- Model relation for ontologies with feature assertions. -/
structure ModelsFeatOntology {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (O : FeatOntology L D) : Prop where
  /-- `I` models the underlying ontology. -/
  base_models : ModelsOntology I O.base
  /-- `I` satisfies every feature assertion. -/
  feats_models : ∀ fa ∈ O.feats, ModelsFeatAssertion I fa

/-- Consistency problem for $\mathcal{ALC}(\mathfrak{D})$ with feature assertions
(`theo:feature-assertions`, `thm:homogeneous`, `main.tex:713-721`). -/
def ConsistentFeat {L : Language.{0, 0}} (D : Type*) [L.Structure D] : Set (FeatOntology L D) :=
  {O | ∃ I : Interpretation D, ModelsFeatOntology I O}

theorem mem_consistentFeat_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    {O : FeatOntology L D} :
    O ∈ ConsistentFeat D ↔ ∃ I : Interpretation D, ModelsFeatOntology I O := by
  rfl

/-- An $\mathcal{ALC}(\mathfrak{D})$ concept extended with additional singleton equality
predicates $=_c$ ($c \in D$) (`main.tex:705-715`). -/
inductive SingConcept (L : Language.{0, 0}) (D : Type*)
  | top
  | atom (A : ℕ)
  | neg (C : SingConcept L D)
  | and (C₁ C₂ : SingConcept L D)
  | or (C₁ C₂ : SingConcept L D)
  | existsRole (r : ℕ) (C : SingConcept L D)
  | forallRole (r : ℕ) (C : SingConcept L D)
  | existsCD (k : ℕ) (P : L.Relations k) (ps : Fin k → FeaturePath)
  | forallCD (k : ℕ) (P : L.Relations k) (ps : Fin k → FeaturePath)
  | existsSing (p : FeaturePath) (c : D)
  | forallSing (p : FeaturePath) (c : D)

/-- Semantics of a `SingConcept` (`main.tex:705, 711`). -/
def evalSingConcept {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) : SingConcept L D → Set I.Dom
  | .top => Set.univ
  | .atom A => I.interpConcept A
  | .neg C => (evalSingConcept I C)ᶜ
  | .and C₁ C₂ => evalSingConcept I C₁ ∩ evalSingConcept I C₂
  | .or C₁ C₂ => evalSingConcept I C₁ ∪ evalSingConcept I C₂
  | .existsRole r C => {d | ∃ e, I.interpRole r d e ∧ e ∈ evalSingConcept I C}
  | .forallRole r C => {d | ∀ e, I.interpRole r d e → e ∈ evalSingConcept I C}
  | .existsCD _ P ps =>
      {d | ∃ cs : Fin _ → D, (∀ i, cs i ∈ evalPath I (ps i) d) ∧ Structure.RelMap P cs}
  | .forallCD _ P ps =>
      {d | ∀ cs : Fin _ → D, (∀ i, cs i ∈ evalPath I (ps i) d) → Structure.RelMap P cs}
  | .existsSing p c => {d | c ∈ evalPath I p d}
  | .forallSing p c => {d | ∀ x ∈ evalPath I p d, x = c}

/-- GCI with additional singleton predicates. -/
@[ext]
structure SingGCI (L : Language.{0, 0}) (D : Type*) where
  /-- Left-hand concept. -/
  lhs : SingConcept L D
  /-- Right-hand concept. -/
  rhs : SingConcept L D

/-- ABox assertion with additional singleton predicates. -/
inductive SingABoxAssertion (L : Language.{0, 0}) (D : Type*)
  | concept (C : SingConcept L D) (a : ℕ)
  | role (r a b : ℕ)

/-- An $\mathcal{ALC}(\mathfrak{D})$ ontology with additional singleton predicates
(`theo:feature-assertions`, `main.tex:711-715`). -/
@[ext]
structure SingOntology (L : Language.{0, 0}) (D : Type*) where
  /-- ABox assertions. -/
  abox : List (SingABoxAssertion L D)
  /-- TBox GCIs. -/
  tbox : List (SingGCI L D)

/-- Model relation for ontologies with additional singleton predicates. -/
structure ModelsSingOntology {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (O : SingOntology L D) : Prop where
  /-- Every ABox assertion holds in `I`. -/
  abox_models : ∀ α ∈ O.abox, match α with
    | .concept C a => I.interpInd a ∈ evalSingConcept I C
    | .role r a b => I.interpRole r (I.interpInd a) (I.interpInd b)
  /-- Every TBox GCI holds in `I`. -/
  tbox_models : ∀ g ∈ O.tbox, evalSingConcept I g.lhs ⊆ evalSingConcept I g.rhs

/-- Consistency problem for $\mathcal{ALC}(\mathfrak{D})$ with additional singleton predicates
(`theo:feature-assertions`, `main.tex:713-715`). -/
def ConsistentSing {L : Language.{0, 0}} (D : Type*) [L.Structure D] :
    Set (SingOntology L D) :=
  {O | ∃ I : Interpretation D, ModelsSingOntology I O}

theorem mem_consistentSing_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    {O : SingOntology L D} :
    O ∈ ConsistentSing D ↔ ∃ I : Interpretation D, ModelsSingOntology I O := by
  rfl

@[simp]
theorem evalSingConcept_top {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) : evalSingConcept (L := L) I .top = Set.univ := by rfl

@[simp]
theorem evalSingConcept_atom {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (A : ℕ) :
    evalSingConcept (L := L) I (.atom A) = I.interpConcept A := by rfl

@[simp]
theorem evalSingConcept_neg {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (C : SingConcept L D) :
    evalSingConcept I (.neg C) = (evalSingConcept I C)ᶜ := by rfl

@[simp]
theorem evalSingConcept_and {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (C₁ C₂ : SingConcept L D) :
    evalSingConcept I (.and C₁ C₂) = evalSingConcept I C₁ ∩ evalSingConcept I C₂ := by rfl

@[simp]
theorem evalSingConcept_or {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (C₁ C₂ : SingConcept L D) :
    evalSingConcept I (.or C₁ C₂) = evalSingConcept I C₁ ∪ evalSingConcept I C₂ := by rfl

@[simp]
theorem mem_evalSingConcept_existsRole {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (r : ℕ) (C : SingConcept L D) (d : I.Dom) :
    d ∈ evalSingConcept I (.existsRole r C) ↔
      ∃ e, I.interpRole r d e ∧ e ∈ evalSingConcept I C := by rfl

@[simp]
theorem mem_evalSingConcept_forallRole {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (r : ℕ) (C : SingConcept L D) (d : I.Dom) :
    d ∈ evalSingConcept I (.forallRole r C) ↔
      ∀ e, I.interpRole r d e → e ∈ evalSingConcept I C := by rfl

@[simp]
theorem mem_evalSingConcept_existsCD {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) {k : ℕ} (P : L.Relations k) (ps : Fin k → FeaturePath) (d : I.Dom) :
    d ∈ evalSingConcept I (.existsCD k P ps) ↔
      ∃ cs : Fin k → D, (∀ i, cs i ∈ evalPath I (ps i) d) ∧ Structure.RelMap P cs := by rfl

@[simp]
theorem mem_evalSingConcept_forallCD {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) {k : ℕ} (P : L.Relations k) (ps : Fin k → FeaturePath) (d : I.Dom) :
    d ∈ evalSingConcept I (.forallCD k P ps) ↔
      ∀ cs : Fin k → D, (∀ i, cs i ∈ evalPath I (ps i) d) → Structure.RelMap P cs := by rfl

@[simp]
theorem mem_evalSingConcept_existsSing {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (p : FeaturePath) (c : D) (d : I.Dom) :
    d ∈ evalSingConcept (L := L) I (.existsSing p c) ↔ c ∈ evalPath I p d := by rfl

@[simp]
theorem mem_evalSingConcept_forallSing {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (p : FeaturePath) (c : D) (d : I.Dom) :
    d ∈ evalSingConcept (L := L) I (.forallSing p c) ↔ ∀ x ∈ evalPath I p d, x = c := by rfl

end Papers.arxiv_2405_19096
