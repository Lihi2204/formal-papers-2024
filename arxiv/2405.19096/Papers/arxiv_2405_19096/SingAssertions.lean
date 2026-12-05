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

public import Papers.arxiv_2405_19096.PredAssertions

/-!
# Semantic Reduction from Additional Singleton Predicates to Feature Assertions

This module constructs the positive-DNF equality representation from `IsJD` and `IsJEPD`, defines
the reduction `singToFeatOntology` eliminating additional singleton predicates $=_c$ ($c \in D$)
in favor of feature assertions $f_c(a, c)$ (`theo:feature-assertions`, `main.tex:713-715`,
Appendix `main.tex:1045-1058`), and proves its equi-consistency via restriction to the
ABox-reachable subdomain. Polynomial-time computability and **Theorem 3** are finalized in
`SingAssertionsPolyTime.lean`.

## Main definitions

* `PosAtom2`, `evalPosDNF`: positive relational atoms and positive DNF formulas in two variables.
* `eqFeatConcept`, `propRoleConcept`, `transExistsSing`, `transForallSing`, `transSingConcept`,
  `singToFeatOntology`: concepts and ontology translation eliminating singleton predicates.

## Main results

* `exists_posDNF_eq`: under `IsConcreteDomainSig`, `IsJEPD`, and `IsJD`, equality on `D` is
  definable by a fixed positive DNF over `L`.
* `toRPN_transSingConcept`: single-pass RPN token-expansion law for `transSingConcept`.
* `singToFeatOntology_equiv`: equi-consistency of `singToFeatOntology` with the input ontology.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Turing.MultiTapeTM

public section

namespace Papers.arxiv_2405_19096

/-! ### Positive DNF Representation of Equality from `IsJD` and `IsJEPD` -/

/-- A positive relational atom $P(v_1, \dots, v_k)$ with variables in `Fin 2`. -/
@[ext]
structure PosAtom2 (L : Language.{0, 0}) : Type where
  /-- Predicate arity. -/
  arity : ℕ
  /-- Predicate symbol. -/
  pred : L.Relations arity
  /-- Choice of variable `0` ($x$) or `1` ($y$) for each argument position. -/
  vars : Fin arity → Fin 2

/-- Interpretation of a two-variable positive atom on `(x, y)`. -/
def PosAtom2.eval {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (a : PosAtom2 L) (x y : D) : Prop :=
  Structure.RelMap a.pred (fun i => if a.vars i = 0 then x else y)

/-- Characterization of `PosAtom2.eval`. -/
theorem PosAtom2.eval_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (a : PosAtom2 L) (x y : D) :
    a.eval x y ↔ Structure.RelMap a.pred (fun i => if a.vars i = 0 then x else y) := by
  rfl

/-- Interpretation of a positive DNF formula (disjunction of conjunctions of `PosAtom2`) on
`(x, y)`. -/
def evalPosDNF {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (dnf : List (List (PosAtom2 L))) (x y : D) : Prop :=
  ∃ cl ∈ dnf, ∀ a ∈ cl, a.eval x y

/-- Characterization of `evalPosDNF`. -/
theorem evalPosDNF_iff {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (dnf : List (List (PosAtom2 L))) (x y : D) :
    evalPosDNF dnf x y ↔ ∃ cl ∈ dnf, ∀ a ∈ cl, a.eval x y := by
  rfl

private def varOfRelTerm {L : Language.{0, 0}} (hrel : L.IsRelational) :
    L.Term (Fin 2 ⊕ Fin 0) → Fin 2
  | .var (.inl i) => i
  | .var (.inr j) => Fin.elim0 j
  | .func f _ => ((hrel _).false f).elim

private theorem realize_varOfRelTerm {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (hrel : L.IsRelational) (t : L.Term (Fin 2 ⊕ Fin 0)) (x y : D) :
    t.realize (Sum.elim ![x, y] (default : Fin 0 → D)) =
      if varOfRelTerm hrel t = 0 then x else y := by
  cases t with
  | var v =>
    rcases v with i | j
    · fin_cases i <;> rfl
    · exact Fin.elim0 j
  | func f _ => exact ((hrel _).false f).elim

private def andPosDNF {L : Language.{0, 0}} (d₁ d₂ : List (List (PosAtom2 L))) :
    List (List (PosAtom2 L)) :=
  d₁.flatMap fun c₁ => d₂.map fun c₂ => c₁ ++ c₂

private theorem evalPosDNF_andPosDNF {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (d₁ d₂ : List (List (PosAtom2 L))) (x y : D) :
    evalPosDNF (andPosDNF d₁ d₂) x y ↔ evalPosDNF d₁ x y ∧ evalPosDNF d₂ x y := by
  unfold evalPosDNF andPosDNF
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, h⟩
    exact ⟨⟨c₁, hc₁, fun a ha => h a (List.mem_append_left c₂ ha)⟩,
      ⟨c₂, hc₂, fun a ha => h a (List.mem_append_right c₁ ha)⟩⟩
  · rintro ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
    refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with ha₁ | ha₂
    · exact h₁ a ha₁
    · exact h₂ a ha₂

private noncomputable def negPosAtom {L : Language.{0, 0}} (v : Vocabulary L)
    (a : PosAtom2 L) : List (List (PosAtom2 L)) := by
  classical
  exact (predsOfArity v a.arity).filterMap fun P' =>
    if P' = a.pred then none else some [⟨a.arity, P', a.vars⟩]

private theorem evalPosDNF_negPosAtom {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    [L.Structure D] (hno : IsEmpty (L.Relations 0)) (hjepd : IsJEPD L D)
    (a : PosAtom2 L) (x y : D) :
    evalPosDNF (negPosAtom v a) x y ↔ ¬ a.eval x y := by
  classical
  unfold evalPosDNF negPosAtom PosAtom2.eval
  simp only [List.mem_filterMap]
  have hk : 1 ≤ a.arity := by
    by_contra hlt
    have hk0 : a.arity = 0 := by omega
    rcases a with ⟨k, P, vars⟩
    subst hk0
    exact hno.false P
  rcases isJEPD_iff.mp hjepd a.arity hk with hemp | hex
  · exact False.elim (hemp.false a.pred)
  · obtain ⟨P₀, hP₀, huniq⟩ := hex (fun i => if a.vars i = 0 then x else y)
    constructor
    · rintro ⟨cl, ⟨P', _, hsome⟩, hcl⟩ ha
      by_cases hEq : P' = a.pred
      · simp [hEq] at hsome
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hsome
        subst hsome
        have hP' := hcl ⟨a.arity, P', a.vars⟩ List.mem_cons_self
        have h1 : P' = P₀ := huniq P' hP'
        have h2 : a.pred = P₀ := huniq a.pred ha
        exact hEq (h1.trans h2.symm)
    · intro hnot
      have hne : P₀ ≠ a.pred := fun hEq => hnot (hEq ▸ hP₀)
      refine ⟨[⟨a.arity, P₀, a.vars⟩], ⟨P₀, mem_predsOfArity v P₀, by simp [hne]⟩, ?_⟩
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact hP₀

private noncomputable def negPosDNF {L : Language.{0, 0}} (v : Vocabulary L)
    (d : List (List (PosAtom2 L))) : List (List (PosAtom2 L)) :=
  d.foldr (fun cl acc => andPosDNF (cl.flatMap (negPosAtom v)) acc) [ [] ]

private theorem evalPosDNF_negPosDNF {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    [L.Structure D] (hno : IsEmpty (L.Relations 0)) (hjepd : IsJEPD L D)
    (d : List (List (PosAtom2 L))) (x y : D) :
    evalPosDNF (negPosDNF v d) x y ↔ ¬ evalPosDNF d x y := by
  induction d with
  | nil =>
    simp [negPosDNF, evalPosDNF]
  | cons cl rest ih =>
    change evalPosDNF (andPosDNF (cl.flatMap (negPosAtom v)) (negPosDNF v rest)) x y ↔
      ¬ evalPosDNF (cl :: rest) x y
    rw [evalPosDNF_andPosDNF, ih]
    have hcl : evalPosDNF (cl.flatMap (negPosAtom v)) x y ↔ ¬ ∀ a ∈ cl, a.eval x y := by
      unfold evalPosDNF
      simp only [List.mem_flatMap, not_forall]
      constructor
      · rintro ⟨c', ⟨a, ha, hc'⟩, hsat⟩
        exact ⟨a, ha, (evalPosDNF_negPosAtom v hno hjepd a x y).mp ⟨c', hc', hsat⟩⟩
      · rintro ⟨a, ha, hnot⟩
        obtain ⟨c', hc', hsat⟩ := (evalPosDNF_negPosAtom v hno hjepd a x y).mpr hnot
        exact ⟨c', ⟨a, ha, hc'⟩, hsat⟩
    rw [hcl]
    simp only [evalPosDNF, List.mem_cons, exists_eq_or_imp, not_or]

/-- Under `IsConcreteDomainSig`, `IsJEPD`, and `IsJD`, equality on `D` is definable by a fixed
positive DNF formula over `L` (`main.tex:1053`). -/
theorem exists_posDNF_eq {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} [L.Structure D]
    (hsig : IsConcreteDomainSig L D) (hjepd : IsJEPD L D) (hjd : IsJD L D) :
    ∃ dnf : List (List (PosAtom2 L)), ∀ x y : D, evalPosDNF dnf x y ↔ x = y := by
  have hconv : ∀ {n : ℕ} (φ : L.BoundedFormula (Fin 2) n), IsQFEqFree φ →
      ∀ hn : n = 0, ∃ dnf : List (List (PosAtom2 L)),
        ∀ x y : D, (cast (congrArg (L.BoundedFormula (Fin 2)) hn) φ : L.Formula (Fin 2)).Realize
          ![x, y] ↔ evalPosDNF dnf x y := by
    intro n φ hqf
    induction hqf with
    | falsum =>
      intro hn; subst hn
      exact ⟨[], fun x y => by simp [Formula.Realize, BoundedFormula.Realize, evalPosDNF]⟩
    | rel R ts =>
      intro hn; subst hn
      refine ⟨[ [⟨_, R, fun i => varOfRelTerm hsig.isRelational (ts i)⟩] ], fun x y => ?_⟩
      simp only [cast_eq, Formula.Realize, BoundedFormula.Realize, evalPosDNF, List.mem_singleton,
        exists_eq_left, forall_eq, PosAtom2.eval]
      have harg : (fun i => (ts i).realize (Sum.elim ![x, y] (default : Fin 0 → D))) =
          (fun i => if varOfRelTerm hsig.isRelational (ts i) = 0 then x else y) := by
        funext i
        exact realize_varOfRelTerm hsig.isRelational (ts i) x y
      rw [harg]
    | imp hf₁ hf₂ ih₁ ih₂ =>
      intro hn; subst hn
      obtain ⟨d₁, hd₁⟩ := ih₁ rfl
      obtain ⟨d₂, hd₂⟩ := ih₂ rfl
      refine ⟨negPosDNF v d₁ ++ d₂, fun x y => ?_⟩
      have hor : evalPosDNF (negPosDNF v d₁ ++ d₂) x y ↔
          evalPosDNF (negPosDNF v d₁) x y ∨ evalPosDNF d₂ x y := by
        simp only [evalPosDNF, List.mem_append]
        constructor
        · rintro ⟨cl, h1 | h2, hs⟩
          · exact Or.inl ⟨cl, h1, hs⟩
          · exact Or.inr ⟨cl, h2, hs⟩
        · rintro (⟨cl, h1, hs⟩ | ⟨cl, h2, hs⟩)
          · exact ⟨cl, Or.inl h1, hs⟩
          · exact ⟨cl, Or.inr h2, hs⟩
      rw [hor, evalPosDNF_negPosDNF v hsig.noNullary hjepd]
      have h1 := hd₁ x y
      have h2 := hd₂ x y
      simp only [cast_eq] at h1 h2 ⊢
      rw [← h1, ← h2]
      simp only [Formula.Realize, BoundedFormula.realize_imp, imp_iff_not_or]
  obtain ⟨φ, hqf, hφ⟩ := isJD_iff.mp hjd
  obtain ⟨dnf, hdnf⟩ := hconv φ hqf rfl
  exact ⟨dnf, fun x y => (hdnf x y).symm.trans (hφ x y)⟩

/-! ### Concept Gadgets Built from the Equality DNF -/

/-- Concept $C_{fc, f}$ testing $f^{\mathcal{I}}(d) = f_c^{\mathcal{I}}(d)$ via `existsFeatTop`
and the equality DNF (`main.tex:1055`). -/
def eqFeatConcept {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) (fc f : ℕ) : Concept L :=
  Concept.and (existsFeatTop v k₀ f)
    (bigOr (dnf.map fun cl =>
      bigAnd (cl.map fun a =>
        Concept.existsCD a.arity a.pred (fun i => .feat (if a.vars i = 0 then fc else f)))))

/-- Unfolding identity for `eqFeatConcept`. -/
theorem eqFeatConcept_eq {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) (fc f : ℕ) :
    eqFeatConcept v k₀ dnf fc f =
      Concept.and (existsFeatTop v k₀ f)
        (bigOr (dnf.map fun cl =>
          bigAnd (cl.map fun a =>
            Concept.existsCD a.arity a.pred
              (fun i => .feat (if a.vars i = 0 then fc else f))))) := by
  rfl

/-- Concept $C_{fc, r}$ propagating $f_c$ across role `r` via the equality DNF
(`main.tex:1053`). -/
def propRoleConcept {L : Language.{0, 0}} (dnf : List (List (PosAtom2 L)))
    (fc r : ℕ) : Concept L :=
  bigOr (dnf.map fun cl =>
    bigAnd (cl.map fun a =>
      Concept.forallCD a.arity a.pred
        (fun i => if a.vars i = 0 then .feat fc else .roleFeat r fc)))

/-- Unfolding identity for `propRoleConcept`. -/
theorem propRoleConcept_eq {L : Language.{0, 0}} (dnf : List (List (PosAtom2 L)))
    (fc r : ℕ) :
    propRoleConcept dnf fc r =
      bigOr (dnf.map fun cl =>
        bigAnd (cl.map fun a =>
          Concept.forallCD a.arity a.pred
            (fun i => if a.vars i = 0 then .feat fc else .roleFeat r fc))) := by
  rfl

/-- Translation of $\exists p.{=_c}$ using helper feature `fc`. -/
def transExistsSing {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) (fc : ℕ) : FeaturePath → Concept L
  | .feat f => eqFeatConcept v k₀ dnf fc f
  | .roleFeat r f => .existsRole r (eqFeatConcept v k₀ dnf fc f)

@[simp]
theorem transExistsSing_feat {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) (fc f : ℕ) :
    transExistsSing v k₀ dnf fc (.feat f) = eqFeatConcept v k₀ dnf fc f := by
  rfl

@[simp]
theorem transExistsSing_roleFeat {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) (fc r f : ℕ) :
    transExistsSing v k₀ dnf fc (.roleFeat r f) =
      .existsRole r (eqFeatConcept v k₀ dnf fc f) := by
  rfl

/-- Translation of $\forall p.{=_c}$ using helper feature `fc`. -/
def transForallSing {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) (fc : ℕ) : FeaturePath → Concept L
  | .feat f => .or (.neg (existsFeatTop v k₀ f)) (eqFeatConcept v k₀ dnf fc f)
  | .roleFeat r f =>
      .forallRole r (.or (.neg (existsFeatTop v k₀ f)) (eqFeatConcept v k₀ dnf fc f))

@[simp]
theorem transForallSing_feat {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) (fc f : ℕ) :
    transForallSing v k₀ dnf fc (.feat f) =
      .or (.neg (existsFeatTop v k₀ f)) (eqFeatConcept v k₀ dnf fc f) := by
  rfl

@[simp]
theorem transForallSing_roleFeat {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) (fc r f : ℕ) :
    transForallSing v k₀ dnf fc (.roleFeat r f) =
      .forallRole r (.or (.neg (existsFeatTop v k₀ f)) (eqFeatConcept v k₀ dnf fc f)) := by
  rfl

private theorem mem_evalConcept_bigAnd' {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (cs : List (Concept L)) (d : I.Dom) :
    d ∈ evalConcept I (bigAnd cs) ↔ ∀ C ∈ cs, d ∈ evalConcept I C := by
  induction cs with
  | nil => simp
  | cons C rest ih =>
    cases rest with
    | nil => simp
    | cons C₂ rest' =>
      rw [bigAnd_cons_cons, evalConcept_and, Set.mem_inter_iff, ih]
      simp

private theorem mem_evalConcept_eqFeatConcept {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    [L.Structure D] {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hne : Nonempty (L.Relations k₀))
    (hjepd : IsJEPD L D) {dnf : List (List (PosAtom2 L))}
    (hdnf : ∀ x y : D, evalPosDNF dnf x y ↔ x = y)
    (I : Interpretation D) {fc f : ℕ} {d : I.Dom} {c : D}
    (hfc : I.interpFeat fc d = some c) :
    d ∈ evalConcept I (eqFeatConcept v k₀ dnf fc f) ↔ I.interpFeat f d = some c := by
  unfold eqFeatConcept
  rw [evalConcept_and, Set.mem_inter_iff, mem_evalConcept_existsFeatTop v hk₀ hne hjepd,
    mem_evalConcept_bigOr]
  constructor
  · rintro ⟨⟨y, hy⟩, C, hC, hdC⟩
    rw [List.mem_map] at hC
    rcases hC with ⟨cl, hcl, rfl⟩
    rw [mem_evalConcept_bigAnd'] at hdC
    have heval : evalPosDNF dnf c y := by
      refine ⟨cl, hcl, fun a ha => ?_⟩
      have hda := hdC _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
      rw [mem_evalConcept_existsCD] at hda
      rcases hda with ⟨cs, hcs, hrel⟩
      have hcsEq : cs = fun i => if a.vars i = 0 then c else y := by
        funext i
        have hi := (mem_evalPath_feat I _ d (cs i)).mp (hcs i)
        split_ifs at hi ⊢
        · rw [hfc] at hi; exact Option.some.inj hi.symm
        · rw [hy] at hi; exact Option.some.inj hi.symm
      rw [PosAtom2.eval, ← hcsEq]
      exact hrel
    have hcy : c = y := (hdnf c y).mp heval
    rw [hy, hcy]
  · intro hf
    refine ⟨⟨c, hf⟩, ?_⟩
    obtain ⟨cl, hcl, hsat⟩ := (hdnf c c).mpr rfl
    refine ⟨_, List.mem_map.mpr ⟨cl, hcl, rfl⟩, ?_⟩
    rw [mem_evalConcept_bigAnd']
    intro E hE
    rw [List.mem_map] at hE
    rcases hE with ⟨a, ha, rfl⟩
    rw [mem_evalConcept_existsCD]
    refine ⟨fun _ => c, fun i => ?_, ?_⟩
    · rw [mem_evalPath_feat]
      split_ifs <;> assumption
    · have h := hsat a ha
      simpa [PosAtom2.eval] using h

private theorem propRoleConcept_of_const {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    {dnf : List (List (PosAtom2 L))} (hdnf : ∀ x y : D, evalPosDNF dnf x y ↔ x = y)
    (I : Interpretation D) {fc r : ℕ} {c : D}
    (hfc : ∀ d : I.Dom, I.interpFeat fc d = some c) (d : I.Dom) :
    d ∈ evalConcept I (propRoleConcept dnf fc r) := by
  unfold propRoleConcept
  rw [mem_evalConcept_bigOr]
  obtain ⟨cl, hcl, hsat⟩ := (hdnf c c).mpr rfl
  refine ⟨_, List.mem_map.mpr ⟨cl, hcl, rfl⟩, ?_⟩
  rw [mem_evalConcept_bigAnd']
  intro E hE
  rw [List.mem_map] at hE
  rcases hE with ⟨a, ha, rfl⟩
  rw [mem_evalConcept_forallCD]
  intro cs hcs
  have hcsEq : cs = fun _ => c := by
    funext i
    have hi := hcs i
    split_ifs at hi
    · rw [mem_evalPath_feat, hfc d] at hi
      exact Option.some.inj hi.symm
    · obtain ⟨e, _, hfe⟩ := (mem_evalPath_roleFeat I r fc d (cs i)).mp hi
      rw [hfc e] at hfe
      exact Option.some.inj hfe.symm
  rw [hcsEq]
  have h := hsat a ha
  simpa [PosAtom2.eval] using h

private theorem propRoleConcept_step {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    {dnf : List (List (PosAtom2 L))} (hdnf : ∀ x y : D, evalPosDNF dnf x y ↔ x = y)
    (I : Interpretation D) {fc r : ℕ} {d e : I.Dom} {c y : D}
    (hprop : d ∈ evalConcept I (propRoleConcept dnf fc r))
    (hfc : I.interpFeat fc d = some c)
    (hr : I.interpRole r d e)
    (hfe : I.interpFeat fc e = some y) :
    I.interpFeat fc e = some c := by
  unfold propRoleConcept at hprop
  rw [mem_evalConcept_bigOr] at hprop
  rcases hprop with ⟨C, hC, hdC⟩
  rw [List.mem_map] at hC
  rcases hC with ⟨cl, hcl, rfl⟩
  rw [mem_evalConcept_bigAnd'] at hdC
  have heval : evalPosDNF dnf c y := by
    refine ⟨cl, hcl, fun a ha => ?_⟩
    have hda := hdC _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    rw [mem_evalConcept_forallCD] at hda
    rw [PosAtom2.eval]
    apply hda
    intro i
    split_ifs
    · rw [mem_evalPath_feat]; exact hfc
    · rw [mem_evalPath_roleFeat]; exact ⟨e, hr, hfe⟩
  have hcy : c = y := (hdnf c y).mp heval
  rw [hfe, hcy]

/-! ### Encoding-Based Constant Lookup and RPN-Level Translation -/

/-- First index of `x` in `l` comparing via the injective bit-string encoding `encD`. -/
def idxOfByEnc {D : Type*} (encD : D ↪ List Bool) (l : List D) (x : D) : ℕ :=
  (l.zipIdx.find? (fun p => encD p.1 == encD x)).elim l.length (fun p => p.2)

/-- Evaluation formula for `idxOfByEnc`. -/
theorem idxOfByEnc_eq {D : Type*} (encD : D ↪ List Bool) (l : List D) (x : D) :
    idxOfByEnc encD l x =
      (l.zipIdx.find? (fun p => encD p.1 == encD x)).elim l.length (fun p => p.2) := by
  rfl

private theorem idxOfByEnc_spec {D : Type*} (encD : D ↪ List Bool) {l : List D} {x : D}
    (hx : x ∈ l) :
    ∃ h : idxOfByEnc encD l x < l.length, l[idxOfByEnc encD l x]'h = x := by
  cases hfind : l.zipIdx.find? (fun p => encD p.1 == encD x) with
  | none =>
    exfalso
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hmem : (l[i], i) ∈ l.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
    have hfalse := List.find?_eq_none.mp hfind (l[i], i) hmem
    simp at hfalse
  | some p =>
    have heq : idxOfByEnc encD l x = p.2 := by simp [idxOfByEnc, hfind]
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    have hget := List.mem_zipIdx_iff_getElem?.mp hmem
    have hlt : p.2 < l.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    refine ⟨heq ▸ hlt, ?_⟩
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
    have hget' : l[idxOfByEnc encD l x]'(heq ▸ hlt) = l[p.2]'hlt := by simp [heq]
    exact hget'.trans (hget.trans (encD.injective hpred))

/-- Role names occurring in a `SingConceptToken`. -/
def singTokenRoles {D : Type*} : SingConceptToken D → List ℕ
  | .inl tok =>
      if tok.tag == 5 || tok.tag == 6 then [tok.argNat]
      else if tok.tag == 7 || tok.tag == 8 then tok.argPaths.flatMap FeaturePath.roles
      else []
  | .inr (_, (p, _)) => p.roles

@[simp]
theorem singTokenRoles_inl {D : Type*} (tok : ConceptToken) :
    singTokenRoles (D := D) (.inl tok) =
      if tok.tag == 5 || tok.tag == 6 then [tok.argNat]
      else if tok.tag == 7 || tok.tag == 8 then tok.argPaths.flatMap FeaturePath.roles
      else [] := by
  rfl

@[simp]
theorem singTokenRoles_inr {D : Type*} (b : Bool) (p : FeaturePath) (c : D) :
    singTokenRoles (.inr (b, (p, c))) = p.roles := by
  rfl

/-- Feature names occurring in a `SingConceptToken`. -/
def singTokenFeats {D : Type*} : SingConceptToken D → List ℕ
  | .inl tok =>
      if tok.tag == 7 || tok.tag == 8 then tok.argPaths.map FeaturePath.featName else []
  | .inr (_, (p, _)) => [p.featName]

@[simp]
theorem singTokenFeats_inl {D : Type*} (tok : ConceptToken) :
    singTokenFeats (D := D) (.inl tok) =
      if tok.tag == 7 || tok.tag == 8 then tok.argPaths.map FeaturePath.featName else [] := by
  rfl

@[simp]
theorem singTokenFeats_inr {D : Type*} (b : Bool) (p : FeaturePath) (c : D) :
    singTokenFeats (.inr (b, (p, c))) = [p.featName] := by
  rfl

/-- Concrete domain constants occurring in a `SingConceptToken`. -/
def singTokenConsts {D : Type*} : SingConceptToken D → List D
  | .inl _ => []
  | .inr (_, (_, c)) => [c]

@[simp]
theorem singTokenConsts_inl {D : Type*} (tok : ConceptToken) :
    singTokenConsts (D := D) (.inl tok) = [] := by
  rfl

@[simp]
theorem singTokenConsts_inr {D : Type*} (b : Bool) (p : FeaturePath) (c : D) :
    singTokenConsts (.inr (b, (p, c))) = [c] := by
  rfl

/-- All role names occurring in a `SingOntology`. -/
def singOntRoles {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (O : SingOntology L D) : List ℕ :=
  (O.abox.flatMap fun
    | .concept C _ => (C.toRPN v).flatMap singTokenRoles
    | .role r _ _ => [r]) ++
  (O.tbox.flatMap fun g =>
    (g.lhs.toRPN v).flatMap singTokenRoles ++ (g.rhs.toRPN v).flatMap singTokenRoles)

/-- Expansion of `singOntRoles`. -/
theorem singOntRoles_eq {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (O : SingOntology L D) :
    singOntRoles v O =
      (O.abox.flatMap fun
        | .concept C _ => (C.toRPN v).flatMap singTokenRoles
        | .role r _ _ => [r]) ++
      (O.tbox.flatMap fun g =>
        (g.lhs.toRPN v).flatMap singTokenRoles ++ (g.rhs.toRPN v).flatMap singTokenRoles) := by
  rfl

/-- All feature names occurring in a `SingOntology`. -/
def singOntFeats {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (O : SingOntology L D) : List ℕ :=
  (O.abox.flatMap fun
    | .concept C _ => (C.toRPN v).flatMap singTokenFeats
    | .role _ _ _ => []) ++
  (O.tbox.flatMap fun g =>
    (g.lhs.toRPN v).flatMap singTokenFeats ++ (g.rhs.toRPN v).flatMap singTokenFeats)

/-- Expansion of `singOntFeats`. -/
theorem singOntFeats_eq {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (O : SingOntology L D) :
    singOntFeats v O =
      (O.abox.flatMap fun
        | .concept C _ => (C.toRPN v).flatMap singTokenFeats
        | .role _ _ _ => []) ++
      (O.tbox.flatMap fun g =>
        (g.lhs.toRPN v).flatMap singTokenFeats ++ (g.rhs.toRPN v).flatMap singTokenFeats) := by
  rfl

/-- All singleton constants occurring in a `SingOntology`. -/
def singOntConsts {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (O : SingOntology L D) : List D :=
  (O.abox.flatMap fun
    | .concept C _ => (C.toRPN v).flatMap singTokenConsts
    | .role _ _ _ => []) ++
  (O.tbox.flatMap fun g =>
    (g.lhs.toRPN v).flatMap singTokenConsts ++ (g.rhs.toRPN v).flatMap singTokenConsts)

/-- Expansion of `singOntConsts`. -/
theorem singOntConsts_eq {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (O : SingOntology L D) :
    singOntConsts v O =
      (O.abox.flatMap fun
        | .concept C _ => (C.toRPN v).flatMap singTokenConsts
        | .role _ _ _ => []) ++
      (O.tbox.flatMap fun g =>
        (g.lhs.toRPN v).flatMap singTokenConsts ++ (g.rhs.toRPN v).flatMap singTokenConsts) := by
  rfl

/-- All ABox individuals occurring in a `SingOntology` together with base individual `0`. -/
def singOntInds {L : Language.{0, 0}} {D : Type*} (O : SingOntology L D) : List ℕ :=
  0 :: O.abox.flatMap fun
    | .concept _ a => [a]
    | .role _ a b => [a, b]

/-- Expansion of `singOntInds`. -/
theorem singOntInds_eq {L : Language.{0, 0}} {D : Type*} (O : SingOntology L D) :
    singOntInds O =
      0 :: O.abox.flatMap fun
        | .concept _ a => [a]
        | .role _ a b => [a, b] := by
  rfl

/-- Recursive translation of a `SingConcept L D` into a plain `Concept L` replacing each
singleton predicate $=_c$ using its fresh feature `fBase + idxOfByEnc encD consts c`. -/
def transSingConcept {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) {D : Type*} (encD : D ↪ List Bool)
    (fBase : ℕ) (consts : List D) : SingConcept L D → Concept L
  | .top => .top
  | .atom A => .atom A
  | .neg C => .neg (transSingConcept v k₀ dnf encD fBase consts C)
  | .and C₁ C₂ =>
      .and (transSingConcept v k₀ dnf encD fBase consts C₁)
        (transSingConcept v k₀ dnf encD fBase consts C₂)
  | .or C₁ C₂ =>
      .or (transSingConcept v k₀ dnf encD fBase consts C₁)
        (transSingConcept v k₀ dnf encD fBase consts C₂)
  | .existsRole r C => .existsRole r (transSingConcept v k₀ dnf encD fBase consts C)
  | .forallRole r C => .forallRole r (transSingConcept v k₀ dnf encD fBase consts C)
  | .existsCD k P ps => .existsCD k P ps
  | .forallCD k P ps => .forallCD k P ps
  | .existsSing p c =>
      transExistsSing v k₀ dnf (fBase + idxOfByEnc encD consts c) p
  | .forallSing p c =>
      transForallSing v k₀ dnf (fBase + idxOfByEnc encD consts c) p

/-- Token-level expansion corresponding to `transSingConcept` on RPN streams. -/
def transSingToken {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) {D : Type*} (encD : D ↪ List Bool)
    (fBase : ℕ) (consts : List D) : SingConceptToken D → List ConceptToken
  | .inl tok => [tok]
  | .inr (false, (p, c)) =>
      (transExistsSing v k₀ dnf (fBase + idxOfByEnc encD consts c) p).toRPN v
  | .inr (true, (p, c)) =>
      (transForallSing v k₀ dnf (fBase + idxOfByEnc encD consts c) p).toRPN v

@[simp]
theorem transSingToken_inl {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) {D : Type*} (encD : D ↪ List Bool)
    (fBase : ℕ) (consts : List D) (tok : ConceptToken) :
    transSingToken v k₀ dnf encD fBase consts (.inl tok) = [tok] := by
  rfl

@[simp]
theorem transSingToken_inr_false {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) {D : Type*} (encD : D ↪ List Bool)
    (fBase : ℕ) (consts : List D) (p : FeaturePath) (c : D) :
    transSingToken v k₀ dnf encD fBase consts (.inr (false, (p, c))) =
      (transExistsSing v k₀ dnf (fBase + idxOfByEnc encD consts c) p).toRPN v := by
  rfl

@[simp]
theorem transSingToken_inr_true {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) {D : Type*} (encD : D ↪ List Bool)
    (fBase : ℕ) (consts : List D) (p : FeaturePath) (c : D) :
    transSingToken v k₀ dnf encD fBase consts (.inr (true, (p, c))) =
      (transForallSing v k₀ dnf (fBase + idxOfByEnc encD consts c) p).toRPN v := by
  rfl

/-- `transSingConcept` acts on RPN token streams as a single `List.flatMap`. -/
theorem toRPN_transSingConcept {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) {D : Type*} (encD : D ↪ List Bool)
    (fBase : ℕ) (consts : List D) (C : SingConcept L D) :
    (transSingConcept v k₀ dnf encD fBase consts C).toRPN v =
      (C.toRPN v).flatMap (transSingToken v k₀ dnf encD fBase consts) := by
  induction C with
  | top | atom _ | existsCD _ _ _ | forallCD _ _ _ | existsSing _ _ | forallSing _ _ =>
    simp [transSingConcept, transSingToken]
  | neg C ih =>
    simp [transSingConcept, ih, transSingToken]
  | and C₁ C₂ ih₁ ih₂ =>
    simp [transSingConcept, ih₁, ih₂, transSingToken]
  | or C₁ C₂ ih₁ ih₂ =>
    simp [transSingConcept, ih₁, ih₂, transSingToken]
  | existsRole r C ih =>
    simp [transSingConcept, ih, transSingToken]
  | forallRole r C ih =>
    simp [transSingConcept, ih, transSingToken]

/-- Polynomial-time reduction from `SingOntology L D` to `FeatOntology L D`
(`theo:feature-assertions`, `main.tex:1045-1058`). -/
def singToFeatOntology {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) {D : Type*} (encD : D ↪ List Bool)
    (O : SingOntology L D) : FeatOntology L D :=
  let roles := singOntRoles v O
  let feats := singOntFeats v O
  let consts := singOntConsts v O
  let inds := singOntInds O
  let fBase := feats.sum + 1
  let transC := transSingConcept v k₀ dnf encD fBase consts
  let abox' : List (ABoxAssertion L) := O.abox.map fun
    | .concept C a => .concept (transC C) a
    | .role r a b => .role r a b
  let tboxOrig : List (GCI L) := O.tbox.map fun g => ⟨transC g.lhs, transC g.rhs⟩
  let tboxTot : List (GCI L) :=
    (List.range consts.length).map fun i => ⟨.top, existsFeatTop v k₀ (fBase + i)⟩
  let tboxProp : List (GCI L) :=
    (List.range consts.length).flatMap fun i =>
      roles.map fun r => ⟨.top, propRoleConcept dnf (fBase + i) r⟩
  let featAsserts : List (FeatAssertion D) :=
    consts.zipIdx.flatMap fun p =>
      inds.map fun a => ⟨fBase + p.2, a, p.1⟩
  { base := { abox := abox', tbox := tboxOrig ++ tboxTot ++ tboxProp }
    feats := featAsserts }

/-- Expansion of `singToFeatOntology`. -/
theorem singToFeatOntology_eq {L : Language.{0, 0}} (v : Vocabulary L) (k₀ : ℕ)
    (dnf : List (List (PosAtom2 L))) {D : Type*} (encD : D ↪ List Bool)
    (O : SingOntology L D) :
    singToFeatOntology v k₀ dnf encD O =
      let roles := singOntRoles v O
      let feats := singOntFeats v O
      let consts := singOntConsts v O
      let inds := singOntInds O
      let fBase := feats.sum + 1
      let transC := transSingConcept v k₀ dnf encD fBase consts
      { base :=
          { abox := O.abox.map fun
              | .concept C a => .concept (transC C) a
              | .role r a b => .role r a b
            tbox :=
              (O.tbox.map fun g => ⟨transC g.lhs, transC g.rhs⟩) ++
              ((List.range consts.length).map fun i => ⟨.top, existsFeatTop v k₀ (fBase + i)⟩) ++
              ((List.range consts.length).flatMap fun i =>
                roles.map fun r => ⟨.top, propRoleConcept dnf (fBase + i) r⟩) }
        feats := consts.zipIdx.flatMap fun p =>
          inds.map fun a => ⟨fBase + p.2, a, p.1⟩ } := by
  rfl

/-! ### Equi-Consistency Proof via Reachable Subdomain Restriction -/

private inductive Reachable {D : Type*} (I : Interpretation D)
    (inds roles : List ℕ) : I.Dom → Prop
  | base (a : ℕ) (ha : a ∈ inds) : Reachable I inds roles (I.interpInd a)
  | step (r : ℕ) (hr : r ∈ roles) {d e : I.Dom} :
      Reachable I inds roles d → I.interpRole r d e → Reachable I inds roles e

private theorem evalSingConcept_trans_forward {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    [L.Structure D] {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hne : Nonempty (L.Relations k₀))
    (hjepd : IsJEPD L D) {dnf : List (List (PosAtom2 L))}
    (hdnf : ∀ x y : D, evalPosDNF dnf x y ↔ x = y)
    (encD : D ↪ List Bool) (I : Interpretation D) (fBase : ℕ) (consts : List D)
    (interpFeat' : ℕ → I.Dom → Option D)
    (hOrig : ∀ f < fBase, ∀ d, interpFeat' f d = I.interpFeat f d)
    (hConst : ∀ i (hi : i < consts.length), ∀ d, interpFeat' (fBase + i) d = some consts[i])
    (C : SingConcept L D)
    (hFeats : ∀ f ∈ (C.toRPN v).flatMap singTokenFeats, f < fBase)
    (hConsts : ∀ c ∈ (C.toRPN v).flatMap singTokenConsts, c ∈ consts)
    (d : I.Dom) :
    d ∈ evalConcept { I with interpFeat := interpFeat' }
        (transSingConcept v k₀ dnf encD fBase consts C) ↔
      d ∈ evalSingConcept I C := by
  let I' : Interpretation D := { I with interpFeat := interpFeat' }
  induction C generalizing d with
  | top => simp [transSingConcept, evalConcept_top, evalSingConcept_top]
  | atom A => simp [transSingConcept, evalConcept_atom, evalSingConcept_atom]
  | neg C ih =>
    simp only [SingConcept.toRPN_neg, List.flatMap_append, List.mem_append] at hFeats hConsts
    simp only [transSingConcept, evalConcept_neg, evalSingConcept_neg, Set.mem_compl_iff]
    exact not_congr (ih (fun f hf => hFeats f (Or.inl hf)) (fun c hc => hConsts c (Or.inl hc)) d)
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [SingConcept.toRPN_and, List.flatMap_append, List.mem_append] at hFeats hConsts
    simp only [transSingConcept, evalConcept_and, evalSingConcept_and, Set.mem_inter_iff]
    exact and_congr
      (ih₁ (fun f hf => hFeats f (Or.inl (Or.inl hf)))
        (fun c hc => hConsts c (Or.inl (Or.inl hc))) d)
      (ih₂ (fun f hf => hFeats f (Or.inl (Or.inr hf)))
        (fun c hc => hConsts c (Or.inl (Or.inr hc))) d)
  | or C₁ C₂ ih₁ ih₂ =>
    simp only [SingConcept.toRPN_or, List.flatMap_append, List.mem_append] at hFeats hConsts
    simp only [transSingConcept, evalConcept_or, evalSingConcept_or, Set.mem_union]
    exact or_congr
      (ih₁ (fun f hf => hFeats f (Or.inl (Or.inl hf)))
        (fun c hc => hConsts c (Or.inl (Or.inl hc))) d)
      (ih₂ (fun f hf => hFeats f (Or.inl (Or.inr hf)))
        (fun c hc => hConsts c (Or.inl (Or.inr hc))) d)
  | existsRole r C ih =>
    simp only [SingConcept.toRPN_existsRole, List.flatMap_append, List.mem_append] at hFeats hConsts
    simp only [transSingConcept, mem_evalConcept_existsRole, mem_evalSingConcept_existsRole]
    exact exists_congr fun e => and_congr Iff.rfl
      (ih (fun f hf => hFeats f (Or.inl hf)) (fun c hc => hConsts c (Or.inl hc)) e)
  | forallRole r C ih =>
    simp only [SingConcept.toRPN_forallRole, List.flatMap_append, List.mem_append] at hFeats hConsts
    simp only [transSingConcept, mem_evalConcept_forallRole, mem_evalSingConcept_forallRole]
    exact forall_congr' fun e => imp_congr Iff.rfl
      (ih (fun f hf => hFeats f (Or.inl hf)) (fun c hc => hConsts c (Or.inl hc)) e)
  | existsCD k P ps =>
    have hpath : ∀ i c, c ∈ evalPath I' (ps i) d ↔ c ∈ evalPath I (ps i) d := by
      intro i c
      have hf : (ps i).featName < fBase := hFeats (ps i).featName (by
        simp only [SingConcept.toRPN_existsCD, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, singTokenFeats, ConceptToken.tag_existsCD,
          ConceptToken.argPaths_existsCD]
        exact List.mem_map.mpr ⟨ps i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩)
      cases hp : ps i with
      | feat f =>
        rw [hp, FeaturePath.featName_feat] at hf
        simp [mem_evalPath_feat, I', hOrig f hf]
      | roleFeat r f =>
        rw [hp, FeaturePath.featName_roleFeat] at hf
        simp [mem_evalPath_roleFeat, I', hOrig f hf]
    simp only [transSingConcept, mem_evalConcept_existsCD, mem_evalSingConcept_existsCD]
    exact exists_congr fun cs => and_congr (forall_congr' fun i => hpath i (cs i)) Iff.rfl
  | forallCD k P ps =>
    have hpath : ∀ i c, c ∈ evalPath I' (ps i) d ↔ c ∈ evalPath I (ps i) d := by
      intro i c
      have hf : (ps i).featName < fBase := hFeats (ps i).featName (by
        simp only [SingConcept.toRPN_forallCD, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, singTokenFeats, ConceptToken.tag_forallCD,
          ConceptToken.argPaths_forallCD]
        exact List.mem_map.mpr ⟨ps i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩)
      cases hp : ps i with
      | feat f =>
        rw [hp, FeaturePath.featName_feat] at hf
        simp [mem_evalPath_feat, I', hOrig f hf]
      | roleFeat r f =>
        rw [hp, FeaturePath.featName_roleFeat] at hf
        simp [mem_evalPath_roleFeat, I', hOrig f hf]
    simp only [transSingConcept, mem_evalConcept_forallCD, mem_evalSingConcept_forallCD]
    exact forall_congr' fun cs => imp_congr (forall_congr' fun i => hpath i (cs i)) Iff.rfl
  | existsSing p c =>
    have hc : c ∈ consts := hConsts c (by simp [singTokenConsts])
    obtain ⟨hidx, hget⟩ := idxOfByEnc_spec encD hc
    have hfc : ∀ x : I.Dom, I'.interpFeat (fBase + idxOfByEnc encD consts c) x = some c := fun x =>
      by simpa [I', hget] using hConst (idxOfByEnc encD consts c) hidx x
    have hf : p.featName < fBase := hFeats p.featName (by simp [singTokenFeats])
    cases p with
    | feat f =>
      rw [FeaturePath.featName_feat] at hf
      simp only [transSingConcept, transExistsSing, mem_evalSingConcept_existsSing,
        mem_evalPath_feat]
      rw [mem_evalConcept_eqFeatConcept v hk₀ hne hjepd hdnf I' (hfc d)]
      simp [I', hOrig f hf]
    | roleFeat r f =>
      rw [FeaturePath.featName_roleFeat] at hf
      simp only [transSingConcept, transExistsSing, mem_evalConcept_existsRole,
        mem_evalSingConcept_existsSing, mem_evalPath_roleFeat]
      exact exists_congr fun e => and_congr Iff.rfl
        ((mem_evalConcept_eqFeatConcept v hk₀ hne hjepd hdnf I' (hfc e)).trans
          (by simp [I', hOrig f hf]))
  | forallSing p c =>
    have hc : c ∈ consts := hConsts c (by simp [singTokenConsts])
    obtain ⟨hidx, hget⟩ := idxOfByEnc_spec encD hc
    have hfc : ∀ x : I.Dom, I'.interpFeat (fBase + idxOfByEnc encD consts c) x = some c := fun x =>
      by simpa [I', hget] using hConst (idxOfByEnc encD consts c) hidx x
    have hf : p.featName < fBase := hFeats p.featName (by simp [singTokenFeats])
    have hforFeat : ∀ (f : ℕ), f < fBase → ∀ x : I.Dom,
        x ∈ evalConcept I' (.or (.neg (existsFeatTop v k₀ f))
            (eqFeatConcept v k₀ dnf (fBase + idxOfByEnc encD consts c) f)) ↔
          ∀ y, I.interpFeat f x = some y → y = c := by
      intro f hff x
      rw [evalConcept_or, Set.mem_union, evalConcept_neg, Set.mem_compl_iff,
        mem_evalConcept_existsFeatTop v hk₀ hne hjepd,
        mem_evalConcept_eqFeatConcept v hk₀ hne hjepd hdnf I' (hfc x)]
      simp only [I', hOrig f hff]
      cases hfx : I.interpFeat f x with
      | none => simp
      | some v0 => simp [eq_comm]
    cases p with
    | feat f =>
      rw [FeaturePath.featName_feat] at hf
      simpa only [transSingConcept, transForallSing, mem_evalSingConcept_forallSing,
        mem_evalPath_feat] using hforFeat f hf d
    | roleFeat r f =>
      rw [FeaturePath.featName_roleFeat] at hf
      simp only [transSingConcept, transForallSing, mem_evalConcept_forallRole,
        mem_evalSingConcept_forallSing, mem_evalPath_roleFeat]
      constructor
      · intro h y ⟨e, hre, hfe⟩
        exact (hforFeat f hf e).mp (h e hre) y hfe
      · intro h e hre
        exact (hforFeat f hf e).mpr fun y hfe => h y ⟨e, hre, hfe⟩

private def restrictInterp {D : Type*} (I : Interpretation D) (inds roles : List ℕ)
    (h0 : 0 ∈ inds) : Interpretation D where
  Dom := {d : I.Dom // Reachable I inds roles d}
  nonemptyDom := ⟨⟨I.interpInd 0, Reachable.base 0 h0⟩⟩
  interpInd a :=
    if ha : a ∈ inds then ⟨I.interpInd a, Reachable.base a ha⟩
    else ⟨I.interpInd 0, Reachable.base 0 h0⟩
  interpConcept A := {d | d.val ∈ I.interpConcept A}
  interpRole r d e := I.interpRole r d.val e.val
  interpFeat f d := I.interpFeat f d.val

private theorem evalSingConcept_trans_backward {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    [L.Structure D] {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hne : Nonempty (L.Relations k₀))
    (hjepd : IsJEPD L D) {dnf : List (List (PosAtom2 L))}
    (hdnf : ∀ x y : D, evalPosDNF dnf x y ↔ x = y)
    (encD : D ↪ List Bool) (I : Interpretation D) (inds roles : List ℕ)
    (h0 : 0 ∈ inds) (fBase : ℕ) (consts : List D)
    (hReachFeat : ∀ i (hi : i < consts.length), ∀ d,
      Reachable I inds roles d → I.interpFeat (fBase + i) d = some consts[i])
    (C : SingConcept L D)
    (hRoles : ∀ r ∈ (C.toRPN v).flatMap singTokenRoles, r ∈ roles)
    (hConsts : ∀ c ∈ (C.toRPN v).flatMap singTokenConsts, c ∈ consts)
    (d : (restrictInterp I inds roles h0).Dom) :
    d ∈ evalSingConcept (restrictInterp I inds roles h0) C ↔
      d.val ∈ evalConcept I (transSingConcept v k₀ dnf encD fBase consts C) := by
  induction C generalizing d with
  | top => simp [transSingConcept, evalConcept_top, evalSingConcept_top]
  | atom A =>
    simp only [transSingConcept, evalConcept_atom, evalSingConcept_atom, restrictInterp]
    exact Iff.rfl
  | neg C ih =>
    simp only [SingConcept.toRPN_neg, List.flatMap_append, List.mem_append] at hRoles hConsts
    simp only [transSingConcept, evalConcept_neg, evalSingConcept_neg, Set.mem_compl_iff]
    exact not_congr (ih (fun r hr => hRoles r (Or.inl hr)) (fun c hc => hConsts c (Or.inl hc)) d)
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [SingConcept.toRPN_and, List.flatMap_append, List.mem_append] at hRoles hConsts
    simp only [transSingConcept, evalConcept_and, evalSingConcept_and, Set.mem_inter_iff]
    exact and_congr
      (ih₁ (fun r hr => hRoles r (Or.inl (Or.inl hr)))
        (fun c hc => hConsts c (Or.inl (Or.inl hc))) d)
      (ih₂ (fun r hr => hRoles r (Or.inl (Or.inr hr)))
        (fun c hc => hConsts c (Or.inl (Or.inr hc))) d)
  | or C₁ C₂ ih₁ ih₂ =>
    simp only [SingConcept.toRPN_or, List.flatMap_append, List.mem_append] at hRoles hConsts
    simp only [transSingConcept, evalConcept_or, evalSingConcept_or, Set.mem_union]
    exact or_congr
      (ih₁ (fun r hr => hRoles r (Or.inl (Or.inl hr)))
        (fun c hc => hConsts c (Or.inl (Or.inl hc))) d)
      (ih₂ (fun r hr => hRoles r (Or.inl (Or.inr hr)))
        (fun c hc => hConsts c (Or.inl (Or.inr hc))) d)
  | existsRole r C ih =>
    have hr : r ∈ roles := hRoles r (by
      simp only [SingConcept.toRPN_existsRole, List.flatMap_append, List.mem_append]
      exact Or.inr (by simp [singTokenRoles]))
    simp only [SingConcept.toRPN_existsRole, List.flatMap_append, List.mem_append] at hRoles hConsts
    simp only [transSingConcept, mem_evalSingConcept_existsRole, mem_evalConcept_existsRole]
    constructor
    · rintro ⟨e, hre, heC⟩
      exact ⟨e.val, hre, (ih (fun r' hr' => hRoles r' (Or.inl hr'))
        (fun c hc => hConsts c (Or.inl hc)) e).mp heC⟩
    · rintro ⟨e, hre, heC⟩
      have heR : Reachable I inds roles e := Reachable.step r hr d.2 hre
      exact ⟨⟨e, heR⟩, hre, (ih (fun r' hr' => hRoles r' (Or.inl hr'))
        (fun c hc => hConsts c (Or.inl hc)) ⟨e, heR⟩).mpr heC⟩
  | forallRole r C ih =>
    have hr : r ∈ roles := hRoles r (by
      simp only [SingConcept.toRPN_forallRole, List.flatMap_append, List.mem_append]
      exact Or.inr (by simp [singTokenRoles]))
    simp only [SingConcept.toRPN_forallRole, List.flatMap_append, List.mem_append] at hRoles hConsts
    simp only [transSingConcept, mem_evalSingConcept_forallRole, mem_evalConcept_forallRole]
    constructor
    · intro h e hre
      have heR : Reachable I inds roles e := Reachable.step r hr d.2 hre
      exact (ih (fun r' hr' => hRoles r' (Or.inl hr'))
        (fun c hc => hConsts c (Or.inl hc)) ⟨e, heR⟩).mp (h ⟨e, heR⟩ hre)
    · intro h e hre
      exact (ih (fun r' hr' => hRoles r' (Or.inl hr'))
        (fun c hc => hConsts c (Or.inl hc)) e).mpr (h e.val hre)
  | existsCD k P ps =>
    have hpath : ∀ i c, c ∈ evalPath (restrictInterp I inds roles h0) (ps i) d ↔
        c ∈ evalPath I (ps i) d.val := by
      intro i c
      cases hp : ps i with
      | feat f => rw [mem_evalPath_feat, mem_evalPath_feat]; rfl
      | roleFeat r f =>
        have hr : r ∈ roles := hRoles r (by
          simp only [SingConcept.toRPN_existsCD, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, singTokenRoles, ConceptToken.tag_existsCD,
            ConceptToken.argPaths_existsCD]
          exact List.mem_flatMap.mpr ⟨.roleFeat r f,
            by rw [← hp]; exact List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩)
        simp only [mem_evalPath_roleFeat]
        constructor
        · rintro ⟨e, hre, hfe⟩; exact ⟨e.val, hre, hfe⟩
        · rintro ⟨e, hre, hfe⟩; exact ⟨⟨e, Reachable.step r hr d.2 hre⟩, hre, hfe⟩
    simp only [transSingConcept, mem_evalSingConcept_existsCD, mem_evalConcept_existsCD]
    exact exists_congr fun cs => and_congr (forall_congr' fun i => hpath i (cs i)) Iff.rfl
  | forallCD k P ps =>
    have hpath : ∀ i c, c ∈ evalPath (restrictInterp I inds roles h0) (ps i) d ↔
        c ∈ evalPath I (ps i) d.val := by
      intro i c
      cases hp : ps i with
      | feat f => rw [mem_evalPath_feat, mem_evalPath_feat]; rfl
      | roleFeat r f =>
        have hr : r ∈ roles := hRoles r (by
          simp only [SingConcept.toRPN_forallCD, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, singTokenRoles, ConceptToken.tag_forallCD,
            ConceptToken.argPaths_forallCD]
          exact List.mem_flatMap.mpr ⟨.roleFeat r f,
            by rw [← hp]; exact List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩)
        simp only [mem_evalPath_roleFeat]
        constructor
        · rintro ⟨e, hre, hfe⟩; exact ⟨e.val, hre, hfe⟩
        · rintro ⟨e, hre, hfe⟩; exact ⟨⟨e, Reachable.step r hr d.2 hre⟩, hre, hfe⟩
    simp only [transSingConcept, mem_evalSingConcept_forallCD, mem_evalConcept_forallCD]
    exact forall_congr' fun cs => imp_congr (forall_congr' fun i => hpath i (cs i)) Iff.rfl
  | existsSing p c =>
    have hc : c ∈ consts := hConsts c (by simp [singTokenConsts])
    obtain ⟨hidx, hget⟩ := idxOfByEnc_spec encD hc
    have hfc : ∀ x : I.Dom, Reachable I inds roles x →
        I.interpFeat (fBase + idxOfByEnc encD consts c) x = some c := fun x hx => by
      simpa [hget] using hReachFeat (idxOfByEnc encD consts c) hidx x hx
    cases p with
    | feat f =>
      simp only [transSingConcept, transExistsSing, mem_evalSingConcept_existsSing,
        mem_evalPath_feat]
      exact (mem_evalConcept_eqFeatConcept v hk₀ hne hjepd hdnf I (hfc d.val d.2)).symm
    | roleFeat r f =>
      have hr : r ∈ roles := hRoles r (by simp [singTokenRoles])
      simp only [transSingConcept, transExistsSing, mem_evalSingConcept_existsSing,
        mem_evalPath_roleFeat, mem_evalConcept_existsRole]
      constructor
      · rintro ⟨e, hre, hfe⟩
        exact ⟨e.val, hre,
          (mem_evalConcept_eqFeatConcept v hk₀ hne hjepd hdnf I (hfc e.val e.2)).mpr hfe⟩
      · rintro ⟨e, hre, heC⟩
        have heR : Reachable I inds roles e := Reachable.step r hr d.2 hre
        exact ⟨⟨e, heR⟩, hre,
          (mem_evalConcept_eqFeatConcept v hk₀ hne hjepd hdnf I (hfc e heR)).mp heC⟩
  | forallSing p c =>
    have hc : c ∈ consts := hConsts c (by simp [singTokenConsts])
    obtain ⟨hidx, hget⟩ := idxOfByEnc_spec encD hc
    have hfc : ∀ x : I.Dom, Reachable I inds roles x →
        I.interpFeat (fBase + idxOfByEnc encD consts c) x = some c := fun x hx => by
      simpa [hget] using hReachFeat (idxOfByEnc encD consts c) hidx x hx
    have hforFeat : ∀ (f : ℕ) (x : I.Dom), Reachable I inds roles x →
        ((∀ y, I.interpFeat f x = some y → y = c) ↔
          x ∈ evalConcept I (.or (.neg (existsFeatTop v k₀ f))
            (eqFeatConcept v k₀ dnf (fBase + idxOfByEnc encD consts c) f))) := by
      intro f x hx
      rw [evalConcept_or, Set.mem_union, evalConcept_neg, Set.mem_compl_iff,
        mem_evalConcept_existsFeatTop v hk₀ hne hjepd,
        mem_evalConcept_eqFeatConcept v hk₀ hne hjepd hdnf I (hfc x hx)]
      cases hfx : I.interpFeat f x with
      | none => simp
      | some v0 => simp [eq_comm]
    cases p with
    | feat f =>
      simp only [transSingConcept, transForallSing, mem_evalSingConcept_forallSing,
        mem_evalPath_feat]
      exact hforFeat f d.val d.2
    | roleFeat r f =>
      have hr : r ∈ roles := hRoles r (by simp [singTokenRoles])
      simp only [transSingConcept, transForallSing, mem_evalSingConcept_forallSing,
        mem_evalPath_roleFeat, mem_evalConcept_forallRole]
      constructor
      · intro h e hre
        have heR : Reachable I inds roles e := Reachable.step r hr d.2 hre
        exact (hforFeat f e heR).mp fun y hfe => h y ⟨⟨e, heR⟩, hre, hfe⟩
      · intro h y ⟨e, hre, hfe⟩
        exact (hforFeat f e.val e.2).mpr (h e.val hre) y hfe

private theorem list_le_sum_of_mem' {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · simp
    · have := ih hmem; simp; omega

/-- Equi-consistency of `singToFeatOntology` with `O` (`main.tex:1045-1058`). -/
theorem singToFeatOntology_equiv {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    [L.Structure D] {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hne : Nonempty (L.Relations k₀))
    (hjepd : IsJEPD L D) {dnf : List (List (PosAtom2 L))}
    (hdnf : ∀ x y : D, evalPosDNF dnf x y ↔ x = y)
    (encD : D ↪ List Bool) (O : SingOntology L D) :
    O ∈ ConsistentSing D ↔ singToFeatOntology v k₀ dnf encD O ∈ ConsistentFeat D := by
  let roles := singOntRoles v O
  let feats := singOntFeats v O
  let consts := singOntConsts v O
  let inds := singOntInds O
  let fBase := feats.sum + 1
  rw [mem_consistentSing_iff, mem_consistentFeat_iff]
  constructor
  · rintro ⟨I, hABox, hTBox⟩
    let interpFeat' : ℕ → I.Dom → Option D := fun f d =>
      if f < fBase then I.interpFeat f d
      else if h : f - fBase < consts.length then some consts[f - fBase]
      else none
    let I' : Interpretation D := { I with interpFeat := interpFeat' }
    have hOrig : ∀ f < fBase, ∀ d, interpFeat' f d = I.interpFeat f d := fun f hf d => by
      simp [interpFeat', hf]
    have hConst : ∀ i (hi : i < consts.length), ∀ d, interpFeat' (fBase + i) d = some consts[i] :=
      fun i hi d => by
        have hnotlt : ¬ (fBase + i < fBase) := by omega
        simp [interpFeat', hnotlt, hi]
    have hFeatLt : ∀ f ∈ feats, f < fBase := fun f hf => by
      have := list_le_sum_of_mem' hf; omega
    refine ⟨I', ⟨?_, ?_⟩, ?_⟩
    · intro α hα
      simp only [singToFeatOntology, List.mem_map] at hα
      rcases hα with ⟨α₀, hα₀, rfl⟩
      have hsat := hABox α₀ hα₀
      cases α₀ with
      | concept C a =>
        rw [modelsABoxAssertion_concept]
        exact (evalSingConcept_trans_forward v hk₀ hne hjepd hdnf encD I fBase consts interpFeat'
          hOrig hConst C
          (fun f hf => hFeatLt f (by
            simp only [feats, singOntFeats, List.mem_append, List.mem_flatMap]
            exact Or.inl ⟨.concept C a, hα₀, hf⟩))
          (fun c hc => by
            simp only [consts, singOntConsts, List.mem_append, List.mem_flatMap]
            exact Or.inl ⟨.concept C a, hα₀, hc⟩)
          (I.interpInd a)).mpr hsat
      | role r a b => exact (modelsABoxAssertion_role I' r a b).mpr hsat
    · intro g hg
      rw [modelsGCI_iff]
      intro d hd
      simp only [singToFeatOntology, List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · rw [List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, rfl⟩
        have hL := evalSingConcept_trans_forward v hk₀ hne hjepd hdnf encD I fBase consts
          interpFeat' hOrig hConst g₀.lhs
          (fun f hf => hFeatLt f (by
            refine List.mem_append_right _ ?_
            exact List.mem_flatMap.mpr ⟨g₀, hg₀, List.mem_append_left _ hf⟩))
          (fun c hc => by
            refine List.mem_append_right _ ?_
            exact List.mem_flatMap.mpr ⟨g₀, hg₀, List.mem_append_left _ hc⟩) d
        have hR := evalSingConcept_trans_forward v hk₀ hne hjepd hdnf encD I fBase consts
          interpFeat' hOrig hConst g₀.rhs
          (fun f hf => hFeatLt f (by
            refine List.mem_append_right _ ?_
            exact List.mem_flatMap.mpr ⟨g₀, hg₀, List.mem_append_right _ hf⟩))
          (fun c hc => by
            refine List.mem_append_right _ ?_
            exact List.mem_flatMap.mpr ⟨g₀, hg₀, List.mem_append_right _ hc⟩) d
        exact hR.mpr (hTBox g₀ hg₀ (hL.mp hd))
      · rw [List.mem_map] at hg
        rcases hg with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        rw [mem_evalConcept_existsFeatTop v hk₀ hne hjepd]
        exact ⟨consts[i], hConst i hi d⟩
      · rw [List.mem_flatMap] at hg
        rcases hg with ⟨i, hi, hmem⟩
        rw [List.mem_range] at hi
        rw [List.mem_map] at hmem
        rcases hmem with ⟨r, _, rfl⟩
        exact propRoleConcept_of_const hdnf I' (hConst i hi) d
    · intro fa hfa
      simp only [singToFeatOntology, List.mem_flatMap, List.mem_map] at hfa
      rcases hfa with ⟨⟨c, i⟩, hci, a, _, rfl⟩
      rw [modelsFeatAssertion_iff]
      have hget := List.mem_zipIdx_iff_getElem?.mp hci
      have hi : i < consts.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
        cases hget
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hget
      simpa [I', hget] using hConst i hi (I.interpInd a)
  · rintro ⟨I, ⟨hABox, hTBox⟩, hFeats⟩
    have h0 : 0 ∈ inds := List.mem_cons_self
    have hTot : ∀ i < consts.length, ∀ d : I.Dom, ∃ y : D, I.interpFeat (fBase + i) d = some y := by
      intro i hi d
      have hg : GCI.mk .top (existsFeatTop v k₀ (fBase + i)) ∈
          (singToFeatOntology v k₀ dnf encD O).base.tbox := by
        simp only [singToFeatOntology, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
      have hsat := modelsGCI_iff.mp (hTBox _ hg)
        (by simp [evalConcept_top] : d ∈ evalConcept I .top)
      exact (mem_evalConcept_existsFeatTop v hk₀ hne hjepd I (fBase + i) d).mp hsat
    have hReachFeat : ∀ i (hi : i < consts.length), ∀ d,
        Reachable I inds roles d → I.interpFeat (fBase + i) d = some consts[i] := by
      intro i hi d hR
      induction hR with
      | base a ha =>
        have hzi : (consts[i], i) ∈ consts.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
        have hfa : FeatAssertion.mk (fBase + i) a consts[i] ∈
            (singToFeatOntology v k₀ dnf encD O).feats := by
          simp only [singToFeatOntology, List.mem_flatMap, List.mem_map]
          exact ⟨(consts[i], i), hzi, a, ha, rfl⟩
        exact modelsFeatAssertion_iff.mp (hFeats _ hfa)
      | @step r hr d' e' _ hre ih =>
        have hg : GCI.mk .top (propRoleConcept dnf (fBase + i) r) ∈
            (singToFeatOntology v k₀ dnf encD O).base.tbox := by
          simp only [singToFeatOntology, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_map]
          exact Or.inr ⟨i, hi, r, hr, rfl⟩
        have hprop := modelsGCI_iff.mp (hTBox _ hg)
          (by simp [evalConcept_top] : d' ∈ evalConcept I .top)
        obtain ⟨y, hy⟩ := hTot i hi e'
        exact propRoleConcept_step hdnf I hprop ih hre hy
    let IR := restrictInterp I inds roles h0
    have hBack := evalSingConcept_trans_backward v hk₀ hne hjepd hdnf encD I inds roles h0 fBase
      consts hReachFeat
    refine ⟨IR, ?_, ?_⟩
    · intro α hα
      cases α with
      | concept C a =>
        have ha : a ∈ inds := by
          simp only [inds, singOntInds, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨.concept C a, hα, by simp⟩
        have hsat := hABox (.concept (transSingConcept v k₀ dnf encD fBase consts C) a) (by
          simp only [singToFeatOntology, List.mem_map]
          exact ⟨.concept C a, hα, rfl⟩)
        rw [modelsABoxAssertion_concept] at hsat
        dsimp only
        have hIRa : IR.interpInd a = ⟨I.interpInd a, Reachable.base a ha⟩ := by
          simp [IR, restrictInterp, ha]
        rw [hIRa]
        exact (hBack C
          (fun r hr => by
            simp only [roles, singOntRoles, List.mem_append, List.mem_flatMap]
            exact Or.inl ⟨.concept C a, hα, hr⟩)
          (fun c hc => by
            simp only [consts, singOntConsts, List.mem_append, List.mem_flatMap]
            exact Or.inl ⟨.concept C a, hα, hc⟩)
          ⟨I.interpInd a, Reachable.base a ha⟩).mpr hsat
      | role r a b =>
        have ha : a ∈ inds := by
          simp only [inds, singOntInds, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨.role r a b, hα, by simp⟩
        have hb : b ∈ inds := by
          simp only [inds, singOntInds, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨.role r a b, hα, by simp⟩
        have hsat := hABox (.role r a b) (by
          simp only [singToFeatOntology, List.mem_map]
          exact ⟨.role r a b, hα, rfl⟩)
        rw [modelsABoxAssertion_role] at hsat
        dsimp only
        simp [IR, restrictInterp, ha, hb, hsat]
    · intro g hg d hd
      have hsat := modelsGCI_iff.mp (hTBox
        ⟨transSingConcept v k₀ dnf encD fBase consts g.lhs,
          transSingConcept v k₀ dnf encD fBase consts g.rhs⟩ (by
          simp only [singToFeatOntology, List.mem_append, List.mem_map]
          exact Or.inl (Or.inl ⟨g, hg, rfl⟩)))
      have hL := hBack g.lhs
        (fun r hr => by
          refine List.mem_append_right _ ?_
          exact List.mem_flatMap.mpr ⟨g, hg, List.mem_append_left _ hr⟩)
        (fun c hc => by
          refine List.mem_append_right _ ?_
          exact List.mem_flatMap.mpr ⟨g, hg, List.mem_append_left _ hc⟩) d
      have hR := hBack g.rhs
        (fun r hr => by
          refine List.mem_append_right _ ?_
          exact List.mem_flatMap.mpr ⟨g, hg, List.mem_append_right _ hr⟩)
        (fun c hc => by
          refine List.mem_append_right _ ?_
          exact List.mem_flatMap.mpr ⟨g, hg, List.mem_append_right _ hc⟩) d
      exact hR.mpr (hsat (hL.mp hd))

end Papers.arxiv_2405_19096
