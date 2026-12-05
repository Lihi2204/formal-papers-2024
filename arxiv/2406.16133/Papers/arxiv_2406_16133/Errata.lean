module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łyczak, "First-order Logic with
   Being a Thesis Modal Operator", arXiv:2406.16133, https://arxiv.org/abs/2406.16133. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16133.Lindenbaum

/-!
# Formalization Notes Counterexamples for $\mathsf{FOL\BOX}$

This module provides self-contained counterexamples on genuine first-order modal carriers
documenting four mathematical discrepancies in `main.tex`
(`arXiv:2406.16133v1`), paired with the repaired statements proved in
`Papers.arxiv_2406_16133.ProofSystem`, `Papers.arxiv_2406_16133.Lindenbaum`, and
`Papers.arxiv_2406_16133.Completeness`.

## Main declarations

- `Papers.arxiv_2406_16133.UnrestrictedIsThesis`,
  `unrestrictedIsThesis_box_box_id`, `unrestrictedIsThesis_neg_box_box_id`,
  `unrestrictedIsThesis_inconsistent`, `not_logicallyValid_neg_box_box_id`,
  `unrestrictedIsThesis_not_sound`: formalization of the deductive system with an unrestricted
  non-thesis schema `(!)` omitting `ModalFOFormula.IsBoxFree`, proving syntactic inconsistency and
  refuting soundness over `Var = ℕ`.
- `Papers.arxiv_2406_16133.unaryRelLang`, `exhaustedWitnessTheory`,
  `freeVarsSet_exhaustedWitnessTheory`, `exhaustedWitnessTheory_consistent`,
  `exhaustedWitnessTheory_no_saturated_extension`: countable unary-predicate counterexample
  showing that a $\mathsf{FOL\BOX}$-consistent set exhausting all variables in `ℕ` admits no
  $\exists$-saturated consistent extension in `ℕ`.
- `Papers.arxiv_2406_16133.uncountableUnaryLang`, `uncountableSentenceTheory`,
  `freeVarsSet_uncountableSentenceTheory`, `uncountableSentenceTheory_consistent`,
  `uncountableSentenceTheory_no_saturated_extension`: closed-sentence (`freeVarsSet = ∅`)
  counterexample over an uncountable unary signature showing by Cantor diagonalization that a
  $\mathsf{FOL\BOX}$-consistent set admits no $\exists$-saturated consistent extension over
  countable `Var = ℕ`.
- `Papers.arxiv_2406_16133.exists_unsaturated_truthSet_of_nontrivial`,
  `exists_unsaturated_truthSet_of_isUniversal`, `exists_universal_unsaturated_truthSet`: semantic
  counterexample showing that in every universal structure
  $\mathcal{A} \in \mathfrak{U}\mathfrak{C}$ there exist a world $w$ and valuation $v$ whose truth
  set $\{B \mid \mathcal{A}, v, w \models B\}$ contains $\BOX(x_0 = x_0)$ and is maximal
  $\mathsf{FOL\BOX}$-consistent, yet fails to be $\exists$-saturated.
- `Papers.arxiv_2406_16133.dia_ex_neg_equal_isThesis`,
  `neg_dia_substFree_neg_equal_isThesis`, `diaExSubst_counterexample`,
  `exists_diaExSubst_counterexample`: counterexample over arbitrary signatures `L` and `Var = ℕ`
  showing that $\POS \exists x_0 A \to \POS A(x_1/x_0)$ fails for $\BOX$-free $A = \neg(x_0 = x_1)$
  when $x_1 \neq x_0$ occurs $\forall\BOX$-free in $A$.

## Source correspondence

- `main.tex` (`arXiv:2406.16133v1`): Abstract (line 62), Section 3
  (`\label{6}`, line 119), Section 4 (`\label{satisfation}`, lines 147–153;
  `\label{lemmaconsistentset1}`, lines 176–183), and Section 5 (final theorem proof, line 266).
  Verified under standard Lean axioms.

## Formalization Notes

1. **Omission of $\BOX$-freeness in schema `(!)` (`\label{6}`, `main.tex` line 119)**: Line 119
   writes $\neg \BOX A \text{ if } A \notin \mathsf{FOL}$ without restricting $A$ to $\BOX$-free
   formulas (whereas lines 71, 127, 151, and 208 treat `(!)` as restricted to $\BOX$-free $A$).
   Since $\mathsf{FOL}$ consists of $\BOX$-free first-order theses, $A := \BOX(x_0 = x_0) \notin
   \mathsf{FOL}$, so unrestricted `(!)` yields $\neg \BOX \BOX(x_0 = x_0)$ while `ID` and twice
   `RG` yield $\BOX \BOX(x_0 = x_0)$, collapsing the system into inconsistency and refuting
   Theorem 1.
2. **Unstated cardinality side-conditions in Lemma 1 (`\label{lemmaconsistentset1}`, `main.tex`
   lines 176–183)**: Lemma 1 asserts that every $\mathsf{FOL\BOX}$-consistent set extends within
   the same variable set `Var` to an $\exists$-saturated maximal consistent set. This fails both
   when all variables of `Var` already occur $\forall\BOX$-free in the consistent set
   (`exhaustedWitnessTheory`) and even for closed sentences (`freeVarsSet = ∅`) when the signature
   has more pairwise-disjoint unary predicates than `#Var` (`uncountableSentenceTheory`). The
   sharp transfinite repair is `exists_saturated_maxConsistent` in `Lindenbaum.lean`.
3. **Unsaturated model truth set in the proof of the final theorem (`main.tex` line 266)**: Line
   266 defines $\Gamma = \{B \in \mathcal{L}(\forall, \BOX) \colon \mathcal{A}, v, w \models B\}$
   for an arbitrary universal model $(\mathcal{A}, v, w)$ satisfying $\BOX A$ and writes
   "that is maximal consistent, i.e., $\Gamma \in \mathcal{MC}$", before applying Theorem 2, which
   is proved on $\mathcal{MC}$ ($\exists$-saturated maximal consistent sets). When $v$ assigns the
   same element of a world domain with $\ge 2$ elements to
   every variable, $\Gamma$ is maximal consistent and satisfies $\BOX(x_0 = x_0)$ but is not
   $\exists$-saturated (`exists_unsaturated_truthSet_of_isUniversal`). The theorem statement
   itself remains true via soundness and universal-model homogeneity (`Completeness.lean`).
4. **Omission of target-variable freshness in $\POS \exists x A(x) \to \POS A(y/x)$ (`main.tex`
   line 62)**: The abstract states $\POS \exists x A(x) \to \POS A(y/x)$ for $\BOX$-free $A$
   without requiring `y = x` or `y` not to occur $\forall\BOX$-free in $A$. For $x = 0$, $y = 1$,
   and $A = \neg(0 = 1)$, $A$ is $\BOX$-free and $1$ is $\forall\BOX$-substitutable for $0$ in
   $A$, yet $\POS \exists x_0 \neg(x_0 = x_1)$ is a thesis while $\POS \neg(x_1 = x_1)$ is
   refutable (`diaExSubst_counterexample`). `ProofSystem.isThesis_dia_ex_imp_dia_substFree` adds
   `y = x ∨ ¬ A.hasFreeOcc y`.
-/

public section

namespace Papers.arxiv_2406_16133

open FirstOrder FirstOrder.Language

universe u v w₀ wb db

/-! ### Helper lemmas for semantic consistency and unary substitution -/

section InternalHelpers

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

private lemma satisfies_impChain {U : VariableDomainStructure.{u, v, wb, db} L}
    {v : U.Valuation Var} {w : U.Worlds} {l : List (ModalFOFormula L Var)}
    {A : ModalFOFormula L Var} (hl : ∀ B ∈ l, U.Satisfies v w B)
    (himp : U.Satisfies v w (impChain l A)) : U.Satisfies v w A := by
  induction l with
  | nil =>
    rw [impChain_nil] at himp
    exact himp
  | cons B l ih =>
    rw [impChain_cons, VariableDomainStructure.satisfies_imp] at himp
    exact ih (fun C hC ↦ hl C (List.mem_cons_of_mem B hC))
      (himp (hl B List.mem_cons_self))

private lemma satisfies_of_derives_isUniversal {U : VariableDomainStructure.{u, v, wb, db} L}
    (hU : U.IsUniversal Var) {v : U.Valuation Var} {w : U.Worlds}
    {T : Set (ModalFOFormula L Var)} (hT : ∀ φ ∈ T, U.Satisfies v w φ)
    {A : ModalFOFormula L Var} (hd : Derives T A) : U.Satisfies v w A := by
  obtain ⟨l, hl, ht⟩ := derives_iff_exists_impChain.mp hd
  exact satisfies_impChain (fun B hB ↦ hT B (hl B hB)) (ht.validIn_of_isUniversal hU v w)

private lemma consistent_of_satisfies_isUniversal {U : VariableDomainStructure.{u, v, wb, db} L}
    (hU : U.IsUniversal Var) {v : U.Valuation Var} {w : U.Worlds}
    {T : Set (ModalFOFormula L Var)} (hT : ∀ φ ∈ T, U.Satisfies v w φ) :
    Consistent T := by
  rw [consistent_def]
  rintro ⟨A, hd1, hd2⟩
  exact (satisfies_of_derives_isUniversal hU hT hd2)
    (satisfies_of_derives_isUniversal hU hT hd1)

private lemma substFree_rel_unary_zero {L' : FirstOrder.Language.{u, v}}
    (R : L'.Relations 1) (y : ℕ) :
    (ModalFOFormula.rel R ![0]).substFree y 0 = ModalFOFormula.rel R ![y] := by
  rw [ModalFOFormula.substFree_rel]
  dsimp only []
  congr 1
  funext i
  rw [Fin.eq_zero i]
  simp

end InternalHelpers

/-! ### Discrepancy 1: Unrestricted schema `(!)` omitting `IsBoxFree` -/

section UnrestrictedBangCounterexample

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

/-- Variant of the Hilbert system $\mathsf{FOL\BOX}$ in which the non-thesis axiom schema `(!)`
omits the side-condition `ModalFOFormula.IsBoxFree`. -/
inductive UnrestrictedIsThesis {L : FirstOrder.Language.{u, v}} {Var : Type w₀} :
    ModalFOFormula L Var → Prop where
  /-- Classical propositional tautology instantiations. -/
  | axTaut {A : ModalFOFormula L Var} : A.IsClassicalTaut → UnrestrictedIsThesis A
  /-- Modal distribution schema `K`: $\BOX(A \to B) \to (\BOX A \to \BOX B)$. -/
  | axK (A B : ModalFOFormula L Var) :
      UnrestrictedIsThesis (((A.imp B).box).imp (A.box.imp B.box))
  /-- Modal reflexivity schema `T`: $\BOX A \to A$. -/
  | axT (A : ModalFOFormula L Var) : UnrestrictedIsThesis (A.box.imp A)
  /-- Modal negative introspection schema `5`: $\neg \BOX A \to \BOX \neg \BOX A$. -/
  | ax5 (A : ModalFOFormula L Var) : UnrestrictedIsThesis (A.box.neg.imp A.box.neg.box)
  /-- Universal instantiation schema `∀1` under $\forall\BOX$-substitutability. -/
  | axAll1 {y x : Var} {A : ModalFOFormula L Var} :
      A.IsSubstitutable y x → UnrestrictedIsThesis ((A.all x).imp (A.substFree y x))
  /-- Universal distribution schema `∀2` when `x` has no $\forall\BOX$-free occurrence in `A`. -/
  | axAll2 {x : Var} {A B : ModalFOFormula L Var} :
      ¬ A.hasFreeOcc x → UnrestrictedIsThesis (((A.imp B).all x).imp (A.imp (B.all x)))
  /-- Identity reflexivity schema `ID`: $x = x$. -/
  | axId (x : Var) : UnrestrictedIsThesis (.equal x x)
  /-- Identity replacement schema `=` for $\BOX$-free formulas. -/
  | axEq {x y : Var} {A A' : ModalFOFormula L Var} :
      A.IsBoxFree → ModalFOFormula.IsPartialFreeSubst x y A A' →
      UnrestrictedIsThesis (((ModalFOFormula.equal x y).and A).imp A')
  /-- Modal-quantifier bridge schema `mix`: $\BOX A \to \forall x A$. -/
  | axMix (x : Var) (A : ModalFOFormula L Var) : UnrestrictedIsThesis (A.box.imp (A.all x))
  /-- Unrestricted non-thesis schema `!`: $\neg \BOX A$ for arbitrary `A ∉ FOL L Var`. -/
  | axBangUnrestricted {A : ModalFOFormula L Var} :
      A ∉ FOL L Var → UnrestrictedIsThesis A.box.neg
  /-- Modus ponens rule `MP`. -/
  | mp {A B : ModalFOFormula L Var} :
      UnrestrictedIsThesis (A.imp B) → UnrestrictedIsThesis A → UnrestrictedIsThesis B
  /-- Modal necessitation rule `RG`. -/
  | rg {A : ModalFOFormula L Var} : UnrestrictedIsThesis A → UnrestrictedIsThesis A.box

/-- Every thesis of $\mathsf{FOL\BOX}$ is derivable in `UnrestrictedIsThesis`. -/
theorem unrestrictedIsThesis_of_isThesis {A : ModalFOFormula L Var} (h : IsThesis A) :
    UnrestrictedIsThesis A := by
  induction h with
  | axTaut ht => exact .axTaut ht
  | axK φ ψ => exact .axK φ ψ
  | axT φ => exact .axT φ
  | ax5 φ => exact .ax5 φ
  | axAll1 hsub => exact .axAll1 hsub
  | axAll2 hno => exact .axAll2 hno
  | axId x => exact .axId x
  | axEq hbf hsub => exact .axEq hbf hsub
  | axMix x φ => exact .axMix x φ
  | axBang _ hnfol => exact .axBangUnrestricted hnfol
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | rg _ ih => exact .rg ih

/-- Applying identity reflexivity and two modal necessitations derives $\BOX \BOX (x_0 = x_0)$. -/
theorem unrestrictedIsThesis_box_box_id (x₀ : Var) :
    UnrestrictedIsThesis (ModalFOFormula.equal x₀ x₀ : ModalFOFormula L Var).box.box :=
  .rg (.rg (.axId x₀))

/-- Because $\BOX (x_0 = x_0)$ is not $\BOX$-free, it lies outside $\mathsf{FOL}$, so the
unrestricted schema `(!)` derives $\neg \BOX \BOX (x_0 = x_0)$. -/
theorem unrestrictedIsThesis_neg_box_box_id (x₀ : Var) :
    UnrestrictedIsThesis (ModalFOFormula.equal x₀ x₀ : ModalFOFormula L Var).box.box.neg :=
  .axBangUnrestricted fun hfol ↦
    ModalFOFormula.isBoxFree_box _ (isBoxFree_of_mem_FOL hfol)

/-- Omitting `ModalFOFormula.IsBoxFree` from schema `(!)` makes the deductive system syntactically
inconsistent whenever `Var` is nonempty: every formula becomes derivable. -/
theorem unrestrictedIsThesis_inconsistent [Nonempty Var] (B : ModalFOFormula L Var) :
    UnrestrictedIsThesis B := by
  let x₀ : Var := Classical.arbitrary Var
  let A : ModalFOFormula L Var := (ModalFOFormula.equal x₀ x₀).box.box
  have hex : UnrestrictedIsThesis (A.imp (A.neg.imp B)) :=
    unrestrictedIsThesis_of_isThesis (IsThesis.exfalso A B)
  exact (hex.mp (unrestrictedIsThesis_box_box_id x₀)).mp
    (unrestrictedIsThesis_neg_box_box_id x₀)

/-- The formula $\neg \BOX \BOX (x_0 = x_0)$ is not logically valid over `Var = ℕ` in any
first-order language `L`. -/
theorem not_logicallyValid_neg_box_box_id (L : FirstOrder.Language.{u, v}) :
    ¬ LogicallyValid L ℕ (ModalFOFormula.equal 0 0 : ModalFOFormula L ℕ).box.box.neg := by
  intro hval
  obtain ⟨A, hU⟩ := exists_universal_structure L ℕ
  let v : A.Valuation ℕ := (A.valuation_nonempty ℕ).some
  let w : A.Worlds := A.worldsNonempty.some
  have hsat : ¬ A.Satisfies v w (ModalFOFormula.equal 0 0).box.box := hval A hU v w
  exact hsat fun _ _ _ _ ↦ rfl

/-- Soundness fails for `UnrestrictedIsThesis` over `Var = ℕ`: there exists a formula derivable in
`UnrestrictedIsThesis` that is not logically valid in $\mathfrak{U}\mathfrak{C}$. -/
theorem unrestrictedIsThesis_not_sound (L : FirstOrder.Language.{u, v}) :
    ∃ A : ModalFOFormula L ℕ, UnrestrictedIsThesis A ∧ ¬ LogicallyValid L ℕ A :=
  ⟨(ModalFOFormula.equal 0 0).box.box.neg,
    unrestrictedIsThesis_neg_box_box_id 0,
    not_logicallyValid_neg_box_box_id L⟩

end UnrestrictedBangCounterexample

/-! ### Discrepancy 2a: Free-variable exhaustion counterexample on countable signature -/

section ExhaustedWitnessCounterexample

/-- Purely relational first-order signature with a single unary predicate symbol and no function
symbols. -/
@[reducible, expose]
def unaryRelLang : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => Unit
    | _ => PEmpty

/-- Theory $\{\neg P(x_n) \mid n \in \mathbb{N}\} \cup \{\neg \forall x_0 \neg P(x_0)\}$ over
`unaryRelLang` and variable set `ℕ`, exhausting all individual variables while asserting an
existential witness for $P$. -/
def exhaustedWitnessTheory : Set (ModalFOFormula unaryRelLang ℕ) :=
  { (ModalFOFormula.rel () ![n]).neg | n : ℕ } ∪
    { (((ModalFOFormula.rel () ![0]).neg).all 0).neg }

/-- Definitional unfolding of `exhaustedWitnessTheory`. -/
theorem exhaustedWitnessTheory_def :
    exhaustedWitnessTheory =
      ({ (ModalFOFormula.rel () ![n]).neg | n : ℕ } ∪
        { (((ModalFOFormula.rel () ![0]).neg).all 0).neg }) := by rfl

/-- Every variable in `ℕ` has a $\forall\BOX$-free occurrence in `exhaustedWitnessTheory`. -/
theorem freeVarsSet_exhaustedWitnessTheory :
    freeVarsSet exhaustedWitnessTheory = Set.univ := by
  ext n
  simp only [mem_freeVarsSet_iff, Set.mem_univ, iff_true]
  refine ⟨(ModalFOFormula.rel () ![n]).neg, Or.inl ⟨n, rfl⟩, ?_⟩
  rw [ModalFOFormula.hasFreeOcc_neg, ModalFOFormula.hasFreeOcc_rel]
  exact ⟨0, rfl⟩

/-- The variable-exhausting theory `exhaustedWitnessTheory` is $\mathsf{FOL\BOX}$-consistent. -/
theorem exhaustedWitnessTheory_consistent : Consistent exhaustedWitnessTheory := by
  obtain ⟨U, hU⟩ := exists_universal_structure unaryRelLang ℕ
  let ψ : ModalFOFormula unaryRelLang ℕ :=
    (ModalFOFormula.rel () ![0]).or (((ModalFOFormula.rel () ![1]).neg).all 1)
  have hbf : ψ.IsBoxFree :=
    (ModalFOFormula.isBoxFree_or _ _).mpr ⟨trivial, trivial⟩
  have hnfol : ψ ∉ FOL unaryRelLang ℕ := by
    intro hfol
    let sBool : unaryRelLang.Structure Bool :=
      { funMap := fun {_} f _ ↦ PEmpty.elim f
        RelMap := fun {k} R xs ↦
          match k, R with
          | 1, () => xs 0 = true }
    let B : VariableDomainStructure.{0, 0, 0, 0} unaryRelLang :=
      @VariableDomainStructure.ofStructure unaryRelLang Bool ⟨false⟩ sBool
    let vB : B.Valuation ℕ := fun _ _ ↦ false
    let wB : B.Worlds := PUnit.unit
    have hv := validIn_of_mem_FOL hfol B vB wB
    dsimp only [ψ] at hv
    rw [VariableDomainStructure.satisfies_or] at hv
    rcases hv with h0 | h1
    · rw [VariableDomainStructure.satisfies_rel] at h0
      exact Bool.false_ne_true h0
    · rw [VariableDomainStructure.satisfies_all] at h1
      have ht := h1 (true : B.Dom wB)
      rw [VariableDomainStructure.satisfies_neg, VariableDomainStructure.satisfies_rel] at ht
      apply ht
      change (vB.update 1 wB (true : B.Dom wB)) (![1] 0) wB = true
      simpa using VariableDomainStructure.Valuation.update_self vB 1 wB (true : B.Dom wB)
  obtain ⟨v₀, w, hnψ⟩ := hU.exists_counterexample_of_not_mem_FOL hbf hnfol
  dsimp only [ψ] at hnψ
  rw [VariableDomainStructure.satisfies_or, not_or] at hnψ
  rcases hnψ with ⟨hn0, hn1⟩
  let v : U.Valuation ℕ := fun _ w' ↦ v₀ 0 w'
  refine consistent_of_satisfies_isUniversal hU (v := v) (w := w) fun φ hφ ↦ ?_
  rcases hφ with ⟨n, rfl⟩ | rfl
  · rw [VariableDomainStructure.satisfies_neg, VariableDomainStructure.satisfies_rel]
    rw [VariableDomainStructure.satisfies_rel] at hn0
    have harg : (fun i : Fin 1 ↦ v (![n] i) w) = (fun i : Fin 1 ↦ v₀ (![0] i) w) := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    rwa [harg]
  · rw [VariableDomainStructure.satisfies_neg, VariableDomainStructure.satisfies_all]
    intro hall
    apply hn1
    rw [VariableDomainStructure.satisfies_all]
    intro a
    have ha := hall a
    rw [VariableDomainStructure.satisfies_neg, VariableDomainStructure.satisfies_rel] at ha ⊢
    have harg : (fun i : Fin 1 ↦ (v₀.update 1 w a) (![1] i) w) =
        (fun i : Fin 1 ↦ (v.update 0 w a) (![0] i) w) := by
      funext i
      rw [Fin.eq_zero i]
      simp [VariableDomainStructure.Valuation.update_self]
    rwa [harg]

/-- No $\exists$-saturated $\mathsf{FOL\BOX}$-consistent set in `Var = ℕ` can extend
`exhaustedWitnessTheory`. -/
theorem exhaustedWitnessTheory_no_saturated_extension :
    ¬ ∃ Γ : Set (ModalFOFormula unaryRelLang ℕ),
      exhaustedWitnessTheory ⊆ Γ ∧ Consistent Γ ∧ IsExistsSaturated Γ := by
  rintro ⟨Γ, hsub, hcons, hsat⟩
  rw [isExistsSaturated_def] at hsat
  have hex : (((ModalFOFormula.rel () ![0]).neg).all 0).neg ∈ Γ :=
    hsub (Or.inr rfl)
  obtain ⟨y, _, hy⟩ := hsat 0 ((ModalFOFormula.rel () ![0]).neg) hex
  rw [ModalFOFormula.substFree_neg, substFree_rel_unary_zero] at hy
  have hny : (ModalFOFormula.rel () ![y]).neg ∈ Γ :=
    hsub (Or.inl ⟨y, rfl⟩)
  rw [consistent_def] at hcons
  exact hcons ⟨(ModalFOFormula.rel () ![y]).neg, .hyp hny, .hyp hy⟩

end ExhaustedWitnessCounterexample

/-! ### Discrepancy 2b: Closed-sentence counterexample on uncountable unary signature -/

section UncountableSignatureCounterexample

/-- Purely relational first-order signature with `Set ℕ`-indexed unary predicate symbols and no
function symbols. -/
@[reducible, expose]
def uncountableUnaryLang : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => Set ℕ
    | _ => PEmpty

/-- Closed-sentence theory over `uncountableUnaryLang` and `Var = ℕ` asserting that every unary
predicate $P_S$ ($S \subseteq \mathbb{N}$) is nonempty and distinct predicates $P_S, P_R$ ($S \neq
R$) are pairwise disjoint. -/
def uncountableSentenceTheory : Set (ModalFOFormula uncountableUnaryLang ℕ) :=
  { (((ModalFOFormula.rel S ![0]).neg).all 0).neg | S : Set ℕ } ∪
    { φ | ∃ S R : Set ℕ, S ≠ R ∧
      φ = (((ModalFOFormula.rel S ![0]).and (ModalFOFormula.rel R ![0])).neg).all 0 }

/-- Definitional unfolding of `uncountableSentenceTheory`. -/
theorem uncountableSentenceTheory_def :
    uncountableSentenceTheory =
      ({ (((ModalFOFormula.rel S ![0]).neg).all 0).neg | S : Set ℕ } ∪
        { φ | ∃ S R : Set ℕ, S ≠ R ∧
          φ = (((ModalFOFormula.rel S ![0]).and (ModalFOFormula.rel R ![0])).neg).all 0 }) := by
  rfl

/-- Every formula in `uncountableSentenceTheory` is closed (`freeVarsSet = ∅`), showing that free
variable exhaustion is not the sole obstruction to unrestricted $\exists$-saturation. -/
theorem freeVarsSet_uncountableSentenceTheory :
    freeVarsSet uncountableSentenceTheory = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨φ, hφ, hocc⟩ := mem_freeVarsSet_iff.mp hx
  rcases hφ with ⟨S, rfl⟩ | ⟨S, R, _, rfl⟩
  · rw [ModalFOFormula.hasFreeOcc_neg, ModalFOFormula.hasFreeOcc_all,
      ModalFOFormula.hasFreeOcc_neg, ModalFOFormula.hasFreeOcc_rel] at hocc
    rcases hocc with ⟨hne, i, hi⟩
    rw [Fin.eq_zero i] at hi
    exact hne hi
  · rw [ModalFOFormula.hasFreeOcc_all, ModalFOFormula.hasFreeOcc_neg,
      ModalFOFormula.and_def, ModalFOFormula.hasFreeOcc_neg, ModalFOFormula.hasFreeOcc_imp,
      ModalFOFormula.hasFreeOcc_neg, ModalFOFormula.hasFreeOcc_rel,
      ModalFOFormula.hasFreeOcc_rel] at hocc
    rcases hocc with ⟨hne, ⟨i, hi⟩ | ⟨i, hi⟩⟩ <;> rw [Fin.eq_zero i] at hi <;> exact hne hi

private noncomputable abbrev adjoinSetWorld
    (U : VariableDomainStructure.{0, 0, 0, 0} uncountableUnaryLang) :
    VariableDomainStructure.{0, 0, 0, 0} uncountableUnaryLang where
  Worlds := U.Worlds ⊕ Unit
  worldsNonempty := ⟨Sum.inr ()⟩
  Dom
    | Sum.inl w => U.Dom w
    | Sum.inr () => Set ℕ
  domNonempty
    | Sum.inl w => U.domNonempty w
    | Sum.inr () => ⟨∅⟩
  struct
    | Sum.inl w => U.struct w
    | Sum.inr () =>
      { funMap := fun {_} f _ ↦ PEmpty.elim f
        RelMap := fun {k} R xs ↦
          match k, R with
          | 1, S => xs 0 = S }

private lemma isUniversal_adjoinSetWorld
    {U : VariableDomainStructure.{0, 0, 0, 0} uncountableUnaryLang}
    (hU : U.IsUniversal ℕ) : (adjoinSetWorld U).IsUniversal ℕ := by
  intro φ hbf hval
  refine hU φ hbf fun v w ↦ ?_
  let v' : (adjoinSetWorld U).Valuation ℕ := fun x w' ↦
    match w' with
    | Sum.inl w₀ => v x w₀
    | Sum.inr () => (∅ : Set ℕ)
  have hsat : (adjoinSetWorld U).Satisfies v' (Sum.inl w) φ := hval v' (Sum.inl w)
  have hreal := (satisfies_boxFree_iff_realize (adjoinSetWorld U) (Sum.inl w) v' φ hbf).mp hsat
  exact (satisfies_boxFree_iff_realize U w v φ hbf).mpr hreal

/-- The closed theory `uncountableSentenceTheory` is $\mathsf{FOL\BOX}$-consistent. -/
theorem uncountableSentenceTheory_consistent : Consistent uncountableSentenceTheory := by
  obtain ⟨U, hU⟩ := exists_universal_structure uncountableUnaryLang ℕ
  have hU' : (adjoinSetWorld U).IsUniversal ℕ := isUniversal_adjoinSetWorld hU
  let v₀ : (adjoinSetWorld U).Valuation ℕ := ((adjoinSetWorld U).valuation_nonempty ℕ).some
  refine consistent_of_satisfies_isUniversal hU' (v := v₀) (w := Sum.inr ()) fun φ hφ ↦ ?_
  rcases hφ with ⟨S, rfl⟩ | ⟨S, R, hSR, rfl⟩
  · rw [VariableDomainStructure.satisfies_neg, VariableDomainStructure.satisfies_all]
    intro hall
    have hS := hall S
    rw [VariableDomainStructure.satisfies_neg, VariableDomainStructure.satisfies_rel] at hS
    apply hS
    change (v₀.update 0 (Sum.inr ()) S) (![0] 0) (Sum.inr ()) = S
    exact VariableDomainStructure.Valuation.update_self v₀ 0 (Sum.inr ()) S
  · rw [VariableDomainStructure.satisfies_all]
    intro X
    rw [VariableDomainStructure.satisfies_neg, VariableDomainStructure.satisfies_and,
      VariableDomainStructure.satisfies_rel, VariableDomainStructure.satisfies_rel]
    rintro ⟨hX1, hX2⟩
    have heqS : X = S := by
      have h1 : (v₀.update 0 (Sum.inr ()) X) (![0] 0) (Sum.inr ()) = S := hX1
      simpa [VariableDomainStructure.Valuation.update_self] using h1
    have heqR : X = R := by
      have h2 : (v₀.update 0 (Sum.inr ()) X) (![0] 0) (Sum.inr ()) = R := hX2
      simpa [VariableDomainStructure.Valuation.update_self] using h2
    exact hSR (heqS.symm.trans heqR)

private lemma not_injective_set_nat_to_nat (f : Set ℕ → ℕ) : ¬ Function.Injective f := by
  intro hinj
  let D : Set ℕ := { n : ℕ | ∀ S : Set ℕ, f S = n → n ∉ S }
  by_cases hmem : f D ∈ D
  · exact hmem D rfl hmem
  · have hmem' : f D ∈ D := by
      intro S hS
      have hSD : S = D := hinj hS
      subst hSD
      exact hmem
    exact hmem hmem'

/-- Despite having `freeVarsSet = ∅`, `uncountableSentenceTheory` admits no $\exists$-saturated
$\mathsf{FOL\BOX}$-consistent extension in countable `Var = ℕ`. -/
theorem uncountableSentenceTheory_no_saturated_extension :
    ¬ ∃ Γ : Set (ModalFOFormula uncountableUnaryLang ℕ),
      uncountableSentenceTheory ⊆ Γ ∧ Consistent Γ ∧ IsExistsSaturated Γ := by
  rintro ⟨Γ, hsub, hcons, hsat⟩
  rw [isExistsSaturated_def] at hsat
  have hex : ∀ S : Set ℕ, ∃ y : ℕ, (ModalFOFormula.rel S ![y]).neg.neg ∈ Γ := by
    intro S
    obtain ⟨y, _, hy⟩ := hsat 0 ((ModalFOFormula.rel S ![0]).neg) (hsub (Or.inl ⟨S, rfl⟩))
    rw [ModalFOFormula.substFree_neg, substFree_rel_unary_zero] at hy
    exact ⟨y, hy⟩
  choose f hf using hex
  have hnotinj : ¬ ∀ S R : Set ℕ, f S = f R → S = R := not_injective_set_nat_to_nat f
  push Not at hnotinj
  obtain ⟨S, R, hfSR, hSR⟩ := hnotinj
  let n : ℕ := f S
  let φS : ModalFOFormula uncountableUnaryLang ℕ := ModalFOFormula.rel S ![n]
  let φR : ModalFOFormula uncountableUnaryLang ℕ := ModalFOFormula.rel R ![n]
  have hdS : Derives Γ φS :=
    .mp (.thesis (IsThesis.dne _)) (.hyp (hf S))
  have hdR : Derives Γ φR := by
    have hfR : φR.neg.neg ∈ Γ := by
      dsimp only [φR, n]
      rw [hfSR]
      exact hf R
    exact .mp (.thesis (IsThesis.dne _)) (.hyp hfR)
  have htAnd : IsThesis (φS.imp (φR.imp (φS.and φR))) :=
    IsThesis.axTaut fun v ↦ by
      rw [ModalFOFormula.propEval_imp, ModalFOFormula.propEval_imp, ModalFOFormula.propEval_and]
      cases φS.propEval v <;> cases φR.propEval v <;> rfl
  have hdAnd : Derives Γ (φS.and φR) :=
    .mp (.mp (.thesis htAnd) hdS) hdR
  let B : ModalFOFormula uncountableUnaryLang ℕ :=
    ((ModalFOFormula.rel S ![0]).and (ModalFOFormula.rel R ![0])).neg
  have hBsub : B.IsSubstitutable n 0 := by
    simp [B, ModalFOFormula.and_def]
  have hallMem : B.all 0 ∈ Γ := hsub (Or.inr ⟨S, R, hSR, rfl⟩)
  have hdSub : Derives Γ (B.substFree n 0) :=
    .mp (.thesis (IsThesis.axAll1 hBsub)) (.hyp hallMem)
  have hBsubst : B.substFree n 0 =
      ((ModalFOFormula.rel S ![n]).and (ModalFOFormula.rel R ![n])).neg := by
    simp only [B, ModalFOFormula.and_def, ModalFOFormula.substFree_neg,
      ModalFOFormula.substFree_imp, substFree_rel_unary_zero]
  rw [hBsubst] at hdSub
  rw [consistent_def] at hcons
  exact hcons ⟨(ModalFOFormula.rel S ![n]).and (ModalFOFormula.rel R ![n]), hdAnd, hdSub⟩

end UncountableSignatureCounterexample

/-! ### Discrepancy 3: Unsaturated model truth sets in universal structures -/

section UnsaturatedTruthSetCounterexample

/-- In every universal structure $\mathcal{A} \in \mathfrak{U}\mathfrak{C}$ over a nontrivial
variable type `Var`, there exist a world $w$ and a constant-across-variables valuation $v$ such
that $\mathcal{A}, v, w \models \BOX(x_0 = x_0)$ and the truth set
$\{B \mid \mathcal{A}, v, w \models B\}$ is maximal $\mathsf{FOL\BOX}$-consistent, yet fails to be
$\exists$-saturated. -/
theorem exists_unsaturated_truthSet_of_nontrivial {L : FirstOrder.Language.{u, v}}
    {Var : Type w₀} [Nontrivial Var] {A : VariableDomainStructure.{u, v, wb, db} L}
    (hU : A.IsUniversal Var) (x₀ : Var) :
    ∃ (w : A.Worlds) (v : A.Valuation Var),
      A.Satisfies v w (ModalFOFormula.equal x₀ x₀).box ∧
      IsMaxConsistent { B : ModalFOFormula L Var | A.Satisfies v w B } ∧
      ¬ IsExistsSaturated { B : ModalFOFormula L Var | A.Satisfies v w B } := by
  obtain ⟨x₁, hne⟩ := exists_ne x₀
  have hbf : (ModalFOFormula.equal x₀ x₁ : ModalFOFormula L Var).IsBoxFree :=
    ModalFOFormula.isBoxFree_equal x₀ x₁
  have hnfol : (ModalFOFormula.equal x₀ x₁ : ModalFOFormula L Var) ∉ FOL L Var := by
    intro hfol
    classical
    let M := ULift.{max u v w₀, 0} Bool
    let : L.Structure M := Inhabited.trivialStructure L
    have hv := validIn_of_mem_FOL hfol (VariableDomainStructure.ofStructure L M)
    let val : (VariableDomainStructure.ofStructure L M).Valuation Var :=
      fun z _ ↦ if z = x₀ then ULift.up true else ULift.up false
    have heq : val x₀ PUnit.unit = val x₁ PUnit.unit := hv val PUnit.unit
    simp only [val, ↓reduceIte, hne] at heq
    exact Bool.noConfusion (congrArg ULift.down heq)
  obtain ⟨v₀, w, hneq⟩ := hU.exists_counterexample_of_not_mem_FOL hbf hnfol
  rw [VariableDomainStructure.satisfies_equal] at hneq
  let v : A.Valuation Var := fun _ w' ↦ v₀ x₀ w'
  refine ⟨w, v, fun _ _ ↦ rfl, ?_, ?_⟩
  · rw [isMaxConsistent_def]
    refine ⟨consistent_of_satisfies_isUniversal hU fun _ hB ↦ hB, ?_⟩
    intro Δ hΔ hΓΔ B hBΔ
    by_contra hBΓ
    have hnBΓ : B.neg ∈ { C : ModalFOFormula L Var | A.Satisfies v w C } := hBΓ
    rw [consistent_def] at hΔ
    exact hΔ ⟨B, .hyp hBΔ, .hyp (hΓΔ hnBΓ)⟩
  · rw [isExistsSaturated_def]
    intro hsat
    have hex : ((ModalFOFormula.equal x₀ x₁).all x₁).neg ∈
        { B : ModalFOFormula L Var | A.Satisfies v w B } := by
      change ¬ A.Satisfies v w ((ModalFOFormula.equal x₀ x₁).all x₁)
      rw [VariableDomainStructure.satisfies_all]
      intro hall
      have ha := hall (v₀ x₁ w)
      rw [VariableDomainStructure.satisfies_equal,
        VariableDomainStructure.Valuation.update_of_ne_var v hne.symm w w (v₀ x₁ w),
        VariableDomainStructure.Valuation.update_self] at ha
      exact hneq ha
    obtain ⟨y, hsub, hy⟩ := hsat x₁ (ModalFOFormula.equal x₀ x₁) hex
    change ¬ A.Satisfies v w (((ModalFOFormula.equal x₀ x₁).substFree y x₁)) at hy
    apply hy
    rw [satisfies_substFree_iff v w y x₁ hsub, VariableDomainStructure.satisfies_equal,
      VariableDomainStructure.Valuation.update_of_ne_var v hne.symm w w (v y w),
      VariableDomainStructure.Valuation.update_self]

/-- In every universal structure $\mathcal{A} \in \mathfrak{U}\mathfrak{C}$ over `Var = ℕ`, there
exist a world $w$ and valuation $v$ such that $\mathcal{A}, v, w \models \BOX(x_0 = x_0)$ and the
truth set $\{B \mid \mathcal{A}, v, w \models B\}$ is maximal $\mathsf{FOL\BOX}$-consistent but
not $\exists$-saturated. -/
theorem exists_unsaturated_truthSet_of_isUniversal {L : FirstOrder.Language.{u, v}}
    {A : VariableDomainStructure.{u, v, wb, db} L} (hU : A.IsUniversal ℕ) :
    ∃ (w : A.Worlds) (v : A.Valuation ℕ),
      A.Satisfies v w (ModalFOFormula.equal 0 0).box ∧
      IsMaxConsistent { B : ModalFOFormula L ℕ | A.Satisfies v w B } ∧
      ¬ IsExistsSaturated { B : ModalFOFormula L ℕ | A.Satisfies v w B } :=
  exists_unsaturated_truthSet_of_nontrivial hU 0

/-- For every first-order language `L`, there exists a universal structure
$\mathcal{A} \in \mathfrak{U}\mathfrak{C}$ over `Var = ℕ` together with a world $w$ and valuation
$v$ whose truth set satisfies $\BOX(x_0 = x_0)$ and is maximal $\mathsf{FOL\BOX}$-consistent yet
fails $\exists$-saturation. -/
theorem exists_universal_unsaturated_truthSet (L : FirstOrder.Language.{u, v}) :
    ∃ (A : VariableDomainStructure.{u, v, max v 0, max u v 0} L) (_ : A.IsUniversal ℕ)
      (w : A.Worlds) (v : A.Valuation ℕ),
      A.Satisfies v w (ModalFOFormula.equal 0 0).box ∧
      IsMaxConsistent { B : ModalFOFormula L ℕ | A.Satisfies v w B } ∧
      ¬ IsExistsSaturated { B : ModalFOFormula L ℕ | A.Satisfies v w B } := by
  obtain ⟨A, hU⟩ := exists_universal_structure L ℕ
  obtain ⟨w, v, h1, h2, h3⟩ := exists_unsaturated_truthSet_of_isUniversal hU
  exact ⟨A, hU, w, v, h1, h2, h3⟩

end UnsaturatedTruthSetCounterexample

/-! ### Discrepancy 4: Substitution in $\POS \exists x A(x) \to \POS A(y/x)$ -/

section DiaExSubstCounterexample

/-- Over any first-order language `L` and `Var = ℕ`, $\POS \exists x_0 \neg(x_0 = x_1)$ is a
thesis of $\mathsf{FOL\BOX}$. -/
theorem dia_ex_neg_equal_isThesis (L : FirstOrder.Language.{u, v}) :
    IsThesis (((ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.ex 0).dia) := by
  rw [ModalFOFormula.dia_def]
  refine IsThesis.axBang ?_ fun hfol ↦ ?_
  · simp [ModalFOFormula.ex_def]
  · let M := ULift.{max u v 0, 0} Bool
    let : L.Structure M := Inhabited.trivialStructure L
    let B := VariableDomainStructure.ofStructure L M
    have hv := validIn_of_mem_FOL hfol B
    let val : B.Valuation ℕ :=
      fun z _ ↦ if z = 0 then ULift.up true else ULift.up false
    have hsat : ¬ B.Satisfies val PUnit.unit
        ((ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.ex 0) :=
      hv val PUnit.unit
    apply hsat
    refine (VariableDomainStructure.satisfies_ex (A := B) (v := val) (w := (PUnit.unit : B.Worlds))
      0 (ModalFOFormula.equal 0 1).neg).mpr ⟨(ULift.up true : B.Dom PUnit.unit), ?_⟩
    intro heq
    have h0 : (val.update 0 (PUnit.unit : B.Worlds) (ULift.up true)) 0 (PUnit.unit : B.Worlds) =
        ULift.up true :=
      VariableDomainStructure.Valuation.update_self (A := B) val 0 PUnit.unit (ULift.up true)
    have h1 : (val.update 0 (PUnit.unit : B.Worlds) (ULift.up true)) 1 (PUnit.unit : B.Worlds) =
        ULift.up false :=
      VariableDomainStructure.Valuation.update_of_ne_var (A := B) val (by decide : (1 : ℕ) ≠ 0)
        PUnit.unit PUnit.unit (ULift.up true)
    have heq' : ULift.up true = ULift.up false := h0.symm.trans (heq.trans h1)
    exact Bool.noConfusion (congrArg ULift.down heq')

/-- Replacing $x_0$ by $x_1$ in $\neg(x_0 = x_1)$ produces $\neg(x_1 = x_1)$, whose
possibility statement $\POS \neg(x_1 = x_1)$ is refutable in $\mathsf{FOL\BOX}$. -/
theorem neg_dia_substFree_neg_equal_isThesis (L : FirstOrder.Language.{u, v}) :
    IsThesis
      ((((ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.substFree 1 0).dia).neg) := by
  have hsub : (ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.substFree 1 0 =
      (ModalFOFormula.equal 1 1 : ModalFOFormula L ℕ).neg := by
    classical
    rw [ModalFOFormula.substFree_neg, ModalFOFormula.substFree_equal]
    dsimp only []
    simp
  rw [hsub, ModalFOFormula.dia_def]
  exact (IsThesis.dni _).mp (IsThesis.rg ((IsThesis.dni _).mp (IsThesis.axId 1)))

/-- Counterexample showing that for $x = 0$, $y = 1$, and $\BOX$-free $A := \neg(x_0 = x_1)$,
$1$ is $\forall\BOX$-substitutable for $0$ in $A$ and $0$ occurs $\forall\BOX$-free in $A$, yet
$\POS \exists x_0 A \to \POS A(x_1/x_0)$ is neither a thesis of $\mathsf{FOL\BOX}$ nor logically
valid when the non-capture freshness condition `y = x ∨ ¬ A.hasFreeOcc y` is omitted. -/
theorem diaExSubst_counterexample (L : FirstOrder.Language.{u, v}) :
    (0 : ℕ) ≠ 1 ∧
    (ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.IsBoxFree ∧
    (ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.IsSubstitutable 1 0 ∧
    (ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.hasFreeOcc 0 ∧
    ¬ IsThesis ((((ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.ex 0).dia).imp
      ((ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.substFree 1 0).dia) ∧
    ¬ LogicallyValid L ℕ
      ((((ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.ex 0).dia).imp
        ((ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.substFree 1 0).dia) := by
  have hnTh :
      ¬ IsThesis ((((ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.ex 0).dia).imp
        ((ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.substFree 1 0).dia) := by
    intro himp
    have hdia := himp.mp (dia_ex_neg_equal_isThesis L)
    have hndia := neg_dia_substFree_neg_equal_isThesis L
    exact not_isThesis_botWith 0 (((IsThesis.exfalso _ _).mp hdia).mp hndia)
  have hnVal :
      ¬ LogicallyValid L ℕ
        ((((ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.ex 0).dia).imp
          ((ModalFOFormula.equal 0 1 : ModalFOFormula L ℕ).neg.substFree 1 0).dia) := by
    intro hval
    obtain ⟨U, hU⟩ := exists_universal_structure L ℕ
    let v := (U.valuation_nonempty ℕ).some
    let w := U.worldsNonempty.some
    have h1 := (dia_ex_neg_equal_isThesis L).validIn_of_isUniversal hU v w
    have h2 := (neg_dia_substFree_neg_equal_isThesis L).validIn_of_isUniversal hU v w
    exact h2 (hval U hU v w h1)
  refine ⟨by decide, by simp, by simp, Or.inl rfl, hnTh, hnVal⟩

/-- Existential witness that the unrestricted implication $\POS \exists x A \to \POS A(y/x)$
fails for some $\BOX$-free formula `A` with `A.IsSubstitutable y x` and `A.hasFreeOcc x`. -/
theorem exists_diaExSubst_counterexample (L : FirstOrder.Language.{u, v}) :
    ∃ (x y : ℕ) (A : ModalFOFormula L ℕ),
      x ≠ y ∧ A.IsBoxFree ∧ A.IsSubstitutable y x ∧ A.hasFreeOcc x ∧
      ¬ IsThesis (((A.ex x).dia).imp (A.substFree y x).dia) ∧
      ¬ LogicallyValid L ℕ (((A.ex x).dia).imp (A.substFree y x).dia) :=
  ⟨0, 1, (ModalFOFormula.equal 0 1).neg, diaExSubst_counterexample L⟩

end DiaExSubstCounterexample

end Papers.arxiv_2406_16133

