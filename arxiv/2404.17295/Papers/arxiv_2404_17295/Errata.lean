module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Engström, "Generalized quantifiers
   using team semantics", arXiv:2404.17295, https://arxiv.org/abs/2404.17295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17295.Teams
public import Papers.arxiv_2404_17295.FOFormula
public import Papers.arxiv_2404_17295.DependenceLogic
public import Papers.arxiv_2404_17295.MtLogic
public import Papers.arxiv_2404_17295.GeneralizedQuantifiers
public import Papers.arxiv_2404_17295.BranchingQuantifiers

/-!
# Counterexamples Documenting Compiled Source Discrepancies

Genuine-carrier counterexamples witnessing the sharpness of the repaired hypotheses in
`MtLogic`, `GeneralizedQuantifiers`, and `BranchingQuantifiers` for Engström's
*"Generalized quantifiers using team semantics"* (`quantifiers_by_teams_arxiv.tex`):

1. Proposition `\label{lem2}` (Part 1, lines 545–550): counterexamples when
   `dom(X) ∩ bv(φ) ≠ ∅` (`not_mtModels_iff_teamEx_and_teamAll_of_mem_bv`) and when
   `φ` has nested quantifier rebinding (`not_mtModels_iff_teamEx_and_teamAll_of_nested_rebinding`).
2. Lemma (lines 871–875): counterexample refuting the literal `(∃ x̄ X)[F/x̄]` clause
   (`not_mtQModels_gq_iff_teamEx_extendRelTuple`).
3. Lemma (lines 907–911): counterexample for monotone increasing `Q` with `∅ ∈ Q_M`
   (`not_dqModels_gq_iff_of_mem_empty`).
4. Theorem (lines 958–966): counterexample for iterated quantifiers when `y ∈ dom(X)`
   (`not_mtQModels_iter_iff_of_mem_dom`).
5. Proposition `\label{branchingformula}` (lines 1008–1031): counterexample for continuous
   quantifiers with `∅ ∈ Q_M` (`not_branching_iff_of_mem_empty`) and counterexample refuting
   the literal `φ(z, w) ⩣ ⊤_{xyzw}` conjunct even when `∅ ∉ Q_M`
   (`not_branching_literal_formula_of_existsUnique`).
-/

namespace Papers.arxiv_2404_17295

open FirstOrder FirstOrder.Language

universe v

public section

/-! ## Section 1: Proposition `\label{lem2}` (Part 1) Counterexamples -/

section WeakLocalityErrata

private def mk2Opt (a b : Bool) : Fin 2 → Option Bool :=
  fun i ↦ if i = 0 then some a else some b

private lemma hasDom_mk2Opt (a b : Bool) : HasDom (mk2Opt a b) ({0, 1} : Finset (Fin 2)) :=
  fun i ↦ by
    cases i using Fin.cases with
    | zero => simp [mk2Opt]
    | succ j => rw [Fin.eq_zero j]; simp [mk2Opt]

private def mk1Opt (idx : Fin 2) (a : Bool) : Fin 2 → Option Bool :=
  fun i ↦ if i = idx then some a else none

private lemma hasDom_mk1Opt (idx : Fin 2) (a : Bool) : HasDom (mk1Opt idx a) {idx} := fun i ↦ by
  by_cases hi : i = idx <;> simp [mk1Opt, hi]

/-- Counterexample to Proposition `\label{lem2}` (Part 1, lines 545–550) when
`dom(X) ∩ bv(φ) ≠ ∅`: with `φ = ∃ 1 (1 = 1)` (`0` does not occur in `φ`, `φ.NoNestedRebinding`)
and the diagonal team `X = {(0 ↦ false, 1 ↦ false), (0 ↦ true, 1 ↦ true)}` on `Bool`,
`X ⊨_mt φ` holds yet `∀ 0 X ≠ ∃ 0 X`. -/
theorem not_mtModels_iff_teamEx_and_teamAll_of_mem_bv :
    let _ : Language.empty.Structure Bool := emptyStructure
    ∃ (X : DomTeam (Fin 2) Bool) (φ : MtFormula Language.empty (Fin 2)),
      (0 : Fin 2) ∈ X.dom ∧ (0 : Fin 2) ∉ φ.fv ∧ (0 : Fin 2) ∉ φ.bv ∧ φ.NoNestedRebinding ∧
      MtModels X φ ∧ X.teamAll 0 ≠ X.teamEx 0 := by
  let _ : Language.empty.Structure Bool := emptyStructure
  let φ : MtFormula Language.empty (Fin 2) := .ex 1 (.lit (.pos (.eq (.var 1) (.var 1))))
  let X : DomTeam (Fin 2) Bool :=
    { dom := {0, 1}
      carrier := {mk2Opt false false, mk2Opt true true}
      mem_dom := fun s hs ↦ by rcases hs with rfl | rfl <;> exact hasDom_mk2Opt _ _ }
  refine ⟨X, φ, by simp [X], by decide, by decide, by simp [φ], ?_, ?_⟩
  · refine ⟨DomTeam.full {0, 1}, by simp, ?_, fun _ hds ↦ ⟨fun _ ↦ rfl, fun _ ↦ hds⟩⟩
    refine DomTeam.ext (by simp [X]) fun s ↦ ?_
    rw [DomTeam.mem_teamEx_iff_of_mem (by simp : (1 : Fin 2) ∈ (DomTeam.full ({0, 1} :
      Finset (Fin 2))).dom), DomTeam.mem_teamEx_iff_of_mem (by simp [X] : (1 : Fin 2) ∈ X.dom)]
    refine and_congr_right fun hds ↦ ⟨fun _ ↦ ?_, fun ⟨a, _⟩ ↦ ⟨a, fun i ↦ ?_⟩⟩
    · have h0 : (s 0).isSome := (hds 0).mpr (by decide)
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h0
      refine ⟨a, ?_⟩
      have heq : Function.update s 1 (some a) = mk2Opt a a := funext fun i ↦ by
        cases i using Fin.cases with
        | zero => simpa [mk2Opt] using ha
        | succ j => rw [Fin.eq_zero j]; simp [mk2Opt]
      rw [heq]; change mk2Opt a a ∈ ({mk2Opt false false, mk2Opt true true} : Set _)
      cases a <;> simp
    · cases i using Fin.cases with
      | zero => exact iff_of_true (by simpa using (hds 0).mpr (by decide)) (by decide)
      | succ j => rw [Fin.eq_zero j]; simp
  · intro heq
    have hmem : mk1Opt 1 false ∈ X.teamEx 0 := by
      rw [DomTeam.mem_teamEx_iff_of_mem (by simp [X] : (0 : Fin 2) ∈ X.dom)]
      refine ⟨by simpa [X] using hasDom_mk1Opt 1 false, false, Or.inl (funext fun i ↦ ?_)⟩
      cases i using Fin.cases with
      | zero => simp [mk2Opt]
      | succ j => rw [Fin.eq_zero j]; simp [mk1Opt, mk2Opt]
    rw [← heq, DomTeam.mem_teamAll_iff_of_mem (by simp [X] : (0 : Fin 2) ∈ X.dom)] at hmem
    have htrue := hmem.2 true
    rcases htrue with h1 | h2
    · have := congrFun h1 0; simp [mk2Opt] at this
    · have := congrFun h2 1; simp [mk1Opt, mk2Opt] at this

/-- Counterexample to Proposition `\label{lem2}` (Part 1, lines 545–550) even when
`Disjoint X.dom φ.bv`, if `φ.NoNestedRebinding` fails: with `φ = ∀ 1 ∃ 1 (1 = 1)` and
`X = {(0 ↦ false)}` on `Bool`, `0` does not occur in `φ`, `dom(X) ∩ bv(φ) = ∅`, and
`X ⊨_mt φ` holds yet `∀ 0 X ≠ ∃ 0 X`. -/
theorem not_mtModels_iff_teamEx_and_teamAll_of_nested_rebinding :
    let _ : Language.empty.Structure Bool := emptyStructure
    ∃ (X : DomTeam (Fin 2) Bool) (φ : MtFormula Language.empty (Fin 2)),
      (0 : Fin 2) ∈ X.dom ∧ (0 : Fin 2) ∉ φ.fv ∧ (0 : Fin 2) ∉ φ.bv ∧ Disjoint X.dom φ.bv ∧
      MtModels X φ ∧ X.teamAll 0 ≠ X.teamEx 0 := by
  let _ : Language.empty.Structure Bool := emptyStructure
  let φ : MtFormula Language.empty (Fin 2) := .all 1 (.ex 1 (.lit (.pos (.eq (.var 1) (.var 1)))))
  let X : DomTeam (Fin 2) Bool :=
    { dom := {0}
      carrier := {mk1Opt 0 false}
      mem_dom := fun s hs ↦ by rw [Set.mem_singleton_iff.mp hs]; exact hasDom_mk1Opt 0 false }
  let Y : DomTeam (Fin 2) Bool :=
    { dom := {0, 1}
      carrier := {mk2Opt false false, mk2Opt false true, mk2Opt true false}
      mem_dom := fun s hs ↦ by rcases hs with rfl | rfl | rfl <;> exact hasDom_mk2Opt _ _ }
  refine ⟨X, φ, by simp [X], by decide, by decide, by decide, ?_, ?_⟩
  · refine ⟨Y, by simp [Y], ?_, DomTeam.full {0, 1}, by simp, ?_,
      fun _ hds ↦ ⟨fun _ ↦ rfl, fun _ ↦ hds⟩⟩
    · rw [DomTeam.teamEx_of_notMem (by decide : (1 : Fin 2) ∉ X.dom)]
      refine DomTeam.ext (by decide) fun s ↦ ?_
      rw [DomTeam.mem_teamAll_iff_of_mem (by simp [Y] : (1 : Fin 2) ∈ Y.dom)]
      constructor
      · rintro ⟨hds, hall⟩
        have htrue := hall true
        have h0 : (s 0).isSome := (hds 0).mpr (by decide)
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h0
        have ha_false : a = false := by
          rcases htrue with h1 | h2 | h3
          · have := congrFun h1 1; simp [mk2Opt] at this
          · have := congrFun h2 0; exact Option.some.inj (by simpa [mk2Opt, ha] using this)
          · have := congrFun h3 1; simp [mk2Opt] at this
        subst ha_false
        exact Set.mem_singleton_iff.mpr (funext fun i ↦ by
          cases i using Fin.cases with
          | zero => simpa [mk1Opt] using ha
          | succ j =>
            rw [Fin.eq_zero j]
            exact Option.not_isSome_iff_eq_none.mp (mt (hds 1).mp (by decide)))
      · intro hs
        rw [Set.mem_singleton_iff.mp hs]
        refine ⟨by simpa [Y] using hasDom_mk1Opt 0 false, fun b ↦ ?_⟩
        have heq : Function.update (mk1Opt 0 false) 1 (some b) = mk2Opt false b := funext fun i ↦ by
          cases i using Fin.cases with
          | zero => simp [mk1Opt, mk2Opt]
          | succ j => rw [Fin.eq_zero j]; simp [mk2Opt]
        rw [heq]
        change mk2Opt false b ∈ ({mk2Opt false false, mk2Opt false true, mk2Opt true false} : Set _)
        cases b <;> simp
    · refine DomTeam.ext (by simp [Y]) fun s ↦ ?_
      rw [DomTeam.mem_teamEx_iff_of_mem (by simp : (1 : Fin 2) ∈ (DomTeam.full ({0, 1} :
        Finset (Fin 2))).dom), DomTeam.mem_teamEx_iff_of_mem (by simp [Y] : (1 : Fin 2) ∈ Y.dom)]
      refine and_congr_right fun hds ↦ ⟨fun _ ↦ ?_, fun ⟨a, _⟩ ↦ ⟨a, fun i ↦ ?_⟩⟩
      · have h0 : (s 0).isSome := (hds 0).mpr (by decide)
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h0
        refine ⟨false, ?_⟩
        have heq : Function.update s 1 (some false) = mk2Opt a false := funext fun i ↦ by
          cases i using Fin.cases with
          | zero => simpa [mk2Opt] using ha
          | succ j => rw [Fin.eq_zero j]; simp [mk2Opt]
        rw [heq]
        change mk2Opt a false ∈ ({mk2Opt false false, mk2Opt false true, mk2Opt true false} : Set _)
        cases a <;> simp
      · cases i using Fin.cases with
        | zero => exact iff_of_true (by simpa using (hds 0).mpr (by decide)) (by decide)
        | succ j => rw [Fin.eq_zero j]; simp
  · intro heq
    have hmem : (fun _ : Fin 2 ↦ (none : Option Bool)) ∈ X.teamEx 0 := by
      rw [DomTeam.mem_teamEx_iff_of_mem (by simp [X] : (0 : Fin 2) ∈ X.dom)]
      refine ⟨by intro i; simp [X], false, Set.mem_singleton_iff.mpr (funext fun i ↦ ?_)⟩
      cases i using Fin.cases with
      | zero => simp [mk1Opt]
      | succ j => rw [Fin.eq_zero j]; simp [mk1Opt]
    rw [← heq, DomTeam.mem_teamAll_iff_of_mem (by simp [X] : (0 : Fin 2) ∈ X.dom)] at hmem
    have htrue := congrFun (Set.mem_singleton_iff.mp (hmem.2 true)) 0
    simp [mk1Opt] at htrue

end WeakLocalityErrata

/-! ## Section 2: Generalized Quantifier Lemma & Theorem Counterexamples -/

section GeneralizedQuantifierErrata

/-- Counterexample to the literal arity-increasing clause `(∃ x̄ X)[F/x̄] ⊨_mt φ` of
`quantifiers_by_teams_arxiv.tex` Lemma (lines 871–875): with `Q = ∀`, `X = ∅_{1}`, and
`φ = (0 = 1)` on `Bool`, `X ⊨_mt ∀ 0 (0 = 1)` holds yet no `F` satisfies
`(∃ 0 X)[F/0] ⊨_mt (0 = 1)` because `∃ 0 X = ∅_{1}` so `(∃ 0 X)[F/0] = ∅_{0, 1}`. -/
theorem not_mtQModels_gq_iff_teamEx_extendRelTuple :
    let _ : Language.empty.Structure Bool := emptyStructure
    let Q : ∀ _ : Unit, GeneralizedQuantifier.{0} 1 := fun _ ↦ GQ.forall
    let X : DomTeam (Fin 2) Bool := DomTeam.empty {1}
    let φ : MtQFormula Language.empty (fun _ : Unit ↦ 1) (Fin 2) :=
      .lit (.pos (.eq (.var 0) (.var 1)))
    MtQModels Q X (.gq () ![0] φ) ∧
      ¬ ∃ F : (Fin 2 → Option Bool) → Set (Fin 1 → Bool),
        (∀ s ∈ (DomTeam.full (X.dom \ tupleFinset (![0] : Fin 1 → Fin 2)) : DomTeam (Fin 2) Bool),
          (Q ()).mem Bool (F s) ↔ s ∈ X.teamExList (tupleList ![0])) ∧
        MtQModels Q ((X.teamExList (tupleList ![0])).extendRelTuple ![0] F) φ := by
  let _ : Language.empty.Structure Bool := emptyStructure
  let Q : ∀ _ : Unit, GeneralizedQuantifier.{0} 1 := fun _ ↦ GQ.forall
  let X : DomTeam (Fin 2) Bool := DomTeam.empty {1}
  let φ : MtQFormula Language.empty (fun _ : Unit ↦ 1) (Fin 2) :=
    .lit (.pos (.eq (.var 0) (.var 1)))
  let Y : DomTeam (Fin 2) Bool :=
    { dom := {0, 1}
      carrier := {mk2Opt false false, mk2Opt true true}
      mem_dom := fun s hs ↦ by rcases hs with rfl | rfl <;> exact hasDom_mk2Opt _ _ }
  refine ⟨⟨Y, fun j ↦ by rw [Fin.eq_zero j]; simp [Y], ?_, ?_⟩, ?_⟩
  · refine DomTeam.ext (by decide) fun s ↦ ?_
    rw [DomTeam.mem_teamGQ_iff, tupleList_one, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
      DomTeam.teamEx_of_notMem (by decide : (0 : Fin 2) ∉ X.dom), DomTeam.mem_empty_iff, iff_false]
    rintro ⟨hds, hall⟩
    have h1 : (s 1).isSome := (hds 1).mpr (by decide)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h1
    have hmem : (fun _ : Fin 1 ↦ !b) ∈ Y.fiberTuple ![0] s := hall ▸ Set.mem_univ _
    rcases hmem with ⟨t, ht, hres, hval⟩
    have ht1 : t 1 = some b := by
      have h := congrFun hres 1
      have hmem1 : (1 : Fin 2) ∈ Y.dom \ tupleFinset (![0] : Fin 1 → Fin 2) := by decide
      simp only [restrictAssign_apply, hmem1, ↓reduceIte] at h
      exact h.trans hb
    have ht0 : t 0 = some (!b) := hval 0
    rcases ht with rfl | rfl <;> cases b <;> simp [mk2Opt] at ht0 ht1
  · intro s hds
    have h0 : (s 0).isSome := (hds 0).mpr (by simp [Y])
    have h1 : (s 1).isSome := (hds 1).mpr (by simp [Y])
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h0
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h1
    have hs : s = mk2Opt a b := funext fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa [mk2Opt] using ha
      | succ j => rw [Fin.eq_zero j]; simpa [mk2Opt] using hb
    subst hs
    change mk2Opt a b ∈ ({mk2Opt false false, mk2Opt true true} : Set _) ↔ a = b
    cases a <;> cases b <;> constructor <;> intro h
    · rfl
    · exact Or.inl rfl
    · rcases h with h1 | h2
      · have := congrFun h1 1; simp [mk2Opt] at this
      · have := congrFun h2 0; simp [mk2Opt] at this
    · cases h
    · rcases h with h1 | h2
      · have := congrFun h1 0; simp [mk2Opt] at this
      · have := congrFun h2 1; simp [mk2Opt] at this
    · cases h
    · rfl
    · exact Or.inr rfl
  · rintro ⟨F, _, hmod⟩
    have hdom : ((X.teamExList (tupleList ![0])).extendRelTuple ![0] F).dom = {0, 1} := by
      simp only [DomTeam.extendRelTuple_dom, DomTeam.teamExList_dom_eq, tupleList_toFinset,
        tupleFinset_one, X, DomTeam.empty_dom]
      decide
    have hmem := (hmod (mk2Opt false false) (hdom ▸ hasDom_mk2Opt false false)).mpr
      (by simp [mk2Opt, toTotal_apply])
    rcases hmem with ⟨s, hs, _, _, _⟩
    rw [tupleList_one, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
      DomTeam.teamEx_of_notMem (by decide : (0 : Fin 2) ∉ X.dom)] at hs
    exact hs

/-- The always-true quantifier `Q_M = P(M¹)` of type `⟨1⟩` (monotone increasing and continuous,
with `∅ ∈ Q_M`). -/
@[expose] def GQ.top : GeneralizedQuantifier.{v} 1 where
  mem _ _ := True
  iso_inv _ _ := fun _ ↦ trivial

/-- `GQ.top` is monotone increasing. -/
lemma GQ.top_isMonotoneIncreasing : GQ.top.{v}.IsMonotoneIncreasing :=
  fun _ _ _ _ _ ↦ trivial

/-- Counterexample to `quantifiers_by_teams_arxiv.tex` Lemma (lines 907–911) when `∅ ∈ Q_M`:
`Q = GQ.top` is monotone increasing of type `⟨1⟩`, `X = ∅_{1}`, and `φ = (0 = 0)` on `Bool`
satisfies `X ⊨_d Q 0 φ`, yet no team `Y` with `0 ∈ dom(Y)` satisfies `Q 0 Y = ∃ 0 X`. -/
theorem not_dqModels_gq_iff_of_mem_empty :
    let _ : Language.empty.Structure Bool := emptyStructure
    let Q : ∀ _ : Unit, GeneralizedQuantifier.{0} 1 := fun _ ↦ GQ.top
    let X : DomTeam (Fin 2) Bool := DomTeam.empty {1}
    let φ : DQFormula Language.empty (fun _ : Unit ↦ 1) (Fin 2) :=
      .lit (.pos (.eq (.var 0) (.var 0)))
    (Q ()).IsMonotoneIncreasing ∧ DQModels Q X (.gq () ![0] φ) ∧
      ¬ ∃ Y : DomTeam (Fin 2) Bool,
        (∀ j : Fin 1, (![0] : Fin 1 → Fin 2) j ∈ Y.dom) ∧
        Y.teamGQ (Q ()) ![0] = X.teamExList (tupleList ![0]) ∧
        DQModels Q Y φ := by
  let _ : Language.empty.Structure Bool := emptyStructure
  let Q : ∀ _ : Unit, GeneralizedQuantifier.{0} 1 := fun _ ↦ GQ.top
  let X : DomTeam (Fin 2) Bool := DomTeam.empty {1}
  let φ : DQFormula Language.empty (fun _ : Unit ↦ 1) (Fin 2) :=
    .lit (.pos (.eq (.var 0) (.var 0)))
  refine ⟨GQ.top_isMonotoneIncreasing, ⟨fun _ ↦ Set.univ, fun _ _ ↦ trivial,
    fun _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨Y, _, hYeq, _⟩
  have hdom : Y.dom \ tupleFinset (![0] : Fin 1 → Fin 2) = {1} := by
    have h := congrArg DomTeam.dom hYeq
    simpa [DomTeam.teamGQ_dom, tupleList_one, X] using h
  have hmem : mk1Opt 1 false ∈ Y.teamGQ (Q ()) ![0] :=
    ⟨hdom.symm ▸ hasDom_mk1Opt 1 false, trivial⟩
  rw [hYeq, tupleList_one, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
    DomTeam.teamEx_of_notMem (by decide : (0 : Fin 2) ∉ X.dom)] at hmem
  exact hmem

/-- Counterexample to `quantifiers_by_teams_arxiv.tex` Theorem (lines 958–966) when `y ∈ dom(X)`
(even after correcting the typographical `Q x Q' x φ` to `Q x Q' y φ` with `x ≠ y`):
on `Bool` with `Q = ∀`, `Q' = ∃`, `x = 0`, `y = 1`, `X = ∅_{1}`, and `φ = (0 = 1)`,
`X ⊨_mt ∀ 0 ∃ 1 (0 = 1)` holds whereas `X ⊨_mt (∀ · ∃) 0 1 (0 = 1)` fails. -/
theorem not_mtQModels_iter_iff_of_mem_dom :
    let _ : Language.empty.Structure Bool := emptyStructure
    let fam := iterSumFamily (arity := Empty.elim) (fun i : Empty ↦ Empty.elim i)
      GQ.forall GQ.exists
    let X : DomTeam (Fin 2) Bool := DomTeam.empty {1}
    let φ : MtQFormula Language.empty (iterSumArity (Empty.elim : Empty → ℕ)) (Fin 2) :=
      .lit (.pos (.eq (.var 0) (.var 1)))
    ¬ MtQModels fam X (.gq (.inr 2) ![0, 1] φ) ∧
      MtQModels fam X (.gq (.inr 0) ![0] (.gq (.inr 1) ![1] φ)) := by
  let _ : Language.empty.Structure Bool := emptyStructure
  let fam := iterSumFamily (arity := Empty.elim) (fun i : Empty ↦ Empty.elim i)
    GQ.forall GQ.exists
  let X : DomTeam (Fin 2) Bool := DomTeam.empty {1}
  let φ : MtQFormula Language.empty (iterSumArity (Empty.elim : Empty → ℕ)) (Fin 2) :=
    .lit (.pos (.eq (.var 0) (.var 1)))
  let Y : DomTeam (Fin 2) Bool :=
    { dom := {0, 1}
      carrier := {mk2Opt false false, mk2Opt true true}
      mem_dom := fun s hs ↦ by rcases hs with rfl | rfl <;> exact hasDom_mk2Opt _ _ }
  have hYmod : MtQModels fam Y φ := fun s hds ↦ by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((hds 0).mpr (by simp [Y]))
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hds 1).mpr (by simp [Y]))
    have hs : s = mk2Opt a b := funext fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa [mk2Opt] using ha
      | succ j => rw [Fin.eq_zero j]; simpa [mk2Opt] using hb
    subst hs
    change mk2Opt a b ∈ ({mk2Opt false false, mk2Opt true true} : Set _) ↔ a = b
    cases a <;> cases b <;> constructor <;> intro h
    · rfl
    · exact Or.inl rfl
    · rcases h with h1 | h2
      · have := congrFun h1 1; simp [mk2Opt] at this
      · have := congrFun h2 0; simp [mk2Opt] at this
    · cases h
    · rcases h with h1 | h2
      · have := congrFun h1 0; simp [mk2Opt] at this
      · have := congrFun h2 1; simp [mk2Opt] at this
    · cases h
    · rfl
    · exact Or.inr rfl
  constructor
  · rintro ⟨Z, h01Z, hZeq, hZmod⟩
    change ∀ j : Fin 2, (![0, 1] : Fin 2 → Fin 2) j ∈ Z.dom at h01Z
    change Z.teamGQ (GQ.iter GQ.forall GQ.exists) ![0, 1] = X.teamExList (tupleList ![0, 1]) at hZeq
    have hZdom : Z.dom = {0, 1} := by
      ext i; cases i using Fin.cases with
      | zero => exact iff_of_true (h01Z 0) (by decide)
      | succ j => rw [Fin.eq_zero j]; exact iff_of_true (h01Z 1) (by decide)
    have hmem : (fun _ : Fin 2 ↦ (none : Option Bool)) ∈ Z.teamGQ (GQ.iter GQ.forall GQ.exists)
        ![0, 1] := by
      refine ⟨by rw [hZdom, tupleFinset_two, Finset.sdiff_self]; intro i; simp, ?_⟩
      change { a : Fin 1 → Bool |
          { b : Fin 1 → Bool | ![a 0, b 0] ∈ Z.fiberTuple ![0, 1] _ }.Nonempty } = Set.univ
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨a, mk2Opt (a 0) (a 0), (hZmod _ (hZdom ▸ hasDom_mk2Opt (a 0) (a 0))).mpr
        (by simp [mk2Opt, toTotal_apply]), ?_, ?_⟩
      · funext i; rw [hZdom, tupleFinset_two, Finset.sdiff_self]; simp
      · intro i; cases i using Fin.cases with
        | zero => simp [mk2Opt]
        | succ j => rw [Fin.eq_zero j]; simp [mk2Opt]
    rw [hZeq, tupleList_two, DomTeam.teamExList_cons, DomTeam.teamExList_cons,
      DomTeam.teamExList_nil, DomTeam.teamEx_of_notMem (by decide : (0 : Fin 2) ∉ (X.teamEx 1).dom)]
      at hmem
    rcases (DomTeam.mem_teamEx_iff_of_mem (by simp [X] : (1 : Fin 2) ∈ X.dom)).mp hmem with
      ⟨_, _, hX⟩
    exact hX
  · refine ⟨Y, fun j ↦ by rw [Fin.eq_zero j]; simp [Y], ?_, Y,
      fun j ↦ by rw [Fin.eq_zero j]; simp [Y], ?_, hYmod⟩
    · change Y.teamGQ GQ.forall ![0] = X.teamExList (tupleList ![0])
      refine DomTeam.ext (by decide) fun s ↦ ?_
      rw [DomTeam.mem_teamGQ_iff, tupleList_one, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
        DomTeam.teamEx_of_notMem (by decide : (0 : Fin 2) ∉ X.dom), DomTeam.mem_empty_iff,
        iff_false]
      rintro ⟨hds, hall⟩
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hds 1).mpr (by decide))
      have hmem : (fun _ : Fin 1 ↦ !b) ∈ Y.fiberTuple ![0] s := hall ▸ Set.mem_univ _
      rcases hmem with ⟨t, ht, hres, hval⟩
      have ht1 : t 1 = some b := by
        have h := congrFun hres 1
        have hmem1 : (1 : Fin 2) ∈ Y.dom \ tupleFinset (![0] : Fin 1 → Fin 2) := by decide
        simp only [restrictAssign_apply, hmem1, ↓reduceIte] at h
        exact h.trans hb
      have ht0 : t 0 = some (!b) := hval 0
      rcases ht with rfl | rfl <;> cases b <;> simp [mk2Opt] at ht0 ht1
    · change Y.teamGQ GQ.exists ![1] = Y.teamExList (tupleList ![1])
      rw [DomTeam.teamGQ_exists_eq_teamEx (by simp [Y] : (1 : Fin 2) ∈ Y.dom), tupleList_one,
        DomTeam.teamExList_cons, DomTeam.teamExList_nil]

end GeneralizedQuantifierErrata

/-! ## Section 3: Branching Quantifier Proposition `\label{branchingformula}` Counterexamples -/

section BranchingErrata

/-- The empty-set quantifier `¬∃` of type `⟨1⟩` (`R ∈ Q_M` iff `R = ∅`), which is continuous
and has `∅ ∈ Q_M`. -/
@[expose] def GQ.empty : GeneralizedQuantifier.{v} 1 where
  mem _ R := R = ∅
  iso_inv _ _ h := by subst h; simp

/-- `GQ.empty` is continuous. -/
lemma GQ.empty_isContinuous : GQ.empty.{v}.IsContinuous :=
  fun _ _ _ _ _ h₂₃ _ h₃ ↦ Set.subset_empty_iff.mp (h₃ ▸ h₂₃)

/-- `GQ.existsUnique` is continuous. -/
lemma GQ.existsUnique_isContinuous : GQ.existsUnique.{v}.IsContinuous :=
  fun _ _ _ _ h₁₂ h₂₃ ⟨g, hg₁, _⟩ ⟨_, _, hu₃⟩ ↦
    ⟨g, h₁₂ hg₁, fun x hx ↦ (hu₃ x (h₂₃ hx)).trans (hu₃ g (h₂₃ (h₁₂ hg₁))).symm⟩

/-- Language with a single unary relation symbol. -/
@[expose] def unaryPredLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Unit
    | _ => Empty

/-- Structure on `Bool` interpreting the single unary predicate as `b = false`. -/
@[instance_reducible, expose] def boolUnaryStructure : unaryPredLang.Structure Bool where
  funMap f := Empty.elim f
  RelMap {n} R a := match n, R with
    | 1, () => a 0 = false

private lemma realize_relP (s : Fin 4 → Bool) (v : Fin 4) :
    @Atom.Realize unaryPredLang (Fin 4) Bool boolUnaryStructure s
      (.rel (k := 1) () ![.var v]) ↔ s v = false := Iff.rfl

private lemma full_models_indep {V : Type*} {d : Finset V} {x y z : List V}
    (hdisj : ∀ v ∈ y, v ∉ z) :
    ModelsCondIndep (DomTeam.full d : DomTeam V Bool) x y z := fun s hs s' hs' hxy ↦ by
  classical
  refine ⟨fun v ↦ if v ∈ z then s v else s' v, fun v ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · by_cases hvz : v ∈ z
    · simp only [hvz, ↓reduceIte]; exact (DomTeam.full d : DomTeam V Bool).mem_dom s hs v
    · simp only [hvz, ↓reduceIte]; exact (DomTeam.full d : DomTeam V Bool).mem_dom s' hs' v
  · rcases List.mem_append.mp hv with hx | hz
    · by_cases hvz : v ∈ z
      · simp [hvz]
      · simp [hvz, (hxy v hx).symm]
    · simp [hz]
  · rcases List.mem_append.mp hv with hx | hy
    · by_cases hvz : v ∈ z
      · simp [hvz, hxy v hx]
      · simp [hvz]
    · simp [hdisj v hy]

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

private lemma teamEx_full {V : Type*} [DecidableEq V] (d : Finset V) (w : V) :
    (DomTeam.full d : DomTeam V Bool).teamEx w = DomTeam.full (d.erase w) := by
  by_cases hw : w ∈ d
  · refine DomTeam.ext (by simp) fun s ↦ ?_
    rw [DomTeam.mem_teamEx_iff_of_mem (by simpa using hw), DomTeam.mem_full_iff]
    refine ⟨fun h ↦ by simpa using h.1, fun hds ↦ ⟨by simpa using hds, false, fun v ↦ ?_⟩⟩
    by_cases hvw : v = w
    · subst hvw; simp [hw]
    · simpa [Function.update_of_ne hvw, Finset.mem_erase, hvw] using hds v
  · rw [DomTeam.teamEx_of_notMem (by simpa using hw), Finset.erase_eq_of_notMem hw]

private lemma teamExList_full {V : Type*} [DecidableEq V] (d : Finset V) (ws : List V) :
    (DomTeam.full d : DomTeam V Bool).teamExList ws = DomTeam.full (d \ ws.toFinset) := by
  induction ws with
  | nil => simp [DomTeam.teamExList_nil]
  | cons w ws ih =>
    rw [DomTeam.teamExList_cons, ih, teamEx_full]
    congr 1; ext v; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto

/-- Counterexample to Proposition `\label{branchingformula}` (`quantifiers_by_teams_arxiv.tex`,
lines 1008–1031) for continuous quantifiers when `∅ ∈ Q₁_M, Q₂_M`: with `Q₁ = Q₂ = GQ.empty`
(`¬∃`, continuous) and `φ = (0 = 0)` on `Bool`, `Br(Q₁, Q₂) 0 1 φ` is false, yet BOTH the
paper's literal formula (lines 1012–1013) and the repaired formula without `¬ Q ∅` hold
(witnessed by the alternating chain `∅_{0}`, `full {0, 1}`, `∅_{0, 1, 2}`, `full {0, 1, 2, 3}`). -/
theorem not_branching_iff_of_mem_empty :
    let _ : Language.empty.Structure Bool := emptyStructure
    let fam := branchingFamily (arity := Empty.elim) (fun i : Empty ↦ Empty.elim i)
      GQ.empty GQ.empty
    let φ : FOFormula Language.empty (Fin 4) := .lit (.pos (.eq (.var 0) (.var 0)))
    GQ.empty.{0}.IsContinuous ∧
      ¬ MtIndepQModels fam (DomTeam.singletonEmpty : DomTeam (Fin 4) Bool)
        (.gq (.inr 2) ![0, 1] (.ofFOFormula φ)) ∧
      MtIndepQModels fam (DomTeam.singletonEmpty : DomTeam (Fin 4) Bool)
        (.gq (.inr 0) ![0] (.gq (.inr 1) ![1] (.gq (.inr 0) ![2] (.gq (.inr 1) ![3]
          (.extAnd (.indep [] [0] [1])
            (.extAnd (.indep [] [0, 1] [2])
              (.extAnd (.indep [] [0, 1, 2] [3])
                (.extAnd (.and (.ofFOFormula φ) (.ofMtFormula (topFormula 0 [0, 1, 2, 3])))
                  (.or (.ofFOFormula (φ.relabel (swapVars2 0 1 2 3)))
                    (.ofMtFormula (topFormula 0 [0, 1, 2, 3]))))))))))) ∧
      MtIndepQModels fam (DomTeam.singletonEmpty : DomTeam (Fin 4) Bool)
        (.gq (.inr 0) ![0] (.gq (.inr 1) ![1] (.gq (.inr 0) ![2] (.gq (.inr 1) ![3]
          (.extAnd (.indep [] [0] [1])
            (.extAnd (.indep [] [0, 1] [2])
              (.extAnd (.indep [] [0, 1, 2] [3])
                (.extAnd (.and (.ofFOFormula φ) (.ofMtFormula (topFormula 0 [0, 1, 2, 3])))
                  (.ex 0 (.ex 1 (.or (.ofFOFormula (φ.relabel (swapVars2 0 1 2 3)))
                    (.ofMtFormula (topFormula 2 [2, 3]))))))))))))) := by
  let _ : Language.empty.Structure Bool := emptyStructure
  let fam := branchingFamily (arity := Empty.elim) (fun i : Empty ↦ Empty.elim i)
    GQ.empty GQ.empty
  let φ : FOFormula Language.empty (Fin 4) := .lit (.pos (.eq (.var 0) (.var 0)))
  have h1 : ¬ MtIndepQModels fam (DomTeam.singletonEmpty : DomTeam (Fin 4) Bool)
      (.gq (.inr 2) ![0, 1] (.ofFOFormula φ)) := by
    rintro ⟨Y, h01Y, hYeq, hYmod⟩
    change ∀ j : Fin 2, (![0, 1] : Fin 2 → Fin 4) j ∈ Y.dom at h01Y
    change Y.teamGQ (GQ.branching GQ.empty GQ.empty) ![0, 1] =
      (DomTeam.singletonEmpty : DomTeam (Fin 4) Bool).teamExList (tupleList ![0, 1]) at hYeq
    have hYdom : Y.dom = {0, 1} := by
      have hsd : Y.dom \ {0, 1} = ∅ := by
        have h := congrArg DomTeam.dom hYeq
        simpa [DomTeam.teamGQ_dom, tupleFinset_two, tupleList_two] using h
      ext i; constructor
      · intro hi; by_contra hni
        have : i ∈ Y.dom \ {0, 1} := Finset.mem_sdiff.mpr ⟨hi, hni⟩
        rw [hsd] at this; exact Finset.notMem_empty i this
      · intro hi; rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact h01Y 0
        · rw [Finset.mem_singleton.mp hi']; exact h01Y 1
    have hmem : (fun _ : Fin 4 ↦ (none : Option Bool)) ∈
        Y.teamGQ (GQ.branching GQ.empty GQ.empty) ![0, 1] := by
      rw [hYeq, tupleList_two, DomTeam.teamExList_cons, DomTeam.teamExList_cons,
        DomTeam.teamExList_nil, DomTeam.teamEx_of_notMem (by simp),
        DomTeam.teamEx_of_notMem (by simp)]
      rfl
    have hbr := ((DomTeam.mem_teamGQ_iff _ _ _).mp hmem).2
    rw [GQ.mem_branching_iff] at hbr
    rcases hbr with ⟨_, S₁', _, _, _, hS₁', _, _, _, hsub₂⟩
    have hS₁'e : S₁' = ∅ := hS₁'
    let s : Fin 4 → Option Bool :=
      fun i ↦ if i ∈ ({0, 1} : Finset (Fin 4)) then some false else none
    have hds : HasDom s Y.dom := fun i ↦ by
      rw [hYdom]; by_cases hi : i ∈ ({0, 1} : Finset (Fin 4))
      · simp only [s, hi, ↓reduceIte, Option.isSome_some]
      · simp only [s, hi, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
    have hsY : s ∈ Y := (hYmod s hds).mpr rfl
    have hfib : (fun _ : Fin 2 ↦ false) ∈ Y.fiberTuple ![0, 1] (fun _ ↦ none) := by
      refine ⟨s, hsY, ?_, fun i ↦ ?_⟩
      · funext v; rw [hYdom, tupleFinset_two, Finset.sdiff_self]; simp
      · cases i using Fin.cases with
        | zero => simp [s]
        | succ j => rw [Fin.eq_zero j]; simp [s]
    have h0 := (mem_tupleProd2_iff.mp (hsub₂ hfib)).1
    rw [hS₁'e] at h0; exact h0
  have hQempty_empty : ∀ (d : Finset (Fin 4)) (x : Fin 4),
      (DomTeam.empty d : DomTeam (Fin 4) Bool).teamGQ GQ.empty ![x] =
        DomTeam.full (d.erase x) := fun d x ↦ by
    refine DomTeam.ext (by simp [Finset.sdiff_singleton_eq_erase]) fun s ↦ ?_
    rw [DomTeam.mem_teamGQ_iff, DomTeam.mem_full_iff, tupleFinset_one,
      Finset.sdiff_singleton_eq_erase]
    exact ⟨And.left, fun hds ↦ ⟨hds, Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, ht, _⟩ ↦ ht⟩⟩
  have hQempty_full : ∀ (d : Finset (Fin 4)) (x : Fin 4), x ∈ d →
      (DomTeam.full d : DomTeam (Fin 4) Bool).teamGQ GQ.empty ![x] =
        DomTeam.empty (d.erase x) := fun d x hx ↦ by
    refine DomTeam.ext (by simp [Finset.sdiff_singleton_eq_erase]) fun s ↦ ?_
    rw [DomTeam.mem_teamGQ_iff, DomTeam.mem_empty_iff, tupleFinset_one,
      Finset.sdiff_singleton_eq_erase, iff_false]
    rintro ⟨hds, hemp⟩
    have hmem : (fun _ : Fin 1 ↦ false) ∈
        (DomTeam.full d : DomTeam (Fin 4) Bool).fiberTuple ![x] s := by
      refine ⟨Function.update s x (some false), fun v ↦ ?_, ?_, fun i ↦ by
        rw [Fin.eq_zero i]; simp⟩
      · by_cases hv : v = x
        · subst hv; simp [hx]
        · simpa [Function.update_of_ne hv, Finset.mem_erase, hv] using hds v
      · funext v; by_cases hv : v ∈ d.erase x
        · have hvx : v ≠ x := (Finset.mem_erase.mp hv).1
          simp [restrictAssign_apply, tupleFinset_one, Finset.sdiff_singleton_eq_erase, hv,
            Function.update_of_ne hvx]
        · simp [restrictAssign_apply, tupleFinset_one, Finset.sdiff_singleton_eq_erase, hv,
            Option.not_isSome_iff_eq_none.mp (mt (hds v).mp hv)]
    rw [hemp] at hmem; exact hmem
  have hstep1 : (DomTeam.empty ({0} : Finset (Fin 4)) : DomTeam (Fin 4) Bool).teamGQ GQ.empty ![0] =
      (DomTeam.singletonEmpty : DomTeam (Fin 4) Bool).teamExList (tupleList ![0]) := by
    rw [hQempty_empty, tupleList_one, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
      DomTeam.teamEx_of_notMem (by simp)]
    refine DomTeam.ext (by simp) fun s ↦ ?_
    rw [DomTeam.mem_full_iff, Finset.erase_singleton, DomTeam.mem_singletonEmpty_iff]
    exact ⟨fun hds ↦ funext fun v ↦ Option.not_isSome_iff_eq_none.mp (mt (hds v).mp (by simp)),
      fun hs ↦ hs ▸ fun v ↦ by simp⟩
  have hstep2 : (DomTeam.full ({0, 1} : Finset (Fin 4)) : DomTeam (Fin 4) Bool).teamGQ GQ.empty
      ![1] = (DomTeam.empty ({0} : Finset (Fin 4)) : DomTeam (Fin 4) Bool).teamExList
      (tupleList ![1]) := by
    rw [hQempty_full _ 1 (by decide), tupleList_one, DomTeam.teamExList_cons,
      DomTeam.teamExList_nil, DomTeam.teamEx_of_notMem (by decide)]; congr 1
  have hstep3 : (DomTeam.empty ({0, 1, 2} : Finset (Fin 4)) : DomTeam (Fin 4) Bool).teamGQ
      GQ.empty ![2] = (DomTeam.full ({0, 1} : Finset (Fin 4)) : DomTeam (Fin 4) Bool).teamExList
      (tupleList ![2]) := by
    rw [hQempty_empty, tupleList_one, DomTeam.teamExList_cons,
      DomTeam.teamExList_nil, DomTeam.teamEx_of_notMem (by decide)]; congr 1
  have hstep4 : (DomTeam.full ({0, 1, 2, 3} : Finset (Fin 4)) : DomTeam (Fin 4) Bool).teamGQ
      GQ.empty ![3] = (DomTeam.empty ({0, 1, 2} : Finset (Fin 4)) : DomTeam (Fin 4) Bool).teamExList
      (tupleList ![3]) := by
    rw [hQempty_full _ 3 (by decide), tupleList_one, DomTeam.teamExList_cons,
      DomTeam.teamExList_nil, DomTeam.teamEx_of_notMem (by decide)]; congr 1
  have htop4 : MtIndepQModels (L := Language.empty) fam
      (DomTeam.full ({0, 1, 2, 3} : Finset (Fin 4)) : DomTeam (Fin 4) Bool)
      (.ofMtFormula (topFormula 0 [0, 1, 2, 3])) := by
    rw [mtIndepQModels_ofMtFormula_iff, mtModels_topFormula_iff]
    right; exact teamExList_full _ _
  have hfull_eq : ∀ (d : Finset (Fin 4)) (u : Fin 4),
      MtIndepQModels (L := Language.empty) fam (DomTeam.full d : DomTeam (Fin 4) Bool)
        (.ofFOFormula (.lit (.pos (.eq (.var u) (.var u))))) :=
    fun _ _ _ hds ↦ ⟨fun _ ↦ rfl, fun _ ↦ hds⟩
  have hfull_and : MtIndepQModels (L := Language.empty) fam
      (DomTeam.full ({0, 1, 2, 3} : Finset (Fin 4)) : DomTeam (Fin 4) Bool)
      (.and (.ofFOFormula φ) (.ofMtFormula (topFormula 0 [0, 1, 2, 3]))) :=
    ⟨DomTeam.full {0, 1, 2, 3}, DomTeam.full {0, 1, 2, 3},
      ⟨rfl, rfl, fun _ ↦ ⟨fun h ↦ ⟨h, h⟩, And.left⟩⟩, hfull_eq _ 0, htop4⟩
  refine ⟨GQ.empty_isContinuous, h1, ?_, ?_⟩
  · refine ⟨DomTeam.empty {0}, fun j ↦ by rw [Fin.eq_zero j]; simp, hstep1,
      DomTeam.full {0, 1}, fun j ↦ by rw [Fin.eq_zero j]; decide, hstep2,
      DomTeam.empty {0, 1, 2}, fun j ↦ by rw [Fin.eq_zero j]; decide, hstep3,
      DomTeam.full {0, 1, 2, 3}, fun j ↦ by rw [Fin.eq_zero j]; decide, hstep4,
      full_models_indep (by decide), full_models_indep (by decide), full_models_indep (by decide),
      hfull_and, DomTeam.full {0, 1, 2, 3}, DomTeam.full {0, 1, 2, 3},
        ⟨rfl, rfl, fun _ ↦ ⟨Or.inl, fun h ↦ h.elim id id⟩⟩, hfull_eq _ _, htop4⟩
  · refine ⟨DomTeam.empty {0}, fun j ↦ by rw [Fin.eq_zero j]; simp, hstep1,
      DomTeam.full {0, 1}, fun j ↦ by rw [Fin.eq_zero j]; decide, hstep2,
      DomTeam.empty {0, 1, 2}, fun j ↦ by rw [Fin.eq_zero j]; decide, hstep3,
      DomTeam.full {0, 1, 2, 3}, fun j ↦ by rw [Fin.eq_zero j]; decide, hstep4,
      full_models_indep (by decide), full_models_indep (by decide), full_models_indep (by decide),
      hfull_and, DomTeam.full {0, 1, 2, 3}, by decide, rfl,
      DomTeam.full {0, 1, 2, 3}, by decide, rfl,
      DomTeam.full {0, 1, 2, 3}, DomTeam.full {0, 1, 2, 3},
        ⟨rfl, rfl, fun _ ↦ ⟨Or.inl, fun h ↦ h.elim id id⟩⟩, hfull_eq _ _, ?_⟩
    rw [mtIndepQModels_ofMtFormula_iff, mtModels_topFormula_iff]
    right; exact teamExList_full _ _

/-- Counterexample to the literal final conjunct `φ(z, w) ⩣ ⊤_{xyzw}` of Proposition
`\label{branchingformula}` (`quantifiers_by_teams_arxiv.tex`, line 1013) even for continuous
quantifiers with `∅ ∉ Q₁_M, Q₂_M`: over `(Bool, P)` with `P(false)` only, `Q₁ = Q₂ = ∃!`,
and `φ(0, 1) = P(0) ⩟ P(1)`, `Br(∃!, ∃!) 0 1 φ` holds (witnessed by `{false} × {false}`),
yet the paper's literal formula (lines 1012–1013) fails because `φ(2, 3) ⩣ ⊤_{0123}` forces
the `0`-projection `A` to contain all of `Bool`, contradicting `|A| = 1`. -/
theorem not_branching_literal_formula_of_existsUnique :
    let _ : unaryPredLang.Structure Bool := boolUnaryStructure
    let fam := branchingFamily (arity := Empty.elim) (fun i : Empty ↦ Empty.elim i)
      GQ.existsUnique GQ.existsUnique
    let φ : FOFormula unaryPredLang (Fin 4) :=
      .and (.lit (.pos (.rel (k := 1) () ![.var 0]))) (.lit (.pos (.rel (k := 1) () ![.var 1])))
    GQ.existsUnique.{0}.IsContinuous ∧ ¬ GQ.existsUnique.mem Bool ∅ ∧
      MtIndepQModels fam (DomTeam.singletonEmpty : DomTeam (Fin 4) Bool)
        (.gq (.inr 2) ![0, 1] (.ofFOFormula φ)) ∧
      ¬ MtIndepQModels fam (DomTeam.singletonEmpty : DomTeam (Fin 4) Bool)
        (.gq (.inr 0) ![0] (.gq (.inr 1) ![1] (.gq (.inr 0) ![2] (.gq (.inr 1) ![3]
          (.extAnd (.indep [] [0] [1])
            (.extAnd (.indep [] [0, 1] [2])
              (.extAnd (.indep [] [0, 1, 2] [3])
                (.extAnd (.and (.ofFOFormula φ) (.ofMtFormula (topFormula 0 [0, 1, 2, 3])))
                  (.or (.ofFOFormula (φ.relabel (swapVars2 0 1 2 3)))
                    (.ofMtFormula (topFormula 0 [0, 1, 2, 3]))))))))))) := by
  let _ : unaryPredLang.Structure Bool := boolUnaryStructure
  let fam := branchingFamily (arity := Empty.elim) (fun i : Empty ↦ Empty.elim i)
    GQ.existsUnique GQ.existsUnique
  let φ : FOFormula unaryPredLang (Fin 4) :=
    .and (.lit (.pos (.rel (k := 1) () ![.var 0]))) (.lit (.pos (.rel (k := 1) () ![.var 1])))
  have hne : ¬ GQ.existsUnique.mem Bool ∅ := fun ⟨_, hg, _⟩ ↦ hg
  have hlhs : MtIndepQModels fam (DomTeam.singletonEmpty : DomTeam (Fin 4) Bool)
      (.gq (.inr 2) ![0, 1] (.ofFOFormula φ)) := by
    have hfv : φ.fv ⊆ ({0, 1} : Finset (Fin 4)) := by decide
    have hunt : φ.Untangled := ⟨⟨trivial, trivial⟩, by decide⟩
    let Y : DomTeam (Fin 4) Bool := φ.denot {0, 1}
    have hYmod : MtIndepQModels fam Y (.ofFOFormula φ) := by
      rw [show MtIndepQFormula.ofFOFormula (arity := branchingArity Empty.elim) φ =
        .ofMtFormula (.ofFOFormula φ) from rfl, mtIndepQModels_ofMtFormula_iff]
      exact (mtModels_ofFOFormula_iff hunt (by simpa [Y] using hfv) (by decide)).mpr rfl
    refine ⟨Y, fun j ↦ by
      cases j using Fin.cases with
      | zero => simp [Y]
      | succ k => rw [Fin.eq_zero k]; simp [Y], ?_, hYmod⟩
    change Y.teamGQ (GQ.branching GQ.existsUnique GQ.existsUnique) ![0, 1] =
      (DomTeam.singletonEmpty : DomTeam (Fin 4) Bool).teamExList (tupleList ![0, 1])
    refine DomTeam.ext (by simp [Y, tupleFinset_two, tupleList_two]) fun s ↦ ?_
    rw [DomTeam.mem_teamGQ_iff, tupleList_two, DomTeam.teamExList_cons, DomTeam.teamExList_cons,
      DomTeam.teamExList_nil, DomTeam.teamEx_of_notMem (by simp),
      DomTeam.teamEx_of_notMem (by simp), DomTeam.mem_singletonEmpty_iff]
    have hsd : Y.dom \ tupleFinset (![0, 1] : Fin 2 → Fin 4) = ∅ := by
      simp [Y, tupleFinset_two]
    rw [hsd]
    refine ⟨fun ⟨hds, _⟩ ↦ funext fun v ↦
      Option.not_isSome_iff_eq_none.mp (mt (hds v).mp (by simp)),
      fun hs ↦ hs ▸ ⟨fun v ↦ by simp, ?_⟩⟩
    let S : Set (Fin 1 → Bool) := {fun _ ↦ false}
    have hS : GQ.existsUnique.mem Bool S := ⟨fun _ ↦ false, rfl, fun _ h ↦ h⟩
    rw [GQ.mem_branching_iff]
    refine ⟨S, S, S, S, hS, hS, hS, hS, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · have hg0 : g 0 = false := congrFun (mem_tupleProd2_iff.mp hg).1 0
      have hg1 : g 1 = false := congrFun (mem_tupleProd2_iff.mp hg).2 0
      refine ⟨fun i ↦ if i ∈ ({0, 1} : Finset (Fin 4)) then some false else none,
        ⟨fun i ↦ by
          by_cases hi : i ∈ ({0, 1} : Finset (Fin 4))
          · simp only [hi, ↓reduceIte, Option.isSome_some]
          · simp only [hi, ↓reduceIte, Option.isSome_none, Bool.false_eq_true],
          ⟨(realize_relP _ 0).mpr (by simp [toTotal_apply]),
           (realize_relP _ 1).mpr (by simp [toTotal_apply])⟩⟩,
        funext fun v ↦ by rw [hsd]; simp, fun i ↦ by
          cases i using Fin.cases with
          | zero => simp [hg0]
          | succ k => rw [Fin.eq_zero k]; simp [hg1]⟩
    · rcases hg with ⟨t, ⟨_, hreal⟩, _, hval⟩
      simp only [φ, FOFormula.realize_and, FOFormula.realize_lit, Literal.realize_pos,
        realize_relP] at hreal
      have ht0 : toTotal t 0 = g 0 := toTotal_apply_eq_of_eq_some (hval 0)
      have ht1 : toTotal t 1 = g 1 := toTotal_apply_eq_of_eq_some (hval 1)
      exact mem_tupleProd2_iff.mpr ⟨funext fun _ ↦ by rw [← ht0, hreal.1],
        funext fun _ ↦ by rw [← ht1, hreal.2]⟩
  refine ⟨GQ.existsUnique_isContinuous, hne, hlhs, ?_⟩
  rintro ⟨Y₁, hxY₁, hY₁eq, Y₂, hyY₂, hY₂eq, Y₃, hzY₃, hY₃eq, Y₄, hwY₄, hY₄eq,
    hci₁, hci₂, hci₃, _, Z₁, _, ⟨hZ₁d, _, hZ₁₂⟩, hZ₁mod, _⟩
  change Y₁.teamGQ GQ.existsUnique ![0] =
    (DomTeam.singletonEmpty : DomTeam (Fin 4) Bool).teamExList (tupleList ![0]) at hY₁eq
  change Y₂.teamGQ GQ.existsUnique ![1] = Y₁.teamExList (tupleList ![1]) at hY₂eq
  change Y₃.teamGQ GQ.existsUnique ![2] = Y₂.teamExList (tupleList ![2]) at hY₃eq
  change Y₄.teamGQ GQ.existsUnique ![3] = Y₃.teamExList (tupleList ![3]) at hY₄eq
  change ∀ j : Fin 1, (![0] : Fin 1 → Fin 4) j ∈ Y₁.dom at hxY₁
  change ∀ j : Fin 1, (![1] : Fin 1 → Fin 4) j ∈ Y₂.dom at hyY₂
  change ∀ j : Fin 1, (![2] : Fin 1 → Fin 4) j ∈ Y₃.dom at hzY₃
  change ∀ j : Fin 1, (![3] : Fin 1 → Fin 4) j ∈ Y₄.dom at hwY₄
  have hY₁dom : Y₁.dom = {0} := by
    have hd := congrArg DomTeam.dom hY₁eq
    simp only [DomTeam.teamGQ_dom, tupleFinset_one, tupleList_one, DomTeam.teamExList_cons,
      DomTeam.teamExList_nil, DomTeam.teamEx_dom, DomTeam.singletonEmpty_dom,
      Finset.erase_empty] at hd
    ext i; by_cases hi : i = 0
    · subst hi; exact iff_of_true (hxY₁ 0) (by simp)
    · exact iff_of_false (fun hm ↦ by
        have : i ∈ Y₁.dom \ {0} := Finset.mem_sdiff.mpr ⟨hm, by simp [hi]⟩
        rw [hd] at this; exact Finset.notMem_empty i this) (by simp [hi])
  have hY₂dom : Y₂.dom = {0, 1} := by
    have hd := congrArg DomTeam.dom hY₂eq
    simp only [DomTeam.teamGQ_dom, tupleFinset_one, tupleList_one, DomTeam.teamExList_cons,
      DomTeam.teamExList_nil, DomTeam.teamEx_dom, hY₁dom] at hd
    ext i; by_cases hi : i = 1
    · subst hi; exact iff_of_true (hyY₂ 0) (by decide)
    · have := congrArg (i ∈ ·) hd
      simpa [Finset.mem_sdiff, Finset.mem_erase, hi] using this
  have hY₃dom : Y₃.dom = {0, 1, 2} := by
    have hd := congrArg DomTeam.dom hY₃eq
    simp only [DomTeam.teamGQ_dom, tupleFinset_one, tupleList_one, DomTeam.teamExList_cons,
      DomTeam.teamExList_nil, DomTeam.teamEx_dom, hY₂dom] at hd
    ext i; by_cases hi : i = 2
    · subst hi; exact iff_of_true (hzY₃ 0) (by decide)
    · have := congrArg (i ∈ ·) hd
      simpa [Finset.mem_sdiff, Finset.mem_erase, hi] using this
  have hY₄dom : Y₄.dom = {0, 1, 2, 3} := by
    have hd := congrArg DomTeam.dom hY₄eq
    simp only [DomTeam.teamGQ_dom, tupleFinset_one, tupleList_one, DomTeam.teamExList_cons,
      DomTeam.teamExList_nil, DomTeam.teamEx_dom, hY₃dom] at hd
    ext i; by_cases hi : i = 3
    · subst hi; exact iff_of_true (hwY₄ 0) (by decide)
    · have := congrArg (i ∈ ·) hd
      simpa [Finset.mem_sdiff, Finset.mem_erase, hi] using this
  have hZ₁_eq : Z₁ = (φ.relabel (swapVars2 0 1 2 3)).denot {0, 1, 2, 3} := by
    rw [show MtIndepQFormula.ofFOFormula (arity := branchingArity Empty.elim)
      (φ.relabel (swapVars2 0 1 2 3)) =
      .ofMtFormula (.ofFOFormula (φ.relabel (swapVars2 0 1 2 3))) from rfl,
      mtIndepQModels_ofMtFormula_iff] at hZ₁mod
    have hunt' : (φ.relabel (swapVars2 0 1 2 3)).Untangled := ⟨⟨trivial, trivial⟩, by decide⟩
    have hfv' : (φ.relabel (swapVars2 0 1 2 3)).fv ⊆ Z₁.dom := by rw [hZ₁d, hY₄dom]; decide
    have hdisj' : Disjoint Z₁.dom (φ.relabel (swapVars2 0 1 2 3)).bv := by rw [hZ₁d, hY₄dom]; decide
    have h := (mtModels_ofFOFormula_iff hunt' hfv' hdisj').mp hZ₁mod
    rwa [hZ₁d, hY₄dom] at h
  have hmem_of : ∀ a : Bool, (fun i : Fin 4 ↦ if i = 0 then some a else some false) ∈ Y₄ :=
    fun a ↦ (hZ₁₂ _).mpr (Or.inl (by
      rw [hZ₁_eq, FOFormula.mem_denot_iff]
      refine ⟨fin4_cases (by simp) (by simp) (by simp) (by simp), ?_⟩
      rw [FOFormula.realize_relabel_inj (swapVars2 0 1 2 3).injective]
      simp only [φ, FOFormula.realize_and, FOFormula.realize_lit, Literal.realize_pos,
        realize_relP, Function.comp_apply]
      have hs0 : swapVars2 (0 : Fin 4) 1 2 3 0 = 2 := by decide
      have hs1 : swapVars2 (0 : Fin 4) 1 2 3 1 = 3 := by decide
      rw [hs0, hs1]
      exact ⟨by simp [toTotal_apply], by simp [toTotal_apply]⟩))
  have hY₁_mem : (fun _ : Fin 4 ↦ (none : Option Bool)) ∈ Y₁.teamGQ GQ.existsUnique ![0] := by
    rw [hY₁eq, tupleList_one, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
      DomTeam.teamEx_of_notMem (by simp)]
    rfl
  obtain ⟨g₀, hg₀, hg₀_uniq⟩ := ((DomTeam.mem_teamGQ_iff _ _ _).mp hY₁_mem).2
  obtain ⟨t₁, ht₁, _, ht₁0⟩ := hg₀
  have hslice4 : ∀ (a₁ a₂ : Bool) (u : Fin 4 → Option Bool),
      (∃ s ∈ Y₄, s 0 = some a₂) → u ∈ Y₄ → u 0 = some a₁ →
      Function.update u 0 (some a₂) ∈ Y₄ := by
    intro a₁ a₂ u ⟨s, hs, hs0⟩ hu _
    obtain ⟨u₁, hu₁, hu₁z, hu₁y⟩ := hci₁ u hu s hs (fun _ h ↦ by cases h)
    obtain ⟨u₂, hu₂, hu₂z, hu₂y⟩ := hci₂ u hu u₁ hu₁ (fun _ h ↦ by cases h)
    obtain ⟨u₃, hu₃, hu₃z, hu₃y⟩ := hci₃ u hu u₂ hu₂ (fun _ h ↦ by cases h)
    have hEq : u₃ = Function.update u 0 (some a₂) := funext (fin4_cases
      ((hu₃y 0 (by simp)).trans ((hu₂y 0 (by simp)).trans ((hu₁y 0 (by simp)).trans hs0)))
      ((hu₃y 1 (by simp)).trans ((hu₂y 1 (by simp)).trans (hu₁z 1 (by simp))))
      ((hu₃y 2 (by simp)).trans (hu₂z 2 (by simp)))
      (hu₃z 3 (by simp)))
    exact hEq ▸ hu₃
  have hY₄_eq_Y₃ : Y₄.teamGQ GQ.existsUnique ![3] = Y₃ := by
    rwa [tupleList_one, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
      DomTeam.teamEx_of_notMem (by rw [hY₃dom]; decide)] at hY₄eq
  have hY₃_eq_Y₂ : Y₃.teamGQ GQ.existsUnique ![2] = Y₂ := by
    rwa [tupleList_one, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
      DomTeam.teamEx_of_notMem (by rw [hY₂dom]; decide)] at hY₃eq
  have hY₂_eq_Y₁ : Y₂.teamGQ GQ.existsUnique ![1] = Y₁ := by
    rwa [tupleList_one, DomTeam.teamExList_cons, DomTeam.teamExList_nil,
      DomTeam.teamEx_of_notMem (by rw [hY₁dom]; decide)] at hY₂eq
  have hproj_ex : ∀ a : Bool, ∃ s ∈ Y₄, s 0 = some a := fun a ↦ ⟨_, hmem_of a, by simp⟩
  have hswap4 : ∀ (a₁ a₂ : Bool) (u : Fin 4 → Option Bool),
      HasDom u {0, 1, 2, 3} → u 0 = some a₁ →
      (u ∈ Y₄ ↔ Function.update u 0 (some a₂) ∈ Y₄) := fun a₁ a₂ u _ hu0 ↦
    ⟨fun hu ↦ hslice4 a₁ a₂ u (hproj_ex a₂) hu hu0, fun hu' ↦ by
      have hback := hslice4 a₂ a₁ (Function.update u 0 (some a₂)) (hproj_ex a₁) hu' (by simp)
      have hupd : Function.update (Function.update u 0 (some a₂)) 0 (some a₁) = u :=
        funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi, hu0]
      exact hupd ▸ hback⟩
  have hswap3 : ∀ (a₁ a₂ : Bool) (u : Fin 4 → Option Bool),
      HasDom u {0, 1, 2} → u 0 = some a₁ →
      (u ∈ Y₃ ↔ Function.update u 0 (some a₂) ∈ Y₃) := by
    intro a₁ a₂ u hdu hu0
    have hdu' : HasDom (Function.update u 0 (some a₂)) {0, 1, 2} := fun i ↦ by
      by_cases hi : i = 0
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using hdu i
    have hfib : Y₄.fiberTuple ![3] u = Y₄.fiberTuple ![3] (Function.update u 0 (some a₂)) := by
      have hsd4 : Y₄.dom \ tupleFinset (![3] : Fin 1 → Fin 4) = {0, 1, 2} := by rw [hY₄dom]; decide
      have hinj3 : Function.Injective (![3] : Fin 1 → Fin 4) := fun i j _ ↦ Subsingleton.elim i j
      ext g
      rw [DomTeam.mem_fiberTuple_iff_of_inj hinj3 hwY₄ (hsd4.symm ▸ hdu),
        DomTeam.mem_fiberTuple_iff_of_inj hinj3 hwY₄ (hsd4.symm ▸ hdu'),
        updateTupleOpt_one, updateTupleOpt_one]
      have hdu3 : HasDom (Function.update u 3 (some (g 0))) {0, 1, 2, 3} :=
        fin4_cases (by simpa using (hdu 0).mpr (by decide))
          (by simpa using (hdu 1).mpr (by decide))
          (by simpa using (hdu 2).mpr (by decide)) (by simp)
      have hcomm : Function.update (Function.update u 3 (some (g 0))) 0 (some a₂) =
          Function.update (Function.update u 0 (some a₂)) 3 (some (g 0)) :=
        Function.update_comm (by decide) _ _ u
      rw [← hcomm]
      exact hswap4 a₁ a₂ _ hdu3 (by simp [Function.update_of_ne, hu0])
    rw [← hY₄_eq_Y₃, DomTeam.mem_teamGQ_iff, DomTeam.mem_teamGQ_iff, hfib]
    have hsd4 : Y₄.dom \ tupleFinset (![3] : Fin 1 → Fin 4) = {0, 1, 2} := by rw [hY₄dom]; decide
    rw [hsd4]; exact and_congr (iff_of_true hdu hdu') Iff.rfl
  have hswap2 : ∀ (a₁ a₂ : Bool) (u : Fin 4 → Option Bool),
      HasDom u {0, 1} → u 0 = some a₁ →
      (u ∈ Y₂ ↔ Function.update u 0 (some a₂) ∈ Y₂) := by
    intro a₁ a₂ u hdu hu0
    have hdu' : HasDom (Function.update u 0 (some a₂)) {0, 1} := fun i ↦ by
      by_cases hi : i = 0
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using hdu i
    have hfib : Y₃.fiberTuple ![2] u = Y₃.fiberTuple ![2] (Function.update u 0 (some a₂)) := by
      have hsd3 : Y₃.dom \ tupleFinset (![2] : Fin 1 → Fin 4) = {0, 1} := by rw [hY₃dom]; decide
      have hinj2 : Function.Injective (![2] : Fin 1 → Fin 4) := fun i j _ ↦ Subsingleton.elim i j
      ext g
      rw [DomTeam.mem_fiberTuple_iff_of_inj hinj2 hzY₃ (hsd3.symm ▸ hdu),
        DomTeam.mem_fiberTuple_iff_of_inj hinj2 hzY₃ (hsd3.symm ▸ hdu'),
        updateTupleOpt_one, updateTupleOpt_one]
      have hdu2 : HasDom (Function.update u 2 (some (g 0))) {0, 1, 2} :=
        fin4_cases (by simpa using (hdu 0).mpr (by decide))
          (by simpa using (hdu 1).mpr (by decide)) (by simp)
          (by simpa using hdu 3)
      have hcomm : Function.update (Function.update u 2 (some (g 0))) 0 (some a₂) =
          Function.update (Function.update u 0 (some a₂)) 2 (some (g 0)) :=
        Function.update_comm (by decide) _ _ u
      rw [← hcomm]
      exact hswap3 a₁ a₂ _ hdu2 (by simp [Function.update_of_ne, hu0])
    rw [← hY₃_eq_Y₂, DomTeam.mem_teamGQ_iff, DomTeam.mem_teamGQ_iff, hfib]
    have hsd3 : Y₃.dom \ tupleFinset (![2] : Fin 1 → Fin 4) = {0, 1} := by rw [hY₃dom]; decide
    rw [hsd3]; exact and_congr (iff_of_true hdu hdu') Iff.rfl
  have hswap1 : ∀ (a₁ a₂ : Bool) (u : Fin 4 → Option Bool),
      HasDom u {0} → u 0 = some a₁ →
      (u ∈ Y₁ ↔ Function.update u 0 (some a₂) ∈ Y₁) := by
    intro a₁ a₂ u hdu hu0
    have hdu' : HasDom (Function.update u 0 (some a₂)) {0} := fun i ↦ by
      by_cases hi : i = 0
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using hdu i
    have hfib : Y₂.fiberTuple ![1] u = Y₂.fiberTuple ![1] (Function.update u 0 (some a₂)) := by
      have hsd2 : Y₂.dom \ tupleFinset (![1] : Fin 1 → Fin 4) = {0} := by rw [hY₂dom]; decide
      have hinj1 : Function.Injective (![1] : Fin 1 → Fin 4) := fun i j _ ↦ Subsingleton.elim i j
      ext g
      rw [DomTeam.mem_fiberTuple_iff_of_inj hinj1 hyY₂ (hsd2.symm ▸ hdu),
        DomTeam.mem_fiberTuple_iff_of_inj hinj1 hyY₂ (hsd2.symm ▸ hdu'),
        updateTupleOpt_one, updateTupleOpt_one]
      have hdu1 : HasDom (Function.update u 1 (some (g 0))) {0, 1} :=
        fin4_cases (by simpa using (hdu 0).mpr (by decide)) (by simp)
          (by simpa using hdu 2) (by simpa using hdu 3)
      have hcomm : Function.update (Function.update u 1 (some (g 0))) 0 (some a₂) =
          Function.update (Function.update u 0 (some a₂)) 1 (some (g 0)) :=
        Function.update_comm (by decide) _ _ u
      rw [← hcomm]
      exact hswap2 a₁ a₂ _ hdu1 (by simp [Function.update_of_ne, hu0])
    rw [← hY₂_eq_Y₁, DomTeam.mem_teamGQ_iff, DomTeam.mem_teamGQ_iff, hfib]
    have hsd2 : Y₂.dom \ tupleFinset (![1] : Fin 1 → Fin 4) = {0} := by rw [hY₂dom]; decide
    rw [hsd2]; exact and_congr (iff_of_true hdu hdu') Iff.rfl
  have ht₁' : Function.update t₁ 0 (some (!(g₀ 0))) ∈ Y₁ :=
    (hswap1 (g₀ 0) (!(g₀ 0)) t₁ (hY₁dom ▸ Y₁.mem_dom t₁ ht₁) (ht₁0 0)).mp ht₁
  have hmem' : (fun _ : Fin 1 ↦ !(g₀ 0)) ∈ Y₁.fiberTuple ![0] (fun _ ↦ none) := by
    refine ⟨_, ht₁', funext fun v ↦ ?_, fun i ↦ by rw [Fin.eq_zero i]; simp⟩
    rw [hY₁dom, tupleFinset_one, Finset.sdiff_self]; simp
  have hneq := congrFun (hg₀_uniq _ hmem') 0
  cases h : g₀ 0 <;> simp [h] at hneq

end BranchingErrata

end

end Papers.arxiv_2404_17295
