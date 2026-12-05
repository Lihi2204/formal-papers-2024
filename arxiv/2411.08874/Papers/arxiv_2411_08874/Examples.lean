module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Aurojit Panda, Mooly Sagiv,
   Scott Shenker, "A Decidable Case of Query Determinacy: Project-Select Views",
   arXiv:2411.08874v1, https://arxiv.org/abs/2411.08874v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_08874.Decidability

/-!
# Concrete Examples and Non-Vacuity Witnesses (`arXiv:2411.08874`)

This module provides concrete, non-degenerate intended-domain witnesses confirming joint
satisfiability and sharpness of our definitions and main theorems:

* A two-relation, two-column-per-relation equijoin query over `ℤ` determined by a union of two
  selection-partitioned project-select views on `R₀` plus a view on `R₁` (exercising the
  disjunction `⋁_{j=1}^{n_i}` in Theorem 1).
* A companion non-determinacy example over `ℤ` where hiding the join column in `R₀`'s view breaks
  determinacy (both unrestricted and finite), verified via Theorem 1.
* Syntactic quantifier-free `PSDetProblem FirstOrder.Language.empty` instances (`eqDetProblemPos`
  and `eqDetProblemNeg`) exercising `detSentence`, `negDetMatrix`, `negDetSentence`, and
  `DeterminesInTheory ∅`.

## Main results

* `Papers.«arxiv-2411.08874».intJoin_determines`
* `Papers.«arxiv-2411.08874».intJoin_not_determines`
* `Papers.«arxiv-2411.08874».eqDetProblemPos_determinesInTheory`
* `Papers.«arxiv-2411.08874».eqDetProblemNeg_not_determinesInTheory`
-/

public section

namespace Papers.arxiv_2411_08874

open FirstOrder FirstOrder.Language

/-! ### Semantic two-relation equijoin examples over `ℤ` -/

/-- Schema with two binary relations `R₀(A, B)` and `R₁(C, D)`. -/
abbrev TwoBinCols : Fin 2 → Type := fun _ ↦ Fin 2

/-- View counts `n₀ = 2`, `n₁ = 1` for the positive equijoin witness. -/
def intJoinViewCounts : Fin 2 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1

/-- Project-select views for the positive equijoin witness over `ℤ`:
`V_{0,0} = π_{A,B} σ_{A > 0 ∧ B ≥ 0} R₀`, `V_{0,1} = π_{A,B} σ_{A > 0 ∧ B < 0} R₀`,
and `V_{1,0} = π_{C,D} σ_{⊤} R₁`. -/
def intJoinViews : (i : Fin 2) → Fin (intJoinViewCounts i) →
    ProjectSelectView TwoBinCols ℤ i
  | ⟨0, _⟩, ⟨0, _⟩ => { proj := Set.univ, pred := fun t ↦ 0 < t 0 ∧ 0 ≤ t 1 }
  | ⟨0, _⟩, ⟨1, _⟩ => { proj := Set.univ, pred := fun t ↦ 0 < t 0 ∧ t 1 < 0 }
  | ⟨1, _⟩, ⟨0, _⟩ => { proj := Set.univ, pred := fun _ ↦ True }

/-- Target equijoin query `Q = π_{R₀.A, R₁.D} σ_{A > 0 ∧ B = C} (R₀ × R₁)` over `ℤ`. -/
def intJoinQuery : PSJQuery TwoBinCols ℤ where
  proj := {⟨0, 0⟩, ⟨1, 1⟩}
  pred := fun t ↦ 0 < t 0 0 ∧ t 0 1 = t 1 0

/-- Positive witness: `intJoinViews` determines `intJoinQuery` over `ℤ` (both unrestricted and
finite), exercising a genuine 2-view disjunction on relation `R₀`. -/
theorem intJoin_determines : Determines intJoinViews intJoinQuery := by
  rw [determines_iff_forall_star]
  intro i
  rw [starCondition_iff]
  intro t ⟨hA, hBC⟩
  have hi : i = 0 ∨ i = 1 := by
    rcases i with ⟨n, hn⟩
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hi with rfl | rfl
  · by_cases hB : 0 ≤ t 0 1
    · refine ⟨⟨0, by decide⟩, ⟨hA, hB⟩, fun t' hphi ↦ ?_⟩
      obtain ⟨_, hproj⟩ := phi_iff.1 hphi
      have ht' : t' = t 0 := funext fun c ↦ hproj c trivial
      rw [psi_iff, ht', Function.update_eq_self]
      exact ⟨⟨hA, hBC⟩, rfl⟩
    · refine ⟨⟨1, by decide⟩, ⟨hA, lt_of_not_ge hB⟩, fun t' hphi ↦ ?_⟩
      obtain ⟨_, hproj⟩ := phi_iff.1 hphi
      have ht' : t' = t 0 := funext fun c ↦ hproj c trivial
      rw [psi_iff, ht', Function.update_eq_self]
      exact ⟨⟨hA, hBC⟩, rfl⟩
  · refine ⟨⟨0, by decide⟩, trivial, fun t' hphi ↦ ?_⟩
    obtain ⟨_, hproj⟩ := phi_iff.1 hphi
    have ht' : t' = t 1 := funext fun c ↦ hproj c trivial
    rw [psi_iff, ht', Function.update_eq_self]
    exact ⟨⟨hA, hBC⟩, rfl⟩

/-- View counts `n₀ = 1`, `n₁ = 1` for the negative equijoin witness. -/
def intHiddenJoinViewCounts : Fin 2 → ℕ := fun _ ↦ 1

/-- Project-select views where `V_{0,0} = π_{A} σ_{⊤} R₀` hides the join column `B`. -/
def intHiddenJoinViews : (i : Fin 2) → Fin (intHiddenJoinViewCounts i) →
    ProjectSelectView TwoBinCols ℤ i
  | ⟨0, _⟩, ⟨0, _⟩ => { proj := {0}, pred := fun _ ↦ True }
  | ⟨1, _⟩, ⟨0, _⟩ => { proj := Set.univ, pred := fun _ ↦ True }

/-- Negative witness: hiding join column `B` breaks both unrestricted and finite determinacy of
`intJoinQuery` over `ℤ`. -/
theorem intJoin_not_determines : ¬ Determines intHiddenJoinViews intJoinQuery := by
  rw [determines_iff_forall_star]
  intro hstar
  let t : JoinedTuple TwoBinCols ℤ := fun _ _ ↦ 1
  have ht_pred : intJoinQuery.pred t := ⟨by decide, rfl⟩
  obtain ⟨j, _, hall⟩ := (starCondition_iff.1 (hstar 0)) t ht_pred
  have hj0 : j = ⟨0, by decide⟩ :=
    Fin.ext (by change j.1 = 0; have := j.2; dsimp [intHiddenJoinViewCounts] at this; omega)
  subst hj0
  let t' : Tuple TwoBinCols ℤ 0 := fun c ↦ if c = 0 then 1 else 2
  have hphi : phi (intHiddenJoinViews 0 ⟨0, by decide⟩) (t 0) t' := by
    rw [phi_iff]
    refine ⟨trivial, fun c hc ↦ ?_⟩
    have hc0 : c = 0 := hc
    subst hc0
    rfl
  have hpsi := psi_iff.1 (hall t' hphi)
  have hbc : Function.update t 0 t' 0 1 = Function.update t 0 t' 1 0 := hpsi.1.2
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    t, t'] at hbc
  simp at hbc

/-- Finite determinacy also fails on `intHiddenJoinViews` / `intJoinQuery`. -/
theorem intJoin_not_finiteDetermines : ¬ FiniteDetermines intHiddenJoinViews intJoinQuery :=
  fun h ↦ intJoin_not_determines ((finiteDetermines_iff_determines _ _).1 h)

/-! ### Syntactic pure-equality `PSDetProblem FirstOrder.Language.empty` witnesses -/

/-- Helper: equality formula `v_a = v_b` in `FirstOrder.Language.empty.Formula ℕ`. -/
def emptyVarEq (a b : ℕ) : FirstOrder.Language.empty.Formula ℕ :=
  Term.equal (Term.var a) (Term.var b)

private theorem fin_two_cases {n : ℕ} (h0 : 0 < n) (h1 : 1 < n) (h2 : n ≤ 2) (i : Fin n) :
    i = ⟨0, h0⟩ ∨ i = ⟨1, h1⟩ := by
  rcases i with ⟨k, hk⟩
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Syntactic positive witness in `FirstOrder.Language.empty`:
`R₀(x₀, x₁)`, `R₁(y₀, y₁)`, views `V_{0,0} = π_{0,1} σ_⊤ R₀` and `V_{1,0} = π_{0,1} σ_⊤ R₁`,
and equijoin query `Q = π_{(0,0),(1,1)} σ_{x₁ = y₀} (R₀ × R₁)`. -/
def eqDetProblemPos : PSDetProblem FirstOrder.Language.empty where
  arities := [2, 2]
  views := [ [⟨[0, 1], ⊤⟩], [⟨[0, 1], ⊤⟩] ]
  query := ⟨[(0, 0), (1, 1)], emptyVarEq 1 2⟩
  wf := by
    rw [PSDetSpec.isWellFormed_iff]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro i hi v hv
      rcases fin_two_cases (by decide) (by decide) (by decide) i with rfl | rfl <;>
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.mem_singleton] at hv
          subst hv
          exact ⟨by decide, ⟨trivial, trivial⟩⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩

/-- `eqDetProblemPos` has quantifier-free selection predicates. -/
theorem eqDetProblemPos_isQF : eqDetProblemPos.IsQF := by
  rw [PSDetProblem.isQF_iff]
  refine ⟨(BoundedFormula.IsAtomic.equal _ _).isQF, fun i v hv ↦ ?_⟩
  rcases fin_two_cases (by decide) (by decide) (by decide) i with rfl | rfl <;>
    · simp only [PSDetProblem.viewsAt, eqDetProblemPos, List.getElem_cons_zero,
        List.getElem_cons_succ, List.mem_singleton] at hv
      subst hv
      exact BoundedFormula.IsQF.top

/-- Positive syntactic witness: `eqDetProblemPos` determines its query across all models of the
empty theory `∅` (and hence `(∅ : Language.empty.Theory) ⊨ᵇ eqDetProblemPos.detSentence`). -/
theorem eqDetProblemPos_determinesInTheory : eqDetProblemPos.DeterminesInTheory ∅ := by
  rw [PSDetProblem.determinesInTheory_iff]
  intro M
  rw [PSDetProblem.determinesInModel_iff, determines_iff_forall_star]
  intro i
  rw [starCondition_iff]
  intro t ht_pred
  rcases fin_two_cases (by decide) (by decide) (by decide) i with rfl | rfl
  · refine ⟨⟨0, by decide⟩, ?_, fun t' hphi ↦ ?_⟩
    · rw [PSDetProblem.toView_pred]
      exact realizeOnTuple_top _ _
    · obtain ⟨_, hproj⟩ := phi_iff.1 hphi
      have ht' : t' = t ⟨0, by decide⟩ := funext fun c ↦ by
        rcases fin_two_cases (by decide) (by decide) (by decide) c with rfl | rfl
        · exact hproj ⟨0, by decide⟩ (by
            rw [PSDetProblem.toView_proj, Set.mem_ofPred]
            simp [PSDetProblem.viewsAt, eqDetProblemPos])
        · exact hproj ⟨1, by decide⟩ (by
            rw [PSDetProblem.toView_proj, Set.mem_ofPred]
            simp [PSDetProblem.viewsAt, eqDetProblemPos])
      rw [psi_iff, ht', Function.update_eq_self]
      exact ⟨ht_pred, rfl⟩
  · refine ⟨⟨0, by decide⟩, ?_, fun t' hphi ↦ ?_⟩
    · rw [PSDetProblem.toView_pred]
      exact realizeOnTuple_top _ _
    · obtain ⟨_, hproj⟩ := phi_iff.1 hphi
      have ht' : t' = t ⟨1, by decide⟩ := funext fun c ↦ by
        rcases fin_two_cases (by decide) (by decide) (by decide) c with rfl | rfl
        · exact hproj ⟨0, by decide⟩ (by
            rw [PSDetProblem.toView_proj, Set.mem_ofPred]
            simp [PSDetProblem.viewsAt, eqDetProblemPos])
        · exact hproj ⟨1, by decide⟩ (by
            rw [PSDetProblem.toView_proj, Set.mem_ofPred]
            simp [PSDetProblem.viewsAt, eqDetProblemPos])
      rw [psi_iff, ht', Function.update_eq_self]
      exact ⟨ht_pred, rfl⟩

/-- Syntactic negative witness in `FirstOrder.Language.empty`: same equijoin query, but `V_{0,0}`
projects only column `0`, hiding the join column `1`. -/
def eqDetProblemNeg : PSDetProblem FirstOrder.Language.empty where
  arities := [2, 2]
  views := [ [⟨[0], ⊤⟩], [⟨[0, 1], ⊤⟩] ]
  query := ⟨[(0, 0), (1, 1)], emptyVarEq 1 2⟩
  wf := by
    rw [PSDetSpec.isWellFormed_iff]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro i hi v hv
      rcases fin_two_cases (by decide) (by decide) (by decide) i with rfl | rfl <;>
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.mem_singleton] at hv
          subst hv
          exact ⟨by decide, ⟨trivial, trivial⟩⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩

/-- `eqDetProblemNeg` has quantifier-free selection predicates. -/
theorem eqDetProblemNeg_isQF : eqDetProblemNeg.IsQF := by
  rw [PSDetProblem.isQF_iff]
  refine ⟨(BoundedFormula.IsAtomic.equal _ _).isQF, fun i v hv ↦ ?_⟩
  rcases fin_two_cases (by decide) (by decide) (by decide) i with rfl | rfl <;>
    · simp only [PSDetProblem.viewsAt, eqDetProblemNeg, List.getElem_cons_zero,
        List.getElem_cons_succ, List.mem_singleton] at hv
      subst hv
      exact BoundedFormula.IsQF.top

/-- Negative syntactic witness over the infinite model `ℤ`: `eqDetProblemNeg` does NOT determine
its query in `ℤ` (equipped with the empty-language structure). -/
theorem eqDetProblemNeg_not_determinesInModel_int :
    let _ : FirstOrder.Language.empty.Structure ℤ := FirstOrder.Language.emptyStructure
    ¬ eqDetProblemNeg.DeterminesInModel ℤ := by
  intro _ hdet
  have hstar := (determines_iff_forall_star _ _).1
    (eqDetProblemNeg.determinesInModel_iff.1 hdet)
  let r0 : Fin eqDetProblemNeg.arities.length := ⟨0, by decide⟩
  let r1 : Fin eqDetProblemNeg.arities.length := ⟨1, by decide⟩
  let t : JoinedTuple (fun r : Fin eqDetProblemNeg.arities.length ↦
      Fin eqDetProblemNeg.arities[r]) ℤ := fun _ _ ↦ (0 : ℤ)
  have ht_pred : (eqDetProblemNeg.toQuery ℤ).pred t := by
    rw [PSDetProblem.toQuery_pred]
    have ht_unflat : t = unflattenTuple eqDetProblemNeg.arities (fun _ ↦ (0 : ℤ)) := by
      funext r c
      rw [unflattenTuple_apply]
    have hflat0 : ∀ k : Fin eqDetProblemNeg.arities.sum,
        (0 : ℤ) = flattenTuple eqDetProblemNeg.arities t k := fun k ↦ by
      rw [ht_unflat, flattenTuple_unflattenTuple]
    rw [realizeOnTuple_iff_realize _ _ _ (fun _ ↦ (0 : ℤ)) hflat0]
    simp only [eqDetProblemNeg, emptyVarEq, Formula.realize_equal, Term.realize_var]
  obtain ⟨j, _, hall⟩ := (starCondition_iff.1 (hstar r0)) t ht_pred
  have hj0 : j = ⟨0, by decide⟩ :=
    Fin.ext (by change j.1 = 0; have hj := j.2; dsimp [PSDetProblem.viewCount,
      PSDetProblem.viewsAt, eqDetProblemNeg, r0] at hj; omega)
  subst hj0
  let t' : Tuple (fun r : Fin eqDetProblemNeg.arities.length ↦
      Fin eqDetProblemNeg.arities[r]) ℤ r0 := fun c ↦ if c.1 = 0 then (0 : ℤ) else (1 : ℤ)
  have hphi : phi (eqDetProblemNeg.toView ℤ r0 ⟨0, by decide⟩) (t r0) t' := by
    rw [phi_iff]
    refine ⟨?_, fun c hc ↦ ?_⟩
    · rw [PSDetProblem.toView_pred]
      exact realizeOnTuple_top _ _
    · rw [PSDetProblem.toView_proj, Set.mem_ofPred] at hc
      have hc0 : c.1 = 0 := by
        simpa [PSDetProblem.viewsAt, eqDetProblemNeg, r0] using hc
      simp only [t', t, hc0, ↓reduceIte]
  have hpsi := psi_iff.1 (hall t' hphi)
  have hpred' : realizeOnTuple eqDetProblemNeg.query.pred eqDetProblemNeg.query_pred_vars
      (flattenTuple eqDetProblemNeg.arities (Function.update t r0 t')) := by
    simpa only [PSDetProblem.toQuery_pred] using hpsi.1
  let v : ℕ → ℤ := fun k ↦ if hk : k < eqDetProblemNeg.arities.sum then
    flattenTuple eqDetProblemNeg.arities (Function.update t r0 t') ⟨k, hk⟩ else 0
  have hv : ∀ k : Fin eqDetProblemNeg.arities.sum,
      v k.1 = flattenTuple eqDetProblemNeg.arities (Function.update t r0 t') k := fun k ↦ by
    simp only [v, k.2, ↓reduceDIte, Fin.eta]
  rw [realizeOnTuple_iff_realize _ _ _ v hv] at hpred'
  simp only [eqDetProblemNeg, emptyVarEq, Formula.realize_equal, Term.realize_var] at hpred'
  have hv1 : v 1 = 1 := by
    let c1 : Fin eqDetProblemNeg.arities[r0] := ⟨1, by decide⟩
    have h1 := hv (colIndex eqDetProblemNeg.arities r0 c1)
    have hidx : (colIndex eqDetProblemNeg.arities r0 c1).1 = 1 := by
      rw [colIndex_val]; rfl
    rw [hidx] at h1
    rw [h1]
    have hflat := congrFun (congrFun (unflattenTuple_flattenTuple eqDetProblemNeg.arities
      (Function.update t r0 t')) r0) c1
    rw [unflattenTuple_apply] at hflat
    rw [hflat, Function.update_self]
    rfl
  have hv2 : v 2 = 0 := by
    let d0 : Fin eqDetProblemNeg.arities[r1] := ⟨0, by decide⟩
    have h2 := hv (colIndex eqDetProblemNeg.arities r1 d0)
    have hidx : (colIndex eqDetProblemNeg.arities r1 d0).1 = 2 := by
      rw [colIndex_val]; rfl
    rw [hidx] at h2
    rw [h2]
    have hflat := congrFun (congrFun (unflattenTuple_flattenTuple eqDetProblemNeg.arities
      (Function.update t r0 t')) r1) d0
    rw [unflattenTuple_apply] at hflat
    rw [hflat, Function.update_of_ne (by decide : r1 ≠ r0)]
  rw [hv1, hv2] at hpred'
  omega

/-- Negative syntactic witness over the empty theory `∅`: `eqDetProblemNeg` does NOT determine its
query over `∅` (and hence `¬ (∅ ⊨ᵇ eqDetProblemNeg.detSentence)`). -/
theorem eqDetProblemNeg_not_determinesInTheory : ¬ eqDetProblemNeg.DeterminesInTheory ∅ := by
  intro hdet
  let _ : FirstOrder.Language.empty.Structure ℤ := FirstOrder.Language.emptyStructure
  have _ : ℤ ⊨ (∅ : FirstOrder.Language.empty.Theory) :=
    (Theory.model_iff (∅ : FirstOrder.Language.empty.Theory)).2 fun _ h ↦ h.elim
  have hvalid : (∅ : FirstOrder.Language.empty.Theory) ⊨ᵇ eqDetProblemNeg.detSentence :=
    (eqDetProblemNeg.determinesInTheory_iff_models_detSentence ∅).1 hdet
  exact eqDetProblemNeg_not_determinesInModel_int
    (eqDetProblemNeg.determinesInModel_of_models_detSentence hvalid ℤ)

end Papers.arxiv_2411_08874
