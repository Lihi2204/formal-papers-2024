module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Szekeres, Kristóf Marussy, István
   Majzik, "A Lazy Abstraction Algorithm for Markov Decision Processes: Theory and Initial
   Evaluation", arXiv:2406.00824, https://arxiv.org/abs/2406.00824. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00824.PASG
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Soundness of Probabilistic Adaptive Simulation Graphs

This module proves the soundness theorems for finished well-labeled PASGs under standard
Lean axioms:

* **Lemma 2 (`thm:upper_soundness`, `main.tex:413-456`)**: the maximal reachability
  probability in a finished well-labeled PASG is at least as high as in `M`.
* **Lemma 3 (`thm:lower_soundness`, `main.tex:458-472`)**: the maximal reachability
  probability in a finished well-labeled PASG is at most as high as in `M`, via the
  assignment-labeled MDP `M'`.
* **Theorem 1 (`thm:bi_soundness`, `main.tex:311-313`, `474-477`)**: both the maximal
  and minimal reachability probabilities in a finished well-labeled PASG equal those in `M`.

## Main results

* `Papers.arxiv_2406_00824.PASG.upper_soundness`: Lemma 2 (`thm:upper_soundness`).
* `Papers.arxiv_2406_00824.PASG.lower_soundness`: Lemma 3 (`thm:lower_soundness`).
* `Papers.arxiv_2406_00824.PASG.bi_soundness_max`: maximal reachability equality.
* `Papers.arxiv_2406_00824.PASG.bi_soundness_min`: minimal reachability equality.
* `Papers.arxiv_2406_00824.PASG.bi_soundness`: Theorem 1 (`thm:bi_soundness`, both max
  and min reachability probabilities).
-/

open scoped ENNReal

namespace Papers.arxiv_2406_00824

public section

namespace PASG

variable {V : Type*} {R : V → Type*} {BExpr : Type*} {Expr : V → Type*} {Cmd : Type*}
variable {Abs : Type*} [PartialOrder Abs] [BoundedOrder Abs]
variable {M : SymbolicMDP V R BExpr Expr Cmd}
variable {D : AbstractDomain (SymbolicMDP.Val V R) Abs}
variable {N : Type*}

private theorem tsum_mul_eq_tsum_support_of_edgeEquiv {c : Cmd} {d : PMF N}
    (f : { a // a ∈ (M.cmdDist c).support } ≃ { m // m ∈ d.support })
    (hf : ∀ a, d (f a).1 = M.cmdDist c a.1) (g : N → ℝ≥0∞) :
    (∑' m : N, d m * g m) =
      ∑' a : { a // a ∈ (M.cmdDist c).support }, M.cmdDist c a.1 * g (f a).1 := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun x => (f x.1).1) ?_ ?_ ?_
  · intro x y hxy
    exact Subtype.ext (f.injective (Subtype.ext hxy))
  · intro m hm
    have hdm : d m ≠ 0 := fun h0 => hm (by simp [h0])
    have hm_supp : m ∈ d.support := (PMF.mem_support_iff _ _).mpr hdm
    let a := f.symm ⟨m, hm_supp⟩
    have hfa : (f a).1 = m := by simp [a]
    have ha_ne : M.cmdDist c a.1 * g (f a).1 ≠ 0 := by
      have heq : M.cmdDist c a.1 * g (f a).1 = d m * g m := by
        rw [← hf a, hfa]
      rwa [heq]
    exact ⟨⟨a, ha_ne⟩, hfa⟩
  · intro x
    rw [hf x.1]

private theorem tsum_cmdDist_mul_eq_tsum_support {c : Cmd}
    (h : SymbolicMDP.Assignment V Expr → ℝ≥0∞) :
    (∑' a : SymbolicMDP.Assignment V Expr, M.cmdDist c a * h a) =
      ∑' a : { a // a ∈ (M.cmdDist c).support }, M.cmdDist c a.1 * h a.1 := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun x => x.1.1) ?_ ?_ ?_
  · intro x y hxy
    exact Subtype.ext (Subtype.ext hxy)
  · intro a ha
    have hda : M.cmdDist c a ≠ 0 := fun h0 => ha (by simp [h0])
    have ha_supp : a ∈ (M.cmdDist c).support := (PMF.mem_support_iff _ _).mpr hda
    exact ⟨⟨⟨a, ha_supp⟩, ha⟩, rfl⟩
  · intro _
    rfl

/-- Upper monotonicity for summing over a PASG transition distribution `d` via a B2
assignment-to-node bijection `f : Supp(d_c) ≃ Supp(d)`. -/
theorem tsum_mul_le_of_edgeEquiv {c : Cmd} {d : PMF N}
    (f : { a // a ∈ (M.cmdDist c).support } ≃ { m // m ∈ d.support })
    (hf : ∀ a, d (f a).1 = M.cmdDist c a.1) (g : N → ℝ≥0∞)
    (h : SymbolicMDP.Assignment V Expr → ℝ≥0∞)
    (hle : ∀ a : { a // a ∈ (M.cmdDist c).support }, g (f a).1 ≤ h a.1) :
    (∑' m : N, d m * g m) ≤ ∑' a : SymbolicMDP.Assignment V Expr, M.cmdDist c a * h a := by
  rw [tsum_mul_eq_tsum_support_of_edgeEquiv f hf g, tsum_cmdDist_mul_eq_tsum_support h]
  exact tsum_le_tsum fun a => mul_le_mul' le_rfl (hle a)

/-- Lower monotonicity for summing over a PASG transition distribution `d` via a B2
assignment-to-node bijection `f : Supp(d_c) ≃ Supp(d)`. -/
theorem le_tsum_mul_of_edgeEquiv {c : Cmd} {d : PMF N}
    (f : { a // a ∈ (M.cmdDist c).support } ≃ { m // m ∈ d.support })
    (hf : ∀ a, d (f a).1 = M.cmdDist c a.1) (g : N → ℝ≥0∞)
    (h : SymbolicMDP.Assignment V Expr → ℝ≥0∞)
    (hle : ∀ a : { a // a ∈ (M.cmdDist c).support }, h a.1 ≤ g (f a).1) :
    (∑' a : SymbolicMDP.Assignment V Expr, M.cmdDist c a * h a) ≤ ∑' m : N, d m * g m := by
  rw [tsum_mul_eq_tsum_support_of_edgeEquiv f hf g, tsum_cmdDist_mul_eq_tsum_support h]
  exact tsum_le_tsum fun a => mul_le_mul' le_rfl (hle a)

/-- Choose a canonical B2 bijection `Supp(d_c) ≃ Supp(d)` for a given transition edge
`(n, c, d) ∈ P.transEdges`. -/
private noncomputable def edgeEquiv (P : PASG M D N) (hwl : P.WellLabeled)
    {n : N} {c : Cmd} {d : PMF N} (he : (n, c, d) ∈ P.transEdges) :
    { a // a ∈ (M.cmdDist c).support } ≃ { m // m ∈ d.support } :=
  ((P.edgeConsistent_iff n c d).mp (hwl.b2 he)).choose

private theorem edgeEquiv_spec (P : PASG M D N) (hwl : P.WellLabeled)
    {n : N} {c : Cmd} {d : PMF N} (he : (n, c, d) ∈ P.transEdges)
    (a : { a // a ∈ (M.cmdDist c).support }) :
    d (edgeEquiv P hwl he a).1 = M.cmdDist c a.1 ∧
      (edgeEquiv P hwl he a).1 ∈ P.nodes ∧
      P.concreteLabel (edgeEquiv P hwl he a).1 = M.evalAssign a.1 (P.concreteLabel n) ∧
      D.evalAssignAbs M a.1 (P.abstractLabel n) ≤ P.abstractLabel (edgeEquiv P hwl he a).1 :=
  ((P.edgeConsistent_iff n c d).mp (hwl.b2 he)).choose_spec a

/-- Concretization of a PASG history (`main.tex:426`), mapping each non-cover step through
the unique inverse assignment from `edgeEquiv`. -/
private noncomputable def concretizeSteps (P : PASG M D N) (hwl : P.WellLabeled) :
    N → History (SymbolicMDP.Val V R) Cmd → List (PASGAction Cmd × N) →
      Option (History (SymbolicMDP.Val V R) Cmd)
  | _, acc, [] => some acc
  | cur, acc, (PASGAction.cover, n') :: rest => by
    classical
    exact if (cur, n') ∈ P.coverEdges then concretizeSteps P hwl n' acc rest else none
  | cur, acc, (PASGAction.cmd c, m) :: rest => by
    classical
    exact if hnc : ¬ P.IsCovered cur then
      if he : ∃ d : PMF N, (cur, c, d) ∈ P.transEdges then
        if hm : m ∈ he.choose.support then
          let a := ((edgeEquiv P hwl he.choose_spec).symm ⟨m, hm⟩).1
          concretizeSteps P hwl m (acc.snoc c (M.evalAssign a acc.last)) rest
        else none
      else none
    else none

private noncomputable def concretize (P : PASG M D N) (hwl : P.WellLabeled)
    (h : History N (PASGAction Cmd)) : Option (History (SymbolicMDP.Val V R) Cmd) :=
  concretizeSteps P hwl h.head (History.init M.initVal) h.steps

private theorem concretizeSteps_append (P : PASG M D N) (hwl : P.WellLabeled) :
    ∀ (cur : N) (acc : History (SymbolicMDP.Val V R) Cmd)
      (xs ys : List (PASGAction Cmd × N)) (acc₁ : History (SymbolicMDP.Val V R) Cmd),
      concretizeSteps P hwl cur acc xs = some acc₁ →
      concretizeSteps P hwl cur acc (xs ++ ys) =
        concretizeSteps P hwl ((History.mk cur xs).last) acc₁ ys
  | cur, acc, [], ys, acc₁, hEq => by
    simp only [concretizeSteps, Option.some.injEq] at hEq
    subst hEq
    simp
  | cur, acc, (PASGAction.cover, n') :: xs, ys, acc₁, hEq => by
    classical
    simp only [List.cons_append]
    rw [concretizeSteps] at hEq
    conv_lhs => rw [concretizeSteps]
    by_cases hcov : (cur, n') ∈ P.coverEdges
    · simp only [hcov, ↓reduceIte] at hEq ⊢
      rw [History.last_mk_cons]
      exact concretizeSteps_append P hwl n' acc xs ys acc₁ hEq
    · simp [hcov] at hEq
  | cur, acc, (PASGAction.cmd c, m) :: xs, ys, acc₁, hEq => by
    classical
    simp only [List.cons_append]
    rw [concretizeSteps] at hEq
    conv_lhs => rw [concretizeSteps]
    by_cases hnc : ¬ P.IsCovered cur
    · rw [dite_eq_left_of_eq_true (eq_true hnc)] at hEq ⊢
      by_cases he : ∃ d : PMF N, (cur, c, d) ∈ P.transEdges
      · rw [dite_eq_left_of_eq_true (eq_true he)] at hEq ⊢
        by_cases hm : m ∈ he.choose.support
        · rw [dite_eq_left_of_eq_true (eq_true hm)] at hEq ⊢
          rw [History.last_mk_cons]
          exact concretizeSteps_append P hwl m
            (acc.snoc c (M.evalAssign ((edgeEquiv P hwl he.choose_spec).symm ⟨m, hm⟩).1 acc.last))
            xs ys acc₁ hEq
        · rw [dite_eq_right_of_eq_false (eq_false hm)] at hEq
          cases hEq
      · rw [dite_eq_right_of_eq_false (eq_false he)] at hEq
        cases hEq
    · rw [dite_eq_right_of_eq_false (eq_false hnc)] at hEq
      cases hEq

private theorem concretize_snoc_cover {P : PASG M D N} (hwl : P.WellLabeled)
    {h : History N (PASGAction Cmd)} {τ : History (SymbolicMDP.Val V R) Cmd} {n' : N}
    (hc : concretize P hwl h = some τ) (hcov : (h.last, n') ∈ P.coverEdges) :
    concretize P hwl (h.snoc PASGAction.cover n') = some τ := by
  classical
  unfold concretize
  rw [History.head_snoc, History.steps_snoc,
    concretizeSteps_append P hwl h.head (History.init M.initVal) h.steps
      [(PASGAction.cover, n')] τ hc]
  simp [concretizeSteps, hcov]

private theorem concretize_snoc_cmd {P : PASG M D N} (hwl : P.WellLabeled)
    {h : History N (PASGAction Cmd)} {τ : History (SymbolicMDP.Val V R) Cmd}
    {c : Cmd} {d : PMF N} (hc : concretize P hwl h = some τ)
    (hnc : ¬ P.IsCovered h.last) (he : (h.last, c, d) ∈ P.transEdges)
    (a : { a // a ∈ (M.cmdDist c).support }) :
    concretize P hwl (h.snoc (PASGAction.cmd c) (edgeEquiv P hwl he a).1) =
      some (τ.snoc c (M.evalAssign a.1 τ.last)) := by
  classical
  unfold concretize
  rw [History.head_snoc, History.steps_snoc,
    concretizeSteps_append P hwl h.head (History.init M.initVal) h.steps
      [(PASGAction.cmd c, (edgeEquiv P hwl he a).1)] τ hc]
  unfold concretizeSteps
  have hex : ∃ d' : PMF N, (h.last, c, d') ∈ P.transEdges := ⟨d, he⟩
  have hdeq : hex.choose = d := hwl.trans_functional hex.choose_spec he
  have hm : (edgeEquiv P hwl he a).1 ∈ hex.choose.support := by
    rw [hdeq]; exact (edgeEquiv P hwl he a).2
  rw [dite_eq_left_of_eq_true (eq_true hnc), dite_eq_left_of_eq_true (eq_true hex),
    dite_eq_left_of_eq_true (eq_true hm)]
  unfold concretizeSteps
  have hequiv_eq : ((edgeEquiv P hwl hex.choose_spec).symm ⟨(edgeEquiv P hwl he a).1, hm⟩).1 =
      a.1 := by
    subst hdeq
    simp
  dsimp only
  rw [hequiv_eq]

/-- Strategy `σ̂` on `P.toMDP` simulating a concrete strategy `σ` of `M.toMDP`
(`main.tex:418-434`). -/
private noncomputable def simConcreteStrategy (P : PASG M D N) (hwl : P.WellLabeled)
    (σ : M.toMDP.Strategy) : P.toMDP.Strategy := by
  classical
  refine ⟨fun h =>
    if hcov : P.IsCovered h.last then some PASGAction.cover
    else match concretize P hwl h with
      | some τ =>
        match σ.choose τ with
        | some c =>
          if hen : P.toMDP.Enabled h.last (PASGAction.cmd c) then some (PASGAction.cmd c)
          else if hex : ∃ act, P.toMDP.Enabled h.last act then some hex.choose else none
        | none => if hex : ∃ act, P.toMDP.Enabled h.last act then some hex.choose else none
      | none => if hex : ∃ act, P.toMDP.Enabled h.last act then some hex.choose else none, ?_, ?_⟩
  · intro h act hact
    by_cases hcov : P.IsCovered h.last
    · rw [dite_eq_left_of_eq_true (eq_true hcov)] at hact
      cases hact
      exact (P.toMDP_enabled_cover_iff hwl h.last).mpr hcov
    · rw [dite_eq_right_of_eq_false (eq_false hcov)] at hact
      cases hcon : concretize P hwl h with
      | none =>
        simp only [hcon] at hact
        by_cases hex : ∃ a, P.toMDP.Enabled h.last a
        · rw [dite_eq_left_of_eq_true (eq_true hex)] at hact
          cases hact
          exact hex.choose_spec
        · rw [dite_eq_right_of_eq_false (eq_false hex)] at hact
          cases hact
      | some τ =>
        simp only [hcon] at hact
        cases hch : σ.choose τ with
        | none =>
          simp only [hch] at hact
          by_cases hex : ∃ a, P.toMDP.Enabled h.last a
          · rw [dite_eq_left_of_eq_true (eq_true hex)] at hact
            cases hact
            exact hex.choose_spec
          · rw [dite_eq_right_of_eq_false (eq_false hex)] at hact
            cases hact
        | some c =>
          simp only [hch] at hact
          by_cases hen : P.toMDP.Enabled h.last (PASGAction.cmd c)
          · rw [dite_eq_left_of_eq_true (eq_true hen)] at hact
            cases hact
            exact hen
          · rw [dite_eq_right_of_eq_false (eq_false hen)] at hact
            by_cases hex : ∃ a, P.toMDP.Enabled h.last a
            · rw [dite_eq_left_of_eq_true (eq_true hex)] at hact
              cases hact
              exact hex.choose_spec
            · rw [dite_eq_right_of_eq_false (eq_false hex)] at hact
              cases hact
  · intro h hex
    by_cases hcov : P.IsCovered h.last
    · rw [dite_eq_left_of_eq_true (eq_true hcov)]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false hcov)]
      cases hcon : concretize P hwl h with
      | none => dsimp only; rw [dite_eq_left_of_eq_true (eq_true hex)]; rfl
      | some τ =>
        dsimp only
        cases hch : σ.choose τ with
        | none => dsimp only; rw [dite_eq_left_of_eq_true (eq_true hex)]; rfl
        | some c =>
          dsimp only
          by_cases hen : P.toMDP.Enabled h.last (PASGAction.cmd c)
          · rw [dite_eq_left_of_eq_true (eq_true hen)]; rfl
          · rw [dite_eq_right_of_eq_false (eq_false hen),
              dite_eq_left_of_eq_true (eq_true hex)]; rfl

private theorem simConcreteStrategy_choose_of_not_covered {P : PASG M D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) (σ : M.toMDP.Strategy) {h : History N (PASGAction Cmd)}
    {τ : History (SymbolicMDP.Val V R) Cmd} (hmem : h.last ∈ P.nodes)
    (hnc : ¬ P.IsCovered h.last) (hcon : concretize P hwl h = some τ)
    (habs : τ.last ∈ D.gamma (P.abstractLabel h.last)) :
    (simConcreteStrategy P hwl σ).choose h = (σ.choose τ).map PASGAction.cmd := by
  classical
  unfold simConcreteStrategy
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hnc), hcon]
  dsimp only
  cases hch : σ.choose τ with
  | none =>
    simp only [Option.map_none]
    have hno : ¬ ∃ act, P.toMDP.Enabled h.last act := by
      rintro ⟨act, hact⟩
      cases act with
      | cover => exact hnc ((P.toMDP_enabled_cover_iff hwl h.last).mp hact)
      | cmd c =>
        rcases ((P.toMDP_enabled_cmd_iff hwl h.last c).mp hact).2 with ⟨d, he⟩
        have hc_n : M.CmdEnabled (P.concreteLabel h.last) c := hwl.b1 he
        have hc_s : M.CmdEnabled τ.last c :=
          (P.cmdEnabled_iff_of_mem_gamma hwl hmem habs c).mpr hc_n
        have hsome := σ.isSome_of_exists_enabled τ ⟨c, (M.toMDP_enabled_iff _ _).mpr hc_s⟩
        simp [hch] at hsome
    rw [dite_eq_right_of_eq_false (eq_false hno)]
  | some c =>
    simp only [Option.map_some]
    have hc_s : M.CmdEnabled τ.last c :=
      (M.toMDP_enabled_iff _ _).mp (σ.enabled_of_choose τ c hch)
    have hc_n : M.CmdEnabled (P.concreteLabel h.last) c :=
      (P.cmdEnabled_iff_of_mem_gamma hwl hmem habs c).mp hc_s
    obtain ⟨d, hed⟩ := (P.finished_iff.mp hfin) h.last hmem hnc c hc_n
    have hen : P.toMDP.Enabled h.last (PASGAction.cmd c) :=
      (P.toMDP_enabled_cmd_iff hwl h.last c).mpr ⟨hnc, d, hed⟩
    rw [dite_eq_left_of_eq_true (eq_true hen)]

private theorem mem_targetNodes_iff_of_mem_gamma {P : PASG M D N} (hwl : P.WellLabeled)
    {φ : BExpr} (hφ : ∃ c : Cmd, M.cmdGuard c = φ) {n : N} (hn : n ∈ P.nodes)
    {s : SymbolicMDP.Val V R} (hs : s ∈ D.gamma (P.abstractLabel n)) :
    n ∈ P.targetNodes φ ↔ s ∈ M.targetStates φ := by
  have heq := P.evalBExpr_eq_of_mem_gamma_of_cmd hwl hn hs hφ
  rw [P.mem_targetNodes_iff, M.mem_targetStates_iff, heq]
  simp [hn]

private theorem reachProbWithin_le_simConcrete {P : PASG M D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) {φ : BExpr} (hφ : ∃ c : Cmd, M.cmdGuard c = φ)
    (σ : M.toMDP.Strategy) :
    ∀ (k : ℕ) (h : History N (PASGAction Cmd)) (τ : History (SymbolicMDP.Val V R) Cmd),
      h.last ∈ P.nodes →
      concretize P hwl h = some τ →
      τ.last ∈ D.gamma (P.abstractLabel h.last) →
      M.toMDP.reachProbWithin (M.targetStates φ) σ k τ ≤
        P.toMDP.reachProbWithin (P.targetNodes φ) (simConcreteStrategy P hwl σ) (2 * k) h
  | 0, h, τ, hmem, _, habs => by
    have hiff := mem_targetNodes_iff_of_mem_gamma hwl hφ hmem habs
    by_cases ht : τ.last ∈ M.targetStates φ
    · rw [MDP.reachProbWithin_of_mem _ 0 ht, MDP.reachProbWithin_of_mem _ 0 (hiff.mpr ht)]
    · rw [MDP.reachProbWithin_zero_of_not_mem _ ht]; exact zero_le
  | k + 1, h, τ, hmem, hcon, habs => by
    classical
    have hiff := mem_targetNodes_iff_of_mem_gamma hwl hφ hmem habs
    by_cases ht : τ.last ∈ M.targetStates φ
    · rw [MDP.reachProbWithin_of_mem _ (k + 1) ht,
        MDP.reachProbWithin_of_mem _ (2 * (k + 1)) (hiff.mpr ht)]
    · have hstep_nc : ∀ (h' : History N (PASGAction Cmd)),
          h'.last ∈ P.nodes →
          ¬ P.IsCovered h'.last →
          concretize P hwl h' = some τ →
          τ.last ∈ D.gamma (P.abstractLabel h'.last) →
          M.toMDP.reachProbWithin (M.targetStates φ) σ (k + 1) τ ≤
            P.toMDP.reachProbWithin (P.targetNodes φ) (simConcreteStrategy P hwl σ)
              (2 * k + 1) h' := by
        intro h' hmem' hnc' hcon' habs'
        have hiff' := mem_targetNodes_iff_of_mem_gamma hwl hφ hmem' habs'
        have ht' : h'.last ∉ P.targetNodes φ := fun hm => ht (hiff'.mp hm)
        rw [MDP.reachProbWithin_succ_of_not_mem _ _ ht,
          MDP.reachProbWithin_succ_of_not_mem _ _ ht',
          simConcreteStrategy_choose_of_not_covered hwl hfin σ hmem' hnc' hcon' habs']
        cases hch : σ.choose τ with
        | none => exact le_rfl
        | some c =>
          simp only [Option.map_some]
          have hc_s : M.CmdEnabled τ.last c :=
            (M.toMDP_enabled_iff _ _).mp (σ.enabled_of_choose τ c hch)
          have hc_n : M.CmdEnabled (P.concreteLabel h'.last) c :=
            (P.cmdEnabled_iff_of_mem_gamma hwl hmem' habs' c).mp hc_s
          obtain ⟨d, hed⟩ := (P.finished_iff.mp hfin) h'.last hmem' hnc' c hc_n
          simp_rw [P.toMDP_trans_cmd_of_mem hwl hnc' hed]
          rw [M.tsum_toMDP_trans_mul hc_s]
          refine le_tsum_mul_of_edgeEquiv (edgeEquiv P hwl hed)
            (fun a => (edgeEquiv_spec P hwl hed a).1) _ _ fun a => ?_
          have hspec := edgeEquiv_spec P hwl hed a
          have hmem_m : (h'.snoc (PASGAction.cmd c) (edgeEquiv P hwl hed a).1).last ∈
              P.nodes := by simpa using hspec.2.1
          have hcon_m := concretize_snoc_cmd hwl hcon' hnc' hed a
          have habs_m : (τ.snoc c (M.evalAssign a.1 τ.last)).last ∈
              D.gamma (P.abstractLabel (h'.snoc (PASGAction.cmd c)
                (edgeEquiv P hwl hed a).1).last) := by
            simpa using D.mem_gamma_of_le hspec.2.2.2 (D.mem_gamma_evalAssignAbs M habs')
          exact reachProbWithin_le_simConcrete hwl hfin hφ σ k _ _ hmem_m hcon_m habs_m
      by_cases hcov : P.IsCovered h.last
      · rcases (P.isCovered_iff h.last).mp hcov with ⟨n', hn'⟩
        have ht_h : h.last ∉ P.targetNodes φ := fun hm => ht (hiff.mp hm)
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2, MDP.reachProbWithin_succ_of_not_mem _ _ ht_h]
        have hch_cov : (simConcreteStrategy P hwl σ).choose h = some PASGAction.cover := by
          unfold simConcreteStrategy
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hcov)]
        rw [hch_cov]
        dsimp only
        simp_rw [P.toMDP_trans_cover_of_mem hwl hn']
        have hsum_pure :
            (∑' m : N, PMF.pure n' m * P.toMDP.reachProbWithin (P.targetNodes φ)
              (simConcreteStrategy P hwl σ) (2 * k + 1) (h.snoc PASGAction.cover m)) =
            P.toMDP.reachProbWithin (P.targetNodes φ) (simConcreteStrategy P hwl σ)
              (2 * k + 1) (h.snoc PASGAction.cover n') := by
          have hite : ∀ m : N,
              PMF.pure n' m * P.toMDP.reachProbWithin (P.targetNodes φ)
                (simConcreteStrategy P hwl σ) (2 * k + 1) (h.snoc PASGAction.cover m) =
              if m = n' then P.toMDP.reachProbWithin (P.targetNodes φ)
                (simConcreteStrategy P hwl σ) (2 * k + 1) (h.snoc PASGAction.cover n') else 0 := by
            intro m
            by_cases hm : m = n'
            · subst hm; simp
            · simp [PMF.pure_apply_of_ne _ _ hm, hm]
          simp_rw [hite, tsum_ite_eq]
        rw [hsum_pure]
        exact hstep_nc (h.snoc PASGAction.cover n')
          (by simpa using (hwl.cover_mem hn').2)
          (by simpa using hwl.c3 hn')
          (concretize_snoc_cover hwl hcon hn')
          (by simpa using D.mem_gamma_of_le (hwl.c2 hn') habs)
      · refine le_trans (hstep_nc h hmem hcov hcon habs) ?_
        exact P.toMDP.reachProbWithin_mono _ _ (by omega) h

private theorem simConcrete_reachProbWithin_le {P : PASG M D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) {φ : BExpr} (hφ : ∃ c : Cmd, M.cmdGuard c = φ)
    (σ : M.toMDP.Strategy) :
    ∀ (k : ℕ) (h : History N (PASGAction Cmd)) (τ : History (SymbolicMDP.Val V R) Cmd),
      h.last ∈ P.nodes →
      concretize P hwl h = some τ →
      τ.last ∈ D.gamma (P.abstractLabel h.last) →
      P.toMDP.reachProbWithin (P.targetNodes φ) (simConcreteStrategy P hwl σ) k h ≤
        M.toMDP.reachProbWithin (M.targetStates φ) σ k τ
  | 0, h, τ, hmem, _, habs => by
    have hiff := mem_targetNodes_iff_of_mem_gamma hwl hφ hmem habs
    by_cases ht : τ.last ∈ M.targetStates φ
    · rw [MDP.reachProbWithin_of_mem _ 0 ht, MDP.reachProbWithin_of_mem _ 0 (hiff.mpr ht)]
    · rw [MDP.reachProbWithin_zero_of_not_mem _ (fun hm => ht (hiff.mp hm)),
        MDP.reachProbWithin_zero_of_not_mem _ ht]
  | k + 1, h, τ, hmem, hcon, habs => by
    classical
    have hiff := mem_targetNodes_iff_of_mem_gamma hwl hφ hmem habs
    by_cases ht : τ.last ∈ M.targetStates φ
    · rw [MDP.reachProbWithin_of_mem _ (k + 1) ht,
        MDP.reachProbWithin_of_mem _ (k + 1) (hiff.mpr ht)]
    · have ht_h : h.last ∉ P.targetNodes φ := fun hm => ht (hiff.mp hm)
      by_cases hcov : P.IsCovered h.last
      · rcases (P.isCovered_iff h.last).mp hcov with ⟨n', hn'⟩
        rw [MDP.reachProbWithin_succ_of_not_mem _ _ ht_h]
        have hch_cov : (simConcreteStrategy P hwl σ).choose h = some PASGAction.cover := by
          unfold simConcreteStrategy
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hcov)]
        rw [hch_cov]
        dsimp only
        simp_rw [P.toMDP_trans_cover_of_mem hwl hn']
        have hsum_pure :
            (∑' m : N, PMF.pure n' m * P.toMDP.reachProbWithin (P.targetNodes φ)
              (simConcreteStrategy P hwl σ) k (h.snoc PASGAction.cover m)) =
            P.toMDP.reachProbWithin (P.targetNodes φ) (simConcreteStrategy P hwl σ) k
              (h.snoc PASGAction.cover n') := by
          have hite : ∀ m : N,
              PMF.pure n' m * P.toMDP.reachProbWithin (P.targetNodes φ)
                (simConcreteStrategy P hwl σ) k (h.snoc PASGAction.cover m) =
              if m = n' then P.toMDP.reachProbWithin (P.targetNodes φ)
                (simConcreteStrategy P hwl σ) k (h.snoc PASGAction.cover n') else 0 := by
            intro m
            by_cases hm : m = n'
            · subst hm; simp
            · simp [PMF.pure_apply_of_ne _ _ hm, hm]
          simp_rw [hite, tsum_ite_eq]
        rw [hsum_pure]
        refine le_trans (simConcrete_reachProbWithin_le hwl hfin hφ σ k
          (h.snoc PASGAction.cover n') τ
          (by simpa using (hwl.cover_mem hn').2)
          (concretize_snoc_cover hwl hcon hn')
          (by simpa using D.mem_gamma_of_le (hwl.c2 hn') habs)) ?_
        exact M.toMDP.reachProbWithin_mono _ _ (Nat.le_succ k) τ
      · rw [MDP.reachProbWithin_succ_of_not_mem _ _ ht_h,
          MDP.reachProbWithin_succ_of_not_mem _ _ ht,
          simConcreteStrategy_choose_of_not_covered hwl hfin σ hmem hcov hcon habs]
        cases hch : σ.choose τ with
        | none => exact le_rfl
        | some c =>
          simp only [Option.map_some]
          have hc_s : M.CmdEnabled τ.last c :=
            (M.toMDP_enabled_iff _ _).mp (σ.enabled_of_choose τ c hch)
          have hc_n : M.CmdEnabled (P.concreteLabel h.last) c :=
            (P.cmdEnabled_iff_of_mem_gamma hwl hmem habs c).mp hc_s
          obtain ⟨d, hed⟩ := (P.finished_iff.mp hfin) h.last hmem hcov c hc_n
          simp_rw [P.toMDP_trans_cmd_of_mem hwl hcov hed]
          rw [M.tsum_toMDP_trans_mul hc_s]
          refine tsum_mul_le_of_edgeEquiv (edgeEquiv P hwl hed)
            (fun a => (edgeEquiv_spec P hwl hed a).1) _ _ fun a => ?_
          have hspec := edgeEquiv_spec P hwl hed a
          have hmem_m : (h.snoc (PASGAction.cmd c) (edgeEquiv P hwl hed a).1).last ∈
              P.nodes := by simpa using hspec.2.1
          have hcon_m := concretize_snoc_cmd hwl hcon hcov hed a
          have habs_m : (τ.snoc c (M.evalAssign a.1 τ.last)).last ∈
              D.gamma (P.abstractLabel (h.snoc (PASGAction.cmd c)
                (edgeEquiv P hwl hed a).1).last) := by
            simpa using D.mem_gamma_of_le hspec.2.2.2 (D.mem_gamma_evalAssignAbs M habs)
          exact simConcrete_reachProbWithin_le hwl hfin hφ σ k _ _ hmem_m hcon_m habs_m

/-- Exact strategy simulation: for any concrete strategy `σ` of `M`, the simulating PASG
strategy achieves the exact same reachability probability. -/
private theorem simConcreteStrategy_reachProb_eq {P : PASG M D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) {φ : BExpr} (hφ : ∃ c : Cmd, M.cmdGuard c = φ)
    (σ : M.toMDP.Strategy) :
    P.toMDP.reachProb (P.targetNodes φ) (simConcreteStrategy P hwl σ) =
      M.toMDP.reachProb (M.targetStates φ) σ := by
  have hcon0 : concretize P hwl (History.init P.init) = some (History.init M.initVal) := rfl
  have habs0 : (History.init (Act := Cmd) M.initVal).last ∈
      D.gamma (P.abstractLabel (History.init (Act := PASGAction Cmd) P.init).last) := by
    simpa [hwl.init_concrete] using hwl.a1 P.init hwl.init_mem
  have hmem0 : (History.init (Act := PASGAction Cmd) P.init).last ∈ P.nodes := by
    simpa using hwl.init_mem
  apply le_antisymm
  · rw [MDP.reachProb_le_iff]
    intro k
    rw [P.toMDP_init]
    refine le_trans (simConcrete_reachProbWithin_le hwl hfin hφ σ k
      (History.init P.init) (History.init M.initVal) hmem0 hcon0 habs0) ?_
    simpa [SymbolicMDP.toMDP_init] using M.toMDP.le_reachProb (M.targetStates φ) σ k
  · rw [MDP.reachProb_le_iff]
    intro k
    rw [M.toMDP_init]
    refine le_trans (reachProbWithin_le_simConcrete hwl hfin hφ σ k
      (History.init P.init) (History.init M.initVal) hmem0 hcon0 habs0) ?_
    simpa [P.toMDP_init] using
      P.toMDP.le_reachProb (P.targetNodes φ) (simConcreteStrategy P hwl σ) (2 * k)

private noncomputable def resolveHistory (P : PASG M D N) (h : History N (PASGAction Cmd)) :
    History N (PASGAction Cmd) := by
  classical
  exact if P.IsCovered h.last then h.snoc PASGAction.cover (P.resolveCover h.last) else h

private theorem resolveHistory_last {P : PASG M D N} (h : History N (PASGAction Cmd)) :
    (P.resolveHistory h).last = P.resolveCover h.last := by
  classical
  unfold resolveHistory
  by_cases hcov : P.IsCovered h.last
  · simp [hcov]
  · simp [hcov, P.resolveCover_of_not_covered hcov]

/-- Abstraction of an assignment-labeled history of `M'` into a PASG history
(`main.tex:470`). -/
private noncomputable def abstractSteps (P : PASG M D N) (hwl : P.WellLabeled) :
    History N (PASGAction Cmd) → List (Cmd × SymbolicMDP.AssignState V R Expr) →
      Option (History N (PASGAction Cmd))
  | acc, [] => some acc
  | acc, (c, (_, oa)) :: rest => by
    classical
    exact match oa with
      | none => none
      | some a =>
        let acc₁ := P.resolveHistory acc
        if he : ∃ d : PMF N, (acc₁.last, c, d) ∈ P.transEdges then
          if ha : a ∈ (M.cmdDist c).support then
            let m := (edgeEquiv P hwl he.choose_spec ⟨a, ha⟩).1
            abstractSteps P hwl (acc₁.snoc (PASGAction.cmd c) m) rest
          else none
        else none

private noncomputable def abstractHistory (P : PASG M D N) (hwl : P.WellLabeled)
    (h' : History (SymbolicMDP.AssignState V R Expr) Cmd) :
    Option (History N (PASGAction Cmd)) :=
  abstractSteps P hwl (History.init P.init) h'.steps

private theorem abstractSteps_append (P : PASG M D N) (hwl : P.WellLabeled) :
    ∀ (acc : History N (PASGAction Cmd))
      (xs ys : List (Cmd × SymbolicMDP.AssignState V R Expr))
      (acc₁ : History N (PASGAction Cmd)),
      abstractSteps P hwl acc xs = some acc₁ →
      abstractSteps P hwl acc (xs ++ ys) = abstractSteps P hwl acc₁ ys
  | acc, [], ys, acc₁, hEq => by
    simp only [abstractSteps, Option.some.injEq] at hEq
    subst hEq
    rfl
  | acc, (c, (s, oa)) :: xs, ys, acc₁, hEq => by
    classical
    simp only [List.cons_append]
    rw [abstractSteps.eq_def] at hEq
    conv_lhs => rw [abstractSteps.eq_def]
    cases oa with
    | none => cases hEq
    | some a =>
      dsimp only at hEq ⊢
      set acc' := P.resolveHistory acc
      by_cases he : ∃ d : PMF N, (acc'.last, c, d) ∈ P.transEdges
      · rw [dite_eq_left_of_eq_true (eq_true he)] at hEq ⊢
        by_cases ha : a ∈ (M.cmdDist c).support
        · rw [dite_eq_left_of_eq_true (eq_true ha)] at hEq ⊢
          exact abstractSteps_append P hwl _ xs ys acc₁ hEq
        · rw [dite_eq_right_of_eq_false (eq_false ha)] at hEq
          cases hEq
      · rw [dite_eq_right_of_eq_false (eq_false he)] at hEq
        cases hEq

private theorem abstractHistory_snoc {P : PASG M D N} (hwl : P.WellLabeled)
    {h' : History (SymbolicMDP.AssignState V R Expr) Cmd} {hHat : History N (PASGAction Cmd)}
    {c : Cmd} {d : PMF N} (habs : abstractHistory P hwl h' = some hHat)
    (he : ((P.resolveHistory hHat).last, c, d) ∈ P.transEdges)
    {s' : SymbolicMDP.Val V R} {a : SymbolicMDP.Assignment V Expr}
    (ha : a ∈ (M.cmdDist c).support) :
    abstractHistory P hwl (h'.snoc c (s', some a)) =
      some ((P.resolveHistory hHat).snoc (PASGAction.cmd c) (edgeEquiv P hwl he ⟨a, ha⟩).1) := by
  classical
  unfold abstractHistory
  rw [History.steps_snoc,
    abstractSteps_append P hwl (History.init P.init) h'.steps [(c, (s', some a))] hHat habs]
  unfold abstractSteps
  dsimp only
  have hex : ∃ d' : PMF N, ((P.resolveHistory hHat).last, c, d') ∈ P.transEdges := ⟨d, he⟩
  have hdeq : hex.choose = d := hwl.trans_functional hex.choose_spec he
  rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true ha)]
  unfold abstractSteps
  subst hdeq
  rfl

/-- Strategy `σ'` on `M.assignMDP` simulating a PASG strategy `σHat` (`main.tex:470`). -/
private noncomputable def simPASGStrategy (P : PASG M D N) (hwl : P.WellLabeled)
    (σHat : P.toMDP.Strategy) : M.assignMDP.Strategy := by
  classical
  refine ⟨fun h' =>
    match abstractHistory P hwl h' with
    | some hHat =>
      match σHat.choose (P.resolveHistory hHat) with
      | some (PASGAction.cmd c) =>
        if hen : M.assignMDP.Enabled h'.last c then some c
        else if hex : ∃ c', M.assignMDP.Enabled h'.last c' then some hex.choose else none
      | _ => if hex : ∃ c', M.assignMDP.Enabled h'.last c' then some hex.choose else none
    | none => if hex : ∃ c', M.assignMDP.Enabled h'.last c' then some hex.choose else none,
    ?_, ?_⟩
  · intro h' c hc
    cases habs : abstractHistory P hwl h' with
    | none =>
      simp only [habs] at hc
      by_cases hex : ∃ c', M.assignMDP.Enabled h'.last c'
      · rw [dite_eq_left_of_eq_true (eq_true hex)] at hc
        cases hc
        exact hex.choose_spec
      · rw [dite_eq_right_of_eq_false (eq_false hex)] at hc
        cases hc
    | some hHat =>
      simp only [habs] at hc
      cases hch : σHat.choose (P.resolveHistory hHat) with
      | none =>
        simp only [hch] at hc
        by_cases hex : ∃ c', M.assignMDP.Enabled h'.last c'
        · rw [dite_eq_left_of_eq_true (eq_true hex)] at hc
          cases hc
          exact hex.choose_spec
        · rw [dite_eq_right_of_eq_false (eq_false hex)] at hc
          cases hc
      | some act =>
        cases act with
        | cover =>
          simp only [hch] at hc
          by_cases hex : ∃ c', M.assignMDP.Enabled h'.last c'
          · rw [dite_eq_left_of_eq_true (eq_true hex)] at hc
            cases hc
            exact hex.choose_spec
          · rw [dite_eq_right_of_eq_false (eq_false hex)] at hc
            cases hc
        | cmd c₀ =>
          simp only [hch] at hc
          by_cases hen : M.assignMDP.Enabled h'.last c₀
          · rw [dite_eq_left_of_eq_true (eq_true hen)] at hc
            cases hc
            exact hen
          · rw [dite_eq_right_of_eq_false (eq_false hen)] at hc
            by_cases hex : ∃ c', M.assignMDP.Enabled h'.last c'
            · rw [dite_eq_left_of_eq_true (eq_true hex)] at hc
              cases hc
              exact hex.choose_spec
            · rw [dite_eq_right_of_eq_false (eq_false hex)] at hc
              cases hc
  · intro h' hex
    cases habs : abstractHistory P hwl h' with
    | none => dsimp only; rw [dite_eq_left_of_eq_true (eq_true hex)]; rfl
    | some hHat =>
      dsimp only
      cases hch : σHat.choose (P.resolveHistory hHat) with
      | none => dsimp only; rw [dite_eq_left_of_eq_true (eq_true hex)]; rfl
      | some act =>
        cases act with
        | cover => dsimp only; rw [dite_eq_left_of_eq_true (eq_true hex)]; rfl
        | cmd c₀ =>
          dsimp only
          by_cases hen : M.assignMDP.Enabled h'.last c₀
          · rw [dite_eq_left_of_eq_true (eq_true hen)]; rfl
          · rw [dite_eq_right_of_eq_false (eq_false hen),
              dite_eq_left_of_eq_true (eq_true hex)]; rfl

private theorem simPASGStrategy_choose_spec {P : PASG M D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) (σHat : P.toMDP.Strategy)
    {h' : History (SymbolicMDP.AssignState V R Expr) Cmd} {hHat : History N (PASGAction Cmd)}
    (hmem : hHat.last ∈ P.nodes) (habs_h : abstractHistory P hwl h' = some hHat)
    (habs_s : h'.last.1 ∈ D.gamma (P.abstractLabel hHat.last)) :
    (σHat.choose (P.resolveHistory hHat)).bind (fun act =>
      match act with | PASGAction.cmd c => some c | PASGAction.cover => none) =
      (simPASGStrategy P hwl σHat).choose h' := by
  classical
  have hres_mem : (P.resolveHistory hHat).last ∈ P.nodes := by
    rw [resolveHistory_last]; exact P.resolveCover_mem hwl hmem
  have hres_nc : ¬ P.IsCovered (P.resolveHistory hHat).last := by
    rw [resolveHistory_last]; exact P.not_isCovered_resolveCover hwl hHat.last
  have hres_s : h'.last.1 ∈ D.gamma (P.abstractLabel (P.resolveHistory hHat).last) := by
    rw [resolveHistory_last]
    exact D.mem_gamma_of_le (P.abstractLabel_le_resolveCover hwl hHat.last) habs_s
  unfold simPASGStrategy
  dsimp only
  rw [habs_h]
  dsimp only
  cases hch : σHat.choose (P.resolveHistory hHat) with
  | none =>
    simp only [Option.bind_none]
    have hno : ¬ ∃ c', M.assignMDP.Enabled h'.last c' := by
      rintro ⟨c', hc'⟩
      have hcmd_s : M.CmdEnabled h'.last.1 c' := (M.assignMDP_enabled_iff _ _).mp hc'
      have hcmd_n : M.CmdEnabled (P.concreteLabel (P.resolveHistory hHat).last) c' :=
        (P.cmdEnabled_iff_of_mem_gamma hwl hres_mem hres_s c').mp hcmd_s
      obtain ⟨d, hed⟩ := (P.finished_iff.mp hfin) _ hres_mem hres_nc c' hcmd_n
      have hen := (P.toMDP_enabled_cmd_iff hwl _ c').mpr ⟨hres_nc, d, hed⟩
      have hsome := σHat.isSome_of_exists_enabled (P.resolveHistory hHat) ⟨PASGAction.cmd c', hen⟩
      simp [hch] at hsome
    rw [dite_eq_right_of_eq_false (eq_false hno)]
  | some act =>
    cases act with
    | cover =>
      have hen := σHat.enabled_of_choose _ PASGAction.cover hch
      exact False.elim (hres_nc ((P.toMDP_enabled_cover_iff hwl _).mp hen))
    | cmd c =>
      simp only [Option.bind_some]
      have hen := σHat.enabled_of_choose _ (PASGAction.cmd c) hch
      rcases ((P.toMDP_enabled_cmd_iff hwl _ c).mp hen).2 with ⟨d, hed⟩
      have hcmd_n : M.CmdEnabled (P.concreteLabel (P.resolveHistory hHat).last) c := hwl.b1 hed
      have hcmd_s : M.CmdEnabled h'.last.1 c :=
        (P.cmdEnabled_iff_of_mem_gamma hwl hres_mem hres_s c).mpr hcmd_n
      have hen' : M.assignMDP.Enabled h'.last c := (M.assignMDP_enabled_iff _ _).mpr hcmd_s
      rw [dite_eq_left_of_eq_true (eq_true hen')]

private theorem pasg_reachProbWithin_le_simPASG {P : PASG M D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) {φ : BExpr} (hφ : ∃ c : Cmd, M.cmdGuard c = φ)
    (σHat : P.toMDP.Strategy) :
    ∀ (k : ℕ) (h' : History (SymbolicMDP.AssignState V R Expr) Cmd)
      (hHat : History N (PASGAction Cmd)),
      hHat.last ∈ P.nodes →
      abstractHistory P hwl h' = some hHat →
      h'.last.1 ∈ D.gamma (P.abstractLabel hHat.last) →
      P.toMDP.reachProbWithin (P.targetNodes φ) σHat k hHat ≤
        M.assignMDP.reachProbWithin (M.assignTargetStates (M.targetStates φ))
          (simPASGStrategy P hwl σHat) k h'
  | 0, h', hHat, hmem, _, habs => by
    have hiff := mem_targetNodes_iff_of_mem_gamma hwl hφ hmem habs
    by_cases ht : h'.last.1 ∈ M.targetStates φ
    · have ht' : h'.last ∈ M.assignTargetStates (M.targetStates φ) :=
        (M.mem_assignTargetStates_iff _ _).mpr ht
      rw [MDP.reachProbWithin_of_mem _ 0 (hiff.mpr ht), MDP.reachProbWithin_of_mem _ 0 ht']
    · have ht' : h'.last ∉ M.assignTargetStates (M.targetStates φ) := by
        rwa [M.mem_assignTargetStates_iff]
      rw [MDP.reachProbWithin_zero_of_not_mem _ (fun hm => ht (hiff.mp hm)),
        MDP.reachProbWithin_zero_of_not_mem _ ht']
  | k + 1, h', hHat, hmem, habs_h, habs_s => by
    classical
    have hiff := mem_targetNodes_iff_of_mem_gamma hwl hφ hmem habs_s
    by_cases ht : h'.last.1 ∈ M.targetStates φ
    · have ht' : h'.last ∈ M.assignTargetStates (M.targetStates φ) :=
        (M.mem_assignTargetStates_iff _ _).mpr ht
      rw [MDP.reachProbWithin_of_mem _ (k + 1) ht',
        MDP.reachProbWithin_of_mem _ (k + 1) (hiff.mpr ht)]
    · have ht' : h'.last ∉ M.assignTargetStates (M.targetStates φ) := by
        rwa [M.mem_assignTargetStates_iff]
      have ht_hat : hHat.last ∉ P.targetNodes φ := fun hm => ht (hiff.mp hm)
      by_cases hcov : P.IsCovered hHat.last
      · rcases (P.isCovered_iff hHat.last).mp hcov with ⟨n', hn'⟩
        have hch_cov : σHat.choose hHat = some PASGAction.cover := by
          have hen := (P.toMDP_enabled_cover_iff hwl hHat.last).mpr hcov
          have hsome := σHat.isSome_of_exists_enabled hHat ⟨PASGAction.cover, hen⟩
          cases hch : σHat.choose hHat with
          | none => simp [hch] at hsome
          | some act =>
            cases act with
            | cover => rfl
            | cmd c =>
              have hnc := ((P.toMDP_enabled_cmd_iff hwl hHat.last c).mp
                (σHat.enabled_of_choose hHat _ hch)).1
              exact False.elim (hnc hcov)
        rw [MDP.reachProbWithin_succ_of_not_mem _ _ ht_hat, hch_cov]
        dsimp only
        simp_rw [P.toMDP_trans_cover_of_mem hwl hn']
        have hsum_pure :
            (∑' m : N, PMF.pure n' m * P.toMDP.reachProbWithin (P.targetNodes φ) σHat k
              (hHat.snoc PASGAction.cover m)) =
            P.toMDP.reachProbWithin (P.targetNodes φ) σHat k (hHat.snoc PASGAction.cover n') := by
          have hite : ∀ m : N,
              PMF.pure n' m * P.toMDP.reachProbWithin (P.targetNodes φ) σHat k
                (hHat.snoc PASGAction.cover m) =
              if m = n' then P.toMDP.reachProbWithin (P.targetNodes φ) σHat k
                (hHat.snoc PASGAction.cover n') else 0 := by
            intro m
            by_cases hm : m = n'
            · subst hm; simp
            · simp [PMF.pure_apply_of_ne _ _ hm, hm]
          simp_rw [hite, tsum_ite_eq]
        rw [hsum_pure]
        have hres_eq : P.resolveHistory hHat = hHat.snoc PASGAction.cover n' := by
          unfold resolveHistory
          simp only [hcov, ↓reduceIte, P.resolveCover_of_mem hwl hn']
        have hres_nc : ¬ P.IsCovered (hHat.snoc PASGAction.cover n').last := by
          simpa using hwl.c3 hn'
        have hres_mem : (hHat.snoc PASGAction.cover n').last ∈ P.nodes := by
          simpa using (hwl.cover_mem hn').2
        have hres_s : h'.last.1 ∈
            D.gamma (P.abstractLabel (hHat.snoc PASGAction.cover n').last) := by
          simpa using D.mem_gamma_of_le (hwl.c2 hn') habs_s
        -- Proceed by comparing k steps from the non-covered resolved history to k+1 steps in M'
        cases k with
        | zero =>
          have hiff' := mem_targetNodes_iff_of_mem_gamma hwl hφ hres_mem hres_s
          rw [MDP.reachProbWithin_zero_of_not_mem _ (fun hm => ht (hiff'.mp hm))]
          exact zero_le
        | succ k' =>
          have hiff' := mem_targetNodes_iff_of_mem_gamma hwl hφ hres_mem hres_s
          have ht_res : (hHat.snoc PASGAction.cover n').last ∉ P.targetNodes φ :=
            fun hm => ht (hiff'.mp hm)
          rw [MDP.reachProbWithin_succ_of_not_mem _ _ ht_res,
            MDP.reachProbWithin_succ_of_not_mem _ _ ht']
          have hchoose := simPASGStrategy_choose_spec hwl hfin σHat hmem habs_h habs_s
          rw [hres_eq] at hchoose
          cases hch : σHat.choose (hHat.snoc PASGAction.cover n') with
          | none =>
            rw [hch] at hchoose
            rw [← hchoose]; exact zero_le
          | some act =>
            cases act with
            | cover =>
              exact False.elim (hres_nc ((P.toMDP_enabled_cover_iff hwl _).mp
                (σHat.enabled_of_choose _ PASGAction.cover hch)))
            | cmd c =>
              rw [hch] at hchoose
              simp only [Option.bind_some] at hchoose
              rw [← hchoose]
              dsimp only
              have hen := σHat.enabled_of_choose _ (PASGAction.cmd c) hch
              rcases ((P.toMDP_enabled_cmd_iff hwl _ c).mp hen).2 with ⟨d, hed⟩
              have hed_res : ((P.resolveHistory hHat).last, c, d) ∈ P.transEdges := by
                rwa [hres_eq]
              have hcmd_s : M.CmdEnabled h'.last.1 c :=
                (P.cmdEnabled_iff_of_mem_gamma hwl hres_mem hres_s c).mpr (hwl.b1 hed)
              simp_rw [P.toMDP_trans_cmd_of_mem hwl hres_nc hed]
              rw [M.tsum_assignMDP_trans_mul hcmd_s]
              refine tsum_mul_le_of_edgeEquiv (edgeEquiv P hwl hed_res)
                (fun a => (edgeEquiv_spec P hwl hed_res a).1) _ _ fun a => ?_
              have hspec := edgeEquiv_spec P hwl hed_res a
              have habs_next := abstractHistory_snoc hwl habs_h hed_res
                (s' := M.evalAssign a.1 h'.last.1) a.2
              have hnext_mem :
                  ((P.resolveHistory hHat).snoc (PASGAction.cmd c)
                    (edgeEquiv P hwl hed_res a).1).last ∈ P.nodes := by
                simpa using hspec.2.1
              have hnext_s : (h'.snoc c (M.evalAssign a.1 h'.last.1, some a.1)).last.1 ∈
                  D.gamma (P.abstractLabel ((P.resolveHistory hHat).snoc (PASGAction.cmd c)
                    (edgeEquiv P hwl hed_res a).1).last) := by
                have hres_s' : h'.last.1 ∈
                    D.gamma (P.abstractLabel (P.resolveHistory hHat).last) := by
                  rwa [hres_eq]
                simpa using D.mem_gamma_of_le hspec.2.2.2 (D.mem_gamma_evalAssignAbs M hres_s')
              have hih := pasg_reachProbWithin_le_simPASG hwl hfin hφ σHat k' _ _
                hnext_mem habs_next hnext_s
              have heq_hist :
                  (P.resolveHistory hHat).snoc (PASGAction.cmd c)
                    (edgeEquiv P hwl hed_res a).1 =
                  (hHat.snoc PASGAction.cover n').snoc (PASGAction.cmd c)
                    (edgeEquiv P hwl hed_res a).1 :=
                congrFun (congrFun (congrArg History.snoc hres_eq) _) _
              rw [heq_hist] at hih
              exact le_trans hih (M.assignMDP.reachProbWithin_mono _ _ (Nat.le_succ k') _)
      · have hres_eq : P.resolveHistory hHat = hHat := by
          unfold resolveHistory
          simp [hcov]
        rw [MDP.reachProbWithin_succ_of_not_mem _ _ ht_hat,
          MDP.reachProbWithin_succ_of_not_mem _ _ ht']
        have hchoose := simPASGStrategy_choose_spec hwl hfin σHat hmem habs_h habs_s
        rw [hres_eq] at hchoose
        cases hch : σHat.choose hHat with
        | none =>
          rw [hch] at hchoose
          rw [← hchoose]; exact zero_le
        | some act =>
          cases act with
          | cover =>
            exact False.elim (hcov ((P.toMDP_enabled_cover_iff hwl _).mp
              (σHat.enabled_of_choose _ PASGAction.cover hch)))
          | cmd c =>
            rw [hch] at hchoose
            simp only [Option.bind_some] at hchoose
            rw [← hchoose]
            dsimp only
            have hen := σHat.enabled_of_choose _ (PASGAction.cmd c) hch
            rcases ((P.toMDP_enabled_cmd_iff hwl _ c).mp hen).2 with ⟨d, hed⟩
            have hed_res : ((P.resolveHistory hHat).last, c, d) ∈ P.transEdges := by
              rwa [hres_eq]
            have hcmd_s : M.CmdEnabled h'.last.1 c :=
              (P.cmdEnabled_iff_of_mem_gamma hwl hmem habs_s c).mpr (hwl.b1 hed)
            simp_rw [P.toMDP_trans_cmd_of_mem hwl hcov hed]
            rw [M.tsum_assignMDP_trans_mul hcmd_s]
            refine tsum_mul_le_of_edgeEquiv (edgeEquiv P hwl hed_res)
              (fun a => (edgeEquiv_spec P hwl hed_res a).1) _ _ fun a => ?_
            have hspec := edgeEquiv_spec P hwl hed_res a
            have habs_next := abstractHistory_snoc hwl habs_h hed_res
              (s' := M.evalAssign a.1 h'.last.1) a.2
            have hnext_mem :
                ((P.resolveHistory hHat).snoc (PASGAction.cmd c)
                  (edgeEquiv P hwl hed_res a).1).last ∈ P.nodes := by
              simpa using hspec.2.1
            have hnext_s : (h'.snoc c (M.evalAssign a.1 h'.last.1, some a.1)).last.1 ∈
                D.gamma (P.abstractLabel ((P.resolveHistory hHat).snoc (PASGAction.cmd c)
                  (edgeEquiv P hwl hed_res a).1).last) := by
              have hres_s' : h'.last.1 ∈
                  D.gamma (P.abstractLabel (P.resolveHistory hHat).last) := by
                rwa [hres_eq]
              simpa using D.mem_gamma_of_le hspec.2.2.2 (D.mem_gamma_evalAssignAbs M hres_s')
            have hih := pasg_reachProbWithin_le_simPASG hwl hfin hφ σHat k _ _
              hnext_mem habs_next hnext_s
            simpa [hres_eq] using hih

private theorem simPASG_reachProbWithin_le {P : PASG M D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) {φ : BExpr} (hφ : ∃ c : Cmd, M.cmdGuard c = φ)
    (σHat : P.toMDP.Strategy) :
    ∀ (k : ℕ) (h' : History (SymbolicMDP.AssignState V R Expr) Cmd)
      (hHat : History N (PASGAction Cmd)),
      hHat.last ∈ P.nodes →
      abstractHistory P hwl h' = some hHat →
      h'.last.1 ∈ D.gamma (P.abstractLabel hHat.last) →
      M.assignMDP.reachProbWithin (M.assignTargetStates (M.targetStates φ))
          (simPASGStrategy P hwl σHat) k h' ≤
        P.toMDP.reachProbWithin (P.targetNodes φ) σHat (2 * k) hHat
  | 0, h', hHat, hmem, _, habs => by
    have hiff := mem_targetNodes_iff_of_mem_gamma hwl hφ hmem habs
    by_cases ht : h'.last.1 ∈ M.targetStates φ
    · have ht' : h'.last ∈ M.assignTargetStates (M.targetStates φ) :=
        (M.mem_assignTargetStates_iff _ _).mpr ht
      rw [MDP.reachProbWithin_of_mem _ 0 ht', MDP.reachProbWithin_of_mem _ 0 (hiff.mpr ht)]
    · have ht' : h'.last ∉ M.assignTargetStates (M.targetStates φ) := by
        rwa [M.mem_assignTargetStates_iff]
      rw [MDP.reachProbWithin_zero_of_not_mem _ ht']; exact zero_le
  | k + 1, h', hHat, hmem, habs_h, habs_s => by
    classical
    have hiff := mem_targetNodes_iff_of_mem_gamma hwl hφ hmem habs_s
    by_cases ht : h'.last.1 ∈ M.targetStates φ
    · have ht' : h'.last ∈ M.assignTargetStates (M.targetStates φ) :=
        (M.mem_assignTargetStates_iff _ _).mpr ht
      rw [MDP.reachProbWithin_of_mem _ (k + 1) ht',
        MDP.reachProbWithin_of_mem _ (2 * (k + 1)) (hiff.mpr ht)]
    · have ht' : h'.last ∉ M.assignTargetStates (M.targetStates φ) := by
        rwa [M.mem_assignTargetStates_iff]
      have hres_mem : (P.resolveHistory hHat).last ∈ P.nodes := by
        rw [resolveHistory_last]; exact P.resolveCover_mem hwl hmem
      have hres_nc : ¬ P.IsCovered (P.resolveHistory hHat).last := by
        rw [resolveHistory_last]; exact P.not_isCovered_resolveCover hwl hHat.last
      have hres_s : h'.last.1 ∈ D.gamma (P.abstractLabel (P.resolveHistory hHat).last) := by
        rw [resolveHistory_last]
        exact D.mem_gamma_of_le (P.abstractLabel_le_resolveCover hwl hHat.last) habs_s
      have hiff_res := mem_targetNodes_iff_of_mem_gamma hwl hφ hres_mem hres_s
      have ht_res : (P.resolveHistory hHat).last ∉ P.targetNodes φ := fun hm => ht (hiff_res.mp hm)
      have hstep_res :
          M.assignMDP.reachProbWithin (M.assignTargetStates (M.targetStates φ))
              (simPASGStrategy P hwl σHat) (k + 1) h' ≤
            P.toMDP.reachProbWithin (P.targetNodes φ) σHat (2 * k + 1) (P.resolveHistory hHat) := by
        rw [MDP.reachProbWithin_succ_of_not_mem _ _ ht',
          MDP.reachProbWithin_succ_of_not_mem _ _ ht_res]
        have hchoose := simPASGStrategy_choose_spec hwl hfin σHat hmem habs_h habs_s
        cases hch : σHat.choose (P.resolveHistory hHat) with
        | none =>
          rw [hch] at hchoose
          rw [← hchoose]; exact zero_le
        | some act =>
          cases act with
          | cover =>
            exact False.elim (hres_nc ((P.toMDP_enabled_cover_iff hwl _).mp
              (σHat.enabled_of_choose _ PASGAction.cover hch)))
          | cmd c =>
            rw [hch] at hchoose
            simp only [Option.bind_some] at hchoose
            rw [← hchoose]
            dsimp only
            have hen := σHat.enabled_of_choose _ (PASGAction.cmd c) hch
            rcases ((P.toMDP_enabled_cmd_iff hwl _ c).mp hen).2 with ⟨d, hed⟩
            have hcmd_s : M.CmdEnabled h'.last.1 c :=
              (P.cmdEnabled_iff_of_mem_gamma hwl hres_mem hres_s c).mpr (hwl.b1 hed)
            simp_rw [P.toMDP_trans_cmd_of_mem hwl hres_nc hed]
            rw [M.tsum_assignMDP_trans_mul hcmd_s]
            refine le_tsum_mul_of_edgeEquiv (edgeEquiv P hwl hed)
              (fun a => (edgeEquiv_spec P hwl hed a).1) _ _ fun a => ?_
            have hspec := edgeEquiv_spec P hwl hed a
            have habs_next := abstractHistory_snoc hwl habs_h hed
              (s' := M.evalAssign a.1 h'.last.1) a.2
            have hnext_mem :
                ((P.resolveHistory hHat).snoc (PASGAction.cmd c)
                  (edgeEquiv P hwl hed a).1).last ∈ P.nodes := by
              simpa using hspec.2.1
            have hnext_s : (h'.snoc c (M.evalAssign a.1 h'.last.1, some a.1)).last.1 ∈
                D.gamma (P.abstractLabel ((P.resolveHistory hHat).snoc (PASGAction.cmd c)
                  (edgeEquiv P hwl hed a).1).last) := by
              simpa using D.mem_gamma_of_le hspec.2.2.2 (D.mem_gamma_evalAssignAbs M hres_s)
            exact simPASG_reachProbWithin_le hwl hfin hφ σHat k _ _ hnext_mem habs_next hnext_s
      by_cases hcov : P.IsCovered hHat.last
      · rcases (P.isCovered_iff hHat.last).mp hcov with ⟨n', hn'⟩
        have ht_hat : hHat.last ∉ P.targetNodes φ := fun hm => ht (hiff.mp hm)
        have hch_cov : σHat.choose hHat = some PASGAction.cover := by
          have hen := (P.toMDP_enabled_cover_iff hwl hHat.last).mpr hcov
          have hsome := σHat.isSome_of_exists_enabled hHat ⟨PASGAction.cover, hen⟩
          cases hch : σHat.choose hHat with
          | none => simp [hch] at hsome
          | some act =>
            cases act with
            | cover => rfl
            | cmd c =>
              have hnc := ((P.toMDP_enabled_cmd_iff hwl hHat.last c).mp
                (σHat.enabled_of_choose hHat _ hch)).1
              exact False.elim (hnc hcov)
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2, MDP.reachProbWithin_succ_of_not_mem _ _ ht_hat, hch_cov]
        dsimp only
        simp_rw [P.toMDP_trans_cover_of_mem hwl hn']
        have hsum_pure :
            (∑' m : N, PMF.pure n' m * P.toMDP.reachProbWithin (P.targetNodes φ) σHat (2 * k + 1)
              (hHat.snoc PASGAction.cover m)) =
            P.toMDP.reachProbWithin (P.targetNodes φ) σHat (2 * k + 1)
              (hHat.snoc PASGAction.cover n') := by
          have hite : ∀ m : N,
              PMF.pure n' m * P.toMDP.reachProbWithin (P.targetNodes φ) σHat (2 * k + 1)
                (hHat.snoc PASGAction.cover m) =
              if m = n' then P.toMDP.reachProbWithin (P.targetNodes φ) σHat (2 * k + 1)
                (hHat.snoc PASGAction.cover n') else 0 := by
            intro m
            by_cases hm : m = n'
            · subst hm; simp
            · simp [PMF.pure_apply_of_ne _ _ hm, hm]
          simp_rw [hite, tsum_ite_eq]
        rw [hsum_pure]
        have hres_eq : P.resolveHistory hHat = hHat.snoc PASGAction.cover n' := by
          unfold resolveHistory
          simp only [hcov, ↓reduceIte, P.resolveCover_of_mem hwl hn']
        rwa [← hres_eq]
      · have hres_eq : P.resolveHistory hHat = hHat := by
          unfold resolveHistory
          simp [hcov]
        rw [hres_eq] at hstep_res
        exact le_trans hstep_res (P.toMDP.reachProbWithin_mono _ _ (by omega) hHat)

/-- Exact strategy simulation in the reverse direction: for any PASG strategy `σHat`,
the simulating strategy on `M'` achieves the exact same reachability probability. -/
private theorem simPASGStrategy_reachProb_eq {P : PASG M D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) {φ : BExpr} (hφ : ∃ c : Cmd, M.cmdGuard c = φ)
    (σHat : P.toMDP.Strategy) :
    M.assignMDP.reachProb (M.assignTargetStates (M.targetStates φ))
        (simPASGStrategy P hwl σHat) =
      P.toMDP.reachProb (P.targetNodes φ) σHat := by
  have habs0 : abstractHistory P hwl (History.init (M.initVal, none)) =
      some (History.init P.init) := rfl
  have hmem0 : (History.init (Act := PASGAction Cmd) P.init).last ∈ P.nodes := by
    simpa using hwl.init_mem
  have hs0 : (History.init (S := SymbolicMDP.AssignState V R Expr) (Act := Cmd)
      (M.initVal, none)).last.1 ∈
      D.gamma (P.abstractLabel (History.init (Act := PASGAction Cmd) P.init).last) := by
    simpa [hwl.init_concrete] using hwl.a1 P.init hwl.init_mem
  apply le_antisymm
  · rw [MDP.reachProb_le_iff]
    intro k
    rw [M.assignMDP_init]
    refine le_trans (simPASG_reachProbWithin_le hwl hfin hφ σHat k
      (History.init (M.initVal, none)) (History.init P.init) hmem0 habs0 hs0) ?_
    simpa [P.toMDP_init] using P.toMDP.le_reachProb (P.targetNodes φ) σHat (2 * k)
  · rw [MDP.reachProb_le_iff]
    intro k
    rw [P.toMDP_init]
    refine le_trans (pasg_reachProbWithin_le_simPASG hwl hfin hφ σHat k
      (History.init (M.initVal, none)) (History.init P.init) hmem0 habs0 hs0) ?_
    simpa [SymbolicMDP.assignMDP_init] using
      M.assignMDP.le_reachProb (M.assignTargetStates (M.targetStates φ))
        (simPASGStrategy P hwl σHat) k

/-- **Lemma 2 (`thm:upper_soundness`, `main.tex:413-456`)** (general target-command form):
the maximal probability of reaching a target node in a finished well-labeled PASG is at
least as high as the maximal probability of reaching a target state in `M`. -/
theorem upper_soundness_of_hasTargetCmd {P : PASG M D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) {φ : BExpr} (hφ : ∃ c : Cmd, M.cmdGuard c = φ) :
    M.toMDP.maxReachProb (M.targetStates φ) ≤ P.toMDP.maxReachProb (P.targetNodes φ) := by
  rw [MDP.maxReachProb_le_iff]
  intro σ
  rw [← simConcreteStrategy_reachProb_eq hwl hfin hφ σ]
  exact P.toMDP.le_maxReachProb _ _

/-- **Lemma 3 (`thm:lower_soundness`, `main.tex:458-472`)** (general target-command form):
the maximal probability of reaching a target node in a finished well-labeled PASG is at
most as high as the maximal probability of reaching a target state in `M`. -/
theorem lower_soundness_of_hasTargetCmd {P : PASG M D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) {φ : BExpr} (hφ : ∃ c : Cmd, M.cmdGuard c = φ) :
    P.toMDP.maxReachProb (P.targetNodes φ) ≤ M.toMDP.maxReachProb (M.targetStates φ) := by
  rw [← M.maxReachProb_assignMDP (M.targetStates φ), MDP.maxReachProb_le_iff]
  intro σHat
  rw [← simPASGStrategy_reachProb_eq hwl hfin hφ σHat]
  exact M.assignMDP.le_maxReachProb _ _

/-- Minimal reachability equality (general target-command form). -/
theorem min_soundness_of_hasTargetCmd {P : PASG M D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) {φ : BExpr} (hφ : ∃ c : Cmd, M.cmdGuard c = φ) :
    P.toMDP.minReachProb (P.targetNodes φ) = M.toMDP.minReachProb (M.targetStates φ) := by
  apply le_antisymm
  · rw [MDP.le_minReachProb_iff]
    intro σ
    rw [← simConcreteStrategy_reachProb_eq hwl hfin hφ σ]
    exact P.toMDP.minReachProb_le _ _
  · rw [← M.minReachProb_assignMDP (M.targetStates φ), MDP.le_minReachProb_iff]
    intro σHat
    rw [← simPASGStrategy_reachProb_eq hwl hfin hφ σHat]
    exact M.assignMDP.minReachProb_le _ _

section PaperStatements

variable {M₀ : SymbolicMDP V R BExpr Expr Cmd} {φ : BExpr}

/-- **Lemma 2 (`thm:upper_soundness`, `main.tex:413-456`)**:
for a symbolic MDP `M₀` extended with target command `(φ, δ_id)`, the maximal probability
of reaching a target node in any finished well-labeled PASG is at least as high as the
maximal probability of reaching a target state in `M₀`. -/
theorem upper_soundness {P : PASG (M₀.addTargetCmd φ) D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) :
    M₀.toMDP.maxReachProb (M₀.targetStates φ) ≤ P.toMDP.maxReachProb (P.targetNodes φ) := by
  rw [← M₀.maxReachProb_addTargetCmd φ, ← M₀.addTargetCmd_targetStates φ]
  exact upper_soundness_of_hasTargetCmd hwl hfin ⟨none, M₀.addTargetCmd_cmdGuard_none φ⟩

/-- **Lemma 3 (`thm:lower_soundness`, `main.tex:458-472`)**:
for a symbolic MDP `M₀` extended with target command `(φ, δ_id)`, the maximal probability
of reaching a target node in any finished well-labeled PASG is at most as high as the
maximal probability of reaching a target state in `M₀`. -/
theorem lower_soundness {P : PASG (M₀.addTargetCmd φ) D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) :
    P.toMDP.maxReachProb (P.targetNodes φ) ≤ M₀.toMDP.maxReachProb (M₀.targetStates φ) := by
  rw [← M₀.maxReachProb_addTargetCmd φ, ← M₀.addTargetCmd_targetStates φ]
  exact lower_soundness_of_hasTargetCmd hwl hfin ⟨none, M₀.addTargetCmd_cmdGuard_none φ⟩

/-- Maximal reachability part of **Theorem 1 (`thm:bi_soundness`, `main.tex:311-313`)**. -/
theorem bi_soundness_max {P : PASG (M₀.addTargetCmd φ) D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) :
    P.toMDP.maxReachProb (P.targetNodes φ) = M₀.toMDP.maxReachProb (M₀.targetStates φ) :=
  le_antisymm (lower_soundness hwl hfin) (upper_soundness hwl hfin)

/-- Minimal reachability part of **Theorem 1 (`thm:bi_soundness`, `main.tex:311-313`)**. -/
theorem bi_soundness_min {P : PASG (M₀.addTargetCmd φ) D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) :
    P.toMDP.minReachProb (P.targetNodes φ) = M₀.toMDP.minReachProb (M₀.targetStates φ) := by
  rw [← M₀.minReachProb_addTargetCmd φ, ← M₀.addTargetCmd_targetStates φ]
  exact min_soundness_of_hasTargetCmd hwl hfin ⟨none, M₀.addTargetCmd_cmdGuard_none φ⟩

/-- **Theorem 1 (`thm:bi_soundness`, `main.tex:311-313`, `474-477`)**:
both the maximal and minimal probabilities of reaching a target node in a finished
well-labeled PASG of `M₀` (extended with target command `(φ, δ_id)`) equal the
corresponding maximal and minimal probabilities of reaching a target state in `M₀`. -/
theorem bi_soundness {P : PASG (M₀.addTargetCmd φ) D N} (hwl : P.WellLabeled)
    (hfin : P.Finished) :
    P.toMDP.maxReachProb (P.targetNodes φ) = M₀.toMDP.maxReachProb (M₀.targetStates φ) ∧
      P.toMDP.minReachProb (P.targetNodes φ) = M₀.toMDP.minReachProb (M₀.targetStates φ) :=
  ⟨bi_soundness_max hwl hfin, bi_soundness_min hwl hfin⟩

end PaperStatements

end PASG

end

end Papers.arxiv_2406_00824
