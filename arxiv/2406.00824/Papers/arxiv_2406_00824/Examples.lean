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

public import Papers.arxiv_2406_00824.BRTDP
import Mathlib.Basic.ENNReal.Inv

/-!
# Running Example and Non-Degenerate Joint-Hypothesis Witnesses

This module formalizes:

1. The paper's running symbolic MDP example (`main.tex:148-155`, variables `x, y : ℕ`,
   commands `c₁, c₂, c₃` with probabilities `0.8 / 0.2` and `1.0`).
2. A concrete non-degenerate symbolic MDP `witnessMDP` over `x : Fin 3, y : Bool` with:
   * genuinely distinct maximal (`1/2`) and minimal (`1/4`) reachability probabilities
     (`0 < 1/4 < 1/2 < 1`);
   * two distinct symbolic assignments in `c₀` colliding at the same concrete state `(2, false)`
     (so `M` and `M'` are non-trivially distinct);
   * a finished well-labeled `EXPL` PASG `witnessPASG` on 7 nodes with covering edges
     merging distinct concrete states (`(1, false)` covered by `(1, true)` and `(2, true)`
     covered by `(2, false)`), serving as an unconditional non-degenerate joint-hypothesis
     witness for Lemma 1 (`abstract_enabledness`), Lemma 2 (`upper_soundness`), Lemma 3
     (`lower_soundness`), and Theorem 1 (`bi_soundness`);
   * a concrete multi-step `BRTDPReachable` execution exercising expansion, covering,
     refinement (`refineLabel`), cover removal (`removeCover`), Bellman backups on `U` and `L`,
     and cover propagation on `U` and `L`, proving non-vacuity of Lemma 4, Lemma 5, and
     Theorem 2 (`bi_brtdp_soundness`) while deriving `maxReachProb = 1/2`.

## Main definitions

* `Papers.arxiv_2406_00824.runningMDP`: the running example of `main.tex:148-155`.
* `Papers.arxiv_2406_00824.witnessMDP` and `witnessPASG`: non-degenerate `EXPL` witness.

## Main results

* `Papers.arxiv_2406_00824.witnessPASG_wellLabeled_and_finished`: joint-hypothesis
  non-vacuity witness for `PASG.WellLabeled` and `PASG.Finished`.
* `Papers.arxiv_2406_00824.witnessBRTDP_soundness_witness`: non-vacuity witness for
  `BRTDPReachable` and `bi_brtdp_soundness`, converging to `1/2 = maxReachProb`.
* `Papers.arxiv_2406_00824.witnessPASG_reachProb_values`: exact evaluation
  `maxReachProb = 1/2` and `minReachProb = 1/4` on both `witnessMDP` and `witnessPASG`.
-/

open scoped ENNReal

namespace Papers.arxiv_2406_00824

public section

private theorem hasSum_mul_pmf_pure {α : Type*} (a : α) (p : ℝ≥0∞) :
    HasSum (fun x => p * PMF.pure a x) p := by
  have htsum : (∑' x : α, p * PMF.pure a x) = p := by
    rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have hsum : HasSum (fun x => p * PMF.pure a x) (∑' x : α, p * PMF.pure a x) :=
    CompleteLattice.summable.hasSum
  rwa [htsum] at hsum

/-- Construct a 2-point `PMF` supported on `{a, b}` with weights `p, q` summing to `1`. -/
noncomputable def pmfOfTwo {α : Type*} (a b : α) (_hab : a ≠ b) (p q : ℝ≥0∞)
    (hpq : p + q = 1) : PMF α :=
  ⟨fun x => p * PMF.pure a x + q * PMF.pure b x, by
    rw [← hpq]
    exact (hasSum_mul_pmf_pure a p).add (hasSum_mul_pmf_pure b q)⟩

theorem pmfOfTwo_apply_fst {α : Type*} (a b : α) (hab : a ≠ b) (p q : ℝ≥0∞) (hpq : p + q = 1) :
    pmfOfTwo a b hab p q hpq a = p := by
  change p * PMF.pure a a + q * PMF.pure b a = p
  simp [PMF.pure_apply, hab]

theorem pmfOfTwo_apply_snd {α : Type*} (a b : α) (hab : a ≠ b) (p q : ℝ≥0∞) (hpq : p + q = 1) :
    pmfOfTwo a b hab p q hpq b = q := by
  change p * PMF.pure a b + q * PMF.pure b b = q
  simp [PMF.pure_apply, hab.symm]

theorem pmfOfTwo_apply_of_ne {α : Type*} (a b : α) (hab : a ≠ b) (p q : ℝ≥0∞) (hpq : p + q = 1)
    {x : α} (ha : x ≠ a) (hb : x ≠ b) :
    pmfOfTwo a b hab p q hpq x = 0 := by
  change p * PMF.pure a x + q * PMF.pure b x = 0
  simp [PMF.pure_apply, ha, hb]

/-- Construct a 3-point `PMF` supported on `{a, b, c}` with weights `p, q, r` summing to `1`. -/
noncomputable def pmfOfThree {α : Type*} (a b c : α) (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c)
    (p q r : ℝ≥0∞) (hpqr : p + q + r = 1) : PMF α :=
  ⟨fun x => p * PMF.pure a x + q * PMF.pure b x + r * PMF.pure c x, by
    rw [← hpqr]
    exact ((hasSum_mul_pmf_pure a p).add (hasSum_mul_pmf_pure b q)).add
      (hasSum_mul_pmf_pure c r)⟩

theorem pmfOfThree_apply_fst {α : Type*} (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p q r : ℝ≥0∞) (hpqr : p + q + r = 1) :
    pmfOfThree a b c hab hac hbc p q r hpqr a = p := by
  change p * PMF.pure a a + q * PMF.pure b a + r * PMF.pure c a = p
  simp [PMF.pure_apply, hab, hac]

theorem pmfOfThree_apply_snd {α : Type*} (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p q r : ℝ≥0∞) (hpqr : p + q + r = 1) :
    pmfOfThree a b c hab hac hbc p q r hpqr b = q := by
  change p * PMF.pure a b + q * PMF.pure b b + r * PMF.pure c b = q
  simp [PMF.pure_apply, hab.symm, hbc]

theorem pmfOfThree_apply_thd {α : Type*} (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p q r : ℝ≥0∞) (hpqr : p + q + r = 1) :
    pmfOfThree a b c hab hac hbc p q r hpqr c = r := by
  change p * PMF.pure a c + q * PMF.pure b c + r * PMF.pure c c = r
  simp [PMF.pure_apply, hac.symm, hbc.symm]

theorem pmfOfThree_apply_of_ne {α : Type*} (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p q r : ℝ≥0∞) (hpqr : p + q + r = 1) {x : α} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    pmfOfThree a b c hab hac hbc p q r hpqr x = 0 := by
  change p * PMF.pure a x + q * PMF.pure b x + r * PMF.pure c x = 0
  simp [PMF.pure_apply, ha, hb, hc]

/-! ### Section 1: The paper's running example (`main.tex:148-155`) -/

/-- State variables `{x, y}` of the running example (`main.tex:150`). -/
inductive RunningVar : Type
  /-- Variable `x` with domain `ℕ`. -/
  | x
  /-- Variable `y` with domain `ℕ`. -/
  | y
  deriving DecidableEq

/-- Arithmetic expressions over `{x, y}` used in the running example (`main.tex:151-153`). -/
inductive RunningExpr : Type
  /-- Variable `x`. -/
  | varX
  /-- Variable `y`. -/
  | varY
  /-- Constant natural number `k`. -/
  | const (k : ℕ)
  /-- Successor expression `x + 1`. -/
  | xPlusOne
  deriving DecidableEq

/-- Boolean guard expressions used in the running example (`main.tex:151-153`). -/
inductive RunningBExpr : Type
  /-- Constant `true`. -/
  | tt
  /-- Guard `x == 0`. -/
  | xEq0
  /-- Guard `x == 2 ∧ y == 2`. -/
  | xEq2AndYEq2
  /-- Target formula `y == 3`. -/
  | yEq3
  deriving DecidableEq

/-- Commands `c₁, c₂, c₃` of the running example (`main.tex:151-153`). -/
inductive RunningCmd : Type
  /-- Command `c₁`: `[true] 0.8 : (x' := x+1, y' := y), 0.2 : (x' := x, y' := y)`. -/
  | c1
  /-- Command `c₂`: `[x == 0] 1.0 : (x' := 1, y' := 2)`. -/
  | c2
  /-- Command `c₃`: `[x == 2 ∧ y == 2] 1.0 : (x' := x, y' := 3)`. -/
  | c3
  deriving DecidableEq

private def runningAssignIncX : SymbolicMDP.Assignment RunningVar (fun _ => RunningExpr)
  | .x => .xPlusOne
  | .y => .varY

private def runningAssignId : SymbolicMDP.Assignment RunningVar (fun _ => RunningExpr)
  | .x => .varX
  | .y => .varY

private def runningAssignC2 : SymbolicMDP.Assignment RunningVar (fun _ => RunningExpr)
  | .x => .const 1
  | .y => .const 2

private def runningAssignC3 : SymbolicMDP.Assignment RunningVar (fun _ => RunningExpr)
  | .x => .varX
  | .y => .const 3

private theorem runningAssignIncX_ne_id : runningAssignIncX ≠ runningAssignId := by
  intro h
  have := congrFun h RunningVar.x
  cases this

private theorem four_fifths_add_one_fifth : (4 : ℝ≥0∞) / 5 + 1 / 5 = 1 := by
  rw [← ENNReal.add_div]
  have h5 : (4 : ℝ≥0∞) + 1 = 5 := by norm_num
  rw [h5, ENNReal.div_self (by simp) (by simp)]

/-- The paper's running symbolic MDP (`main.tex:148-155`). -/
noncomputable def runningMDP :
    SymbolicMDP RunningVar (fun _ => ℕ) RunningBExpr (fun _ => RunningExpr) RunningCmd where
  initVal _ := 0
  evalBExpr b val :=
    match b with
    | .tt => true
    | .xEq0 => decide (val .x = 0)
    | .xEq2AndYEq2 => decide (val .x = 2 ∧ val .y = 2)
    | .yEq3 => decide (val .y = 3)
  evalExpr e val :=
    match e with
    | .varX => val .x
    | .varY => val .y
    | .const k => k
    | .xPlusOne => val .x + 1
  idExpr
    | .x => .varX
    | .y => .varY
  evalExpr_id v val := by cases v <;> rfl
  cmdGuard
    | .c1 => .tt
    | .c2 => .xEq0
    | .c3 => .xEq2AndYEq2
  cmdDist
    | .c1 => pmfOfTwo runningAssignIncX runningAssignId runningAssignIncX_ne_id
        (4 / 5) (1 / 5) four_fifths_add_one_fifth
    | .c2 => PMF.pure runningAssignC2
    | .c3 => PMF.pure runningAssignC3

theorem runningMDP_init_enabled :
    runningMDP.CmdEnabled runningMDP.initVal .c1 ∧
      runningMDP.CmdEnabled runningMDP.initVal .c2 ∧
      ¬ runningMDP.CmdEnabled runningMDP.initVal .c3 := by
  simp only [runningMDP.cmdEnabled_iff]
  exact ⟨rfl, rfl, by decide⟩

/-! ### Section 2: Non-degenerate `EXPL` witness for PASG and BRTDP soundness -/

/-- Variables `{x, y}` of the non-degenerate `EXPL` witness MDP. -/
inductive WitnessVar : Type
  /-- Control variable `x ∈ {0, 1, 2}` (`0`: start, `1`: target, `2`: dead sink). -/
  | x
  /-- Auxiliary data variable `y ∈ Bool` abstracted away by `EXPL`. -/
  | y
  deriving DecidableEq

/-- Value domains for `WitnessVar`: `R(x) = Fin 3`, `R(y) = Bool`. -/
abbrev WitnessR : WitnessVar → Type
  | .x => Fin 3
  | .y => Bool

/-- Variable expressions over `WitnessVar`. -/
inductive WitnessExpr : WitnessVar → Type
  /-- Identity expression for `x`. -/
  | varX : WitnessExpr .x
  /-- Constant `k : Fin 3` for `x`. -/
  | constX (k : Fin 3) : WitnessExpr .x
  /-- Identity expression for `y`. -/
  | varY : WitnessExpr .y
  /-- Constant Boolean `b` for `y`. -/
  | constY (b : Bool) : WitnessExpr .y
  /-- Negation `!y` for `y`. -/
  | negY : WitnessExpr .y

/-- Guard and target Boolean expressions for `witnessMDP`. -/
inductive WitnessBExpr : Type
  /-- Guard `x == 0`. -/
  | xEq0
  /-- Target formula `x == 1`. -/
  | xEq1
  deriving DecidableEq

/-- Commands `{c0, c1}` of `witnessMDP`. -/
inductive WitnessCmd : Type
  /-- Command `c0`: `1/2` to target `(1, !y)`, `1/4` to `(2, false)`, `1/4` to `(2, y)`. -/
  | c0
  /-- Command `c1`: `1/4` to target `(1, y)`, `3/4` to `(2, !y)`. -/
  | c1
  deriving DecidableEq

/-- Valuation constructor `(x, y)` for `WitnessVar`. -/
def witnessVal (x : Fin 3) (y : Bool) : SymbolicMDP.Val WitnessVar WitnessR
  | .x => x
  | .y => y

/-- Explicit-value abstract state pinning `x = k` and leaving `y` unconstrained. -/
def witnessAbsX (k : Fin 3) : ExplAbs WitnessVar WitnessR :=
  ExplAbs.pval fun
    | .x => some k
    | .y => none

/-- Assignment `(x' := 1, y' := !y)` of `c0`. -/
def wAssignHit0 : SymbolicMDP.Assignment WitnessVar WitnessExpr
  | .x => .constX 1
  | .y => .negY

/-- First sink assignment `(x' := 2, y' := false)` of `c0`. -/
def wAssignDead0a : SymbolicMDP.Assignment WitnessVar WitnessExpr
  | .x => .constX 2
  | .y => .constY false

/-- Second distinct sink assignment `(x' := 2, y' := y)` of `c0`. -/
def wAssignDead0b : SymbolicMDP.Assignment WitnessVar WitnessExpr
  | .x => .constX 2
  | .y => .varY

/-- Target assignment `(x' := 1, y' := y)` of `c1`. -/
def wAssignHit1 : SymbolicMDP.Assignment WitnessVar WitnessExpr
  | .x => .constX 1
  | .y => .varY

/-- Sink assignment `(x' := 2, y' := !y)` of `c1`. -/
def wAssignDead1 : SymbolicMDP.Assignment WitnessVar WitnessExpr
  | .x => .constX 2
  | .y => .negY

private theorem wAssignHit0_ne_dead0a : wAssignHit0 ≠ wAssignDead0a := by
  intro h; have := congrFun h .x; cases this

private theorem wAssignHit0_ne_dead0b : wAssignHit0 ≠ wAssignDead0b := by
  intro h; have := congrFun h .x; cases this

private theorem wAssignDead0a_ne_dead0b : wAssignDead0a ≠ wAssignDead0b := by
  intro h; have := congrFun h .y; cases this

private theorem wAssignHit1_ne_dead1 : wAssignHit1 ≠ wAssignDead1 := by
  intro h; have := congrFun h .x; cases this

private theorem half_add_quarter_add_quarter :
    (1 : ℝ≥0∞) / 2 + 1 / 4 + 1 / 4 = 1 := by
  have h1 : (1 : ℝ≥0∞) / 2 = 2 / 4 := by
    have : (2 : ℝ≥0∞) / 4 = (2 * 1) / (2 * 2) := by norm_num
    rw [this, ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
  rw [h1, ← ENNReal.add_div, ← ENNReal.add_div]
  have h4 : (2 : ℝ≥0∞) + 1 + 1 = 4 := by norm_num
  rw [h4, ENNReal.div_self (by simp) (by simp)]

private theorem quarter_add_three_quarters : (1 : ℝ≥0∞) / 4 + 3 / 4 = 1 := by
  rw [← ENNReal.add_div]
  have h4 : (1 : ℝ≥0∞) + 3 = 4 := by norm_num
  rw [h4, ENNReal.div_self (by simp) (by simp)]

/-- Non-degenerate symbolic MDP witness with `maxReachProb = 1/2`, `minReachProb = 1/4`,
and two distinct assignments in `c0` colliding at concrete state `(2, false)`. -/
noncomputable def witnessMDP :
    SymbolicMDP WitnessVar WitnessR WitnessBExpr WitnessExpr WitnessCmd where
  initVal := witnessVal 0 false
  evalBExpr b val :=
    match b with
    | .xEq0 => decide (val .x = 0)
    | .xEq1 => decide (val .x = 1)
  evalExpr {_v} e val :=
    match e with
    | .varX => val .x
    | .constX k => k
    | .varY => val .y
    | .constY b => b
    | .negY => !(val .y)
  idExpr
    | .x => .varX
    | .y => .varY
  evalExpr_id v val := by cases v <;> rfl
  cmdGuard
    | .c0 => .xEq0
    | .c1 => .xEq0
  cmdDist
    | .c0 => pmfOfThree wAssignHit0 wAssignDead0a wAssignDead0b
        wAssignHit0_ne_dead0a wAssignHit0_ne_dead0b wAssignDead0a_ne_dead0b
        (1 / 2) (1 / 4) (1 / 4) half_add_quarter_add_quarter
    | .c1 => pmfOfTwo wAssignHit1 wAssignDead1 wAssignHit1_ne_dead1
        (1 / 4) (3 / 4) quarter_add_three_quarters

/-- Non-degeneracy check: `wAssignDead0a` and `wAssignDead0b` are distinct assignments
that evaluate to the same concrete valuation `(2, false)` from `(0, false)`. -/
theorem witness_two_assignments_same_state :
    wAssignDead0a ≠ wAssignDead0b ∧
      witnessMDP.evalAssign wAssignDead0a (witnessVal 0 false) =
        witnessMDP.evalAssign wAssignDead0b (witnessVal 0 false) := by
  refine ⟨wAssignDead0a_ne_dead0b, ?_⟩
  funext v
  simp only [SymbolicMDP.evalAssign_apply]
  cases v <;> rfl

/-- Transition distribution for `(0, some c0)` in `witnessPASG`. -/
noncomputable def witnessDistC0 : PMF (Fin 7) :=
  pmfOfThree (1 : Fin 7) 2 3 (by decide) (by decide) (by decide)
    (1 / 2) (1 / 4) (1 / 4) half_add_quarter_add_quarter

/-- Transition distribution for `(0, some c1)` in `witnessPASG`. -/
noncomputable def witnessDistC1 : PMF (Fin 7) :=
  pmfOfTwo (5 : Fin 7) 6 (by decide) (1 / 4) (3 / 4) quarter_add_three_quarters

/-- Concrete label map `L_c` for the 7-node `EXPL` PASG. -/
def witnessConcreteLabel : Fin 7 → SymbolicMDP.Val WitnessVar WitnessR
  | ⟨0, _⟩ => witnessVal 0 false
  | ⟨1, _⟩ => witnessVal 1 true
  | ⟨2, _⟩ => witnessVal 2 false
  | ⟨3, _⟩ => witnessVal 2 false
  | ⟨4, _⟩ => witnessVal 1 true
  | ⟨5, _⟩ => witnessVal 1 false
  | ⟨6, _⟩ => witnessVal 2 true

/-- Abstract label map `L_a` in `EXPL` tracking only `x` (`y` unconstrained). -/
def witnessAbstractLabel : Fin 7 → ExplAbs WitnessVar WitnessR
  | ⟨0, _⟩ => witnessAbsX 0
  | ⟨1, _⟩ => witnessAbsX 1
  | ⟨2, _⟩ => witnessAbsX 2
  | ⟨3, _⟩ => witnessAbsX 2
  | ⟨4, _⟩ => witnessAbsX 1
  | ⟨5, _⟩ => witnessAbsX 1
  | ⟨6, _⟩ => witnessAbsX 2

/-- Finished 7-node `EXPL` PASG for `witnessMDP.addTargetCmd .xEq1`. -/
noncomputable def witnessPASG :
    PASG (witnessMDP.addTargetCmd .xEq1) (explDomain WitnessVar WitnessR) (Fin 7) where
  nodes := Set.univ
  init := 0
  transEdges :=
    {(0, some .c0, witnessDistC0), (0, some .c1, witnessDistC1), (1, none, PMF.pure 4)}
  coverEdges := {(3, 2), (4, 1), (5, 1), (6, 2)}
  concreteLabel := witnessConcreteLabel
  abstractLabel := witnessAbstractLabel

private theorem half_ne_zero : (1 : ℝ≥0∞) / 2 ≠ 0 := by
  exact ne_of_gt (ENNReal.div_pos one_ne_zero (by simp))

private theorem quarter_ne_zero : (1 : ℝ≥0∞) / 4 ≠ 0 := by
  exact ne_of_gt (ENNReal.div_pos one_ne_zero (by simp))

private theorem three_quarters_ne_zero : (3 : ℝ≥0∞) / 4 ≠ 0 := by
  exact ne_of_gt (ENNReal.div_pos (by simp) (by simp))

private theorem witness_edgeConsistent_c0
    (P : PASG (witnessMDP.addTargetCmd .xEq1) (explDomain WitnessVar WitnessR) (Fin 7))
    (hnodes : (1 : Fin 7) ∈ P.nodes ∧ (2 : Fin 7) ∈ P.nodes ∧ (3 : Fin 7) ∈ P.nodes)
    (hconc : P.concreteLabel 0 = witnessVal 0 false ∧
      P.concreteLabel 1 = witnessVal 1 true ∧
      P.concreteLabel 2 = witnessVal 2 false ∧
      P.concreteLabel 3 = witnessVal 2 false)
    (habs : P.abstractLabel 0 = witnessAbsX 0 ∧
      witnessAbsX 1 ≤ P.abstractLabel 1 ∧
      witnessAbsX 2 ≤ P.abstractLabel 2 ∧
      witnessAbsX 2 ≤ P.abstractLabel 3) :
    P.EdgeConsistent 0 (some .c0) witnessDistC0 := by
  classical
  rw [P.edgeConsistent_iff]
  have h1s : (1 : Fin 7) ∈ witnessDistC0.support := by
    rw [PMF.mem_support_iff, witnessDistC0, pmfOfThree_apply_fst]; exact half_ne_zero
  have h2s : (2 : Fin 7) ∈ witnessDistC0.support := by
    rw [PMF.mem_support_iff, witnessDistC0, pmfOfThree_apply_snd]; exact quarter_ne_zero
  have h3s : (3 : Fin 7) ∈ witnessDistC0.support := by
    rw [PMF.mem_support_iff, witnessDistC0, pmfOfThree_apply_thd]; exact quarter_ne_zero
  have ha1s : wAssignHit0 ∈ ((witnessMDP.addTargetCmd .xEq1).cmdDist (some .c0)).support := by
    rw [PMF.mem_support_iff, SymbolicMDP.addTargetCmd_cmdDist_some]
    dsimp [witnessMDP]
    rw [pmfOfThree_apply_fst]; exact half_ne_zero
  have ha2s : wAssignDead0a ∈ ((witnessMDP.addTargetCmd .xEq1).cmdDist (some .c0)).support := by
    rw [PMF.mem_support_iff, SymbolicMDP.addTargetCmd_cmdDist_some]
    dsimp [witnessMDP]
    rw [pmfOfThree_apply_snd]; exact quarter_ne_zero
  have ha3s : wAssignDead0b ∈ ((witnessMDP.addTargetCmd .xEq1).cmdDist (some .c0)).support := by
    rw [PMF.mem_support_iff, SymbolicMDP.addTargetCmd_cmdDist_some]
    dsimp [witnessMDP]
    rw [pmfOfThree_apply_thd]; exact quarter_ne_zero
  have ha_cases : ∀ a ∈ ((witnessMDP.addTargetCmd .xEq1).cmdDist (some .c0)).support,
      a = wAssignHit0 ∨ a = wAssignDead0a ∨ a = wAssignDead0b := by
    intro a ha
    by_contra hnone
    push Not at hnone
    have h0 : (witnessMDP.addTargetCmd .xEq1).cmdDist (some .c0) a = 0 := by
      rw [SymbolicMDP.addTargetCmd_cmdDist_some]
      dsimp [witnessMDP]
      exact pmfOfThree_apply_of_ne _ _ _ _ _ _ _ _ _ _ hnone.1 hnone.2.1 hnone.2.2
    exact ((PMF.mem_support_iff _ _).mp ha) h0
  have hm_cases : ∀ m ∈ witnessDistC0.support, m = 1 ∨ m = 2 ∨ m = 3 := by
    intro m hm
    by_contra hnone
    push Not at hnone
    have h0 : witnessDistC0 m = 0 :=
      pmfOfThree_apply_of_ne _ _ _ _ _ _ _ _ _ _ hnone.1 hnone.2.1 hnone.2.2
    exact ((PMF.mem_support_iff _ _).mp hm) h0
  let toFun : { a // a ∈ ((witnessMDP.addTargetCmd .xEq1).cmdDist (some .c0)).support } →
      { m // m ∈ witnessDistC0.support } := fun a =>
    if a.1 = wAssignHit0 then ⟨1, h1s⟩
    else if a.1 = wAssignDead0a then ⟨2, h2s⟩
    else ⟨3, h3s⟩
  let invFun : { m // m ∈ witnessDistC0.support } →
      { a // a ∈ ((witnessMDP.addTargetCmd .xEq1).cmdDist (some .c0)).support } := fun m =>
    if m.1 = 1 then ⟨wAssignHit0, ha1s⟩
    else if m.1 = 2 then ⟨wAssignDead0a, ha2s⟩
    else ⟨wAssignDead0b, ha3s⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro ⟨a, ha⟩
    rcases ha_cases a ha with rfl | rfl | rfl
    · apply Subtype.ext; simp [toFun, invFun]
    · apply Subtype.ext; simp [toFun, invFun, wAssignHit0_ne_dead0a.symm]
    · apply Subtype.ext
      simp [toFun, invFun, wAssignHit0_ne_dead0b.symm, wAssignDead0a_ne_dead0b.symm]
  have hright : Function.RightInverse invFun toFun := by
    intro ⟨m, hm⟩
    rcases hm_cases m hm with rfl | rfl | rfl
    · apply Subtype.ext; simp [toFun, invFun]
    · apply Subtype.ext; simp [toFun, invFun, wAssignHit0_ne_dead0a.symm]
    · apply Subtype.ext
      simp [toFun, invFun, wAssignHit0_ne_dead0b.symm, wAssignDead0a_ne_dead0b.symm]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun ⟨a, ha⟩ => ?_⟩
  rcases ha_cases a ha with rfl | rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [Equiv.coe_fn_mk, toFun]
      simp only [↓reduceIte, witnessDistC0, pmfOfThree_apply_fst,
        SymbolicMDP.addTargetCmd_cmdDist_some]
      dsimp [witnessMDP]
      rw [pmfOfThree_apply_fst]
    · simpa [toFun] using hnodes.1
    · simp only [Equiv.coe_fn_mk, toFun, ↓reduceIte, hconc.2.1, hconc.1,
        SymbolicMDP.addTargetCmd_evalAssign]
      funext v; simp only [SymbolicMDP.evalAssign_apply]; cases v <;> rfl
    · simp only [Equiv.coe_fn_mk, toFun, ↓reduceIte]
      refine le_trans ?_ habs.2.1
      rw [AbstractDomain.evalAssignAbs_le_iff]
      intro s _
      rw [SymbolicMDP.addTargetCmd_evalAssign, witnessAbsX, explDomain_gamma_pval]
      intro v r hr
      simp only [SymbolicMDP.evalAssign_apply]
      cases v with | x => cases hr; rfl | y => cases hr
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [Equiv.coe_fn_mk, toFun]
      simp only [wAssignHit0_ne_dead0a.symm, ↓reduceIte, witnessDistC0, pmfOfThree_apply_snd,
        SymbolicMDP.addTargetCmd_cmdDist_some]
      dsimp [witnessMDP]
      rw [pmfOfThree_apply_snd]
    · simpa [toFun, wAssignHit0_ne_dead0a.symm] using hnodes.2.1
    · simp only [Equiv.coe_fn_mk, toFun, wAssignHit0_ne_dead0a.symm, ↓reduceIte,
        hconc.2.2.1, hconc.1, SymbolicMDP.addTargetCmd_evalAssign]
      funext v; simp only [SymbolicMDP.evalAssign_apply]; cases v <;> rfl
    · simp only [Equiv.coe_fn_mk, toFun, wAssignHit0_ne_dead0a.symm, ↓reduceIte]
      refine le_trans ?_ habs.2.2.1
      rw [AbstractDomain.evalAssignAbs_le_iff]
      intro s _
      rw [SymbolicMDP.addTargetCmd_evalAssign, witnessAbsX, explDomain_gamma_pval]
      intro v r hr
      simp only [SymbolicMDP.evalAssign_apply]
      cases v with | x => cases hr; rfl | y => cases hr
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [Equiv.coe_fn_mk, toFun]
      simp only [wAssignHit0_ne_dead0b.symm, wAssignDead0a_ne_dead0b.symm, ↓reduceIte,
        witnessDistC0, pmfOfThree_apply_thd, SymbolicMDP.addTargetCmd_cmdDist_some]
      dsimp [witnessMDP]
      rw [pmfOfThree_apply_thd]
    · simpa [toFun, wAssignHit0_ne_dead0b.symm, wAssignDead0a_ne_dead0b.symm] using hnodes.2.2
    · simp only [Equiv.coe_fn_mk, toFun, wAssignHit0_ne_dead0b.symm,
        wAssignDead0a_ne_dead0b.symm, ↓reduceIte, hconc.2.2.2, hconc.1,
        SymbolicMDP.addTargetCmd_evalAssign]
      funext v; simp only [SymbolicMDP.evalAssign_apply]; cases v <;> rfl
    · simp only [Equiv.coe_fn_mk, toFun, wAssignHit0_ne_dead0b.symm,
        wAssignDead0a_ne_dead0b.symm, ↓reduceIte]
      refine le_trans ?_ habs.2.2.2
      rw [AbstractDomain.evalAssignAbs_le_iff]
      intro s _
      rw [SymbolicMDP.addTargetCmd_evalAssign, witnessAbsX, explDomain_gamma_pval]
      intro v r hr
      simp only [SymbolicMDP.evalAssign_apply]
      cases v with | x => cases hr; rfl | y => cases hr

private theorem witness_edgeConsistent_c1
    (P : PASG (witnessMDP.addTargetCmd .xEq1) (explDomain WitnessVar WitnessR) (Fin 7))
    (hnodes : (5 : Fin 7) ∈ P.nodes ∧ (6 : Fin 7) ∈ P.nodes)
    (hconc : P.concreteLabel 0 = witnessVal 0 false ∧
      P.concreteLabel 5 = witnessVal 1 false ∧
      P.concreteLabel 6 = witnessVal 2 true)
    (habs : witnessAbsX 1 ≤ P.abstractLabel 5 ∧ witnessAbsX 2 ≤ P.abstractLabel 6) :
    P.EdgeConsistent 0 (some .c1) witnessDistC1 := by
  classical
  rw [P.edgeConsistent_iff]
  have h5s : (5 : Fin 7) ∈ witnessDistC1.support := by
    rw [PMF.mem_support_iff, witnessDistC1, pmfOfTwo_apply_fst]; exact quarter_ne_zero
  have h6s : (6 : Fin 7) ∈ witnessDistC1.support := by
    rw [PMF.mem_support_iff, witnessDistC1, pmfOfTwo_apply_snd]; exact three_quarters_ne_zero
  have ha1s : wAssignHit1 ∈ ((witnessMDP.addTargetCmd .xEq1).cmdDist (some .c1)).support := by
    rw [PMF.mem_support_iff, SymbolicMDP.addTargetCmd_cmdDist_some]
    dsimp [witnessMDP]
    rw [pmfOfTwo_apply_fst]; exact quarter_ne_zero
  have ha2s : wAssignDead1 ∈ ((witnessMDP.addTargetCmd .xEq1).cmdDist (some .c1)).support := by
    rw [PMF.mem_support_iff, SymbolicMDP.addTargetCmd_cmdDist_some]
    dsimp [witnessMDP]
    rw [pmfOfTwo_apply_snd]; exact three_quarters_ne_zero
  have ha_cases : ∀ a ∈ ((witnessMDP.addTargetCmd .xEq1).cmdDist (some .c1)).support,
      a = wAssignHit1 ∨ a = wAssignDead1 := by
    intro a ha
    by_contra hnone
    push Not at hnone
    have h0 : (witnessMDP.addTargetCmd .xEq1).cmdDist (some .c1) a = 0 := by
      rw [SymbolicMDP.addTargetCmd_cmdDist_some]
      dsimp [witnessMDP]
      exact pmfOfTwo_apply_of_ne _ _ _ _ _ _ hnone.1 hnone.2
    exact ((PMF.mem_support_iff _ _).mp ha) h0
  have hm_cases : ∀ m ∈ witnessDistC1.support, m = 5 ∨ m = 6 := by
    intro m hm
    by_contra hnone
    push Not at hnone
    have h0 : witnessDistC1 m = 0 := pmfOfTwo_apply_of_ne _ _ _ _ _ _ hnone.1 hnone.2
    exact ((PMF.mem_support_iff _ _).mp hm) h0
  let toFun : { a // a ∈ ((witnessMDP.addTargetCmd .xEq1).cmdDist (some .c1)).support } →
      { m // m ∈ witnessDistC1.support } := fun a =>
    if a.1 = wAssignHit1 then ⟨5, h5s⟩ else ⟨6, h6s⟩
  let invFun : { m // m ∈ witnessDistC1.support } →
      { a // a ∈ ((witnessMDP.addTargetCmd .xEq1).cmdDist (some .c1)).support } := fun m =>
    if m.1 = 5 then ⟨wAssignHit1, ha1s⟩ else ⟨wAssignDead1, ha2s⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro ⟨a, ha⟩
    rcases ha_cases a ha with rfl | rfl
    · apply Subtype.ext; simp [toFun, invFun]
    · apply Subtype.ext; simp [toFun, invFun, wAssignHit1_ne_dead1.symm]
  have hright : Function.RightInverse invFun toFun := by
    intro ⟨m, hm⟩
    rcases hm_cases m hm with rfl | rfl
    · apply Subtype.ext; simp [toFun, invFun]
    · apply Subtype.ext; simp [toFun, invFun, wAssignHit1_ne_dead1.symm]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun ⟨a, ha⟩ => ?_⟩
  rcases ha_cases a ha with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [Equiv.coe_fn_mk, toFun]
      simp only [↓reduceIte, witnessDistC1, pmfOfTwo_apply_fst,
        SymbolicMDP.addTargetCmd_cmdDist_some]
      dsimp [witnessMDP]
      rw [pmfOfTwo_apply_fst]
    · simpa [toFun] using hnodes.1
    · simp only [Equiv.coe_fn_mk, toFun, ↓reduceIte, hconc.2.1, hconc.1,
        SymbolicMDP.addTargetCmd_evalAssign]
      funext v; simp only [SymbolicMDP.evalAssign_apply]; cases v <;> rfl
    · simp only [Equiv.coe_fn_mk, toFun, ↓reduceIte]
      refine le_trans ?_ habs.1
      rw [AbstractDomain.evalAssignAbs_le_iff]
      intro s _
      rw [SymbolicMDP.addTargetCmd_evalAssign, witnessAbsX, explDomain_gamma_pval]
      intro v r hr
      simp only [SymbolicMDP.evalAssign_apply]
      cases v with | x => cases hr; rfl | y => cases hr
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [Equiv.coe_fn_mk, toFun]
      simp only [wAssignHit1_ne_dead1.symm, ↓reduceIte, witnessDistC1, pmfOfTwo_apply_snd,
        SymbolicMDP.addTargetCmd_cmdDist_some]
      dsimp [witnessMDP]
      rw [pmfOfTwo_apply_snd]
    · simpa [toFun, wAssignHit1_ne_dead1.symm] using hnodes.2
    · simp only [Equiv.coe_fn_mk, toFun, wAssignHit1_ne_dead1.symm, ↓reduceIte,
        hconc.2.2, hconc.1, SymbolicMDP.addTargetCmd_evalAssign]
      funext v; simp only [SymbolicMDP.evalAssign_apply]; cases v <;> rfl
    · simp only [Equiv.coe_fn_mk, toFun, wAssignHit1_ne_dead1.symm, ↓reduceIte]
      refine le_trans ?_ habs.2
      rw [AbstractDomain.evalAssignAbs_le_iff]
      intro s _
      rw [SymbolicMDP.addTargetCmd_evalAssign, witnessAbsX, explDomain_gamma_pval]
      intro v r hr
      simp only [SymbolicMDP.evalAssign_apply]
      cases v with | x => cases hr; rfl | y => cases hr

private theorem witness_edgeConsistent_target
    (P : PASG (witnessMDP.addTargetCmd .xEq1) (explDomain WitnessVar WitnessR) (Fin 7))
    (h4 : (4 : Fin 7) ∈ P.nodes)
    (hconc : P.concreteLabel 1 = witnessVal 1 true ∧ P.concreteLabel 4 = witnessVal 1 true)
    (habs : P.abstractLabel 1 = witnessAbsX 1 ∧ witnessAbsX 1 ≤ P.abstractLabel 4) :
    P.EdgeConsistent 1 none (PMF.pure 4) := by
  rw [P.edgeConsistent_iff]
  have h4s : (4 : Fin 7) ∈ (PMF.pure (4 : Fin 7)).support := by simp
  have hids : witnessMDP.idAssign ∈ ((witnessMDP.addTargetCmd .xEq1).cmdDist none).support := by
    rw [SymbolicMDP.addTargetCmd_cmdDist_none]; simp
  let toFun : { a // a ∈ ((witnessMDP.addTargetCmd .xEq1).cmdDist none).support } →
      { m // m ∈ (PMF.pure (4 : Fin 7)).support } := fun _ => ⟨4, h4s⟩
  let invFun : { m // m ∈ (PMF.pure (4 : Fin 7)).support } →
      { a // a ∈ ((witnessMDP.addTargetCmd .xEq1).cmdDist none).support } :=
    fun _ => ⟨witnessMDP.idAssign, hids⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro ⟨a, ha⟩
    apply Subtype.ext
    simp only [invFun]
    rw [SymbolicMDP.addTargetCmd_cmdDist_none, PMF.mem_support_pure_iff] at ha
    exact ha.symm
  have hright : Function.RightInverse invFun toFun := by
    intro ⟨m, hm⟩
    apply Subtype.ext
    simp only [toFun]
    rw [PMF.mem_support_pure_iff] at hm
    exact hm.symm
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun ⟨a, ha⟩ => ?_⟩
  rw [SymbolicMDP.addTargetCmd_cmdDist_none, PMF.mem_support_pure_iff] at ha
  subst ha
  refine ⟨?_, h4, ?_, ?_⟩
  · simp [toFun, SymbolicMDP.addTargetCmd_cmdDist_none]
  · simp only [Equiv.coe_fn_mk, toFun, hconc.2, hconc.1, SymbolicMDP.addTargetCmd_evalAssign,
      SymbolicMDP.evalAssign_idAssign]
  · simp only [Equiv.coe_fn_mk, toFun]
    refine le_trans ?_ habs.2
    rw [AbstractDomain.evalAssignAbs_le_iff]
    intro s hs
    rw [SymbolicMDP.addTargetCmd_evalAssign, SymbolicMDP.evalAssign_idAssign]
    rwa [habs.1] at hs

private theorem mem_gamma_witnessAbsX (k : Fin 3) (y : Bool) :
    witnessVal k y ∈ (explDomain WitnessVar WitnessR).gamma (witnessAbsX k) := by
  rw [witnessAbsX, explDomain_gamma_pval]
  intro v r hr
  cases v with
  | x => cases hr; rfl
  | y => cases hr

private theorem witness_a2_of_absX {k : Fin 3} {y : Bool} (c : Option WitnessCmd) :
    (explDomain WitnessVar WitnessR).evalBExprAbs (witnessMDP.addTargetCmd .xEq1)
      ((witnessMDP.addTargetCmd .xEq1).cmdGuard c) (witnessAbsX k) =
      ThreeVal.ofBool ((witnessMDP.addTargetCmd .xEq1).evalBExpr
        ((witnessMDP.addTargetCmd .xEq1).cmdGuard c) (witnessVal k y)) := by
  have hmem := mem_gamma_witnessAbsX k y
  rw [(explDomain WitnessVar WitnessR).evalBExprAbs_eq_ofBool_iff _ hmem]
  intro s' hs'
  rw [witnessAbsX, explDomain_gamma_pval] at hs'
  have hsx : s' .x = k := hs' .x k rfl
  rw [SymbolicMDP.addTargetCmd_evalBExpr]
  cases c with
  | none =>
    rw [SymbolicMDP.addTargetCmd_cmdGuard_none]
    dsimp [witnessMDP, witnessVal]
    rw [hsx]; rfl
  | some c₀ =>
    rw [SymbolicMDP.addTargetCmd_cmdGuard_some]
    cases c₀ <;> (dsimp [witnessMDP, witnessVal]; rw [hsx]; rfl)

/-- Joint-hypothesis non-vacuity witness for Lemma 1 (`abstract_enabledness`), Lemma 2
(`upper_soundness`), Lemma 3 (`lower_soundness`), and Theorem 1 (`bi_soundness`):
`witnessPASG` is a well-labeled finished `EXPL` PASG for `witnessMDP.addTargetCmd .xEq1`
with covering edges merging genuinely distinct concrete states. -/
theorem witnessPASG_wellLabeled_and_finished :
    witnessPASG.WellLabeled ∧ witnessPASG.Finished ∧
      ((5 : Fin 7), (1 : Fin 7)) ∈ witnessPASG.coverEdges ∧
      witnessPASG.concreteLabel 5 ≠ witnessPASG.concreteLabel 1 := by
  have hwl : witnessPASG.WellLabeled := {
    init_mem := trivial
    init_concrete := by rw [SymbolicMDP.addTargetCmd_initVal]; rfl
    trans_src_mem := fun _ => trivial
    trans_functional := by
      intro n c d₁ d₂ h₁ h₂
      simp only [witnessPASG, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases h₂ with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;>
        first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
    cover_mem := fun _ => ⟨trivial, trivial⟩
    cover_functional := by
      intro n n₁ n₂ h₁ h₂
      simp only [witnessPASG, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h₂ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        first | rfl | (cases h1)
    a1 := by
      intro n _
      fin_cases n
      all_goals
        dsimp [witnessPASG, witnessConcreteLabel, witnessAbstractLabel, witnessAbsX]
        rw [explDomain_gamma_pval]
        intro v r hr; cases v with | x => cases hr; rfl | y => cases hr
    a2 := by
      intro n _ c
      fin_cases n <;> exact witness_a2_of_absX c
    b1 := by
      intro n c d h
      simp only [witnessPASG, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [SymbolicMDP.cmdEnabled_iff, SymbolicMDP.addTargetCmd_evalBExpr,
          SymbolicMDP.addTargetCmd_cmdGuard_some]; rfl
      · rw [SymbolicMDP.cmdEnabled_iff, SymbolicMDP.addTargetCmd_evalBExpr,
          SymbolicMDP.addTargetCmd_cmdGuard_some]; rfl
      · rw [SymbolicMDP.cmdEnabled_iff, SymbolicMDP.addTargetCmd_evalBExpr,
          SymbolicMDP.addTargetCmd_cmdGuard_none]; rfl
    b2 := by
      intro n c d h
      simp only [witnessPASG, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact witness_edgeConsistent_c0 witnessPASG ⟨trivial, trivial, trivial⟩
          ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, le_rfl, le_rfl, le_rfl⟩
      · exact witness_edgeConsistent_c1 witnessPASG ⟨trivial, trivial⟩
          ⟨rfl, rfl, rfl⟩ ⟨le_rfl, le_rfl⟩
      · exact witness_edgeConsistent_target witnessPASG trivial ⟨rfl, rfl⟩ ⟨rfl, le_rfl⟩
    c1 := by
      intro n n' h
      simp only [witnessPASG, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        dsimp [witnessPASG, witnessConcreteLabel, witnessAbstractLabel, witnessAbsX]
        rw [explDomain_gamma_pval]
        intro v r hr; cases v with | x => cases hr; rfl | y => cases hr
    c2 := by
      intro n n' h
      simp only [witnessPASG, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact le_rfl
    c3 := by
      intro n n' h hcov
      simp only [witnessPASG, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases (witnessPASG.isCovered_iff n').mp hcov with ⟨m, hm⟩
      simp only [witnessPASG, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    d1 := by
      intro n _ n' _ hne hconc
      have hcov : ∀ m : Fin 7, m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 → witnessPASG.IsCovered m := by
        rintro m (rfl | rfl | rfl | rfl) <;> rw [witnessPASG.isCovered_iff]
        · exact ⟨2, by simp [witnessPASG]⟩
        · exact ⟨1, by simp [witnessPASG]⟩
        · exact ⟨1, by simp [witnessPASG]⟩
        · exact ⟨2, by simp [witnessPASG]⟩
      by_cases hn : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6
      · exact Or.inl (hcov n hn)
      · by_cases hn' : n' = 3 ∨ n' = 4 ∨ n' = 5 ∨ n' = 6
        · exact Or.inr (hcov n' hn')
        · exfalso
          have hx := congrFun hconc .x
          fin_cases n <;> fin_cases n' <;>
            simp_all [witnessPASG, witnessConcreteLabel, witnessVal]
  }
  have hfin : witnessPASG.Finished := by
    rw [witnessPASG.finished_iff]
    intro n _ hnc c hc
    fin_cases n
    · cases c with
      | none =>
        rw [SymbolicMDP.cmdEnabled_iff, SymbolicMDP.addTargetCmd_evalBExpr,
          SymbolicMDP.addTargetCmd_cmdGuard_none] at hc; cases hc
      | some c₀ =>
        cases c₀
        · exact ⟨witnessDistC0, by simp [witnessPASG]⟩
        · exact ⟨witnessDistC1, by simp [witnessPASG]⟩
    · cases c with
      | none => exact ⟨PMF.pure 4, by simp [witnessPASG]⟩
      | some c₀ =>
        cases c₀ <;> (rw [SymbolicMDP.cmdEnabled_iff, SymbolicMDP.addTargetCmd_evalBExpr,
          SymbolicMDP.addTargetCmd_cmdGuard_some] at hc; cases hc)
    · cases c with
      | none =>
        rw [SymbolicMDP.cmdEnabled_iff, SymbolicMDP.addTargetCmd_evalBExpr,
          SymbolicMDP.addTargetCmd_cmdGuard_none] at hc; cases hc
      | some c₀ =>
        cases c₀ <;> (rw [SymbolicMDP.cmdEnabled_iff, SymbolicMDP.addTargetCmd_evalBExpr,
          SymbolicMDP.addTargetCmd_cmdGuard_some] at hc; cases hc)
    · exact (hnc ((witnessPASG.isCovered_iff _).mpr ⟨2, by simp [witnessPASG]⟩)).elim
    · exact (hnc ((witnessPASG.isCovered_iff _).mpr ⟨1, by simp [witnessPASG]⟩)).elim
    · exact (hnc ((witnessPASG.isCovered_iff _).mpr ⟨1, by simp [witnessPASG]⟩)).elim
    · exact (hnc ((witnessPASG.isCovered_iff _).mpr ⟨2, by simp [witnessPASG]⟩)).elim
  have hcov51 : ((5 : Fin 7), (1 : Fin 7)) ∈ witnessPASG.coverEdges := by simp [witnessPASG]
  have hne51 : witnessPASG.concreteLabel 5 ≠ witnessPASG.concreteLabel 1 := by
    intro h
    have hy := congrFun h .y
    cases hy
  exact ⟨hwl, hfin, hcov51, hne51⟩

private theorem tsum_witnessDistC0_mul (f : Fin 7 → ℝ≥0∞) :
    (∑' m : Fin 7, witnessDistC0 m * f m) =
      (1 / 2) * f 1 + (1 / 4) * f 2 + (1 / 4) * f 3 := by
  rw [tsum_fintype]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have h0 : witnessDistC0 0 = 0 := pmfOfThree_apply_of_ne _ _ _ _ _ _ _ _ _ _
    (by decide) (by decide) (by decide)
  have h1 : witnessDistC0 1 = 1 / 2 := pmfOfThree_apply_fst _ _ _ _ _ _ _ _ _ _
  have h2 : witnessDistC0 2 = 1 / 4 := pmfOfThree_apply_snd _ _ _ _ _ _ _ _ _ _
  have h3 : witnessDistC0 3 = 1 / 4 := pmfOfThree_apply_thd _ _ _ _ _ _ _ _ _ _
  have h4 : witnessDistC0 4 = 0 := pmfOfThree_apply_of_ne _ _ _ _ _ _ _ _ _ _
    (by decide) (by decide) (by decide)
  have h5 : witnessDistC0 5 = 0 := pmfOfThree_apply_of_ne _ _ _ _ _ _ _ _ _ _
    (by decide) (by decide) (by decide)
  have h6 : witnessDistC0 6 = 0 := pmfOfThree_apply_of_ne _ _ _ _ _ _ _ _ _ _
    (by decide) (by decide) (by decide)
  have hf : ∀ k : Fin 7, witnessDistC0 k =
      if k = 1 then 1 / 2 else if k = 2 then 1 / 4 else if k = 3 then 1 / 4 else 0 := by
    intro k; fin_cases k <;> simp [h0, h1, h2, h3, h4, h5, h6]
  simp [hf, add_assoc]

private theorem tsum_witnessDistC1_mul (f : Fin 7 → ℝ≥0∞) :
    (∑' m : Fin 7, witnessDistC1 m * f m) =
      (1 / 4) * f 5 + (3 / 4) * f 6 := by
  rw [tsum_fintype]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have h5 : witnessDistC1 5 = 1 / 4 := pmfOfTwo_apply_fst _ _ _ _ _ _
  have h6 : witnessDistC1 6 = 3 / 4 := pmfOfTwo_apply_snd _ _ _ _ _ _
  have hne : ∀ k : Fin 7, k ≠ 5 → k ≠ 6 → witnessDistC1 k = 0 :=
    fun k hk5 hk6 => pmfOfTwo_apply_of_ne _ _ _ _ _ _ hk5 hk6
  have hf : ∀ k : Fin 7, witnessDistC1 k =
      if k = 5 then 1 / 4 else if k = 6 then 3 / 4 else 0 := by
    intro k; fin_cases k
    · exact hne 0 (by decide) (by decide)
    · exact hne 1 (by decide) (by decide)
    · exact hne 2 (by decide) (by decide)
    · exact hne 3 (by decide) (by decide)
    · exact hne 4 (by decide) (by decide)
    · simp [h5]
    · simp [h6]
  simp [hf]

/-- Concrete multi-step BRTDP + PASG construction witness (`main.tex:319-332, 479-509`),
exercising expansion, covering, refinement (`refineLabel`), cover removal (`removeCover`),
Bellman backups (`bellmanUpdateU`/`bellmanUpdateL`), and cover propagation
(`coverUpdateU`/`coverUpdateL`), yielding tight convergence `L(0) = 1/2 = U(0)` and hence
proving `witnessMDP.toMDP.maxReachProb (witnessMDP.targetStates .xEq1) = 1/2` via
Theorem 2 (`bi_brtdp_soundness`). -/
theorem witnessBRTDP_soundness_witness :
    ∃ st : BRTDPState (witnessMDP.addTargetCmd .xEq1) (explDomain WitnessVar WitnessR) (Fin 7),
      BRTDPReachable .xEq1 (0 : Fin 7) st ∧
      st.lower st.pasg.init = 1 / 2 ∧
      st.upper st.pasg.init = 1 / 2 ∧
      witnessMDP.toMDP.maxReachProb (witnessMDP.targetStates .xEq1) = 1 / 2 := by
  let M' := witnessMDP.addTargetCmd .xEq1
  let D := explDomain WitnessVar WitnessR
  let st0 : BRTDPState M' D (Fin 7) := BRTDPState.init 0
  -- Step 1: Expand node 0, strengthening L_a(0) to `witnessAbsX 0`, creating fresh children
  -- `{1, 2, 3, 5, 6}` with `L_a = ⊤`, `U = 1`, `L = 0`.
  let st1 : BRTDPState M' D (Fin 7) := {
    pasg := {
      nodes := {0, 1, 2, 3, 5, 6}
      init := 0
      transEdges := {(0, some .c0, witnessDistC0), (0, some .c1, witnessDistC1)}
      coverEdges := ∅
      concreteLabel := witnessConcreteLabel
      abstractLabel := fun n => if n = 0 then witnessAbsX 0 else ⊤
    }
    expanded := {0}
    upper := fun _ => 1
    lower := fun _ => 0
  }
  have hstep1 : BRTDPStep .xEq1 st0 st1 := by
    refine BRTDPStep.expand st0 st1 0 {1, 2, 3, 5, 6} (Set.mem_singleton 0)
      (by simp [st0])
      (by rw [PASG.isCovered_iff]; rintro ⟨m, hm⟩; exact hm) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Set.disjoint_left]
      intro m hm0 hmnew
      simp only [st0, BRTDPState.init_nodes, Set.mem_singleton_iff] at hm0
      subst hm0
      simp at hmnew
    · ext m; simp [st0, st1]; tauto
    · intro m hm
      simp only [st0, BRTDPState.init_nodes, Set.mem_singleton_iff] at hm; subst hm
      dsimp only [st1, st0, M']
      rw [BRTDPState.init_concreteLabel, SymbolicMDP.addTargetCmd_initVal]; rfl
    · intro m hm
      simp only [st0, BRTDPState.init_nodes, Set.mem_singleton_iff] at hm; subst hm
      rw [BRTDPState.init_abstractLabel]
      exact le_top
    · intro m hm
      simp only [st0, BRTDPState.init_nodes, Set.mem_singleton_iff] at hm; subst hm
      dsimp [st1, D, witnessConcreteLabel, witnessAbsX]
      rw [explDomain_gamma_pval]
      intro v r hr; cases v with | x => cases hr; rfl | y => cases hr
    · intro m hm
      have hne : m ≠ 0 := by
        intro h0; subst h0; simp at hm
      simp [st1, hne]
    · intro m _; exact ⟨rfl, rfl⟩
    · intro m _; exact ⟨rfl, rfl⟩
    · simp [st0, st1]
  -- Step 2: Expand target node 1, strengthening L_a(1) to `witnessAbsX 1` and creating child 4.
  let st2 : BRTDPState M' D (Fin 7) := {
    pasg := {
      nodes := Set.univ
      init := 0
      transEdges :=
        {(0, some .c0, witnessDistC0), (0, some .c1, witnessDistC1), (1, none, PMF.pure 4)}
      coverEdges := ∅
      concreteLabel := witnessConcreteLabel
      abstractLabel := fun n =>
        if n = 0 then witnessAbsX 0 else if n = 1 then witnessAbsX 1 else ⊤
    }
    expanded := {0, 1}
    upper := fun _ => 1
    lower := fun _ => 0
  }
  have hstep2 : BRTDPStep .xEq1 st1 st2 := by
    refine BRTDPStep.expand st1 st2 1 {4} (by simp [st1]) (by simp [st1])
      (by rw [PASG.isCovered_iff]; rintro ⟨m, hm⟩; exact hm) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Set.disjoint_left]
      intro m hm1 hm4
      rw [Set.mem_singleton_iff] at hm4
      subst hm4
      simp [st1] at hm1
    · ext m; fin_cases m <;> simp [st1, st2]
    · intro m _; rfl
    · intro m _
      by_cases h0 : m = 0
      · subst h0; exact le_rfl
      · by_cases h1 : m = 1
        · subst h1; exact le_top
        · simp [st1, st2, h0, h1]
    · intro m _
      by_cases h0 : m = 0
      · subst h0
        dsimp [st2, D, witnessConcreteLabel, witnessAbsX]
        rw [explDomain_gamma_pval]
        intro v r hr; cases v with | x => cases hr; rfl | y => cases hr
      · by_cases h1 : m = 1
        · subst h1
          dsimp [st2, D, witnessConcreteLabel, witnessAbsX]
          rw [explDomain_gamma_pval]
          intro v r hr; cases v with | x => cases hr; rfl | y => cases hr
        · simp [st2, h0, h1]
    · intro m hm
      rw [Set.mem_singleton_iff] at hm; subst hm; rfl
    · intro m _; exact ⟨rfl, rfl⟩
    · intro m _; exact ⟨rfl, rfl⟩
    · ext m; simp [st1, st2, or_comm]
  -- Step 3: Bellman lower update on target node 1 sets L(1) = 1.
  have hvalid1 : st2.pasg.NodeExpandedValid 1 := {
    a2 := fun c => witness_a2_of_absX c
    b1 := by
      intro c d h
      simp only [st2, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩
      · cases h0
      · cases h0
      · rw [SymbolicMDP.cmdEnabled_iff, SymbolicMDP.addTargetCmd_evalBExpr,
          SymbolicMDP.addTargetCmd_cmdGuard_none]; rfl
    b2 := by
      intro c d h
      simp only [st2, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩
      · cases h0
      · cases h0
      · exact witness_edgeConsistent_target st2.pasg trivial ⟨rfl, rfl⟩ ⟨rfl, le_top⟩
    complete := by
      intro c hc
      cases c with
      | none => exact ⟨PMF.pure 4, by simp [st2]⟩
      | some c₀ =>
        cases c₀ <;> (rw [SymbolicMDP.cmdEnabled_iff, SymbolicMDP.addTargetCmd_evalBExpr,
          SymbolicMDP.addTargetCmd_cmdGuard_some] at hc; cases hc)
  }
  let st3 : BRTDPState M' D (Fin 7) := {
    st2 with lower := Function.update st2.lower 1 (st2.pasg.bellmanOp .xEq1 st2.lower 1)
  }
  have hstep3 : BRTDPStep .xEq1 st2 st3 :=
    BRTDPStep.bellmanUpdateL st2 1 trivial (by simp [st2])
      (by rw [PASG.isCovered_iff]; rintro ⟨m, hm⟩; exact hm) hvalid1
  have hL3_1 : st3.lower 1 = 1 := by
    simp only [st3, Function.update_self]
    exact st2.pasg.bellmanOp_of_target .xEq1 st2.lower
      (by rw [SymbolicMDP.addTargetCmd_evalBExpr]; rfl)
  -- Step 4: Expand absorbing sink node 2, strengthening L_a(2) to `witnessAbsX 2`.
  let st4 : BRTDPState M' D (Fin 7) := {
    st3 with
    pasg := {
      st3.pasg with
      abstractLabel := fun n =>
        if n = 0 then witnessAbsX 0
        else if n = 1 then witnessAbsX 1
        else if n = 2 then witnessAbsX 2
        else ⊤
    }
    expanded := {0, 1, 2}
  }
  have hstep4 : BRTDPStep .xEq1 st3 st4 := by
    refine BRTDPStep.expand st3 st4 2 ∅ trivial (by simp [st3, st2])
      (by rw [PASG.isCovered_iff]; rintro ⟨m, hm⟩; exact hm) (Set.disjoint_empty _) rfl
      (by simp [st4, st3, st2]) (fun _ _ => rfl) ?_ ?_ (fun _ hm => hm.elim)
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ hm => hm.elim) ?_
    · intro m _
      fin_cases m <;> first | exact le_rfl | exact le_top
    · intro m _
      fin_cases m
      · dsimp [st4, D, witnessConcreteLabel, witnessAbsX]
        rw [explDomain_gamma_pval]; intro v r hr; cases v with | x => cases hr; rfl | y => cases hr
      · dsimp [st4, D, witnessConcreteLabel, witnessAbsX]
        rw [explDomain_gamma_pval]; intro v r hr; cases v with | x => cases hr; rfl | y => cases hr
      · dsimp [st4, D, witnessConcreteLabel, witnessAbsX]
        rw [explDomain_gamma_pval]; intro v r hr; cases v with | x => cases hr; rfl | y => cases hr
      · simp [st4]
      · simp [st4]
      · simp [st4]
      · simp [st4]
    · ext m; simp [st4, st3, st2]; tauto
  -- Step 5: Bellman upper update on absorbing sink node 2 sets U(2) = 0.
  have hvalid2 : st4.pasg.NodeExpandedValid 2 := {
    a2 := fun c => witness_a2_of_absX c
    b1 := by
      intro c d h
      simp only [st4, st3, st2, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> cases h0
    b2 := by
      intro c d h
      simp only [st4, st3, st2, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> cases h0
    complete := by
      intro c hc
      cases c with
      | none =>
        rw [SymbolicMDP.cmdEnabled_iff, SymbolicMDP.addTargetCmd_evalBExpr,
          SymbolicMDP.addTargetCmd_cmdGuard_none] at hc; cases hc
      | some c₀ =>
        cases c₀ <;> (rw [SymbolicMDP.cmdEnabled_iff, SymbolicMDP.addTargetCmd_evalBExpr,
          SymbolicMDP.addTargetCmd_cmdGuard_some] at hc; cases hc)
  }
  let st5 : BRTDPState M' D (Fin 7) := {
    st4 with upper := Function.update st4.upper 2 (st4.pasg.bellmanOp .xEq1 st4.upper 2)
  }
  have hstep5 : BRTDPStep .xEq1 st4 st5 :=
    BRTDPStep.bellmanUpdateU st4 2 trivial (by simp [st4])
      (by rw [PASG.isCovered_iff]; rintro ⟨m, hm⟩; exact hm) hvalid2
  have hU5_2 : st5.upper 2 = 0 := by
    simp only [st5, Function.update_self]
    rw [st4.pasg.bellmanOp_of_not_target .xEq1 st4.upper
      (by rw [SymbolicMDP.addTargetCmd_evalBExpr]; decide)]
    apply le_antisymm _ zero_le
    refine iSup_le fun c => iSup_le fun d => iSup_le fun hed => ?_
    simp only [st4, st3, st2, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hed
    rcases hed with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> cases h0
  -- Step 6–8: Cover 3 by 2, demonstrate removeCover & re-cover (refinement), then cover 5→1, 6→2.
  let st6 : BRTDPState M' D (Fin 7) := {
    st5 with
    pasg := {
      st5.pasg with
      coverEdges := st5.pasg.coverEdges ∪ {(3, 2)}
      abstractLabel := Function.update st5.pasg.abstractLabel 3 (witnessAbsX 2)
    }
  }
  have hstep6 : BRTDPStep .xEq1 st5 st6 :=
    BRTDPStep.cover st5 3 2 (witnessAbsX 2) trivial trivial (by decide)
      (by rw [PASG.isCovered_iff]; rintro ⟨m, hm⟩; exact hm)
      (mem_gamma_witnessAbsX 2 false) le_top le_rfl (mem_gamma_witnessAbsX 2 false)
  let st6a : BRTDPState M' D (Fin 7) := {
    st6 with
    pasg := { st6.pasg with coverEdges := st6.pasg.coverEdges \ {(3, 2)} }
  }
  have hstep6a : BRTDPStep .xEq1 st6 st6a :=
    BRTDPStep.removeCover st6 3 2 (by simp [st6])
  let st6b : BRTDPState M' D (Fin 7) := {
    st6a with
    pasg := {
      st6a.pasg with
      abstractLabel := Function.update st6a.pasg.abstractLabel 3 (witnessAbsX 2)
    }
  }
  have hstep6b : BRTDPStep .xEq1 st6a st6b :=
    BRTDPStep.refineLabel st6a 3 (witnessAbsX 2) trivial le_rfl (mem_gamma_witnessAbsX 2 false)
  let st6c : BRTDPState M' D (Fin 7) := {
    st6b with
    pasg := {
      st6b.pasg with
      coverEdges := st6b.pasg.coverEdges ∪ {(3, 2)}
      abstractLabel := Function.update st6b.pasg.abstractLabel 3 (witnessAbsX 2)
    }
  }
  have hstep6c : BRTDPStep .xEq1 st6b st6c :=
    BRTDPStep.cover st6b 3 2 (witnessAbsX 2) trivial trivial (by decide)
      (by rw [PASG.isCovered_iff]; rintro ⟨m, hm⟩; simp [st6b, st6a, st6, st5, st4, st3, st2] at hm)
      (by
        simp only [st6b, st6a, st6, st5, st4, st3, st2, D, witnessConcreteLabel,
          Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte]
        exact mem_gamma_witnessAbsX 2 false)
      le_rfl le_rfl (mem_gamma_witnessAbsX 2 false)
  let st7 : BRTDPState M' D (Fin 7) := {
    st6c with
    pasg := {
      st6c.pasg with
      coverEdges := st6c.pasg.coverEdges ∪ {(5, 1)}
      abstractLabel := Function.update st6c.pasg.abstractLabel 5 (witnessAbsX 1)
    }
  }
  have hstep7 : BRTDPStep .xEq1 st6c st7 :=
    BRTDPStep.cover st6c 5 1 (witnessAbsX 1) trivial trivial (by decide)
      (by rw [PASG.isCovered_iff]; rintro ⟨m, hm⟩;
          simp [st6c, st6b, st6a, st6, st5, st4, st3, st2] at hm)
      (by
        simp only [st6c, st6b, st6a, st6, st5, st4, st3, st2, D, witnessConcreteLabel,
          Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte]
        exact mem_gamma_witnessAbsX 1 false)
      le_top le_rfl (mem_gamma_witnessAbsX 1 false)
  let st8 : BRTDPState M' D (Fin 7) := {
    st7 with
    pasg := {
      st7.pasg with
      coverEdges := st7.pasg.coverEdges ∪ {(6, 2)}
      abstractLabel := Function.update st7.pasg.abstractLabel 6 (witnessAbsX 2)
    }
  }
  have hstep8 : BRTDPStep .xEq1 st7 st8 :=
    BRTDPStep.cover st7 6 2 (witnessAbsX 2) trivial trivial (by decide)
      (by rw [PASG.isCovered_iff]; rintro ⟨m, hm⟩;
          simp [st7, st6c, st6b, st6a, st6, st5, st4, st3, st2] at hm)
      (by
        simp only [st7, st6c, st6b, st6a, st6, st5, st4, st3, st2, D, witnessConcreteLabel,
          Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte]
        exact mem_gamma_witnessAbsX 2 true)
      le_top le_rfl (mem_gamma_witnessAbsX 2 true)
  -- Step 9–11: Cover-edge propagation U(3)←U(2)=0, L(5)←L(1)=1, U(6)←U(2)=0.
  let st9 : BRTDPState M' D (Fin 7) :=
    { st8 with upper := Function.update st8.upper 3 (st8.upper 2) }
  have hstep9 : BRTDPStep .xEq1 st8 st9 :=
    BRTDPStep.coverUpdateU st8 3 2 trivial trivial (by simp [st8, st7, st6c]) le_rfl
  let st10 : BRTDPState M' D (Fin 7) :=
    { st9 with lower := Function.update st9.lower 5 (st9.lower 1) }
  have hstep10 : BRTDPStep .xEq1 st9 st10 :=
    BRTDPStep.coverUpdateL st9 5 1 trivial trivial (by simp [st9, st8, st7]) le_rfl
  let st11 : BRTDPState M' D (Fin 7) :=
    { st10 with upper := Function.update st10.upper 6 (st10.upper 2) }
  have hstep11 : BRTDPStep .xEq1 st10 st11 :=
    BRTDPStep.coverUpdateU st10 6 2 trivial trivial (by simp [st10, st9, st8]) le_rfl
  -- Step 12–13: Bellman updates U(0) and L(0) both evaluate to 1/2!
  have hvalid0 : st11.pasg.NodeExpandedValid 0 := {
    a2 := fun c => witness_a2_of_absX c
    b1 := by
      intro c d h
      simp only [st11, st10, st9, st8, st7, st6c, st6b, st6a, st6, st5, st4, st3, st2,
        Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩
      · rw [SymbolicMDP.cmdEnabled_iff, SymbolicMDP.addTargetCmd_evalBExpr,
          SymbolicMDP.addTargetCmd_cmdGuard_some]; rfl
      · rw [SymbolicMDP.cmdEnabled_iff, SymbolicMDP.addTargetCmd_evalBExpr,
          SymbolicMDP.addTargetCmd_cmdGuard_some]; rfl
      · cases h0
    b2 := by
      intro c d h
      simp only [st11, st10, st9, st8, st7, st6c, st6b, st6a, st6, st5, st4, st3, st2,
        Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩
      · exact witness_edgeConsistent_c0 st11.pasg ⟨trivial, trivial, trivial⟩
          ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, le_rfl, le_rfl, le_rfl⟩
      · exact witness_edgeConsistent_c1 st11.pasg ⟨trivial, trivial⟩
          ⟨rfl, rfl, rfl⟩ ⟨le_rfl, le_rfl⟩
      · cases h0
    complete := by
      intro c hc
      cases c with
      | none =>
        rw [SymbolicMDP.cmdEnabled_iff, SymbolicMDP.addTargetCmd_evalBExpr,
          SymbolicMDP.addTargetCmd_cmdGuard_none] at hc; cases hc
      | some c₀ =>
        cases c₀
        · exact ⟨witnessDistC0, by simp [st11, st10, st9, st8, st7, st6c, st6b, st6a, st6, st5,
            st4, st3, st2]⟩
        · exact ⟨witnessDistC1, by simp [st11, st10, st9, st8, st7, st6c, st6b, st6a, st6, st5,
            st4, st3, st2]⟩
  }
  let st12 : BRTDPState M' D (Fin 7) := {
    st11 with upper := Function.update st11.upper 0 (st11.pasg.bellmanOp .xEq1 st11.upper 0)
  }
  have hstep12 : BRTDPStep .xEq1 st11 st12 :=
    BRTDPStep.bellmanUpdateU st11 0 trivial (by simp [st11, st10, st9, st8, st7, st6c, st6b, st6a,
      st6, st5, st4])
      (by rw [PASG.isCovered_iff]; rintro ⟨m, hm⟩;
          simp [st11, st10, st9, st8, st7, st6c, st6b, st6a, st6, st5, st4, st3, st2] at hm) hvalid0
  let st13 : BRTDPState M' D (Fin 7) := {
    st12 with lower := Function.update st12.lower 0 (st12.pasg.bellmanOp .xEq1 st12.lower 0)
  }
  have hstep13 : BRTDPStep .xEq1 st12 st13 :=
    BRTDPStep.bellmanUpdateL st12 0 trivial (by simp [st12, st11, st10, st9, st8, st7, st6c, st6b,
      st6a, st6, st5, st4])
      (by rw [PASG.isCovered_iff]; rintro ⟨m, hm⟩;
          simp [st12, st11, st10, st9, st8, st7, st6c, st6b, st6a, st6, st5, st4, st3, st2] at hm)
      hvalid0
  have hreach : BRTDPReachable .xEq1 (0 : Fin 7) st13 :=
    (brtdpReachable_iff _ _ _).mpr <|
      ((((((((((((Relation.ReflTransGen.single hstep1).tail hstep2).tail hstep3).tail hstep4).tail
        hstep5).tail hstep6).tail hstep6a).tail hstep6b).tail hstep6c).tail hstep7).tail
        hstep8).tail hstep9).tail hstep10 |>.tail hstep11 |>.tail hstep12 |>.tail hstep13
  have hquarter_le_half : (1 : ℝ≥0∞) / 4 ≤ 1 / 2 := by
    have h24 : (1 : ℝ≥0∞) / 2 = 2 / 4 := by
      have : (2 : ℝ≥0∞) / 4 = (2 * 1) / (2 * 2) := by norm_num
      rw [this, ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
    rw [h24]
    exact ENNReal.div_le_div_right (by norm_num) 4
  have hU13 : st13.upper 0 = 1 / 2 := by
    have hU11_1 : st11.upper 1 = 1 := rfl
    have hU11_2 : st11.upper 2 = 0 := hU5_2
    have hU11_3 : st11.upper 3 = 0 := hU5_2
    have hU11_5 : st11.upper 5 = 1 := rfl
    have hU11_6 : st11.upper 6 = 0 := hU5_2
    simp only [st13, st12, Function.update_self]
    rw [st11.pasg.bellmanOp_of_not_target .xEq1 st11.upper
      (by rw [SymbolicMDP.addTargetCmd_evalBExpr]; decide)]
    apply le_antisymm
    · refine iSup_le fun c => iSup_le fun d => iSup_le fun hed => ?_
      simp only [st11, st10, st9, st8, st7, st6c, st6b, st6a, st6, st5, st4, st3, st2,
        Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hed
      rcases hed with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩
      · rw [tsum_witnessDistC0_mul, hU11_1, hU11_2, hU11_3]; simp
      · rw [tsum_witnessDistC1_mul, hU11_5, hU11_6]; simpa using hquarter_le_half
      · cases h0
    · refine le_iSup_of_le (some .c0) (le_iSup_of_le witnessDistC0 (le_iSup_of_le
        (by simp [st11, st10, st9, st8, st7, st6c, st6b, st6a, st6, st5, st4, st3, st2]) ?_))
      rw [tsum_witnessDistC0_mul, hU11_1, hU11_2, hU11_3]; simp
  have hL13 : st13.lower 0 = 1 / 2 := by
    have hL12_1 : st12.lower 1 = 1 := hL3_1
    have hL12_2 : st12.lower 2 = 0 := rfl
    have hL12_3 : st12.lower 3 = 0 := rfl
    have hL12_5 : st12.lower 5 = 1 := hL3_1
    have hL12_6 : st12.lower 6 = 0 := rfl
    simp only [st13, Function.update_self]
    rw [st12.pasg.bellmanOp_of_not_target .xEq1 st12.lower
      (by rw [SymbolicMDP.addTargetCmd_evalBExpr]; decide)]
    apply le_antisymm
    · refine iSup_le fun c => iSup_le fun d => iSup_le fun hed => ?_
      simp only [st12, st11, st10, st9, st8, st7, st6c, st6b, st6a, st6, st5, st4, st3, st2,
        Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hed
      rcases hed with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩
      · rw [tsum_witnessDistC0_mul, hL12_1, hL12_2, hL12_3]; simp
      · rw [tsum_witnessDistC1_mul, hL12_5, hL12_6]; simpa using hquarter_le_half
      · cases h0
    · refine le_iSup_of_le (some .c0) (le_iSup_of_le witnessDistC0 (le_iSup_of_le
        (by simp [st12, st11, st10, st9, st8, st7, st6c, st6b, st6a, st6, st5, st4, st3, st2]) ?_))
      rw [tsum_witnessDistC0_mul, hL12_1, hL12_2, hL12_3]; simp
  have hbounds := bi_brtdp_soundness hreach
  have hmax : witnessMDP.toMDP.maxReachProb (witnessMDP.targetStates .xEq1) = 1 / 2 := by
    have h1 : st13.lower st13.pasg.init = 1 / 2 := hL13
    have h2 : st13.upper st13.pasg.init = 1 / 2 := hU13
    rw [h1, h2] at hbounds
    exact le_antisymm hbounds.2 hbounds.1
  exact ⟨st13, hreach, hL13, hU13, hmax⟩

/-- Exact maximal and minimal reachability probabilities on `witnessPASG` and `witnessMDP`:
both equal `1/2` (maximal) and `1/4` (minimal), confirming strict non-degeneracy
`0 < 1/4 < 1/2 < 1`. -/
theorem witnessPASG_reachProb_values :
    witnessPASG.toMDP.maxReachProb (witnessPASG.targetNodes .xEq1) = 1 / 2 ∧
      witnessMDP.toMDP.maxReachProb (witnessMDP.targetStates .xEq1) = 1 / 2 ∧
      witnessPASG.toMDP.minReachProb (witnessPASG.targetNodes .xEq1) = 1 / 4 ∧
      witnessMDP.toMDP.minReachProb (witnessMDP.targetStates .xEq1) = 1 / 4 := by
  obtain ⟨hwl, hfin, _, _⟩ := witnessPASG_wellLabeled_and_finished
  obtain ⟨_, _, _, _, hmax⟩ := witnessBRTDP_soundness_witness
  have hbi := PASG.bi_soundness hwl hfin
  have hmin : witnessMDP.toMDP.minReachProb (witnessMDP.targetStates .xEq1) = 1 / 4 := by
    classical
    have hdead : ∀ (σ : witnessMDP.toMDP.Strategy) (k : ℕ)
        (h : History (SymbolicMDP.Val WitnessVar WitnessR) WitnessCmd),
        h.last .x = 2 →
        witnessMDP.toMDP.reachProbWithin (witnessMDP.targetStates .xEq1) σ k h = 0 := by
      intro σ k h hx
      cases k with
      | zero =>
        refine MDP.reachProbWithin_zero_of_not_mem σ ?_
        rw [witnessMDP.mem_targetStates_iff]
        dsimp [witnessMDP]; rw [hx]; decide
      | succ k =>
        have hnt : h.last ∉ witnessMDP.targetStates .xEq1 := by
          rw [witnessMDP.mem_targetStates_iff]; dsimp [witnessMDP]; rw [hx]; decide
        rw [MDP.reachProbWithin_succ_of_not_mem σ k hnt]
        cases hch : σ.choose h with
        | none => rfl
        | some c =>
          exfalso
          have hen := (witnessMDP.toMDP_enabled_iff h.last c).mp (σ.enabled_of_choose h c hch)
          rw [witnessMDP.cmdEnabled_iff] at hen
          cases c <;> (dsimp [witnessMDP] at hen; rw [hx] at hen; cases hen)
    have h1step_c0 : ∀ (σ : witnessMDP.toMDP.Strategy) (k : ℕ),
        σ.choose (History.init witnessMDP.initVal) = some .c0 →
        witnessMDP.toMDP.reachProbWithin (witnessMDP.targetStates .xEq1) σ (k + 1)
          (History.init witnessMDP.initVal) = 1 / 2 := by
      intro σ k hch
      have hnt : (History.init (Act := WitnessCmd) witnessMDP.initVal).last ∉
          witnessMDP.targetStates .xEq1 := by
        rw [History.last_init, witnessMDP.mem_targetStates_iff]; decide
      rw [MDP.reachProbWithin_succ_of_not_mem σ k hnt, hch, History.last_init]
      dsimp only
      rw [witnessMDP.tsum_toMDP_trans_mul (by rw [witnessMDP.cmdEnabled_iff]; decide)]
      have hsupp : ∀ a : SymbolicMDP.Assignment WitnessVar WitnessExpr,
          witnessMDP.cmdDist .c0 a *
            witnessMDP.toMDP.reachProbWithin (witnessMDP.targetStates .xEq1) σ k
              ((History.init (Act := WitnessCmd) witnessMDP.initVal).snoc .c0
                (witnessMDP.evalAssign a witnessMDP.initVal)) =
          if a = wAssignHit0 then 1 / 2 else 0 := by
        intro a
        by_cases h1 : a = wAssignHit0
        · subst h1
          have ht : ((History.init (Act := WitnessCmd) witnessMDP.initVal).snoc .c0
              (witnessMDP.evalAssign wAssignHit0 witnessMDP.initVal)).last ∈
              witnessMDP.targetStates .xEq1 := by
            rw [History.last_snoc, witnessMDP.mem_targetStates_iff]
            dsimp [witnessMDP]; rw [SymbolicMDP.evalAssign_apply]; rfl
          rw [MDP.reachProbWithin_of_mem σ k ht, mul_one]
          dsimp [witnessMDP]
          rw [pmfOfThree_apply_fst]
          simp
        · by_cases h2 : a = wAssignDead0a
          · subst h2
            rw [hdead σ k _ (by rw [History.last_snoc, SymbolicMDP.evalAssign_apply]; rfl),
              mul_zero]
            simp [h1]
          · by_cases h3 : a = wAssignDead0b
            · subst h3
              rw [hdead σ k _ (by rw [History.last_snoc, SymbolicMDP.evalAssign_apply]; rfl),
                mul_zero]
              simp [h1]
            · have h0 : witnessMDP.cmdDist .c0 a = 0 := by
                dsimp [witnessMDP]
                exact pmfOfThree_apply_of_ne _ _ _ _ _ _ _ _ _ _ h1 h2 h3
              simp [h0, h1]
      simp_rw [hsupp, tsum_ite_eq]
    have h1step_c1 : ∀ (σ : witnessMDP.toMDP.Strategy) (k : ℕ),
        σ.choose (History.init witnessMDP.initVal) = some .c1 →
        witnessMDP.toMDP.reachProbWithin (witnessMDP.targetStates .xEq1) σ (k + 1)
          (History.init witnessMDP.initVal) = 1 / 4 := by
      intro σ k hch
      have hnt : (History.init (Act := WitnessCmd) witnessMDP.initVal).last ∉
          witnessMDP.targetStates .xEq1 := by
        rw [History.last_init, witnessMDP.mem_targetStates_iff]; decide
      rw [MDP.reachProbWithin_succ_of_not_mem σ k hnt, hch, History.last_init]
      dsimp only
      rw [witnessMDP.tsum_toMDP_trans_mul (by rw [witnessMDP.cmdEnabled_iff]; decide)]
      have hsupp : ∀ a : SymbolicMDP.Assignment WitnessVar WitnessExpr,
          witnessMDP.cmdDist .c1 a *
            witnessMDP.toMDP.reachProbWithin (witnessMDP.targetStates .xEq1) σ k
              ((History.init (Act := WitnessCmd) witnessMDP.initVal).snoc .c1
                (witnessMDP.evalAssign a witnessMDP.initVal)) =
          if a = wAssignHit1 then 1 / 4 else 0 := by
        intro a
        by_cases h1 : a = wAssignHit1
        · subst h1
          have ht : ((History.init (Act := WitnessCmd) witnessMDP.initVal).snoc .c1
              (witnessMDP.evalAssign wAssignHit1 witnessMDP.initVal)).last ∈
              witnessMDP.targetStates .xEq1 := by
            rw [History.last_snoc, witnessMDP.mem_targetStates_iff]
            dsimp [witnessMDP]; rw [SymbolicMDP.evalAssign_apply]; rfl
          rw [MDP.reachProbWithin_of_mem σ k ht, mul_one]
          dsimp [witnessMDP]
          rw [pmfOfTwo_apply_fst]
          simp
        · by_cases h2 : a = wAssignDead1
          · subst h2
            rw [hdead σ k _ (by rw [History.last_snoc, SymbolicMDP.evalAssign_apply]; rfl),
              mul_zero]
            simp [h1]
          · have h0 : witnessMDP.cmdDist .c1 a = 0 := by
              dsimp [witnessMDP]
              exact pmfOfTwo_apply_of_ne _ _ _ _ _ _ h1 h2
            simp [h0, h1]
      simp_rw [hsupp, tsum_ite_eq]
    have hquarter_le_half : (1 : ℝ≥0∞) / 4 ≤ 1 / 2 := by
      have h24 : (1 : ℝ≥0∞) / 2 = 2 / 4 := by
        have : (2 : ℝ≥0∞) / 4 = (2 * 1) / (2 * 2) := by norm_num
        rw [this, ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
      rw [h24]
      exact ENNReal.div_le_div_right (by norm_num) 4
    apply le_antisymm
    · let σ1 : witnessMDP.toMDP.Strategy := {
        choose := fun h => if h.last .x = 0 then some .c1 else none
        enabled_of_choose := by
          intro h c hc
          by_cases hx : h.last .x = 0
          · simp only [hx, ↓reduceIte, Option.some.injEq] at hc
            subst hc
            rw [witnessMDP.toMDP_enabled_iff, witnessMDP.cmdEnabled_iff]
            dsimp [witnessMDP]; rw [hx]; rfl
          · simp [hx] at hc
        isSome_of_exists_enabled := by
          intro h ⟨c, hc⟩
          rw [witnessMDP.toMDP_enabled_iff, witnessMDP.cmdEnabled_iff] at hc
          have hx : h.last .x = 0 := by
            cases c <;> (dsimp [witnessMDP] at hc; exact of_decide_eq_true hc)
          simp [hx]
      }
      refine le_trans (witnessMDP.toMDP.minReachProb_le _ σ1) ?_
      rw [MDP.reachProb_le_iff]
      intro k
      cases k with
      | zero =>
        rw [SymbolicMDP.toMDP_init, MDP.reachProbWithin_zero_of_not_mem σ1
          (by rw [History.last_init, witnessMDP.mem_targetStates_iff]; decide)]
        exact zero_le
      | succ k =>
        rw [SymbolicMDP.toMDP_init,
          h1step_c1 σ1 k (by simp [σ1, witnessMDP, witnessVal])]
    · rw [MDP.le_minReachProb_iff]
      intro σ
      have hsome := σ.isSome_of_exists_enabled (History.init witnessMDP.initVal)
        ⟨.c0, (witnessMDP.toMDP_enabled_iff _ _).mpr
          (by rw [History.last_init, witnessMDP.cmdEnabled_iff]; decide)⟩
      cases hch : σ.choose (History.init witnessMDP.initVal) with
      | none => simp [hch] at hsome
      | some c =>
        cases c with
        | c0 =>
          refine le_trans hquarter_le_half ?_
          rw [← h1step_c0 σ 0 hch]
          simpa [SymbolicMDP.toMDP_init] using
            witnessMDP.toMDP.le_reachProb (witnessMDP.targetStates .xEq1) σ 1
        | c1 =>
          rw [← h1step_c1 σ 0 hch]
          simpa [SymbolicMDP.toMDP_init] using
            witnessMDP.toMDP.le_reachProb (witnessMDP.targetStates .xEq1) σ 1
  exact ⟨hbi.1.trans hmax, hmax, hbi.2.trans hmin, hmin⟩

end

end Papers.arxiv_2406_00824
