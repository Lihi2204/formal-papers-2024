module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Adenyo, Mireille E. Schnitzer,
   David Berger, Jason R. Guertin, Bernard Candas, and Denis Talbot, "Longitudinal efficient
   adjustment sets for time-varying treatment effect estimation in nonparametric causal
   graphical models" (arXiv metadata title: "Efficient adjustment sets for time-dependent
   treatment effect estimation in nonparametric causal graphical model"), arXiv:2410.01000v2,
   https://arxiv.org/abs/2410.01000. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01000.BoolTreeBridge

/-!
# Concrete Positive Dyadic Bayesian Network Model on Example 1 (`ex1DAG`)

Constructs a strictly positive dyadic binary Bayesian network on `Ex1Node → Bool` factoring over
`ex1DAG` under standard Lean axioms, verifying:
1. Joint satisfiability of all hypotheses of `ex1_theorem43_set5_vs_set14`, including uniform
   strict overlap (`δ = 1 / 16`) across all four two-stage binary regimes `b : Fin 2 → Bool`, and
   direct instantiation of its conclusion on `ex1Prob`.
2. Exact Set 5 (`![{.c02}, {.c12, .a0, .c02}]`) vs Set 14 (`![{.c02}, {.c12, .a0}]`) comparisons
   under the regime `ex1A = ![true, true]`: both yield the same $g$-formula mean `39 / 64`, while
   the IPW estimand matches the $g$-formula on nested Set 5 but disagrees on non-nested Set 14,
   `trueEIF` achieves strict variance reduction on Set 14 over Set 5, and `paperEIF` exhibits the
   opposite strict variance ordering (witnessing the non-nested IPW and `paperEIF` errata).
3. Exact Set 16 (`![{.c01, .c02}, {.c11, .a0, .c02}]`) vs Set 7
   (`![{.c01, .c02}, {.c11, .a0, .c01, .c02}]`) comparisons: `A₁ ⊥ C₀,₁ | (C₁,₁, A₀, C₀,₂)` holds
   in `ex1DAG` and under `ex1Prob`, both sets identify the same $g$-formula mean `39 / 64`, yet
   `trueEIF` has strictly smaller asymptotic variance on non-nested Set 16 than on nested Set 7
   while `paperEIF` has equal variance on both (witnessing the non-nested Lemma 4.1 `trueEIF`
   reversal).

## Main declarations

- `Papers.«arxiv-2410.01000».ex1Equiv`, `Papers.«arxiv-2410.01000».ex1CPT`,
  `Papers.«arxiv-2410.01000».isCondProbTableFamily_ex1CPT`,
  `Papers.«arxiv-2410.01000».ex1Prob`, `Papers.«arxiv-2410.01000».ex1Prob_hasBayesianFactorization`,
  `Papers.«arxiv-2410.01000».ex1Prob_isProbDist`,
  `Papers.«arxiv-2410.01000».ex1Prob_isDirectedGlobalMarkov`,
  `Papers.«arxiv-2410.01000».ex1PTree`, `Papers.«arxiv-2410.01000».ex1Y`,
  `Papers.«arxiv-2410.01000».ex1Y_measurable_blockSigma`, `Papers.«arxiv-2410.01000».ex1Y_memLp`
- `Papers.«arxiv-2410.01000».ex1Set5`, `Papers.«arxiv-2410.01000».ex1Set14`,
  `Papers.«arxiv-2410.01000».ex1Set7`, `Papers.«arxiv-2410.01000».ex1Set16`,
  `Papers.«arxiv-2410.01000».ex1A`
- `Papers.«arxiv-2410.01000».ex1_set5_strictOverlap`,
  `Papers.«arxiv-2410.01000».ex1_theorem43_set5_vs_set14_instantiated`
- `Papers.«arxiv-2410.01000».ex1_gFormulaMean_set5_eq`,
  `Papers.«arxiv-2410.01000».ex1_gFormulaMean_set14_eq_set5`,
  `Papers.«arxiv-2410.01000».ex1_ipwEstimand_set5_eq_gFormulaMean`,
  `Papers.«arxiv-2410.01000».ex1_ipwEstimand_set14_ne_gFormulaMean`,
  `Papers.«arxiv-2410.01000».ex1_trueEIF_var_set14_lt_set5`,
  `Papers.«arxiv-2410.01000».ex1_paperEIF_var_set5_lt_set14`
- `Papers.«arxiv-2410.01000».ex1_dSep_a1_c01_given_set16`,
  `Papers.«arxiv-2410.01000».ex1_condIndep_a1_c01_given_set16`,
  `Papers.«arxiv-2410.01000».ex1_gFormulaMean_set16_eq_set7`,
  `Papers.«arxiv-2410.01000».ex1_trueEIF_var_set16_lt_set7`,
  `Papers.«arxiv-2410.01000».ex1_paperEIF_var_set16_eq_set7`,
  `Papers.«arxiv-2410.01000».ex1_trueEIF_var_set16_lt_paperEIF_var_set16`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Section 4 (Example 1, Table 1,
Lemma 4.1, Lemma 4.2, Theorem 4.3). Provides genuine-carrier counterexamples on `ex1DAG` under all
standing assumptions for:
1. Definition 2 IPW vs $g$-formula discrepancy on non-nested Set 14
   (`ex1_ipwEstimand_set14_ne_gFormulaMean`).
2. Lemma 4.2 / Theorem 4.3 asymptotic variance reversal for `paperEIF` on Set 5 vs Set 14
   (`ex1_paperEIF_var_set5_lt_set14`), contrasting with strict reduction for `trueEIF`
   (`ex1_trueEIF_var_set14_lt_set5`).
3. Lemma 4.1 asymptotic variance reversal for `trueEIF` when `B` (Set 16) is non-nested while
   `(G, B)` (Set 7) is nested (`ex1_trueEIF_var_set16_lt_set7`).
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### 1. Coordinate Encoding, Dyadic CPTs, and Global Markov Model on `ex1DAG` -/

section ConcreteEx1Model

/-- Coordinate encoding `Ex1Node ≃ Fin 7` in topological order:
`0 := .c01`, `1 := .c02`, `2 := .a0`, `3 := .c11`, `4 := .c12`, `5 := .a1`, `6 := .y`. -/
def ex1Equiv : Ex1Node ≃ Fin 7 where
  toFun
    | .c01 => 0
    | .c02 => 1
    | .a0 => 2
    | .c11 => 3
    | .c12 => 4
    | .a1 => 5
    | .y => 6
  invFun
    | ⟨0, _⟩ => .c01
    | ⟨1, _⟩ => .c02
    | ⟨2, _⟩ => .a0
    | ⟨3, _⟩ => .c11
    | ⟨4, _⟩ => .c12
    | ⟨5, _⟩ => .a1
    | ⟨6, _⟩ => .y
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro ⟨_ | _ | _ | _ | _ | _ | _ | n, hn⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

@[simp] lemma ex1Equiv_c01 : ex1Equiv .c01 = 0 := by rfl
@[simp] lemma ex1Equiv_c02 : ex1Equiv .c02 = 1 := by rfl
@[simp] lemma ex1Equiv_a0 : ex1Equiv .a0 = 2 := by rfl
@[simp] lemma ex1Equiv_c11 : ex1Equiv .c11 = 3 := by rfl
@[simp] lemma ex1Equiv_c12 : ex1Equiv .c12 = 4 := by rfl
@[simp] lemma ex1Equiv_a1 : ex1Equiv .a1 = 5 := by rfl
@[simp] lemma ex1Equiv_y : ex1Equiv .y = 6 := by rfl

@[simp] lemma ex1Equiv_symm_0 : ex1Equiv.symm 0 = .c01 := by rfl
@[simp] lemma ex1Equiv_symm_1 : ex1Equiv.symm 1 = .c02 := by rfl
@[simp] lemma ex1Equiv_symm_2 : ex1Equiv.symm 2 = .a0 := by rfl
@[simp] lemma ex1Equiv_symm_3 : ex1Equiv.symm 3 = .c11 := by rfl
@[simp] lemma ex1Equiv_symm_4 : ex1Equiv.symm 4 = .c12 := by rfl
@[simp] lemma ex1Equiv_symm_5 : ex1Equiv.symm 5 = .a1 := by rfl
@[simp] lemma ex1Equiv_symm_6 : ex1Equiv.symm 6 = .y := by rfl

private def ex1TrtIdx : Fin 2 → Fin 7 := ![2, 5]

private lemma ex1TrtIdx_eq : (fun j : Fin 2 ↦ ex1Equiv (ex1Trt j)) = ex1TrtIdx := by
  funext j; fin_cases j <;> simp [ex1TrtIdx]

private def ex1BernQ (p : ℚ) (b : Bool) : ℚ := if b then p else 1 - p

private def ex1ProbC01 : ℚ := 1 / 2

private def ex1ProbC02 (c01 : Bool) : ℚ := if c01 then 3 / 4 else 1 / 4

private def ex1ProbA0 (c01 : Bool) : ℚ := if c01 then 3 / 4 else 1 / 4

private def ex1ProbC11 (c02 a0 : Bool) : ℚ :=
  match c02, a0 with
  | false, false => 1 / 4
  | false, true => 1 / 2
  | true, false => 1 / 2
  | true, true => 1 / 4

private def ex1ProbC12 (c11 : Bool) : ℚ := if c11 then 3 / 4 else 1 / 4

private def ex1ProbA1 (c02 a0 c11 : Bool) : ℚ :=
  match c02, a0, c11 with
  | false, false, false => 1 / 2
  | false, false, true => 1 / 4
  | false, true, false => 3 / 4
  | false, true, true => 1 / 2
  | true, false, false => 3 / 4
  | true, false, true => 1 / 2
  | true, true, false => 1 / 4
  | true, true, true => 3 / 4

private def ex1ProbY (a0 c12 a1 : Bool) : ℚ :=
  match a0, c12, a1 with
  | false, false, false => 3 / 4
  | false, false, true => 1 / 4
  | false, true, false => 3 / 4
  | false, true, true => 1 / 2
  | true, false, false => 3 / 4
  | true, false, true => 1 / 2
  | true, true, false => 3 / 4
  | true, true, true => 3 / 4

private lemma ex1Mem_c01_c02 : Ex1Node.c01 ∈ ex1DAG.inNeighborSet .c02 := by
  rw [Digraph.mem_inNeighborSet_iff]; decide

private lemma ex1Mem_c01_a0 : Ex1Node.c01 ∈ ex1DAG.inNeighborSet .a0 := by
  rw [Digraph.mem_inNeighborSet_iff]; decide

private lemma ex1Mem_c02_c11 : Ex1Node.c02 ∈ ex1DAG.inNeighborSet .c11 := by
  rw [Digraph.mem_inNeighborSet_iff]; decide

private lemma ex1Mem_a0_c11 : Ex1Node.a0 ∈ ex1DAG.inNeighborSet .c11 := by
  rw [Digraph.mem_inNeighborSet_iff]; decide

private lemma ex1Mem_c11_c12 : Ex1Node.c11 ∈ ex1DAG.inNeighborSet .c12 := by
  rw [Digraph.mem_inNeighborSet_iff]; decide

private lemma ex1Mem_c02_a1 : Ex1Node.c02 ∈ ex1DAG.inNeighborSet .a1 := by
  rw [Digraph.mem_inNeighborSet_iff]; decide

private lemma ex1Mem_a0_a1 : Ex1Node.a0 ∈ ex1DAG.inNeighborSet .a1 := by
  rw [Digraph.mem_inNeighborSet_iff]; decide

private lemma ex1Mem_c11_a1 : Ex1Node.c11 ∈ ex1DAG.inNeighborSet .a1 := by
  rw [Digraph.mem_inNeighborSet_iff]; decide

private lemma ex1Mem_a0_y : Ex1Node.a0 ∈ ex1DAG.inNeighborSet .y := by
  rw [Digraph.mem_inNeighborSet_iff]; decide

private lemma ex1Mem_c12_y : Ex1Node.c12 ∈ ex1DAG.inNeighborSet .y := by
  rw [Digraph.mem_inNeighborSet_iff]; decide

private lemma ex1Mem_a1_y : Ex1Node.a1 ∈ ex1DAG.inNeighborSet .y := by
  rw [Digraph.mem_inNeighborSet_iff]; decide

private def ex1CPTQ : ∀ v : Ex1Node, (ex1DAG.inNeighborSet v → Bool) → ℚ
  | .c01, _ => ex1ProbC01
  | .c02, u => ex1ProbC02 (u ⟨.c01, ex1Mem_c01_c02⟩)
  | .a0, u => ex1ProbA0 (u ⟨.c01, ex1Mem_c01_a0⟩)
  | .c11, u => ex1ProbC11 (u ⟨.c02, ex1Mem_c02_c11⟩) (u ⟨.a0, ex1Mem_a0_c11⟩)
  | .c12, u => ex1ProbC12 (u ⟨.c11, ex1Mem_c11_c12⟩)
  | .a1, u =>
    ex1ProbA1 (u ⟨.c02, ex1Mem_c02_a1⟩) (u ⟨.a0, ex1Mem_a0_a1⟩) (u ⟨.c11, ex1Mem_c11_a1⟩)
  | .y, u =>
    ex1ProbY (u ⟨.a0, ex1Mem_a0_y⟩) (u ⟨.c12, ex1Mem_c12_y⟩) (u ⟨.a1, ex1Mem_a1_y⟩)

private lemma ex1CPTQ_bounds (v : Ex1Node) (u : ex1DAG.inNeighborSet v → Bool) :
    0 ≤ ex1CPTQ v u ∧ ex1CPTQ v u ≤ 1 := by
  cases v with
  | c01 => simp [ex1CPTQ, ex1ProbC01]; norm_num
  | c02 =>
    cases h : u ⟨.c01, ex1Mem_c01_c02⟩ <;> simp [ex1CPTQ, ex1ProbC02, h] <;> norm_num
  | a0 =>
    cases h : u ⟨.c01, ex1Mem_c01_a0⟩ <;> simp [ex1CPTQ, ex1ProbA0, h] <;> norm_num
  | c11 =>
    cases h1 : u ⟨.c02, ex1Mem_c02_c11⟩ <;> cases h2 : u ⟨.a0, ex1Mem_a0_c11⟩ <;>
      simp [ex1CPTQ, ex1ProbC11, h1, h2] <;> norm_num
  | c12 =>
    cases h : u ⟨.c11, ex1Mem_c11_c12⟩ <;> simp [ex1CPTQ, ex1ProbC12, h] <;> norm_num
  | a1 =>
    cases h1 : u ⟨.c02, ex1Mem_c02_a1⟩ <;> cases h2 : u ⟨.a0, ex1Mem_a0_a1⟩ <;>
      cases h3 : u ⟨.c11, ex1Mem_c11_a1⟩ <;>
      simp [ex1CPTQ, ex1ProbA1, h1, h2, h3] <;> norm_num
  | y =>
    cases h1 : u ⟨.a0, ex1Mem_a0_y⟩ <;> cases h2 : u ⟨.c12, ex1Mem_c12_y⟩ <;>
      cases h3 : u ⟨.a1, ex1Mem_a1_y⟩ <;>
      simp [ex1CPTQ, ex1ProbY, h1, h2, h3] <;> norm_num

/-- Strictly positive dyadic conditional probability table family on `ex1DAG`. -/
def ex1CPT (v : Ex1Node) (u : ex1DAG.inNeighborSet v → Bool) (b : Bool) : ℝ :=
  (ex1BernQ (ex1CPTQ v u) b : ℝ)

/-- `ex1CPT` is a valid conditional probability table family on `ex1DAG`. -/
theorem isCondProbTableFamily_ex1CPT :
    IsCondProbTableFamily (α := fun _ ↦ Bool) ex1DAG ex1CPT := by
  rw [isCondProbTableFamily_iff]
  intro v u
  have ⟨h0, h1⟩ := ex1CPTQ_bounds v u
  refine ⟨fun b ↦ ?_, ?_⟩
  · cases b
    · change (0 : ℝ) ≤ ((1 - ex1CPTQ v u : ℚ) : ℝ)
      exact_mod_cast sub_nonneg.mpr h1
    · change (0 : ℝ) ≤ (ex1CPTQ v u : ℝ)
      exact_mod_cast h0
  · simp only [Fintype.sum_bool, ex1CPT, ex1BernQ, ↓reduceIte, Bool.false_eq_true]
    push_cast
    ring

/-- Joint probability mass function on `Ex1Node → Bool` factoring over `ex1DAG` via `ex1CPT`. -/
noncomputable def ex1Prob : (Ex1Node → Bool) → ℝ :=
  bayesianJointDist (α := fun _ ↦ Bool) ex1DAG ex1CPT

lemma ex1Prob_def : ex1Prob = bayesianJointDist (α := fun _ ↦ Bool) ex1DAG ex1CPT := by rfl

/-- `ex1Prob` admits a Bayesian network factorization over `ex1DAG`. -/
theorem ex1Prob_hasBayesianFactorization :
    HasBayesianFactorization (α := fun _ ↦ Bool) ex1DAG ex1Prob :=
  ⟨ex1CPT, isCondProbTableFamily_ex1CPT, rfl⟩

/-- `ex1Prob` is a valid probability distribution on `Ex1Node → Bool`. -/
theorem ex1Prob_isProbDist : IsProbDist ex1Prob :=
  isProbDist_bayesianJointDist (α := fun _ ↦ Bool) isAcyclic_ex1DAG isCondProbTableFamily_ex1CPT

/-- The probability measure `ex1Prob_isProbDist.toPMF.toMeasure` satisfies the directed global
Markov property with respect to `ex1DAG`. -/
theorem ex1Prob_isDirectedGlobalMarkov :
    IsDirectedGlobalMarkov ex1DAG
      (blockCondIndep (fun v (x : Ex1Node → Bool) ↦ x v) ex1Prob_isProbDist.toPMF.toMeasure) :=
  isDirectedGlobalMarkov_blockCondIndep_of_hasBayesianFactorization isAcyclic_ex1DAG
    ex1Prob_isProbDist ex1Prob_hasBayesianFactorization

/-- Exact rational joint probability mass function on `Fin 7 → Bool` matching `ex1Prob`. -/
def ex1ProbQ (b : Fin 7 → Bool) : ℚ :=
  ex1BernQ ex1ProbC01 (b 0) *
    ex1BernQ (ex1ProbC02 (b 0)) (b 1) *
    ex1BernQ (ex1ProbA0 (b 0)) (b 2) *
    ex1BernQ (ex1ProbC11 (b 1) (b 2)) (b 3) *
    ex1BernQ (ex1ProbC12 (b 3)) (b 4) *
    ex1BernQ (ex1ProbA1 (b 1) (b 2) (b 3)) (b 5) *
    ex1BernQ (ex1ProbY (b 2) (b 4) (b 5)) (b 6)

/-- Complete depth-7 binary decision tree caching exact rational probabilities of `ex1Prob`. -/
def ex1PTree : BoolTree 7 := BoolTree.ofFun ex1ProbQ

lemma ex1PTree_def : ex1PTree = BoolTree.ofFun ex1ProbQ := by rfl

/-- Exact bridge relating `ex1Prob` to rational tree evaluation `ex1PTree.eval`. -/
theorem ex1Prob_eq_eval_ex1PTree (x : Ex1Node → Bool) :
    ex1Prob x = (ex1PTree.eval (fun i ↦ x (ex1Equiv.symm i)) : ℝ) := by
  rw [ex1Prob_def, bayesianJointDist_apply, ex1PTree_def, BoolTree.eval_ofFun]
  have huniv : (Finset.univ : Finset Ex1Node) = {.c01, .c02, .a0, .c11, .c12, .a1, .y} := rfl
  rw [huniv]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
    Finset.prod_singleton, reduceCtorEq, not_false_eq_true, and_self]
  simp only [ex1CPT, ex1CPTQ, ex1ProbQ, ex1Equiv_symm_0, ex1Equiv_symm_1, ex1Equiv_symm_2,
    ex1Equiv_symm_3, ex1Equiv_symm_4, ex1Equiv_symm_5, ex1Equiv_symm_6]
  push_cast
  ring

/-- Binary outcome indicator `Y(x) = 1_{x .y = true}` on `Ex1Node → Bool`. -/
def ex1Y (x : Ex1Node → Bool) : ℝ := if x .y then 1 else 0

lemma ex1Y_def : ex1Y = fun x ↦ if x .y then 1 else 0 := by rfl

@[simp] lemma ex1Y_apply (x : Ex1Node → Bool) : ex1Y x = if x .y then 1 else 0 := by rfl

/-- Complete depth-7 binary decision tree caching `ex1Y`. -/
def ex1YTree : BoolTree 7 := BoolTree.ofFun fun b ↦ if b 6 then 1 else 0

lemma ex1YTree_def : ex1YTree = BoolTree.ofFun fun b ↦ if b 6 then 1 else 0 := by rfl

/-- Exact bridge relating `ex1Y` to rational tree evaluation `ex1YTree.eval`. -/
theorem ex1Y_eq_eval_ex1YTree (x : Ex1Node → Bool) :
    ex1Y x = (ex1YTree.eval (fun i ↦ x (ex1Equiv.symm i)) : ℝ) := by
  rw [ex1YTree_def, BoolTree.eval_ofFun, ex1Y_apply]
  dsimp only
  simp only [ex1Equiv_symm_6]
  cases x .y <;> simp

/-- `ex1Y` is measurable with respect to `blockSigma (fun v x ↦ x v) {.y}`. -/
theorem ex1Y_measurable_blockSigma :
    Measurable[blockSigma (fun v (x : Ex1Node → Bool) ↦ x v) {.y}] ex1Y := by
  have hblk : blockSigma (fun v (x : Ex1Node → Bool) ↦ x v) ({.y} : Set Ex1Node) =
      MeasurableSpace.comap (fun x : Ex1Node → Bool ↦ x .y) inferInstance := by
    simp [blockSigma_def]
  rw [hblk]
  have hcomp : ex1Y = (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ (fun x : Ex1Node → Bool ↦ x .y) :=
    rfl
  rw [hcomp]
  exact (measurable_of_countable _).comp (Measurable.of_comap_le le_rfl)

/-- `ex1Y` belongs to $L^2$ under `ex1Prob_isProbDist.toPMF.toMeasure`. -/
theorem ex1Y_memLp : MemLp ex1Y 2 ex1Prob_isProbDist.toPMF.toMeasure :=
  memLp_pi_fun ex1Prob_isProbDist ex1Y

/-- Target binary treatment regime `ex1A = ![true, true]`. -/
def ex1A : Fin 2 → Bool := ![true, true]

lemma ex1A_def : ex1A = ![true, true] := by rfl

end ConcreteEx1Model

/-! ### 2. Adjustment Sets and Rational Evaluation Helpers -/

section AdjustmentSets

/-- Nested sequential adjustment set `![{.c02}, {.c12, .a0, .c02}]` on `ex1DAG`. -/
def ex1Set5 : Fin 2 → Set Ex1Node := ![{.c02}, {.c12, .a0, .c02}]

lemma ex1Set5_def : ex1Set5 = ![{.c02}, {.c12, .a0, .c02}] := by rfl

/-- Non-nested reduced adjustment set `![{.c02}, {.c12, .a0}]` on `ex1DAG`. -/
def ex1Set14 : Fin 2 → Set Ex1Node := ![{.c02}, {.c12, .a0}]

lemma ex1Set14_def : ex1Set14 = ![{.c02}, {.c12, .a0}] := by rfl

/-- Nested sequential adjustment set `![{.c01, .c02}, {.c11, .a0, .c01, .c02}]` on `ex1DAG`. -/
def ex1Set7 : Fin 2 → Set Ex1Node := ![{.c01, .c02}, {.c11, .a0, .c01, .c02}]

lemma ex1Set7_def : ex1Set7 = ![{.c01, .c02}, {.c11, .a0, .c01, .c02}] := by rfl

/-- Non-nested reduced adjustment set `![{.c01, .c02}, {.c11, .a0, .c02}]` on `ex1DAG`. -/
def ex1Set16 : Fin 2 → Set Ex1Node := ![{.c01, .c02}, {.c11, .a0, .c02}]

lemma ex1Set16_def : ex1Set16 = ![{.c01, .c02}, {.c11, .a0, .c02}] := by rfl

private def ex1Set5Mask : Fin 2 → Fin 7 → Bool
  | 0, i => i == 1
  | 1, i => i == 4 || i == 2 || i == 1

private def ex1Set14Mask : Fin 2 → Fin 7 → Bool
  | 0, i => i == 1
  | 1, i => i == 4 || i == 2

private def ex1Set7Mask : Fin 2 → Fin 7 → Bool
  | 0, i => i == 0 || i == 1
  | 1, i => i == 3 || i == 2 || i == 0 || i == 1

private def ex1Set16Mask : Fin 2 → Fin 7 → Bool
  | 0, i => i == 0 || i == 1
  | 1, i => i == 3 || i == 2 || i == 1

private lemma ex1Set5Mask_iff (k : Fin 2) (v : Ex1Node) :
    v ∈ ex1Set5 k ↔ ex1Set5Mask k (ex1Equiv v) = true := by
  fin_cases k <;> cases v <;> simp [ex1Set5, ex1Set5Mask]

private lemma ex1Set14Mask_iff (k : Fin 2) (v : Ex1Node) :
    v ∈ ex1Set14 k ↔ ex1Set14Mask k (ex1Equiv v) = true := by
  fin_cases k <;> cases v <;> simp [ex1Set14, ex1Set14Mask]

private lemma ex1Set7Mask_iff (k : Fin 2) (v : Ex1Node) :
    v ∈ ex1Set7 k ↔ ex1Set7Mask k (ex1Equiv v) = true := by
  fin_cases k <;> cases v <;> simp [ex1Set7, ex1Set7Mask]

private lemma ex1Set16Mask_iff (k : Fin 2) (v : Ex1Node) :
    v ∈ ex1Set16 k ↔ ex1Set16Mask k (ex1Equiv v) = true := by
  fin_cases k <;> cases v <;> simp [ex1Set16, ex1Set16Mask]

private lemma trueEIF_shift_chi (Z : Fin 2 → Set Ex1Node) (a : Fin 2 → Bool) (chi : ℝ) :
    trueEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
        (covarSigmaOfNodeSet (fun v x ↦ x v) ex1Trt Z) (pastTrtOfNodeSet ex1Trt Z) a chi =
      fun x ↦ trueEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
        (covarSigmaOfNodeSet (fun v x ↦ x v) ex1Trt Z) (pastTrtOfNodeSet ex1Trt Z) a 0 x - chi := by
  ext x
  rw [trueEIF_def, trueEIF_def]
  dsimp only
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero,
    ↓reduceIte, Nat.succ_ne_zero, trueWeight_zero]
  ring

private lemma paperEIF_shift_chi (Z : Fin 2 → Set Ex1Node) (a : Fin 2 → Bool) (chi : ℝ) :
    paperEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
        (covarSigmaOfNodeSet (fun v x ↦ x v) ex1Trt Z) (pastTrtOfNodeSet ex1Trt Z) a chi =
      fun x ↦ paperEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
        (covarSigmaOfNodeSet (fun v x ↦ x v) ex1Trt Z) (pastTrtOfNodeSet ex1Trt Z) a 0 x - chi := by
  ext x
  rw [paperEIF_def, paperEIF_def]
  dsimp only
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero,
    ↓reduceIte, Nat.succ_ne_zero]
  have hfull0 : fullTrtPrefixEvent (fun j (y : Ex1Node → Bool) ↦ y (ex1Trt j)) a 0 = Set.univ := by
    ext y; simp [fullTrtPrefixEvent_def]
  have hlam0 : lambdaProd ex1Prob_isProbDist.toPMF.toMeasure
      (fun j (y : Ex1Node → Bool) ↦ y (ex1Trt j))
      (covarSigmaOfNodeSet (fun v x ↦ x v) ex1Trt Z) (pastTrtOfNodeSet ex1Trt Z) a 0 x = 1 := by
    simp [lambdaProd_def]
  rw [hfull0, hlam0]
  simp only [Set.indicator_univ, div_one, one_mul]
  ring

private lemma ex1_asymptoticVariance_trueEIF_eq_bt (Z : Fin 2 → Set Ex1Node)
    (zMask : Fin 2 → Fin 7 → Bool) (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (ex1Equiv v) = true)
    (a : Fin 2 → Bool) (chi : ℝ) :
    asymptoticVariance ex1Prob_isProbDist.toPMF.toMeasure
        (trueEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
          (covarSigmaOfNodeSet (fun v x ↦ x v) ex1Trt Z) (pastTrtOfNodeSet ex1Trt Z) a chi) =
      (btVariance ex1PTree (btTrueEIF ex1PTree ex1YTree ex1TrtIdx zMask a 0) : ℝ) := by
  have _ : IsProbabilityMeasure ex1Prob_isProbDist.toPMF.toMeasure :=
    PMF.toMeasure.isProbabilityMeasure _
  rw [trueEIF_shift_chi, asymptoticVariance_def,
    variance_sub_const (measurable_pi_fun _).stronglyMeasurable.aestronglyMeasurable,
    ← asymptoticVariance_def]
  refine asymptoticVariance_eq_btVariance ex1Equiv ex1Prob_isProbDist ex1PTree _
    ex1Prob_eq_eval_ex1PTree ?_
  filter_upwards [trueEIF_ae_eq_finiteTrueEIF ex1Prob_isProbDist ex1Trt Z ex1Y a 0] with x hx
  have hbt := btTrueEIF_cast_eq ex1Equiv ex1Trt Z zMask hzMask ex1Prob ex1PTree
    ex1Prob_eq_eval_ex1PTree ex1Y ex1YTree ex1Y_eq_eval_ex1YTree a 0 x
  rw [Rat.cast_zero, ex1TrtIdx_eq] at hbt
  rw [hx, ← hbt]

private lemma ex1_asymptoticVariance_paperEIF_eq_bt (Z : Fin 2 → Set Ex1Node)
    (zMask : Fin 2 → Fin 7 → Bool) (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (ex1Equiv v) = true)
    (a : Fin 2 → Bool) (chi : ℝ) :
    asymptoticVariance ex1Prob_isProbDist.toPMF.toMeasure
        (paperEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
          (covarSigmaOfNodeSet (fun v x ↦ x v) ex1Trt Z) (pastTrtOfNodeSet ex1Trt Z) a chi) =
      (btVariance ex1PTree (btPaperEIF ex1PTree ex1YTree ex1TrtIdx zMask a 0) : ℝ) := by
  have _ : IsProbabilityMeasure ex1Prob_isProbDist.toPMF.toMeasure :=
    PMF.toMeasure.isProbabilityMeasure _
  rw [paperEIF_shift_chi, asymptoticVariance_def,
    variance_sub_const (measurable_pi_fun _).stronglyMeasurable.aestronglyMeasurable,
    ← asymptoticVariance_def]
  refine asymptoticVariance_eq_btVariance ex1Equiv ex1Prob_isProbDist ex1PTree _
    ex1Prob_eq_eval_ex1PTree ?_
  filter_upwards [paperEIF_ae_eq_finitePaperEIF ex1Prob_isProbDist ex1Trt Z ex1Y a 0] with x hx
  have hbt := btPaperEIF_cast_eq ex1Equiv ex1Trt Z zMask hzMask ex1Prob ex1PTree
    ex1Prob_eq_eval_ex1PTree ex1Y ex1YTree ex1Y_eq_eval_ex1YTree a 0 x
  rw [Rat.cast_zero, ex1TrtIdx_eq] at hbt
  rw [hx, ← hbt]

private lemma ex1_strictOverlap_set5_aux (b : Fin 2 → Bool) (k : Fin 2)
    (hchk : BoolTree.checkWherePos (fun r ↦ decide ((1 / 16 : ℚ) ≤ r)) ex1PTree
      (btStepCondProbTree ex1PTree ex1TrtIdx ex1Set5Mask b k) = true) :
    ∀ᵐ x ∂ex1Prob_isProbDist.toPMF.toMeasure,
      ((1 / 16 : ℚ) : ℝ) ≤ ex1Prob_isProbDist.toPMF.toMeasure[(activeStepEvent
          (fun j (y : Ex1Node → Bool) ↦ y (ex1Trt j))
          (pastTrtOfNodeSet ex1Trt ex1Set5) b k).indicator (fun _ ↦ (1 : ℝ)) |
        covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set5 k] x := by
  refine strictOverlap_of_checkWherePos ex1Equiv ex1Trt ex1Set5 ex1Set5Mask ex1Set5Mask_iff
    ex1Prob_isProbDist ex1PTree ex1Prob_eq_eval_ex1PTree b k (1 / 16) ?_
  rw [ex1TrtIdx_eq]
  exact hchk

end AdjustmentSets

/-! ### 3. Joint Satisfiability and Instantiation of `ex1_theorem43_set5_vs_set14` -/

section JointSatisfiability

/-- Uniform strict overlap `δ = 1 / 16` holds on `ex1Set5` under `ex1Prob` across all four
two-stage binary treatment regimes `b : Fin 2 → Bool` and both time stages `k : Fin 2`. -/
theorem ex1_set5_strictOverlap (b : Fin 2 → Bool) (k : Fin 2) :
    ∀ᵐ x ∂ex1Prob_isProbDist.toPMF.toMeasure,
      (1 / 16 : ℝ) ≤ ex1Prob_isProbDist.toPMF.toMeasure[(activeStepEvent
          (fun j (y : Ex1Node → Bool) ↦ y (ex1Trt j))
          (pastTrtOfNodeSet ex1Trt ex1Set5) b k).indicator (fun _ ↦ (1 : ℝ)) |
        covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set5 k] x := by
  have hb : b = ![b 0, b 1] := funext fun j ↦ by fin_cases j <;> rfl
  rw [hb]
  have hcast : ((1 / 16 : ℚ) : ℝ) = (1 / 16 : ℝ) := by norm_num
  rw [← hcast]
  cases b 0 <;> cases b 1 <;> fin_cases k
  · exact ex1_strictOverlap_set5_aux ![false, false] 0 (by decide +kernel)
  · exact ex1_strictOverlap_set5_aux ![false, false] 1 (by decide +kernel)
  · exact ex1_strictOverlap_set5_aux ![false, true] 0 (by decide +kernel)
  · exact ex1_strictOverlap_set5_aux ![false, true] 1 (by decide +kernel)
  · exact ex1_strictOverlap_set5_aux ![true, false] 0 (by decide +kernel)
  · exact ex1_strictOverlap_set5_aux ![true, false] 1 (by decide +kernel)
  · exact ex1_strictOverlap_set5_aux ![true, true] 0 (by decide +kernel)
  · exact ex1_strictOverlap_set5_aux ![true, true] 1 (by decide +kernel)

/-- Direct instantiation of `ex1_theorem43_set5_vs_set14` on the concrete positive dyadic Bayesian
network `ex1Prob`, witnessing joint satisfiability of all hypotheses and deriving both
$g$-formula sufficiency preservation and contrast `trueEIF` variance dominance for `ex1Set14` over
`ex1Set5`. -/
theorem ex1_theorem43_set5_vs_set14_instantiated {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (Ycf : (Fin 2 → Bool) → (Ex1Node → Bool) → ℝ)
    (a : ι → Fin 2 → Bool) (chi : ι → ℝ) :
    let P := ex1Prob_isProbDist.toPMF.toMeasure
    let A := fun j : Fin 2 ↦ fun x : Ex1Node → Bool ↦ x (ex1Trt j)
    let m₅ := covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set5
    let S₅ := pastTrtOfNodeSet ex1Trt ex1Set5
    let m₁₄ := covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set14
    let S₁₄ := pastTrtOfNodeSet ex1Trt ex1Set14
    (IsSufficientDfn2GFormula P A ex1Y Ycf m₅ S₅ →
        IsSufficientDfn2GFormula P A ex1Y Ycf m₁₄ S₁₄) ∧
      asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A ex1Y m₁₄ S₁₄ (a i) (chi i)) ≤
        asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A ex1Y m₅ S₅ (a i) (chi i)) := by
  have _ : IsProbabilityMeasure ex1Prob_isProbDist.toPMF.toMeasure :=
    PMF.toMeasure.isProbabilityMeasure _
  exact ex1_theorem43_set5_vs_set14 c (P := ex1Prob_isProbDist.toPMF.toMeasure)
    (X := fun v (x : Ex1Node → Bool) ↦ x v) (fun v ↦ measurable_pi_apply v)
    ex1Prob_isDirectedGlobalMarkov ex1Y_measurable_blockSigma ex1Y_memLp Ycf a chi
    (δ := 1 / 16) (by norm_num) ex1_set5_strictOverlap

end JointSatisfiability

/-! ### 4. Set 5 vs Set 14 Exact Values, IPW Breakdown, and `paperEIF` Variance Reversal -/

section Set5VsSet14

/-- Under `ex1Prob` and regime `ex1A = ![true, true]`, the $g$-formula mean for `ex1Set5` equals
`39 / 64`. -/
theorem ex1_gFormulaMean_set5_eq :
    gFormulaMean ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
        (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set5)
        (pastTrtOfNodeSet ex1Trt ex1Set5) ex1A = 39 / 64 := by
  rw [gFormulaMean_eq_btGFormulaMean ex1Equiv ex1Trt ex1Set5 ex1Set5Mask ex1Set5Mask_iff
    ex1Prob_isProbDist ex1PTree ex1Prob_eq_eval_ex1PTree ex1Y ex1YTree ex1Y_eq_eval_ex1YTree ex1A,
    ex1TrtIdx_eq]
  have hq : btGFormulaMean ex1PTree ex1YTree ex1TrtIdx ex1Set5Mask ex1A = 39 / 64 := by
    decide +kernel
  rw [hq]
  norm_num

/-- Non-nested `ex1Set14` identifies the exact same $g$-formula mean (`39 / 64`) as nested
`ex1Set5` under `ex1Prob` and regime `ex1A`. -/
theorem ex1_gFormulaMean_set14_eq_set5 :
    gFormulaMean ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
        (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set14)
        (pastTrtOfNodeSet ex1Trt ex1Set14) ex1A =
      gFormulaMean ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
        (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set5)
        (pastTrtOfNodeSet ex1Trt ex1Set5) ex1A := by
  rw [ex1_gFormulaMean_set5_eq,
    gFormulaMean_eq_btGFormulaMean ex1Equiv ex1Trt ex1Set14 ex1Set14Mask ex1Set14Mask_iff
      ex1Prob_isProbDist ex1PTree ex1Prob_eq_eval_ex1PTree ex1Y ex1YTree ex1Y_eq_eval_ex1YTree ex1A,
    ex1TrtIdx_eq]
  have hq : btGFormulaMean ex1PTree ex1YTree ex1TrtIdx ex1Set14Mask ex1A = 39 / 64 := by
    decide +kernel
  rw [hq]
  norm_num

/-- On nested `ex1Set5`, the IPW estimand equals the $g$-formula mean (`39 / 64`). -/
theorem ex1_ipwEstimand_set5_eq_gFormulaMean :
    ipwEstimand ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
        (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set5)
        (pastTrtOfNodeSet ex1Trt ex1Set5) ex1A =
      gFormulaMean ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
        (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set5)
        (pastTrtOfNodeSet ex1Trt ex1Set5) ex1A := by
  rw [ex1_gFormulaMean_set5_eq,
    ipwEstimand_eq_btIPWEstimand ex1Equiv ex1Trt ex1Set5 ex1Set5Mask ex1Set5Mask_iff
      ex1Prob_isProbDist ex1PTree ex1Prob_eq_eval_ex1PTree ex1Y ex1YTree ex1Y_eq_eval_ex1YTree ex1A,
    ex1TrtIdx_eq]
  have hq : btIPWEstimand ex1PTree ex1YTree ex1TrtIdx ex1Set5Mask ex1A = 39 / 64 := by
    decide +kernel
  rw [hq]
  norm_num

/-- Genuine-carrier counterexample on `ex1DAG` showing that for non-nested $g$-formula-sufficient
`ex1Set14`, the IPW estimand differs from the $g$-formula mean (`49417 / 76608 ≠ 39 / 64`). -/
theorem ex1_ipwEstimand_set14_ne_gFormulaMean :
    ipwEstimand ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
        (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set14)
        (pastTrtOfNodeSet ex1Trt ex1Set14) ex1A ≠
      gFormulaMean ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
        (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set14)
        (pastTrtOfNodeSet ex1Trt ex1Set14) ex1A := by
  rw [ipwEstimand_eq_btIPWEstimand ex1Equiv ex1Trt ex1Set14 ex1Set14Mask ex1Set14Mask_iff
      ex1Prob_isProbDist ex1PTree ex1Prob_eq_eval_ex1PTree ex1Y ex1YTree ex1Y_eq_eval_ex1YTree ex1A,
    gFormulaMean_eq_btGFormulaMean ex1Equiv ex1Trt ex1Set14 ex1Set14Mask ex1Set14Mask_iff
      ex1Prob_isProbDist ex1PTree ex1Prob_eq_eval_ex1PTree ex1Y ex1YTree ex1Y_eq_eval_ex1YTree ex1A,
    ex1TrtIdx_eq]
  exact_mod_cast (by decide +kernel :
    btIPWEstimand ex1PTree ex1YTree ex1TrtIdx ex1Set14Mask ex1A ≠
      btGFormulaMean ex1PTree ex1YTree ex1TrtIdx ex1Set14Mask ex1A)

/-- Strict asymptotic variance reduction of `trueEIF` on `ex1Set14` relative to `ex1Set5` under
`ex1Prob` and regime `ex1A`, for any constant shift `chi : ℝ`. -/
theorem ex1_trueEIF_var_set14_lt_set5 (chi : ℝ) :
    asymptoticVariance ex1Prob_isProbDist.toPMF.toMeasure
        (trueEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
          (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set14)
          (pastTrtOfNodeSet ex1Trt ex1Set14) ex1A chi) <
      asymptoticVariance ex1Prob_isProbDist.toPMF.toMeasure
        (trueEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
          (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set5)
          (pastTrtOfNodeSet ex1Trt ex1Set5) ex1A chi) := by
  rw [ex1_asymptoticVariance_trueEIF_eq_bt ex1Set14 ex1Set14Mask ex1Set14Mask_iff ex1A chi,
    ex1_asymptoticVariance_trueEIF_eq_bt ex1Set5 ex1Set5Mask ex1Set5Mask_iff ex1A chi]
  exact_mod_cast (by decide +kernel :
    btVariance ex1PTree (btTrueEIF ex1PTree ex1YTree ex1TrtIdx ex1Set14Mask ex1A 0) <
      btVariance ex1PTree (btTrueEIF ex1PTree ex1YTree ex1TrtIdx ex1Set5Mask ex1A 0))

/-- Genuine-carrier counterexample on `ex1DAG` under all standing assumptions (including uniform
strict overlap and `ex1_thm43_set5_vs_set14`): `paperEIF` has strictly smaller asymptotic variance
on `ex1Set5` than on `ex1Set14`, reversing the asymptotic variance ordering satisfied by
`trueEIF`. -/
theorem ex1_paperEIF_var_set5_lt_set14 (chi : ℝ) :
    asymptoticVariance ex1Prob_isProbDist.toPMF.toMeasure
        (paperEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
          (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set5)
          (pastTrtOfNodeSet ex1Trt ex1Set5) ex1A chi) <
      asymptoticVariance ex1Prob_isProbDist.toPMF.toMeasure
        (paperEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
          (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set14)
          (pastTrtOfNodeSet ex1Trt ex1Set14) ex1A chi) := by
  rw [ex1_asymptoticVariance_paperEIF_eq_bt ex1Set5 ex1Set5Mask ex1Set5Mask_iff ex1A chi,
    ex1_asymptoticVariance_paperEIF_eq_bt ex1Set14 ex1Set14Mask ex1Set14Mask_iff ex1A chi]
  exact_mod_cast (by decide +kernel :
    btVariance ex1PTree (btPaperEIF ex1PTree ex1YTree ex1TrtIdx ex1Set5Mask ex1A 0) <
      btVariance ex1PTree (btPaperEIF ex1PTree ex1YTree ex1TrtIdx ex1Set14Mask ex1A 0))

end Set5VsSet14

/-! ### 5. Non-Nested `B` with Nested `(G, B)` — Set 16 vs Set 7 (`trueEIF` Reversal) -/

section Set16VsSet7

/-- In `ex1DAG`, `{.a1}` and `{.c01}` are $d$-separated given `{.c11, .a0, .c02}` (the full parent
set of `.a1`), establishing $A_1 \perp\!\!\!\perp G_1 \mid B_1$ for `B = ex1Set16` and
`G = ![∅, {.c01}]`. -/
theorem ex1_dSep_a1_c01_given_set16 :
    ex1DAG.DSeparated {.a1} {.c01} {.c11, .a0, .c02} :=
  dSeparated_of_ancestral_moral_cut isAcyclic_ex1DAG {.c11, .a0, .c02}
    {.c01, .c02, .a0, .c11, .a1} {.a1}
    (by simp) (by simp) (fun x hx ↦ by simp at hx ⊢; tauto)
    (by simp) (by simp) (by simp) (by decide)

/-- Under `ex1Prob`, $A_1 \perp\!\!\!\perp C_{0,1} \mid (C_{1,1}, A_0, C_{0,2})$ holds as an
instance of the directed global Markov property on `ex1DAG`. -/
theorem ex1_condIndep_a1_c01_given_set16 :
    blockCondIndep (fun v (x : Ex1Node → Bool) ↦ x v) ex1Prob_isProbDist.toPMF.toMeasure
      {.a1} {.c01} {.c11, .a0, .c02} :=
  ex1Prob_isDirectedGlobalMarkov
    (Set.disjoint_singleton.mpr (by decide))
    (by simp)
    (by simp)
    ex1_dSep_a1_c01_given_set16

/-- Under `ex1Prob` and regime `ex1A`, the $g$-formula mean for `ex1Set7` equals `39 / 64`. -/
theorem ex1_gFormulaMean_set7_eq :
    gFormulaMean ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
        (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set7)
        (pastTrtOfNodeSet ex1Trt ex1Set7) ex1A = 39 / 64 := by
  rw [gFormulaMean_eq_btGFormulaMean ex1Equiv ex1Trt ex1Set7 ex1Set7Mask ex1Set7Mask_iff
    ex1Prob_isProbDist ex1PTree ex1Prob_eq_eval_ex1PTree ex1Y ex1YTree ex1Y_eq_eval_ex1YTree ex1A,
    ex1TrtIdx_eq]
  have hq : btGFormulaMean ex1PTree ex1YTree ex1TrtIdx ex1Set7Mask ex1A = 39 / 64 := by
    decide +kernel
  rw [hq]
  norm_num

/-- Non-nested `ex1Set16` identifies the exact same $g$-formula mean (`39 / 64`) as nested
`ex1Set7` (and `ex1Set5`) under `ex1Prob` and regime `ex1A`. -/
theorem ex1_gFormulaMean_set16_eq_set7 :
    gFormulaMean ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
        (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set16)
        (pastTrtOfNodeSet ex1Trt ex1Set16) ex1A =
      gFormulaMean ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
        (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set7)
        (pastTrtOfNodeSet ex1Trt ex1Set7) ex1A := by
  rw [ex1_gFormulaMean_set7_eq,
    gFormulaMean_eq_btGFormulaMean ex1Equiv ex1Trt ex1Set16 ex1Set16Mask ex1Set16Mask_iff
      ex1Prob_isProbDist ex1PTree ex1Prob_eq_eval_ex1PTree ex1Y ex1YTree ex1Y_eq_eval_ex1YTree ex1A,
    ex1TrtIdx_eq]
  have hq : btGFormulaMean ex1PTree ex1YTree ex1TrtIdx ex1Set16Mask ex1A = 39 / 64 := by
    decide +kernel
  rw [hq]
  norm_num

/-- Genuine-carrier counterexample to covariate-inclusion variance reduction for `trueEIF` when
`B = ex1Set16` is non-nested while `(G, B) = ex1Set7` is nested (with `G = ![∅, {.c01}]`
satisfying `A_k ⊥ G_k | B_k`): `trueEIF` has strictly smaller asymptotic variance on `ex1Set16`
than on `ex1Set7`. -/
theorem ex1_trueEIF_var_set16_lt_set7 (chi : ℝ) :
    asymptoticVariance ex1Prob_isProbDist.toPMF.toMeasure
        (trueEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
          (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set16)
          (pastTrtOfNodeSet ex1Trt ex1Set16) ex1A chi) <
      asymptoticVariance ex1Prob_isProbDist.toPMF.toMeasure
        (trueEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
          (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set7)
          (pastTrtOfNodeSet ex1Trt ex1Set7) ex1A chi) := by
  rw [ex1_asymptoticVariance_trueEIF_eq_bt ex1Set16 ex1Set16Mask ex1Set16Mask_iff ex1A chi,
    ex1_asymptoticVariance_trueEIF_eq_bt ex1Set7 ex1Set7Mask ex1Set7Mask_iff ex1A chi]
  exact_mod_cast (by decide +kernel :
    btVariance ex1PTree (btTrueEIF ex1PTree ex1YTree ex1TrtIdx ex1Set16Mask ex1A 0) <
      btVariance ex1PTree (btTrueEIF ex1PTree ex1YTree ex1TrtIdx ex1Set7Mask ex1A 0))

/-- For `paperEIF`, `ex1Set16` and `ex1Set7` attain the exact same asymptotic variance
(`17831 / 12288`) under `ex1Prob` and regime `ex1A`. -/
theorem ex1_paperEIF_var_set16_eq_set7 (chi : ℝ) :
    asymptoticVariance ex1Prob_isProbDist.toPMF.toMeasure
        (paperEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
          (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set16)
          (pastTrtOfNodeSet ex1Trt ex1Set16) ex1A chi) =
      asymptoticVariance ex1Prob_isProbDist.toPMF.toMeasure
        (paperEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
          (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set7)
          (pastTrtOfNodeSet ex1Trt ex1Set7) ex1A chi) := by
  rw [ex1_asymptoticVariance_paperEIF_eq_bt ex1Set16 ex1Set16Mask ex1Set16Mask_iff ex1A chi,
    ex1_asymptoticVariance_paperEIF_eq_bt ex1Set7 ex1Set7Mask ex1Set7Mask_iff ex1A chi]
  exact_mod_cast (by decide +kernel :
    btVariance ex1PTree (btPaperEIF ex1PTree ex1YTree ex1TrtIdx ex1Set16Mask ex1A 0) =
      btVariance ex1PTree (btPaperEIF ex1PTree ex1YTree ex1TrtIdx ex1Set7Mask ex1A 0))

/-- Direct discrepancy between `trueEIF` and `paperEIF` on non-nested `ex1Set16`: `trueEIF`
achieves strictly smaller asymptotic variance (`71443 / 61440 < 17831 / 12288`). -/
theorem ex1_trueEIF_var_set16_lt_paperEIF_var_set16 (chi : ℝ) :
    asymptoticVariance ex1Prob_isProbDist.toPMF.toMeasure
        (trueEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
          (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set16)
          (pastTrtOfNodeSet ex1Trt ex1Set16) ex1A chi) <
      asymptoticVariance ex1Prob_isProbDist.toPMF.toMeasure
        (paperEIF ex1Prob_isProbDist.toPMF.toMeasure (fun j y ↦ y (ex1Trt j)) ex1Y
          (covarSigmaOfNodeSet (fun v (x : Ex1Node → Bool) ↦ x v) ex1Trt ex1Set16)
          (pastTrtOfNodeSet ex1Trt ex1Set16) ex1A chi) := by
  rw [ex1_asymptoticVariance_trueEIF_eq_bt ex1Set16 ex1Set16Mask ex1Set16Mask_iff ex1A chi,
    ex1_asymptoticVariance_paperEIF_eq_bt ex1Set16 ex1Set16Mask ex1Set16Mask_iff ex1A chi]
  exact_mod_cast (by decide +kernel :
    btVariance ex1PTree (btTrueEIF ex1PTree ex1YTree ex1TrtIdx ex1Set16Mask ex1A 0) <
      btVariance ex1PTree (btPaperEIF ex1PTree ex1YTree ex1TrtIdx ex1Set16Mask ex1A 0))

end Set16VsSet7

end Papers.arxiv_2410_01000
