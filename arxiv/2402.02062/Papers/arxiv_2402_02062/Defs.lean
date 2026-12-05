module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Parsimonious Learning-Augmented Approximations for Dense Instances of
   $\mathcal{NP}$-hard Problems", arXiv:2402.02062, https://arxiv.org/abs/2402.02062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Combinatorics.Hypergraph.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Preliminaries for `arXiv:2402.02062`

This module formalizes the core definitions from Section 2 (`\label{notation}`,
`main.tex:135-187`) of Evripidis Bampis, Bruno Escoffier, and Michalis Xefteris,
*Parsimonious Learning-Augmented Approximations for Dense Instances of NP-hard Problems*
(`arXiv:2402.02062`):

## Main definitions

* `Papers.arxiv_2402_02062.IsDenseGraph`, `Papers.arxiv_2402_02062.IsDenseDigraph`,
  `Papers.arxiv_2402_02062.IsDenseHypergraph`, `Papers.arxiv_2402_02062.IsDenseKSat`:
  density notions for undirected graphs, directed graphs, `d`-uniform hypergraphs, and
  `k`-SAT formulas (`main.tex:139-141`).
* `Papers.arxiv_2402_02062.PolynomialIntegerProgram`,
  `Papers.arxiv_2402_02062.PolynomialIntegerProgram.IsDegree`,
  `Papers.arxiv_2402_02062.PolynomialIntegerProgram.IsFeasible`,
  `Papers.arxiv_2402_02062.PolynomialIntegerProgram.optValue`:
  Polynomial Integer Programs (PIPs) over `{0, 1}^n` (`main.tex:144-152`).
* `Papers.arxiv_2402_02062.IsSmooth`, `Papers.arxiv_2402_02062.IsSmoothPIP`:
  `c`-smooth degree-`d` polynomials and `c`-smooth degree-`d` PIPs (`main.tex:156-160`,
  using the standard Arora–Karger–Karpinski bound `|coeff m| ≤ c * n ^ (d - deg m)`).
* `Papers.arxiv_2402_02062.predictionError`, `Papers.arxiv_2402_02062.predictionErrorNat`:
  absolute prediction error on a multiset sample `S : Fin s → Fin n` (`main.tex:165-171`).
* `Papers.arxiv_2402_02062.IsApproxWithProb`, `Papers.arxiv_2402_02062.IsConsistent`,
  `Papers.arxiv_2402_02062.IsRobust`, `Papers.arxiv_2402_02062.IsSmoothApprox`:
  the Learning-Augmented Approximation (LAA) framework (`main.tex:175-183`).
-/

public section

namespace Papers.arxiv_2402_02062

/-! ### Binary Vector Encoding -/

/-- Convert a Boolean `b` into `{0, 1} ⊆ ℝ`. -/
@[expose] def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Embed a binary vector `Fin n → Bool` into `Fin n → ℝ`. -/
@[expose] def vecToReal {n : ℕ} (a : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ boolToReal (a i)

/-- Coordinate evaluation of `vecToReal`. -/
theorem vecToReal_apply {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    vecToReal a i = boolToReal (a i) :=
  rfl

@[simp] theorem boolToReal_true : boolToReal true = 1 := rfl

@[simp] theorem boolToReal_false : boolToReal false = 0 := rfl

/-- `boolToReal b` is nonnegative. -/
theorem boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by
  cases b <;> norm_num

/-- `boolToReal b` is at most `1`. -/
theorem boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by
  cases b <;> norm_num

/-- `boolToReal b` lies in `[0, 1]`. -/
theorem boolToReal_mem_Icc (b : Bool) : boolToReal b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨boolToReal_nonneg b, boolToReal_le_one b⟩

/-- The absolute value of `boolToReal b` is at most `1`. -/
theorem abs_boolToReal_le_one (b : Bool) : |boolToReal b| ≤ 1 := by
  cases b <;> norm_num

/-- Each coordinate of `vecToReal a` lies in `[0, 1]`. -/
theorem vecToReal_mem_Icc {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    vecToReal a i ∈ Set.Icc (0 : ℝ) 1 :=
  boolToReal_mem_Icc (a i)

/-- The absolute difference between two Boolean indicators is `1` iff they differ, else `0`. -/
theorem abs_boolToReal_sub (b₁ b₂ : Bool) :
    |boolToReal b₁ - boolToReal b₂| = if b₁ ≠ b₂ then 1 else 0 := by
  cases b₁ <;> cases b₂ <;> norm_num

/-- The absolute difference between two Boolean indicators is at most `1`. -/
theorem abs_boolToReal_sub_le_one (b₁ b₂ : Bool) :
    |boolToReal b₁ - boolToReal b₂| ≤ 1 := by
  cases b₁ <;> cases b₂ <;> norm_num

/-! ### Density Notions (`main.tex:139-141`) -/

/-- Number of undirected edges of a simple graph on `Fin n`. -/
noncomputable def graphEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  G.edgeSet.ncard

/-- `graphEdgeCount` agrees with `G.edgeFinset.card` whenever `G.Adj` is decidable. -/
theorem graphEdgeCount_eq_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    graphEdgeCount G = G.edgeFinset.card := by
  rw [graphEdgeCount, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- An undirected graph `G` on `n` vertices is `δ`-dense when `δ = 2|E| / (n(n - 1))`
(`main.tex:139-141`). -/
def IsDenseGraph {n : ℕ} (G : SimpleGraph (Fin n)) (δ : ℝ) : Prop :=
  δ = (2 * (graphEdgeCount G : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))

/-- Characterization of `IsDenseGraph`. -/
theorem isDenseGraph_iff {n : ℕ} (G : SimpleGraph (Fin n)) (δ : ℝ) :
    IsDenseGraph G δ ↔ δ = (2 * (graphEdgeCount G : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) :=
  Iff.rfl

/-- Number of undirected edges in a `δ`-dense graph on `n ≥ 2` vertices. -/
theorem graphEdgeCount_eq_of_isDenseGraph {n : ℕ} {G : SimpleGraph (Fin n)} {δ : ℝ}
    (hn : 2 ≤ n) (hδ : IsDenseGraph G δ) :
    (graphEdgeCount G : ℝ) = δ * (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  rw [isDenseGraph_iff] at hδ
  rw [hδ]
  field_simp

/-- The density `δ` of any undirected graph on `n ≥ 2` vertices satisfies `0 ≤ δ ≤ 1`. -/
theorem isDenseGraph_mem_Icc {n : ℕ} {G : SimpleGraph (Fin n)} {δ : ℝ}
    (hn : 2 ≤ n) (hδ : IsDenseGraph G δ) :
    δ ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hpos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    nlinarith
  rw [isDenseGraph_iff] at hδ
  rw [hδ]
  refine ⟨div_nonneg (by positivity) hpos.le, (div_le_one hpos).mpr ?_⟩
  rw [graphEdgeCount_eq_card_edgeFinset]
  have hcard : G.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin n)).edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
  have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    simpa only [Fintype.card_fin] using
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  have h2 : 2 * G.edgeFinset.card ≤ n * (n - 1) := by
    have hmul : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
    omega
  have hcast : ((2 * G.edgeFinset.card : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr h2
  have hn1 : (1 : ℕ) ≤ n := by omega
  push_cast [hn1] at hcast
  linarith

/-- The set of directed arcs of a digraph `D` on `Fin n`. -/
def digraphArcSet {n : ℕ} (D : Digraph (Fin n)) : Set (Fin n × Fin n) :=
  {p | D.Adj p.1 p.2}

/-- Number of directed arcs of a digraph on `Fin n`. -/
noncomputable def digraphArcCount {n : ℕ} (D : Digraph (Fin n)) : ℕ :=
  (digraphArcSet D).ncard

/-- `digraphArcCount` equals the cardinality of the filtered product finset when `D.Adj` is
decidable. -/
theorem digraphArcCount_eq_card_filter {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] :
    digraphArcCount D =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ D.Adj p.1 p.2).card := by
  rw [digraphArcCount, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨u, v⟩
  simp [digraphArcSet]

/-- A simple (loopless) directed graph `D` on `n` vertices is `δ`-dense when
`δ = |E| / (n(n - 1))` (`main.tex:140`). -/
def IsDenseDigraph {n : ℕ} (D : Digraph (Fin n)) (δ : ℝ) : Prop :=
  (∀ v, ¬D.Adj v v) ∧ δ = (digraphArcCount D : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))

/-- Characterization of `IsDenseDigraph`. -/
theorem isDenseDigraph_iff {n : ℕ} (D : Digraph (Fin n)) (δ : ℝ) :
    IsDenseDigraph D δ ↔
      (∀ v, ¬D.Adj v v) ∧ δ = (digraphArcCount D : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
  Iff.rfl

/-- Number of directed arcs in a `δ`-dense digraph on `n ≥ 2` vertices. -/
theorem digraphArcCount_eq_of_isDenseDigraph {n : ℕ} {D : Digraph (Fin n)} {δ : ℝ}
    (hn : 2 ≤ n) (hδ : IsDenseDigraph D δ) :
    (digraphArcCount D : ℝ) = δ * (n : ℝ) * ((n : ℝ) - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  rw [hδ.2]
  field_simp

/-- The density `δ` of a simple directed graph on `n ≥ 2` vertices lies in `[0, 1]`. -/
theorem isDenseDigraph_mem_Icc {n : ℕ} {D : Digraph (Fin n)} {δ : ℝ}
    (hn : 2 ≤ n) (hδ : IsDenseDigraph D δ) :
    δ ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hpos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    nlinarith
  rw [hδ.2]
  refine ⟨div_nonneg (by positivity) hpos.le, (div_le_one hpos).mpr ?_⟩
  have hsub : digraphArcSet D ⊆ (Finset.offDiag (Finset.univ : Finset (Fin n)) : Set _) := by
    intro ⟨u, v⟩ huv
    simp only [Finset.coe_offDiag, Set.mem_offDiag, Finset.coe_univ, Set.mem_univ, true_and]
    intro heq
    subst heq
    exact hδ.1 u huv
  have hle : digraphArcCount D ≤ (Finset.offDiag (Finset.univ : Finset (Fin n))).card := by
    rw [digraphArcCount, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hle
  have hcast : (digraphArcCount D : ℝ) ≤ ((n * n - n : ℕ) : ℝ) := Nat.cast_le.mpr hle
  have hle2 : n ≤ n * n := Nat.le_mul_self n
  have hn1 : (1 : ℕ) ≤ n := by omega
  have hnat : n * n - n = n * (n - 1) := by
    rw [Nat.mul_sub_one]
  rw [hnat] at hcast
  push_cast [hn1] at hcast
  exact hcast

/-- A `d`-uniform hypergraph `H` on `n` vertices is `δ`-dense if `|E(H)| ≥ δ n ^ d`
(`main.tex:140`). -/
def IsDenseHypergraph {d n : ℕ} (H : TauCeti.UniformHypergraph d (Fin n)) (δ : ℝ) : Prop :=
  δ * (n : ℝ) ^ d ≤ (H.edges.card : ℝ)

/-- Characterization of `IsDenseHypergraph`. -/
theorem isDenseHypergraph_iff {d n : ℕ} (H : TauCeti.UniformHypergraph d (Fin n)) (δ : ℝ) :
    IsDenseHypergraph H δ ↔ δ * (n : ℝ) ^ d ≤ (H.edges.card : ℝ) :=
  Iff.rfl

/-- A propositional clause over `n` variables, represented by disjoint finite sets of positive
and negative variables (a disjunction of literals with no complementary pair). -/
@[ext]
structure BoolClause (n : ℕ) where
  /-- Variables occurring positively in the clause. -/
  pos : Finset (Fin n)
  /-- Variables occurring negatively in the clause. -/
  neg : Finset (Fin n)
  /-- Positive and negative variable sets are disjoint. -/
  disjoint : Disjoint pos neg
  deriving DecidableEq

/-- The number of literals in a clause `c`. -/
@[expose] def BoolClause.size {n : ℕ} (c : BoolClause n) : ℕ :=
  c.pos.card + c.neg.card

/-- Formula for `BoolClause.size`. -/
theorem BoolClause.size_eq {n : ℕ} (c : BoolClause n) :
    c.size = c.pos.card + c.neg.card :=
  rfl

/-- The set of variables occurring in a clause `c`. -/
@[expose] def BoolClause.vars {n : ℕ} (c : BoolClause n) : Finset (Fin n) :=
  c.pos ∪ c.neg

/-- Formula for `BoolClause.vars`. -/
theorem BoolClause.vars_eq {n : ℕ} (c : BoolClause n) :
    c.vars = c.pos ∪ c.neg :=
  rfl

/-- Cardinality of `c.vars` equals `c.size`. -/
theorem BoolClause.card_vars {n : ℕ} (c : BoolClause n) : c.vars.card = c.size :=
  Finset.card_union_of_disjoint c.disjoint

/-- Whether truth assignment `a : Fin n → Bool` satisfies clause `c`. -/
@[expose] def BoolClause.satisfied {n : ℕ} (c : BoolClause n) (a : Fin n → Bool) : Prop :=
  (∃ i ∈ c.pos, a i = true) ∨ (∃ j ∈ c.neg, a j = false)

/-- Characterization of `BoolClause.satisfied`. -/
theorem BoolClause.satisfied_iff {n : ℕ} (c : BoolClause n) (a : Fin n → Bool) :
    c.satisfied a ↔ (∃ i ∈ c.pos, a i = true) ∨ (∃ j ∈ c.neg, a j = false) :=
  Iff.rfl

/-- A `k`-SAT formula on `n` variables: a finite set of distinct clauses of size at most `k`. -/
@[ext]
structure KSatFormula (k n : ℕ) where
  /-- Distinct clauses of the formula. -/
  clauses : Finset (BoolClause n)
  /-- Each clause is a disjunction of at most `k` literals. -/
  size_le : ∀ c ∈ clauses, c.size ≤ k

/-- A `k`-SAT formula on `n` variables is `δ`-dense if it has at least `δ n ^ k` clauses
(`main.tex:140-141`). -/
def IsDenseKSat {k n : ℕ} (F : KSatFormula k n) (δ : ℝ) : Prop :=
  δ * (n : ℝ) ^ k ≤ (F.clauses.card : ℝ)

/-- Characterization of `IsDenseKSat`. -/
theorem isDenseKSat_iff {k n : ℕ} (F : KSatFormula k n) (δ : ℝ) :
    IsDenseKSat F δ ↔ δ * (n : ℝ) ^ k ≤ (F.clauses.card : ℝ) :=
  Iff.rfl

/-! ### Polynomial Integer Programs and `c`-Smooth Polynomials (`main.tex:144-161`) -/

/-- Monomial degree (sum of exponents) of an exponent vector `m : Fin n →₀ ℕ`. -/
@[expose] def monomialDeg {n : ℕ} (m : Fin n →₀ ℕ) : ℕ :=
  m.sum fun _ e ↦ e

/-- Formula for `monomialDeg`. -/
theorem monomialDeg_eq {n : ℕ} (m : Fin n →₀ ℕ) :
    monomialDeg m = m.sum fun _ e ↦ e :=
  rfl

/-- A Polynomial Integer Program (PIP) with `n` binary variables and `m` two-sided polynomial
constraints `lower j ≤ constr j x ≤ upper j` (`main.tex:144-152`). -/
@[ext]
structure PolynomialIntegerProgram (n m : ℕ) where
  /-- Objective polynomial `p(x_1, ..., x_n)`. -/
  obj : MvPolynomial (Fin n) ℝ
  /-- Constraint polynomials `p_1, ..., p_m`. -/
  constr : Fin m → MvPolynomial (Fin n) ℝ
  /-- Lower bounds `l_1, ..., l_m`. -/
  lower : Fin m → ℝ
  /-- Upper bounds `u_1, ..., u_m`. -/
  upper : Fin m → ℝ

/-- A PIP has degree at most `d` if the objective and every constraint polynomial have total
degree at most `d` (`main.tex:151`). -/
def PolynomialIntegerProgram.IsDegree {n m : ℕ} (P : PolynomialIntegerProgram n m) (d : ℕ) : Prop :=
  P.obj.totalDegree ≤ d ∧ ∀ j : Fin m, (P.constr j).totalDegree ≤ d

/-- Characterization of `PolynomialIntegerProgram.IsDegree`. -/
theorem PolynomialIntegerProgram.isDegree_iff {n m : ℕ} (P : PolynomialIntegerProgram n m)
    (d : ℕ) :
    P.IsDegree d ↔ P.obj.totalDegree ≤ d ∧ ∀ j : Fin m, (P.constr j).totalDegree ≤ d :=
  Iff.rfl

/-- A binary vector `a : Fin n → Bool` is feasible for `P` when it satisfies every constraint
`P.lower j ≤ eval (vecToReal a) (P.constr j) ≤ P.upper j`. -/
def PolynomialIntegerProgram.IsFeasibleSol {n m : ℕ} (P : PolynomialIntegerProgram n m)
    (a : Fin n → Bool) : Prop :=
  ∀ j : Fin m, P.lower j ≤ MvPolynomial.eval (vecToReal a) (P.constr j) ∧
    MvPolynomial.eval (vecToReal a) (P.constr j) ≤ P.upper j

/-- Characterization of `PolynomialIntegerProgram.IsFeasibleSol`. -/
theorem PolynomialIntegerProgram.isFeasibleSol_iff {n m : ℕ} (P : PolynomialIntegerProgram n m)
    (a : Fin n → Bool) :
    P.IsFeasibleSol a ↔
      ∀ j : Fin m, P.lower j ≤ MvPolynomial.eval (vecToReal a) (P.constr j) ∧
        MvPolynomial.eval (vecToReal a) (P.constr j) ≤ P.upper j :=
  Iff.rfl

/-- A PIP is feasible if it admits at least one feasible binary solution. -/
def PolynomialIntegerProgram.IsFeasible {n m : ℕ} (P : PolynomialIntegerProgram n m) : Prop :=
  ∃ a : Fin n → Bool, P.IsFeasibleSol a

/-- Characterization of `PolynomialIntegerProgram.IsFeasible`. -/
theorem PolynomialIntegerProgram.isFeasible_iff {n m : ℕ} (P : PolynomialIntegerProgram n m) :
    P.IsFeasible ↔ ∃ a : Fin n → Bool, P.IsFeasibleSol a :=
  Iff.rfl

/-- Objective value of a PIP at a binary vector `a`. -/
noncomputable def PolynomialIntegerProgram.evalObj {n m : ℕ} (P : PolynomialIntegerProgram n m)
    (a : Fin n → Bool) : ℝ :=
  MvPolynomial.eval (vecToReal a) P.obj

/-- Evaluation formula for `PolynomialIntegerProgram.evalObj`. -/
theorem PolynomialIntegerProgram.evalObj_eq {n m : ℕ} (P : PolynomialIntegerProgram n m)
    (a : Fin n → Bool) :
    P.evalObj a = MvPolynomial.eval (vecToReal a) P.obj := by
  rfl

/-- Optimal objective value `|OPT|` of a feasible PIP, defined as the maximum of `P.evalObj a`
over all feasible binary vectors `a : Fin n → Bool` (and `0` if infeasible). -/
noncomputable def PolynomialIntegerProgram.optValue {n m : ℕ}
    (P : PolynomialIntegerProgram n m) : ℝ := by
  classical
  exact if h : (Finset.univ.filter fun a : Fin n → Bool ↦ P.IsFeasibleSol a).Nonempty then
    (Finset.univ.filter fun a : Fin n → Bool ↦ P.IsFeasibleSol a).sup' h P.evalObj
  else 0

/-- Every feasible binary solution has objective value at most `P.optValue`. -/
theorem PolynomialIntegerProgram.evalObj_le_optValue {n m : ℕ}
    (P : PolynomialIntegerProgram n m) {a : Fin n → Bool} (ha : P.IsFeasibleSol a) :
    P.evalObj a ≤ P.optValue := by
  classical
  have hmem : a ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ P.IsFeasibleSol x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
  have hne : (Finset.univ.filter fun x : Fin n → Bool ↦ P.IsFeasibleSol x).Nonempty :=
    ⟨a, hmem⟩
  rw [PolynomialIntegerProgram.optValue, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' P.evalObj hmem

/-- Every feasible PIP attains `P.optValue` at some feasible binary solution `a`. -/
theorem PolynomialIntegerProgram.exists_optSol {n m : ℕ}
    {P : PolynomialIntegerProgram n m} (hP : P.IsFeasible) :
    ∃ a : Fin n → Bool, P.IsFeasibleSol a ∧ P.evalObj a = P.optValue := by
  classical
  obtain ⟨a₀, ha₀⟩ := hP
  have hne : (Finset.univ.filter fun x : Fin n → Bool ↦ P.IsFeasibleSol x).Nonempty :=
    ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩⟩
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image _ P.evalObj hne
  refine ⟨a, (Finset.mem_filter.mp ha_mem).2, ?_⟩
  rw [PolynomialIntegerProgram.optValue, dite_eq_left_of_eq_true (eq_true hne)]
  exact le_antisymm (Finset.le_sup' P.evalObj ha_mem)
    (Finset.sup'_le hne P.evalObj fun b hb ↦ ha_max b hb)

/-- A degree-`d` polynomial `p ∈ ℝ[x_1, ..., x_n]` is `c`-smooth if `p.totalDegree ≤ d` and every
degree-`i` monomial coefficient has absolute value at most `c * n ^ (d - i)` (`main.tex:156-160`,
following Arora–Karger–Karpinski). -/
def IsSmooth {n : ℕ} (c : ℝ) (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  p.totalDegree ≤ d ∧ ∀ m : Fin n →₀ ℕ, |p.coeff m| ≤ c * (n : ℝ) ^ (d - monomialDeg m)

/-- Characterization of `IsSmooth`. -/
theorem isSmooth_iff {n : ℕ} (c : ℝ) (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    IsSmooth c d p ↔
      p.totalDegree ≤ d ∧ ∀ m : Fin n →₀ ℕ, |p.coeff m| ≤ c * (n : ℝ) ^ (d - monomialDeg m) :=
  Iff.rfl

/-- The zero polynomial is `c`-smooth for every `c ≥ 0` and degree `d`. -/
theorem isSmooth_zero {n d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsSmooth c d (0 : MvPolynomial (Fin n) ℝ) := by
  refine ⟨by simp, fun m ↦ ?_⟩
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, abs_zero]
  positivity

/-- Monotonicity of smoothness in `c`. -/
theorem IsSmooth.mono_c {n d : ℕ} {c₁ c₂ : ℝ} {p : MvPolynomial (Fin n) ℝ}
    (hp : IsSmooth c₁ d p) (hc : c₁ ≤ c₂) : IsSmooth c₂ d p :=
  ⟨hp.1, fun m ↦ (hp.2 m).trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

/-- A `c`-smooth degree-`d` PIP is a PIP whose objective and every constraint polynomial are
`c`-smooth of degree `d` (`main.tex:159-160`). -/
def IsSmoothPIP {n m : ℕ} (c : ℝ) (d : ℕ) (P : PolynomialIntegerProgram n m) : Prop :=
  IsSmooth c d P.obj ∧ ∀ j : Fin m, IsSmooth c d (P.constr j)

/-- Characterization of `IsSmoothPIP`. -/
theorem isSmoothPIP_iff {n m : ℕ} (c : ℝ) (d : ℕ) (P : PolynomialIntegerProgram n m) :
    IsSmoothPIP c d P ↔ IsSmooth c d P.obj ∧ ∀ j : Fin m, IsSmooth c d (P.constr j) :=
  Iff.rfl

/-- A `c`-smooth degree-`d` PIP has degree at most `d`. -/
theorem IsSmoothPIP.isDegree {n m d : ℕ} {c : ℝ} {P : PolynomialIntegerProgram n m}
    (hP : IsSmoothPIP c d P) : P.IsDegree d :=
  ⟨hP.1.1, fun j ↦ (hP.2 j).1⟩

/-! ### Prediction Model and Error (`main.tex:163-172`) -/

/-- Natural-number prediction error `∑_{k ∈ Fin s} [aHat (S k) ≠ a (S k)]` on a multiset sample
`S : Fin s → Fin n` (`main.tex:165-171`). -/
@[expose] def predictionErrorNat {n s : ℕ} (S : Fin s → Fin n) (a aHat : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin s ↦ aHat (S k) ≠ a (S k)).card

/-- Real-valued prediction error `error = ∑_{k ∈ Fin s} |aHat (S k) - a (S k)|`
(`main.tex:165-171`). -/
@[expose] def predictionError {n s : ℕ} (S : Fin s → Fin n) (a aHat : Fin n → Bool) : ℝ :=
  ∑ k : Fin s, |boolToReal (aHat (S k)) - boolToReal (a (S k))|

/-- Formula for `predictionError`. -/
theorem predictionError_eq {n s : ℕ} (S : Fin s → Fin n) (a aHat : Fin n → Bool) :
    predictionError S a aHat = ∑ k : Fin s, |boolToReal (aHat (S k)) - boolToReal (a (S k))| :=
  rfl

/-- `predictionError` equals the real cast of `predictionErrorNat`. -/
theorem predictionError_eq_natCast {n s : ℕ} (S : Fin s → Fin n) (a aHat : Fin n → Bool) :
    predictionError S a aHat = (predictionErrorNat S a aHat : ℝ) := by
  simp only [predictionError, predictionErrorNat, abs_boolToReal_sub, Finset.sum_boole]

/-- `predictionError` is nonnegative. -/
theorem predictionError_nonneg {n s : ℕ} (S : Fin s → Fin n) (a aHat : Fin n → Bool) :
    0 ≤ predictionError S a aHat :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `predictionErrorNat` is at most the sample size `s`. -/
theorem predictionErrorNat_le {n s : ℕ} (S : Fin s → Fin n) (a aHat : Fin n → Bool) :
    predictionErrorNat S a aHat ≤ s := by
  simpa only [predictionErrorNat, Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter fun k : Fin s ↦ aHat (S k) ≠ a (S k))

/-- `predictionError` is at most the sample size `s`. -/
theorem predictionError_le {n s : ℕ} (S : Fin s → Fin n) (a aHat : Fin n → Bool) :
    predictionError S a aHat ≤ s := by
  rw [predictionError_eq_natCast]
  exact Nat.cast_le.mpr (predictionErrorNat_le S a aHat)

/-- Relative prediction error `error / s` lies in `[0, 1]` for `s > 0`. -/
theorem predictionError_div_le_one {n s : ℕ} (S : Fin s → Fin n) (a aHat : Fin n → Bool) :
    predictionError S a aHat / (s : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hs)).mpr (predictionError_le S a aHat)

/-- Prediction error vanishes when predictions are exact on the sample `S`. -/
theorem predictionError_eq_zero_of_eq {n s : ℕ} {S : Fin s → Fin n} {a aHat : Fin n → Bool}
    (h : ∀ k : Fin s, aHat (S k) = a (S k)) :
    predictionError S a aHat = 0 := by
  simp only [predictionError]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [h k]

/-! ### Learning-Augmented Approximation (LAA) Framework (`main.tex:175-183`) -/

/-- A randomized algorithm returning a real objective value `val ω` under a probability measure `μ`
is an `α`-approximation with probability at least `p` against optimum `opt` when
`μ.real {ω | α * opt ≤ val ω} ≥ p`. -/
def IsApproxWithProb {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (val : Ω → ℝ) (opt α p : ℝ) : Prop :=
  p ≤ μ.real {ω | α * opt ≤ val ω}

/-- Characterization of `IsApproxWithProb`. -/
theorem isApproxWithProb_iff {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (val : Ω → ℝ) (opt α p : ℝ) :
    IsApproxWithProb μ val opt α p ↔ p ≤ μ.real {ω | α * opt ≤ val ω} :=
  Iff.rfl

/-- An algorithm parameterized by a predictor `aHat` is `α`-consistent with probability `p` if it
achieves an `α`-approximation with probability at least `p` whenever `aHat = a` (zero prediction
error) (`main.tex:180`). -/
def IsConsistent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : (Fin n → Bool) → MeasureTheory.Measure Ω) (val : (Fin n → Bool) → Ω → ℝ)
    (a : Fin n → Bool) (opt α p : ℝ) : Prop :=
  IsApproxWithProb (μ a) (val a) opt α p

/-- Characterization of `IsConsistent`. -/
theorem isConsistent_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : (Fin n → Bool) → MeasureTheory.Measure Ω) (val : (Fin n → Bool) → Ω → ℝ)
    (a : Fin n → Bool) (opt α p : ℝ) :
    IsConsistent μ val a opt α p ↔ p ≤ (μ a).real {ω | α * opt ≤ val a ω} :=
  Iff.rfl

/-- An algorithm is `β`-robust with probability `p` if it achieves a `β`-approximation with
probability at least `p` for every predictor `aHat` (`main.tex:181`). -/
def IsRobust {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : (Fin n → Bool) → MeasureTheory.Measure Ω) (val : (Fin n → Bool) → Ω → ℝ)
    (opt β p : ℝ) : Prop :=
  ∀ aHat : Fin n → Bool, IsApproxWithProb (μ aHat) (val aHat) opt β p

/-- Characterization of `IsRobust`. -/
theorem isRobust_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : (Fin n → Bool) → MeasureTheory.Measure Ω) (val : (Fin n → Bool) → Ω → ℝ)
    (opt β p : ℝ) :
    IsRobust μ val opt β p ↔
      ∀ aHat : Fin n → Bool, p ≤ (μ aHat).real {ω | β * opt ≤ val aHat ω} :=
  Iff.rfl

/-- An algorithm whose randomness carries an observed prediction error `err aHat ω` is
`γ`-smooth with probability `p` when `γ` is continuous and `val aHat ω ≥ γ (err aHat ω) * opt`
holds with probability at least `p` for every predictor `aHat` (`main.tex:182`). -/
def IsSmoothApprox {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : (Fin n → Bool) → MeasureTheory.Measure Ω) (val : (Fin n → Bool) → Ω → ℝ)
    (err : (Fin n → Bool) → Ω → ℝ) (opt : ℝ) (γ : ℝ → ℝ) (p : ℝ) : Prop :=
  Continuous γ ∧ ∀ aHat : Fin n → Bool,
    p ≤ (μ aHat).real {ω | γ (err aHat ω) * opt ≤ val aHat ω}

/-- Characterization of `IsSmoothApprox`. -/
theorem isSmoothApprox_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : (Fin n → Bool) → MeasureTheory.Measure Ω) (val : (Fin n → Bool) → Ω → ℝ)
    (err : (Fin n → Bool) → Ω → ℝ) (opt : ℝ) (γ : ℝ → ℝ) (p : ℝ) :
    IsSmoothApprox μ val err opt γ p ↔
      Continuous γ ∧ ∀ aHat : Fin n → Bool,
        p ≤ (μ aHat).real {ω | γ (err aHat ω) * opt ≤ val aHat ω} :=
  Iff.rfl

/-! ### Two-Sided Linear Constraints (`main.tex:579-606`) -/

/-- A two-sided linear constraint `lower ≤ constTerm + ∑ i, y i * coeffs i ≤ upper` on `ℝ^n`. -/
@[ext]
structure LinearConstraint (n : ℕ) where
  /-- Constant term `t`. -/
  constTerm : ℝ
  /-- Linear coefficients `eHat_i`. -/
  coeffs : Fin n → ℝ
  /-- Lower bound. -/
  lower : ℝ
  /-- Upper bound. -/
  upper : ℝ

/-- Satisfaction of a `LinearConstraint` by a vector `y : Fin n → ℝ`. -/
@[expose] def LinearConstraint.Satisfies {n : ℕ} (lc : LinearConstraint n) (y : Fin n → ℝ) : Prop :=
  lc.lower ≤ lc.constTerm + ∑ i : Fin n, y i * lc.coeffs i ∧
    lc.constTerm + ∑ i : Fin n, y i * lc.coeffs i ≤ lc.upper

/-- Characterization of `LinearConstraint.Satisfies`. -/
theorem LinearConstraint.satisfies_iff {n : ℕ} (lc : LinearConstraint n) (y : Fin n → ℝ) :
    lc.Satisfies y ↔
      lc.lower ≤ lc.constTerm + ∑ i : Fin n, y i * lc.coeffs i ∧
        lc.constTerm + ∑ i : Fin n, y i * lc.coeffs i ≤ lc.upper :=
  Iff.rfl

end Papers.arxiv_2402_02062
