module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fanchen Bu, Hyeonsoo Jo, Soo Yong Lee, Sungsoo Ahn, and Kijung Shin, "Tackling Prevalent
Conditions in Unsupervised Combinatorial Optimization: Cardinality, Minimum, Covering, and More",
arXiv:2405.08424 (v1), https://arxiv.org/abs/2405.08424. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2405_08424.Pipeline
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Applications to Robust Coloring (Section 5.3 and Appendix A)

Formalization of Section 5.3 and Appendix A of `arXiv:2405.08424v1`:

- **Symmetric edge lifts and conflict edge partition**: `edgeProbLift`, `sameEndpointColorBool`,
  `sym2PairProd`, hard conflicts `rcHardEdges`, soft conflicts `rcSoftEdges`, and hard-conflict
  feasibility set `rcFeasible`.
- **Discrete objectives and tight upper bounds**: hard conflict count
  `rcHardObj`, soft conflict log-survival penalty `rcSoftObj`, nonnegativity `rcSoftObj_nonneg`,
  survival-probability identity `exp_neg_rcSoftObj_eq_prod`, and tight upper bounds
  `rcHardTightUB` and `rcSoftTightUB`.
- **Categorical expectations and pipeline guarantees**: `rcHardProbObj`,
  `rcSoftProbObj`, `rcProbObj`, expectation identities `rcHardProbObj_eq_catExp` and
  `rcSoftProbObj_eq_catExp`, global differentiability `differentiable_rcProbObj`, non-binary
  entry-wise concavity `isEntrywiseConcaveNonbin_rcProbObj`, penalized expectation upper bound
  `rcProbObj_ge_expected_penalized`, minimizer preservation `rcProbObj_min_eq_feasible_min`, and
  finite termination of non-binary greedy derandomization `exists_greedyDerNonbin_rc`.
- **Incremental differences and non-degenerate witness**: `rcHardIncre_eq`,
  `rcSoftIncre_eq`, `rcIncre_eq`, and 3-node triangle witness
  `robustColoring_nondegenerate_witness`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2405_08424`:

- `edgeProbLift`, `rcHardEdges`,
  `rcSoftEdges`, `rcFeasible`,
  `rcHardObj`, `rcSoftObj`.
- `rcHardTightUB`, `rcSoftTightUB`.
- `rcHardProbObj`, `rcSoftProbObj`,
  `rcProbObj`, `rcHardProbObj_eq_catExp`,
  `rcSoftProbObj_eq_catExp`, `differentiable_rcProbObj`,
  `isEntrywiseConcaveNonbin_rcProbObj`,
  `rcProbObj_ge_expected_penalized`,
  `rcProbObj_min_eq_feasible_min`,
  `exists_greedyDerNonbin_rc`.
- `rcHardIncre_eq`, `rcSoftIncre_eq`,
  `rcIncre_eq`, `robustColoring_nondegenerate_witness`.

## Source correspondence

Compiled LaTeX source `arXiv:2405.08424v1`:

- `050probl.tex` and `A01proof.tex`: robust coloring tight upper
  bounds, expectations, and incremental differences.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_08424

private lemma differentiable_finset_sum_rc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [differentiable_const]
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma catExp_finset_sum_rc {V ι : Type*} [Fintype V] {c : ℕ}
    (s : Finset ι) (g : ι → (V → Fin c) → ℝ) (p : V → Fin c → ℝ) :
    catExp (fun X ↦ ∑ i ∈ s, g i X) p = ∑ i ∈ s, catExp (g i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp [catExp_def]
  | insert a s ha ih =>
    have hfn : (fun X ↦ ∑ i ∈ insert a s, g i X) = g a + fun X ↦ ∑ i ∈ s, g i X := by
      ext X; simp [Finset.sum_insert ha]
    rw [hfn, catExp_add, ih, Finset.sum_insert ha]

/-- Lift of a symmetric vertex-pair function `P : V → V → ℝ` to unordered pairs `Sym2 V`. -/
def edgeProbLift {V : Type*} (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u) : Sym2 V → ℝ :=
  Sym2.lift ⟨P, hP⟩

/-- Definitional unfolding of `Papers.arxiv_2405_08424.edgeProbLift`. -/
lemma edgeProbLift_def {V : Type*} (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u) :
    edgeProbLift P hP = Sym2.lift ⟨P, hP⟩ := rfl

/-- Evaluating `edgeProbLift P hP` on `s(u, v)` returns `P u v`. -/
@[simp, grind =]
lemma edgeProbLift_mk {V : Type*} (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u) (u v : V) :
    edgeProbLift P hP s(u, v) = P u v := rfl

/-- Boolean indicator of whether an unordered pair `e : Sym2 V` has equal endpoints under `X`. -/
def sameEndpointColorBool {V : Type*} {c : ℕ} (X : V → Fin c) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v ↦ decide (X u = X v), fun u v ↦ by simp [eq_comm]⟩

/-- Evaluating `sameEndpointColorBool X` on `s(u, v)` returns `decide (X u = X v)`. -/
@[simp, grind =]
lemma sameEndpointColorBool_mk {V : Type*} {c : ℕ} (X : V → Fin c) (u v : V) :
    sameEndpointColorBool X s(u, v) = decide (X u = X v) := rfl

/-- Symmetric pair product `p u r * p v r` lifted to `Sym2 V`. -/
def sym2PairProd {V : Type*} {c : ℕ} (p : V → Fin c → ℝ) (r : Fin c) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ p u r * p v r, fun u v ↦ mul_comm (p u r) (p v r)⟩

/-- Evaluating `sym2PairProd p r` on `s(u, v)` returns `p u r * p v r`. -/
@[simp, grind =]
lemma sym2PairProd_mk {V : Type*} {c : ℕ} (p : V → Fin c → ℝ) (r : Fin c) (u v : V) :
    sym2PairProd p r s(u, v) = p u r * p v r := rfl

/-- Hard conflict edges $E_h := \{e \in E \mid P(e) = 1\}$. -/
noncomputable def rcHardEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e ↦ edgeProbLift P hP e = 1)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.rcHardEdges`. -/
lemma rcHardEdges_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u) :
    rcHardEdges G P hP = by
      classical
      exact G.edgeFinset.filter (fun e ↦ edgeProbLift P hP e = 1) := rfl

/-- Membership in `rcHardEdges G P hP` on `s(u, v)` holds iff `G.Adj u v ∧ P u v = 1`. -/
@[simp, grind =]
lemma mem_rcHardEdges_mk {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (u v : V) :
    s(u, v) ∈ rcHardEdges G P hP ↔ G.Adj u v ∧ P u v = 1 := by
  classical
  simp [rcHardEdges_def]

/-- Soft conflict edges $E_s := \{e \in E \mid P(e) < 1\}$. -/
noncomputable def rcSoftEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e ↦ edgeProbLift P hP e < 1)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.rcSoftEdges`. -/
lemma rcSoftEdges_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u) :
    rcSoftEdges G P hP = by
      classical
      exact G.edgeFinset.filter (fun e ↦ edgeProbLift P hP e < 1) := rfl

/-- Membership in `rcSoftEdges G P hP` on `s(u, v)` holds iff `G.Adj u v ∧ P u v < 1`. -/
@[simp, grind =]
lemma mem_rcSoftEdges_mk {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (u v : V) :
    s(u, v) ∈ rcSoftEdges G P hP ↔ G.Adj u v ∧ P u v < 1 := by
  classical
  simp [rcSoftEdges_def]

/-- Feasible $c$-colorings $\mathcal{C}_1 = \{X : V \to \mathrm{Fin}\,c \mid \forall (u, v) \in
E_h,\, X_u \neq X_v\}$ avoiding all hard conflicts. -/
def rcFeasible {V : Type*} (G : SimpleGraph V) (P : V → V → ℝ) (c : ℕ) :
    Set (V → Fin c) :=
  {X | ∀ u v, G.Adj u v → P u v = 1 → X u ≠ X v}

/-- Definitional unfolding of `Papers.arxiv_2405_08424.rcFeasible`. -/
lemma rcFeasible_def {V : Type*} (G : SimpleGraph V) (P : V → V → ℝ) (c : ℕ) :
    rcFeasible G P c = {X | ∀ u v, G.Adj u v → P u v = 1 → X u ≠ X v} := rfl

/-- Membership in `rcFeasible G P c` holds iff every hard edge has distinct endpoint colors. -/
@[simp, grind =]
lemma mem_rcFeasible_iff {V : Type*} {G : SimpleGraph V} {P : V → V → ℝ} {c : ℕ}
    {X : V → Fin c} :
    X ∈ rcFeasible G P c ↔ ∀ u v, G.Adj u v → P u v = 1 → X u ≠ X v :=
  Iff.rfl

/-- Classical decidable membership instance for `Papers.arxiv_2405_08424.rcFeasible`. -/
noncomputable instance instDecidablePredMemRcFeasible {V : Type*} (G : SimpleGraph V)
    (P : V → V → ℝ) (c : ℕ) : DecidablePred (· ∈ rcFeasible G P c) :=
  Classical.decPred _

/-- Number of violated hard conflicts $\hat{g}_1(X) = |\{e \in E_h \mid X_u = X_v\}|$. -/
noncomputable def rcHardObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) (X : V → Fin c) : ℝ :=
  ((rcHardEdges G P hP).filter (fun e ↦ sameEndpointColorBool X e = true)).card

/-- Definitional unfolding of `Papers.arxiv_2405_08424.rcHardObj`. -/
lemma rcHardObj_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) (X : V → Fin c) :
    rcHardObj G P hP c X =
      ((rcHardEdges G P hP).filter (fun e ↦ sameEndpointColorBool X e = true)).card := rfl

/-- Log-survival soft-conflict penalty
$f_2(X) = \hat{f}_2(X) = -\sum_{e = \{u, v\} \in E_s : X_u = X_v} \log(1 - P(e))$. -/
noncomputable def rcSoftObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) (X : V → Fin c) : ℝ :=
  - ∑ e ∈ (rcSoftEdges G P hP).filter (fun e ↦ sameEndpointColorBool X e = true),
    Real.log (1 - edgeProbLift P hP e)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.rcSoftObj`. -/
lemma rcSoftObj_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) (X : V → Fin c) :
    rcSoftObj G P hP c X =
      - ∑ e ∈ (rcSoftEdges G P hP).filter (fun e ↦ sameEndpointColorBool X e = true),
        Real.log (1 - edgeProbLift P hP e) := rfl

/-- Nonnegativity of `rcSoftObj` when all edge probabilities lie in `[0, 1]`. -/
lemma rcSoftObj_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : V → V → ℝ} (hP : ∀ u v, P u v = P v u)
    (hP_mem : ∀ u v, G.Adj u v → P u v ∈ Set.Icc 0 1) (c : ℕ) (X : V → Fin c) :
    0 ≤ rcSoftObj G P hP c X := by
  classical
  rw [rcSoftObj_def, neg_nonneg]
  refine Finset.sum_nonpos fun e he ↦ ?_
  have he_soft : e ∈ rcSoftEdges G P hP := (Finset.mem_filter.mp he).1
  rcases e with ⟨u, v⟩
  rw [mem_rcSoftEdges_mk] at he_soft
  have hmem := hP_mem u v he_soft.1
  have hpos : 0 < 1 - P u v := sub_pos.mpr he_soft.2
  have hle1 : 1 - P u v ≤ 1 := sub_le_self 1 hmem.1
  exact Real.log_nonpos hpos.le hle1

/-- Exponential identity $\exp(-\hat{f}_2(X)) = \prod_{e = \{u, v\} \in E_s : X_u = X_v}
(1 - P(e))$ linking `rcSoftObj` to the soft-conflict survival probability. -/
theorem exp_neg_rcSoftObj_eq_prod {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : V → V → ℝ} (hP : ∀ u v, P u v = P v u)
    (c : ℕ) (X : V → Fin c) :
    Real.exp (- rcSoftObj G P hP c X) =
      ∏ e ∈ (rcSoftEdges G P hP).filter (fun e ↦ sameEndpointColorBool X e = true),
        (1 - edgeProbLift P hP e) := by
  rw [rcSoftObj_def, neg_neg, Real.exp_sum]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  have he_soft : e ∈ rcSoftEdges G P hP := (Finset.mem_filter.mp he).1
  rcases e with ⟨u, v⟩
  rw [mem_rcSoftEdges_mk] at he_soft
  exact Real.exp_log (sub_pos.mpr he_soft.2)

/-- Whenever a hard-conflict-free $c$-coloring exists, `rcHardObj G P hP c` is a tight upper
bound of $\mathbb{1}[X \notin \mathcal{C}_1]$. -/
theorem rcHardTightUB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) (hfeas : (rcFeasible G P c).Nonempty) :
    @IsTightUB (V → Fin c) _ ⟨hfeas.some⟩
      (fun X : V → Fin c ↦ if X ∉ rcFeasible G P c then (1 : ℝ) else 0)
      (rcHardObj G P hP c) := by
  let instN : Nonempty (V → Fin c) := ⟨hfeas.some⟩
  refine (@isTightUB_indicator_iff (V → Fin c) _ instN (rcFeasible G P c)
    (instDecidablePredMemRcFeasible G P c) hfeas (rcHardObj G P hP c)).mpr
    ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · rw [mem_rcFeasible_iff] at hX
    push Not at hX
    obtain ⟨u, v, hadj, hP1, huv⟩ := hX
    have hmem : s(u, v) ∈ (rcHardEdges G P hP).filter (fun e ↦ sameEndpointColorBool X e = true) :=
      Finset.mem_filter.mpr
        ⟨(mem_rcHardEdges_mk G P hP u v).mpr ⟨hadj, hP1⟩, by simp [huv]⟩
    have hpos : 1 ≤ ((rcHardEdges G P hP).filter
        (fun e ↦ sameEndpointColorBool X e = true)).card :=
      Finset.card_pos.mpr ⟨s(u, v), hmem⟩
    rw [rcHardObj_def]
    exact_mod_cast hpos
  · rw [mem_rcFeasible_iff] at hX
    have hempty : (rcHardEdges G P hP).filter (fun e ↦ sameEndpointColorBool X e = true) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun e he ↦ ?_
      rcases e with ⟨u, v⟩
      rw [mem_rcHardEdges_mk] at he
      simp [hX u v he.1 he.2]
    rw [rcHardObj_def, hempty, Finset.card_empty, Nat.cast_zero]

/-- `rcSoftObj G P hP c` is a tight upper bound of itself. -/
theorem rcSoftTightUB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) [Nonempty (V → Fin c)] :
    IsTightUB (rcSoftObj G P hP c) (rcSoftObj G P hP c) :=
  isTightUB_self (rcSoftObj G P hP c)

/-- Probabilistic hard-conflict objective
$\tilde{g}_1(p) = \sum_{(u, v) \in E_h} \sum_{r = 0}^{c - 1} p_{ur} p_{vr}$. -/
noncomputable def rcHardProbObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) (p : V → Fin c → ℝ) : ℝ :=
  ∑ e ∈ rcHardEdges G P hP, ∑ r : Fin c, sym2PairProd p r e

/-- Definitional unfolding of `Papers.arxiv_2405_08424.rcHardProbObj`. -/
lemma rcHardProbObj_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) (p : V → Fin c → ℝ) :
    rcHardProbObj G P hP c p =
      ∑ e ∈ rcHardEdges G P hP, ∑ r : Fin c, sym2PairProd p r e := rfl

/-- Probabilistic soft-conflict objective
$\tilde{f}_2(p) = -\sum_{e = (u, v) \in E_s} \sum_{r = 0}^{c - 1}
p_{ur} p_{vr} \log(1 - P(e))$. -/
noncomputable def rcSoftProbObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) (p : V → Fin c → ℝ) : ℝ :=
  - ∑ e ∈ rcSoftEdges G P hP, (∑ r : Fin c, sym2PairProd p r e) * Real.log (1 - edgeProbLift P hP e)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.rcSoftProbObj`. -/
lemma rcSoftProbObj_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) (p : V → Fin c → ℝ) :
    rcSoftProbObj G P hP c p =
      - ∑ e ∈ rcSoftEdges G P hP,
        (∑ r : Fin c, sym2PairProd p r e) * Real.log (1 - edgeProbLift P hP e) := rfl

/-- Combined probabilistic robust coloring objective
$\tilde{f}_{\mathrm{RC}}(p) = \tilde{f}_2(p) + \beta \tilde{g}_1(p)$. -/
noncomputable def rcProbObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) (β : ℝ) (p : V → Fin c → ℝ) : ℝ :=
  rcSoftProbObj G P hP c p + β * rcHardProbObj G P hP c p

/-- Definitional unfolding of `Papers.arxiv_2405_08424.rcProbObj`. -/
lemma rcProbObj_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) (β : ℝ) (p : V → Fin c → ℝ) :
    rcProbObj G P hP c β p = rcSoftProbObj G P hP c p + β * rcHardProbObj G P hP c p := rfl

private lemma catExp_sameEndpointColor_pair {V : Type*} [Fintype V] {c : ℕ}
    {u v : V} (huv : u ≠ v) {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp (fun X : V → Fin c ↦ if X u = X v then (1 : ℝ) else 0) p =
      ∑ r : Fin c, p u r * p v r := by
  classical
  have hind : (fun X : V → Fin c ↦ if X u = X v then (1 : ℝ) else 0) =
      fun X : V → Fin c ↦ ∑ r : Fin c, (if X u = r then 1 else 0) * (if X v = r then 1 else 0) := by
    ext X
    simp only [mul_ite, mul_one, mul_zero]
    split_ifs with h <;> simp [h, eq_comm]
  rw [hind, catExp_finset_sum_rc]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [catExp_eq_sum]
  have hterm : ∀ X : V → Fin c,
      catProb p X * ((if X u = r then (1 : ℝ) else 0) * (if X v = r then 1 else 0)) =
        ∏ w : V, if w = u then (if X w = r then p u r else 0)
          else if w = v then (if X w = r then p v r else 0)
          else p w (X w) := by
    intro X
    rw [catProb_def, ← Finset.mul_prod_erase Finset.univ (fun w ↦ p w (X w)) (Finset.mem_univ u)]
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase u) (fun w ↦ p w (X w)) hv_mem]
    have hprod_eq :
        (∏ w : V, if w = u then (if X w = r then p u r else 0)
          else if w = v then (if X w = r then p v r else 0)
          else p w (X w)) =
          (if X u = r then p u r else 0) * (if X v = r then p v r else 0) *
            ∏ w ∈ (Finset.univ.erase u).erase v, p w (X w) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem]
      simp only [↓reduceIte, huv.symm]
      have hrest :
          (∏ w ∈ (Finset.univ.erase u).erase v,
            if w = u then (if X w = r then p u r else 0)
            else if w = v then (if X w = r then p v r else 0)
            else p w (X w)) =
            ∏ w ∈ (Finset.univ.erase u).erase v, p w (X w) :=
        Finset.prod_congr rfl fun w hw ↦ by
          have hwv : w ≠ v := Finset.ne_of_mem_erase hw
          have hwu : w ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
          simp [hwu, hwv]
      rw [hrest]; ring
    rw [hprod_eq]
    by_cases hXu : X u = r <;> by_cases hXv : X v = r <;> simp [hXu, hXv, mul_assoc]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun w (s : Fin c) ↦
    if w = u then (if s = r then p u r else 0)
    else if w = v then (if s = r then p v r else 0)
    else p w s),
    ← Finset.prod_mul_prod_compl ({u, v} : Finset V)]
  have h1 : (∏ w ∈ ({u, v} : Finset V), ∑ s : Fin c,
      if w = u then (if s = r then p u r else 0)
      else if w = v then (if s = r then p v r else 0)
      else p w s) = p u r * p v r := by
    rw [Finset.prod_pair huv]
    simp [huv.symm]
  have h2 : (∏ w ∈ ({u, v} : Finset V)ᶜ, ∑ s : Fin c,
      if w = u then (if s = r then p u r else 0)
      else if w = v then (if s = r then p v r else 0)
      else p w s) = 1 :=
    Finset.prod_eq_one fun w hw ↦ by
      have hnot : w ≠ u ∧ w ≠ v := by simpa [not_or] using Finset.mem_compl.mp hw
      simp [hnot.1, hnot.2, hp.2 w]
  rw [h1, h2, mul_one]

private lemma catExp_sameEndpointColor {V : Type*} [Fintype V] {c : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp (fun X : V → Fin c ↦ if sameEndpointColorBool X e = true then (1 : ℝ) else 0) p =
      ∑ r : Fin c, sym2PairProd p r e := by
  induction e using Sym2.ind with
  | _ u v =>
    simpa using catExp_sameEndpointColor_pair (G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)) hp

/-- For any row-stochastic `p`, the categorical expectation of `rcHardObj G P hP c` equals
`rcHardProbObj G P hP c p`. -/
theorem rcHardProbObj_eq_catExp {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp (rcHardObj G P hP c) p = rcHardProbObj G P hP c p := by
  classical
  have hfun : rcHardObj G P hP c =
      fun X : V → Fin c ↦ ∑ e ∈ rcHardEdges G P hP,
        if sameEndpointColorBool X e = true then (1 : ℝ) else 0 := by
    ext X
    rw [rcHardObj_def, Finset.card_filter]
    push_cast; rfl
  rw [hfun, catExp_finset_sum_rc, rcHardProbObj_def]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [rcHardEdges_def] at he
  exact catExp_sameEndpointColor (Finset.mem_filter.mp he).1 hp

/-- For any row-stochastic `p`, the categorical expectation of `rcSoftObj G P hP c` equals
`rcSoftProbObj G P hP c p`. -/
theorem rcSoftProbObj_eq_catExp {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp (rcSoftObj G P hP c) p = rcSoftProbObj G P hP c p := by
  classical
  have hfun : rcSoftObj G P hP c =
      - fun X : V → Fin c ↦ ∑ e ∈ rcSoftEdges G P hP,
        Real.log (1 - edgeProbLift P hP e) *
          (if sameEndpointColorBool X e = true then (1 : ℝ) else 0) := by
    ext X
    simp [rcSoftObj_def, Finset.sum_filter, mul_comm]
  rw [hfun, catExp_neg, catExp_finset_sum_rc, rcSoftProbObj_def]
  congr 1
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [rcSoftEdges_def] at he
  have hsmul :
      (fun X : V → Fin c ↦ Real.log (1 - edgeProbLift P hP e) *
        if sameEndpointColorBool X e = true then (1 : ℝ) else 0) =
      Real.log (1 - edgeProbLift P hP e) •
        fun X : V → Fin c ↦ if sameEndpointColorBool X e = true then (1 : ℝ) else 0 := rfl
  have hterm :
      catExp (fun X : V → Fin c ↦ Real.log (1 - edgeProbLift P hP e) *
        if sameEndpointColorBool X e = true then (1 : ℝ) else 0) p =
      (∑ r : Fin c, sym2PairProd p r e) * Real.log (1 - edgeProbLift P hP e) := by
    rw [hsmul, catExp_smul,
      catExp_sameEndpointColor (Finset.mem_filter.mp he).1 hp, mul_comm]
  exact hterm

/-- For any row-stochastic `p`, `rcProbObj G P hP c β p` equals `penalizedProbObjNonbin`
applied to `rcSoftObj G P hP c` and `rcHardObj G P hP c`. -/
theorem rcProbObj_eq_penalizedProbObjNonbin {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) (β : ℝ) {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    rcProbObj G P hP c β p =
      penalizedProbObjNonbin (rcSoftObj G P hP c) (rcHardObj G P hP c) β p := by
  rw [rcProbObj_def, penalizedProbObjNonbin_def, rcSoftProbObj_eq_catExp G P hP c hp,
    rcHardProbObj_eq_catExp G P hP c hp]

private lemma differentiable_sym2PairProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} {c : ℕ} (f : E → V → Fin c → ℝ)
    (hf : ∀ w r, Differentiable ℝ (fun x ↦ f x w r)) (r : Fin c) (e : Sym2 V) :
    Differentiable ℝ (fun x ↦ sym2PairProd (f x) r e) := by
  induction e using Sym2.ind with
  | _ u v => exact (hf u r).mul (hf v r)

/-- Global differentiability of `rcProbObj G P hP c β`. -/
theorem differentiable_rcProbObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) (β : ℝ) :
    Differentiable ℝ (rcProbObj G P hP c β) := by
  have hfun : rcProbObj G P hP c β =
      fun p : V → Fin c → ℝ ↦ rcSoftProbObj G P hP c p + β * rcHardProbObj G P hP c p :=
    funext fun p ↦ rcProbObj_def G P hP c β p
  rw [hfun]
  have hcoord : ∀ (w : V) (r : Fin c), Differentiable ℝ (fun p : V → Fin c → ℝ ↦ p w r) :=
    fun w r ↦ differentiable_pi.mp (differentiable_pi.mp differentiable_id w) r
  have hsoft : Differentiable ℝ (rcSoftProbObj G P hP c) := by
    have hs : rcSoftProbObj G P hP c =
        fun p ↦ - ∑ e ∈ rcSoftEdges G P hP,
          (∑ r : Fin c, sym2PairProd p r e) * Real.log (1 - edgeProbLift P hP e) :=
      funext fun p ↦ rcSoftProbObj_def G P hP c p
    rw [hs]
    refine (differentiable_finset_sum_rc _ _ fun e _ ↦ ?_).neg
    exact (differentiable_finset_sum_rc Finset.univ _ fun r _ ↦
      differentiable_sym2PairProd (fun p : V → Fin c → ℝ ↦ p) hcoord r e).mul_const _
  have hhard : Differentiable ℝ (rcHardProbObj G P hP c) := by
    have hh : rcHardProbObj G P hP c =
        fun p ↦ ∑ e ∈ rcHardEdges G P hP, ∑ r : Fin c, sym2PairProd p r e :=
      funext fun p ↦ rcHardProbObj_def G P hP c p
    rw [hh]
    refine differentiable_finset_sum_rc _ _ fun e _ ↦ ?_
    exact differentiable_finset_sum_rc Finset.univ _ fun r _ ↦
      differentiable_sym2PairProd (fun p : V → Fin c → ℝ ↦ p) hcoord r e
  exact hsoft.add (hhard.const_mul β)

/-- Non-binary entry-wise concavity of `rcProbObj G P hP c β` for any `0 ≤ β`. -/
theorem isEntrywiseConcaveNonbin_rcProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IsEntrywiseConcaveNonbin (rcProbObj G P hP c β) := by
  rw [isEntrywiseConcaveNonbin_def]
  intro p hp i
  have hpen := isEntrywiseConcaveNonbin_penalizedProbObjNonbin
    (rcSoftObj G P hP c) (rcHardObj G P hP c) hβ p hp i
  have hleft :
      (∑ r : Fin c, p i r * rcProbObj G P hP c β (localDerNonbin i r p)) =
        ∑ r : Fin c, p i r *
          penalizedProbObjNonbin (rcSoftObj G P hP c) (rcHardObj G P hP c) β
            (localDerNonbin i r p) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [rcProbObj_eq_penalizedProbObjNonbin G P hP c β (hp.localDerNonbin i r)]
  rw [hleft, rcProbObj_eq_penalizedProbObjNonbin G P hP c β hp]
  exact hpen

/-- Penalized expectation upper bound for `rcProbObj` on row-stochastic matrices `p`. -/
theorem rcProbObj_ge_expected_penalized {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) {β : ℝ} (hβ : 0 ≤ β) {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp (rcSoftObj G P hP c) p +
        β * catEventProb (fun X : V → Fin c ↦ X ∉ rcFeasible G P c) p ≤
      rcProbObj G P hP c β p := by
  rw [rcProbObj_eq_penalizedProbObjNonbin G P hP c β hp]
  refine penalizedProbObjNonbin_ge_expected_penalized hβ (fun _ ↦ le_rfl) (fun X ↦ ?_) hp
  by_cases hX : X ∈ rcFeasible G P c
  · simp only [hX, not_true_eq_false, ↓reduceIte, rcHardObj_def, Nat.cast_nonneg]
  · rw [ite_eq_left hX]
    rw [mem_rcFeasible_iff] at hX
    push Not at hX
    obtain ⟨u, v, hadj, hP1, huv⟩ := hX
    have hmem : s(u, v) ∈ (rcHardEdges G P hP).filter (fun e ↦ sameEndpointColorBool X e = true) :=
      Finset.mem_filter.mpr
        ⟨(mem_rcHardEdges_mk G P hP u v).mpr ⟨hadj, hP1⟩, by simp [huv]⟩
    have hpos : 1 ≤ ((rcHardEdges G P hP).filter
        (fun e ↦ sameEndpointColorBool X e = true)).card :=
      Finset.card_pos.mpr ⟨s(u, v), hmem⟩
    rw [rcHardObj_def]
    exact_mod_cast hpos

/-- Minimizer preservation for `rcProbObj` over row-stochastic matrices when `P` takes values
in `[0, 1]`, `(rcFeasible G P c).Nonempty`, and $\beta > \max_{X \in \mathcal{C}_1} f_2(X)$. -/
theorem rcProbObj_min_eq_feasible_min {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : V → V → ℝ} (hP : ∀ u v, P u v = P v u)
    (hP_mem : ∀ u v, G.Adj u v → P u v ∈ Set.Icc 0 1) (c : ℕ)
    (hfeas : (rcFeasible G P c).Nonempty)
    {β : ℝ} (hβ : ∀ X ∈ rcFeasible G P c, rcSoftObj G P hP c X < β) :
    IsLeast
        (rcProbObj G P hP c β '' {p | isRowStochastic p})
        (sInf (rcSoftObj G P hP c '' rcFeasible G P c)) ∧
      ∀ p : V → Fin c → ℝ,
        (IsDiscreteProbNonbin p ∧
          rcProbObj G P hP c β p = sInf (rcSoftObj G P hP c '' rcFeasible G P c)) ↔
          ∃ X ∈ rcFeasible G P c,
            rcSoftObj G P hP c X = sInf (rcSoftObj G P hP c '' rcFeasible G P c) ∧
            p = fun i r ↦ if r = X i then 1 else 0 := by
  classical
  let instN : Nonempty (V → Fin c) := ⟨hfeas.some⟩
  have himg : (rcProbObj G P hP c β '' {p | isRowStochastic p}) =
      (penalizedProbObjNonbin (rcSoftObj G P hP c) (rcHardObj G P hP c) β ''
        {p | isRowStochastic p}) := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (rcProbObj_eq_penalizedProbObjNonbin G P hP c β hp).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rcProbObj_eq_penalizedProbObjNonbin G P hP c β hp⟩
  have hmain := @penalizedProbObjNonbin_min_eq_feasible_min_of_eqOn V _ _ c instN
    (rcSoftObj G P hP c) (rcSoftObj G P hP c) (rcHardObj G P hP c) (rcFeasible G P c)
    (instDecidablePredMemRcFeasible G P c) β (rcSoftObj_nonneg G hP hP_mem c) hfeas
    (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) (rcHardTightUB G P hP c hfeas) hβ
  rw [← himg] at hmain
  refine ⟨hmain.1, fun p ↦ ?_⟩
  rw [← hmain.2 p]
  constructor
  · rintro ⟨hp_disc, hp_eq⟩
    exact ⟨hp_disc,
      by rwa [← rcProbObj_eq_penalizedProbObjNonbin G P hP c β hp_disc.isRowStochastic]⟩
  · rintro ⟨hp_disc, hp_eq⟩
    exact ⟨hp_disc,
      by rwa [rcProbObj_eq_penalizedProbObjNonbin G P hP c β hp_disc.isRowStochastic]⟩

/-- Finite termination of non-binary greedy derandomization for `rcProbObj`. -/
theorem exists_greedyDerNonbin_rc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (c : ℕ) {β : ℝ} (hβ : 0 ≤ β) (p₀ : V → Fin c → ℝ) (hp₀ : isRowStochastic p₀) :
    ∃ p_final : V → Fin c → ℝ,
      Relation.ReflTransGen (GreedyDerStepNonbin (rcProbObj G P hP c β)) p₀ p_final ∧
        IsDiscreteProbNonbin p_final ∧
        rcProbObj G P hP c β p_final ≤ rcProbObj G P hP c β p₀ ∧
        IsGreedyLocalMinNonbin (rcProbObj G P hP c β) p_final :=
  exists_greedyDerNonbin_reach_discrete_localMin (rcProbObj G P hP c β)
    (isEntrywiseConcaveNonbin_rcProbObj G P hP c hβ) p₀ hp₀

private lemma sum_edgeFinset_filter_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Sym2 V → Prop) [DecidablePred Q]
    (i : V) (f : Sym2 V → ℝ) :
    (∑ e ∈ G.edgeFinset.filter Q, f e) =
      (∑ j ∈ (G.neighborFinset i).filter (fun j ↦ Q s(i, j)), f s(i, j)) +
        ∑ e ∈ (G.edgeFinset.filter Q).filter (i ∉ ·), f e := by
  rw [← Finset.sum_filter_add_sum_filter_not (G.edgeFinset.filter Q) (i ∈ ·)]
  congr 1
  symm
  refine Finset.sum_bij (fun j _ ↦ s(i, j)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨SimpleGraph.mem_edgeFinset.mpr hj.1, hj.2⟩, Sym2.mem_iff.mpr (Or.inl rfl)⟩
  · intro j₁ hj₁ j₂ hj₂ h
    have hadj2 : G.Adj i j₂ :=
      (SimpleGraph.mem_neighborFinset G i j₂).mp (Finset.mem_filter.mp hj₂).1
    have hne2 : j₂ ≠ i := (G.ne_of_adj hadj2).symm
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h.symm hne2
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff] at he
      rcases he.2 with hiu | hiv
      · subst hiu
        exact ⟨v, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G i v).mpr he.1.1, he.1.2⟩, rfl⟩
      · subst hiv
        exact ⟨u, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G i u).mpr he.1.1.symm,
            by simpa only [Sym2.eq_swap] using he.1.2⟩, Sym2.eq_swap⟩

private lemma sum_edgeFinset_localDerNonbin_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Sym2 V → Prop) [DecidablePred Q]
    (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) {c : ℕ} (i : V) (x : Fin c)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    (∑ e ∈ G.edgeFinset.filter Q,
        (∑ r : Fin c, sym2PairProd (localDerNonbin i x p) r e) * Sym2.lift ⟨w, hw⟩ e) -
      (∑ e ∈ G.edgeFinset.filter Q,
        (∑ r : Fin c, sym2PairProd p r e) * Sym2.lift ⟨w, hw⟩ e) =
      ∑ x' ∈ Finset.univ.erase x, p i x' *
        ∑ j ∈ (G.neighborFinset i).filter (fun j ↦ Q s(i, j)), (p j x - p j x') * w i j := by
  rw [sum_edgeFinset_filter_split G Q i, sum_edgeFinset_filter_split G Q i]
  have hnot_inc :
      (∑ e ∈ (G.edgeFinset.filter Q).filter (i ∉ ·),
        (∑ r : Fin c, sym2PairProd (localDerNonbin i x p) r e) * Sym2.lift ⟨w, hw⟩ e) =
        ∑ e ∈ (G.edgeFinset.filter Q).filter (i ∉ ·),
          (∑ r : Fin c, sym2PairProd p r e) * Sym2.lift ⟨w, hw⟩ e := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hi : i ∉ s(u, v) := (Finset.mem_filter.mp he).2
      have hui : u ≠ i := fun h ↦ hi (Sym2.mem_iff.mpr (Or.inl h.symm))
      have hvi : v ≠ i := fun h ↦ hi (Sym2.mem_iff.mpr (Or.inr h.symm))
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [localDerNonbin_ne i x p hui, localDerNonbin_ne i x p hvi]
  rw [hnot_inc, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ (G.neighborFinset i).filter (fun j ↦ Q s(i, j)),
      (∑ r : Fin c, sym2PairProd (localDerNonbin i x p) r s(i, j)) * Sym2.lift ⟨w, hw⟩ s(i, j) -
        (∑ r : Fin c, sym2PairProd p r s(i, j)) * Sym2.lift ⟨w, hw⟩ s(i, j) =
        ∑ x' ∈ Finset.univ.erase x, p i x' * ((p j x - p j x') * w i j) := by
    intro j hj
    have hadj : G.Adj i j := (SimpleGraph.mem_neighborFinset G i j).mp (Finset.mem_filter.mp hj).1
    have hji : j ≠ i := (G.ne_of_adj hadj).symm
    simp only [sym2PairProd_mk, Sym2.lift_mk]
    have hnew : (∑ r : Fin c, localDerNonbin i x p i r * localDerNonbin i x p j r) = p j x := by
      have hr : ∀ r : Fin c, localDerNonbin i x p i r * localDerNonbin i x p j r =
          if r = x then p j x else 0 := fun r ↦ by
        rw [localDerNonbin_ne i x p hji]
        by_cases hrx : r = x
        · subst hrx; simp [localDerNonbin_self_self]
        · simp [hrx, localDerNonbin_self_ne i x p hrx]
      simp [hr]
    have hold : (∑ r : Fin c, p i r * p j r) =
        p i x * p j x + ∑ x' ∈ Finset.univ.erase x, p i x' * p j x' :=
      (Finset.add_sum_erase Finset.univ (fun r ↦ p i r * p j r) (Finset.mem_univ x)).symm
    have hrow : p j x = p i x * p j x + ∑ x' ∈ Finset.univ.erase x, p i x' * p j x := by
      calc
        p j x = (∑ r : Fin c, p i r) * p j x := by rw [hp.2 i, one_mul]
        _ = ∑ r : Fin c, p i r * p j x := Finset.sum_mul _ _ _
        _ = p i x * p j x + ∑ x' ∈ Finset.univ.erase x, p i x' * p j x :=
          (Finset.add_sum_erase Finset.univ (fun r ↦ p i r * p j x) (Finset.mem_univ x)).symm
    rw [hnew, hold]
    have hdiff : p j x - (p i x * p j x + ∑ x' ∈ Finset.univ.erase x, p i x' * p j x') =
        ∑ x' ∈ Finset.univ.erase x, p i x' * (p j x - p j x') := by
      conv_lhs => arg 1; rw [hrow]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x' _ ↦ by ring
    rw [← sub_mul, hdiff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ ↦ by ring
  have hsum_eq :
      (∑ j ∈ (G.neighborFinset i).filter (fun j ↦ Q s(i, j)),
        ((∑ r : Fin c, sym2PairProd (localDerNonbin i x p) r s(i, j)) * Sym2.lift ⟨w, hw⟩ s(i, j) -
          (∑ r : Fin c, sym2PairProd p r s(i, j)) * Sym2.lift ⟨w, hw⟩ s(i, j))) =
        ∑ j ∈ (G.neighborFinset i).filter (fun j ↦ Q s(i, j)),
          ∑ x' ∈ Finset.univ.erase x, p i x' * ((p j x - p j x') * w i j) :=
    Finset.sum_congr rfl hterm
  rw [hsum_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [← Finset.mul_sum]

/-- Incremental difference $\Delta \tilde{g}_1(i, x; p)$ for hard conflicts in `rcHardProbObj`. -/
theorem rcHardIncre_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    {c : ℕ} (i : V) (x : Fin c) {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    rcHardProbObj G P hP c (localDerNonbin i x p) - rcHardProbObj G P hP c p =
      ∑ x' ∈ Finset.univ.erase x, p i x' *
        ∑ j ∈ (G.neighborFinset i).filter (fun j ↦ P i j = 1), (p j x - p j x') := by
  classical
  have hsub := sum_edgeFinset_localDerNonbin_sub G (fun e ↦ edgeProbLift P hP e = 1)
    (fun _ _ ↦ 1) (fun _ _ ↦ rfl) i x hp
  simp only [edgeProbLift_mk, mul_one] at hsub
  have hlhs :
      rcHardProbObj G P hP c (localDerNonbin i x p) - rcHardProbObj G P hP c p =
        (∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeProbLift P hP e = 1),
          (∑ r : Fin c, sym2PairProd (localDerNonbin i x p) r e) *
            Sym2.lift ⟨fun _ _ : V ↦ (1 : ℝ), fun _ _ ↦ rfl⟩ e) -
        (∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeProbLift P hP e = 1),
          (∑ r : Fin c, sym2PairProd p r e) *
            Sym2.lift ⟨fun _ _ : V ↦ (1 : ℝ), fun _ _ ↦ rfl⟩ e) := by
    rw [rcHardProbObj_def, rcHardProbObj_def, rcHardEdges_def]
    have hmul1 : ∀ q : V → Fin c → ℝ,
        (∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeProbLift P hP e = 1),
          (∑ r : Fin c, sym2PairProd q r e) *
            Sym2.lift ⟨fun _ _ : V ↦ (1 : ℝ), fun _ _ ↦ rfl⟩ e) =
          ∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeProbLift P hP e = 1),
            ∑ r : Fin c, sym2PairProd q r e := fun q ↦
      Finset.sum_congr rfl fun e _ ↦ by
        induction e using Sym2.ind with
        | _ u v => simp
    rw [hmul1 (localDerNonbin i x p), hmul1 p]
  rw [hlhs, hsub]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  congr 1

/-- Incremental difference $\Delta \tilde{f}_2(i, x; p)$ for soft conflicts in `rcSoftProbObj`. -/
theorem rcSoftIncre_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    {c : ℕ} (i : V) (x : Fin c) {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    rcSoftProbObj G P hP c (localDerNonbin i x p) - rcSoftProbObj G P hP c p =
      ∑ x' ∈ Finset.univ.erase x, p i x' *
        ∑ j ∈ (G.neighborFinset i).filter (fun j ↦ P i j < 1),
          (p j x' - p j x) * Real.log (1 - P i j) := by
  classical
  have hsym : ∀ u v : V, - Real.log (1 - P u v) = - Real.log (1 - P v u) :=
    fun u v ↦ by rw [hP u v]
  have hsub := sum_edgeFinset_localDerNonbin_sub G (fun e ↦ edgeProbLift P hP e < 1)
    (fun u v ↦ - Real.log (1 - P u v)) hsym i x hp
  simp only [edgeProbLift_mk] at hsub
  have hlhs :
      rcSoftProbObj G P hP c (localDerNonbin i x p) - rcSoftProbObj G P hP c p =
        (∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeProbLift P hP e < 1),
          (∑ r : Fin c, sym2PairProd (localDerNonbin i x p) r e) *
            Sym2.lift ⟨fun u v ↦ - Real.log (1 - P u v), hsym⟩ e) -
        (∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeProbLift P hP e < 1),
          (∑ r : Fin c, sym2PairProd p r e) *
            Sym2.lift ⟨fun u v ↦ - Real.log (1 - P u v), hsym⟩ e) := by
    rw [rcSoftProbObj_def, rcSoftProbObj_def, rcSoftEdges_def]
    have hneg : ∀ q : V → Fin c → ℝ,
        (- ∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeProbLift P hP e < 1),
            (∑ r : Fin c, sym2PairProd q r e) * Real.log (1 - edgeProbLift P hP e)) =
          ∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeProbLift P hP e < 1),
            (∑ r : Fin c, sym2PairProd q r e) *
              Sym2.lift ⟨fun u v ↦ - Real.log (1 - P u v), hsym⟩ e := fun q ↦ by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v => simp [edgeProbLift_mk]
    rw [hneg (localDerNonbin i x p), hneg p]
  rw [hlhs, hsub]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Overall incremental difference $\Delta \tilde{f}_{\mathrm{RC}}(i, x; p) =
\Delta \tilde{f}_2(i, x; p) + \beta \Delta \tilde{g}_1(i, x; p)$ for `rcProbObj`. -/
theorem rcIncre_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    {c : ℕ} (β : ℝ) (i : V) (x : Fin c) {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    rcProbObj G P hP c β (localDerNonbin i x p) - rcProbObj G P hP c β p =
      (∑ x' ∈ Finset.univ.erase x, p i x' *
        ∑ j ∈ (G.neighborFinset i).filter (fun j ↦ P i j < 1),
          (p j x' - p j x) * Real.log (1 - P i j)) +
      β * ∑ x' ∈ Finset.univ.erase x, p i x' *
        ∑ j ∈ (G.neighborFinset i).filter (fun j ↦ P i j = 1), (p j x - p j x') := by
  rw [rcProbObj_def, rcProbObj_def]
  have hsplit : ∀ a b d e : ℝ, (a + β * b) - (d + β * e) = (a - d) + β * (b - e) :=
    fun a b d e ↦ by ring
  rw [hsplit, rcSoftIncre_eq G P hP i x hp, rcHardIncre_eq G P hP i x hp]

/-- Non-degenerate 3-node triangle witness for robust coloring with `c = 2` colors, two hard
conflict edges `(0, 1)`, `(1, 2)`, and one soft conflict edge `(0, 2)` of probability `1/3`,
verifying joint satisfiability of `rcProbObj_min_eq_feasible_min`. -/
theorem robustColoring_nondegenerate_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj)
      (P : Fin 3 → Fin 3 → ℝ) (hP : ∀ u v, P u v = P v u) (β : ℝ),
      (∀ u v, G.Adj u v → P u v ∈ Set.Icc 0 1) ∧
      (rcFeasible G P 2).Nonempty ∧
      (∀ X ∈ rcFeasible G P 2, rcSoftObj G P hP 2 X < β) ∧
      IsLeast
        (rcProbObj G P hP 2 β '' {p | isRowStochastic p})
        (sInf (rcSoftObj G P hP 2 '' rcFeasible G P 2)) := by
  let P : Fin 3 → Fin 3 → ℝ := fun u v ↦
    if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 1 / 3 else 1
  have hP_sym : ∀ u v, P u v = P v u := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> simp [P]
  have hP_mem : ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v → P u v ∈ Set.Icc 0 1 := by
    intro u v _
    fin_cases u <;> fin_cases v <;> simp [P] <;> norm_num
  let X₀ : Fin 3 → Fin 2 := fun v ↦ if v = 1 then 1 else 0
  have hfeas : (rcFeasible (⊤ : SimpleGraph (Fin 3)) P 2).Nonempty := by
    refine ⟨X₀, fun u v huv hP1 ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [P, X₀]
  have hbound : ∀ X ∈ rcFeasible (⊤ : SimpleGraph (Fin 3)) P 2,
      rcSoftObj (⊤ : SimpleGraph (Fin 3)) P hP_sym 2 X < 5 := by
    intro X _
    rw [rcSoftObj_def]
    have hlog_pos : ∀ e : Sym2 (Fin 3),
        e ∈ (rcSoftEdges (⊤ : SimpleGraph (Fin 3)) P hP_sym).filter
          (fun e ↦ sameEndpointColorBool X e = true) →
        - Real.log (1 - edgeProbLift P hP_sym e) < 1 := by
      intro e he
      have he_soft := (Finset.mem_filter.mp he).1
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_rcSoftEdges_mk] at he_soft
        have hval : 1 - P u v = 2 / 3 := by
          fin_cases u <;> fin_cases v <;> simp_all [P] <;> norm_num
        rw [edgeProbLift_mk, hval]
        have hlog_inv : - Real.log (2 / 3 : ℝ) = Real.log (3 / 2) := by
          rw [← Real.log_inv]; norm_num
        have hlog_lt : Real.log (3 / 2 : ℝ) < 1 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans_lt (by norm_num)
        linarith
    have hsum_le :
        (- ∑ e ∈ (rcSoftEdges (⊤ : SimpleGraph (Fin 3)) P hP_sym).filter
            (fun e ↦ sameEndpointColorBool X e = true),
          Real.log (1 - edgeProbLift P hP_sym e)) ≤
        ∑ _e ∈ (rcSoftEdges (⊤ : SimpleGraph (Fin 3)) P hP_sym).filter
            (fun e ↦ sameEndpointColorBool X e = true), (1 : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun e he ↦ le_of_lt (hlog_pos e he)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_le
    have hsoft_one :
        ((rcSoftEdges (⊤ : SimpleGraph (Fin 3)) P hP_sym).filter
            (fun e ↦ sameEndpointColorBool X e = true)).card ≤ 1 := by
      have hsoft_sub : rcSoftEdges (⊤ : SimpleGraph (Fin 3)) P hP_sym = {s(0, 2)} := by
        ext e
        induction e using Sym2.ind with
        | _ u v => fin_cases u <;> fin_cases v <;> simp [P] <;> norm_num
      exact (Finset.card_filter_le _ _).trans_eq (by rw [hsoft_sub, Finset.card_singleton])
    have hcast1 : (((rcSoftEdges (⊤ : SimpleGraph (Fin 3)) P hP_sym).filter
        (fun e ↦ sameEndpointColorBool X e = true)).card : ℝ) ≤ 1 := by
      exact_mod_cast hsoft_one
    linarith
  exact ⟨⊤, inferInstance, P, hP_sym, 5, hP_mem, hfeas, hbound,
    (rcProbObj_min_eq_feasible_min (⊤ : SimpleGraph (Fin 3)) hP_sym hP_mem 2 hfeas hbound).1⟩

end Papers.arxiv_2405_08424
