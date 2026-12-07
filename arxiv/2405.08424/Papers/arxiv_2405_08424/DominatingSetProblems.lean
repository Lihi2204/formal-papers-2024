module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fanchen Bu, Hyeonsoo Jo, Soo Yong Lee, Sungsoo Ahn, and Kijung Shin, "Tackling Prevalent
Conditions in Unsupervised Combinatorial Optimization: Cardinality, Minimum, Covering, and More",
arXiv:2405.08424 (v2), https://arxiv.org/abs/2405.08424. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2405_08424.Conditions
public import Papers.arxiv_2405_08424.Pipeline
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Applications to Robust Dominating Set (Appendix E.2)

Formalization of Appendix E.2 of `arXiv:2405.08424v2` on the robust
dominating set problem over an uncertain graph $G = (V, E, P)$:

- **Dominating sets and repaired uncovered-node penalty**: `isDominatingSet_chosenSet_iff`,
  `rdsFeasible`, `rdsDiscreteUncoveredObj`, nonnegativity `rdsDiscreteUncoveredObj_nonneg`,
  survival-probability union bound `one_sub_rdsDiscreteUncoveredObj_le_prod_survival`, and tight
  upper bound for deterministic edges `rdsDiscreteUncoveredObj_tightUB_of_prob_one`.
- **Repaired probabilistic objective and pipeline guarantees**: `rdsUncoveredProbObj`, expectation
  identity `rdsUncoveredProbObj_eq_bernoulliExp`, global differentiability
  `differentiable_rdsUncoveredProbObj`, entry-wise concavity
  `isEntrywiseConcave_rdsUncoveredProbObj`, exact incremental differences
  `rdsUncoveredIncreZero_eq` and `rdsUncoveredIncreOne_eq`, combined objectives `rdsProbObj` and
  `rdsFullProbObj`, differentiability `differentiable_rdsFullProbObj`, entry-wise concavity
  `isEntrywiseConcave_rdsFullProbObj`, constrained minimizer preservation
  `rdsProbObj_min_eq_feasible_min_of_prob_one` and `rdsFullProbObj_min_eq_feasible_min`, and greedy
  derandomization termination `exists_greedyDer_rdsFull`.
- **Counterexamples and intended-domain witness**: `rdsSelfLoop_collapse_counterexample`,
  `rdsLiteral_not_ge_indicator_counterexample`, `rdsLiteral_exp_counterexample`,
  `rdsLiteral_increZero_counterexample`, and 3-node triangle witness `rds_nondegenerate_witness`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2405_08424`:

- `isDominatingSet_chosenSet_iff`, `rdsFeasible`, `rdsDiscreteUncoveredObj`,
  `one_sub_rdsDiscreteUncoveredObj_le_prod_survival`,
  `rdsDiscreteUncoveredObj_tightUB_of_prob_one`.
- `rdsUncoveredProbObj`, `rdsUncoveredProbObj_eq_bernoulliExp`,
  `differentiable_rdsUncoveredProbObj`, `isEntrywiseConcave_rdsUncoveredProbObj`,
  `rdsUncoveredIncreZero_eq`, `rdsUncoveredIncreOne_eq`.
- `rdsProbObj`, `rdsFullProbObj`, `differentiable_rdsFullProbObj`,
  `isEntrywiseConcave_rdsFullProbObj`, `rdsProbObj_min_eq_feasible_min_of_prob_one`,
  `rdsFullProbObj_min_eq_feasible_min`, `exists_greedyDer_rdsFull`.
- `rdsSelfLoop_collapse_counterexample`, `rdsLiteral_not_ge_indicator_counterexample`,
  `rdsLiteral_exp_counterexample`, `rdsLiteral_increZero_counterexample`,
  `rds_nondegenerate_witness`.

## Source correspondence

Compiled LaTeX source `arXiv:2405.08424v2`:

- `A04prblm.tex` (`\label{app:more_problems}`, lines 40–86): Robust dominating set.

## Formalization Notes

Four discrepancies in Appendix E.2 (`A04prblm.tex`, lines 61–85):
1. Adding self-loops $(i, i)$ with $P_{ii} = 1$ collapses the closed-neighborhood product to $0$
   on non-dominating sets (`rdsSelfLoop_collapse_counterexample`).
2. Omitting $v \in V_X$ in $\hat{f}_2(X)$ and allowing $P_{iv} < 1$ breaks
   $\hat{f}_2(X) \ge \mathbb{1}[X \notin \mathcal{C}]$
   (`rdsLiteral_not_ge_indicator_counterexample`).
3. Dropping $p_v$ in $\tilde{f}_2(p) = \sum_{i \in V} (1 - p_i) \prod_{v \in N_i} (1 - P_{iv})$
   mismatches $\mathbb{E}_{X \sim p}[\hat{f}_2(X)]$ (`rdsLiteral_exp_counterexample`, repaired in
   `rdsUncoveredProbObj_eq_bernoulliExp`).
4. $\Delta \tilde{f}_2(i, 0, p)$ has sign $+p_i$ rather than $-p_i$ and includes neighbor
   sensitivity terms (`rdsLiteral_increZero_counterexample`, repaired in
   `rdsUncoveredIncreZero_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2405_08424

private lemma differentiable_finset_sum_rds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private lemma differentiable_finset_prod_rds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [differentiable_const]
  | insert a s ha ih =>
    have hprod : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma bernoulliExp_finset_sum_rds {V ι : Type*} [Fintype V] [DecidableEq V]
    (s : Finset ι) (g : ι → (V → Bool) → ℝ) (p : V → ℝ) :
    bernoulliExp (fun X ↦ ∑ i ∈ s, g i X) p = ∑ i ∈ s, bernoulliExp (g i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp [bernoulliExp_def]
  | insert a s ha ih =>
    have hfn : (fun X ↦ ∑ i ∈ insert a s, g i X) = g a + fun X ↦ ∑ i ∈ s, g i X := by
      ext X; simp [Finset.sum_insert ha]
    rw [hfn, bernoulliExp_add, ih, Finset.sum_insert ha]

/-! ### Appendix E.2: Robust Dominating Set -/

section RobustDominatingSet

/-- Coordinate characterization of `SimpleGraph.IsDominatingSet` on `chosenSet X`: every vertex `i`
is either chosen (`X i = true`) or has a chosen neighbor `v` with `G.Adj i v`. -/
lemma isDominatingSet_chosenSet_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : V → Bool) :
    G.IsDominatingSet (chosenSet X : Set V) ↔
      ∀ i : V, X i = true ∨ ∃ v : V, G.Adj i v ∧ X v = true := by
  rw [SimpleGraph.isDominatingSet_iff]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : X i = true
  · simp [hi, mem_chosenSet_iff]
  · simp [hi, mem_chosenSet_iff, and_comm]

/-- Feasible set $\mathcal{C}_{\mathrm{RDS}} = \{X \mid |V_X| = k \land
G.\mathrm{IsDominatingSet}\,V_X\}$ for robust dominating set. -/
def rdsFeasible {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Set (V → Bool) :=
  {X | (chosenSet X).card = k ∧ G.IsDominatingSet (chosenSet X : Set V)}

/-- Definitional unfolding of `rdsFeasible`. -/
lemma rdsFeasible_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    rdsFeasible G k = {X | (chosenSet X).card = k ∧ G.IsDominatingSet (chosenSet X : Set V)} :=
  rfl

/-- Membership in `rdsFeasible G k` holds iff `(chosenSet X).card = k` and
`G.IsDominatingSet (chosenSet X : Set V)`. -/
@[simp, grind =]
lemma mem_rdsFeasible_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {X : V → Bool} :
    X ∈ rdsFeasible G k ↔ (chosenSet X).card = k ∧ G.IsDominatingSet (chosenSet X : Set V) :=
  Iff.rfl

/-- Decidable membership instance for `rdsFeasible`. -/
instance instDecidablePredMemRdsFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    DecidablePred (· ∈ rdsFeasible G k) :=
  fun X ↦ inferInstanceAs
    (Decidable ((chosenSet X).card = k ∧ G.IsDominatingSet (chosenSet X : Set V)))

/-- Repaired expected uncovered-node count
$\hat{f}_2(X; G, P) = \sum_{i \in V \setminus V_X} \prod_{v \in N_G(i)} (1 - \mathbb{1}[v \in V_X]
P_{iv})$ on open neighborhoods `G.neighborFinset i`. -/
noncomputable def rdsDiscreteUncoveredObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (X : V → Bool) : ℝ :=
  ∑ i : V, (if X i then (0 : ℝ) else 1) *
    ∏ v ∈ G.neighborFinset i, (1 - if X v then P i v else 0)

/-- Definitional unfolding of `rdsDiscreteUncoveredObj`. -/
lemma rdsDiscreteUncoveredObj_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (X : V → Bool) :
    rdsDiscreteUncoveredObj G P X =
      ∑ i : V, (if X i then (0 : ℝ) else 1) *
        ∏ v ∈ G.neighborFinset i, (1 - if X v then P i v else 0) := rfl

/-- Nonnegativity of `rdsDiscreteUncoveredObj G P X` when edge probabilities lie in `[0, 1]`. -/
lemma rdsDiscreteUncoveredObj_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : V → V → ℝ}
    (hP_mem : ∀ u v, G.Adj u v → P u v ∈ Set.Icc 0 1) (X : V → Bool) :
    0 ≤ rdsDiscreteUncoveredObj G P X := by
  rw [rdsDiscreteUncoveredObj_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (by split_ifs <;> norm_num)
    (Finset.prod_nonneg fun v hv ↦ ?_)
  have hmem := hP_mem i v ((SimpleGraph.mem_neighborFinset G i v).mp hv)
  split_ifs <;> linarith [hmem.1, hmem.2]

private lemma prod_le_one_rds {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)
    have hprod0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hs0
    nlinarith [ih hs0 hs1]

/-- Union bound: for `P u v ∈ [0, 1]` on edges, `1 - rdsDiscreteUncoveredObj G P X` lower-bounds
the dominating-set survival probability
$\prod_{i \in V \setminus V_X} \left(1 - \prod_{v \in N_G(i) \cap V_X} (1 - P_{iv})\right)$. -/
theorem one_sub_rdsDiscreteUncoveredObj_le_prod_survival {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : V → V → ℝ}
    (hP_mem : ∀ u v, G.Adj u v → P u v ∈ Set.Icc 0 1) (X : V → Bool) :
    1 - rdsDiscreteUncoveredObj G P X ≤
      ∏ i : V, (1 - (if X i then (0 : ℝ) else 1) *
        ∏ v ∈ G.neighborFinset i, (1 - if X v then P i v else 0)) := by
  rw [rdsDiscreteUncoveredObj_def]
  refine one_sub_sum_le_prod_one_sub Finset.univ fun i _ ↦ ?_
  have hprod_nonneg : 0 ≤ ∏ v ∈ G.neighborFinset i, (1 - if X v then P i v else 0) :=
    Finset.prod_nonneg fun v hv ↦ by
      have hmem := hP_mem i v ((SimpleGraph.mem_neighborFinset G i v).mp hv)
      split_ifs <;> linarith [hmem.1, hmem.2]
  have hprod_le_one : (∏ v ∈ G.neighborFinset i, (1 - if X v then P i v else 0)) ≤ 1 := by
    refine prod_le_one_rds _ (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · have hmem := hP_mem i v ((SimpleGraph.mem_neighborFinset G i v).mp hv)
      split_ifs <;> linarith [hmem.1, hmem.2]
    · have hmem := hP_mem i v ((SimpleGraph.mem_neighborFinset G i v).mp hv)
      split_ifs <;> linarith [hmem.1, hmem.2]
  split_ifs <;> constructor <;> linarith

/-- When `P u v = 1` on all edges `G.Adj u v` (deterministic edge case),
`rdsDiscreteUncoveredObj G P` is a tight upper bound of
$\mathbb{1}[\neg G.\mathrm{IsDominatingSet}\,V_X]$. -/
theorem rdsDiscreteUncoveredObj_tightUB_of_prob_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : V → V → ℝ}
    (hP1 : ∀ u v, G.Adj u v → P u v = 1) :
    IsTightUB
      (fun X : V → Bool ↦ if ¬ G.IsDominatingSet (chosenSet X : Set V) then (1 : ℝ) else 0)
      (rdsDiscreteUncoveredObj G P) := by
  have hC : {X : V → Bool | G.IsDominatingSet (chosenSet X : Set V)}.Nonempty :=
    ⟨fun _ ↦ true, (isDominatingSet_chosenSet_iff G _).mpr fun _ ↦ Or.inl rfl⟩
  refine (isTightUB_indicator_iff hC (rdsDiscreteUncoveredObj G P)).mpr
    ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, isDominatingSet_chosenSet_iff] at hX
    push Not at hX
    obtain ⟨i₀, hi₀_f, hi₀_nbr⟩ := hX
    have hi₀_false : X i₀ = false := Bool.eq_false_of_not_eq_true hi₀_f
    have hi₀_term : (if X i₀ then (0 : ℝ) else 1) *
        ∏ v ∈ G.neighborFinset i₀, (1 - if X v then P i₀ v else 0) = 1 := by
      simp only [hi₀_false, Bool.false_eq_true, ↓reduceIte, one_mul]
      refine Finset.prod_eq_one fun v hv ↦ ?_
      have hvf : X v = false :=
        Bool.eq_false_of_not_eq_true (hi₀_nbr v ((SimpleGraph.mem_neighborFinset G i₀ v).mp hv))
      simp [hvf]
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ (if X i then (0 : ℝ) else 1) *
        ∏ v ∈ G.neighborFinset i, (1 - if X v then P i v else 0) := fun i _ ↦ by
      refine mul_nonneg (by split_ifs <;> norm_num) (Finset.prod_nonneg fun v hv ↦ ?_)
      rw [hP1 i v ((SimpleGraph.mem_neighborFinset G i v).mp hv)]
      split_ifs <;> norm_num
    rw [rdsDiscreteUncoveredObj_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      hi₀_term]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun i hi ↦ hnonneg i (Finset.mem_of_mem_erase hi))
  · rw [Set.mem_ofPred_eq, isDominatingSet_chosenSet_iff] at hX
    rw [rdsDiscreteUncoveredObj_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases hX i with hi | ⟨v, hadj, hv⟩
    · simp [hi]
    · have hv_mem : v ∈ G.neighborFinset i := (SimpleGraph.mem_neighborFinset G i v).mpr hadj
      have hzero : (∏ w ∈ G.neighborFinset i, (1 - if X w then P i w else 0)) = 0 :=
        Finset.prod_eq_zero hv_mem (by simp [hv, hP1 i v hadj])
      rw [hzero, mul_zero]

/-- Repaired probabilistic uncovered-node expectation
$\tilde{f}_2(p; G, P) = \sum_{i \in V} (1 - p_i) \prod_{v \in N_G(i)} (1 - p_v P_{iv})$,
retaining the neighbor selection factor `p v` omitted in Appendix E.2 of `A04prblm.tex`. -/
noncomputable def rdsUncoveredProbObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (p : V → ℝ) : ℝ :=
  ∑ i : V, (1 - p i) * ∏ v ∈ G.neighborFinset i, (1 - p v * P i v)

/-- Definitional unfolding of `rdsUncoveredProbObj`. -/
lemma rdsUncoveredProbObj_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (p : V → ℝ) :
    rdsUncoveredProbObj G P p =
      ∑ i : V, (1 - p i) * ∏ v ∈ G.neighborFinset i, (1 - p v * P i v) := rfl

private lemma bernoulliExp_rdsNodeTerm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (i : V) (p : V → ℝ) :
    bernoulliExp (fun X : V → Bool ↦
      (if X i then (0 : ℝ) else 1) *
        ∏ v ∈ G.neighborFinset i, (1 - if X v then P i v else 0)) p =
      (1 - p i) * ∏ v ∈ G.neighborFinset i, (1 - p v * P i v) := by
  rw [bernoulliExp_def]
  let N := G.neighborFinset i
  have hiN : i ∉ N := G.notMem_neighborFinset_self i
  let S := insert i N
  have hterm : ∀ X : V → Bool,
      bernoulliProb p X * ((if X i then (0 : ℝ) else 1) *
          ∏ v ∈ N, (1 - if X v then P i v else 0)) =
        ∏ w : V,
          if w = i then (if X w then 0 else 1 - p i)
          else if w ∈ N then (if X w then p w * (1 - P i w) else 1 - p w)
          else if X w then p w else 1 - p w := by
    intro X
    rw [bernoulliProb_eq_prod]
    let g : V → ℝ := fun w ↦
      if w = i then (if X w then 0 else 1 - p i)
      else if w ∈ N then (if X w then p w * (1 - P i w) else 1 - p w)
      else if X w then p w else 1 - p w
    change (∏ w : V, if X w then p w else 1 - p w) *
        ((if X i then (0 : ℝ) else 1) * ∏ v ∈ N, (1 - if X v then P i v else 0)) =
      ∏ w : V, g w
    rw [← Finset.prod_mul_prod_compl S]
    conv_rhs => rw [← Finset.prod_mul_prod_compl S]
    have hSc : (∏ w ∈ Sᶜ, if X w then p w else 1 - p w) = ∏ w ∈ Sᶜ, g w :=
      Finset.prod_congr rfl fun w hw ↦ by
        have hnot : w ≠ i ∧ w ∉ N := by simpa [S, not_or] using Finset.mem_compl.mp hw
        simp [g, hnot.1, hnot.2]
    have hS_lhs :
        (∏ w ∈ S, if X w then p w else 1 - p w) *
          ((if X i then (0 : ℝ) else 1) * ∏ v ∈ N, (1 - if X v then P i v else 0)) =
        ∏ w ∈ S, g w := by
      have h1 : (∏ w ∈ S, if X w then p w else 1 - p w) =
          (if X i then p i else 1 - p i) * ∏ v ∈ N, if X v then p v else 1 - p v :=
        Finset.prod_insert hiN
      have h2 : (∏ w ∈ S, g w) = g i * ∏ v ∈ N, g v := Finset.prod_insert hiN
      have h_i : (if X i then p i else 1 - p i) * (if X i then (0 : ℝ) else 1) = g i := by
        by_cases hXi : X i = true <;> simp [g, hXi]
      have h_N : (∏ v ∈ N, if X v then p v else 1 - p v) *
          (∏ v ∈ N, (1 - if X v then P i v else 0)) = ∏ v ∈ N, g v := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hvi : v ≠ i := fun h ↦ hiN (h ▸ hv)
        by_cases hXv : X v = true <;> simp [g, hvi, hv, hXv]
      calc
        (∏ w ∈ S, if X w then p w else 1 - p w) *
            ((if X i then (0 : ℝ) else 1) * ∏ v ∈ N, (1 - if X v then P i v else 0))
          = ((if X i then p i else 1 - p i) * (if X i then (0 : ℝ) else 1)) *
              ((∏ v ∈ N, if X v then p v else 1 - p v) *
                ∏ v ∈ N, (1 - if X v then P i v else 0)) := by rw [h1]; ring
        _ = g i * ∏ v ∈ N, g v := by rw [h_i, h_N]
        _ = ∏ w ∈ S, g w := h2.symm
    rw [hSc, ← hS_lhs]
    ring
  rw [Finset.sum_congr rfl fun X _ ↦ hterm X]
  rw [← Fintype.prod_sum (fun w (b : Bool) ↦
    if w = i then (if b then (0 : ℝ) else 1 - p i)
    else if w ∈ N then (if b then p w * (1 - P i w) else 1 - p w)
    else if b then p w else 1 - p w),
    ← Finset.prod_mul_prod_compl S]
  simp only [Fintype.sum_bool, ite_true, ite_false, Bool.false_eq_true]
  have h1 : (∏ w ∈ S,
      ((if w = i then (0 : ℝ) else if w ∈ N then p w * (1 - P i w) else p w) +
        if w = i then 1 - p i else if w ∈ N then 1 - p w else 1 - p w)) =
      (1 - p i) * ∏ v ∈ N, (1 - p v * P i v) := by
    rw [Finset.prod_insert hiN]
    simp only [↓reduceIte, zero_add]
    congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hvi : v ≠ i := fun h ↦ hiN (h ▸ hv)
    simp only [hvi, ↓reduceIte, hv]
    ring
  have h2 : (∏ w ∈ Sᶜ,
      ((if w = i then (0 : ℝ) else if w ∈ N then p w * (1 - P i w) else p w) +
        if w = i then 1 - p i else if w ∈ N then 1 - p w else 1 - p w)) = 1 :=
    Finset.prod_eq_one fun w hw ↦ by
      have hnot : w ≠ i ∧ w ∉ N := by simpa [S, not_or] using Finset.mem_compl.mp hw
      simp [hnot.1, hnot.2]
  rw [h1, h2, mul_one]

/-- The Bernoulli expectation of `rdsDiscreteUncoveredObj G P` equals
`rdsUncoveredProbObj G P p`. -/
theorem rdsUncoveredProbObj_eq_bernoulliExp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (p : V → ℝ) :
    bernoulliExp (rdsDiscreteUncoveredObj G P) p = rdsUncoveredProbObj G P p := by
  have hfn : rdsDiscreteUncoveredObj G P =
      fun X : V → Bool ↦ ∑ i : V, (if X i then (0 : ℝ) else 1) *
        ∏ v ∈ G.neighborFinset i, (1 - if X v then P i v else 0) :=
    funext fun X ↦ rdsDiscreteUncoveredObj_def G P X
  rw [hfn, bernoulliExp_finset_sum_rds, rdsUncoveredProbObj_def]
  exact Finset.sum_congr rfl fun i _ ↦ bernoulliExp_rdsNodeTerm G P i p

/-- Global differentiability of `rdsUncoveredProbObj G P` on $V \to \mathbb{R}$. -/
theorem differentiable_rdsUncoveredProbObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) :
    Differentiable ℝ (rdsUncoveredProbObj G P) := by
  have hfun : rdsUncoveredProbObj G P =
      fun p : V → ℝ ↦ ∑ i : V, (1 - p i) * ∏ v ∈ G.neighborFinset i, (1 - p v * P i v) :=
    funext fun p ↦ rdsUncoveredProbObj_def G P p
  rw [hfun]
  have hcoord : ∀ u : V, Differentiable ℝ (fun p : V → ℝ ↦ p u) :=
    fun u ↦ differentiable_pi.mp differentiable_id u
  refine differentiable_finset_sum_rds Finset.univ _ fun i _ ↦ ?_
  refine ((differentiable_const (1 : ℝ)).sub (hcoord i)).mul
    (differentiable_finset_prod_rds (G.neighborFinset i) _ fun v _ ↦ ?_)
  exact (differentiable_const (1 : ℝ)).sub ((hcoord v).mul_const (P i v))

/-- Entry-wise concavity of `rdsUncoveredProbObj G P`. -/
theorem isEntrywiseConcave_rdsUncoveredProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) :
    IsEntrywiseConcave (rdsUncoveredProbObj G P) := by
  have hfun : rdsUncoveredProbObj G P = bernoulliExp (rdsDiscreteUncoveredObj G P) :=
    funext fun p ↦ (rdsUncoveredProbObj_eq_bernoulliExp G P p).symm
  rw [hfun]
  exact isEntrywiseConcave_bernoulliExp _

private lemma rdsUncoveredProbObj_localDer_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ)
    (i : V) (b : Bool) (p : V → ℝ) :
    rdsUncoveredProbObj G P (localDer i b p) - rdsUncoveredProbObj G P p =
      (p i - if b then 1 else 0) *
        ((∏ v ∈ G.neighborFinset i, (1 - p v * P i v)) +
          ∑ w ∈ G.neighborFinset i,
            (1 - p w) * P w i * ∏ v ∈ (G.neighborFinset w).erase i, (1 - p v * P w v)) := by
  rw [rdsUncoveredProbObj_def, rdsUncoveredProbObj_def, ← Finset.sum_sub_distrib]
  have hiS : i ∉ G.neighborFinset i := G.notMem_neighborFinset_self i
  have hsplit : ∀ f : V → ℝ,
      (∑ w : V, f w) =
        f i + (∑ w ∈ G.neighborFinset i, f w) +
          ∑ w ∈ (insert i (G.neighborFinset i))ᶜ, f w := fun f ↦ by
    rw [← Finset.sum_add_sum_compl (insert i (G.neighborFinset i)), Finset.sum_insert hiS]
  rw [hsplit]
  have hcompl :
      (∑ w ∈ (insert i (G.neighborFinset i))ᶜ,
        ((1 - localDer i b p w) * ∏ v ∈ G.neighborFinset w, (1 - localDer i b p v * P w v) -
          (1 - p w) * ∏ v ∈ G.neighborFinset w, (1 - p v * P w v))) = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hnot : w ≠ i ∧ w ∉ G.neighborFinset i := by simpa [not_or] using Finset.mem_compl.mp hw
    have hiw : i ∉ G.neighborFinset w := fun h ↦ hnot.2 (by simpa [G.adj_comm] using h)
    have hprod :
        (∏ v ∈ G.neighborFinset w, (1 - localDer i b p v * P w v)) =
          ∏ v ∈ G.neighborFinset w, (1 - p v * P w v) :=
      Finset.prod_congr rfl fun v hv ↦ by rw [localDer_ne i b p (fun h ↦ hiw (h ▸ hv))]
    rw [localDer_ne i b p hnot.1, hprod, sub_self]
  have hi_term :
      (1 - localDer i b p i) * ∏ v ∈ G.neighborFinset i, (1 - localDer i b p v * P i v) -
        (1 - p i) * ∏ v ∈ G.neighborFinset i, (1 - p v * P i v) =
        (p i - if b then 1 else 0) * ∏ v ∈ G.neighborFinset i, (1 - p v * P i v) := by
    have hprod :
        (∏ v ∈ G.neighborFinset i, (1 - localDer i b p v * P i v)) =
          ∏ v ∈ G.neighborFinset i, (1 - p v * P i v) :=
      Finset.prod_congr rfl fun v hv ↦ by
        rw [localDer_ne i b p (by rintro rfl; exact hiS hv)]
    rw [localDer_self, hprod]
    ring
  have hnbr_sum :
      (∑ w ∈ G.neighborFinset i,
        ((1 - localDer i b p w) * ∏ v ∈ G.neighborFinset w, (1 - localDer i b p v * P w v) -
          (1 - p w) * ∏ v ∈ G.neighborFinset w, (1 - p v * P w v))) =
        (p i - if b then 1 else 0) * ∑ w ∈ G.neighborFinset i,
          (1 - p w) * P w i * ∏ v ∈ (G.neighborFinset w).erase i, (1 - p v * P w v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hadj : G.Adj i w := (SimpleGraph.mem_neighborFinset G i w).mp hw
    have hwi : w ≠ i := (G.ne_of_adj hadj).symm
    have hiw : i ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w i).mpr hadj.symm
    rw [localDer_ne i b p hwi,
      ← Finset.mul_prod_erase (G.neighborFinset w) (fun v ↦ 1 - localDer i b p v * P w v) hiw,
      ← Finset.mul_prod_erase (G.neighborFinset w) (fun v ↦ 1 - p v * P w v) hiw,
      localDer_self]
    have hrest :
        (∏ v ∈ (G.neighborFinset w).erase i, (1 - localDer i b p v * P w v)) =
          ∏ v ∈ (G.neighborFinset w).erase i, (1 - p v * P w v) :=
      Finset.prod_congr rfl fun v hv ↦ by rw [localDer_ne i b p (Finset.ne_of_mem_erase hv)]
    rw [hrest]
    ring
  rw [hcompl, add_zero, hi_term, hnbr_sum, mul_add]

/-- Repaired incremental difference for setting `p i` to `0` (`false`) in `rdsUncoveredProbObj`,
including the positive leading sign `+p_i` and neighbor-sensitivity sum. -/
theorem rdsUncoveredIncreZero_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (i : V) (p : V → ℝ) :
    rdsUncoveredProbObj G P (localDer i false p) - rdsUncoveredProbObj G P p =
      p i *
        ((∏ v ∈ G.neighborFinset i, (1 - p v * P i v)) +
          ∑ w ∈ G.neighborFinset i,
            (1 - p w) * P w i * ∏ v ∈ (G.neighborFinset w).erase i, (1 - p v * P w v)) := by
  simpa using rdsUncoveredProbObj_localDer_sub G P i false p

/-- Repaired incremental difference for setting `p i` to `1` (`true`) in `rdsUncoveredProbObj`,
including neighbor-sensitivity terms. -/
theorem rdsUncoveredIncreOne_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (i : V) (p : V → ℝ) :
    rdsUncoveredProbObj G P (localDer i true p) - rdsUncoveredProbObj G P p =
      (p i - 1) *
        ((∏ v ∈ G.neighborFinset i, (1 - p v * P i v)) +
          ∑ w ∈ G.neighborFinset i,
            (1 - p w) * P w i * ∏ v ∈ (G.neighborFinset w).erase i, (1 - p v * P w v)) := by
  simpa using rdsUncoveredProbObj_localDer_sub G P i true p

/-- Combined probabilistic objective for robust dominating set (when edges are deterministic in
dominating-set feasibility or `P` is incorporated directly):
$\tilde{f}_{\mathrm{RDS}}(p) = \tilde{f}_2(p; G, P) + \beta \tilde{f}_{\mathrm{card}}(p; \{k\})$. -/
noncomputable def rdsProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (k : ℕ) (β : ℝ) (p : V → ℝ) : ℝ :=
  rdsUncoveredProbObj G P p + β * cardProbObj {k} (Finset.singleton_nonempty k) p

/-- Definitional unfolding of `rdsProbObj`. -/
lemma rdsProbObj_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (k : ℕ) (β : ℝ) (p : V → ℝ) :
    rdsProbObj G P k β p =
      rdsUncoveredProbObj G P p + β * cardProbObj {k} (Finset.singleton_nonempty k) p := rfl

/-- Minimizer preservation for `rdsProbObj` over $[0, 1]^V$ in the deterministic edge case
`P u v = 1`, where $\tilde{f}_2(p; G, P) + \beta \tilde{f}_{\mathrm{card}}(p; \{k\})$ achieves
minimum `0` on `rdsFeasible G k` for any `0 < β`. -/
theorem rdsProbObj_min_eq_feasible_min_of_prob_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : V → V → ℝ}
    (hP1 : ∀ u v, G.Adj u v → P u v = 1) {k : ℕ}
    (hfeas : (rdsFeasible G k).Nonempty) {β : ℝ} (hβ : 0 < β) :
    IsLeast
        (rdsProbObj G P k β '' {p | ∀ v, p v ∈ Set.Icc 0 1})
        (sInf (rdsDiscreteUncoveredObj G P '' rdsFeasible G k)) ∧
      ∀ p : V → ℝ,
        (IsDiscreteProb p ∧
          rdsProbObj G P k β p = sInf (rdsDiscreteUncoveredObj G P '' rdsFeasible G k)) ↔
          ∃ X ∈ rdsFeasible G k,
            rdsDiscreteUncoveredObj G P X = sInf (rdsDiscreteUncoveredObj G P '' rdsFeasible G k) ∧
            p = fun v ↦ if X v then 1 else 0 := by
  have hP_mem : ∀ u v, G.Adj u v → P u v ∈ Set.Icc 0 1 := fun u v hadj ↦ by
    rw [hP1 u v hadj]; exact ⟨zero_le_one, le_rfl⟩
  have hdom_tub := rdsDiscreteUncoveredObj_tightUB_of_prob_one G hP1
  have hC_dom : {X : V → Bool | G.IsDominatingSet (chosenSet X : Set V)}.Nonempty :=
    ⟨fun _ ↦ true, (isDominatingSet_chosenSet_iff G _).mpr fun _ ↦ Or.inl rfl⟩
  have hdom_zero : ∀ X, G.IsDominatingSet (chosenSet X : Set V) →
      rdsDiscreteUncoveredObj G P X = 0 := fun X hX ↦ by
    have hv := (isTightUB_indicator_iff hC_dom (rdsDiscreteUncoveredObj G P)).mp hdom_tub
    simpa using hv.2 X hX
  have hdom_one : ∀ X, ¬ G.IsDominatingSet (chosenSet X : Set V) →
      1 ≤ rdsDiscreteUncoveredObj G P X := fun X hX ↦ by
    have hv := (isTightUB_indicator_iff hC_dom (rdsDiscreteUncoveredObj G P)).mp hdom_tub
    simpa using hv.1 X hX
  let β' : ℝ := min 1 β
  have hβ' : 0 < β' := lt_min zero_lt_one hβ
  have hβ'ne : β' ≠ 0 := ne_of_gt hβ'
  let f0 : (V → Bool) → ℝ := fun _ ↦ 0
  let hatf2 : (V → Bool) → ℝ := fun X ↦
    (1 / β') * rdsDiscreteUncoveredObj G P X +
      (β / β') * (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)
  have hpen_eq : rdsProbObj G P k β = penalizedProbObj f0 hatf2 β' := by
    ext p
    have hcomb : (rdsDiscreteUncoveredObj G P +
        β • fun X : V → Bool ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)) =
        f0 + β' • hatf2 := by
      ext X
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f0, hatf2]
      field_simp [hβ'ne]
      ring
    rw [rdsProbObj_def, penalizedProbObj_def,
      ← rdsUncoveredProbObj_eq_bernoulliExp G P p,
      ← cardProbObj_eq_bernoulliExp {k} (Finset.singleton_nonempty k) p,
      ← bernoulliExp_smul β _ p, ← bernoulliExp_add, hcomb, bernoulliExp_add, bernoulliExp_smul]
  have htub : IsTightUB (fun X : V → Bool ↦ if X ∉ rdsFeasible G k then (1 : ℝ) else 0) hatf2 := by
    refine (isTightUB_indicator_iff hfeas hatf2).mpr ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
    · rw [mem_rdsFeasible_iff, not_and] at hX
      have h1_nn : 0 ≤ (1 / β') * rdsDiscreteUncoveredObj G P X :=
        mul_nonneg (one_div_nonneg.mpr hβ'.le) (rdsDiscreteUncoveredObj_nonneg G hP_mem X)
      have h2_nn : 0 ≤ (β / β') * (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ) :=
        mul_nonneg (div_nonneg hβ.le hβ'.le) (Nat.cast_nonneg _)
      by_cases hcard : (chosenSet X).card = k
      · have hdom1 : 1 ≤ rdsDiscreteUncoveredObj G P X := hdom_one X (hX hcard)
        have hratio : 1 ≤ 1 / β' := (one_le_div hβ').mpr (min_le_left _ _)
        dsimp [hatf2]; nlinarith
      · have hdist : (1 : ℝ) ≤ cardViolationDist {k} (Finset.singleton_nonempty k) X :=
          Nat.one_le_cast.mpr (one_le_cardViolationDist_of_notMem (Finset.singleton_nonempty k)
            (by simpa using hcard))
        have hratio : 1 ≤ β / β' := (one_le_div hβ').mpr (min_le_right _ _)
        dsimp [hatf2]; nlinarith
    · rw [mem_rdsFeasible_iff] at hX
      have hdom0 : rdsDiscreteUncoveredObj G P X = 0 := hdom_zero X hX.2
      have hdist0 : cardViolationDist {k} (Finset.singleton_nonempty k) X = 0 :=
        (cardViolationDist_eq_zero_iff {k} (Finset.singleton_nonempty k) X).mpr (by simp [hX.1])
      simp [hatf2, hdom0, hdist0]
  have himg : rdsDiscreteUncoveredObj G P '' rdsFeasible G k = f0 '' rdsFeasible G k := by
    refine Set.image_congr fun X hX ↦ ?_
    exact hdom_zero X (mem_rdsFeasible_iff.mp hX).2
  have hmain := @penalizedProbObj_min_eq_feasible_min_of_eqOn V _ _
    f0 f0 hatf2 (rdsFeasible G k) (instDecidablePredMemRdsFeasible G k) β'
    (fun _ ↦ le_rfl) hfeas (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) htub (fun _ _ ↦ hβ')
  rw [← hpen_eq, ← himg] at hmain
  refine ⟨hmain.1, fun p ↦ ?_⟩
  rw [hmain.2 p]
  refine exists_congr fun X ↦ and_congr_right fun hX ↦ ?_
  rw [hdom_zero X (mem_rdsFeasible_iff.mp hX).2]

/-- Full penalized probabilistic objective for robust dominating set with general edge probabilities
$P_{uv} \in [0, 1]$, adding both deterministic domination violation penalty (`P ≡ 1`) and
cardinality penalty. -/
noncomputable def rdsFullProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (k : ℕ) (β₁ β₂ : ℝ)
    (p : V → ℝ) : ℝ :=
  rdsUncoveredProbObj G P p +
    β₁ * rdsUncoveredProbObj G (fun _ _ ↦ 1) p +
    β₂ * cardProbObj {k} (Finset.singleton_nonempty k) p

/-- Definitional unfolding of `rdsFullProbObj`. -/
lemma rdsFullProbObj_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (k : ℕ) (β₁ β₂ : ℝ)
    (p : V → ℝ) :
    rdsFullProbObj G P k β₁ β₂ p =
      rdsUncoveredProbObj G P p +
        β₁ * rdsUncoveredProbObj G (fun _ _ ↦ 1) p +
        β₂ * cardProbObj {k} (Finset.singleton_nonempty k) p := rfl

private noncomputable def rdsFullDiscreteCombined {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (k : ℕ) (β₁ β₂ : ℝ)
    (X : V → Bool) : ℝ :=
  rdsDiscreteUncoveredObj G P X +
    (β₁ * rdsDiscreteUncoveredObj G (fun _ _ ↦ 1) X +
      β₂ * (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ))

private lemma rdsFullProbObj_eq_bernoulliExp_combined {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (k : ℕ) (β₁ β₂ : ℝ)
    (p : V → ℝ) :
    rdsFullProbObj G P k β₁ β₂ p = bernoulliExp (rdsFullDiscreteCombined G P k β₁ β₂) p := by
  have h1 : (fun X : V → Bool ↦ β₁ * rdsDiscreteUncoveredObj G (fun _ _ ↦ 1) X) =
      β₁ • rdsDiscreteUncoveredObj G (fun _ _ ↦ 1) := rfl
  have h2 : (fun X : V → Bool ↦ β₂ * (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)) =
      β₂ • fun X ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ) := rfl
  have hfn : rdsFullDiscreteCombined G P k β₁ β₂ =
      rdsDiscreteUncoveredObj G P +
        ((β₁ • rdsDiscreteUncoveredObj G (fun _ _ ↦ 1)) +
          (β₂ • fun X ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ))) := rfl
  rw [hfn, bernoulliExp_add, bernoulliExp_add, bernoulliExp_smul, bernoulliExp_smul,
    rdsUncoveredProbObj_eq_bernoulliExp,
    rdsUncoveredProbObj_eq_bernoulliExp, cardProbObj_eq_bernoulliExp, rdsFullProbObj_def, add_assoc]

/-- Global differentiability of `rdsFullProbObj G P k β₁ β₂`. -/
theorem differentiable_rdsFullProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (k : ℕ) (β₁ β₂ : ℝ) :
    Differentiable ℝ (rdsFullProbObj G P k β₁ β₂) := by
  have hfun : rdsFullProbObj G P k β₁ β₂ = bernoulliExp (rdsFullDiscreteCombined G P k β₁ β₂) :=
    funext fun p ↦ rdsFullProbObj_eq_bernoulliExp_combined G P k β₁ β₂ p
  rw [hfun]
  exact differentiable_bernoulliExp _

/-- Entry-wise concavity of `rdsFullProbObj G P k β₁ β₂`. -/
theorem isEntrywiseConcave_rdsFullProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (k : ℕ) (β₁ β₂ : ℝ) :
    IsEntrywiseConcave (rdsFullProbObj G P k β₁ β₂) := by
  have hfun : rdsFullProbObj G P k β₁ β₂ = bernoulliExp (rdsFullDiscreteCombined G P k β₁ β₂) :=
    funext fun p ↦ rdsFullProbObj_eq_bernoulliExp_combined G P k β₁ β₂ p
  rw [hfun]
  exact isEntrywiseConcave_bernoulliExp _

/-- Minimizer preservation for `rdsFullProbObj` over $[0, 1]^V$ for any edge probabilities
`P u v ∈ [0, 1]` when `(rdsFeasible G k).Nonempty` and
$\max_{X \in \mathcal{C}_{\mathrm{RDS}}} \hat{f}_2(X) < \min(\beta_1, \beta_2)$. -/
theorem rdsFullProbObj_min_eq_feasible_min {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : V → V → ℝ}
    (hP_mem : ∀ u v, G.Adj u v → P u v ∈ Set.Icc 0 1) {k : ℕ}
    (hfeas : (rdsFeasible G k).Nonempty)
    {β₁ β₂ : ℝ} (hβ₁ : ∀ X ∈ rdsFeasible G k, rdsDiscreteUncoveredObj G P X < β₁)
    (hβ₂ : ∀ X ∈ rdsFeasible G k, rdsDiscreteUncoveredObj G P X < β₂) :
    IsLeast
        (rdsFullProbObj G P k β₁ β₂ '' {p | ∀ v, p v ∈ Set.Icc 0 1})
        (sInf (rdsDiscreteUncoveredObj G P '' rdsFeasible G k)) ∧
      ∀ p : V → ℝ,
        (IsDiscreteProb p ∧
          rdsFullProbObj G P k β₁ β₂ p = sInf (rdsDiscreteUncoveredObj G P '' rdsFeasible G k)) ↔
          ∃ X ∈ rdsFeasible G k,
            rdsDiscreteUncoveredObj G P X = sInf (rdsDiscreteUncoveredObj G P '' rdsFeasible G k) ∧
            p = fun v ↦ if X v then 1 else 0 := by
  obtain ⟨X₀, hX₀⟩ := hfeas
  have hβ_pos : 0 < min β₁ β₂ := lt_min
    ((rdsDiscreteUncoveredObj_nonneg G hP_mem X₀).trans_lt (hβ₁ X₀ hX₀))
    ((rdsDiscreteUncoveredObj_nonneg G hP_mem X₀).trans_lt (hβ₂ X₀ hX₀))
  let β : ℝ := min β₁ β₂
  let hatf2 : (V → Bool) → ℝ := fun X ↦
    (β₁ / β) * rdsDiscreteUncoveredObj G (fun _ _ ↦ 1) X +
      (β₂ / β) * (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)
  have hpen_eq : rdsFullProbObj G P k β₁ β₂ =
      penalizedProbObj (rdsDiscreteUncoveredObj G P) hatf2 β := by
    ext p
    rw [rdsFullProbObj_eq_bernoulliExp_combined, penalizedProbObj_def,
      ← bernoulliExp_smul β hatf2 p, ← bernoulliExp_add]
    refine congr_arg (bernoulliExp · p) (funext fun X ↦ ?_)
    dsimp [rdsFullDiscreteCombined, hatf2]
    have hβne : β ≠ 0 := ne_of_gt hβ_pos
    field_simp [hβne]
  have hdom_tub := rdsDiscreteUncoveredObj_tightUB_of_prob_one G (P := fun _ _ ↦ (1 : ℝ))
    (fun _ _ _ ↦ rfl)
  have hC_dom : {X : V → Bool | G.IsDominatingSet (chosenSet X : Set V)}.Nonempty :=
    ⟨fun _ ↦ true, (isDominatingSet_chosenSet_iff G _).mpr fun _ ↦ Or.inl rfl⟩
  have htub : IsTightUB (fun X : V → Bool ↦ if X ∉ rdsFeasible G k then (1 : ℝ) else 0) hatf2 := by
    refine (isTightUB_indicator_iff ⟨X₀, hX₀⟩ hatf2).mpr ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
    · rw [mem_rdsFeasible_iff, not_and] at hX
      have h1_nn : 0 ≤ (β₁ / β) * rdsDiscreteUncoveredObj G (fun _ _ ↦ 1) X :=
        mul_nonneg (div_nonneg (le_trans (rdsDiscreteUncoveredObj_nonneg G hP_mem X₀)
          (hβ₁ X₀ hX₀).le) hβ_pos.le)
          (rdsDiscreteUncoveredObj_nonneg G (fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩) X)
      have h2_nn : 0 ≤ (β₂ / β) * (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ) :=
        mul_nonneg (div_nonneg (le_trans (rdsDiscreteUncoveredObj_nonneg G hP_mem X₀)
          (hβ₂ X₀ hX₀).le) hβ_pos.le) (Nat.cast_nonneg _)
      by_cases hcard : (chosenSet X).card = k
      · have hndom : ¬ G.IsDominatingSet (chosenSet X : Set V) := hX hcard
        have hdom1 : 1 ≤ rdsDiscreteUncoveredObj G (fun _ _ ↦ 1) X := by
          have hv := (isTightUB_indicator_iff hC_dom
            (rdsDiscreteUncoveredObj G (fun _ _ ↦ 1))).mp hdom_tub
          simpa using hv.1 X hndom
        have hratio : 1 ≤ β₁ / β := (one_le_div hβ_pos).mpr (min_le_left _ _)
        dsimp [hatf2]; nlinarith
      · have hdist : (1 : ℝ) ≤ cardViolationDist {k} (Finset.singleton_nonempty k) X := by
          exact_mod_cast one_le_cardViolationDist_of_notMem (Finset.singleton_nonempty k)
            (by simpa using hcard)
        have hratio : 1 ≤ β₂ / β := (one_le_div hβ_pos).mpr (min_le_right _ _)
        dsimp [hatf2]; nlinarith
    · rw [mem_rdsFeasible_iff] at hX
      have hdom0 : rdsDiscreteUncoveredObj G (fun _ _ ↦ 1) X = 0 := by
        have hv := (isTightUB_indicator_iff hC_dom
          (rdsDiscreteUncoveredObj G (fun _ _ ↦ 1))).mp hdom_tub
        simpa using hv.2 X hX.2
      have hdist0 : cardViolationDist {k} (Finset.singleton_nonempty k) X = 0 :=
        (cardViolationDist_eq_zero_iff {k} (Finset.singleton_nonempty k) X).mpr (by simp [hX.1])
      simp [hatf2, hdom0, hdist0]
  rw [hpen_eq]
  exact @penalizedProbObj_min_eq_feasible_min_of_eqOn V _ _
    (rdsDiscreteUncoveredObj G P) (rdsDiscreteUncoveredObj G P) hatf2
    (rdsFeasible G k) (instDecidablePredMemRdsFeasible G k) β
    (rdsDiscreteUncoveredObj_nonneg G hP_mem) ⟨X₀, hX₀⟩ (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) htub
    (fun X hX ↦ lt_min (hβ₁ X hX) (hβ₂ X hX))

/-- Finite termination of greedy derandomization for `rdsFullProbObj`. -/
theorem exists_greedyDer_rdsFull {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (k : ℕ) (β₁ β₂ : ℝ)
    (p₀ : V → ℝ) (hp₀ : ∀ v, p₀ v ∈ Set.Icc 0 1) :
    ∃ p_final : V → ℝ,
      Relation.ReflTransGen (GreedyDerStep (rdsFullProbObj G P k β₁ β₂)) p₀ p_final ∧
        IsDiscreteProb p_final ∧
        rdsFullProbObj G P k β₁ β₂ p_final ≤ rdsFullProbObj G P k β₁ β₂ p₀ ∧
        IsGreedyLocalMin (rdsFullProbObj G P k β₁ β₂) p_final :=
  exists_greedyDer_reach_discrete_localMin (rdsFullProbObj G P k β₁ β₂)
    (isEntrywiseConcave_rdsFullProbObj G P k β₁ β₂) p₀ hp₀

/-- Counterexample 1 in Appendix E.2 of `A04prblm.tex`: adding self-loops `(i, i)` with `P i i = 1`
collapses the closed-neighborhood product $\sum_{i \notin V_X} \prod_{v \in N_i \cup \{i\}}
(1 - P_{iv})$ to `0` on the empty selection `X = fun _ ↦ false`, violating
$\hat{f}_2(X) \ge \mathbb{1}[X \notin \mathcal{C}]$. -/
theorem rdsSelfLoop_collapse_counterexample :
    ∃ (V : Type) (instF : Fintype V) (instD : DecidableEq V)
      (G : SimpleGraph V) (instR : DecidableRel G.Adj)
      (P : V → V → ℝ) (X : V → Bool),
      (∀ u v, P u v ∈ Set.Icc (0 : ℝ) 1) ∧
      ¬ G.IsDominatingSet (@chosenSet V instF X : Set V) ∧
      (∑ i : V, (if X i then (0 : ℝ) else 1) *
        ∏ v ∈ @insert V (Finset V) (@Finset.instInsert V instD) i
          (@SimpleGraph.neighborFinset V G i
            (@Subtype.fintype V (· ∈ G.neighborSet i) (fun w ↦ instR i w) instF)),
          (1 - P i v)) < 1 := by
  refine ⟨Fin 2, inferInstance, inferInstance, ⊤, inferInstance,
    (fun _ _ ↦ 1), (fun _ ↦ false), ?_, ?_, ?_⟩
  · intro u v; norm_num
  · intro h
    rw [isDominatingSet_chosenSet_iff] at h
    rcases h 0 with h0 | ⟨v, _, hv⟩
    · simp at h0
    · simp at hv
  · simp

/-- Counterexample 2 in Appendix E.2 of `A04prblm.tex`: omitting $v \in V_X$ in the literal formula
$\hat{f}_2^{\mathrm{lit}}(X) = \sum_{i \in V \setminus V_X} \prod_{v \in N_i} (1 - P_{iv})$ fails
$\hat{f}_2(X) \ge \mathbb{1}[X \notin \mathcal{C}]$ on $K_2$ with `P ≡ 3/4` and
`X = fun _ ↦ false` (`1/2 < 1`), whereas the repaired expected uncovered count
`rdsDiscreteUncoveredObj` evaluates to `2 ≥ 1` on `X` (and `1/4 ≠ 0` on the dominating set
`Y = fun v ↦ decide (v = 0)`, showing why `P ≡ 1` or `rdsFullProbObj` is required for tight
upper-bound feasibility). -/
theorem rdsLiteral_not_ge_indicator_counterexample :
    ∃ (V : Type) (instF : Fintype V) (G : SimpleGraph V) (instR : DecidableRel G.Adj)
      (P : V → V → ℝ) (X Y : V → Bool),
      (∀ u v, G.Adj u v → P u v ∈ Set.Ioc (0 : ℝ) 1) ∧
      ¬ G.IsDominatingSet (@chosenSet V instF X : Set V) ∧
      (∑ i : V, (if X i then (0 : ℝ) else 1) *
        ∏ v ∈ @SimpleGraph.neighborFinset V G i
          (@Subtype.fintype V (· ∈ G.neighborSet i) (fun w ↦ instR i w) instF),
          (1 - P i v)) < 1 ∧
      @rdsDiscreteUncoveredObj V instF G instR P X = 2 ∧
      G.IsDominatingSet (@chosenSet V instF Y : Set V) ∧
      @rdsDiscreteUncoveredObj V instF G instR P Y = 1 / 4 := by
  refine ⟨Fin 2, inferInstance, ⊤, inferInstance, (fun _ _ ↦ 3 / 4), (fun _ ↦ false),
    (fun v ↦ decide (v = 0)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v _; norm_num
  · intro h
    rw [isDominatingSet_chosenSet_iff] at h
    rcases h 0 with h0 | ⟨v, _, hv⟩
    · simp at h0
    · simp at hv
  · let instR2 : DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj := inferInstance
    have hN0 : @SimpleGraph.neighborFinset (Fin 2) ⊤ 0
        (@Subtype.fintype _ _ (fun w ↦ instR2 0 w) inferInstance) = {1} := by decide
    have hN1 : @SimpleGraph.neighborFinset (Fin 2) ⊤ 1
        (@Subtype.fintype _ _ (fun w ↦ instR2 1 w) inferInstance) = {0} := by decide
    rw [Fin.sum_univ_two, hN0, hN1]
    norm_num
  · have hc0 : ({0}ᶜ : Finset (Fin 2)).card = 1 := by decide
    have hc1 : ({1}ᶜ : Finset (Fin 2)).card = 1 := by decide
    rw [rdsDiscreteUncoveredObj_def, Fin.sum_univ_two]
    norm_num [hc0, hc1]
  · rw [isDominatingSet_chosenSet_iff]
    intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr ⟨0, by decide, rfl⟩
  · have hN1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by decide
    rw [rdsDiscreteUncoveredObj_def, Fin.sum_univ_two, hN1]
    norm_num

/-- Counterexample 3 in Appendix E.2 of `A04prblm.tex`: dropping $p_v$ in the literal expectation
formula $\sum_{i \in V} (1 - p_i) \prod_{v \in N_i} (1 - P_{iv})$ mismatches
$\mathbb{E}_{X \sim p}[\hat{f}_2(X)]$: on $K_2$ with `P ≡ 1/2` and `p ≡ 0`, the true expectation
is `2`, whereas the literal formula gives `1`. -/
theorem rdsLiteral_exp_counterexample :
    ∃ (V : Type) (instF : Fintype V) (instD : DecidableEq V)
      (G : SimpleGraph V) (instR : DecidableRel G.Adj) (P : V → V → ℝ) (p : V → ℝ),
      (∀ u v, G.Adj u v → P u v ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
      @bernoulliExp V instF instD (@rdsDiscreteUncoveredObj V instF G instR P) p ≠
        ∑ i : V, (1 - p i) * ∏ v ∈ @SimpleGraph.neighborFinset V G i
          (@Subtype.fintype V (· ∈ G.neighborSet i) (fun w ↦ instR i w) instF),
          (1 - P i v) := by
  refine ⟨Fin 2, inferInstance, inferInstance, ⊤, inferInstance,
    (fun _ _ ↦ 1 / 2), (fun _ ↦ 0), ?_, ?_, ?_⟩
  · intro u v _; norm_num
  · intro v; norm_num
  · rw [rdsUncoveredProbObj_eq_bernoulliExp, rdsUncoveredProbObj_def]
    let instR2 : DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj := inferInstance
    have hN0_lhs : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by decide
    have hN1_lhs : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by decide
    have hN0_rhs : @SimpleGraph.neighborFinset (Fin 2) ⊤ 0
        (@Subtype.fintype _ _ (fun w ↦ instR2 0 w) inferInstance) = {1} := by decide
    have hN1_rhs : @SimpleGraph.neighborFinset (Fin 2) ⊤ 1
        (@Subtype.fintype _ _ (fun w ↦ instR2 1 w) inferInstance) = {0} := by decide
    rw [Fin.sum_univ_two]
    conv_rhs => rw [Fin.sum_univ_two]
    rw [hN0_lhs, hN1_lhs, hN0_rhs, hN1_rhs]
    norm_num

/-- Counterexample 4 in Appendix E.2 of `A04prblm.tex`: on $K_2$ with `P ≡ 1/2` and `p ≡ 1/2`, the
true zero-update increment of `rdsUncoveredProbObj` at `i = 0` is `3/8 > 0`, refuting the literal
formula `- p i * ∏ v ∈ N_i, (1 - P i v) = -1/4 < 0`. -/
theorem rdsLiteral_increZero_counterexample :
    ∃ (V : Type) (instF : Fintype V) (instD : DecidableEq V)
      (G : SimpleGraph V) (instR : DecidableRel G.Adj)
      (P : V → V → ℝ) (i : V) (p : V → ℝ),
      (∀ u v, G.Adj u v → P u v ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
      @rdsUncoveredProbObj V instF G instR P (@localDer V instD i false p) -
          @rdsUncoveredProbObj V instF G instR P p ≠
        - p i * ∏ v ∈ @SimpleGraph.neighborFinset V G i
          (@Subtype.fintype V (· ∈ G.neighborSet i) (fun w ↦ instR i w) instF),
          (1 - P i v) := by
  refine ⟨Fin 2, inferInstance, inferInstance, ⊤, inferInstance,
    (fun _ _ ↦ 1 / 2), 0, (fun _ ↦ 1 / 2), ?_, ?_, ?_⟩
  · intro u v _; norm_num
  · intro v; norm_num
  · change rdsUncoveredProbObj (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1 / 2)
        (localDer 0 false (fun _ ↦ 1 / 2)) -
      rdsUncoveredProbObj (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1 / 2) (fun _ ↦ 1 / 2) ≠
      - (1 / 2 : ℝ) * ∏ v ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset 0, (1 - (1 / 2 : ℝ))
    rw [rdsUncoveredIncreZero_eq (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1 / 2) 0 (fun _ ↦ 1 / 2)]
    have hN0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by decide
    have hN1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by decide
    rw [hN0, Finset.sum_singleton, hN1, Finset.prod_singleton, Finset.erase_singleton,
      Finset.prod_empty]
    norm_num

/-- Non-degenerate 3-node triangle witness for robust dominating set (`k = 1`, `P ≡ 1/2`),
verifying joint satisfiability of `rdsFullProbObj_min_eq_feasible_min`. -/
theorem rds_nondegenerate_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj)
      (P : Fin 3 → Fin 3 → ℝ) (β₁ β₂ : ℝ),
      (∀ u v, G.Adj u v → P u v ∈ Set.Icc 0 1) ∧
      (rdsFeasible G 1).Nonempty ∧
      (∀ X ∈ rdsFeasible G 1, rdsDiscreteUncoveredObj G P X < β₁) ∧
      (∀ X ∈ rdsFeasible G 1, rdsDiscreteUncoveredObj G P X < β₂) ∧
      IsLeast
        (rdsFullProbObj G P 1 β₁ β₂ '' {p | ∀ v, p v ∈ Set.Icc 0 1})
        (sInf (rdsDiscreteUncoveredObj G P '' rdsFeasible G 1)) := by
  let P : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1 / 2
  have hP_mem : ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v → P u v ∈ Set.Icc 0 1 := by
    intro u v _; norm_num [P]
  let X₀ : Fin 3 → Bool := fun v ↦ decide (v = 0)
  have hfeas : (rdsFeasible (⊤ : SimpleGraph (Fin 3)) 1).Nonempty := by
    refine ⟨X₀, by decide, (isDominatingSet_chosenSet_iff _ _).mpr fun i ↦ ?_⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr ⟨0, by decide, rfl⟩
    · exact Or.inr ⟨0, by decide, rfl⟩
  have hbound : ∀ X ∈ rdsFeasible (⊤ : SimpleGraph (Fin 3)) 1,
      rdsDiscreteUncoveredObj (⊤ : SimpleGraph (Fin 3)) P X < 5 := by
    intro X _
    rw [rdsDiscreteUncoveredObj_def]
    have hle : ∀ i : Fin 3,
        (if X i then (0 : ℝ) else 1) *
          ∏ v ∈ (⊤ : SimpleGraph (Fin 3)).neighborFinset i, (1 - if X v then P i v else 0) ≤ 1 := by
      intro i
      have hprod : (∏ v ∈ (⊤ : SimpleGraph (Fin 3)).neighborFinset i,
          (1 - if X v then P i v else 0)) ≤ 1 := by
        refine prod_le_one_rds _ (fun v _ ↦ ?_) (fun v _ ↦ ?_)
        · split_ifs <;> norm_num [P]
        · split_ifs <;> norm_num [P]
      split_ifs <;> linarith
    calc
      ∑ i : Fin 3, (if X i then (0 : ℝ) else 1) *
          ∏ v ∈ (⊤ : SimpleGraph (Fin 3)).neighborFinset i, (1 - if X v then P i v else 0) ≤
        ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hle i
      _ < 5 := by norm_num
  exact ⟨⊤, inferInstance, P, 5, 5, hP_mem, hfeas, hbound, hbound,
    (rdsFullProbObj_min_eq_feasible_min (⊤ : SimpleGraph (Fin 3)) hP_mem hfeas
      hbound hbound).1⟩

end RobustDominatingSet

end Papers.arxiv_2405_08424
