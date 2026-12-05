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
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2405_08424.Conditions
public import Papers.arxiv_2405_08424.Pipeline

/-!
# Applications to Robust $k$-Clique (Appendix E.1)

Formalization of Appendix E.1 of `arXiv:2405.08424v1` on the robust
$k$-clique problem over an uncertain graph $G = (V, E, P)$:

- **Feasible set and discrete penalty**: `rqFeasible`, `rqLogObj`, nonnegativity
  `rqLogObj_nonneg`, and survival probability identity `exp_neg_rqLogObj_eq_prod`.
- **Probabilistic objective and pipeline guarantees**: `rqLogProbObj`, `rqProbObj`, expectation
  identity `rqLogProbObj_eq_bernoulliExp`, global differentiability `differentiable_rqProbObj`,
  entry-wise concavity `isEntrywiseConcave_rqProbObj`, penalized expectation upper bound
  `rqProbObj_ge_expected_penalized`, constrained minimizer preservation
  `rqProbObj_min_eq_feasible_min`, and greedy derandomization termination `exists_greedyDer_rq`.
- **Incremental differences and sign counterexample**: `rqLogIncreOne_eq`, repaired zero-update
  formula `rqLogIncreZero_eq`, literal `-p_i` sign counterexample
  `rqLogIncreZero_literal_counterexample`, and 3-node triangle witness `rq_nondegenerate_witness`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2405_08424`:

- `rqFeasible`, `rqLogObj`,
  `exp_neg_rqLogObj_eq_prod`, `rqLogProbObj`,
  `rqProbObj`, `rqLogProbObj_eq_bernoulliExp`.
- `differentiable_rqProbObj`, `isEntrywiseConcave_rqProbObj`,
  `rqProbObj_ge_expected_penalized`,
  `rqProbObj_min_eq_feasible_min`, `exists_greedyDer_rq`.
- `rqLogIncreOne_eq`, `rqLogIncreZero_eq`,
  `rqLogIncreZero_literal_counterexample`,
  `rq_nondegenerate_witness`.

## Source correspondence

Compiled LaTeX source `arXiv:2405.08424v1`:

- `A04prblm.tex` (`\label{app:more_problems}`, lines 5–39): Robust $k$-clique.

## Formalization Notes

1. **`A04prblm.tex` (Appendix E.1, zero-update incremental difference)**: the formula for
   $\Delta \tilde{f}_1(i, 0, p)$ is written with leading sign $-p_i$ instead of $+p_i$
   (`rqLogIncreZero_literal_counterexample`, repaired in `rqLogIncreZero_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2405_08424

private lemma bernoulliExp_finset_sum_more {V ι : Type*} [Fintype V] [DecidableEq V]
    (s : Finset ι) (g : ι → (V → Bool) → ℝ) (p : V → ℝ) :
    bernoulliExp (fun X ↦ ∑ i ∈ s, g i X) p = ∑ i ∈ s, bernoulliExp (g i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp [bernoulliExp_def]
  | insert a s ha ih =>
    have hfn : (fun X ↦ ∑ i ∈ insert a s, g i X) = g a + fun X ↦ ∑ i ∈ s, g i X := by
      ext X; simp [Finset.sum_insert ha]
    rw [hfn, bernoulliExp_add, ih, Finset.sum_insert ha]

private lemma bernoulliExp_pair_mem {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (p : V → ℝ) :
    bernoulliExp (fun X : V → Bool ↦ if X u = true ∧ X v = true then (1 : ℝ) else 0) p =
      p u * p v := by
  rw [bernoulliExp_def]
  have hterm : ∀ X : V → Bool,
      bernoulliProb p X * (if X u = true ∧ X v = true then (1 : ℝ) else 0) =
        ∏ w : V, if w = u then (if X w then p u else 0)
          else if w = v then (if X w then p v else 0)
          else if X w then p w else 1 - p w := by
    intro X
    rw [bernoulliProb_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem]
    have hprod_eq :
        (∏ w : V, if w = u then (if X w then p u else 0)
          else if w = v then (if X w then p v else 0)
          else if X w then p w else 1 - p w) =
          (if X u then p u else 0) * (if X v then p v else 0) *
            ∏ w ∈ (Finset.univ.erase u).erase v, if X w then p w else 1 - p w := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem]
      simp only [↓reduceIte, huv.symm]
      have hrest :
          (∏ w ∈ (Finset.univ.erase u).erase v,
            if w = u then (if X w then p u else 0)
            else if w = v then (if X w then p v else 0)
            else if X w then p w else 1 - p w) =
            ∏ w ∈ (Finset.univ.erase u).erase v, if X w then p w else 1 - p w :=
        Finset.prod_congr rfl fun w hw ↦ by
          have hwv : w ≠ v := Finset.ne_of_mem_erase hw
          have hwu : w ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
          simp [hwu, hwv]
      rw [hrest]; ring
    rw [hprod_eq]
    by_cases hXu : X u = true <;> by_cases hXv : X v = true <;> simp [hXu, hXv, mul_assoc]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun w (b : Bool) ↦
    if w = u then (if b then p u else 0)
    else if w = v then (if b then p v else 0)
    else if b then p w else 1 - p w),
    ← Finset.prod_mul_prod_compl ({u, v} : Finset V)]
  have hsum : ∀ w : V, (∑ b : Bool,
      if w = u then (if b then p u else 0)
      else if w = v then (if b then p v else 0)
      else if b then p w else 1 - p w) =
      if w = u then p u else if w = v then p v else 1 := fun w ↦ by
    by_cases hwu : w = u
    · subst hwu; simp
    · by_cases hwv : w = v
      · subst hwv; simp [hwu]
      · simp [hwu, hwv]
  simp_rw [hsum]
  have h1 : (∏ w ∈ ({u, v} : Finset V), if w = u then p u else if w = v then p v else 1) =
      p u * p v := by
    rw [Finset.prod_pair huv]; simp [huv.symm]
  have h2 : (∏ w ∈ ({u, v} : Finset V)ᶜ, if w = u then p u else if w = v then p v else 1) = 1 :=
    Finset.prod_eq_one fun w hw ↦ by
      have hnot : w ≠ u ∧ w ≠ v := by simpa [not_or] using Finset.mem_compl.mp hw
      simp [hnot.1, hnot.2]
  rw [h1, h2, mul_one]

/-! ### Appendix E.1: Robust k-Clique -/

section RobustKClique

/-- Feasible set $\mathcal{C}_{\mathrm{RQ}} = \{X \mid |V_X| = k \land G.\mathrm{IsClique}(V_X)\}$
for the robust $k$-clique problem. -/
def rqFeasible {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Set (V → Bool) :=
  {X | (chosenSet X).card = k ∧ G.IsClique (chosenSet X : Set V)}

/-- Definitional unfolding of `Papers.arxiv_2405_08424.rqFeasible`. -/
lemma rqFeasible_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    rqFeasible G k = {X | (chosenSet X).card = k ∧ G.IsClique (chosenSet X : Set V)} := rfl

/-- Membership in `rqFeasible G k` holds iff `(chosenSet X).card = k ∧ G.IsClique (chosenSet X)`.
-/
@[simp, grind =]
lemma mem_rqFeasible_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {X : V → Bool} :
    X ∈ rqFeasible G k ↔ (chosenSet X).card = k ∧ G.IsClique (chosenSet X : Set V) :=
  Iff.rfl

/-- Decidable membership instance for `Papers.arxiv_2405_08424.rqFeasible`. -/
instance instDecidablePredMemRqFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    DecidablePred (· ∈ rqFeasible G k) :=
  fun X ↦ inferInstanceAs (Decidable ((chosenSet X).card = k ∧ G.IsClique (chosenSet X : Set V)))

/-- Boolean indicator on unordered vertex pairs checking whether both endpoints are chosen in `X`.
-/
def bothChosenBool {V : Type*} (X : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v ↦ decide (X u = true ∧ X v = true), fun u v ↦ by simp [and_comm]⟩

/-- Definitional unfolding of `Papers.arxiv_2405_08424.bothChosenBool`. -/
lemma bothChosenBool_def {V : Type*} (X : V → Bool) :
    bothChosenBool X =
      Sym2.lift ⟨fun u v ↦ decide (X u = true ∧ X v = true), fun u v ↦ by simp [and_comm]⟩ :=
  rfl

/-- Evaluating `bothChosenBool X` on `s(u, v)` returns `decide (X u = true ∧ X v = true)`. -/
@[simp, grind =]
lemma bothChosenBool_mk {V : Type*} (X : V → Bool) (u v : V) :
    bothChosenBool X s(u, v) = decide (X u = true ∧ X v = true) := rfl

/-- Discrete log-existence penalty
$f_1(X) = \hat{f}_1(X) = -\sum_{\{u, v\} \in E(V_X)} \log P_{uv}$
for robust $k$-clique. -/
noncomputable def rqLogObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (X : V → Bool) : ℝ :=
  - ∑ e ∈ G.edgeFinset.filter (fun e ↦ bothChosenBool X e = true),
    Real.log (Sym2.lift ⟨P, hP⟩ e)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.rqLogObj`. -/
lemma rqLogObj_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (X : V → Bool) :
    rqLogObj G P hP X =
      - ∑ e ∈ G.edgeFinset.filter (fun e ↦ bothChosenBool X e = true),
        Real.log (Sym2.lift ⟨P, hP⟩ e) := rfl

/-- Nonnegativity of `rqLogObj G P hP X` when all edge probabilities `P u v` lie in `(0, 1]`. -/
lemma rqLogObj_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : V → V → ℝ} (hP : ∀ u v, P u v = P v u)
    (hP_mem : ∀ u v, G.Adj u v → P u v ∈ Set.Ioc 0 1) (X : V → Bool) :
    0 ≤ rqLogObj G P hP X := by
  rw [rqLogObj_def, neg_nonneg]
  refine Finset.sum_nonpos fun e he ↦ ?_
  have heG := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
  induction e using Sym2.ind with
  | _ u v =>
    have hmem := hP_mem u v heG
    exact Real.log_nonpos hmem.1.le hmem.2

/-- Exponential identity $\exp(-f_1(X)) = \prod_{\{u, v\} \in E(V_X)} P_{uv}$ linking
`rqLogObj` to the joint edge-existence probability on $V_X$. -/
theorem exp_neg_rqLogObj_eq_prod {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : V → V → ℝ} (hP : ∀ u v, P u v = P v u)
    (hP_pos : ∀ u v, G.Adj u v → 0 < P u v) (X : V → Bool) :
    Real.exp (- rqLogObj G P hP X) =
      ∏ e ∈ G.edgeFinset.filter (fun e ↦ bothChosenBool X e = true),
        Sym2.lift ⟨P, hP⟩ e := by
  rw [rqLogObj_def, neg_neg, Real.exp_sum]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  have heG := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
  induction e using Sym2.ind with
  | _ u v => exact Real.exp_log (hP_pos u v heG)

/-- Probabilistic edge-existence objective
$\tilde{f}_1(p) = -\sum_{\{u, v\} \in E} p_u p_v \log P_{uv}$. -/
noncomputable def rqLogProbObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (p : V → ℝ) : ℝ :=
  - ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ p u * p v, fun _ _ ↦ mul_comm _ _⟩ e *
      Real.log (Sym2.lift ⟨P, hP⟩ e)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.rqLogProbObj`. -/
lemma rqLogProbObj_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (p : V → ℝ) :
    rqLogProbObj G P hP p =
      - ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ p u * p v, fun _ _ ↦ mul_comm _ _⟩ e *
          Real.log (Sym2.lift ⟨P, hP⟩ e) := rfl

/-- The Bernoulli expectation of `rqLogObj G P hP` equals `rqLogProbObj G P hP p`. -/
theorem rqLogProbObj_eq_bernoulliExp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (p : V → ℝ) :
    bernoulliExp (rqLogObj G P hP) p = rqLogProbObj G P hP p := by
  have hfun : rqLogObj G P hP =
      - fun X : V → Bool ↦ ∑ e ∈ G.edgeFinset,
        Real.log (Sym2.lift ⟨P, hP⟩ e) *
          (if bothChosenBool X e = true then (1 : ℝ) else 0) := by
    ext X
    rw [rqLogObj_def, Pi.neg_apply, neg_inj, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  rw [hfun, bernoulliExp_neg, bernoulliExp_finset_sum_more, rqLogProbObj_def]
  congr 1
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hsmul :
      (fun X : V → Bool ↦ Real.log (Sym2.lift ⟨P, hP⟩ e) *
        if bothChosenBool X e = true then (1 : ℝ) else 0) =
      Real.log (Sym2.lift ⟨P, hP⟩ e) •
        fun X : V → Bool ↦ if bothChosenBool X e = true then (1 : ℝ) else 0 := rfl
  have hterm :
      bernoulliExp (fun X : V → Bool ↦ Real.log (Sym2.lift ⟨P, hP⟩ e) *
        if bothChosenBool X e = true then (1 : ℝ) else 0) p =
      Sym2.lift ⟨fun u v ↦ p u * p v, fun u v ↦ mul_comm _ _⟩ e *
        Real.log (Sym2.lift ⟨P, hP⟩ e) := by
    rw [hsmul, bernoulliExp_smul]
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
      simp only [Sym2.lift_mk, bothChosenBool_mk, decide_eq_true_eq]
      rw [bernoulliExp_pair_mem huv p, mul_comm]
  exact hterm

/-- Combined probabilistic robust $k$-clique objective
$\tilde{f}_{\mathrm{RQ}}(p) = \tilde{f}_1(p) + \beta_1 \tilde{f}_{\mathrm{cq}}(p) +
\beta_2 \tilde{f}_{\mathrm{card}}(p; \{k\})$. -/
noncomputable def rqProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (k : ℕ) (β₁ β₂ : ℝ) (p : V → ℝ) : ℝ :=
  rqLogProbObj G P hP p + β₁ * cliqueProbObj G p +
    β₂ * cardProbObj {k} (Finset.singleton_nonempty k) p

/-- Definitional unfolding of `Papers.arxiv_2405_08424.rqProbObj`. -/
lemma rqProbObj_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (k : ℕ) (β₁ β₂ : ℝ) (p : V → ℝ) :
    rqProbObj G P hP k β₁ β₂ p =
      rqLogProbObj G P hP p + β₁ * cliqueProbObj G p +
        β₂ * cardProbObj {k} (Finset.singleton_nonempty k) p := rfl

private noncomputable def rqDiscreteCombined {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (k : ℕ) (β₁ β₂ : ℝ) (X : V → Bool) : ℝ :=
  rqLogObj G P hP X +
    (β₁ * (cliqueViolationCount G X : ℝ) +
      β₂ * (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ))

private lemma rqProbObj_eq_bernoulliExp_combined {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (k : ℕ) (β₁ β₂ : ℝ) (p : V → ℝ) :
    rqProbObj G P hP k β₁ β₂ p = bernoulliExp (rqDiscreteCombined G P hP k β₁ β₂) p := by
  have h1 : (fun X : V → Bool ↦ β₁ * (cliqueViolationCount G X : ℝ)) =
      β₁ • fun X ↦ (cliqueViolationCount G X : ℝ) := rfl
  have h2 : (fun X : V → Bool ↦ β₂ * (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)) =
      β₂ • fun X ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ) := rfl
  have hfn : rqDiscreteCombined G P hP k β₁ β₂ =
      rqLogObj G P hP +
        ((β₁ • fun X ↦ (cliqueViolationCount G X : ℝ)) +
          (β₂ • fun X ↦ (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ))) := rfl
  rw [hfn, bernoulliExp_add, bernoulliExp_add, bernoulliExp_smul, bernoulliExp_smul,
    rqLogProbObj_eq_bernoulliExp, cliqueProbObj_eq_bernoulliExp,
    cardProbObj_eq_bernoulliExp, rqProbObj_def, add_assoc]

/-- Global differentiability of `rqProbObj G P hP k β₁ β₂` on $V \to \mathbb{R}$. -/
theorem differentiable_rqProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (k : ℕ) (β₁ β₂ : ℝ) :
    Differentiable ℝ (rqProbObj G P hP k β₁ β₂) := by
  have hfun : rqProbObj G P hP k β₁ β₂ = bernoulliExp (rqDiscreteCombined G P hP k β₁ β₂) :=
    funext fun p ↦ rqProbObj_eq_bernoulliExp_combined G P hP k β₁ β₂ p
  rw [hfun]
  exact differentiable_bernoulliExp _

/-- Entry-wise concavity of `rqProbObj G P hP k β₁ β₂`. -/
theorem isEntrywiseConcave_rqProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (k : ℕ) (β₁ β₂ : ℝ) :
    IsEntrywiseConcave (rqProbObj G P hP k β₁ β₂) := by
  have hfun : rqProbObj G P hP k β₁ β₂ = bernoulliExp (rqDiscreteCombined G P hP k β₁ β₂) :=
    funext fun p ↦ rqProbObj_eq_bernoulliExp_combined G P hP k β₁ β₂ p
  rw [hfun]
  exact isEntrywiseConcave_bernoulliExp _

/-- Penalized expectation upper bound for `rqProbObj` on $[0, 1]^V$ with effective penalty
$\min(\beta_1, \beta_2)$. -/
theorem rqProbObj_ge_expected_penalized {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (k : ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    {p : V → ℝ} (hp : ∀ v, p v ∈ Set.Icc 0 1) :
    bernoulliExp (rqLogObj G P hP) p +
        min β₁ β₂ * bernoulliEventProb (fun X ↦ X ∉ rqFeasible G k) p ≤
      rqProbObj G P hP k β₁ β₂ p := by
  rw [rqProbObj_eq_bernoulliExp_combined]
  have hind : min β₁ β₂ * bernoulliEventProb (fun X ↦ X ∉ rqFeasible G k) p =
      bernoulliExp (fun X : V → Bool ↦ if X ∉ rqFeasible G k then min β₁ β₂ else 0) p := by
    have hsmul : (fun X : V → Bool ↦ if X ∉ rqFeasible G k then min β₁ β₂ else 0) =
        min β₁ β₂ • fun X : V → Bool ↦ if X ∉ rqFeasible G k then (1 : ℝ) else 0 := by
      ext X
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hsmul, bernoulliExp_smul, bernoulliEventProb_eq_bernoulliExp]
  rw [hind, ← bernoulliExp_add]
  refine bernoulliExp_mono (fun X ↦ ?_) hp
  dsimp [rqDiscreteCombined]
  by_cases hX : X ∈ rqFeasible G k
  · simp only [hX, not_true_eq_false, ↓reduceIte, add_zero]
    have hnonneg : 0 ≤ β₁ * (cliqueViolationCount G X : ℝ) +
        β₂ * (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ) :=
      add_nonneg (mul_nonneg hβ₁ (Nat.cast_nonneg _)) (mul_nonneg hβ₂ (Nat.cast_nonneg _))
    linarith
  · rw [ite_eq_left hX]
    rw [mem_rqFeasible_iff, not_and] at hX
    have hge : min β₁ β₂ ≤ β₁ * (cliqueViolationCount G X : ℝ) +
        β₂ * (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ) := by
      by_cases hcard : (chosenSet X).card = k
      · have hncliq : ¬ G.IsClique (chosenSet X : Set V) := hX hcard
        rw [SimpleGraph.isClique_iff, Set.Pairwise] at hncliq
        push Not at hncliq
        obtain ⟨u, hu, v, hv, huv, hnadj⟩ := hncliq
        have hmem : ({u, v} : Finset V) ∈ ((chosenSet X).powersetCard 2).filter
            (fun U : Finset V ↦ ¬ G.IsClique (U : Set V)) := by
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩,
            Finset.card_pair huv⟩, fun hc ↦ hnadj (hc (by simp) (by simp) huv)⟩
        have h1 : (1 : ℝ) ≤ cliqueViolationCount G X := by
          rw [cliqueViolationCount_def]; exact_mod_cast Finset.card_pos.mpr ⟨{u, v}, hmem⟩
        have h2 : 0 ≤ β₂ * (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ) :=
          mul_nonneg hβ₂ (Nat.cast_nonneg _)
        calc
          min β₁ β₂ ≤ β₁ := min_le_left _ _
          _ ≤ β₁ * (cliqueViolationCount G X : ℝ) := le_mul_of_one_le_right hβ₁ h1
          _ ≤ _ := le_add_of_nonneg_right h2
      · have h2 : (1 : ℝ) ≤ cardViolationDist {k} (Finset.singleton_nonempty k) X := by
          exact_mod_cast one_le_cardViolationDist_of_notMem (Finset.singleton_nonempty k)
            (by simpa using hcard)
        have h1 : 0 ≤ β₁ * (cliqueViolationCount G X : ℝ) :=
          mul_nonneg hβ₁ (Nat.cast_nonneg _)
        calc
          min β₁ β₂ ≤ β₂ := min_le_right _ _
          _ ≤ β₂ * (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ) :=
            le_mul_of_one_le_right hβ₂ h2
          _ ≤ _ := le_add_of_nonneg_left h1
    linarith

/-- Minimizer preservation for `rqProbObj` over $[0, 1]^V$ when `P` takes values in `(0, 1]` on
edges, `(rqFeasible G k).Nonempty`, and `max_{X ∈ C} f_1(X) < min β₁ β₂`. -/
theorem rqProbObj_min_eq_feasible_min {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : V → V → ℝ} (hP : ∀ u v, P u v = P v u)
    (hP_mem : ∀ u v, G.Adj u v → P u v ∈ Set.Ioc 0 1) {k : ℕ}
    (hfeas : (rqFeasible G k).Nonempty)
    {β₁ β₂ : ℝ} (hβ₁ : ∀ X ∈ rqFeasible G k, rqLogObj G P hP X < β₁)
    (hβ₂ : ∀ X ∈ rqFeasible G k, rqLogObj G P hP X < β₂) :
    IsLeast
        (rqProbObj G P hP k β₁ β₂ '' {p | ∀ v, p v ∈ Set.Icc 0 1})
        (sInf (rqLogObj G P hP '' rqFeasible G k)) ∧
      ∀ p : V → ℝ,
        (IsDiscreteProb p ∧
          rqProbObj G P hP k β₁ β₂ p = sInf (rqLogObj G P hP '' rqFeasible G k)) ↔
          ∃ X ∈ rqFeasible G k,
            rqLogObj G P hP X = sInf (rqLogObj G P hP '' rqFeasible G k) ∧
            p = fun v ↦ if X v then 1 else 0 := by
  obtain ⟨X₀, hX₀⟩ := hfeas
  have hβ_pos : 0 < min β₁ β₂ := lt_min
    ((rqLogObj_nonneg G hP hP_mem X₀).trans_lt (hβ₁ X₀ hX₀))
    ((rqLogObj_nonneg G hP hP_mem X₀).trans_lt (hβ₂ X₀ hX₀))
  let β : ℝ := min β₁ β₂
  let hatf2 : (V → Bool) → ℝ := fun X ↦
    (β₁ / β) * (cliqueViolationCount G X : ℝ) +
      (β₂ / β) * (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ)
  have hpen_eq : rqProbObj G P hP k β₁ β₂ = penalizedProbObj (rqLogObj G P hP) hatf2 β := by
    ext p
    rw [rqProbObj_eq_bernoulliExp_combined, penalizedProbObj_def, ← bernoulliExp_smul β hatf2 p,
      ← bernoulliExp_add]
    congr 1; ext X
    dsimp [rqDiscreteCombined, hatf2]
    have hβne : β ≠ 0 := ne_of_gt hβ_pos
    field_simp [hβne]
  have htub : IsTightUB (fun X : V → Bool ↦ if X ∉ rqFeasible G k then (1 : ℝ) else 0) hatf2 := by
    refine (isTightUB_indicator_iff ⟨X₀, hX₀⟩ hatf2).mpr ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
    · rw [mem_rqFeasible_iff, not_and] at hX
      have h1_nonneg : 0 ≤ (β₁ / β) * (cliqueViolationCount G X : ℝ) :=
        mul_nonneg (div_nonneg (le_trans (rqLogObj_nonneg G hP hP_mem X₀) (hβ₁ X₀ hX₀).le)
          hβ_pos.le) (Nat.cast_nonneg _)
      have h2_nonneg : 0 ≤ (β₂ / β) * (cardViolationDist {k} (Finset.singleton_nonempty k) X : ℝ) :=
        mul_nonneg (div_nonneg (le_trans (rqLogObj_nonneg G hP hP_mem X₀) (hβ₂ X₀ hX₀).le)
          hβ_pos.le) (Nat.cast_nonneg _)
      by_cases hcard : (chosenSet X).card = k
      · have hncliq : ¬ G.IsClique (chosenSet X : Set V) := hX hcard
        rw [SimpleGraph.isClique_iff, Set.Pairwise] at hncliq
        push Not at hncliq
        obtain ⟨u, hu, v, hv, huv, hnadj⟩ := hncliq
        have hmem : ({u, v} : Finset V) ∈
            ((chosenSet X).powersetCard 2).filter
              (fun U : Finset V ↦ ¬ G.IsClique (U : Set V)) := by
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩,
            Finset.card_pair huv⟩, fun hc ↦ hnadj (hc (by simp) (by simp) huv)⟩
        have hcq : (1 : ℝ) ≤ cliqueViolationCount G X := by
          rw [cliqueViolationCount_def]; exact_mod_cast Finset.card_pos.mpr ⟨{u, v}, hmem⟩
        have hratio : 1 ≤ β₁ / β := (one_le_div hβ_pos).mpr (min_le_left _ _)
        dsimp [hatf2]
        nlinarith
      · have hdist : (1 : ℝ) ≤ cardViolationDist {k} (Finset.singleton_nonempty k) X := by
          exact_mod_cast one_le_cardViolationDist_of_notMem (Finset.singleton_nonempty k)
            (by simpa using hcard)
        have hratio : 1 ≤ β₂ / β := (one_le_div hβ_pos).mpr (min_le_right _ _)
        dsimp [hatf2]
        nlinarith
    · rw [mem_rqFeasible_iff] at hX
      have hcq0 : cliqueViolationCount G X = 0 := by
        rw [cliqueViolationCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro U hU
        exact not_not.mpr (hX.2.subset (Finset.mem_powersetCard.mp hU).1)
      have hdist0 : cardViolationDist {k} (Finset.singleton_nonempty k) X = 0 :=
        (cardViolationDist_eq_zero_iff {k} (Finset.singleton_nonempty k) X).mpr (by simp [hX.1])
      simp [hatf2, hcq0, hdist0]
  rw [hpen_eq]
  exact @penalizedProbObj_min_eq_feasible_min_of_eqOn V _ _
    (rqLogObj G P hP) (rqLogObj G P hP) hatf2
    (rqFeasible G k) (instDecidablePredMemRqFeasible G k) β
    (rqLogObj_nonneg G hP hP_mem) ⟨X₀, hX₀⟩ (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) htub
    (fun X hX ↦ lt_min (hβ₁ X hX) (hβ₂ X hX))

/-- Finite termination of greedy derandomization for `rqProbObj`. -/
theorem exists_greedyDer_rq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (k : ℕ) (β₁ β₂ : ℝ) (p₀ : V → ℝ) (hp₀ : ∀ v, p₀ v ∈ Set.Icc 0 1) :
    ∃ p_final : V → ℝ,
      Relation.ReflTransGen (GreedyDerStep (rqProbObj G P hP k β₁ β₂)) p₀ p_final ∧
        IsDiscreteProb p_final ∧
        rqProbObj G P hP k β₁ β₂ p_final ≤ rqProbObj G P hP k β₁ β₂ p₀ ∧
        IsGreedyLocalMin (rqProbObj G P hP k β₁ β₂) p_final :=
  exists_greedyDer_reach_discrete_localMin (rqProbObj G P hP k β₁ β₂)
    (isEntrywiseConcave_rqProbObj G P hP k β₁ β₂) p₀ hp₀

private lemma rqLogProbObj_localDer_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (i : V) (b : Bool) (p : V → ℝ) :
    rqLogProbObj G P hP (localDer i b p) - rqLogProbObj G P hP p =
      (p i - if b then 1 else 0) * ∑ v ∈ G.neighborFinset i, p v * Real.log (P i v) := by
  rw [rqLogProbObj_def, rqLogProbObj_def]
  have hsplit : ∀ q : V → ℝ,
      (- ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ q u * q v, fun u v ↦ mul_comm _ _⟩ e *
            Real.log (Sym2.lift ⟨P, hP⟩ e)) =
        - (∑ v ∈ G.neighborFinset i, q i * q v * Real.log (P i v)) -
          ∑ e ∈ G.edgeFinset.filter (i ∉ ·),
            Sym2.lift ⟨fun u v ↦ q u * q v, fun u v ↦ mul_comm _ _⟩ e *
              Real.log (Sym2.lift ⟨P, hP⟩ e) := by
    intro q
    rw [← Finset.sum_filter_add_sum_filter_not G.edgeFinset (i ∈ ·)]
    have hinc :
        (∑ e ∈ G.edgeFinset.filter (i ∈ ·),
          Sym2.lift ⟨fun u v ↦ q u * q v, fun u v ↦ mul_comm _ _⟩ e *
            Real.log (Sym2.lift ⟨P, hP⟩ e)) =
          ∑ v ∈ G.neighborFinset i, q i * q v * Real.log (P i v) := by
      symm
      refine Finset.sum_bij (fun v _ ↦ s(i, v)) ?_ ?_ ?_ (fun v _ ↦ by simp)
      · intro v hv
        exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
          ((SimpleGraph.mem_neighborFinset G i v).mp hv), Sym2.mem_iff.mpr (Or.inl rfl)⟩
      · intro v₁ hv₁ v₂ hv₂ h
        have hne1 : v₁ ≠ i :=
          (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G i v₁).mp hv₁)).symm
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd h hne1
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff] at he
          rcases he.2 with hiu | hiv
          · subst hiu; exact ⟨v, (SimpleGraph.mem_neighborFinset G i v).mpr he.1, rfl⟩
          · subst hiv; exact ⟨u, (SimpleGraph.mem_neighborFinset G i u).mpr he.1.symm, Sym2.eq_swap⟩
    rw [hinc]; ring
  rw [hsplit (localDer i b p), hsplit p]
  have hnot_inc :
      (∑ e ∈ G.edgeFinset.filter (i ∉ ·),
        Sym2.lift ⟨fun u v ↦ localDer i b p u * localDer i b p v, fun _ _ ↦ mul_comm _ _⟩ e *
          Real.log (Sym2.lift ⟨P, hP⟩ e)) =
        ∑ e ∈ G.edgeFinset.filter (i ∉ ·),
          Sym2.lift ⟨fun u v ↦ p u * p v, fun _ _ ↦ mul_comm _ _⟩ e *
            Real.log (Sym2.lift ⟨P, hP⟩ e) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hi : i ∉ s(u, v) := (Finset.mem_filter.mp he).2
      have hui : u ≠ i := fun h ↦ hi (Sym2.mem_iff.mpr (Or.inl h.symm))
      have hvi : v ≠ i := fun h ↦ hi (Sym2.mem_iff.mpr (Or.inr h.symm))
      simp [localDer_ne i b p hui, localDer_ne i b p hvi]
  rw [hnot_inc]
  have hinc_sub :
      - (∑ v ∈ G.neighborFinset i, localDer i b p i * localDer i b p v * Real.log (P i v)) -
          (- (∑ v ∈ G.neighborFinset i, p i * p v * Real.log (P i v))) =
        (p i - if b then 1 else 0) * ∑ v ∈ G.neighborFinset i, p v * Real.log (P i v) := by
    rw [Finset.mul_sum, neg_sub_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvi : v ≠ i := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G i v).mp hv)).symm
    rw [localDer_self, localDer_ne i b p hvi]
    ring
  linarith

/-- Incremental difference $\Delta \tilde{f}_1(i, 1, p) = (p_i - 1) \sum_{v \in N_G(i)}
p_v \log P_{iv}$ for setting `p i` to `1` (`true`) in `rqLogProbObj`. -/
theorem rqLogIncreOne_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (i : V) (p : V → ℝ) :
    rqLogProbObj G P hP (localDer i true p) - rqLogProbObj G P hP p =
      (p i - 1) * ∑ v ∈ G.neighborFinset i, p v * Real.log (P i v) := by
  simpa using rqLogProbObj_localDer_sub G P hP i true p

/-- Repaired incremental difference $\Delta \tilde{f}_1(i, 0, p) = p_i \sum_{v \in N_G(i)}
p_v \log P_{iv}$ for setting `p i` to `0` (`false`) in `rqLogProbObj` (note the positive
leading sign `+p_i`, correcting `-p_i` in Appendix E.1 of `A04prblm.tex`). -/
theorem rqLogIncreZero_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u)
    (i : V) (p : V → ℝ) :
    rqLogProbObj G P hP (localDer i false p) - rqLogProbObj G P hP p =
      p i * ∑ v ∈ G.neighborFinset i, p v * Real.log (P i v) := by
  simpa using rqLogProbObj_localDer_sub G P hP i false p

/-- Counterexample refuting the literal `-p_i` sign in $\Delta \tilde{f}_1(i, 0, p)$ in Appendix E.1
of `A04prblm.tex`: on $K_2$ with `P ≡ 1/2` and `p ≡ 1/2`, the true increment at `i = 0` is
`(1/4) * Real.log (1/2) < 0`, whereas the literal formula gives `-(1/4) * Real.log (1/2) > 0`. -/
theorem rqLogIncreZero_literal_counterexample :
    ∃ (V : Type) (instF : Fintype V) (instD : DecidableEq V)
      (G : SimpleGraph V) (instR : DecidableRel G.Adj)
      (P : V → V → ℝ) (hP : ∀ u v, P u v = P v u) (i : V) (p : V → ℝ),
      (∀ u v, G.Adj u v → P u v ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
      @rqLogProbObj V instF G instR P hP (@localDer V instD i false p) -
          @rqLogProbObj V instF G instR P hP p ≠
        - p i * ∑ v ∈ @SimpleGraph.neighborFinset V G i
          (@Subtype.fintype V (· ∈ G.neighborSet i) (fun w ↦ instR i w) instF),
          p v * Real.log (P i v) := by
  refine ⟨Fin 2, inferInstance, inferInstance, ⊤, inferInstance,
    (fun _ _ ↦ 1 / 2), (fun _ _ ↦ rfl), 0, (fun _ ↦ 1 / 2), ?_, ?_, ?_⟩
  · intro u v _; norm_num
  · intro v; norm_num
  · change rqLogProbObj (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ rfl)
        (localDer 0 false (fun _ ↦ 1 / 2)) -
      rqLogProbObj (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ rfl)
        (fun _ ↦ 1 / 2) ≠
      - (1 / 2 : ℝ) * ∑ v ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset 0,
        (1 / 2 : ℝ) * Real.log (1 / 2)
    rw [rqLogIncreZero_eq]
    have hN : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by decide
    rw [hN, Finset.sum_singleton]
    have hlog_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith

/-- Non-degenerate 3-node triangle witness for robust $k$-clique (`k = 2`) with distinct edge
probabilities in `(0, 1]`, verifying joint satisfiability of `rqProbObj_min_eq_feasible_min`. -/
theorem rq_nondegenerate_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj)
      (P : Fin 3 → Fin 3 → ℝ) (hP : ∀ u v, P u v = P v u) (β₁ β₂ : ℝ),
      (∀ u v, G.Adj u v → P u v ∈ Set.Ioc 0 1) ∧
      (rqFeasible G 2).Nonempty ∧
      (∀ X ∈ rqFeasible G 2, rqLogObj G P hP X < β₁) ∧
      (∀ X ∈ rqFeasible G 2, rqLogObj G P hP X < β₂) ∧
      IsLeast
        (rqProbObj G P hP 2 β₁ β₂ '' {p | ∀ v, p v ∈ Set.Icc 0 1})
        (sInf (rqLogObj G P hP '' rqFeasible G 2)) := by
  let P : Fin 3 → Fin 3 → ℝ := fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1 / 2
    else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 2 / 3 else 3 / 4
  have hP_sym : ∀ u v, P u v = P v u := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> simp [P]
  have hP_mem : ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v → P u v ∈ Set.Ioc 0 1 := by
    intro u v _
    fin_cases u <;> fin_cases v <;> simp [P] <;> norm_num
  let X₀ : Fin 3 → Bool := fun v ↦ decide (v ≠ 2)
  have hfeas : (rqFeasible (⊤ : SimpleGraph (Fin 3)) 2).Nonempty := by
    refine ⟨X₀, by decide, fun u hu v hv huv ↦ ?_⟩
    simp [huv]
  have hbound : ∀ X ∈ rqFeasible (⊤ : SimpleGraph (Fin 3)) 2,
      rqLogObj (⊤ : SimpleGraph (Fin 3)) P hP_sym X < 5 := by
    intro X _
    rw [rqLogObj_def]
    have hlog_lt : ∀ e : Sym2 (Fin 3),
        e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset.filter (fun e ↦ bothChosenBool X e = true) →
        - Real.log (Sym2.lift ⟨P, hP_sym⟩ e) < 1 := by
      intro e _
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.lift_mk]
        have hhalf : (1 / 2 : ℝ) ≤ P u v := by
          fin_cases u <;> fin_cases v <;> simp [P] <;> norm_num
        have h1 : - Real.log (P u v) ≤ - Real.log (1 / 2 : ℝ) :=
          neg_le_neg (Real.log_le_log (by norm_num) hhalf)
        have hinv : - Real.log (1 / 2 : ℝ) = Real.log 2 := by
          rw [← Real.log_inv]; norm_num
        have hlt2 : Real.log 2 < 2 - 1 :=
          Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
        linarith
    have hsum_le :
        (- ∑ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset.filter
            (fun e ↦ bothChosenBool X e = true),
          Real.log (Sym2.lift ⟨P, hP_sym⟩ e)) ≤
        ∑ _e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset.filter
            (fun e ↦ bothChosenBool X e = true), (1 : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun e he ↦ le_of_lt (hlog_lt e he)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_le
    have hcard_le : (((⊤ : SimpleGraph (Fin 3)).edgeFinset.filter
        (fun e ↦ bothChosenBool X e = true)).card : ℝ) ≤ 3 := by
      have hc : ((⊤ : SimpleGraph (Fin 3)).edgeFinset.filter
          (fun e ↦ bothChosenBool X e = true)).card ≤ 3 :=
        (Finset.card_filter_le _ _).trans_eq (by decide)
      exact_mod_cast hc
    linarith
  exact ⟨⊤, inferInstance, P, hP_sym, 5, 5, hP_mem, hfeas, hbound, hbound,
    (rqProbObj_min_eq_feasible_min (⊤ : SimpleGraph (Fin 3)) hP_sym hP_mem hfeas
      hbound hbound).1⟩

end RobustKClique

end Papers.arxiv_2405_08424
