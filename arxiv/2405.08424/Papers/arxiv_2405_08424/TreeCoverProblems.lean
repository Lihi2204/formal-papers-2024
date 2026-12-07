module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fanchen Bu, Hyeonsoo Jo, Soo Yong Lee, Sungsoo Ahn, and Kijung Shin, "Tackling Prevalent
Conditions in Unsupervised Combinatorial Optimization: Cardinality, Minimum, Covering, and More",
arXiv:2405.08424 (v2), https://arxiv.org/abs/2405.08424. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2405_08424.CliqueCoverProblems
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Applications to Minimum Spanning Tree and Induced Trees (Appendices E.4–E.5)

Formalization of Appendix E.4 and the tree acyclicity analysis in Appendix E.5 of
`arXiv:2405.08424v2`:

- **Layered parent validity and layer violation (condition (c1))**: `prevLayer`,
  `IsLayeredParentValid`, `mstFeasible`, `mstLayerViolationCount`,
  `mstLayerViolationCount_tightUB`, `mstLayerProbObj`, `mstLayerProbObj_eq_catExp`,
  `mstLayerProbObj_eq_sub_form`, `differentiable_mstLayerProbObj`,
  `isEntrywiseConcaveNonbin_mstLayerProbObj`, and `mstLayerIncre_eq`.
- **Induced parent graph, acyclicity, and spanning trees (Appendices E.4–E.5)**:
  `mstEffectiveWeight`, `neighborMinObj`, `minWrtSubsetObj_mstEffectiveWeight_eq_neighborMinObj`,
  `mstParent`, `mstParentGraph`, subgraph inclusion `mstParentGraph_le`, acyclicity
  `mstParentGraph_isAcyclic`, edge-weight sum identity `mstParentGraph_sum_weights`, and tree
  characterization `mstParentGraph_isTree_of_unique_root`.
- **Parent-weight objective, unprojected counterexample, and combined pipeline (condition (c2))**:
  `mstWeightObj`, `mstWeightProbObj`, `mstWeightProbObj_eq_catExp`,
  `exists_mst_monotone_ordering`, `differentiable_mstWeightProbObj`,
  `isEntrywiseConcaveNonbin_mstWeightProbObj`, `mstWeightIncre_eq`, unprojected self-choice
  counterexample `mst_literal_f2_counterexample`, combined objective `mstProbObj`,
  `differentiable_mstProbObj`, `isEntrywiseConcaveNonbin_mstProbObj`,
  `mstProbObj_ge_expected_penalized`, minimizer preservation `mstProbObj_min_eq_feasible_min`,
  greedy derandomization termination `exists_greedyDerNonbin_mst`, incremental difference
  `mstProbObjIncre_eq`, and 3-node triangle witness `mst_nondegenerate_witness`.

## Main declarations

- `IsLayeredParentValid`, `mstFeasible`, `mstLayerViolationCount`,
  `mstLayerViolationCount_tightUB`, `mstLayerProbObj`, `mstLayerProbObj_eq_catExp`,
  `mstLayerProbObj_eq_sub_form`, `mstLayerIncre_eq`.
- `mstEffectiveWeight`, `neighborMinObj`, `mstParent`, `mstParentGraph`, `mstParentGraph_le`,
  `mstParentGraph_isAcyclic`, `mstParentGraph_sum_weights`, `mstParentGraph_isTree_of_unique_root`.
- `mstWeightObj`, `mstWeightProbObj`, `mstWeightProbObj_eq_catExp`, `mstWeightIncre_eq`,
  `mst_literal_f2_counterexample`, `mstProbObj`, `mstProbObj_min_eq_feasible_min`,
  `exists_greedyDerNonbin_mst`, `mstProbObjIncre_eq`, `mst_nondegenerate_witness`.

## Source correspondence

Compiled LaTeX source `arXiv:2405.08424v2`:

- `A04prblm.tex` (`\label{app:more_problems}`, lines 124–180): Appendix E.4 Minimum Spanning Tree.
- `A04prblm.tex` (`\label{subapp:cycles_trees}`, lines 189–192): Appendix E.5 Trees acyclicity.

## Formalization Notes

1. **`A04prblm.tex` (Appendix E.4, Minimum Spanning Tree, condition (c2))**: evaluating
   $\tilde{f}_{\mathrm{ms}}(p_{\cdot, \ell - 1}; i, W)$ without projecting coordinate $i$ to $0$
   includes self-choice $W(i, i)$ in the expectation (`mst_literal_f2_counterexample`), and on
   non-complete graphs non-neighbors must be penalized (`mstEffectiveWeight`, repaired in
   `mstWeightProbObj`).
-/

@[expose] public section

namespace Papers.arxiv_2405_08424

section MinimumSpanningTree

private lemma differentiable_finset_sum_mst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private lemma differentiable_finset_prod_mst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private lemma catExp_finset_sum_mst {V ι : Type*} [Fintype V] {c : ℕ}
    (s : Finset ι) (g : ι → (V → Fin c) → ℝ) (p : V → Fin c → ℝ) :
    catExp (fun X ↦ ∑ i ∈ s, g i X) p = ∑ i ∈ s, catExp (g i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp [catExp_def]
  | insert a s ha ih =>
    have hfn : (fun X ↦ ∑ i ∈ insert a s, g i X) = g a + fun X ↦ ∑ i ∈ s, g i X := by
      ext X; simp [Finset.sum_insert ha]
    rw [hfn, catExp_add, ih, Finset.sum_insert ha]

private lemma isEntrywiseConcaveNonbin_of_eqOn_mst {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℕ} {ftilde : (V → Fin c → ℝ) → ℝ} {g : (V → Fin c) → ℝ}
    (heq : ∀ p : V → Fin c → ℝ, isRowStochastic p → catExp g p = ftilde p) :
    IsEntrywiseConcaveNonbin ftilde := by
  rw [isEntrywiseConcaveNonbin_def]
  intro p hp i
  have hcat := isEntrywiseConcaveNonbin_catExp g p hp i
  have hsum :
      (∑ r : Fin c, p i r * catExp g (localDerNonbin i r p)) =
        ∑ r : Fin c, p i r * ftilde (localDerNonbin i r p) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [heq _ (hp.localDerNonbin i r)]
  rwa [hsum, heq p hp] at hcat

/-- Layer `ℓ - 1` in `Fin c` for any positive layer `hℓ : 0 < (ℓ : ℕ)`. -/
def prevLayer {c : ℕ} (ℓ : Fin c) (hℓ : 0 < (ℓ : ℕ)) : Fin c :=
  ⟨(ℓ : ℕ) - 1, by omega⟩

lemma prevLayer_add_one {c : ℕ} (ℓ : Fin c) (hℓ : 0 < (ℓ : ℕ)) :
    (prevLayer ℓ hℓ : ℕ) + 1 = (ℓ : ℕ) :=
  Nat.sub_add_cancel hℓ

lemma prevLayer_ne {c : ℕ} (ℓ : Fin c) (hℓ : 0 < (ℓ : ℕ)) :
    prevLayer ℓ hℓ ≠ ℓ := by
  intro h
  have hv : (prevLayer ℓ hℓ : ℕ) = (ℓ : ℕ) := congrArg Fin.val h
  have h1 := prevLayer_add_one ℓ hℓ
  omega

/-- Layered parent validity (condition (c1) of Appendix E.4): every node $i \in V$ is either in
layer-$0$ or has an adjacent parent in `G` in layer $X_i - 1$. -/
def IsLayeredParentValid {V : Type*} (G : SimpleGraph V) {c : ℕ} (X : V → Fin c) : Prop :=
  ∀ i : V, (X i : ℕ) = 0 ∨ ∃ u : V, G.Adj i u ∧ (X u : ℕ) + 1 = (X i : ℕ)

/-- Feasible layered assignments for the MST formulation on `G` with `c` layers. -/
def mstFeasible (V : Type*) (G : SimpleGraph V) (c : ℕ) : Set (V → Fin c) :=
  {X | IsLayeredParentValid G X}

/-- Definitional unfolding of `mstFeasible`. -/
lemma mstFeasible_def (V : Type*) (G : SimpleGraph V) (c : ℕ) :
    mstFeasible V G c = {X | IsLayeredParentValid G X} := rfl

/-- Membership in `mstFeasible V G c` holds iff `IsLayeredParentValid G X`. -/
@[simp, grind =]
lemma mem_mstFeasible_iff {V : Type*} {G : SimpleGraph V} {c : ℕ} {X : V → Fin c} :
    X ∈ mstFeasible V G c ↔ IsLayeredParentValid G X :=
  Iff.rfl

/-- Classical decidable membership instance for `mstFeasible`. -/
noncomputable instance instDecidablePredMemMstFeasible
    (V : Type*) (G : SimpleGraph V) (c : ℕ) :
    DecidablePred (· ∈ mstFeasible V G c) :=
  Classical.decPred _

/-- Whenever `0 < c`, placing all nodes in layer `0` yields a valid layered assignment. -/
lemma mstFeasible_nonempty {V : Type*} (G : SimpleGraph V) {c : ℕ} (hc : 0 < c) :
    (mstFeasible V G c).Nonempty :=
  ⟨fun _ ↦ ⟨0, hc⟩, fun _ ↦ Or.inl rfl⟩

/-- Discrete layer-violation count $\hat{f}_1(X)$ counting nodes in layers $\ell > 0$ with no
neighbor in layer $\ell - 1$ (condition (c1) of Appendix E.4). -/
noncomputable def mstLayerViolationCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (X : V → Fin c) : ℝ :=
  ∑ i : V, ∑ ℓ : Fin c,
    if hℓ : 0 < (ℓ : ℕ) then
      (if X i = ℓ then (1 : ℝ) else 0) *
        coverViolation G i (colorGroupIndicator (prevLayer ℓ hℓ) X)
    else 0

private lemma coverViolation_nonneg_mst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (B : V → Bool) :
    0 ≤ coverViolation G i B := by
  rw [coverViolation_def]; split_ifs <;> norm_num

private lemma one_le_mstLayerViolationCount_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) {X : V → Fin c}
    (hX : X ∉ mstFeasible V G c) :
    1 ≤ mstLayerViolationCount G c X := by
  rw [mem_mstFeasible_iff, IsLayeredParentValid] at hX
  push Not at hX
  obtain ⟨i, hi0, hno⟩ := hX
  have hℓ : 0 < ((X i : Fin c) : ℕ) := Nat.pos_of_ne_zero hi0
  have hterm_le :
      coverViolation G i (colorGroupIndicator (prevLayer (X i) hℓ) X) ≤
        mstLayerViolationCount G c X := by
    have hinner :
        coverViolation G i (colorGroupIndicator (prevLayer (X i) hℓ) X) ≤
          ∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
            (if X i = ℓ then (1 : ℝ) else 0) *
              coverViolation G i (colorGroupIndicator (prevLayer ℓ h) X)
          else 0 := by
      refine le_trans (by simp [hℓ]) (Finset.single_le_sum (f := fun ℓ : Fin c ↦
        if h : 0 < (ℓ : ℕ) then (if X i = ℓ then (1 : ℝ) else 0) *
          coverViolation G i (colorGroupIndicator (prevLayer ℓ h) X) else 0)
        (fun ℓ _ ↦ by split_ifs <;> simp [coverViolation_nonneg_mst])
        (Finset.mem_univ (X i)))
    exact hinner.trans (Finset.single_le_sum (f := fun j : V ↦ ∑ ℓ : Fin c,
      if h : 0 < (ℓ : ℕ) then (if X j = ℓ then (1 : ℝ) else 0) *
        coverViolation G j (colorGroupIndicator (prevLayer ℓ h) X) else 0)
      (fun j _ ↦ Finset.sum_nonneg fun ℓ _ ↦ by
        split_ifs <;> simp [coverViolation_nonneg_mst])
      (Finset.mem_univ i))
  have hcov1 : coverViolation G i (colorGroupIndicator (prevLayer (X i) hℓ) X) = 1 := by
    rw [coverViolation_def, ite_eq_right_iff]
    rintro ⟨u, hu⟩
    rw [Finset.mem_inter, mem_chosenSet_colorGroupIndicator, SimpleGraph.mem_neighborFinset] at hu
    have hval := congrArg Fin.val hu.1
    have hprev := prevLayer_add_one (X i) hℓ
    exact False.elim (hno u hu.2 (by omega))
  linarith

/-- `mstLayerViolationCount G c` is a tight upper bound of the layer-validity violation indicator
$\mathbb{1}[X \notin \mathcal{C}_{\mathrm{MST}}]$ whenever `(mstFeasible V G c).Nonempty`. -/
theorem mstLayerViolationCount_tightUB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ)
    (hfeas : (mstFeasible V G c).Nonempty) :
    @IsTightUB (V → Fin c) _ ⟨hfeas.some⟩
      (fun X : V → Fin c ↦ if X ∉ mstFeasible V G c then (1 : ℝ) else 0)
      (mstLayerViolationCount G c) := by
  have : Nonempty (V → Fin c) := ⟨hfeas.some⟩
  refine (isTightUB_indicator_iff hfeas (mstLayerViolationCount G c)).mpr
    ⟨fun X hX ↦ one_le_mstLayerViolationCount_of_notMem G c hX, fun X hX ↦ ?_⟩
  rw [mstLayerViolationCount]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun ℓ _ ↦ ?_
  split_ifs with hℓ hXi
  · subst hXi
    rcases hX i with h0 | ⟨u, hadj, hu⟩
    · exact absurd h0 hℓ.ne'
    · have hu_prev : X u = prevLayer (X i) hℓ := Fin.ext (by simp [prevLayer]; omega)
      have hne : (chosenSet (colorGroupIndicator (prevLayer (X i) hℓ) X) ∩
          G.neighborFinset i).Nonempty :=
        ⟨u, Finset.mem_inter.mpr ⟨mem_chosenSet_colorGroupIndicator.mpr hu_prev,
          (SimpleGraph.mem_neighborFinset G i u).mpr hadj⟩⟩
      simp [coverViolation_def, hne]
  · simp
  · rfl

/-- Probabilistic layer-violation objective
$\tilde{f}_1(p) = \sum_{i \in V} \sum_{\ell = 1}^{c - 1} p_{i \ell}
\tilde{f}_{\mathrm{cv}}(p_{\cdot, \ell - 1}; i)$ for MST condition (c1). -/
noncomputable def mstLayerProbObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (p : V → Fin c → ℝ) : ℝ :=
  ∑ i : V, ∑ ℓ : Fin c,
    if hℓ : 0 < (ℓ : ℕ) then
      p i ℓ * coverProbObj G i (fun v ↦ p v (prevLayer ℓ hℓ))
    else 0

private lemma coverProbObj_update_self_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (q : V → ℝ) (a : ℝ) :
    coverProbObj G i (Function.update q i a) = coverProbObj G i q := by
  rw [coverProbObj_def, coverProbObj_def]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hvi : v ≠ i := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G i v).mp hv)).symm
  rw [Function.update_of_ne hvi]

/-- Expectation identity $\mathbb{E}_{X \sim p}[\hat{f}_1(X)] = \tilde{f}_1(p)$ for
`mstLayerProbObj` under row-stochastic $p$. -/
theorem mstLayerProbObj_eq_catExp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp (mstLayerViolationCount G c) p = mstLayerProbObj G c p := by
  have hfun : mstLayerViolationCount G c = fun X : V → Fin c ↦ ∑ i : V,
      ∑ ℓ : Fin c, if hℓ : 0 < (ℓ : ℕ) then (if X i = ℓ then (1 : ℝ) else 0) *
        coverViolation G i (colorGroupIndicator (prevLayer ℓ hℓ) X) else 0 := rfl
  rw [hfun, catExp_finset_sum_mst, mstLayerProbObj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [catExp_finset_sum_mst]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs with hℓ
  · rw [catExp_ite_mul_colorGroupIndicator_of_ne i (prevLayer_ne ℓ hℓ) (coverViolation G i) hp,
      coverProbObj_eq_bernoulliExp, coverProbObj_update_self_eq]
  · exact catExp_zero p

/-- Algebraic equivalence between `mstLayerProbObj` and the subtracted form
$\sum_{i \in V} \left(1 - p_{i, 0} - \sum_{\ell = 1}^{c - 1} p_{i, \ell}(1 -
\tilde{f}_{\mathrm{cv}}(p_{\cdot, \ell - 1}; i))\right)$ from Appendix E.4 for `0 < c`. -/
lemma mstLayerProbObj_eq_sub_form {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (hc : 0 < c)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    mstLayerProbObj G c p =
      ∑ i : V, (1 - p i ⟨0, hc⟩ - ∑ ℓ : Fin c,
        if hℓ : 0 < (ℓ : ℕ) then
          p i ℓ * (1 - coverProbObj G i (fun v ↦ p v (prevLayer ℓ hℓ)))
        else 0) := by
  rw [mstLayerProbObj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : p i ⟨0, hc⟩ + ∑ ℓ : Fin c, (if 0 < (ℓ : ℕ) then p i ℓ else 0) = 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (p i) (Finset.mem_univ (⟨0, hc⟩ : Fin c))
    have herase :
        (∑ ℓ ∈ (Finset.univ : Finset (Fin c)).erase ⟨0, hc⟩, p i ℓ) =
          ∑ ℓ : Fin c, if 0 < (ℓ : ℕ) then p i ℓ else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext ℓ; simp [Fin.ext_iff, Nat.pos_iff_ne_zero]) fun _ _ ↦ rfl
    linarith [hp.2 i]
  have hdiff :
      (∑ ℓ : Fin c, if hℓ : 0 < (ℓ : ℕ) then
          p i ℓ * coverProbObj G i (fun v ↦ p v (prevLayer ℓ hℓ)) else 0) +
        (∑ ℓ : Fin c, if hℓ : 0 < (ℓ : ℕ) then
          p i ℓ * (1 - coverProbObj G i (fun v ↦ p v (prevLayer ℓ hℓ))) else 0) =
        ∑ ℓ : Fin c, if 0 < (ℓ : ℕ) then p i ℓ else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs <;> ring
  linarith

/-- Global differentiability of `mstLayerProbObj G c`. -/
theorem differentiable_mstLayerProbObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    Differentiable ℝ (mstLayerProbObj G c) := by
  have hcoord : ∀ (v : V) (r : Fin c), Differentiable ℝ (fun p : V → Fin c → ℝ ↦ p v r) :=
    fun v r ↦ differentiable_pi.mp (differentiable_pi.mp differentiable_id v) r
  refine differentiable_finset_sum_mst Finset.univ _ fun i _ ↦
    differentiable_finset_sum_mst Finset.univ _ fun ℓ _ ↦ ?_
  split_ifs with hℓ
  · exact (hcoord i ℓ).mul (differentiable_finset_prod_mst (G.neighborFinset i) _ fun v _ ↦
      (differentiable_const (1 : ℝ)).sub (hcoord v (prevLayer ℓ hℓ)))
  · exact differentiable_const 0

/-- Non-binary entry-wise concavity of `mstLayerProbObj G c`. -/
theorem isEntrywiseConcaveNonbin_mstLayerProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    IsEntrywiseConcaveNonbin (mstLayerProbObj G c) :=
  isEntrywiseConcaveNonbin_of_eqOn_mst fun _ hp ↦ mstLayerProbObj_eq_catExp G c hp

/-- Exact incremental difference $\Delta \tilde{f}_1(i, x; p)$ for `mstLayerProbObj G c`, splitting
into self-node terms at `i` and incoming neighbor terms `u ∈ N_G(i)`. -/
theorem mstLayerIncre_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (i : V) (x : Fin c) (p : V → Fin c → ℝ) :
    mstLayerProbObj G c (localDerNonbin i x p) - mstLayerProbObj G c p =
      ((if h : 0 < (x : ℕ) then coverProbObj G i (fun v ↦ p v (prevLayer x h)) else 0) -
        ∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
          p i ℓ * coverProbObj G i (fun v ↦ p v (prevLayer ℓ h)) else 0) +
      ∑ u ∈ G.neighborFinset i, ∑ ℓ : Fin c,
        if h : 0 < (ℓ : ℕ) then
          ((if prevLayer ℓ h = x then (0 : ℝ) else 1) - (1 - p i (prevLayer ℓ h))) *
            p u ℓ * ∏ v ∈ (G.neighborFinset u).erase i, (1 - p v (prevLayer ℓ h))
        else 0 := by
  let q := localDerNonbin i x p
  have hcov_i : ∀ (r : Fin c),
      coverProbObj G i (fun v ↦ q v r) = coverProbObj G i (fun v ↦ p v r) := fun r ↦ by
    rw [coverProbObj_def, coverProbObj_def]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    dsimp only [q]
    rw [congr_fun
      (localDerNonbin_ne i x p (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G i v).mp hv)).symm) r]
  have hi_eq :
      (∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
          q i ℓ * coverProbObj G i (fun v ↦ q v (prevLayer ℓ h)) else 0) -
        (∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
          p i ℓ * coverProbObj G i (fun v ↦ p v (prevLayer ℓ h)) else 0) =
        (if h : 0 < (x : ℕ) then coverProbObj G i (fun v ↦ p v (prevLayer x h)) else 0) -
          ∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
            p i ℓ * coverProbObj G i (fun v ↦ p v (prevLayer ℓ h)) else 0 := by
    congr 1
    have hsingle : ∀ ℓ : Fin c,
        (if h : 0 < (ℓ : ℕ) then q i ℓ * coverProbObj G i (fun v ↦ q v (prevLayer ℓ h)) else 0) =
          if ℓ = x then
            (if h : 0 < (x : ℕ) then coverProbObj G i (fun v ↦ p v (prevLayer x h)) else 0)
          else 0 := fun ℓ ↦ by
      by_cases hℓx : ℓ = x
      · subst hℓx
        simp [q, localDerNonbin_self_self, hcov_i]
      · simp [q, localDerNonbin_self_ne i x p hℓx, hℓx]
    simp [hsingle]
  have hother_split : ∀ u : V, u ≠ i →
      (∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
          q u ℓ * coverProbObj G u (fun v ↦ q v (prevLayer ℓ h)) else 0) -
        (∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
          p u ℓ * coverProbObj G u (fun v ↦ p v (prevLayer ℓ h)) else 0) =
        if u ∈ G.neighborFinset i then
          ∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
            ((if prevLayer ℓ h = x then (0 : ℝ) else 1) - (1 - p i (prevLayer ℓ h))) *
              p u ℓ * ∏ v ∈ (G.neighborFinset u).erase i, (1 - p v (prevLayer ℓ h))
          else 0
        else 0 := fun u hui ↦ by
    rw [← Finset.sum_sub_distrib]
    by_cases huN : u ∈ G.neighborFinset i
    · simp only [huN, ↓reduceIte]
      have hiN : i ∈ G.neighborFinset u :=
        (SimpleGraph.mem_neighborFinset G u i).mpr
          ((SimpleGraph.mem_neighborFinset G i u).mp huN).symm
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      by_cases hℓ : 0 < (ℓ : ℕ)
      · simp only [hℓ, ↓reduceDIte]
        have hqu : q u ℓ = p u ℓ := congr_fun (localDerNonbin_ne i x p hui) ℓ
        rw [hqu, coverProbObj_def, coverProbObj_def,
          ← Finset.mul_prod_erase (G.neighborFinset u) _ hiN,
          ← Finset.mul_prod_erase (G.neighborFinset u) _ hiN]
        have hprod :
            (∏ v ∈ (G.neighborFinset u).erase i, (1 - q v (prevLayer ℓ hℓ))) =
              ∏ v ∈ (G.neighborFinset u).erase i, (1 - p v (prevLayer ℓ hℓ)) :=
          Finset.prod_congr rfl fun v hv ↦ by
            dsimp only [q]
            rw [congr_fun (localDerNonbin_ne i x p (Finset.ne_of_mem_erase hv)) _]
        rw [hprod]
        by_cases hp_x : prevLayer ℓ hℓ = x
        · simp [q, hp_x, localDerNonbin_self_self]; ring
        · simp [q, hp_x, localDerNonbin_self_ne i x p hp_x]; ring
      · simp [hℓ]
    · simp only [huN, ↓reduceIte]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      by_cases hℓ : 0 < (ℓ : ℕ)
      · simp only [hℓ, ↓reduceDIte]
        have hqu : q u ℓ = p u ℓ := congr_fun (localDerNonbin_ne i x p hui) ℓ
        have hiN : i ∉ G.neighborFinset u := fun h ↦
          huN ((SimpleGraph.mem_neighborFinset G i u).mpr
            ((SimpleGraph.mem_neighborFinset G u i).mp h).symm)
        have hcov : coverProbObj G u (fun v ↦ q v (prevLayer ℓ hℓ)) =
            coverProbObj G u (fun v ↦ p v (prevLayer ℓ hℓ)) := by
          rw [coverProbObj_def, coverProbObj_def]
          refine Finset.prod_congr rfl fun v hv ↦ ?_
          dsimp only [q]
          rw [congr_fun (localDerNonbin_ne i x p (fun h ↦ hiN (h ▸ hv))) _]
        rw [hqu, hcov, sub_self]
      · simp [hℓ]
  rw [mstLayerProbObj, mstLayerProbObj, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hi_eq]
  congr 1
  have herase :
      (∑ u ∈ (Finset.univ : Finset V).erase i,
        ((∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
            q u ℓ * coverProbObj G u (fun v ↦ q v (prevLayer ℓ h)) else 0) -
          ∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
            p u ℓ * coverProbObj G u (fun v ↦ p v (prevLayer ℓ h)) else 0)) =
        ∑ u ∈ (Finset.univ : Finset V).erase i,
          if u ∈ G.neighborFinset i then
            ∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
              ((if prevLayer ℓ h = x then (0 : ℝ) else 1) - (1 - p i (prevLayer ℓ h))) *
                p u ℓ * ∏ v ∈ (G.neighborFinset u).erase i, (1 - p v (prevLayer ℓ h))
            else 0
          else 0 :=
    Finset.sum_congr rfl fun u hu ↦ hother_split u (Finset.ne_of_mem_erase hu)
  rw [herase, ← Finset.sum_filter]
  refine Finset.sum_congr (by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
    exact fun h ↦ (G.ne_of_adj h).symm) fun _ _ ↦ rfl

/-- Effective parent weight on `G`: actual weight `W i u` when `G.Adj i u`, and a strict
upper penalty `1 + ∑ a, ∑ b, |W a b|` when `¬ G.Adj i u` so feasible configurations always select
an adjacent parent rather than a non-neighbor. -/
noncomputable def mstEffectiveWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (i u : V) : ℝ :=
  if G.Adj i u then W i u else 1 + ∑ a : V, ∑ b : V, |W a b|

lemma mstEffectiveWeight_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : V → V → ℝ}
    (hW : ∀ u v, G.Adj u v → 0 ≤ W u v) (i u : V) :
    0 ≤ mstEffectiveWeight G W i u := by
  rw [mstEffectiveWeight]
  split_ifs with hadj
  · exact hW i u hadj
  · positivity

private lemma lt_mstEffectiveWeight_of_not_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    {i u v : V} (hiv : ¬ G.Adj i v) :
    W i u < mstEffectiveWeight G W i v := by
  rw [mstEffectiveWeight]
  simp only [hiv, ↓reduceIte]
  have h1 : W i u ≤ |W i u| := le_abs_self (W i u)
  have h2 : |W i u| ≤ ∑ b : V, |W i b| :=
    Finset.single_le_sum (fun b _ ↦ abs_nonneg (W i b)) (Finset.mem_univ u)
  have h3 : (∑ b : V, |W i b|) ≤ ∑ a : V, ∑ b : V, |W a b| :=
    Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (W a b))
      (Finset.mem_univ i)
  linarith

/-- Minimum weight among chosen neighbors of `i` (`chosenSet B ∩ G.neighborFinset i`), defaulting
to `0` when no neighbor of `i` is in `chosenSet B`. -/
noncomputable def neighborMinObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (i : V) (B : V → Bool) : ℝ :=
  if h : (chosenSet B ∩ G.neighborFinset i).Nonempty then
    ((chosenSet B ∩ G.neighborFinset i).image (W i)).min' (h.image _)
  else 0

/-- Whenever `i` has at least one neighbor in `chosenSet B`,
`minWrtSubsetObj (mstEffectiveWeight G W)` coincides with `neighborMinObj G W`. -/
lemma minWrtSubsetObj_mstEffectiveWeight_eq_neighborMinObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (i : V) (B : V → Bool)
    (hne : (chosenSet B ∩ G.neighborFinset i).Nonempty) :
    minWrtSubsetObj (mstEffectiveWeight G W) i B = neighborMinObj G W i B := by
  have ⟨u₀, hu₀⟩ := hne
  have hne_all : (chosenSet B).Nonempty := ⟨u₀, (Finset.mem_inter.mp hu₀).1⟩
  rw [minWrtSubsetObj_def, dite_eq_left hne_all, neighborMinObj, dite_eq_left hne]
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp
      (Finset.min'_mem ((chosenSet B ∩ G.neighborFinset i).image (W i)) (hne.image (W i)))
    have hw_inter := Finset.mem_inter.mp hw
    have hadj : G.Adj i w := (SimpleGraph.mem_neighborFinset G i w).mp hw_inter.2
    have hle := Finset.min'_le ((chosenSet B).image (mstEffectiveWeight G W i)) (W i w)
      (Finset.mem_image.mpr ⟨w, hw_inter.1, by simp [mstEffectiveWeight, hadj]⟩)
    exact hle.trans hw_eq.le
  · rw [Finset.le_min'_iff]
    rintro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    by_cases hadj : G.Adj i w
    · have hmem : w ∈ chosenSet B ∩ G.neighborFinset i :=
        Finset.mem_inter.mpr ⟨hw, (SimpleGraph.mem_neighborFinset G i w).mpr hadj⟩
      simpa [mstEffectiveWeight, hadj] using
        Finset.min'_le ((chosenSet B ∩ G.neighborFinset i).image (W i)) (W i w)
          (Finset.mem_image.mpr ⟨w, hmem, rfl⟩)
    · obtain ⟨v, _, hv_eq⟩ := Finset.mem_image.mp
        (Finset.min'_mem ((chosenSet B ∩ G.neighborFinset i).image (W i)) (hne.image (W i)))
      rw [← hv_eq]
      exact (lt_mstEffectiveWeight_of_not_adj G W hadj).le

/-- Existence of a minimum-weight adjacent parent in layer `X i - 1` for every non-root node `i`
under a feasible layered assignment `X ∈ mstFeasible V G c`. -/
lemma exists_mstParent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) {c : ℕ}
    {X : V → Fin c} (hX : X ∈ mstFeasible V G c) (i : V) (hi : 0 < (X i : ℕ)) :
    ∃ p : V, G.Adj i p ∧ X p = prevLayer (X i) hi ∧
      W i p = neighborMinObj G W i (colorGroupIndicator (prevLayer (X i) hi) X) := by
  let S := chosenSet (colorGroupIndicator (prevLayer (X i) hi) X) ∩ G.neighborFinset i
  have hS : S.Nonempty := by
    rcases hX i with h0 | ⟨u, hadj, hu⟩
    · exact absurd h0 hi.ne'
    · exact ⟨u, Finset.mem_inter.mpr ⟨mem_chosenSet_colorGroupIndicator.mpr
        (Fin.ext (by simp [prevLayer]; omega)), (SimpleGraph.mem_neighborFinset G i u).mpr hadj⟩⟩
  obtain ⟨p, hpS, hpmin⟩ := Finset.exists_min_image S (W i) hS
  have hpS' := Finset.mem_inter.mp hpS
  refine ⟨p, (SimpleGraph.mem_neighborFinset G i p).mp hpS'.2,
    mem_chosenSet_colorGroupIndicator.mp hpS'.1, ?_⟩
  rw [neighborMinObj, dite_eq_left hS]
  refine le_antisymm ((Finset.le_min'_iff _ _).mpr fun y hy ↦ ?_)
    (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hpS, rfl⟩))
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
  exact hpmin u hu

/-- Selected minimum-weight parent in `G` (in layer `X i - 1`) for a non-root node `i` under
feasible layered assignment `X ∈ mstFeasible V G c` (Appendices E.4–E.5). -/
noncomputable def mstParent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) {c : ℕ}
    {X : V → Fin c} (hX : X ∈ mstFeasible V G c) (i : V) (hi : 0 < (X i : ℕ)) : V :=
  Classical.choose (exists_mstParent G W hX i hi)

private lemma mstParent_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) {c : ℕ}
    {X : V → Fin c} (hX : X ∈ mstFeasible V G c) (i : V) (hi : 0 < (X i : ℕ)) :
    G.Adj i (mstParent G W hX i hi) ∧ X (mstParent G W hX i hi) = prevLayer (X i) hi ∧
      W i (mstParent G W hX i hi) =
        neighborMinObj G W i (colorGroupIndicator (prevLayer (X i) hi) X) :=
  Classical.choose_spec (exists_mstParent G W hX i hi)

/-- Undirected parent-edge subgraph induced by `X ∈ mstFeasible V G c` and weight `W`
(Appendices E.4–E.5). -/
noncomputable def mstParentGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) {c : ℕ}
    {X : V → Fin c} (hX : X ∈ mstFeasible V G c) : SimpleGraph V where
  Adj a b := (∃ ha : 0 < (X a : ℕ), mstParent G W hX a ha = b) ∨
    (∃ hb : 0 < (X b : ℕ), mstParent G W hX b hb = a)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨ha, hp⟩ | ⟨ha, hp⟩ <;>
      have hlay := (mstParent_spec G W hX a ha).2.1 <;>
      have hval := congrArg Fin.val ((congrArg X hp).symm.trans hlay) <;>
      have hprev := prevLayer_add_one (X a) ha <;>
      omega⟩

/-- Every edge of `mstParentGraph G W hX` belongs to `G`. -/
lemma mstParentGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) {c : ℕ}
    {X : V → Fin c} (hX : X ∈ mstFeasible V G c) :
    mstParentGraph G W hX ≤ G := by
  intro a b hab
  rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · exact (mstParent_spec G W hX a ha).1
  · exact (mstParent_spec G W hX b hb).1.symm

/-- Acyclicity of `mstParentGraph G W hX` (formalizing the Appendix E.5 proof that organizing nodes
into layers automatically prevents cycles). -/
theorem mstParentGraph_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) {c : ℕ}
    {X : V → Fin c} (hX : X ∈ mstFeasible V G c) :
    (mstParentGraph G W hX).IsAcyclic := by
  intro v cyc hcyc
  obtain ⟨m, hmS, hmMax⟩ := Finset.exists_max_image cyc.support.toFinset (fun u ↦ (X u : ℕ))
    ⟨v, List.mem_toFinset.mpr cyc.start_mem_support⟩
  have hm : m ∈ cyc.support := List.mem_toFinset.mp hmS
  let c' := cyc.rotate m hm
  have hc' : c'.IsCycle := hcyc.rotate hm
  have hadj1 : (mstParentGraph G W hX).Adj m c'.snd := c'.adj_snd hc'.not_nil
  have hadj2 : (mstParentGraph G W hX).Adj m c'.penultimate :=
    (c'.adj_penultimate hc'.not_nil).symm
  have hle1 : (X c'.snd : ℕ) ≤ (X m : ℕ) := hmMax c'.snd
    (List.mem_toFinset.mpr ((cyc.mem_support_rotate_iff m hm).mp (c'.getVert_mem_support 1)))
  have hle2 : (X c'.penultimate : ℕ) ≤ (X m : ℕ) := hmMax c'.penultimate
    (List.mem_toFinset.mpr ((cyc.mem_support_rotate_iff m hm).mp
      (c'.getVert_mem_support (c'.length - 1))))
  have huniq : ∀ u : V, (mstParentGraph G W hX).Adj m u → (X u : ℕ) ≤ (X m : ℕ) →
      ∃ hm_pos : 0 < (X m : ℕ), u = mstParent G W hX m hm_pos := fun u hadj hle ↦ by
    rcases hadj with ⟨hm_pos, rfl⟩ | ⟨hu_pos, hpu⟩
    · exact ⟨hm_pos, rfl⟩
    · have hlay := (mstParent_spec G W hX u hu_pos).2.1
      have hval := congrArg Fin.val ((congrArg X hpu).symm.trans hlay)
      have hprev := prevLayer_add_one (X u) hu_pos
      omega
  obtain ⟨hm1, heq1⟩ := huniq c'.snd hadj1 hle1
  obtain ⟨hm2, heq2⟩ := huniq c'.penultimate hadj2 hle2
  exact hc'.snd_ne_penultimate (heq1.trans heq2.symm)

/-- Discrete parent-edge weight sum $\hat{f}_2(X)$ for MST condition (c2) of Appendix E.4. -/
noncomputable def mstWeightObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (c : ℕ) (X : V → Fin c) : ℝ :=
  ∑ i : V, ∑ ℓ : Fin c,
    if hℓ : 0 < (ℓ : ℕ) then
      (if X i = ℓ then (1 : ℝ) else 0) *
        minWrtSubsetObj (mstEffectiveWeight G W) i (colorGroupIndicator (prevLayer ℓ hℓ) X)
    else 0

lemma mstWeightObj_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : V → V → ℝ}
    (hW : ∀ u v, G.Adj u v → 0 ≤ W u v) (c : ℕ) (X : V → Fin c) :
    0 ≤ mstWeightObj G W c X := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun ℓ _ ↦ ?_
  by_cases hℓ : 0 < (ℓ : ℕ)
  · simp only [hℓ, ↓reduceDIte]
    refine mul_nonneg (by split_ifs <;> norm_num) ?_
    rw [minWrtSubsetObj_def]
    split_ifs with hne
    · obtain ⟨u, _, hu⟩ :=
        Finset.mem_image.mp (Finset.min'_mem _ (hne.image (mstEffectiveWeight G W i)))
      rw [← hu]
      exact mstEffectiveWeight_nonneg G hW i u
    · exact le_rfl
  · simp [hℓ]

/-- For every feasible assignment `X ∈ mstFeasible V G c`, `mstWeightObj G W c X` equals the sum of
minimum adjacent parent edge weights `neighborMinObj G W i`. -/
lemma mstWeightObj_eq_sum_neighborMin_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (c : ℕ)
    {X : V → Fin c} (hX : X ∈ mstFeasible V G c) :
    mstWeightObj G W c X = ∑ i : V, ∑ ℓ : Fin c,
      if hℓ : 0 < (ℓ : ℕ) then
        (if X i = ℓ then (1 : ℝ) else 0) *
          neighborMinObj G W i (colorGroupIndicator (prevLayer ℓ hℓ) X)
      else 0 := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs with hℓ hXi
  · subst hXi
    rcases hX i with h0 | ⟨u, hadj, hu⟩
    · exact absurd h0 hℓ.ne'
    · have hne : (chosenSet (colorGroupIndicator (prevLayer (X i) hℓ) X) ∩
          G.neighborFinset i).Nonempty :=
        ⟨u, Finset.mem_inter.mpr ⟨mem_chosenSet_colorGroupIndicator.mpr
          (Fin.ext (by simp [prevLayer]; omega)), (SimpleGraph.mem_neighborFinset G i u).mpr hadj⟩⟩
      rw [minWrtSubsetObj_mstEffectiveWeight_eq_neighborMinObj G W i _ hne]
  · simp
  · rfl

private lemma mstParentGraph_edgeFinset_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    {c : ℕ} {X : V → Fin c} (hX : X ∈ mstFeasible V G c)
    [Fintype (mstParentGraph G W hX).edgeSet] :
    (mstParentGraph G W hX).edgeFinset.card =
      (Finset.univ.filter (fun i : V ↦ 0 < (X i : ℕ))).card := by
  let nonRoot := Finset.univ.filter (fun i : V ↦ 0 < (X i : ℕ))
  let φ : (i : V) → i ∈ nonRoot → Sym2 V :=
    fun i hi ↦ s(i, mstParent G W hX i (Finset.mem_filter.mp hi).2)
  have hmaps : ∀ (i : V) (hi : i ∈ nonRoot), φ i hi ∈ (mstParentGraph G W hX).edgeFinset := by
    intro i hi
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact Or.inl ⟨(Finset.mem_filter.mp hi).2, rfl⟩
  have hinj : ∀ (i₁ : V) (hi₁ : i₁ ∈ nonRoot) (i₂ : V) (hi₂ : i₂ ∈ nonRoot),
      φ i₁ hi₁ = φ i₂ hi₂ → i₁ = i₂ := fun i₁ hi₁ i₂ hi₂ h ↦ by
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    have hl1 := congrArg Fin.val (mstParent_spec G W hX i₁ h1).2.1
    have hl2 := congrArg Fin.val (mstParent_spec G W hX i₂ h2).2.1
    have hp1 := prevLayer_add_one (X i₁) h1
    have hp2 := prevLayer_add_one (X i₂) h2
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h12, h21⟩
    · exact h
    · have hx1 := congrArg Fin.val (congrArg X h12)
      have hx2 := congrArg Fin.val (congrArg X h21)
      omega
  have hsurj : ∀ e ∈ (mstParentGraph G W hX).edgeFinset,
      ∃ i : V, ∃ hi : i ∈ nonRoot, φ i hi = e := fun e he ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, rfl⟩
      · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩, Sym2.eq_swap⟩
  exact (Finset.card_bij φ hmaps hinj hsurj).symm

/-- Total edge weight of `mstParentGraph G W hX` equals `mstWeightObj G W c X` when `W` is
symmetric. -/
theorem mstParentGraph_sum_weights {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (hW : ∀ u v, W u v = W v u)
    {c : ℕ} {X : V → Fin c} (hX : X ∈ mstFeasible V G c)
    [Fintype (mstParentGraph G W hX).edgeSet] :
    ∑ e ∈ (mstParentGraph G W hX).edgeFinset, Sym2.lift ⟨W, hW⟩ e = mstWeightObj G W c X := by
  let nonRoot := Finset.univ.filter (fun i : V ↦ 0 < (X i : ℕ))
  let φ : (i : V) → i ∈ nonRoot → Sym2 V :=
    fun i hi ↦ s(i, mstParent G W hX i (Finset.mem_filter.mp hi).2)
  have hmaps : ∀ (i : V) (hi : i ∈ nonRoot), φ i hi ∈ (mstParentGraph G W hX).edgeFinset := by
    intro i hi
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact Or.inl ⟨(Finset.mem_filter.mp hi).2, rfl⟩
  have hinj : ∀ (i₁ : V) (hi₁ : i₁ ∈ nonRoot) (i₂ : V) (hi₂ : i₂ ∈ nonRoot),
      φ i₁ hi₁ = φ i₂ hi₂ → i₁ = i₂ := fun i₁ hi₁ i₂ hi₂ h ↦ by
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    have hl1 := congrArg Fin.val (mstParent_spec G W hX i₁ h1).2.1
    have hl2 := congrArg Fin.val (mstParent_spec G W hX i₂ h2).2.1
    have hp1 := prevLayer_add_one (X i₁) h1
    have hp2 := prevLayer_add_one (X i₂) h2
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h12, h21⟩
    · exact h
    · have hx1 := congrArg Fin.val (congrArg X h12)
      have hx2 := congrArg Fin.val (congrArg X h21)
      omega
  have hsurj : ∀ e ∈ (mstParentGraph G W hX).edgeFinset,
      ∃ i : V, ∃ hi : i ∈ nonRoot, φ i hi = e := fun e he ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, rfl⟩
      · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩, Sym2.eq_swap⟩
  have hbij : ∑ i ∈ nonRoot, ∑ ℓ : Fin c, (if hℓ : 0 < (ℓ : ℕ) then (if X i = ℓ then (1 : ℝ)
      else 0) * neighborMinObj G W i (colorGroupIndicator (prevLayer ℓ hℓ) X) else 0) =
      ∑ e ∈ (mstParentGraph G W hX).edgeFinset, Sym2.lift ⟨W, hW⟩ e := by
    refine Finset.sum_bij φ hmaps hinj hsurj (fun i hi ↦ ?_)
    have hi0 := (Finset.mem_filter.mp hi).2
    have hsingle : ∀ ℓ : Fin c, (if hℓ : 0 < (ℓ : ℕ) then (if X i = ℓ then (1 : ℝ) else 0) *
        neighborMinObj G W i (colorGroupIndicator (prevLayer ℓ hℓ) X) else 0) =
        if ℓ = X i then neighborMinObj G W i (colorGroupIndicator (prevLayer (X i) hi0) X)
        else 0 := fun ℓ ↦ by
      by_cases hℓ : ℓ = X i
      · subst hℓ; simp [hi0]
      · simp [hℓ, eq_comm]
    simp_rw [hsingle]
    simp [φ, (mstParent_spec G W hX i hi0).2.2]
  rw [← hbij, mstWeightObj_eq_sum_neighborMin_of_mem G W c hX]
  refine Finset.sum_subset (Finset.subset_univ nonRoot) fun i _ hi ↦ ?_
  have hi0 : (X i : ℕ) = 0 := by
    simp only [nonRoot, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
    exact hi
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  split_ifs with hℓ hXi
  · exact absurd (hi0 ▸ congrArg Fin.val hXi) hℓ.ne
  · simp
  · rfl

/-- When `X ∈ mstFeasible V G c` designates a unique root node in layer `0`, `mstParentGraph G W hX`
is a spanning tree (`IsTree`) of `G` (Appendices E.4–E.5). -/
theorem mstParentGraph_isTree_of_unique_root {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) {c : ℕ}
    {X : V → Fin c} (hX : X ∈ mstFeasible V G c)
    (hroot : (Finset.univ.filter (fun i : V ↦ (X i : ℕ) = 0)).card = 1) :
    (mstParentGraph G W hX).IsTree := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (fun i : V ↦ (X i : ℕ) = 0)
  have hnot0 : Finset.univ.filter (fun i : V ↦ ¬ (X i : ℕ) = 0) =
      Finset.univ.filter (fun i : V ↦ 0 < (X i : ℕ)) := by
    ext i; simp [Nat.pos_iff_ne_zero]
  have hcard := mstParentGraph_edgeFinset_card G W hX
  rw [hnot0, ← hcard, hroot, Finset.card_univ] at hpart
  rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
  refine ⟨mstParentGraph_isAcyclic G W hX, ?_⟩
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  omega

/-- Probabilistic parent-weight objective $\tilde{f}_2(p) = \sum_{i \in V} \sum_{\ell = 1}^{c - 1}
p_{i \ell} \tilde{f}_{\mathrm{ms}}(\mathrm{ord}_i, \tilde{W}; i, \mathrm{update}(p_{\cdot,
\ell - 1}, i, 0))$ for MST condition (c2) of Appendix E.4. -/
noncomputable def mstWeightProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (ord : V → Fin (Fintype.card V) ≃ V) (c : ℕ) (p : V → Fin c → ℝ) : ℝ :=
  ∑ i : V, ∑ ℓ : Fin c,
    if hℓ : 0 < (ℓ : ℕ) then
      p i ℓ * minWrtSubsetProbObj (ord i) (mstEffectiveWeight G W) i
        (Function.update (fun v ↦ p v (prevLayer ℓ hℓ)) i 0)
    else 0

/-- Expectation identity $\mathbb{E}_{X \sim p}[\hat{f}_2(X)] = \tilde{f}_2(p)$ when
`ord i` orders `mstEffectiveWeight G W i` monotonically for every node `i`. -/
theorem mstWeightProbObj_eq_catExp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (ord : V → Fin (Fintype.card V) ≃ V)
    (hord : ∀ i : V, Monotone (fun j ↦ mstEffectiveWeight G W i (ord i j)))
    (c : ℕ) {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp (mstWeightObj G W c) p = mstWeightProbObj G W ord c p := by
  have hfun : mstWeightObj G W c = fun X : V → Fin c ↦ ∑ i : V,
      ∑ ℓ : Fin c, if hℓ : 0 < (ℓ : ℕ) then (if X i = ℓ then (1 : ℝ) else 0) *
        minWrtSubsetObj (mstEffectiveWeight G W) i (colorGroupIndicator (prevLayer ℓ hℓ) X)
      else 0 := rfl
  rw [hfun, catExp_finset_sum_mst, mstWeightProbObj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [catExp_finset_sum_mst]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs with hℓ
  · rw [catExp_ite_mul_colorGroupIndicator_of_ne i (prevLayer_ne ℓ hℓ)
        (minWrtSubsetObj (mstEffectiveWeight G W) i) hp,
      minWrtSubsetProbObj_eq_bernoulliExp (ord i) (mstEffectiveWeight G W) i (hord i)]
  · exact catExp_zero p

/-- Existence of monotone orderings `ord i : Fin (Fintype.card V) ≃ V` for `mstEffectiveWeight`. -/
lemma exists_mst_monotone_ordering {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) :
    ∃ ord : V → Fin (Fintype.card V) ≃ V,
      ∀ i : V, Monotone (fun j ↦ mstEffectiveWeight G W i (ord i j)) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨fun i ↦ (Tuple.sort (mstEffectiveWeight G W i ∘ e.symm)).trans e.symm, fun i ↦ ?_⟩
  exact Tuple.monotone_sort (mstEffectiveWeight G W i ∘ e.symm)

/-- Global differentiability of `mstWeightProbObj G W ord c`. -/
theorem differentiable_mstWeightProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (ord : V → Fin (Fintype.card V) ≃ V) (c : ℕ) :
    Differentiable ℝ (mstWeightProbObj G W ord c) := by
  have hcoord : ∀ (v : V) (r : Fin c), Differentiable ℝ (fun p : V → Fin c → ℝ ↦ p v r) :=
    fun v r ↦ differentiable_pi.mp (differentiable_pi.mp differentiable_id v) r
  have hupd : ∀ (i v : V) (r : Fin c),
      Differentiable ℝ (fun p : V → Fin c → ℝ ↦
        Function.update (fun u ↦ p u r) i 0 v) := fun i v r ↦ by
    by_cases hvi : v = i
    · subst hvi; simp [differentiable_const]
    · simpa [hvi] using hcoord v r
  refine differentiable_finset_sum_mst Finset.univ _ fun i _ ↦
    differentiable_finset_sum_mst Finset.univ _ fun ℓ _ ↦ ?_
  split_ifs with hℓ
  · refine (hcoord i ℓ).mul (differentiable_finset_sum_mst Finset.univ _ fun j _ ↦ ?_)
    exact ((differentiable_finset_prod_mst _ _ fun k _ ↦
      (differentiable_const (1 : ℝ)).sub (hupd i (ord i k) (prevLayer ℓ hℓ))).mul
      (hupd i (ord i j) (prevLayer ℓ hℓ))).mul_const _
  · exact differentiable_const 0

/-- Non-binary entry-wise concavity of `mstWeightProbObj G W ord c` when `ord` is monotone. -/
theorem isEntrywiseConcaveNonbin_mstWeightProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (ord : V → Fin (Fintype.card V) ≃ V)
    (hord : ∀ i : V, Monotone (fun j ↦ mstEffectiveWeight G W i (ord i j))) (c : ℕ) :
    IsEntrywiseConcaveNonbin (mstWeightProbObj G W ord c) :=
  isEntrywiseConcaveNonbin_of_eqOn_mst fun _ hp ↦ mstWeightProbObj_eq_catExp G W ord hord c hp

private lemma update_localDerNonbin_self {V : Type*} [DecidableEq V] {c : ℕ}
    (i : V) (x r : Fin c) (p : V → Fin c → ℝ) :
    Function.update (fun v ↦ localDerNonbin i x p v r) i 0 =
      Function.update (fun v ↦ p v r) i 0 := by
  ext v
  by_cases hvi : v = i
  · subst hvi; simp
  · simp [hvi, congr_fun (localDerNonbin_ne i x p hvi) r]

private lemma update_localDerNonbin_ne {V : Type*} [DecidableEq V] {c : ℕ}
    {i u : V} (hui : u ≠ i) (x r : Fin c) (p : V → Fin c → ℝ) :
    Function.update (fun v ↦ localDerNonbin i x p v r) u 0 =
      localDer i (decide (r = x)) (Function.update (fun v ↦ p v r) u 0) := by
  ext v
  by_cases hvu : v = u
  · subst hvu; simp [localDer_ne i _ _ hui]
  · by_cases hvi : v = i
    · subst hvi
      by_cases hrx : r = x
      · subst hrx; simp [hvu, localDer_self, localDerNonbin_self_self]
      · simp [hvu, hrx, localDer_self, localDerNonbin_self_ne v x p hrx]
    · simp [hvu, localDer_ne i _ _ hvi, congr_fun (localDerNonbin_ne i x p hvi) r]

/-- Exact incremental difference $\Delta \tilde{f}_2(i, x; p)$ for `mstWeightProbObj`, expressed
via `minWrtSubsetIncreOne_eq` (when `prevLayer ℓ hℓ = x`) and `minWrtSubsetIncreZero_eq_noDiv`
(when `prevLayer ℓ hℓ ≠ x`). -/
theorem mstWeightIncre_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (ord : V → Fin (Fintype.card V) ≃ V) {c : ℕ}
    (i : V) (x : Fin c) (p : V → Fin c → ℝ) :
    mstWeightProbObj G W ord c (localDerNonbin i x p) - mstWeightProbObj G W ord c p =
      ((if h : 0 < (x : ℕ) then minWrtSubsetProbObj (ord i) (mstEffectiveWeight G W) i
          (Function.update (fun v ↦ p v (prevLayer x h)) i 0) else 0) -
        ∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
          p i ℓ * minWrtSubsetProbObj (ord i) (mstEffectiveWeight G W) i
            (Function.update (fun v ↦ p v (prevLayer ℓ h)) i 0) else 0) +
      ∑ u ∈ Finset.univ.erase i, ∑ ℓ : Fin c,
        if h : 0 < (ℓ : ℕ) then
          let r := prevLayer ℓ h
          let q := Function.update (fun v ↦ p v r) u 0
          let j := (ord u).symm i
          p u ℓ *
            if r = x then
              (∑ j' ∈ Finset.univ.filter (j < ·),
                ((∏ k ∈ Finset.univ.filter (· < j'), (1 - q (ord u k))) * q (ord u j')) *
                  (mstEffectiveWeight G W u (ord u j) - mstEffectiveWeight G W u (ord u j'))) +
                (∏ k : Fin (Fintype.card V), (1 - q (ord u k))) *
                  mstEffectiveWeight G W u (ord u j)
            else
              - ((∏ k ∈ Finset.univ.filter (· < j), (1 - q (ord u k))) * q (ord u j) *
                  mstEffectiveWeight G W u (ord u j)) +
                q (ord u j) * ∑ j' ∈ Finset.univ.filter (j < ·),
                  (∏ k ∈ (Finset.univ.filter (· < j')).erase j, (1 - q (ord u k))) *
                    q (ord u j') * mstEffectiveWeight G W u (ord u j')
        else 0 := by
  let q := localDerNonbin i x p
  have hi_eq :
      (∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
          q i ℓ * minWrtSubsetProbObj (ord i) (mstEffectiveWeight G W) i
            (Function.update (fun v ↦ q v (prevLayer ℓ h)) i 0) else 0) -
        (∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
          p i ℓ * minWrtSubsetProbObj (ord i) (mstEffectiveWeight G W) i
            (Function.update (fun v ↦ p v (prevLayer ℓ h)) i 0) else 0) =
        (if h : 0 < (x : ℕ) then minWrtSubsetProbObj (ord i) (mstEffectiveWeight G W) i
            (Function.update (fun v ↦ p v (prevLayer x h)) i 0) else 0) -
          ∑ ℓ : Fin c, if h : 0 < (ℓ : ℕ) then
            p i ℓ * minWrtSubsetProbObj (ord i) (mstEffectiveWeight G W) i
              (Function.update (fun v ↦ p v (prevLayer ℓ h)) i 0) else 0 := by
    congr 1
    have hsingle : ∀ ℓ : Fin c,
        (if h : 0 < (ℓ : ℕ) then q i ℓ * minWrtSubsetProbObj (ord i) (mstEffectiveWeight G W) i
            (Function.update (fun v ↦ q v (prevLayer ℓ h)) i 0) else 0) =
          if ℓ = x then
            (if h : 0 < (x : ℕ) then minWrtSubsetProbObj (ord i) (mstEffectiveWeight G W) i
              (Function.update (fun v ↦ p v (prevLayer x h)) i 0) else 0)
          else 0 := fun ℓ ↦ by
      by_cases hℓx : ℓ = x
      · subst hℓx
        simp [q, localDerNonbin_self_self, update_localDerNonbin_self]
      · simp [q, localDerNonbin_self_ne i x p hℓx, hℓx]
    simp [hsingle]
  rw [mstWeightProbObj, mstWeightProbObj, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hi_eq]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hui : u ≠ i := Finset.ne_of_mem_erase hu
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs with hℓ
  · rw [congr_fun (localDerNonbin_ne i x p hui) ℓ, ← mul_sub,
      update_localDerNonbin_ne hui x (prevLayer ℓ hℓ) p]
    congr 1
    by_cases hrx : prevLayer ℓ hℓ = x
    · simp only [hrx, ↓reduceIte, decide_true]
      have h1 := minWrtSubsetIncreOne_eq (ord u) (mstEffectiveWeight G W) u ((ord u).symm i)
        (Function.update (fun v ↦ p v x) u 0)
      simpa using h1
    · simp only [hrx, ↓reduceIte, decide_false]
      have h0 := minWrtSubsetIncreZero_eq_noDiv (ord u) (mstEffectiveWeight G W) u ((ord u).symm i)
        (Function.update (fun v ↦ p v (prevLayer ℓ hℓ)) u 0)
      simpa using h0
  · simp

/-- Combined MST probabilistic objective
$\tilde{f}_{\mathrm{MST}}(p) = \tilde{f}_2(p) + \beta \tilde{f}_1(p)$ from Appendix E.4. -/
noncomputable def mstProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (ord : V → Fin (Fintype.card V) ≃ V) (c : ℕ) (β : ℝ) (p : V → Fin c → ℝ) : ℝ :=
  mstWeightProbObj G W ord c p + β * mstLayerProbObj G c p

/-- Global differentiability of `mstProbObj G W ord c β`. -/
theorem differentiable_mstProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (ord : V → Fin (Fintype.card V) ≃ V) (c : ℕ) (β : ℝ) :
    Differentiable ℝ (mstProbObj G W ord c β) :=
  (differentiable_mstWeightProbObj G W ord c).add
    ((differentiable_mstLayerProbObj G c).const_mul β)

/-- Non-binary entry-wise concavity of `mstProbObj G W ord c β` for `0 ≤ β`. -/
theorem isEntrywiseConcaveNonbin_mstProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (ord : V → Fin (Fintype.card V) ≃ V)
    (hord : ∀ i : V, Monotone (fun j ↦ mstEffectiveWeight G W i (ord i j)))
    (c : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IsEntrywiseConcaveNonbin (mstProbObj G W ord c β) :=
  (isEntrywiseConcaveNonbin_mstWeightProbObj G W ord hord c).add
    ((isEntrywiseConcaveNonbin_mstLayerProbObj G c).smul_nonneg hβ)

/-- Penalized expectation upper bound for `mstProbObj` over row-stochastic matrices `p`. -/
theorem mstProbObj_ge_expected_penalized {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (ord : V → Fin (Fintype.card V) ≃ V)
    (hord : ∀ i : V, Monotone (fun j ↦ mstEffectiveWeight G W i (ord i j)))
    (c : ℕ) {β : ℝ} (hβ : 0 ≤ β) {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp (mstWeightObj G W c) p +
        β * catEventProb (fun X : V → Fin c ↦ X ∉ mstFeasible V G c) p ≤
      mstProbObj G W ord c β p := by
  have heq : mstProbObj G W ord c β p =
      penalizedProbObjNonbin (mstWeightObj G W c) (mstLayerViolationCount G c) β p := by
    rw [mstProbObj, penalizedProbObjNonbin_def, mstWeightProbObj_eq_catExp G W ord hord c hp,
      mstLayerProbObj_eq_catExp G c hp]
  rw [heq]
  refine penalizedProbObjNonbin_ge_expected_penalized hβ (fun _ ↦ le_rfl) (fun X ↦ ?_) hp
  by_cases hX : X ∈ mstFeasible V G c
  · rw [ite_eq_right (fun h ↦ False.elim (h hX))]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun ℓ _ ↦ by
      split_ifs <;> simp [coverViolation_nonneg_mst]
  · rw [ite_eq_left hX]
    exact one_le_mstLayerViolationCount_of_notMem G c hX

/-- Minimizer preservation for `mstProbObj` over row-stochastic matrices when edge weights are
nonnegative, `(mstFeasible V G c).Nonempty`, and `β > max_{X ∈ C} f_2(X)`. -/
theorem mstProbObj_min_eq_feasible_min {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : V → V → ℝ}
    (hW : ∀ u v, G.Adj u v → 0 ≤ W u v)
    (ord : V → Fin (Fintype.card V) ≃ V)
    (hord : ∀ i : V, Monotone (fun j ↦ mstEffectiveWeight G W i (ord i j)))
    (c : ℕ) (hfeas : (mstFeasible V G c).Nonempty)
    {β : ℝ} (hβ : ∀ X ∈ mstFeasible V G c, mstWeightObj G W c X < β) :
    IsLeast
        (mstProbObj G W ord c β '' {p | isRowStochastic p})
        (sInf (mstWeightObj G W c '' mstFeasible V G c)) ∧
      ∀ p : V → Fin c → ℝ,
        (IsDiscreteProbNonbin p ∧
          mstProbObj G W ord c β p = sInf (mstWeightObj G W c '' mstFeasible V G c)) ↔
          ∃ X ∈ mstFeasible V G c,
            mstWeightObj G W c X = sInf (mstWeightObj G W c '' mstFeasible V G c) ∧
            p = fun i r ↦ if r = X i then 1 else 0 := by
  let instN : Nonempty (V → Fin c) := ⟨hfeas.some⟩
  have hobj : ∀ p : V → Fin c → ℝ, isRowStochastic p →
      penalizedProbObjNonbin (mstWeightObj G W c) (mstLayerViolationCount G c) β p =
        mstProbObj G W ord c β p := fun p hp ↦ by
    rw [penalizedProbObjNonbin_def, mstProbObj, mstWeightProbObj_eq_catExp G W ord hord c hp,
      mstLayerProbObj_eq_catExp G c hp]
  have himg :
      (mstProbObj G W ord c β '' {p | isRowStochastic p}) =
        (penalizedProbObjNonbin (mstWeightObj G W c) (mstLayerViolationCount G c) β ''
          {p | isRowStochastic p}) :=
    Set.image_congr fun p hp ↦ (hobj p hp).symm
  have hmain := @penalizedProbObjNonbin_min_eq_feasible_min_of_eqOn V _ _ c instN
    (mstWeightObj G W c) (mstWeightObj G W c) (mstLayerViolationCount G c) (mstFeasible V G c)
    (instDecidablePredMemMstFeasible V G c) β (mstWeightObj_nonneg G hW c) hfeas
    (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) (mstLayerViolationCount_tightUB G c hfeas) hβ
  rw [← himg] at hmain
  refine ⟨hmain.1, fun p ↦ ?_⟩
  rw [← hmain.2 p]
  exact and_congr_right fun hp_disc ↦ by rw [hobj p hp_disc.isRowStochastic]

/-- Finite termination of non-binary greedy derandomization for `mstProbObj`. -/
theorem exists_greedyDerNonbin_mst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (ord : V → Fin (Fintype.card V) ≃ V)
    (hord : ∀ i : V, Monotone (fun j ↦ mstEffectiveWeight G W i (ord i j)))
    (c : ℕ) {β : ℝ} (hβ : 0 ≤ β) (p₀ : V → Fin c → ℝ) (hp₀ : isRowStochastic p₀) :
    ∃ p_final : V → Fin c → ℝ,
      Relation.ReflTransGen (GreedyDerStepNonbin (mstProbObj G W ord c β)) p₀ p_final ∧
        IsDiscreteProbNonbin p_final ∧
        mstProbObj G W ord c β p_final ≤ mstProbObj G W ord c β p₀ ∧
        IsGreedyLocalMinNonbin (mstProbObj G W ord c β) p_final :=
  exists_greedyDerNonbin_reach_discrete_localMin (mstProbObj G W ord c β)
    (isEntrywiseConcaveNonbin_mstProbObj G W ord hord c hβ) p₀ hp₀

/-- Overall incremental difference $\Delta \tilde{f}_{\mathrm{MST}}(i, x; p) =
\Delta \tilde{f}_2(i, x; p) + \beta \Delta \tilde{f}_1(i, x; p)$ for `mstProbObj`. -/
theorem mstProbObjIncre_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (ord : V → Fin (Fintype.card V) ≃ V) {c : ℕ} (β : ℝ)
    (i : V) (x : Fin c) (p : V → Fin c → ℝ) :
    mstProbObj G W ord c β (localDerNonbin i x p) - mstProbObj G W ord c β p =
      (mstWeightProbObj G W ord c (localDerNonbin i x p) - mstWeightProbObj G W ord c p) +
        β * (mstLayerProbObj G c (localDerNonbin i x p) - mstLayerProbObj G c p) := by
  rw [mstProbObj, mstProbObj]; ring

/-- Counterexample refuting the unprojected formula $\sum_{i \in V} \sum_{\ell = 1}^{c - 1}
p_{i \ell} \tilde{f}_{\mathrm{ms}}(\mathrm{ord}_i, W; i, p_{\cdot, \ell - 1})$ in Appendix E.4
of `A04prblm.tex`: on $K_2$ with $c = 2$ layers, unit edge weights $W(0, 1) = W(1, 0) = 1$,
zero diagonal $W(0, 0) = W(1, 1) = 0$, and $p \equiv 1 / 2$, the unprojected formula gives `1/4`
because it includes self-choice $W(i, i) = 0$, whereas $\mathbb{E}_{X \sim p}[\hat{f}_2(X)] = 1/2$.
-/
theorem mst_literal_f2_counterexample :
    ∃ (ord : Fin 2 → Fin 2 ≃ Fin 2) (W : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → Fin 2 → ℝ),
      (∀ i, Monotone (fun j ↦ W i (ord i j))) ∧
      isRowStochastic p ∧
      catExp (mstWeightObj (⊤ : SimpleGraph (Fin 2)) W 2) p = 1 / 2 ∧
      (∑ i : Fin 2, ∑ ℓ : Fin 2, if hℓ : 0 < (ℓ : ℕ) then
        p i ℓ * minWrtSubsetProbObj (ord i) W i (fun v ↦ p v (prevLayer ℓ hℓ)) else 0) = 1 / 4 := by
  let W : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = v then 0 else 1
  let ord : Fin 2 → Fin 2 ≃ Fin 2 := fun i ↦ Equiv.swap 0 i
  let ordEff : Fin 2 → Fin 2 ≃ Fin 2 := fun i ↦ Equiv.swap 1 i
  let p : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hordW : ∀ i : Fin 2, Monotone (fun j ↦ W i (ord i j)) := by
    intro i a b hab
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [W, ord] at hab ⊢
  have hp : isRowStochastic p := by
    refine ⟨fun i r ↦ ?_, fun i ↦ ?_⟩ <;> simp [p]
    norm_num
  have hordEff : ∀ i : Fin 2, Monotone
      (fun j ↦ mstEffectiveWeight (⊤ : SimpleGraph (Fin 2)) W i (ordEff i j)) := by
    intro i a b hab
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [mstEffectiveWeight, W, ordEff, Fin.sum_univ_two] at hab ⊢
  have hcard1 : (Finset.univ.filter (fun x : Fin 2 ↦ x = 0)).card = 1 := by decide
  have hexp : catExp (mstWeightObj (⊤ : SimpleGraph (Fin 2)) W 2) p = 1 / 2 := by
    rw [mstWeightProbObj_eq_catExp (⊤ : SimpleGraph (Fin 2)) W ordEff hordEff 2 hp]
    dsimp only [mstWeightProbObj]
    change (∑ i : Fin 2, ∑ ℓ : Fin 2, if hℓ : 0 < (ℓ : ℕ) then
      p i ℓ * minWrtSubsetProbObj (ordEff i) (mstEffectiveWeight (⊤ : SimpleGraph (Fin 2)) W) i
        (Function.update (fun v ↦ p v (prevLayer ℓ hℓ)) i 0) else 0) = 1 / 2
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
      Fin.val_one, Nat.zero_lt_succ]
    have h00 : ordEff 0 0 = 1 := by decide
    have h01 : ordEff 0 1 = 0 := by decide
    have h10 : ordEff 1 0 = 0 := by decide
    have h11 : ordEff 1 1 = 1 := by decide
    rw [minWrtSubsetProbObj_def, minWrtSubsetProbObj_def]
    simp [mstEffectiveWeight, prevLayer, W, p, Fin.sum_univ_two, h00, h01, h10, h11]
    norm_num
  have hlit : (∑ i : Fin 2, ∑ ℓ : Fin 2, if hℓ : 0 < (ℓ : ℕ) then
      p i ℓ * minWrtSubsetProbObj (ord i) W i (fun v ↦ p v (prevLayer ℓ hℓ)) else 0) = 1 / 4 := by
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
      Fin.val_one, Nat.zero_lt_succ]
    simp [minWrtSubsetProbObj_def, prevLayer, W, ord, p, Fin.sum_univ_two, hcard1]
    norm_num
  exact ⟨ord, W, p, hordW, hp, hexp, hlit⟩

/-- Non-degenerate 3-node triangle witness for MST (`G = K₃`, `c = 2` layers, edge weights
`W(0, 1) = 1`, `W(1, 2) = 2`, `W(0, 2) = 5`, `β = 10`), verifying joint satisfiability of
`mstProbObj_min_eq_feasible_min`, acyclicity `mstParentGraph_isAcyclic`, and unique-root spanning
tree `mstParentGraph_isTree_of_unique_root`. -/
theorem mst_nondegenerate_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj)
      (W : Fin 3 → Fin 3 → ℝ) (ord : Fin 3 → Fin 3 ≃ Fin 3),
      (∀ u v, G.Adj u v → 0 ≤ W u v) ∧
      (∀ i, Monotone (fun j ↦ mstEffectiveWeight G W i (ord i j))) ∧
      (mstFeasible (Fin 3) G 2).Nonempty ∧
      (∀ X ∈ mstFeasible (Fin 3) G 2, mstWeightObj G W 2 X < 10) ∧
      IsLeast
        (mstProbObj G W ord 2 10 '' {p | isRowStochastic p})
        (sInf (mstWeightObj G W 2 '' mstFeasible (Fin 3) G 2)) ∧
      ∃ (X₀ : Fin 3 → Fin 2) (hX₀ : X₀ ∈ mstFeasible (Fin 3) G 2),
        (mstParentGraph G W hX₀).IsTree := by
  let W : Fin 3 → Fin 3 → ℝ := fun u v ↦
    if u = v then 0
    else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1
    else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 2
    else 5
  have hW : ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v → 0 ≤ W u v := by
    intro u v _
    fin_cases u <;> fin_cases v <;> simp [W]
  obtain ⟨ord, hord⟩ := exists_mst_monotone_ordering (⊤ : SimpleGraph (Fin 3)) W
  let X₀ : Fin 3 → Fin 2 := fun v ↦ if v = 1 then 0 else 1
  have hX₀ : X₀ ∈ mstFeasible (Fin 3) (⊤ : SimpleGraph (Fin 3)) 2 := by
    intro i
    fin_cases i
    · exact Or.inr ⟨1, by decide, by simp [X₀]⟩
    · exact Or.inl (by simp [X₀])
    · exact Or.inr ⟨1, by decide, by simp [X₀]⟩
  have hbound : ∀ X ∈ mstFeasible (Fin 3) (⊤ : SimpleGraph (Fin 3)) 2,
      mstWeightObj (⊤ : SimpleGraph (Fin 3)) W 2 X < 10 := by
    intro X hX
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin 3, (X u₀ : ℕ) = 0 := by
      rcases hX 0 with h0 | ⟨u, _, hu⟩
      · exact ⟨0, h0⟩
      · exact ⟨u, by omega⟩
    rw [mstWeightObj_eq_sum_neighborMin_of_mem (⊤ : SimpleGraph (Fin 3)) W 2 hX]
    have hterm : ∀ i : Fin 3, (∑ ℓ : Fin 2, if hℓ : 0 < (ℓ : ℕ) then
        (if X i = ℓ then (1 : ℝ) else 0) * neighborMinObj (⊤ : SimpleGraph (Fin 3)) W i
          (colorGroupIndicator (prevLayer ℓ hℓ) X) else 0) ≤ W i u₀ := by
      intro i
      have hWnn : 0 ≤ W i u₀ := by
        fin_cases i <;> fin_cases u₀ <;> simp [W]
      by_cases hXi0 : (X i : ℕ) = 0
      · have hzero : ∀ ℓ : Fin 2, (if hℓ : 0 < (ℓ : ℕ) then (if X i = ℓ then (1 : ℝ) else 0) *
            neighborMinObj (⊤ : SimpleGraph (Fin 3)) W i
              (colorGroupIndicator (prevLayer ℓ hℓ) X) else 0) = 0 := fun ℓ ↦ by
          split_ifs with hℓ hXi
          · exact absurd (hXi0 ▸ congrArg Fin.val hXi) hℓ.ne
          · simp
          · rfl
        rw [Finset.sum_eq_zero fun ℓ _ ↦ hzero ℓ]
        exact hWnn
      · have hX1 : X i = 1 := Fin.ext (by omega)
        have hiu₀ : i ≠ u₀ := fun h ↦ hXi0 (h ▸ hu₀)
        have hadj : (⊤ : SimpleGraph (Fin 3)).Adj i u₀ := hiu₀
        have hℓ : (0 : ℕ) < (1 : Fin 2) := Nat.zero_lt_succ 0
        have hu₀_mem : u₀ ∈ chosenSet (colorGroupIndicator (prevLayer (1 : Fin 2) hℓ) X) ∩
            (⊤ : SimpleGraph (Fin 3)).neighborFinset i :=
          Finset.mem_inter.mpr ⟨mem_chosenSet_colorGroupIndicator.mpr
            (Fin.ext (by simp [prevLayer, hu₀])),
            (SimpleGraph.mem_neighborFinset _ i u₀).mpr hadj⟩
        have hS : (chosenSet (colorGroupIndicator (prevLayer (1 : Fin 2) hℓ) X) ∩
            (⊤ : SimpleGraph (Fin 3)).neighborFinset i).Nonempty := ⟨u₀, hu₀_mem⟩
        have hmin_le : neighborMinObj (⊤ : SimpleGraph (Fin 3)) W i
            (colorGroupIndicator (prevLayer (1 : Fin 2) hℓ) X) ≤ W i u₀ := by
          rw [neighborMinObj, dite_eq_left hS]
          exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u₀, hu₀_mem, rfl⟩)
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Fin.val_one, Nat.zero_lt_succ,
          hX1, ↓reduceIte, zero_add, one_mul]
        exact hmin_le
    calc
      ∑ i : Fin 3, ∑ ℓ : Fin 2, (if hℓ : 0 < (ℓ : ℕ) then
          (if X i = ℓ then (1 : ℝ) else 0) * neighborMinObj (⊤ : SimpleGraph (Fin 3)) W i
            (colorGroupIndicator (prevLayer ℓ hℓ) X) else 0)
        ≤ ∑ i : Fin 3, W i u₀ := Finset.sum_le_sum fun i _ ↦ hterm i
      _ < 10 := by
        fin_cases u₀ <;> simp [Fin.sum_univ_three, W] <;> norm_num
  have hroot : (Finset.univ.filter (fun i : Fin 3 ↦ (X₀ i : ℕ) = 0)).card = 1 := by
    have hf : Finset.univ.filter (fun i : Fin 3 ↦ (X₀ i : ℕ) = 0) = {1} := by
      ext i; fin_cases i <;> simp [X₀]
    rw [hf, Finset.card_singleton]
  exact ⟨⊤, inferInstance, W, ord, hW, hord, ⟨X₀, hX₀⟩, hbound,
    (mstProbObj_min_eq_feasible_min (⊤ : SimpleGraph (Fin 3)) hW ord hord 2
      ⟨X₀, hX₀⟩ hbound).1,
    X₀, hX₀, mstParentGraph_isTree_of_unique_root (⊤ : SimpleGraph (Fin 3)) W hX₀ hroot⟩

end MinimumSpanningTree

end Papers.arxiv_2405_08424
