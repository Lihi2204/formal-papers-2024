module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fanchen Bu, Hyeonsoo Jo, Soo Yong Lee, Sungsoo Ahn, and Kijung Shin, "Tackling Prevalent
Conditions in Unsupervised Combinatorial Optimization: Cardinality, Minimum, Covering, and More",
arXiv:2405.08424 (v1), https://arxiv.org/abs/2405.08424. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2405_08424.Conditions
public import Papers.arxiv_2405_08424.Pipeline
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Applications to Clique Cover, Cycles, TSP, and Re-Scaling (Appendices E.3, E.5, B.3)

Formalization of Appendices E.3, E.5 (cycles/TSP), and B.3 of `arXiv:2405.08424v1`:

1. **Categorical-to-Bernoulli slice bridge**: `colorGroupIndicator`, expectation projection
   `catExp_comp_colorGroupIndicator`, conditioned projection
   `catExp_ite_mul_colorGroupIndicator_of_ne`, and complement-clique equivalence
   `isIndepSet_iff_isClique_compl`.
2. **Clique Cover (Appendix E.3)**: `IsCliqueCover`, `cliqueCoverFeasible`, pure violation count
   `cliqueCoverViolationObj` (`cliqueCoverViolationObj_tightUB`), literal nonempty-penalty
   objective `cliqueCoverObj` and `cliqueCoverProbObj`, complete-graph covering reductions
   `prod_one_sub_eq_completeGraph_coverProbObj` and
   `prod_one_sub_eq_option_completeGraph_coverProbObj`, repaired objective
   `cliqueCoverPureProbObj`, expectation identities, differentiability, non-binary entry-wise
   concavity, minimizer preservation `cliqueCoverPureProbObj_min_eq_feasible_min`, greedy
   derandomization `exists_greedyDerNonbin_cliqueCover`, incremental differences
   `cliqueCoverIncre_eq` and `cliqueCoverPureIncre_eq`, counterexamples
   `not_isTightUB_cliqueCoverObj_of_nonempty` and
   `cliqueCover_literal_nonempty_minimizer_counterexample`, and 3-node witness
   `cliqueCover_nondegenerate_witness`.
3. **Cycles, TSP & Re-Scaling Counterexample (Appendices E.5 & B.3)**: `tspPositionFeasible`,
   `mem_tspPositionFeasible_iff_fiber_card`, `tspPositionObj` (`tspPositionObj_tightUB`),
   `tspPositionProbObj` (`tspPositionProbObj_eq_catExp`, `differentiable_tspPositionProbObj`,
   `isEntrywiseConcaveNonbin_tspPositionProbObj`, `tspPositionProbObj_min_eq_feasible_min`,
   `exists_greedyDerNonbin_tspPosition`, `tspPositionIncre_eq`), 3-node witness
   `tspPosition_nondegenerate_witness`, and iterative re-scaling probability counterexample
   `cardNN_rescale_counterexample`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2405_08424`:

- `colorGroupIndicator`, `catExp_comp_colorGroupIndicator`,
  `catExp_ite_mul_colorGroupIndicator_of_ne`, `isIndepSet_iff_isClique_compl`.
- `IsCliqueCover`, `cliqueCoverFeasible`, `cliqueCoverViolationObj`,
  `cliqueCoverViolationObj_tightUB`, `cliqueCoverObj`, `cliqueCoverProbObj`,
  `cliqueCoverPureProbObj`, `cliqueCoverProbObj_eq_catExp`,
  `cliqueCoverPureProbObj_min_eq_feasible_min`, `cliqueCoverIncre_eq`, `cliqueCoverPureIncre_eq`,
  `not_isTightUB_cliqueCoverObj_of_nonempty`,
  `cliqueCover_literal_nonempty_minimizer_counterexample`, `cliqueCover_nondegenerate_witness`.
- `tspPositionFeasible`, `tspPositionObj`, `tspPositionProbObj`,
  `tspPositionProbObj_min_eq_feasible_min`, `exists_greedyDerNonbin_tspPosition`,
  `tspPositionIncre_eq`, `cardNN_rescale_counterexample`, `tspPosition_nondegenerate_witness`.

## Source correspondence

Compiled LaTeX source `arXiv:2405.08424v1`:

- `040anlys.tex` (§4.4 footnote) and `050probl.tex` (§5.3 footnote): independent sets as cliques
  in the complement graph.
- `A04prblm.tex`: Appendices E.3 and
  E.5.
- `A02bkgrd.tex`: Appendix B.3 re-scaling footnote and TSP
  position formulation.
-/

@[expose] public section

namespace Papers.arxiv_2405_08424

/-! ### Categorical-to-Bernoulli Slice Bridge -/

section SliceBridge

private lemma differentiable_finset_sum_cc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private lemma differentiable_finset_prod_cc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private lemma catExp_finset_sum_cc {V ι : Type*} [Fintype V] {c : ℕ}
    (s : Finset ι) (g : ι → (V → Fin c) → ℝ) (p : V → Fin c → ℝ) :
    catExp (fun X ↦ ∑ i ∈ s, g i X) p = ∑ i ∈ s, catExp (g i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp [catExp_def]
  | insert a s ha ih =>
    have hfn : (fun X ↦ ∑ i ∈ insert a s, g i X) = g a + fun X ↦ ∑ i ∈ s, g i X := by
      ext X; simp [Finset.sum_insert ha]
    rw [hfn, catExp_add, ih, Finset.sum_insert ha]

/-- Binary indicator `v ↦ decide (X v = r)` of nodes assigned category `r : Fin c` under `X`. -/
def colorGroupIndicator {V : Type*} {c : ℕ} (r : Fin c) (X : V → Fin c) (v : V) : Bool :=
  decide (X v = r)

/-- Evaluation rule for `colorGroupIndicator`. -/
@[simp, grind =]
lemma colorGroupIndicator_apply {V : Type*} {c : ℕ} (r : Fin c) (X : V → Fin c) (v : V) :
    colorGroupIndicator r X v = decide (X v = r) := rfl

/-- Membership characterization in `chosenSet (colorGroupIndicator r X)`. -/
@[grind =]
lemma mem_chosenSet_colorGroupIndicator {V : Type*} [Fintype V] {c : ℕ}
    {r : Fin c} {X : V → Fin c} {v : V} :
    v ∈ chosenSet (colorGroupIndicator r X) ↔ X v = r := by
  simp [mem_chosenSet_iff]

/-- Equivalence between independent set in `G` and clique in the complement graph `Gᶜ`
(formalizing the remark in Sections 4.4 and 5.3 of `arXiv:2405.08424v1`). -/
lemma isIndepSet_iff_isClique_compl {V : Type*} (G : SimpleGraph V) (S : Set V) :
    G.IsIndepSet S ↔ Gᶜ.IsClique S := by
  rw [SimpleGraph.isIndepSet_iff, SimpleGraph.isClique_iff]
  exact ⟨fun h _ hu _ hv hne ↦ ⟨hne, h hu hv hne⟩,
    fun h _ hu _ hv hne ↦ (h hu hv hne).2⟩

/-- Categorical expectation of `g (colorGroupIndicator r X)` equals the Bernoulli expectation of `g`
under the column marginal `v ↦ p v r` when `p` is row-stochastic. -/
theorem catExp_comp_colorGroupIndicator {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    (g : (V → Bool) → ℝ) (r : Fin c) {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp (fun X ↦ g (colorGroupIndicator r X)) p = bernoulliExp g (fun v ↦ p v r) := by
  rw [catExp_eq_sum, bernoulliExp_def]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := colorGroupIndicator r) (t := (Finset.univ : Finset (V → Bool)))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hfactor :
      (∑ X ∈ Finset.univ.filter (fun X : V → Fin c ↦ colorGroupIndicator r X = B),
          catProb p X * g (colorGroupIndicator r X)) =
        (∑ X ∈ Finset.univ.filter (fun X : V → Fin c ↦ colorGroupIndicator r X = B),
          catProb p X) * g B := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    rw [(Finset.mem_filter.mp hX).2]
  rw [hfactor]
  congr 1
  let fiber : V → Finset (Fin c) := fun v ↦
    Finset.univ.filter (fun x : Fin c ↦ decide (x = r) = B v)
  have hpi :
      Finset.univ.filter (fun X : V → Fin c ↦ colorGroupIndicator r X = B) =
        Fintype.piFinset fiber := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, fiber,
      funext_iff, colorGroupIndicator_apply]
  rw [hpi, bernoulliProb_eq_prod]
  have hprod_sum :
      (∑ X ∈ Fintype.piFinset fiber, catProb p X) =
        ∏ v : V, ∑ x ∈ fiber v, p v x := by
    simp_rw [catProb_def]
    exact (Finset.prod_univ_sum (t := fiber) (f := fun v x ↦ p v x)).symm
  rw [hprod_sum]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hBv : B v = true
  · have hfib_eq : fiber v = {r} := by
      ext x; simp [fiber, hBv]
    rw [hfib_eq, Finset.sum_singleton]
    simp [hBv]
  · have hBv' : B v = false := Bool.eq_false_of_not_eq_true hBv
    have hfib_eq : fiber v = (Finset.univ : Finset (Fin c)).erase r := by
      ext x; simp [fiber, hBv', Finset.mem_erase]
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin c)) (p v) (Finset.mem_univ r)
    rw [hfib_eq]
    simp [hBv']
    linarith [hp.2 v]

/-- Conditioning on `X i = ℓ` replaces `p` with `localDerNonbin i ℓ p` scaled by `p i ℓ`. -/
lemma catExp_ite_mul {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    (i : V) (ℓ : Fin c) (h : (V → Fin c) → ℝ) (p : V → Fin c → ℝ) :
    catExp (fun X ↦ (if X i = ℓ then (1 : ℝ) else 0) * h X) p =
      p i ℓ * catExp h (localDerNonbin i ℓ p) := by
  rw [catExp_eq_sum, catExp_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [catProb_def, catProb_def,
    ← Finset.mul_prod_erase Finset.univ (fun v ↦ p v (X v)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun v ↦ localDerNonbin i ℓ p v (X v)) (Finset.mem_univ i)]
  have hrest :
      (∏ v ∈ Finset.univ.erase i, localDerNonbin i ℓ p v (X v)) =
        ∏ v ∈ Finset.univ.erase i, p v (X v) :=
    Finset.prod_congr rfl fun v hv ↦
      congr_fun (localDerNonbin_ne i ℓ p (Finset.ne_of_mem_erase hv)) (X v)
  rw [hrest]
  by_cases hXi : X i = ℓ
  · subst hXi
    rw [ite_eq_left rfl, localDerNonbin_self_self]
    ring
  · rw [ite_eq_right hXi, localDerNonbin_self_ne i ℓ p hXi]
    ring

/-- Conditioned slice projection: for `r ≠ ℓ` and row-stochastic `p`, conditioning `X i = ℓ`
projects `colorGroupIndicator r X` to `bernoulliExp g` with coordinate `i` of column `r` zeroed. -/
theorem catExp_ite_mul_colorGroupIndicator_of_ne {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    (i : V) {r ℓ : Fin c} (hrl : r ≠ ℓ) (g : (V → Bool) → ℝ)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp (fun X ↦ (if X i = ℓ then (1 : ℝ) else 0) * g (colorGroupIndicator r X)) p =
      p i ℓ * bernoulliExp g (Function.update (fun v ↦ p v r) i 0) := by
  rw [catExp_ite_mul i ℓ (fun X ↦ g (colorGroupIndicator r X)) p,
    catExp_comp_colorGroupIndicator g r (hp.localDerNonbin i ℓ)]
  have hcol :
      (fun v ↦ localDerNonbin i ℓ p v r) = Function.update (fun v ↦ p v r) i 0 := by
    ext v
    by_cases hvi : v = i
    · subst hvi
      simp [localDerNonbin_self_ne v ℓ p hrl]
    · simp [localDerNonbin_ne i ℓ p hvi, hvi]
  rw [hcol]

end SliceBridge

/-! ### Appendix E.3: Clique Cover -/

section CliqueCover

/-- A $c$-partition $X : V \to \mathrm{Fin}\,c$ is a valid clique cover of $G$ if every color class
$\{v \in V \mid X_v = r\}$ forms a clique in $G$. -/
def IsCliqueCover {V : Type*} (G : SimpleGraph V) {c : ℕ} (X : V → Fin c) : Prop :=
  ∀ r : Fin c, G.IsClique {v : V | X v = r}

/-- Feasible set of valid $c$-clique covers of $G$. -/
def cliqueCoverFeasible (V : Type*) (G : SimpleGraph V) (c : ℕ) : Set (V → Fin c) :=
  {X | IsCliqueCover G X}

/-- Definitional unfolding of `cliqueCoverFeasible`. -/
lemma cliqueCoverFeasible_def (V : Type*) (G : SimpleGraph V) (c : ℕ) :
    cliqueCoverFeasible V G c = {X | IsCliqueCover G X} := rfl

/-- Membership in `cliqueCoverFeasible V G c` holds iff `IsCliqueCover G X`. -/
@[simp, grind =]
lemma mem_cliqueCoverFeasible_iff {V : Type*} {G : SimpleGraph V} {c : ℕ} {X : V → Fin c} :
    X ∈ cliqueCoverFeasible V G c ↔ IsCliqueCover G X :=
  Iff.rfl

/-- Classical decidable membership instance for `cliqueCoverFeasible`. -/
noncomputable instance instDecidablePredMemCliqueCoverFeasible
    (V : Type*) (G : SimpleGraph V) (c : ℕ) :
    DecidablePred (· ∈ cliqueCoverFeasible V G c) :=
  Classical.decPred _

/-- Whenever `Fintype.card V ≤ c`, assigning distinct nodes to distinct singletons yields a
valid clique cover of `G`. -/
lemma cliqueCoverFeasible_nonempty_of_card_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {c : ℕ} (hc : Fintype.card V ≤ c) :
    (cliqueCoverFeasible V G c).Nonempty := by
  let e := Fintype.equivFin V
  refine ⟨fun v ↦ Fin.castLE hc (e v), fun r u hu v hv huv ↦ ?_⟩
  have h1 : Fin.castLE hc (e u) = Fin.castLE hc (e v) := hu.trans hv.symm
  exact absurd (e.injective (Fin.ext (by simpa [Fin.ext_iff] using h1))) huv

/-- Pure pairwise violation penalty $\hat{f}_{\mathrm{CC}}^{\mathrm{pure}}(X) =
\sum_{r=0}^{c-1} \hat{f}_{\mathrm{cq}}(X_{\cdot, r})$ for $c$-clique cover. -/
def cliqueCoverViolationObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (X : V → Fin c) : ℝ :=
  ∑ r : Fin c, (cliqueViolationCount G (colorGroupIndicator r X) : ℝ)

/-- Definitional unfolding of `cliqueCoverViolationObj`. -/
lemma cliqueCoverViolationObj_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (X : V → Fin c) :
    cliqueCoverViolationObj G c X =
      ∑ r : Fin c, (cliqueViolationCount G (colorGroupIndicator r X) : ℝ) := rfl

private lemma chosenSet_colorGroupIndicator_eq_setOf {V : Type*} [Fintype V] {c : ℕ}
    (r : Fin c) (X : V → Fin c) :
    (chosenSet (colorGroupIndicator r X) : Set V) = {v : V | X v = r} := by
  ext v; simp

private lemma one_le_cliqueCoverViolationObj_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) {X : V → Fin c}
    (hX : X ∉ cliqueCoverFeasible V G c) :
    1 ≤ cliqueCoverViolationObj G c X := by
  rw [mem_cliqueCoverFeasible_iff, IsCliqueCover] at hX
  push Not at hX
  obtain ⟨r, hr⟩ := hX
  rw [← chosenSet_colorGroupIndicator_eq_setOf r X] at hr
  have hC : ({Y : V → Bool | G.IsClique (chosenSet Y : Set V)}).Nonempty :=
    ⟨fun _ ↦ false, fun _ ha ↦
      absurd (mem_chosenSet_iff.mp (Finset.mem_coe.mp ha)) Bool.false_ne_true⟩
  have hr_ub : (1 : ℝ) ≤ cliqueViolationCount G (colorGroupIndicator r X) :=
    (isTightUB_indicator_iff hC (fun Y ↦ (cliqueViolationCount G Y : ℝ))).mp
      (clique_tightUB G) |>.1 (colorGroupIndicator r X) hr
  have hle : (cliqueViolationCount G (colorGroupIndicator r X) : ℝ) ≤
      cliqueCoverViolationObj G c X :=
    Finset.single_le_sum (f := fun s : Fin c ↦
      (cliqueViolationCount G (colorGroupIndicator s X) : ℝ))
      (fun s _ ↦ Nat.cast_nonneg _) (Finset.mem_univ r)
  exact hr_ub.trans hle

/-- `cliqueCoverViolationObj G c` is a tight upper bound of the clique-cover violation indicator
$\mathbb{1}[X \notin \mathcal{C}_{\mathrm{CC}}]$ whenever `(cliqueCoverFeasible V G c).Nonempty`. -/
theorem cliqueCoverViolationObj_tightUB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) [Nonempty (V → Fin c)]
    (hfeas : (cliqueCoverFeasible V G c).Nonempty) :
    IsTightUB
      (fun X : V → Fin c ↦ if X ∉ cliqueCoverFeasible V G c then (1 : ℝ) else 0)
      (cliqueCoverViolationObj G c) := by
  refine (isTightUB_indicator_iff hfeas (cliqueCoverViolationObj G c)).mpr
    ⟨fun X hX ↦ one_le_cliqueCoverViolationObj_of_notMem G c hX, fun X hX ↦ ?_⟩
  rw [cliqueCoverViolationObj_def]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hr : G.IsClique (chosenSet (colorGroupIndicator r X) : Set V) := by
    rw [chosenSet_colorGroupIndicator_eq_setOf r X]
    exact hX r
  have hC : ({Y : V → Bool | G.IsClique (chosenSet Y : Set V)}).Nonempty :=
    ⟨fun _ ↦ false, fun _ ha ↦
      absurd (mem_chosenSet_iff.mp (Finset.mem_coe.mp ha)) Bool.false_ne_true⟩
  exact (isTightUB_indicator_iff hC (fun Y ↦ (cliqueViolationCount G Y : ℝ))).mp
    (clique_tightUB G) |>.2 (colorGroupIndicator r X) hr

/-- Literal discrete objective $\hat{f}_{\mathrm{CC}}(X) = \sum_{r=0}^{c-1}
(\mathbb{1}[V_{X, r} \neq \emptyset] + \hat{f}_{\mathrm{cq}}(X_{\cdot, r}))$ from Appendix E.3 of
`arXiv:2405.08424v1`. -/
def cliqueCoverObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (X : V → Fin c) : ℝ :=
  ∑ r : Fin c,
    ((if (chosenSet (colorGroupIndicator r X)).Nonempty then (1 : ℝ) else 0) +
      cliqueViolationCount G (colorGroupIndicator r X))

/-- Literal probabilistic objective $\tilde{f}_{\mathrm{CC}}(p) = \sum_{r=0}^{c-1}
(1 - \prod_{v \in V} (1 - p_{vr}) + \tilde{f}_{\mathrm{cq}}(p_{\cdot, r}))$ from Appendix E.3. -/
noncomputable def cliqueCoverProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (p : V → Fin c → ℝ) : ℝ :=
  ∑ r : Fin c,
    ((1 - ∏ v : V, (1 - p v r)) + cliqueProbObj G (fun v ↦ p v r))

/-- Repaired probabilistic objective $\tilde{f}_{\mathrm{CC}}^{\mathrm{pure}}(p) =
\sum_{r=0}^{c-1} \tilde{f}_{\mathrm{cq}}(p_{\cdot, r})$ preserving all feasible minimizers. -/
noncomputable def cliqueCoverPureProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (p : V → Fin c → ℝ) : ℝ :=
  ∑ r : Fin c, cliqueProbObj G (fun v ↦ p v r)

/-- Pointwise upper bound $\mathbb{1}[X \notin \mathcal{C}_{\mathrm{CC}}] \le
\hat{f}_{\mathrm{CC}}(X)$ (matching the union-bound derivation in Appendix E.3). -/
lemma cliqueCoverObj_ge_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (X : V → Fin c) :
    (if X ∉ cliqueCoverFeasible V G c then (1 : ℝ) else 0) ≤ cliqueCoverObj G c X := by
  have hle : cliqueCoverViolationObj G c X ≤ cliqueCoverObj G c X :=
    Finset.sum_le_sum fun r _ ↦ le_add_of_nonneg_left (by split_ifs <;> norm_num)
  by_cases hX : X ∈ cliqueCoverFeasible V G c
  · simp only [hX, not_true_eq_false, ↓reduceIte]
    exact Finset.sum_nonneg fun r _ ↦
      add_nonneg (by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  · rw [ite_eq_left hX]
    exact (one_le_cliqueCoverViolationObj_of_notMem G c hX).trans hle

private lemma bernoulliExp_nonempty_chosenSet {V : Type*} [Fintype V] [DecidableEq V]
    (q : V → ℝ) :
    bernoulliExp (fun Y : V → Bool ↦ if (chosenSet Y).Nonempty then (1 : ℝ) else 0) q =
      1 - ∏ v : V, (1 - q v) := by
  have hcomp :
      (fun Y : V → Bool ↦ if (chosenSet Y).Nonempty then (1 : ℝ) else 0) =
        (fun _ : V → Bool ↦ 1) - (fun Y : V → Bool ↦ if Y = fun _ ↦ false then 1 else 0) := by
    ext Y
    by_cases hne : (chosenSet Y).Nonempty
    · have hne_false : Y ≠ fun _ ↦ false := fun h ↦ by simp [h] at hne
      simp [hne, hne_false]
    · have hfalse : Y = fun _ ↦ false := by
        ext v
        by_contra hv
        exact hne ⟨v, mem_chosenSet_iff.mpr (Bool.eq_true_of_not_eq_false hv)⟩
      simp [hfalse]
  rw [hcomp, bernoulliExp_sub, bernoulliExp_const, bernoulliExp_def]
  have hterm : ∀ Y : V → Bool,
      bernoulliProb q Y * (if Y = fun _ ↦ false then (1 : ℝ) else 0) =
        if Y = fun _ ↦ false then ∏ v : V, (1 - q v) else 0 := fun Y ↦ by
    by_cases hY : Y = fun _ ↦ false
    · subst hY; simp [bernoulliProb_eq_prod]
    · simp [hY]
  simp_rw [hterm]
  simp

/-- Complete-graph covering representation of `∏ w : V, (1 - q w)` via adding a self-loop at `v` on
`⊤ : SimpleGraph V` (Appendix E.3). -/
lemma prod_one_sub_eq_completeGraph_coverProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (q : V → ℝ) :
    (1 - q v) * coverProbObj (⊤ : SimpleGraph V) v q = ∏ w : V, (1 - q w) := by
  rw [coverProbObj_def, ← Finset.mul_prod_erase Finset.univ (fun w ↦ 1 - q w) (Finset.mem_univ v)]
  have hN : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
    ext w; simp [Finset.mem_erase, ne_comm]
  rw [hN]

/-- Complete-graph covering representation of `∏ w : V, (1 - q w)` via an augmented vertex `none`
adjacent to all of `V` (Appendix E.3). -/
lemma prod_one_sub_eq_option_completeGraph_coverProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (q : V → ℝ) :
    coverProbObj (⊤ : SimpleGraph (Option V)) none (fun o ↦ o.elim (0 : ℝ) q) =
      ∏ w : V, (1 - q w) := by
  rw [coverProbObj_def]
  refine (Finset.prod_bij (fun (w : V) (_ : w ∈ Finset.univ) ↦ some w)
    (fun w _ ↦ by simp) (fun _ _ _ _ h ↦ Option.some_injective _ h)
    (fun o ho ↦ ?_) (fun _ _ ↦ rfl)).symm
  cases o with
  | none => simp at ho
  | some w => exact ⟨w, Finset.mem_univ w, rfl⟩

/-- Expectation identity $\mathbb{E}_{X \sim p}[\hat{f}_{\mathrm{CC}}(X)] =
\tilde{f}_{\mathrm{CC}}(p)$ for row-stochastic $p$. -/
theorem cliqueCoverProbObj_eq_catExp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp (cliqueCoverObj G c) p = cliqueCoverProbObj G c p := by
  have hfun : cliqueCoverObj G c = fun X : V → Fin c ↦ ∑ r : Fin c,
      ((if (chosenSet (colorGroupIndicator r X)).Nonempty then (1 : ℝ) else 0) +
        cliqueViolationCount G (colorGroupIndicator r X)) := rfl
  rw [hfun, catExp_finset_sum_cc, cliqueCoverProbObj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hadd_fn :
      (fun Y : V → Bool ↦
          (if (chosenSet Y).Nonempty then (1 : ℝ) else 0) + (cliqueViolationCount G Y : ℝ)) =
        (fun Y : V → Bool ↦ if (chosenSet Y).Nonempty then (1 : ℝ) else 0) +
          (fun Y : V → Bool ↦ (cliqueViolationCount G Y : ℝ)) := rfl
  rw [catExp_comp_colorGroupIndicator (fun Y ↦
    (if (chosenSet Y).Nonempty then (1 : ℝ) else 0) + (cliqueViolationCount G Y : ℝ)) r hp,
    hadd_fn, bernoulliExp_add, bernoulliExp_nonempty_chosenSet, cliqueProbObj_eq_bernoulliExp]

/-- Expectation identity $\mathbb{E}_{X \sim p}[\hat{f}_{\mathrm{CC}}^{\mathrm{pure}}(X)] =
\tilde{f}_{\mathrm{CC}}^{\mathrm{pure}}(p)$ for row-stochastic $p$. -/
theorem cliqueCoverPureProbObj_eq_catExp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catExp (cliqueCoverViolationObj G c) p = cliqueCoverPureProbObj G c p := by
  have hfun : cliqueCoverViolationObj G c = fun X : V → Fin c ↦ ∑ r : Fin c,
      (cliqueViolationCount G (colorGroupIndicator r X) : ℝ) := rfl
  rw [hfun, catExp_finset_sum_cc, cliqueCoverPureProbObj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [catExp_comp_colorGroupIndicator (fun Y ↦ (cliqueViolationCount G Y : ℝ)) r hp,
    cliqueProbObj_eq_bernoulliExp]

/-- Global differentiability of `cliqueCoverProbObj G c`. -/
theorem differentiable_cliqueCoverProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    Differentiable ℝ (cliqueCoverProbObj G c) := by
  have hcoord : ∀ (v : V) (r : Fin c), Differentiable ℝ (fun p : V → Fin c → ℝ ↦ p v r) :=
    fun v r ↦ differentiable_pi.mp (differentiable_pi.mp differentiable_id v) r
  refine differentiable_finset_sum_cc Finset.univ _ fun r _ ↦ ?_
  refine ((differentiable_const (1 : ℝ)).sub
    (differentiable_finset_prod_cc Finset.univ _ fun v _ ↦
      (differentiable_const (1 : ℝ)).sub (hcoord v r))).add ?_
  exact differentiable_finset_sum_cc _ _ fun U _ ↦
    differentiable_finset_prod_cc U _ fun v _ ↦ hcoord v r

/-- Global differentiability of `cliqueCoverPureProbObj G c`. -/
theorem differentiable_cliqueCoverPureProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    Differentiable ℝ (cliqueCoverPureProbObj G c) := by
  have hcoord : ∀ (v : V) (r : Fin c), Differentiable ℝ (fun p : V → Fin c → ℝ ↦ p v r) :=
    fun v r ↦ differentiable_pi.mp (differentiable_pi.mp differentiable_id v) r
  refine differentiable_finset_sum_cc Finset.univ _ fun r _ ↦ ?_
  exact differentiable_finset_sum_cc _ _ fun U _ ↦
    differentiable_finset_prod_cc U _ fun v _ ↦ hcoord v r

private lemma isEntrywiseConcaveNonbin_of_eqOn {V : Type*} [Fintype V] [DecidableEq V]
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

/-- Non-binary entry-wise concavity of `cliqueCoverProbObj G c`. -/
theorem isEntrywiseConcaveNonbin_cliqueCoverProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    IsEntrywiseConcaveNonbin (cliqueCoverProbObj G c) :=
  isEntrywiseConcaveNonbin_of_eqOn fun _ hp ↦ cliqueCoverProbObj_eq_catExp G c hp

/-- Non-binary entry-wise concavity of `cliqueCoverPureProbObj G c`. -/
theorem isEntrywiseConcaveNonbin_cliqueCoverPureProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    IsEntrywiseConcaveNonbin (cliqueCoverPureProbObj G c) :=
  isEntrywiseConcaveNonbin_of_eqOn fun _ hp ↦ cliqueCoverPureProbObj_eq_catExp G c hp

/-- Event probability upper bound $\Pr_{X \sim p}[X \notin \mathcal{C}_{\mathrm{CC}}] \le
\tilde{f}_{\mathrm{CC}}(p)$ for row-stochastic $p$. -/
theorem cliqueCoverProbObj_ge_eventProb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ)
    {p : V → Fin c → ℝ} (hp : isRowStochastic p) :
    catEventProb (fun X : V → Fin c ↦ X ∉ cliqueCoverFeasible V G c) p ≤
      cliqueCoverProbObj G c p := by
  rw [catEventProb_eq_catExp, ← cliqueCoverProbObj_eq_catExp G c hp]
  exact catExp_mono (cliqueCoverObj_ge_indicator G c) hp

/-- Minimizer preservation for `cliqueCoverPureProbObj G c` when
`(cliqueCoverFeasible V G c).Nonempty`: minimum over row-stochastic matrices equals `0`, and
discrete minimizers are precisely valid $c$-clique covers. -/
theorem cliqueCoverPureProbObj_min_eq_feasible_min {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ)
    (hfeas : (cliqueCoverFeasible V G c).Nonempty) :
    IsLeast (cliqueCoverPureProbObj G c '' {p | isRowStochastic p}) 0 ∧
      ∀ p : V → Fin c → ℝ,
        (IsDiscreteProbNonbin p ∧ cliqueCoverPureProbObj G c p = 0) ↔
          ∃ X ∈ cliqueCoverFeasible V G c, p = fun i r ↦ if r = X i then 1 else 0 := by
  let instN : Nonempty (V → Fin c) := ⟨hfeas.some⟩
  have hmain := @penalizedProbObjNonbin_min_eq_feasible_min_of_eqOn V _ _ c instN
    (fun _ ↦ 0) (fun _ ↦ 0) (cliqueCoverViolationObj G c) (cliqueCoverFeasible V G c)
    (instDecidablePredMemCliqueCoverFeasible V G c) 1 (fun _ ↦ le_rfl) hfeas
    (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) (cliqueCoverViolationObj_tightUB G c hfeas)
    (fun _ _ ↦ zero_lt_one)
  have hsInf0 : sInf ((fun _ : V → Fin c ↦ (0 : ℝ)) '' cliqueCoverFeasible V G c) = 0 := by
    have himg : ((fun _ : V → Fin c ↦ (0 : ℝ)) '' cliqueCoverFeasible V G c) = {0} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨hfeas.some, hfeas.some_mem, h.symm⟩⟩
    rw [himg, csInf_singleton]
  have hobj : ∀ p : V → Fin c → ℝ, isRowStochastic p →
      penalizedProbObjNonbin (fun _ ↦ 0) (cliqueCoverViolationObj G c) 1 p =
        cliqueCoverPureProbObj G c p := fun p hp ↦ by
    have hzero : catExp (fun _ : V → Fin c ↦ (0 : ℝ)) p = 0 := catExp_zero p
    rw [penalizedProbObjNonbin_def, hzero, zero_add, one_mul,
      cliqueCoverPureProbObj_eq_catExp G c hp]
  have himg_eq :
      (penalizedProbObjNonbin (fun _ ↦ 0) (cliqueCoverViolationObj G c) 1 ''
        {p | isRowStochastic p}) =
        (cliqueCoverPureProbObj G c '' {p | isRowStochastic p}) :=
    Set.image_congr hobj
  rw [hsInf0, himg_eq] at hmain
  refine ⟨hmain.1, fun p ↦ ?_⟩
  have hp_iff := hmain.2 p
  simp only [true_and] at hp_iff
  rw [← hp_iff]
  exact and_congr_right fun hp_disc ↦ by rw [hobj p hp_disc.isRowStochastic]

/-- Finite termination of non-binary greedy derandomization for `cliqueCoverProbObj`. -/
theorem exists_greedyDerNonbin_cliqueCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ)
    (p₀ : V → Fin c → ℝ) (hp₀ : isRowStochastic p₀) :
    ∃ p_final : V → Fin c → ℝ,
      Relation.ReflTransGen (GreedyDerStepNonbin (cliqueCoverProbObj G c)) p₀ p_final ∧
        IsDiscreteProbNonbin p_final ∧
        cliqueCoverProbObj G c p_final ≤ cliqueCoverProbObj G c p₀ ∧
        IsGreedyLocalMinNonbin (cliqueCoverProbObj G c) p_final :=
  exists_greedyDerNonbin_reach_discrete_localMin (cliqueCoverProbObj G c)
    (isEntrywiseConcaveNonbin_cliqueCoverProbObj G c) p₀ hp₀

/-- Finite termination of non-binary greedy derandomization for `cliqueCoverPureProbObj`. -/
theorem exists_greedyDerNonbin_cliqueCoverPure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ)
    (p₀ : V → Fin c → ℝ) (hp₀ : isRowStochastic p₀) :
    ∃ p_final : V → Fin c → ℝ,
      Relation.ReflTransGen (GreedyDerStepNonbin (cliqueCoverPureProbObj G c)) p₀ p_final ∧
        IsDiscreteProbNonbin p_final ∧
        cliqueCoverPureProbObj G c p_final ≤ cliqueCoverPureProbObj G c p₀ ∧
        IsGreedyLocalMinNonbin (cliqueCoverPureProbObj G c) p_final :=
  exists_greedyDerNonbin_reach_discrete_localMin (cliqueCoverPureProbObj G c)
    (isEntrywiseConcaveNonbin_cliqueCoverPureProbObj G c) p₀ hp₀

private lemma col_localDerNonbin_eq {V : Type*} [DecidableEq V] {c : ℕ}
    (i : V) (x r : Fin c) (p : V → Fin c → ℝ) :
    (fun v ↦ localDerNonbin i x p v r) =
      if r = x then localDer i true (fun v ↦ p v r) else localDer i false (fun v ↦ p v r) := by
  ext v
  by_cases hvi : v = i
  · subst hvi
    by_cases hrx : r = x
    · subst hrx; simp [localDerNonbin_self_self]
    · simp [hrx, localDerNonbin_self_ne v x p hrx]
  · rw [congr_fun (localDerNonbin_ne i x p hvi) r]
    split_ifs <;> simp [localDer_ne i _ _ hvi]

private lemma sum_separable_localDerNonbin_sub {V : Type*} [DecidableEq V] {c : ℕ}
    (Φ : (V → ℝ) → ℝ) (i : V) (x : Fin c) (p : V → Fin c → ℝ) :
    (∑ r : Fin c, Φ (fun v ↦ localDerNonbin i x p v r)) - ∑ r : Fin c, Φ (fun v ↦ p v r) =
      (Φ (localDer i true (fun v ↦ p v x)) - Φ (fun v ↦ p v x)) +
        ∑ r ∈ Finset.univ.erase x,
          (Φ (localDer i false (fun v ↦ p v r)) - Φ (fun v ↦ p v r)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
  congr 1
  · simp [col_localDerNonbin_eq]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrx : r ≠ x := Finset.ne_of_mem_erase hr
    simp [col_localDerNonbin_eq, hrx]

/-- Exact incremental difference for `cliqueCoverPureProbObj G c`. -/
theorem cliqueCoverPureIncre_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (i : V) (x : Fin c) (p : V → Fin c → ℝ) :
    cliqueCoverPureProbObj G c (localDerNonbin i x p) - cliqueCoverPureProbObj G c p =
      (1 - p i x) * (∑ j ∈ Finset.univ.filter (fun j : V ↦ j ≠ i ∧ ¬ G.Adj i j), p j x) -
        ∑ r ∈ Finset.univ.erase x,
          p i r * ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ≠ i ∧ ¬ G.Adj i j), p j r := by
  rw [cliqueCoverPureProbObj, cliqueCoverPureProbObj,
    sum_separable_localDerNonbin_sub (cliqueProbObj G), cliqueIncreOne_eq]
  simp_rw [cliqueIncreZero_eq, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma prod_one_sub_localDer_sub {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (b : Bool) (q : V → ℝ) :
    (1 - ∏ v : V, (1 - localDer i b q v)) - (1 - ∏ v : V, (1 - q v)) =
      ((if b then (1 : ℝ) else 0) - q i) * ∏ v ∈ Finset.univ.erase i, (1 - q v) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ 1 - localDer i b q v) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun v ↦ 1 - q v) (Finset.mem_univ i), localDer_self]
  have hrest :
      (∏ v ∈ Finset.univ.erase i, (1 - localDer i b q v)) =
        ∏ v ∈ Finset.univ.erase i, (1 - q v) :=
    Finset.prod_congr rfl fun v hv ↦ by rw [localDer_ne i b q (Finset.ne_of_mem_erase hv)]
  rw [hrest]
  cases b <;> simp
  ring

/-- Exact incremental difference for the literal `cliqueCoverProbObj G c`. -/
theorem cliqueCoverIncre_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (i : V) (x : Fin c) (p : V → Fin c → ℝ) :
    cliqueCoverProbObj G c (localDerNonbin i x p) - cliqueCoverProbObj G c p =
      (1 - p i x) * ((∏ v ∈ Finset.univ.erase i, (1 - p v x)) +
        ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ≠ i ∧ ¬ G.Adj i j), p j x) -
      ∑ r ∈ Finset.univ.erase x, p i r * ((∏ v ∈ Finset.univ.erase i, (1 - p v r)) +
        ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ≠ i ∧ ¬ G.Adj i j), p j r) := by
  let Φ : (V → ℝ) → ℝ := fun q ↦ (1 - ∏ v : V, (1 - q v)) + cliqueProbObj G q
  have hsub := sum_separable_localDerNonbin_sub Φ i x p
  simp only [Φ] at hsub
  have heq : cliqueCoverProbObj G c (localDerNonbin i x p) - cliqueCoverProbObj G c p =
      (∑ r : Fin c, ((1 - ∏ v : V, (1 - localDerNonbin i x p v r)) +
        cliqueProbObj G (fun v ↦ localDerNonbin i x p v r))) -
      ∑ r : Fin c, ((1 - ∏ v : V, (1 - p v r)) + cliqueProbObj G (fun v ↦ p v r)) := rfl
  rw [heq, hsub]
  have hsplit1 :
      (((1 - ∏ v : V, (1 - localDer i true (fun v ↦ p v x) v)) +
          cliqueProbObj G (localDer i true (fun v ↦ p v x))) -
        ((1 - ∏ v : V, (1 - p v x)) + cliqueProbObj G (fun v ↦ p v x))) =
        (1 - p i x) * ((∏ v ∈ Finset.univ.erase i, (1 - p v x)) +
          ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ≠ i ∧ ¬ G.Adj i j), p j x) := by
    have h1 := prod_one_sub_localDer_sub i true (fun v ↦ p v x)
    have h2 := cliqueIncreOne_eq G i (fun v ↦ p v x)
    simp only [↓reduceIte] at h1
    linarith
  have hsplit0 : ∀ r ∈ Finset.univ.erase x,
      (((1 - ∏ v : V, (1 - localDer i false (fun v ↦ p v r) v)) +
          cliqueProbObj G (localDer i false (fun v ↦ p v r))) -
        ((1 - ∏ v : V, (1 - p v r)) + cliqueProbObj G (fun v ↦ p v r))) =
        - (p i r * ((∏ v ∈ Finset.univ.erase i, (1 - p v r)) +
          ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ≠ i ∧ ¬ G.Adj i j), p j r)) := fun r _ ↦ by
    have h1 := prod_one_sub_localDer_sub i false (fun v ↦ p v r)
    have h2 := cliqueIncreZero_eq G i (fun v ↦ p v r)
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    linarith
  rw [hsplit1, Finset.sum_congr rfl hsplit0, Finset.sum_neg_distrib, ← sub_eq_add_neg]

/-- Whenever `Nonempty V`, the literal `cliqueCoverObj G c` is not a tight upper bound of
$\mathbb{1}[X \notin \mathcal{C}_{\mathrm{CC}}]$ because every valid clique cover has at least one
nonempty group, forcing `cliqueCoverObj G c X ≥ 1` on all feasible partitions. -/
theorem not_isTightUB_cliqueCoverObj_of_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) [Nonempty (V → Fin c)]
    (hfeas : (cliqueCoverFeasible V G c).Nonempty) :
    ¬ IsTightUB
      (fun X : V → Fin c ↦ if X ∉ cliqueCoverFeasible V G c then (1 : ℝ) else 0)
      (cliqueCoverObj G c) := by
  intro htub
  obtain ⟨X, hX⟩ := hfeas
  have hzero := ((isTightUB_indicator_iff ⟨X, hX⟩ (cliqueCoverObj G c)).mp htub).2 X hX
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hne : (chosenSet (colorGroupIndicator (X v₀) X)).Nonempty := ⟨v₀, by simp⟩
  have hge1 : (1 : ℝ) ≤ cliqueCoverObj G c X := by
    calc
      (1 : ℝ) ≤ (if (chosenSet (colorGroupIndicator (X v₀) X)).Nonempty then 1 else 0) +
          (cliqueViolationCount G (colorGroupIndicator (X v₀) X) : ℝ) := by
        simp [hne, Nat.cast_nonneg]
      _ ≤ cliqueCoverObj G c X :=
        Finset.single_le_sum (f := fun r : Fin c ↦
          (if (chosenSet (colorGroupIndicator r X)).Nonempty then (1 : ℝ) else 0) +
            cliqueViolationCount G (colorGroupIndicator r X))
          (fun r _ ↦ add_nonneg (by split_ifs <;> norm_num) (Nat.cast_nonneg _))
          (Finset.mem_univ (X v₀))
  linarith

/-- On $K_3$ with $c = 3$, both the 1-clique partition $X_1 \equiv 0$ and the 3-singleton
partition $X_3 = \mathrm{id}$ are valid clique covers, yet `cliqueCoverObj ⊤ 3 X₁ = 1 < 3 =
cliqueCoverObj ⊤ 3 X₃`, showing that adding `1 - ∏ v, (1 - p v r)` penalizes valid multi-clique
covers. -/
theorem cliqueCover_literal_nonempty_minimizer_counterexample :
    ∃ (X₁ X₃ : Fin 3 → Fin 3),
      X₁ ∈ cliqueCoverFeasible (Fin 3) (⊤ : SimpleGraph (Fin 3)) 3 ∧
      X₃ ∈ cliqueCoverFeasible (Fin 3) (⊤ : SimpleGraph (Fin 3)) 3 ∧
      cliqueCoverObj (⊤ : SimpleGraph (Fin 3)) 3 X₁ = 1 ∧
      cliqueCoverObj (⊤ : SimpleGraph (Fin 3)) 3 X₃ = 3 := by
  refine ⟨fun _ ↦ 0, id, fun _ _ _ _ _ huv ↦ huv, fun _ _ hu _ hv huv ↦
    absurd (hu.trans hv.symm) huv, ?_, ?_⟩
  · have h0 : (chosenSet (colorGroupIndicator (0 : Fin 3)
        (fun _ : Fin 3 ↦ (0 : Fin 3)))).Nonempty := ⟨0, by simp⟩
    have h1 : ¬ (chosenSet (colorGroupIndicator (1 : Fin 3)
        (fun _ : Fin 3 ↦ (0 : Fin 3)))).Nonempty := by
      rintro ⟨v, hv⟩; revert v; decide
    have h2 : ¬ (chosenSet (colorGroupIndicator (2 : Fin 3)
        (fun _ : Fin 3 ↦ (0 : Fin 3)))).Nonempty := by
      rintro ⟨v, hv⟩; revert v; decide
    have hc : ∀ r : Fin 3, cliqueViolationCount (⊤ : SimpleGraph (Fin 3))
        (colorGroupIndicator r (fun _ : Fin 3 ↦ (0 : Fin 3))) = 0 := by
      intro r
      rw [cliqueViolationCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro U _
      rw [not_not, SimpleGraph.isClique_iff]
      intro a _ b _ hab
      exact hab
    rw [cliqueCoverObj, Fin.sum_univ_three]
    simp [h0, h1, h2, hc]
  · have hr : ∀ r : Fin 3, (chosenSet (colorGroupIndicator r (id : Fin 3 → Fin 3))).Nonempty :=
      fun r ↦ ⟨r, by simp⟩
    have hc : ∀ r : Fin 3, cliqueViolationCount (⊤ : SimpleGraph (Fin 3))
        (colorGroupIndicator r id) = 0 := by
      intro r
      rw [cliqueViolationCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro U hU
      have hsub := (Finset.mem_powersetCard.mp hU).1
      have hU2 : U.card = 2 := (Finset.mem_powersetCard.mp hU).2
      have hcard1 : (chosenSet (colorGroupIndicator r (id : Fin 3 → Fin 3))).card = 1 := by
        fin_cases r <;> decide
      have hle := (Finset.card_le_card hsub).trans_eq hcard1
      omega
    rw [cliqueCoverObj]
    simp [hr, hc]

/-- Non-degenerate 3-node witness for clique cover (`G = K₃ \ {0 ~ 2}`, `c = 2`), where `{0, 1}`
and `{2}` form a valid 2-clique cover while all nodes cannot share a single clique, verifying joint
satisfiability of `cliqueCoverPureProbObj_min_eq_feasible_min`. -/
theorem cliqueCover_nondegenerate_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj),
      (cliqueCoverFeasible (Fin 3) G 2).Nonempty ∧
      IsLeast (cliqueCoverPureProbObj G 2 '' {p | isRowStochastic p}) 0 := by
  let G : SimpleGraph (Fin 3) :=
    SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(1, 2)}
  have h01 : G.Adj 0 1 := by simp [G]
  let X₀ : Fin 3 → Fin 2 := fun v ↦ if v = 2 then 1 else 0
  have hfeas : (cliqueCoverFeasible (Fin 3) G 2).Nonempty := by
    refine ⟨X₀, fun r u hu v hv huv ↦ ?_⟩
    fin_cases r <;> fin_cases u <;> fin_cases v <;> simp_all [X₀, h01.symm]
  exact ⟨G, inferInstance, hfeas, (cliqueCoverPureProbObj_min_eq_feasible_min G 2 hfeas).1⟩

end CliqueCover

/-! ### Appendices E.5 & B.3: Cycles, TSP Positions, and Re-Scaling Counterexample -/

section CyclesAndTSP

/-- Feasible TSP / cycle-position assignments $\mathcal{C}_{\mathrm{TSP}} =
\{X : V \to \mathrm{Fin}\,|V| \mid \mathrm{Bijective}(X)\}$ (Appendix E.5 and Appendix B.3). -/
def tspPositionFeasible (V : Type*) [Fintype V] : Set (V → Fin (Fintype.card V)) :=
  {X | Function.Bijective X}

/-- Definitional unfolding of `tspPositionFeasible`. -/
lemma tspPositionFeasible_def (V : Type*) [Fintype V] :
    tspPositionFeasible V = {X | Function.Bijective X} := rfl

/-- Membership in `tspPositionFeasible V` holds iff `Function.Bijective X`. -/
@[simp, grind =]
lemma mem_tspPositionFeasible_iff {V : Type*} [Fintype V] {X : V → Fin (Fintype.card V)} :
    X ∈ tspPositionFeasible V ↔ Function.Bijective X :=
  Iff.rfl

/-- Classical decidable membership instance for `tspPositionFeasible`. -/
noncomputable instance instDecidablePredMemTspPositionFeasible (V : Type*) [Fintype V] :
    DecidablePred (· ∈ tspPositionFeasible V) :=
  Classical.decPred _

/-- Characterization of `tspPositionFeasible V`: `X : V → Fin |V|` is bijective iff every
position `r : Fin |V|` receives exact cardinality `1` (reducing cycles/TSP to non-binary decisions
plus cardinality constraints `{1}`, as stated in Appendix E.5 and Appendix B.3). -/
theorem mem_tspPositionFeasible_iff_fiber_card {V : Type*} [Fintype V]
    {X : V → Fin (Fintype.card V)} :
    X ∈ tspPositionFeasible V ↔
      ∀ r : Fin (Fintype.card V), (chosenSet (colorGroupIndicator r X)).card = 1 := by
  rw [mem_tspPositionFeasible_iff, Fintype.bijective_iff_surjective_and_card,
    and_iff_left (Fintype.card_fin (Fintype.card V)).symm]
  refine ⟨fun hsurj r ↦ ?_, fun hcard r ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hsurj r
    have huniq : ∀ u : V, X u = r → u = v := by
      have hinj : Function.Injective X :=
        (Fintype.bijective_iff_surjective_and_card X).mpr
          ⟨hsurj, (Fintype.card_fin (Fintype.card V)).symm⟩ |>.1
      intro u hu; exact hinj (hu.trans hv.symm)
    have hset : chosenSet (colorGroupIndicator r X) = {v} := by
      ext u; simp only [mem_chosenSet_colorGroupIndicator, Finset.mem_singleton]
      exact ⟨huniq u, fun h ↦ h ▸ hv⟩
    rw [hset, Finset.card_singleton]
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hcard r]; exact Nat.one_pos)
    exact ⟨v, mem_chosenSet_colorGroupIndicator.mp hv⟩

/-- Discrete position-cardinality penalty $\hat{f}_{\mathrm{TSP}}(X) = \sum_{r = 0}^{n - 1}
\hat{f}_{\mathrm{card}}(X_{\cdot, r}; \{1\})$ for cycle/TSP positions. -/
def tspPositionObj (V : Type*) [Fintype V] (X : V → Fin (Fintype.card V)) : ℝ :=
  ∑ r : Fin (Fintype.card V),
    (cardViolationDist {1} (Finset.singleton_nonempty 1) (colorGroupIndicator r X) : ℝ)

/-- `tspPositionObj V` is a tight upper bound of the TSP position-bijectivity violation indicator
$\mathbb{1}[X \notin \mathcal{C}_{\mathrm{TSP}}]$. -/
theorem tspPositionObj_tightUB (V : Type*) [Fintype V] [DecidableEq V] :
    @IsTightUB (V → Fin (Fintype.card V)) _ ⟨Fintype.equivFin V⟩
      (fun X : V → Fin (Fintype.card V) ↦ if X ∉ tspPositionFeasible V then (1 : ℝ) else 0)
      (tspPositionObj V) := by
  have : Nonempty (V → Fin (Fintype.card V)) := ⟨Fintype.equivFin V⟩
  have hfeas : (tspPositionFeasible V).Nonempty :=
    ⟨Fintype.equivFin V, (Fintype.equivFin V).bijective⟩
  refine (isTightUB_indicator_iff hfeas (tspPositionObj V)).mpr ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · rw [mem_tspPositionFeasible_iff_fiber_card] at hX
    push Not at hX
    obtain ⟨r, hr⟩ := hX
    have hnot : (chosenSet (colorGroupIndicator r X)).card ∉ ({1} : Finset ℕ) := by
      simpa using hr
    have h1 : (1 : ℝ) ≤
        cardViolationDist {1} (Finset.singleton_nonempty 1) (colorGroupIndicator r X) := by
      exact_mod_cast one_le_cardViolationDist_of_notMem (Finset.singleton_nonempty 1) hnot
    exact h1.trans (Finset.single_le_sum (f := fun s : Fin (Fintype.card V) ↦
      (cardViolationDist {1} (Finset.singleton_nonempty 1) (colorGroupIndicator s X) : ℝ))
      (fun s _ ↦ Nat.cast_nonneg _) (Finset.mem_univ r))
  · rw [tspPositionObj]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hr : (chosenSet (colorGroupIndicator r X)).card ∈ ({1} : Finset ℕ) := by
      simp [mem_tspPositionFeasible_iff_fiber_card.mp hX r]
    simp [(cardViolationDist_eq_zero_iff {1} (Finset.singleton_nonempty 1)
      (colorGroupIndicator r X)).mpr hr]

/-- Closed-form Poisson–binomial probabilistic objective
$\tilde{f}_{\mathrm{TSP}}(p) = \sum_{r = 0}^{n - 1} \tilde{f}_{\mathrm{card}}(p_{\cdot, r}; \{1\})$
for TSP position assignment. -/
noncomputable def tspPositionProbObj (V : Type*) [Fintype V] [DecidableEq V]
    (p : V → Fin (Fintype.card V) → ℝ) : ℝ :=
  ∑ r : Fin (Fintype.card V),
    cardProbObj {1} (Finset.singleton_nonempty 1) (fun v ↦ p v r)

/-- Expectation identity $\mathbb{E}_{X \sim p}[\hat{f}_{\mathrm{TSP}}(X)] =
\tilde{f}_{\mathrm{TSP}}(p)$ for row-stochastic $p$. -/
theorem tspPositionProbObj_eq_catExp {V : Type*} [Fintype V] [DecidableEq V]
    {p : V → Fin (Fintype.card V) → ℝ} (hp : isRowStochastic p) :
    catExp (tspPositionObj V) p = tspPositionProbObj V p := by
  have hfun : tspPositionObj V = fun X : V → Fin (Fintype.card V) ↦
      ∑ r : Fin (Fintype.card V),
        (cardViolationDist {1} (Finset.singleton_nonempty 1) (colorGroupIndicator r X) : ℝ) := rfl
  rw [hfun, catExp_finset_sum_cc, tspPositionProbObj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [catExp_comp_colorGroupIndicator
      (fun Y ↦ (cardViolationDist {1} (Finset.singleton_nonempty 1) Y : ℝ)) r hp,
    cardProbObj_eq_bernoulliExp]

/-- Global differentiability of `tspPositionProbObj V`. -/
theorem differentiable_tspPositionProbObj (V : Type*) [Fintype V] [DecidableEq V] :
    Differentiable ℝ (tspPositionProbObj V) := by
  have hcoord : ∀ (v : V) (r : Fin (Fintype.card V)),
      Differentiable ℝ (fun p : V → Fin (Fintype.card V) → ℝ ↦ p v r) :=
    fun v r ↦ differentiable_pi.mp (differentiable_pi.mp differentiable_id v) r
  have hfun : tspPositionProbObj V = fun p : V → Fin (Fintype.card V) → ℝ ↦
      ∑ r : Fin (Fintype.card V), ∑ t ∈ Finset.range (Fintype.card V + 1),
        (∑ A ∈ Finset.univ.powersetCard t,
          (∏ v ∈ A, p v r) * ∏ u ∈ Aᶜ, (1 - p u r)) *
          ((({1} : Finset ℕ).image (fun k ↦ Nat.dist t k)).min'
            ((Finset.singleton_nonempty 1).image _) : ℝ) := by
    ext p
    simp only [tspPositionProbObj, cardProbObj_def, ProbabilityTheory.poissonBinomialElemPoly_def]
  rw [hfun]
  refine differentiable_finset_sum_cc Finset.univ _ fun r _ ↦
    differentiable_finset_sum_cc _ _ fun t _ ↦
      Differentiable.mul_const (differentiable_finset_sum_cc _ _ fun A _ ↦ ?_) _
  exact (differentiable_finset_prod_cc A _ fun v _ ↦ hcoord v r).mul
    (differentiable_finset_prod_cc Aᶜ _ fun u _ ↦ (differentiable_const (1 : ℝ)).sub (hcoord u r))

/-- Non-binary entry-wise concavity of `tspPositionProbObj V`. -/
theorem isEntrywiseConcaveNonbin_tspPositionProbObj (V : Type*) [Fintype V] [DecidableEq V] :
    IsEntrywiseConcaveNonbin (tspPositionProbObj V) :=
  isEntrywiseConcaveNonbin_of_eqOn fun _ hp ↦ tspPositionProbObj_eq_catExp hp

/-- Minimizer preservation for `tspPositionProbObj V`: minimum over row-stochastic matrices equals
`0`, and discrete minimizers are precisely bijective cycle position assignments `V ≃ Fin |V|`. -/
theorem tspPositionProbObj_min_eq_feasible_min (V : Type*) [Fintype V] [DecidableEq V] :
    IsLeast (tspPositionProbObj V '' {p | isRowStochastic p}) 0 ∧
      ∀ p : V → Fin (Fintype.card V) → ℝ,
        (IsDiscreteProbNonbin p ∧ tspPositionProbObj V p = 0) ↔
          ∃ X ∈ tspPositionFeasible V, p = fun i r ↦ if r = X i then 1 else 0 := by
  have hfeas : (tspPositionFeasible V).Nonempty :=
    ⟨Fintype.equivFin V, (Fintype.equivFin V).bijective⟩
  let instN : Nonempty (V → Fin (Fintype.card V)) := ⟨hfeas.some⟩
  have hmain := @penalizedProbObjNonbin_min_eq_feasible_min_of_eqOn V _ _ (Fintype.card V) instN
    (fun _ ↦ 0) (fun _ ↦ 0) (tspPositionObj V) (tspPositionFeasible V)
    (instDecidablePredMemTspPositionFeasible V) 1 (fun _ ↦ le_rfl) hfeas
    (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) (tspPositionObj_tightUB V) (fun _ _ ↦ zero_lt_one)
  have hsInf0 :
      sInf ((fun _ : V → Fin (Fintype.card V) ↦ (0 : ℝ)) '' tspPositionFeasible V) = 0 := by
    have himg :
        ((fun _ : V → Fin (Fintype.card V) ↦ (0 : ℝ)) '' tspPositionFeasible V) = {0} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨hfeas.some, hfeas.some_mem, h.symm⟩⟩
    rw [himg, csInf_singleton]
  have hobj : ∀ p : V → Fin (Fintype.card V) → ℝ, isRowStochastic p →
      penalizedProbObjNonbin (fun _ ↦ 0) (tspPositionObj V) 1 p = tspPositionProbObj V p :=
    fun p hp ↦ by
      have hzero : catExp (fun _ : V → Fin (Fintype.card V) ↦ (0 : ℝ)) p = 0 := catExp_zero p
      rw [penalizedProbObjNonbin_def, hzero, zero_add, one_mul,
        tspPositionProbObj_eq_catExp hp]
  have himg_eq :
      (penalizedProbObjNonbin (fun _ ↦ 0) (tspPositionObj V) 1 '' {p | isRowStochastic p}) =
        (tspPositionProbObj V '' {p | isRowStochastic p}) :=
    Set.image_congr hobj
  rw [hsInf0, himg_eq] at hmain
  refine ⟨hmain.1, fun p ↦ ?_⟩
  have hp_iff := hmain.2 p
  simp only [true_and] at hp_iff
  rw [← hp_iff]
  exact and_congr_right fun hp_disc ↦ by rw [hobj p hp_disc.isRowStochastic]

/-- Finite termination of non-binary greedy derandomization for `tspPositionProbObj V`. -/
theorem exists_greedyDerNonbin_tspPosition (V : Type*) [Fintype V] [DecidableEq V]
    (p₀ : V → Fin (Fintype.card V) → ℝ) (hp₀ : isRowStochastic p₀) :
    ∃ p_final : V → Fin (Fintype.card V) → ℝ,
      Relation.ReflTransGen (GreedyDerStepNonbin (tspPositionProbObj V)) p₀ p_final ∧
        IsDiscreteProbNonbin p_final ∧
        tspPositionProbObj V p_final ≤ tspPositionProbObj V p₀ ∧
        IsGreedyLocalMinNonbin (tspPositionProbObj V) p_final :=
  exists_greedyDerNonbin_reach_discrete_localMin (tspPositionProbObj V)
    (isEntrywiseConcaveNonbin_tspPositionProbObj V) p₀ hp₀

/-- Exact incremental difference $\Delta \tilde{f}_{\mathrm{TSP}}(i, x; p)$ via leave-one-out
Poisson–binomial probabilities `cardIncreOne_eq` and `cardIncreZero_eq`. -/
theorem tspPositionIncre_eq {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (x : Fin (Fintype.card V)) (p : V → Fin (Fintype.card V) → ℝ) :
    tspPositionProbObj V (localDerNonbin i x p) - tspPositionProbObj V p =
      (∑ t ∈ (Finset.range (Fintype.card V + 1)).filter (· ∉ ({1} : Finset ℕ)),
        ((if 1 ≤ t then
            ProbabilityTheory.poissonBinomialElemPoly (t - 1) (fun k : {k : V // k ≠ i} ↦ p k x)
          else 0) -
          ProbabilityTheory.poissonBinomialElemPoly t (fun v ↦ p v x)) *
          ((({1} : Finset ℕ).image (fun k ↦ Nat.dist t k)).min'
            ((Finset.singleton_nonempty 1).image _) : ℝ)) +
      ∑ r ∈ Finset.univ.erase x,
        ∑ t ∈ (Finset.range (Fintype.card V + 1)).filter (· ∉ ({1} : Finset ℕ)),
          (ProbabilityTheory.poissonBinomialElemPoly t (fun k : {k : V // k ≠ i} ↦ p k r) -
            ProbabilityTheory.poissonBinomialElemPoly t (fun v ↦ p v r)) *
            ((({1} : Finset ℕ).image (fun k ↦ Nat.dist t k)).min'
              ((Finset.singleton_nonempty 1).image _) : ℝ) := by
  rw [tspPositionProbObj, tspPositionProbObj,
    sum_separable_localDerNonbin_sub (cardProbObj {1} (Finset.singleton_nonempty 1)) i x p,
    cardIncreOne_eq]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ cardIncreZero_eq {1} (Finset.singleton_nonempty 1) i _

/-- Non-degenerate 3-node witness for TSP cycle-position assignment (`V = Fin 3`), verifying
bijectivity equivalence and minimizer attainment at `0`. -/
theorem tspPosition_nondegenerate_witness :
    (Fintype.equivFin (Fin 3) : Fin 3 → Fin 3) ∈ tspPositionFeasible (Fin 3) ∧
      IsLeast (tspPositionProbObj (Fin 3) '' {p | isRowStochastic p}) 0 :=
  ⟨(Fintype.equivFin (Fin 3)).bijective, (tspPositionProbObj_min_eq_feasible_min (Fin 3)).1⟩

private lemma bernoulliEventProb_card_eq_const (n t : ℕ) (q : ℝ) :
    bernoulliEventProb (fun X : Fin n → Bool ↦ (chosenSet X).card = t) (fun _ ↦ q) =
      (Nat.choose n t : ℝ) * q ^ t * (1 - q) ^ (n - t) := by
  rw [bernoulliEventProb_def, Finset.sum_filter]
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := chosenSet
      invFun := fun A v ↦ decide (v ∈ A)
      left_inv := fun X ↦ by ext v; by_cases hv : X v <;> simp [hv]
      right_inv := fun A ↦ by ext v; simp }
  have hsum :
      (∑ X : Fin n → Bool,
        if (chosenSet X).card = t then bernoulliProb (fun _ ↦ q) X else 0) =
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard t, q ^ t * (1 - q) ^ (n - t) := by
    rw [Fintype.sum_equiv e _ (fun A : Finset (Fin n) ↦
      if A.card = t then q ^ A.card * (1 - q) ^ Aᶜ.card else 0) (fun X ↦ by
        simp [e, bernoulliProb_def])]
    have hpow : (Finset.univ : Finset (Fin n)).powersetCard t =
        (Finset.univ : Finset (Finset (Fin n))).filter (fun A ↦ A.card = t) := by
      ext A; simp [Finset.mem_powersetCard]
    rw [← Finset.sum_filter, ← hpow]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAt : A.card = t := (Finset.mem_powersetCard.mp hA).2
    have hAc : Aᶜ.card = n - t := by rw [Finset.card_compl, Fintype.card_fin, hAt]
    rw [hAt, hAc]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Counterexample showing that probability-sum re-scaling does not enforce exact cardinality
feasibility: on `n = 10` nodes with target cardinality `k = 2` and `p ≡ 1/5`, the probabilities sum
to `2` yet `Pr_{X ~ p}[|V_X| = 2] = 589824 / 1953125 < 1 / 3 < 1`. -/
theorem cardNN_rescale_counterexample :
    ∃ (V : Type) (instF : Fintype V) (instD : DecidableEq V) (p : V → ℝ),
      (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ v : V, p v = 2 ∧
      @bernoulliEventProb V instF instD (fun X : V → Bool ↦ (chosenSet X).card = 2)
        (fun _ ↦ inferInstance) p = 589824 / 1953125 ∧
      @bernoulliEventProb V instF instD (fun X : V → Bool ↦ (chosenSet X).card = 2)
        (fun _ ↦ inferInstance) p < 1 / 3 := by
  refine ⟨Fin 10, inferInstance, inferInstance, (fun _ ↦ 1 / 5), ?_, ?_, ?_⟩
  · intro v; norm_num
  · simp; norm_num
  · have hval :
        @bernoulliEventProb (Fin 10) inferInstance inferInstance
          (fun X : Fin 10 → Bool ↦ (chosenSet X).card = 2) (fun _ ↦ inferInstance)
          (fun _ ↦ (1 / 5 : ℝ)) = 589824 / 1953125 := by
      change bernoulliEventProb (fun X : Fin 10 → Bool ↦ (chosenSet X).card = 2)
        (fun _ ↦ (1 / 5 : ℝ)) = 589824 / 1953125
      rw [bernoulliEventProb_card_eq_const]
      have hchoose : Nat.choose 10 2 = 45 := by decide
      rw [hchoose]
      norm_num
    refine ⟨hval, ?_⟩
    linarith

end CyclesAndTSP

end Papers.arxiv_2405_08424
