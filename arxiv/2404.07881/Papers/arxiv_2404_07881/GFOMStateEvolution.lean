module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.AsymptoticSpace

/-!
# GFOM Tree Approximation and Empirical Expectations

Formalizes Sections 3.2–3.3 (`results-statement.tex`) and Appendix C (`app-state-evolution.tex`)
of Jones and Pesenti, *"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881`):

- `treeEval`, `HasAsymptoticState` (`def:asymptotic-state`): correspondence between vector diagram
  expressions and elements $X \in \Omega$.
- `hasAsymptoticState_one`, `hasAsymptoticState_mvPolynomial`, `hasAsymptoticState_matMul`:
  closure of `HasAsymptoticState` under constants, coordinatewise polynomials, and matrix
  multiplication ($A x \leftrightarrow X^+ + X^-$).
- `GFOMStep`, `gfomIter`, `gfomAsymptoticState` (`def:gfom`).
- `gfom_hasAsymptoticState` & `gfom_tree_approximation` (`thm:state-evolution`, `eq:concl-tree-1`):
  $x_t \simeq_\infty \widehat{x}_t$ and $\|x_t - \widehat{x}_t\|_\infty = \widetilde{O}(n^{-1/2})$
  with high probability.
- `empiricalExpectation_eqInf` & `empiricalExpectation_approxOTildeHalf`
  (`lem:scalar-empirical-expectation`, `app-state-evolution.tex`):
  $\frac{1}{n} \sum_{i=1}^n x_i \simeq_\infty \mathbb{E}_\Omega[X]$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Polynomial
open scoped ENNReal NNReal Topology BigOperators Matrix

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Asymptotic State Correspondence (`def:asymptotic-state`) -/

/-- Exact evaluation of an asymptotic state $X \in \Omega$ in the tree-diagram basis:
$\widehat{x}_i(A) = \sum_\tau c_\tau(X)\, Z_{\tau, i}(A)$. -/
@[expose] noncomputable def treeEval (X : OmegaSpace) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (omegaExpand X).sum fun τ c ↦ c * τ.1.evalVector A i

theorem treeEval_eq (X : OmegaSpace) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    treeEval X n A i = (omegaExpand X).sum fun τ c ↦ c * τ.1.evalVector A i := rfl

/-- **Definition `def:asymptotic-state`**: a vector diagram expression $x$ has asymptotic state
$X \in \Omega$ if $x \simeq_\infty \sum_{\tau \in \mathcal{T}} c_\tau(X) Z_\tau$. -/
@[expose] def HasAsymptoticState
    (x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ) (X : OmegaSpace) : Prop :=
  VectorDiagramEqInf x (treeEval X)

theorem treeEval_eqInf_evalDiagPoly (X : OmegaSpace) :
    VectorDiagramEqInf (treeEval X)
      (fun n A i ↦ evalDiagPoly n A (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) X)) := by
  classical
  have hZ : ∀ τ : RootedTree,
      VectorDiagramEqInf (fun _ A i ↦ τ.1.evalVector A i)
        (fun n A i ↦ evalDiagPoly n A (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) (ZInf τ))) := by
    intro τ
    have hfloat0 := τ.numFloatingComponents_eq_zero
    have hiso0 := τ.numFloatingIsolatedComponents_eq_zero
    have hzv : ∀ (n : ℕ) (i : Fin n),
        ZInfVectorPoly τ.1 i = MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) (ZInf τ) := by
      intro n i
      rw [ZInfVectorPoly_rootedTree]
      simp only [ZInf_eq, ZInfRootedTreePoly_eq, map_prod]
      refine Finset.prod_congr rfl fun σ _ ↦ ?_
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.rename_X]
    have h := vectorDiagram_eqInf_evalDiagPoly τ.1
    simpa only [hfloat0, hiso0, add_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero,
      one_mul, hzv] using h
  have hsum : ∀ (S : Finset RootedTree) (c : RootedTree → ℝ),
      VectorDiagramEqInf
        (fun n A i ↦ ∑ τ ∈ S, c τ * τ.1.evalVector A i)
        (fun n A i ↦ ∑ τ ∈ S, c τ *
          evalDiagPoly n A (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) (ZInf τ))) := by
    intro S c
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact VectorDiagramEqInf.refl _
    | insert τ s hτ ih =>
      simp only [Finset.sum_insert hτ]
      exact ((hZ τ).const_mul (c τ)).add ih
  have hEq := hsum (omegaExpand X).support (omegaExpand X)
  have hR : (fun n A i ↦ ∑ τ ∈ (omegaExpand X).support, omegaExpand X τ *
      evalDiagPoly n A (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) (ZInf τ))) =
      fun n A i ↦ evalDiagPoly n A (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) X) := by
    funext n A i
    conv_rhs => rw [← sum_omegaExpand_smul_ZInf X]
    rw [Finsupp.sum, map_sum, evalDiagPoly_eq, map_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul]; rfl
  rw [hR] at hEq
  exact hEq

/-- Equivalent characterization of `HasAsymptoticState` in terms of `evalDiagPoly`. -/
theorem hasAsymptoticState_iff_evalDiagPoly
    {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ} {X : OmegaSpace} :
    HasAsymptoticState x X ↔
      VectorDiagramEqInf x
        (fun n A i ↦ evalDiagPoly n A (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) X)) :=
  ⟨fun h ↦ h.trans (treeEval_eqInf_evalDiagPoly X),
   fun h ↦ h.trans (treeEval_eqInf_evalDiagPoly X).symm⟩

theorem isOrderAtMostOneVectorExpr_treeEval (X : OmegaSpace) :
    IsOrderAtMostOneVectorExpr (treeEval X) := by
  classical
  have hterm : ∀ τ : RootedTree,
      IsOrderAtMostOneVectorExpr (fun _ A i ↦ τ.1.evalVector A i) := by
    intro τ
    obtain ⟨a, ha⟩ := Quotient.exists_rep τ.1
    change FourierDiagram.mk a = τ.1 at ha
    have hfl0 : a.numFloatingComponents = 0 := by
      have h := τ.numFloatingComponents_eq_zero
      rwa [← ha, FourierDiagram.numFloatingComponents_mk] at h
    have hiso0 : a.numFloatingIsolatedComponents = 0 := by
      have h := τ.numFloatingIsolatedComponents_eq_zero
      rwa [← ha, FourierDiagram.numFloatingIsolatedComponents_mk] at h
    refine ⟨[(fun _ ↦ 1, a)], fun t ht ↦ ?_, fun _ _ A _ i ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      refine ⟨0, ⟨1, zero_le_one, fun n _ ↦ by simp⟩, ?_⟩
      dsimp only
      have hle := a.classify_full.1
      rw [hfl0, hiso0] at hle
      simpa using hle
    · simp [← ha]; rfl
  have hsum : ∀ (S : Finset RootedTree) (c : RootedTree → ℝ),
      IsOrderAtMostOneVectorExpr (fun n A i ↦ ∑ τ ∈ S, c τ * τ.1.evalVector A i) := by
    intro S c
    induction S using Finset.induction_on with
    | empty => simpa using IsOrderAtMostOneVectorExpr.const 0
    | insert τ s hτ ih =>
      simp only [Finset.sum_insert hτ]
      exact (IsOrderAtMostOneVectorExpr.const (c τ) |>.mul (hterm τ)).add ih
  exact hsum (omegaExpand X).support (omegaExpand X)

theorem IsOrderAtMostOneVectorExpr.of_hasAsymptoticState
    {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ} {X : OmegaSpace}
    (hx : HasAsymptoticState x X) : IsOrderAtMostOneVectorExpr x := by
  obtain ⟨L₀, hL0, heq0⟩ := isOrderAtMostOneVectorExpr_treeEval X
  obtain ⟨L₁, hL1, heq1⟩ := hx
  refine ⟨L₁ ++ L₀, fun t ht ↦ ?_, fun n hn A hA i ↦ ?_⟩
  · rcases List.mem_append.mp ht with h1 | h0
    · exact (hL1 t h1).to_orderAtMostOne
    · exact hL0 t h0
  · rw [List.map_append, List.sum_append, ← heq1 n hn A hA i, ← heq0 n hn A hA i]; ring

theorem treeEval_zero (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    treeEval 0 n A i = 0 := by
  simp [treeEval, omegaExpand_zero]

theorem treeEval_add (X Y : OmegaSpace) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    treeEval (X + Y) n A i = treeEval X n A i + treeEval Y n A i := by
  classical
  unfold treeEval
  rw [omegaExpand_add]
  let S : Finset RootedTree := (omegaExpand X).support ∪ (omegaExpand Y).support
  have h1 : (omegaExpand X + omegaExpand Y).sum (fun τ c ↦ c * τ.1.evalVector A i) =
      ∑ τ ∈ S, (omegaExpand X τ + omegaExpand Y τ) * τ.1.evalVector A i := by
    rw [Finsupp.sum]
    calc ∑ τ ∈ (omegaExpand X + omegaExpand Y).support,
            (omegaExpand X + omegaExpand Y) τ * τ.1.evalVector A i
        = ∑ τ ∈ S, (omegaExpand X + omegaExpand Y) τ * τ.1.evalVector A i := by
          refine Finset.sum_subset Finsupp.support_add fun τ _ hτ ↦ ?_
          rw [Finsupp.notMem_support_iff.mp hτ, zero_mul]
      _ = ∑ τ ∈ S, (omegaExpand X τ + omegaExpand Y τ) * τ.1.evalVector A i := rfl
  have h2 : (omegaExpand X).sum (fun τ c ↦ c * τ.1.evalVector A i) =
      ∑ τ ∈ S, omegaExpand X τ * τ.1.evalVector A i := by
    rw [Finsupp.sum]
    refine Finset.sum_subset Finset.subset_union_left fun τ _ hτ ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hτ, zero_mul]
  have h3 : (omegaExpand Y).sum (fun τ c ↦ c * τ.1.evalVector A i) =
      ∑ τ ∈ S, omegaExpand Y τ * τ.1.evalVector A i := by
    rw [Finsupp.sum]
    refine Finset.sum_subset Finset.subset_union_right fun τ _ hτ ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hτ, zero_mul]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun τ _ ↦ by ring

theorem treeEval_smul (c : ℝ) (X : OmegaSpace) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    treeEval (c • X) n A i = c * treeEval X n A i := by
  classical
  unfold treeEval
  rw [omegaExpand_smul, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  calc ∑ τ ∈ (c • omegaExpand X).support, (c • omegaExpand X) τ * τ.1.evalVector A i
      = ∑ τ ∈ (omegaExpand X).support, (c * omegaExpand X τ) * τ.1.evalVector A i := by
        refine Finset.sum_subset Finsupp.support_smul fun τ _ hτ ↦ ?_
        have h0 : (c • omegaExpand X) τ = 0 := Finsupp.notMem_support_iff.mp hτ
        simpa [Finsupp.smul_apply, smul_eq_mul] using congrArg (· * τ.1.evalVector A i) h0
    _ = ∑ τ ∈ (omegaExpand X).support, c * (omegaExpand X τ * τ.1.evalVector A i) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring

theorem treeEval_ZInf (τ : RootedTree) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    treeEval (ZInf τ) n A i = τ.1.evalVector A i := by
  simp [treeEval, omegaExpand_ZInf]

private theorem singleton_evalVector_eq_one (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    RootedTree.singleton.1.evalVector A i = 1 :=
  VectorDiagram.evalVector_singleton A i

theorem hasAsymptoticState_one : HasAsymptoticState (fun _ _ _ ↦ (1 : ℝ)) 1 := by
  classical
  have h1 : (1 : OmegaSpace) = ZInf RootedTree.singleton := ZInf_singleton.symm
  rw [HasAsymptoticState, h1]
  have heq : treeEval (ZInf RootedTree.singleton) = fun _ _ _ ↦ (1 : ℝ) := by
    funext n A i
    rw [treeEval_ZInf]
    exact singleton_evalVector_eq_one n A i
  rw [heq]
  exact VectorDiagramEqInf.refl _

theorem hasAsymptoticState_add {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    {X Y : OmegaSpace} (hx : HasAsymptoticState x X) (hy : HasAsymptoticState y Y) :
    HasAsymptoticState (fun n A i ↦ x n A i + y n A i) (X + Y) := by
  have heq : treeEval (X + Y) = fun n A i ↦ treeEval X n A i + treeEval Y n A i := by
    funext n A i; exact treeEval_add X Y n A i
  rw [HasAsymptoticState, heq]
  exact hx.add hy

theorem hasAsymptoticState_smul (c : ℝ) {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    {X : OmegaSpace} (hx : HasAsymptoticState x X) :
    HasAsymptoticState (fun n A i ↦ c * x n A i) (c • X) := by
  have heq : treeEval (c • X) = fun n A i ↦ c * treeEval X n A i := by
    funext n A i; exact treeEval_smul c X n A i
  rw [HasAsymptoticState, heq]
  exact hx.const_mul c

theorem hasAsymptoticState_sub {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    {X Y : OmegaSpace} (hx : HasAsymptoticState x X) (hy : HasAsymptoticState y Y) :
    HasAsymptoticState (fun n A i ↦ x n A i - y n A i) (X - Y) := by
  have h1 : (fun n A i ↦ x n A i - y n A i) = fun n A i ↦ x n A i + (-1 : ℝ) * y n A i := by
    funext n A i; ring
  have h2 : X - Y = X + (-1 : ℝ) • Y := by simp [sub_eq_add_neg]
  rw [h1, h2]
  exact hasAsymptoticState_add hx (hasAsymptoticState_smul (-1) hy)

theorem hasAsymptoticState_sum {ι : Type*} (s : Finset ι)
    {x : ι → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ} {X : ι → OmegaSpace}
    (hx : ∀ r ∈ s, HasAsymptoticState (x r) (X r)) :
    HasAsymptoticState (fun n A i ↦ ∑ r ∈ s, x r n A i) (∑ r ∈ s, X r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : treeEval 0 = fun _ _ _ ↦ 0 := by funext n A i; exact treeEval_zero n A i
    rw [HasAsymptoticState, h0]
    exact VectorDiagramEqInf.refl _
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hasAsymptoticState_add (hx a (Finset.mem_insert_self a s))
      (ih fun r hr ↦ hx r (Finset.mem_insert_of_mem hr))

theorem hasAsymptoticState_of_eqInf {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    {X : OmegaSpace} (hxy : VectorDiagramEqInf x y) (hy : HasAsymptoticState y X) :
    HasAsymptoticState x X :=
  hxy.trans hy

/-- Componentwise polynomials preserve `HasAsymptoticState`. -/
theorem hasAsymptoticState_mvPolynomial {t : ℕ}
    {x : Fin t → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    {X : Fin t → OmegaSpace}
    (hx : ∀ s : Fin t, HasAsymptoticState (x s) (X s))
    (f : MvPolynomial (Fin t) ℝ) :
    HasAsymptoticState
      (fun n A i ↦ MvPolynomial.aeval (fun s ↦ x s n A i) f)
      (MvPolynomial.aeval X f) := by
  rw [hasAsymptoticState_iff_evalDiagPoly]
  have hy_ord : ∀ s : Fin t,
      IsOrderAtMostOneVectorExpr
        (fun n A i ↦ evalDiagPoly n A (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) (X s))) := by
    intro s
    obtain ⟨L₀, hL0, heq0⟩ := isOrderAtMostOneVectorExpr_treeEval (X s)
    obtain ⟨L₁, hL1, heq1⟩ := (treeEval_eqInf_evalDiagPoly (X s)).symm
    refine ⟨L₁ ++ L₀, fun u hu ↦ ?_, fun n hn A hA i ↦ ?_⟩
    · rcases List.mem_append.mp hu with h1 | h0
      · exact (hL1 u h1).to_orderAtMostOne
      · exact hL0 u h0
    · rw [List.map_append, List.sum_append, ← heq1 n hn A hA i, ← heq0 n hn A hA i]; ring
  have hcomm : ∀ (p : MvPolynomial (Fin t) ℝ) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      MvPolynomial.eval (fun s ↦
        evalDiagPoly n A (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) (X s))) p =
      evalDiagPoly n A
        (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) (MvPolynomial.aeval X p)) := by
    intro p n A i
    induction p using MvPolynomial.induction_on with
    | C c => simp [evalDiagPoly_eq]
    | add p q hp hq =>
      rw [map_add, hp, hq, map_add, map_add]
      exact (map_add _ _ _).symm
    | mul_X p s hp =>
      rw [map_mul, MvPolynomial.eval_X, hp, map_mul, MvPolynomial.aeval_X, map_mul]
      exact (map_mul _ _ _).symm
  have h1 := (vectorDiagramEqInf_mvPolynomial f
    (fun s ↦ IsOrderAtMostOneVectorExpr.of_hasAsymptoticState (hx s))
    hy_ord
    (fun s ↦ hasAsymptoticState_iff_evalDiagPoly.mp (hx s))).2.2
  have hL : (fun n A i ↦ MvPolynomial.eval (fun s ↦ x s n A i) f) =
      fun n A i ↦ MvPolynomial.aeval (fun s ↦ x s n A i) f := by
    funext n A i; rfl
  have hR : (fun n A i ↦ MvPolynomial.eval (fun s ↦
        evalDiagPoly n A (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) (X s))) f) =
      fun n A i ↦ evalDiagPoly n A
        (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) (MvPolynomial.aeval X f)) := by
    funext n A i; exact hcomm f n A i
  rwa [hL, hR] at h1

/-! ### Section 2: Matrix Multiplication in $\Omega$ (`A x ↔ X⁺ + X⁻`) -/

private theorem tree_edgeWeight_eq_numNonRoot {a : VectorDiagram} (ha : a.IsTree) :
    a.edgeWeight = a.numNonRoot :=
  RootedTree.edgeWeight_eq_numNonRoot ⟨FourierDiagram.mk a, ha⟩

private theorem contractWithRoot_combExponent_le_neg_one_of_not_unique_nbr
    {a : VectorDiagram} (ha : a.IsTree) (v : Fin (a.numNonRoot + 1))
    (hnot : ¬(a.IsOneBranchTree ∧ a.underlyingGraph.Adj 0 v)) :
    (a.contractWithRoot v).combExponent ≤ -1 := by
  classical
  have hedge : (a.contractWithRoot v).edgeWeight = a.numNonRoot + 1 := by
    simp only [VectorDiagram.edgeWeight_eq, Multiset.card_cons,
      Multiset.card_map, ha.1.1, Multiset.map_zero, Multiset.card_zero, mul_zero, add_zero]
    have h1 : a.edgeWeight = a.numNonRoot := tree_edgeWeight_eq_numNonRoot ha
    simp only [VectorDiagram.edgeWeight_eq, ha.1.1, Multiset.card_zero, mul_zero, add_zero] at h1
    omega
  have hiso : (a.contractWithRoot v).isolatedSet = ∅ := by
    ext w
    simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and, not_forall]
    intro hw0
    have hnd : (a.edges1.map (Sym2.map (Equiv.swap (0 : Fin (a.numNonRoot + 1)) v))).Nodup :=
      ha.1.2.1.map (Sym2.map.injective (Equiv.swap 0 v).injective)
    have hcnt_map : ∀ e : Sym2 (Fin (a.numNonRoot + 1)),
        (a.edges1.map (Sym2.map (Equiv.swap 0 v))).count e ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hnd
    have hall_eq : (a.contractWithRoot v).allEdges = (a.contractWithRoot v).edges1 := by
      simp [VectorDiagram.allEdges_eq, ha.1.1]
    by_cases hwv : w = v
    · rw [hwv] at hw0 ⊢
      by_cases hadj : a.underlyingGraph.Adj 0 v
      · have hnot1b : ¬a.IsOneBranchTree := fun h1b ↦ hnot ⟨h1b, hadj⟩
        have hdeg_ne : a.underlyingGraph.degree 0 ≠ 1 := fun hdeg ↦ hnot1b ⟨ha, hdeg⟩
        have hw_mem_nbr : v ∈ a.underlyingGraph.neighborFinset 0 :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
        have hcard_ge : 2 ≤ (a.underlyingGraph.neighborFinset 0).card := by
          have hpos : 0 < (a.underlyingGraph.neighborFinset 0).card :=
            Finset.card_pos.mpr ⟨v, hw_mem_nbr⟩
          rw [SimpleGraph.degree] at hdeg_ne
          omega
        obtain ⟨z, hz_mem, hzw⟩ :=
          Finset.exists_mem_ne (by omega : 1 < (a.underlyingGraph.neighborFinset 0).card) v
        have hz_adj : a.underlyingGraph.Adj 0 z :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp hz_mem
        have hz0 : z ≠ 0 := hz_adj.ne.symm
        have hz_e : s(0, z) ∈ a.edges1 := by
          have h2 := hz_adj.2
          simpa [VectorDiagram.allEdges_eq, ha.1.1] using h2
        let e' : Sym2 (Fin (a.numNonRoot + 1)) := s(v, z)
        have he'_map : s(0, z).map (Equiv.swap 0 v) = e' := by
          simp [e', Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hz0 hzw]
        have he'_ne : e' ≠ s(0, v) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hw0 h1
          · exact hz0 h2
        refine ⟨e', ?_, Sym2.mem_mk_left v z, ?_⟩
        · rw [hall_eq]
          exact Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨s(0, z), hz_e, he'_map⟩)
        · push Not
          refine ⟨by rw [Sym2.mk_isDiag_iff]; exact hzw.symm, ?_⟩
          rw [hall_eq]
          dsimp only [VectorDiagram.contractWithRoot_edges1]
          rw [Multiset.count_cons_of_ne he'_ne]
          have hle := hcnt_map e'
          omega
      · refine ⟨s(0, v), ?_, Sym2.mem_mk_right 0 v, ?_⟩
        · rw [hall_eq]; exact Multiset.mem_cons_self _ _
        · push Not
          refine ⟨by rw [Sym2.mk_isDiag_iff]; exact hw0.symm, ?_⟩
          rw [hall_eq]
          dsimp only [VectorDiagram.contractWithRoot_edges1]
          have hnot_mem : s(0, v) ∉ a.edges1.map (Sym2.map (Equiv.swap 0 v)) := by
            intro hm
            obtain ⟨e₀, he₀, heq⟩ := Multiset.mem_map.mp hm
            have he₀_eq : e₀ = s(0, v) := by
              apply Sym2.map.injective (Equiv.swap 0 v).injective
              rw [heq, Sym2.map_mk, Equiv.swap_apply_left, Equiv.swap_apply_right, Sym2.eq_swap]
            subst he₀_eq
            exact hadj ⟨hw0.symm, Multiset.mem_add.mpr (Or.inl he₀)⟩
          rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr hnot_mem]
          omega
    · let u := Equiv.swap (0 : Fin (a.numNonRoot + 1)) v w
      have hu0 : u ≠ 0 := by
        intro h
        have h' : Equiv.swap (0 : Fin (a.numNonRoot + 1)) v w = 0 := h
        have := Equiv.swap_apply_self (0 : Fin (a.numNonRoot + 1)) v w
        rw [h', Equiv.swap_apply_left] at this
        exact hwv this.symm
      obtain ⟨e₀, he₀_all, hu_mem⟩ := a.no_isolated_nonroot u hu0
      have he₀ : e₀ ∈ a.edges1 := by simpa [VectorDiagram.allEdges_eq, ha.1.1] using he₀_all
      let e' := e₀.map (Equiv.swap 0 v)
      have hw_mem : w ∈ e' := Sym2.mem_map.mpr ⟨u, hu_mem, Equiv.swap_apply_self 0 v w⟩
      have he'_ne : e' ≠ s(0, v) := by
        intro hEq
        rw [hEq] at hw_mem
        rcases Sym2.mem_iff.mp hw_mem with h1 | h2
        · exact hw0 h1
        · exact hwv h2
      have hnd_e' : ¬e'.IsDiag := by
        induction e₀ using Sym2.ind with | _ x y =>
        simp only [e', Sym2.map_mk, Sym2.mk_isDiag_iff]
        intro hEq
        exact ha.1.2.2 s(x, y) he₀ (by
          rw [Sym2.mk_isDiag_iff]; exact (Equiv.swap 0 v).injective hEq)
      refine ⟨e', ?_, hw_mem, ?_⟩
      · rw [hall_eq]
        exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ he₀)
      · push Not
        refine ⟨hnd_e', ?_⟩
        rw [hall_eq]
        dsimp only [VectorDiagram.contractWithRoot_edges1]
        rw [Multiset.count_cons_of_ne he'_ne]
        have hle := hcnt_map e'
        omega
  dsimp only [VectorDiagram.combExponent_eq]
  rw [hedge, hiso, Finset.card_empty]
  change (a.numNonRoot : ℤ) - ((a.numNonRoot + 1 : ℕ) : ℤ) + 0 ≤ -1
  omega

private theorem contractWithRoot_oneBranch_eqInf
    {a : VectorDiagram} (h1b : a.IsOneBranchTree)
    {r₁ : Fin (a.numNonRoot + 1)} (hr₁ : a.underlyingGraph.neighborFinset 0 = {r₁}) :
    VectorDiagramEqInf
      (fun _ A i ↦ (a.contractWithRoot r₁).evalVector A i)
      (fun _ A i ↦ (extendRootEquiv.symm ⟨FourierDiagram.mk a, h1b⟩).1.evalVector A i) := by
  classical
  have hadj : a.underlyingGraph.Adj 0 r₁ := by
    rw [← SimpleGraph.mem_neighborFinset, hr₁]; exact Finset.mem_singleton_self r₁
  have hr₁_ne : r₁ ≠ 0 := hadj.ne.symm
  have hs0r₁ : s(0, r₁) ∈ a.edges1 := by
    simpa [VectorDiagram.allEdges_eq, h1b.1.1.1] using hadj.2
  let b := a.contractWithRoot r₁
  have hnd_map : (a.edges1.map (Sym2.map (Equiv.swap (0 : Fin (a.numNonRoot + 1)) r₁))).Nodup :=
    h1b.1.1.2.1.map (Sym2.map.injective (Equiv.swap 0 r₁).injective)
  have hs0r₁_map : s(0, r₁) ∈ a.edges1.map (Sym2.map (Equiv.swap 0 r₁)) := by
    refine Multiset.mem_map.mpr ⟨s(0, r₁), hs0r₁, ?_⟩
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Sym2.eq_swap]
  have hb_hang : b.HasHangingDoubleEdge 0 r₁ := by
    refine ⟨hr₁_ne, hr₁_ne.symm, ?_, ?_, ?_, fun h0 ↦ absurd rfl h0⟩
    · dsimp only [b, VectorDiagram.contractWithRoot_edges1]
      rw [Multiset.count_cons_self, Multiset.nodup_iff_count_eq_one.mp hnd_map _ hs0r₁_map]
    · intro e he hr₁_mem
      dsimp only [b, VectorDiagram.contractWithRoot_edges1] at he
      rcases Multiset.mem_cons.mp he with rfl | hmap
      · rfl
      · obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp hmap
        induction e₀ using Sym2.ind with | _ x y =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hr₁_mem
        have hxy : x ≠ y := fun h ↦
          h1b.1.1.2.2 s(x, y) he₀ (by rw [Sym2.mk_isDiag_iff]; exact h)
        rcases hr₁_mem with hx | hy
        · have hx0 : x = 0 := by
            have := Equiv.swap_apply_self (0 : Fin (a.numNonRoot + 1)) r₁ x
            rw [← hx, Equiv.swap_apply_right] at this; exact this.symm
          subst hx0
          have hy_nbr : y ∈ a.underlyingGraph.neighborFinset 0 := by
            rw [SimpleGraph.mem_neighborFinset]
            exact ⟨hxy, Multiset.mem_add.mpr (Or.inl he₀)⟩
          rw [hr₁, Finset.mem_singleton] at hy_nbr; subst hy_nbr
          simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Sym2.eq_swap]
        · have hy0 : y = 0 := by
            have := Equiv.swap_apply_self (0 : Fin (a.numNonRoot + 1)) r₁ y
            rw [← hy, Equiv.swap_apply_right] at this; exact this.symm
          subst hy0
          have hx_nbr : x ∈ a.underlyingGraph.neighborFinset 0 := by
            rw [SimpleGraph.mem_neighborFinset]
            exact ⟨hxy.symm, Multiset.mem_add.mpr (Or.inl (by rwa [Sym2.eq_swap]))⟩
          rw [hr₁, Finset.mem_singleton] at hx_nbr; subst hx_nbr
          simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
    · intro e he
      simp [b, h1b.1.1.1] at he
  have hb_ord : IsCombOrderAtMostOneTerm (fun _ ↦ 1) b := by
    refine ⟨0, coeffDecayHalf_const 1, ?_⟩
    have hedge : b.edgeWeight = a.numNonRoot + 1 := by
      simp only [b, VectorDiagram.edgeWeight_eq, Multiset.card_cons,
        Multiset.card_map, h1b.1.1.1, Multiset.map_zero, Multiset.card_zero, mul_zero, add_zero]
      have h1 : a.edgeWeight = a.numNonRoot := tree_edgeWeight_eq_numNonRoot h1b.1
      simp only [VectorDiagram.edgeWeight_eq, h1b.1.1.1, Multiset.card_zero, mul_zero,
        add_zero] at h1
      omega
    have hiso_sub : b.isolatedSet ⊆ {r₁} := by
      intro w hw
      rw [Finset.mem_singleton]
      by_contra hwr₁
      have hw0 : w ≠ 0 := (Finset.mem_filter.mp hw).2.1
      have hwall := (Finset.mem_filter.mp hw).2.2
      let u := Equiv.swap (0 : Fin (a.numNonRoot + 1)) r₁ w
      have hu0 : u ≠ 0 := by
        intro h
        have h' : Equiv.swap (0 : Fin (a.numNonRoot + 1)) r₁ w = 0 := h
        have := Equiv.swap_apply_self (0 : Fin (a.numNonRoot + 1)) r₁ w
        rw [h', Equiv.swap_apply_left] at this; exact hwr₁ this.symm
      obtain ⟨e₀, he₀_all, hu_mem⟩ := a.no_isolated_nonroot u hu0
      have he₀ : e₀ ∈ a.edges1 := by simpa [VectorDiagram.allEdges_eq, h1b.1.1.1] using he₀_all
      let e' := e₀.map (Equiv.swap 0 r₁)
      have hw_mem : w ∈ e' := Sym2.mem_map.mpr ⟨u, hu_mem, Equiv.swap_apply_self 0 r₁ w⟩
      have hall_eq : b.allEdges = b.edges1 := by
        simp [b, VectorDiagram.allEdges_eq, h1b.1.1.1]
      have he'_in : e' ∈ b.allEdges := by
        rw [hall_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ he₀)
      have he'_ne : e' ≠ s(0, r₁) := by
        intro hEq; rw [hEq] at hw_mem
        rcases Sym2.mem_iff.mp hw_mem with h1 | h2
        · exact hw0 h1
        · exact hwr₁ h2
      rcases hwall e' he'_in hw_mem with hdiag | hcnt
      · induction e₀ using Sym2.ind with | _ x y =>
        simp only [e', Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag
        exact h1b.1.1.2.2 s(x, y) he₀ (by
          rw [Sym2.mk_isDiag_iff]; exact (Equiv.swap 0 r₁).injective hdiag)
      · rw [hall_eq] at hcnt
        dsimp only [b, VectorDiagram.contractWithRoot_edges1] at hcnt
        rw [Multiset.count_cons_of_ne he'_ne] at hcnt
        have hle := Multiset.nodup_iff_count_le_one.mp hnd_map e'
        omega
    have hcard : b.isolatedSet.card ≤ 1 := by
      simpa using Finset.card_le_card hiso_sub
    dsimp only [VectorDiagram.combExponent_eq]
    rw [hedge]
    change (a.numNonRoot : ℤ) - ((a.numNonRoot + 1 : ℕ) : ℤ) + (b.isolatedSet.card : ℤ) ≤ 0
    omega
  have hrem := VectorDiagram.remove_double_edge_eqInf hb_ord hb_hang
  simp only [one_mul] at hrem
  let c := b.removeHangingDoubleEdge 0 r₁ hb_hang
  have hpos : 0 < a.numNonRoot := by
    by_contra h0
    have hm0 : a.numNonRoot = 0 := by omega
    exact hr₁_ne (Fin.ext (by have := r₁.isLt; omega))
  have hc_ext_iso : VectorDiagram.Iso c.extendRoot a := by
    let eDel : { v : Fin (a.numNonRoot + 1) // v ≠ r₁ } ≃ Fin ((a.numNonRoot - 1) + 1) :=
      (deleteNonZeroEquiv r₁ hr₁_ne).trans (finCongr (by omega))
    let fFwd : Fin (c.numNonRoot + 2) → Fin (a.numNonRoot + 1) :=
      Fin.cases 0 (fun x ↦ Equiv.swap 0 r₁ (eDel.symm x).1)
    have hfFwd_inj : Function.Injective fFwd := by
      intro x y
      refine Fin.cases ?_ ?_ x
      · refine Fin.cases (fun _ ↦ rfl) (fun j hxy ↦ ?_) y
        dsimp only [fFwd, Fin.cases_zero, Fin.cases_succ] at hxy
        have h0 : (eDel.symm j).1 = r₁ := by
          have := Equiv.swap_apply_self (0 : Fin (a.numNonRoot + 1)) r₁ (eDel.symm j).1
          rw [← hxy, Equiv.swap_apply_left] at this; exact this.symm
        exact absurd h0 (eDel.symm j).2
      · intro i
        refine Fin.cases (fun hxy ↦ ?_) (fun j hxy ↦ ?_) y
        · dsimp only [fFwd, Fin.cases_zero, Fin.cases_succ] at hxy
          have h0 : (eDel.symm i).1 = r₁ := by
            have := Equiv.swap_apply_self (0 : Fin (a.numNonRoot + 1)) r₁ (eDel.symm i).1
            rw [hxy, Equiv.swap_apply_left] at this; exact this.symm
          exact absurd h0 (eDel.symm i).2
        · dsimp only [fFwd, Fin.cases_succ] at hxy
          exact congrArg Fin.succ
            (eDel.symm.injective (Subtype.ext ((Equiv.swap 0 r₁).injective hxy)))
    have hcard_eq : Fintype.card (Fin (c.numNonRoot + 2)) =
        Fintype.card (Fin (a.numNonRoot + 1)) := by
      simp only [Fintype.card_fin]; change (a.numNonRoot - 1) + 2 = a.numNonRoot + 1; omega
    let eTot : Fin (c.numNonRoot + 2) ≃ Fin (a.numNonRoot + 1) :=
      Equiv.ofBijective fFwd ((Fintype.bijective_iff_injective_and_card fFwd).mpr
        ⟨hfFwd_inj, hcard_eq⟩)
    have heDel0 : (eDel.symm 0).1 = 0 := by
      have h0 : eDel ⟨0, hr₁_ne.symm⟩ = 0 := by
        ext; exact deleteNonZeroEquiv_zero r₁ hr₁_ne
      rw [← h0, eDel.symm_apply_apply]
    have heTot_zero : eTot 0 = 0 := rfl
    have heTot_one : eTot (Fin.succ 0) = r₁ := by
      change Equiv.swap 0 r₁ (eDel.symm 0).1 = r₁
      rw [heDel0, Equiv.swap_apply_left]
    refine {
      toEquiv := eTot
      map_root := heTot_zero
      map_edges1 := ?_
      map_edges2 := by simp [c, b, h1b.1.1.1] }
    dsimp only [VectorDiagram.extendRoot_edges1]
    rw [Multiset.map_cons, Sym2.map_mk, heTot_zero, heTot_one]
    have hrem1_eq : ((b.edges1.erase s(0, r₁)).erase s(0, r₁)) =
        (a.edges1.erase s(0, r₁)).map (Sym2.map (Equiv.swap 0 r₁)) := by
      dsimp only [b, VectorDiagram.contractWithRoot_edges1]
      rw [Multiset.erase_cons_head]
      conv_lhs => rw [← Multiset.cons_erase hs0r₁]
      rw [Multiset.map_cons]
      have hswap_e : s(0, r₁).map (Equiv.swap 0 r₁) = s(0, r₁) := by
        simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Sym2.eq_swap]
      rw [hswap_e, Multiset.erase_cons_head]
    dsimp only [c, VectorDiagram.removeHangingDoubleEdge_edges1]
    rw [hrem1_eq, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    conv_rhs => rw [← Multiset.cons_erase hs0r₁]
    congr 1
    conv_rhs => rw [← Multiset.map_id' (a.edges1.erase s(0, r₁))]
    refine Multiset.map_congr rfl fun e he ↦ ?_
    have he_ne : e ≠ s(0, r₁) := by
      intro hEq; subst hEq
      have h0 := Multiset.nodup_iff_count_le_one.mp h1b.1.1.2.1 s(0, r₁)
      have hpos1 := Multiset.count_pos.mpr he
      rw [Multiset.count_erase_self] at hpos1
      omega
    have he1 : e ∈ a.edges1 := Multiset.mem_of_mem_erase he
    have h0_not : 0 ∉ e := by
      intro hmem
      induction e using Sym2.ind with | _ x y =>
      have hxy : x ≠ y := fun h ↦ h1b.1.1.2.2 s(x, y) he1 (by rw [Sym2.mk_isDiag_iff]; exact h)
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · have hy : y ∈ a.underlyingGraph.neighborFinset 0 := by
          rw [SimpleGraph.mem_neighborFinset]; exact ⟨hxy, Multiset.mem_add.mpr (Or.inl he1)⟩
        rw [hr₁, Finset.mem_singleton] at hy; subst hy; exact he_ne rfl
      · have hx : x ∈ a.underlyingGraph.neighborFinset 0 := by
          rw [SimpleGraph.mem_neighborFinset]
          exact ⟨hxy.symm, Multiset.mem_add.mpr (Or.inl (by rwa [Sym2.eq_swap]))⟩
        rw [hr₁, Finset.mem_singleton] at hx; subst hx; exact he_ne Sym2.eq_swap
    induction e using Sym2.ind with | _ x y =>
    have hx0 : x ≠ 0 := fun h ↦ h0_not (h ▸ Sym2.mem_mk_left x y)
    have hy0 : y ≠ 0 := fun h ↦ h0_not (h ▸ Sym2.mem_mk_right x y)
    have hpt : ∀ z : Fin (a.numNonRoot + 1), z ≠ 0 →
        eTot (Fin.succ (if hv : Equiv.swap 0 r₁ z = r₁ then 0 else eDel ⟨Equiv.swap 0 r₁ z, hv⟩)) =
          z := by
      intro z hz0
      have hne_r₁ : Equiv.swap (0 : Fin (a.numNonRoot + 1)) r₁ z ≠ r₁ := fun h ↦ by
        have := Equiv.swap_apply_self (0 : Fin (a.numNonRoot + 1)) r₁ z
        rw [h, Equiv.swap_apply_right] at this; exact hz0 this.symm
      rw [dite_eq_right hne_r₁]
      change Equiv.swap 0 r₁ (eDel.symm (eDel ⟨Equiv.swap 0 r₁ z, hne_r₁⟩)).1 = z
      rw [eDel.symm_apply_apply, Equiv.swap_apply_self]
    simp only [Function.comp_apply, Sym2.map_mk]
    rw [hpt x hx0, hpt y hy0]
  have hc_ext_eq : (FourierDiagram.mk c).extendRoot = FourierDiagram.mk a :=
    Quotient.sound ⟨hc_ext_iso⟩
  have hc_tree : (FourierDiagram.mk c).IsTree :=
    (FourierDiagram.extendRoot_isOneBranchTree_iff (FourierDiagram.mk c)).mp
      (hc_ext_eq.symm ▸ h1b)
  have hsymm : extendRootEquiv.symm ⟨FourierDiagram.mk a, h1b⟩ =
      ⟨FourierDiagram.mk c, hc_tree⟩ := by
    apply extendRootEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (by rw [extendRootEquiv_val]; exact hc_ext_eq.symm)
  rw [hsymm]
  exact hrem

/-- Matrix multiplication on a single rooted tree diagram:
$A Z_\tau \simeq_\infty Z_{\tau^+} + \mathbf{1}_{\tau \in \mathcal{S}}\, Z_{\tau^-}$. -/
theorem matMul_tree_eqInf (τ : RootedTree) :
    VectorDiagramEqInf
      (fun n A i ↦ ∑ j : Fin n, A i j * τ.1.evalVector A j)
      (fun n A i ↦ treeEval (plusOp (ZInf τ) + minusOp (ZInf τ)) n A i) := by
  classical
  obtain ⟨a, ha⟩ := Quotient.exists_rep τ.1
  change FourierDiagram.mk a = τ.1 at ha
  have ha_tree : a.IsTree := by have h := τ.2; rwa [← ha] at h
  have hsym : VectorDiagramEqInf
      (fun n A i ↦ ∑ j : Fin n, A i j * τ.1.evalVector A j)
      (fun n A i ↦ a.extendRoot.evalVector A i +
        ∑ v : Fin (a.numNonRoot + 1), (a.contractWithRoot v).evalVector A i) := by
    refine ⟨[], fun _ h ↦ absurd h List.not_mem_nil, fun n _ A hA i ↦ ?_⟩
    simp only [List.map_nil, List.sum_nil]
    have h1 : ∑ j : Fin n, A i j * τ.1.evalVector A j =
        a.extendRoot.evalVector A i +
          ∑ v : Fin (a.numNonRoot + 1), (a.contractWithRoot v).evalVector A i := by
      rw [← ha]; exact a.matMul_evalVector hA i
    linarith
  have hplus_eval : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      treeEval (plusOp (ZInf τ)) n A i = a.extendRoot.evalVector A i := by
    intro n A i
    rw [plusOp_ZInf, ← ZInf_oneBranch, treeEval_ZInf]
    change (extendRootEquiv τ).1.evalVector A i = a.extendRoot.evalVector A i
    have h1 : (extendRootEquiv τ).1 = FourierDiagram.mk a.extendRoot := by
      rw [extendRootEquiv_val, ← ha]; rfl
    rw [h1]; rfl
  have hterm_zero : ∀ v : Fin (a.numNonRoot + 1),
      ¬(a.IsOneBranchTree ∧ a.underlyingGraph.Adj 0 v) →
      VectorDiagramEqInf (fun _ A i ↦ (a.contractWithRoot v).evalVector A i) (fun _ _ _ ↦ 0) := by
    intro v hnot
    refine ⟨[(fun _ ↦ 1, a.contractWithRoot v)], fun t ht ↦ ?_, fun _ _ A _ i ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      exact ⟨0, coeffDecayHalf_const 1,
        contractWithRoot_combExponent_le_neg_one_of_not_unique_nbr ha_tree v hnot⟩
    · simp
  have hsum_zero : ∀ (S : Finset (Fin (a.numNonRoot + 1))),
      (∀ v ∈ S, ¬(a.IsOneBranchTree ∧ a.underlyingGraph.Adj 0 v)) →
      VectorDiagramEqInf
        (fun n A i ↦ ∑ v ∈ S, (a.contractWithRoot v).evalVector A i)
        (fun _ _ _ ↦ 0) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact VectorDiagramEqInf.refl _
    | insert v s hv ih =>
      simp only [Finset.sum_insert hv]
      have h1 := (hterm_zero v (hS v (Finset.mem_insert_self v s))).add
        (ih fun w hw ↦ hS w (Finset.mem_insert_of_mem hw))
      simpa using h1
  have hminus_eq : VectorDiagramEqInf
      (fun n A i ↦ ∑ v : Fin (a.numNonRoot + 1), (a.contractWithRoot v).evalVector A i)
      (treeEval (minusOp (ZInf τ))) := by
    rw [minusOp_ZInf]
    by_cases h1b : τ.1.IsOneBranchTree
    · rw [dite_eq_left h1b]
      have ha1b : a.IsOneBranchTree := by rwa [← ha] at h1b
      obtain ⟨r₁, hr₁⟩ := Finset.card_eq_one.mp ha1b.2
      have hsplit : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
          ∑ v : Fin (a.numNonRoot + 1), (a.contractWithRoot v).evalVector A i) =
          fun n A i ↦ (a.contractWithRoot r₁).evalVector A i +
            ∑ v ∈ Finset.univ.erase r₁, (a.contractWithRoot v).evalVector A i := by
        funext n A i
        exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁)).symm
      rw [hsplit]
      have hrest := hsum_zero (Finset.univ.erase r₁) fun v hv hpair ↦ by
        have hvr₁ : v ≠ r₁ := (Finset.mem_erase.mp hv).1
        have hv_mem : v ∈ a.underlyingGraph.neighborFinset 0 :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hpair.2
        rw [hr₁, Finset.mem_singleton] at hv_mem
        exact hvr₁ hv_mem
      have hmain := contractWithRoot_oneBranch_eqInf ha1b hr₁
      have htarget : (fun _ A i ↦
          (extendRootEquiv.symm ⟨FourierDiagram.mk a, ha1b⟩).1.evalVector A i) =
          treeEval (ZInf (extendRootEquiv.symm ⟨τ.1, h1b⟩)) := by
        funext n A i
        rw [treeEval_ZInf]
        have hsub : (⟨FourierDiagram.mk a, ha1b⟩ : OneBranchTree) = ⟨τ.1, h1b⟩ := Subtype.ext ha
        rw [hsub]
      rw [htarget] at hmain
      simpa using hmain.add hrest
    · rw [dite_eq_right h1b]
      have ha_not : ¬a.IsOneBranchTree := by rwa [← ha] at h1b
      have h0 := hsum_zero Finset.univ fun v _ hpair ↦ ha_not hpair.1
      have htz : treeEval 0 = fun _ _ _ ↦ 0 := by funext n A i; exact treeEval_zero n A i
      rwa [← htz] at h0
  refine hsym.trans ?_
  have hsum_target : treeEval (plusOp (ZInf τ) + minusOp (ZInf τ)) =
      fun n A i ↦ a.extendRoot.evalVector A i + treeEval (minusOp (ZInf τ)) n A i := by
    funext n A i
    rw [treeEval_add, hplus_eval]
  rw [hsum_target]
  exact (VectorDiagramEqInf.refl _).add hminus_eq

/-- **Matrix multiplication in the asymptotic space** (`asymptotic-operations-new.tex`,
`results-statement.tex`): if $x$ has asymptotic state $X \in \Omega$, then $A x$ has asymptotic
state $X^+ + X^-$. -/
theorem hasAsymptoticState_matMul {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    {X : OmegaSpace} (hx : HasAsymptoticState x X) :
    HasAsymptoticState (fun n A i ↦ ∑ j : Fin n, A i j * x n A j) (plusOp X + minusOp X) := by
  classical
  refine (vectorDiagramEqInf_matMul hx).trans ?_
  have h1 : (fun n A i ↦ ∑ j : Fin n, A i j * treeEval X n A j) =
      fun n A i ↦ ∑ τ ∈ (omegaExpand X).support,
        omegaExpand X τ * (∑ j : Fin n, A i j * τ.1.evalVector A j) := by
    funext n A i
    simp only [treeEval, Finsupp.sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : treeEval (plusOp X + minusOp X) =
      fun n A i ↦ ∑ τ ∈ (omegaExpand X).support,
        omegaExpand X τ * treeEval (plusOp (ZInf τ) + minusOp (ZInf τ)) n A i := by
    funext n A i
    conv_lhs => rw [← sum_omegaExpand_smul_ZInf X]
    rw [Finsupp.sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    have hsum_te : ∀ (S : Finset RootedTree) (f : RootedTree → OmegaSpace),
        treeEval (∑ τ ∈ S, f τ) n A i = ∑ τ ∈ S, treeEval (f τ) n A i := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp [treeEval_zero]
      | insert a s ha ih => simp [Finset.sum_insert ha, treeEval_add, ih]
    rw [hsum_te]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_smul, map_smul, ← smul_add, treeEval_smul]
  change VectorDiagramEqInf (fun n A i ↦ ∑ j : Fin n, A i j * treeEval X n A j)
    (treeEval (plusOp X + minusOp X))
  rw [h1, h2]
  have hsum_eq : ∀ (S : Finset RootedTree) (c : RootedTree → ℝ),
      VectorDiagramEqInf
        (fun n A i ↦ ∑ τ ∈ S, c τ * (∑ j : Fin n, A i j * τ.1.evalVector A j))
        (fun n A i ↦ ∑ τ ∈ S, c τ * treeEval (plusOp (ZInf τ) + minusOp (ZInf τ)) n A i) := by
    intro S c
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact VectorDiagramEqInf.refl _
    | insert τ s hτ ih =>
      simp only [Finset.sum_insert hτ]
      exact ((matMul_tree_eqInf τ).const_mul (c τ)).add ih
  exact hsum_eq (omegaExpand X).support (omegaExpand X)

/-! ### Section 3: GFOMs and Tree Approximation (`def:gfom`, `thm:state-evolution`) -/

/-- A single step at time $t$ of a general first-order method (`def:gfom`): either matrix
multiplication $x_{t+1} = A x_t$ or a coordinatewise polynomial $f_t(x_0, \dots, x_t)$. -/
inductive GFOMStep (t : ℕ) : Type
  | matMul : GFOMStep t
  | poly (f : MvPolynomial (Fin (t + 1)) ℝ) : GFOMStep t

/-- Finite-dimensional iterates $(x_t)_{t \ge 0}$ of a GFOM program (`def:gfom`), initialized at
$x_0 = \vec{1}$. -/
@[expose] noncomputable def gfomIter (prog : ∀ t : ℕ, GFOMStep t) :
    ℕ → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ
  | 0 => fun _ _ _ ↦ 1
  | t + 1 =>
    match prog t with
    | .matMul => fun n A i ↦ ∑ j : Fin n, A i j * gfomIter prog t n A j
    | .poly f => fun n A i ↦ MvPolynomial.aeval (fun s : Fin (t + 1) ↦ gfomIter prog s.1 n A i) f

theorem gfomIter_zero (prog : ∀ t : ℕ, GFOMStep t) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    gfomIter prog 0 n A i = 1 := by
  rw [gfomIter]

theorem gfomIter_succ (prog : ∀ t : ℕ, GFOMStep t) (t n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    gfomIter prog (t + 1) n A i =
      match prog t with
      | .matMul => ∑ j : Fin n, A i j * gfomIter prog t n A j
      | .poly f => MvPolynomial.aeval (fun s : Fin (t + 1) ↦ gfomIter prog s.1 n A i) f := by
  rw [gfomIter]
  cases prog t <;> rfl

/-- Asymptotic states $(X_t)_{t \ge 0}$ in $\Omega$ of a GFOM program (`sec:calculus-rules`):
$X_0 = 1$, $X_{t+1} = X_t^+ + X_t^-$ on a matrix multiplication step, and
$X_{t+1} = f_t(X_0, \dots, X_t)$ on a polynomial step. -/
@[expose] noncomputable def gfomAsymptoticState (prog : ∀ t : ℕ, GFOMStep t) : ℕ → OmegaSpace
  | 0 => 1
  | t + 1 =>
    match prog t with
    | .matMul => plusOp (gfomAsymptoticState prog t) + minusOp (gfomAsymptoticState prog t)
    | .poly f => MvPolynomial.aeval (fun s : Fin (t + 1) ↦ gfomAsymptoticState prog s.1) f

/-- **Theorem `thm:state-evolution` (diagrammatic equivalence)**: every GFOM iterate $x_t$ has
asymptotic state $X_t$, i.e. $x_t \simeq_\infty \widehat{x}_t$. -/
theorem gfom_hasAsymptoticState (prog : ∀ t : ℕ, GFOMStep t) :
    ∀ t : ℕ, HasAsymptoticState (gfomIter prog t) (gfomAsymptoticState prog t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      simp only [gfomIter, gfomAsymptoticState]
      exact hasAsymptoticState_one
    | succ t =>
      simp only [gfomIter, gfomAsymptoticState]
      cases hstep : prog t with
      | matMul => exact hasAsymptoticState_matMul (ih t (Nat.lt_succ_self t))
      | poly f => exact hasAsymptoticState_mvPolynomial (fun s ↦ ih s.1 s.2) f

/-- **Theorem `thm:state-evolution` (`eq:concl-tree-1`)**: for every GFOM and constant step $t$,
$\|x_t - \widehat{x}_t\|_\infty = \widetilde{O}(n^{-1/2})$ with high probability. -/
theorem gfom_tree_approximation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    (prog : ∀ t : ℕ, GFOMStep t) (t : ℕ) :
    ApproxOTildeHalf P
      (fun n ω ↦ gfomIter prog t n (A n ω))
      (fun n ω ↦ treeEval (gfomAsymptoticState prog t) n (A n ω)) :=
  vectorDiagramEqInf_approxOTildeHalf hA (gfom_hasAsymptoticState prog t)

/-! ### Section 4: Empirical Expectations (`lem:scalar-empirical-expectation`) -/

private abbrev unrootDiagram (α : VectorDiagram) (h0 : ∃ e ∈ α.allEdges, 0 ∈ e) : ScalarDiagram :=
  { numVerts := α.numNonRoot + 1
    edges1 := α.edges1
    edges2 := α.edges2
    no_isolated := fun v ↦ if hv : v = 0 then hv ▸ h0 else α.no_isolated_nonroot v hv }

private theorem unrootDiagram_evalScalar (α : VectorDiagram) (h0 : ∃ e ∈ α.allEdges, 0 ∈ e)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin n, α.evalVector A i = (unrootDiagram α h0).evalScalar A := by
  classical
  simp only [VectorDiagram.evalVector_eq, ScalarDiagram.evalScalar_eq, unrootDiagram]
  exact Finset.sum_fiberwise_of_maps_to (g := fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ f 0)
    (fun _ _ ↦ Finset.mem_univ _) _

private theorem unrootDiagram_isolatedSet_card_le (α : VectorDiagram)
    (h0 : ∃ e ∈ α.allEdges, 0 ∈ e) :
    (unrootDiagram α h0).isolatedSet.card ≤ α.isolatedSet.card + 1 := by
  classical
  have hsub : (unrootDiagram α h0).isolatedSet ⊆
      insert (0 : Fin (α.numNonRoot + 1)) α.isolatedSet := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; exact Finset.mem_insert_self 0 _
    · refine Finset.mem_insert_of_mem ?_
      simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hv0, ?_⟩
      simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hv
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 α.isolatedSet)

private theorem unrootDiagram_isolatedSet_card_eq_of_simple (α : VectorDiagram)
    (h0 : ∃ e ∈ α.allEdges, 0 ∈ e)
    (hsimple : ∃ e ∈ α.allEdges, 0 ∈ e ∧ ¬e.IsDiag ∧ α.allEdges.count e = 1) :
    (unrootDiagram α h0).isolatedSet.card = α.isolatedSet.card := by
  classical
  have heq : (unrootDiagram α h0).isolatedSet = α.isolatedSet := by
    ext v
    simp only [ScalarDiagram.isolatedSet_eq, VectorDiagram.isolatedSet_eq, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun hv0 ↦ ?_, h⟩
      subst hv0
      obtain ⟨e, he, h0e, hnd, hcnt⟩ := hsimple
      rcases h e he h0e with hd | hc2
      · exact hnd hd
      · change 2 ≤ α.allEdges.count e at hc2; omega
    · exact fun h ↦ h.2
  rw [heq]

private abbrev deleteIsolatedRoot (α : VectorDiagram) (_h0 : ∀ e ∈ α.allEdges, 0 ∉ e)
    (hpos : 0 < α.numNonRoot) : ScalarDiagram :=
  let pull : Fin (α.numNonRoot + 1) → Fin α.numNonRoot :=
    fun v ↦ if hv : v = 0 then ⟨0, hpos⟩ else v.pred hv
  { numVerts := α.numNonRoot
    edges1 := α.edges1.map (Sym2.map pull)
    edges2 := α.edges2.map (Sym2.map pull)
    no_isolated := fun u ↦ by
      obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot u.succ (Fin.succ_ne_zero u)
      refine ⟨e.map pull, ?_, ?_⟩
      · rcases Multiset.mem_add.mp he with h1 | h2
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h1))
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2))
      · refine Sym2.mem_map.mpr ⟨u.succ, hmem, ?_⟩
        dsimp only [pull]; rw [dite_eq_right (Fin.succ_ne_zero u), Fin.pred_succ] }

private theorem deleteIsolatedRoot_evalScalar (α : VectorDiagram)
    (h0 : ∀ e ∈ α.allEdges, 0 ∉ e) (hpos : 0 < α.numNonRoot)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin n, α.evalVector A i =
      ((n : ℝ) - (α.numNonRoot : ℝ)) * (deleteIsolatedRoot α h0 hpos).evalScalar A := by
  classical
  have hL : ∑ i : Fin n, α.evalVector A i =
      ∑ φ : Fin (α.numNonRoot + 1) ↪ Fin n,
        (α.edges1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod := by
    simp only [VectorDiagram.evalVector_eq]
    exact Finset.sum_fiberwise_of_maps_to (g := fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0)
      (fun _ _ ↦ Finset.mem_univ _) _
  rw [hL]
  by_cases hlt : n < α.numNonRoot
  · have h1 : IsEmpty (Fin (α.numNonRoot + 1) ↪ Fin n) :=
      ⟨fun φ ↦ by have := Fintype.card_le_of_injective φ φ.injective; simp at this; omega⟩
    have h2 : IsEmpty (Fin α.numNonRoot ↪ Fin n) :=
      ⟨fun ψ ↦ by have := Fintype.card_le_of_injective ψ ψ.injective; simp at this; omega⟩
    simp [ScalarDiagram.evalScalar_eq, deleteIsolatedRoot]
  · push Not at hlt
    let pull : Fin (α.numNonRoot + 1) → Fin α.numNonRoot :=
      fun v ↦ if hv : v = 0 then ⟨0, hpos⟩ else v.pred hv
    have hterm_eq : ∀ (φ : Fin (α.numNonRoot + 1) ↪ Fin n),
        (α.edges1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
          (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod =
        ((deleteIsolatedRoot α h0 hpos).edges1.map
            (fun e ↦ sym2Entry A (e.map ((Fin.succEmb α.numNonRoot).trans φ)))).prod *
          ((deleteIsolatedRoot α h0 hpos).edges2.map
            (fun e ↦ sym2Entry A (e.map ((Fin.succEmb α.numNonRoot).trans φ)) ^ 2 - (n : ℝ)⁻¹)).prod
        := by
      intro φ
      have hmap_e : ∀ (M : Multiset (Sym2 (Fin (α.numNonRoot + 1)))),
          (∀ e ∈ M, 0 ∉ e) →
          (M.map (Sym2.map pull)).map (fun e ↦ e.map ((Fin.succEmb α.numNonRoot).trans φ)) =
            M.map (fun e ↦ e.map φ) := by
        intro M hM
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun e he ↦ ?_
        have h0e := hM e he
        induction e using Sym2.ind with | _ x y =>
        have hx0 : x ≠ 0 := fun h ↦ h0e (h ▸ Sym2.mem_mk_left x y)
        have hy0 : y ≠ 0 := fun h ↦ h0e (h ▸ Sym2.mem_mk_right x y)
        simp only [Function.comp_apply, Sym2.map_mk, pull, dite_eq_right hx0, dite_eq_right hy0,
          Function.Embedding.trans_apply]
        change s(φ (x.pred hx0).succ, φ (y.pred hy0).succ) = s(φ x, φ y)
        rw [Fin.succ_pred, Fin.succ_pred]
      have h1 : (deleteIsolatedRoot α h0 hpos).edges1.map
            (fun e ↦ sym2Entry A (e.map ((Fin.succEmb α.numNonRoot).trans φ))) =
          α.edges1.map (fun e ↦ sym2Entry A (e.map φ)) := by
        dsimp only [deleteIsolatedRoot]
        have := congrArg (Multiset.map (sym2Entry A))
          (hmap_e α.edges1 fun e he ↦ h0 e (Multiset.mem_add.mpr (Or.inl he)))
        simpa [Multiset.map_map] using this
      have h2 : (deleteIsolatedRoot α h0 hpos).edges2.map
            (fun e ↦ sym2Entry A (e.map ((Fin.succEmb α.numNonRoot).trans φ)) ^ 2 - (n : ℝ)⁻¹) =
          α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹) := by
        dsimp only [deleteIsolatedRoot]
        have := congrArg (Multiset.map (fun p ↦ sym2Entry A p ^ 2 - (n : ℝ)⁻¹))
          (hmap_e α.edges2 fun e he ↦ h0 e (Multiset.mem_add.mpr (Or.inr he)))
        simpa [Multiset.map_map] using this
      rw [h1, h2]
    rw [Finset.sum_congr rfl (fun φ _ ↦ hterm_eq φ)]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ (Fin.succEmb α.numNonRoot).trans φ)
      (fun _ _ ↦ Finset.mem_univ _)]
    rw [ScalarDiagram.evalScalar_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    have hconst_sum : ∑ φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦
          (Fin.succEmb α.numNonRoot).trans φ = ψ),
        ((deleteIsolatedRoot α h0 hpos).edges1.map
            (fun e ↦ sym2Entry A (e.map ((Fin.succEmb α.numNonRoot).trans φ)))).prod *
          ((deleteIsolatedRoot α h0 hpos).edges2.map
            (fun e ↦ sym2Entry A (e.map ((Fin.succEmb α.numNonRoot).trans φ)) ^ 2 -
              (n : ℝ)⁻¹)).prod =
        ∑ _φ ∈ Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦
          (Fin.succEmb α.numNonRoot).trans φ = ψ),
        ((deleteIsolatedRoot α h0 hpos).edges1.map (fun e ↦ sym2Entry A (e.map ψ))).prod *
          ((deleteIsolatedRoot α h0 hpos).edges2.map
            (fun e ↦ sym2Entry A (e.map ψ) ^ 2 - (n : ℝ)⁻¹)).prod :=
      Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]
    rw [hconst_sum, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦
        (Fin.succEmb α.numNonRoot).trans φ = ψ)).card = n - α.numNonRoot := by
      let S : Finset (Fin n) := Finset.univ \ Finset.univ.image ψ
      have hScard : S.card = n - α.numNonRoot := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injective _ ψ.injective,
          Finset.card_fin, Finset.card_fin]
      rw [← hScard]
      refine Finset.card_bij (fun φ _ ↦ φ 0) ?_ ?_ ?_
      · intro φ hφ
        have hφψ : (Fin.succEmb α.numNonRoot).trans φ = ψ := (Finset.mem_filter.mp hφ).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hm
        have h1 : φ u.succ = φ 0 := by rw [← hu, ← hφψ]; rfl
        exact Fin.succ_ne_zero u (φ.injective h1)
      · intro φ₁ hφ₁ φ₂ hφ₂ h0eq
        have h1 : (Fin.succEmb α.numNonRoot).trans φ₁ = ψ := (Finset.mem_filter.mp hφ₁).2
        have h2 : (Fin.succEmb α.numNonRoot).trans φ₂ = ψ := (Finset.mem_filter.mp hφ₂).2
        refine Function.Embedding.ext fun v ↦ Fin.cases h0eq (fun u ↦ ?_) v
        have e1 : φ₁ u.succ = ψ u := by rw [← h1]; rfl
        have e2 : φ₂ u.succ = ψ u := by rw [← h2]; rfl
        rw [e1, e2]
      · intro i hi
        have hi_not : ∀ u : Fin α.numNonRoot, ψ u ≠ i := fun u hu ↦
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
        let φ : Fin (α.numNonRoot + 1) ↪ Fin n :=
          ⟨Fin.cases i ψ, fun x y ↦ by
            refine Fin.cases ?_ ?_ x
            · refine Fin.cases (fun _ ↦ rfl) (fun u hxy ↦ ?_) y
              dsimp only [Fin.cases_zero, Fin.cases_succ] at hxy
              exact absurd hxy.symm (hi_not u)
            · intro u
              refine Fin.cases (fun hxy ↦ ?_) (fun v hxy ↦ ?_) y
              · dsimp only [Fin.cases_zero, Fin.cases_succ] at hxy
                exact absurd hxy (hi_not u)
              · dsimp only [Fin.cases_succ] at hxy
                exact congrArg Fin.succ (ψ.injective hxy)⟩
        exact ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ext u; rfl⟩, rfl⟩
    rw [hcard, Nat.cast_sub hlt]

private theorem deleteIsolatedRoot_combExponent (α : VectorDiagram)
    (h0 : ∀ e ∈ α.allEdges, 0 ∉ e) (hpos : 0 < α.numNonRoot) :
    (deleteIsolatedRoot α h0 hpos).combExponent = α.combExponent := by
  classical
  have hedge : (deleteIsolatedRoot α h0 hpos).edgeWeight = α.edgeWeight := by
    simp [ScalarDiagram.edgeWeight_eq, VectorDiagram.edgeWeight_eq, deleteIsolatedRoot]
  have hiso : (deleteIsolatedRoot α h0 hpos).isolatedSet.card = α.isolatedSet.card := by
    let pull : Fin (α.numNonRoot + 1) → Fin α.numNonRoot :=
      fun v ↦ if hv : v = 0 then ⟨0, hpos⟩ else v.pred hv
    have hall_map : (deleteIsolatedRoot α h0 hpos).allEdges = α.allEdges.map (Sym2.map pull) := by
      simp [ScalarDiagram.allEdges_eq, VectorDiagram.allEdges_eq, deleteIsolatedRoot,
        Multiset.map_add,
        pull]
    have hinj_on : ∀ e₁ ∈ α.allEdges, ∀ e₂ ∈ α.allEdges,
        e₁.map pull = e₂.map pull → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hEq
      have h10 := h0 e₁ he₁; have h20 := h0 e₂ he₂
      induction e₁ using Sym2.ind with | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with | _ x₂ y₂ =>
      have hx₁ : x₁ ≠ 0 := fun h ↦ h10 (h ▸ Sym2.mem_mk_left x₁ y₁)
      have hy₁ : y₁ ≠ 0 := fun h ↦ h10 (h ▸ Sym2.mem_mk_right x₁ y₁)
      have hx₂ : x₂ ≠ 0 := fun h ↦ h20 (h ▸ Sym2.mem_mk_left x₂ y₂)
      have hy₂ : y₂ ≠ 0 := fun h ↦ h20 (h ▸ Sym2.mem_mk_right x₂ y₂)
      simp only [Sym2.map_mk, pull, dite_eq_right hx₁, dite_eq_right hy₁,
        dite_eq_right hx₂, dite_eq_right hy₂, Sym2.eq_iff] at hEq
      rcases hEq with ⟨a, b⟩ | ⟨a, b⟩
      · have a' : x₁ = x₂ := by rw [← Fin.succ_pred x₁ hx₁, ← Fin.succ_pred x₂ hx₂, a]
        have b' : y₁ = y₂ := by rw [← Fin.succ_pred y₁ hy₁, ← Fin.succ_pred y₂ hy₂, b]
        rw [a', b']
      · have a' : x₁ = y₂ := by rw [← Fin.succ_pred x₁ hx₁, ← Fin.succ_pred y₂ hy₂, a]
        have b' : y₁ = x₂ := by rw [← Fin.succ_pred y₁ hy₁, ← Fin.succ_pred x₂ hx₂, b]
        rw [a', b', Sym2.eq_swap]
    have hcnt_eq : ∀ e ∈ α.allEdges,
        (deleteIsolatedRoot α h0 hpos).allEdges.count (e.map pull) = α.allEdges.count e := by
      intro e he
      rw [hall_map, Multiset.count_map]
      have hfilt : α.allEdges.filter (fun x ↦ e.map pull = x.map pull) =
          α.allEdges.filter (fun x ↦ e = x) := by
        refine Multiset.filter_congr fun x hx ↦ ?_
        exact ⟨fun hEq ↦ hinj_on e he x hx hEq, fun hEq ↦ hEq ▸ rfl⟩
      rw [hfilt, ← Multiset.countP_eq_card_filter]; rfl
    refine Finset.card_bij (fun u _ ↦ u.succ) ?_ (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) ?_
    · intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_ne_zero u, fun e he hmem ↦ ?_⟩
      have hmem' : u ∈ e.map pull := Sym2.mem_map.mpr ⟨u.succ, hmem, by
        dsimp only [pull]; rw [dite_eq_right (Fin.succ_ne_zero u), Fin.pred_succ]⟩
      have he' : e.map pull ∈ (deleteIsolatedRoot α h0 hpos).allEdges := by
        rw [hall_map]; exact Multiset.mem_map_of_mem _ he
      rcases hu' (e.map pull) he' hmem' with hd | hc2
      · left
        have h0e := h0 e he
        induction e using Sym2.ind with | _ x y =>
        have hx : x ≠ 0 := fun h ↦ h0e (h ▸ Sym2.mem_mk_left x y)
        have hy : y ≠ 0 := fun h ↦ h0e (h ▸ Sym2.mem_mk_right x y)
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
        dsimp only [pull] at hd
        rw [dite_eq_right hx, dite_eq_right hy] at hd
        rw [Sym2.mk_isDiag_iff, ← Fin.succ_pred x hx, ← Fin.succ_pred y hy, hd]
      · right; rwa [hcnt_eq e he] at hc2
    · intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2.1
      have hv' := (Finset.mem_filter.mp hv).2.2
      refine ⟨v.pred hv0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e' he' hmem' ↦ ?_⟩,
        Fin.succ_pred v hv0⟩
      rw [hall_map] at he'
      obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp he'
      have hmem : v ∈ e := by
        obtain ⟨z, hz, hz_eq⟩ := Sym2.mem_map.mp hmem'
        have hz0 : z ≠ 0 := fun h ↦ h0 e he (h ▸ hz)
        dsimp only [pull] at hz_eq; rw [dite_eq_right hz0] at hz_eq
        have hzv : z = v := by rw [← Fin.succ_pred z hz0, ← Fin.succ_pred v hv0, hz_eq]
        rwa [← hzv]
      rcases hv' e he hmem with hd | hc2
      · left
        induction e using Sym2.ind with | _ x y =>
        rw [Sym2.mk_isDiag_iff] at hd; subst hd
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      · right; rwa [hcnt_eq e he]
  dsimp only [ScalarDiagram.combExponent_eq, VectorDiagram.combExponent_eq]
  rw [hedge, hiso]

private theorem combNegTerm_avg_eqInf_zero {a : ℕ → ℝ} {α : VectorDiagram}
    (hneg : IsCombNegTerm a α) :
    ScalarDiagramEqInf
      (fun n A ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, a n * α.evalVector A i)
      (fun _ _ ↦ 0) := by
  classical
  obtain ⟨m, hdec, hexp⟩ := hneg
  by_cases h0 : ∃ e ∈ α.allEdges, 0 ∈ e
  · refine ⟨[(fun n ↦ (n : ℝ)⁻¹ * a n, unrootDiagram α h0)], fun t ht ↦ ?_, fun n _ A _ ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      refine ⟨m + 2, ?_, ?_⟩
      · have h1 := coeffDecayHalf_mul coeffDecayHalf_inv_n hdec
        simpa [add_comm] using h1
      · have hiso := unrootDiagram_isolatedSet_card_le α h0
        have hedge : (unrootDiagram α h0).edgeWeight = α.edgeWeight := rfl
        dsimp only [ScalarDiagram.combExponent_eq]
        dsimp only [VectorDiagram.combExponent_eq] at hexp
        rw [hedge]
        change ((α.numNonRoot + 1 : ℕ) : ℤ) - (α.edgeWeight : ℤ) +
          ((unrootDiagram α h0).isolatedSet.card : ℤ) ≤ ((m + 2 : ℕ) : ℤ) - 1
        omega
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero]
      rw [← Finset.mul_sum, unrootDiagram_evalScalar α h0 A]; ring
  · push Not at h0
    by_cases hpos : 0 < α.numNonRoot
    · let β := deleteIsolatedRoot α h0 hpos
      refine ⟨[(a, β), (fun n ↦ -((α.numNonRoot : ℝ)) * ((n : ℝ)⁻¹ * a n), β)],
        fun t ht ↦ ?_, fun n hn A _ ↦ ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨m, hdec, by rw [deleteIsolatedRoot_combExponent α h0 hpos]; exact hexp⟩
        · refine ⟨m + 2, ?_, ?_⟩
          · have h1 := coeffDecayHalf_const_mul (-((α.numNonRoot : ℝ)))
              (coeffDecayHalf_mul coeffDecayHalf_inv_n hdec)
            simpa [add_comm] using h1
          · rw [deleteIsolatedRoot_combExponent α h0 hpos]; omega
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero]
        rw [← Finset.mul_sum, deleteIsolatedRoot_evalScalar α h0 hpos A]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]; ring
    · have hnum0 : α.numNonRoot = 0 := by omega
      have hempty : α.allEdges = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun e he ↦ by
        induction e using Sym2.ind with | _ x _ =>
        have hx0 : x = 0 := Fin.ext (by have := x.isLt; omega)
        exact h0 s(x, _) he (hx0 ▸ Sym2.mem_mk_left x _)
      have he1 : α.edges1 = 0 := (add_eq_zero.mp hempty).1
      have he2 : α.edges2 = 0 := (add_eq_zero.mp hempty).2
      have heval1 : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
          α.evalVector A i = 1 := by
        intro n A i
        simp only [VectorDiagram.evalVector_eq, he1, he2, Multiset.map_zero, Multiset.prod_zero,
          mul_one, Finset.sum_const, nsmul_eq_mul]
        have hcard1 : (Finset.univ.filter (fun f : Fin (α.numNonRoot + 1) ↪ Fin n ↦ f 0 = i)).card
            = 1 := by
          refine Finset.card_eq_one.mpr ⟨⟨fun _ ↦ i, fun x y _ ↦ Fin.ext (by
            have := x.isLt; have := y.isLt; omega)⟩, ?_⟩
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hf0; ext v
            have hv0 : v = 0 := Fin.ext (by have := v.isLt; omega)
            rw [hv0, hf0]; rfl
          · rintro rfl; rfl
        rw [hcard1, Nat.cast_one]
      have hm_pos : 1 ≤ m := by
        have hce : α.combExponent = 0 := by
          simp only [VectorDiagram.combExponent_eq, VectorDiagram.edgeWeight_eq, hnum0, he1, he2,
            Multiset.card_zero, mul_zero, add_zero]
          have hiso0 : α.isolatedSet = ∅ := by
            ext v; simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.notMem_empty, iff_false]
            intro hv; exact hv.1 (Fin.ext (by have := v.isLt; omega))
          rw [hiso0, Finset.card_empty]; rfl
        omega
      refine ⟨[(a, ScalarDiagram.empty)], fun t ht ↦ ?_, fun n hn A _ ↦ ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
        refine ⟨m, hdec, ?_⟩
        dsimp only
        have : ScalarDiagram.empty.combExponent = 0 := by
          have hiso0 : ScalarDiagram.empty.isolatedSet = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun v _ ↦ Fin.elim0 v
          rw [ScalarDiagram.combExponent_eq, ScalarDiagram.edgeWeight_eq,
            ScalarDiagram.empty_edges1, ScalarDiagram.empty_edges2, Multiset.card_zero,
            hiso0, Finset.card_empty, ScalarDiagram.empty_numVerts]
          norm_num
        omega
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero,
          heval1, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hsc : ScalarDiagram.empty.evalScalar A = 1 := ScalarDiagram.evalScalar_empty A
        rw [hsc, mul_one]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]

/-- **Lemma `lem:scalar-empirical-expectation`** (`app-state-evolution.tex`):
if a vector diagram expression $x$ has asymptotic state $X \in \Omega$, then as scalar diagrams,
$$\frac{1}{n} \sum_{i=1}^n x_i \simeq_\infty \mathbb{E}_\Omega[X].$$ -/
theorem empiricalExpectation_eqInf
    {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ} {X : OmegaSpace}
    (hx : HasAsymptoticState x X) :
    ScalarDiagramEqInf
      (fun n A ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x n A i)
      (fun _ _ ↦ E_Omega X) := by
  classical
  -- Step 1: x - treeEval X averages to ≃_∞ 0
  have hdiff : ScalarDiagramEqInf
      (fun n A ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (x n A i - treeEval X n A i))
      (fun _ _ ↦ 0) := by
    obtain ⟨L, hL_neg, heq⟩ := hx
    have hsum_L : ∀ L' : List ((ℕ → ℝ) × VectorDiagram),
        (∀ t ∈ L', IsCombNegTerm t.1 t.2) →
        ScalarDiagramEqInf
          (fun n A ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (L'.map fun t ↦ t.1 n * t.2.evalVector A i).sum)
          (fun _ _ ↦ 0) := by
      intro L' hL'
      induction L' with
      | nil =>
        simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero, mul_zero]
        exact ScalarDiagramEqInf.refl _
      | cons t tl ih =>
        have hstep := (combNegTerm_avg_eqInf_zero (hL' t (List.mem_cons_self ..))).add
          (ih fun u hu ↦ hL' u (List.mem_cons_of_mem _ hu))
        obtain ⟨L1, h1, he1⟩ := hstep
        refine ⟨L1, h1, fun n hn A hA ↦ ?_⟩
        have h := he1 n hn A hA
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, mul_add, add_zero] at h ⊢
        exact h
    obtain ⟨L1, h1, he1⟩ := hsum_L L hL_neg
    refine ⟨L1, h1, fun n hn A hA ↦ ?_⟩
    have h := he1 n hn A hA
    have hsub : ∑ i : Fin n, (x n A i - treeEval X n A i) =
        ∑ i : Fin n, (L.map fun t ↦ t.1 n * t.2.evalVector A i).sum :=
      Finset.sum_congr rfl fun i _ ↦ heq n hn A hA i
    dsimp only at h ⊢
    rwa [hsub]
  -- Step 2: Each non-singleton rooted tree averages to ≃_∞ 0
  have htree_avg : ∀ τ : RootedTree,
      ScalarDiagramEqInf
        (fun n A ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, τ.1.evalVector A i)
        (fun _ _ ↦ if τ = RootedTree.singleton then 1 else 0) := by
    intro τ
    by_cases hsing : τ = RootedTree.singleton
    · subst hsing
      rw [ite_eq_left rfl]
      refine ⟨[], fun _ h ↦ absurd h List.not_mem_nil, fun n hn A _ ↦ ?_⟩
      simp only [List.map_nil, List.sum_nil, singleton_evalVector_eq_one, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]; ring
    · rw [ite_eq_right hsing]
      obtain ⟨a, ha⟩ := Quotient.exists_rep τ.1
      change FourierDiagram.mk a = τ.1 at ha
      have ha_tree : a.IsTree := by have h := τ.2; rwa [← ha] at h
      have hpos : 0 < a.numNonRoot := by
        by_contra h0
        have hm0 : a.numNonRoot = 0 := by omega
        apply hsing
        apply Subtype.ext
        rw [← ha]
        change FourierDiagram.mk a = FourierDiagram.mk VectorDiagram.singleton
        refine Quotient.sound ⟨{
          toEquiv := finCongr (by dsimp only [VectorDiagram.singleton_numNonRoot]; omega)
          map_root := rfl
          map_edges1 := Multiset.eq_zero_iff_forall_notMem.mpr fun e he ↦ by
            obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
            induction e₀ using Sym2.ind with | _ x y =>
            have hx : x = 0 := Fin.ext (by have := x.isLt; omega)
            have hy : y = 0 := Fin.ext (by have := y.isLt; omega)
            exact ha_tree.1.2.2 s(x, y) he₀ (by rw [hx, hy]; simp)
          map_edges2 := by simp [ha_tree.1.1, VectorDiagram.singleton_edges2] }⟩
      have hreach := ha_tree.2.1 0 ⟨1, by omega⟩
      obtain ⟨p⟩ := hreach
      cases p with
      | @cons _ w _ hadj _ =>
        have h0_mem : s(0, w) ∈ a.allEdges := hadj.2
        have h0_ex : ∃ e ∈ a.allEdges, 0 ∈ e := ⟨s(0, w), h0_mem, Sym2.mem_mk_left 0 w⟩
        have h0_simple : ∃ e ∈ a.allEdges, 0 ∈ e ∧ ¬e.IsDiag ∧ a.allEdges.count e = 1 := by
          have hall : a.allEdges = a.edges1 := by simp [VectorDiagram.allEdges_eq, ha_tree.1.1]
          refine ⟨s(0, w), h0_mem, Sym2.mem_mk_left 0 w,
            by rw [Sym2.mk_isDiag_iff]; exact hadj.ne, ?_⟩
          rw [hall]
          exact Multiset.nodup_iff_count_eq_one.mp ha_tree.1.2.1 _ (hall ▸ h0_mem)
        refine ⟨[(fun n ↦ (n : ℝ)⁻¹, unrootDiagram a h0_ex)], fun t ht ↦ ?_, fun n _ A _ ↦ ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
          refine ⟨2, coeffDecayHalf_inv_n, ?_⟩
          dsimp only [ScalarDiagram.combExponent_eq]
          rw [unrootDiagram_isolatedSet_card_eq_of_simple a h0_ex h0_simple]
          have hedge := tree_edgeWeight_eq_numNonRoot ha_tree
          have hiso0 : a.isolatedSet = ∅ := by
            ext v
            simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and, not_forall]
            intro hv0
            obtain ⟨e, he, hv_mem⟩ := a.no_isolated_nonroot v hv0
            have hall : a.allEdges = a.edges1 := by simp [VectorDiagram.allEdges_eq, ha_tree.1.1]
            refine ⟨e, he, hv_mem, ?_⟩
            push Not
            refine ⟨fun hd ↦ ha_tree.1.2.2 e (hall ▸ he) hd, ?_⟩
            rw [hall, Multiset.nodup_iff_count_eq_one.mp ha_tree.1.2.1 _ (hall ▸ he)]; omega
          rw [hiso0, Finset.card_empty]
          change ((a.numNonRoot + 1 : ℕ) : ℤ) - (a.edgeWeight : ℤ) + 0 ≤ (2 : ℕ) - 1
          omega
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero]
          rw [← ha, ← unrootDiagram_evalScalar a h0_ex A]; rfl
  -- Step 3: Sum over omegaExpand X
  have htree_X : ScalarDiagramEqInf
      (fun n A ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, treeEval X n A i)
      (fun _ _ ↦ E_Omega X) := by
    have hL : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
          (n : ℝ)⁻¹ * ∑ i : Fin n, treeEval X n A i) =
        fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦ ∑ τ ∈ (omegaExpand X).support,
          omegaExpand X τ * ((n : ℝ)⁻¹ * ∑ i : Fin n, τ.1.evalVector A i) := by
      funext n A
      simp only [treeEval, Finsupp.sum]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← Finset.mul_sum]; ring
    have hR : E_Omega X =
        ∑ τ ∈ (omegaExpand X).support,
          omegaExpand X τ * (if τ = RootedTree.singleton then 1 else 0) := by
      conv_lhs => rw [← sum_omegaExpand_smul_ZInf X]
      rw [Finsupp.sum, E_Omega_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [E_Omega_smul]
      by_cases hsing : τ = RootedTree.singleton
      · subst hsing; simp
      · rw [ite_eq_right hsing, E_Omega_ZInf_eq_zero_of_ne_singleton τ hsing]
    rw [hL, hR]
    have hsum : ∀ (S : Finset RootedTree) (c : RootedTree → ℝ),
        ScalarDiagramEqInf
          (fun n A ↦ ∑ τ ∈ S, c τ * ((n : ℝ)⁻¹ * ∑ i : Fin n, τ.1.evalVector A i))
          (fun _ _ ↦ ∑ τ ∈ S, c τ * (if τ = RootedTree.singleton then 1 else 0)) := by
      intro S c
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact ScalarDiagramEqInf.refl _
      | insert τ s hτ ih =>
        simp only [Finset.sum_insert hτ]
        exact ((htree_avg τ).const_mul (c τ)).add ih
    exact hsum (omegaExpand X).support (omegaExpand X)
  have hcomb := hdiff.add htree_X
  have hL_eq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, (x n A i - treeEval X n A i) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, treeEval X n A i) =
      fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x n A i := by
    funext n A
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hR_eq : (fun (n : ℕ) (_ : Matrix (Fin n) (Fin n) ℝ) ↦ (0 : ℝ) + E_Omega X) =
      fun _ _ ↦ E_Omega X := by
    funext _ _; ring
  rwa [hL_eq, hR_eq] at hcomb

/-- High-probability concentration of empirical expectations (`thm:general-state-evolution` (ii)):
$\frac{1}{n} \sum_{i=1}^n x_i = \mathbb{E}_\Omega[X] + \widetilde{O}(n^{-1/2})$ w.h.p. -/
theorem empiricalExpectation_approxOTildeHalf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ} {X : OmegaSpace}
    (hx : HasAsymptoticState x X) :
    ScalarApproxOTildeHalf P
      (fun n ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x n (A n ω) i)
      (fun _ _ ↦ E_Omega X) :=
  scalarDiagramEqInf_approxOTildeHalf hA (empiricalExpectation_eqInf hx)

end Papers.arxiv_2404_07881
