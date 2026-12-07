module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hesam Nikpey, Saswati Sarkar, Shirin Saeedi
   Bidokhti, "Group Testing with General Correlation Using Hypergraphs", arXiv:2412.17751 (v2),
   https://arxiv.org/abs/2412.17751. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GroupTesting.Hypergraph
public import PaperLib.Probability.GroupTesting.EntropyLowerBound
public import PaperLib.Probability.GroupTesting.KraftUpperBound

/-!
# Shared Definitions and Notation for `arxiv-2412.17751`

Shared monograph-wide definitions, notation, testing models, and Figure 1 example recalled from
canonical `PaperLib.Probability.GroupTesting` modules for Hesam Nikpey, Saswati Sarkar, and
Shirin Saeedi Bidokhti, *"Group Testing with General Correlation Using Hypergraphs"*
(`arXiv:2412.17751v2`), Sections 1--2 (`main.tex:46-272`).

All declarations are transparent `abbrev` recalls or definitions equipped with public unfolding
lemmas so downstream chapter shards (`Part1`, `Part2`) can unfold and rewrite seamlessly.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2412_17751

open ProbabilityTheory InformationTheory QueryComplexity

/-! ### Section 2.1: Hypergraph model, marginals, subset weights, and conditioning -/

/-- A probability distribution $\mathcal{D}$ over hyperedges $e \subseteq V$
(`main.tex:140-141, 211`). -/
abbrev HypergraphPrior (V : Type*) := PMF (Finset V)

/-- Canonical `Hypergraph V` formed from a finite edge set $E \subseteq 2^V$
(`main.tex:140`). -/
abbrev hypergraphOfEdges {V : Type*} (E : Finset (Finset V)) : Hypergraph V :=
  ProbabilityTheory.finsetHypergraph E

/-- Binary node-state vector $X = (X_1, \dots, X_n)$ induced by infected hyperedge $e$
(`main.tex:154`). -/
abbrev nodeStateVector {V : Type*} [DecidableEq V] (e : Finset V) (v : V) : Bool :=
  ProbabilityTheory.edgeIndicator e v

/-- Marginal infection probability $p_v = \sum_{e \ni v} p(e)$ of vertex $v$
(`main.tex:154`). -/
abbrev nodeProb {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (v : V) : ℝ :=
  ProbabilityTheory.nodeInfectionProb 𝒟 v

/-- Definitional unfolding of `nodeProb`. -/
lemma nodeProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (v : V) :
    nodeProb 𝒟 v = ∑ e : Finset V, if v ∈ e then (𝒟 e).toReal else 0 :=
  ProbabilityTheory.nodeInfectionProb_def 𝒟 v

/-- Expected number of infected vertices $\mu = \sum_{v \in V} p_v$
(Equation `\eqref{eq:mu}`, `main.tex:157-160`). -/
abbrev expectedInfected {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) : ℝ :=
  ProbabilityTheory.expectedInfections 𝒟

/-- Definitional unfolding of `expectedInfected`. -/
lemma expectedInfected_def {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) :
    expectedInfected 𝒟 = ∑ v : V, nodeProb 𝒟 v :=
  ProbabilityTheory.expectedInfections_def 𝒟

/-- Subfamily $E(S) = \{e \in E : e \subseteq S\}$ of hyperedges contained in $S$. -/
abbrev edgeSetIn {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  ProbabilityTheory.subsetEdgeSet E S

/-- Total probability mass $w(S) = \sum_{e \subseteq S} \mathcal{D}(e)$ of edges inside $S$. -/
abbrev subsetMass {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (S : Finset V) : ℝ :=
  ProbabilityTheory.subsetWeight 𝒟 S

/-- Definitional unfolding of `subsetMass`. -/
lemma subsetMass_def {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (S : Finset V) :
    subsetMass 𝒟 S = ∑ e : Finset V, if e ⊆ S then (𝒟 e).toReal else 0 :=
  ProbabilityTheory.subsetWeight_def 𝒟 S

/-- Bayes posterior distribution over edges conditioned on a positive-mass event $A$. -/
noncomputable abbrev posteriorPrior {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (A : Finset (Finset V))
    (hA : 0 < ∑ e ∈ A, (𝒟 e).toReal) : HypergraphPrior V :=
  ProbabilityTheory.conditionPMF 𝒟 A hA

/-! ### Section 2.1: Testing models (adaptive, randomized, non-adaptive, SNAGT, noisy) -/

/-- Noiseless group test outcome $r \in \{0, 1\}$ for pool $T \subseteq V$ on infected edge $e$
(`main.tex:170-172, 187`). -/
abbrev testOutcome {V : Type*} [DecidableEq V] (e T : Finset V) : Bool :=
  ProbabilityTheory.groupOracle (ProbabilityTheory.edgeIndicator e) T

/-- Deterministic adaptive group testing algorithm represented as a binary decision tree
(`main.tex:174`). -/
abbrev AdaptiveAlgorithm (V : Type*) :=
  QueryComplexity.DTree (Finset V) Bool (Finset V)

/-- Randomized adaptive group testing algorithm over a finite coin space `R`
(`main.tex:174, 197`). -/
abbrev RandomizedAlgorithm (V R : Type*) [Fintype R] :=
  ProbabilityTheory.RandomizedGroupTest V R

/-- Non-adaptive group testing design performing `L` predetermined tests (`main.tex:174`). -/
abbrev NonAdaptiveAlgorithm (V : Type*) (L : ℕ) :=
  ProbabilityTheory.NonAdaptiveGroupTest V L

/-- Semi-non-adaptive group testing (SNAGT) scheme with predetermined test sequence and adaptive
stopping rule (`main.tex:176-177`). -/
abbrev SNAGTAlgorithm (V : Type*) :=
  ProbabilityTheory.SemiNonAdaptiveGroupTest V

/-- Estimated hyperedge $\hat{e}$ output by deterministic adaptive algorithm `T` on target `e`
(`main.tex:195`). -/
abbrev adaptiveEstimate {V : Type*} [DecidableEq V]
    (T : AdaptiveAlgorithm V) (e : Finset V) : Finset V :=
  ProbabilityTheory.hypergraphEval T e

/-- Number of tests $L$ performed by deterministic adaptive algorithm `T` on target `e`
(`main.tex:174`). -/
abbrev adaptiveTests {V : Type*} [DecidableEq V]
    (T : AdaptiveAlgorithm V) (e : Finset V) : ℕ :=
  ProbabilityTheory.hypergraphCost T e

/-- Expected number of tests $\mathbb{E}[L]$ of adaptive algorithm `T` under prior `𝒟`
(`main.tex:199`). -/
abbrev adaptiveExpectedTests {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (T : AdaptiveAlgorithm V) : ℝ :=
  ProbabilityTheory.hypergraphExpectedCost 𝒟 T

/-- Exact recovery probability $\Pr(\hat{e} = e^*)$ of adaptive algorithm `T` under `𝒟`
(`main.tex:197`). -/
abbrev adaptiveSuccessProb {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (T : AdaptiveAlgorithm V) : ℝ :=
  ProbabilityTheory.hypergraphSuccessProb 𝒟 T

/-- Error probability $P_e = \Pr(\hat{e} \neq e^*)$ of adaptive algorithm `T` under `𝒟`
(`main.tex:197`). -/
abbrev adaptiveErrorProb {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (T : AdaptiveAlgorithm V) : ℝ :=
  ProbabilityTheory.hypergraphErrorProb 𝒟 T

/-- Symmetric binary flip noise channel with error probability `δ ∈ [0, 1]`
(`main.tex:187`). -/
noncomputable abbrev noisyChannel (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (rTrue : Bool) : PMF Bool :=
  ProbabilityTheory.noisyOutcomePMF δ h0 h1 rTrue

/-- Expected number of tests under symmetric flip noise `δ` (`main.tex:187`). -/
abbrev noisyAdaptiveExpectedTests {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (δ : ℝ) (T : AdaptiveAlgorithm V) : ℝ :=
  ProbabilityTheory.noisyTreeExpectedCost 𝒟 δ T

/-- Exact recovery probability under symmetric flip noise `δ` (`main.tex:187`). -/
abbrev noisyAdaptiveSuccessProb {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (δ : ℝ) (T : AdaptiveAlgorithm V) : ℝ :=
  ProbabilityTheory.noisyTreeSuccessProb 𝒟 δ T

/-- Error probability under symmetric flip noise `δ` (`main.tex:187`). -/
abbrev noisyAdaptiveErrorProb {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (δ : ℝ) (T : AdaptiveAlgorithm V) : ℝ :=
  ProbabilityTheory.noisyTreeErrorProb 𝒟 δ T

/-! ### Section 2.2--2.3: Special-case priors and entropy functionals -/

/-- Independent Bernoulli node-infection prior $\mathcal{D}(X) = \prod_i [X_i p_{v_i} +
(1 - X_i)(1 - p_{v_i})]$ (`main.tex:216, 250`). -/
noncomputable abbrev independentPrior {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) : HypergraphPrior V :=
  ProbabilityTheory.indepInfectionPMF p hp

/-- Community/family infection prior of Nikolopoulos et al. (`main.tex:229-231`):
family `j` is infected independently with probability `q j`, and each member of an infected
family `j` is infected independently with probability `p j`. -/
noncomputable abbrev familyPrior {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (comm : V → ι) (q p : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) : HypergraphPrior V :=
  ProbabilityTheory.communityInfectionPMF comm q p hq hp

/-- Base-2 Shannon entropy $H(X) = \sum_{e \in E} -p(e) \log_2 p(e)$ of hyperedge prior `𝒟`
(`main.tex:264`). -/
noncomputable abbrev priorEntropy {V : Type*} [Fintype V]
    (𝒟 : HypergraphPrior V) : ℝ :=
  InformationTheory.pmfEntropyBase 2 𝒟

/-- Marginal log-sum $\sum_{v \in V} -p_v \log_2 p_v$ printed in Theorem 2.1 (`thm:LCH`,
`main.tex:252`). -/
noncomputable def marginalLogSum {V : Type*} [Fintype V] (p : V → ℝ) : ℝ :=
  ∑ v : V, Real.negMulLog (p v) / Real.log 2

/-- Definitional unfolding of `marginalLogSum`. -/
lemma marginalLogSum_def {V : Type*} [Fintype V] (p : V → ℝ) :
    marginalLogSum p = ∑ v : V, Real.negMulLog (p v) / Real.log 2 := by rfl

/-! ### Figure 1 concrete correlated hypergraph (`fig:hypgraph`, `main.tex:146-148, 234-239`) -/

/-- Hyperedge $e_1 = \{v_1, v_2, v_3\}$ of Figure 1 (`main.tex:146, 237`), indexed on `Fin 5`. -/
abbrev fig1Edge1 : Finset (Fin 5) := {0, 1, 2}

/-- Hyperedge $e_2 = \{v_1, v_5\}$ of Figure 1 (`main.tex:146, 237`), indexed on `Fin 5`. -/
abbrev fig1Edge2 : Finset (Fin 5) := {0, 4}

/-- Hyperedge $e_3 = \{v_4, v_5\}$ of Figure 1 (`main.tex:146, 237`), indexed on `Fin 5`. -/
abbrev fig1Edge3 : Finset (Fin 5) := {3, 4}

/-- Edge family $E = \{e_1, e_2, e_3\}$ of Figure 1 (`fig:hypgraph`, `main.tex:146, 237`). -/
abbrev fig1Edges : Finset (Finset (Fin 5)) := {fig1Edge1, fig1Edge2, fig1Edge3}

/-- Definitional unfolding of `fig1Edges`. -/
lemma fig1Edges_def : fig1Edges = {fig1Edge1, fig1Edge2, fig1Edge3} := by rfl

private noncomputable def fig1Weight (e : Finset (Fin 5)) : ℝ :=
  if e = fig1Edge1 then 3 / 10 else if e = fig1Edge2 then 1 / 5 else if e = fig1Edge3 then 1 / 2
    else 0

private lemma fig1Weight_nonneg (e : Finset (Fin 5)) : 0 ≤ fig1Weight e := by
  unfold fig1Weight
  split_ifs <;> norm_num

private lemma sum_fig1Weight_eq_one : ∑ e : Finset (Fin 5), fig1Weight e = 1 := by
  have h12 : fig1Edge1 ≠ fig1Edge2 := by decide
  have h13 : fig1Edge1 ≠ fig1Edge3 := by decide
  have h23 : fig1Edge2 ≠ fig1Edge3 := by decide
  have hsupp : ∀ e ∈ (Finset.univ : Finset (Finset (Fin 5))), e ∉ fig1Edges → fig1Weight e = 0 := by
    intro e _ he
    simp only [fig1Edges, Finset.mem_insert, Finset.mem_singleton, not_or] at he
    simp [fig1Weight, he.1, he.2.1, he.2.2]
  rw [← Finset.sum_subset (Finset.subset_univ fig1Edges) hsupp,
    fig1Edges, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  simp only [fig1Weight, ↓reduceIte, h12.symm, h13.symm, h23.symm]
  norm_num

/-- Hyperedge prior of Figure 1 (`fig:hypgraph`, `main.tex:146, 237`):
$p(e_1) = 0.3$, $p(e_2) = 0.2$, $p(e_3) = 0.5$. -/
noncomputable def fig1Prior : HypergraphPrior (Fin 5) :=
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (fig1Weight e)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ fig1Weight_nonneg e,
      sum_fig1Weight_eq_one, ENNReal.ofReal_one])

/-- Real-valued probability mass formula for `fig1Prior`. -/
@[simp] lemma fig1Prior_toReal (e : Finset (Fin 5)) :
    (fig1Prior e).toReal =
      if e = fig1Edge1 then 3 / 10
      else if e = fig1Edge2 then 1 / 5
      else if e = fig1Edge3 then 1 / 2
      else 0 := by
  rw [fig1Prior, PMF.ofFintype_apply, ENNReal.toReal_ofReal (fig1Weight_nonneg e)]
  rfl

/-- Exact support of `fig1Prior` equals `fig1Edges`. -/
lemma fig1Prior_support : fig1Prior.support = (fig1Edges : Set (Finset (Fin 5))) := by
  ext e
  simp only [PMF.mem_support_iff, Finset.mem_coe, fig1Edges, Finset.mem_insert,
    Finset.mem_singleton]
  have h12 : fig1Edge1 ≠ fig1Edge2 := by decide
  have h13 : fig1Edge1 ≠ fig1Edge3 := by decide
  have h23 : fig1Edge2 ≠ fig1Edge3 := by decide
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    apply hne
    simp [fig1Prior, fig1Weight, hnot.1, hnot.2.1, hnot.2.2]
  · rintro (rfl | rfl | rfl)
    · simp [fig1Prior, fig1Weight]
    · simp [fig1Prior, fig1Weight, h12.symm]
    · simp [fig1Prior, fig1Weight, h13.symm, h23.symm]

end Papers.arxiv_2412_17751
