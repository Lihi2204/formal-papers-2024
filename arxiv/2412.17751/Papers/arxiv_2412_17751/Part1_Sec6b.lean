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

public import Papers.arxiv_2412_17751.Defs
public import Papers.arxiv_2412_17751.Prelims
public import Papers.arxiv_2412_17751.Part1_Sec6a
public import PaperLib.Probability.GroupTesting.GreedyAdaptive
public import PaperLib.Probability.GroupTesting.GreedyAdaptiveBounds
public import PaperLib.Probability.GroupTesting.InstanceLowerBounds
public import PaperLib.Probability.GroupTesting.RandomHypergraph

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section 6 (Part B, §6.4): Random Hypergraphs, Regimes of Optimality, and Witness

Formalizes Section 6.4 (`main.tex:906-1022`) of Hesam Nikpey, Saswati Sarkar, and Shirin Saeedi
Bidokhti, *"Group Testing with General Correlation Using Hypergraphs"* (`arXiv:2412.17751v2`):

1. **Proposition 1 (`main.tex:910-934`, dense random hypergraphs $G_r(n, d)$)**:
   - Clique-existence probability bound (`prop1_dense_exists_clique_prob`),
   - Averaged adaptive and randomized lower bounds (`prop1_dense_lower_bound`,
     `prop1_dense_lower_bound_randomized`),
   - Asymptotic optimality (`prop1_dense_asymptotic_optimality`): when
     $\lfloor n_k / (d_k + 1) \rfloor r_k^{d_k + 1} \to \infty$, the failure probability
     $\delta_k = \exp(-\lfloor n_k / (d_k + 1) \rfloor r_k^{d_k + 1}) \to 0$, yielding an
     $\Omega(d_k)$
     lower bound matching Algorithm 1's $O(H(X) + d_k)$ upper bound.
2. **Proposition 2 (`Prop2`, `main.tex:940-1000`, sparse random hypergraphs $G_r(n, d)$)**:
   - Zero-error recovery of the modified regular algorithm (`prop2_modified_alg_zero_error`),
   - Stage-2 regular and sparse bounds (`prop2_modified_alg_stage2_bound`,
     `prop2_modified_alg_stage2_sparse_bound`),
   - Bad-event probability bounds (`prop2_sparse_bad_event_bound`,
     `prop2_sparse_mul_bad_event_bound`, `prop2_sparse_bad_event_tendsto`),
   - Combined non-asymptotic bound (`prop2_sparse_expected_tests_bound`) and asymptotic $O(H(X))$
     optimality for $d / n \to 0$ and bounded $d$ (`prop2_sparse_asymptotic_O_H`,
     `prop2_sparse_bounded_d_O_H`).
3. **Sparsity Regimes (`main.tex:1002-1006`) and Remark (`main.tex:1010-1016`, Case-1 Note)**:
   - $0 < c_r < 1$ gives $\mathbb{E}[|E_r|] \to \infty$ (`sec6_sparsity_regime_infinite`);
   - $c_r > 1$ gives $\mathbb{E}[|E_r|] \to 0$ (`sec6_sparsity_regime_empty`);
   - Case-1 source discrepancy at `main.tex:1010-1016`: disproof of the literal claim that
     $d = \alpha n$ makes $\mathbb{E}[|E_r|] \to 0$ "as long as $c_r \ge 0$"
     (`Papers.arxiv_2412_17751.remark_linear_d_counterexample`,
     `remark_linear_d_counterexample_tendsto`), together with the sharp repaired threshold
     $e \alpha^{c_r - 1} < 1$ (`remark_linear_d_repaired`, `remark_linear_d_repaired_tendsto`).
4. **Non-vacuity witness**: `part1_sec6_nonvacuity_witness`.

## Minor Source Notes (`main.tex:920`, `main.tex:1010-1016`)

1. In the proof of Proposition 1 (`main.tex:920`, `arXiv:2412.17751v2`), the displayed identity
   $\frac{r}{((d+1)/n)^{1/(d+1)}} = r'$ is missing the exponent $d + 1$ on the left-hand side;
   with $r' = r^{d+1} \frac{n}{d+1} = (r / ((d+1)/n)^{1/(d+1)})^{d+1}$, the deduction
   $r \gg ((d+1)/n)^{1/(d+1)} \implies r' \gg 1$ holds verbatim.
2. In the Remark at `main.tex:1010-1016` (`arXiv:2412.17751v2`), the literal assertion that
   $d = \alpha n$ with $0 < \alpha \le 1$ forces $\mathbb{E}[|E_r|] \to 0$ "as long as $c_r \ge 0$"
   is false because $e/\alpha > 1$ allows $\alpha^{c_r \alpha} \cdot (e/\alpha) > 1$ for small
   $c_r \ge 0$ (e.g., $\alpha = 1/2$, $c_r = 1/2$ gives $\mathbb{E}[|E_r|] \ge 2^{m/2} \to \infty$,
   formalized in `Papers.arxiv_2412_17751.remark_linear_d_counterexample`). The sharp sufficient
   condition for exponential vanishing of both $\mathbb{E}[|E_r|]$ and $\Pr(|E_r| \ge 1)$ is
   $e \alpha^{c_r - 1} < 1$, formalized in `remark_linear_d_repaired` and
   `remark_linear_d_repaired_tendsto`.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal Filter Topology

namespace Papers.arxiv_2412_17751

open ProbabilityTheory InformationTheory QueryComplexity Filter

/-! ### Proposition 1: Dense Random Hypergraphs (`main.tex:910-937`) -/

section Prop1

/-- **Proposition 1, clique existence** (`main.tex:910-934`): in $G_r(n, d)$ with $d \ge 1$ and
$d + 1 \le n$, with probability at least $1 - \exp(-\lfloor n/(d+1)\rfloor r^{d+1})$, $E_r$
contains all $d$-subsets of some $(d + 1)$-vertex clique $S$. -/
theorem prop1_dense_exists_clique_prob {n d : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hd : 1 ≤ d) (hdn : d + 1 ≤ n) :
    1 - Real.exp (-((n / (d + 1) : ℕ) : ℝ) * r ^ (d + 1)) ≤
      ∑ E : Finset (Finset (Fin n)),
        if ∃ S : Finset (Fin n), S.card = d + 1 ∧ Finset.powersetCard d S ⊆ E then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0 :=
  dense_randomHypergraph_exists_clique_prob hr0 hr1 hd hdn

/-- **Proposition 1, deterministic adaptive lower bound** (`main.tex:910-934`): averaging over
$G_r(n, d)$, placing the uniform distribution on the $d$-subsets of a $(d+1)$-clique whenever one
exists enforces expected test cost at least
$(1 - \exp(-\lfloor n/(d+1)\rfloor r^{d+1})) \cdot ((d + 1) p_s - 1) / 2$. -/
theorem prop1_dense_lower_bound {n d : ℕ} {r p_s : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd : 1 ≤ d) (hdn : d + 1 ≤ n)
    (hp : 1 / ((d + 1 : ℕ) : ℝ) ≤ p_s)
    (alg : Finset (Finset (Fin n)) → AdaptiveAlgorithm (Fin n))
    (prior : Finset (Finset (Fin n)) → HypergraphPrior (Fin n))
    (hprior : ∀ E, (∃ S : Finset (Fin n), S.card = d + 1 ∧ Finset.powersetCard d S ⊆ E) →
      ∃ (S : Finset (Fin n)) (_hS : S.card = d + 1) (_hSE : Finset.powersetCard d S ⊆ E)
        (hne : (Finset.powersetCard d S).Nonempty),
        prior E = uniformEdgesPMF (Finset.powersetCard d S) hne)
    (hsucc : ∀ E, (∃ S : Finset (Fin n), S.card = d + 1 ∧ Finset.powersetCard d S ⊆ E) →
      p_s ≤ adaptiveSuccessProb (prior E) (alg E)) :
    (1 - Real.exp (-((n / (d + 1) : ℕ) : ℝ) * r ^ (d + 1))) *
        ((((d + 1 : ℕ) : ℝ) * p_s - 1) / 2) ≤
      ∑ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal *
          adaptiveExpectedTests (prior E) (alg E) :=
  dense_randomHypergraph_expected_lower_bound hr0 hr1 hd hdn hp alg prior hprior hsucc

/-- **Proposition 1, randomized adaptive lower bound** (`main.tex:910-934`). -/
theorem prop1_dense_lower_bound_randomized {n d : ℕ} {R : Type*} [Fintype R] {r p_s : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd : 1 ≤ d) (hdn : d + 1 ≤ n)
    (hp : 1 / ((d + 1 : ℕ) : ℝ) ≤ p_s)
    (alg : Finset (Finset (Fin n)) → RandomizedAlgorithm (Fin n) R)
    (prior : Finset (Finset (Fin n)) → HypergraphPrior (Fin n))
    (hprior : ∀ E, (∃ S : Finset (Fin n), S.card = d + 1 ∧ Finset.powersetCard d S ⊆ E) →
      ∃ (S : Finset (Fin n)) (_hS : S.card = d + 1) (_hSE : Finset.powersetCard d S ⊆ E)
        (hne : (Finset.powersetCard d S).Nonempty),
        prior E = uniformEdgesPMF (Finset.powersetCard d S) hne)
    (hsucc : ∀ E, (∃ S : Finset (Fin n), S.card = d + 1 ∧ Finset.powersetCard d S ⊆ E) →
      p_s ≤ (alg E).successProb (prior E)) :
    (1 - Real.exp (-((n / (d + 1) : ℕ) : ℝ) * r ^ (d + 1))) *
        ((((d + 1 : ℕ) : ℝ) * p_s - 1) / 2) ≤
      ∑ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal *
          (alg E).expectedCost (prior E) :=
  dense_randomHypergraph_randomized_expected_lower_bound hr0 hr1 hd hdn hp alg prior hprior hsucc

/-- **Proposition 1, asymptotic optimality** (`main.tex:920-937`): when
$\lfloor n_k / (d_k + 1) \rfloor r_k^{d_k + 1} \to \infty$, the failure probability
$\delta_k = \exp(-\lfloor n_k / (d_k + 1) \rfloor r_k^{d_k + 1}) \to 0$, so the averaged expected
test lower bound is eventually at least $\frac{1}{4}((d_k + 1)p_s - 1) = \Omega(d_k) = \Omega(\mu)$,
matching Algorithm 1's $O(H(X) + d_k)$ upper bound. -/
theorem prop1_dense_asymptotic_optimality {ι : Type*} {l : Filter ι}
    {n d : ι → ℕ} {r : ι → ℝ} {p_s c : ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hd : ∀ᶠ i in l, 1 ≤ d i) (hdn : ∀ᶠ i in l, d i + 1 ≤ n i)
    (hp : ∀ᶠ i in l, 1 / ((d i + 1 : ℕ) : ℝ) ≤ p_s)
    (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hr_large : Tendsto (fun i ↦ ((n i / (d i + 1) : ℕ) : ℝ) * (r i) ^ (d i + 1)) l atTop)
    (alg : ∀ i, Finset (Finset (Fin (n i))) → AdaptiveAlgorithm (Fin (n i)))
    (prior : ∀ i, Finset (Finset (Fin (n i))) → HypergraphPrior (Fin (n i)))
    (hprior : ∀ i E,
      (∃ S : Finset (Fin (n i)), S.card = d i + 1 ∧ Finset.powersetCard (d i) S ⊆ E) →
      ∃ (S : Finset (Fin (n i))) (_hS : S.card = d i + 1)
        (_hSE : Finset.powersetCard (d i) S ⊆ E)
        (hne : (Finset.powersetCard (d i) S).Nonempty),
        prior i E = uniformEdgesPMF (Finset.powersetCard (d i) S) hne)
    (hsucc : ∀ i E,
      (∃ S : Finset (Fin (n i)), S.card = d i + 1 ∧ Finset.powersetCard (d i) S ⊆ E) →
      p_s ≤ adaptiveSuccessProb (prior i E) (alg i E)) :
    Tendsto (fun i ↦ Real.exp (-((n i / (d i + 1) : ℕ) : ℝ) * (r i) ^ (d i + 1))) l (𝓝 0) ∧
      (∀ᶠ i in l,
        ((((d i + 1 : ℕ) : ℝ) * p_s - 1) / 4) ≤
          ∑ E : Finset (Finset (Fin (n i))),
            (randomUniformHypergraphPMF (n i) (d i) (r i) (hr0 i) (hr1 i) E).toReal *
              adaptiveExpectedTests (prior i E) (alg i E)) ∧
      (∀ i E, 1 ≤ d i → (∀ e ∈ (prior i E).support, e.card = d i) →
        expectedInfected (prior i E) = (d i : ℝ) ∧
        adaptiveExpectedTests (prior i E) (greedyAdaptiveTree (prior i E) c) ≤
          priorEntropy (prior i E) / Real.logb 2 (1 / (1 - c)) + 1 +
            (d i : ℝ) / (1 - 2 * c)) := by
  have hdelta : Tendsto
      (fun i ↦ Real.exp (-((n i / (d i + 1) : ℕ) : ℝ) * (r i) ^ (d i + 1))) l (𝓝 0) := by
    have hneg : Tendsto
        (fun i ↦ -(((n i / (d i + 1) : ℕ) : ℝ) * (r i) ^ (d i + 1))) l atBot :=
      tendsto_neg_atTop_atBot.comp hr_large
    exact (Real.tendsto_exp_atBot.comp hneg).congr (fun i ↦ by dsimp; rw [neg_mul])
  refine ⟨hdelta, ?_, ?_⟩
  · have hhalf : ∀ᶠ i in l,
        Real.exp (-((n i / (d i + 1) : ℕ) : ℝ) * (r i) ^ (d i + 1)) ≤ 1 / 2 :=
      hdelta.eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [hd, hdn, hp, hhalf] with i hdi hdni hpi hdi_half
    have hlb := prop1_dense_lower_bound (hr0 i) (hr1 i) hdi hdni hpi (alg i) (prior i)
      (hprior i) (hsucc i)
    have hcoeff_nn : 0 ≤ (((d i + 1 : ℕ) : ℝ) * p_s - 1) / 2 := by
      have hd1_pos : (0 : ℝ) < ((d i + 1 : ℕ) : ℝ) := by positivity
      have hm := (div_le_iff₀' hd1_pos).mp hpi
      linarith
    have hmul : (1 / 2 : ℝ) * ((((d i + 1 : ℕ) : ℝ) * p_s - 1) / 2) ≤
        (1 - Real.exp (-((n i / (d i + 1) : ℕ) : ℝ) * (r i) ^ (d i + 1))) *
          ((((d i + 1 : ℕ) : ℝ) * p_s - 1) / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hcoeff_nn
    linarith
  · intro i E hdi hreg
    have hdi_pos : (0 : ℝ) < (d i : ℝ) := by exact_mod_cast hdi
    have h12c : 0 < 1 - 2 * c := by linarith
    have hmu : expectedInfected (prior i E) = (d i : ℝ) := by
      rw [eq_mu_double_counting]
      calc ∑ e : Finset (Fin (n i)), ((prior i E) e).toReal * (e.card : ℝ)
          = ∑ e : Finset (Fin (n i)), ((prior i E) e).toReal * (d i : ℝ) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            by_cases he : e ∈ (prior i E).support
            · rw [hreg e he]
            · have h0 : prior i E e = 0 := by simpa [PMF.mem_support_iff] using he
              simp [h0]
        _ = (d i : ℝ) := by rw [← Finset.sum_mul, (prior i E).sum_toReal_eq_one, one_mul]
    have hub := hypergraphExpectedCost_greedyAdaptiveTree_of_card_bounds (prior i E) hc0 hc1
      hdi_pos (f₂ := (d i : ℝ)) (fun e he ↦ ⟨by rw [hreg e he], by rw [hreg e he]⟩)
    have hsimp : ((d i : ℝ) / ((d i : ℝ) * (1 - 2 * c))) * expectedInfections (prior i E) =
        (d i : ℝ) / (1 - 2 * c) := by
      change ((d i : ℝ) / ((d i : ℝ) * (1 - 2 * c))) * expectedInfected (prior i E) = _
      rw [hmu]
      field_simp [hdi_pos.ne', h12c.ne']
    rw [hsimp] at hub
    exact ⟨hmu, hub⟩

end Prop1

/-! ### Proposition 2: Sparse Random Hypergraphs (`main.tex:940-1000`) -/

section Prop2

/-- **Proposition 2, zero-error correctness** (`main.tex:957`): the modified regular algorithm
`regularGreedyAdaptiveTree` achieves zero error on every $d$-regular hypergraph prior. -/
theorem prop2_modified_alg_zero_error {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (d : ℕ) (hreg : ∀ e ∈ 𝒟.support, e.card = d)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    adaptiveErrorProb 𝒟 (regularGreedyAdaptiveTree 𝒟 c) = 0 :=
  hypergraphErrorProb_regularGreedyAdaptiveTree_eq_zero 𝒟 d hreg hc0 hc1

/-- **Proposition 2, general $d$-regular expected-cost bound** (`main.tex:968`):
$\mathbb{E}[L] \le H(\mathcal{D}) / \log_2(1/(1-c)) + 1 + d/(1-2c)$. -/
theorem prop2_modified_alg_stage2_bound {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (d : ℕ) (hreg : ∀ e ∈ 𝒟.support, e.card = d)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    adaptiveExpectedTests 𝒟 (regularGreedyAdaptiveTree 𝒟 c) ≤
      priorEntropy 𝒟 / Real.logb 2 (1 / (1 - c)) + 1 + (d : ℝ) / (1 - 2 * c) :=
  hypergraphExpectedCost_regularGreedyAdaptiveTree_le 𝒟 d hreg hc0 hc1

/-- **Proposition 2, sparse Stage-2 expected-cost bound** (`main.tex:972`): if every subset $S$ of
size at most $\lfloor d / (1 - 2c) \rfloor$ contains at most $c'$ edges of $E$, then
$\mathbb{E}[L] \le H(\mathcal{D}) / \log_2(1/(1-c)) + 1 + c'$. -/
theorem prop2_modified_alg_stage2_sparse_bound {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (d c' : ℕ) (E : Finset (Finset V))
    (hreg : ∀ e ∈ 𝒟.support, e.card = d)
    (hE : (𝒟.support : Set (Finset V)) ⊆ (E : Set (Finset V)))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hsparse : ∀ S : Finset V, S.card ≤ Nat.floor ((d : ℝ) / (1 - 2 * c)) →
      (edgeSetIn E S).card ≤ c') :
    adaptiveExpectedTests 𝒟 (regularGreedyAdaptiveTree 𝒟 c) ≤
      priorEntropy 𝒟 / Real.logb 2 (1 / (1 - c)) + 1 + (c' : ℝ) :=
  hypergraphExpectedCost_regularGreedyAdaptiveTree_le_of_subsetEdgeSet_le 𝒟 d c' E hreg hE
    hc0 hc1 hsparse

/-- **Proposition 2, bad-event union bound** (`main.tex:981-991`): probability that some subset
of size at most $d / (1 - 2c)$ contains at least $c'$ edges of $G_r(n, d)$. -/
theorem prop2_sparse_bad_event_bound {n d c' : ℕ} {c r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc' : 1 ≤ c') (hc0 : 0 < c) (hc1 : c < 1 / 2) (hd : 1 ≤ d)
    (hkn : Nat.floor ((d : ℝ) / (1 - 2 * c)) ≤ n) (hC : 0 ≤ C)
    (hr_ub : r ≤ C * ((d : ℝ) / (n : ℝ)) ^ (2 * (d : ℝ) / ((c' : ℝ) * (1 - 2 * c)))) :
    let γ : ℝ := 1 / (1 - 2 * c)
    let ν : ℝ := (Real.exp 1 / (c' : ℝ)) ^ c'
    let κ : ℝ := Real.exp 1 * (Real.exp 1 / (1 - 2 * c)) ^ ((c' : ℝ) * (1 - 2 * c))
    ∑ E : Finset (Finset (Fin n)),
        (if ∃ S : Finset (Fin n),
            (S.card : ℝ) ≤ (d : ℝ) / (1 - 2 * c) ∧ c' ≤ (edgeSetIn E S).card then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) ≤
      ν * C ^ c' * (κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ)) :=
  sparse_randomHypergraph_bad_event_prob_of_r_le hr0 hr1 hc' hc0 hc1 hd hkn hC hr_ub

/-- **Proposition 2, bad-event $\epsilon_n \cdot d / (1 - 2c)$ bound** (`main.tex:995-996`). -/
theorem prop2_sparse_mul_bad_event_bound {n d c' : ℕ} {c r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc' : 1 ≤ c') (hc0 : 0 < c) (hc1 : c < 1 / 2) (hd : 1 ≤ d)
    (hkn : Nat.floor ((d : ℝ) / (1 - 2 * c)) ≤ n) (hC : 0 ≤ C)
    (hr_ub : r ≤ C * ((d : ℝ) / (n : ℝ)) ^ (2 * (d : ℝ) / ((c' : ℝ) * (1 - 2 * c)))) :
    let γ : ℝ := 1 / (1 - 2 * c)
    let ν : ℝ := (Real.exp 1 / (c' : ℝ)) ^ c'
    let κ : ℝ := Real.exp 1 * (Real.exp 1 / (1 - 2 * c)) ^ ((c' : ℝ) * (1 - 2 * c))
    γ * (d : ℝ) *
        (∑ E : Finset (Finset (Fin n)),
          if ∃ S : Finset (Fin n),
              (S.card : ℝ) ≤ (d : ℝ) / (1 - 2 * c) ∧ c' ≤ (edgeSetIn E S).card then
            (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) ≤
      ν * C ^ c' * γ * (2 * κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ)) :=
  sparse_randomHypergraph_mul_bad_event_prob_of_r_le hr0 hr1 hc' hc0 hc1 hd hkn hC hr_ub

/-- **Proposition 2, asymptotic vanishing of $\epsilon_n \cdot d / (1 - 2c)$** when $d / n \to 0$
(`main.tex:995-996`). -/
theorem prop2_sparse_bad_event_tendsto {ι : Type*} {l : Filter ι} {n d : ι → ℕ} {r : ι → ℝ}
    {c' : ℕ} {c C : ℝ} (hc' : 1 ≤ c') (hc0 : 0 < c) (hc1 : c < 1 / 2) (hC : 0 ≤ C)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) (hd : ∀ᶠ i in l, 1 ≤ d i)
    (hkn : ∀ᶠ i in l, Nat.floor ((d i : ℝ) / (1 - 2 * c)) ≤ n i)
    (hr_ub : ∀ᶠ i in l,
      r i ≤ C * ((d i : ℝ) / (n i : ℝ)) ^ (2 * (d i : ℝ) / ((c' : ℝ) * (1 - 2 * c))))
    (hratio : Tendsto (fun i ↦ (d i : ℝ) / (n i : ℝ)) l (𝓝 0)) :
    let γ : ℝ := 1 / (1 - 2 * c)
    Tendsto (fun i ↦ γ * (d i : ℝ) *
        ∑ E : Finset (Finset (Fin (n i))),
          if ∃ S : Finset (Fin (n i)),
              (S.card : ℝ) ≤ (d i : ℝ) / (1 - 2 * c) ∧ c' ≤ (edgeSetIn E S).card then
            (randomUniformHypergraphPMF (n i) (d i) (r i) (hr0 i) (hr1 i) E).toReal else 0)
      l (𝓝 0) :=
  tendsto_sparse_randomHypergraph_bad_event_prob_of_ratio_tendsto hc' hc0 hc1 hC hr0 hr1 hd hkn
    hr_ub hratio

/-- **Proposition 2, combined non-asymptotic averaged expected-cost bound** (`main.tex:940-997`):
averaging `regularGreedyAdaptiveTree (prior E) c` over $E \sim G_r(n, d)$ for any family of priors
supported on nonempty $E$ yields
$$\sum_E \Pr(E)\,\mathbb{E}[L \mid E] \le \frac{1}{\log_2(1/(1-c))} \sum_E \Pr(E)\,H(\mathcal{D}_E)
+ 1 + c' + \nu C^{c'} \gamma \left(\frac{2 \kappa d}{n}\right)^{\gamma d}.$$
-/
theorem prop2_sparse_expected_tests_bound {n d c' : ℕ} {c r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc' : 1 ≤ c') (hc0 : 0 < c) (hc1 : c < 1 / 2) (hd : 1 ≤ d)
    (hkn : Nat.floor ((d : ℝ) / (1 - 2 * c)) ≤ n) (hC : 0 ≤ C)
    (hr_ub : r ≤ C * ((d : ℝ) / (n : ℝ)) ^ (2 * (d : ℝ) / ((c' : ℝ) * (1 - 2 * c))))
    (prior : Finset (Finset (Fin n)) → HypergraphPrior (Fin n))
    (hsupp : ∀ E : Finset (Finset (Fin n)), E.Nonempty →
      E ⊆ Finset.powersetCard d Finset.univ →
      ((prior E).support : Set (Finset (Fin n))) ⊆ (E : Set (Finset (Fin n)))) :
    let γ : ℝ := 1 / (1 - 2 * c)
    let ν : ℝ := (Real.exp 1 / (c' : ℝ)) ^ c'
    let κ : ℝ := Real.exp 1 * (Real.exp 1 / (1 - 2 * c)) ^ ((c' : ℝ) * (1 - 2 * c))
    let costOn := fun E : Finset (Finset (Fin n)) ↦
      if E.Nonempty then adaptiveExpectedTests (prior E) (regularGreedyAdaptiveTree (prior E) c)
      else 0
    let entOn := fun E : Finset (Finset (Fin n)) ↦
      if E.Nonempty then priorEntropy (prior E) else 0
    ∑ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * costOn E ≤
      (1 / Real.logb 2 (1 / (1 - c))) *
          (∑ E : Finset (Finset (Fin n)),
            (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * entOn E) +
        1 + (c' : ℝ) + ν * C ^ c' * γ * (2 * κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ)) := by
  intro γ ν κ costOn entOn
  have h12c : 0 < 1 - 2 * c := by linarith
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hc'_nn : (0 : ℝ) ≤ (c' : ℝ) := Nat.cast_nonneg c'
  let bad := fun E : Finset (Finset (Fin n)) ↦
    ∃ S : Finset (Fin n), (S.card : ℝ) ≤ (d : ℝ) / (1 - 2 * c) ∧ c' ≤ (edgeSetIn E S).card
  have hpt : ∀ E : Finset (Finset (Fin n)),
      (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * costOn E ≤
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal *
          (entOn E / Real.logb 2 (1 / (1 - c)) + 1 + (c' : ℝ)) +
        γ * (d : ℝ) *
          (if bad E then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) := by
    intro E
    by_cases hE_sub : E ⊆ Finset.powersetCard d Finset.univ
    · by_cases hE_ne : E.Nonempty
      · have hsuppE := hsupp E hE_ne hE_sub
        have hregE : ∀ e ∈ (prior E).support, e.card = d := fun e he ↦
          (Finset.mem_powersetCard.mp (hE_sub (Finset.mem_coe.mp (hsuppE he)))).2
        by_cases hbad : bad E
        · have hbound := prop2_modified_alg_stage2_bound (prior E) d hregE hc0 hc1
          have hγ_eq : (d : ℝ) / (1 - 2 * c) = γ * (d : ℝ) := by
            dsimp only [γ]; ring
          have hcost_le : costOn E ≤
              (entOn E / Real.logb 2 (1 / (1 - c)) + 1 + (c' : ℝ)) + γ * (d : ℝ) := by
            dsimp only [costOn, entOn]
            simp only [hE_ne, ↓reduceIte]
            linarith
          have hmul := mul_le_mul_of_nonneg_left hcost_le
            (ENNReal.toReal_nonneg : 0 ≤ (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal)
          simp only [hbad, ↓reduceIte]
          linarith
        · have hsparse : ∀ S : Finset (Fin n),
              S.card ≤ Nat.floor ((d : ℝ) / (1 - 2 * c)) →
              (edgeSetIn E S).card ≤ c' := fun S hS ↦ by
            have hS_real : (S.card : ℝ) ≤ (d : ℝ) / (1 - 2 * c) :=
              (Nat.cast_le.mpr hS).trans (Nat.floor_le (div_nonneg hd_nn h12c.le))
            by_contra hgt
            exact hbad ⟨S, hS_real, (Nat.lt_of_not_le hgt).le⟩
          have hbound := prop2_modified_alg_stage2_sparse_bound (prior E) d c' E hregE hsuppE
            hc0 hc1 hsparse
          have hcost_le : costOn E ≤ entOn E / Real.logb 2 (1 / (1 - c)) + 1 + (c' : ℝ) := by
            dsimp only [costOn, entOn]
            simpa [hE_ne] using hbound
          have hmul := mul_le_mul_of_nonneg_left hcost_le
            (ENNReal.toReal_nonneg : 0 ≤ (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal)
          simp only [hbad, ↓reduceIte, mul_zero, add_zero]
          exact hmul
      · have hcost0 : costOn E = 0 := by simp [costOn, hE_ne]
        have hent0 : entOn E = 0 := by simp [entOn, hE_ne]
        rw [hcost0, hent0, mul_zero, zero_div, zero_add]
        have h1 : 0 ≤ (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * (1 + (c' : ℝ)) :=
          mul_nonneg ENNReal.toReal_nonneg (by linarith)
        have h2 : 0 ≤ γ * (d : ℝ) *
            (if bad E then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) :=
          mul_nonneg (mul_nonneg (by dsimp only [γ]; positivity) hd_nn)
            (by split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl)
        linarith
    · have h0 : (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal = 0 := by
        rw [randomUniformHypergraphPMF_apply_of_not_subset n d r hr0 hr1 hE_sub,
          ENNReal.toReal_zero]
      simp [h0]
  have hsum_le :
      ∑ E : Finset (Finset (Fin n)),
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * costOn E ≤
        ∑ E : Finset (Finset (Fin n)),
          ((randomUniformHypergraphPMF n d r hr0 hr1 E).toReal *
              (entOn E / Real.logb 2 (1 / (1 - c)) + 1 + (c' : ℝ)) +
            γ * (d : ℝ) *
              (if bad E then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0)) :=
    Finset.sum_le_sum fun E _ ↦ hpt E
  rw [Finset.sum_add_distrib] at hsum_le
  have hsplit1 :
      ∑ E : Finset (Finset (Fin n)),
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal *
            (entOn E / Real.logb 2 (1 / (1 - c)) + 1 + (c' : ℝ)) =
        (1 / Real.logb 2 (1 / (1 - c))) *
            (∑ E : Finset (Finset (Fin n)),
              (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * entOn E) +
          1 + (c' : ℝ) := by
    have hterm : ∀ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal *
            (entOn E / Real.logb 2 (1 / (1 - c)) + 1 + (c' : ℝ)) =
          (1 / Real.logb 2 (1 / (1 - c))) *
              ((randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * entOn E) +
            (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * (1 + (c' : ℝ)) := fun E ↦ by ring
    rw [Finset.sum_congr rfl fun E _ ↦ hterm E, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, (randomUniformHypergraphPMF n d r hr0 hr1).sum_toReal_eq_one, one_mul]
    ring
  have hsplit2 :
      ∑ E : Finset (Finset (Fin n)),
          γ * (d : ℝ) *
            (if bad E then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) =
        γ * (d : ℝ) *
          ∑ E : Finset (Finset (Fin n)),
            if bad E then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0 := by
    rw [← Finset.mul_sum]
  have hbad_bound := prop2_sparse_mul_bad_event_bound hr0 hr1 hc' hc0 hc1 hd hkn hC hr_ub
  rw [hsplit1, hsplit2] at hsum_le
  linarith

/-- **Proposition 2, bounded-$d$ $O(H(X))$ regime** (`main.tex:968, 1015`): when $d \le D$ and
averaged entropy satisfies $h_0 \le \sum_E \Pr(E) H(\mathcal{D}_E)$ with $0 < h_0$, the
expected test cost of `regularGreedyAdaptiveTree` is at most
$(1/\log_2(1/(1-c)) + (1 + D/(1-2c))/h_0) \cdot \sum_E \Pr(E) H(\mathcal{D}_E) = O(H(X))$. -/
theorem prop2_sparse_bounded_d_O_H {n d D : ℕ} {c r h₀ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc0 : 0 < c) (hc1 : c < 1 / 2) (hd : d ≤ D) (hh₀ : 0 < h₀)
    (prior : Finset (Finset (Fin n)) → HypergraphPrior (Fin n))
    (hsupp : ∀ E : Finset (Finset (Fin n)), E.Nonempty →
      E ⊆ Finset.powersetCard d Finset.univ →
      ((prior E).support : Set (Finset (Fin n))) ⊆ (E : Set (Finset (Fin n))))
    (hH_lb : h₀ ≤ ∑ E : Finset (Finset (Fin n)),
      (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal *
        (if E.Nonempty then priorEntropy (prior E) else 0)) :
    let costOn := fun E : Finset (Finset (Fin n)) ↦
      if E.Nonempty then adaptiveExpectedTests (prior E) (regularGreedyAdaptiveTree (prior E) c)
      else 0
    let entOn := fun E : Finset (Finset (Fin n)) ↦
      if E.Nonempty then priorEntropy (prior E) else 0
    ∑ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * costOn E ≤
      (1 / Real.logb 2 (1 / (1 - c)) + (1 + (D : ℝ) / (1 - 2 * c)) / h₀) *
        (∑ E : Finset (Finset (Fin n)),
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * entOn E) := by
  intro costOn entOn
  have h12c : 0 < 1 - 2 * c := by linarith
  have hpt : ∀ E : Finset (Finset (Fin n)),
      (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * costOn E ≤
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal *
          (entOn E / Real.logb 2 (1 / (1 - c)) + 1 + (D : ℝ) / (1 - 2 * c)) := by
    intro E
    by_cases hE_sub : E ⊆ Finset.powersetCard d Finset.univ
    · by_cases hE_ne : E.Nonempty
      · have hregE : ∀ e ∈ (prior E).support, e.card = d := fun e he ↦
          (Finset.mem_powersetCard.mp (hE_sub (Finset.mem_coe.mp (hsupp E hE_ne hE_sub he)))).2
        have hb := prop2_modified_alg_stage2_bound (prior E) d hregE hc0 hc1
        have hdD : (d : ℝ) / (1 - 2 * c) ≤ (D : ℝ) / (1 - 2 * c) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hd) h12c.le
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        dsimp only [costOn, entOn]
        simp only [hE_ne, ↓reduceIte]
        linarith
      · have hcost0 : costOn E = 0 := by simp [costOn, hE_ne]
        have hent0 : entOn E = 0 := by simp [entOn, hE_ne]
        rw [hcost0, hent0, mul_zero, zero_div, zero_add]
        exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
    · have h0 : (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal = 0 := by
        rw [randomUniformHypergraphPMF_apply_of_not_subset n d r hr0 hr1 hE_sub,
          ENNReal.toReal_zero]
      simp [h0]
  have hsum :
      ∑ E : Finset (Finset (Fin n)),
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * costOn E ≤
        (1 / Real.logb 2 (1 / (1 - c))) *
            (∑ E : Finset (Finset (Fin n)),
              (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * entOn E) +
          (1 + (D : ℝ) / (1 - 2 * c)) := by
    refine (Finset.sum_le_sum fun E _ ↦ hpt E).trans_eq ?_
    have hterm : ∀ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal *
            (entOn E / Real.logb 2 (1 / (1 - c)) + 1 + (D : ℝ) / (1 - 2 * c)) =
          (1 / Real.logb 2 (1 / (1 - c))) *
              ((randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * entOn E) +
            (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal *
              (1 + (D : ℝ) / (1 - 2 * c)) := fun E ↦ by ring
    rw [Finset.sum_congr rfl fun E _ ↦ hterm E, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, (randomUniformHypergraphPMF n d r hr0 hr1).sum_toReal_eq_one, one_mul]
  let avgH := ∑ E : Finset (Finset (Fin n)),
    (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * entOn E
  have hconst : 1 + (D : ℝ) / (1 - 2 * c) ≤ ((1 + (D : ℝ) / (1 - 2 * c)) / h₀) * avgH := by
    have hmul : 1 ≤ avgH / h₀ := (one_le_div hh₀).mpr hH_lb
    have hnn : 0 ≤ 1 + (D : ℝ) / (1 - 2 * c) := by positivity
    calc 1 + (D : ℝ) / (1 - 2 * c)
        ≤ (1 + (D : ℝ) / (1 - 2 * c)) * (avgH / h₀) := le_mul_of_one_le_right hnn hmul
      _ = ((1 + (D : ℝ) / (1 - 2 * c)) / h₀) * avgH := by ring
  change _ ≤ (1 / Real.logb 2 (1 / (1 - c)) + (1 + (D : ℝ) / (1 - 2 * c)) / h₀) * avgH
  linarith

/-- **Proposition 2, asymptotic $O(H(X))$ optimality when $d / n \to 0$** (`main.tex:942, 997`):
whenever $d_i / n_i \to 0$, $r_i \le C (d_i / n_i)^{c_r d_i}$ with $c_r = 2 / (c'(1 - 2c))$, and
the averaged entropy is $\Omega(1)$ ($h_0 \le \mathbb{E}[H(\mathcal{D}_E)]$, $0 < h_0$),
eventually the averaged expected cost of `regularGreedyAdaptiveTree` is at most
$(1/\log_2(1/(1-c)) + (2 + c')/h_0) \cdot \mathbb{E}[H(\mathcal{D}_E)] = O(H(X))$. -/
theorem prop2_sparse_asymptotic_O_H {ι : Type*} {l : Filter ι} {n d : ι → ℕ} {r : ι → ℝ}
    {c' : ℕ} {c C h₀ : ℝ} (hc' : 1 ≤ c') (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hC : 0 ≤ C) (hh₀ : 0 < h₀)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hd : ∀ᶠ i in l, 1 ≤ d i)
    (hkn : ∀ᶠ i in l, Nat.floor ((d i : ℝ) / (1 - 2 * c)) ≤ n i)
    (hr_ub : ∀ᶠ i in l,
      r i ≤ C * ((d i : ℝ) / (n i : ℝ)) ^ (2 * (d i : ℝ) / ((c' : ℝ) * (1 - 2 * c))))
    (hratio : Tendsto (fun i ↦ (d i : ℝ) / (n i : ℝ)) l (𝓝 0))
    (prior : ∀ i, Finset (Finset (Fin (n i))) → HypergraphPrior (Fin (n i)))
    (hsupp : ∀ i (E : Finset (Finset (Fin (n i)))), E.Nonempty →
      E ⊆ Finset.powersetCard (d i) Finset.univ →
      ((prior i E).support : Set (Finset (Fin (n i)))) ⊆ (E : Set (Finset (Fin (n i)))))
    (hH_lb : ∀ᶠ i in l, h₀ ≤ ∑ E : Finset (Finset (Fin (n i))),
      (randomUniformHypergraphPMF (n i) (d i) (r i) (hr0 i) (hr1 i) E).toReal *
        (if E.Nonempty then priorEntropy (prior i E) else 0)) :
    ∀ᶠ i in l,
      let costOn := fun E : Finset (Finset (Fin (n i))) ↦
        if E.Nonempty then
          adaptiveExpectedTests (prior i E) (regularGreedyAdaptiveTree (prior i E) c)
        else 0
      let entOn := fun E : Finset (Finset (Fin (n i))) ↦
        if E.Nonempty then priorEntropy (prior i E) else 0
      ∑ E : Finset (Finset (Fin (n i))),
          (randomUniformHypergraphPMF (n i) (d i) (r i) (hr0 i) (hr1 i) E).toReal * costOn E ≤
        (1 / Real.logb 2 (1 / (1 - c)) + (2 + (c' : ℝ)) / h₀) *
          (∑ E : Finset (Finset (Fin (n i))),
            (randomUniformHypergraphPMF (n i) (d i) (r i) (hr0 i) (hr1 i) E).toReal * entOn E) := by
  let γ : ℝ := 1 / (1 - 2 * c)
  let ν : ℝ := (Real.exp 1 / (c' : ℝ)) ^ c'
  let κ : ℝ := Real.exp 1 * (Real.exp 1 / (1 - 2 * c)) ^ ((c' : ℝ) * (1 - 2 * c))
  have h12c : 0 < 1 - 2 * c := by linarith
  have hγ_ge : 1 ≤ γ := (one_lt_one_div h12c (by linarith)).le
  have hscaled : Tendsto (fun i ↦ 2 * κ * ((d i : ℝ) / (n i : ℝ))) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hratio
  have herr_lim : Tendsto
      (fun i ↦ ν * C ^ c' * γ * (2 * κ * (d i : ℝ) / (n i : ℝ)) ^ (γ * (d i : ℝ))) l (𝓝 0) := by
    have htop : Tendsto
        (fun i ↦ ν * C ^ c' * γ * (2 * κ * ((d i : ℝ) / (n i : ℝ)))) l (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hscaled
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hd, hscaled.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with
      i hdi hlei
    have hrpow : (2 * κ * (d i : ℝ) / (n i : ℝ)) ^ (γ * (d i : ℝ)) ≤
        2 * κ * ((d i : ℝ) / (n i : ℝ)) := by
      rw [show 2 * κ * (d i : ℝ) / (n i : ℝ) = 2 * κ * ((d i : ℝ) / (n i : ℝ)) by ring]
      exact Real.rpow_le_self_of_le_one (by positivity) hlei
        (one_le_mul_of_one_le_of_one_le hγ_ge (by exact_mod_cast hdi))
    exact mul_le_mul_of_nonneg_left hrpow (by positivity)
  filter_upwards [hd, hkn, hr_ub, hH_lb,
    herr_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with
    i hdi hkni hrubi hHi herr1
  have hbound := prop2_sparse_expected_tests_bound (hr0 i) (hr1 i) hc' hc0 hc1 hdi hkni hC
    hrubi (prior i) (hsupp i)
  dsimp only at hbound ⊢
  let avgH := ∑ E : Finset (Finset (Fin (n i))),
    (randomUniformHypergraphPMF (n i) (d i) (r i) (hr0 i) (hr1 i) E).toReal *
      (if E.Nonempty then priorEntropy (prior i E) else 0)
  have hconst : 2 + (c' : ℝ) ≤ ((2 + (c' : ℝ)) / h₀) * avgH := by
    have hmul : 1 ≤ avgH / h₀ := (one_le_div hh₀).mpr hHi
    have hnn : 0 ≤ 2 + (c' : ℝ) := by positivity
    calc 2 + (c' : ℝ) ≤ (2 + (c' : ℝ)) * (avgH / h₀) := le_mul_of_one_le_right hnn hmul
      _ = ((2 + (c' : ℝ)) / h₀) * avgH := by ring
  have htail : ν * C ^ c' * γ * (2 * κ * (d i : ℝ) / (n i : ℝ)) ^ (γ * (d i : ℝ)) ≤ 1 := herr1
  linarith

end Prop2

/-! ### Sparsity Regimes (`main.tex:1002-1006`) and Remark (`main.tex:1010-1016`) -/

section SparsityAndRemark

/-- **Sparsity regime $0 < c_r < 1$** (`main.tex:1002-1003`): when $r_i \ge C (d_i / n_i)^{c_r d_i}$
with $C > 0$, $0 < c_r < 1$, and $d_i / n_i \to 0$, the expected number of hyperedges satisfies
$\mathbb{E}[|E_r|] \ge C (n_i / d_i)^{(1 - c_r) d_i} \to \infty$. -/
theorem sec6_sparsity_regime_infinite {ι : Type*} {l : Filter ι} {n d : ι → ℕ} {r : ι → ℝ}
    {c_r C : ℝ} (hC : 0 < C) (hcr : c_r < 1)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hd : ∀ᶠ i in l, 1 ≤ d i) (hdn : ∀ᶠ i in l, d i ≤ n i)
    (hr_lb : ∀ᶠ i in l, C * ((d i : ℝ) / (n i : ℝ)) ^ (c_r * (d i : ℝ)) ≤ r i)
    (hratio : Tendsto (fun i ↦ (d i : ℝ) / (n i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∑ E : Finset (Finset (Fin (n i))),
        (randomUniformHypergraphPMF (n i) (d i) (r i) (hr0 i) (hr1 i) E).toReal *
          (E.card : ℝ)) l atTop := by
  have hinv_top : Tendsto (fun i ↦ (n i : ℝ) / (d i : ℝ)) l atTop := by
    have hpos : ∀ᶠ i in l, 0 < (d i : ℝ) / (n i : ℝ) := by
      filter_upwards [hd, hdn] with i hdi hdni
      exact div_pos (by exact_mod_cast hdi) (by exact_mod_cast hdi.trans hdni)
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_iff.mpr ⟨hratio, hpos⟩)
    refine hinv.congr' ?_
    filter_upwards [hd, hdn] with i _ _
    simp only [Pi.inv_apply, inv_div]
  have hrpow_top : Tendsto (fun i ↦ C * ((n i : ℝ) / (d i : ℝ)) ^ (1 - c_r)) l atTop :=
    Tendsto.const_mul_atTop hC
      (tendsto_rpow_atTop (by linarith : 0 < 1 - c_r) |>.comp hinv_top)
  refine tendsto_atTop_mono' l ?_ hrpow_top
  filter_upwards [hd, hdn, hr_lb] with i hdi hdni hri
  have hge := expected_card_randomUniformHypergraph_ge_of_r_ge (hr0 i) (hr1 i) hdi hdni hC.le hri
  have hnd1 : 1 ≤ (n i : ℝ) / (d i : ℝ) :=
    (one_le_div (by exact_mod_cast hdi)).mpr (by exact_mod_cast hdni)
  have hexp_le : 1 - c_r ≤ (1 - c_r) * (d i : ℝ) :=
    le_mul_of_one_le_right (by linarith) (by exact_mod_cast hdi)
  have hrpow_le : ((n i : ℝ) / (d i : ℝ)) ^ (1 - c_r) ≤
      ((n i : ℝ) / (d i : ℝ)) ^ ((1 - c_r) * (d i : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hnd1 hexp_le
  exact (mul_le_mul_of_nonneg_left hrpow_le hC.le).trans hge

/-- **Sparsity regime $c_r > 1$** (`main.tex:1004`): when $r_i \le C (d_i / n_i)^{c_r d_i}$
with $c_r > 1$ and $d_i / n_i \to 0$, the expected number of hyperedges satisfies
$\mathbb{E}[|E_r|] \le C (e (d_i / n_i)^{c_r - 1})^{d_i} \to 0$. -/
theorem sec6_sparsity_regime_empty {ι : Type*} {l : Filter ι} {n d : ι → ℕ} {r : ι → ℝ}
    {c_r C : ℝ} (hC : 0 ≤ C) (hcr : 1 < c_r)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hd : ∀ᶠ i in l, 1 ≤ d i) (hdn : ∀ᶠ i in l, d i ≤ n i)
    (hr_ub : ∀ᶠ i in l, r i ≤ C * ((d i : ℝ) / (n i : ℝ)) ^ (c_r * (d i : ℝ)))
    (hratio : Tendsto (fun i ↦ (d i : ℝ) / (n i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∑ E : Finset (Finset (Fin (n i))),
        (randomUniformHypergraphPMF (n i) (d i) (r i) (hr0 i) (hr1 i) E).toReal *
          (E.card : ℝ)) l (𝓝 0) := by
  have hbase_lim : Tendsto (fun i ↦ Real.exp 1 * ((d i : ℝ) / (n i : ℝ)) ^ (c_r - 1)) l (𝓝 0) := by
    have hrpow_lim : Tendsto (fun i ↦ ((d i : ℝ) / (n i : ℝ)) ^ (c_r - 1)) l (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (c_r - 1) = 0 := Real.zero_rpow (by linarith)
      rw [← h0]
      exact (Real.continuousAt_rpow_const (0 : ℝ) (c_r - 1) (Or.inr (by linarith))).tendsto.comp
        hratio
    simpa using tendsto_const_nhds.mul hrpow_lim
  have htop : Tendsto (fun i ↦ C * (Real.exp 1 * ((d i : ℝ) / (n i : ℝ)) ^ (c_r - 1))) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hbase_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) ?_
  filter_upwards [hd, hdn, hr_ub,
    hbase_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hdi hdni hri hle1
  have hle := expected_card_randomUniformHypergraph_le_of_r_le (hr0 i) (hr1 i) hdi hdni hC hri
  have hbase_nn : 0 ≤ Real.exp 1 * ((d i : ℝ) / (n i : ℝ)) ^ (c_r - 1) := by positivity
  have hpow_le : (Real.exp 1 * ((d i : ℝ) / (n i : ℝ)) ^ (c_r - 1)) ^ (d i) ≤
      Real.exp 1 * ((d i : ℝ) / (n i : ℝ)) ^ (c_r - 1) :=
    pow_le_of_le_one hbase_nn hle1 (by omega)
  exact hle.trans (mul_le_mul_of_nonneg_left hpow_le hC)

/-- **Case-1 disproof for the Remark at `main.tex:1010-1016`** (`arXiv:2412.17751v2`): at
$n = 2m$, $d = m$ ($\alpha = 1/2$), and $c_r = 1/2 \ge 0$, the expected number of hyperedges
satisfies $\mathbb{E}[|E_r|] \ge 2^{m/2}$, refuting the literal claim that $d = \alpha n$
makes $\mathbb{E}[|E_r|] \to 0$ "as long as $c_r \ge 0$". -/
theorem remark_linear_d_counterexample {m : ℕ} (hm : 1 ≤ m) :
    let r : ℝ := ((m : ℝ) / ((2 * m : ℕ) : ℝ)) ^ ((1 / 2 : ℝ) * (m : ℝ))
    ∃ (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
      (2 : ℝ) ^ ((m : ℝ) / 2) ≤
        ∑ E : Finset (Finset (Fin (2 * m))),
          (randomUniformHypergraphPMF (2 * m) m r hr0 hr1 E).toReal * (E.card : ℝ) :=
  expected_card_randomUniformHypergraph_linear_counterexample hm

/-- Divergence $\mathbb{E}[|E_r|] \to \infty$ in the linear-size counterexample
`remark_linear_d_counterexample`. -/
theorem remark_linear_d_counterexample_tendsto :
    let r : ℕ → ℝ := fun m ↦ ((m : ℝ) / ((2 * m : ℕ) : ℝ)) ^ ((1 / 2 : ℝ) * (m : ℝ))
    ∀ (hr0 : ∀ m, 0 ≤ r m) (hr1 : ∀ m, r m ≤ 1),
      Tendsto (fun m : ℕ ↦ ∑ E : Finset (Finset (Fin (2 * m))),
          (randomUniformHypergraphPMF (2 * m) m (r m) (hr0 m) (hr1 m) E).toReal * (E.card : ℝ))
        atTop atTop :=
  tendsto_expected_card_randomUniformHypergraph_linear_counterexample

/-- **Sharp repaired Remark (`main.tex:1010-1016`)**: when $d \ge \alpha n$ with $0 < \alpha \le 1$,
$r \le C \alpha^{c_r d}$, and $e \alpha^{c_r - 1} < 1$, both $\mathbb{E}[|E_r|]$ and
$\Pr(|E_r| \ge 1)$ are bounded by $C (e \alpha^{c_r - 1})^d$. -/
theorem remark_linear_d_repaired {n d : ℕ} {r α c_r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd : 1 ≤ d) (hα0 : 0 < α) (hC : 0 ≤ C)
    (hα_le : α * (n : ℝ) ≤ (d : ℝ)) (hr_ub : r ≤ C * α ^ (c_r * (d : ℝ))) :
    ∑ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * (E.card : ℝ) ≤
      C * (Real.exp 1 * α ^ (c_r - 1)) ^ d :=
  expected_card_randomUniformHypergraph_linear_le_of_alpha_le hr0 hr1 hd hα0 hC hα_le hr_ub

/-- **Exponential vanishing in the repaired Remark (`main.tex:1010-1016`)**: under
$e \alpha^{c_r - 1} < 1$ and $d_i \to \infty$ with $d_i \ge \alpha n_i$,
$\Pr(|E_r| \ge 1) \to 0$. -/
theorem remark_linear_d_repaired_tendsto {ι : Type*} {l : Filter ι}
    {n d : ι → ℕ} {r : ι → ℝ} {α c_r C : ℝ}
    (hα0 : 0 < α) (hC : 0 ≤ C) (hthr : Real.exp 1 * α ^ (c_r - 1) < 1)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) (hd : ∀ᶠ i in l, 1 ≤ d i)
    (hα_le : ∀ᶠ i in l, α * (n i : ℝ) ≤ (d i : ℝ))
    (hr_ub : ∀ᶠ i in l, r i ≤ C * α ^ (c_r * (d i : ℝ)))
    (hd_top : Tendsto d l atTop) :
    Tendsto (fun i ↦ ∑ E : Finset (Finset (Fin (n i))),
        if 1 ≤ E.card then (randomUniformHypergraphPMF (n i) (d i) (r i) (hr0 i) (hr1 i) E).toReal
        else 0) l (𝓝 0) :=
  tendsto_prob_nonempty_randomUniformHypergraph_linear_zero hα0 hC hthr hr0 hr1 hd hα_le hr_ub
    hd_top

end SparsityAndRemark

/-! ### Non-vacuity Witness for Section 6 -/

/-- Non-degenerate witness instantiating all main Section 6 constructions on concrete parameters:
1. `highProbPrior 3`: $H = \log_2 3$, $\mu = 2$, adaptive lower bound $(3 p_s - 1)/2$;
2. `bigGraphPrior 2`: $\mu = 3/2$, $H = 5/2$, zero-error recovery in $\le 6$ tests;
3. `nestedPrior 4`: $\mu = 5/2$, zero-error binary search in $\le 2$ tests;
4. Dense random hypergraph $G_{1/2}(4, 2)$: $\mathbb{E}[|E_r|] = 3$ and positive clique probability;
5. Sparse regular algorithm `regularGreedyAdaptiveTree` at $c = 1/4$: zero error on
   `highProbPrior 3`.
-/
theorem part1_sec6_nonvacuity_witness :
    (priorEntropy (highProbPrior 3 (by decide)) = Real.logb 2 3 ∧
      expectedInfected (highProbPrior 3 (by decide)) = 2 ∧
      ∀ T : AdaptiveAlgorithm (Fin 3),
        (3 * adaptiveSuccessProb (highProbPrior 3 (by decide)) T - 1) / 2 ≤
          adaptiveExpectedTests (highProbPrior 3 (by decide)) T) ∧
    (expectedInfected (bigGraphPrior 2 (by decide)) = 3 / 2 ∧
      priorEntropy (bigGraphPrior 2 (by decide)) = 5 / 2 ∧
      adaptiveErrorProb (bigGraphPrior 2 (by decide)) (bigGraphTree 2 (by decide)) = 0 ∧
      adaptiveExpectedTests (bigGraphPrior 2 (by decide)) (bigGraphTree 2 (by decide)) ≤ 6) ∧
    (expectedInfected (nestedPrior 4 (by decide)) = 5 / 2 ∧
      adaptiveErrorProb (nestedPrior 4 (by decide)) (binarySearchPrefixTree 4 (by decide)) = 0 ∧
      adaptiveExpectedTests (nestedPrior 4 (by decide)) (binarySearchPrefixTree 4 (by decide)) ≤
        2) ∧
    (∃ (hr0 : (0 : ℝ) ≤ 1 / 2) (hr1 : (1 / 2 : ℝ) ≤ 1),
      (∑ E : Finset (Finset (Fin 4)),
        (randomUniformHypergraphPMF 4 2 (1 / 2) hr0 hr1 E).toReal * (E.card : ℝ)) = 3 ∧
      0 < 1 - Real.exp (-((4 / (2 + 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 + 1))) ∧
    adaptiveErrorProb (highProbPrior 3 (by decide))
      (regularGreedyAdaptiveTree (highProbPrior 3 (by decide)) (1 / 4)) = 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa using highProbPrior_entropy 3 (by decide)
  · rw [highProbPrior_expectedInfected 3 (by decide)]; norm_num
  · intro T; simpa using claim_AppendixB 3 (by decide) T
  · rw [bigGraphPrior_expectedInfected 2 (by decide)]; norm_num
  · rw [bigGraphPrior_entropy 2 (by decide), show ((2 : ℕ) : ℝ) = 2 by norm_num,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  · obtain ⟨herr, _, hexp⟩ := bigGraphPrior_upper_bound 2 (by decide)
    exact ⟨herr, hexp.trans (by norm_num)⟩
  · rw [example_nested_mu 4 (by decide)]; norm_num
  · exact (example_nested_binary_search 4 (by decide)).1
  · exact (example_nested_binary_search 4 (by decide)).2.trans
      (by norm_num [show Nat.clog 2 4 = 2 by decide])
  · obtain ⟨hr0, hr1, hexp, _, hpos, _⟩ := exists_randomUniformHypergraph_witness
    exact ⟨hr0, hr1, hexp, hpos⟩
  · refine prop2_modified_alg_zero_error (highProbPrior 3 (by decide)) 2 ?_ (by norm_num)
      (by norm_num)
    intro e he
    rw [highProbPrior_def, uniformEdgesPMF_support, Finset.mem_coe, highProbEdges_def] at he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    simp

end Papers.arxiv_2412_17751
