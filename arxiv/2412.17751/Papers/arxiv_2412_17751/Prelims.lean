module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hesam Nikpey, Saswati Sarkar, Shirin Saeedi
   Bidokhti, "Group Testing with General Correlation Using Hypergraphs", arXiv:2412.17751 (v1),
   https://arxiv.org/abs/2412.17751. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17751.Defs

/-!
# Preliminaries and Section 2 Results for `arxiv-2412.17751`

Formalizes Sections 2.1--2.3 of Hesam Nikpey, Saswati Sarkar, and Shirin Saeedi Bidokhti,
*"Group Testing with General Correlation Using Hypergraphs"* (`arXiv:2412.17751v1`,
`main.tex:137-272`):

1. Basic hypergraph identities: Equation `\eqref{eq:mu}` (`eq_mu_double_counting`), vertex removal
   weight drop (`subsetMass_erase_single`), and full verification of Figure 1 (`fig:hypgraph`,
   `main.tex:146-148, 234-239`).
2. Prior models as special cases (§2.2, `main.tex:213-231`): independent Bernoulli prior formulas
   (`independentPrior_nodeProb`, `independentPrior_expectedInfected`,
   `independentPrior_entropy_formula`) and Nikolopoulos et al. family-structured prior formula
   (`familyPrior_pmf_formula`, `familyPrior_nodeProb`, `familyPrior_expectedInfected`).
3. Preliminaries (§2.3, `main.tex:245-270`):
   - Theorem 2.1 (`thm:LCH`, `main.tex:248-253`): counterexample to the literal
     $L \ge (1 - \varepsilon) H(X)$ lower bound (`thm_LCH_lower_bound_counterexample`), strict
     discrepancy between `marginalLogSum` and true Shannon entropy
     (`thm_LCH_entropy_formula_discrepancy`), sharp zero-error and Fano lower bounds
     (`thm_LCH_zero_error_lower_bound`, `thm_LCH_fano_lower_bound`), and zero-error adaptive upper
     bound (`thm_LCH_adaptive_upper_bound`) proving $\mathbb{E}[L] \le 2 H_2(X) + 4 \mu + 1$ and
     $\mathbb{E}[L] \le 2 \sum_v (-p_v \log_2 p_v) + 4 \mu + 1$.
   - Theorem 2.2 (`theorem:lowerbound`, `main.tex:259-265`): unbounded-gap counterexample to the
     literal $L \ge (1 - \varepsilon) H(X)$ bound (`theorem_lowerbound_unbounded_counterexample`),
     sharp zero-error lower bounds (`theorem_lowerbound_zero_error`,
     `theorem_lowerbound_zero_error_randomized`), general variable-length Fano lower bounds for
     deterministic adaptive, sharp $|E|-1$, randomized adaptive, non-adaptive, and uniform-prior
     settings.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2412_17751

open ProbabilityTheory InformationTheory QueryComplexity

/-! ### Section 2.1: Basic hypergraph identities and Figure 1 verification -/

/-- Double-counting identity for Equation `\eqref{eq:mu}` (`main.tex:157-160`):
$\mu = \sum_{v \in V} p_v = \sum_{e} p(e) |e|$. -/
theorem eq_mu_double_counting {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) :
    expectedInfected 𝒟 = ∑ e : Finset V, (𝒟 e).toReal * (e.card : ℝ) :=
  ProbabilityTheory.expectedInfections_eq_sum_card 𝒟

/-- Removing a single vertex `v` from `V` reduces `subsetMass` by `nodeProb`:
$w(V \setminus \{v\}) = 1 - p_v$. -/
theorem subsetMass_erase_single {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (v : V) :
    subsetMass 𝒟 (Finset.univ.erase v) = 1 - nodeProb 𝒟 v :=
  ProbabilityTheory.subsetWeight_erase_univ 𝒟 v

/-- Verification of Figure 1 (`fig:hypgraph`, `main.tex:146-148, 234-239`):
complete correlation of $v_2, v_3$, complete anti-correlation of $v_1, v_4$, exact marginals
$(0.5, 0.3, 0.3, 0.5, 0.7)$, $\mu = 2.3$, and $w(\{v_1, v_2, v_3, v_5\}) = 0.5$. -/
theorem fig1_correlation_properties :
    (∀ e ∈ fig1Prior.support, (1 : Fin 5) ∈ e ↔ (2 : Fin 5) ∈ e) ∧
    (∀ e ∈ fig1Prior.support, (0 : Fin 5) ∈ e ↔ (3 : Fin 5) ∉ e) ∧
    nodeProb fig1Prior 0 = 1 / 2 ∧
    nodeProb fig1Prior 1 = 3 / 10 ∧
    nodeProb fig1Prior 2 = 3 / 10 ∧
    nodeProb fig1Prior 3 = 1 / 2 ∧
    nodeProb fig1Prior 4 = 7 / 10 ∧
    expectedInfected fig1Prior = 23 / 10 ∧
    subsetMass fig1Prior ({0, 1, 2, 4} : Finset (Fin 5)) = 1 / 2 := by
  have h12 : fig1Edge1 ≠ fig1Edge2 := by decide
  have h13 : fig1Edge1 ≠ fig1Edge3 := by decide
  have h23 : fig1Edge2 ≠ fig1Edge3 := by decide
  have hsum_f : ∀ f : Finset (Fin 5) → ℝ,
      (∀ e, e ∉ fig1Edges → f e = 0) →
      ∑ e : Finset (Fin 5), f e = f fig1Edge1 + f fig1Edge2 + f fig1Edge3 := fun f hf ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ fig1Edges) (fun e _ h ↦ hf e h),
      fig1Edges_def, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton, add_assoc]
  have hnode : ∀ v : Fin 5, nodeProb fig1Prior v =
      (if v ∈ fig1Edge1 then (3 / 10 : ℝ) else 0) +
      (if v ∈ fig1Edge2 then (1 / 5 : ℝ) else 0) +
      (if v ∈ fig1Edge3 then (1 / 2 : ℝ) else 0) := fun v ↦ by
    rw [nodeProb_def]
    simp_rw [fig1Prior_toReal]
    rw [hsum_f _ (fun e he ↦ by
      simp only [fig1Edges_def, Finset.mem_insert, Finset.mem_singleton, not_or] at he
      simp [he.1, he.2.1, he.2.2])]
    simp only [↓reduceIte, h12.symm, h13.symm, h23.symm]
  have hp0 : nodeProb fig1Prior 0 = 1 / 2 := by
    rw [hnode 0]
    have m1 : (0 : Fin 5) ∈ fig1Edge1 := by decide
    have m2 : (0 : Fin 5) ∈ fig1Edge2 := by decide
    have m3 : (0 : Fin 5) ∉ fig1Edge3 := by decide
    simp only [m1, m2, m3, ↓reduceIte]; norm_num
  have hp1 : nodeProb fig1Prior 1 = 3 / 10 := by
    rw [hnode 1]
    have m1 : (1 : Fin 5) ∈ fig1Edge1 := by decide
    have m2 : (1 : Fin 5) ∉ fig1Edge2 := by decide
    have m3 : (1 : Fin 5) ∉ fig1Edge3 := by decide
    simp only [m1, m2, m3, ↓reduceIte]; norm_num
  have hp2 : nodeProb fig1Prior 2 = 3 / 10 := by
    rw [hnode 2]
    have m1 : (2 : Fin 5) ∈ fig1Edge1 := by decide
    have m2 : (2 : Fin 5) ∉ fig1Edge2 := by decide
    have m3 : (2 : Fin 5) ∉ fig1Edge3 := by decide
    simp only [m1, m2, m3, ↓reduceIte]; norm_num
  have hp3 : nodeProb fig1Prior 3 = 1 / 2 := by
    rw [hnode 3]
    have m1 : (3 : Fin 5) ∉ fig1Edge1 := by decide
    have m2 : (3 : Fin 5) ∉ fig1Edge2 := by decide
    have m3 : (3 : Fin 5) ∈ fig1Edge3 := by decide
    simp only [m1, m2, m3, ↓reduceIte]; norm_num
  have hp4 : nodeProb fig1Prior 4 = 7 / 10 := by
    rw [hnode 4]
    have m1 : (4 : Fin 5) ∉ fig1Edge1 := by decide
    have m2 : (4 : Fin 5) ∈ fig1Edge2 := by decide
    have m3 : (4 : Fin 5) ∈ fig1Edge3 := by decide
    simp only [m1, m2, m3, ↓reduceIte]; norm_num
  refine ⟨?_, ?_, hp0, hp1, hp2, hp3, hp4, ?_, ?_⟩
  · intro e he
    rw [fig1Prior_support, Finset.mem_coe, fig1Edges_def, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide
  · intro e he
    rw [fig1Prior_support, Finset.mem_coe, fig1Edges_def, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide
  · rw [expectedInfected_def, Fin.sum_univ_five, hp0, hp1, hp2, hp3, hp4]
    norm_num
  · rw [subsetMass_def]
    simp_rw [fig1Prior_toReal]
    rw [hsum_f _ (fun e he ↦ by
      simp only [fig1Edges_def, Finset.mem_insert, Finset.mem_singleton, not_or] at he
      simp [he.1, he.2.1, he.2.2])]
    have s1 : fig1Edge1 ⊆ ({0, 1, 2, 4} : Finset (Fin 5)) := by decide
    have s2 : fig1Edge2 ⊆ ({0, 1, 2, 4} : Finset (Fin 5)) := by decide
    have s3 : ¬ fig1Edge3 ⊆ ({0, 1, 2, 4} : Finset (Fin 5)) := by decide
    simp only [s1, s2, s3, ↓reduceIte, h12.symm]
    norm_num

/-! ### Section 2.2: Prior models as special cases (`main.tex:213-231`) -/

/-- Closed-form probability mass formula for the independent Bernoulli prior (`main.tex:216`). -/
theorem independentPrior_pmf_formula {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (e : Finset V) :
    (independentPrior p hp e).toReal = ∏ v : V, if v ∈ e then p v else 1 - p v :=
  ProbabilityTheory.indepInfectionPMF_toReal p hp e

/-- Marginal infection probability under `independentPrior` equals `p v`. -/
theorem independentPrior_nodeProb {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (v : V) :
    nodeProb (independentPrior p hp) v = p v :=
  ProbabilityTheory.nodeInfectionProb_indepInfectionPMF p hp v

/-- Expected number of infections under `independentPrior` equals `∑ v, p v`. -/
theorem independentPrior_expectedInfected {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    expectedInfected (independentPrior p hp) = ∑ v : V, p v :=
  ProbabilityTheory.expectedInfections_indepInfectionPMF p hp

/-- Exact base-2 Shannon entropy of `independentPrior`:
$H_2(X) = \sum_{v \in V} h_2(p_v) / \ln 2$. -/
theorem independentPrior_entropy_formula {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    priorEntropy (independentPrior p hp) = ∑ v : V, Real.binEntropy (p v) / Real.log 2 :=
  ProbabilityTheory.pmfEntropyBase_indepInfectionPMF p hp

/-- Closed-form probability mass formula for the family-structured prior of Nikolopoulos et al.
(`main.tex:229-231`). -/
theorem familyPrior_pmf_formula {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (comm : V → ι) (q p : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (e : Finset V) :
    (familyPrior comm q p hq hp e).toReal =
      ∏ j : ι,
        let F := Finset.univ.filter (comm · = j)
        if (e ∩ F).Nonempty then
          q j * p j ^ (e ∩ F).card * (1 - p j) ^ (F.card - (e ∩ F).card)
        else
          1 - q j + q j * (1 - p j) ^ F.card :=
  ProbabilityTheory.communityInfectionPMF_toReal comm q p hq hp e

/-- Marginal infection probability under `familyPrior`: $p_v = q_{c(v)} p_{c(v)}$. -/
theorem familyPrior_nodeProb {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (comm : V → ι) (q p : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (v : V) :
    nodeProb (familyPrior comm q p hq hp) v = q (comm v) * p (comm v) :=
  ProbabilityTheory.nodeInfectionProb_communityInfectionPMF comm q p hq hp v

/-- Expected number of infections under `familyPrior`: $\mu = \sum_j q_j |F_j| p_j$. -/
theorem familyPrior_expectedInfected {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (comm : V → ι) (q p : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    expectedInfected (familyPrior comm q p hq hp) =
      ∑ j : ι, q j * ((Finset.univ.filter (comm · = j)).card : ℝ) * p j :=
  ProbabilityTheory.expectedInfections_communityInfectionPMF comm q p hq hp

/-! ### Section 2.3: Theorem 2.1 (`thm:LCH`, `main.tex:248-253`) -/

/-- Counterexample refuting the literal lower bound $L \ge (1 - \varepsilon) H(X)$ in Theorem 2.1
(`thm:LCH`, `main.tex:250-251`): a single independent Bernoulli(1/2) vertex admits a zero-test
algorithm with error probability $1/2$ and base-2 entropy $1$, violating $0 \ge (1 - 1/2) \cdot 1$.
-/
theorem thm_LCH_lower_bound_counterexample :
    ∃ (p : Fin 1 → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (T : AdaptiveAlgorithm (Fin 1)),
      adaptiveErrorProb (independentPrior p hp) T = 1 / 2 ∧
      priorEntropy (independentPrior p hp) = 1 ∧
      adaptiveExpectedTests (independentPrior p hp) T = 0 ∧
      adaptiveExpectedTests (independentPrior p hp) T <
        (1 - adaptiveErrorProb (independentPrior p hp) T) *
          priorEntropy (independentPrior p hp) :=
  ProbabilityTheory.exists_counterexample_naive_entropy_lower_bound

/-- Strict discrepancy in the entropy formula printed in Theorem 2.1 (`thm:LCH`, `main.tex:252`):
whenever at least one vertex has $0 < p_v < 1$, the true base-2 Shannon entropy of
`independentPrior p hp` is strictly greater than $\sum_{v \in V} -p_v \log_2 p_v$ because the
healthy-state term $-(1 - p_v) \log_2 (1 - p_v)$ is strictly positive. -/
theorem thm_LCH_entropy_formula_discrepancy {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (hv₀ : ∃ v : V, 0 < p v ∧ p v < 1) :
    marginalLogSum p < priorEntropy (independentPrior p hp) := by
  rw [marginalLogSum_def, independentPrior_entropy_formula]
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine Finset.sum_lt_sum (fun v _ ↦ ?_) ?_
  · refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hnn : 0 ≤ Real.negMulLog (1 - p v) :=
      Real.negMulLog_nonneg (by linarith [(hp v).2]) (by linarith [(hp v).1])
    linarith
  · obtain ⟨v, hv0, hv1⟩ := hv₀
    refine ⟨v, Finset.mem_univ v, div_lt_div_of_pos_right ?_ hlog2_pos⟩
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hpos : 0 < Real.negMulLog (1 - p v) := by
      rw [Real.negMulLog_def]
      dsimp only
      have h1 : 0 < 1 - p v := by linarith
      have h2 : 1 - p v < 1 := by linarith
      have hlog : Real.log (1 - p v) < 0 := Real.log_neg h1 h2
      nlinarith
    linarith

/-- Sharp zero-error lower bound for independent group testing (repaired lower bound of
Theorem 2.1 `thm:LCH` at $\varepsilon = 0$): $H_2(X) \le \mathbb{E}[L]$. -/
theorem thm_LCH_zero_error_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (T : AdaptiveAlgorithm V)
    (h0 : adaptiveErrorProb (independentPrior p hp) T = 0) :
    priorEntropy (independentPrior p hp) ≤ adaptiveExpectedTests (independentPrior p hp) T :=
  ProbabilityTheory.pmfEntropyBase_le_hypergraphExpectedCost_of_error_zero
    (independentPrior p hp) T h0

/-- Sharp $\varepsilon$-error Fano lower bound for independent group testing (repaired lower bound
of Theorem 2.1 `thm:LCH` for general error probability $P_e$). -/
theorem thm_LCH_fano_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (T : AdaptiveAlgorithm V) :
    priorEntropy (independentPrior p hp) -
      Real.binEntropy (adaptiveErrorProb (independentPrior p hp) T) / Real.log 2 -
      adaptiveErrorProb (independentPrior p hp) T * (Fintype.card V : ℝ) ≤
    adaptiveExpectedTests (independentPrior p hp) T := by
  have h := ProbabilityTheory.fano_hypergraphExpectedCost_lower_bound
    (independentPrior p hp) (Finset.univ : Finset (Finset V)) Finset.univ_nonempty
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) T
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hcard : ((Finset.univ : Finset (Finset V)).card : ℝ) = (2 : ℝ) ^ Fintype.card V := by
    rw [Finset.card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]
  have hlog_card : Real.log ((Finset.univ : Finset (Finset V)).card : ℝ) / Real.log 2 =
      (Fintype.card V : ℝ) := by
    rw [hcard, Real.log_pow]
    field_simp [hlog2_pos.ne']
  rw [hlog_card] at h
  exact h

/-- Adaptive upper bound of Theorem 2.1 (`thm:LCH`, `main.tex:252`): for every independent Bernoulli
prior, there exists a zero-error deterministic adaptive algorithm with expected cost bounded
simultaneously by $2 \sum_v (-p_v \log_2 p_v) + 4 \mu + 1$ and by $2 H_2(X) + 4 \mu + 1$. -/
theorem thm_LCH_adaptive_upper_bound {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    ∃ T : AdaptiveAlgorithm V,
      adaptiveErrorProb (independentPrior p hp) T = 0 ∧
      adaptiveExpectedTests (independentPrior p hp) T ≤
        2 * marginalLogSum p + 4 * expectedInfected (independentPrior p hp) + 1 ∧
      adaptiveExpectedTests (independentPrior p hp) T ≤
        2 * priorEntropy (independentPrior p hp) +
          4 * expectedInfected (independentPrior p hp) + 1 := by
  rw [marginalLogSum_def]
  exact ProbabilityTheory.exists_adaptive_zero_error_tree_indep_bound p hp

/-! ### Section 2.3: Theorem 2.2 (`theorem:lowerbound`, `main.tex:259-265`) -/

/-- Unbounded-gap counterexample refuting the literal inequality $L \ge (1 - \varepsilon) H(X)$
in Theorem 2.2 (`theorem:lowerbound`, `main.tex:259-265`) for every $\varepsilon \in (0, 1)$ and
every real threshold $M$. -/
theorem theorem_lowerbound_unbounded_counterexample {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (M : ℝ) :
    ∃ (n : ℕ) (𝒟 : HypergraphPrior (Fin n)) (T : AdaptiveAlgorithm (Fin n)),
      adaptiveErrorProb 𝒟 T ≤ ε ∧
      adaptiveExpectedTests 𝒟 T = 0 ∧
      M < (1 - ε) * priorEntropy 𝒟 :=
  ProbabilityTheory.exists_unbounded_gap_naive_entropy_lower_bound hε0 hε1 M

/-- Exact zero-error ($\varepsilon = 0$) hypergraph entropy lower bound (repaired Theorem 2.2
`theorem:lowerbound` for deterministic adaptive algorithms): $H_2(\mathcal{D}) \le \mathbb{E}[L]$.
-/
theorem theorem_lowerbound_zero_error {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (T : AdaptiveAlgorithm V)
    (h0 : adaptiveErrorProb 𝒟 T = 0) :
    priorEntropy 𝒟 ≤ adaptiveExpectedTests 𝒟 T :=
  ProbabilityTheory.pmfEntropyBase_le_hypergraphExpectedCost_of_error_zero 𝒟 T h0

/-- Exact zero-error ($\varepsilon = 0$) hypergraph entropy lower bound for randomized adaptive
algorithms (`theorem:lowerbound`). -/
theorem theorem_lowerbound_zero_error_randomized {V R : Type*} [Fintype V] [DecidableEq V]
    [Fintype R] (𝒟 : HypergraphPrior V) (A : RandomizedAlgorithm V R)
    (h0 : A.errorProb 𝒟 = 0) :
    priorEntropy 𝒟 ≤ A.expectedCost 𝒟 :=
  ProbabilityTheory.pmfEntropyBase_le_randomized_expectedCost_of_error_zero 𝒟 A h0

/-- General variable-length Fano lower bound for deterministic adaptive group testing on a
hypergraph with edge set `E` (repaired Theorem 2.2 `theorem:lowerbound`). -/
theorem theorem_lowerbound_fano_adaptive {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (E : Finset (Finset V)) (hE : E.Nonempty)
    (hsupp : 𝒟.support ⊆ (E : Set (Finset V))) (T : AdaptiveAlgorithm V) :
    priorEntropy 𝒟 -
      Real.binEntropy (adaptiveErrorProb 𝒟 T) / Real.log 2 -
      adaptiveErrorProb 𝒟 T * (Real.log (E.card : ℝ) / Real.log 2) ≤
    adaptiveExpectedTests 𝒟 T :=
  ProbabilityTheory.fano_hypergraphExpectedCost_lower_bound 𝒟 E hE hsupp T

/-- Sharp $|E| - 1$ Fano lower bound for deterministic adaptive algorithms outputting edges in `E`
(`theorem:lowerbound`). -/
theorem theorem_lowerbound_fano_adaptive_sharp {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (E : Finset (Finset V)) (hE : 2 ≤ E.card)
    (hsupp : 𝒟.support ⊆ (E : Set (Finset V))) (T : AdaptiveAlgorithm V)
    (hEval : ∀ e ∈ E, adaptiveEstimate T e ∈ E) :
    priorEntropy 𝒟 -
      Real.binEntropy (adaptiveErrorProb 𝒟 T) / Real.log 2 -
      adaptiveErrorProb 𝒟 T * (Real.log ((E.card : ℝ) - 1) / Real.log 2) ≤
    adaptiveExpectedTests 𝒟 T :=
  ProbabilityTheory.fano_hypergraphExpectedCost_lower_bound_sub_one 𝒟 E hE hsupp T hEval

/-- Variable-length Fano lower bound for randomized adaptive group testing (`theorem:lowerbound`).
-/
theorem theorem_lowerbound_fano_randomized {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R]
    (𝒟 : HypergraphPrior V) (E : Finset (Finset V)) (hE : E.Nonempty)
    (hsupp : 𝒟.support ⊆ (E : Set (Finset V))) (A : RandomizedAlgorithm V R) :
    priorEntropy 𝒟 -
      Real.binEntropy (A.errorProb 𝒟) / Real.log 2 -
      A.errorProb 𝒟 * (Real.log (E.card : ℝ) / Real.log 2) ≤
    A.expectedCost 𝒟 :=
  ProbabilityTheory.fano_randomized_expectedCost_lower_bound 𝒟 E hE hsupp A

/-- Fixed-length Fano lower bound for non-adaptive group testing (`theorem:lowerbound`). -/
theorem theorem_lowerbound_fano_nonAdaptive {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (𝒟 : HypergraphPrior V) (E : Finset (Finset V)) (hE : E.Nonempty)
    (hsupp : 𝒟.support ⊆ (E : Set (Finset V))) (N : NonAdaptiveAlgorithm V L) :
    priorEntropy 𝒟 -
      Real.binEntropy (N.errorProb 𝒟) / Real.log 2 -
      N.errorProb 𝒟 * (Real.log (E.card : ℝ) / Real.log 2) ≤
    (L : ℝ) :=
  ProbabilityTheory.fano_nonAdaptive_lower_bound 𝒟 E hE hsupp N

/-- Uniform-prior Fano lower bound (`theorem:lowerbound`): when $\mathcal{D}$ is uniform on `E`,
$(1 - P_e) H_2(\mathcal{D}) - h_2(P_e)/\ln 2 \le \mathbb{E}[L]$. -/
theorem theorem_lowerbound_uniform {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (E : Finset (Finset V)) (hE : E.Nonempty)
    (hsupp : 𝒟.support ⊆ (E : Set (Finset V)))
    (hunif : ∀ e ∈ E, (𝒟 e).toReal = 1 / (E.card : ℝ)) (T : AdaptiveAlgorithm V) :
    (1 - adaptiveErrorProb 𝒟 T) * priorEntropy 𝒟 -
      Real.binEntropy (adaptiveErrorProb 𝒟 T) / Real.log 2 ≤
    adaptiveExpectedTests 𝒟 T :=
  ProbabilityTheory.uniform_fano_hypergraphExpectedCost_lower_bound 𝒟 E hE hsupp hunif T

end Papers.arxiv_2412_17751
