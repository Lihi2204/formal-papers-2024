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
public import Papers.arxiv_2412_17751.Prelims
public import PaperLib.Probability.GroupTesting.CommunityEntropy
public import PaperLib.Probability.GroupTesting.GreedyAdaptiveBounds
public import PaperLib.Probability.GroupTesting.InstanceLowerBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section 5: Recovering and Improving Prior Group Testing Results (`arXiv:2412.17751v1`)

Formalizes Section 5 (`sec:5`, `main.tex:713-747`) of Hesam Nikpey, Saswati Sarkar, and Shirin
Saeedi Bidokhti, *"Group Testing with General Correlation Using Hypergraphs"*
(`arXiv:2412.17751v1`), recovering and sharpening prior statistical and combinatorial models via
Algorithm 1 and its truncated variant:

1. **Independent Bernoulli Model (`li2014group`, `main.tex:718`)**:
   Markov-tail (`sec5_independent_markov_bound`), Chebyshev-concentrated
   (`sec5_independent_concentrated_bound`), and asymptotic high-probability
   (`sec5_independent_asymptotic`) recovery bounds.
2. **Community / Family Model (`nikolopoulos2021group2`, `main.tex:720-724`)**:
   exact entropy and mean formulas (`sec5_family_entropy_formula`,
   `sec5_family_symmetric_entropy_and_mu`), Markov-tail (`sec5_family_markov_bound`),
   Chebyshev-concentrated (`sec5_family_concentrated_bound`), asymptotic recovery
   (`sec5_family_asymptotic`), and both asymptotic improvement ratios over Nikolopoulos et al.
   (`sec5_family_improves_nikolopoulos`).
3. **Combinatorial $d$-Uniform Model (`gonen2022group`, `main.tex:726-728`)**:
   zero-error recovery in $O(\log |E| + d)$ expected tests via `regularGreedyAdaptiveTree` /
   `algorithm1` (`sec5_combinatorial_uniform_recovery`).
4. **Stochastic Block Infection Model (`ahn2023adaptive`, `main.tex:730-738`)**:
   explicit zero-inter-community ($q_2 = 0$) SBIM prior `sbimSingleCommunityPMF` and
   `sbimZeroInterPrior`, marginal and mean infection upper bounds
   (`sbimZeroInterPrior_nodeProb_le`, `sec5_sbim_expectedInfected_le`), unconditional entropy
   lower bounds via conditioning (`sbimSingleCommunityPMF_entropy_ge`,
   `sbimZeroInterPrior_entropy_ge`), the regime inequality $\mu \le H(X)$
   (`sec5_sbim_mu_le_entropy`, `sec5_sbim_mu_le_entropy_regime`), the general Markov bound without
   asymptotic growth assumptions (`sec5_sbim_general_markov_bound`), and order-optimality under
   concentration (`sec5_sbim_optimal_of_concentration`,
   `sec5_sbim_optimal_of_concentration_regime`).
5. **Non-vacuity witness**: `part1_sec5_nonvacuity_witness`.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2412_17751

open Filter ProbabilityTheory InformationTheory QueryComplexity
open scoped Topology

/-! ### 5.1 Independent Bernoulli Group Testing (`li2014group`, `main.tex:718`) -/

/-- General-$c$ and optimal-$c = 1/3$ Markov-tail recovery bounds for Algorithm 1 on an independent
Bernoulli prior (`main.tex:718`, recovering the error-dependent $O(H(X) + \mu / \varepsilon)$
guarantee): for any $c \in (0, 1/3]$ and $\varepsilon > 0$, there exists an adaptive algorithm with
success probability at least $1 - \varepsilon$ and expected cost at most
$(2 / \log_2(1 / (1 - c))) H(X) + 2 \mu / \varepsilon$ (and similarly with $c = 1/3$). -/
theorem sec5_independent_markov_bound {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    (∀ {c : ℝ}, 0 < c → c ≤ 1 / 3 →
      ∃ T : AdaptiveAlgorithm V,
        1 - ε ≤ adaptiveSuccessProb (independentPrior p hp) T ∧
        adaptiveExpectedTests (independentPrior p hp) T ≤
          (2 / Real.logb 2 (1 / (1 - c))) * priorEntropy (independentPrior p hp) +
            2 * (∑ v : V, p v) / ε) ∧
    (∃ T : AdaptiveAlgorithm V,
      1 - ε ≤ adaptiveSuccessProb (independentPrior p hp) T ∧
      adaptiveExpectedTests (independentPrior p hp) T ≤
        (2 / Real.logb 2 (3 / 2)) * priorEntropy (independentPrior p hp) +
          2 * (∑ v : V, p v) / ε) := by
  have hmu : expectedInfected (independentPrior p hp) = ∑ v : V, p v :=
    independentPrior_expectedInfected p hp
  refine ⟨fun {c} hc0 hc1 ↦ ?_, ?_⟩
  · simpa [hmu] using
      ProbabilityTheory.exists_truncatedGreedy_markov (independentPrior p hp) hc0 hc1 hε
  · simpa [hmu] using
      ProbabilityTheory.exists_truncatedGreedy_markov_optimal (independentPrior p hp) hε

/-- Chebyshev-concentrated recovery bound for independent Bernoulli group testing (`main.tex:718`):
whenever $\mu = \sum_v p_v > 0$, taking $f_2 = 2 \mu$ and $c = 1/3$ in Corollary `cor:concentr`
gives an adaptive tree recovering $e^*$ with probability at least $1 - 1 / \mu$ using at most
$(2 / \log_2(3/2)) H(X) + 4 \mu$ expected tests. -/
theorem sec5_independent_concentrated_bound {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (hμ : 0 < ∑ v : V, p v) :
    ∃ T : AdaptiveAlgorithm V,
      1 - 1 / (∑ v : V, p v) ≤ adaptiveSuccessProb (independentPrior p hp) T ∧
      adaptiveExpectedTests (independentPrior p hp) T ≤
        (2 / Real.logb 2 (3 / 2)) * priorEntropy (independentPrior p hp) + 4 * (∑ v : V, p v) := by
  classical
  let μ : ℝ := ∑ v : V, p v
  let E' : Finset (Finset V) := Finset.univ.filter fun e : Finset V ↦ (e.card : ℝ) ≤ 2 * μ
  have hcheb := ProbabilityTheory.prob_card_gt_two_mul_indepInfectionPMF p hp hμ
  have hpart : ∑ e ∈ E', (independentPrior p hp e).toReal +
      ∑ e : Finset V, (if 2 * μ < (e.card : ℝ) then (independentPrior p hp e).toReal else 0) =
      1 := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← (independentPrior p hp).sum_toReal_eq_one]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hle : (e.card : ℝ) ≤ 2 * μ
    · simp [hle, not_lt.mpr hle]
    · simp [hle, lt_of_not_ge hle]
  have hconc : 1 - 1 / μ ≤ ∑ e ∈ E', (independentPrior p hp e).toReal := by linarith
  have hbound := ProbabilityTheory.exists_truncatedGreedy_of_edge_concentration
    (independentPrior p hp) E' (c := (1 / 3 : ℝ)) (f₂ := 2 * μ) (ε := 1 / μ)
    (by norm_num) le_rfl (by linarith) hconc fun e he ↦ (Finset.mem_filter.mp he).2
  have hfrac : (1 : ℝ) / (1 - (1 / 3 : ℝ)) = 3 / 2 := by norm_num
  obtain ⟨T, hsucc, hcost⟩ := hbound
  rw [hfrac] at hcost
  exact ⟨T, hsucc, by linarith⟩

/-- Asymptotic independent group testing recovery (`main.tex:718`): as $\mu_n = \sum_v p_n(v)
\to \infty$ along a filter `l`, the truncated greedy algorithm recovers $e^*$ with probability
tending to $1$ and expected tests at most $(2 / \log_2(3/2)) H(X_n) + 4 \mu_n$, recovering the
$O(H(X) + \mu)$ adaptive upper bound of Li--Chan--Hong--Jaggi (`li2014group`). -/
theorem sec5_independent_asymptotic {ι : Type*} {l : Filter ι}
    {V : ι → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (p : ∀ n, V n → ℝ) (hp : ∀ n v, 0 ≤ p n v ∧ p n v ≤ 1)
    (hμ : Tendsto (fun n ↦ ∑ v : V n, p n v) l atTop) :
    ∃ T : ∀ n, AdaptiveAlgorithm (V n),
      Tendsto (fun n ↦ adaptiveSuccessProb (independentPrior (p n) (hp n)) (T n)) l (𝓝 1) ∧
      (∀ᶠ n in l,
        adaptiveExpectedTests (independentPrior (p n) (hp n)) (T n) ≤
          (2 / Real.logb 2 (3 / 2)) * priorEntropy (independentPrior (p n) (hp n)) +
            4 * (∑ v : V n, p n v)) := by
  classical
  have hpos : ∀ᶠ n in l, 0 < ∑ v : V n, p n v := hμ.eventually_gt_atTop 0
  let T : ∀ n, AdaptiveAlgorithm (V n) := fun n ↦
    if h : 0 < ∑ v : V n, p n v then
      Classical.choose (sec5_independent_concentrated_bound (p n) (hp n) h)
    else .leaf ∅
  refine ⟨T, ?_, ?_⟩
  · have hlower : Tendsto (fun n ↦ 1 - 1 / (∑ v : V n, p n v)) l (𝓝 1) := by
      have hinv : Tendsto (fun n ↦ 1 / (∑ v : V n, p n v)) l (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp hμ).congr fun n ↦ by simp [one_div]
      simpa using tendsto_const_nhds.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
    · filter_upwards [hpos] with n hn
      dsimp only [T]
      rw [dite_eq_left hn]
      exact (Classical.choose_spec
        (sec5_independent_concentrated_bound (p n) (hp n) hn)).1
    · exact Eventually.of_forall fun n ↦
        ProbabilityTheory.hypergraphSuccessProb_le_one (independentPrior (p n) (hp n)) (T n)
  · filter_upwards [hpos] with n hn
    dsimp only [T]
    rw [dite_eq_left hn]
    exact (Classical.choose_spec
      (sec5_independent_concentrated_bound (p n) (hp n) hn)).2

/-! ### 5.2 Community / Family Model (`nikolopoulos2021group2`, `main.tex:720-724`) -/

/-- Exact base-2 Shannon entropy formula for `familyPrior comm q p hq hp`
(`main.tex:722`, Nikolopoulos et al.): $H_2(X) = \sum_j (h_2(q_j)/\ln 2 + q_j M_j h_2(p_j)/\ln 2 -
w_j h_2((1-q_j)/w_j)/\ln 2)$. -/
theorem sec5_family_entropy_formula {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (comm : V → ι) (q p : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    priorEntropy (familyPrior comm q p hq hp) =
      ∑ j : ι,
        let Mj := (Finset.univ.filter fun v ↦ comm v = j).card
        let wj := ProbabilityTheory.communityEmptyProb Mj (q j) (p j)
        Real.binEntropy (q j) / Real.log 2 +
          q j * (Mj : ℝ) * (Real.binEntropy (p j) / Real.log 2) -
          wj * (Real.binEntropy ((1 - q j) / wj) / Real.log 2) :=
  ProbabilityTheory.pmfEntropyBase_communityInfectionPMF comm q p hq hp

/-- Exact base-2 Shannon entropy and expected infection count for the symmetric family prior with
$F = |\iota|$ equal-size communities of size $M$ ($n = F \cdot M$, uniform $q_j = q$, $p_j = p$,
$w = 1 - q + q(1-p)^M$; `main.tex:722-724`). -/
theorem sec5_family_symmetric_entropy_and_mu {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (comm : V → ι) (q p : ℝ) {M : ℕ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hM : ∀ j : ι, (Finset.univ.filter fun v ↦ comm v = j).card = M) :
    let 𝒟 := familyPrior comm (fun _ ↦ q) (fun _ ↦ p)
      (fun _ ↦ ⟨hq0, hq1⟩) (fun _ ↦ ⟨hp0, hp1⟩)
    let w := ProbabilityTheory.communityEmptyProb M q p
    priorEntropy 𝒟 =
      (Fintype.card ι : ℝ) * (Real.binEntropy q / Real.log 2) +
        q * (Fintype.card V : ℝ) * (Real.binEntropy p / Real.log 2) -
        (Fintype.card ι : ℝ) * w * (Real.binEntropy ((1 - q) / w) / Real.log 2) ∧
    expectedInfected 𝒟 = (Fintype.card V : ℝ) * q * p := by
  have hV : (Fintype.card V : ℝ) = (Fintype.card ι : ℝ) * (M : ℝ) := by
    have hsum : ∑ j : ι, (Finset.univ.filter (fun v ↦ comm v = j)).card = Fintype.card V := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := comm) (s := Finset.univ)
        (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
    have hsum' : Fintype.card V = Fintype.card ι * M := by simpa [hM] using hsum.symm
    exact_mod_cast hsum'
  refine ⟨ProbabilityTheory.pmfEntropyBase_communityInfectionPMF_symmetric comm q p
    hq0 hq1 hp0 hp1 hM, ?_⟩
  have hexp := ProbabilityTheory.expectedInfections_communityInfectionPMF_symmetric comm q p
    hq0 hq1 hp0 hp1 hM
  change expectedInfected (familyPrior comm (fun _ ↦ q) (fun _ ↦ p)
    (fun _ ↦ ⟨hq0, hq1⟩) (fun _ ↦ ⟨hp0, hp1⟩)) = _ at hexp
  rw [hexp, hV]
  ring

/-- Markov-tail bound for Algorithm 1 on the symmetric family prior (`main.tex:724`): for any
$\varepsilon > 0$, there exists an adaptive algorithm with success probability at least
$1 - \varepsilon$ and expected cost at most
$(2 / \log_2(3/2)) (F h_2(q) + q n h_2(p) - F w h_2((1-q)/w)) + 2 n q p / \varepsilon$. -/
theorem sec5_family_markov_bound {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (comm : V → ι) (q p : ℝ) {M : ℕ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hM : ∀ j : ι, (Finset.univ.filter fun v ↦ comm v = j).card = M)
    {ε : ℝ} (hε : 0 < ε) :
    let 𝒟 := familyPrior comm (fun _ ↦ q) (fun _ ↦ p)
      (fun _ ↦ ⟨hq0, hq1⟩) (fun _ ↦ ⟨hp0, hp1⟩)
    let w := ProbabilityTheory.communityEmptyProb M q p
    ∃ T : AdaptiveAlgorithm V,
      1 - ε ≤ adaptiveSuccessProb 𝒟 T ∧
      adaptiveExpectedTests 𝒟 T ≤
        (2 / Real.logb 2 (3 / 2)) *
          ((Fintype.card ι : ℝ) * (Real.binEntropy q / Real.log 2) +
            q * (Fintype.card V : ℝ) * (Real.binEntropy p / Real.log 2) -
            (Fintype.card ι : ℝ) * w * (Real.binEntropy ((1 - q) / w) / Real.log 2)) +
          2 * ((Fintype.card V : ℝ) * q * p) / ε := by
  intro 𝒟 w
  obtain ⟨hH, hμ⟩ := sec5_family_symmetric_entropy_and_mu comm q p hq0 hq1 hp0 hp1 hM
  have hmk := ProbabilityTheory.exists_truncatedGreedy_markov_optimal 𝒟 hε
  change ∃ T : AdaptiveAlgorithm V, 1 - ε ≤ adaptiveSuccessProb 𝒟 T ∧
    adaptiveExpectedTests 𝒟 T ≤
      (2 / Real.logb 2 (3 / 2)) * priorEntropy 𝒟 + 2 * expectedInfected 𝒟 / ε at hmk
  dsimp only [𝒟, w] at hH hμ ⊢
  rw [hH, hμ] at hmk
  exact hmk

/-- Chebyshev-concentrated recovery bound for the symmetric family prior (`main.tex:724`):
taking $c = 1/3$ and $f_2 = 2 \mu = 2 F M q p$ in Corollary `cor:concentr` yields success
probability at least $1 - 1 / (F q M p) - 1 / (F q)$ and expected tests at most
$(2 / \log_2(3/2)) (F (h_2(q) - w h_2((1-q)/w)) + n q h_2(p)) + 4 n q p$. -/
theorem sec5_family_concentrated_bound {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (comm : V → ι) (q p : ℝ) {M : ℕ}
    (hι : 0 < Fintype.card ι) (hM_pos : 0 < M)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hM : ∀ j : ι, (Finset.univ.filter fun v ↦ comm v = j).card = M) :
    let 𝒟 := familyPrior comm (fun _ ↦ q) (fun _ ↦ p)
      (fun _ ↦ ⟨hq0.le, hq1⟩) (fun _ ↦ ⟨hp0.le, hp1⟩)
    let w := ProbabilityTheory.communityEmptyProb M q p
    ∃ T : AdaptiveAlgorithm V,
      1 - 1 / ((Fintype.card ι : ℝ) * q * (M : ℝ) * p) - 1 / ((Fintype.card ι : ℝ) * q) ≤
        adaptiveSuccessProb 𝒟 T ∧
      adaptiveExpectedTests 𝒟 T ≤
        (2 / Real.logb 2 (3 / 2)) *
          ((Fintype.card ι : ℝ) *
              (Real.binEntropy q / Real.log 2 - w * (Real.binEntropy ((1 - q) / w) / Real.log 2)) +
            (Fintype.card V : ℝ) * q * (Real.binEntropy p / Real.log 2)) +
          4 * ((Fintype.card V : ℝ) * q * p) := by
  classical
  intro 𝒟 w
  have hV : (Fintype.card V : ℝ) = (Fintype.card ι : ℝ) * (M : ℝ) := by
    have hsum : ∑ j : ι, (Finset.univ.filter (fun v ↦ comm v = j)).card = Fintype.card V := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := comm) (s := Finset.univ)
        (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
    have hsum' : Fintype.card V = Fintype.card ι * M := by simpa [hM] using hsum.symm
    exact_mod_cast hsum'
  let μ : ℝ := (Fintype.card ι : ℝ) * q * (M : ℝ) * p
  let ε : ℝ := 1 / ((Fintype.card ι : ℝ) * q * (M : ℝ) * p) + 1 / ((Fintype.card ι : ℝ) * q)
  let E' : Finset (Finset V) := Finset.univ.filter fun e : Finset V ↦ (e.card : ℝ) ≤ 2 * μ
  have hcheb := ProbabilityTheory.prob_card_gt_two_mul_communityInfectionPMF_symmetric_add
    comm q p hι hM_pos hq0 hq1 hp0 hp1 hM
  have hpart : ∑ e ∈ E', (𝒟 e).toReal +
      ∑ e : Finset V, (if 2 * μ < (e.card : ℝ) then (𝒟 e).toReal else 0) = 1 := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← 𝒟.sum_toReal_eq_one]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hle : (e.card : ℝ) ≤ 2 * μ
    · simp [hle, not_lt.mpr hle]
    · simp [hle, lt_of_not_ge hle]
  have hconc : 1 - ε ≤ ∑ e ∈ E', (𝒟 e).toReal := by dsimp [ε]; linarith
  have hμ_nn : 0 ≤ 2 * μ := by
    have h1 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    dsimp [μ]; positivity
  obtain ⟨T, hsucc, hcost⟩ := ProbabilityTheory.exists_truncatedGreedy_of_edge_concentration
    𝒟 E' (c := (1 / 3 : ℝ)) (f₂ := 2 * μ) (ε := ε)
    (by norm_num) le_rfl hμ_nn hconc fun e he ↦ (Finset.mem_filter.mp he).2
  have hfrac : (1 : ℝ) / (1 - (1 / 3 : ℝ)) = 3 / 2 := by norm_num
  have hH := ProbabilityTheory.pmfEntropyBase_communityInfectionPMF_symmetric comm q p
    hq0.le hq1 hp0.le hp1 hM
  rw [hfrac, hH] at hcost
  refine ⟨T, ?_, ?_⟩
  · simpa [ε, sub_sub] using hsucc
  · refine hcost.trans_eq ?_
    rw [hV]
    dsimp [μ, w]
    ring

/-- Asymptotic recovery for the symmetric family model (`main.tex:724`): for fixed $q, p \in (0, 1]$
as $F_k \to \infty$ and $M_k \ge 1$ (with $n_k = F_k M_k$), the truncated greedy algorithm recovers
$e^*$ with probability tending to $1$ and expected tests bounded by
$(2 / \log_2(3/2)) (F_k (h_2(q) - w_k h_2((1-q)/w_k)) + n_k q h_2(p)) + 4 n_k q p$. -/
theorem sec5_family_asymptotic {κ : Type*} {l : Filter κ}
    {V ι : κ → Type*} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (comm : ∀ k, V k → ι k) (q p : ℝ) (M : κ → ℕ)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hM_pos : ∀ᶠ k in l, 1 ≤ M k)
    (hM : ∀ k (j : ι k), (Finset.univ.filter fun v ↦ comm k v = j).card = M k)
    (hF : Tendsto (fun k ↦ (Fintype.card (ι k) : ℝ)) l atTop) :
    let 𝒟 : ∀ k, HypergraphPrior (V k) := fun k ↦
      familyPrior (comm k) (fun _ ↦ q) (fun _ ↦ p)
        (fun _ ↦ ⟨hq0.le, hq1⟩) (fun _ ↦ ⟨hp0.le, hp1⟩)
    ∃ T : ∀ k, AdaptiveAlgorithm (V k),
      Tendsto (fun k ↦ adaptiveSuccessProb (𝒟 k) (T k)) l (𝓝 1) ∧
      (∀ᶠ k in l,
        let w := ProbabilityTheory.communityEmptyProb (M k) q p
        adaptiveExpectedTests (𝒟 k) (T k) ≤
          (2 / Real.logb 2 (3 / 2)) *
            ((Fintype.card (ι k) : ℝ) *
                (Real.binEntropy q / Real.log 2 -
                  w * (Real.binEntropy ((1 - q) / w) / Real.log 2)) +
              (Fintype.card (V k) : ℝ) * q * (Real.binEntropy p / Real.log 2)) +
            4 * ((Fintype.card (V k) : ℝ) * q * p)) := by
  classical
  intro 𝒟
  have hF_pos : ∀ᶠ k in l, 0 < Fintype.card (ι k) := by
    filter_upwards [hF.eventually_gt_atTop 0] with k hk
    exact Nat.cast_pos.mp hk
  let T : ∀ k, AdaptiveAlgorithm (V k) := fun k ↦
    if h : 0 < Fintype.card (ι k) ∧ 0 < M k then
      Classical.choose (sec5_family_concentrated_bound (comm k) q p h.1 h.2 hq0 hq1 hp0 hp1 (hM k))
    else .leaf ∅
  refine ⟨T, ?_, ?_⟩
  · have hFq : Tendsto (fun k ↦ (Fintype.card (ι k) : ℝ) * q) l atTop :=
      hF.atTop_mul_const hq0
    have ht1 : Tendsto (fun k ↦ 1 / ((Fintype.card (ι k) : ℝ) * q)) l (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hFq).congr fun k ↦ by simp [one_div]
    have ht2 : Tendsto (fun k ↦ 1 / ((Fintype.card (ι k) : ℝ) * q * (M k : ℝ) * p)) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using ht1.const_mul (1 / p)) ?_ ?_
      · exact Eventually.of_forall fun k ↦ by positivity
      · filter_upwards [hF_pos, hM_pos] with k hFk hMk
        have hFk_r : (0 : ℝ) < Fintype.card (ι k) := Nat.cast_pos.mpr hFk
        have hMk_r : (1 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast hMk
        have hFq_pos : 0 < (Fintype.card (ι k) : ℝ) * q := mul_pos hFk_r hq0
        have hdenom : (Fintype.card (ι k) : ℝ) * q * p ≤
            (Fintype.card (ι k) : ℝ) * q * (M k : ℝ) * p := by
          calc
            (Fintype.card (ι k) : ℝ) * q * p = ((Fintype.card (ι k) : ℝ) * q) * 1 * p := by ring
            _ ≤ ((Fintype.card (ι k) : ℝ) * q) * (M k : ℝ) * p :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hMk_r hFq_pos.le) hp0.le
        calc
          1 / ((Fintype.card (ι k) : ℝ) * q * (M k : ℝ) * p)
              ≤ 1 / ((Fintype.card (ι k) : ℝ) * q * p) :=
            one_div_le_one_div_of_le (mul_pos hFq_pos hp0) hdenom
          _ = (1 / p) * (1 / ((Fintype.card (ι k) : ℝ) * q)) := by ring
          _ = p⁻¹ * (q⁻¹ * (↑(Fintype.card (ι k)))⁻¹) := by simp [one_div]
    have hlower :
        Tendsto (fun k ↦ 1 - 1 / ((Fintype.card (ι k) : ℝ) * q * (M k : ℝ) * p) -
          1 / ((Fintype.card (ι k) : ℝ) * q)) l (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub ht2).sub ht1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
    · filter_upwards [hF_pos, hM_pos] with k hFk hMk
      have hk : 0 < Fintype.card (ι k) ∧ 0 < M k := ⟨hFk, Nat.lt_of_lt_of_le Nat.zero_lt_one hMk⟩
      dsimp only [T]
      rw [dite_eq_left hk]
      exact (Classical.choose_spec
        (sec5_family_concentrated_bound (comm k) q p hk.1 hk.2 hq0 hq1 hp0 hp1 (hM k))).1
    · exact Eventually.of_forall fun k ↦ ProbabilityTheory.hypergraphSuccessProb_le_one (𝒟 k) (T k)
  · filter_upwards [hF_pos, hM_pos] with k hFk hMk
    have hk : 0 < Fintype.card (ι k) ∧ 0 < M k := ⟨hFk, Nat.lt_of_lt_of_le Nat.zero_lt_one hMk⟩
    dsimp only [T]
    rw [dite_eq_left hk]
    exact (Classical.choose_spec
      (sec5_family_concentrated_bound (comm k) q p hk.1 hk.2 hq0 hq1 hp0 hp1 (hM k))).2

private lemma binEntropy_div_log2_le_one (x : ℝ) :
    Real.binEntropy x / Real.log 2 ≤ 1 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  exact (div_le_one hlog2_pos).mpr Real.binEntropy_le_log_two

private lemma family_first_term_bounds {M : ℕ} {q p : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let w := ProbabilityTheory.communityEmptyProb M q p
    0 ≤ Real.binEntropy q / Real.log 2 - w * (Real.binEntropy ((1 - q) / w) / Real.log 2) ∧
      Real.binEntropy q / Real.log 2 - w * (Real.binEntropy ((1 - q) / w) / Real.log 2) ≤ 1 := by
  intro w
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hw_nn : 0 ≤ w := ProbabilityTheory.communityEmptyProb_nonneg M hq0 hq1 hp1
  have hw_le1 : w ≤ 1 := ProbabilityTheory.communityEmptyProb_le_one M hq0 hp0 hp1
  have h1q_nn : 0 ≤ 1 - q := by linarith
  have hdiv_ge : 0 ≤ (1 - q) / w := div_nonneg h1q_nn hw_nn
  have h1q_le_w : 1 - q ≤ w := by
    dsimp [w]
    rw [ProbabilityTheory.communityEmptyProb_def]
    exact le_add_of_nonneg_right (mul_nonneg hq0 (pow_nonneg (by linarith) M))
  have hdiv_le : (1 - q) / w ≤ 1 := by
    by_cases hw0 : w = 0
    · simp [hw0]
    · exact (div_le_one (lt_of_le_of_ne hw_nn (Ne.symm hw0))).mpr h1q_le_w
  have hbin_w_nn : 0 ≤ Real.binEntropy ((1 - q) / w) / Real.log 2 :=
    div_nonneg (Real.binEntropy_nonneg hdiv_ge hdiv_le) hlog2_pos.le
  have hbin_q_le : Real.binEntropy q / Real.log 2 ≤ 1 := binEntropy_div_log2_le_one q
  have hdiff_nn : 0 ≤ Real.binEntropy q - w * Real.binEntropy ((1 - q) / w) := by
    by_cases hw0 : w = 0
    · have hq1_eq : q = 1 := by linarith
      subst hq1_eq
      simp [Real.binEntropy_one, hw0]
    · have hconc := Real.strictConcave_binEntropy.concaveOn.2
        ⟨hdiv_ge, hdiv_le⟩ ⟨le_rfl, zero_le_one⟩ hw_nn (by linarith) (by ring : w + (1 - w) = 1)
      simp only [smul_eq_mul, Real.binEntropy_zero, mul_zero, add_zero] at hconc
      rw [mul_div_cancel₀ _ hw0, Real.binEntropy_one_sub q] at hconc
      linarith
  refine ⟨?_, ?_⟩
  · rw [← mul_div_assoc, ← sub_div]
    exact div_nonneg hdiff_nn hlog2_pos.le
  · linarith [mul_nonneg hw_nn hbin_w_nn]

/-- Both asymptotic improvement claims comparing Algorithm 1 to Nikolopoulos et al.
(`nikolopoulos2021group2`, `main.tex:724`):
(a) For fixed $q \in (0, 1]$ and $p \in [0, 1]$, as $F \to \infty$ (with arbitrary family sizes
$M_F$), the first-term ratio $\frac{F (h_2(q) - w_F h_2((1-q)/w_F))}{F q (\log_2 F + M_F)} \to 0$;
(b) For fixed $q \in (0, 1]$ and $p \in (0, 1]$, as $n \to \infty$, the second-term ratio
$\frac{n q (h_2(p) + p)}{n q p \log_2 n} \to 0$. -/
theorem sec5_family_improves_nikolopoulos :
    (∀ {q p : ℝ} (_hq0 : 0 < q) (_hq1 : q ≤ 1) (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
        (M : ℕ → ℕ),
      Tendsto (fun F : ℕ ↦
        let w := ProbabilityTheory.communityEmptyProb (M F) q p
        ((F : ℝ) *
            (Real.binEntropy q / Real.log 2 - w * (Real.binEntropy ((1 - q) / w) / Real.log 2))) /
          ((F : ℝ) * q * (Real.logb 2 (F : ℝ) + (M F : ℝ)))) atTop (𝓝 0)) ∧
    (∀ {q p : ℝ} (_hq0 : 0 < q) (_hq1 : q ≤ 1) (_hp0 : 0 < p) (_hp1 : p ≤ 1),
      Tendsto (fun n : ℕ ↦
        ((n : ℝ) * q * (Real.binEntropy p / Real.log 2 + p)) /
          ((n : ℝ) * q * p * Real.logb 2 (n : ℝ))) atTop (𝓝 0)) := by
  have hlogb_top : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (b := 2) (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_⟩
  · intro q p hq0 hq1 hp0 hp1 M
    have hinv_top : Tendsto (fun F : ℕ ↦ q * Real.logb 2 (F : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hq0 hlogb_top
    have hupper : Tendsto (fun F : ℕ ↦ 1 / (q * Real.logb 2 (F : ℝ))) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hinv_top).congr fun F ↦ by simp [one_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with F hF
      have hF_pos : (0 : ℝ) < F := by exact_mod_cast (by omega : 0 < F)
      have hlog_pos : 0 < Real.logb 2 (F : ℝ) :=
        Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < F))
      have hM_nn : (0 : ℝ) ≤ (M F : ℝ) := Nat.cast_nonneg _
      have hb := (family_first_term_bounds hq0.le hq1 hp0 hp1 (M := M F)).1
      positivity
    · filter_upwards [eventually_ge_atTop 2] with F hF
      have hF_pos : (0 : ℝ) < F := by exact_mod_cast (by omega : 0 < F)
      have hlog_pos : 0 < Real.logb 2 (F : ℝ) :=
        Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < F))
      have hM_nn : (0 : ℝ) ≤ (M F : ℝ) := Nat.cast_nonneg _
      have hb := family_first_term_bounds hq0.le hq1 hp0 hp1 (M := M F)
      have hden_le : q * Real.logb 2 (F : ℝ) ≤ q * (Real.logb 2 (F : ℝ) + (M F : ℝ)) := by
        nlinarith
      calc
        ((F : ℝ) *
            (Real.binEntropy q / Real.log 2 -
              ProbabilityTheory.communityEmptyProb (M F) q p *
                (Real.binEntropy ((1 - q) /
                  ProbabilityTheory.communityEmptyProb (M F) q p) / Real.log 2))) /
            ((F : ℝ) * q * (Real.logb 2 (F : ℝ) + (M F : ℝ)))
          = (Real.binEntropy q / Real.log 2 -
              ProbabilityTheory.communityEmptyProb (M F) q p *
                (Real.binEntropy ((1 - q) /
                  ProbabilityTheory.communityEmptyProb (M F) q p) / Real.log 2)) /
              (q * (Real.logb 2 (F : ℝ) + (M F : ℝ))) := by
            rw [mul_assoc (F : ℝ) q, mul_div_mul_left _ _ hF_pos.ne']
        _ ≤ 1 / (q * (Real.logb 2 (F : ℝ) + (M F : ℝ))) :=
            div_le_div_of_nonneg_right hb.2 (by positivity)
        _ ≤ 1 / (q * Real.logb 2 (F : ℝ)) :=
            one_div_le_one_div_of_le (mul_pos hq0 hlog_pos) hden_le
  · intro q p hq0 _ hp0 _
    have hinv : Tendsto (fun n : ℕ ↦ (Real.logb 2 (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlogb_top
    have hlim : Tendsto
        (fun n : ℕ ↦ ((Real.binEntropy p / Real.log 2 + p) / p) * (Real.logb 2 (n : ℝ))⁻¹)
        atTop (𝓝 0) := by
      simpa using hinv.const_mul ((Real.binEntropy p / Real.log 2 + p) / p)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn_ne, hq0.ne', hp0.ne']

/-! ### 5.3 Combinatorial $d$-Uniform Model (`gonen2022group`, `main.tex:726-728`) -/

/-- Exact recovery in the combinatorial $d$-uniform model (`gonen2022group`, `main.tex:726-728`):
placing the uniform prior `uniformEdgesPMF E hE` on a nonempty family `E` of $d$-element edges
yields $H_2(X) = \log_2 |E|$ and $\mu = d$, and `regularGreedyAdaptiveTree` (the $d$-regular
refinement of Algorithm 1) recovers $e^*$ with error probability $0$ (probability $1$) using at most
$(1 / \log_2(1 / (1 - c))) \log_2 |E| + d / (1 - 2c) + 1$ tests in expectation, improving the
$O(\log |E| + d \log^2 d)$ bound of `gonen2022group` to $O(\log |E| + d)$. -/
theorem sec5_combinatorial_uniform_recovery {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (hE : E.Nonempty) (d : ℕ) (hreg : ∀ e ∈ E, e.card = d)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    let 𝒟 := ProbabilityTheory.uniformEdgesPMF E hE
    let T := ProbabilityTheory.regularGreedyAdaptiveTree 𝒟 c
    priorEntropy 𝒟 = Real.logb 2 (E.card : ℝ) ∧
    expectedInfected 𝒟 = (d : ℝ) ∧
    adaptiveErrorProb 𝒟 T = 0 ∧
    adaptiveExpectedTests 𝒟 T ≤
      (1 / Real.logb 2 (1 / (1 - c))) * Real.logb 2 (E.card : ℝ) +
        (d : ℝ) / (1 - 2 * c) + 1 := by
  intro 𝒟 T
  have hH : priorEntropy 𝒟 = Real.logb 2 (E.card : ℝ) :=
    ProbabilityTheory.pmfEntropyBase_uniformEdgesPMF E hE
  have hsupp_reg : ∀ e ∈ 𝒟.support, e.card = d := fun e he ↦ by
    rw [ProbabilityTheory.uniformEdgesPMF_support] at he
    exact hreg e he
  have hμ : expectedInfected 𝒟 = (d : ℝ) := by
    rw [eq_mu_double_counting]
    have hsum : ∑ e : Finset V, (𝒟 e).toReal * (e.card : ℝ) =
        ∑ e : Finset V, (𝒟 e).toReal * (d : ℝ) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ 𝒟.support
      · rw [hsupp_reg e he]
      · have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using he
        simp [h0]
    rw [hsum, ← Finset.sum_mul, 𝒟.sum_toReal_eq_one, one_mul]
  have herr : adaptiveErrorProb 𝒟 T = 0 :=
    ProbabilityTheory.hypergraphErrorProb_regularGreedyAdaptiveTree_eq_zero 𝒟 d hsupp_reg hc0 hc1
  have hcost := ProbabilityTheory.hypergraphExpectedCost_regularGreedyAdaptiveTree_le
    𝒟 d hsupp_reg hc0 hc1
  change adaptiveExpectedTests 𝒟 T ≤
    priorEntropy 𝒟 / Real.logb 2 (1 / (1 - c)) + 1 + (d : ℝ) / (1 - 2 * c) at hcost
  rw [hH] at hcost
  refine ⟨hH, hμ, herr, ?_⟩
  linarith [show Real.logb 2 (E.card : ℝ) / Real.logb 2 (1 / (1 - c)) =
    (1 / Real.logb 2 (1 / (1 - c))) * Real.logb 2 (E.card : ℝ) by ring]

/-! ### 5.4 Stochastic Block Infection Model (`ahn2023adaptive`, `main.tex:730-738`) -/

/-- Single-community law of the zero-inter-community ($q_2 = 0$, $q_1 = q$) Stochastic Block
Infection Model (`ahn2023adaptive`, `main.tex:730-738`) on $k$ vertices: first sample a seed set
$S \sim \text{Bernoulli}(p)^{\otimes k}$, then independently infect each non-seed vertex $v \notin
S$
with probability $1 - (1 - q)^{|S|}$ while keeping every seed $v \in S$ infected with probability
$1$. -/
noncomputable def sbimSingleCommunityPMF (k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) : PMF (Finset (Fin k)) :=
  (ProbabilityTheory.indepInfectionPMF (fun _ : Fin k ↦ p) (fun _ ↦ hp)).bind fun S ↦
    ProbabilityTheory.indepInfectionPMF
      (fun v : Fin k ↦ if v ∈ S then (1 : ℝ) else 1 - (1 - q) ^ S.card)
      (fun v ↦ by
        split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · have h1 : 0 ≤ (1 - q) ^ S.card := pow_nonneg (by linarith [hq.2]) _
          have h2 : (1 - q) ^ S.card ≤ 1 := pow_le_one₀ (by linarith [hq.2]) (by linarith [hq.1])
          exact ⟨by linarith, by linarith⟩)

/-- Definitional unfolding of `sbimSingleCommunityPMF`. -/
lemma sbimSingleCommunityPMF_def (k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    sbimSingleCommunityPMF k p q hp hq =
      (ProbabilityTheory.indepInfectionPMF (fun _ : Fin k ↦ p) (fun _ ↦ hp)).bind fun S ↦
        ProbabilityTheory.indepInfectionPMF
          (fun v : Fin k ↦ if v ∈ S then (1 : ℝ) else 1 - (1 - q) ^ S.card)
          (fun v ↦ by
            split_ifs
            · exact ⟨zero_le_one, le_rfl⟩
            · have h1 : 0 ≤ (1 - q) ^ S.card := pow_nonneg (by linarith [hq.2]) _
              have h2 : (1 - q) ^ S.card ≤ 1 :=
                pow_le_one₀ (by linarith [hq.2]) (by linarith [hq.1])
              exact ⟨by linarith, by linarith⟩) := by
  unfold sbimSingleCommunityPMF
  rfl

/-- Zero-inter-community ($q_2 = 0$, $q_1 = q$) Stochastic Block Infection Model prior
`sbimZeroInterPrior m k p q hp hq` (`ahn2023adaptive`, `main.tex:730-738`) across $m$ independent
communities of $k$ nodes each (`V = Fin m × Fin k`). -/
noncomputable def sbimZeroInterPrior (m k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) : HypergraphPrior (Fin m × Fin k) :=
  (PMF.pi (fun _ : Fin m ↦ sbimSingleCommunityPMF k p q hp hq)).map fun f ↦
    Finset.univ.biUnion fun i : Fin m ↦ (f i).image (i, ·)

/-- Definitional unfolding of `sbimZeroInterPrior`. -/
lemma sbimZeroInterPrior_def (m k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    sbimZeroInterPrior m k p q hp hq =
      (PMF.pi (fun _ : Fin m ↦ sbimSingleCommunityPMF k p q hp hq)).map fun f ↦
        Finset.univ.biUnion fun i : Fin m ↦ (f i).image (i, ·) := by
  unfold sbimZeroInterPrior
  rfl

private lemma one_sub_one_sub_pow_le_nat_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    1 - (1 - q) ^ n ≤ (n : ℝ) * q := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnn : 0 ≤ (1 - q) ^ n := pow_nonneg (by linarith) n
    have hle1 : (1 - q) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc
      1 - (1 - q) ^ (n + 1) = (1 - (1 - q) ^ n) + q * (1 - q) ^ n := by ring
      _ ≤ (n : ℝ) * q + q * 1 := add_le_add ih (mul_le_mul_of_nonneg_left hle1 hq0)
      _ = ((n + 1 : ℕ) : ℝ) * q := by push_cast; ring

private lemma nodeProb_sbimSingleCommunityPMF_eq (k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (j₀ : Fin k) :
    nodeProb (sbimSingleCommunityPMF k p q hp hq) j₀ =
      ∑ S : Finset (Fin k),
        (ProbabilityTheory.indepInfectionPMF (fun _ : Fin k ↦ p) (fun _ ↦ hp) S).toReal *
          (if j₀ ∈ S then (1 : ℝ) else 1 - (1 - q) ^ S.card) := by
  let ν₀ := ProbabilityTheory.indepInfectionPMF (fun _ : Fin k ↦ p) (fun _ ↦ hp)
  let K : Finset (Fin k) → PMF (Finset (Fin k)) := fun S ↦
    ProbabilityTheory.indepInfectionPMF
      (fun v : Fin k ↦ if v ∈ S then (1 : ℝ) else 1 - (1 - q) ^ S.card)
      (fun v ↦ by
        split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · have h1 : 0 ≤ (1 - q) ^ S.card := pow_nonneg (by linarith [hq.2]) _
          have h2 : (1 - q) ^ S.card ≤ 1 := pow_le_one₀ (by linarith [hq.2]) (by linarith [hq.1])
          exact ⟨by linarith, by linarith⟩)
  have hsingle : sbimSingleCommunityPMF k p q hp hq = ν₀.bind K :=
    sbimSingleCommunityPMF_def k p q hp hq
  rw [nodeProb_def, hsingle]
  have htoReal : ∀ e : Finset (Fin k),
      (ν₀.bind K e).toReal = ∑ S : Finset (Fin k), (ν₀ S).toReal * (K S e).toReal := by
    intro e
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum
        (fun S _ ↦ ENNReal.mul_ne_top (ν₀.apply_ne_top S) ((K S).apply_ne_top e))]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [ENNReal.toReal_mul]
  have hsplit : ∀ e : Finset (Fin k),
      (if j₀ ∈ e then (ν₀.bind K e).toReal else 0) =
        ∑ S : Finset (Fin k), (ν₀ S).toReal * (if j₀ ∈ e then (K S e).toReal else 0) := by
    intro e
    rw [htoReal e]
    by_cases hje : j₀ ∈ e <;> simp [hje]
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.mul_sum]
  have hKS : (∑ e : Finset (Fin k), if j₀ ∈ e then (K S e).toReal else 0) =
      if j₀ ∈ S then (1 : ℝ) else 1 - (1 - q) ^ S.card := by
    rw [← ProbabilityTheory.nodeInfectionProb_def (K S) j₀]
    exact ProbabilityTheory.nodeInfectionProb_indepInfectionPMF _ _ j₀
  rw [hKS]

private lemma nodeProb_sbimSingleCommunityPMF_le (k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (j₀ : Fin k) :
    nodeProb (sbimSingleCommunityPMF k p q hp hq) j₀ ≤ p + ((k : ℝ) - 1) * p * q := by
  let ν₀ := ProbabilityTheory.indepInfectionPMF (fun _ : Fin k ↦ p) (fun _ ↦ hp)
  rw [nodeProb_sbimSingleCommunityPMF_eq k p q hp hq j₀]
  have hterm_le : ∀ S : Finset (Fin k),
      (ν₀ S).toReal * (if j₀ ∈ S then (1 : ℝ) else 1 - (1 - q) ^ S.card) ≤
        (if j₀ ∈ S then (ν₀ S).toReal else 0) +
          q * ((ν₀ S).toReal * (if j₀ ∉ S then (S.card : ℝ) else 0)) := fun S ↦ by
    by_cases hjS : j₀ ∈ S
    · simp [hjS]
    · simp only [hjS, not_false_eq_true, ↓reduceIte, zero_add]
      have hbern := one_sub_one_sub_pow_le_nat_mul hq.1 hq.2 S.card
      have hmul := mul_le_mul_of_nonneg_left hbern (ENNReal.toReal_nonneg : 0 ≤ (ν₀ S).toReal)
      linarith
  have hsum_mem : ∑ S : Finset (Fin k), (if j₀ ∈ S then (ν₀ S).toReal else 0) = p := by
    rw [← ProbabilityTheory.nodeInfectionProb_def ν₀ j₀]
    exact ProbabilityTheory.nodeInfectionProb_indepInfectionPMF _ _ j₀
  have hcard_le : ∀ S : Finset (Fin k),
      (if j₀ ∉ S then (S.card : ℝ) else 0) ≤
        ∑ u ∈ Finset.univ.erase j₀, if u ∈ S then (1 : ℝ) else 0 := fun S ↦ by
    by_cases hjS : j₀ ∈ S
    · simp only [hjS, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    · simp only [hjS, not_false_eq_true, ↓reduceIte]
      have hsub : S ⊆ Finset.univ.erase j₀ := fun u hu ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hjS (h ▸ hu), Finset.mem_univ u⟩
      have hfilt : (Finset.univ.erase j₀).filter (· ∈ S) = S := by
        ext u
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_not : ∑ S : Finset (Fin k), (ν₀ S).toReal * (if j₀ ∉ S then (S.card : ℝ) else 0) ≤
      ((k : ℝ) - 1) * p := by
    calc
      ∑ S : Finset (Fin k), (ν₀ S).toReal * (if j₀ ∉ S then (S.card : ℝ) else 0)
          ≤ ∑ S : Finset (Fin k),
              ∑ u ∈ Finset.univ.erase j₀, if u ∈ S then (ν₀ S).toReal else 0 := by
            refine Finset.sum_le_sum fun S _ ↦ ?_
            refine (mul_le_mul_of_nonneg_left (hcard_le S) ENNReal.toReal_nonneg).trans_eq ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
      _ = ∑ u ∈ Finset.univ.erase j₀, ∑ S : Finset (Fin k), if u ∈ S then (ν₀ S).toReal else 0 :=
          Finset.sum_comm
      _ = ∑ _u ∈ Finset.univ.erase j₀, p := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← ProbabilityTheory.nodeInfectionProb_def ν₀ u]
          exact ProbabilityTheory.nodeInfectionProb_indepInfectionPMF _ _ u
      _ = ((k : ℝ) - 1) * p := by
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; exact Fin.elim0 j₀
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk1, Nat.cast_one]
  calc
    ∑ S : Finset (Fin k), (ν₀ S).toReal * (if j₀ ∈ S then (1 : ℝ) else 1 - (1 - q) ^ S.card)
        ≤ ∑ S : Finset (Fin k),
            ((if j₀ ∈ S then (ν₀ S).toReal else 0) +
              q * ((ν₀ S).toReal * (if j₀ ∉ S then (S.card : ℝ) else 0))) :=
          Finset.sum_le_sum fun S _ ↦ hterm_le S
    _ = (∑ S : Finset (Fin k), if j₀ ∈ S then (ν₀ S).toReal else 0) +
          q * ∑ S : Finset (Fin k), (ν₀ S).toReal * (if j₀ ∉ S then (S.card : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ p + q * (((k : ℝ) - 1) * p) := by
          rw [hsum_mem]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hsum_not hq.1) p
    _ = p + ((k : ℝ) - 1) * p * q := by ring

private lemma nodeProb_sbimZeroInterPrior_eq (m k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (i₀ : Fin m) (j₀ : Fin k) :
    nodeProb (sbimZeroInterPrior m k p q hp hq) (i₀, j₀) =
      nodeProb (sbimSingleCommunityPMF k p q hp hq) j₀ := by
  let ν := sbimSingleCommunityPMF k p q hp hq
  let μ := PMF.pi (fun _ : Fin m ↦ ν)
  let g : (Fin m → Finset (Fin k)) → Finset (Fin m × Fin k) := fun f ↦
    Finset.univ.biUnion fun i : Fin m ↦ (f i).image (i, ·)
  have hprior : sbimZeroInterPrior m k p q hp hq = μ.map g := sbimZeroInterPrior_def m k p q hp hq
  have hmem_iff : ∀ f : Fin m → Finset (Fin k), (i₀, j₀) ∈ g f ↔ j₀ ∈ f i₀ := fun f ↦ by
    simp [g]
  rw [nodeProb_def, hprior]
  have hmap_toReal : ∀ e : Finset (Fin m × Fin k),
      (μ.map g e).toReal = ∑ f : Fin m → Finset (Fin k), if e = g f then (μ f).toReal else 0 := by
    intro e
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun f _ ↦ by split_ifs <;> simp [μ.apply_ne_top f])]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs <;> simp
  have hsplit : ∀ e : Finset (Fin m × Fin k),
      (if (i₀, j₀) ∈ e then (μ.map g e).toReal else 0) =
        ∑ f : Fin m → Finset (Fin k),
          if (i₀, j₀) ∈ e ∧ e = g f then (μ f).toReal else 0 := by
    intro e
    rw [hmap_toReal e]
    by_cases he : (i₀, j₀) ∈ e <;> simp [he]
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  have hcollapse :
      (∑ f : Fin m → Finset (Fin k), ∑ e : Finset (Fin m × Fin k),
          if (i₀, j₀) ∈ e ∧ e = g f then (μ f).toReal else 0) =
        ∑ f : Fin m → Finset (Fin k),
          if j₀ ∈ f i₀ then (μ f).toReal else 0 := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_eq_single (g f)]
    · simp [hmem_iff f]
    · intro e _ he
      simp [he]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hcollapse]
  let F : Fin m → Finset (Fin k) → ℝ := fun i T ↦
    if i = i₀ then (if j₀ ∈ T then (ν T).toReal else 0) else (ν T).toReal
  have hprod_eq : ∀ f : Fin m → Finset (Fin k),
      (if j₀ ∈ f i₀ then (μ f).toReal else 0) = ∏ i : Fin m, F i (f i) := fun f ↦ by
    have hμ_toReal : (μ f).toReal = ∏ i : Fin m, (ν (f i)).toReal := by
      dsimp only [μ]
      rw [PMF.pi_apply]
      exact ENNReal.toReal_prod (Finset.univ : Finset (Fin m)) (fun i ↦ ν (f i))
    by_cases hf : j₀ ∈ f i₀
    · simp only [hf, ↓reduceIte, hμ_toReal]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp [F, hf]
      · simp [F, hi]
    · simp only [hf, ↓reduceIte]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [F, hf]
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum F, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have htail : ∏ i ∈ Finset.univ.erase i₀, ∑ T : Finset (Fin k), F i T = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hcongr : ∑ T : Finset (Fin k), F i T = ∑ T : Finset (Fin k), (ν T).toReal :=
      Finset.sum_congr rfl fun T _ ↦ by simp [F, hne]
    rw [hcongr, ν.sum_toReal_eq_one]
  rw [htail, mul_one, nodeProb_def]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp [F, ν]

/-- Marginal infection probability bound for `sbimZeroInterPrior` (`main.tex:735`):
every vertex `(i, j)` has marginal infection probability at most $p + (k - 1) p q$
(and at most $k p (1/k + q)$ when $1 \le k$). -/
theorem sbimZeroInterPrior_nodeProb_le (m k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (v : Fin m × Fin k) :
    nodeProb (sbimZeroInterPrior m k p q hp hq) v ≤ p + ((k : ℝ) - 1) * p * q := by
  rcases v with ⟨i₀, j₀⟩
  rw [nodeProb_sbimZeroInterPrior_eq m k p q hp hq i₀ j₀]
  exact nodeProb_sbimSingleCommunityPMF_le k p q hp hq j₀

private lemma le_expectedInfected_sbimZeroInterPrior (m k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    (m : ℝ) * (k : ℝ) * p ≤ expectedInfected (sbimZeroInterPrior m k p q hp hq) := by
  rw [expectedInfected_def]
  have hge : ∀ v : Fin m × Fin k, p ≤ nodeProb (sbimZeroInterPrior m k p q hp hq) v := by
    rintro ⟨i₀, j₀⟩
    rw [nodeProb_sbimZeroInterPrior_eq, nodeProb_sbimSingleCommunityPMF_eq]
    let ν₀ := ProbabilityTheory.indepInfectionPMF (fun _ : Fin k ↦ p) (fun _ ↦ hp)
    have hsum_mem : ∑ S : Finset (Fin k), (if j₀ ∈ S then (ν₀ S).toReal else 0) = p := by
      rw [← ProbabilityTheory.nodeInfectionProb_def ν₀ j₀]
      exact ProbabilityTheory.nodeInfectionProb_indepInfectionPMF _ _ j₀
    conv_lhs => rw [← hsum_mem]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    by_cases hjS : j₀ ∈ S
    · simp only [hjS, ↓reduceIte, mul_one]
      dsimp only [ν₀]
      rfl
    · simp only [hjS, ↓reduceIte]
      have hpow : (1 - q) ^ S.card ≤ 1 := pow_le_one₀ (by linarith [hq.2]) (by linarith [hq.1])
      exact mul_nonneg ENNReal.toReal_nonneg (by linarith)
  calc
    (m : ℝ) * (k : ℝ) * p
        = ∑ _v : Fin m × Fin k, p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
    _ ≤ ∑ v : Fin m × Fin k, nodeProb (sbimZeroInterPrior m k p q hp hq) v :=
          Finset.sum_le_sum fun v _ ↦ hge v

/-- Expected infection upper bound for `sbimZeroInterPrior` (`main.tex:735`):
when $1 \le k$, $\mu \le m k^2 p (1 / k + q)$. -/
theorem sec5_sbim_expectedInfected_le (m k : ℕ) (hk : 1 ≤ k) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    expectedInfected (sbimZeroInterPrior m k p q hp hq) ≤
      (m : ℝ) * (k : ℝ) ^ 2 * p * (1 / (k : ℝ) + q) := by
  rw [expectedInfected_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hle : ∀ v : Fin m × Fin k,
      nodeProb (sbimZeroInterPrior m k p q hp hq) v ≤ (k : ℝ) * p * (1 / (k : ℝ) + q) := fun v ↦ by
    have h1 := sbimZeroInterPrior_nodeProb_le m k p q hp hq v
    have h2 : p + ((k : ℝ) - 1) * p * q ≤ (k : ℝ) * p * (1 / (k : ℝ) + q) := by
      have hsub : (k : ℝ) * p * (1 / (k : ℝ) + q) - (p + ((k : ℝ) - 1) * p * q) = p * q := by
        field_simp [hk_pos.ne']
        ring
      linarith [mul_nonneg hp.1 hq.1]
    exact h1.trans h2
  calc
    ∑ v : Fin m × Fin k, nodeProb (sbimZeroInterPrior m k p q hp hq) v
        ≤ ∑ _v : Fin m × Fin k, (k : ℝ) * p * (1 / (k : ℝ) + q) :=
      Finset.sum_le_sum fun v _ ↦ hle v
    _ = (m : ℝ) * (k : ℝ) ^ 2 * p * (1 / (k : ℝ) + q) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring

private lemma pmfEntropyBase_bind_ge {α β : Type*} [Fintype α] [Fintype β]
    (D : ℕ) (hD : 2 ≤ D) (μ : PMF α) (K : α → PMF β) :
    ∑ a : α, (μ a).toReal * InformationTheory.pmfEntropyBase D (K a) ≤
      InformationTheory.pmfEntropyBase D (μ.bind K) := by
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hpoint : ∀ b : β,
      ∑ a : α, (μ a).toReal * Real.negMulLog ((K a b).toReal) ≤
        Real.negMulLog (((μ.bind K) b).toReal) := by
    intro b
    have hbind : ((μ.bind K) b).toReal = ∑ a : α, (μ a).toReal * (K a b).toReal := by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum
          (fun a _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top a) ((K a).apply_ne_top b))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ENNReal.toReal_mul]
    rw [hbind]
    simpa [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum
      (t := (Finset.univ : Finset α))
      (w := fun a ↦ (μ a).toReal)
      (p := fun a ↦ (K a b).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg)
      μ.sum_toReal_eq_one
      (fun _ _ ↦ ENNReal.toReal_nonneg)
  have hsum : ∑ a : α, (μ a).toReal * ∑ b : β, Real.negMulLog ((K a b).toReal) ≤
      ∑ b : β, Real.negMulLog (((μ.bind K) b).toReal) := by
    calc
      ∑ a : α, (μ a).toReal * ∑ b : β, Real.negMulLog ((K a b).toReal)
          = ∑ a : α, ∑ b : β, (μ a).toReal * Real.negMulLog ((K a b).toReal) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
      _ = ∑ b : β, ∑ a : α, (μ a).toReal * Real.negMulLog ((K a b).toReal) := Finset.sum_comm
      _ ≤ ∑ b : β, Real.negMulLog (((μ.bind K) b).toReal) :=
            Finset.sum_le_sum fun b _ ↦ hpoint b
  rw [InformationTheory.pmfEntropyBase_def]
  have hlhs : ∑ a : α, (μ a).toReal * InformationTheory.pmfEntropyBase D (K a) =
      (∑ a : α, (μ a).toReal * ∑ b : β, Real.negMulLog ((K a b).toReal)) / Real.log D := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [InformationTheory.pmfEntropyBase_def, mul_div_assoc]
  rw [hlhs]
  exact div_le_div_of_nonneg_right hsum hlogD_pos.le

/-- Conditioning-reduces-entropy lower bound for `sbimSingleCommunityPMF` (`main.tex:735-736`):
retaining only singleton seed sets $S = \{v\}$ yields
$H_2(X_1) \ge k (k - 1) p (1 - p)^{k - 1} h_2(q) / \ln 2$. -/
theorem sbimSingleCommunityPMF_entropy_ge (k : ℕ) (hk : 1 ≤ k) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    (k : ℝ) * ((k : ℝ) - 1) * p * (1 - p) ^ (k - 1) * (Real.binEntropy q / Real.log 2) ≤
      InformationTheory.pmfEntropyBase 2 (sbimSingleCommunityPMF k p q hp hq) := by
  let ν₀ := ProbabilityTheory.indepInfectionPMF (fun _ : Fin k ↦ p) (fun _ ↦ hp)
  let K : Finset (Fin k) → PMF (Finset (Fin k)) := fun S ↦
    ProbabilityTheory.indepInfectionPMF
      (fun v : Fin k ↦ if v ∈ S then (1 : ℝ) else 1 - (1 - q) ^ S.card)
      (fun v ↦ by
        split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · have h1 : 0 ≤ (1 - q) ^ S.card := pow_nonneg (by linarith [hq.2]) _
          have h2 : (1 - q) ^ S.card ≤ 1 := pow_le_one₀ (by linarith [hq.2]) (by linarith [hq.1])
          exact ⟨by linarith, by linarith⟩)
  have hbind_eq : sbimSingleCommunityPMF k p q hp hq = ν₀.bind K :=
    sbimSingleCommunityPMF_def k p q hp hq
  rw [hbind_eq]
  have hcond := pmfEntropyBase_bind_ge 2 (by norm_num) ν₀ K
  let singletons : Finset (Finset (Fin k)) :=
    Finset.univ.image (fun v₀ : Fin k ↦ ({v₀} : Finset (Fin k)))
  have hsub_le : ∑ S ∈ singletons, (ν₀ S).toReal * InformationTheory.pmfEntropyBase 2 (K S) ≤
      ∑ S : Finset (Fin k), (ν₀ S).toReal * InformationTheory.pmfEntropyBase 2 (K S) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ singletons) fun S _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (InformationTheory.pmfEntropyBase_nonneg 2 (K S))
  have hsing_sum :
      ∑ S ∈ singletons, (ν₀ S).toReal * InformationTheory.pmfEntropyBase 2 (K S) =
        ∑ v₀ : Fin k, (ν₀ {v₀}).toReal * InformationTheory.pmfEntropyBase 2 (K {v₀}) :=
    Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h
  have hterm : ∀ v₀ : Fin k,
      (ν₀ {v₀}).toReal * InformationTheory.pmfEntropyBase 2 (K {v₀}) =
        (p * (1 - p) ^ (k - 1)) * (((k : ℝ) - 1) * (Real.binEntropy q / Real.log 2)) := by
    intro v₀
    have hν₀ : (ν₀ {v₀}).toReal = p * (1 - p) ^ (k - 1) := by
      rw [ProbabilityTheory.indepInfectionPMF_toReal,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
      simp only [Finset.mem_singleton, ↓reduceIte]
      have hprod_tail : ∏ v ∈ Finset.univ.erase v₀,
          (if v = v₀ then p else 1 - p) = (1 - p) ^ (k - 1) := by
        calc
          ∏ v ∈ Finset.univ.erase v₀, (if v = v₀ then p else 1 - p)
              = ∏ _v ∈ Finset.univ.erase v₀, (1 - p) :=
            Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
          _ = (1 - p) ^ (Finset.univ.erase v₀).card := Finset.prod_const _
          _ = (1 - p) ^ (k - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
      rw [hprod_tail]
    have hK : InformationTheory.pmfEntropyBase 2 (K {v₀}) =
        ((k : ℝ) - 1) * (Real.binEntropy q / Real.log 2) := by
      dsimp only [K]
      rw [ProbabilityTheory.pmfEntropyBase_indepInfectionPMF,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
      simp only [Finset.mem_singleton, ↓reduceIte, Real.binEntropy_one, zero_div, zero_add]
      calc
        ∑ v ∈ Finset.univ.erase v₀,
            Real.binEntropy
              (if v = v₀ then (1 : ℝ) else 1 - (1 - q) ^ ({v₀} : Finset (Fin k)).card) /
              Real.log 2
            = ∑ _v ∈ Finset.univ.erase v₀, (Real.binEntropy q / Real.log 2) := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
          simp [hne]
        _ = ((Finset.univ.erase v₀).card : ℝ) * (Real.binEntropy q / Real.log 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((k : ℝ) - 1) * (Real.binEntropy q / Real.log 2) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
            Fintype.card_fin, Nat.cast_sub hk, Nat.cast_one]
    rw [hν₀, hK]
  calc
    (k : ℝ) * ((k : ℝ) - 1) * p * (1 - p) ^ (k - 1) * (Real.binEntropy q / Real.log 2)
        = ∑ _v₀ : Fin k,
            (p * (1 - p) ^ (k - 1)) * (((k : ℝ) - 1) * (Real.binEntropy q / Real.log 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    _ = ∑ v₀ : Fin k, (ν₀ {v₀}).toReal * InformationTheory.pmfEntropyBase 2 (K {v₀}) := by
          refine Finset.sum_congr rfl fun v₀ _ ↦ (hterm v₀).symm
    _ = ∑ S ∈ singletons, (ν₀ S).toReal * InformationTheory.pmfEntropyBase 2 (K S) :=
          hsing_sum.symm
    _ ≤ ∑ S : Finset (Fin k), (ν₀ S).toReal * InformationTheory.pmfEntropyBase 2 (K S) :=
          hsub_le
    _ ≤ InformationTheory.pmfEntropyBase 2 (ν₀.bind K) := hcond

private lemma pmfEntropyBase_map_of_injective {α β : Type*} [Fintype α] [Fintype β]
    (D : ℕ) (μ : PMF α) {g : α → β} (hg : Function.Injective g) :
    InformationTheory.pmfEntropyBase D (μ.map g) = InformationTheory.pmfEntropyBase D μ := by
  classical
  simp only [InformationTheory.pmfEntropyBase_def]
  congr 1
  let img : Finset β := (Finset.univ : Finset α).image g
  have hmap_apply : ∀ a : α, (μ.map g (g a)).toReal = (μ a).toReal := fun a ↦ by
    rw [PMF.map_apply, tsum_fintype]
    have hsingle : (∑ x : α, if g a = g x then μ x else 0) = μ a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa
        simp [show g a ≠ g x from fun h ↦ hxa (hg h.symm)]
      · intro ha
        exact (ha (Finset.mem_univ a)).elim
    rw [hsingle]
  have hzero : ∀ b ∈ (Finset.univ : Finset β),
      b ∉ img → Real.negMulLog ((μ.map g b).toReal) = 0 := fun b _ hb ↦ by
    have hnot : ∀ a : α, b ≠ g a := fun a hba ↦
      hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hba.symm⟩)
    have h0 : μ.map g b = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun a _ ↦ by simp [hnot a]
    simp [h0]
  rw [← Finset.sum_subset (Finset.subset_univ img) hzero,
    Finset.sum_image (fun a₁ _ a₂ _ h ↦ hg h)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hmap_apply a]

/-- Multi-community entropy lower bound for `sbimZeroInterPrior` (`main.tex:735-736`):
by additivity across the $m$ independent communities,
$H_2(X) \ge m k (k - 1) p (1 - p)^{k - 1} h_2(q) / \ln 2$. -/
theorem sbimZeroInterPrior_entropy_ge (m k : ℕ) (hk : 1 ≤ k) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    (m : ℝ) * (k : ℝ) * ((k : ℝ) - 1) * p * (1 - p) ^ (k - 1) *
        (Real.binEntropy q / Real.log 2) ≤
      priorEntropy (sbimZeroInterPrior m k p q hp hq) := by
  let g : (Fin m → Finset (Fin k)) → Finset (Fin m × Fin k) := fun f ↦
    Finset.univ.biUnion fun i : Fin m ↦ (f i).image (i, ·)
  have hg : Function.Injective g := by
    intro f₁ f₂ heq
    funext i
    ext j
    have h1 : (i, j) ∈ g f₁ ↔ j ∈ f₁ i := by simp [g]
    have h2 : (i, j) ∈ g f₂ ↔ j ∈ f₂ i := by simp [g]
    rw [← h1, ← h2, heq]
  have hpi : InformationTheory.pmfEntropyBase 2 (sbimZeroInterPrior m k p q hp hq) =
      (m : ℝ) * InformationTheory.pmfEntropyBase 2 (sbimSingleCommunityPMF k p q hp hq) := by
    rw [sbimZeroInterPrior_def, pmfEntropyBase_map_of_injective 2 _ hg,
      InformationTheory.pmfEntropyBase_pi_const]
  have hsingle := sbimSingleCommunityPMF_entropy_ge k hk p q hp hq
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc
    (m : ℝ) * (k : ℝ) * ((k : ℝ) - 1) * p * (1 - p) ^ (k - 1) *
        (Real.binEntropy q / Real.log 2)
        = (m : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) * p * (1 - p) ^ (k - 1) *
            (Real.binEntropy q / Real.log 2)) := by ring
    _ ≤ (m : ℝ) * InformationTheory.pmfEntropyBase 2 (sbimSingleCommunityPMF k p q hp hq) :=
          mul_le_mul_of_nonneg_left hsingle hm_nn
    _ = priorEntropy (sbimZeroInterPrior m k p q hp hq) := hpi.symm

/-- Unconditional regime inequality $\mu \le H(X)$ in the SBIM analysis (`main.tex:735-736`):
whenever $1 \le k$, $1 / k \le q$, and
$2 k q \le (k - 1) (1 - p)^{k - 1} h_2(q) / \ln 2$, combining `sec5_sbim_expectedInfected_le`
with `sbimZeroInterPrior_entropy_ge` yields $\mu \le H_2(X)$ and $H_2(X) + \mu \le 2 H_2(X)$. -/
theorem sec5_sbim_mu_le_entropy (m k : ℕ) (hk : 1 ≤ k) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hqk : 1 / (k : ℝ) ≤ q)
    (halg : 2 * (k : ℝ) * q ≤
      ((k : ℝ) - 1) * (1 - p) ^ (k - 1) * (Real.binEntropy q / Real.log 2)) :
    let 𝒟 := sbimZeroInterPrior m k p q hp hq
    expectedInfected 𝒟 ≤ priorEntropy 𝒟 ∧
    priorEntropy 𝒟 + expectedInfected 𝒟 ≤ 2 * priorEntropy 𝒟 := by
  intro 𝒟
  have hμ := sec5_sbim_expectedInfected_le m k hk p q hp hq
  have hH := sbimZeroInterPrior_entropy_ge m k hk p q hp hq
  have hcoeff : 0 ≤ (m : ℝ) * (k : ℝ) ^ 2 * p := by
    have hp0 : 0 ≤ p := hp.1
    positivity
  have hcoeff1 : 0 ≤ (m : ℝ) * (k : ℝ) * p := by
    have hp0 : 0 ≤ p := hp.1
    positivity
  have hμ_le : expectedInfected 𝒟 ≤
      (m : ℝ) * (k : ℝ) * ((k : ℝ) - 1) * p * (1 - p) ^ (k - 1) *
        (Real.binEntropy q / Real.log 2) := by
    calc
      expectedInfected 𝒟
          ≤ (m : ℝ) * (k : ℝ) ^ 2 * p * (1 / (k : ℝ) + q) := hμ
      _ ≤ (m : ℝ) * (k : ℝ) ^ 2 * p * (2 * q) :=
            mul_le_mul_of_nonneg_left (by linarith) hcoeff
      _ = (m : ℝ) * (k : ℝ) * p * (2 * (k : ℝ) * q) := by ring
      _ ≤ (m : ℝ) * (k : ℝ) * p *
            (((k : ℝ) - 1) * (1 - p) ^ (k - 1) * (Real.binEntropy q / Real.log 2)) :=
            mul_le_mul_of_nonneg_left halg hcoeff1
      _ = (m : ℝ) * (k : ℝ) * ((k : ℝ) - 1) * p * (1 - p) ^ (k - 1) *
            (Real.binEntropy q / Real.log 2) := by ring
  have hμH : expectedInfected 𝒟 ≤ priorEntropy 𝒟 := hμ_le.trans hH
  exact ⟨hμH, by linarith⟩

private lemma one_sub_nat_mul_le_one_sub_pow {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * p ≤ (1 - p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1p : 0 ≤ 1 - p := by linarith
    calc
      1 - ((n + 1 : ℕ) : ℝ) * p
          ≤ (1 - (n : ℝ) * p) * (1 - p) := by
            push_cast
            nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg p)]
      _ ≤ (1 - p) ^ n * (1 - p) := mul_le_mul_of_nonneg_right ih h1p
      _ = (1 - p) ^ (n + 1) := (pow_succ (1 - p) n).symm

/-- Explicit parameter regime for `sec5_sbim_mu_le_entropy` (`main.tex:735-736`):
whenever $k \ge 4$, $0 \le p$, $k p \le 1 / 4$, and $1 / k \le q \le 1 / 16$, we have
$h_2(q) / \ln 2 \ge 4 q$, $(k - 1) / k \ge 3 / 4$, and $(1 - p)^{k - 1} \ge 3 / 4$, so
$\mu \le H_2(X)$ holds unconditionally on `sbimZeroInterPrior m k p q hp hq`. -/
theorem sec5_sbim_mu_le_entropy_regime (m k : ℕ) (hk : 4 ≤ k) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hkp : (k : ℝ) * p ≤ 1 / 4) (hqk : 1 / (k : ℝ) ≤ q) (hq16 : q ≤ 1 / 16) :
    expectedInfected (sbimZeroInterPrior m k p q hp hq) ≤
      priorEntropy (sbimZeroInterPrior m k p q hp hq) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hq_pos : 0 < q := lt_of_lt_of_le (one_div_pos.mpr hk_pos) hqk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbin_ge : 4 * q ≤ Real.binEntropy q / Real.log 2 := by
    have h16 : (16 : ℝ) ≤ 1 / q := (le_div_iff₀ hq_pos).mpr (by linarith)
    have hlog_ge : 4 * Real.log 2 ≤ -Real.log q := by
      have h := Real.log_le_log (by norm_num) h16
      rw [one_div, Real.log_inv, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow] at h
      norm_num at h
      linarith
    have hneg_ge : q * (4 * Real.log 2) ≤ Real.negMulLog q := by
      rw [Real.negMulLog_def]
      dsimp only
      calc
        q * (4 * Real.log 2) ≤ q * (-Real.log q) := mul_le_mul_of_nonneg_left hlog_ge hq.1
        _ = -q * Real.log q := by ring
    have hbin : Real.negMulLog q ≤ Real.binEntropy q := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      have hnn : 0 ≤ Real.negMulLog (1 - q) :=
        Real.negMulLog_nonneg (by linarith [hq.2]) (by linarith [hq.1])
      linarith
    exact (le_div_iff₀ hlog2_pos).mpr (by linarith)
  have hpow_ge : (3 / 4 : ℝ) ≤ (1 - p) ^ (k - 1) := by
    have hbern := one_sub_nat_mul_le_one_sub_pow hp.2 (k - 1)
    have hsub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [hsub_cast] at hbern
    have hkp1 : ((k : ℝ) - 1) * p ≤ 1 / 4 := by nlinarith [hp.1]
    linarith
  have hk_ge : (3 / 4 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have halg : 2 * (k : ℝ) * q ≤
      ((k : ℝ) - 1) * (1 - p) ^ (k - 1) * (Real.binEntropy q / Real.log 2) := by
    have hprod1 : ((3 / 4 : ℝ) * (k : ℝ)) * (3 / 4 : ℝ) ≤ ((k : ℝ) - 1) * (1 - p) ^ (k - 1) :=
      mul_le_mul hk_ge hpow_ge (by norm_num) (by linarith)
    have hnonneg : 0 ≤ ((k : ℝ) - 1) * (1 - p) ^ (k - 1) :=
      mul_nonneg (by linarith) (pow_nonneg (by linarith [hp.2]) _)
    have hprod2 : (((3 / 4 : ℝ) * (k : ℝ)) * (3 / 4 : ℝ)) * (4 * q) ≤
        ((k : ℝ) - 1) * (1 - p) ^ (k - 1) * (Real.binEntropy q / Real.log 2) :=
      mul_le_mul hprod1 hbin_ge (by linarith [hq.1]) hnonneg
    have hkq_nn : 0 ≤ (k : ℝ) * q := mul_nonneg hk_pos.le hq.1
    linarith
  exact (sec5_sbim_mu_le_entropy m k hk1 p q hp hq hqk halg).1

/-- General Markov-tail bound for SBIM (`main.tex:738`): even without the asymptotic assumptions
$k p \ll m^{-\beta}$ and $1 \ll k q$ required by `ahn2023adaptive`, Theorem `theorem:final` yields
an adaptive tree for any hypergraph prior `𝒟` (and in particular `sbimZeroInterPrior m k p q hp hq`)
with success probability at least $1 - \varepsilon$ and expected cost at most
$(2 / \log_2(3/2)) H(X) + 2 \mu / \varepsilon$. -/
theorem sec5_sbim_general_markov_bound {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : AdaptiveAlgorithm V,
      1 - ε ≤ adaptiveSuccessProb 𝒟 T ∧
      adaptiveExpectedTests 𝒟 T ≤
        (2 / Real.logb 2 (3 / 2)) * priorEntropy 𝒟 + 2 * expectedInfected 𝒟 / ε :=
  ProbabilityTheory.exists_truncatedGreedy_markov_optimal 𝒟 hε

/-- Order-optimality of truncated Algorithm 1 under linear edge-size concentration and
$\mu \le H(X)$ (`main.tex:735-736`): if $\Pr(|e^*| > C \mu) \le \varepsilon$ and $\mu \le H(X)$,
Corollary `cor:concentr` guarantees success probability at least $1 - \varepsilon$ and expected
tests at most $(2 / \log_2(3/2) + 2 C) H(X)$, matching the entropy lower bound of Theorem
`theorem:lowerbound` up to a constant factor. -/
theorem sec5_sbim_optimal_of_concentration {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {C ε : ℝ} (hC : 0 ≤ C)
    (hconc : ∑ e : Finset V,
      (if C * expectedInfected 𝒟 < (e.card : ℝ) then (𝒟 e).toReal else 0) ≤ ε)
    (hμH : expectedInfected 𝒟 ≤ priorEntropy 𝒟) :
    ∃ T : AdaptiveAlgorithm V,
      1 - ε ≤ adaptiveSuccessProb 𝒟 T ∧
      adaptiveExpectedTests 𝒟 T ≤ (2 / Real.logb 2 (3 / 2) + 2 * C) * priorEntropy 𝒟 := by
  classical
  let f₂ : ℝ := C * expectedInfected 𝒟
  let E' : Finset (Finset V) := Finset.univ.filter fun e : Finset V ↦ (e.card : ℝ) ≤ f₂
  have hf₂ : 0 ≤ f₂ := mul_nonneg hC (ProbabilityTheory.expectedInfections_nonneg 𝒟)
  have hpart : ∑ e ∈ E', (𝒟 e).toReal +
      ∑ e : Finset V, (if f₂ < (e.card : ℝ) then (𝒟 e).toReal else 0) = 1 := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← 𝒟.sum_toReal_eq_one]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hle : (e.card : ℝ) ≤ f₂
    · simp [hle, not_lt.mpr hle]
    · simp [hle, lt_of_not_ge hle]
  have hconc' : 1 - ε ≤ ∑ e ∈ E', (𝒟 e).toReal := by linarith
  obtain ⟨T, hsucc, hcost⟩ := ProbabilityTheory.exists_truncatedGreedy_of_edge_concentration
    𝒟 E' (c := (1 / 3 : ℝ)) (f₂ := f₂) (ε := ε)
    (by norm_num) le_rfl hf₂ hconc' fun e he ↦ (Finset.mem_filter.mp he).2
  have hfrac : (1 : ℝ) / (1 - (1 / 3 : ℝ)) = 3 / 2 := by norm_num
  rw [hfrac] at hcost
  have hCμ : 2 * f₂ ≤ 2 * C * priorEntropy 𝒟 := by
    dsimp [f₂]
    nlinarith
  exact ⟨T, hsucc, by linarith⟩

/-- Unconditional order-optimality of truncated Algorithm 1 for `sbimZeroInterPrior` in the
regime $k \ge 4$, $k p \le 1 / 4$, $1 / k \le q \le 1 / 16$ under infection-count tail
concentration $\Pr(|e^*| > C \mu) \le \varepsilon$ (`main.tex:735-736`). -/
theorem sec5_sbim_optimal_of_concentration_regime (m k : ℕ) (hk : 4 ≤ k) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hkp : (k : ℝ) * p ≤ 1 / 4) (hqk : 1 / (k : ℝ) ≤ q) (hq16 : q ≤ 1 / 16)
    {C ε : ℝ} (hC : 0 ≤ C)
    (hconc : ∑ e : Finset (Fin m × Fin k),
      (if C * expectedInfected (sbimZeroInterPrior m k p q hp hq) < (e.card : ℝ) then
        (sbimZeroInterPrior m k p q hp hq e).toReal else 0) ≤ ε) :
    ∃ T : AdaptiveAlgorithm (Fin m × Fin k),
      1 - ε ≤ adaptiveSuccessProb (sbimZeroInterPrior m k p q hp hq) T ∧
      adaptiveExpectedTests (sbimZeroInterPrior m k p q hp hq) T ≤
        (2 / Real.logb 2 (3 / 2) + 2 * C) * priorEntropy (sbimZeroInterPrior m k p q hp hq) :=
  sec5_sbim_optimal_of_concentration (sbimZeroInterPrior m k p q hp hq) hC hconc
    (sec5_sbim_mu_le_entropy_regime m k hk p q hp hq hkp hqk hq16)

/-! ### 5.5 Non-Vacuity Witness -/

/-- Non-degenerate joint witness instantiating all Section 5 statistical/combinatorial models and
regimes: independent Bernoulli (`Fin 4`, $p_v = 1/2$), symmetric community (`Fin 4 × Fin 4`,
$q = 1/2, p = 1/2$), combinatorial $2$-uniform (`Fin 4`, all $6$ pairs), zero-inter-community
SBIM Markov bound ($m = 2, k = 4, p = 1/16, q = 1/4$), and zero-inter-community SBIM entropy
regime $\mu \le H_2(X)$ ($m = 2, k = 16, p = 1/64, q = 1/16$). -/
theorem part1_sec5_nonvacuity_witness :
    (∃ T1 : AdaptiveAlgorithm (Fin 4),
      1 - 1 / (2 : ℝ) ≤
        adaptiveSuccessProb (independentPrior (fun _ : Fin 4 ↦ (1 / 2 : ℝ))
          (fun _ ↦ ⟨by norm_num, by norm_num⟩)) T1) ∧
    (∃ T2 : AdaptiveAlgorithm (Fin 4 × Fin 4),
      (1 / 4 : ℝ) ≤
        adaptiveSuccessProb
          (familyPrior (Prod.fst : Fin 4 × Fin 4 → Fin 4)
            (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
            (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ ⟨by norm_num, by norm_num⟩)) T2) ∧
    (let E : Finset (Finset (Fin 4)) := Finset.powersetCard 2 Finset.univ
      have hE : E.Nonempty := ⟨{0, 1}, by decide⟩
      let 𝒟3 := ProbabilityTheory.uniformEdgesPMF E hE
      priorEntropy 𝒟3 = Real.logb 2 6 ∧
      expectedInfected 𝒟3 = 2 ∧
      adaptiveErrorProb 𝒟3 (ProbabilityTheory.regularGreedyAdaptiveTree 𝒟3 (1 / 3)) = 0) ∧
    (let hp : 0 ≤ (1 / 16 : ℝ) ∧ (1 / 16 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
      let hq : 0 ≤ (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
      let 𝒟4 := sbimZeroInterPrior 2 4 (1 / 16) (1 / 4) hp hq
      expectedInfected 𝒟4 ≤ 1 ∧
      ∃ T4 : AdaptiveAlgorithm (Fin 2 × Fin 4),
        1 / 2 ≤ adaptiveSuccessProb 𝒟4 T4 ∧
        adaptiveExpectedTests 𝒟4 T4 ≤
          (2 / Real.logb 2 (3 / 2)) * priorEntropy 𝒟4 + 4 * expectedInfected 𝒟4) ∧
    (let hp5 : 0 ≤ (1 / 64 : ℝ) ∧ (1 / 64 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
      let hq5 : 0 ≤ (1 / 16 : ℝ) ∧ (1 / 16 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
      let 𝒟5 := sbimZeroInterPrior 2 16 (1 / 64) (1 / 16) hp5 hq5
      1 / 2 ≤ expectedInfected 𝒟5 ∧
      expectedInfected 𝒟5 ≤ priorEntropy 𝒟5 ∧
      priorEntropy 𝒟5 + expectedInfected 𝒟5 ≤ 2 * priorEntropy 𝒟5 ∧
      ∃ T5 : AdaptiveAlgorithm (Fin 2 × Fin 16),
        1 / 2 ≤ adaptiveSuccessProb 𝒟5 T5 ∧
        adaptiveExpectedTests 𝒟5 T5 ≤
          (2 / Real.logb 2 (3 / 2) + 128) * priorEntropy 𝒟5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hμ : 0 < ∑ _v : Fin 4, (1 / 2 : ℝ) := by norm_num
    obtain ⟨T1, hsucc, _⟩ := sec5_independent_concentrated_bound
      (fun _ : Fin 4 ↦ (1 / 2 : ℝ)) (fun _ ↦ ⟨by norm_num, by norm_num⟩) hμ
    refine ⟨T1, le_trans ?_ hsucc⟩
    norm_num
  · have hM : ∀ j : Fin 4,
        (Finset.univ.filter (fun v : Fin 4 × Fin 4 ↦ v.1 = j)).card = 4 := by
      intro j; fin_cases j <;> decide
    obtain ⟨T2, hsucc, _⟩ := sec5_family_concentrated_bound
      (Prod.fst : Fin 4 × Fin 4 → Fin 4) (1 / 2) (1 / 2) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM
    refine ⟨T2, le_trans ?_ hsucc⟩
    simp only [Fintype.card_fin]
    norm_num
  · let E : Finset (Finset (Fin 4)) := Finset.powersetCard 2 Finset.univ
    have hE : E.Nonempty := ⟨{0, 1}, by decide⟩
    have hreg : ∀ e ∈ E, e.card = 2 := fun e he ↦ (Finset.mem_powersetCard.mp he).2
    have hcard : E.card = 6 := by decide
    obtain ⟨hH, hμ, herr, _⟩ := sec5_combinatorial_uniform_recovery E hE 2 hreg (c := (1 / 3 : ℝ))
      (by norm_num) (by norm_num)
    rw [hcard] at hH
    exact ⟨hH, hμ, herr⟩
  · have hp : 0 ≤ (1 / 16 : ℝ) ∧ (1 / 16 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
    have hq : 0 ≤ (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
    have hμ : expectedInfected (sbimZeroInterPrior 2 4 (1 / 16) (1 / 4) hp hq) ≤ 1 :=
      (sec5_sbim_expectedInfected_le 2 4 (by decide) (1 / 16) (1 / 4) hp hq).trans (by norm_num)
    obtain ⟨T4, hsucc, hcost⟩ := sec5_sbim_general_markov_bound
      (sbimZeroInterPrior 2 4 (1 / 16) (1 / 4) hp hq) (ε := (1 / 2 : ℝ)) (by norm_num)
    refine ⟨hμ, T4, by linarith, by linarith⟩
  · have hp5 : 0 ≤ (1 / 64 : ℝ) ∧ (1 / 64 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
    have hq5 : 0 ≤ (1 / 16 : ℝ) ∧ (1 / 16 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
    let 𝒟5 := sbimZeroInterPrior 2 16 (1 / 64) (1 / 16) hp5 hq5
    have hμ_ge : (1 / 2 : ℝ) ≤ expectedInfected 𝒟5 := by
      have h := le_expectedInfected_sbimZeroInterPrior 2 16 (1 / 64) (1 / 16) hp5 hq5
      norm_num at h
      exact h
    have hμH := sec5_sbim_mu_le_entropy_regime 2 16 (by decide) (1 / 64) (1 / 16) hp5 hq5
      (by norm_num) (by norm_num) (by norm_num)
    have hconc5 : ∑ e : Finset (Fin 2 × Fin 16),
        (if (64 : ℝ) * expectedInfected 𝒟5 < (e.card : ℝ) then (𝒟5 e).toReal else 0) ≤ 1 / 2 := by
      have hzero : ∑ e : Finset (Fin 2 × Fin 16),
          (if (64 : ℝ) * expectedInfected 𝒟5 < (e.card : ℝ) then (𝒟5 e).toReal else 0) = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        have hcard : (e.card : ℝ) ≤ 32 := by
          have hle : e.card ≤ Fintype.card (Fin 2 × Fin 16) := Finset.card_le_univ e
          have hcard32 : Fintype.card (Fin 2 × Fin 16) = 32 := by decide
          exact_mod_cast (hle.trans_eq hcard32)
        have hnot : ¬ (64 : ℝ) * expectedInfected 𝒟5 < (e.card : ℝ) := by linarith
        simp [hnot]
      linarith
    obtain ⟨T5, hsucc5, hcost5⟩ := sec5_sbim_optimal_of_concentration_regime 2 16 (by decide)
      (1 / 64) (1 / 16) hp5 hq5 (by norm_num) (by norm_num) (by norm_num)
      (C := (64 : ℝ)) (ε := (1 / 2 : ℝ)) (by norm_num) hconc5
    have hcost5' : adaptiveExpectedTests 𝒟5 T5 ≤
        (2 / Real.logb 2 (3 / 2) + 128) * priorEntropy 𝒟5 := by
      have h128 : (2 / Real.logb 2 (3 / 2) + 2 * (64 : ℝ)) = 2 / Real.logb 2 (3 / 2) + 128 := by
        ring
      rwa [h128] at hcost5
    exact ⟨hμ_ge, hμH, by linarith, T5, by linarith, hcost5'⟩

end Papers.arxiv_2412_17751
