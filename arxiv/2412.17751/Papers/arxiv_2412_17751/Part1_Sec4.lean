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
public import Papers.arxiv_2412_17751.Part1_Sec3
public import PaperLib.Probability.GroupTesting.GreedyAdaptive
public import PaperLib.Probability.GroupTesting.GreedyAdaptiveBounds

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section 4: Analysis of Algorithm 1 and Truncated Variants

Formalizes Section 4 (`main.tex:507-712`) of Hesam Nikpey, Saswati Sarkar, and Shirin Saeedi
Bidokhti, *"Group Testing with General Correlation Using Hypergraphs"* (`arXiv:2412.17751v1`):

1. **Posterior update (`main.tex:523-557`)**: Lemma `lemma: update` (`lemma_update_pos`,
   `lemma_update_neg`) and Lemma `lemma:poster` (`lemma_poster_pos`, `lemma_poster_neg`).
2. **Informative tests and Stage 1 (`main.tex:563-604`)**: `informativeTestCount`, Lemma
   `lemma:cfrac` (`lemma_cfrac`, `lemma_cfrac_general`), Observation `observation:fractionremoved`
   (`observation_fractionremoved`), and Corollary `corol:l1` (`corol_l1`).
3. **Stage 2 individual testing and main bound (`main.tex:513-518, 611-641`)**: Proposition
   `prop:nodeweights` (`prop_nodeweights`), Lemma `obs:L2` (`lemma_obs_L2`), and Lemma
   `lemma:main` (`lemma_main`).
4. **Bounded and concentrated edge sizes (`main.tex:648-705`)**: Theorem `theorem:edgesize`
   (`theorem_edgesize`), Corollary `cor:conctedge` (`cor_conctedge`, `cor_conctedge_two_sided`),
   Theorem `theorem:final` (`theorem_final`, `theorem_final_optimal`), and Corollary `cor:concentr`
   (`cor_concentr_finite`, `cor_concentr_asymptotic`).
5. **Non-vacuity witnesses**: `part1_sec4_nonvacuity_witness` on `fig1Prior` and
   `part1_sec4_stage2_nonvacuity_witness` on a concrete Stage-2 `Fin 4` prior.

## Formalization Note (Exponential-Concentration Prose Remark, `main.tex:694`)

In the motivating prose at `main.tex:694` (`arXiv:2412.17751v1`), substituting $f_2(n) = 2\mu$
into Corollary `cor:conctedge` yields $2 f_2(n) = 4\mu$ rather than the printed $2\mu$ (omitting
the factor of $2$ from $2 f_2(n)$). Corollary `cor:concentr` (`main.tex:703-705`) itself is stated
asymptotically as $O(H(X) + u)$ and holds verbatim, with explicit finite-sample upper bound
$(2 / \log_2(1 / (1 - c))) H(X) + 2 u$ (`cor_concentr_finite`, `cor_concentr_asymptotic`).

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2412_17751

open ProbabilityTheory InformationTheory QueryComplexity

/-! ### Posterior Update: Lemma `lemma: update` and Lemma `lemma:poster` (`main.tex:523-557`) -/

/-- Lemma `lemma: update` (`main.tex:523-530`), positive outcome: for every edge `e ∈ E`, the
test $V \setminus S$ returns positive iff $e \in E \setminus E(S)$. -/
theorem lemma_update_pos {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (S : Finset V) {e : Finset V} (he : e ∈ E) :
    testOutcome e (Finset.univ \ S) = true ↔ e ∈ E \ edgeSetIn E S := by
  rw [testOutcome_compl_eq_true_iff, Finset.mem_sdiff]
  change ¬ e ⊆ S ↔ e ∈ E ∧ e ∉ subsetEdgeSet E S
  simp [mem_subsetEdgeSet, he]

/-- Lemma `lemma: update` (`main.tex:523-530`, `main.tex:554`), negative outcome: for every edge
`e ∈ E`, the test $V \setminus S$ returns negative iff $e \in E(S)$. -/
theorem lemma_update_neg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (S : Finset V) {e : Finset V} (he : e ∈ E) :
    testOutcome e (Finset.univ \ S) = false ↔ e ∈ edgeSetIn E S := by
  rw [testOutcome_compl_eq_false_iff]
  change e ⊆ S ↔ e ∈ subsetEdgeSet E S
  simp [mem_subsetEdgeSet, he]

private lemma sdiff_filter_subset_eq {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (Finset.univ : Finset (Finset V)) \ Finset.univ.filter (fun e ↦ e ⊆ S) =
      Finset.univ.filter (fun e ↦ ¬ e ⊆ S) := by
  ext e
  simp

private lemma sdiff_filter_not_subset_eq {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (Finset.univ : Finset (Finset V)) \ Finset.univ.filter (fun e ↦ ¬ e ⊆ S) =
      Finset.univ.filter (fun e ↦ e ⊆ S) := by
  ext e
  simp

private lemma filter_testOutcome_true_eq {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Finset.univ.filter (fun e : Finset V ↦ testOutcome e (Finset.univ \ S) = true) =
      Finset.univ.filter (fun e : Finset V ↦ ¬ e ⊆ S) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, testOutcome_compl_eq_true_iff]

private lemma filter_testOutcome_false_eq {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Finset.univ.filter (fun e : Finset V ↦ testOutcome e (Finset.univ \ S) = false) =
      Finset.univ.filter (fun e : Finset V ↦ e ⊆ S) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, testOutcome_compl_eq_false_iff]

/-- Lemma `lemma:poster` (`main.tex:539-557`), positive outcome: conditioning `𝒟` on a positive
test result for $V \setminus S$ equals `posPosterior 𝒟 S hpos`, coincides with removing $E(S)$
via Definition `def:update` (`removeEdgesFromPrior`), and obeys the exact piecewise Bayes formula
$0$ for $e \subseteq S$ and $p(e) / (1 - w(S))$ for $e \not\subseteq S$. -/
theorem lemma_poster_pos {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (S : Finset V)
    (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal) :
    (∀ hT : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ testOutcome e (Finset.univ \ S) = true),
        (𝒟 e).toReal,
      posteriorPrior 𝒟
        (Finset.univ.filter fun e ↦ testOutcome e (Finset.univ \ S) = true) hT =
        posPosterior 𝒟 S hpos) ∧
    (∀ hR : 0 < ∑ e ∈ Finset.univ \ Finset.univ.filter (fun e ↦ e ⊆ S), (𝒟 e).toReal,
      posPosterior 𝒟 S hpos =
        removeEdgesFromPrior 𝒟 (Finset.univ.filter fun e ↦ e ⊆ S) hR) ∧
    (∀ e : Finset V,
      (posPosterior 𝒟 S hpos e).toReal =
        if e ⊆ S then 0 else (𝒟 e).toReal / (1 - subsetMass 𝒟 S)) := by
  refine ⟨fun hT ↦ ?_, fun hR ↦ ?_, fun e ↦ ?_⟩
  · rw [posPosterior_def]
    simp only [filter_testOutcome_true_eq]
  · change posPosterior 𝒟 S hpos = removeEdges 𝒟 (Finset.univ.filter fun e ↦ e ⊆ S) hR
    rw [posPosterior_def, removeEdges_def]
    simp only [sdiff_filter_subset_eq]
  · rw [posPosterior_toReal]
    by_cases hsub : e ⊆ S <;> simp [hsub]

/-- Lemma `lemma:poster` (`main.tex:539-557`), negative outcome: conditioning `𝒟` on a negative
test result for $V \setminus S$ equals `negPosterior 𝒟 S hneg`, coincides with removing
$E \setminus E(S)$ via Definition `def:update` (`removeEdgesFromPrior`), and obeys the exact
piecewise Bayes formula $p(e) / w(S)$ for $e \subseteq S$ and $0$ for $e \not\subseteq S$. -/
theorem lemma_poster_neg {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (S : Finset V)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S), (𝒟 e).toReal) :
    (∀ hT : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ testOutcome e (Finset.univ \ S) = false),
        (𝒟 e).toReal,
      posteriorPrior 𝒟
        (Finset.univ.filter fun e ↦ testOutcome e (Finset.univ \ S) = false) hT =
        negPosterior 𝒟 S hneg) ∧
    (∀ hR : 0 < ∑ e ∈ Finset.univ \ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal,
      negPosterior 𝒟 S hneg =
        removeEdgesFromPrior 𝒟 (Finset.univ.filter fun e ↦ ¬ e ⊆ S) hR) ∧
    (∀ e : Finset V,
      (negPosterior 𝒟 S hneg e).toReal =
        if e ⊆ S then (𝒟 e).toReal / subsetMass 𝒟 S else 0) := by
  refine ⟨fun hT ↦ ?_, fun hR ↦ ?_, fun e ↦ ?_⟩
  · rw [negPosterior_def]
    simp only [filter_testOutcome_false_eq]
  · change negPosterior 𝒟 S hneg = removeEdges 𝒟 (Finset.univ.filter fun e ↦ ¬ e ⊆ S) hR
    rw [negPosterior_def, removeEdges_def]
    simp only [sdiff_filter_not_subset_eq]
  · exact negPosterior_toReal 𝒟 S hneg e

/-! ### Informative Tests and Stage 1 (`main.tex:561-604`) -/

/-- Number of `c`-informative tests performed by an arbitrary adaptive tree `T` on target edge `e`
under Bayesian posterior updates starting from `𝒟` (`main.tex:561-576`): stops once some edge has
posterior probability `1`, and counts every internal test `Q` whose surviving branch has posterior
mass at most `1 - c` (equivalently, removed mass at least `c`). -/
noncomputable def informativeTestCount {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (c : ℝ) (T : AdaptiveAlgorithm V) (e : Finset V) : ℕ :=
  match T with
  | .leaf _ => 0
  | .node Q cont => by
      classical
      exact
        if ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1 then 0
        else
          let b := testOutcome e Q
          let A := Finset.univ.filter fun f : Finset V ↦ testOutcome f Q = b
          if hm : 0 < ∑ f ∈ A, (𝒟 f).toReal then
            (if ∑ f ∈ A, (𝒟 f).toReal ≤ 1 - c then 1 else 0) +
              informativeTestCount (posteriorPrior 𝒟 A hm) c (cont b) e
          else 0

/-- Definitional unfolding of `informativeTestCount`. -/
lemma informativeTestCount_def {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (c : ℝ) (T : AdaptiveAlgorithm V) (e : Finset V) :
    informativeTestCount 𝒟 c T e =
      match T with
      | .leaf _ => 0
      | .node Q cont => by
          classical
          exact
            if ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1 then 0
            else
              let b := testOutcome e Q
              let A := Finset.univ.filter fun f : Finset V ↦ testOutcome f Q = b
              if hm : 0 < ∑ f ∈ A, (𝒟 f).toReal then
                (if ∑ f ∈ A, (𝒟 f).toReal ≤ 1 - c then 1 else 0) +
                  informativeTestCount (posteriorPrior 𝒟 A hm) c (cont b) e
              else 0 := by
  cases T <;> rfl

/-- `informativeTestCount` is `0` at any leaf. -/
@[simp] lemma informativeTestCount_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (c : ℝ) (a e : Finset V) :
    informativeTestCount 𝒟 c (.leaf a) e = 0 := by
  rfl

/-- Recursive unfolding of `informativeTestCount` at an internal query node. -/
lemma informativeTestCount_node {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (c : ℝ) (Q : Finset V)
    (cont : Bool → AdaptiveAlgorithm V) (e : Finset V) :
    informativeTestCount 𝒟 c (.node Q cont) e = by
      classical
      exact
        if ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1 then 0
        else
          let b := testOutcome e Q
          let A := Finset.univ.filter fun f : Finset V ↦ testOutcome f Q = b
          if hm : 0 < ∑ f ∈ A, (𝒟 f).toReal then
            (if ∑ f ∈ A, (𝒟 f).toReal ≤ 1 - c then 1 else 0) +
              informativeTestCount (posteriorPrior 𝒟 A hm) c (cont b) e
          else 0 := by
  rfl

private lemma pmf_toReal_pos_of_mem_support {V : Type*} (𝒟 : HypergraphPrior V) {e : Finset V}
    (he : e ∈ 𝒟.support) : 0 < (𝒟 e).toReal := by
  have hne : 𝒟 e ≠ 0 := (PMF.mem_support_iff 𝒟 e).mp he
  have h0 : (𝒟 e).toReal ≠ 0 := by
    intro hzero
    rcases (ENNReal.toReal_eq_zero_iff (𝒟 e)).mp hzero with h1 | htop
    · exact hne h1
    · exact 𝒟.apply_ne_top e htop
  exact lt_of_le_of_ne ENNReal.toReal_nonneg h0.symm

private lemma pmf_toReal_le_one {V : Type*} (𝒟 : HypergraphPrior V) (e : Finset V) :
    (𝒟 e).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (𝒟.coe_le_one e)

private lemma informativeTestCount_pow_bound {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℝ} (hc1 : c < 1) :
    ∀ (T : AdaptiveAlgorithm V) (𝒟 : HypergraphPrior V) {e : Finset V},
      e ∈ 𝒟.support → (𝒟 e).toReal ≤ (1 - c) ^ informativeTestCount 𝒟 c T e
  | .leaf _, 𝒟, e, _ => by
      simp only [informativeTestCount_leaf, pow_zero]
      exact pmf_toReal_le_one 𝒟 e
  | .node Q cont, 𝒟, e, he => by
      classical
      rw [informativeTestCount_node]
      have h1c_nn : 0 ≤ 1 - c := by linarith
      by_cases h1 : ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1
      · simp only [h1, ↓reduceIte, pow_zero]
        exact pmf_toReal_le_one 𝒟 e
      · simp only [h1, ↓reduceIte]
        set b := testOutcome e Q
        set A := Finset.univ.filter fun f : Finset V ↦ testOutcome f Q = b
        have heA : e ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩
        have hpe : 0 < (𝒟 e).toReal := pmf_toReal_pos_of_mem_support 𝒟 he
        have hm : 0 < ∑ f ∈ A, (𝒟 f).toReal := lt_of_lt_of_le hpe
          (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) heA)
        simp only [hm, ↓reduceDIte]
        have hpost : (posteriorPrior 𝒟 A hm e).toReal =
            (𝒟 e).toReal / ∑ f ∈ A, (𝒟 f).toReal :=
          conditionPMF_toReal_of_mem 𝒟 A hm heA
        have he' : e ∈ (posteriorPrior 𝒟 A hm).support := by
          rw [PMF.mem_support_iff]
          intro h0
          have hpos' : 0 < (posteriorPrior 𝒟 A hm e).toReal := by
            rw [hpost]; exact div_pos hpe hm
          simp [h0] at hpos'
        have ih := informativeTestCount_pow_bound hc1 (cont b) (posteriorPrior 𝒟 A hm) he'
        rw [hpost, div_le_iff₀ hm] at ih
        have hpow_nn : 0 ≤ (1 - c) ^ informativeTestCount (posteriorPrior 𝒟 A hm) c (cont b) e :=
          pow_nonneg h1c_nn _
        by_cases hinf : ∑ f ∈ A, (𝒟 f).toReal ≤ 1 - c
        · simp only [hinf, ↓reduceIte]
          calc
            (𝒟 e).toReal ≤
                (1 - c) ^ informativeTestCount (posteriorPrior 𝒟 A hm) c (cont b) e *
                  ∑ f ∈ A, (𝒟 f).toReal := ih
            _ ≤ (1 - c) ^ informativeTestCount (posteriorPrior 𝒟 A hm) c (cont b) e * (1 - c) :=
              mul_le_mul_of_nonneg_left hinf hpow_nn
            _ = (1 - c) ^ (1 + informativeTestCount (posteriorPrior 𝒟 A hm) c (cont b) e) := by
              rw [add_comm, pow_succ]
        · simp only [hinf, ↓reduceIte, zero_add]
          have hm_le : ∑ f ∈ A, (𝒟 f).toReal ≤ 1 := by
            calc
              ∑ f ∈ A, (𝒟 f).toReal ≤ ∑ f : Finset V, (𝒟 f).toReal :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
                  fun _ _ _ ↦ ENNReal.toReal_nonneg
              _ = 1 := 𝒟.sum_toReal_eq_one
          calc
            (𝒟 e).toReal ≤
                (1 - c) ^ informativeTestCount (posteriorPrior 𝒟 A hm) c (cont b) e *
                  ∑ f ∈ A, (𝒟 f).toReal := ih
            _ ≤ (1 - c) ^ informativeTestCount (posteriorPrior 𝒟 A hm) c (cont b) e * 1 :=
              mul_le_mul_of_nonneg_left hm_le hpow_nn
            _ = (1 - c) ^ informativeTestCount (posteriorPrior 𝒟 A hm) c (cont b) e := mul_one _

/-- General potential-function form of Lemma `lemma:cfrac`: any edgewise count `k e` bounded by
$\log(1 / p(e)) / \log(1 / (1 - c))$ has expectation at most $H(X) / \log_2(1 / (1 - c))$. -/
theorem lemma_cfrac_general {V : Type*} [Fintype V]
    (𝒟 : HypergraphPrior V) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : Finset V → ℕ)
    (hk : ∀ e ∈ 𝒟.support, (k e : ℝ) ≤ Real.log (1 / (𝒟 e).toReal) / Real.log (1 / (1 - c))) :
    ∑ e : Finset V, (𝒟 e).toReal * (k e : ℝ) ≤
      (1 / Real.logb 2 (1 / (1 - c))) * priorEntropy 𝒟 := by
  rw [one_div_mul_eq_div]
  exact expected_informative_tests_le_entropy 𝒟 hc0 hc1 k hk

/-- Lemma `lemma:cfrac` (`main.tex:563-576`): for every $c \in (0, 1)$ and every adaptive decision
tree `T`, the expected number of `c`-informative tests performed before discovering an edge of
posterior mass `1` is at most $\frac{1}{\log_2(1 / (1 - c))} H(X)$. -/
theorem lemma_cfrac {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (T : AdaptiveAlgorithm V) :
    ∑ e : Finset V, (𝒟 e).toReal * (informativeTestCount 𝒟 c T e : ℝ) ≤
      (1 / Real.logb 2 (1 / (1 - c))) * priorEntropy 𝒟 := by
  refine lemma_cfrac_general 𝒟 hc0 hc1 (informativeTestCount 𝒟 c T) fun e he ↦ ?_
  have hpe : 0 < (𝒟 e).toReal := pmf_toReal_pos_of_mem_support 𝒟 he
  have hpow := informativeTestCount_pow_bound hc1 T 𝒟 he
  have h1c_pos : 0 < 1 - c := by linarith
  exact informative_tests_le_log hpe hc0 hc1 (informativeTestCount 𝒟 c T e)
    ((div_le_one (pow_pos h1c_pos _)).mpr hpow)

/-- Observation `observation:fractionremoved` (`main.tex:588-597`): for $0 < c < 1/2$:
(a) at line `alg:linetest` ($c \le w(S) \le 1 - c$), both positive and negative outcomes on
$V \setminus S$ remove mass at least $c > 0$ (leaving surviving mass at most $1 - c$);
(b) at line `alg:setnotfound` ($1 - c < w(S)$), a positive outcome removes mass $w(S) > 1 - c > c
> 0$ (leaving surviving mass strictly less than $c < 1 - c$). -/
theorem observation_fractionremoved {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (S : Finset V) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ((c ≤ subsetMass 𝒟 S ∧ subsetMass 𝒟 S ≤ 1 - c) →
      (0 < subsetMass 𝒟 S ∧ c ≤ subsetMass 𝒟 S ∧
        ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal ≤ 1 - c) ∧
      (0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal ∧
        c ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal ∧
        subsetMass 𝒟 S ≤ 1 - c)) ∧
    (1 - c < subsetMass 𝒟 S →
      0 < subsetMass 𝒟 S ∧
      c < subsetMass 𝒟 S ∧
      ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal < c ∧
      ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal < 1 - c) := by
  have hcomp : ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal = 1 - subsetMass 𝒟 S :=
    sum_filter_not_subset_toReal 𝒟 S
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨by linarith, hlo, by linarith⟩, ⟨by linarith, by linarith, hhi⟩⟩,
    fun hgt ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Corollary `corol:l1` (`main.tex:601-604`): the expected number of Stage-1 tests $L_1$
performed by Algorithm 1 before line `alg:finaltest` satisfies
$\mathbb{E}[L_1] \le \frac{1}{\log_2(1 / (1 - c))} H(X) + 1$. -/
theorem corol_l1 {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ∑ e : Finset V, (𝒟 e).toReal * (greedyStage1Cost 𝒟 c e : ℝ) ≤
      (1 / Real.logb 2 (1 / (1 - c))) * priorEntropy 𝒟 + 1 := by
  rw [one_div_mul_eq_div]
  exact expected_greedyStage1Cost_le 𝒟 hc0 hc1

/-! ### Stage 2 Individual Testing and Main Bound (`main.tex:513-518, 611-641`) -/

/-- Proposition `prop:nodeweights` (`main.tex:611-620`): when Algorithm 1 reaches line
`alg:setnotfound` (i.e., $S = \mathrm{greedySplitSet}(\mathcal{D}, c, \mathrm{activeVertices}\,
\mathcal{D})$ fails to satisfy $c \le w(S) \le 1 - c$, with $0 < c$), all four weight properties
hold simultaneously:
(i) $w(S) > 1 - c$,
(ii) $\Pr(\exists v \in V \setminus S : v \in e^*) < c$,
(iii) $\forall v \in S,\ \sum_{e \subseteq S,\, v \in e} p(e) > 1 - 2c$,
(iv) $\forall v \in S,\ q_v > 1 - 2c$. -/
theorem prop_nodeweights {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {c : ℝ} (hc0 : 0 < c)
    (hnotbal :
      let S := greedySplitSet 𝒟 c (activeVertices 𝒟)
      ¬ (c ≤ subsetMass 𝒟 S ∧ subsetMass 𝒟 S ≤ 1 - c)) :
    let S := greedySplitSet 𝒟 c (activeVertices 𝒟)
    1 - c < subsetMass 𝒟 S ∧
    (∑ e : Finset V, if ∃ v ∈ Finset.univ \ S, v ∈ e then (𝒟 e).toReal else 0) < c ∧
    (∀ v ∈ S, 1 - 2 * c < ∑ e : Finset V, if e ⊆ S ∧ v ∈ e then (𝒟 e).toReal else 0) ∧
    (∀ v ∈ S, 1 - 2 * c < nodeProb 𝒟 v) := by
  intro S
  have hspec := greedySplitSet_spec 𝒟 c (activeVertices 𝒟) (greedy_hS₀ 𝒟 hc0)
  have ⟨hS, hmin⟩ := hspec.resolve_left hnotbal
  obtain ⟨h1, h2, h3, h4⟩ := stage2_weight_properties 𝒟 S hS hmin
  refine ⟨h1, ?_, h3, h4⟩
  have heq :
      (∑ e : Finset V, if ∃ v ∈ Finset.univ \ S, v ∈ e then (𝒟 e).toReal else 0) =
        ∑ e : Finset V, if ¬ e ⊆ S then (𝒟 e).toReal else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hiff : (∃ v ∈ Finset.univ \ S, v ∈ e) ↔ ¬ e ⊆ S := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.not_subset]
      exact ⟨fun ⟨v, hvS, hve⟩ ↦ ⟨v, hve, hvS⟩, fun ⟨v, hve, hvS⟩ ↦ ⟨v, hvS, hve⟩⟩
    simp only [hiff]
  rwa [heq]

/-- Lemma `obs:L2` (`main.tex:626-641`): for every $c \in (0, 1/2)$ and every supported edge
$e \in \mathrm{supp}(\mathcal{D})$, the Stage-2 working set size $|S|$ and individual-testing
cost $L_2$ satisfy $|S|(1 - 2c) \le \tilde{\mu}$ and $L_2 \le \tilde{\mu} / (1 - 2c)$. -/
theorem lemma_obs_L2 {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    {e : Finset V} (he : e ∈ 𝒟.support) :
    (greedyStage2SetCard 𝒟 c e : ℝ) * (1 - 2 * c) ≤ greedyStage2PosteriorMu 𝒟 c e ∧
    (greedyStage2Cost individualTestTree 𝒟 c e : ℝ) ≤
      greedyStage2PosteriorMu 𝒟 c e / (1 - 2 * c) :=
  ⟨greedyStage2SetCard_mul_le_posteriorMu 𝒟 hc0 hc1 he,
    greedyStage2Cost_individual_le 𝒟 hc0 hc1 he⟩

/-- Lemma `lemma:main` (`main.tex:513-518`): for every $c \in (0, 1/2)$, Algorithm 1 recovers $e^*$
with zero error probability and expected number of tests at most
$\frac{1}{\log_2(1 / (1 - c))} H(X) + 1 + \frac{\mathbb{E}[\tilde{\mu}]}{1 - 2c}$. -/
theorem lemma_main {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    adaptiveErrorProb 𝒟 (algorithm1 𝒟 c) = 0 ∧
    adaptiveExpectedTests 𝒟 (algorithm1 𝒟 c) ≤
      (1 / Real.logb 2 (1 / (1 - c))) * priorEntropy 𝒟 + 1 +
        (∑ e : Finset V, (𝒟 e).toReal * greedyStage2PosteriorMu 𝒟 c e) / (1 - 2 * c) := by
  refine ⟨hypergraphErrorProb_greedyAdaptiveTree_eq_zero 𝒟 hc0 hc1, ?_⟩
  rw [one_div_mul_eq_div]
  exact hypergraphExpectedCost_greedyAdaptiveTree_le 𝒟 hc0 hc1

/-! ### Bounded and Concentrated Edge Sizes (`main.tex:648-705`) -/

/-- Theorem `theorem:edgesize` (`main.tex:648-653`): if every supported edge satisfies
$f_1 \le |e| \le f_2$ with $f_1 > 0$, then for every $c \in (0, 1/2)$ Algorithm 1 recovers $e^*$
with zero error and expected number of tests at most
$\frac{1}{\log_2(1 / (1 - c))} H(X) + \frac{f_2}{f_1(1 - 2c)} \mu + 1$. -/
theorem theorem_edgesize {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {c f₁ f₂ : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hf₁ : 0 < f₁) (hcard : ∀ e ∈ 𝒟.support, f₁ ≤ (e.card : ℝ) ∧ (e.card : ℝ) ≤ f₂) :
    adaptiveErrorProb 𝒟 (algorithm1 𝒟 c) = 0 ∧
    adaptiveExpectedTests 𝒟 (algorithm1 𝒟 c) ≤
      (1 / Real.logb 2 (1 / (1 - c))) * priorEntropy 𝒟 +
        (f₂ / (f₁ * (1 - 2 * c))) * expectedInfected 𝒟 + 1 := by
  refine ⟨hypergraphErrorProb_greedyAdaptiveTree_eq_zero 𝒟 hc0 hc1, ?_⟩
  have h := hypergraphExpectedCost_greedyAdaptiveTree_of_card_bounds 𝒟 hc0 hc1 hf₁ hcard
  rw [one_div_mul_eq_div]
  linarith

/-- Corollary `cor:conctedge` (`main.tex:656-675`): if a subfamily $E'$ carries mass at least
$1 - \varepsilon$ and every $e \in E'$ satisfies $|e| \le f_2$ ($f_2 \ge 0$), then for every
$c \in (0, 1/3]$ there exists an adaptive algorithm (`truncatedGreedyAdaptiveTree`) achieving
success probability at least $1 - \varepsilon$ with expected number of tests at most
$\frac{2}{\log_2(1 / (1 - c))} H(X) + 2 f_2$. -/
theorem cor_conctedge {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (E' : Finset (Finset V)) {c f₂ ε : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 3) (hf₂ : 0 ≤ f₂)
    (hconc : 1 - ε ≤ ∑ e ∈ E', (𝒟 e).toReal) (hcard : ∀ e ∈ E', (e.card : ℝ) ≤ f₂) :
    ∃ T : AdaptiveAlgorithm V,
      1 - ε ≤ adaptiveSuccessProb 𝒟 T ∧
      adaptiveExpectedTests 𝒟 T ≤
        (2 / Real.logb 2 (1 / (1 - c))) * priorEntropy 𝒟 + 2 * f₂ :=
  exists_truncatedGreedy_of_edge_concentration 𝒟 E' hc0 hc1 hf₂ hconc hcard

/-- Two-sided concentration refinement of Corollary `cor:conctedge` (`main.tex:677`): if
additionally $0 < f_1$, $\forall e \in E',\ f_1 \le |e| \le f_2$, and $\varepsilon \le 2c$, then
$f_1(1 - 2c) \le \mu$ and there exists an adaptive algorithm achieving success probability at least
$1 - \varepsilon$ with expected number of tests at most
$\frac{2}{\log_2(1 / (1 - c))} H(X) + \frac{2 f_2}{f_1(1 - 2c)} \mu$. -/
theorem cor_conctedge_two_sided {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (E' : Finset (Finset V)) {c f₁ f₂ ε : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 3) (hf₁ : 0 < f₁) (hε : ε ≤ 2 * c)
    (hconc : 1 - ε ≤ ∑ e ∈ E', (𝒟 e).toReal)
    (hcard : ∀ e ∈ E', f₁ ≤ (e.card : ℝ) ∧ (e.card : ℝ) ≤ f₂) :
    f₁ * (1 - 2 * c) ≤ expectedInfected 𝒟 ∧
    ∃ T : AdaptiveAlgorithm V,
      1 - ε ≤ adaptiveSuccessProb 𝒟 T ∧
      adaptiveExpectedTests 𝒟 T ≤
        (2 / Real.logb 2 (1 / (1 - c))) * priorEntropy 𝒟 +
          (2 * f₂ / (f₁ * (1 - 2 * c))) * expectedInfected 𝒟 := by
  have h12c : 0 < 1 - 2 * c := by linarith
  have hE'_ne : E'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp only [hemp, Finset.sum_empty] at hconc
    linarith
  obtain ⟨e₀, he₀⟩ := hE'_ne
  have hf₂ : 0 ≤ f₂ := by linarith [(hcard e₀ he₀).1, (hcard e₀ he₀).2]
  have hμ_ge : f₁ * (1 - 2 * c) ≤ expectedInfected 𝒟 := by
    rw [eq_mu_double_counting]
    calc
      f₁ * (1 - 2 * c) ≤ f₁ * (1 - ε) := mul_le_mul_of_nonneg_left (by linarith) hf₁.le
      _ ≤ f₁ * ∑ e ∈ E', (𝒟 e).toReal := mul_le_mul_of_nonneg_left hconc hf₁.le
      _ = ∑ e ∈ E', (𝒟 e).toReal * f₁ := by rw [Finset.mul_sum]; simp_rw [mul_comm]
      _ ≤ ∑ e ∈ E', (𝒟 e).toReal * (e.card : ℝ) :=
        Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hcard e he).1 ENNReal.toReal_nonneg
      _ ≤ ∑ e : Finset V, (𝒟 e).toReal * (e.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E')
          fun _ _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  obtain ⟨T, hsucc, hcost⟩ := cor_conctedge 𝒟 E' hc0 hc1 hf₂ hconc fun e he ↦ (hcard e he).2
  have hden_pos : 0 < f₁ * (1 - 2 * c) := mul_pos hf₁ h12c
  have h2f₂_le : 2 * f₂ ≤ (2 * f₂ / (f₁ * (1 - 2 * c))) * expectedInfected 𝒟 := by
    have hmul := mul_le_mul_of_nonneg_left ((one_le_div hden_pos).mpr hμ_ge)
      (by linarith : 0 ≤ 2 * f₂)
    refine (by simpa using hmul :
      2 * f₂ ≤ 2 * f₂ * (expectedInfected 𝒟 / (f₁ * (1 - 2 * c)))).trans_eq ?_
    field_simp
  exact ⟨hμ_ge, T, hsucc, by linarith⟩

/-- Theorem `theorem:final` (`main.tex:681-689`), general threshold $c \in (0, 1/3]$: for every
$\varepsilon > 0$, there exists an adaptive algorithm recovering $e^*$ with probability at least
$1 - \varepsilon$ using at most $\frac{2}{\log_2(1 / (1 - c))} H(X) + \frac{2\mu}{\varepsilon}$
tests in expectation. -/
theorem theorem_final {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {c ε : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 3) (hε : 0 < ε) :
    ∃ T : AdaptiveAlgorithm V,
      1 - ε ≤ adaptiveSuccessProb 𝒟 T ∧
      adaptiveExpectedTests 𝒟 T ≤
        (2 / Real.logb 2 (1 / (1 - c))) * priorEntropy 𝒟 +
          2 * expectedInfected 𝒟 / ε :=
  exists_truncatedGreedy_markov 𝒟 hc0 hc1 hε

/-- Theorem `theorem:final` (`main.tex:681-689`), optimal threshold $c = 1/3$: for every
$\varepsilon > 0$, there exists an adaptive algorithm recovering $e^*$ with probability at least
$1 - \varepsilon$ using at most $\frac{2}{\log_2(3 / 2)} H(X) + \frac{2\mu}{\varepsilon}$ tests
in expectation. -/
theorem theorem_final_optimal {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : AdaptiveAlgorithm V,
      1 - ε ≤ adaptiveSuccessProb 𝒟 T ∧
      adaptiveExpectedTests 𝒟 T ≤
        (2 / Real.logb 2 (3 / 2)) * priorEntropy 𝒟 +
          2 * expectedInfected 𝒟 / ε :=
  exists_truncatedGreedy_markov_optimal 𝒟 hε

/-- Finite-sample form of Corollary `cor:concentr` (`main.tex:694, 703-705`): if
$\Pr(|e^*| > u) \le \varepsilon$ for $u \ge 0$, then for every $c \in (0, 1/3]$ there exists an
adaptive algorithm recovering $e^*$ with probability at least $1 - \varepsilon$ using at most
$\frac{2}{\log_2(1 / (1 - c))} H(X) + 2 u$ tests in expectation. -/
theorem cor_concentr_finite {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {u ε c : ℝ} (hu : 0 ≤ u) (hc0 : 0 < c) (hc1 : c ≤ 1 / 3)
    (htail : ∑ e : Finset V, (if u < (e.card : ℝ) then (𝒟 e).toReal else 0) ≤ ε) :
    ∃ T : AdaptiveAlgorithm V,
      1 - ε ≤ adaptiveSuccessProb 𝒟 T ∧
      adaptiveExpectedTests 𝒟 T ≤
        (2 / Real.logb 2 (1 / (1 - c))) * priorEntropy 𝒟 + 2 * u := by
  classical
  set E' := Finset.univ.filter fun e : Finset V ↦ (e.card : ℝ) ≤ u
  have hpart : ∑ e ∈ E', (𝒟 e).toReal +
      ∑ e : Finset V, (if u < (e.card : ℝ) then (𝒟 e).toReal else 0) = 1 := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← 𝒟.sum_toReal_eq_one]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hle : (e.card : ℝ) ≤ u
    · simp [hle, not_lt.mpr hle]
    · simp [hle, lt_of_not_ge hle]
  exact cor_conctedge 𝒟 E' hc0 hc1 hu (by linarith) fun e he ↦ (Finset.mem_filter.mp he).2

private lemma adaptiveSuccessProb_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (T : AdaptiveAlgorithm V) :
    adaptiveSuccessProb 𝒟 T ≤ 1 := by
  change hypergraphSuccessProb 𝒟 T ≤ 1
  rw [hypergraphSuccessProb_def, ← 𝒟.sum_toReal_eq_one]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Asymptotic form of Corollary `cor:concentr` (`main.tex:703-705`): for any sequence of priors
$\mathcal{D}_n$ and stochastic upper bounds $u_n \ge 0$ with $\Pr(|e^*| > u_n) \to 0$, there
exists a sequence of adaptive algorithms $T_n$ whose recovery probability tends to $1$ while
satisfying $\mathbb{E}[L(T_n)] \le \frac{2}{\log_2(3 / 2)} H(\mathcal{D}_n) + 2 u_n$
(hence $O(H(\mathcal{D}_n) + u_n)$). -/
theorem cor_concentr_asymptotic {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (𝒟 : ∀ n, HypergraphPrior (V n)) (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (htail : Filter.Tendsto
      (fun n ↦ ∑ e : Finset (V n), if u n < (e.card : ℝ) then (𝒟 n e).toReal else 0)
      Filter.atTop (𝓝 0)) :
    ∃ T : ∀ n, AdaptiveAlgorithm (V n),
      Filter.Tendsto (fun n ↦ adaptiveSuccessProb (𝒟 n) (T n)) Filter.atTop (𝓝 1) ∧
      ∀ n, adaptiveExpectedTests (𝒟 n) (T n) ≤
        (2 / Real.logb 2 (3 / 2)) * priorEntropy (𝒟 n) + 2 * u n := by
  have hex : ∀ n, ∃ T : AdaptiveAlgorithm (V n),
      1 - (∑ e : Finset (V n), if u n < (e.card : ℝ) then (𝒟 n e).toReal else 0) ≤
        adaptiveSuccessProb (𝒟 n) T ∧
      adaptiveExpectedTests (𝒟 n) T ≤
        (2 / Real.logb 2 (3 / 2)) * priorEntropy (𝒟 n) + 2 * u n := fun n ↦ by
    have h := cor_concentr_finite (𝒟 n) (hu n) (c := (1 / 3 : ℝ)) (by norm_num) le_rfl le_rfl
    have hfrac : (1 : ℝ) / (1 - (1 / 3 : ℝ)) = 3 / 2 := by norm_num
    rwa [hfrac] at h
  choose T hsucc hcost using hex
  refine ⟨T, ?_, hcost⟩
  have hlo : Filter.Tendsto
      (fun n ↦ 1 - ∑ e : Finset (V n), if u n < (e.card : ℝ) then (𝒟 n e).toReal else 0)
      Filter.atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub htail
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    hsucc (fun n ↦ adaptiveSuccessProb_le_one (𝒟 n) (T n))

/-! ### Non-Vacuity Witness -/

/-- Concrete non-degenerate Section 4 witness on Figure 1 (`fig1Prior` over `Fin 5`):
demonstrates joint satisfiability of the edge-size bounds ($2 \le |e| \le 3$),
$\mu = 23/10$, Theorem `theorem:edgesize` (zero error and expected-test bound, specializing
Lemma `lemma:main`), Lemma `lemma:cfrac` on `fig1TraceTree`, and Theorem `theorem:final`
(`theorem_final_optimal`). -/
theorem part1_sec4_nonvacuity_witness :
    (∀ e ∈ fig1Prior.support, (2 : ℝ) ≤ (e.card : ℝ) ∧ (e.card : ℝ) ≤ 3) ∧
    expectedInfected fig1Prior = 23 / 10 ∧
    adaptiveErrorProb fig1Prior (algorithm1 fig1Prior (1 / 4)) = 0 ∧
    adaptiveExpectedTests fig1Prior (algorithm1 fig1Prior (1 / 4)) ≤
      (1 / Real.logb 2 (1 / (1 - (1 / 4 : ℝ)))) * priorEntropy fig1Prior +
        (3 / (2 * (1 - 2 * (1 / 4 : ℝ)))) * expectedInfected fig1Prior + 1 ∧
    (∑ e : Finset (Fin 5), (fig1Prior e).toReal *
        (informativeTestCount fig1Prior (1 / 4) fig1TraceTree e : ℝ)) ≤
      (1 / Real.logb 2 (1 / (1 - (1 / 4 : ℝ)))) * priorEntropy fig1Prior ∧
    (∃ T : AdaptiveAlgorithm (Fin 5),
      1 - (1 / 5 : ℝ) ≤ adaptiveSuccessProb fig1Prior T ∧
      adaptiveExpectedTests fig1Prior T ≤
        (2 / Real.logb 2 (3 / 2)) * priorEntropy fig1Prior +
          2 * expectedInfected fig1Prior / (1 / 5 : ℝ)) := by
  have hcard : ∀ e ∈ fig1Prior.support, (2 : ℝ) ≤ (e.card : ℝ) ∧ (e.card : ℝ) ≤ 3 := by
    intro e he
    rw [fig1Prior_support, Finset.mem_coe, fig1Edges_def, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · have hc : fig1Edge1.card = 3 := by decide
      rw [hc]; norm_num
    · have hc : fig1Edge2.card = 2 := by decide
      rw [hc]; norm_num
    · have hc : fig1Edge3.card = 2 := by decide
      rw [hc]; norm_num
  obtain ⟨herr, hcost⟩ := theorem_edgesize fig1Prior (c := 1 / 4) (f₁ := 2) (f₂ := 3)
    (by norm_num) (by norm_num) (by norm_num) hcard
  exact ⟨hcard, fig1_nodeProbs.2.2.2.2.2, herr, hcost,
    lemma_cfrac fig1Prior (by norm_num) (by norm_num) fig1TraceTree,
    theorem_final_optimal fig1Prior (by norm_num)⟩

private def s2e0 : Finset (Fin 4) := {1, 2}
private def s2e1 : Finset (Fin 4) := {0, 2}
private def s2e2 : Finset (Fin 4) := {0, 1}
private def s2e3 : Finset (Fin 4) := {0, 1, 2, 3}
private def s2Edges : Finset (Finset (Fin 4)) := {s2e0, s2e1, s2e2, s2e3}

private noncomputable def s2Weight (e : Finset (Fin 4)) : ℝ :=
  if e = s2e0 then 3 / 10
  else if e = s2e1 then 3 / 10
  else if e = s2e2 then 3 / 10
  else if e = s2e3 then 1 / 10
  else 0

private lemma s2Weight_nonneg (e : Finset (Fin 4)) : 0 ≤ s2Weight e := by
  unfold s2Weight; split_ifs <;> norm_num

private lemma sum_s2_support (f : Finset (Fin 4) → ℝ)
    (hf : ∀ e, e ∉ s2Edges → f e = 0) :
    ∑ e : Finset (Fin 4), f e = f s2e0 + f s2e1 + f s2e2 + f s2e3 := by
  have h01 : s2e0 ≠ s2e1 := by decide
  have h02 : s2e0 ≠ s2e2 := by decide
  have h03 : s2e0 ≠ s2e3 := by decide
  have h12 : s2e1 ≠ s2e2 := by decide
  have h13 : s2e1 ≠ s2e3 := by decide
  have h23 : s2e2 ≠ s2e3 := by decide
  rw [← Finset.sum_subset (Finset.subset_univ s2Edges) (fun e _ h ↦ hf e h),
    s2Edges, Finset.sum_insert (by simp [h01, h02, h03]),
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  ring

private noncomputable def s2Prior : HypergraphPrior (Fin 4) :=
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (s2Weight e)) (by
    have hsum : ∑ e : Finset (Fin 4), s2Weight e = 1 := by
      rw [sum_s2_support s2Weight fun e he ↦ by
        simp only [s2Edges, Finset.mem_insert, Finset.mem_singleton, not_or] at he
        simp [s2Weight, he.1, he.2.1, he.2.2.1, he.2.2.2]]
      have h01 : s2e0 ≠ s2e1 := by decide
      have h02 : s2e0 ≠ s2e2 := by decide
      have h03 : s2e0 ≠ s2e3 := by decide
      have h12 : s2e1 ≠ s2e2 := by decide
      have h13 : s2e1 ≠ s2e3 := by decide
      have h23 : s2e2 ≠ s2e3 := by decide
      simp only [s2Weight, ↓reduceIte, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
      norm_num
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ s2Weight_nonneg e, hsum, ENNReal.ofReal_one])

private lemma s2Prior_toReal (e : Finset (Fin 4)) :
    (s2Prior e).toReal = s2Weight e := by
  rw [s2Prior, PMF.ofFintype_apply, ENNReal.toReal_ofReal (s2Weight_nonneg e)]

private lemma s2Prior_toReal_zero {e : Finset (Fin 4)} (he : e ∉ s2Edges) :
    (s2Prior e).toReal = 0 := by
  simp only [s2Edges, Finset.mem_insert, Finset.mem_singleton, not_or] at he
  simp [s2Prior_toReal, s2Weight, he.1, he.2.1, he.2.2.1, he.2.2.2]

private lemma s2Prior_toReal_edges :
    (s2Prior s2e0).toReal = 3 / 10 ∧ (s2Prior s2e1).toReal = 3 / 10 ∧
    (s2Prior s2e2).toReal = 3 / 10 ∧ (s2Prior s2e3).toReal = 1 / 10 := by
  have h01 : s2e0 ≠ s2e1 := by decide
  have h02 : s2e0 ≠ s2e2 := by decide
  have h03 : s2e0 ≠ s2e3 := by decide
  have h12 : s2e1 ≠ s2e2 := by decide
  have h13 : s2e1 ≠ s2e3 := by decide
  have h23 : s2e2 ≠ s2e3 := by decide
  simp [s2Prior_toReal, s2Weight, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]

private lemma s2Prior_nodeProb (v : Fin 4) :
    nodeProb s2Prior v = if v = 3 then 1 / 10 else 7 / 10 := by
  change nodeInfectionProb s2Prior v = _
  rw [nodeInfectionProb_def,
    sum_s2_support _ (fun e he ↦ by simp [s2Prior_toReal_zero he])]
  obtain ⟨h0, h1, h2, h3⟩ := s2Prior_toReal_edges
  rw [h0, h1, h2, h3]
  fin_cases v <;> simp [s2e0, s2e1, s2e2, s2e3] <;> norm_num

private lemma s2Prior_subsetWeight (U : Finset (Fin 4)) :
    subsetWeight s2Prior U =
      (if s2e0 ⊆ U then 3 / 10 else 0) + (if s2e1 ⊆ U then 3 / 10 else 0) +
      (if s2e2 ⊆ U then 3 / 10 else 0) + (if s2e3 ⊆ U then 1 / 10 else 0) := by
  rw [subsetWeight_def,
    sum_s2_support _ (fun e he ↦ by simp [s2Prior_toReal_zero he])]
  obtain ⟨h0, h1, h2, h3⟩ := s2Prior_toReal_edges
  rw [h0, h1, h2, h3]

private lemma s2Prior_activeVertices : activeVertices s2Prior = Finset.univ := by
  ext v
  simp only [mem_activeVertices, Finset.mem_univ, iff_true]
  change 0 < nodeProb s2Prior v
  rw [s2Prior_nodeProb]
  split_ifs <;> norm_num

private lemma s2Prior_greedySplitSet :
    greedySplitSet s2Prior (1 / 3) (activeVertices s2Prior) = ({0, 1, 2} : Finset (Fin 4)) := by
  rw [s2Prior_activeVertices, greedySplitSet_def]
  have hw_univ : ∀ v : Fin 4, subsetWeight s2Prior (Finset.univ.erase v) =
      if v = 3 then 9 / 10 else 3 / 10 := fun v ↦ by
    rw [s2Prior_subsetWeight]
    fin_cases v <;>
      simp [s2e0, s2e1, s2e2, s2e3, Finset.subset_iff] ; norm_num
  have h1 : ¬ ∃ v ∈ (Finset.univ : Finset (Fin 4)),
      (1 / 3 : ℝ) ≤ subsetWeight s2Prior (Finset.univ.erase v) ∧
        subsetWeight s2Prior (Finset.univ.erase v) ≤ 1 - 1 / 3 := by
    rintro ⟨v, _, hlo, hhi⟩
    rw [hw_univ v] at hlo hhi
    split_ifs at hlo hhi <;> linarith
  have h2 : ∃ v ∈ (Finset.univ : Finset (Fin 4)),
      1 - (1 / 3 : ℝ) < subsetWeight s2Prior (Finset.univ.erase v) := by
    refine ⟨3, Finset.mem_univ 3, ?_⟩
    rw [hw_univ 3]; norm_num
  rw [dite_eq_right h1, dite_eq_left h2]
  have hv3 : Classical.choose h2 = 3 := by
    have hgt := (Classical.choose_spec h2).2
    rw [hw_univ] at hgt
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hgt
    linarith
  have herase : (Finset.univ : Finset (Fin 4)).erase (Classical.choose h2) = {0, 1, 2} := by
    rw [hv3]; decide
  rw [herase, greedySplitSet_def]
  have hw_S : ∀ v ∈ ({0, 1, 2} : Finset (Fin 4)),
      subsetWeight s2Prior (({0, 1, 2} : Finset (Fin 4)).erase v) = 3 / 10 := by
    intro v hv
    rw [s2Prior_subsetWeight]
    fin_cases v <;>
      simp [s2e0, s2e1, s2e2, s2e3, Finset.subset_iff] at hv ⊢
  have h1' : ¬ ∃ v ∈ ({0, 1, 2} : Finset (Fin 4)),
      (1 / 3 : ℝ) ≤ subsetWeight s2Prior (({0, 1, 2} : Finset (Fin 4)).erase v) ∧
        subsetWeight s2Prior (({0, 1, 2} : Finset (Fin 4)).erase v) ≤ 1 - 1 / 3 := by
    rintro ⟨v, hv, hlo, _⟩
    rw [hw_S v hv] at hlo; linarith
  have h2' : ¬ ∃ v ∈ ({0, 1, 2} : Finset (Fin 4)),
      1 - (1 / 3 : ℝ) < subsetWeight s2Prior (({0, 1, 2} : Finset (Fin 4)).erase v) := by
    rintro ⟨v, hv, hgt⟩
    rw [hw_S v hv] at hgt; linarith
  rw [dite_eq_right h1', dite_eq_right h2']

/-- Concrete non-degenerate Stage-2 non-vacuity witness on `Fin 4` with $c = 1 / 3$: exhibits a
prior `𝒟` (supported on `{1, 2}`, `{0, 2}`, `{0, 1}` with probability $3 / 10$ each and
`{0, 1, 2, 3}` with probability $1 / 10$) whose vertices are all strictly uncertain
($0 < q_v < 1$), whose `greedySplitSet` fails the balanced condition (`hnotbal` of
`prop_nodeweights`), satisfies all four conclusions of Proposition `prop:nodeweights` with strictly
positive mass outside $S$, and enters Stage 2 on a supported edge $e \subseteq S$ with strictly
positive $|S|$, $\tilde{\mu}$, and $L_2$ obeying Lemma `obs:L2`. -/
theorem part1_sec4_stage2_nonvacuity_witness :
    ∃ (𝒟 : HypergraphPrior (Fin 4)) (e : Finset (Fin 4)),
      (∀ v : Fin 4, 0 < nodeProb 𝒟 v ∧ nodeProb 𝒟 v < 1) ∧
      let c : ℝ := 1 / 3
      let S := greedySplitSet 𝒟 c (activeVertices 𝒟)
      ¬ (c ≤ subsetMass 𝒟 S ∧ subsetMass 𝒟 S ≤ 1 - c) ∧
      (1 - c < subsetMass 𝒟 S ∧
        0 < (∑ f : Finset (Fin 4),
          if ∃ v ∈ Finset.univ \ S, v ∈ f then (𝒟 f).toReal else 0) ∧
        (∑ f : Finset (Fin 4),
          if ∃ v ∈ Finset.univ \ S, v ∈ f then (𝒟 f).toReal else 0) < c ∧
        (∀ v ∈ S, 1 - 2 * c < ∑ f : Finset (Fin 4),
          if f ⊆ S ∧ v ∈ f then (𝒟 f).toReal else 0) ∧
        (∀ v ∈ S, 1 - 2 * c < nodeProb 𝒟 v)) ∧
      e ∈ 𝒟.support ∧
      0 < greedyStage2SetCard 𝒟 c e ∧
      0 < greedyStage2PosteriorMu 𝒟 c e ∧
      0 < greedyStage2Cost individualTestTree 𝒟 c e ∧
      ((greedyStage2SetCard 𝒟 c e : ℝ) * (1 - 2 * c) ≤ greedyStage2PosteriorMu 𝒟 c e ∧
        (greedyStage2Cost individualTestTree 𝒟 c e : ℝ) ≤
          greedyStage2PosteriorMu 𝒟 c e / (1 - 2 * c)) := by
  refine ⟨s2Prior, s2e2, ?_, ?_⟩
  · intro v
    rw [s2Prior_nodeProb]
    split_ifs <;> norm_num
  · dsimp only
    have hS : greedySplitSet s2Prior (1 / 3) (activeVertices s2Prior) =
        ({0, 1, 2} : Finset (Fin 4)) := s2Prior_greedySplitSet
    have hwS : subsetMass s2Prior ({0, 1, 2} : Finset (Fin 4)) = 9 / 10 := by
      change subsetWeight s2Prior ({0, 1, 2} : Finset (Fin 4)) = 9 / 10
      rw [s2Prior_subsetWeight]
      simp [s2e0, s2e1, s2e2, s2e3, Finset.subset_iff]
      norm_num
    have hnotbal :
        ¬ ((1 / 3 : ℝ) ≤ subsetMass s2Prior
            (greedySplitSet s2Prior (1 / 3) (activeVertices s2Prior)) ∧
          subsetMass s2Prior (greedySplitSet s2Prior (1 / 3) (activeVertices s2Prior)) ≤
            1 - 1 / 3) := by
      rw [hS, hwS]; norm_num
    obtain ⟨hp1, hp2, hp3, hp4⟩ := prop_nodeweights s2Prior (c := 1 / 3) (by norm_num) hnotbal
    have hres_pos : 0 < ∑ f : Finset (Fin 4),
        if ∃ v ∈ Finset.univ \ greedySplitSet s2Prior (1 / 3) (activeVertices s2Prior), v ∈ f
        then (s2Prior f).toReal else 0 := by
      rw [hS, sum_s2_support _ (fun f hf ↦ by simp [s2Prior_toReal_zero hf])]
      obtain ⟨h0, h1, h2, h3⟩ := s2Prior_toReal_edges
      rw [h0, h1, h2, h3]
      have hd : (Finset.univ : Finset (Fin 4)) \ {0, 1, 2} = {3} := by decide
      rw [hd]
      simp [s2e0, s2e1, s2e2, s2e3]
    have he2 : s2e2 ∈ s2Prior.support := by
      rw [PMF.mem_support_iff]
      intro h0
      have hval := s2Prior_toReal_edges.2.2.1
      rw [h0] at hval
      norm_num at hval
    have hno1 : ¬ ∃ e₀ : Finset (Fin 4), (s2Prior e₀).toReal = 1 := by
      rintro ⟨e₀, he₀⟩
      rw [s2Prior_toReal, s2Weight] at he₀
      split_ifs at he₀ <;> norm_num at he₀
    have horacle : groupOracle (edgeIndicator s2e2)
        (activeVertices s2Prior \ greedySplitSet s2Prior (1 / 3) (activeVertices s2Prior)) =
        false := by
      rw [hS, s2Prior_activeVertices, Bool.eq_false_iff, ne_eq,
        groupOracle_edgeIndicator_eq_true_iff]
      rintro ⟨v, hv⟩
      have hdisj : Disjoint s2e2 ((Finset.univ : Finset (Fin 4)) \ {0, 1, 2}) := by decide
      exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
    have hneg : 0 < ∑ f ∈ Finset.univ.filter
        (fun f ↦ f ⊆ greedySplitSet s2Prior (1 / 3) (activeVertices s2Prior)),
        (s2Prior f).toReal := greedy_hneg s2Prior (by norm_num) (by norm_num)
    have hmetrics : greedyStage1Metrics s2Prior (1 / 3) s2e2 =
        (1, expectedInfections
          (negPosterior s2Prior (greedySplitSet s2Prior (1 / 3) (activeVertices s2Prior)) hneg),
          (greedySplitSet s2Prior (1 / 3) (activeVertices s2Prior)).card) := by
      rw [greedyStage1Metrics_def, greedyStep_of_unbal (by norm_num) hno1 hnotbal]
      simp only [horacle, Bool.false_eq_true, ↓reduceIte]
    have hcard_pos : 0 < greedyStage2SetCard s2Prior (1 / 3) s2e2 := by
      rw [greedyStage2SetCard_def, hmetrics]
      dsimp only
      rw [hS]
      decide
    have hmu_pos : 0 < greedyStage2PosteriorMu s2Prior (1 / 3) s2e2 := by
      rw [greedyStage2PosteriorMu_def, hmetrics, expectedInfections_eq_sum_card]
      have hterm : (negPosterior s2Prior
          (greedySplitSet s2Prior (1 / 3) (activeVertices s2Prior)) hneg s2e2).toReal *
          (s2e2.card : ℝ) ≤
          ∑ f : Finset (Fin 4), (negPosterior s2Prior
            (greedySplitSet s2Prior (1 / 3) (activeVertices s2Prior)) hneg f).toReal *
            (f.card : ℝ) :=
        Finset.single_le_sum (fun f _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
          (Finset.mem_univ s2e2)
      have hsub2 : s2e2 ⊆ greedySplitSet s2Prior (1 / 3) (activeVertices s2Prior) := by
        rw [hS]; decide
      have hval2 : (negPosterior s2Prior
          (greedySplitSet s2Prior (1 / 3) (activeVertices s2Prior)) hneg s2e2).toReal = 1 / 3 := by
        rw [negPosterior_toReal, ite_eq_left_iff.mpr fun h ↦ absurd hsub2 h, hS,
          show subsetWeight s2Prior {0, 1, 2} = 9 / 10 from hwS, s2Prior_toReal_edges.2.2.1]
        norm_num
      have hcard2 : s2e2.card = 2 := by decide
      rw [hval2, hcard2] at hterm
      linarith
    have hcost_pos : 0 < greedyStage2Cost individualTestTree s2Prior (1 / 3) s2e2 := by
      rw [greedyStage2Cost_def, greedyStep_of_unbal (by norm_num) hno1 hnotbal]
      simp only [horacle, Bool.false_eq_true, ↓reduceIte, hypergraphCost_individualTestTree]
      refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨by rw [hS]; decide, ?_⟩⟩
      have hprob0 : nodeInfectionProb (negPosterior s2Prior
          (greedySplitSet s2Prior (1 / 3) (activeVertices s2Prior)) hneg) 0 = 2 / 3 := by
        rw [nodeInfectionProb_def, sum_s2_support _ fun f hf ↦ by
          by_cases h0f : (0 : Fin 4) ∈ f
          · simp only [h0f, ↓reduceIte, negPosterior_toReal]
            split_ifs <;> simp [s2Prior_toReal_zero hf]
          · simp [h0f]]
        have h1s : s2e1 ⊆ ({0, 1, 2} : Finset (Fin 4)) := by decide
        have h2s : s2e2 ⊆ ({0, 1, 2} : Finset (Fin 4)) := by decide
        have h3s : ¬ s2e3 ⊆ ({0, 1, 2} : Finset (Fin 4)) := by decide
        obtain ⟨_, hp1', hp2', _⟩ := s2Prior_toReal_edges
        simp only [negPosterior_toReal, hS, h1s, h2s, h3s, ↓reduceIte,
          show subsetWeight s2Prior {0, 1, 2} = 9 / 10 from hwS, hp1', hp2',
          show (0 : Fin 4) ∉ s2e0 by decide, show (0 : Fin 4) ∈ s2e1 by decide,
          show (0 : Fin 4) ∈ s2e2 by decide, show (0 : Fin 4) ∈ s2e3 by decide]
        norm_num
      rw [hprob0]; norm_num
    exact ⟨hnotbal, ⟨hp1, hres_pos, by convert hp2, hp3, hp4⟩, he2, hcard_pos, hmu_pos, hcost_pos,
      lemma_obs_L2 s2Prior (c := 1 / 3) (by norm_num) (by norm_num) he2⟩

end Papers.arxiv_2412_17751
