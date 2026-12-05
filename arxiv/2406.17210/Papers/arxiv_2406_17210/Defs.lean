module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiarash Banihashem, MohammadTaghi
   Hajiaghayi, Dariusz R. Kowalski, Jan Olkowski, Max Springer, "Dynamic Metric Embedding into
   $\ell_p$ Space", arXiv:2406.17210, https://arxiv.org/abs/2406.17210. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "Dynamic Metric Embedding into $\ell_p$ Space"

This module defines the shared mathematical objects and basic API for the Lean 4 formalization of
Banihashem, Hajiaghayi, Kowalski, Olkowski, and Springer, *"Dynamic Metric Embedding into $\ell_p$
Space"* (`arXiv:2406.17210`, Sections 2, 4, and 5).

## Main definitions

* `pmfProb`, `pmfExpect`: event probability and finite expectation over `PMF`.
* `wdist`, `weakDiam`, `closedGraphBall`, `graphDiam`, `IsIntWeighted`: weighted-graph metric
  concepts built directly on `SimpleGraph.WeightedGraph` and `SimpleGraph.vertexDist`.
* `thresholdWeight`, `strictThresholdWeight`: weight-thresholding operations used in Bartal's
  decomposition (Theorem 4.5) and dynamic cut maintenance (Lemma 5.3).
* `LpSpace`, `HasDistortion`, `HasNonContractingDistortion`, `HasExpectedDistortion`:
  $\ell_p$ metric embeddings and deterministic/expected distortion (Section 2).
* `cutEvent`, `IsDistancePreservingCut` (Definition 4.1), `IsRPartition` (Definition 4.3),
  `IsWeakDecomposition` (Definition 4.4), and `characteristicEmbedding` (Definition 4.7).
* `DynamicWeightSeq`, `IsDecrementalSeq`, `ExplicitlyMaintains` (Definition 2.1),
  `IsMonotoneSplitting`, `vertexClusterChanges`, and dynamic algorithm specifications.
-/

public section

namespace Papers.arxiv_2406_17210

open scoped BigOperators ENNReal

/-! ### Finite Probability and Expectation Helpers -/

/-- Event probability under a `PMF`, valued in `ℝ`. -/
noncomputable def pmfProb {Ω : Type*} (μ : PMF Ω) (P : Ω → Prop) : ℝ :=
  (μ.toOuterMeasure {ω | P ω}).toReal

/-- Expectation of a real-valued random variable under a `PMF` on a finite type. -/
noncomputable def pmfExpect {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω, (μ ω).toReal * f ω

theorem pmfProb_nonneg {Ω : Type*} (μ : PMF Ω) (P : Ω → Prop) :
    0 ≤ pmfProb μ P :=
  ENNReal.toReal_nonneg

theorem pmfProb_add_compl {Ω : Type*} (μ : PMF Ω) (P : Ω → Prop) :
    pmfProb μ P + pmfProb μ (fun ω ↦ ¬ P ω) = 1 := by
  unfold pmfProb
  have h := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ {ω | P ω}
  simpa only [Set.compl_ofPred] using h

theorem pmfProb_eq_one_sub_not {Ω : Type*} (μ : PMF Ω) (P : Ω → Prop) :
    pmfProb μ P = 1 - pmfProb μ (fun ω ↦ ¬ P ω) := by
  linarith [pmfProb_add_compl μ P]

theorem pmfProb_le_one {Ω : Type*} (μ : PMF Ω) (P : Ω → Prop) :
    pmfProb μ P ≤ 1 := by
  unfold pmfProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using Cslib.Probability.PMF.toOuterMeasure_le_one μ {ω | P ω})

theorem pmfProb_mono {Ω : Type*} (μ : PMF Ω) {P Q : Ω → Prop}
    (h : ∀ ω, P ω → Q ω) : pmfProb μ P ≤ pmfProb μ Q := by
  unfold pmfProb
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
    (μ.toOuterMeasure.mono fun ω hω ↦ h ω hω)

theorem pmfProb_mono_on_support {Ω : Type*} [Finite Ω] (μ : PMF Ω) {P Q : Ω → Prop}
    (h : ∀ ω ∈ μ.support, P ω → Q ω) : pmfProb μ P ≤ pmfProb μ Q := by
  classical
  let := Fintype.ofFinite Ω
  unfold pmfProb
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hP : P ω
  · by_cases hμ : μ ω = 0
    · simp [hμ]
    · have hQ : Q ω := h ω (by simpa [PMF.mem_support_iff] using hμ) hP
      simp [hP, hQ]
  · simp only [Set.mem_ofPred_eq, hP, ↓reduceIte]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

theorem pmfProb_eq_sum_ite {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (P : Ω → Prop)
    [DecidablePred P] :
    pmfProb μ P = ∑ ω, if P ω then (μ ω).toReal else 0 := by
  unfold pmfProb
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hP : P ω <;> simp [hP]

theorem pmfProb_eq_expect_ite {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (P : Ω → Prop)
    [DecidablePred P] :
    pmfProb μ P = pmfExpect μ (fun ω ↦ if P ω then (1 : ℝ) else 0) := by
  unfold pmfExpect
  rw [pmfProb_eq_sum_ite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hP : P ω <;> simp [hP]

theorem pmfProb_eq_zero_of_forall_not {Ω : Type*} [Finite Ω] (μ : PMF Ω) {P : Ω → Prop}
    (h : ∀ ω ∈ μ.support, ¬ P ω) : pmfProb μ P = 0 := by
  classical
  let := Fintype.ofFinite Ω
  rw [pmfProb_eq_sum_ite]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  split_ifs with hP
  · have hμ : μ ω = 0 := by
      by_contra hne
      exact h ω (by simpa [PMF.mem_support_iff] using hne) hP
    simp [hμ]
  · rfl

theorem pmfProb_eq_one_of_forall {Ω : Type*} [Finite Ω] (μ : PMF Ω) {P : Ω → Prop}
    (h : ∀ ω ∈ μ.support, P ω) : pmfProb μ P = 1 := by
  classical
  let := Fintype.ofFinite Ω
  rw [pmfProb_eq_sum_ite]
  have hsum : (∑ ω, if P ω then (μ ω).toReal else 0) = ∑ ω, (μ ω).toReal := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs with hP
    · rfl
    · have hμ : μ ω = 0 := by
        by_contra hne
        exact hP (h ω (by simpa [PMF.mem_support_iff] using hne))
      simp [hμ]
  rw [hsum, Cslib.Probability.PMF.sum_toReal]

theorem pmfProb_or_le {Ω : Type*} [Finite Ω] (μ : PMF Ω) (P Q : Ω → Prop) :
    pmfProb μ (fun ω ↦ P ω ∨ Q ω) ≤ pmfProb μ P + pmfProb μ Q := by
  classical
  let := Fintype.ofFinite Ω
  rw [pmfProb_eq_sum_ite, pmfProb_eq_sum_ite, pmfProb_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ, ENNReal.toReal_nonneg]

theorem pmfProb_exists_finset_le {Ω ι : Type*} [Finite Ω] (μ : PMF Ω) (s : Finset ι)
    (P : ι → Ω → Prop) :
    pmfProb μ (fun ω ↦ ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, pmfProb μ (P i) := by
  classical
  let := Fintype.ofFinite Ω
  rw [pmfProb_eq_sum_ite]
  simp_rw [pmfProb_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  split_ifs with h
  · obtain ⟨i, hi, hPi⟩ := h
    have hsingle : (if P i ω then (μ ω).toReal else 0) ≤
        ∑ j ∈ s, if P j ω then (μ ω).toReal else 0 :=
      Finset.single_le_sum (f := fun j ↦ if P j ω then (μ ω).toReal else 0)
        (fun j _ ↦ by split_ifs <;> positivity) hi
    simpa [hPi] using hsingle
  · exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity

theorem pmfProb_map {Ω Ω' : Type*} [Finite Ω] [Finite Ω'] (μ : PMF Ω) (g : Ω → Ω')
    (P : Ω' → Prop) :
    pmfProb (μ.map g) P = pmfProb μ (fun ω ↦ P (g ω)) := by
  classical
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite Ω'
  rw [pmfProb_eq_expect_ite, pmfProb_eq_expect_ite]
  unfold pmfExpect
  exact Cslib.Probability.PMF.sum_map_mul μ g (fun x ↦ if P x then (1 : ℝ) else 0)

theorem pmfExpect_nonneg {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ pmfExpect μ f :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf ω)

theorem pmfExpect_mono {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : pmfExpect μ f ≤ pmfExpect μ g :=
  Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h ω) ENNReal.toReal_nonneg

theorem pmfExpect_mono_on_support {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {f g : Ω → ℝ}
    (h : ∀ ω ∈ μ.support, f ω ≤ g ω) : pmfExpect μ f ≤ pmfExpect μ g := by
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hμ : μ ω = 0
  · simp [hμ]
  · exact mul_le_mul_of_nonneg_left (h ω (by simpa [PMF.mem_support_iff] using hμ))
      ENNReal.toReal_nonneg

theorem pmfExpect_const {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (c : ℝ) :
    pmfExpect μ (fun _ ↦ c) = c := by
  unfold pmfExpect
  rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

theorem pmfExpect_add {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (f g : Ω → ℝ) :
    pmfExpect μ (fun ω ↦ f ω + g ω) = pmfExpect μ f + pmfExpect μ g := by
  unfold pmfExpect
  simp only [mul_add, Finset.sum_add_distrib]

theorem pmfExpect_const_mul {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (c : ℝ) (f : Ω → ℝ) :
    pmfExpect μ (fun ω ↦ c * f ω) = c * pmfExpect μ f := by
  unfold pmfExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ by ring

theorem pmfExpect_sum {Ω ι : Type*} [Fintype Ω] (μ : PMF Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    pmfExpect μ (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, pmfExpect μ (f i) := by
  unfold pmfExpect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem pmfExpect_ite_const {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (P : Ω → Prop) [DecidablePred P]
    (c : ℝ) :
    pmfExpect μ (fun ω ↦ if P ω then c else 0) = c * pmfProb μ P := by
  rw [pmfProb_eq_expect_ite, ← pmfExpect_const_mul]
  unfold pmfExpect
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hP : P ω <;> simp [hP]

theorem pmfExpect_map {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (μ : PMF Ω) (g : Ω → Ω')
    (f : Ω' → ℝ) :
    pmfExpect (μ.map g) f = pmfExpect μ (fun ω ↦ f (g ω)) :=
  Cslib.Probability.PMF.sum_map_mul μ g f

theorem pmfExpect_bind {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (μ : PMF Ω) (k : Ω → PMF Ω')
    (f : Ω' → ℝ) :
    pmfExpect (μ.bind k) f = pmfExpect μ (fun ω ↦ pmfExpect (k ω) f) :=
  Cslib.Probability.PMF.sum_bind_mul μ k f

theorem pmfProb_bind {Ω Ω' : Type*} [Fintype Ω] [Finite Ω'] (μ : PMF Ω) (k : Ω → PMF Ω')
    (P : Ω' → Prop) :
    pmfProb (μ.bind k) P = pmfExpect μ (fun ω ↦ pmfProb (k ω) P) := by
  classical
  let := Fintype.ofFinite Ω'
  simp_rw [pmfProb_eq_expect_ite]
  exact pmfExpect_bind μ k _

/-! ### Weighted Graph Metrics and Thresholding -/

/-- Shortest-path distance in a `SimpleGraph.WeightedGraph`. -/
noncomputable def wdist {V : Type*} (W : SimpleGraph.WeightedGraph V) (u v : V) : ℝ :=
  SimpleGraph.vertexDist W.graph W.weight u v

theorem wdist_eq_vertexDist {V : Type*} (W : SimpleGraph.WeightedGraph V) (u v : V) :
    wdist W u v = SimpleGraph.vertexDist W.graph W.weight u v := by
  rfl

theorem exists_isPath_walkLength_eq_wdist {V : Type*} [Finite V]
    (W : SimpleGraph.WeightedGraph V) (u v : V) :
    ∃ p : W.graph.Walk u v, p.IsPath ∧ SimpleGraph.walkLength W.weight p = wdist W u v :=
  SimpleGraph.exists_isPath_walkLength_eq_vertexDist W.weight_nonneg (W.connected u v)

theorem wdist_nonneg {V : Type*} (W : SimpleGraph.WeightedGraph V) (u v : V) :
    0 ≤ wdist W u v :=
  SimpleGraph.vertexDist_nonneg W.weight_nonneg u v

theorem wdist_self {V : Type*} (W : SimpleGraph.WeightedGraph V) (u : V) :
    wdist W u u = 0 :=
  SimpleGraph.vertexDist_self W.weight_nonneg u

theorem wdist_comm {V : Type*} (W : SimpleGraph.WeightedGraph V) (u v : V) :
    wdist W u v = wdist W v u :=
  SimpleGraph.vertexDist_comm u v

theorem wdist_triangle {V : Type*} (W : SimpleGraph.WeightedGraph V) (u v x : V) :
    wdist W u x ≤ wdist W u v + wdist W v x :=
  SimpleGraph.vertexDist_triangle W.weight_nonneg (W.connected u v) (W.connected v x)

theorem wdist_adj_le {V : Type*} (W : SimpleGraph.WeightedGraph V) {u v : V}
    (h : W.graph.Adj u v) : wdist W u v ≤ W.weight s(u, v) :=
  SimpleGraph.vertexDist_adj_le W.weight_nonneg h

theorem wdist_pos_of_ne {V : Type*} [Finite V] (W : SimpleGraph.WeightedGraph V)
    {u v : V} (hne : u ≠ v) : 0 < wdist W u v :=
  SimpleGraph.vertexDist_pos_of_ne W.weight_pos (W.connected u v) hne

theorem wdist_eq_zero_iff {V : Type*} [Finite V] (W : SimpleGraph.WeightedGraph V)
    (u v : V) : wdist W u v = 0 ↔ u = v :=
  SimpleGraph.vertexDist_eq_zero_iff W.weight_pos (W.connected u v)

/-- Predicate asserting that every edge weight of `W` lies in `[1, maxW]`. -/
def HasBoundedWeights {V : Type*} (W : SimpleGraph.WeightedGraph V) (maxW : ℝ) : Prop :=
  ∀ ⦃u v : V⦄, W.graph.Adj u v → 1 ≤ W.weight s(u, v) ∧ W.weight s(u, v) ≤ maxW

theorem hasBoundedWeights_iff {V : Type*} (W : SimpleGraph.WeightedGraph V) (maxW : ℝ) :
    HasBoundedWeights W maxW ↔
      ∀ ⦃u v : V⦄, W.graph.Adj u v → 1 ≤ W.weight s(u, v) ∧ W.weight s(u, v) ≤ maxW := by
  rfl

/-- Predicate asserting that every edge weight of `W` is a positive integer in `{1, ..., maxW}`
(Section 2, `main.tex:349-351`). -/
def IsIntWeighted {V : Type*} (W : SimpleGraph.WeightedGraph V) (maxW : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, W.graph.Adj u v →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ maxW ∧ W.weight s(u, v) = (k : ℝ)

theorem isIntWeighted_iff {V : Type*} (W : SimpleGraph.WeightedGraph V) (maxW : ℕ) :
    IsIntWeighted W maxW ↔
      ∀ ⦃u v : V⦄, W.graph.Adj u v →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ maxW ∧ W.weight s(u, v) = (k : ℝ) := by
  rfl

theorem IsIntWeighted.hasBoundedWeights {V : Type*} {W : SimpleGraph.WeightedGraph V} {maxW : ℕ}
    (h : IsIntWeighted W maxW) : HasBoundedWeights W (maxW : ℝ) := by
  intro u v hadj
  obtain ⟨k, hk1, hkm, hwk⟩ := h hadj
  rw [hwk]
  exact ⟨by exact_mod_cast hk1, by exact_mod_cast hkm⟩

theorem one_le_wdist_of_ne {V : Type*} [Finite V] {W : SimpleGraph.WeightedGraph V} {maxW : ℝ}
    (hW : HasBoundedWeights W maxW) {u v : V} (hne : u ≠ v) : 1 ≤ wdist W u v := by
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist W.weight_nonneg
    (W.connected u v)
  rw [wdist, ← hp]
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj q =>
    rw [SimpleGraph.walkLength_cons]
    have hq := SimpleGraph.walkLength_nonneg W.weight W.weight_nonneg q
    linarith [(hW hadj).1]

theorem walkLength_le_length_mul {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {M : ℝ}
    (hM : ∀ ⦃a b : V⦄, G.Adj a b → w s(a, b) ≤ M) {u v : V} (p : G.Walk u v) :
    SimpleGraph.walkLength w p ≤ (p.length : ℝ) * M := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rw [SimpleGraph.walkLength_cons, SimpleGraph.Walk.length_cons]
    push_cast
    linarith [hM hadj]

theorem wdist_le_card_mul_maxW {V : Type*} [Fintype V] {W : SimpleGraph.WeightedGraph V}
    {maxW : ℝ} (hmax : 0 ≤ maxW) (hW : HasBoundedWeights W maxW) (u v : V) :
    wdist W u v ≤ (Fintype.card V : ℝ) * maxW := by
  obtain ⟨p, hp, hlen⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist W.weight_nonneg
    (W.connected u v)
  rw [wdist, ← hlen]
  have h1 := walkLength_le_length_mul (fun a b hab ↦ (hW hab).2) p
  have h2 : (p.length : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hp.length_lt.le
  nlinarith

/-- The closed metric ball `B_G(u, r) = {v ∈ V | d_G(u, v) ≤ r}` (`main.tex:371-373`). -/
def closedGraphBall {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (u : V) (r : ℝ) : Set V :=
  {v : V | SimpleGraph.vertexDist G w u v ≤ r}

theorem mem_closedGraphBall_iff {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {u v : V}
    {r : ℝ} : v ∈ closedGraphBall G w u r ↔ SimpleGraph.vertexDist G w u v ≤ r :=
  Iff.rfl

/-- Weak diameter of a subset `S ⊆ V` in the graph metric `(G, w)` (`main.tex:362-369`). -/
noncomputable def weakDiam {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Set V) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ S, ∃ v ∈ S, SimpleGraph.vertexDist G w u v = r}

/-- Graph diameter `diam(G)` as the weak diameter of `Set.univ`. -/
noncomputable def graphDiam {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  weakDiam G w Set.univ

theorem dist_le_weakDiam {V : Type*} [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    SimpleGraph.vertexDist G w u v ≤ weakDiam G w S := by
  unfold weakDiam
  refine le_csSup ?_ ⟨u, hu, v, hv, rfl⟩
  have hfin : ({r : ℝ | ∃ a ∈ S, ∃ b ∈ S, SimpleGraph.vertexDist G w a b = r}).Finite := by
    refine (Set.toFinite (Set.range (fun p : V × V ↦ SimpleGraph.vertexDist G w p.1 p.2))).subset ?_
    rintro r ⟨a, _, b, _, rfl⟩
    exact ⟨(a, b), rfl⟩
  exact hfin.bddAbove

theorem weakDiam_le_of_forall {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {S : Set V}
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ u ∈ S, ∀ v ∈ S, SimpleGraph.vertexDist G w u v ≤ R) :
    weakDiam G w S ≤ R := by
  unfold weakDiam
  by_cases hne : ({r : ℝ | ∃ u ∈ S, ∃ v ∈ S, SimpleGraph.vertexDist G w u v = r}).Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨u, hu, v, hv, rfl⟩
    exact h u hu v hv
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hR

theorem dist_le_graphDiam {V : Type*} [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (u v : V) : SimpleGraph.vertexDist G w u v ≤ graphDiam G w :=
  dist_le_weakDiam (Set.mem_univ u) (Set.mem_univ v)

theorem walkLength_mono_weight {V : Type*} {G : SimpleGraph V} {w₁ w₂ : Sym2 V → ℝ}
    (hle : ∀ ⦃a b : V⦄, G.Adj a b → w₁ s(a, b) ≤ w₂ s(a, b)) {u v : V} (p : G.Walk u v) :
    SimpleGraph.walkLength w₁ p ≤ SimpleGraph.walkLength w₂ p := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons]
    linarith [hle hadj]

theorem vertexDist_mono_weight {V : Type*} [Finite V] {G : SimpleGraph V} {w₁ w₂ : Sym2 V → ℝ}
    (hw₁ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w₁ s(a, b))
    (hw₂ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w₂ s(a, b))
    (hle : ∀ ⦃a b : V⦄, G.Adj a b → w₁ s(a, b) ≤ w₂ s(a, b))
    {u v : V} (hr : G.Reachable u v) :
    SimpleGraph.vertexDist G w₁ u v ≤ SimpleGraph.vertexDist G w₂ u v := by
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw₂ hr
  rw [← hp]
  exact (SimpleGraph.vertexDist_le hw₁ p).trans (walkLength_mono_weight hle p)

theorem walkLength_le_add_edge_diff {V : Type*} {G : SimpleGraph V} {w₁ w₂ : Sym2 V → ℝ} {ε : ℝ}
    (hdiff : ∀ ⦃a b : V⦄, G.Adj a b → w₂ s(a, b) ≤ w₁ s(a, b) + ε) {u v : V} (p : G.Walk u v) :
    SimpleGraph.walkLength w₂ p ≤ SimpleGraph.walkLength w₁ p + (p.length : ℝ) * ε := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons, SimpleGraph.Walk.length_cons]
    push_cast
    linarith [hdiff hadj]

theorem vertexDist_le_add_edge_diff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w₁ w₂ : Sym2 V → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hw₁ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w₁ s(a, b))
    (hw₂ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w₂ s(a, b))
    (hdiff : ∀ ⦃a b : V⦄, G.Adj a b → w₂ s(a, b) ≤ w₁ s(a, b) + ε)
    {u v : V} (hr : G.Reachable u v) :
    SimpleGraph.vertexDist G w₂ u v ≤
      SimpleGraph.vertexDist G w₁ u v + ((Fintype.card V : ℝ) - 1) * ε := by
  obtain ⟨p, hp, hlen⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw₁ hr
  have h1 := (SimpleGraph.vertexDist_le hw₂ p).trans (walkLength_le_add_edge_diff hdiff p)
  rw [hlen] at h1
  have hpl : (p.length : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have hlt : p.length + 1 ≤ Fintype.card V := hp.length_lt
    have hcast : (p.length : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hlt
    linarith
  nlinarith

/-- Weight thresholding replacing edges of weight `≤ ε` with weight `0` (Lemma 5.3,
`main.tex:1075-1079`). -/
noncomputable def thresholdWeight {V : Type*} (w : Sym2 V → ℝ) (ε : ℝ) (e : Sym2 V) : ℝ :=
  if w e ≤ ε then 0 else w e

/-- Strict weight thresholding replacing edges of weight `< ε` with weight `0` (Theorem 4.5,
`main.tex:607`). -/
noncomputable def strictThresholdWeight {V : Type*} (w : Sym2 V → ℝ) (ε : ℝ) (e : Sym2 V) : ℝ :=
  if w e < ε then 0 else w e

theorem thresholdWeight_nonneg {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (ε : ℝ) ⦃a b : V⦄ (h : G.Adj a b) :
    0 ≤ thresholdWeight w ε s(a, b) := by
  unfold thresholdWeight
  split_ifs
  · exact le_rfl
  · exact hw h

theorem thresholdWeight_le {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (ε : ℝ) ⦃a b : V⦄ (h : G.Adj a b) :
    thresholdWeight w ε s(a, b) ≤ w s(a, b) := by
  unfold thresholdWeight
  split_ifs
  · exact hw h
  · exact le_rfl

theorem thresholdWeight_mono {V : Type*} {w₁ w₂ : Sym2 V → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {e : Sym2 V} (hle : w₁ e ≤ w₂ e) :
    thresholdWeight w₁ ε e ≤ thresholdWeight w₂ ε e := by
  unfold thresholdWeight
  split_ifs with h1 h2 h2
  · exact le_rfl
  · linarith
  · linarith
  · exact hle

theorem vertexDist_thresholdWeight_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (ε : ℝ)
    {u v : V} (hr : G.Reachable u v) :
    SimpleGraph.vertexDist G (thresholdWeight w ε) u v ≤ SimpleGraph.vertexDist G w u v :=
  vertexDist_mono_weight (thresholdWeight_nonneg hw ε) hw (thresholdWeight_le hw ε) hr

theorem vertexDist_le_thresholdWeight_add {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {ε : ℝ} (hε : 0 ≤ ε)
    {u v : V} (hr : G.Reachable u v) :
    SimpleGraph.vertexDist G w u v ≤
      SimpleGraph.vertexDist G (thresholdWeight w ε) u v + ((Fintype.card V : ℝ) - 1) * ε := by
  refine vertexDist_le_add_edge_diff hε (thresholdWeight_nonneg hw ε) hw ?_ hr
  intro a b _
  unfold thresholdWeight
  split_ifs with hle <;> linarith

theorem vertexDist_thresholdWeight_eq_zero_of_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {ε : ℝ}
    {u v : V} (hr : G.Reachable u v) (hdist : SimpleGraph.vertexDist G w u v ≤ ε) :
    SimpleGraph.vertexDist G (thresholdWeight w ε) u v = 0 := by
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw hr
  have hwalk0 : SimpleGraph.walkLength (thresholdWeight w ε) p = 0 := by
    have hlen_le : SimpleGraph.walkLength w p ≤ ε := hp.trans_le hdist
    clear hp hdist hr
    induction p with
    | nil => simp
    | @cons a b c hadj q ih =>
      rw [SimpleGraph.walkLength_cons] at hlen_le ⊢
      have hq0 := SimpleGraph.walkLength_nonneg w hw q
      have hwa : w s(a, b) ≤ ε := by linarith
      have htw : thresholdWeight w ε s(a, b) = 0 := by simp [thresholdWeight, hwa]
      rw [htw, zero_add]
      exact ih (by linarith [hw hadj])
  exact le_antisymm ((SimpleGraph.vertexDist_le (thresholdWeight_nonneg hw ε) p).trans_eq hwalk0)
    (SimpleGraph.vertexDist_nonneg (thresholdWeight_nonneg hw ε) u v)

theorem strictThresholdWeight_nonneg {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (ε : ℝ) ⦃a b : V⦄ (h : G.Adj a b) :
    0 ≤ strictThresholdWeight w ε s(a, b) := by
  unfold strictThresholdWeight
  split_ifs
  · exact le_rfl
  · exact hw h

theorem strictThresholdWeight_le {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (ε : ℝ) ⦃a b : V⦄ (h : G.Adj a b) :
    strictThresholdWeight w ε s(a, b) ≤ w s(a, b) := by
  unfold strictThresholdWeight
  split_ifs
  · exact hw h
  · exact le_rfl

theorem strictThresholdWeight_mono {V : Type*} {w₁ w₂ : Sym2 V → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {e : Sym2 V} (hle : w₁ e ≤ w₂ e) :
    strictThresholdWeight w₁ ε e ≤ strictThresholdWeight w₂ ε e := by
  unfold strictThresholdWeight
  split_ifs with h1 h2 h2
  · exact le_rfl
  · linarith
  · linarith
  · exact hle

theorem vertexDist_strictThresholdWeight_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (ε : ℝ)
    {u v : V} (hr : G.Reachable u v) :
    SimpleGraph.vertexDist G (strictThresholdWeight w ε) u v ≤ SimpleGraph.vertexDist G w u v :=
  vertexDist_mono_weight (strictThresholdWeight_nonneg hw ε) hw
    (strictThresholdWeight_le hw ε) hr

theorem vertexDist_le_strictThresholdWeight_add {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {ε : ℝ} (hε : 0 ≤ ε)
    {u v : V} (hr : G.Reachable u v) :
    SimpleGraph.vertexDist G w u v ≤
      SimpleGraph.vertexDist G (strictThresholdWeight w ε) u v +
        ((Fintype.card V : ℝ) - 1) * ε := by
  refine vertexDist_le_add_edge_diff hε (strictThresholdWeight_nonneg hw ε) hw ?_ hr
  intro a b _
  unfold strictThresholdWeight
  split_ifs with hlt <;> linarith

theorem vertexDist_strictThresholdWeight_eq_zero_of_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {ε : ℝ}
    {u v : V} (hr : G.Reachable u v) (hdist : SimpleGraph.vertexDist G w u v < ε) :
    SimpleGraph.vertexDist G (strictThresholdWeight w ε) u v = 0 := by
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw hr
  have hwalk0 : SimpleGraph.walkLength (strictThresholdWeight w ε) p = 0 := by
    have hlen_lt : SimpleGraph.walkLength w p < ε := hp.trans_lt hdist
    clear hp hdist hr
    induction p with
    | nil => simp
    | @cons a b c hadj q ih =>
      rw [SimpleGraph.walkLength_cons] at hlen_lt ⊢
      have hq0 := SimpleGraph.walkLength_nonneg w hw q
      have hwa : w s(a, b) < ε := by linarith
      have htw : strictThresholdWeight w ε s(a, b) = 0 := by simp [strictThresholdWeight, hwa]
      rw [htw, zero_add]
      exact ih (by linarith [hw hadj])
  exact le_antisymm
    ((SimpleGraph.vertexDist_le (strictThresholdWeight_nonneg hw ε) p).trans_eq hwalk0)
    (SimpleGraph.vertexDist_nonneg (strictThresholdWeight_nonneg hw ε) u v)

theorem strictThresholdWeight_pos_ge {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {ε : ℝ} {u v : V} [Finite V]
    (hr : G.Reachable u v) (hpos : 0 < SimpleGraph.vertexDist G (strictThresholdWeight w ε) u v) :
    ε ≤ SimpleGraph.vertexDist G (strictThresholdWeight w ε) u v := by
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
    (strictThresholdWeight_nonneg hw ε) hr
  rw [← hp] at hpos ⊢
  clear hp hr
  induction p with
  | nil => simp at hpos
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.walkLength_cons] at hpos ⊢
    have hq0 := SimpleGraph.walkLength_nonneg (strictThresholdWeight w ε)
      (strictThresholdWeight_nonneg hw ε) q
    by_cases hlt : w s(a, b) < ε
    · have h0 : strictThresholdWeight w ε s(a, b) = 0 := by simp [strictThresholdWeight, hlt]
      rw [h0, zero_add] at hpos ⊢
      exact ih hpos
    · have hge : ε ≤ strictThresholdWeight w ε s(a, b) := by
        simp only [strictThresholdWeight, hlt, ↓reduceIte]
        exact le_of_not_gt hlt
      linarith

/-! ### $\ell_p$ Space, Embeddings, and Distortion -/

/-- The finite-dimensional $\ell_p$ space `ℝ^r` equipped with Mathlib's canonical `PiLp p`
metric (`main.tex:412-418`). -/
abbrev LpSpace (p : ℝ≥0∞) (r : ℕ) : Type :=
  PiLp p (fun _ : Fin r ↦ ℝ)

/-- An embedding `f : V → X` satisfies distortion factors `(a, b)` with `a > 0`, `b > 0`
(`main.tex:395-398`). -/
def HasDistortionBounds {V X : Type*} [PseudoMetricSpace X] (d : V → V → ℝ) (f : V → X)
    (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ u v : V, (1 / a) * d u v ≤ dist (f u) (f v) ∧ dist (f u) (f v) ≤ b * d u v

theorem hasDistortionBounds_iff {V X : Type*} [PseudoMetricSpace X] (d : V → V → ℝ) (f : V → X)
    (a b : ℝ) :
    HasDistortionBounds d f a b ↔
      0 < a ∧ 0 < b ∧ ∀ u v : V,
        (1 / a) * d u v ≤ dist (f u) (f v) ∧ dist (f u) (f v) ≤ b * d u v := by
  rfl

/-- An embedding `f : V → X` has distortion at most `C` (`main.tex:393-394`). -/
def HasDistortion {V X : Type*} [PseudoMetricSpace X] (d : V → V → ℝ) (f : V → X) (C : ℝ) :
    Prop :=
  ∃ a b : ℝ, HasDistortionBounds d f a b ∧ a * b ≤ C

theorem hasDistortion_iff {V X : Type*} [PseudoMetricSpace X] (d : V → V → ℝ) (f : V → X)
    (C : ℝ) :
    HasDistortion d f C ↔ ∃ a b : ℝ, HasDistortionBounds d f a b ∧ a * b ≤ C := by
  rfl

/-- A non-contracting embedding `f : V → X` with expansion (stretch) at most `C`
(`main.tex:228-231`, `main.tex:406`, `main.tex:485`). -/
def HasNonContractingDistortion {V X : Type*} [PseudoMetricSpace X] (d : V → V → ℝ) (f : V → X)
    (C : ℝ) : Prop :=
  ∀ u v : V, d u v ≤ dist (f u) (f v) ∧ dist (f u) (f v) ≤ C * d u v

theorem hasNonContractingDistortion_iff {V X : Type*} [PseudoMetricSpace X] (d : V → V → ℝ)
    (f : V → X) (C : ℝ) :
    HasNonContractingDistortion d f C ↔
      ∀ u v : V, d u v ≤ dist (f u) (f v) ∧ dist (f u) (f v) ≤ C * d u v := by
  rfl

theorem HasNonContractingDistortion.le_dist {V X : Type*} [PseudoMetricSpace X]
    {d : V → V → ℝ} {f : V → X} {C : ℝ} (h : HasNonContractingDistortion d f C) (u v : V) :
    d u v ≤ dist (f u) (f v) := by
  exact (h u v).1

theorem HasNonContractingDistortion.dist_le {V X : Type*} [PseudoMetricSpace X]
    {d : V → V → ℝ} {f : V → X} {C : ℝ} (h : HasNonContractingDistortion d f C) (u v : V) :
    dist (f u) (f v) ≤ C * d u v := by
  exact (h u v).2

theorem HasNonContractingDistortion.hasDistortion {V X : Type*} [PseudoMetricSpace X]
    {d : V → V → ℝ} {f : V → X} {C : ℝ} (hC : 0 < C)
    (h : HasNonContractingDistortion d f C) : HasDistortion d f C := by
  exact ⟨1, C, ⟨one_pos, hC, fun u v ↦ by simpa using h u v⟩, by linarith⟩

/-- A randomized embedding `(μ, f)` satisfies expected distortion bounds `(a, b)`
(`main.tex:400-411`, Equation `eq:dist_expt`). -/
def HasExpectedDistortionBounds {V Ω X : Type*} [Fintype Ω] [PseudoMetricSpace X]
    (d : V → V → ℝ) (μ : PMF Ω) (f : Ω → V → X) (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ u v : V,
    (1 / a) * d u v ≤ pmfExpect μ (fun ω ↦ dist (f ω u) (f ω v)) ∧
    pmfExpect μ (fun ω ↦ dist (f ω u) (f ω v)) ≤ b * d u v

theorem hasExpectedDistortionBounds_iff {V Ω X : Type*} [Fintype Ω] [PseudoMetricSpace X]
    (d : V → V → ℝ) (μ : PMF Ω) (f : Ω → V → X) (a b : ℝ) :
    HasExpectedDistortionBounds d μ f a b ↔
      0 < a ∧ 0 < b ∧ ∀ u v : V,
        (1 / a) * d u v ≤ pmfExpect μ (fun ω ↦ dist (f ω u) (f ω v)) ∧
        pmfExpect μ (fun ω ↦ dist (f ω u) (f ω v)) ≤ b * d u v := by
  rfl

/-- A randomized embedding `(μ, f)` has expected distortion at most `α`
(`main.tex:400-411`, Equation `eq:dist_expt`). -/
def HasExpectedDistortion {V Ω X : Type*} [Fintype Ω] [PseudoMetricSpace X]
    (d : V → V → ℝ) (μ : PMF Ω) (f : Ω → V → X) (α : ℝ) : Prop :=
  ∃ a b : ℝ, HasExpectedDistortionBounds d μ f a b ∧ a * b ≤ α

theorem hasExpectedDistortion_iff {V Ω X : Type*} [Fintype Ω] [PseudoMetricSpace X]
    (d : V → V → ℝ) (μ : PMF Ω) (f : Ω → V → X) (α : ℝ) :
    HasExpectedDistortion d μ f α ↔
      ∃ a b : ℝ, HasExpectedDistortionBounds d μ f a b ∧ a * b ≤ α := by
  rfl

/-! ### $\ell_p$ Norm Monotonicity on `LpSpace` -/

theorem dist_lpSpace_eq_sum {p : ℝ≥0∞} {r : ℕ} (hp : 0 < p.toReal) (x y : LpSpace p r) :
    dist x y = (∑ i : Fin r, |x i - y i| ^ p.toReal) ^ (1 / p.toReal) := by
  simpa only [Real.dist_eq] using PiLp.dist_eq_sum hp x y

theorem dist_lpSpace_nonneg {p : ℝ≥0∞} {r : ℕ} (hp : 0 < p.toReal) (x y : LpSpace p r) :
    0 ≤ dist x y := by
  rw [dist_lpSpace_eq_sum hp]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

theorem dist_lpSpace_one_eq_sum {r : ℕ} (x y : LpSpace 1 r) :
    dist x y = ∑ i : Fin r, |x i - y i| := by
  rw [dist_lpSpace_eq_sum (by simp)]
  simp

theorem abs_sub_le_dist_lpSpace {p : ℝ≥0∞} {r : ℕ} (hp : 0 < p.toReal) (x y : LpSpace p r)
    (i : Fin r) : |x i - y i| ≤ dist x y := by
  rw [dist_lpSpace_eq_sum hp]
  have hterm : |x i - y i| ^ p.toReal ≤ ∑ j : Fin r, |x j - y j| ^ p.toReal :=
    Finset.single_le_sum (f := fun j : Fin r ↦ |x j - y j| ^ p.toReal)
      (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hterm
    (one_div_nonneg.mpr hp.le)
  rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hpow

theorem dist_lpSpace_infty_le {p : ℝ≥0∞} {r : ℕ} (hp : 0 < p.toReal) (x y : Fin r → ℝ) :
    dist (WithLp.toLp ⊤ x) (WithLp.toLp ⊤ y) ≤ dist (WithLp.toLp p x) (WithLp.toLp p y) := by
  rw [PiLp.dist_eq_iSup]
  by_cases hr : Nonempty (Fin r)
  · refine ciSup_le fun i ↦ ?_
    rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.dist_eq]
    simpa [PiLp.toLp_apply] using abs_sub_le_dist_lpSpace hp (WithLp.toLp p x) (WithLp.toLp p y) i
  · have : IsEmpty (Fin r) := not_nonempty_iff.mp hr
    rw [Real.iSup_of_isEmpty]
    exact dist_lpSpace_nonneg hp _ _

theorem dist_lpSpace_le_one {p : ℝ≥0∞} {r : ℕ} (hp1 : (1 : ℝ) ≤ p.toReal) (x y : Fin r → ℝ) :
    dist (WithLp.toLp p x) (WithLp.toLp p y) ≤ dist (WithLp.toLp 1 x) (WithLp.toLp 1 y) := by
  have hp0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
  rw [dist_lpSpace_eq_sum hp0, dist_lpSpace_one_eq_sum]
  set S : ℝ := ∑ i : Fin r, |x i - y i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  by_cases hS0 : S = 0
  · have hzero : ∀ i : Fin r, |x i - y i| = 0 := fun i ↦
      le_antisymm (by
        have := Finset.single_le_sum (f := fun j : Fin r ↦ |x j - y j|)
          (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
        linarith) (abs_nonneg _)
    have hsum0 : (∑ i : Fin r, |x i - y i| ^ p.toReal) = 0 := by
      simp [hzero, Real.zero_rpow hp0.ne']
    rw [show (∑ i : Fin r, |(WithLp.toLp p x) i - (WithLp.toLp p y) i| ^ p.toReal) = 0 from hsum0]
    rw [Real.zero_rpow (one_div_ne_zero hp0.ne')]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
    have hsum_le : ∑ i : Fin r, |x i - y i| ^ p.toReal ≤ S ^ p.toReal := by
      have hdiv : ∑ i : Fin r, (|x i - y i| / S) ^ p.toReal ≤ 1 := by
        calc
          ∑ i : Fin r, (|x i - y i| / S) ^ p.toReal
              ≤ ∑ i : Fin r, (|x i - y i| / S) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hle1 : |x i - y i| / S ≤ 1 := by
                  rw [div_le_one hSpos]
                  exact Finset.single_le_sum (f := fun j : Fin r ↦ |x j - y j|)
                    (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
                exact Real.rpow_le_self_of_le_one (div_nonneg (abs_nonneg _) hS) hle1 hp1
          _ = (∑ i : Fin r, |x i - y i|) / S := by rw [← Finset.sum_div]
          _ = 1 := div_self hS0
      have hSp : 0 < S ^ p.toReal := Real.rpow_pos_of_pos hSpos _
      calc
        ∑ i : Fin r, |x i - y i| ^ p.toReal
            = ∑ i : Fin r, S ^ p.toReal * (|x i - y i| / S) ^ p.toReal := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Real.div_rpow (abs_nonneg _) hS, mul_div_cancel₀ _ hSp.ne']
        _ = S ^ p.toReal * ∑ i : Fin r, (|x i - y i| / S) ^ p.toReal := by
              rw [← Finset.mul_sum]
        _ ≤ S ^ p.toReal * 1 := mul_le_mul_of_nonneg_left hdiv hSp.le
        _ = S ^ p.toReal := mul_one _
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hsum_le (one_div_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul hS, mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
    exact hpow

/-! ### Distance-Preserving Cuts, Weak Decompositions, and Characteristic Embeddings -/

/-- Event `cut_{u, v}(S)` that vertices `u` and `v` lie on opposite sides of the cut `(S, V \ S)`
(Definition 4.1, `main.tex:533-545`). -/
@[expose] def cutEvent {V : Type*} (S : V → Bool) (u v : V) : Prop :=
  S u ≠ S v

instance instDecidableCutEvent {V : Type*} (S : V → Bool) (u v : V) :
    Decidable (cutEvent S u v) :=
  inferInstanceAs (Decidable (S u ≠ S v))

theorem cutEvent_comm {V : Type*} (S : V → Bool) (u v : V) :
    cutEvent S u v ↔ cutEvent S v u :=
  ne_comm

theorem not_cutEvent_self {V : Type*} (S : V → Bool) (u : V) :
    ¬ cutEvent S u u :=
  not_not_intro rfl

theorem cutEvent_iff {V : Type*} (S : V → Bool) (u v : V) :
    cutEvent S u v ↔ S u ≠ S v :=
  Iff.rfl

/-- Definition 4.1 (`def:dis_pres`, `main.tex:529-557`): `(β, R, ε)`-distance preserving cut. -/
def IsDistancePreservingCut {V Ω : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (β R ε : ℝ) (μ : PMF Ω) (S : Ω → V → Bool) : Prop :=
  (∀ u v : V, pmfProb μ (fun ω ↦ cutEvent (S ω) u v) ≤ β * SimpleGraph.vertexDist G w u v) ∧
  (∀ u v : V, SimpleGraph.vertexDist G w u v < ε →
    pmfProb μ (fun ω ↦ cutEvent (S ω) u v) = 0) ∧
  (∀ u v : V, R < SimpleGraph.vertexDist G w u v →
    (1 / 2 : ℝ) ≤ pmfProb μ (fun ω ↦ cutEvent (S ω) u v))

theorem isDistancePreservingCut_iff {V Ω : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (β R ε : ℝ) (μ : PMF Ω) (S : Ω → V → Bool) :
    IsDistancePreservingCut G w β R ε μ S ↔
      (∀ u v : V, pmfProb μ (fun ω ↦ cutEvent (S ω) u v) ≤ β * SimpleGraph.vertexDist G w u v) ∧
      (∀ u v : V, SimpleGraph.vertexDist G w u v < ε →
        pmfProb μ (fun ω ↦ cutEvent (S ω) u v) = 0) ∧
      (∀ u v : V, R < SimpleGraph.vertexDist G w u v →
        (1 / 2 : ℝ) ≤ pmfProb μ (fun ω ↦ cutEvent (S ω) u v)) := by
  rfl

/-- Definition 4.3 (`main.tex:573-583`): an `R`-partition of `(G, w)` encoded by its cluster
assignment `c : V → κ`, where every cluster `{v | c v = i}` has weak diameter at most `R`. -/
def IsRPartition {V κ : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (R : ℝ) (c : V → κ) : Prop :=
  ∀ u v : V, c u = c v → SimpleGraph.vertexDist G w u v ≤ R

theorem isRPartition_iff {V κ : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (R : ℝ)
    (c : V → κ) :
    IsRPartition G w R c ↔ ∀ u v : V, c u = c v → SimpleGraph.vertexDist G w u v ≤ R := by
  rfl

theorem IsRPartition.weakDiam_cluster_le {V κ : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {R : ℝ} {c : V → κ} (hR : 0 ≤ R) (hc : IsRPartition G w R c) (i : κ) :
    weakDiam G w {v : V | c v = i} ≤ R := by
  exact weakDiam_le_of_forall hR fun u hu v hv ↦ hc u v (hu.trans hv.symm)

/-- Definition 4.4 (`main.tex:587-598`): a `(β, R)`-weak decomposition of `(G, w)`. -/
def IsWeakDecomposition {V Ω κ : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (β R : ℝ) (μ : PMF Ω) (C : Ω → V → κ) : Prop :=
  (∀ u v : V, pmfProb μ (fun ω ↦ C ω u ≠ C ω v) ≤ β * SimpleGraph.vertexDist G w u v) ∧
  (∀ ω ∈ μ.support, IsRPartition G w R (C ω))

theorem isWeakDecomposition_iff {V Ω κ : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (β R : ℝ) (μ : PMF Ω) (C : Ω → V → κ) :
    IsWeakDecomposition G w β R μ C ↔
      (∀ u v : V, pmfProb μ (fun ω ↦ C ω u ≠ C ω v) ≤ β * SimpleGraph.vertexDist G w u v) ∧
      (∀ ω ∈ μ.support, IsRPartition G w R (C ω)) := by
  rfl

/-- Definition 4.7 (`main.tex:679-691`): characteristic embedding `ρ : V → ℝ^r` associated to
cuts `(S_1, ..., S_r)` and scale parameters `(R_1, ..., R_r)`, setting
`ρ(v)_i = R_i` if `v ∈ S_i` and `0` otherwise. -/
def characteristicEmbedding {V : Type*} (p : ℝ≥0∞) {r : ℕ}
    (S : Fin r → V → Bool) (R : Fin r → ℝ) (v : V) : LpSpace p r :=
  WithLp.toLp p (fun i ↦ if S i v then R i else 0)

theorem characteristicEmbedding_apply {V : Type*} (p : ℝ≥0∞) {r : ℕ}
    (S : Fin r → V → Bool) (R : Fin r → ℝ) (v : V) (i : Fin r) :
    characteristicEmbedding p S R v i = if S i v then R i else 0 := by
  unfold characteristicEmbedding
  rfl

theorem abs_characteristicEmbedding_sub {V : Type*} (p : ℝ≥0∞) {r : ℕ}
    (S : Fin r → V → Bool) {R : Fin r → ℝ} (hR : ∀ i, 0 ≤ R i) (u v : V) (i : Fin r) :
    |characteristicEmbedding p S R u i - characteristicEmbedding p S R v i| =
      if cutEvent (S i) u v then R i else 0 := by
  by_cases hSu : S i u = true <;> by_cases hSv : S i v = true <;>
    simp [characteristicEmbedding_apply, cutEvent, hSu, hSv, abs_of_nonneg (hR i)]

/-! ### Dynamic Graph Model and Explicit Maintenance -/

/-- A dynamic sequence of `Q` edge-weight updates producing `Q + 1` graphs `G_0, ..., G_Q`
(`main.tex:426-429`). -/
abbrev DynamicWeightSeq (V : Type*) (Q : ℕ) : Type _ :=
  Fin (Q + 1) → Sym2 V → ℝ

/-- A decremental weight sequence where edge weights are nonnegative and only increase over time
(`main.tex:443-457`). -/
def IsDecrementalSeq {V : Type*} (G : SimpleGraph V) {Q : ℕ} (w : DynamicWeightSeq V Q) : Prop :=
  (∀ t : Fin (Q + 1), ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w t s(u, v)) ∧
  (∀ t : Fin Q, ∀ ⦃u v : V⦄, G.Adj u v → w t.castSucc s(u, v) ≤ w t.succ s(u, v))

theorem isDecrementalSeq_iff {V : Type*} (G : SimpleGraph V) {Q : ℕ}
    (w : DynamicWeightSeq V Q) :
    IsDecrementalSeq G w ↔
      (∀ t : Fin (Q + 1), ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w t s(u, v)) ∧
      (∀ t : Fin Q, ∀ ⦃u v : V⦄, G.Adj u v → w t.castSucc s(u, v) ≤ w t.succ s(u, v)) := by
  rfl

theorem IsDecrementalSeq.weight_mono {V : Type*} {G : SimpleGraph V} {Q : ℕ}
    {w : DynamicWeightSeq V Q} (hdec : IsDecrementalSeq G w) {s t : Fin (Q + 1)} (hst : s ≤ t)
    ⦃u v : V⦄ (hadj : G.Adj u v) : w s s(u, v) ≤ w t s(u, v) := by
  obtain ⟨sval, hs⟩ := s
  obtain ⟨tval, ht⟩ := t
  change sval ≤ tval at hst
  induction tval with
  | zero =>
    have h0 : sval = 0 := Nat.le_zero.mp hst
    subst h0
    exact le_rfl
  | succ k ih =>
    by_cases hlt : sval ≤ k
    · have hk : k < Q + 1 := Nat.lt_of_succ_lt ht
      exact (ih hk hlt).trans (hdec.2 ⟨k, Nat.lt_of_succ_lt_succ ht⟩ hadj)
    · have heq : sval = k + 1 := by omega
      subst heq
      exact le_rfl

/-- The set of vertices whose embedding changed at update `t`. -/
def changedVertices {V X : Type*} [Fintype V] [DecidableEq X] (φPrev φCurr : V → X) : Finset V :=
  Finset.univ.filter (fun v ↦ φCurr v ≠ φPrev v)

theorem mem_changedVertices_iff {V X : Type*} [Fintype V] [DecidableEq X]
    {φPrev φCurr : V → X} {v : V} :
    v ∈ changedVertices φPrev φCurr ↔ φCurr v ≠ φPrev v := by
  simp [changedVertices]

theorem changedVertices_comm {V X : Type*} [Fintype V] [DecidableEq X] (φ₀ φ₁ : V → X) :
    changedVertices φ₀ φ₁ = changedVertices φ₁ φ₀ := by
  ext v
  simp [mem_changedVertices_iff, ne_comm]

/-- Definition 2.1 (`Maintain`, `main.tex:432-441`): a sequence of reported `(v, φ_t(v))` changes
explicitly maintains the embedding sequence `φ_0, ..., φ_Q`. -/
def ExplicitlyMaintains {V X : Type*} {Q : ℕ} (φ : Fin (Q + 1) → V → X)
    (reported : Fin Q → List (V × X)) : Prop :=
  ∀ (t : Fin Q) (v : V), φ t.succ v ≠ φ t.castSucc v → (v, φ t.succ v) ∈ reported t

theorem explicitlyMaintains_iff {V X : Type*} {Q : ℕ} (φ : Fin (Q + 1) → V → X)
    (reported : Fin Q → List (V × X)) :
    ExplicitlyMaintains φ reported ↔
      ∀ (t : Fin Q) (v : V), φ t.succ v ≠ φ t.castSucc v → (v, φ t.succ v) ∈ reported t := by
  rfl

theorem card_changedVertices_le_length_reported {V X : Type*} [Fintype V] [DecidableEq X]
    {Q : ℕ} {φ : Fin (Q + 1) → V → X} {reported : Fin Q → List (V × X)}
    (hmaint : ExplicitlyMaintains φ reported) (t : Fin Q) :
    (changedVertices (φ t.castSucc) (φ t.succ)).card ≤ (reported t).length := by
  classical
  have hsub : changedVertices (φ t.castSucc) (φ t.succ) ⊆
      ((reported t).map Prod.fst).toFinset := by
    intro v hv
    simp only [changedVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨(v, φ t.succ v), hmaint t v hv, rfl⟩
  calc
    (changedVertices (φ t.castSucc) (φ t.succ)).card
        ≤ ((reported t).map Prod.fst).toFinset.card := Finset.card_le_card hsub
    _ ≤ ((reported t).map Prod.fst).length := List.toFinset_card_le _
    _ = (reported t).length := List.length_map _

/-- A dynamic partition sequence changes solely by splitting existing clusters into two or more
subclusters (Lemma 5.2, `main.tex:768-769`). -/
def IsMonotoneSplitting {V κ : Type*} {Q : ℕ} (C : Fin (Q + 1) → V → κ) : Prop :=
  ∀ (t : Fin Q) (u v : V), C t.succ u = C t.succ v → C t.castSucc u = C t.castSucc v

theorem isMonotoneSplitting_iff {V κ : Type*} {Q : ℕ} (C : Fin (Q + 1) → V → κ) :
    IsMonotoneSplitting C ↔
      ∀ (t : Fin Q) (u v : V), C t.succ u = C t.succ v → C t.castSucc u = C t.castSucc v := by
  rfl

/-- Number of updates at which vertex `v` changes its cluster identifier. -/
def vertexClusterChanges {V κ : Type*} [DecidableEq κ] {Q : ℕ}
    (C : Fin (Q + 1) → V → κ) (v : V) : ℕ :=
  (Finset.univ.filter (fun t : Fin Q ↦ C t.succ v ≠ C t.castSucc v)).card

theorem vertexClusterChanges_eq_card {V κ : Type*} [DecidableEq κ] {Q : ℕ}
    (C : Fin (Q + 1) → V → κ) (v : V) :
    vertexClusterChanges C v =
      (Finset.univ.filter (fun t : Fin Q ↦ C t.succ v ≠ C t.castSucc v)).card := by
  rfl

/-- A randomized decremental algorithm maintaining a cut sequence `S_0, ..., S_Q`, explicitly
reporting cut changes and incurring an operational total update time `totalTime`. -/
structure DecrementalCutAlg (V : Type*) (Q : ℕ) where
  /-- Finite randomness space of the algorithm. -/
  Seed : Type
  /-- Fintype instance on the randomness space. -/
  instFintype : Fintype Seed
  /-- Probability distribution over internal random bits. -/
  law : PMF Seed
  /-- Maintained cut sequence `S_0, ..., S_Q`. -/
  cut : Seed → Fin (Q + 1) → V → Bool
  /-- Explicitly reported vertex-membership changes after each update `t`. -/
  reported : Seed → Fin Q → List (V × Bool)
  /-- Explicit maintenance soundness: every changed vertex is reported. -/
  maintains : ∀ ω ∈ law.support, ExplicitlyMaintains (cut ω) (reported ω)
  /-- Total operational update time across initialization and all `Q` updates. -/
  totalTime : Seed → ℕ
  /-- Every explicitly reported change charges at least `1` step to `totalTime`. -/
  reported_le_time : ∀ ω, (∑ t : Fin Q, (reported ω t).length) ≤ totalTime ω

attribute [instance] DecrementalCutAlg.instFintype

/-- A randomized decremental algorithm maintaining an `r`-dimensional $\ell_p$ embedding sequence
`ρ_0, ..., ρ_Q`, explicitly reporting embedding changes and supporting distance queries. -/
structure DecrementalEmbeddingAlg (V : Type*) (p : ℝ≥0∞) (r Q : ℕ) where
  /-- Finite randomness space of the algorithm. -/
  Seed : Type
  /-- Fintype instance on the randomness space. -/
  instFintype : Fintype Seed
  /-- Probability distribution over internal random bits. -/
  law : PMF Seed
  /-- Maintained embedding sequence `ρ_0, ..., ρ_Q`. -/
  embed : Seed → Fin (Q + 1) → V → LpSpace p r
  /-- Explicitly reported vertex-embedding changes after each update `t`. -/
  reported : Seed → Fin Q → List (V × LpSpace p r)
  /-- Explicit maintenance soundness: every changed vertex is reported. -/
  maintains : ∀ ω ∈ law.support, ExplicitlyMaintains (embed ω) (reported ω)
  /-- Total operational update time across initialization and all `Q` updates. -/
  totalTime : Seed → ℕ
  /-- Every explicitly reported change charges at least `1` step to `totalTime`. -/
  reported_le_time : ∀ ω, (∑ t : Fin Q, (reported ω t).length) ≤ totalTime ω
  /-- Worst-case distance query cost (number of coordinate evaluations). -/
  queryTime : ℕ

attribute [instance] DecrementalEmbeddingAlg.instFintype

/-- A randomized decremental algorithm maintaining a weak decomposition sequence `C_0, ..., C_Q`
with monotone cluster splitting, explicit cluster reporting, and operational total update time. -/
structure DecrementalDecompAlg (V : Type*) (Q : ℕ) where
  /-- Finite randomness space of the algorithm. -/
  Seed : Type
  /-- Fintype instance on the randomness space. -/
  instFintype : Fintype Seed
  /-- Cluster identifier type. -/
  Cluster : Type
  /-- Decidable equality on cluster identifiers. -/
  instDecEq : DecidableEq Cluster
  /-- Fintype instance on cluster identifiers. -/
  instFintypeCluster : Fintype Cluster
  /-- Probability distribution over internal random bits. -/
  law : PMF Seed
  /-- Maintained partition sequence `C_0, ..., C_Q`. -/
  cluster : Seed → Fin (Q + 1) → V → Cluster
  /-- Explicitly reported newly formed clusters (as lists of vertices) after each update `t`. -/
  newClusters : Seed → Fin Q → List (List V)
  /-- Monotone splitting: every update refines the previous partition. -/
  monotone_splitting : ∀ ω ∈ law.support, IsMonotoneSplitting (cluster ω)
  /-- Every vertex changing its cluster identifier appears in a reported newly formed cluster. -/
  reports_changes : ∀ ω ∈ law.support, ∀ (t : Fin Q) (v : V),
    cluster ω t.succ v ≠ cluster ω t.castSucc v → ∃ c ∈ newClusters ω t, v ∈ c
  /-- Every reported new cluster is nonempty and uniform in its new cluster identifier. -/
  newClusters_uniform : ∀ ω ∈ law.support, ∀ (t : Fin Q) (c : List V),
    c ∈ newClusters ω t → ∀ u ∈ c, ∀ v ∈ c, cluster ω t.succ u = cluster ω t.succ v
  /-- Total operational update time across initialization and all `Q` updates. -/
  totalTime : Seed → ℕ
  /-- Reporting every vertex in every newly formed cluster charges at least `1` step per vertex. -/
  reported_le_time : ∀ ω, (∑ t : Fin Q, ((newClusters ω t).map List.length).sum) ≤ totalTime ω

attribute [instance] DecrementalDecompAlg.instFintype DecrementalDecompAlg.instDecEq
  DecrementalDecompAlg.instFintypeCluster

end Papers.arxiv_2406_17210
