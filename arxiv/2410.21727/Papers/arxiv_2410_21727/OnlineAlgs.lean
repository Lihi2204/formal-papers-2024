module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianle Jiang, Yuhao Zhang, "Edge Arrival
   Online Matching: The Power of Free Disposal on Acyclic Graphs", arXiv:2410.21727,
   https://arxiv.org/abs/2410.21727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21727.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Online Matching Algorithms with Free Disposal

Algorithmic models and randomized-to-fractional reductions for *Edge Arrival Online Matching:
The Power of Free Disposal on Acyclic Graphs* (`arXiv:2410.21727`, Section 2 and Section 3).

## Main definitions

* `FracOnlineAlg`, `WeightedFracOnlineAlg`, `SameWeightOrder`: Deterministic fractional online
  matching algorithms with free disposal and ordinal weight-order equivalence.
* `edgeProb`, `expectedMatchingCard`, `expectedMatchingWeight`: Edge marginals and expected
  matching size/weight of random matchings.
* `RandOnlineAlg`, `WeightedRandOnlineAlg`: Stepwise Markovian randomized online algorithms
  with free disposal.
* `DetOnlineAlg`, `DistDetOnlineAlg`, `WeightedDetOnlineAlg`, `WeightedDistDetOnlineAlg`:
  General arbitrary-memory randomized online algorithms (distributions over deterministic online
  algorithms).

## Main results

* `RandOnlineAlg.toFracOnlineAlg`, `DistDetOnlineAlg.toFracOnlineAlg`,
  `WeightedRandOnlineAlg.toFracOnlineAlg`, `WeightedDistDetOnlineAlg.toFracOnlineAlg`:
  Every randomized online matching algorithm with free disposal induces a fractional online
  matching algorithm with identical expected size/weight (preserving ordinality).
-/

public section

namespace Papers.arxiv_2410_21727

open scoped BigOperators ENNReal

section OnlineAlgorithms

variable {V : Type*}

/-- A deterministic fractional online matching algorithm with free disposal for unweighted arrival
sequences satisfying predicate `P`. -/
structure FracOnlineAlg (V : Type*) [DecidableEq V] (P : List (Sym2 V) → Prop) where
  /-- Matched fraction assigned to each edge after observing arrival prefix `L`. -/
  frac : List (Sym2 V) → Sym2 V → ℝ
  /-- The fractional assignment is always a valid fractional matching. -/
  feasible : ∀ L, P L → IsFractionalMatching L (frac L)
  /-- Free disposal: previously arrived edges can only decrease in matched fraction. -/
  disposal : ∀ L e, P (L ++ [e]) → ∀ e' ∈ L, frac (L ++ [e]) e' ≤ frac L e'

/-- A fractional unweighted algorithm is `c`-competitive on `P` if its fractional cardinality is
at least `c` times every integral matching on every `L` satisfying `P`. -/
def FracOnlineAlg.IsCompetitive [DecidableEq V] {P : List (Sym2 V) → Prop}
    (A : FracOnlineAlg V P) (c : ℝ) : Prop :=
  ∀ L, P L → ∀ M, IsEdgeMatching L M → c * (M.card : ℝ) ≤ fracCard L (A.frac L)

theorem FracOnlineAlg.isCompetitive_iff [DecidableEq V] {P : List (Sym2 V) → Prop}
    {A : FracOnlineAlg V P} {c : ℝ} :
    A.IsCompetitive c ↔
      ∀ L, P L → ∀ M, IsEdgeMatching L M → c * (M.card : ℝ) ≤ fracCard L (A.frac L) :=
  by rfl

/-- A deterministic fractional online matching algorithm with free disposal for weighted arrivals
satisfying `P`. -/
structure WeightedFracOnlineAlg (V : Type*) [DecidableEq V] (P : List (Sym2 V × ℝ) → Prop) where
  /-- Matched fraction assigned to each edge after observing weighted prefix `L`. -/
  frac : List (Sym2 V × ℝ) → Sym2 V → ℝ
  /-- The fractional assignment is always a valid fractional matching. -/
  feasible : ∀ L, P L → IsFractionalMatching (arrivalEdges L) (frac L)
  /-- Free disposal: previously arrived edges can only decrease in matched fraction. -/
  disposal : ∀ L p, P (L ++ [p]) → ∀ e' ∈ arrivalEdges L, frac (L ++ [p]) e' ≤ frac L e'

/-- Two weighted arrival sequences have the same underlying edge sequence and the exact same
pairwise weight comparisons. -/
structure SameWeightOrder (L₁ L₂ : List (Sym2 V × ℝ)) : Prop where
  /-- Identical underlying edge arrival lists. -/
  edges_eq : arrivalEdges L₁ = arrivalEdges L₂
  /-- Identical pairwise `≤` comparisons between arrived edge weights. -/
  order_iff : ∀ (i j : ℕ) (hi₁ : i < L₁.length) (hj₁ : j < L₁.length)
    (hi₂ : i < L₂.length) (hj₂ : j < L₂.length),
    L₁[i].2 ≤ L₁[j].2 ↔ L₂[i].2 ≤ L₂[j].2

theorem SameWeightOrder.length_eq {L₁ L₂ : List (Sym2 V × ℝ)}
    (h : SameWeightOrder L₁ L₂) : L₁.length = L₂.length := by
  have := congrArg List.length h.edges_eq
  simpa [length_arrivalEdges] using this

theorem SameWeightOrder.take {L₁ L₂ : List (Sym2 V × ℝ)}
    (h : SameWeightOrder L₁ L₂) (k : ℕ) :
    SameWeightOrder (L₁.take k) (L₂.take k) := by
  refine ⟨by rw [arrivalEdges_take, arrivalEdges_take, h.edges_eq], ?_⟩
  intro i j hi₁ hj₁ hi₂ hj₂
  have hi₁' : i < L₁.length := (lt_min_iff.mp (by simpa using hi₁)).2
  have hj₁' : j < L₁.length := (lt_min_iff.mp (by simpa using hj₁)).2
  have hi₂' : i < L₂.length := (lt_min_iff.mp (by simpa using hi₂)).2
  have hj₂' : j < L₂.length := (lt_min_iff.mp (by simpa using hj₂)).2
  simpa [List.getElem_take] using h.order_iff i j hi₁' hj₁' hi₂' hj₂'

/-- A weighted fractional online algorithm is ordinal if its decisions depend only on the edge
arrival sequence and the pairwise comparisons between arrived edge weights. -/
def WeightedFracOnlineAlg.IsOrdinal [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    (A : WeightedFracOnlineAlg V P) : Prop :=
  ∀ L₁ L₂, P L₁ → P L₂ → SameWeightOrder L₁ L₂ → A.frac L₁ = A.frac L₂

theorem WeightedFracOnlineAlg.isOrdinal_iff [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    {A : WeightedFracOnlineAlg V P} :
    A.IsOrdinal ↔ ∀ L₁ L₂, P L₁ → P L₂ → SameWeightOrder L₁ L₂ → A.frac L₁ = A.frac L₂ :=
  by rfl

/-- A weighted fractional algorithm is `c`-competitive on `P`. -/
def WeightedFracOnlineAlg.IsCompetitive [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    (A : WeightedFracOnlineAlg V P) (c : ℝ) : Prop :=
  ∀ L, P L → ∀ M, IsEdgeMatching (arrivalEdges L) M →
    c * matchingWeight L M ≤ fracWeight L (A.frac L)

theorem WeightedFracOnlineAlg.isCompetitive_iff [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    {A : WeightedFracOnlineAlg V P} {c : ℝ} :
    A.IsCompetitive c ↔
      ∀ L, P L → ∀ M, IsEdgeMatching (arrivalEdges L) M →
        c * matchingWeight L M ≤ fracWeight L (A.frac L) :=
  by rfl

/-- Marginal probability that edge `e` belongs to a random matching `μ`. -/
noncomputable def edgeProb (μ : PMF (Finset (Sym2 V))) (e : Sym2 V) : ℝ :=
  (μ.toOuterMeasure {M | e ∈ M}).toReal

theorem edgeProb_eq_toOuterMeasure (μ : PMF (Finset (Sym2 V))) (e : Sym2 V) :
    edgeProb μ e = (μ.toOuterMeasure {M | e ∈ M}).toReal := by rfl

theorem edgeProb_pure [DecidableEq V] (M : Finset (Sym2 V)) (e : Sym2 V) :
    edgeProb (PMF.pure M) e = if e ∈ M then 1 else 0 := by
  unfold edgeProb
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases h : e ∈ M <;> simp [h]

theorem edgeProb_nonneg (μ : PMF (Finset (Sym2 V))) (e : Sym2 V) : 0 ≤ edgeProb μ e :=
  ENNReal.toReal_nonneg

theorem edgeProb_eq_sum_powerset [DecidableEq V] {S : Finset (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hsupp : ∀ M ∈ μ.support, M ⊆ S) (e : Sym2 V) :
    edgeProb μ e = ∑ M ∈ S.powerset, if e ∈ M then (μ M).toReal else 0 := by
  unfold edgeProb
  rw [PMF.toOuterMeasure_apply]
  have htsum : (∑' M, ({M : Finset (Sym2 V) | e ∈ M}).indicator (fun x ↦ μ x) M) =
      ∑ M ∈ S.powerset, if e ∈ M then μ M else 0 := by
    rw [tsum_eq_sum (s := S.powerset)]
    · refine Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases he : e ∈ M <;> simp [Set.indicator, he]
    · intro M hM
      have hzero : μ M = 0 := by
        by_contra hne
        exact hM (Finset.mem_powerset.mpr (hsupp M ((μ.mem_support_iff M).mpr hne)))
      simp [Set.indicator, hzero]
  rw [htsum, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun M _ ↦ ?_
    split_ifs <;> simp
  · intro M _
    split_ifs
    · exact μ.apply_ne_top M
    · simp

theorem edgeProb_eq_zero_of_not_mem {S : Finset (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hsupp : ∀ M ∈ μ.support, M ⊆ S) {e : Sym2 V} (he : e ∉ S) :
    edgeProb μ e = 0 := by
  classical
  rw [edgeProb_eq_sum_powerset hsupp]
  refine Finset.sum_eq_zero fun M hM ↦ ?_
  have hnot : e ∉ M := fun hm ↦ he (Finset.mem_powerset.mp hM hm)
  simp [hnot]

/-- Expected cardinality of a random matching supported on `L`. -/
noncomputable def expectedMatchingCard [DecidableEq V] (L : List (Sym2 V))
    (μ : PMF (Finset (Sym2 V))) : ℝ :=
  ∑ M ∈ L.toFinset.powerset, (μ M).toReal * (M.card : ℝ)

theorem expectedMatchingCard_eq_sum_edgeProb [DecidableEq V] {L : List (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset) :
    expectedMatchingCard L μ = ∑ e ∈ L.toFinset, edgeProb μ e := by
  unfold expectedMatchingCard
  have h1 : ∀ e ∈ L.toFinset,
      edgeProb μ e = ∑ M ∈ L.toFinset.powerset, if e ∈ M then (μ M).toReal else 0 :=
    fun e _ ↦ edgeProb_eq_sum_powerset hsupp e
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hsub : M ⊆ L.toFinset := Finset.mem_powerset.mp hM
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  have hfilt : L.toFinset.filter (fun e ↦ e ∈ M) = M := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun hm ↦ ⟨hsub hm, hm⟩⟩
  rw [hfilt]

/-- Expected weight of a random matching supported on weighted arrival `L`. -/
noncomputable def expectedMatchingWeight [DecidableEq V] (L : List (Sym2 V × ℝ))
    (μ : PMF (Finset (Sym2 V))) : ℝ :=
  ∑ M ∈ (arrivalEdges L).toFinset.powerset, (μ M).toReal * matchingWeight L M

theorem expectedMatchingWeight_eq_sum_edgeProb [DecidableEq V] {L : List (Sym2 V × ℝ)}
    {μ : PMF (Finset (Sym2 V))} (hsupp : ∀ M ∈ μ.support, M ⊆ (arrivalEdges L).toFinset) :
    expectedMatchingWeight L μ =
      ∑ e ∈ (arrivalEdges L).toFinset, edgeProb μ e * edgeWeight L e := by
  unfold expectedMatchingWeight
  have h1 : ∀ e ∈ (arrivalEdges L).toFinset,
      edgeProb μ e * edgeWeight L e =
        ∑ M ∈ (arrivalEdges L).toFinset.powerset,
          if e ∈ M then (μ M).toReal * edgeWeight L e else 0 := by
    intro e _
    rw [edgeProb_eq_sum_powerset hsupp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hsub : M ⊆ (arrivalEdges L).toFinset := Finset.mem_powerset.mp hM
  rw [matchingWeight_eq_sum, Finset.mul_sum, ← Finset.sum_filter]
  have hfilt : (arrivalEdges L).toFinset.filter (fun e ↦ e ∈ M) = M := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun hm ↦ ⟨hsub hm, hm⟩⟩
  rw [hfilt]

theorem isFractionalMatching_edgeProb [DecidableEq V] {L : List (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hM : ∀ M ∈ μ.support, IsEdgeMatching L M) :
    IsFractionalMatching L (edgeProb μ) := by
  have hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs e he ↦
    List.mem_toFinset.mpr ((hM M hMs).mem_edges e he)
  refine ⟨edgeProb_nonneg μ, fun e he ↦ edgeProb_eq_zero_of_not_mem hsupp (by simpa using he),
    fun v ↦ ?_⟩
  rw [incidentSum_eq_sum]
  have h1 : ∀ e ∈ L.toFinset.filter (v ∈ ·),
      edgeProb μ e = ∑ M ∈ L.toFinset.powerset, if e ∈ M then (μ M).toReal else 0 :=
    fun e _ ↦ edgeProb_eq_sum_powerset hsupp e
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  calc ∑ M ∈ L.toFinset.powerset,
        ∑ e ∈ L.toFinset.filter (v ∈ ·), (if e ∈ M then (μ M).toReal else 0)
      ≤ ∑ M ∈ L.toFinset.powerset, (μ M).toReal := by
        refine Finset.sum_le_sum fun M _ ↦ ?_
        by_cases hMs : M ∈ μ.support
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard : ({e ∈ L.toFinset.filter (v ∈ ·) | e ∈ M}).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro e₁ h1 e₂ h2
            simp only [Finset.mem_filter] at h1 h2
            by_contra hne
            exact (hM M hMs).disjoint e₁ h1.2 e₂ h2.2 hne v h1.1.2 h2.1.2
          have hcast : (({e ∈ L.toFinset.filter (v ∈ ·) | e ∈ M}).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard
          nlinarith [ENNReal.toReal_nonneg (a := μ M)]
        · have hzero : μ M = 0 := by
            by_contra hne
            exact hMs ((μ.mem_support_iff M).mpr hne)
          simp [hzero]
    _ = (∑ M ∈ L.toFinset.powerset, μ M).toReal := by
        rw [ENNReal.toReal_sum (fun M _ ↦ μ.apply_ne_top M)]
    _ = (1 : ℝ≥0∞).toReal := by
        congr 1
        rw [← μ.tsum_coe, tsum_eq_sum (s := L.toFinset.powerset)]
        intro M hMnot
        by_contra hne
        exact hMnot (Finset.mem_powerset.mpr (hsupp M ((μ.mem_support_iff M).mpr hne)))
    _ = 1 := by simp

/-- Stepwise randomized online matching algorithm with free disposal for unweighted arrivals. -/
structure RandOnlineAlg (V : Type*) [DecidableEq V] (P : List (Sym2 V) → Prop) where
  /-- Transition kernel given history `L`, arriving edge `e`, and current matching `M`. -/
  step : List (Sym2 V) → Sym2 V → Finset (Sym2 V) → PMF (Finset (Sym2 V))
  /-- Every output matching is valid on `L ++ [e]`. -/
  step_matching : ∀ L e M, P (L ++ [e]) → IsEdgeMatching L M →
    ∀ M' ∈ (step L e M).support, IsEdgeMatching (L ++ [e]) M'
  /-- Free disposal: every output matching is a subset of `insert e M`. -/
  step_disposal : ∀ L e M, P (L ++ [e]) → IsEdgeMatching L M →
    ∀ M' ∈ (step L e M).support, M' ⊆ insert e M

/-- Helper executing a `RandOnlineAlg` from a prefix history and current distribution. -/
noncomputable def RandOnlineAlg.runAux [DecidableEq V] {P : List (Sym2 V) → Prop}
    (A : RandOnlineAlg V P) :
    List (Sym2 V) → List (Sym2 V) → PMF (Finset (Sym2 V)) → PMF (Finset (Sym2 V))
  | _, [], μ => μ
  | hist, e :: rest, μ => A.runAux (hist ++ [e]) rest (μ.bind (A.step hist e))

/-- The matching distribution produced by `A` after processing arrival sequence `L`. -/
noncomputable def RandOnlineAlg.run [DecidableEq V] {P : List (Sym2 V) → Prop}
    (A : RandOnlineAlg V P) (L : List (Sym2 V)) : PMF (Finset (Sym2 V)) :=
  A.runAux [] L (PMF.pure ∅)

theorem RandOnlineAlg.runAux_append [DecidableEq V] {P : List (Sym2 V) → Prop}
    (A : RandOnlineAlg V P) (hist L₁ L₂ : List (Sym2 V)) (μ : PMF (Finset (Sym2 V))) :
    A.runAux hist (L₁ ++ L₂) μ = A.runAux (hist ++ L₁) L₂ (A.runAux hist L₁ μ) := by
  induction L₁ generalizing hist μ with
  | nil => simp [RandOnlineAlg.runAux]
  | cons e rest ih =>
    simp only [List.cons_append, RandOnlineAlg.runAux]
    rw [ih (hist ++ [e]), List.append_assoc, List.singleton_append]

theorem RandOnlineAlg.run_nil [DecidableEq V] {P : List (Sym2 V) → Prop}
    (A : RandOnlineAlg V P) : A.run [] = PMF.pure ∅ := by rfl

theorem RandOnlineAlg.run_append_singleton [DecidableEq V] {P : List (Sym2 V) → Prop}
    (A : RandOnlineAlg V P) (L : List (Sym2 V)) (e : Sym2 V) :
    A.run (L ++ [e]) = (A.run L).bind (A.step L e) := by
  unfold RandOnlineAlg.run
  rw [A.runAux_append [] L [e]]
  simp [RandOnlineAlg.runAux]

theorem RandOnlineAlg.support_run_isMatching [DecidableEq V] {P : List (Sym2 V) → Prop}
    (hP_pre : ∀ L e, P (L ++ [e]) → P L) (A : RandOnlineAlg V P) :
    ∀ L, P L → ∀ M ∈ (A.run L).support, IsEdgeMatching L M := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _ M hM
    rw [A.run_nil, PMF.mem_support_pure_iff] at hM
    subst hM
    exact IsEdgeMatching.empty []
  | append_singleton L e ih =>
    intro hLe M' hM'
    rw [A.run_append_singleton, PMF.mem_support_bind_iff] at hM'
    obtain ⟨M, hM, hstep⟩ := hM'
    exact A.step_matching L e M hLe (ih (hP_pre L e hLe) M hM) M' hstep

/-- Competitiveness of a stepwise randomized online algorithm on unweighted arrivals. -/
def RandOnlineAlg.IsCompetitive [DecidableEq V] {P : List (Sym2 V) → Prop}
    (A : RandOnlineAlg V P) (c : ℝ) : Prop :=
  ∀ L, P L → ∀ M, IsEdgeMatching L M → c * (M.card : ℝ) ≤ expectedMatchingCard L (A.run L)

theorem RandOnlineAlg.isCompetitive_iff [DecidableEq V] {P : List (Sym2 V) → Prop}
    {A : RandOnlineAlg V P} {c : ℝ} :
    A.IsCompetitive c ↔
      ∀ L, P L → ∀ M, IsEdgeMatching L M → c * (M.card : ℝ) ≤ expectedMatchingCard L (A.run L) :=
  by rfl

/-- Every stepwise randomized online algorithm induces a fractional online algorithm with
free disposal and identical expected matching size. -/
noncomputable def RandOnlineAlg.toFracOnlineAlg [DecidableEq V] {P : List (Sym2 V) → Prop}
    (hP_pre : ∀ L e, P (L ++ [e]) → P L)
    (hP_nodup : ∀ L e, P (L ++ [e]) → e ∉ L)
    (A : RandOnlineAlg V P) : FracOnlineAlg V P where
  frac L := edgeProb (A.run L)
  feasible L hL := isFractionalMatching_edgeProb (A.support_run_isMatching hP_pre L hL)
  disposal L e hLe e' he' := by
    have he'_ne : e' ≠ e := fun heq ↦ hP_nodup L e hLe (heq ▸ he')
    have hL : P L := hP_pre L e hLe
    have hM_L := A.support_run_isMatching hP_pre L hL
    unfold edgeProb
    rw [A.run_append_singleton]
    have hle : ((A.run L).bind (A.step L e)).toOuterMeasure {M | e' ∈ M} ≤
        (A.run L).toOuterMeasure {M | e' ∈ M} := by
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun M ↦ ?_
      by_cases hMs : M ∈ (A.run L).support
      · by_cases he'M : e' ∈ M
        · simp only [Set.indicator_of_mem (show M ∈ {M | e' ∈ M} from he'M)]
          calc A.run L M * (A.step L e M).toOuterMeasure {M' | e' ∈ M'}
              ≤ A.run L M * 1 := by
                gcongr
                exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _
            _ = A.run L M := mul_one _
        · simp only [Set.indicator_of_notMem (show M ∉ {M | e' ∈ M} from he'M)]
          have hzero : (A.step L e M).toOuterMeasure {M' | e' ∈ M'} = 0 := by
            rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
            intro M'
            by_cases hM's : M' ∈ (A.step L e M).support
            · have hsub := A.step_disposal L e M hLe (hM_L M hMs) M' hM's
              have hnot : e' ∉ M' := fun hm ↦ by
                rcases Finset.mem_insert.mp (hsub hm) with rfl | hm'
                · exact he'_ne rfl
                · exact he'M hm'
              simp [Set.indicator, hnot]
            · have h0 : A.step L e M M' = 0 := by
                by_contra hne; exact hM's (((A.step L e M).mem_support_iff M').mpr hne)
              simp [Set.indicator, h0]
          simp [hzero]
      · have h0 : A.run L M = 0 := by
          by_contra hne; exact hMs (((A.run L).mem_support_iff M).mpr hne)
        simp [Set.indicator, h0]
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle

theorem RandOnlineAlg.toFracOnlineAlg_isCompetitive [DecidableEq V] {P : List (Sym2 V) → Prop}
    (hP_pre : ∀ L e, P (L ++ [e]) → P L)
    (hP_nodup : ∀ L e, P (L ++ [e]) → e ∉ L)
    {A : RandOnlineAlg V P} {c : ℝ} (hc : A.IsCompetitive c) :
    (A.toFracOnlineAlg hP_pre hP_nodup).IsCompetitive c := by
  intro L hL M hM
  have hsupp : ∀ M' ∈ (A.run L).support, M' ⊆ L.toFinset := fun M' hM's e he ↦
    List.mem_toFinset.mpr ((A.support_run_isMatching hP_pre L hL M' hM's).mem_edges e he)
  rw [fracCard_eq_sum]
  change c * (M.card : ℝ) ≤ ∑ e ∈ L.toFinset, edgeProb (A.run L) e
  rw [← expectedMatchingCard_eq_sum_edgeProb hsupp]
  exact hc L hL M hM

/-- A general deterministic online matching algorithm with free disposal (unweighted). -/
structure DetOnlineAlg (V : Type*) [DecidableEq V] (P : List (Sym2 V) → Prop) where
  /-- Integral matching output after observing arrival prefix `L`. -/
  run : List (Sym2 V) → Finset (Sym2 V)
  /-- Empty arrival produces empty matching. -/
  run_nil : run [] = ∅
  /-- Output is always a valid matching. -/
  matching : ∀ L, P L → IsEdgeMatching L (run L)
  /-- Free disposal: only the newly arriving edge may enter the matching. -/
  disposal : ∀ L e, P (L ++ [e]) → run (L ++ [e]) ⊆ insert e (run L)

/-- A general (arbitrary-memory) randomized online algorithm as a distribution over deterministic
online algorithms (Yao's model). -/
abbrev DistDetOnlineAlg (V : Type*) [DecidableEq V] (P : List (Sym2 V) → Prop) :=
  PMF (DetOnlineAlg V P)

/-- Competitiveness of a general randomized online algorithm on unweighted arrivals. -/
def DistDetOnlineAlg.IsCompetitive [DecidableEq V] {P : List (Sym2 V) → Prop}
    (μ : DistDetOnlineAlg V P) (c : ℝ) : Prop :=
  ∀ L, P L → ∀ M, IsEdgeMatching L M →
    c * (M.card : ℝ) ≤ expectedMatchingCard L (μ.map (·.run L))

theorem DistDetOnlineAlg.isCompetitive_iff [DecidableEq V] {P : List (Sym2 V) → Prop}
    {μ : DistDetOnlineAlg V P} {c : ℝ} :
    μ.IsCompetitive c ↔
      ∀ L, P L → ∀ M, IsEdgeMatching L M →
        c * (M.card : ℝ) ≤ expectedMatchingCard L (μ.map (·.run L)) :=
  by rfl

/-- Every general randomized online algorithm induces a fractional online algorithm with
free disposal and identical expected matching size. -/
noncomputable def DistDetOnlineAlg.toFracOnlineAlg [DecidableEq V] {P : List (Sym2 V) → Prop}
    (hP_nodup : ∀ L e, P (L ++ [e]) → e ∉ L)
    (μ : DistDetOnlineAlg V P) : FracOnlineAlg V P where
  frac L := edgeProb (μ.map (·.run L))
  feasible L hL := by
    refine isFractionalMatching_edgeProb fun M hM ↦ ?_
    rw [PMF.mem_support_map_iff] at hM
    obtain ⟨A, _, rfl⟩ := hM
    exact A.matching L hL
  disposal L e hLe e' he' := by
    have he'_ne : e' ≠ e := fun heq ↦ hP_nodup L e hLe (heq ▸ he')
    unfold edgeProb
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
    refine μ.toOuterMeasure.mono fun A hA ↦ ?_
    change e' ∈ A.run L
    have hsub := A.disposal L e hLe
    rcases Finset.mem_insert.mp (hsub hA) with rfl | hmem
    · exact absurd rfl he'_ne
    · exact hmem

theorem DistDetOnlineAlg.toFracOnlineAlg_isCompetitive [DecidableEq V] {P : List (Sym2 V) → Prop}
    (hP_nodup : ∀ L e, P (L ++ [e]) → e ∉ L)
    {μ : DistDetOnlineAlg V P} {c : ℝ} (hc : μ.IsCompetitive c) :
    (μ.toFracOnlineAlg hP_nodup).IsCompetitive c := by
  intro L hL M hM
  have hsupp : ∀ M' ∈ (μ.map (·.run L)).support, M' ⊆ L.toFinset := by
    intro M' hM'
    rw [PMF.mem_support_map_iff] at hM'
    obtain ⟨A, _, rfl⟩ := hM'
    intro e he
    exact List.mem_toFinset.mpr ((A.matching L hL).mem_edges e he)
  rw [fracCard_eq_sum]
  change c * (M.card : ℝ) ≤ ∑ e ∈ L.toFinset, edgeProb (μ.map (·.run L)) e
  rw [← expectedMatchingCard_eq_sum_edgeProb hsupp]
  exact hc L hL M hM

/-- Stepwise randomized online matching algorithm with free disposal for weighted arrivals. -/
structure WeightedRandOnlineAlg (V : Type*) [DecidableEq V] (P : List (Sym2 V × ℝ) → Prop) where
  /-- Transition kernel given weighted history `L`, arriving edge `p`, and matching `M`. -/
  step : List (Sym2 V × ℝ) → (Sym2 V × ℝ) → Finset (Sym2 V) → PMF (Finset (Sym2 V))
  /-- Every output matching is valid on `L ++ [p]`. -/
  step_matching : ∀ L p M, P (L ++ [p]) → IsEdgeMatching (arrivalEdges L) M →
    ∀ M' ∈ (step L p M).support, IsEdgeMatching (arrivalEdges (L ++ [p])) M'
  /-- Free disposal: every output matching is a subset of `insert p.1 M`. -/
  step_disposal : ∀ L p M, P (L ++ [p]) → IsEdgeMatching (arrivalEdges L) M →
    ∀ M' ∈ (step L p M).support, M' ⊆ insert p.1 M

/-- Helper executing a `WeightedRandOnlineAlg`. -/
noncomputable def WeightedRandOnlineAlg.runAux [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    (A : WeightedRandOnlineAlg V P) :
    List (Sym2 V × ℝ) → List (Sym2 V × ℝ) → PMF (Finset (Sym2 V)) → PMF (Finset (Sym2 V))
  | _, [], μ => μ
  | hist, p :: rest, μ => A.runAux (hist ++ [p]) rest (μ.bind (A.step hist p))

/-- The matching distribution produced by a weighted stepwise randomized algorithm on `L`. -/
noncomputable def WeightedRandOnlineAlg.run [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    (A : WeightedRandOnlineAlg V P) (L : List (Sym2 V × ℝ)) : PMF (Finset (Sym2 V)) :=
  A.runAux [] L (PMF.pure ∅)

theorem WeightedRandOnlineAlg.runAux_append [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    (A : WeightedRandOnlineAlg V P) (hist L₁ L₂ : List (Sym2 V × ℝ))
    (μ : PMF (Finset (Sym2 V))) :
    A.runAux hist (L₁ ++ L₂) μ = A.runAux (hist ++ L₁) L₂ (A.runAux hist L₁ μ) := by
  induction L₁ generalizing hist μ with
  | nil => simp [WeightedRandOnlineAlg.runAux]
  | cons p rest ih =>
    simp only [List.cons_append, WeightedRandOnlineAlg.runAux]
    rw [ih (hist ++ [p]), List.append_assoc, List.singleton_append]

theorem WeightedRandOnlineAlg.run_nil [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    (A : WeightedRandOnlineAlg V P) : A.run [] = PMF.pure ∅ := by rfl

theorem WeightedRandOnlineAlg.run_append_singleton [DecidableEq V]
    {P : List (Sym2 V × ℝ) → Prop}
    (A : WeightedRandOnlineAlg V P) (L : List (Sym2 V × ℝ)) (p : Sym2 V × ℝ) :
    A.run (L ++ [p]) = (A.run L).bind (A.step L p) := by
  unfold WeightedRandOnlineAlg.run
  rw [A.runAux_append [] L [p]]
  simp [WeightedRandOnlineAlg.runAux]

theorem WeightedRandOnlineAlg.support_run_isMatching [DecidableEq V]
    {P : List (Sym2 V × ℝ) → Prop}
    (hP_pre : ∀ L p, P (L ++ [p]) → P L) (A : WeightedRandOnlineAlg V P) :
    ∀ L, P L → ∀ M ∈ (A.run L).support, IsEdgeMatching (arrivalEdges L) M := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _ M hM
    rw [A.run_nil, PMF.mem_support_pure_iff] at hM
    subst hM
    rw [arrivalEdges_nil]
    exact IsEdgeMatching.empty []
  | append_singleton L p ih =>
    intro hLp M' hM'
    rw [A.run_append_singleton, PMF.mem_support_bind_iff] at hM'
    obtain ⟨M, hM, hstep⟩ := hM'
    exact A.step_matching L p M hLp (ih (hP_pre L p hLp) M hM) M' hstep

/-- A weighted stepwise randomized algorithm is ordinal if its matching distribution depends only
on the underlying edge sequence and pairwise weight comparisons. -/
def WeightedRandOnlineAlg.IsOrdinal [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    (A : WeightedRandOnlineAlg V P) : Prop :=
  ∀ L₁ L₂, P L₁ → P L₂ → SameWeightOrder L₁ L₂ → A.run L₁ = A.run L₂

theorem WeightedRandOnlineAlg.isOrdinal_iff [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    {A : WeightedRandOnlineAlg V P} :
    A.IsOrdinal ↔ ∀ L₁ L₂, P L₁ → P L₂ → SameWeightOrder L₁ L₂ → A.run L₁ = A.run L₂ :=
  by rfl

/-- Competitiveness of a weighted stepwise randomized algorithm. -/
def WeightedRandOnlineAlg.IsCompetitive [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    (A : WeightedRandOnlineAlg V P) (c : ℝ) : Prop :=
  ∀ L, P L → ∀ M, IsEdgeMatching (arrivalEdges L) M →
    c * matchingWeight L M ≤ expectedMatchingWeight L (A.run L)

theorem WeightedRandOnlineAlg.isCompetitive_iff [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    {A : WeightedRandOnlineAlg V P} {c : ℝ} :
    A.IsCompetitive c ↔
      ∀ L, P L → ∀ M, IsEdgeMatching (arrivalEdges L) M →
        c * matchingWeight L M ≤ expectedMatchingWeight L (A.run L) :=
  by rfl

/-- Every weighted stepwise randomized algorithm induces a weighted fractional algorithm. -/
noncomputable def WeightedRandOnlineAlg.toFracOnlineAlg [DecidableEq V]
    {P : List (Sym2 V × ℝ) → Prop}
    (hP_pre : ∀ L p, P (L ++ [p]) → P L)
    (hP_nodup : ∀ L p, P (L ++ [p]) → p.1 ∉ arrivalEdges L)
    (A : WeightedRandOnlineAlg V P) : WeightedFracOnlineAlg V P where
  frac L := edgeProb (A.run L)
  feasible L hL := isFractionalMatching_edgeProb (A.support_run_isMatching hP_pre L hL)
  disposal L p hLp e' he' := by
    have he'_ne : e' ≠ p.1 := fun heq ↦ hP_nodup L p hLp (heq ▸ he')
    have hL : P L := hP_pre L p hLp
    have hM_L := A.support_run_isMatching hP_pre L hL
    unfold edgeProb
    rw [A.run_append_singleton]
    have hle : ((A.run L).bind (A.step L p)).toOuterMeasure {M | e' ∈ M} ≤
        (A.run L).toOuterMeasure {M | e' ∈ M} := by
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun M ↦ ?_
      by_cases hMs : M ∈ (A.run L).support
      · by_cases he'M : e' ∈ M
        · simp only [Set.indicator_of_mem (show M ∈ {M | e' ∈ M} from he'M)]
          calc A.run L M * (A.step L p M).toOuterMeasure {M' | e' ∈ M'}
              ≤ A.run L M * 1 := by
                gcongr
                exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _
            _ = A.run L M := mul_one _
        · simp only [Set.indicator_of_notMem (show M ∉ {M | e' ∈ M} from he'M)]
          have hzero : (A.step L p M).toOuterMeasure {M' | e' ∈ M'} = 0 := by
            rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
            intro M'
            by_cases hM's : M' ∈ (A.step L p M).support
            · have hsub := A.step_disposal L p M hLp (hM_L M hMs) M' hM's
              have hnot : e' ∉ M' := fun hm ↦ by
                rcases Finset.mem_insert.mp (hsub hm) with rfl | hm'
                · exact he'_ne rfl
                · exact he'M hm'
              simp [Set.indicator, hnot]
            · have h0 : A.step L p M M' = 0 := by
                by_contra hne; exact hM's (((A.step L p M).mem_support_iff M').mpr hne)
              simp [Set.indicator, h0]
          simp [hzero]
      · have h0 : A.run L M = 0 := by
          by_contra hne; exact hMs (((A.run L).mem_support_iff M).mpr hne)
        simp [Set.indicator, h0]
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle

theorem WeightedRandOnlineAlg.toFracOnlineAlg_isOrdinal [DecidableEq V]
    {P : List (Sym2 V × ℝ) → Prop}
    (hP_pre : ∀ L p, P (L ++ [p]) → P L)
    (hP_nodup : ∀ L p, P (L ++ [p]) → p.1 ∉ arrivalEdges L)
    {A : WeightedRandOnlineAlg V P} (hord : A.IsOrdinal) :
    (A.toFracOnlineAlg hP_pre hP_nodup).IsOrdinal := by
  intro L₁ L₂ h1 h2 hsame
  change edgeProb (A.run L₁) = edgeProb (A.run L₂)
  rw [hord L₁ L₂ h1 h2 hsame]

theorem WeightedRandOnlineAlg.toFracOnlineAlg_isCompetitive [DecidableEq V]
    {P : List (Sym2 V × ℝ) → Prop}
    (hP_pre : ∀ L p, P (L ++ [p]) → P L)
    (hP_nodup : ∀ L p, P (L ++ [p]) → p.1 ∉ arrivalEdges L)
    {A : WeightedRandOnlineAlg V P} {c : ℝ} (hc : A.IsCompetitive c) :
    (A.toFracOnlineAlg hP_pre hP_nodup).IsCompetitive c := by
  intro L hL M hM
  have hsupp : ∀ M' ∈ (A.run L).support, M' ⊆ (arrivalEdges L).toFinset := fun M' hM's e he ↦
    List.mem_toFinset.mpr ((A.support_run_isMatching hP_pre L hL M' hM's).mem_edges e he)
  rw [fracWeight_eq_sum]
  change c * matchingWeight L M ≤ ∑ e ∈ (arrivalEdges L).toFinset, edgeProb (A.run L) e *
    edgeWeight L e
  rw [← expectedMatchingWeight_eq_sum_edgeProb hsupp]
  exact hc L hL M hM

/-- A general deterministic online matching algorithm with free disposal for weighted arrivals. -/
structure WeightedDetOnlineAlg (V : Type*) [DecidableEq V] (P : List (Sym2 V × ℝ) → Prop) where
  /-- Integral matching output after observing weighted prefix `L`. -/
  run : List (Sym2 V × ℝ) → Finset (Sym2 V)
  /-- Empty arrival produces empty matching. -/
  run_nil : run [] = ∅
  /-- Output is always a valid matching. -/
  matching : ∀ L, P L → IsEdgeMatching (arrivalEdges L) (run L)
  /-- Free disposal: only the newly arriving edge may enter the matching. -/
  disposal : ∀ L p, P (L ++ [p]) → run (L ++ [p]) ⊆ insert p.1 (run L)

/-- A deterministic weighted algorithm is ordinal if its output depends only on pairwise weight
comparisons. -/
def WeightedDetOnlineAlg.IsOrdinal [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    (A : WeightedDetOnlineAlg V P) : Prop :=
  ∀ L₁ L₂, P L₁ → P L₂ → SameWeightOrder L₁ L₂ → A.run L₁ = A.run L₂

theorem WeightedDetOnlineAlg.isOrdinal_iff [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    {A : WeightedDetOnlineAlg V P} :
    A.IsOrdinal ↔ ∀ L₁ L₂, P L₁ → P L₂ → SameWeightOrder L₁ L₂ → A.run L₁ = A.run L₂ :=
  by rfl

/-- A general (arbitrary-memory) weighted randomized online algorithm as a distribution over
deterministic algorithms. -/
abbrev WeightedDistDetOnlineAlg (V : Type*) [DecidableEq V] (P : List (Sym2 V × ℝ) → Prop) :=
  PMF (WeightedDetOnlineAlg V P)

/-- A general weighted randomized algorithm is ordinal if every algorithm in its support is
ordinal. -/
def WeightedDistDetOnlineAlg.IsOrdinal [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    (μ : WeightedDistDetOnlineAlg V P) : Prop :=
  ∀ A ∈ μ.support, A.IsOrdinal

theorem WeightedDistDetOnlineAlg.isOrdinal_iff [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    {μ : WeightedDistDetOnlineAlg V P} :
    μ.IsOrdinal ↔ ∀ A ∈ μ.support, A.IsOrdinal :=
  by rfl

/-- Competitiveness of a general weighted randomized algorithm. -/
def WeightedDistDetOnlineAlg.IsCompetitive [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    (μ : WeightedDistDetOnlineAlg V P) (c : ℝ) : Prop :=
  ∀ L, P L → ∀ M, IsEdgeMatching (arrivalEdges L) M →
    c * matchingWeight L M ≤ expectedMatchingWeight L (μ.map (·.run L))

theorem WeightedDistDetOnlineAlg.isCompetitive_iff [DecidableEq V] {P : List (Sym2 V × ℝ) → Prop}
    {μ : WeightedDistDetOnlineAlg V P} {c : ℝ} :
    μ.IsCompetitive c ↔
      ∀ L, P L → ∀ M, IsEdgeMatching (arrivalEdges L) M →
        c * matchingWeight L M ≤ expectedMatchingWeight L (μ.map (·.run L)) :=
  by rfl

/-- Every general weighted randomized algorithm induces a weighted fractional algorithm. -/
noncomputable def WeightedDistDetOnlineAlg.toFracOnlineAlg [DecidableEq V]
    {P : List (Sym2 V × ℝ) → Prop}
    (hP_nodup : ∀ L p, P (L ++ [p]) → p.1 ∉ arrivalEdges L)
    (μ : WeightedDistDetOnlineAlg V P) : WeightedFracOnlineAlg V P where
  frac L := edgeProb (μ.map (·.run L))
  feasible L hL := by
    refine isFractionalMatching_edgeProb fun M hM ↦ ?_
    rw [PMF.mem_support_map_iff] at hM
    obtain ⟨A, _, rfl⟩ := hM
    exact A.matching L hL
  disposal L p hLp e' he' := by
    have he'_ne : e' ≠ p.1 := fun heq ↦ hP_nodup L p hLp (heq ▸ he')
    unfold edgeProb
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
    refine μ.toOuterMeasure.mono fun A hA ↦ ?_
    change e' ∈ A.run L
    have hsub := A.disposal L p hLp
    rcases Finset.mem_insert.mp (hsub hA) with rfl | hmem
    · exact absurd rfl he'_ne
    · exact hmem

theorem WeightedDistDetOnlineAlg.toFracOnlineAlg_isOrdinal [DecidableEq V]
    {P : List (Sym2 V × ℝ) → Prop}
    (hP_nodup : ∀ L p, P (L ++ [p]) → p.1 ∉ arrivalEdges L)
    {μ : WeightedDistDetOnlineAlg V P} (hord : μ.IsOrdinal) :
    (μ.toFracOnlineAlg hP_nodup).IsOrdinal := by
  intro L₁ L₂ h1 h2 hsame
  change edgeProb (μ.map (·.run L₁)) = edgeProb (μ.map (·.run L₂))
  have hmap : μ.map (·.run L₁) = μ.map (·.run L₂) := by
    ext M
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun A ↦ ?_
    by_cases hAs : A ∈ μ.support
    · rw [hord A hAs L₁ L₂ h1 h2 hsame]
    · have h0 : μ A = 0 := by
        by_contra hne; exact hAs ((μ.mem_support_iff A).mpr hne)
      simp [h0]
  rw [hmap]

theorem WeightedDistDetOnlineAlg.toFracOnlineAlg_isCompetitive [DecidableEq V]
    {P : List (Sym2 V × ℝ) → Prop}
    (hP_nodup : ∀ L p, P (L ++ [p]) → p.1 ∉ arrivalEdges L)
    {μ : WeightedDistDetOnlineAlg V P} {c : ℝ} (hc : μ.IsCompetitive c) :
    (μ.toFracOnlineAlg hP_nodup).IsCompetitive c := by
  intro L hL M hM
  have hsupp : ∀ M' ∈ (μ.map (·.run L)).support, M' ⊆ (arrivalEdges L).toFinset := by
    intro M' hM'
    rw [PMF.mem_support_map_iff] at hM'
    obtain ⟨A, _, rfl⟩ := hM'
    intro e he
    exact List.mem_toFinset.mpr ((A.matching L hL).mem_edges e he)
  rw [fracWeight_eq_sum]
  change c * matchingWeight L M ≤ ∑ e ∈ (arrivalEdges L).toFinset,
    edgeProb (μ.map (·.run L)) e * edgeWeight L e
  rw [← expectedMatchingWeight_eq_sum_edgeProb hsupp]
  exact hc L hL M hM

end OnlineAlgorithms

end Papers.arxiv_2410_21727

end
