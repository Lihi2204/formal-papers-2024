module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.OneSidedAdaptiveDist

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Correlated
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 4 (Part 2): Proof of the One-Sided Adaptive Lower Bound
(`sections/one-sided-adaptive-2.tex`)

This module completes Section 4 of `arXiv:2410.17958` (`one-sided-adaptive-2.tex:374-845`),
proving **Theorem 10 (`thm:one-sided2`)** on $\mathbb{R}^{2n}$ and **Theorem 1 (`thm:one-sided`,
`intro.tex:56-60`)** on $\mathbb{R}^n$:

* **Decision-tree query sets & events (`one-sided-adaptive-2.tex:383-475`)**:
  `allTreeQueries`, `tildeQueries`, `flapCount`, `eventE1`, and `eventE2`.
* **Lemma 14 (`lem:reject-and-3`, `one-sided-adaptive-2.tex:479-481, 522-552`)**:
  `oneSided_lem_reject_and_E2`.
* **Lemma 17 (`one-sided-adaptive-2.tex:609-717`)**: `events_E11_to_E15_imp_eventE1`.
* **Lemma 15 (`lem:ev1`, `one-sided-adaptive-2.tex:483-488, 719-751`)**:
  finite-$q$ Case-1 witness `counterexample_lem_ev1_q_eq_one` (at fixed $q = 1$) and sharp
  asymptotic bound `oneSided_lem_ev1` for $q(n) \to \infty$, $q(n) \le n^{0.05}$.
* **Lemma 18 (`lem:final-lemma-sim`, `one-sided-adaptive-2.tex:786-842`)**:
  Case-1 witness `counterexample_final_lemma_sim_b_eq_one` (for literal conditioning on $b = 1$ at
  $y = 0$), unconditional two-point crossing bound `final_lemma_sim_two_point`, and conditional
  $b = \mathrm{false}$ bound `final_lemma_sim_b_zero`.
* **Lemma 16 (`lem:ev3`, `one-sided-adaptive-2.tex:491-496, 752-797`)**:
  `oneSided_lem_ev3` proved via a truncated simulated first-hit path eliminating $b = 1$
  conditioning.
* **Theorem 10 (`thm:one-sided2`) & Theorem 1 (`thm:one-sided`)**:
  `oneSided_adaptive_lower_bound_even` and `oneSided_adaptive_lower_bound`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Decision-tree query sets and events $\mathcal{E}_1, \mathcal{E}_2$ -/

/-- All query vectors appearing at internal nodes of a deterministic adaptive decision tree `T`
(`one-sided-adaptive-2.tex:403`). -/
@[expose]
noncomputable def allTreeQueries {m : ℕ} : DetAdaptiveAlg m → Finset (Euc m)
  | .leaf _ => ∅
  | .node x tF tT =>
      let _ : DecidableEq (Euc m) := Classical.decEq (Euc m)
      insert x (allTreeQueries tF ∪ allTreeQueries tT)

theorem queriesSet_subset_allTreeQueries {m : ℕ} (T : DetAdaptiveAlg m) (K : Set (Euc m)) :
    queriesSet T K ⊆ allTreeQueries T := by
  classical
  induction T with
  | leaf _ => simp [queriesSet_leaf, allTreeQueries]
  | node x tF tT ihF ihT =>
      intro z hz
      simp only [mem_queriesSet_node] at hz
      simp only [allTreeQueries, Finset.mem_insert, Finset.mem_union]
      rcases hz with rfl | hz'
      · exact Or.inl rfl
      · right
        cases h : @decide (x ∈ K) (Classical.propDecidable _) <;>
          simp only [h, Bool.cond_false, Bool.cond_true] at hz'
        · exact Or.inl (ihF hz')
        · exact Or.inr (ihT hz')

theorem card_allTreeQueries_lt_two_pow {m : ℕ} :
    ∀ {q : ℕ} (T : DetAdaptiveAlg m), T.depth ≤ q → (allTreeQueries T).card < 2 ^ q
  | q, .leaf _, _ => by simp [allTreeQueries]
  | 0, .node _ _ _, h => by simp at h
  | q + 1, .node x tF tT, h => by
      classical
      simp only [Cslib.DecisionTree.depth_node, Nat.add_le_add_iff_right, max_le_iff] at h
      have hF := card_allTreeQueries_lt_two_pow tF h.1
      have hT := card_allTreeQueries_lt_two_pow tT h.2
      let _ : DecidableEq (Euc m) := Classical.decEq (Euc m)
      have h1 : (insert x (allTreeQueries tF ∪ allTreeQueries tT)).card ≤
          (allTreeQueries tF ∪ allTreeQueries tT).card + 1 := Finset.card_insert_le _ _
      have h2 : (allTreeQueries tF ∪ allTreeQueries tT).card ≤
          (allTreeQueries tF).card + (allTreeQueries tT).card := Finset.card_union_le _ _
      simp only [allTreeQueries, pow_succ]
      omega

theorem card_allTreeQueries_le {m q : ℕ} (T : DetAdaptiveAlg m) (h : T.depth ≤ q) :
    (allTreeQueries T).card ≤ 2 ^ q :=
  (card_allTreeQueries_lt_two_pow T h).le

/-- Control-bounded queried set $\tilde{Q}^q := \{x \in Q^q : \|x_C\| \le \sqrt{n}\}$ along the
execution of `T` on `oneSidedSet r ω` (`one-sided-adaptive-2.tex:408`). -/
@[expose]
noncomputable def tildeQueries {n N : ℕ} (T : DetAdaptiveAlg (2 * n)) (r : ℝ)
    (ω : OneSidedSample n N) : Finset (Euc (2 * n)) :=
  @Finset.filter _ (fun x ↦ ‖projControl ω.1 x‖ ≤ √(n : ℝ)) (Classical.decPred _)
    (queriesSet T (oneSidedSet r ω))

theorem mem_tildeQueries_iff {n N : ℕ} {T : DetAdaptiveAlg (2 * n)} {r : ℝ}
    {ω : OneSidedSample n N} {x : Euc (2 * n)} :
    x ∈ tildeQueries T r ω ↔
      x ∈ queriesSet T (oneSidedSet r ω) ∧ ‖projControl ω.1 x‖ ≤ √(n : ℝ) := by
  classical
  simp [tildeQueries]

/-- Number of flaps $F_i$ ($i \in [N]$) containing a control point $y \in \mathbb{R}^n$. -/
@[expose]
noncomputable def flapCount {n N : ℕ} (r : ℝ) (g : Fin N → Euc n) (y : Euc n) : ℕ :=
  (@Finset.filter _ (fun i : Fin N ↦ y ∈ nazarovFlap r (g i)) (Classical.decPred _)
    Finset.univ).card

theorem mem_nazarovHighDegreeFlaps_iff_flapCount {n N : ℕ} {r : ℝ} {g : Fin N → Euc n}
    {y : Euc n} {k : ℕ} :
    y ∈ nazarovHighDegreeFlaps r g k ↔ k ≤ flapCount r g y := by
  classical
  simp only [mem_nazarovHighDegreeFlaps_iff, mem_nazarovFlapInter_iff, flapCount]
  constructor
  · rintro ⟨S, hSk, hS⟩
    exact hSk.trans (Finset.card_le_card fun i hi ↦ Finset.mem_filter.2 ⟨mem_univ i, hS i hi⟩)
  · intro hk
    exact ⟨Finset.univ.filter fun i ↦ y ∈ nazarovFlap r (g i), hk,
      fun i hi ↦ (Finset.mem_filter.1 hi).2⟩

/-- Event $\mathcal{E}_1(f)$ (`one-sided-adaptive-2.tex:448-462`): every $x \in \tilde{Q}^q$ lies
in at most $q$ flaps, and within each hit flap $F_i$ all points of $\tilde{Q}^q \cap F_i$ have
pairwise Euclidean distance at most $1000 \sqrt{q} n^{1/4}$. -/
@[expose]
def eventE1 {n N : ℕ} (q : ℕ) (r : ℝ) (T : DetAdaptiveAlg (2 * n))
    (ω : OneSidedSample n N) : Prop :=
  (∀ x ∈ tildeQueries T r ω, flapCount r ω.2.1 (projControl ω.1 x) ≤ q) ∧
    ∀ i : Fin N, ∀ x ∈ tildeQueries T r ω, ∀ y ∈ tildeQueries T r ω,
      projControl ω.1 x ∈ nazarovFlap r (ω.2.1 i) →
      projControl ω.1 y ∈ nazarovFlap r (ω.2.1 i) →
      ‖x - y‖ ≤ 1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)

/-- Event $\mathcal{E}_2(f)$ (`one-sided-adaptive-2.tex:464-472`): within every flap $F_i$, all
points $x, y \in \tilde{Q}^q \cap F_i$ share the same action-band indicator
$\mathbf{1}[|\langle v^i, x_A \rangle| > \sqrt{n} / 2]$. -/
@[expose]
def eventE2 {n N : ℕ} (r : ℝ) (T : DetAdaptiveAlg (2 * n)) (ω : OneSidedSample n N) : Prop :=
  ∀ i : Fin N, ∀ x ∈ tildeQueries T r ω, ∀ y ∈ tildeQueries T r ω,
    projControl ω.1 x ∈ nazarovFlap r (ω.2.1 i) →
    projControl ω.1 y ∈ nazarovFlap r (ω.2.1 i) →
    (√(n : ℝ) / 2 < |⟪ω.2.2 i, projAction ω.1 x⟫| ↔
      √(n : ℝ) / 2 < |⟪ω.2.2 i, projAction ω.1 y⟫|)

/-! ### Finite-history measurability of `queriesSet`, `eventE1`, and `eventE2` -/

/-- Set of queries visited along a fixed bit-history `b : Fin q → Bool` of `T`. -/
@[expose]
noncomputable def queriesAtHistory {m : ℕ} :
    ∀ {q : ℕ}, DetAdaptiveAlg m → (Fin q → Bool) → Finset (Euc m)
  | _, .leaf _, _ => ∅
  | 0, .node _ _ _, _ => ∅
  | _ + 1, .node x tF tT, b =>
      @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) x
        (cond (b 0) (queriesAtHistory tT fun i ↦ b i.succ)
          (queriesAtHistory tF fun i ↦ b i.succ))

theorem queriesSet_eq_queriesAtHistory {m : ℕ} :
    ∀ {q : ℕ} (T : DetAdaptiveAlg m) (_ : T.depth ≤ q) (K : Set (Euc m)),
      queriesSet T K = queriesAtHistory T (historyOf q T K)
  | _, .leaf _, _, _ => by simp [queriesSet_leaf, queriesAtHistory]
  | 0, .node _ _ _, h, _ => by simp at h
  | q + 1, .node x tF tT, h, K => by
      classical
      simp only [Cslib.DecisionTree.depth_node, Nat.add_le_add_iff_right, max_le_iff] at h
      rw [historyOf_succ_node]
      by_cases hx : x ∈ K
      · have ih := queriesSet_eq_queriesAtHistory tT h.2 K
        ext z
        simp only [mem_queriesSet_node, queriesAtHistory, hx, decide_true, Bool.cond_true,
          Fin.cons_zero, Fin.cons_succ, Finset.mem_insert, ih]
      · have ih := queriesSet_eq_queriesAtHistory tF h.1 K
        ext z
        simp only [mem_queriesSet_node, queriesAtHistory, hx, decide_false, Bool.cond_false,
          Fin.cons_zero, Fin.cons_succ, Finset.mem_insert, ih]

private theorem measurableSet_graph_mem {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {S : Ω → Set X} (hS : MeasurableSet {p : Ω × X | p.2 ∈ S p.1}) {f : Ω → X}
    (hf : Measurable f) : MeasurableSet {ω : Ω | f ω ∈ S ω} :=
  (Measurable.prodMk (f := fun ω ↦ ω) measurable_id hf) hS

private theorem measurable_decide_of_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → Prop} (hP : MeasurableSet {ω | P ω}) (d : ∀ ω, Decidable (P ω)) :
    Measurable fun ω ↦ @decide (P ω) (d ω) := by
  classical
  intro s _
  have hpre : (fun ω ↦ @decide (P ω) (d ω)) ⁻¹' s =
      (if true ∈ s then {ω | P ω} else ∅) ∪ (if false ∈ s then {ω | P ω}ᶜ else ∅) := by
    ext ω
    rw [Set.mem_preimage]
    cases d ω with
    | isTrue h =>
        dsimp only [decide]
        by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp only [ht, hf, ↓reduceIte]
        · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ trivial⟩
        · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ trivial⟩
        · exact ⟨False.elim, fun hr ↦ hr.elim False.elim fun hc ↦ hc h⟩
        · exact ⟨False.elim, fun hr ↦ hr.elim False.elim False.elim⟩
    | isFalse h =>
        dsimp only [decide]
        by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp only [ht, hf, ↓reduceIte]
        · exact ⟨fun _ ↦ Or.inr h, fun _ ↦ trivial⟩
        · exact ⟨False.elim, fun hr ↦ hr.elim (fun hp ↦ h hp) False.elim⟩
        · exact ⟨fun _ ↦ Or.inr h, fun _ ↦ trivial⟩
        · exact ⟨False.elim, fun hr ↦ hr.elim False.elim False.elim⟩
  rw [hpre]
  have h1 : MeasurableSet (if true ∈ s then {ω | P ω} else ∅) := by
    by_cases ht : true ∈ s <;> simp only [ht, ↓reduceIte]
    · exact hP
    · exact MeasurableSet.empty
  have h2 : MeasurableSet (if false ∈ s then {ω | P ω}ᶜ else ∅) := by
    by_cases hf : false ∈ s <;> simp only [hf, ↓reduceIte]
    · exact hP.compl
    · exact MeasurableSet.empty
  exact h1.union h2

private theorem measurableSet_imp {Ω : Type*} [MeasurableSpace Ω] {P Q : Ω → Prop}
    (hP : MeasurableSet {ω | P ω}) (hQ : MeasurableSet {ω | Q ω}) :
    MeasurableSet {ω | P ω → Q ω} := by
  have heq : {ω | P ω → Q ω} = {ω | P ω}ᶜ ∪ {ω | Q ω} := Set.ext fun _ ↦ imp_iff_not_or
  rw [heq]
  exact hP.compl.union hQ

private theorem measurableSet_iff_of_measurableSet {Ω : Type*} [MeasurableSpace Ω] {P Q : Ω → Prop}
    (hP : MeasurableSet {ω | P ω}) (hQ : MeasurableSet {ω | Q ω}) :
    MeasurableSet {ω | P ω ↔ Q ω} := by
  have heq : {ω | P ω ↔ Q ω} = {ω | P ω → Q ω} ∩ {ω | Q ω → P ω} := Set.ext fun _ ↦ iff_def
  rw [heq]
  exact (measurableSet_imp hP hQ).inter (measurableSet_imp hQ hP)

private theorem measurableSet_forall_finset {Ω α : Type*} [MeasurableSpace Ω] (s : Finset α)
    {P : α → Ω → Prop} (hP : ∀ a ∈ s, MeasurableSet {ω | P a ω}) :
    MeasurableSet {ω | ∀ a ∈ s, P a ω} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have heq : {ω : Ω | ∀ a ∈ (∅ : Finset α), P a ω} = Set.univ := by ext ω; simp
      rw [heq]; exact MeasurableSet.univ
  | @insert a s _ ih =>
      have heq : {ω : Ω | ∀ b ∈ insert a s, P b ω} =
          {ω | P a ω} ∩ {ω | ∀ b ∈ s, P b ω} := by
        ext ω; simp [Finset.mem_insert, forall_eq_or_imp]
      rw [heq]
      exact (hP a (Finset.mem_insert_self a s)).inter
        (ih fun b hb ↦ hP b (Finset.mem_insert_of_mem hb))

private theorem measurableSet_forall_fintype {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : ι → Ω → Prop} (hP : ∀ i : ι, MeasurableSet {ω | P i ω}) :
    MeasurableSet {ω | ∀ i : ι, P i ω} := by
  have heq : {ω | ∀ i : ι, P i ω} = ⋂ i : ι, {ω | P i ω} := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.iInter hP

private theorem measurableSet_of_fintype_index {Ω β : Type*} [MeasurableSpace Ω] [Countable β]
    {h : Ω → β} (hh : ∀ b : β, MeasurableSet {ω | h ω = b})
    {P : β → Ω → Prop} (hP : ∀ b : β, MeasurableSet {ω | P b ω}) :
    MeasurableSet {ω | P (h ω) ω} := by
  have heq : {ω | P (h ω) ω} = ⋃ b : β, ({ω | h ω = b} ∩ {ω | P b ω}) := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hp ↦ ⟨h ω, rfl, hp⟩, fun ⟨b, hb, hp⟩ ↦ hb ▸ hp⟩
  rw [heq]
  exact MeasurableSet.iUnion fun b ↦ (hh b).inter (hP b)

theorem measurable_historyOf_oneSidedSet {n N : ℕ} (q : ℕ) (r : ℝ)
    (T : DetAdaptiveAlg (2 * n)) :
    Measurable fun ω : OneSidedSample n N ↦ historyOf q T (oneSidedSet r ω) := by
  have hpref : ∀ k : ℕ, Measurable fun ω : OneSidedSample n N ↦
      prefixHistory T (oneSidedSet r ω) k := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
        have hq : Measurable fun ω : OneSidedSample n N ↦
            queryAtHistory T (prefixHistory T (oneSidedSet r ω) k) :=
          (measurable_of_countable (f := fun b : Fin k → Bool ↦ queryAtHistory T b)).comp ih
        have hset : MeasurableSet {ω : OneSidedSample n N |
            queryAtHistory T (prefixHistory T (oneSidedSet r ω) k) ∈ oneSidedSet r ω} :=
          measurableSet_graph_mem (measurableSet_uncurry_oneSidedSet n N r) hq
        have hmem : Measurable fun ω : OneSidedSample n N ↦
            @decide (queryAtHistory T (prefixHistory T (oneSidedSet r ω) k) ∈ oneSidedSet r ω)
              (Classical.propDecidable _) :=
          measurable_decide_of_measurableSet hset _
        exact Measurable.of_eval fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp_rw [prefixHistory_succ, Fin.snoc_last]
            exact hmem
          · simp_rw [prefixHistory_succ, Fin.snoc_castSucc]
            exact (measurable_pi_apply j).comp ih
  simpa only [historyOf_eq_prefixHistory] using hpref q

theorem measurableSet_evalSet_oneSidedSet {n N : ℕ} {q : ℕ} (r : ℝ) {T : DetAdaptiveAlg (2 * n)}
    (hT : T.depth ≤ q) (val : Bool) :
    MeasurableSet {ω : OneSidedSample n N | evalSet T (oneSidedSet r ω) = val} := by
  have heq : {ω : OneSidedSample n N | evalSet T (oneSidedSet r ω) = val} =
      (fun ω ↦ outAtHistory T (historyOf q T (oneSidedSet r ω))) ⁻¹' {val} := by
    ext ω; simp [evalSet_eq_outAtHistory T hT]
  rw [heq]
  exact ((measurable_of_countable (f := outAtHistory T)).comp
    (measurable_historyOf_oneSidedSet q r T)) (measurableSet_singleton val)

private theorem measurable_projControl_sample {n N : ℕ} (x : Euc (2 * n)) :
    Measurable fun ω : OneSidedSample n N ↦ projControl ω.1 x :=
  (continuous_projControl_uncurry n).measurable.comp (measurable_fst.prodMk measurable_const)

private theorem measurable_projAction_sample {n N : ℕ} (x : Euc (2 * n)) :
    Measurable fun ω : OneSidedSample n N ↦ projAction ω.1 x :=
  (continuous_projAction_uncurry n).measurable.comp (measurable_fst.prodMk measurable_const)

private theorem measurableSet_norm_projControl_le {n N : ℕ} (x : Euc (2 * n)) :
    MeasurableSet {ω : OneSidedSample n N | ‖projControl ω.1 x‖ ≤ √(n : ℝ)} :=
  measurableSet_le (measurable_norm.comp (measurable_projControl_sample x)) measurable_const

private theorem measurableSet_projControl_mem_flap {n N : ℕ} (r : ℝ) (x : Euc (2 * n))
    (i : Fin N) :
    MeasurableSet {ω : OneSidedSample n N | projControl ω.1 x ∈ nazarovFlap r (ω.2.1 i)} := by
  have heq : {ω : OneSidedSample n N | projControl ω.1 x ∈ nazarovFlap r (ω.2.1 i)} =
      {ω | ‖projControl ω.1 x‖ ≤ √(n : ℝ)} \ {ω | ⟪projControl ω.1 x, ω.2.1 i⟫ ≤ r} := by
    ext ω
    change (projControl ω.1 x ∈ closedBall (0 : Euc n) √(n : ℝ) ∧
        ¬ (⟪projControl ω.1 x, ω.2.1 i⟫ ≤ r)) ↔ _
    rw [mem_closedBall_zero_iff]
    rfl
  rw [heq]
  exact (measurableSet_norm_projControl_le x).diff
    (measurableSet_le
      ((@continuous_inner ℝ (Euc n) _ _ _).measurable.comp
        ((measurable_projControl_sample x).prodMk
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))))
      measurable_const)

private theorem measurable_flapCount_projControl {n N : ℕ} (r : ℝ) (x : Euc (2 * n)) :
    Measurable fun ω : OneSidedSample n N ↦ flapCount r ω.2.1 (projControl ω.1 x) := by
  classical
  simp only [flapCount, Finset.card_filter]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hind : ∀ (P : OneSidedSample n N → Prop) (d : ∀ ω, Decidable (P ω)),
      (fun ω ↦ @ite ℕ (P ω) (d ω) 1 0) = {ω | P ω}.indicator (fun _ ↦ 1) := fun P d ↦
    funext fun ω ↦ by
      cases d ω with
      | isTrue h => change 1 = _; rw [Set.indicator_of_mem h]
      | isFalse h => change 0 = _; rw [Set.indicator_of_notMem h]
  rw [hind]
  exact measurable_const.indicator (measurableSet_projControl_mem_flap r x i)

private theorem measurableSet_action_gt {n N : ℕ} (x : Euc (2 * n)) (i : Fin N) :
    MeasurableSet {ω : OneSidedSample n N |
      √(n : ℝ) / 2 < |⟪ω.2.2 i, projAction ω.1 x⟫|} :=
  measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      ((@continuous_inner ℝ (Euc n) _ _ _).measurable.comp
        (((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_projAction_sample x))))

private def eventE1At {n N q : ℕ} (r : ℝ) (T : DetAdaptiveAlg (2 * n))
    (b : Fin q → Bool) (ω : OneSidedSample n N) : Prop :=
  (∀ x ∈ queriesAtHistory T b, ‖projControl ω.1 x‖ ≤ √(n : ℝ) →
      flapCount r ω.2.1 (projControl ω.1 x) ≤ q) ∧
    ∀ i : Fin N, ∀ x ∈ queriesAtHistory T b, ∀ y ∈ queriesAtHistory T b,
      ‖projControl ω.1 x‖ ≤ √(n : ℝ) → ‖projControl ω.1 y‖ ≤ √(n : ℝ) →
      projControl ω.1 x ∈ nazarovFlap r (ω.2.1 i) →
      projControl ω.1 y ∈ nazarovFlap r (ω.2.1 i) →
      ‖x - y‖ ≤ 1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)

private theorem measurableSet_eventE1At {n N q : ℕ} (r : ℝ) (T : DetAdaptiveAlg (2 * n))
    (b : Fin q → Bool) :
    MeasurableSet {ω : OneSidedSample n N | eventE1At r T b ω} := by
  have h1 : MeasurableSet {ω : OneSidedSample n N |
      ∀ x ∈ queriesAtHistory T b, ‖projControl ω.1 x‖ ≤ √(n : ℝ) →
        flapCount r ω.2.1 (projControl ω.1 x) ≤ q} :=
    measurableSet_forall_finset (queriesAtHistory T b) fun x _ ↦
      measurableSet_imp (measurableSet_norm_projControl_le x)
        (measurableSet_le (g := fun _ ↦ q)
          (measurable_flapCount_projControl r x) measurable_const)
  have h2 : MeasurableSet {ω : OneSidedSample n N |
      ∀ i : Fin N, ∀ x ∈ queriesAtHistory T b, ∀ y ∈ queriesAtHistory T b,
        ‖projControl ω.1 x‖ ≤ √(n : ℝ) → ‖projControl ω.1 y‖ ≤ √(n : ℝ) →
        projControl ω.1 x ∈ nazarovFlap r (ω.2.1 i) →
        projControl ω.1 y ∈ nazarovFlap r (ω.2.1 i) →
        ‖x - y‖ ≤ 1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)} :=
    measurableSet_forall_fintype fun i ↦
      measurableSet_forall_finset (queriesAtHistory T b) fun x _ ↦
      measurableSet_forall_finset (queriesAtHistory T b) fun y _ ↦
        measurableSet_imp (measurableSet_norm_projControl_le x)
          (measurableSet_imp (measurableSet_norm_projControl_le y)
            (measurableSet_imp (measurableSet_projControl_mem_flap r x i)
              (measurableSet_imp (measurableSet_projControl_mem_flap r y i)
                (MeasurableSet.const _))))
  exact h1.inter h2

private theorem eventE1_iff_eventE1At {n N q : ℕ} {r : ℝ} {T : DetAdaptiveAlg (2 * n)}
    (hT : T.depth ≤ q) (ω : OneSidedSample n N) :
    eventE1 q r T ω ↔ eventE1At r T (historyOf q T (oneSidedSet r ω)) ω := by
  have hmem : ∀ z : Euc (2 * n),
      z ∈ tildeQueries T r ω ↔
        z ∈ queriesAtHistory T (historyOf q T (oneSidedSet r ω)) ∧
          ‖projControl ω.1 z‖ ≤ √(n : ℝ) := fun z ↦ by
    rw [mem_tildeQueries_iff, queriesSet_eq_queriesAtHistory T hT (oneSidedSet r ω)]
  exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨fun x hx hxC ↦ h1 x ((hmem x).2 ⟨hx, hxC⟩),
        fun i x hx y hy hxC hyC hxi hyi ↦
          h2 i x ((hmem x).2 ⟨hx, hxC⟩) y ((hmem y).2 ⟨hy, hyC⟩) hxi hyi⟩,
    fun ⟨h1, h2⟩ ↦
      ⟨fun x hx ↦ h1 x ((hmem x).1 hx).1 ((hmem x).1 hx).2,
        fun i x hx y hy hxi hyi ↦
          h2 i x ((hmem x).1 hx).1 y ((hmem y).1 hy).1
            ((hmem x).1 hx).2 ((hmem y).1 hy).2 hxi hyi⟩⟩

theorem measurableSet_eventE1 {n N q : ℕ} (r : ℝ) {T : DetAdaptiveAlg (2 * n)}
    (hT : T.depth ≤ q) :
    MeasurableSet {ω : OneSidedSample n N | eventE1 q r T ω} := by
  have heq : {ω : OneSidedSample n N | eventE1 q r T ω} =
      {ω | eventE1At r T (historyOf q T (oneSidedSet r ω)) ω} :=
    Set.ext fun ω ↦ eventE1_iff_eventE1At hT ω
  rw [heq]
  exact measurableSet_of_fintype_index
    (h := fun ω ↦ historyOf q T (oneSidedSet r ω)) (P := eventE1At r T)
    (fun b ↦ (measurable_historyOf_oneSidedSet q r T) (measurableSet_singleton b))
    (measurableSet_eventE1At r T)

private def eventE2At {n N q : ℕ} (r : ℝ) (T : DetAdaptiveAlg (2 * n))
    (b : Fin q → Bool) (ω : OneSidedSample n N) : Prop :=
  ∀ i : Fin N, ∀ x ∈ queriesAtHistory T b, ∀ y ∈ queriesAtHistory T b,
    ‖projControl ω.1 x‖ ≤ √(n : ℝ) → ‖projControl ω.1 y‖ ≤ √(n : ℝ) →
    projControl ω.1 x ∈ nazarovFlap r (ω.2.1 i) →
    projControl ω.1 y ∈ nazarovFlap r (ω.2.1 i) →
    (√(n : ℝ) / 2 < |⟪ω.2.2 i, projAction ω.1 x⟫| ↔
      √(n : ℝ) / 2 < |⟪ω.2.2 i, projAction ω.1 y⟫|)

private theorem measurableSet_eventE2At {n N q : ℕ} (r : ℝ) (T : DetAdaptiveAlg (2 * n))
    (b : Fin q → Bool) :
    MeasurableSet {ω : OneSidedSample n N | eventE2At r T b ω} := by
  refine measurableSet_forall_fintype fun i ↦
    measurableSet_forall_finset (queriesAtHistory T b) fun x _ ↦
    measurableSet_forall_finset (queriesAtHistory T b) fun y _ ↦ ?_
  exact measurableSet_imp (measurableSet_norm_projControl_le x)
    (measurableSet_imp (measurableSet_norm_projControl_le y)
      (measurableSet_imp (measurableSet_projControl_mem_flap r x i)
        (measurableSet_imp (measurableSet_projControl_mem_flap r y i)
          (measurableSet_iff_of_measurableSet (measurableSet_action_gt x i)
            (measurableSet_action_gt y i)))))

private theorem eventE2_iff_eventE2At {n N q : ℕ} {r : ℝ} {T : DetAdaptiveAlg (2 * n)}
    (hT : T.depth ≤ q) (ω : OneSidedSample n N) :
    eventE2 r T ω ↔ eventE2At r T (historyOf q T (oneSidedSet r ω)) ω := by
  have hmem : ∀ z : Euc (2 * n),
      z ∈ tildeQueries T r ω ↔
        z ∈ queriesAtHistory T (historyOf q T (oneSidedSet r ω)) ∧
          ‖projControl ω.1 z‖ ≤ √(n : ℝ) := fun z ↦ by
    rw [mem_tildeQueries_iff, queriesSet_eq_queriesAtHistory T hT (oneSidedSet r ω)]
  exact ⟨fun h i x hx y hy hxC hyC hxi hyi ↦
      h i x ((hmem x).2 ⟨hx, hxC⟩) y ((hmem y).2 ⟨hy, hyC⟩) hxi hyi,
    fun h i x hx y hy hxi hyi ↦
      h i x ((hmem x).1 hx).1 y ((hmem y).1 hy).1
        ((hmem x).1 hx).2 ((hmem y).1 hy).2 hxi hyi⟩

theorem measurableSet_eventE2 {n N q : ℕ} (r : ℝ) {T : DetAdaptiveAlg (2 * n)}
    (hT : T.depth ≤ q) :
    MeasurableSet {ω : OneSidedSample n N | eventE2 r T ω} := by
  have heq : {ω : OneSidedSample n N | eventE2 r T ω} =
      {ω | eventE2At r T (historyOf q T (oneSidedSet r ω)) ω} :=
    Set.ext fun ω ↦ eventE2_iff_eventE2At hT ω
  rw [heq]
  exact measurableSet_of_fintype_index
    (h := fun ω ↦ historyOf q T (oneSidedSet r ω)) (P := eventE2At r T)
    (fun b ↦ (measurable_historyOf_oneSidedSet q r T) (measurableSet_singleton b))
    (measurableSet_eventE2At r T)

/-! ### Lemma 14 (`lem:reject-and-3`, `one-sided-adaptive-2.tex:479-481, 522-552`) -/

/-- **Lemma 14 (`lem:reject-and-3`, `one-sided-adaptive-2.tex:479-481`)**:
if `T` is a deterministic one-sided convexity tester (`IsDetOneSided T`) and `T` rejects
`oneSidedSet r ω`, then `¬ eventE2 r T ω` occurred. -/
theorem oneSided_lem_reject_and_E2 {n N : ℕ} {r : ℝ} {T : DetAdaptiveAlg (2 * n)}
    (h1s : IsDetOneSided T) {ω : OneSidedSample n N}
    (hrej : evalSet T (oneSidedSet r ω) = false) :
    ¬ eventE2 r T ω := by
  classical
  intro hE2
  let Q := queriesSet T (oneSidedSet r ω)
  let Q₁ := Q.filter (· ∈ oneSidedSet r ω)
  let L : Set (Euc (2 * n)) := convexHull ℝ (Q₁ : Set (Euc (2 * n)))
  -- If `Q` agreed with `L` everywhere, `evalSet T (oneSidedSet r ω) = evalSet T L = true`
  have hex_viol : ∃ y ∈ Q, y ∉ oneSidedSet r ω ∧ y ∈ L := by
    by_contra hno
    push Not at hno
    have hagree : ∀ z ∈ Q, (z ∈ L ↔ z ∈ oneSidedSet r ω) := fun z hz ↦ by
      by_cases hzS : z ∈ oneSidedSet r ω
      · exact ⟨fun _ ↦ hzS, fun _ ↦ subset_convexHull ℝ _ (Finset.mem_filter.2 ⟨hz, hzS⟩)⟩
      · exact ⟨fun hzL ↦ False.elim (hno z hz hzS hzL), fun h ↦ False.elim (hzS h)⟩
    have heq := evalSet_eq_of_agree T hagree
    rw [h1s L (convex_convexHull ℝ _), hrej] at heq
    exact Bool.noConfusion heq
  obtain ⟨y, hyQ, hy_not, hyL⟩ := hex_viol
  -- Every `x ∈ Q₁` lies in the convex ball `{‖z‖ ≤ √(2n)}` and cylinder `{‖z_C‖ ≤ √n}`
  have hconv_ball : Convex ℝ {z : Euc (2 * n) | ‖z‖ ≤ √(2 * (n : ℝ))} := by
    convert convex_closedBall (0 : Euc (2 * n)) √(2 * (n : ℝ)) using 1
    ext z; simp
  have hconv_cyl : Convex ℝ {z : Euc (2 * n) | ‖projControl ω.1 z‖ ≤ √(n : ℝ)} := by
    have hpre : {z : Euc (2 * n) | ‖projControl ω.1 z‖ ≤ √(n : ℝ)} =
        projControl ω.1 ⁻¹' closedBall 0 √(n : ℝ) := by ext z; simp
    rw [hpre]
    exact (convex_closedBall 0 √(n : ℝ)).linear_preimage (projControl ω.1)
  have hy_ball : ‖y‖ ≤ √(2 * (n : ℝ)) :=
    convexHull_min (fun x hx ↦ (Finset.mem_filter.1 hx).2.1) hconv_ball hyL
  have hy_cyl : ‖projControl ω.1 y‖ ≤ √(n : ℝ) :=
    convexHull_min (fun x hx ↦ (Finset.mem_filter.1 hx).2.2.1) hconv_cyl hyL
  -- Since `y ∉ oneSidedSet r ω` while `‖y‖ ≤ √(2n)` and `‖y_C‖ ≤ √n`, some flap `F_i` fails on `y`
  have hy_fail : ∃ i : Fin N, projControl ω.1 y ∈ nazarovFlap r (ω.2.1 i) ∧
      ¬ (√(n : ℝ) / 2 < |⟪ω.2.2 i, projAction ω.1 y⟫|) := by
    by_contra hall
    push Not at hall
    exact hy_not ⟨hy_ball, hy_cyl, hall⟩
  obtain ⟨i, hy_flap, hy_act⟩ := hy_fail
  -- `⟨y_C, g i⟩ > r`, so `Q₁` cannot lie entirely in the closed halfspace `{⟨z_C, g i⟩ ≤ r}`
  have hex_x : ∃ x ∈ Q₁, r < ⟪projControl ω.1 x, ω.2.1 i⟫ := by
    by_contra hle_all
    push Not at hle_all
    let H : Set (Euc (2 * n)) := {z | ⟪projControl ω.1 z, ω.2.1 i⟫ ≤ r}
    have hconv_H : Convex ℝ H := by
      let f : Euc (2 * n) →ₗ[ℝ] ℝ :=
        { toFun := fun z ↦ ⟪projControl ω.1 z, ω.2.1 i⟫
          map_add' := fun a b ↦ by simp [inner_add_left]
          map_smul' := fun c a ↦ by simp [real_inner_smul_left] }
      exact convex_halfSpace_le f.isLinear r
    have hyH : y ∈ H := convexHull_min (fun x hx ↦ hle_all x hx) hconv_H hyL
    exact hy_flap.2 hyH
  obtain ⟨x, hxQ₁, hx_gt⟩ := hex_x
  obtain ⟨hxQ, hxS⟩ := Finset.mem_filter.1 hxQ₁
  have hx_flap : projControl ω.1 x ∈ nazarovFlap r (ω.2.1 i) :=
    ⟨by simpa using hxS.2.1, not_le.2 hx_gt⟩
  have hx_act : √(n : ℝ) / 2 < |⟪ω.2.2 i, projAction ω.1 x⟫| := hxS.2.2 i hx_flap
  have hsame := hE2 i x (mem_tildeQueries_iff.2 ⟨hxQ, hxS.2.1⟩)
    y (mem_tildeQueries_iff.2 ⟨hyQ, hy_cyl⟩) hx_flap hy_flap
  exact hy_act (hsame.1 hx_act)

/-! ### Sub-events $\mathcal{E}_{1,1}$–$\mathcal{E}_{1,5}$ and Lemma 17
(`one-sided-adaptive-2.tex:563-717`) -/

/-- Canonical unit component of $z_C$ orthogonal to $x_C$
(`0` when $z_C \in \mathbb{R} \cdot x_C$). -/
@[expose]
noncomputable def orthUnitPart {n : ℕ} (xC zC : Euc n) : Euc n :=
  let w := zC - (⟪xC, zC⟫ / ‖xC‖ ^ 2) • xC
  ‖w‖⁻¹ • w

theorem orthUnitPart_eq {n : ℕ} (xC zC : Euc n) :
    orthUnitPart xC zC =
      ‖zC - (⟪xC, zC⟫ / ‖xC‖ ^ 2) • xC‖⁻¹ • (zC - (⟪xC, zC⟫ / ‖xC‖ ^ 2) • xC) :=
  rfl

theorem orthUnitPart_decomp {n : ℕ} {xC : Euc n} (hx : xC ≠ 0) (zC : Euc n) :
    let a := ⟪xC, zC⟫ / ‖xC‖ ^ 2 - 1
    let w := zC - (1 + a) • xC
    (w = 0 ∧ zC = (1 + a) • xC) ∨
      (0 < ‖w‖ ∧ ‖orthUnitPart xC zC‖ = 1 ∧ ⟪xC, orthUnitPart xC zC⟫ = 0 ∧
        zC = (1 + a) • xC + ‖w‖ • orthUnitPart xC zC) := by
  intro a w
  have ha1 : 1 + a = ⟪xC, zC⟫ / ‖xC‖ ^ 2 := by dsimp [a]; ring
  rcases eq_or_ne w 0 with hw0 | hw_ne
  · left
    exact ⟨hw0, sub_eq_zero.1 hw0⟩
  · right
    have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
    have hnx : ‖xC‖ ^ 2 ≠ 0 := sq_pos_iff.2 (norm_ne_zero_iff.2 hx) |>.ne'
    have horth_w : ⟪xC, w⟫ = 0 := by
      dsimp [w]
      rw [ha1, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hnx, sub_self]
    have hy_eq : orthUnitPart xC zC = ‖w‖⁻¹ • w := by dsimp [orthUnitPart, w]; rw [ha1]
    refine ⟨hnw, ?_, ?_, ?_⟩
    · rw [hy_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnw.ne']
    · rw [hy_eq, real_inner_smul_right, horth_w, mul_zero]
    · rw [hy_eq, smul_smul, mul_inv_cancel₀ hnw.ne', one_smul]
      dsimp [w]; abel

/-- $\mathcal{E}_{1,1}$ (`one-sided-adaptive-2.tex:567-568`). -/
@[expose]
def eventE11 {n N : ℕ} (q : ℕ) (r : ℝ) (T : DetAdaptiveAlg (2 * n))
    (ω : OneSidedSample n N) : Prop :=
  ∀ x ∈ allTreeQueries T, ‖projControl ω.1 x‖ ≤ √(n : ℝ) →
    projControl ω.1 x ∉ nazarovHighDegreeFlaps r ω.2.1 q

theorem eventE11_iff {n N : ℕ} {q : ℕ} {r : ℝ} {T : DetAdaptiveAlg (2 * n)}
    {ω : OneSidedSample n N} :
    eventE11 q r T ω ↔
      ∀ x ∈ allTreeQueries T, ‖projControl ω.1 x‖ ≤ √(n : ℝ) →
        projControl ω.1 x ∉ nazarovHighDegreeFlaps r ω.2.1 q :=
  Iff.rfl

/-- $\mathcal{E}_{1,2}$ (`one-sided-adaptive-2.tex:575-579`). -/
@[expose]
def eventE12 {n N : ℕ} (q : ℕ) (r : ℝ) (T : DetAdaptiveAlg (2 * n))
    (ω : OneSidedSample n N) : Prop :=
  ∀ x ∈ allTreeQueries T, ‖projControl ω.1 x‖ < √(n : ℝ) - 100 * (q : ℝ) →
    ∀ i : Fin N, projControl ω.1 x ∉ nazarovFlap r (ω.2.1 i)

theorem eventE12_iff {n N : ℕ} {q : ℕ} {r : ℝ} {T : DetAdaptiveAlg (2 * n)}
    {ω : OneSidedSample n N} :
    eventE12 q r T ω ↔
      ∀ x ∈ allTreeQueries T, ‖projControl ω.1 x‖ < √(n : ℝ) - 100 * (q : ℝ) →
        ∀ i : Fin N, projControl ω.1 x ∉ nazarovFlap r (ω.2.1 i) :=
  Iff.rfl

/-- $\mathcal{E}_{1,3}$ (`one-sided-adaptive-2.tex:580-581`). -/
@[expose]
def eventE13 {n N : ℕ} (q : ℕ) (r : ℝ) (T : DetAdaptiveAlg (2 * n))
    (ω : OneSidedSample n N) : Prop :=
  ∀ x ∈ allTreeQueries T, ‖projControl ω.1 x‖ ≤ √(n : ℝ) →
    ∀ i : Fin N, ⟪ω.2.1 i, projControl ω.1 x⟫ < r + 100 * (q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)

theorem eventE13_iff {n N : ℕ} {q : ℕ} {r : ℝ} {T : DetAdaptiveAlg (2 * n)}
    {ω : OneSidedSample n N} :
    eventE13 q r T ω ↔
      ∀ x ∈ allTreeQueries T, ‖projControl ω.1 x‖ ≤ √(n : ℝ) →
        ∀ i : Fin N, ⟪ω.2.1 i, projControl ω.1 x⟫ < r + 100 * (q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
  Iff.rfl

/-- $\mathcal{E}_{1,4}$ (`one-sided-adaptive-2.tex:582-584`). -/
@[expose]
def eventE14 {n N : ℕ} (q : ℕ) (r : ℝ) (T : DetAdaptiveAlg (2 * n))
    (ω : OneSidedSample n N) : Prop :=
  ∀ i : Fin N, ∀ x ∈ allTreeQueries T, ∀ z ∈ allTreeQueries T,
    ‖projControl ω.1 x‖ ≤ √(n : ℝ) → ‖projControl ω.1 z‖ ≤ √(n : ℝ) →
    projControl ω.1 x ≠ 0 → orthUnitPart (projControl ω.1 x) (projControl ω.1 z) ≠ 0 →
    projControl ω.1 x ∈ nazarovFlap r (ω.2.1 i) →
    |⟪orthUnitPart (projControl ω.1 x) (projControl ω.1 z), ω.2.1 i⟫| < 100 * √(q : ℝ)

theorem eventE14_iff {n N : ℕ} {q : ℕ} {r : ℝ} {T : DetAdaptiveAlg (2 * n)}
    {ω : OneSidedSample n N} :
    eventE14 q r T ω ↔
      ∀ i : Fin N, ∀ x ∈ allTreeQueries T, ∀ z ∈ allTreeQueries T,
        ‖projControl ω.1 x‖ ≤ √(n : ℝ) → ‖projControl ω.1 z‖ ≤ √(n : ℝ) →
        projControl ω.1 x ≠ 0 → orthUnitPart (projControl ω.1 x) (projControl ω.1 z) ≠ 0 →
        projControl ω.1 x ∈ nazarovFlap r (ω.2.1 i) →
        |⟪orthUnitPart (projControl ω.1 x) (projControl ω.1 z), ω.2.1 i⟫| < 100 * √(q : ℝ) :=
  Iff.rfl

/-- $\mathcal{E}_{1,5}$ (`one-sided-adaptive-2.tex:585`). -/
@[expose]
def eventE15 {n N : ℕ} (T : DetAdaptiveAlg (2 * n)) (ω : OneSidedSample n N) : Prop :=
  ∀ x ∈ allTreeQueries T, ∀ y ∈ allTreeQueries T,
    ‖x - y‖ ≤ 2 * ‖projControl ω.1 (x - y)‖

theorem eventE15_iff {n N : ℕ} {T : DetAdaptiveAlg (2 * n)} {ω : OneSidedSample n N} :
    eventE15 T ω ↔
      ∀ x ∈ allTreeQueries T, ∀ y ∈ allTreeQueries T,
        ‖x - y‖ ≤ 2 * ‖projControl ω.1 (x - y)‖ :=
  Iff.rfl

private theorem noncollinear_diff_sq_bound {n q : ℕ} (hq1 : 1 ≤ q)
    (hq_sub : 480000 * (q : ℝ) ≤ √(n : ℝ)) {r a b gx gz gy nx_sq nz_sq diff_sq : ℝ}
    (hr_pos : 0 < r) (hr_ge_prod : (n : ℝ) ^ (1 / 4 : ℝ) * √(n : ℝ) ≤ r)
    (hsn_eq : √(n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))
    (hb_pos : 0 < b) (hz_sq : nz_sq = (1 + a) ^ 2 * nx_sq + b ^ 2)
    (hdiff_sq : diff_sq = a ^ 2 * nx_sq + b ^ 2) (hzC_sq_le : nz_sq ≤ (n : ℝ))
    (hxC_sq_lb : (n : ℝ) - 200 * (q : ℝ) * √(n : ℝ) ≤ nx_sq)
    (hgi_x_gt : r < gx) (hgi_x_ub : gx < r + 100 * (q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))
    (hgi_z_gt : r < gz) (hgi_y_ub : |gy| < 100 * √(q : ℝ))
    (hz_inner : gz = gx + a * gx + b * gy) :
    diff_sq ≤ 250000 * (q : ℝ) * √(n : ℝ) := by
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.2 hq1
  have hsq_pos : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq_pos
  have hsn_pos : 0 < √(n : ℝ) := by linarith only [hq_pos, hq_sub]
  have hn_pos : 0 < (n : ℝ) := by
    by_contra hle; push Not at hle
    have : √(n : ℝ) = 0 := Real.sqrt_eq_zero_of_nonpos hle
    linarith only [hsn_pos, this]
  have hn_sub_nonneg : 0 ≤ (n : ℝ) - 200 * (q : ℝ) * √(n : ℝ) := by
    have hsn2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hm : 200 * (q : ℝ) * √(n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hq_pos, hq_sub]) hsn_pos.le
    linarith only [hsn2, hm]
  have ha_lb : -120000 * (q : ℝ) / √(n : ℝ) ≤ a := by
    rcases le_or_gt (-200 * (q : ℝ) / √(n : ℝ)) a with ha_case1 | ha_case2
    · refine le_trans ?_ ha_case1
      rw [div_le_div_iff_of_pos_right hsn_pos]; linarith only [hq_pos]
    · have ha_neg : a < 0 :=
        lt_of_lt_of_le ha_case2
          (div_nonpos_of_nonpos_of_nonneg (by linarith only [hq_pos]) hsn_pos.le)
      have ha_pos : 0 < -a := neg_pos.2 ha_neg
      have ha_mul_ub : a * gx ≤ a * r := mul_le_mul_of_nonpos_left hgi_x_gt.le ha_neg.le
      have hb_mul_ub : b * gy ≤ b * (100 * √(q : ℝ)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hgi_y_ub.le) hb_pos.le
      have hineq1 : -a * r - 100 * (q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤
          b * (100 * √(q : ℝ)) := by
        linarith only [hgi_z_gt, hz_inner, hgi_x_ub, ha_mul_ub, hb_mul_ub]
      have h1_lt : 200 * (q : ℝ) / √(n : ℝ) < -a := by
        have hrew : -200 * (q : ℝ) / √(n : ℝ) = -(200 * (q : ℝ) / √(n : ℝ)) := by ring
        rw [hrew] at ha_case2
        linarith only [ha_case2]
      have har_half : 100 * (q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (-a * r) / 2 := by
        calc 100 * (q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
            = ((200 * (q : ℝ) / √(n : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) * √(n : ℝ))) / 2 := by
              field_simp; ring
          _ ≤ ((-a) * r) / 2 := by
              have hmul := mul_le_mul h1_lt.le hr_ge_prod (by positivity) ha_pos.le
              linarith only [hmul]
      have hb_lb : (-a * r) / (200 * √(q : ℝ)) ≤ b := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hineq1, har_half]
      have hb_sq_lb : a ^ 2 * r ^ 2 / (40000 * (q : ℝ)) ≤ b ^ 2 := by
        have hhb_nn : 0 ≤ (-a * r) / (200 * √(q : ℝ)) :=
          div_nonneg (mul_nonneg ha_pos.le hr_pos.le) (by positivity)
        have hsq := mul_self_le_mul_self hhb_nn hb_lb
        calc a ^ 2 * r ^ 2 / (40000 * (q : ℝ))
            = ((-a * r) / (200 * √(q : ℝ))) ^ 2 := by
              rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring
          _ ≤ b ^ 2 := by simpa only [sq] using hsq
      have hcomb : (1 + 2 * a) * ((n : ℝ) - 200 * (q : ℝ) * √(n : ℝ)) +
          a ^ 2 * r ^ 2 / (40000 * (q : ℝ)) ≤ (n : ℝ) := by
        have hsq_ge : 1 + 2 * a ≤ (1 + a) ^ 2 := by linarith [sq_nonneg a]
        have h1 := mul_le_mul_of_nonneg_right hsq_ge hn_sub_nonneg
        have h2 := mul_le_mul_of_nonneg_left hxC_sq_lb (sq_nonneg (1 + a))
        linarith only [h1, h2, hb_sq_lb, hz_sq, hzC_sq_le]
      have h1 : (-a) ^ 2 * (r ^ 2 / (40000 * (q : ℝ))) ≤
          200 * (q : ℝ) * √(n : ℝ) + (-a) * (2 * ((n : ℝ) - 200 * (q : ℝ) * √(n : ℝ))) := by
        have heq_a : a ^ 2 * r ^ 2 / (40000 * (q : ℝ)) =
            (-a) ^ 2 * (r ^ 2 / (40000 * (q : ℝ))) := by ring
        linarith only [hcomb, heq_a]
      have h200_div : 200 * (q : ℝ) * √(n : ℝ) ≤ (-a) * (n : ℝ) := by
        have h2 : 200 * (q : ℝ) < (-a) * √(n : ℝ) := (div_lt_iff₀ hsn_pos).1 h1_lt
        calc 200 * (q : ℝ) * √(n : ℝ)
            ≤ ((-a) * √(n : ℝ)) * √(n : ℝ) := mul_le_mul_of_nonneg_right h2.le hsn_pos.le
          _ = (-a) * (√(n : ℝ) * √(n : ℝ)) := mul_assoc _ _ _
          _ = (-a) * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
      have h3n : (-a) ^ 2 * (r ^ 2 / (40000 * (q : ℝ))) ≤ (-a) * (3 * (n : ℝ)) := by
        have hprod_nn : 0 ≤ (-a) * (200 * (q : ℝ) * √(n : ℝ)) :=
          mul_nonneg ha_pos.le (by positivity)
        linarith only [h1, h200_div, hprod_nn]
      have hdiv_a : (-a) * (r ^ 2 / (40000 * (q : ℝ))) ≤ 3 * (n : ℝ) :=
        le_of_mul_le_mul_left (by simpa only [sq, mul_assoc] using h3n) ha_pos
      have hr2_ge : (n : ℝ) * √(n : ℝ) ≤ r ^ 2 := by
        have hsq := mul_self_le_mul_self (by positivity) hr_ge_prod
        have hsn2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        calc (n : ℝ) * √(n : ℝ)
            = (√(n : ℝ) * √(n : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
              rw [hsn2, ← hsn_eq]
          _ = ((n : ℝ) ^ (1 / 4 : ℝ) * √(n : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) * √(n : ℝ)) := by ring
          _ ≤ r ^ 2 := by simpa only [sq] using hsq
      have hneg_a_ub : -a ≤ 120000 * (q : ℝ) / √(n : ℝ) := by
        have hstep : (-a) * ((n : ℝ) * √(n : ℝ)) ≤ 120000 * (q : ℝ) * (n : ℝ) := by
          have h4 : (-a) * ((n : ℝ) * √(n : ℝ) / (40000 * (q : ℝ))) ≤ 3 * (n : ℝ) :=
            (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hr2_ge (by positivity)) ha_pos.le).trans hdiv_a
          rw [← mul_div_assoc] at h4
          have h5 := (div_le_iff₀ (by positivity : 0 < 40000 * (q : ℝ))).1 h4
          have hrew5 : 3 * (n : ℝ) * (40000 * (q : ℝ)) = 120000 * (q : ℝ) * (n : ℝ) := by ring
          linarith only [h5, hrew5]
        rw [le_div_iff₀ hsn_pos]
        exact le_of_mul_le_mul_left (by
          have hrew_s : (n : ℝ) * ((-a) * √(n : ℝ)) = (-a) * ((n : ℝ) * √(n : ℝ)) := by ring
          have hrew_r : (n : ℝ) * (120000 * (q : ℝ)) = 120000 * (q : ℝ) * (n : ℝ) := by ring
          linarith only [hstep, hrew_s, hrew_r]) hn_pos
      have hrew : -120000 * (q : ℝ) / √(n : ℝ) = -(120000 * (q : ℝ) / √(n : ℝ)) := by ring
      rw [hrew]
      linarith only [hneg_a_ub]
  have h1_2a_nonneg : 0 ≤ 1 + 2 * a := by
    have ha4 : -1 / 4 ≤ a := by
      refine le_trans ?_ ha_lb
      rw [div_le_div_iff₀ (by norm_num) hsn_pos]
      linarith only [hq_sub]
    linarith only [ha4]
  have hid : nz_sq = (1 + 2 * a) * nx_sq + diff_sq := by
    rw [hz_sq, hdiff_sq]; ring
  have hlb_prod : (1 + 2 * a) * ((n : ℝ) - 200 * (q : ℝ) * √(n : ℝ)) ≤ (1 + 2 * a) * nx_sq :=
    mul_le_mul_of_nonneg_left hxC_sq_lb h1_2a_nonneg
  have hstep1 : diff_sq ≤
      200 * (q : ℝ) * √(n : ℝ) - 2 * a * ((n : ℝ) - 200 * (q : ℝ) * √(n : ℝ)) := by
    linarith only [hid, hzC_sq_le, hlb_prod]
  have hstep2 : -2 * a * ((n : ℝ) - 200 * (q : ℝ) * √(n : ℝ)) ≤
      240000 * (q : ℝ) * √(n : ℝ) := by
    rcases le_or_gt 0 a with ha0 | ha_neg
    · have hle0 : -2 * a * ((n : ℝ) - 200 * (q : ℝ) * √(n : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [ha0]) hn_sub_nonneg
      exact hle0.trans (by positivity)
    · have hneg_ub : -a ≤ 120000 * (q : ℝ) / √(n : ℝ) := by
        have hrew : -120000 * (q : ℝ) / √(n : ℝ) = -(120000 * (q : ℝ) / √(n : ℝ)) := by ring
        rw [hrew] at ha_lb
        linarith only [ha_lb]
      have hn_le : (n : ℝ) - 200 * (q : ℝ) * √(n : ℝ) ≤ (n : ℝ) := sub_le_self _ (by positivity)
      calc -2 * a * ((n : ℝ) - 200 * (q : ℝ) * √(n : ℝ))
          = (2 * (-a)) * ((n : ℝ) - 200 * (q : ℝ) * √(n : ℝ)) := by ring
        _ ≤ (2 * (120000 * (q : ℝ) / √(n : ℝ))) * (n : ℝ) :=
            mul_le_mul (by linarith only [hneg_ub]) hn_le hn_sub_nonneg
              (mul_nonneg two_pos.le (div_nonneg (by positivity) hsn_pos.le))
        _ = 240000 * (q : ℝ) * √(n : ℝ) := by
            have hsn2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            calc (2 * (120000 * (q : ℝ) / √(n : ℝ))) * (n : ℝ)
                = (240000 * (q : ℝ) / √(n : ℝ)) * (√(n : ℝ) * √(n : ℝ)) := by rw [hsn2]; ring
              _ = 240000 * (q : ℝ) * √(n : ℝ) := by field_simp
  have h2a_eq : -2 * a * ((n : ℝ) - 200 * (q : ℝ) * √(n : ℝ)) =
      -(2 * a * ((n : ℝ) - 200 * (q : ℝ) * √(n : ℝ))) := by ring
  have hqsn : 0 ≤ (q : ℝ) * √(n : ℝ) := mul_nonneg hq_pos.le hsn_pos.le
  linarith only [hstep1, hstep2, h2a_eq, hqsn]

/-- **Lemma 17 (`one-sided-adaptive-2.tex:609-717`)**:
when $1 \le q$, $480000 q \le \sqrt{n}$, and $r \ge n^{3/4}$ (which holds for `oneSidedRadius` for
all sufficiently large $n$ and $q \le n^{0.05}$),
$\mathcal{E}_{1,1} \cap \mathcal{E}_{1,2} \cap \mathcal{E}_{1,3} \cap \mathcal{E}_{1,4} \cap
\mathcal{E}_{1,5} \implies \mathcal{E}_1$. -/
theorem events_E11_to_E15_imp_eventE1 {n N q : ℕ} (hq1 : 1 ≤ q)
    (hq_sub : 480000 * (q : ℝ) ≤ √(n : ℝ)) {r : ℝ} (hr_lb : (n : ℝ) ^ (3 / 4 : ℝ) ≤ r)
    {T : DetAdaptiveAlg (2 * n)} {ω : OneSidedSample n N}
    (h1 : eventE11 q r T ω) (h2 : eventE12 q r T ω) (h3 : eventE13 q r T ω)
    (h4 : eventE14 q r T ω) (h5 : eventE15 T ω) :
    eventE1 q r T ω := by
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.2 hq1
  have hsq_pos : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq_pos
  have hsn_pos : 0 < √(n : ℝ) := by linarith
  have hn_pos : 0 < (n : ℝ) := by
    by_contra hle; push Not at hle
    have : √(n : ℝ) = 0 := Real.sqrt_eq_zero_of_nonpos hle
    linarith
  have hn14_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hr_lb
  have hsn_eq : √(n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
  have hr_ge_prod : (n : ℝ) ^ (1 / 4 : ℝ) * √(n : ℝ) ≤ r := by
    calc (n : ℝ) ^ (1 / 4 : ℝ) * √(n : ℝ)
        = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
      _ = (n : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ r := hr_lb
  refine ⟨fun x hx ↦ ?_, fun i x hx z hz hxi hzi ↦ ?_⟩
  · obtain ⟨hxQ, hxC⟩ := mem_tildeQueries_iff.1 hx
    have hxAll := queriesSet_subset_allTreeQueries T _ hxQ
    by_contra hgt
    exact h1 x hxAll hxC (mem_nazarovHighDegreeFlaps_iff_flapCount.2 (by omega))
  · obtain ⟨hxQ, hxC⟩ := mem_tildeQueries_iff.1 hx
    obtain ⟨hzQ, hzC⟩ := mem_tildeQueries_iff.1 hz
    have hxAll := queriesSet_subset_allTreeQueries T _ hxQ
    have hzAll := queriesSet_subset_allTreeQueries T _ hzQ
    set xC := projControl ω.1 x
    set zC := projControl ω.1 z
    have hxC_lb : √(n : ℝ) - 100 * (q : ℝ) ≤ ‖xC‖ := by
      by_contra hlt; exact h2 x hxAll (not_le.1 hlt) i hxi
    have hzC_lb : √(n : ℝ) - 100 * (q : ℝ) ≤ ‖zC‖ := by
      by_contra hlt; exact h2 z hzAll (not_le.1 hlt) i hzi
    have hxC_pos : 0 < ‖xC‖ := by linarith
    have hxC_ne : xC ≠ 0 := norm_ne_zero_iff.1 hxC_pos.ne'
    rcases orthUnitPart_decomp hxC_ne zC with ⟨_, hz_col⟩ | ⟨hb_pos, hy_norm, hxy_orth, hz_dec⟩
    · -- Collinear case (`one-sided-adaptive-2.tex:617`): `zC = (1 + a) • xC` with `1 + a > 0`
      set a := ⟪xC, zC⟫ / ‖xC‖ ^ 2 - 1
      have hgi_x : r < ⟪xC, ω.2.1 i⟫ := not_le.1 hxi.2
      have hgi_z : r < ⟪zC, ω.2.1 i⟫ := not_le.1 hzi.2
      have h1a_pos : 0 < 1 + a := by
        rw [hz_col, real_inner_smul_left] at hgi_z
        exact pos_of_mul_pos_left (hr_pos.trans hgi_z) (hr_pos.trans hgi_x).le
      have hnorm_z : ‖zC‖ = (1 + a) * ‖xC‖ := by
        rw [hz_col, norm_smul, Real.norm_of_nonneg h1a_pos.le]
      have hdiff_C : ‖projControl ω.1 (x - z)‖ ≤ 100 * (q : ℝ) := by
        have hsub : xC - zC = (-a) • xC := by rw [hz_col]; ext k; simp; ring
        rw [show projControl ω.1 (x - z) = xC - zC from map_sub _ x z, hsub, norm_smul,
          Real.norm_eq_abs, abs_neg]
        have heq : |a| * ‖xC‖ = |‖zC‖ - ‖xC‖| := by
          rw [hnorm_z, show (1 + a) * ‖xC‖ - ‖xC‖ = a * ‖xC‖ by ring, abs_mul,
            abs_of_pos hxC_pos]
        rw [heq]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hxz := h5 x hxAll z hzAll
      have hsq_le : √(q : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        refine (sq_le_sq₀ (Real.sqrt_nonneg _) hn14_pos.le).1 ?_
        rw [Real.sq_sqrt hq_pos.le, sq, ← hsn_eq]
        linarith
      calc ‖x - z‖ ≤ 2 * (100 * (q : ℝ)) := (hxz).trans (by linarith)
        _ = 200 * √(q : ℝ) * √(q : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hq_pos.le]; ring
        _ ≤ 1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by nlinarith
    · -- Non-collinear case (`one-sided-adaptive-2.tex:619-717`)
      set a := ⟪xC, zC⟫ / ‖xC‖ ^ 2 - 1
      set b := ‖zC - (1 + a) • xC‖
      set y := orthUnitPart xC zC
      have hy_ne : y ≠ 0 := by intro h0; rw [h0, norm_zero] at hy_norm; norm_num at hy_norm
      have hz_sq : ‖zC‖ ^ 2 = (1 + a) ^ 2 * ‖xC‖ ^ 2 + b ^ 2 := by
        rw [hz_dec, norm_add_sq_real, norm_smul, norm_smul, hy_norm, Real.norm_eq_abs,
          Real.norm_of_nonneg hb_pos.le, mul_one, mul_pow, sq_abs, real_inner_smul_left,
          real_inner_smul_right, hxy_orth, mul_zero, mul_zero, mul_zero, add_zero]
      have hdiff_sq : ‖xC - zC‖ ^ 2 = a ^ 2 * ‖xC‖ ^ 2 + b ^ 2 := by
        have hsub : xC - zC = (-a) • xC - b • y := by rw [hz_dec]; ext k; simp; ring
        rw [hsub, sub_eq_add_neg, ← neg_smul, norm_add_sq_real, norm_smul, norm_smul, hy_norm,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_pow, abs_neg, sq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_right, hxy_orth, mul_zero, mul_zero, mul_zero,
          add_zero]
        ring
      have hzC_sq_le : ‖zC‖ ^ 2 ≤ (n : ℝ) := by
        have := mul_self_le_mul_self (norm_nonneg zC) hzC
        rwa [Real.mul_self_sqrt hn_pos.le, ← sq] at this
      have hxC_sq_lb : (n : ℝ) - 200 * (q : ℝ) * √(n : ℝ) ≤ ‖xC‖ ^ 2 := by
        have hsq := mul_self_le_mul_self (by linarith) hxC_lb
        have hsn2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have h1 : (√(n : ℝ) - 100 * (q : ℝ)) * (√(n : ℝ) - 100 * (q : ℝ)) =
            √(n : ℝ) * √(n : ℝ) - 200 * (q : ℝ) * √(n : ℝ) + 10000 * (q : ℝ) ^ 2 := by ring
        rw [h1, hsn2, ← sq] at hsq
        linarith [sq_nonneg (q : ℝ)]
      have hgi_x_gt : r < ⟪ω.2.1 i, xC⟫ := by
        rw [real_inner_comm]; exact not_le.1 hxi.2
      have hgi_x_ub : ⟪ω.2.1 i, xC⟫ < r + 100 * (q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
        h3 x hxAll hxC i
      have hgi_z_gt : r < ⟪ω.2.1 i, zC⟫ := by
        rw [real_inner_comm]; exact not_le.1 hzi.2
      have hgi_y_ub : |⟪y, ω.2.1 i⟫| < 100 * √(q : ℝ) :=
        h4 i x hxAll z hzAll hxC hzC hxC_ne hy_ne hxi
      have hz_inner : ⟪ω.2.1 i, zC⟫ =
          ⟪ω.2.1 i, xC⟫ + a * ⟪ω.2.1 i, xC⟫ + b * ⟪y, ω.2.1 i⟫ := by
        rw [hz_dec, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm (ω.2.1 i) y]
        ring
      have hα_ub : ‖xC - zC‖ ^ 2 ≤ 250000 * (q : ℝ) * √(n : ℝ) :=
        noncollinear_diff_sq_bound hq1 hq_sub hr_pos hr_ge_prod hsn_eq hb_pos hz_sq hdiff_sq
          hzC_sq_le hxC_sq_lb hgi_x_gt hgi_x_ub hgi_z_gt hgi_y_ub hz_inner
      -- Apply `eventE15`: `‖x - z‖ ≤ 2 ‖xC - zC‖ ≤ 1000 √q n^{1/4}`
      have hxz := h5 x hxAll z hzAll
      rw [map_sub] at hxz
      refine hxz.trans ?_
      change 2 * ‖xC - zC‖ ≤ 1000 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
      have h500 : ‖xC - zC‖ ≤ 500 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
        calc ‖xC - zC‖ ^ 2 ≤ 250000 * (q : ℝ) * √(n : ℝ) := hα_ub
          _ = (500 * √(q : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le, sq ((n : ℝ) ^ (1 / 4 : ℝ)), ← hsn_eq]
              ring
      linarith

end Papers.arxiv_2410_17958
