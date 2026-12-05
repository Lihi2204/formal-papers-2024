module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyasu Matsushima, Yusuke Tajima,
   Xiao-Nan Lu, Masakazu Jimbo, "Efficient pooling designs and screening performance in group
   testing for two type defectives", arXiv:2405.09455 (v1), https://arxiv.org/abs/2405.09455v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2405_09455.PosteriorModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Type Belief Propagation Message-Passing Algorithm

This module formalizes Section III of Matsushima, Tajima, Lu, and Jimbo (`arXiv:2405.09455v1`),
defining the bipartite factor graph `(C, G^A ⊔ G^B ⊔ G^{AB}, E)` across `A`, `B`, and `AB` pools
and Steps 1–5 of the two-type Belief Propagation (BP) algorithm (`\bar{Q}_{cG}^{(0)}`,
`R_{Gc}^{(t)}`, `\bar{R}_{Gc}^{(t)}`, `Q_{cG}^{(t)}`, `\bar{Q}_{cG}^{(t)}`, stopping criterion, and
marginal posterior approximation `\bar{Q}_c^{(t)}`).

We also prove:
1. Exact check-node marginalization identities expressing `R_{Gc}^{(t)}(x, y)` for `G ∈ G^A`,
   `G ∈ G^B`, and `G ∈ G^{AB}` as the exact expected noisy channel likelihood over the product of
   incoming messages from `G \ {c}`.
2. Strict positivity and probability normalization (`∑_{x,y} \bar{Q}_{cG}^{(t)}(x, y) = 1` and
   `∑_{x,y} \bar{Q}_c^{(t)}(x, y) = 1`) at every iteration `t ≥ 0` under interior prior and
   channel parameters.
3. Exactness of the BP marginal output on isolated items and on single-pool factor graphs (matching
   `exactMarginalPosterior` under `bernoulliPriorPMF` in `1` step).

## Main declarations

- `Papers.arxiv_2405_09455.PoolIndex`,
  `Papers.arxiv_2405_09455.TwoTypePoolingSystem.bipartiteGraph`,
  `Papers.arxiv_2405_09455.TwoTypePoolingSystem.incidentPools`,
  `Papers.arxiv_2405_09455.BPMessage`: bipartite factor graph `SimpleGraph` and 4-state
  `(x, y) ∈ Bool × Bool` belief messages.
- `Papers.arxiv_2405_09455.bpInitQ`: Step 1 message initialization `\bar{Q}_{cG}^{(0)}`.
- `Papers.arxiv_2405_09455.bpComputeR`, `Papers.arxiv_2405_09455.bpNormR`: Step 2 check-to-item
  updates `R_{Gc}^{(t)}` and normalized messages `\bar{R}_{Gc}^{(t)}`.
- `Papers.arxiv_2405_09455.bpComputeQ`, `Papers.arxiv_2405_09455.bpNormQ`,
  `Papers.arxiv_2405_09455.bpStep`, `Papers.arxiv_2405_09455.bpIterate`: Step 3 item-to-check
  updates and `t`-step iteration.
- `Papers.arxiv_2405_09455.bpStopCond`, `Papers.arxiv_2405_09455.bpMarginalQ`,
  `Papers.arxiv_2405_09455.bpNormMarginalQ`: Step 4 convergence test and Step 5 marginal
  posterior estimate `\bar{Q}_c^{(t)}`.
- `Papers.arxiv_2405_09455.bpComputeR_A_eq_expectation`,
  `Papers.arxiv_2405_09455.bpComputeR_B_eq_expectation`,
  `Papers.arxiv_2405_09455.bpComputeR_AB_eq_expectation`: exact check-node marginal likelihood
  identities.
- `Papers.arxiv_2405_09455.bpIterate_pos_and_sum_one`,
  `Papers.arxiv_2405_09455.bpNormMarginalQ_isPosProbMsg`,
  `Papers.arxiv_2405_09455.bpNormMarginalQ_of_isolated`,
  `Papers.arxiv_2405_09455.bpNormMarginalQ_singlePoolAB_eq_exactMarginalPosterior`: positivity,
  normalization invariance, isolated-item exactness, and exactness on single-pool trees.

## Source correspondence

- `COMPSAC_eng_202407.tex` Section III (`lines 200-255`), Steps 1–5.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2405_09455

open scoped BigOperators

/-- Unified pool index across `κA`, `κB`, and `κAB`. -/
abbrev PoolIndex (κA κB κAB : Type*) := κA ⊕ κB ⊕ κAB

/-- Extract the underlying item subset of a tagged pool in `sys`. -/
def TwoTypePoolingSystem.poolOf {ι κA κB κAB : Type*}
    (sys : TwoTypePoolingSystem ι κA κB κAB) : PoolIndex κA κB κAB → Finset ι
  | Sum.inl i => sys.poolsA i
  | Sum.inr (Sum.inl i) => sys.poolsB i
  | Sum.inr (Sum.inr i) => sys.poolsAB i

/-- Combined bipartite factor graph on `ι ⊕ PoolIndex κA κB κAB` whose edges
`E = E^A ∪ E^B ∪ E^{AB}` connect item `c` and pool `g` iff `c ∈ sys.poolOf g`
(`COMPSAC_eng_202407.tex:202-203`). -/
def TwoTypePoolingSystem.bipartiteGraph {ι κA κB κAB : Type*}
    (sys : TwoTypePoolingSystem ι κA κB κAB) : SimpleGraph (ι ⊕ PoolIndex κA κB κAB) where
  Adj u v := match u, v with
    | Sum.inl c, Sum.inr g => c ∈ sys.poolOf g
    | Sum.inr g, Sum.inl c => c ∈ sys.poolOf g
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

@[simp]
lemma TwoTypePoolingSystem.bipartiteGraph_adj_inl_inr {ι κA κB κAB : Type*}
    (sys : TwoTypePoolingSystem ι κA κB κAB) (c : ι) (g : PoolIndex κA κB κAB) :
    sys.bipartiteGraph.Adj (Sum.inl c) (Sum.inr g) ↔ c ∈ sys.poolOf g := Iff.rfl

/-- The finset `(c)` of all pools incident to item `c` in the bipartite factor graph. -/
def TwoTypePoolingSystem.incidentPools {ι κA κB κAB : Type*} [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (c : ι) : Finset (PoolIndex κA κB κAB) :=
  Finset.univ.filter fun g ↦ c ∈ sys.poolOf g

@[simp]
lemma TwoTypePoolingSystem.mem_incidentPools_iff {ι κA κB κAB : Type*} [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (c : ι) (g : PoolIndex κA κB κAB) :
    g ∈ sys.incidentPools c ↔ c ∈ sys.poolOf g := by
  simp [TwoTypePoolingSystem.incidentPools]

/-- A belief message on `(x, y) ∈ Bool × Bool`. -/
abbrev BPMessage := Bool × Bool → ℝ

/-- A message `q : Bool × Bool → ℝ` is a strictly positive probability distribution on
`Bool × Bool`. -/
def IsPosProbMsg (q : BPMessage) : Prop :=
  (∀ xy : Bool × Bool, 0 < q xy) ∧ ∑ xy : Bool × Bool, q xy = 1

/-- Independent Bernoulli prior factor `Pr(X_c^A = x) * Pr(X_c^B = y)` for item `c`. -/
def itemPriorMsg (pA pB : ℝ) (xy : Bool × Bool) : ℝ :=
  (if xy.1 then pA else 1 - pA) * (if xy.2 then pB else 1 - pB)

/-- Under interior defect rates `0 < pA, pB < 1`, `itemPriorMsg pA pB` is a strictly positive
probability distribution on `Bool × Bool`. -/
lemma itemPriorMsg_isPosProbMsg {pA pB : ℝ} (hpA0 : 0 < pA) (hpA1 : pA < 1)
    (hpB0 : 0 < pB) (hpB1 : pB < 1) : IsPosProbMsg (itemPriorMsg pA pB) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩
    · simp only [itemPriorMsg, Bool.false_eq_true, ↓reduceIte]; positivity
    · simp only [itemPriorMsg, Bool.false_eq_true, ↓reduceIte]; positivity
    · simp only [itemPriorMsg, Bool.false_eq_true, ↓reduceIte]; positivity
    · simp only [itemPriorMsg, ↓reduceIte]; positivity
  · simp [Fintype.sum_prod_type, itemPriorMsg]
    ring

/-- Step 1 (Initialization of `Q`): `\bar{Q}_{cG}^{(0)}(x, y) := Pr(X_c^A = x) Pr(X_c^B = y)`. -/
def bpInitQ {ι κA κB κAB : Type*} (pA pB : ℝ)
    (_c : ι) (_g : PoolIndex κA κB κAB) : BPMessage :=
  itemPriorMsg pA pB

/-- Step 2 (`G ∈ G^A`): unnormalized check-to-variable message `R_{Gc}^{(t)}(x, y)`. -/
def bpComputeR_A {ι : Type*} [DecidableEq ι] (ch : BinaryChannelParams)
    (G : Finset ι) (sG : Bool) (qPrev : ι → BPMessage) (c : ι) (xy : Bool × Bool) : ℝ :=
  match xy.1 with
  | false =>
      channelLikelihood ch sG true +
        (channelLikelihood ch sG false - channelLikelihood ch sG true) *
          ∏ c' ∈ G.erase c, (qPrev c' (false, false) + qPrev c' (false, true))
  | true => channelLikelihood ch sG true

/-- Step 2 (`G ∈ G^B`): unnormalized check-to-variable message `R_{Gc}^{(t)}(x, y)`. -/
def bpComputeR_B {ι : Type*} [DecidableEq ι] (ch : BinaryChannelParams)
    (G : Finset ι) (sG : Bool) (qPrev : ι → BPMessage) (c : ι) (xy : Bool × Bool) : ℝ :=
  match xy.2 with
  | false =>
      channelLikelihood ch sG true +
        (channelLikelihood ch sG false - channelLikelihood ch sG true) *
          ∏ c' ∈ G.erase c, (qPrev c' (false, false) + qPrev c' (true, false))
  | true => channelLikelihood ch sG true

/-- Step 2 (`G ∈ G^{AB}`): unnormalized check-to-variable message `R_{Gc}^{(t)}(x, y)`. -/
def bpComputeR_AB {ι : Type*} [DecidableEq ι] (ch : BinaryChannelParams)
    (G : Finset ι) (sG : Bool) (qPrev : ι → BPMessage) (c : ι) (xy : Bool × Bool) : ℝ :=
  match xy with
  | (false, false) =>
      channelLikelihood ch sG true +
        (channelLikelihood ch sG false - channelLikelihood ch sG true) *
          ∏ c' ∈ G.erase c, qPrev c' (false, false)
  | _ => channelLikelihood ch sG true

/-- Unified Step 2 unnormalized check-to-variable message `R_{Gc}^{(t)}` across all three pool
collections `G^A`, `G^B`, `G^{AB}`. -/
def bpComputeR {ι κA κB κAB : Type*} [DecidableEq ι]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool)
    (qPrev : ι → PoolIndex κA κB κAB → BPMessage)
    (g : PoolIndex κA κB κAB) (c : ι) : BPMessage :=
  match g with
  | Sum.inl i => bpComputeR_A ch (sys.poolsA i) (sA i) (fun c' ↦ qPrev c' (Sum.inl i)) c
  | Sum.inr (Sum.inl i) =>
      bpComputeR_B ch (sys.poolsB i) (sB i) (fun c' ↦ qPrev c' (Sum.inr (Sum.inl i))) c
  | Sum.inr (Sum.inr i) =>
      bpComputeR_AB ch (sys.poolsAB i) (sAB i) (fun c' ↦ qPrev c' (Sum.inr (Sum.inr i))) c

/-- Normalization helper `\bar{m}(x, y) := m(x, y) / ∑_{x', y'} m(x', y')`. -/
noncomputable def normalizeMsg (m : BPMessage) : BPMessage :=
  fun xy ↦ m xy / ∑ ab : Bool × Bool, m ab

/-- Step 2 normalized check-to-variable message `\bar{R}_{Gc}^{(t)}`. -/
noncomputable def bpNormR {ι κA κB κAB : Type*} [DecidableEq ι]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool)
    (qPrev : ι → PoolIndex κA κB κAB → BPMessage)
    (g : PoolIndex κA κB κAB) (c : ι) : BPMessage :=
  normalizeMsg (bpComputeR sys ch sA sB sAB qPrev g c)

/-- Step 3 unnormalized variable-to-check message `Q_{cG}^{(t)}(x, y)`. -/
def bpComputeQ {ι κA κB κAB : Type*} [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    [DecidableEq κA] [DecidableEq κB] [DecidableEq κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (pA pB : ℝ)
    (rBar : PoolIndex κA κB κAB → ι → BPMessage)
    (c : ι) (g : PoolIndex κA κB κAB) (xy : Bool × Bool) : ℝ :=
  itemPriorMsg pA pB xy * ∏ g' ∈ (sys.incidentPools c).erase g, rBar g' c xy

/-- Step 3 normalized variable-to-check message `\bar{Q}_{cG}^{(t)}`. -/
noncomputable def bpNormQ {ι κA κB κAB : Type*} [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    [DecidableEq κA] [DecidableEq κB] [DecidableEq κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (pA pB : ℝ)
    (rBar : PoolIndex κA κB κAB → ι → BPMessage)
    (c : ι) (g : PoolIndex κA κB κAB) : BPMessage :=
  normalizeMsg (bpComputeQ sys pA pB rBar c g)

/-- One complete BP iteration taking `\bar{Q}^{(t-1)}` to `\bar{Q}^{(t)}`. -/
noncomputable def bpStep {ι κA κB κAB : Type*} [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    [DecidableEq κA] [DecidableEq κB] [DecidableEq κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (pA pB : ℝ) (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool)
    (qPrev : ι → PoolIndex κA κB κAB → BPMessage) :
    ι → PoolIndex κA κB κAB → BPMessage :=
  bpNormQ sys pA pB (bpNormR sys ch sA sB sAB qPrev)

/-- `t`-step BP message trajectory `\bar{Q}^{(t)}` initialized at `\bar{Q}^{(0)}`. -/
noncomputable def bpIterate {ι κA κB κAB : Type*} [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    [DecidableEq κA] [DecidableEq κB] [DecidableEq κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (pA pB : ℝ) (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool) :
    ℕ → ι → PoolIndex κA κB κAB → BPMessage
  | 0 => bpInitQ pA pB
  | t + 1 => bpStep sys ch pA pB sA sB sAB (bpIterate sys ch pA pB sA sB sAB t)

/-- Step 4 stopping condition: all edge-state message differences are strictly below `ε`. -/
def bpStopCond {ι κA κB κAB : Type*} [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB)
    (qPrev qCurr : ι → PoolIndex κA κB κAB → BPMessage) (ε : ℝ) : Prop :=
  ∀ (c : ι) (g : PoolIndex κA κB κAB), g ∈ sys.incidentPools c →
    ∀ xy : Bool × Bool, |qPrev c g xy - qCurr c g xy| < ε

/-- Step 5 unnormalized marginal posterior estimate `Q_c^{(t)}(x, y)`. -/
def bpMarginalQ {ι κA κB κAB : Type*} [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (pA pB : ℝ)
    (rBar : PoolIndex κA κB κAB → ι → BPMessage)
    (c : ι) (xy : Bool × Bool) : ℝ :=
  itemPriorMsg pA pB xy * ∏ g ∈ sys.incidentPools c, rBar g c xy

/-- Step 5 normalized marginal posterior estimate `\bar{Q}_c^{(t)}(x, y)`. -/
noncomputable def bpNormMarginalQ {ι κA κB κAB : Type*} [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (pA pB : ℝ)
    (rBar : PoolIndex κA κB κAB → ι → BPMessage)
    (c : ι) : BPMessage :=
  normalizeMsg (bpMarginalQ sys pA pB rBar c)

/-- Exact check-node marginalization identity for `G ∈ G^A`: when incoming messages sum to `1`,
`R_{Gc}^{(t)}(x, y)` equals the exact expected channel likelihood over `G \ {c}` conditioned on
`(X_c^A, X_c^B) = (x, y)`. -/
theorem bpComputeR_A_eq_expectation {ι : Type*} [DecidableEq ι]
    (ch : BinaryChannelParams) (G : Finset ι) (sG : Bool) (qPrev : ι → BPMessage)
    (hq : ∀ c' ∈ G, ∑ xy : Bool × Bool, qPrev c' xy = 1) (c : ι) (xy : Bool × Bool) :
    bpComputeR_A ch G sG qPrev c xy =
      ∑ f : (G.erase c) → Bool × Bool,
        (∏ c' : G.erase c, qPrev c'.1 (f c')) *
          channelLikelihood ch sG
            (xy.1 || ∃ c' : G.erase c, (f c').1 = true) := by
  have hprod :
      (∑ f : (G.erase c) → Bool × Bool, ∏ c' : G.erase c, qPrev c'.1 (f c')) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun c' _ ↦ hq c'.1 (Finset.mem_of_mem_erase c'.2)
  cases hxy1 : xy.1 with
  | true =>
      simp only [bpComputeR_A, hxy1, Bool.true_or, ← Finset.sum_mul, hprod, one_mul]
  | false =>
      simp only [bpComputeR_A, hxy1, Bool.false_or]
      have hzero :
          (∑ f : (G.erase c) → Bool × Bool,
            if ¬∃ c' : G.erase c, (f c').1 = true then ∏ c' : G.erase c, qPrev c'.1 (f c')
            else 0) =
          ∏ c' ∈ G.erase c, (qPrev c' (false, false) + qPrev c' (false, true)) := by
        have h1 :
            (∑ f : (G.erase c) → Bool × Bool,
              if ¬∃ c' : G.erase c, (f c').1 = true then ∏ c' : G.erase c, qPrev c'.1 (f c')
              else 0) =
            ∑ f : (G.erase c) → Bool × Bool,
              ∏ c' : G.erase c, if (f c').1 = false then qPrev c'.1 (f c') else 0 := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          by_cases hf : ∃ c' : G.erase c, (f c').1 = true
          · simp only [hf, not_true_eq_false, ↓reduceIte]
            rcases hf with ⟨c', hc'⟩
            exact (Finset.prod_eq_zero (Finset.mem_univ c') (by simp [hc'])).symm
          · simp only [hf, not_false_eq_true, ↓reduceIte]
            refine Finset.prod_congr rfl fun c' _ ↦ ?_
            have hc' : (f c').1 = false := by
              cases hval : (f c').1
              · rfl
              · exact False.elim (hf ⟨c', hval⟩)
            simp [hc']
        rw [h1, ← Fintype.prod_sum
          (fun (c' : G.erase c) (ab : Bool × Bool) ↦ if ab.1 = false then qPrev c'.1 ab else 0)]
        have hattach :
            (∏ c' : G.erase c, (qPrev c'.1 (false, false) + qPrev c'.1 (false, true))) =
              ∏ c' ∈ G.erase c, (qPrev c' (false, false) + qPrev c' (false, true)) :=
          Finset.prod_coe_sort (G.erase c) fun x ↦ qPrev x (false, false) + qPrev x (false, true)
        rw [← hattach]
        refine Finset.prod_congr rfl fun c' _ ↦ ?_
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false]
        ring
      have hsplit :
          (∑ f : (G.erase c) → Bool × Bool,
            (∏ c' : G.erase c, qPrev c'.1 (f c')) *
              channelLikelihood ch sG (decide (∃ c' : G.erase c, (f c').1 = true))) =
          channelLikelihood ch sG true *
              (∑ f : (G.erase c) → Bool × Bool, ∏ c' : G.erase c, qPrev c'.1 (f c')) +
            (channelLikelihood ch sG false - channelLikelihood ch sG true) *
              (∑ f : (G.erase c) → Bool × Bool,
                if ¬∃ c' : G.erase c, (f c').1 = true then ∏ c' : G.erase c, qPrev c'.1 (f c')
                else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hf : ∃ c' : G.erase c, (f c').1 = true
        · simp only [hf, decide_true, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
          ring
        · simp only [hf, decide_false, not_false_eq_true, ↓reduceIte]
          ring
      rw [hsplit, hprod, hzero]
      ring

/-- Exact check-node marginalization identity for `G ∈ G^B`. -/
theorem bpComputeR_B_eq_expectation {ι : Type*} [DecidableEq ι]
    (ch : BinaryChannelParams) (G : Finset ι) (sG : Bool) (qPrev : ι → BPMessage)
    (hq : ∀ c' ∈ G, ∑ xy : Bool × Bool, qPrev c' xy = 1) (c : ι) (xy : Bool × Bool) :
    bpComputeR_B ch G sG qPrev c xy =
      ∑ f : (G.erase c) → Bool × Bool,
        (∏ c' : G.erase c, qPrev c'.1 (f c')) *
          channelLikelihood ch sG
            (xy.2 || ∃ c' : G.erase c, (f c').2 = true) := by
  have hprod :
      (∑ f : (G.erase c) → Bool × Bool, ∏ c' : G.erase c, qPrev c'.1 (f c')) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun c' _ ↦ hq c'.1 (Finset.mem_of_mem_erase c'.2)
  cases hxy2 : xy.2 with
  | true =>
      simp only [bpComputeR_B, hxy2, Bool.true_or, ← Finset.sum_mul, hprod, one_mul]
  | false =>
      simp only [bpComputeR_B, hxy2, Bool.false_or]
      have hzero :
          (∑ f : (G.erase c) → Bool × Bool,
            if ¬∃ c' : G.erase c, (f c').2 = true then ∏ c' : G.erase c, qPrev c'.1 (f c')
            else 0) =
          ∏ c' ∈ G.erase c, (qPrev c' (false, false) + qPrev c' (true, false)) := by
        have h1 :
            (∑ f : (G.erase c) → Bool × Bool,
              if ¬∃ c' : G.erase c, (f c').2 = true then ∏ c' : G.erase c, qPrev c'.1 (f c')
              else 0) =
            ∑ f : (G.erase c) → Bool × Bool,
              ∏ c' : G.erase c, if (f c').2 = false then qPrev c'.1 (f c') else 0 := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          by_cases hf : ∃ c' : G.erase c, (f c').2 = true
          · simp only [hf, not_true_eq_false, ↓reduceIte]
            rcases hf with ⟨c', hc'⟩
            exact (Finset.prod_eq_zero (Finset.mem_univ c') (by simp [hc'])).symm
          · simp only [hf, not_false_eq_true, ↓reduceIte]
            refine Finset.prod_congr rfl fun c' _ ↦ ?_
            have hc' : (f c').2 = false := by
              cases hval : (f c').2
              · rfl
              · exact False.elim (hf ⟨c', hval⟩)
            simp [hc']
        rw [h1, ← Fintype.prod_sum
          (fun (c' : G.erase c) (ab : Bool × Bool) ↦ if ab.2 = false then qPrev c'.1 ab else 0)]
        have hattach :
            (∏ c' : G.erase c, (qPrev c'.1 (false, false) + qPrev c'.1 (true, false))) =
              ∏ c' ∈ G.erase c, (qPrev c' (false, false) + qPrev c' (true, false)) :=
          Finset.prod_coe_sort (G.erase c) fun x ↦ qPrev x (false, false) + qPrev x (true, false)
        rw [← hattach]
        refine Finset.prod_congr rfl fun c' _ ↦ ?_
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false]
        ring
      have hsplit :
          (∑ f : (G.erase c) → Bool × Bool,
            (∏ c' : G.erase c, qPrev c'.1 (f c')) *
              channelLikelihood ch sG (decide (∃ c' : G.erase c, (f c').2 = true))) =
          channelLikelihood ch sG true *
              (∑ f : (G.erase c) → Bool × Bool, ∏ c' : G.erase c, qPrev c'.1 (f c')) +
            (channelLikelihood ch sG false - channelLikelihood ch sG true) *
              (∑ f : (G.erase c) → Bool × Bool,
                if ¬∃ c' : G.erase c, (f c').2 = true then ∏ c' : G.erase c, qPrev c'.1 (f c')
                else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hf : ∃ c' : G.erase c, (f c').2 = true
        · simp only [hf, decide_true, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
          ring
        · simp only [hf, decide_false, not_false_eq_true, ↓reduceIte]
          ring
      rw [hsplit, hprod, hzero]
      ring

/-- Exact check-node marginalization identity for `G ∈ G^{AB}`. -/
theorem bpComputeR_AB_eq_expectation {ι : Type*} [DecidableEq ι]
    (ch : BinaryChannelParams) (G : Finset ι) (sG : Bool) (qPrev : ι → BPMessage)
    (hq : ∀ c' ∈ G, ∑ xy : Bool × Bool, qPrev c' xy = 1) (c : ι) (xy : Bool × Bool) :
    bpComputeR_AB ch G sG qPrev c xy =
      ∑ f : (G.erase c) → Bool × Bool,
        (∏ c' : G.erase c, qPrev c'.1 (f c')) *
          channelLikelihood ch sG
            (xy.1 || xy.2 || ∃ c' : G.erase c, ((f c').1 || (f c').2) = true) := by
  have hprod :
      (∑ f : (G.erase c) → Bool × Bool, ∏ c' : G.erase c, qPrev c'.1 (f c')) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun c' _ ↦ hq c'.1 (Finset.mem_of_mem_erase c'.2)
  rcases xy with ⟨_ | _, _ | _⟩
  · simp only [bpComputeR_AB, Bool.false_or]
    have hzero :
        (∑ f : (G.erase c) → Bool × Bool,
          if ¬∃ c' : G.erase c, ((f c').1 || (f c').2) = true
          then ∏ c' : G.erase c, qPrev c'.1 (f c') else 0) =
        ∏ c' ∈ G.erase c, qPrev c' (false, false) := by
      have h1 :
          (∑ f : (G.erase c) → Bool × Bool,
            if ¬∃ c' : G.erase c, ((f c').1 || (f c').2) = true
            then ∏ c' : G.erase c, qPrev c'.1 (f c') else 0) =
          ∑ f : (G.erase c) → Bool × Bool,
            ∏ c' : G.erase c, if f c' = (false, false) then qPrev c'.1 (f c') else 0 := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hf : ∃ c' : G.erase c, ((f c').1 || (f c').2) = true
        · simp only [hf, not_true_eq_false, ↓reduceIte]
          rcases hf with ⟨c', hc'⟩
          have hne : f c' ≠ (false, false) := by intro h; simp [h] at hc'
          exact (Finset.prod_eq_zero (Finset.mem_univ c') (by simp [hne])).symm
        · simp only [hf, not_false_eq_true, ↓reduceIte]
          refine Finset.prod_congr rfl fun c' _ ↦ ?_
          have heq : f c' = (false, false) := by
            rcases hval : f c' with ⟨_ | _, _ | _⟩
            · rfl
            · exact False.elim (hf ⟨c', by simp [hval]⟩)
            · exact False.elim (hf ⟨c', by simp [hval]⟩)
            · exact False.elim (hf ⟨c', by simp [hval]⟩)
          simp [heq]
      rw [h1, ← Fintype.prod_sum
        (fun (c' : G.erase c) (ab : Bool × Bool) ↦
          if ab = (false, false) then qPrev c'.1 ab else 0)]
      have hattach :
          (∏ c' : G.erase c, qPrev c'.1 (false, false)) =
            ∏ c' ∈ G.erase c, qPrev c' (false, false) :=
        Finset.prod_coe_sort (G.erase c) fun x ↦ qPrev x (false, false)
      rw [← hattach]
      refine Finset.prod_congr rfl fun c' _ ↦ ?_
      simp
    have hsplit :
        (∑ f : (G.erase c) → Bool × Bool,
          (∏ c' : G.erase c, qPrev c'.1 (f c')) *
            channelLikelihood ch sG
              (decide (∃ c' : G.erase c, ((f c').1 || (f c').2) = true))) =
        channelLikelihood ch sG true *
            (∑ f : (G.erase c) → Bool × Bool, ∏ c' : G.erase c, qPrev c'.1 (f c')) +
          (channelLikelihood ch sG false - channelLikelihood ch sG true) *
            (∑ f : (G.erase c) → Bool × Bool,
              if ¬∃ c' : G.erase c, ((f c').1 || (f c').2) = true
              then ∏ c' : G.erase c, qPrev c'.1 (f c') else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hf : ∃ c' : G.erase c, ((f c').1 || (f c').2) = true
      · simp only [hf, decide_true, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
        ring
      · simp only [hf, decide_false, not_false_eq_true, ↓reduceIte]
        ring
    rw [hsplit, hprod, hzero]
    ring
  · simp only [bpComputeR_AB, Bool.false_or, Bool.true_or, ← Finset.sum_mul, hprod, one_mul]
  · simp only [bpComputeR_AB, Bool.true_or, ← Finset.sum_mul, hprod, one_mul]
  · simp only [bpComputeR_AB, Bool.true_or, ← Finset.sum_mul, hprod, one_mul]

private lemma normalizeMsg_isPosProbMsg {m : BPMessage} (hm : ∀ xy : Bool × Bool, 0 < m xy) :
    IsPosProbMsg (normalizeMsg m) := by
  have hsum : 0 < ∑ ab : Bool × Bool, m ab :=
    Finset.sum_pos (fun ab _ ↦ hm ab) Finset.univ_nonempty
  refine ⟨fun xy ↦ div_pos (hm xy) hsum, ?_⟩
  simp only [normalizeMsg, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hsum.ne']

private lemma channelLikelihood_pos_of_interior (ch : BinaryChannelParams)
    (hsens0 : 0 < ch.sensitivity) (hsens1 : ch.sensitivity < 1)
    (hspec0 : 0 < ch.specificity) (hspec1 : ch.specificity < 1) (s z : Bool) :
    0 < channelLikelihood ch s z := by
  cases s <;> cases z
  · simp only [channelLikelihood_false_false]; linarith
  · simp only [channelLikelihood_false_true]; linarith
  · simp only [channelLikelihood_true_false]; linarith
  · simp only [channelLikelihood_true_true]; linarith

private lemma bpComputeR_pos {ι κA κB κAB : Type*} [DecidableEq ι]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (hsens0 : 0 < ch.sensitivity) (hsens1 : ch.sensitivity < 1)
    (hspec0 : 0 < ch.specificity) (hspec1 : ch.specificity < 1)
    (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool)
    {qPrev : ι → PoolIndex κA κB κAB → BPMessage}
    (hq : ∀ c g, IsPosProbMsg (qPrev c g))
    (g : PoolIndex κA κB κAB) (c : ι) (xy : Bool × Bool) :
    0 < bpComputeR sys ch sA sB sAB qPrev g c xy := by
  have hch := channelLikelihood_pos_of_interior ch hsens0 hsens1 hspec0 hspec1
  rcases g with i | i | i
  · rw [bpComputeR, bpComputeR_A_eq_expectation ch _ _ _
      (fun c' _ ↦ (hq c' (Sum.inl i)).2)]
    refine Finset.sum_pos (fun f _ ↦ mul_pos ?_ (hch _ _)) Finset.univ_nonempty
    exact Finset.prod_pos fun c' _ ↦ (hq c'.1 (Sum.inl i)).1 (f c')
  · rw [bpComputeR, bpComputeR_B_eq_expectation ch _ _ _
      (fun c' _ ↦ (hq c' (Sum.inr (Sum.inl i))).2)]
    refine Finset.sum_pos (fun f _ ↦ mul_pos ?_ (hch _ _)) Finset.univ_nonempty
    exact Finset.prod_pos fun c' _ ↦ (hq c'.1 (Sum.inr (Sum.inl i))).1 (f c')
  · rw [bpComputeR, bpComputeR_AB_eq_expectation ch _ _ _
      (fun c' _ ↦ (hq c' (Sum.inr (Sum.inr i))).2)]
    refine Finset.sum_pos (fun f _ ↦ mul_pos ?_ (hch _ _)) Finset.univ_nonempty
    exact Finset.prod_pos fun c' _ ↦ (hq c'.1 (Sum.inr (Sum.inr i))).1 (f c')

/-- Every normalized check-to-variable message `\bar{R}_{Gc}^{(t)}` is a strictly positive
probability distribution on `Bool × Bool`. -/
theorem bpNormR_isPosProbMsg {ι κA κB κAB : Type*} [DecidableEq ι]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (hsens0 : 0 < ch.sensitivity) (hsens1 : ch.sensitivity < 1)
    (hspec0 : 0 < ch.specificity) (hspec1 : ch.specificity < 1)
    (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool)
    {qPrev : ι → PoolIndex κA κB κAB → BPMessage}
    (hq : ∀ c g, IsPosProbMsg (qPrev c g))
    (g : PoolIndex κA κB κAB) (c : ι) :
    IsPosProbMsg (bpNormR sys ch sA sB sAB qPrev g c) :=
  normalizeMsg_isPosProbMsg (bpComputeR_pos sys ch hsens0 hsens1 hspec0 hspec1 sA sB sAB hq g c)

/-- Invariant across all BP iterations `t ≥ 0`: under interior prior rates `0 < pA, pB < 1` and
interior channel parameters `0 < sensitivity, specificity < 1`, every edge message
`\bar{Q}_{cG}^{(t)}` is strictly positive and sums to `1` over `(x, y) ∈ Bool × Bool`. -/
theorem bpIterate_pos_and_sum_one {ι κA κB κAB : Type*} [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    [DecidableEq κA] [DecidableEq κB] [DecidableEq κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (hsens0 : 0 < ch.sensitivity) (hsens1 : ch.sensitivity < 1)
    (hspec0 : 0 < ch.specificity) (hspec1 : ch.specificity < 1)
    {pA pB : ℝ} (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1)
    (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool) :
    ∀ (t : ℕ) (c : ι) (g : PoolIndex κA κB κAB),
      IsPosProbMsg (bpIterate sys ch pA pB sA sB sAB t c g)
  | 0, c, g => itemPriorMsg_isPosProbMsg hpA0 hpA1 hpB0 hpB1
  | t + 1, c, g => by
      have ih := bpIterate_pos_and_sum_one sys ch hsens0 hsens1 hspec0 hspec1
        hpA0 hpA1 hpB0 hpB1 sA sB sAB t
      have hr := bpNormR_isPosProbMsg sys ch hsens0 hsens1 hspec0 hspec1 sA sB sAB ih
      refine normalizeMsg_isPosProbMsg fun xy ↦ ?_
      refine mul_pos ((itemPriorMsg_isPosProbMsg hpA0 hpA1 hpB0 hpB1).1 xy) ?_
      exact Finset.prod_pos fun g' _ ↦ (hr g' c).1 xy

/-- Step 5 normalized marginal posterior estimate `\bar{Q}_c^{(t)}` is a strictly positive
probability distribution on `Bool × Bool` at every iteration `t`. -/
theorem bpNormMarginalQ_isPosProbMsg {ι κA κB κAB : Type*} [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    [DecidableEq κA] [DecidableEq κB] [DecidableEq κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (ch : BinaryChannelParams)
    (hsens0 : 0 < ch.sensitivity) (hsens1 : ch.sensitivity < 1)
    (hspec0 : 0 < ch.specificity) (hspec1 : ch.specificity < 1)
    {pA pB : ℝ} (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1)
    (sA : κA → Bool) (sB : κB → Bool) (sAB : κAB → Bool) (t : ℕ) (c : ι) :
    IsPosProbMsg
      (bpNormMarginalQ sys pA pB
        (bpNormR sys ch sA sB sAB (bpIterate sys ch pA pB sA sB sAB t)) c) := by
  have ih := bpIterate_pos_and_sum_one sys ch hsens0 hsens1 hspec0 hspec1
    hpA0 hpA1 hpB0 hpB1 sA sB sAB t
  have hr := bpNormR_isPosProbMsg sys ch hsens0 hsens1 hspec0 hspec1 sA sB sAB ih
  refine normalizeMsg_isPosProbMsg fun xy ↦ ?_
  refine mul_pos ((itemPriorMsg_isPosProbMsg hpA0 hpA1 hpB0 hpB1).1 xy) ?_
  exact Finset.prod_pos fun g _ ↦ (hr g c).1 xy

/-- If an item `c` belongs to no pools (`sys.incidentPools c = ∅`), the BP marginal estimate
`\bar{Q}_c^{(t)}` equals its prior `itemPriorMsg pA pB` at every iteration. -/
theorem bpNormMarginalQ_of_isolated {ι κA κB κAB : Type*} [DecidableEq ι]
    [Fintype κA] [Fintype κB] [Fintype κAB]
    (sys : TwoTypePoolingSystem ι κA κB κAB) (pA pB : ℝ)
    (hp : ∑ ab : Bool × Bool, itemPriorMsg pA pB ab = 1)
    (rBar : PoolIndex κA κB κAB → ι → BPMessage)
    (c : ι) (hc : sys.incidentPools c = ∅) (xy : Bool × Bool) :
    bpNormMarginalQ sys pA pB rBar c xy = itemPriorMsg pA pB xy := by
  simp [bpNormMarginalQ, normalizeMsg, bpMarginalQ, hc, hp]

private lemma sum_prior_jointObservation_singlePoolAB {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ch : BinaryChannelParams) (pA pB : ℝ) (s₀ : Bool) (c : ι) (xy : Bool × Bool) :
    let sys : TwoTypePoolingSystem ι Empty Empty Unit :=
      ⟨Empty.elim, Empty.elim, fun _ ↦ Finset.univ⟩
    (∑ x ∈ Finset.univ.filter (fun x : (ι → Bool) × (ι → Bool) ↦ x.1 c = xy.1 ∧ x.2 c = xy.2),
      bernoulliPriorProb pA pB x.1 x.2 *
        jointObservationLikelihood sys ch Empty.elim Empty.elim (fun _ ↦ s₀) x.1 x.2) =
    itemPriorMsg pA pB xy *
      bpComputeR_AB ch Finset.univ s₀ (fun _ ↦ itemPriorMsg pA pB) c xy := by
  intro sys
  have hprior_sum : ∑ ab : Bool × Bool, itemPriorMsg pA pB ab = 1 := by
    simp [Fintype.sum_prod_type, itemPriorMsg]
    ring
  rw [bpComputeR_AB_eq_expectation ch Finset.univ s₀ (fun _ ↦ itemPriorMsg pA pB)
    (fun _ _ ↦ hprior_sum) c xy, Finset.mul_sum]
  let e : {x : (ι → Bool) × (ι → Bool) // x.1 c = xy.1 ∧ x.2 c = xy.2} ≃
      (Finset.univ.erase c → Bool × Bool) :=
    { toFun := fun x j ↦ (x.1.1 j.1, x.1.2 j.1)
      invFun := fun f ↦
        ⟨(fun j ↦ if hj : j = c then xy.1
            else (f ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).1,
          fun j ↦ if hj : j = c then xy.2
            else (f ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).2),
          by simp⟩
      left_inv := by
        rintro ⟨⟨xA, xB⟩, hxA, hxB⟩
        dsimp at hxA hxB
        ext j
        · by_cases hj : j = c
          · subst hj; simp [hxA]
          · simp [hj]
        · by_cases hj : j = c
          · subst hj; simp [hxB]
          · simp [hj]
      right_inv := by
        intro f
        ext ⟨j, hj⟩
        · have hjc : j ≠ c := (Finset.mem_erase.mp hj).1
          simp [hjc]
        · have hjc : j ≠ c := (Finset.mem_erase.mp hj).1
          simp [hjc] }
  rw [← Finset.sum_coe_sort
    (Finset.univ.filter (fun x : (ι → Bool) × (ι → Bool) ↦ x.1 c = xy.1 ∧ x.2 c = xy.2))]
  have hmem_iff :
      ∀ x : (ι → Bool) × (ι → Bool),
        x ∈ Finset.univ.filter (fun x : (ι → Bool) × (ι → Bool) ↦ x.1 c = xy.1 ∧ x.2 c = xy.2) ↔
          x.1 c = xy.1 ∧ x.2 c = xy.2 := by
    intro x
    simp
  refine Fintype.sum_equiv
    ((Equiv.subtypeEquivRight hmem_iff).trans e) _ _ fun ⟨x, hx⟩ ↦ ?_
  have hx' : x.1 c = xy.1 ∧ x.2 c = xy.2 := (hmem_iff x).mp hx
  have hprior_prod :
      bernoulliPriorProb pA pB x.1 x.2 =
        itemPriorMsg pA pB xy *
          ∏ j : Finset.univ.erase c, itemPriorMsg pA pB (x.1 j.1, x.2 j.1) := by
    have hsplitA :
        (∏ j : ι, if x.1 j then pA else 1 - pA) =
          (if xy.1 then pA else 1 - pA) *
            ∏ j ∈ Finset.univ.erase c, (if x.1 j then pA else 1 - pA) := by
      rw [← hx'.1, mul_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ c)]
    have hsplitB :
        (∏ j : ι, if x.2 j then pB else 1 - pB) =
          (if xy.2 then pB else 1 - pB) *
            ∏ j ∈ Finset.univ.erase c, (if x.2 j then pB else 1 - pB) := by
      rw [← hx'.2, mul_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ c)]
    have hcoe :
        (∏ j : Finset.univ.erase c, itemPriorMsg pA pB (x.1 j.1, x.2 j.1)) =
          ∏ j ∈ Finset.univ.erase c, itemPriorMsg pA pB (x.1 j, x.2 j) :=
      Finset.prod_coe_sort (Finset.univ.erase c) fun j ↦ itemPriorMsg pA pB (x.1 j, x.2 j)
    rw [bernoulliPriorProb_def, hsplitA, hsplitB, hcoe]
    dsimp only [itemPriorMsg]
    rw [Finset.prod_mul_distrib]
    ring
  have hobs :
      jointObservationLikelihood sys ch Empty.elim Empty.elim (fun _ ↦ s₀) x.1 x.2 =
        channelLikelihood ch s₀
          (xy.1 || xy.2 || ∃ c' : Finset.univ.erase c, (x.1 c'.1 || x.2 c'.1) = true) := by
    rw [jointObservationLikelihood_def]
    simp only [Fintype.univ_ofIsEmpty, Finset.prod_empty, one_mul, Fintype.univ_punit,
      Finset.prod_singleton, sys]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [poolOutcomeAB_eq_true_iff, Finset.mem_univ, true_and, Bool.or_eq_true,
      decide_eq_true_eq, Subtype.exists, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hjc : j = c
      · subst hjc
        rw [hx'.1, hx'.2] at hj
        exact Or.inl hj
      · exact Or.inr ⟨j, ⟨hjc, trivial⟩, hj⟩
    · rintro ((h1 | h2) | ⟨j, ⟨_, _⟩, hj⟩)
      · exact ⟨c, Or.inl (hx'.1.trans h1)⟩
      · exact ⟨c, Or.inr (hx'.2.trans h2)⟩
      · exact ⟨j, hj⟩
  rw [hprior_prod, hobs, mul_assoc]
  rfl

/-- On an acyclic single-pool `AB` star factor graph (`sys.poolsAB () = Finset.univ`), the
two-type BP algorithm converges in `1` iteration (`bpIterate ... 1 = bpInitQ`) and its Step 5
normalized belief `\bar{Q}_c` equals `exactMarginalPosterior` under `bernoulliPriorPMF`
(`COMPSAC_eng_202407.tex:308`). -/
theorem bpNormMarginalQ_singlePoolAB_eq_exactMarginalPosterior {ι : Type*}
    [Fintype ι] [DecidableEq ι] (ch : BinaryChannelParams)
    (hsens0 : 0 < ch.sensitivity) (hsens1 : ch.sensitivity < 1)
    (hspec0 : 0 < ch.specificity) (hspec1 : ch.specificity < 1)
    {pA pB : ℝ} (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1)
    (s₀ : Bool) (c : ι) (xy : Bool × Bool) :
    let sys : TwoTypePoolingSystem ι Empty Empty Unit :=
      ⟨Empty.elim, Empty.elim, fun _ ↦ Finset.univ⟩
    bpNormMarginalQ sys pA pB
      (bpNormR sys ch Empty.elim Empty.elim (fun _ ↦ s₀)
        (bpIterate sys ch pA pB Empty.elim Empty.elim (fun _ ↦ s₀) 0)) c xy =
    exactMarginalPosterior sys ch
      (bernoulliPriorPMF pA pB hpA0.le hpA1.le hpB0.le hpB1.le)
      Empty.elim Empty.elim (fun _ ↦ s₀) c xy.1 xy.2 := by
  intro sys
  have hinc : sys.incidentPools c = {Sum.inr (Sum.inr ())} := by
    ext g
    rcases g with i | i | ⟨⟩
    · exact i.elim
    · exact i.elim
    · simp [sys, TwoTypePoolingSystem.poolOf]
  have hrpos : ∀ ab : Bool × Bool,
      0 < bpComputeR_AB ch Finset.univ s₀ (fun _ ↦ itemPriorMsg pA pB) c ab :=
    bpComputeR_pos sys ch hsens0 hsens1 hspec0 hspec1
      Empty.elim Empty.elim (fun _ ↦ s₀)
      (fun _ _ ↦ itemPriorMsg_isPosProbMsg hpA0 hpA1 hpB0 hpB1)
      (Sum.inr (Sum.inr ())) c
  have hrsum :
      (∑ ab : Bool × Bool,
        bpComputeR_AB ch Finset.univ s₀ (fun _ ↦ itemPriorMsg pA pB) c ab) ≠ 0 :=
    (Finset.sum_pos (fun ab _ ↦ hrpos ab) Finset.univ_nonempty).ne'
  have hR_eq : ∀ ab : Bool × Bool,
      bpComputeR sys ch Empty.elim Empty.elim (fun _ ↦ s₀)
        (bpInitQ pA pB) (Sum.inr (Sum.inr ())) c ab =
      bpComputeR_AB ch Finset.univ s₀ (fun _ ↦ itemPriorMsg pA pB) c ab := fun _ ↦ rfl
  have hnum := fun ab : Bool × Bool ↦
    sum_prior_jointObservation_singlePoolAB ch pA pB s₀ c ab
  have htot :
      (∑ x : (ι → Bool) × (ι → Bool),
        bernoulliPriorProb pA pB x.1 x.2 *
          jointObservationLikelihood sys ch Empty.elim Empty.elim (fun _ ↦ s₀) x.1 x.2) =
      ∑ ab : Bool × Bool,
        itemPriorMsg pA pB ab *
          bpComputeR_AB ch Finset.univ s₀ (fun _ ↦ itemPriorMsg pA pB) c ab := by
    have huniv :
        (Finset.univ.biUnion fun ab : Bool × Bool ↦
          Finset.univ.filter (fun x : (ι → Bool) × (ι → Bool) ↦ x.1 c = ab.1 ∧ x.2 c = ab.2)) =
        Finset.univ := by
      ext x
      simp
    rw [← huniv, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ab _ ↦ hnum ab
    · intro ab₁ _ ab₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      apply hne
      ext
      · exact hx₁.1.symm.trans hx₂.1
      · exact hx₁.2.symm.trans hx₂.2
  rw [bernoulliMarginalPosterior_eq, hnum xy, htot]
  dsimp only [bpIterate, bpNormMarginalQ, normalizeMsg, bpMarginalQ]
  simp only [hinc, Finset.prod_singleton, bpNormR, normalizeMsg, hR_eq]
  set S := ∑ ab : Bool × Bool,
    bpComputeR_AB ch Finset.univ s₀ (fun _ ↦ itemPriorMsg pA pB) c ab
  set T := ∑ ab : Bool × Bool,
    itemPriorMsg pA pB ab *
      bpComputeR_AB ch Finset.univ s₀ (fun _ ↦ itemPriorMsg pA pB) c ab
  have hsum_div :
      (∑ ab : Bool × Bool,
        itemPriorMsg pA pB ab *
          (bpComputeR_AB ch Finset.univ s₀ (fun _ ↦ itemPriorMsg pA pB) c ab / S)) = T / S := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
  rw [hsum_div, ← mul_div_assoc, div_div_div_cancel_right₀ hrsum, div_eq_inv_mul]

end Papers.arxiv_2405_09455

end
