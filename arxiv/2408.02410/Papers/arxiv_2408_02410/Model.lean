module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hana Krakovská, Rudolf Hanel, and Mark Broom,
"Fairness in Multi-Proposer-Multi-Responder Ultimatum Game", arXiv:2408.02410 (v1, 2024-08-05),
https://arxiv.org/abs/2408.02410. Original paper copyright (c) 2024 Hana Krakovská, Rudolf Hanel,
and Mark Broom, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or licensor is
implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Proposer-Multi-Responder Ultimatum Game: Strategy Spaces, Payoffs, and Probabilistic Bridge

Formalization of the two-stage Multi-Proposer-Multi-Responder Ultimatum Game (MPMR UG) strategy
spaces, conditional realized payoffs, expected payoffs, combinatorial tie-breaking weights, and
stage-game probabilistic expectation bridges (`arXiv:2408.02410v1`).

## Main declarations

- `Papers.arxiv_2408_02410.offerSet`, `Papers.arxiv_2408_02410.IsValidOfferProfile`,
  `Papers.arxiv_2408_02410.responderCount`, `Papers.arxiv_2408_02410.pureProposerPayoff`,
  `Papers.arxiv_2408_02410.pureResponderPayoff`, `Papers.arxiv_2408_02410.pure_total_payoff_eq`:
  offer space $[0, 1]^K$, pure responder counts, conditional payoffs, and reward conservation.
- `Papers.arxiv_2408_02410.subSimplex`, `Papers.arxiv_2408_02410.rejectProb`,
  `Papers.arxiv_2408_02410.simplexSet`, `Papers.arxiv_2408_02410.responderSubStrategySet`,
  `Papers.arxiv_2408_02410.responderSimplexStrategySet`: mixed responder strategy spaces and
  bridge to `Convexity.StdSimplex`.
- `Papers.arxiv_2408_02410.proposerPayoff`,
  `Papers.arxiv_2408_02410.responderWeight`,
  `Papers.arxiv_2408_02410.responderPayoff`,
  `Papers.arxiv_2408_02410.responderWeight_eq_paper_sum`,
  `Papers.arxiv_2408_02410.multilinearPayoff_pureProposerPayoff_eq`,
  `Papers.arxiv_2408_02410.multilinearPayoff_pureResponderPayoff_eq`: expected
  payoffs, combinatorial weights, and probabilistic expectation bridge.

## Source correspondence

Anchored to `main.tex` and `supplementary.tex`
(`arXiv:2408.02410v1`):
- `\label{sec:model}`: `offerSet`, `IsValidOfferProfile`, `responderCount`, `pureProposerPayoff`,
  `pureResponderPayoff`, `pure_total_payoff_eq`, `subSimplex`, `rejectProb`, `simplexSet`,
  `responderSubStrategySet`, `responderSimplexStrategySet`.
- `\label{sec:generalPR}` and `\label{eq:appendix_system_R}`: `proposerPayoff`, `responderWeight`,
  `responderPayoff`, `responderWeight_eq_sum_powerset`, `responderWeight_eq_paper_sum`,
  `optionWeight`, `sum_optionWeight_pureProposerPayoff_eq`,
  `multilinearPayoff_pureProposerPayoff_eq`, `multilinearPayoff_pureResponderPayoff_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_02410

/-! ### 1. Offer Space and Pure/Mixed Responder Strategies -/

section OfferAndPurePayoffs

/-- The feasible set $[0, 1]^K$ of first-stage proposer offer profiles. -/
def offerSet (K : ℕ) : Set (Fin K → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional equality for `offerSet`. -/
theorem offerSet_def (K : ℕ) : offerSet K = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := rfl

@[simp, grind =]
theorem mem_offerSet_iff {K : ℕ} {s : Fin K → ℝ} : s ∈ offerSet K ↔ ∀ i, 0 ≤ s i ∧ s i ≤ 1 := by
  simp only [offerSet, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]

/-- Predicate stating that every proposer's offer $s_i$ lies in $[0, 1]$. -/
def IsValidOfferProfile {K : ℕ} (s : Fin K → ℝ) : Prop := ∀ i, s i ∈ Set.Icc (0 : ℝ) 1

/-- Definitional equality for `IsValidOfferProfile`. -/
theorem isValidOfferProfile_def {K : ℕ} (s : Fin K → ℝ) :
    IsValidOfferProfile s = ∀ i, s i ∈ Set.Icc (0 : ℝ) 1 := rfl

@[simp, grind =]
theorem isValidOfferProfile_iff_mem_offerSet {K : ℕ} {s : Fin K → ℝ} :
    IsValidOfferProfile s ↔ s ∈ offerSet K := by
  simp only [IsValidOfferProfile, Set.mem_Icc, mem_offerSet_iff]

/-- Zero offers form a valid offer profile in $[0, 1]^K$. -/
theorem zero_mem_offerSet (K : ℕ) : (0 : Fin K → ℝ) ∈ offerSet K := by
  simp only [mem_offerSet_iff, Pi.zero_apply, le_refl, zero_le_one, and_self, implies_true]

/-- Updating one proposer's offer inside $[0, 1]$ preserves membership in `offerSet K`. -/
theorem update_mem_offerSet {K : ℕ} {s : Fin K → ℝ} (hs : s ∈ offerSet K) (k : Fin K)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Function.update s k x ∈ offerSet K := by
  rw [mem_offerSet_iff]; intro j
  by_cases hjk : j = k
  · subst hjk; simp only [Function.update_self]; exact ⟨hx0, hx1⟩
  · simp only [Function.update_of_ne hjk]; exact mem_offerSet_iff.mp hs j

/-- Number $N_{R,i}(a)$ of responders selecting proposer $i$ under pure choice profile `a`. -/
def responderCount {K L : ℕ} (a : Fin L → Option (Fin K)) (i : Fin K) : ℕ :=
  (Finset.univ.filter fun l : Fin L ↦ a l = some i).card

/-- Definitional equality for `responderCount`. -/
theorem responderCount_def {K L : ℕ} (a : Fin L → Option (Fin K)) (i : Fin K) :
    responderCount a i = (Finset.univ.filter fun l : Fin L ↦ a l = some i).card := rfl

/-- If responder $l$ chooses proposer $i$, then at least one responder chooses proposer $i$. -/
theorem one_le_responderCount_of_eq_some {K L : ℕ} {a : Fin L → Option (Fin K)} {l : Fin L}
    {i : Fin K} (h : a l = some i) : 1 ≤ responderCount a i :=
  Finset.one_le_card.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩⟩

/-- If responder $l$ chooses proposer $i$, then $(N_{R,i}(a) : \mathbb{R}) > 0$. -/
theorem responderCount_cast_pos_of_eq_some {K L : ℕ} {a : Fin L → Option (Fin K)} {l : Fin L}
    {i : Fin K} (h : a l = some i) : (0 : ℝ) < (responderCount a i : ℝ) := by
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_responderCount_of_eq_some h)

/-- If responder $l$ chooses proposer $i$, then $(N_{R,i}(a) : \mathbb{R}) \ne 0$. -/
theorem responderCount_cast_ne_zero_of_eq_some {K L : ℕ} {a : Fin L → Option (Fin K)} {l : Fin L}
    {i : Fin K} (h : a l = some i) : (responderCount a i : ℝ) ≠ 0 :=
  (responderCount_cast_pos_of_eq_some h).ne'

/-- Upper bound $N_{R,i}(a) \le L$ on the number of responders choosing proposer $i$. -/
theorem responderCount_le {K L : ℕ} (a : Fin L → Option (Fin K)) (i : Fin K) :
    responderCount a i ≤ L := by
  simpa only [responderCount_def, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun l ↦ a l = some i)

/-- Realized payoff of proposer $i$ under offer profile $s$ and pure responder profile $a$. -/
noncomputable def pureProposerPayoff {K L : ℕ} (s : Fin K → ℝ) (a : Fin L → Option (Fin K))
    (i : Fin K) : ℝ := if 1 ≤ responderCount a i then 1 - s i else 0

/-- Definitional equality for `pureProposerPayoff`. -/
theorem pureProposerPayoff_def {K L : ℕ} (s : Fin K → ℝ) (a : Fin L → Option (Fin K)) (i : Fin K) :
    pureProposerPayoff s a i = if 1 ≤ responderCount a i then 1 - s i else 0 := rfl

@[simp, grind =]
theorem pureProposerPayoff_apply {K L : ℕ} (s : Fin K → ℝ) (a : Fin L → Option (Fin K))
    (i : Fin K) :
    pureProposerPayoff s a i = if 1 ≤ responderCount a i then 1 - s i else 0 := rfl

/-- Conditional expected payoff of responder $l$ under pure responder choice profile $a$. -/
noncomputable def pureResponderPayoff {K L : ℕ} (s : Fin K → ℝ) (a : Fin L → Option (Fin K))
    (l : Fin L) : ℝ := match a l with | none => 0 | some i => s i / (responderCount a i : ℝ)

/-- Definitional equality for `pureResponderPayoff`. -/
theorem pureResponderPayoff_def {K L : ℕ} (s : Fin K → ℝ) (a : Fin L → Option (Fin K))
    (l : Fin L) : pureResponderPayoff s a l =
      match a l with | none => 0 | some i => s i / (responderCount a i : ℝ) := rfl

/-- Responder $l$ earns $0$ when rejecting all offers (`a l = none`). -/
theorem pureResponderPayoff_of_eq_none {K L : ℕ} (s : Fin K → ℝ) {a : Fin L → Option (Fin K)}
    {l : Fin L} (h : a l = none) : pureResponderPayoff s a l = 0 := by
  simp only [pureResponderPayoff, h]

/-- Responder $l$ earns conditional expectation $s_i / N_{R,i}(a)$ when `a l = some i`. -/
theorem pureResponderPayoff_of_eq_some {K L : ℕ} (s : Fin K → ℝ) {a : Fin L → Option (Fin K)}
    {l : Fin L} {i : Fin K} (h : a l = some i) :
    pureResponderPayoff s a l = s i / (responderCount a i : ℝ) := by
  simp only [pureResponderPayoff, h]

/-- Sum of realized responder payoffs equals the sum of offers $s_i$ over chosen proposers $i$. -/
theorem sum_pureResponderPayoff_eq {K L : ℕ} (s : Fin K → ℝ) (a : Fin L → Option (Fin K)) :
    ∑ l : Fin L, pureResponderPayoff s a l =
      ∑ i : Fin K, if 1 ≤ responderCount a i then s i else 0 := by
  have hrewrite (l : Fin L) : pureResponderPayoff s a l =
      ∑ i : Fin K, if a l = some i then s i / (responderCount a i : ℝ) else 0 := by
    cases hal : a l with
    | none => simp only [pureResponderPayoff_of_eq_none s hal, reduceCtorEq, ↓reduceIte,
        Finset.sum_const_zero]
    | some i₀ =>
      rw [pureResponderPayoff_of_eq_some s hal, Finset.sum_eq_single i₀]
      · simp only [↓reduceIte]
      · intro j _ hji₀; simp only [Option.some.injEq, hji₀.symm, ↓reduceIte]
      · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
  simp_rw [hrewrite]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← responderCount_def]
  by_cases hpos : 1 ≤ responderCount a i
  · simp only [hpos, ↓reduceIte]
    exact mul_div_cancel₀ (s i) (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hpos)
  · have hzero : responderCount a i = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hpos)
    simp only [hpos, ↓reduceIte]; simp only [hzero, Nat.cast_zero, zero_mul]

/-- Conservation of split rewards: total realized proposer and responder payoffs equal the number of
proposers chosen by at least one responder. -/
theorem pure_total_payoff_eq {K L : ℕ} (s : Fin K → ℝ) (a : Fin L → Option (Fin K)) :
    (∑ i : Fin K, if 1 ≤ responderCount a i then (1 : ℝ) else 0) =
      (∑ i : Fin K, pureProposerPayoff s a i) + ∑ l : Fin L, pureResponderPayoff s a l := by
  rw [sum_pureResponderPayoff_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [pureProposerPayoff_apply]; split_ifs <;> ring

end OfferAndPurePayoffs

section MixedStrategySpaces

/-- Sub-simplex $\{q \in \mathbb{R}^K \mid \forall i,\, 0 \le q_i \land \sum_i q_i \le 1\}$. -/
def subSimplex (K : ℕ) : Set (Fin K → ℝ) := {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i ≤ 1}

/-- Definitional equality for `subSimplex`. -/
theorem subSimplex_def (K : ℕ) : subSimplex K = {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i ≤ 1} := rfl

@[simp, grind =]
theorem mem_subSimplex_iff {K : ℕ} {q : Fin K → ℝ} :
    q ∈ subSimplex K ↔ (∀ i, 0 ≤ q i) ∧ ∑ i, q i ≤ 1 := Iff.rfl

/-- Rejection probability $1 - \sum_{i=1}^K q_i$ of a sub-simplex strategy $q$. -/
def rejectProb {K : ℕ} (q : Fin K → ℝ) : ℝ := 1 - ∑ i, q i

/-- Definitional equality for `rejectProb`. -/
theorem rejectProb_def {K : ℕ} (q : Fin K → ℝ) : rejectProb q = 1 - ∑ i, q i := rfl

@[simp, grind =]
theorem rejectProb_apply {K : ℕ} (q : Fin K → ℝ) : rejectProb q = 1 - ∑ i, q i := rfl

/-- Coordinatewise upper bound $q_i \le 1$ for $q \in \mathrm{subSimplex}\,K$. -/
theorem apply_le_one_of_mem_subSimplex {K : ℕ} {q : Fin K → ℝ} (hq : q ∈ subSimplex K)
    (i : Fin K) : q i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hq.1 j) (Finset.mem_univ i)).trans hq.2

/-- Nonnegativity of `rejectProb q` for $q \in \mathrm{subSimplex}\,K$. -/
theorem rejectProb_nonneg_of_mem_subSimplex {K : ℕ} {q : Fin K → ℝ} (hq : q ∈ subSimplex K) :
    0 ≤ rejectProb q := by simp only [rejectProb_apply, sub_nonneg, hq.2]

/-- Pure rejection `0` belongs to `subSimplex K`. -/
theorem zero_mem_subSimplex (K : ℕ) : (0 : Fin K → ℝ) ∈ subSimplex K := by
  simp only [mem_subSimplex_iff, Pi.zero_apply, le_refl, Finset.sum_const_zero, zero_le_one,
    implies_true, and_self]

private lemma sum_pi_single_one {K : ℕ} (i : Fin K) : ∑ j : Fin K, Pi.single i (1 : ℝ) j = 1 := by
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
  · intro j _ hji; simp only [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Coordinate unit vector `Pi.single i 1` belongs to `subSimplex K`. -/
theorem single_mem_subSimplex {K : ℕ} (i : Fin K) : Pi.single i (1 : ℝ) ∈ subSimplex K := by
  refine ⟨fun j ↦ ?_, (sum_pi_single_one i).le⟩
  by_cases hji : j = i
  · subst hji; simp only [Pi.single_eq_same, zero_le_one]
  · simp only [Pi.single_eq_of_ne hji, le_refl]

/-- If $q \in \mathrm{subSimplex}\,K$ satisfies $q_i = 1$, then $q_j = 0$ for every $j \ne i$. -/
theorem eq_zero_of_mem_subSimplex_of_eq_one {K : ℕ} {q : Fin K → ℝ} (hq : q ∈ subSimplex K)
    {i j : Fin K} (hi : q i = 1) (hji : j ≠ i) : q j = 0 := by
  have hpair : q i + q j ≤ ∑ k, q k := by
    rw [← Finset.sum_pair hji.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hq.1 k
  linarith [hq.2, hq.1 j]

/-- Standard probability simplex $\{q \in \mathbb{R}^K \mid \forall i,\, 0 \le q_i \land
\sum_i q_i = 1\}$ of non-rejecting mixed responder strategies. -/
def simplexSet (K : ℕ) : Set (Fin K → ℝ) := {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}

/-- Definitional equality for `simplexSet`. -/
theorem simplexSet_def (K : ℕ) : simplexSet K = {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1} := rfl

@[simp, grind =]
theorem mem_simplexSet_iff {K : ℕ} {q : Fin K → ℝ} :
    q ∈ simplexSet K ↔ (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 := Iff.rfl

/-- Every non-rejecting simplex strategy belongs to `subSimplex K`. -/
theorem simplexSet_subset_subSimplex (K : ℕ) : simplexSet K ⊆ subSimplex K :=
  fun _ hq ↦ ⟨hq.1, hq.2.le⟩

/-- Bridge between `simplexSet K` and `Convexity.StdSimplex ℝ (Fin K)` weight vectors. -/
theorem simplexSet_eq_range_stdSimplex_weights (K : ℕ) :
    simplexSet K = Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ ⇑t.weights) := by
  ext q; rw [mem_simplexSet_iff, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]

/-- Characterization of `simplexSet K` inside `subSimplex K` by vanishing rejection probability. -/
theorem mem_simplexSet_iff_mem_subSimplex_and_rejectProb_eq_zero {K : ℕ} {q : Fin K → ℝ} :
    q ∈ simplexSet K ↔ q ∈ subSimplex K ∧ rejectProb q = 0 := by
  simp only [mem_simplexSet_iff, mem_subSimplex_iff, rejectProb_apply, sub_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.symm⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2.symm⟩⟩

/-- Coordinate unit vector `Pi.single i 1` belongs to `simplexSet K`. -/
theorem single_mem_simplexSet {K : ℕ} (i : Fin K) : Pi.single i (1 : ℝ) ∈ simplexSet K :=
  ⟨(single_mem_subSimplex i).1, sum_pi_single_one i⟩

/-- Set of $L$-responder mixed strategy profiles allowing rejection (`subSimplex K`). -/
def responderSubStrategySet (K L : ℕ) : Set (Fin L → Fin K → ℝ) :=
  Set.pi Set.univ fun _ ↦ subSimplex K

/-- Definitional equality for `responderSubStrategySet`. -/
theorem responderSubStrategySet_def (K L : ℕ) :
    responderSubStrategySet K L = Set.pi Set.univ fun _ ↦ subSimplex K := rfl

@[simp, grind =]
theorem mem_responderSubStrategySet_iff {K L : ℕ} {p : Fin L → Fin K → ℝ} :
    p ∈ responderSubStrategySet K L ↔ ∀ l, p l ∈ subSimplex K := by
  simp only [responderSubStrategySet, Set.mem_pi, Set.mem_univ, forall_const]

/-- Set of $L$-responder non-rejecting mixed strategy profiles (`simplexSet K`). -/
def responderSimplexStrategySet (K L : ℕ) : Set (Fin L → Fin K → ℝ) :=
  Set.pi Set.univ fun _ ↦ simplexSet K

/-- Definitional equality for `responderSimplexStrategySet`. -/
theorem responderSimplexStrategySet_def (K L : ℕ) :
    responderSimplexStrategySet K L = Set.pi Set.univ fun _ ↦ simplexSet K := rfl

@[simp, grind =]
theorem mem_responderSimplexStrategySet_iff {K L : ℕ} {p : Fin L → Fin K → ℝ} :
    p ∈ responderSimplexStrategySet K L ↔ ∀ l, p l ∈ simplexSet K := by
  simp only [responderSimplexStrategySet, Set.mem_pi, Set.mem_univ, forall_const]

/-- Every non-rejecting responder profile belongs to `responderSubStrategySet K L`. -/
theorem responderSimplexStrategySet_subset_responderSubStrategySet (K L : ℕ) :
    responderSimplexStrategySet K L ⊆ responderSubStrategySet K L :=
  fun _ hp l _ ↦ simplexSet_subset_subSimplex K (hp l trivial)

/-- Bounds $0 \le \prod_{l=1}^L (1 - p_{l,i}) \le 1$ for
$p \in \mathrm{responderSubStrategySet}\,K\,L$. -/
theorem prod_one_sub_bounds {K L : ℕ} {p : Fin L → Fin K → ℝ}
    (hp : p ∈ responderSubStrategySet K L) (i : Fin K) :
    0 ≤ (∏ l : Fin L, (1 - p l i)) ∧ (∏ l : Fin L, (1 - p l i)) ≤ 1 := by
  have h0 : ∀ l ∈ (Finset.univ : Finset (Fin L)), 0 ≤ 1 - p l i := fun l _ ↦ by
    linarith [apply_le_one_of_mem_subSimplex (mem_responderSubStrategySet_iff.mp hp l) i]
  exact ⟨Finset.prod_nonneg h0, Finset.prod_le_one₀ h0 fun l _ ↦ by
    linarith [(mem_responderSubStrategySet_iff.mp hp l).1 i]⟩

end MixedStrategySpaces

/-! ### 2. Expected Payoffs, Combinatorial Weights, and Probabilistic Bridge -/

section ExpectedPayoffsAndBridge

/-- Expected payoff $\Pi_{P,i}(s, p)$ of proposer $i$ under offer profile $s$ and strategy $p$. -/
def proposerPayoff {K L : ℕ} (s : Fin K → ℝ) (p : Fin L → Fin K → ℝ) (i : Fin K) : ℝ :=
  (1 - s i) * (1 - ∏ l : Fin L, (1 - p l i))

/-- Definitional equality for `proposerPayoff`. -/
theorem proposerPayoff_def {K L : ℕ} (s : Fin K → ℝ) (p : Fin L → Fin K → ℝ) (i : Fin K) :
    proposerPayoff s p i = (1 - s i) * (1 - ∏ l : Fin L, (1 - p l i)) := rfl

@[simp, grind =]
theorem proposerPayoff_apply {K L : ℕ} (s : Fin K → ℝ) (p : Fin L → Fin K → ℝ) (i : Fin K) :
    proposerPayoff s p i = (1 - s i) * (1 - ∏ l : Fin L, (1 - p l i)) := rfl

/-- Combinatorial tie-breaking weight $W_{l,i}(p)$ for responder $l$ choosing proposer $i$. -/
noncomputable def responderWeight {K L : ℕ} (p : Fin L → Fin K → ℝ) (l : Fin L) (i : Fin K) : ℝ :=
  ∑ S ∈ (Finset.univ.erase l).powerset,
    (1 / ((S.card : ℝ) + 1)) * (∏ k ∈ S, p k i) * ∏ k ∈ (Finset.univ.erase l) \ S, (1 - p k i)

/-- Definitional powerset-sum formula for `responderWeight`. -/
theorem responderWeight_def {K L : ℕ} (p : Fin L → Fin K → ℝ) (l : Fin L) (i : Fin K) :
    responderWeight p l i = ∑ S ∈ (Finset.univ.erase l).powerset,
      (1 / ((S.card : ℝ) + 1)) * (∏ k ∈ S, p k i) *
        ∏ k ∈ (Finset.univ.erase l) \ S, (1 - p k i) := rfl

/-- Explicit powerset expansion of `responderWeight`. -/
theorem responderWeight_eq_sum_powerset {K L : ℕ} (p : Fin L → Fin K → ℝ) (l : Fin L) (i : Fin K) :
    responderWeight p l i = ∑ S ∈ (Finset.univ.erase l).powerset,
      (1 / ((S.card : ℝ) + 1)) * (∏ k ∈ S, p k i) *
        ∏ k ∈ (Finset.univ.erase l) \ S, (1 - p k i) := rfl

/-- Equivalence between `responderWeight p l i` and the binary-vector sum over
$j \in \{1, \dots, L\}$ and indicator vectors $\alpha \in \{0, 1\}^L$ with $\|\alpha\|_1 = j$ and
$\alpha_l = 1$. -/
theorem responderWeight_eq_paper_sum {K L : ℕ} (p : Fin L → Fin K → ℝ) (l : Fin L) (i : Fin K) :
    responderWeight p l i =
      ∑ j ∈ Finset.Icc 1 L, (1 / (j : ℝ)) *
        ∑ α ∈ Finset.univ.filter (fun α : Fin L → Fin 2 ↦
            (∑ k, (α k : ℕ)) = j ∧ (α l : ℕ) = 1),
          ∏ k ∈ Finset.univ.erase l,
            p k i ^ (α k : ℕ) * (1 - p k i) ^ (1 - (α k : ℕ)) := by
  have hpow : ∀ S ∈ (Finset.univ.erase l).powerset, S.card + 1 ∈ Finset.Icc 1 L := by
    intro S hS
    have hcard := Finset.card_le_card (Finset.mem_powerset.mp hS)
    have herase : (Finset.univ.erase l).card + 1 = L := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_erase_add_one (Finset.mem_univ l)
    rw [Finset.mem_Icc]; omega
  rw [responderWeight_def, ← Finset.sum_fiberwise_of_maps_to hpow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_bij (fun S _ k ↦ if k = l ∨ k ∈ S then (1 : Fin 2) else 0)
    (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ hα ↦ ?_) (fun α hα ↦ ?_) (fun S hS ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    refine ⟨Finset.mem_univ _, ?_, by simp only [true_or, ↓reduceIte, Fin.val_one]⟩
    have hlS : l ∉ S := fun hl ↦ (Finset.mem_erase.mp (hS.1 hl)).1 rfl
    have hval : (∑ k : Fin L, (((if k = l ∨ k ∈ S then (1 : Fin 2) else 0) : Fin 2) : ℕ)) =
        ∑ k : Fin L, if k = l ∨ k ∈ S then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl
    rw [hval, ← Finset.sum_filter,
      show (Finset.univ.filter fun k : Fin L ↦ k = l ∨ k ∈ S) = insert l S by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert],
      Finset.sum_insert hlS, Finset.sum_const, smul_eq_mul, mul_one, add_comm]
    exact hS.2
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
    ext k; constructor <;> intro hk
    · have hfun := congrFun hα k
      by_contra hk₂
      simp only [(Finset.mem_erase.mp (hS₁.1 hk)).1, false_or, hk, hk₂, ↓reduceIte, one_ne_zero]
        at hfun
    · have hfun := congrFun hα k
      by_contra hk₁
      simp only [(Finset.mem_erase.mp (hS₂.1 hk)).1, false_or, hk₁, hk, ↓reduceIte, zero_ne_one]
        at hfun
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
    obtain ⟨hsum, hαl⟩ := hα
    let S : Finset (Fin L) := (Finset.univ.erase l).filter fun k ↦ (α k : ℕ) = 1
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩, ?_⟩
    · have hsplit : (∑ k : Fin L, (α k : ℕ)) = (α l : ℕ) + ∑ k ∈ Finset.univ.erase l, (α k : ℕ) :=
        by rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ l)]
      have hrest : ∑ k ∈ Finset.univ.erase l, (α k : ℕ) = S.card := by
        rw [show (∑ k ∈ Finset.univ.erase l, (α k : ℕ)) =
          ∑ k ∈ Finset.univ.erase l, if (α k : ℕ) = 1 then 1 else 0 from
          Finset.sum_congr rfl fun k _ ↦ by
            rcases Fin.eq_zero_or_eq_succ (α k) with hk0 | ⟨x, hx⟩
            · simp [hk0]
            · rw [Fin.eq_zero x] at hx; simp [hx],
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    · funext k; apply Fin.ext
      by_cases hkl : k = l
      · subst hkl; simpa only [true_or, ↓reduceIte, Fin.val_one] using hαl.symm
      · rcases Fin.eq_zero_or_eq_succ (α k) with hk0 | ⟨x, hx⟩
        · simp [S, hkl, hk0]
        · rw [Fin.eq_zero x] at hx; simp [S, hkl, hx]
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    have hj_eq : ((S.card : ℝ) + 1) = (j : ℝ) := by exact_mod_cast hS.2
    rw [hj_eq, mul_assoc]; congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase l) (fun k ↦ k ∈ S)]
    congr 1
    · rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS.1]
      exact Finset.prod_congr rfl fun k hk ↦ by
        simp only [(Finset.mem_erase.mp (hS.1 hk)).1, false_or, hk, ↓reduceIte, Fin.val_one,
          pow_one, Nat.sub_self, pow_zero, mul_one]
    · rw [show (Finset.univ.erase l).filter (fun k ↦ k ∉ S) = (Finset.univ.erase l) \ S by
        ext k; simp only [Finset.mem_filter, Finset.mem_sdiff]]
      exact Finset.prod_congr rfl fun k hk ↦ by
        simp only [(Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).1, false_or,
          (Finset.mem_sdiff.mp hk).2, ↓reduceIte, Fin.val_zero, pow_zero, Nat.sub_zero, pow_one,
          one_mul]

/-- `responderWeight p l i` does not depend on responder $l$'s own strategy $p_l$. -/
@[simp]
theorem responderWeight_update_self {K L : ℕ} (p : Fin L → Fin K → ℝ) (l : Fin L)
    (q : Fin K → ℝ) (i : Fin K) :
    responderWeight (Function.update p l q) l i = responderWeight p l i := by
  simp only [responderWeight_def]; refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  rw [show (∏ k ∈ S, Function.update p l q k i) = ∏ k ∈ S, p k i from
      Finset.prod_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp (hS hk)).1],
    show (∏ k ∈ (Finset.univ.erase l) \ S, (1 - Function.update p l q k i)) =
        ∏ k ∈ (Finset.univ.erase l) \ S, (1 - p k i) from
      Finset.prod_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).1]]

private lemma sum_powerset_prod_mul_one_sub {α : Type*} [DecidableEq α] (A : Finset α)
    (x : α → ℝ) : ∑ S ∈ A.powerset, (∏ k ∈ S, x k) * (∏ k ∈ A \ S, (1 - x k)) = 1 := by
  have hprod := Finset.prod_add x (fun k ↦ 1 - x k) A
  simp only [add_sub_cancel, Finset.prod_const_one] at hprod; exact hprod.symm

/-- Lower bound $1 / L \le W_{l,i}(p)$ for $p \in \mathrm{responderSubStrategySet}\,K\,L$. -/
theorem one_div_le_responderWeight {K L : ℕ} {p : Fin L → Fin K → ℝ}
    (hp : p ∈ responderSubStrategySet K L) (l : Fin L) (i : Fin K) :
    1 / (L : ℝ) ≤ responderWeight p l i := by
  rw [show 1 / (L : ℝ) = ∑ S ∈ (Finset.univ.erase l).powerset,
      (1 / (L : ℝ)) * ((∏ k ∈ S, p k i) * ∏ k ∈ (Finset.univ.erase l) \ S, (1 - p k i)) by
    rw [← Finset.mul_sum, sum_powerset_prod_mul_one_sub, mul_one], responderWeight_def]
  refine Finset.sum_le_sum fun S hS ↦ ?_; rw [mul_assoc]
  have hcard : S.card + 1 ≤ L := by
    have hc := Finset.card_le_card (Finset.mem_powerset.mp hS)
    have he : (Finset.univ.erase l).card + 1 = L := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_erase_add_one (Finset.mem_univ l)
    omega
  exact mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hcard))
    (mul_nonneg (Finset.prod_nonneg fun k _ ↦ (hp k trivial).1 i)
      (Finset.prod_nonneg fun k _ ↦ by linarith [apply_le_one_of_mem_subSimplex (hp k trivial) i]))

/-- Upper bound $W_{l,i}(p) \le 1$ when $p \in \mathrm{responderSubStrategySet}\,K\,L$. -/
theorem responderWeight_le_one {K L : ℕ} {p : Fin L → Fin K → ℝ}
    (hp : p ∈ responderSubStrategySet K L) (l : Fin L) (i : Fin K) :
    responderWeight p l i ≤ 1 := by
  rw [← sum_powerset_prod_mul_one_sub (Finset.univ.erase l) (fun k ↦ p k i), responderWeight_def]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  have hdiv : 1 / ((S.card : ℝ) + 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
  simpa only [mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hdiv
    (mul_nonneg (Finset.prod_nonneg fun k _ ↦ (hp k trivial).1 i)
      (Finset.prod_nonneg fun k _ ↦ by linarith [apply_le_one_of_mem_subSimplex (hp k trivial) i]))

/-- Strict positivity $0 < W_{l,i}(p)$ for $p \in \mathrm{responderSubStrategySet}\,K\,L$. -/
theorem responderWeight_pos {K L : ℕ} {p : Fin L → Fin K → ℝ}
    (hp : p ∈ responderSubStrategySet K L) (l : Fin L) (i : Fin K) :
    0 < responderWeight p l i := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by have := l.isLt; omega : 1 ≤ L)
  exact (by positivity : (0 : ℝ) < 1 / (L : ℝ)).trans_le (one_div_le_responderWeight hp l i)

@[simp]
theorem responderWeight_one_right {K : ℕ} (p : Fin 1 → Fin K → ℝ) (l : Fin 1) (i : Fin K) :
    responderWeight p l i = 1 := by
  rw [responderWeight_def, show (Finset.univ : Finset (Fin 1)).erase l = ∅ by
    ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
      not_ne_iff]; exact Subsingleton.elim k l, Finset.powerset_empty, Finset.sum_singleton]
  norm_num

/-- Expected payoff $\Pi_{R,l}(s, p) = \sum_{i=1}^K s_i W_{l,i}(p) p_{l,i}$ of responder $l$. -/
noncomputable def responderPayoff {K L : ℕ} (s : Fin K → ℝ) (p : Fin L → Fin K → ℝ)
    (l : Fin L) : ℝ := ∑ i : Fin K, s i * responderWeight p l i * p l i

/-- Definitional equality for `responderPayoff`. -/
theorem responderPayoff_def {K L : ℕ} (s : Fin K → ℝ) (p : Fin L → Fin K → ℝ) (l : Fin L) :
    responderPayoff s p l = ∑ i : Fin K, s i * responderWeight p l i * p l i := rfl

@[simp, grind =]
theorem responderPayoff_apply {K L : ℕ} (s : Fin K → ℝ) (p : Fin L → Fin K → ℝ) (l : Fin L) :
    responderPayoff s p l = ∑ i : Fin K, s i * responderWeight p l i * p l i := rfl

/-- Updating responder $l$'s own strategy replaces only the linear weight $q_i$ in `responderPayoff`
without changing `responderWeight`. -/
theorem responderPayoff_update_self {K L : ℕ} (s : Fin K → ℝ) (p : Fin L → Fin K → ℝ)
    (l : Fin L) (q : Fin K → ℝ) :
    responderPayoff s (Function.update p l q) l =
      ∑ i : Fin K, s i * responderWeight p l i * q i := by
  simp only [responderPayoff_apply, responderWeight_update_self, Function.update_self]

/-- At the zero offer profile, every responder receives zero expected payoff. -/
theorem responderPayoff_zero {K L : ℕ} (p : Fin L → Fin K → ℝ) (l : Fin L) :
    responderPayoff (0 : Fin K → ℝ) p l = 0 := by
  simp only [responderPayoff_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- Lift of a sub-simplex strategy $q$ to a probability distribution on `Option (Fin K)`. -/
def optionWeight {K : ℕ} (q : Fin K → ℝ) : Option (Fin K) → ℝ
  | none => rejectProb q
  | some i => q i

@[simp, grind =]
theorem optionWeight_none {K : ℕ} (q : Fin K → ℝ) : optionWeight q none = 1 - ∑ i, q i := rfl

@[simp, grind =]
theorem optionWeight_some {K : ℕ} (q : Fin K → ℝ) (i : Fin K) : optionWeight q (some i) = q i := rfl

/-- The lifted weights `optionWeight q` over `Option (Fin K)` always sum to $1$. -/
theorem sum_optionWeight {K : ℕ} (q : Fin K → ℝ) :
    ∑ c : Option (Fin K), optionWeight q c = 1 := by
  rw [Fintype.sum_option]; simp only [optionWeight_none, optionWeight_some, sub_add_cancel]

private lemma sum_fiber_chooser_set {K L : ℕ} (p : Fin L → Fin K → ℝ) (i : Fin K)
    (T : Finset (Fin L)) :
    (∑ a ∈ Finset.univ.filter (fun a : Fin L → Option (Fin K) ↦
        (Finset.univ.filter fun k ↦ a k = some i) = T),
      ∏ k : Fin L, optionWeight (p k) (a k)) =
      (∏ k ∈ T, p k i) * ∏ k ∈ Finset.univ \ T, (1 - p k i) := by
  let P : Fin L → Finset (Option (Fin K)) :=
    fun k ↦ if k ∈ T then {some i} else Finset.univ.erase (some i)
  have hset : Finset.univ.filter (fun a : Fin L → Option (Fin K) ↦
      (Finset.univ.filter fun k ↦ a k = some i) = T) = Fintype.piFinset P := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, P]
    refine ⟨fun ha k ↦ ?_, fun ha ↦ ?_⟩
    · rw [← ha]; by_cases hk : a k = some i <;> simp [hk]
    · ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hkT : k ∈ T
      · have hmem := ha k; simp only [hkT, ↓reduceIte, Finset.mem_singleton] at hmem
        simp [hkT, hmem]
      · have hmem := ha k; simp only [hkT, ↓reduceIte, Finset.mem_erase] at hmem
        simp [hkT, hmem.1]
  rw [hset, ← Finset.prod_univ_sum P (fun k c ↦ optionWeight (p k) c),
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k ↦ k ∈ T)]
  congr 1
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.prod_congr rfl fun k hk ↦ by
      simp only [P, hk, ↓reduceIte, Finset.sum_singleton, optionWeight_some]
  · rw [show Finset.univ.filter (fun k ↦ k ∉ T) = Finset.univ \ T by
      ext k; simp only [Finset.mem_filter, Finset.mem_sdiff]]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [P, (Finset.mem_sdiff.mp hk).2, ↓reduceIte]
    have h := Finset.add_sum_erase Finset.univ (optionWeight (p k)) (Finset.mem_univ (some i))
    rw [sum_optionWeight, optionWeight_some] at h; linarith

/-- **Probabilistic bridge for proposers (explicit product expectation)**: the expected value of
the stage-game realized proposer payoff `pureProposerPayoff s a i` over pure responder choice
profiles $a : \mathrm{Fin}\,L \to \mathrm{Option}\,(\mathrm{Fin}\,K)$ under independent responder
distributions `optionWeight (p l)` equals `proposerPayoff s p i`. -/
theorem sum_optionWeight_pureProposerPayoff_eq {K L : ℕ} (s : Fin K → ℝ)
    (p : Fin L → Fin K → ℝ) (i : Fin K) :
    (∑ a : Fin L → Option (Fin K), (∏ l : Fin L, optionWeight (p l) (a l)) *
      pureProposerPayoff s a i) = proposerPayoff s p i := by
  rw [proposerPayoff_apply]
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun a : Fin L → Option (Fin K) ↦ 1 ≤ responderCount a i)
    (fun a ↦ ∏ l : Fin L, optionWeight (p l) (a l))
  have htot : (∑ a : Fin L → Option (Fin K), ∏ l : Fin L, optionWeight (p l) (a l)) = 1 := by
    rw [← Fintype.prod_sum]; simp only [sum_optionWeight, Finset.prod_const_one]
  have h0_val :
      (∑ a ∈ Finset.univ.filter (fun a : Fin L → Option (Fin K) ↦ ¬ 1 ≤ responderCount a i),
        ∏ l : Fin L, optionWeight (p l) (a l)) = ∏ l : Fin L, (1 - p l i) := by
    rw [show Finset.univ.filter (fun a : Fin L → Option (Fin K) ↦ ¬ 1 ≤ responderCount a i) =
        Finset.univ.filter (fun a ↦ (Finset.univ.filter fun k ↦ a k = some i) = ∅) by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, responderCount_def, not_le,
        Nat.lt_one_iff, Finset.card_eq_zero], sum_fiber_chooser_set p i ∅]
    simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a : Fin L → Option (Fin K) ↦ 1 ≤ responderCount a i),
    Finset.sum_eq_zero (s := Finset.univ.filter fun a ↦ ¬ 1 ≤ responderCount a i) (fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [pureProposerPayoff_apply, ha, ↓reduceIte, mul_zero]),
    add_zero,
    show (∑ a ∈ Finset.univ.filter (fun a ↦ 1 ≤ responderCount a i),
        (∏ l, optionWeight (p l) (a l)) * pureProposerPayoff s a i) =
      (∑ a ∈ Finset.univ.filter (fun a ↦ 1 ≤ responderCount a i),
        ∏ l, optionWeight (p l) (a l)) * (1 - s i) by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [pureProposerPayoff_apply, ha, ↓reduceIte],
    show (∑ a ∈ Finset.univ.filter (fun a ↦ 1 ≤ responderCount a i),
        ∏ l : Fin L, optionWeight (p l) (a l)) = 1 - ∏ l : Fin L, (1 - p l i) by
      linarith [hpart, htot, h0_val],
    mul_comm]

/-- Stage-2 action family for the $(K + L)$-player stage game under fixed stage-1 offers:
each proposer `Sum.inl i` has trivial stage-2 action `PUnit` and each responder `Sum.inr l`
chooses `Option (Fin K)`. -/
abbrev StageTwoAction (K L : ℕ) : Fin K ⊕ Fin L → Type
  | Sum.inl _ => PUnit
  | Sum.inr _ => Option (Fin K)

/-- Fintype instance on `StageTwoAction K L q`. -/
instance instFintypeStageTwoAction {K L : ℕ} (q : Fin K ⊕ Fin L) :
    Fintype (StageTwoAction K L q) := by
  cases q
  · exact PUnit.fintype
  · infer_instance

/-- **Probabilistic bridge for proposers (`multilinearPayoff` form)**: in the $(K + L)$-player
stage-2 game with action family `StageTwoAction K L`, the multilinear expected payoff of proposer
`Sum.inl i` under `optionWeight` equals `proposerPayoff s p i`. -/
theorem multilinearPayoff_pureProposerPayoff_eq {K L : ℕ} (s : Fin K → ℝ)
    (p : Fin L → Fin K → ℝ) (i : Fin K) :
    GameTheory.multilinearPayoff (A := StageTwoAction K L)
      (fun q a ↦ Sum.casesOn q
        (fun i' ↦ pureProposerPayoff s (fun l ↦ a (Sum.inr l)) i')
        (fun l ↦ pureResponderPayoff s (fun l' ↦ a (Sum.inr l')) l))
      (Sum.inl i)
      (fun q ↦ Sum.casesOn q (fun _ _ ↦ 1) (fun l ↦ optionWeight (p l))) =
      proposerPayoff s p i := by
  rw [GameTheory.multilinearPayoff_apply, ← sum_optionWeight_pureProposerPayoff_eq s p i]
  let e : (∀ q : Fin K ⊕ Fin L, StageTwoAction K L q) ≃ (Fin L → Option (Fin K)) :=
    { toFun := fun a l ↦ a (Sum.inr l)
      invFun := fun b q ↦ Sum.casesOn q (fun _ ↦ PUnit.unit) b
      left_inv := fun a ↦ by
        ext q; cases q with | inl _ => exact Subsingleton.elim _ _ | inr _ => rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e _ _ fun a ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Fintype.prod_sum_type, Finset.prod_const_one, one_mul]

/-- **Probabilistic bridge for responders**: the multilinear expected value of `pureResponderPayoff`
under independent mixed responder choices `fun l' ↦ optionWeight (p l')` equals
`responderPayoff s p l`. -/
theorem multilinearPayoff_pureResponderPayoff_eq {K L : ℕ} (s : Fin K → ℝ)
    (p : Fin L → Fin K → ℝ) (l : Fin L) :
    GameTheory.multilinearPayoff (fun l' a ↦ pureResponderPayoff s a l') l
      (fun l' ↦ optionWeight (p l')) = responderPayoff s p l := by
  rw [GameTheory.multilinearPayoff_apply, responderPayoff_apply]
  have hrewrite (a : Fin L → Option (Fin K)) :
      (∏ l', optionWeight (p l') (a l')) * pureResponderPayoff s a l =
        ∑ i : Fin K, if a l = some i then
          (∏ l', optionWeight (p l') (a l')) * (s i / (responderCount a i : ℝ)) else 0 := by
    cases hal : a l with
    | none => simp only [pureResponderPayoff_of_eq_none s hal, mul_zero, reduceCtorEq, ↓reduceIte,
        Finset.sum_const_zero]
    | some i₀ =>
      rw [pureResponderPayoff_of_eq_some s hal, Finset.sum_eq_single i₀]
      · simp only [↓reduceIte]
      · intro j _ hji₀; simp only [Option.some.injEq, hji₀.symm, ↓reduceIte]
      · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
  simp_rw [hrewrite]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  have hmaps : ∀ a ∈ Finset.univ.filter (fun a : Fin L → Option (Fin K) ↦ a l = some i),
      (Finset.univ.erase l).filter (fun k ↦ a k = some i) ∈ (Finset.univ.erase l).powerset :=
    fun _ _ ↦ Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, responderWeight_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS ↦ ?_; rw [Finset.mem_powerset] at hS
  have hlS : l ∉ S := fun hl ↦ (Finset.mem_erase.mp (hS hl)).1 rfl
  have hfiber_eq :
      (Finset.univ.filter (fun a : Fin L → Option (Fin K) ↦ a l = some i)).filter
        (fun a ↦ (Finset.univ.erase l).filter (fun k ↦ a k = some i) = S) =
        Finset.univ.filter (fun a : Fin L → Option (Fin K) ↦
          (Finset.univ.filter fun k ↦ a k = some i) = insert l S) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hal, haS⟩ ↦ ?_, fun ha ↦ ?_⟩
    · ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hkl : k = l
      · subst hkl; simp [hal]
      · rw [← haS]; simp [hkl]
    · have hal : a l = some i := by
        have hm : l ∈ insert l S := Finset.mem_insert_self l S
        rw [← ha] at hm; exact (Finset.mem_filter.mp hm).2
      refine ⟨hal, ?_⟩; ext k
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun ⟨hkl, hak⟩ ↦ ?_, fun hkS ↦ ⟨(Finset.mem_erase.mp (hS hkS)).1, ?_⟩⟩
      · have hm : k ∈ Finset.univ.filter (fun k' ↦ a k' = some i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hak⟩
        rw [ha] at hm; exact (Finset.mem_insert.mp hm).resolve_left hkl
      · have hm : k ∈ insert l S := Finset.mem_insert_of_mem hkS
        rw [← ha] at hm; exact (Finset.mem_filter.mp hm).2
  rw [hfiber_eq, show (∑ a ∈ Finset.univ.filter (fun a : Fin L → Option (Fin K) ↦
        (Finset.univ.filter fun k ↦ a k = some i) = insert l S),
        (∏ l', optionWeight (p l') (a l')) * (s i / (responderCount a i : ℝ))) =
      (∑ a ∈ Finset.univ.filter (fun a : Fin L → Option (Fin K) ↦
        (Finset.univ.filter fun k ↦ a k = some i) = insert l S),
        ∏ l', optionWeight (p l') (a l')) * (s i / ((S.card : ℝ) + 1)) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [responderCount_def, ha, Finset.card_insert_of_notMem hlS]; push_cast; ring,
    sum_fiber_chooser_set p i (insert l S), Finset.prod_insert hlS,
    show Finset.univ \ insert l S = (Finset.univ.erase l) \ S by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, not_or,
        Finset.mem_erase, true_and, and_true]]
  ring

end ExpectedPayoffsAndBridge

end Papers.arxiv_2408_02410
