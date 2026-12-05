module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarel Cohen, Lior Kamma, Aikaterini
   Niklanovits, "A New Approach for Approximating Directed Rooted Networks", arXiv:2407.07543,
   https://arxiv.org/abs/2407.07543. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2407_07543.Defs
public import Papers.arxiv_2407_07543.HittingSetRounding
public import Papers.arxiv_2407_07543.SeparationOracle
public import Papers.arxiv_2407_07543.TIntersecting

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Algorithms and Theorems: Connectivity Augmentation (`th:approxAugm`) and $k$-DST (`th:main`)

This module formalizes Section 2 (`alg:iter`, Observation `main.tex:341`, Lemma `main.tex:344-346`,
Theorem `th:main`) and Section 3 (`alg:gen`, Theorem `th:approxAugm`) of Cohen, Kamma, and
Niklanovits, *"A New Approach for Approximating Directed Rooted Networks"* (`arXiv:2407.07543`),
together with a concrete non-degenerate joint-hypothesis witness.

## Main definitions

* `Papers.arxiv_2407_07543.connAugIters`, `connAugLoopPMF`, `connAugPMF`: Algorithm `alg:gen`
  (`main.tex:563-577`), iteratively pruning $\mathcal{F}^F$ via `strictCoreCoverPMF` while tracking
  accumulated failed rounding trials.
* `Papers.arxiv_2407_07543.kdstLoopPMF`, `kdstPMF`: Algorithm `alg:iter` (`main.tex:324-335`),
  invoking `connAugPMF` $k$ times from $E_0 = \emptyset$.
* `Papers.arxiv_2407_07543.witnessInstance`: concrete 5-vertex directed network with
  $|S| = 2$, $|T| = 2$, $k = 2$, zero terminal out-degree, and strictly positive weights.

## Main results

* `Papers.arxiv_2407_07543.theorem_approxAugm`: Theorem `th:approxAugm` (`main.tex:241-243,
  579-591`), proving zero-error connectivity augmentation feasibility, unconditional
  $32(|S| + 2)(\lfloor \log_2 |T| \rfloor + 1)$ (and $192 |S| \log_2 |T|$ for $|S| \ge 1,
  |T| \ge 2$) approximation, and polynomial-time success probability
  $\ge 1 - \frac{\log_2 |T|}{2^{|E|}}$.
* `Papers.arxiv_2407_07543.kdst_support_feasible`: Observation `main.tex:341`.
* `Papers.arxiv_2407_07543.kdst_support_weight_le`: Lemma `main.tex:344-346`.
* `Papers.arxiv_2407_07543.theorem_main`: Theorem `th:main` (`main.tex:224-226, 354`), proving
  zero-error $k$-DST feasibility, $O(k |S| \log |T|)$ approximation, and polynomial-time success
  probability $\ge 1 - \frac{k \log_2 |T|}{2^{|E|}}$.
* `Papers.arxiv_2407_07543.kdst_nonvacuity_witness`: concrete non-degenerate joint-hypothesis
  instantiation of `theorem_approxAugm` and `theorem_main`.
-/

public section

namespace Papers.arxiv_2407_07543

section ArithmeticHelpers

/-- For every natural number `n ≥ 2`, `⌊log₂ n⌋ + 1 ≤ 2 * log₂ n`. -/
theorem nat_log_add_one_le_two_mul_logb {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
  have h1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ n)
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ (Nat.log 2 n : ℕ) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpowR
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  have h1R : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast h1
  push_cast
  linarith

/-- For `n ≥ 2` and any `m : ℕ`, `(⌊log₂ n⌋ + 1) * (1 / 2)^(m + 1) ≤ log₂ n / 2^m`. -/
theorem log_tail_le_div_pow {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤
      Real.logb 2 (n : ℝ) / (2 : ℝ) ^ m := by
  have hlog := nat_log_add_one_le_two_mul_logb hn
  have hpow : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) / (2 : ℝ) ^ m := by
    rw [pow_succ, one_div_pow]
    ring
  rw [hpow]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  calc ((Nat.log 2 n + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) / (2 : ℝ) ^ m)
      ≤ (2 * Real.logb 2 (n : ℝ)) * ((1 / 2 : ℝ) / (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = Real.logb 2 (n : ℝ) / (2 : ℝ) ^ m := by ring

end ArithmeticHelpers

section ConnectivityAugmentation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of core-pruning iterations executed by Algorithm `alg:gen`:
$\lfloor \log_2 |T| \rfloor + 1$ (`main.tex:416, 589`). -/
def connAugIters (G : KDSTInstance V) : ℕ :=
  Nat.log 2 G.terminals.card + 1

/-- Single iteration of the while loop in Algorithm `alg:gen` (`main.tex:567-572`): if
$\mathcal{F}^F \neq \emptyset$ (and $F \subseteq E \setminus E_\ell$), invokes
`strictCoreCoverPMF` to obtain an edge set $F' \subseteq E \setminus E_\ell$ covering all
$\mathcal{F}^F$-cores and adds it to $F$; otherwise leaves the state unchanged. -/
noncomputable def connAugStepPMF (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) (state : Finset (V × V) × ℕ) :
    PMF (Finset (V × V) × ℕ) :=
  if h : state.1 ⊆ G.edges \ E_l ∧ (residualTightFamily G E_l l state.1).Nonempty then
    PMF.map (fun res ↦ (state.1 ∪ res.1, state.2 + res.2))
      (strictCoreCoverPMF G hT hEl h.1 hfeas)
  else
    PMF.pure state

/-- `j` iterations of Algorithm `alg:gen` starting from `(∅, 0)`. -/
noncomputable def connAugLoopPMF (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) : ℕ → PMF (Finset (V × V) × ℕ)
  | 0 => PMF.pure (∅, 0)
  | j + 1 => (connAugLoopPMF G hT hEl hfeas j).bind (connAugStepPMF G hT hEl hfeas)

/-- **Algorithm `alg:gen` (`main.tex:563-577`)**: randomized Las Vegas connectivity augmentation
algorithm returning `(F, failedTrials) : Finset (V × V) × ℕ`. -/
noncomputable def connAugPMF (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) : PMF (Finset (V × V) × ℕ) :=
  connAugLoopPMF G hT hEl hfeas (connAugIters G)

/-- Loop invariant for `connAugLoopPMF`: after `j` iterations, every `(F, trials)` in the support
satisfies $F \subseteq E \setminus E_\ell$, $2^j |\mathcal{M}(\mathcal{F}^F)| \le |T|$, and
$w(F) \le j \cdot 32(|S| + 2) \mathrm{opt}_{\mathrm{aug}}(G, E_\ell)$. -/
theorem connAugLoop_support_inv (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) (j : ℕ)
    {res : Finset (V × V) × ℕ} (hres : res ∈ (connAugLoopPMF G hT hEl hfeas j).support) :
    res.1 ⊆ G.edges \ E_l ∧
      2 ^ j * (minimalElements (residualTightFamily G E_l l res.1)).card ≤ G.terminals.card ∧
      edgeWeight G.weight res.1 ≤
        (j : ℝ) * (32 * ((G.steinerNodes.card : ℝ) + 2) * optAug G E_l l) := by
  induction j generalizing res with
  | zero =>
    unfold connAugLoopPMF at hres
    rw [PMF.mem_support_pure_iff] at hres
    subst hres
    refine ⟨Finset.empty_subset _, ?_, ?_⟩
    · simp only [pow_zero, one_mul]
      exact (residualTightFamily_isTIntersecting G hEl ∅).card_minimalElements_le
    · simp [edgeWeight_empty]
  | succ j ih =>
    unfold connAugLoopPMF at hres
    rw [PMF.mem_support_bind_iff] at hres
    rcases hres with ⟨st, hst, hstep⟩
    obtain ⟨hsub, hcard, hwt⟩ := ih hst
    unfold connAugStepPMF at hstep
    by_cases hcond : st.1 ⊆ G.edges \ E_l ∧ (residualTightFamily G E_l l st.1).Nonempty
    · rw [dite_eq_left hcond] at hstep
      rcases (PMF.mem_support_map_iff _ _ _).mp hstep with ⟨⟨F', k⟩, hF', heq⟩
      cases heq
      obtain ⟨hF'sub, _, hF'cov, hF'wt, _⟩ :=
        strictCoreCover_support_spec G hT hEl hcond.1 hfeas hF'
      refine ⟨Finset.union_subset hsub hF'sub, ?_, ?_⟩
      · have hhalf := card_minimal_union_le_half G hEl st.1 F' hF'cov
        calc 2 ^ (j + 1) * (minimalElements (residualTightFamily G E_l l (st.1 ∪ F'))).card
            = 2 ^ j * (2 * (minimalElements (residualTightFamily G E_l l (st.1 ∪ F'))).card) := by
              ring
          _ ≤ 2 ^ j * (minimalElements (residualTightFamily G E_l l st.1)).card :=
              Nat.mul_le_mul_left _ hhalf
          _ ≤ G.terminals.card := hcard
      · have hw_union : edgeWeight G.weight (st.1 ∪ F') ≤
            edgeWeight G.weight st.1 + edgeWeight G.weight F' :=
          edgeWeight_union_le fun e he ↦ G.weight_nonneg e (Finset.mem_sdiff.mp (hsub he)).1
        push_cast
        linarith
    · rw [dite_eq_right hcond, PMF.mem_support_pure_iff] at hstep
      subst hstep
      have hemp : residualTightFamily G E_l l res.1 = ∅ := by
        by_contra hne
        exact hcond ⟨hsub, Finset.nonempty_iff_ne_empty.mpr hne⟩
      have hmin0 : (minimalElements (residualTightFamily G E_l l res.1)).card = 0 := by
        rw [hemp, minimalElements_empty, Finset.card_empty]
      have hopt_nn : 0 ≤ optAug G E_l l := optAug_nonneg
      have hstep_nn : 0 ≤ 32 * ((G.steinerNodes.card : ℝ) + 2) * optAug G E_l l := by positivity
      refine ⟨hsub, by rw [hmin0, mul_zero]; exact Nat.zero_le _, ?_⟩
      push_cast
      linarith

/-- Union-bound runtime tail for `connAugLoopPMF`: after `j` iterations with per-iteration failed-
trial budget `M`, total failed trials are at most `j * M` with probability at least
`1 - j * (1 / 2)^M`. -/
theorem connAugLoop_prob_le (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) (j M : ℕ) :
    1 - (j : ℝ) * (1 / 2 : ℝ) ^ M ≤
      pmfProb (connAugLoopPMF G hT hEl hfeas j) (fun res ↦ res.2 ≤ j * M) := by
  induction j with
  | zero =>
    unfold connAugLoopPMF
    rw [pmfProb_pure]
    simp
  | succ j ih =>
    unfold connAugLoopPMF
    have hbound := pmfProb_bind_ge (connAugLoopPMF G hT hEl hfeas j)
      (connAugStepPMF G hT hEl hfeas) (fun res ↦ res.2 ≤ j * M) (fun res ↦ res.2 ≤ (j + 1) * M)
      (by positivity : 0 ≤ (j : ℝ) * (1 / 2 : ℝ) ^ M)
      (by positivity : 0 ≤ (1 / 2 : ℝ) ^ M) ih (fun st _ hst_le ↦ ?_)
    · have heq : ((j : ℝ) * (1 / 2 : ℝ) ^ M + (1 / 2 : ℝ) ^ M) =
          ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ M := by
        push_cast
        ring
      rwa [heq] at hbound
    · unfold connAugStepPMF
      by_cases hcond : st.1 ⊆ G.edges \ E_l ∧ (residualTightFamily G E_l l st.1).Nonempty
      · rw [dite_eq_left hcond, pmfProb_map]
        refine le_trans (strictCoreCover_prob_lt G hT hEl hcond.1 hfeas M) ?_
        refine pmfProb_mono _ fun res _ hlt ↦ ?_
        have : (j + 1) * M = j * M + M := by ring
        omega
      · rw [dite_eq_right hcond, pmfProb_pure]
        have hle : st.2 ≤ (j + 1) * M := le_trans hst_le (Nat.mul_le_mul_right M (Nat.le_succ j))
        rw [ite_eq_left hle]
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
        linarith

/-- **Theorem `th:approxAugm` (`main.tex:241-243, 579-591`)**:
under `G.TerminalsZeroOutDeg`, `G.IsOutconnected l E_l`, and feasibility of connectivity
augmentation on `(G, E_l)`, Algorithm `alg:gen` (`connAugPMF`) is a zero-error randomized
approximation algorithm such that:
1. Every `(F, trials) ∈ support` satisfies `G.IsFeasibleAug E_l l F`.
2. Every `(F, trials) ∈ support` satisfies
   `edgeWeight G.weight F ≤ 32 * (|S| + 2) * (⌊log₂ |T|⌋ + 1) * optAug G E_l l`
   (and `≤ 192 * |S| * log₂ |T| * optAug G E_l l` whenever `1 ≤ |S|` and `2 ≤ |T|`).
3. With probability at least `1 - (⌊log₂ |T|⌋ + 1) * (1 / 2)^(|E| + 1)` (and at least
   `1 - log₂ |T| / 2^|E|` whenever `2 ≤ |T|`), the total number of failed randomized-rounding
   trials across all iterations is at most `(⌊log₂ |T|⌋ + 1) * (|E| + 1)`. -/
theorem theorem_approxAugm (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) :
    (∀ res ∈ (connAugPMF G hT hEl hfeas).support,
      G.IsFeasibleAug E_l l res.1 ∧
      edgeWeight G.weight res.1 ≤
        32 * ((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ) * optAug G E_l l ∧
      (1 ≤ G.steinerNodes.card → 2 ≤ G.terminals.card →
        edgeWeight G.weight res.1 ≤
          192 * (G.steinerNodes.card : ℝ) * Real.logb 2 (G.terminals.card : ℝ) *
            optAug G E_l l)) ∧
    1 - ((connAugIters G : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (G.edges.card + 1) ≤
      pmfProb (connAugPMF G hT hEl hfeas)
        (fun res ↦ res.2 ≤ connAugIters G * (G.edges.card + 1)) ∧
    (2 ≤ G.terminals.card →
      1 - Real.logb 2 (G.terminals.card : ℝ) / (2 : ℝ) ^ G.edges.card ≤
        pmfProb (connAugPMF G hT hEl hfeas)
          (fun res ↦ res.2 ≤ connAugIters G * (G.edges.card + 1))) := by
  have htail := connAugLoop_prob_le G hT hEl hfeas (connAugIters G) (G.edges.card + 1)
  refine ⟨fun res hres ↦ ?_, htail, fun hT2 ↦ ?_⟩
  · obtain ⟨hsub, hcard, hwt⟩ := connAugLoop_support_inv G hT hEl hfeas (connAugIters G) hres
    have hlt_pow : G.terminals.card < 2 ^ connAugIters G :=
      Nat.lt_pow_succ_log_self (by decide) G.terminals.card
    have hmin0 : (minimalElements (residualTightFamily G E_l l res.1)).card = 0 := by
      by_contra hne
      have hpos : 1 ≤ (minimalElements (residualTightFamily G E_l l res.1)).card :=
        Nat.pos_of_ne_zero hne
      have hge : 2 ^ connAugIters G ≤
          2 ^ connAugIters G * (minimalElements (residualTightFamily G E_l l res.1)).card :=
        Nat.le_mul_of_pos_right _ hpos
      omega
    have hres_emp : residualTightFamily G E_l l res.1 = ∅ :=
      (residualTightFamily_eq_empty_iff_minimalElements_eq_empty G E_l l res.1).mpr
        (Finset.card_eq_zero.mp hmin0)
    have hfeas_res : G.IsFeasibleAug E_l l res.1 :=
      (isFeasibleAug_iff_residualTightFamily_eq_empty G hEl res.1).mpr ⟨hsub, hres_emp⟩
    have hwt' : edgeWeight G.weight res.1 ≤
        32 * ((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ) * optAug G E_l l := by
      linarith
    refine ⟨hfeas_res, hwt', fun hS1 hT2 ↦ ?_⟩
    have hS1R : (1 : ℝ) ≤ (G.steinerNodes.card : ℝ) := by exact_mod_cast hS1
    have hS_bound : ((G.steinerNodes.card : ℝ) + 2) ≤ 3 * (G.steinerNodes.card : ℝ) := by linarith
    have hlog_bound : ((connAugIters G : ℕ) : ℝ) ≤ 2 * Real.logb 2 (G.terminals.card : ℝ) :=
      nat_log_add_one_le_two_mul_logb hT2
    have hopt_nn : 0 ≤ optAug G E_l l := optAug_nonneg
    have hlog_nn : 0 ≤ Real.logb 2 (G.terminals.card : ℝ) := by
      have : (1 : ℝ) ≤ (G.terminals.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ G.terminals.card)
      exact Real.logb_nonneg (by norm_num) this
    calc edgeWeight G.weight res.1
        ≤ 32 * ((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ) * optAug G E_l l := hwt'
      _ ≤ 32 * (3 * (G.steinerNodes.card : ℝ)) * (2 * Real.logb 2 (G.terminals.card : ℝ)) *
            optAug G E_l l := by
          have h1 : 32 * ((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ) ≤
              32 * (3 * (G.steinerNodes.card : ℝ)) * (2 * Real.logb 2 (G.terminals.card : ℝ)) := by
            have h0 : 0 ≤ ((connAugIters G : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
          exact mul_le_mul_of_nonneg_right h1 hopt_nn
      _ = 192 * (G.steinerNodes.card : ℝ) * Real.logb 2 (G.terminals.card : ℝ) *
            optAug G E_l l := by ring
  · have hle := log_tail_le_div_pow hT2 G.edges.card
    unfold connAugPMF
    have hci : ((connAugIters G : ℕ) : ℝ) = ((Nat.log 2 G.terminals.card + 1 : ℕ) : ℝ) := rfl
    rw [hci] at htail
    linarith

end ConnectivityAugmentation

section IterativeKDST

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single connectivity-increase iteration of Algorithm `alg:iter` (`main.tex:327-330`): given an
`l`-outconnected edge set `E_l` with `l < k`, invokes `connAugPMF` to obtain an augmentation `F`
and updates to `(E_l ∪ F, trials + newTrials)`. -/
noncomputable def kdstStepPMF (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg) (k : ℕ)
    (hfeas : ∃ F_star, G.IsFeasibleKDST k F_star) (l : ℕ) (hlk : l < k)
    (state : Finset (V × V) × ℕ) : PMF (Finset (V × V) × ℕ) := by
  classical
  exact if hEl : G.IsOutconnected l state.1 then
    have haug_feas : ∃ F_aug, G.IsFeasibleAug state.1 l F_aug :=
      let ⟨F_star, hFs⟩ := hfeas
      ⟨F_star \ state.1, isFeasibleAug_sdiff_of_isFeasibleKDST G hlk hEl hFs⟩
    PMF.map (fun res ↦ (state.1 ∪ res.1, state.2 + res.2))
      (connAugPMF G hT hEl haug_feas)
  else
    PMF.pure state

/-- First `l ≤ k` iterations of Algorithm `alg:iter` starting from `(∅, 0)`. -/
noncomputable def kdstLoopPMF (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg) (k : ℕ)
    (hfeas : ∃ F_star, G.IsFeasibleKDST k F_star) : ∀ l, l ≤ k → PMF (Finset (V × V) × ℕ)
  | 0, _ => PMF.pure (∅, 0)
  | l + 1, hle =>
      (kdstLoopPMF G hT k hfeas l (Nat.le_of_succ_le hle)).bind
        (kdstStepPMF G hT k hfeas l (Nat.lt_of_succ_le hle))

/-- **Algorithm `alg:iter` (`main.tex:324-335`)**: iterative $k$-DST approximation algorithm
returning `(E_k, failedTrials) : Finset (V × V) × ℕ`. -/
noncomputable def kdstPMF (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg) (k : ℕ)
    (hfeas : ∃ F_star, G.IsFeasibleKDST k F_star) : PMF (Finset (V × V) × ℕ) :=
  kdstLoopPMF G hT k hfeas k le_rfl

/-- Loop invariant for Algorithm `alg:iter`: after `l ≤ k` iterations, every `(E_l, trials)` in
the support is `l`-outconnected and has weight at most
`l * 32 * (|S| + 2) * (⌊log₂ |T|⌋ + 1) * optKDST G k`. -/
theorem kdstLoop_support_inv (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg) (k : ℕ)
    (hfeas : ∃ F_star, G.IsFeasibleKDST k F_star) (l : ℕ) (hlk : l ≤ k)
    {res : Finset (V × V) × ℕ} (hres : res ∈ (kdstLoopPMF G hT k hfeas l hlk).support) :
    G.IsOutconnected l res.1 ∧
      edgeWeight G.weight res.1 ≤
        (l : ℝ) * (32 * ((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ) *
          optKDST G k) := by
  classical
  induction l generalizing res with
  | zero =>
    unfold kdstLoopPMF at hres
    rw [PMF.mem_support_pure_iff] at hres
    subst hres
    refine ⟨?_, ?_⟩
    · rw [KDSTInstance.isOutconnected_iff, isFeasibleKDST_iff_forall_cut]
      exact ⟨Finset.empty_subset _, fun _ _ ↦ Nat.zero_le _⟩
    · simp [edgeWeight_empty]
  | succ l ih =>
    unfold kdstLoopPMF at hres
    rw [PMF.mem_support_bind_iff] at hres
    rcases hres with ⟨st, hst, hstep⟩
    obtain ⟨hEl, hwt⟩ := ih (Nat.le_of_succ_le hlk) hst
    unfold kdstStepPMF at hstep
    rw [dite_eq_left hEl] at hstep
    rcases (PMF.mem_support_map_iff _ _ _).mp hstep with ⟨⟨F, tr⟩, hF, heq⟩
    cases heq
    have haug_feas : ∃ F_aug, G.IsFeasibleAug st.1 l F_aug :=
      let ⟨F_star, hFs⟩ := hfeas
      ⟨F_star \ st.1, isFeasibleAug_sdiff_of_isFeasibleKDST G (Nat.lt_of_succ_le hlk) hEl hFs⟩
    obtain ⟨hFaug, hFwt, _⟩ := (theorem_approxAugm G hT hEl haug_feas).1 _ hF
    have hEl_kdst :=
      (isFeasibleKDST_iff_forall_cut G l st.1).mp (KDSTInstance.isOutconnected_iff.mp hEl)
    have hF_tight := (isFeasibleAug_iff_forall_tightCut G hEl F).mp hFaug
    have hEl1 : G.IsOutconnected (l + 1) (st.1 ∪ F) := by
      rw [KDSTInstance.isOutconnected_iff, isFeasibleKDST_iff_forall_cut]
      refine ⟨Finset.union_subset hEl_kdst.1 (hF_tight.1.trans Finset.sdiff_subset), fun U hU ↦ ?_⟩
      have hdisj : Disjoint st.1 F := Finset.disjoint_right.mpr fun e heF ↦
        (Finset.mem_sdiff.mp (hF_tight.1 heF)).2
      rw [card_enteringEdges_union_of_disjoint hdisj]
      have hge := hEl_kdst.2 U hU
      by_cases heq : (enteringEdges st.1 U).card = l
      · have hcov := hF_tight.2.covers (mem_tightFamily.mpr ⟨hU, heq⟩)
        have hpos : 0 < (enteringEdges F U).card :=
          Finset.card_pos.mpr
            (Finset.nonempty_iff_ne_empty.mpr (covers_iff_enteringEdges_ne_empty.mp hcov))
        omega
      · omega
    have hopt_le : optAug G st.1 l ≤ optKDST G k :=
      optAug_le_optKDST G (Nat.lt_of_succ_le hlk) hEl hfeas
    have hFwt_kdst : edgeWeight G.weight F ≤
        32 * ((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ) * optKDST G k := by
      calc edgeWeight G.weight F
          ≤ 32 * ((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ) *
              optAug G st.1 l := hFwt
        _ ≤ 32 * ((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ) *
              optKDST G k := mul_le_mul_of_nonneg_left hopt_le (by positivity)
    have hunion_wt : edgeWeight G.weight (st.1 ∪ F) ≤
        edgeWeight G.weight st.1 + edgeWeight G.weight F :=
      edgeWeight_union_le fun e he ↦ G.weight_nonneg e (hEl_kdst.1 he)
    refine ⟨hEl1, ?_⟩
    push_cast
    linarith

/-- Union-bound runtime tail for `kdstLoopPMF`: after `l ≤ k` iterations, total failed rounding
trials are at most `l * connAugIters G * (|E| + 1)` with probability at least
`1 - l * connAugIters G * (1 / 2)^(|E| + 1)`. -/
theorem kdstLoop_prob_le (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg) (k : ℕ)
    (hfeas : ∃ F_star, G.IsFeasibleKDST k F_star) (l : ℕ) (hlk : l ≤ k) :
    1 - (l : ℝ) * (((connAugIters G : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (G.edges.card + 1)) ≤
      pmfProb (kdstLoopPMF G hT k hfeas l hlk)
        (fun res ↦ res.2 ≤ l * (connAugIters G * (G.edges.card + 1))) := by
  classical
  set B := connAugIters G * (G.edges.card + 1)
  set δ : ℝ := ((connAugIters G : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (G.edges.card + 1)
  have hδ_nn : 0 ≤ δ := by positivity
  induction l with
  | zero =>
    unfold kdstLoopPMF
    rw [pmfProb_pure]
    simp
  | succ l ih =>
    unfold kdstLoopPMF
    have hih := ih (Nat.le_of_succ_le hlk)
    have hbound := pmfProb_bind_ge (kdstLoopPMF G hT k hfeas l (Nat.le_of_succ_le hlk))
      (kdstStepPMF G hT k hfeas l (Nat.lt_of_succ_le hlk))
      (fun res ↦ res.2 ≤ l * B) (fun res ↦ res.2 ≤ (l + 1) * B)
      (by positivity : 0 ≤ (l : ℝ) * δ) hδ_nn hih (fun st hst hst_le ↦ ?_)
    · have heq : (l : ℝ) * δ + δ = ((l + 1 : ℕ) : ℝ) * δ := by
        push_cast
        ring
      rwa [heq] at hbound
    · have hEl : G.IsOutconnected l st.1 :=
        (kdstLoop_support_inv G hT k hfeas l (Nat.le_of_succ_le hlk) hst).1
      unfold kdstStepPMF
      rw [dite_eq_left hEl, pmfProb_map]
      have haug_feas : ∃ F_aug, G.IsFeasibleAug st.1 l F_aug :=
        let ⟨F_star, hFs⟩ := hfeas
        ⟨F_star \ st.1, isFeasibleAug_sdiff_of_isFeasibleKDST G (Nat.lt_of_succ_le hlk) hEl hFs⟩
      refine le_trans (theorem_approxAugm G hT hEl haug_feas).2.1 ?_
      refine pmfProb_mono _ fun res _ hle ↦ ?_
      have : (l + 1) * B = l * B + B := by ring
      omega

/-- **Observation `main.tex:341`**: every edge set output by Algorithm `alg:iter` (`kdstPMF`) is a
feasible $k$-DST solution (i.e., $E_k \subseteq E$ and $(V, E_k)$ contains $k$ edge-disjoint
$r$–$t$ paths for every $t \in T$). -/
theorem kdst_support_feasible (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg) (k : ℕ)
    (hfeas : ∃ F_star, G.IsFeasibleKDST k F_star)
    {res : Finset (V × V) × ℕ} (hres : res ∈ (kdstPMF G hT k hfeas).support) :
    G.IsFeasibleKDST k res.1 :=
  KDSTInstance.isOutconnected_iff.mp (kdstLoop_support_inv G hT k hfeas k le_rfl hres).1

/-- **Lemma `main.tex:344-346`**: every edge set $E_k$ output by Algorithm `alg:iter` (`kdstPMF`)
has weight at most $32 k (|S| + 2) (\lfloor \log_2 |T| \rfloor + 1) \cdot \mathrm{opt}(G)$
(and $\le 192 k |S| \log_2 |T| \cdot \mathrm{opt}(G)$ whenever $|S| \ge 1, |T| \ge 2$). -/
theorem kdst_support_weight_le (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg) (k : ℕ)
    (hfeas : ∃ F_star, G.IsFeasibleKDST k F_star)
    {res : Finset (V × V) × ℕ} (hres : res ∈ (kdstPMF G hT k hfeas).support) :
    edgeWeight G.weight res.1 ≤
      32 * (k : ℝ) * ((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ) *
        optKDST G k ∧
    (1 ≤ G.steinerNodes.card → 2 ≤ G.terminals.card →
      edgeWeight G.weight res.1 ≤
        192 * (k : ℝ) * (G.steinerNodes.card : ℝ) * Real.logb 2 (G.terminals.card : ℝ) *
          optKDST G k) := by
  have hwt := (kdstLoop_support_inv G hT k hfeas k le_rfl hres).2
  have h1 : edgeWeight G.weight res.1 ≤
      32 * (k : ℝ) * ((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ) *
        optKDST G k := by linarith
  refine ⟨h1, fun hS1 hT2 ↦ ?_⟩
  have hS1R : (1 : ℝ) ≤ (G.steinerNodes.card : ℝ) := by exact_mod_cast hS1
  have hS_bound : ((G.steinerNodes.card : ℝ) + 2) ≤ 3 * (G.steinerNodes.card : ℝ) := by linarith
  have hlog_bound : ((connAugIters G : ℕ) : ℝ) ≤ 2 * Real.logb 2 (G.terminals.card : ℝ) :=
    nat_log_add_one_le_two_mul_logb hT2
  have hopt_nn : 0 ≤ optKDST G k := optKDST_nonneg
  have hlog_nn : 0 ≤ Real.logb 2 (G.terminals.card : ℝ) := by
    have : (1 : ℝ) ≤ (G.terminals.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ G.terminals.card)
    exact Real.logb_nonneg (by norm_num) this
  have hcoef : 32 * (k : ℝ) * ((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ) ≤
      192 * (k : ℝ) * (G.steinerNodes.card : ℝ) * Real.logb 2 (G.terminals.card : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hi_nn : (0 : ℝ) ≤ connAugIters G := Nat.cast_nonneg _
    have hinner : ((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ) ≤
        6 * (G.steinerNodes.card : ℝ) * Real.logb 2 (G.terminals.card : ℝ) := by nlinarith
    calc 32 * (k : ℝ) * ((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ)
        = (32 * (k : ℝ)) * (((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ)) := by
          ring
      _ ≤ (32 * (k : ℝ)) * (6 * (G.steinerNodes.card : ℝ) * Real.logb 2 (G.terminals.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = 192 * (k : ℝ) * (G.steinerNodes.card : ℝ) * Real.logb 2 (G.terminals.card : ℝ) := by
          ring
  exact h1.trans (mul_le_mul_of_nonneg_right hcoef hopt_nn)

/-- **Theorem `th:main` (`main.tex:224-226, 354`)**:
for every $k$-DST instance $G = (\{r\} \cup S \cup T, E, w)$ whose terminals have out-degree $0$
and which admits a feasible $k$-DST solution, Algorithm `alg:iter` (`kdstPMF`) is a zero-error
randomized $O(k |S| \log |T|)$-approximation algorithm that terminates within
$k (\lfloor \log_2 |T| \rfloor + 1)(|E| + 1)$ failed randomized-rounding trials with probability
at least $1 - \frac{k \log_2 |T|}{2^{|E|}}$ (for $|T| \ge 2$). -/
theorem theorem_main (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg) (k : ℕ)
    (hfeas : ∃ F_star, G.IsFeasibleKDST k F_star) :
    (∀ res ∈ (kdstPMF G hT k hfeas).support,
      G.IsFeasibleKDST k res.1 ∧
      edgeWeight G.weight res.1 ≤
        32 * (k : ℝ) * ((G.steinerNodes.card : ℝ) + 2) * ((connAugIters G : ℕ) : ℝ) *
          optKDST G k ∧
      (1 ≤ G.steinerNodes.card → 2 ≤ G.terminals.card →
        edgeWeight G.weight res.1 ≤
          192 * (k : ℝ) * (G.steinerNodes.card : ℝ) * Real.logb 2 (G.terminals.card : ℝ) *
            optKDST G k)) ∧
    1 - (k : ℝ) * (((connAugIters G : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (G.edges.card + 1)) ≤
      pmfProb (kdstPMF G hT k hfeas)
        (fun res ↦ res.2 ≤ k * (connAugIters G * (G.edges.card + 1))) ∧
    (2 ≤ G.terminals.card →
      1 - (k : ℝ) * Real.logb 2 (G.terminals.card : ℝ) / (2 : ℝ) ^ G.edges.card ≤
        pmfProb (kdstPMF G hT k hfeas)
          (fun res ↦ res.2 ≤ k * (connAugIters G * (G.edges.card + 1)))) := by
  have htail := kdstLoop_prob_le G hT k hfeas k le_rfl
  refine ⟨fun res hres ↦ ?_, htail, fun hT2 ↦ ?_⟩
  · obtain ⟨hwt1, hwt2⟩ := kdst_support_weight_le G hT k hfeas hres
    exact ⟨kdst_support_feasible G hT k hfeas hres, hwt1, hwt2⟩
  · have hle := log_tail_le_div_pow hT2 G.edges.card
    have hmul : (k : ℝ) * (((connAugIters G : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (G.edges.card + 1)) ≤
        (k : ℝ) * Real.logb 2 (G.terminals.card : ℝ) / (2 : ℝ) ^ G.edges.card := by
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc (k : ℝ) * (((connAugIters G : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (G.edges.card + 1))
          ≤ (k : ℝ) * (Real.logb 2 (G.terminals.card : ℝ) / (2 : ℝ) ^ G.edges.card) :=
            mul_le_mul_of_nonneg_left hle hk_nn
        _ = (k : ℝ) * Real.logb 2 (G.terminals.card : ℝ) / (2 : ℝ) ^ G.edges.card := by ring
    unfold kdstPMF
    linarith

end IterativeKDST

section NonVacuityWitness

/-- Concrete 5-vertex directed network on `Fin 5` witnessing joint non-vacuity of `theorem_main`
and `theorem_approxAugm`: root `0`, Steiner nodes `{1, 2}` (`|S| = 2`), terminals `{3, 4}`
(`|T| = 2`, out-degree `0`), and 6 positively weighted edges forming two edge-disjoint paths from
`0` to each terminal. -/
def witnessInstance : KDSTInstance (Fin 5) where
  root := 0
  terminals := {3, 4}
  root_not_mem_terminals := by decide
  edges := {(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4)}
  weight e :=
    if e = (0, 1) then 3
    else if e = (0, 2) then 5
    else if e = (1, 3) then 1
    else if e = (1, 4) then 2
    else if e = (2, 3) then 4
    else 1
  weight_nonneg e _ := by
    split_ifs <;> norm_num

/-- **Non-degenerate joint-hypothesis non-vacuity witness** for `theorem_main` and
`theorem_approxAugm`: `witnessInstance` satisfies `TerminalsZeroOutDeg`, `|S| = 2`, `|T| = 2`,
`k = 2` feasibility with strictly positive optimum `0 < optKDST witnessInstance 2`, and directly
instantiates both `theorem_approxAugm` (at `l = 0, E_0 = ∅`) and `theorem_main` (at `k = 2`)
with strictly positive polynomial-time success probability `≥ 31 / 32`. -/
theorem kdst_nonvacuity_witness :
    ∃ (G : KDSTInstance (Fin 5)) (hT : G.TerminalsZeroOutDeg)
      (hfeas : ∃ F_star, G.IsFeasibleKDST 2 F_star),
      G.steinerNodes.card = 2 ∧
      G.terminals.card = 2 ∧
      0 < optKDST G 2 ∧
      (∀ res ∈ (kdstPMF G hT 2 hfeas).support,
        G.IsFeasibleKDST 2 res.1 ∧
        edgeWeight G.weight res.1 ≤
          192 * 2 * (G.steinerNodes.card : ℝ) * Real.logb 2 (G.terminals.card : ℝ) *
            optKDST G 2) ∧
      (31 / 32 : ℝ) ≤
        pmfProb (kdstPMF G hT 2 hfeas)
          (fun res ↦ res.2 ≤ 2 * (connAugIters G * (G.edges.card + 1))) := by
  have hT : witnessInstance.TerminalsZeroOutDeg := by
    rw [KDSTInstance.terminalsZeroOutDeg_iff]
    intro e he
    simp only [witnessInstance, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hS : witnessInstance.steinerNodes.card = 2 := by
    have heq : witnessInstance.steinerNodes = {1, 2} := by
      ext v
      simp only [mem_steinerNodes, witnessInstance, Finset.mem_insert, Finset.mem_singleton]
      fin_cases v <;> decide
    rw [heq]
    decide
  have hTcard : witnessInstance.terminals.card = 2 := by
    change ({3, 4} : Finset (Fin 5)).card = 2
    decide
  have hEcard : witnessInstance.edges.card = 6 := by
    change ({(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4)} : Finset (Fin 5 × Fin 5)).card = 6
    decide
  have hfeas_all : witnessInstance.IsFeasibleKDST 2 witnessInstance.edges := by
    rw [isFeasibleKDST_iff_forall_cut]
    refine ⟨Finset.Subset.refl _, fun U hU ↦ ?_⟩
    obtain ⟨hrU, t, ht⟩ := mem_targetFamily.mp hU
    rw [Finset.mem_inter] at ht
    have ht34 : (3 : Fin 5) ∈ U ∨ (4 : Fin 5) ∈ U := by
      have hmem := ht.2
      simp only [witnessInstance, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inl ht.1
      · exact Or.inr ht.1
    have h1 : ∃ e₁ ∈ enteringEdges witnessInstance.edges U,
        (e₁ = (0, 1) ∨ e₁ = (1, 3) ∨ e₁ = (1, 4)) := by
      by_cases h1U : (1 : Fin 5) ∈ U
      · exact ⟨(0, 1), mem_enteringEdges.mpr ⟨by simp [witnessInstance], hrU, h1U⟩, Or.inl rfl⟩
      · rcases ht34 with h3 | h4
        · exact ⟨(1, 3), mem_enteringEdges.mpr ⟨by simp [witnessInstance], h1U, h3⟩,
            Or.inr (Or.inl rfl)⟩
        · exact ⟨(1, 4), mem_enteringEdges.mpr ⟨by simp [witnessInstance], h1U, h4⟩,
            Or.inr (Or.inr rfl)⟩
    have h2 : ∃ e₂ ∈ enteringEdges witnessInstance.edges U,
        (e₂ = (0, 2) ∨ e₂ = (2, 3) ∨ e₂ = (2, 4)) := by
      by_cases h2U : (2 : Fin 5) ∈ U
      · exact ⟨(0, 2), mem_enteringEdges.mpr ⟨by simp [witnessInstance], hrU, h2U⟩, Or.inl rfl⟩
      · rcases ht34 with h3 | h4
        · exact ⟨(2, 3), mem_enteringEdges.mpr ⟨by simp [witnessInstance], h2U, h3⟩,
            Or.inr (Or.inl rfl)⟩
        · exact ⟨(2, 4), mem_enteringEdges.mpr ⟨by simp [witnessInstance], h2U, h4⟩,
            Or.inr (Or.inr rfl)⟩
    obtain ⟨e₁, he₁, hsrc₁⟩ := h1
    obtain ⟨e₂, he₂, hsrc₂⟩ := h2
    have hne : e₁ ≠ e₂ := by
      rcases hsrc₁ with rfl | rfl | rfl <;> rcases hsrc₂ with rfl | rfl | rfl <;> decide
    have hpair : ({e₁, e₂} : Finset (Fin 5 × Fin 5)) ⊆ enteringEdges witnessInstance.edges U := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact he₁
      · rw [Finset.mem_singleton.mp he']
        exact he₂
    calc 2 = ({e₁, e₂} : Finset (Fin 5 × Fin 5)).card := (Finset.card_pair hne).symm
      _ ≤ (enteringEdges witnessInstance.edges U).card := Finset.card_le_card hpair
  have hfeas : ∃ F_star, witnessInstance.IsFeasibleKDST 2 F_star := ⟨_, hfeas_all⟩
  have hopt_pos : 0 < optKDST witnessInstance 2 := by
    obtain ⟨F_opt, hFopt, hopt_eq⟩ := exists_optKDST hfeas
    rw [← hopt_eq, edgeWeight_eq_sum]
    have hcut3 : 2 ≤ (enteringEdges F_opt {3}).card :=
      ((isFeasibleKDST_iff_forall_cut witnessInstance 2 F_opt).mp hFopt).2 {3}
        (mem_targetFamily.mpr ⟨by decide, ⟨3, by simp [witnessInstance]⟩⟩)
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < (enteringEdges F_opt {3}).card)
    have he₀F : e₀ ∈ F_opt := (mem_enteringEdges.mp he₀).1
    have hw_pos : 1 ≤ witnessInstance.weight e₀ := by
      dsimp [witnessInstance]
      split_ifs <;> norm_num
    have hFopt_sub : F_opt ⊆ witnessInstance.edges :=
      ((isFeasibleKDST_iff_forall_cut witnessInstance 2 F_opt).mp hFopt).1
    have hle : witnessInstance.weight e₀ ≤ ∑ e ∈ F_opt, witnessInstance.weight e :=
      Finset.single_le_sum (f := witnessInstance.weight)
        (fun e he ↦ witnessInstance.weight_nonneg e (hFopt_sub he)) he₀F
    linarith
  have hmain := theorem_main witnessInstance hT 2 hfeas
  refine ⟨witnessInstance, hT, hfeas, hS, hTcard, hopt_pos, fun res hres ↦ ?_, ?_⟩
  · obtain ⟨hf, _, hwt⟩ := hmain.1 res hres
    exact ⟨hf, by simpa using hwt (by omega) (by omega)⟩
  · have hprob := hmain.2.2 (by omega)
    have hval : 1 - (2 : ℝ) * Real.logb 2 (witnessInstance.terminals.card : ℝ) /
        (2 : ℝ) ^ witnessInstance.edges.card = 31 / 32 := by
      rw [hTcard, hEcard]
      have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
        push_cast
        exact Real.logb_self_eq_one (by norm_num)
      rw [hlog2]
      norm_num
    linarith

end NonVacuityWitness

end Papers.arxiv_2407_07543
