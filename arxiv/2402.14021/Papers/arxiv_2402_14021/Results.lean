module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhimanyu Pallavi Sudhir, Long Tran-Thanh,
   "Betting on what is neither verifiable nor falsifiable", arXiv:2402.14021,
   https://arxiv.org/abs/2402.14021. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Order.Field
public import Papers.arxiv_2402_14021.Transitions

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.OrderClosed

/-!
# Section 3 Results: Inexploitability, Convergence, Positive Scope, and Refutations

Formalizes Section 3 (`sec:results`) of
*Betting on what is neither verifiable nor falsifiable* (`arXiv:2402.14021`):

1. **Exploitation & Inexploitability (`def:exploit`, Lemma 3.1 `lem:inexploit`)**:
   `VFMarket.Exploits`, `VFMarket.cash_le_tsum_endowment`, `VFMarket.inexploitability`.
2. **Price Convergence (Theorem 3.2 `thm:convergence`)**:
   `VFMarket.price_convergence`, `VFMarket.longRunPrice`, `VFMarket.tendsto_longRunPrice`,
   `VFMarket.longRunPrice_neg`, `VFMarket.longRunPrice_mem_Icc`.
3. **Positive scope of Theorem 3.4 (`thm:main`) & Corollary 3.5 (`cor:main`)**:
   `VFMarket.learning_constructive_truth_delta0`, `VFMarket.learning_constructive_truth_sigma1`,
   `VFMarket.learning_constructive_falsehood_delta0`,
   `VFMarket.learning_constructive_falsehood_pi1`.
4. **Refutation of unrestricted Theorem 3.4 (`thm:main`) & Corollary 3.5 (`cor:main`)**:
   `counterexampleFather`, `counterexampleMarket`, `counterexampleMarket_eqPrice_forallTop_le`,
   `refute_learning_constructive_truth` (`∀ x, ⊤ ∈ Π₁` constructively true with
   `longRunPrice ≤ 3/4 ≠ 1`), `refute_learning_constructive_falsehood` (`∃ x, ⊥ ∈ Σ₁`
   constructively false with `longRunPrice ≥ 1/4 ≠ 0`), and `vfMarket_nonvacuity`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_14021

open Filter Topology

namespace VFMarket

variable {env : ℕ → ℕ → Bool}

/-! ### Part 1: Exploitation (`def:exploit`) and Inexploitability (Lemma 3.1, `lem:inexploit`) -/

/-- Definition 3.1 (`def:exploit`, line 538): agent `k` exploits the market if its cash
holdings `{M.state t k ⊤ : t ∈ ℕ}` are bounded below but unbounded above. -/
def Exploits (M : VFMarket env) (k : ℕ) : Prop :=
  BddBelow (Set.range fun t => (M.state t k Sentence.top : ℝ)) ∧
  ¬ BddAbove (Set.range fun t => (M.state t k Sentence.top : ℝ))

/-- Universal cash upper bound: every agent's cash is bounded by the total Father endowment. -/
theorem cash_le_tsum_endowment (M : VFMarket env) (t k : ℕ) :
    (M.state t k Sentence.top : ℝ) ≤ ∑' s, (M.father.endowment s : ℝ) := by
  have hend_nn : ∀ s, (0 : ℝ) ≤ (M.father.endowment s : ℝ) := fun s => by
    exact_mod_cast (M.father.endowment_pos s).le
  by_cases hkt : k < t
  · have h1 : M.state t k Sentence.top ≤ agentWealth (M.state t k) :=
      inv_top_le_agentWealth (M.state_nonneg t k)
    have h2 : agentWealth (M.state t k) ≤
        ∑ j ∈ Finset.range t, agentWealth (M.state t j) :=
      Finset.single_le_sum (f := fun j => agentWealth (M.state t j))
        (fun j _ => agentWealth_nonneg (M.state_nonneg t j))
        (Finset.mem_range.mpr hkt)
    have h3 : M.state t k Sentence.top ≤ ∑ s ∈ Finset.range t, M.father.endowment s := by
      rw [← M.totalWealth_state t]; exact le_trans h1 h2
    have h3r : (M.state t k Sentence.top : ℝ) ≤
        ∑ s ∈ Finset.range t, (M.father.endowment s : ℝ) := by
      exact_mod_cast h3
    exact le_trans h3r (M.father.endowment_summable.sum_le_tsum (Finset.range t)
      (fun s _ => hend_nn s))
  · have h0 : M.state t k Sentence.top = 0 := by
      rw [M.state_inactive (Nat.le_of_not_lt hkt)]; rfl
    rw [h0, Rat.cast_zero]
    exact tsum_nonneg hend_nn

/-- Rational cash upper bound for every agent `k`. -/
theorem cash_bddAbove (M : VFMarket env) (k : ℕ) :
    ∃ B : ℚ, ∀ t, M.state t k Sentence.top ≤ B := by
  obtain ⟨N, hN⟩ := exists_nat_gt (∑' s, (M.father.endowment s : ℝ))
  refine ⟨(N : ℚ), fun t => ?_⟩
  have h : (M.state t k Sentence.top : ℝ) ≤ (N : ℝ) :=
    le_trans (M.cash_le_tsum_endowment t k) hN.le
  exact_mod_cast h

/-- **Lemma 3.1 (Inexploitability, `lem:inexploit`, lines 542–548)**:
no agent `k` exploits the market `M`. -/
theorem inexploitability (M : VFMarket env) (k : ℕ) : ¬ M.Exploits k := by
  rintro ⟨_, hnot⟩
  exact hnot ⟨∑' s, (M.father.endowment s : ℝ),
    fun _ ⟨t, ht⟩ => ht ▸ M.cash_le_tsum_endowment t k⟩

/-! ### Part 2: Analytic Helpers (Exponential Growth and Grid Cauchy Criterion) -/

private theorem one_add_mul_le_pow {δ : ℚ} (hδ : 0 ≤ δ) (m : ℕ) :
    1 + (m : ℚ) * δ ≤ (1 + δ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    have hpow : (1 + δ) ^ (m + 1) = (1 + δ) ^ m * (1 + δ) := pow_succ _ _
    rw [hpow]
    have hnn : 0 ≤ (m : ℚ) * δ := mul_nonneg (Nat.cast_nonneg m) hδ
    nlinarith

private theorem exists_pow_mul_gt {r c0 B : ℚ} (hr : 1 < r) (hc0 : 0 < c0) :
    ∃ m : ℕ, B < r ^ m * c0 := by
  have hδ : 0 < r - 1 := sub_pos.mpr hr
  obtain ⟨m, hm⟩ := exists_nat_gt ((B / c0 - 1) / (r - 1))
  refine ⟨m, ?_⟩
  have hbern := one_add_mul_le_pow hδ.le m
  have hr_eq : 1 + (r - 1) = r := by ring
  rw [hr_eq] at hbern
  have h1 : B / c0 - 1 < (m : ℚ) * (r - 1) := by
    rwa [div_lt_iff₀ hδ] at hm
  have h2 : B / c0 < r ^ m := by linarith
  rwa [div_lt_iff₀ hc0] at h2

private theorem mono_le_of_step {f : ℕ → ℚ} {N : ℕ} (hmono : ∀ t ≥ N, f t ≤ f (t + 1)) :
    ∀ {a b : ℕ}, N ≤ a → a ≤ b → f a ≤ f b := by
  intro a b ha hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    exact le_trans (ih (Nat.le_add_right a d)) (hmono (a + d) (by omega))

/-- If a bounded monotone sequence `c` grows by a factor `r > 1` on every step `t ≥ N`
satisfying `P t`, then `P t` holds only finitely often. -/
private theorem eventually_not_of_exp_growth {c : ℕ → ℚ} {P : ℕ → Prop}
    {N : ℕ} {c0 r : ℚ} (hc0 : 0 < c0) (hr : 1 < r)
    (hbdd : ∃ B : ℚ, ∀ t, c t ≤ B)
    (hinit : c0 ≤ c N)
    (hmono : ∀ t ≥ N, c t ≤ c (t + 1))
    (hstep : ∀ t ≥ N, P t → r * c t ≤ c (t + 1)) :
    ∃ M : ℕ, ∀ t ≥ M, ¬ P t := by
  by_contra h
  push Not at h
  have hpow : ∀ m : ℕ, ∃ t ≥ N, r ^ m * c0 ≤ c t := by
    intro m
    induction m with
    | zero => exact ⟨N, le_rfl, by simpa using hinit⟩
    | succ m ih =>
      obtain ⟨t, htN, htm⟩ := ih
      obtain ⟨t', ht't, hPt'⟩ := h t
      have hct : c t ≤ c t' := mono_le_of_step hmono htN ht't
      have hgrow := hstep t' (le_trans htN ht't) hPt'
      refine ⟨t' + 1, by omega, ?_⟩
      calc r ^ (m + 1) * c0 = r * (r ^ m * c0) := by rw [pow_succ]; ring
        _ ≤ r * c t := mul_le_mul_of_nonneg_left htm (by linarith)
        _ ≤ r * c t' := mul_le_mul_of_nonneg_left hct (by linarith)
        _ ≤ c (t' + 1) := hgrow
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨m, hm⟩ := exists_pow_mul_gt (B := B) hr hc0
  obtain ⟨t, _, ht⟩ := hpow m
  linarith [hB t]

/-- Grid Cauchy criterion: a sequence `x : ℕ → ℚ` in `[0, 1]` that cannot oscillate across
any strict rational gap `0 < a₁ < a₂ < b₁ < b₂ < 1` converges in `ℝ`. -/
private theorem tendsto_of_no_oscillation_Icc {x : ℕ → ℚ}
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ 1)
    (hno : ∀ (a₁ a₂ b₁ b₂ : ℚ), 0 < a₁ → a₁ < a₂ → a₂ < b₁ → b₁ < b₂ → b₂ < 1 →
      ¬ ((∀ n, ∃ t ≥ n, x t ≤ a₁) ∧ (∀ n, ∃ t ≥ n, b₂ ≤ x t))) :
    ∃ L : ℝ, Tendsto (fun t => (x t : ℝ)) atTop (nhds L) := by
  classical
  suffices hcauchy : CauchySeq (fun t => (x t : ℝ)) from
    cauchySeq_tendsto_of_complete hcauchy
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 / ε)
  have hN_pos : 0 < N := by
    by_contra h0
    have hNeq : N = 0 := by omega
    subst hNeq
    have h2pos : (0 : ℝ) < 2 / ε := div_pos two_pos hε
    simp only [Nat.cast_zero] at hN_gt
    linarith
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_rat : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN_pos
  have h2N : (2 : ℝ) / (N : ℝ) < ε := by
    have h1 : 2 < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN_gt
      linarith
    exact (div_lt_iff₀ hN_real).mpr (by linarith)
  let inBin : ℕ → ℕ → Prop := fun j t =>
    (j : ℚ) / (N : ℚ) ≤ x t ∧ x t ≤ ((j + 1 : ℕ) : ℚ) / (N : ℚ)
  let infBin : ℕ → Prop := fun j => ∀ M, ∃ t ≥ M, inBin j t
  have hcover : ∀ t, ∃ j ∈ Finset.range N, inBin j t := by
    intro t
    have hx0 : 0 ≤ x t := (hx t).1
    have hx1 : x t ≤ 1 := (hx t).2
    by_cases hx_eq1 : x t = 1
    · refine ⟨N - 1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · rw [hx_eq1, div_le_one hN_rat]
        exact_mod_cast Nat.sub_le N 1
      · rw [hx_eq1, Nat.sub_add_cancel hN_pos, div_self hN_rat.ne']
    · have hlt1 : x t < 1 := lt_of_le_of_ne hx1 hx_eq1
      have hprod_nn : 0 ≤ x t * (N : ℚ) := mul_nonneg hx0 hN_rat.le
      have hprod_lt : x t * (N : ℚ) < (N : ℚ) := by
        calc x t * (N : ℚ) < 1 * (N : ℚ) := mul_lt_mul_of_pos_right hlt1 hN_rat
          _ = (N : ℚ) := one_mul _
      let j : ℕ := ⌊x t * (N : ℚ)⌋₊
      have hj_le : (j : ℚ) ≤ x t * (N : ℚ) := Nat.floor_le hprod_nn
      have hj_gt : x t * (N : ℚ) < ((j + 1 : ℕ) : ℚ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (x t * (N : ℚ))
      have hj_lt : j < N := by
        have : (j : ℚ) < (N : ℚ) := lt_of_le_of_lt hj_le hprod_lt
        exact_mod_cast this
      refine ⟨j, Finset.mem_range.mpr hj_lt, (div_le_iff₀ hN_rat).mpr hj_le,
        (le_div_iff₀ hN_rat).mpr hj_gt.le⟩
  have hfin_bound : ∀ j ∈ Finset.range N, ¬ infBin j → ∃ M, ∀ t ≥ M, ¬ inBin j t := by
    intro j _ hnot
    unfold infBin at hnot
    push Not at hnot
    exact hnot
  let bad : Finset ℕ := (Finset.range N).filter (fun j => ¬ infBin j)
  have hbad_ex : ∀ j ∈ bad, ∃ M, ∀ t ≥ M, ¬ inBin j t := fun j hj =>
    hfin_bound j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  let boundFn : ℕ → ℕ := fun j =>
    if h : j ∈ bad then (hbad_ex j h).choose else 0
  let T₀ : ℕ := bad.sup boundFn
  have hgood_after : ∀ t ≥ T₀, ∃ j ∈ Finset.range N, infBin j ∧ inBin j t := by
    intro t ht
    obtain ⟨j, hjr, hjt⟩ := hcover t
    refine ⟨j, hjr, ?_, hjt⟩
    by_contra hnot
    have hjbad : j ∈ bad := Finset.mem_filter.mpr ⟨hjr, hnot⟩
    have hle : (hbad_ex j hjbad).choose ≤ T₀ := by
      have := Finset.le_sup (f := boundFn) hjbad
      simpa [boundFn, hjbad] using this
    exact (hbad_ex j hjbad).choose_spec t (le_trans hle ht) hjt
  have hclose_bins : ∀ j₁ ∈ Finset.range N, ∀ j₂ ∈ Finset.range N,
      infBin j₁ → infBin j₂ → j₂ ≤ j₁ + 1 := by
    intro j₁ hj₁ j₂ hj₂ hinf1 hinf2
    by_contra hfar
    have hsep : j₁ + 2 ≤ j₂ := by omega
    have hj₂_lt : j₂ < N := Finset.mem_range.mp hj₂
    let a₁ : ℚ := ((j₁ + 1 : ℕ) : ℚ) / (N : ℚ)
    let b₂ : ℚ := (j₂ : ℚ) / (N : ℚ)
    have ha₁_pos : 0 < a₁ := div_pos (by positivity) hN_rat
    have hab : a₁ < b₂ := by
      apply div_lt_div_of_pos_right _ hN_rat
      exact_mod_cast (by omega : j₁ + 1 < j₂)
    have hb₂_lt : b₂ < 1 := by
      rw [div_lt_one hN_rat]
      exact_mod_cast hj₂_lt
    let a₂ : ℚ := (2 * a₁ + b₂) / 3
    let b₁ : ℚ := (a₁ + 2 * b₂) / 3
    have h1 : a₁ < a₂ := by dsimp [a₂]; linarith
    have h2 : a₂ < b₁ := by dsimp [a₂, b₁]; linarith
    have h3 : b₁ < b₂ := by dsimp [b₁]; linarith
    refine hno a₁ a₂ b₁ b₂ ha₁_pos h1 h2 h3 hb₂_lt ⟨?_, ?_⟩
    · intro n; obtain ⟨t, htn, _, hle⟩ := hinf1 n; exact ⟨t, htn, hle⟩
    · intro n; obtain ⟨t, htn, hge, _⟩ := hinf2 n; exact ⟨t, htn, hge⟩
  refine ⟨T₀, fun s hs t ht => ?_⟩
  obtain ⟨j₁, hj₁r, hj₁inf, hjs⟩ := hgood_after s hs
  obtain ⟨j₂, hj₂r, hj₂inf, hjt⟩ := hgood_after t ht
  have h12 : j₂ ≤ j₁ + 1 := hclose_bins j₁ hj₁r j₂ hj₂r hj₁inf hj₂inf
  have h21 : j₁ ≤ j₂ + 1 := hclose_bins j₂ hj₂r j₁ hj₁r hj₂inf hj₁inf
  have hdiff_q : |x s - x t| ≤ 2 / (N : ℚ) := by
    rw [abs_le]
    have h12q : (j₂ : ℚ) ≤ (j₁ : ℚ) + 1 := by exact_mod_cast h12
    have h21q : (j₁ : ℚ) ≤ (j₂ : ℚ) + 1 := by exact_mod_cast h21
    have hjs1 : (j₁ : ℚ) / (N : ℚ) ≤ x s := hjs.1
    have hjs2 : x s ≤ ((j₁ : ℚ) + 1) / (N : ℚ) := by simpa [Nat.cast_add, Nat.cast_one] using hjs.2
    have hjt1 : (j₂ : ℚ) / (N : ℚ) ≤ x t := hjt.1
    have hjt2 : x t ≤ ((j₂ : ℚ) + 1) / (N : ℚ) := by simpa [Nat.cast_add, Nat.cast_one] using hjt.2
    constructor
    · have : -2 / (N : ℚ) ≤ ((j₁ : ℚ) - ((j₂ : ℚ) + 1)) / (N : ℚ) := by
        apply div_le_div_of_nonneg_right (by linarith) hN_rat.le
      calc -(2 / (N : ℚ)) = -2 / (N : ℚ) := by ring
        _ ≤ ((j₁ : ℚ) - ((j₂ : ℚ) + 1)) / (N : ℚ) := this
        _ = (j₁ : ℚ) / (N : ℚ) - ((j₂ : ℚ) + 1) / (N : ℚ) := by ring
        _ ≤ x s - x t := by linarith
    · have : (((j₁ : ℚ) + 1) - (j₂ : ℚ)) / (N : ℚ) ≤ 2 / (N : ℚ) := by
        apply div_le_div_of_nonneg_right (by linarith) hN_rat.le
      calc x s - x t ≤ ((j₁ : ℚ) + 1) / (N : ℚ) - (j₂ : ℚ) / (N : ℚ) := by linarith
        _ = (((j₁ : ℚ) + 1) - (j₂ : ℚ)) / (N : ℚ) := by ring
        _ ≤ 2 / (N : ℚ) := this
  rw [Real.dist_eq]
  have hdiff_r : |(x s : ℝ) - (x t : ℝ)| ≤ (2 : ℝ) / (N : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hdiff_q
    push_cast at h
    exact h
  exact lt_of_le_of_lt hdiff_r h2N

/-! ### Part 3: Convergence of Market Prices (Theorem 3.2, `thm:convergence`) -/

/-- Every true `Δ₀` sentence has equilibrium price converging to `1`. -/
theorem tendsto_one_delta0_true (M : VFMarket env) {P : Sentence}
    (hPd0 : P.IsDelta0) (htrue : evalSentence env P) :
    Tendsto (fun t => (M.eqPrice t P : ℝ)) atTop (nhds 1) := by
  by_cases htop : P = Sentence.top
  · subst htop
    have hconst : (fun t => (M.eqPrice t Sentence.top : ℝ)) = fun _ => (1 : ℝ) := by
      funext t; simp [M.eqPrice_top t]
    rw [hconst]
    exact tendsto_const_nhds
  · by_cases hbot : P = Sentence.bot
    · subst hbot
      exact absurd htrue (evalSentence_bot env)
    · have hPtr : IsTradable P := ⟨htop, hbot⟩
      obtain ⟨t₀, b, hres0⟩ := M.reality.complete P hPd0
      have hb : b = true := (M.reality.sound t₀ P b hres0).mp htrue
      subst hb
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      let a₁ : ℚ := 1 - 1 / ((m + 2 : ℕ) : ℚ)
      let a₂ : ℚ := (a₁ + 1) / 2
      have hm2_pos : (0 : ℚ) < ((m + 2 : ℕ) : ℚ) := by positivity
      have ha₁_pos : 0 < a₁ := by
        dsimp [a₁]
        have : 1 / ((m + 2 : ℕ) : ℚ) < 1 := by
          rw [div_lt_one hm2_pos]; exact_mod_cast (by omega : 1 < m + 2)
        linarith
      have ha₁_lt1 : a₁ < 1 := by
        dsimp [a₁]; linarith [div_pos one_pos hm2_pos]
      have ha₁₂ : a₁ < a₂ := by dsimp [a₂]; linarith
      have ha₂_lt1 : a₂ < 1 := by dsimp [a₂]; linarith
      obtain ⟨k, hk⟩ := M.father.bijective.2 (buyOnlyAgent P a₁ a₂ ha₁_pos ha₁₂ ha₂_lt1)
      have htraj := M.buyOnlyAgent_trajectory k t₀ hPd0 hPtr a₁ a₂ ha₁_pos ha₁₂ ha₂_lt1 hk hres0
      let N : ℕ := max (k + 1) (t₀ + 1)
      have hN_k : k + 1 ≤ N := le_max_left _ _
      have hN_t0 : t₀ < N := Nat.lt_of_succ_le (le_max_right _ _)
      have hinit : M.father.endowment k ≤ M.state N k Sentence.top := by
        have h1 := (htraj N hN_k).2.1
        have h2 := (htraj N hN_k).2.2.2.1 hN_t0
        rw [h2, mul_zero, add_zero] at h1
        exact h1
      have hmono : ∀ t ≥ N, M.state t k Sentence.top ≤ M.state (t + 1) k Sentence.top := by
        intro t ht
        have h1 := (htraj t (le_trans hN_k ht)).2.2.1
        have h2 := (htraj t (le_trans hN_k ht)).2.2.2.1 (lt_of_lt_of_le hN_t0 ht)
        have h3 := (htraj (t + 1) (by omega)).2.2.2.1 (by omega)
        rw [h2, h3, mul_zero, add_zero, add_zero] at h1
        exact h1
      have hstep : ∀ t ≥ N, M.eqPrice t P ≤ a₁ →
          (2 - a₁) * M.state t k Sentence.top ≤ M.state (t + 1) k Sentence.top :=
        fun t ht hpa1 => (htraj t (le_trans hN_k ht)).2.2.2.2 (lt_of_lt_of_le hN_t0 ht) hpa1
      obtain ⟨T, hT⟩ := eventually_not_of_exp_growth (M.father.endowment_pos k) (by linarith)
        (M.cash_bddAbove k) hinit hmono hstep
      refine ⟨T, fun t ht => ?_⟩
      have hgt : a₁ < M.eqPrice t P := lt_of_not_ge (hT t ht)
      have hle1 : M.eqPrice t P ≤ 1 := (M.eqPrice_mem_Icc t P).2
      rw [Real.dist_eq, abs_of_nonpos (by
        have : (M.eqPrice t P : ℝ) ≤ 1 := by exact_mod_cast hle1
        linarith)]
      have hgt_r : (a₁ : ℝ) < (M.eqPrice t P : ℝ) := by exact_mod_cast hgt
      have hm2_r : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) < ε := by
        have h1 : (1 : ℝ) / ε < ((m + 2 : ℕ) : ℝ) := by
          push_cast; linarith
        have h2 : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) * ε := by
          rwa [div_lt_iff₀ hε] at h1
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ))).mpr (by linarith)
      have ha₁_r : (a₁ : ℝ) = 1 - 1 / ((m + 2 : ℕ) : ℝ) := by
        dsimp [a₁]; push_cast; ring
      linarith

private theorem sum_telescope_buySell {U s : ℕ → ℚ} {c : ℚ} {N : ℕ}
    (hstep : ∀ j ≥ N, c * (s j - s (j + 1)) ≤ U (j + 1) - U j) :
    ∀ {a b : ℕ}, N ≤ a → a ≤ b → c * (s a - s b) ≤ U b - U a := by
  intro a b ha hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hih := ih (Nat.le_add_right a d)
    have hs := hstep (a + d) (by omega)
    have hadd : a + (d + 1) = (a + d) + 1 := by omega
    rw [hadd]
    linarith

private theorem price_convergence_sigma (M : VFMarket env) {P : Sentence} (hPsig : P.IsSigma) :
    ∃ L : ℝ, Tendsto (fun t => (M.eqPrice t P : ℝ)) atTop (nhds L) := by
  apply tendsto_of_no_oscillation_Icc (fun t => M.eqPrice_mem_Icc t P)
  intro a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 ⟨hlow, hhigh⟩
  obtain ⟨k, hk⟩ := M.father.bijective.2 (buySellAgent P a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4)
  have htraj := M.buySellAgent_trajectory k hPsig a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 hk
  let U : ℕ → ℚ := fun t => M.state t k Sentence.top + a₂ * M.state t k P
  let r : ℚ := 1 + (b₁ - a₂)
  have hr : 1 < r := by dsimp [r]; linarith
  have hUmono : ∀ t ≥ k + 1, U t ≤ U (t + 1) := fun t ht => (htraj t ht).2.2.1
  have hUtel : ∀ t ≥ k + 1,
      (b₁ - a₂) * (M.state t k P - M.state (t + 1) k P) ≤ U (t + 1) - U t :=
    fun t ht => (htraj t ht).2.2.2.1
  have hpow : ∀ m : ℕ, ∃ t ≥ k + 1, r ^ m * M.father.endowment k ≤ U t := by
    intro m
    induction m with
    | zero =>
      exact ⟨k + 1, le_rfl, by simpa using (htraj (k + 1) le_rfl).2.1⟩
    | succ m ih =>
      obtain ⟨t, htk, htm⟩ := ih
      obtain ⟨t₁, ht₁t, hpa1⟩ := hlow t
      have ht₁k : k + 1 ≤ t₁ := le_trans htk ht₁t
      have hU_t₁ : U t ≤ U t₁ := mono_le_of_step hUmono htk ht₁t
      have hs_t₁ : U t₁ ≤ M.state (t₁ + 1) k P := (htraj t₁ ht₁k).2.2.2.2.1 hpa1
      have hU_step : U t₁ ≤ U (t₁ + 1) := hUmono t₁ ht₁k
      obtain ⟨t₂, ht₂, hpb2⟩ := hhigh (t₁ + 1)
      have hs_t₂ : M.state (t₂ + 1) k P = 0 := (htraj t₂ (by omega)).2.2.2.2.2 hpb2
      have htel := sum_telescope_buySell hUtel (a := t₁ + 1) (b := t₂ + 1) (by omega) (by omega)
      rw [hs_t₂, sub_zero] at htel
      have hgrow : r * U t₁ ≤ U (t₂ + 1) := by
        dsimp [r]
        nlinarith
      refine ⟨t₂ + 1, by omega, ?_⟩
      calc r ^ (m + 1) * M.father.endowment k = r * (r ^ m * M.father.endowment k) := by
            rw [pow_succ]; ring
        _ ≤ r * U t := mul_le_mul_of_nonneg_left htm (by linarith)
        _ ≤ r * U t₁ := mul_le_mul_of_nonneg_left hU_t₁ (by linarith)
        _ ≤ U (t₂ + 1) := hgrow
  obtain ⟨B, hB⟩ := M.cash_bddAbove k
  obtain ⟨m, hm⟩ := exists_pow_mul_gt (B := B) hr (M.father.endowment_pos k)
  obtain ⟨t, htk, htm⟩ := hpow m
  obtain ⟨t₂, ht₂t, hpb2⟩ := hhigh t
  have hU_t₂ : U t ≤ U (t₂ + 1) := mono_le_of_step hUmono htk (by omega)
  have hs_t₂ : M.state (t₂ + 1) k P = 0 := (htraj t₂ (by omega)).2.2.2.2.2 hpb2
  have hcash : M.state (t₂ + 1) k Sentence.top = U (t₂ + 1) := by
    dsimp [U]; rw [hs_t₂, mul_zero, add_zero]
  linarith [hB (t₂ + 1)]

/-- **Theorem 3.2 (Price Convergence, `thm:convergence`, lines 550–556)**:
for every sentence `P`, the equilibrium price sequence `M.eqPrice t P` converges in `ℝ`. -/
theorem price_convergence (M : VFMarket env) (P : Sentence) :
    ∃ L : ℝ, Tendsto (fun t => (M.eqPrice t P : ℝ)) atTop (nhds L) := by
  cases P with
  | delta0 φ =>
    by_cases h : evalSentence env (.delta0 φ)
    · exact ⟨1, M.tendsto_one_delta0_true trivial h⟩
    · have hneg : evalSentence env (Sentence.delta0 φ).neg :=
        (evalSentence_neg env (.delta0 φ)).mpr h
      have ht := M.tendsto_one_delta0_true
        ((Sentence.isDelta0_neg_iff (Sentence.delta0 φ)).mpr trivial) hneg
      refine ⟨0, ?_⟩
      have heq : (fun t => (M.eqPrice t (.delta0 φ) : ℝ)) =
          fun t => 1 - (M.eqPrice t (Sentence.delta0 φ).neg : ℝ) := by
        funext t
        have hpn := M.eqPrice_neg t (.delta0 φ)
        have hpn_r : (M.eqPrice t (Sentence.delta0 φ).neg : ℝ) =
            1 - (M.eqPrice t (.delta0 φ) : ℝ) := by exact_mod_cast hpn
        linarith
      rw [heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  | quant pol r body =>
    cases pol
    · exact M.price_convergence_sigma trivial
    · have hsig : (Sentence.quant .pi r body).neg.IsSigma :=
        (Sentence.isSigma_neg_iff _).mpr trivial
      obtain ⟨L, hL⟩ := M.price_convergence_sigma hsig
      refine ⟨1 - L, ?_⟩
      have heq : (fun t => (M.eqPrice t (.quant .pi r body) : ℝ)) =
          fun t => 1 - (M.eqPrice t (Sentence.quant .pi r body).neg : ℝ) := by
        funext t
        have hpn := M.eqPrice_neg t (.quant .pi r body)
        have hpn_r : (M.eqPrice t (Sentence.quant .pi r body).neg : ℝ) =
            1 - (M.eqPrice t (.quant .pi r body) : ℝ) := by exact_mod_cast hpn
        linarith
      rw [heq]
      exact (tendsto_const_nhds (x := (1 : ℝ))).sub hL

/-- Long-run limiting price `ϖ^∞(P) = lim_{t → ∞} ϖ*(t, P)` (Theorem 3.2). -/
noncomputable def longRunPrice (M : VFMarket env) (P : Sentence) : ℝ :=
  (M.price_convergence P).choose

theorem tendsto_longRunPrice (M : VFMarket env) (P : Sentence) :
    Tendsto (fun t => (M.eqPrice t P : ℝ)) atTop (nhds (M.longRunPrice P)) :=
  (M.price_convergence P).choose_spec

theorem longRunPrice_eq_of_tendsto (M : VFMarket env) {P : Sentence} {L : ℝ}
    (h : Tendsto (fun t => (M.eqPrice t P : ℝ)) atTop (nhds L)) :
    M.longRunPrice P = L :=
  tendsto_nhds_unique (M.tendsto_longRunPrice P) h

theorem longRunPrice_neg (M : VFMarket env) (P : Sentence) :
    M.longRunPrice P.neg = 1 - M.longRunPrice P := by
  apply M.longRunPrice_eq_of_tendsto
  have heq : (fun t => (M.eqPrice t P.neg : ℝ)) = fun t => 1 - (M.eqPrice t P : ℝ) := by
    funext t; exact_mod_cast M.eqPrice_neg t P
  rw [heq]
  exact (tendsto_const_nhds (x := (1 : ℝ))).sub (M.tendsto_longRunPrice P)

theorem longRunPrice_mem_Icc (M : VFMarket env) (P : Sentence) :
    0 ≤ M.longRunPrice P ∧ M.longRunPrice P ≤ 1 := by
  refine ⟨ge_of_tendsto (M.tendsto_longRunPrice P) (Eventually.of_forall fun t => ?_),
    le_of_tendsto (M.tendsto_longRunPrice P) (Eventually.of_forall fun t => ?_)⟩
  · exact_mod_cast (M.eqPrice_mem_Icc t P).1
  · exact_mod_cast (M.eqPrice_mem_Icc t P).2

theorem longRunPrice_le_of_le (M : VFMarket env) {P : Sentence} {c : ℝ}
    (h : ∀ t, (M.eqPrice t P : ℝ) ≤ c) :
    M.longRunPrice P ≤ c :=
  le_of_tendsto (M.tendsto_longRunPrice P) (Eventually.of_forall h)

/-! ### Part 4: Positive Scope of Theorem 3.4 (`thm:main`) and Corollary 3.5 (`cor:main`) -/

/-- Positive scope of Theorem 3.4 (`thm:main`) on `Δ₀`: every constructively true `Δ₀` sentence
converges to long-run price `1`. -/
theorem learning_constructive_truth_delta0 (M : VFMarket env) {P : Sentence}
    (hPd0 : P.IsDelta0) (hct : IsConstructivelyTrue env P) :
    M.longRunPrice P = 1 := by
  cases P with
  | delta0 φ =>
    have ht : evalSentence env (.delta0 φ) := (isConstructivelyTrue_delta0_iff env φ).mp hct
    exact M.longRunPrice_eq_of_tendsto (M.tendsto_one_delta0_true trivial ht)
  | quant _ _ _ => cases hPd0

/-- Positive scope of Theorem 3.4 (`thm:main`) on `Σ₁`: every constructively true `Σ₁` sentence
converges to long-run price `1`. -/
theorem learning_constructive_truth_sigma1 (M : VFMarket env) (body : QF)
    (hct : IsConstructivelyTrue env (.quant .sigma 0 body)) :
    M.longRunPrice (.quant .sigma 0 body) = 1 := by
  set P := Sentence.quant .sigma 0 body
  obtain ⟨n, hQtrue⟩ := Sentence.exists_play_singleton_true_of_sigma1 env body hct
  set Q := P.play {n}
  have hQd0 : Q.IsDelta0 := Sentence.play_sigma1_isDelta0 body {n}
  obtain ⟨t₀, b, hres0⟩ := M.reality.complete Q hQd0
  have hb : b = true := (M.reality.sound t₀ Q b hres0).mp hQtrue
  subst hb
  apply M.longRunPrice_eq_of_tendsto
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  let a₁ : ℚ := 1 - 1 / ((m + 2 : ℕ) : ℚ)
  let a₂ : ℚ := (a₁ + 1) / 2
  have hm2_pos : (0 : ℚ) < ((m + 2 : ℕ) : ℚ) := by positivity
  have ha₁_pos : 0 < a₁ := by
    dsimp [a₁]
    have : 1 / ((m + 2 : ℕ) : ℚ) < 1 := by
      rw [div_lt_one hm2_pos]; exact_mod_cast (by omega : 1 < m + 2)
    linarith
  have ha₁_lt1 : a₁ < 1 := by dsimp [a₁]; linarith [div_pos one_pos hm2_pos]
  have ha₁₂ : a₁ < a₂ := by dsimp [a₂]; linarith
  have ha₂_lt1 : a₂ < 1 := by dsimp [a₂]; linarith
  obtain ⟨k, hk⟩ := M.father.bijective.2 (buyPlayAgent P {n} a₁ a₂ ha₁_pos ha₁₂ ha₂_lt1)
  have htraj := M.buyPlayAgent_trajectory k t₀ body n a₁ a₂ ha₁_pos ha₁₂ ha₂_lt1 hk hres0
  let N : ℕ := max (k + 1) (t₀ + 1)
  have hN_k : k + 1 ≤ N := le_max_left _ _
  have hN_t0 : t₀ < N := Nat.lt_of_succ_le (le_max_right _ _)
  have hinit : M.father.endowment k ≤ M.state N k Sentence.top := by
    have h1 := (htraj N hN_k).2.1
    have h2 := (htraj N hN_k).2.2.2.1 hN_t0
    rw [h2, mul_zero, add_zero] at h1
    exact h1
  have hmono : ∀ t ≥ N, M.state t k Sentence.top ≤ M.state (t + 1) k Sentence.top := by
    intro t ht
    have h1 := (htraj t (le_trans hN_k ht)).2.2.1
    have h2 := (htraj t (le_trans hN_k ht)).2.2.2.1 (lt_of_lt_of_le hN_t0 ht)
    have h3 := (htraj (t + 1) (by omega)).2.2.2.1 (by omega)
    rw [h2, h3, mul_zero, add_zero, add_zero] at h1
    exact h1
  have hstep : ∀ t ≥ N, M.eqPrice t P ≤ a₁ →
      (2 - a₁) * M.state t k Sentence.top ≤ M.state (t + 1) k Sentence.top :=
    fun t ht hpa1 => (htraj t (le_trans hN_k ht)).2.2.2.2 (lt_of_lt_of_le hN_t0 ht) hpa1
  obtain ⟨T, hT⟩ := eventually_not_of_exp_growth (M.father.endowment_pos k) (by linarith)
    (M.cash_bddAbove k) hinit hmono hstep
  refine ⟨T, fun t ht => ?_⟩
  have hgt : a₁ < M.eqPrice t P := lt_of_not_ge (hT t ht)
  have hle1 : M.eqPrice t P ≤ 1 := (M.eqPrice_mem_Icc t P).2
  rw [Real.dist_eq, abs_of_nonpos (by
    have : (M.eqPrice t P : ℝ) ≤ 1 := by exact_mod_cast hle1
    linarith)]
  have hgt_r : (a₁ : ℝ) < (M.eqPrice t P : ℝ) := by exact_mod_cast hgt
  have hm2_r : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) < ε := by
    have h1 : (1 : ℝ) / ε < ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) * ε := by rwa [div_lt_iff₀ hε] at h1
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ))).mpr (by linarith)
  have ha₁_r : (a₁ : ℝ) = 1 - 1 / ((m + 2 : ℕ) : ℝ) := by dsimp [a₁]; push_cast; ring
  linarith

/-- Positive scope of Corollary 3.5 (`cor:main`) on `Δ₀`: every constructively false `Δ₀` sentence
converges to long-run price `0`. -/
theorem learning_constructive_falsehood_delta0 (M : VFMarket env) {P : Sentence}
    (hPd0 : P.IsDelta0) (hcf : IsConstructivelyFalse env P) :
    M.longRunPrice P = 0 := by
  have h1 : M.longRunPrice P.neg = 1 :=
    M.learning_constructive_truth_delta0 ((Sentence.isDelta0_neg_iff P).mpr hPd0)
      ((isConstructivelyFalse_iff env P).mp hcf)
  have hneg := M.longRunPrice_neg P
  linarith

/-- Positive scope of Corollary 3.5 (`cor:main`) on `Π₁`: every constructively false `Π₁` sentence
converges to long-run price `0`. -/
theorem learning_constructive_falsehood_pi1 (M : VFMarket env) (body : QF)
    (hcf : IsConstructivelyFalse env (.quant .pi 0 body)) :
    M.longRunPrice (.quant .pi 0 body) = 0 := by
  have h1 : M.longRunPrice (Sentence.quant .pi 0 body).neg = 1 := by
    have hneg_eq : (Sentence.quant .pi 0 body).neg = Sentence.quant .sigma 0 body.neg :=
      Sentence.neg_quant_pi 0 body
    have hct : IsConstructivelyTrue env (Sentence.quant .sigma 0 body.neg) := by
      rw [← hneg_eq]
      exact (isConstructivelyFalse_iff env _).mp hcf
    rw [hneg_eq]
    exact M.learning_constructive_truth_sigma1 body.neg hct
  have hneg := M.longRunPrice_neg (.quant .pi 0 body)
  linarith

end VFMarket

/-! ### Part 5: Refutation of Unrestricted `thm:main` and `cor:main` -/

private theorem sum_half_pow_range (n : ℕ) :
    ∑ s ∈ Finset.range n, (1 / 2 : ℚ) ^ (s + 1) = 1 - (1 / 2 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Explicit Father of Agents satisfying every standing hypothesis of `def:vfmarket`:
bijection `ℕ ≃ PolyTimeAgentCore` placing `passiveBuyer existsBot 10` at index `0` with
endowment `b₀ = 100` and `b_{k+1} = 2^{-(k+1)}` (total endowment `101`). -/
noncomputable def counterexampleFather : FatherOfAgents :=
  let e : ℕ ≃ PolyTimeAgentCore := nonempty_equiv_polyTimeAgentCore.some
  let β₀ : PolyTimeAgentCore := passiveBuyer existsBot 10 (by norm_num)
  let eqv : ℕ ≃ PolyTimeAgentCore := e.trans (@Equiv.swap _ (Classical.decEq _) (e 0) β₀)
  { agent := eqv
    bijective := eqv.bijective
    endowment := fun k => if k = 0 then 100 else (1 / 2 : ℚ) ^ k
    endowment_pos := fun k => by
      by_cases hk : k = 0
      · simp [hk]
      · simp [hk]
    endowment_summable := by
      rw [← summable_nat_add_iff 1]
      have hfun : (fun k : ℕ => (((if k + 1 = 0 then (100 : ℚ)
            else (1 / 2 : ℚ) ^ (k + 1)) : ℚ) : ℝ)) =
          fun k : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        funext k
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        push_cast
        rw [pow_succ']
      rw [hfun]
      exact (summable_geometric_two).mul_left (1 / 2 : ℝ) }

theorem counterexampleFather_agent_zero :
    counterexampleFather.agent 0 = passiveBuyer existsBot 10 (by norm_num) := by
  unfold counterexampleFather
  dsimp only [Equiv.trans_apply]
  exact @Equiv.swap_apply_left _ (Classical.decEq _) _ _

theorem counterexampleFather_endowment_zero : counterexampleFather.endowment 0 = 100 := by
  unfold counterexampleFather; simp

theorem sum_counterexampleFather_endowment_le (t : ℕ) :
    ∑ s ∈ Finset.range (t + 1), counterexampleFather.endowment s ≤ 101 := by
  rw [Finset.sum_range_succ']
  have h0 : counterexampleFather.endowment 0 = 100 := counterexampleFather_endowment_zero
  have hrest : ∑ s ∈ Finset.range t, counterexampleFather.endowment (s + 1) =
      ∑ s ∈ Finset.range t, (1 / 2 : ℚ) ^ (s + 1) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold counterexampleFather; simp
  rw [h0, hrest, sum_half_pow_range]
  have hpow : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ t := by positivity
  linarith

/-- Full VF-game prediction market witnessing the refutation of `thm:main` and `cor:main`
for every atomic environment `env`. -/
noncomputable def counterexampleMarket (env : ℕ → ℕ → Bool) : VFMarket env :=
  ⟨counterexampleFather, canonicalEmpiricalReality env⟩

private theorem agentWealth_eq_of_supp_two (inv : Inventory) {P : Sentence} (hP : IsTradable P)
    (hsupp : ∀ R, R ≠ Sentence.top → R ≠ P → inv R = 0) :
    agentWealth inv = inv Sentence.top + (1 / 2 : ℚ) * inv P := by
  classical
  have hsub : inv.support ⊆ ({Sentence.top, P} : Finset Sentence) := by
    intro R hR
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    exact Finsupp.mem_support_iff.mp hR (hsupp R h.1 h.2)
  have hne : Sentence.top ≠ P := hP.1.symm
  have hsum : agentWealth inv =
      ∑ R ∈ ({Sentence.top, P} : Finset Sentence), sentenceWeight R * inv R := by
    have heq : inv = inv.sum (fun R q => Finsupp.single R q) := (Finsupp.sum_single inv).symm
    conv_lhs => rw [heq]
    unfold Finsupp.sum
    rw [agentWealth_finset_sum]
    rw [Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun R _ => agentWealth_single R (inv R)
    · intro R _ hnot
      dsimp only
      rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_zero, agentWealth_zero]
  rw [hsum, Finset.sum_pair hne, sentenceWeight_top, sentenceWeight_tradable hP, one_mul]

/-- At every round `t`, the equilibrium price of `∀ x, ⊤` in `counterexampleMarket env` is
bounded above by `3/4` because passive agent `0` never plays `existsBot`, stays solvent with
cash `≥ 99`, and outbids all remaining agents combined whenever `ϖ*(t, ∀ x, ⊤) > 3/4`. -/
theorem counterexampleMarket_eqPrice_forallTop_le (env : ℕ → ℕ → Bool) (t : ℕ) :
    (counterexampleMarket env).eqPrice t forallTop ≤ 3 / 4 := by
  set M := counterexampleMarket env
  set invs0 := M.phase0 t (M.state t)
  have h0_mem : 0 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ t)
  have htraj := M.passiveBuyer_zero_trajectory existsBot_isSigma 10 (by norm_num)
    counterexampleFather_agent_zero t
  have hsupp0 : ∀ R, R ≠ Sentence.top → R ≠ existsBot → invs0 0 R = 0 := htraj.1
  have hW0 : 100 ≤ agentWealth (invs0 0) := by
    have := htraj.2
    rwa [show M.father.endowment 0 = 100 from counterexampleFather_endowment_zero] at this
  have hWtot : ∑ k ∈ Finset.range (t + 1), agentWealth (invs0 k) ≤ 101 := by
    rw [M.totalWealth_phase0 t]
    exact sum_counterexampleFather_endowment_le t
  set Wother := ∑ k ∈ (Finset.range (t + 1)).erase 0, agentWealth (invs0 k)
  have hWother_le : Wother ≤ 1 := by
    rw [← Finset.add_sum_erase _ _ h0_mem] at hWtot
    linarith
  have hforall_ne_exists : forallTop ≠ existsBot := by
    intro h
    have hpi : existsBot.IsPi := h ▸ forallTop_isPi
    have hsig : existsBot.IsSigma := existsBot_isSigma
    cases h1 : existsBot with
    | delta0 _ => rw [h1] at hsig; exact hsig
    | quant pol _ _ =>
      cases pol
      · rw [h1] at hpi; exact hpi
      · rw [h1] at hsig; exact hsig
  have hinv0_ft : invs0 0 forallTop = 0 :=
    hsupp0 forallTop forallTop_ne_top hforall_ne_exists
  have hinv0_eb_le : invs0 0 existsBot ≤ 2 := by
    have hsym := M.phase0_pair_symm t (isTradable_of_isSigma existsBot_isSigma)
    rw [existsBot_neg] at hsym
    have hle1 : invs0 0 existsBot ≤ ∑ k ∈ Finset.range (t + 1), invs0 k existsBot :=
      Finset.single_le_sum (f := fun k => invs0 k existsBot)
        (fun k _ => M.phase0_nonneg t k existsBot) h0_mem
    have hft_sum : ∑ k ∈ Finset.range (t + 1), invs0 k forallTop =
        ∑ k ∈ (Finset.range (t + 1)).erase 0, invs0 k forallTop := by
      rw [← Finset.add_sum_erase _ _ h0_mem, hinv0_ft, zero_add]
    have hft_le : ∑ k ∈ (Finset.range (t + 1)).erase 0, invs0 k forallTop ≤ 2 * Wother := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ =>
        inv_tradable_le_two_mul_agentWealth (M.phase0_nonneg t k)
          (isTradable_of_isPi forallTop_isPi)
    linarith
  have hcash0 : 99 ≤ invs0 0 Sentence.top := by
    have hw := agentWealth_eq_of_supp_two (invs0 0) (isTradable_of_isSigma existsBot_isSigma) hsupp0
    linarith
  let d0 := DemandSchedule.buyRamp (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num)
  have htr0 : (M.father.agent 0).1.trader t (invs0 0) = Finsupp.single existsBot d0 := by
    change (counterexampleFather.agent 0).1.trader t (invs0 0) = _
    rw [counterexampleFather_agent_zero]
    exact passiveBuyer_trader existsBot 10 (by norm_num) t (invs0 0)
  have haff0 : M.canAfford t 0 (invs0 0) = true := by
    have hsell : d0.maxSell ≤ invs0 0 existsBot := by
      rw [DemandSchedule.maxSell_buyRamp]; exact M.phase0_nonneg t 0 existsBot
    have hbuy : d0.maxBuyCost ≤ invs0 0 Sentence.top := by
      have hle := DemandSchedule.maxBuyCost_buyRamp_le (a := (1 / 4 : ℚ)) (b := (1 / 2 : ℚ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℚ) ≤ 10)
      linarith
    exact (M.phase1_single_tradable_trader t 0 invs0 (isTradable_of_isSigma existsBot_isSigma)
      d0 (Nat.zero_lt_succ t) htr0 hsell hbuy).1
  by_contra hgt
  push Not at hgt
  set p := M.eqPrice t forallTop
  set q := M.eqPrice t existsBot
  have hq_eq : q = 1 - p := by
    have := M.eqPrice_neg t forallTop
    rwa [forallTop_neg] at this
  have hq_lt : q < 1 / 4 := by linarith
  have hp0 : 0 ≤ p := (M.eqPrice_mem_Icc t forallTop).1
  have hp1 : p ≤ 1 := (M.eqPrice_mem_Icc t forallTop).2
  have hq1 : q ≤ 1 := (M.eqPrice_mem_Icc t existsBot).2
  have hdem0_eb : (M.effDemand t 0 (invs0 0) existsBot).eval q = 10 := by
    rw [M.effDemand_of_afford (Nat.zero_lt_succ t) haff0 (isTradable_of_isSigma existsBot_isSigma),
      htr0, Finsupp.single_eq_same]
    exact DemandSchedule.eval_buyRamp_le (a := (1 / 4 : ℚ)) (b := (1 / 2 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℚ) ≤ 10) hq_lt.le
  have hdem_eb_ge : 8 ≤ (M.marketDemand t existsBot).eval q := by
    rw [M.eval_marketDemand t existsBot q, ← Finset.add_sum_erase _ _ h0_mem, hdem0_eb]
    have hother_ge : -2 * Wother ≤
        ∑ k ∈ (Finset.range (t + 1)).erase 0, (M.effDemand t k (invs0 k) existsBot).eval q := by
      have hneg : ∑ k ∈ (Finset.range (t + 1)).erase 0, (-2 * agentWealth (invs0 k)) ≤
          ∑ k ∈ (Finset.range (t + 1)).erase 0, (M.effDemand t k (invs0 k) existsBot).eval q := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 := M.effDemand_eval_ge_neg_inv t k (invs0 k) existsBot
          (M.phase0_nonneg t k existsBot) hq1
        have h2 := inv_tradable_le_two_mul_agentWealth (M.phase0_nonneg t k)
          (isTradable_of_isSigma existsBot_isSigma)
        linarith
      rwa [← Finset.mul_sum] at hneg
    linarith
  have hdem0_ft : (M.effDemand t 0 (invs0 0) forallTop).eval p = 0 := by
    rw [M.effDemand_of_afford (Nat.zero_lt_succ t) haff0 (isTradable_of_isPi forallTop_isPi),
      htr0, Finsupp.single_eq_of_ne hforall_ne_exists, DemandSchedule.eval_zero_schedule]
  have hdem_ft_le : p * (M.marketDemand t forallTop).eval p ≤ 1 := by
    rw [M.eval_marketDemand t forallTop p, ← Finset.add_sum_erase _ _ h0_mem, hdem0_ft,
      zero_add, Finset.mul_sum]
    have hle : ∑ k ∈ (Finset.range (t + 1)).erase 0,
          p * (M.effDemand t k (invs0 k) forallTop).eval p ≤ Wother := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 := M.mul_effDemand_eval_le_inv_top t k (invs0 k) forallTop
        (M.phase0_nonneg t k Sentence.top) hp0 hp1
      have h2 := inv_top_le_agentWealth (M.phase0_nonneg t k)
      linarith
    linarith
  have hclear : (M.marketDemand t forallTop).eval p = (M.marketDemand t existsBot).eval q := by
    have := M.eqPrice_clears t (isTradable_of_isPi forallTop_isPi)
    rwa [forallTop_neg] at this
  rw [hclear] at hdem_ft_le
  nlinarith

private theorem counterexampleMarket_longRunPrice_forallTop_le (env : ℕ → ℕ → Bool) :
    (counterexampleMarket env).longRunPrice forallTop ≤ 3 / 4 := by
  apply (counterexampleMarket env).longRunPrice_le_of_le
  intro t
  have h := Rat.cast_le (K := ℝ).mpr (counterexampleMarket_eqPrice_forallTop_le env t)
  norm_num at h
  exact h

/-- **Refutation of Theorem 3.4 (`thm:main`, `main.tex:582`)**:
for every environment `env`, there exists a valid VF-game prediction market `M` and a
constructively true sentence `P = ∀ x, ⊤ ∈ Π₁` whose long-run price satisfies
`M.longRunPrice P ≤ 3 / 4` (and hence `M.longRunPrice P ≠ 1`). -/
theorem refute_learning_constructive_truth (env : ℕ → ℕ → Bool) :
    ∃ (M : VFMarket env) (P : Sentence),
      IsConstructivelyTrue env P ∧ M.longRunPrice P ≤ 3 / 4 ∧ M.longRunPrice P ≠ 1 := by
  have hle := counterexampleMarket_longRunPrice_forallTop_le env
  exact ⟨counterexampleMarket env, forallTop, forallTop_constructivelyTrue env, hle, by linarith⟩

/-- **Refutation of Corollary 3.5 (`cor:main`, `main.tex:590`)**:
for every environment `env`, there exists a valid VF-game prediction market `M` and a
constructively false sentence `P = ∃ x, ⊥ ∈ Σ₁` whose long-run price satisfies
`1 / 4 ≤ M.longRunPrice P` (and hence `M.longRunPrice P ≠ 0`). -/
theorem refute_learning_constructive_falsehood (env : ℕ → ℕ → Bool) :
    ∃ (M : VFMarket env) (P : Sentence),
      IsConstructivelyFalse env P ∧ (1 / 4 : ℝ) ≤ M.longRunPrice P ∧ M.longRunPrice P ≠ 0 := by
  have hle := counterexampleMarket_longRunPrice_forallTop_le env
  have hneg : (counterexampleMarket env).longRunPrice existsBot =
      1 - (counterexampleMarket env).longRunPrice forallTop := by
    rw [← forallTop_neg]
    exact (counterexampleMarket env).longRunPrice_neg forallTop
  refine ⟨counterexampleMarket env, existsBot, existsBot_constructivelyFalse env, ?_, ?_⟩
  · linarith
  · linarith

/-- Local supermartingale obstruction underlying the refutation: when a price-setter
fixes the price of `∀ x, ⊤` (and `∃ x, ⊥`) at `1/2` and its opponent player on `∃ x, ⊥` stalls
with `none`, trading any quantity `q` of `∀ x, ⊤` or `∃ x, ⊥` leaves `agentWealth` strictly
invariant, so no trader can exploit the price-setter on `{∀ x, ⊤, ∃ x, ⊥}`. -/
theorem passive_half_price_setter_wealth_invariant (inv : Inventory) (q₁ q₂ : ℚ) :
    agentWealth (inv + Finsupp.single forallTop q₁ - Finsupp.single Sentence.top ((1 / 2) * q₁) +
      Finsupp.single existsBot q₂ - Finsupp.single Sentence.top ((1 / 2) * q₂)) =
    agentWealth inv := by
  rw [agentWealth_sub, agentWealth_add, agentWealth_sub, agentWealth_add,
    agentWealth_single, agentWealth_single, agentWealth_single, agentWealth_single,
    sentenceWeight_tradable (isTradable_of_isPi forallTop_isPi),
    sentenceWeight_tradable (isTradable_of_isSigma existsBot_isSigma),
    sentenceWeight_top]
  ring

/-- Joint non-vacuity witness for the entire VF-game prediction market framework on a concrete
non-degenerate arithmetic environment `env id x := decide (x = id)`:
exhibits a genuine `VFMarket env` with bijective `FatherOfAgents`, positive summable endowments,
active round-0 trading (`marketDemand 0 existsBot` evaluates to `10` at price `0`), exact
long-run prices `1` on `⊤` and `0` on `⊥`, and `≤ 3/4` on `∀ x, ⊤`. -/
theorem vfMarket_nonvacuity :
    let env : ℕ → ℕ → Bool := fun id x => decide (x = id)
    ∃ M : VFMarket env,
      Function.Bijective M.father.agent ∧
      (∀ k, 0 < M.father.endowment k) ∧
      Summable (fun k => (M.father.endowment k : ℝ)) ∧
      (M.marketDemand 0 existsBot).eval 0 = 10 ∧
      M.longRunPrice Sentence.top = 1 ∧
      M.longRunPrice Sentence.bot = 0 ∧
      M.longRunPrice forallTop ≤ 3 / 4 := by
  let env : ℕ → ℕ → Bool := fun id x => decide (x = id)
  refine ⟨counterexampleMarket env, counterexampleFather.bijective,
    counterexampleFather.endowment_pos, counterexampleFather.endowment_summable, ?_, ?_, ?_, ?_⟩
  · set M := counterexampleMarket env
    set invs0 := M.phase0 0 (M.state 0)
    have hinv0 : invs0 0 = Finsupp.single Sentence.top 100 := by
      rw [show invs0 0 = M.phase0 0 (M.state 0) 0 from rfl, M.phase0_self,
        M.state_inactive le_rfl, zero_add]
      exact congrArg (Finsupp.single Sentence.top) counterexampleFather_endowment_zero
    let d0 := DemandSchedule.buyRamp (1 / 4) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num)
    have htr0 : (M.father.agent 0).1.trader 0 (invs0 0) = Finsupp.single existsBot d0 := by
      change (counterexampleFather.agent 0).1.trader 0 (invs0 0) = _
      rw [counterexampleFather_agent_zero]
      exact passiveBuyer_trader existsBot 10 (by norm_num) 0 (invs0 0)
    have haff0 : M.canAfford 0 0 (invs0 0) = true := by
      have hsell : d0.maxSell ≤ invs0 0 existsBot := by
        rw [DemandSchedule.maxSell_buyRamp]; exact M.phase0_nonneg 0 0 existsBot
      have hbuy : d0.maxBuyCost ≤ invs0 0 Sentence.top := by
        have hle := DemandSchedule.maxBuyCost_buyRamp_le (a := (1 / 4 : ℚ)) (b := (1 / 2 : ℚ))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℚ) ≤ 10)
        rw [hinv0, Finsupp.single_eq_same]; linarith
      exact (M.phase1_single_tradable_trader 0 0 invs0 (isTradable_of_isSigma existsBot_isSigma)
        d0 Nat.zero_lt_one htr0 hsell hbuy).1
    rw [M.eval_marketDemand 0 existsBot 0, Finset.sum_range_one,
      M.effDemand_of_afford Nat.zero_lt_one haff0 (isTradable_of_isSigma existsBot_isSigma),
      htr0, Finsupp.single_eq_same]
    exact DemandSchedule.eval_buyRamp_le (a := (1 / 4 : ℚ)) (b := (1 / 2 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℚ) ≤ 10) (by norm_num)
  · apply (counterexampleMarket env).longRunPrice_eq_of_tendsto
    have hconst : (fun t => ((counterexampleMarket env).eqPrice t Sentence.top : ℝ)) =
        fun _ => (1 : ℝ) := by
      funext t; simp [(counterexampleMarket env).eqPrice_top t]
    rw [hconst]; exact tendsto_const_nhds
  · apply (counterexampleMarket env).longRunPrice_eq_of_tendsto
    have hconst : (fun t => ((counterexampleMarket env).eqPrice t Sentence.bot : ℝ)) =
        fun _ => (0 : ℝ) := by
      funext t; simp [(counterexampleMarket env).eqPrice_bot t]
    rw [hconst]; exact tendsto_const_nhds
  · exact counterexampleMarket_longRunPrice_forallTop_le env

end Papers.arxiv_2402_14021
