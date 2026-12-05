module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Raimundo
   Saona, Jakub Svoboda, "Deterministic Sub-exponential Algorithm for Discounted-sum Games with
   Unary Weights", arXiv:2405.02479, https://arxiv.org/abs/2405.02479. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2405_02479.StrategyIteration
public import Papers.arxiv_2405_02479.TurnBasedGames

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Value Iteration for Turn-Based Discounted-Sum Games

Formalizes Value Iteration (`VI`) and Theorem 3.1(1) of Asadi, Chatterjee, Saona, and Svoboda
(`arXiv:2405.02479`).

## Main definitions

* `Papers.arxiv_2405_02479.TurnBasedGame.viIter`: the `k`-th Value Iteration iterate
  `T^k(0)` of the Bellman operator `bellmanOp`.

## Main results

* `Papers.arxiv_2405_02479.TurnBasedGame.vi_dist_le`: geometric contraction error bound
  `dist (T^k(0)) val_λ ≤ (W / (1 - λ)) * λ^k`.
* `Papers.arxiv_2405_02479.TurnBasedGame.vi_eps_approx`: `ε`-approximation of `val_λ` in
  `⌊log(W / (ε (1 - λ))) / (1 - λ)⌋ + 1` iterations.
* `Papers.arxiv_2405_02479.TurnBasedGame.vi_exact_rational_discount`: exact optimal strategy
  extraction for rational discount factors `λ = p / q` (`0 ≤ p < q`) in
  `⌊log(2 W q^(2n) / (1 - λ)) / (1 - λ)⌋ + 1` iterations.
* `Papers.arxiv_2405_02479.vi_binary_discount_counterexample`: concrete 4-vertex, `W = 2`
  game witnessing that exact Value Iteration strategy extraction cannot be bounded solely by a
  function of `n`, `W`, and `1 / (1 - λ)` without dependence on the denominator/precision of `λ`.
-/

public section

namespace Papers.arxiv_2405_02479

open Polynomial
open scoped BigOperators

namespace TurnBasedGame

variable {V : Type*} [Fintype V] (G : TurnBasedGame V)

/-- The `k`-th Value Iteration iterate `T^k(0)` starting from the zero value vector. -/
noncomputable def viIter (r : V → V → ℤ) (lam : ℝ) (k : ℕ) : V → ℝ :=
  (G.bellmanOp r lam)^[k] 0

/-- Initial Value Iteration iterate `T^0(0) = 0`. -/
@[simp]
theorem viIter_zero (r : V → V → ℤ) (lam : ℝ) : G.viIter r lam 0 = 0 := by
  unfold viIter
  rfl

/-- One-step recurrence `T^{k+1}(0) = T(T^k(0))` for Value Iteration. -/
theorem viIter_succ (r : V → V → ℤ) (lam : ℝ) (k : ℕ) :
    G.viIter r lam (k + 1) = G.bellmanOp r lam (G.viIter r lam k) :=
  Function.iterate_succ_apply' (G.bellmanOp r lam) k 0

/-- Entrywise bound `|val_λ(v)| ≤ W / (1 - λ)` on the game value vector. -/
theorem abs_gameValue_le (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (v : V) :
    |G.gameValue r lam v| ≤ (G.maxAbsReward r : ℝ) / (1 - lam) := by
  obtain ⟨σs, τs, hσs, hτs⟩ := G.bellmanOp_fixedPoint_characterization r hlam0 hlam1
  have hval : G.gameValue r lam v = G.discountedPayoff r lam σs τs v := by
    rw [congrFun (G.gameValue_eq_bellmanOp_fixedPoint r hlam0 hlam1) v]
    exact le_antisymm (hσs τs v) (hτs σs v)
  rw [hval]
  exact G.abs_discountedPayoff_le r hlam0 hlam1 σs τs v

/-- Geometric convergence of Value Iteration: `dist (T^k(0)) val_λ ≤ (W / (1 - λ)) * λ^k`. -/
theorem vi_dist_le (r : V → V → ℤ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (k : ℕ) :
    dist (G.viIter r lam k) (G.gameValue r lam) ≤
      (G.maxAbsReward r : ℝ) / (1 - lam) * lam ^ k := by
  have hbase : dist (0 : V → ℝ) (G.gameValue r lam) ≤ (G.maxAbsReward r : ℝ) / (1 - lam) := by
    have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
    rw [dist_pi_le_iff (by positivity)]
    intro v
    rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
    exact G.abs_gameValue_le r hlam0 hlam1 v
  have hstep : ∀ m : ℕ, dist (G.viIter r lam m) (G.gameValue r lam) ≤
      lam ^ m * dist (0 : V → ℝ) (G.gameValue r lam) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      conv_lhs => rw [G.viIter_succ, ← G.gameValue_isFixedPt r hlam0 hlam1]
      have hC := (G.bellmanOp_contracting r hlam0 hlam1).2.dist_le_mul
        (G.viIter r lam m) (G.gameValue r lam)
      change dist (G.bellmanOp r lam (G.viIter r lam m)) (G.bellmanOp r lam (G.gameValue r lam)) ≤
        lam * dist (G.viIter r lam m) (G.gameValue r lam) at hC
      calc
        dist (G.bellmanOp r lam (G.viIter r lam m)) (G.bellmanOp r lam (G.gameValue r lam))
          ≤ lam * dist (G.viIter r lam m) (G.gameValue r lam) := hC
        _ ≤ lam * (lam ^ m * dist (0 : V → ℝ) (G.gameValue r lam)) :=
            mul_le_mul_of_nonneg_left ih hlam0
        _ = lam ^ (m + 1) * dist (0 : V → ℝ) (G.gameValue r lam) := by rw [pow_succ']; ring
  calc
    dist (G.viIter r lam k) (G.gameValue r lam)
      ≤ lam ^ k * dist (0 : V → ℝ) (G.gameValue r lam) := hstep k
    _ ≤ lam ^ k * ((G.maxAbsReward r : ℝ) / (1 - lam)) :=
        mul_le_mul_of_nonneg_left hbase (pow_nonneg hlam0 k)
    _ = (G.maxAbsReward r : ℝ) / (1 - lam) * lam ^ k := mul_comm _ _

/-- Elementary contraction step bound: for `λ ∈ [0, 1)` and `B > 0`, taking
`k = ⌊max 0 (log B) / (1 - λ)⌋ + 1` ensures `B * λ^k < 1`. -/
private lemma mul_pow_lt_one_of_floor_log {lam B : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hB : 0 < B) :
    let k := ⌊max 0 (Real.log B) / (1 - lam)⌋₊ + 1
    B * lam ^ k < 1 := by
  intro k
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
  by_cases h0 : lam = 0
  · subst h0
    simp [k]
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm h0)
    have hk_gt : max 0 (Real.log B) / (1 - lam) < (k : ℝ) := by
      simpa [k] using Nat.lt_floor_add_one (max 0 (Real.log B) / (1 - lam))
    have hk_mul : Real.log B < (k : ℝ) * (1 - lam) := by
      have h1 : max 0 (Real.log B) < (k : ℝ) * (1 - lam) := (div_lt_iff₀ h1m).mp hk_gt
      exact (le_max_right 0 (Real.log B)).trans_lt h1
    have hlam_exp : lam ≤ Real.exp (-(1 - lam)) := by
      have := Real.add_one_le_exp (-(1 - lam))
      linarith
    have hpow_le : lam ^ k ≤ Real.exp (-((k : ℝ) * (1 - lam))) := by
      calc
        lam ^ k ≤ (Real.exp (-(1 - lam))) ^ k := pow_le_pow_left₀ hlam0 hlam_exp k
        _ = Real.exp ((k : ℝ) * -(1 - lam)) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (-((k : ℝ) * (1 - lam))) := by ring_nf
    have hexp_lt : Real.exp (-((k : ℝ) * (1 - lam))) < Real.exp (-Real.log B) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hinv : Real.exp (-Real.log B) = B⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hB]
    have hlt : lam ^ k < B⁻¹ := hpow_le.trans_lt (hinv ▸ hexp_lt)
    calc
      B * lam ^ k < B * B⁻¹ := mul_lt_mul_of_pos_left hlt hB
      _ = 1 := mul_inv_cancel₀ hB.ne'

/-- Value Iteration `ε`-approximation bound: for any `ε > 0` and `W ≥ 1`,
`⌊max 0 (log (W / (ε (1 - λ)))) / (1 - λ)⌋ + 1` iterations bring `T^k(0)` strictly within `ε`
of `val_λ` in `ℓ_∞` norm. -/
theorem vi_eps_approx (r : V → V → ℤ) {lam ε : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hW : 1 ≤ G.maxAbsReward r) (hε : 0 < ε) :
    let k := ⌊max 0 (Real.log ((G.maxAbsReward r : ℝ) / (ε * (1 - lam)))) / (1 - lam)⌋₊ + 1
    dist (G.viIter r lam k) (G.gameValue r lam) < ε := by
  intro k
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
  have hWpos : (0 : ℝ) < (G.maxAbsReward r : ℝ) := by
    exact_mod_cast (show 0 < G.maxAbsReward r by omega)
  have hBpos : 0 < (G.maxAbsReward r : ℝ) / (ε * (1 - lam)) := by positivity
  have hlt := mul_pow_lt_one_of_floor_log hlam0 hlam1 hBpos
  have hdist := G.vi_dist_le r hlam0 hlam1 k
  have hrewrite :
      (G.maxAbsReward r : ℝ) / (1 - lam) * lam ^ k =
        ε * ((G.maxAbsReward r : ℝ) / (ε * (1 - lam)) * lam ^ k) := by
    field_simp [hε.ne', h1m.ne']
  rw [hrewrite] at hdist
  have hmul : ε * ((G.maxAbsReward r : ℝ) / (ε * (1 - lam)) * lam ^ k) < ε * 1 :=
    mul_lt_mul_of_pos_left hlt hε
  linarith

/-- For any integer polynomial `P` of degree `≤ n` and rational `p / q` (`q ≥ 1`),
`q^n * P(p / q)` is an integer. -/
private lemma exists_int_mul_pow_eval_div (P : ℤ[X]) {n : ℕ} (hdeg : P.natDegree ≤ n)
    (p : ℤ) {q : ℕ} (hq : 0 < q) :
    ∃ z : ℤ, ((q : ℝ) ^ n) * (P.map (Int.castRingHom ℝ)).eval ((p : ℝ) / (q : ℝ)) = (z : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨∑ i ∈ Finset.range (n + 1), P.coeff i * p ^ i * (q : ℤ) ^ (n - i), ?_⟩
  rw [Polynomial.eval_eq_sum_range'
      (Polynomial.natDegree_map_le.trans_lt (by omega : P.natDegree < n + 1)), Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (q : ℝ) ^ n = (q : ℝ) ^ (n - i) * (q : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi_le]
  rw [Polynomial.coeff_map, Int.coe_castRingHom, div_pow, hpow]
  field_simp [hq0]

/-- Rational separation of one-step Bellman lookaheads at `λ = p / q` (`0 ≤ p < q`):
two distinct one-step optimal lookaheads `r(v, u_i) + λ val_λ(u_i)` differ by at least
`1 / q^(2n)`. -/
private lemma rational_bellman_gap_ge (r : V → V → ℤ) {p q : ℕ}
    (hpq : p < q) {v u₁ u₂ : V} (hu₁ : G.edge v u₁) (hu₂ : G.edge v u₂)
    (hne : (r v u₁ : ℝ) + ((p : ℝ) / (q : ℝ)) * G.gameValue r ((p : ℝ) / (q : ℝ)) u₁ ≠
      (r v u₂ : ℝ) + ((p : ℝ) / (q : ℝ)) * G.gameValue r ((p : ℝ) / (q : ℝ)) u₂) :
    1 / ((q : ℝ) ^ (2 * Fintype.card V)) ≤
      |((r v u₁ : ℝ) + ((p : ℝ) / (q : ℝ)) * G.gameValue r ((p : ℝ) / (q : ℝ)) u₁) -
        ((r v u₂ : ℝ) + ((p : ℝ) / (q : ℝ)) * G.gameValue r ((p : ℝ) / (q : ℝ)) u₂)| := by
  set n := Fintype.card V
  have hq : 0 < q := by omega
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set lam : ℝ := (p : ℝ) / (q : ℝ)
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam < 1 := by
    rw [div_lt_one hq_r]
    exact_mod_cast hpq
  obtain ⟨σs, τs, hσs, hτs⟩ := G.bellmanOp_fixedPoint_characterization r hlam0 hlam1
  have hval_eq : ∀ u : V, G.gameValue r lam u = G.discountedPayoff r lam σs τs u := by
    intro u
    rw [congrFun (G.gameValue_eq_bellmanOp_fixedPoint r hlam0 hlam1) u]
    exact le_antisymm (hσs τs u) (hτs σs u)
  rw [hval_eq u₁, hval_eq u₂] at hne ⊢
  obtain ⟨P₁, c₁, hc₁, hc₁n, hd₁, _, hrep₁⟩ :=
    G.exists_bellman_step_poly_representation r hu₁ σs τs
  obtain ⟨P₂, c₂, hc₂, hc₂n, hd₂, _, hrep₂⟩ :=
    G.exists_bellman_step_poly_representation r hu₂ σs τs
  rw [hrep₁ lam hlam0 hlam1, hrep₂ lam hlam0 hlam1] at hne ⊢
  obtain ⟨N₁, hN₁⟩ := exists_int_mul_pow_eval_div P₁ hd₁ (p : ℤ) hq
  obtain ⟨N₂, hN₂⟩ := exists_int_mul_pow_eval_div P₂ hd₂ (p : ℤ) hq
  set D₁ : ℕ := q ^ n - q ^ (n - c₁) * p ^ c₁
  set D₂ : ℕ := q ^ n - q ^ (n - c₂) * p ^ c₂
  have hD_spec : ∀ {c : ℕ}, 0 < c → c ≤ n →
      let D := q ^ n - q ^ (n - c) * p ^ c
      0 < D ∧ D ≤ q ^ n ∧
      (q : ℝ) ^ n * ((lassoDenPoly c).map (Int.castRingHom ℝ)).eval lam = (D : ℝ) := by
    intro c hc hcn D
    have hlt : p ^ c < q ^ c := Nat.pow_lt_pow_left hpq hc.ne'
    have hmul_lt : q ^ (n - c) * p ^ c < q ^ n := by
      have hpow_n : q ^ (n - c) * q ^ c = q ^ n := by rw [← pow_add, Nat.sub_add_cancel hcn]
      rw [← hpow_n]
      exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos hq)
    refine ⟨by omega, Nat.sub_le _ _, ?_⟩
    rw [lassoDenPoly_eval]
    have hDcast : (D : ℝ) = (q : ℝ) ^ n - (q : ℝ) ^ (n - c) * (p : ℝ) ^ c := by
      have hle : q ^ (n - c) * p ^ c ≤ q ^ n := hmul_lt.le
      rw [Nat.cast_sub hle]
      push_cast
      rfl
    rw [hDcast]
    have hqn : (q : ℝ) ^ n = (q : ℝ) ^ (n - c) * (q : ℝ) ^ c := by
      rw [← pow_add, Nat.sub_add_cancel hcn]
    have hqc0 : (q : ℝ) ^ c ≠ 0 := pow_ne_zero c hq_r.ne'
    dsimp only [lam]
    rw [mul_sub, mul_one, div_pow, hqn]
    field_simp [hqc0]
  obtain ⟨hD₁_pos, hD₁_le, hD₁_eq⟩ := hD_spec hc₁ hc₁n
  obtain ⟨hD₂_pos, hD₂_le, hD₂_eq⟩ := hD_spec hc₂ hc₂n
  have hrat₁ : (P₁.map (Int.castRingHom ℝ)).eval lam /
      ((lassoDenPoly c₁).map (Int.castRingHom ℝ)).eval lam = (N₁ : ℝ) / (D₁ : ℝ) := by
    have hqn0 : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n hq_r.ne'
    rw [← hN₁, ← hD₁_eq]
    exact (mul_div_mul_left _ _ hqn0).symm
  have hrat₂ : (P₂.map (Int.castRingHom ℝ)).eval lam /
      ((lassoDenPoly c₂).map (Int.castRingHom ℝ)).eval lam = (N₂ : ℝ) / (D₂ : ℝ) := by
    have hqn0 : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n hq_r.ne'
    rw [← hN₂, ← hD₂_eq]
    exact (mul_div_mul_left _ _ hqn0).symm
  rw [hrat₁, hrat₂] at hne ⊢
  have hD₁_r : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_pos
  have hD₂_r : (0 : ℝ) < (D₂ : ℝ) := by exact_mod_cast hD₂_pos
  have hnum_ne : N₁ * (D₂ : ℤ) - N₂ * (D₁ : ℤ) ≠ 0 := by
    intro h0
    apply hne
    rw [div_eq_div_iff hD₁_r.ne' hD₂_r.ne']
    have h0r : ((N₁ * (D₂ : ℤ) - N₂ * (D₁ : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast h0
    push_cast at h0r
    linarith
  have hnum_ge : (1 : ℝ) ≤ |(N₁ : ℝ) * (D₂ : ℝ) - (N₂ : ℝ) * (D₁ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |N₁ * (D₂ : ℤ) - N₂ * (D₁ : ℤ)| := Int.one_le_abs hnum_ne
    exact_mod_cast h1
  have hden_le : (D₁ : ℝ) * (D₂ : ℝ) ≤ (q : ℝ) ^ (2 * n) := by
    have h1 : (D₁ : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast hD₁_le
    have h2 : (D₂ : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast hD₂_le
    calc
      (D₁ : ℝ) * (D₂ : ℝ) ≤ (q : ℝ) ^ n * (q : ℝ) ^ n :=
        mul_le_mul h1 h2 hD₂_r.le (by positivity)
      _ = (q : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
  have hsub : (N₁ : ℝ) / (D₁ : ℝ) - (N₂ : ℝ) / (D₂ : ℝ) =
      ((N₁ : ℝ) * (D₂ : ℝ) - (N₂ : ℝ) * (D₁ : ℝ)) / ((D₁ : ℝ) * (D₂ : ℝ)) := by
    field_simp [hD₁_r.ne', hD₂_r.ne']
  rw [hsub, abs_div, abs_of_pos (mul_pos hD₁_r hD₂_r)]
  calc
    1 / (q : ℝ) ^ (2 * n) ≤ 1 / ((D₁ : ℝ) * (D₂ : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hD₁_r hD₂_r) hden_le
    _ ≤ |(N₁ : ℝ) * (D₂ : ℝ) - (N₂ : ℝ) * (D₁ : ℝ)| / ((D₁ : ℝ) * (D₂ : ℝ)) :=
      div_le_div_of_nonneg_right hnum_ge (mul_pos hD₁_r hD₂_r).le

/-- Theorem 3.1(1) (exact Value Iteration for rational discount factors `λ = p / q`, `0 ≤ p < q`):
after `k = ⌊max 0 (log(2 W q^(2n) / (1 - λ))) / (1 - λ)⌋ + 1` iterations, Bellman strategy
extraction from `T^k(0)` yields a globally optimal player-1 strategy. -/
theorem vi_exact_rational_discount [LinearOrder V] (r : V → V → ℤ)
    {p q : ℕ} (hpq : p < q) (hW : 1 ≤ G.maxAbsReward r) :
    let lam : ℝ := (p : ℝ) / (q : ℝ)
    let k := ⌊max 0 (Real.log (2 * (G.maxAbsReward r : ℝ) * (q : ℝ) ^ (2 * Fintype.card V) /
      (1 - lam))) / (1 - lam)⌋₊ + 1
    G.IsOptimal₁ r lam (G.bellmanExtract₁ r lam (G.viIter r lam k)) := by
  intro lam k
  have hq : 0 < q := by omega
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam < 1 := by
    rw [div_lt_one hq_r]
    exact_mod_cast hpq
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
  set ε : ℝ := 1 / (2 * (q : ℝ) ^ (2 * Fintype.card V))
  have hε : 0 < ε := by positivity
  have hdist : dist (G.viIter r lam k) (G.gameValue r lam) < ε := by
    have harg : (G.maxAbsReward r : ℝ) / (ε * (1 - lam)) =
        2 * (G.maxAbsReward r : ℝ) * (q : ℝ) ^ (2 * Fintype.card V) / (1 - lam) := by
      dsimp only [ε]
      field_simp [hq_r.ne', h1m.ne']
    have happrox := G.vi_eps_approx r hlam0 hlam1 hW hε
    simpa only [harg] using happrox
  set fk := G.viIter r lam k
  set vstar := G.gameValue r lam
  set σk := G.bellmanExtract₁ r lam fk
  have hfix : G.bellmanOp r lam vstar = vstar := G.gameValue_isFixedPt r hlam0 hlam1
  -- Show σk attains the Bellman optimality equation for vstar at every player-1 vertex
  have hopt_step : ∀ (v : V) (hv : G.owner v = .one),
      (r v (σk.next v hv) : ℝ) + lam * vstar (σk.next v hv) = vstar v := by
    intro v hv
    have hv_fix := congrFun hfix v
    rw [G.bellmanOp_of_owner_one r lam vstar hv] at hv_fix
    obtain ⟨uopt, huopt_mem, huopt_max⟩ := Finset.exists_max_image (G.succs v)
      (fun u ↦ (r v u : ℝ) + lam * vstar u) (G.succs_nonempty v)
    have huopt_eq : (r v uopt : ℝ) + lam * vstar uopt = vstar v := by
      rw [← hv_fix]
      exact le_antisymm (Finset.le_sup' (fun u ↦ (r v u : ℝ) + lam * vstar u) huopt_mem)
        (Finset.sup'_le _ _ huopt_max)
    have hle : (r v (σk.next v hv) : ℝ) + lam * vstar (σk.next v hv) ≤ vstar v := by
      rw [← hv_fix]
      exact Finset.le_sup' (fun u ↦ (r v u : ℝ) + lam * vstar u)
        (G.mem_succs.mpr (σk.mem_edge v hv))
    by_contra hne
    have hlt : (r v (σk.next v hv) : ℝ) + lam * vstar (σk.next v hv) <
        (r v uopt : ℝ) + lam * vstar uopt := by
      rw [huopt_eq]
      exact lt_of_le_of_ne hle hne
    have hgap := G.rational_bellman_gap_ge r hpq (σk.mem_edge v hv)
      (G.mem_succs.mp huopt_mem) hlt.ne
    have hgap' : 1 / (q : ℝ) ^ (2 * Fintype.card V) ≤
        ((r v uopt : ℝ) + lam * vstar uopt) -
          ((r v (σk.next v hv) : ℝ) + lam * vstar (σk.next v hv)) := by
      rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hgap
    have hclose : ∀ u : V, |lam * fk u - lam * vstar u| < ε := by
      intro u
      rw [← mul_sub, abs_mul, abs_of_nonneg hlam0]
      have hpu : |fk u - vstar u| < ε := by
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist fk vstar u).trans_lt hdist
      have hle_u : lam * |fk u - vstar u| ≤ 1 * |fk u - vstar u| :=
        mul_le_mul_of_nonneg_right hlam1.le (abs_nonneg _)
      linarith
    have h1 := (abs_sub_lt_iff.mp (hclose (σk.next v hv))).1
    have h2 := (abs_sub_lt_iff.mp (hclose uopt)).2
    have hbell := G.bellmanExtract₁_eval r lam fk hv
    rw [G.bellmanOp_of_owner_one r lam fk hv] at hbell
    have hge_fk : (r v uopt : ℝ) + lam * fk uopt ≤
        (r v (σk.next v hv) : ℝ) + lam * fk (σk.next v hv) := by
      rw [show G.bellmanExtract₁ r lam fk = σk from rfl] at hbell
      rw [hbell]
      exact Finset.le_sup' (fun u ↦ (r v u : ℝ) + lam * fk u) huopt_mem
    have h2ε : 2 * ε = 1 / (q : ℝ) ^ (2 * Fintype.card V) := by
      dsimp only [ε]
      field_simp [hq_r.ne']
    linarith
  -- Any strategy attaining the Bellman equation for vstar is globally optimal
  rw [G.isOptimal₁_iff]
  intro v
  apply le_antisymm (G.minPayoffFor₁_le_gameValue r lam σk v)
  refine G.le_minPayoffFor₁ r lam σk v fun τ ↦ ?_
  have hle_all : vstar ≤ G.discountedPayoff r lam σk τ := by
    rw [G.discountedPayoff_eq_fixedPoint r hlam0 hlam1 σk τ]
    refine le_fixedPoint_of_le_apply (G.bellmanOpProfile_contracting r hlam0 hlam1 σk τ)
      (G.bellmanOpProfile_monotone r hlam0 σk τ) ?_
    intro u
    rw [G.bellmanOpProfile_eq]
    cases hu : G.owner u with
    | one =>
      rw [G.step_of_owner_one σk τ hu, hopt_step u hu]
    | two =>
      rw [G.step_of_owner_two σk τ hu]
      have hu_fix := congrFun hfix u
      rw [G.bellmanOp_of_owner_two r lam vstar hu] at hu_fix
      rw [← hu_fix]
      exact Finset.inf'_le (fun w ↦ (r u w : ℝ) + lam * vstar w)
        (G.mem_succs.mpr (τ.mem_edge u hu))
  exact hle_all v

end TurnBasedGame

/-! ### Counterexample to Precision-Independent Exact Value Iteration (Theorem 3.1(1)) -/

/-- Four-vertex all-player-1 game witnessing that exact Bellman strategy extraction from Value
Iteration requires dependence on the precision/denominator of a binary discount factor `λ`:
`0 → {1, 2}` (weight `0`), `1 → 1` (weight `1`), `2 → 3` (weight `0`), `3 → 3` (weight `2`). -/
def viCounterexampleGame : TurnBasedGame (Fin 4) where
  owner _ := .one
  edge v u :=
    (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
    (v = 1 ∧ u = 1) ∨
    (v = 2 ∧ u = 3) ∨
    (v = 3 ∧ u = 3)
  hasSucc v := by
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨3, by decide⟩

/-- Edge reward function for `viCounterexampleGame` (`W = 2`). -/
def viCounterexampleReward (v u : Fin 4) : ℤ :=
  if v = 1 ∧ u = 1 then 1
  else if v = 3 ∧ u = 3 then 2
  else 0

private lemma viCounterexample_succs_0 :
    viCounterexampleGame.succs 0 = ({1, 2} : Finset (Fin 4)) := by
  ext u
  rw [viCounterexampleGame.mem_succs]
  fin_cases u <;> simp [viCounterexampleGame]

private lemma viCounterexample_succs_1 :
    viCounterexampleGame.succs 1 = ({1} : Finset (Fin 4)) := by
  ext u
  rw [viCounterexampleGame.mem_succs]
  fin_cases u <;> simp [viCounterexampleGame]

private lemma viCounterexample_succs_2 :
    viCounterexampleGame.succs 2 = ({3} : Finset (Fin 4)) := by
  ext u
  rw [viCounterexampleGame.mem_succs]
  fin_cases u <;> simp [viCounterexampleGame]

private lemma viCounterexample_succs_3 :
    viCounterexampleGame.succs 3 = ({3} : Finset (Fin 4)) := by
  ext u
  rw [viCounterexampleGame.mem_succs]
  fin_cases u <;> simp [viCounterexampleGame]

/-- Explicit closed form for Value Iteration on `viCounterexampleGame`:
`f_k(1) = (1 - λ^k) / (1 - λ)`, `f_k(3) = 2 (1 - λ^k) / (1 - λ)`, and for `k ≥ 1`,
`f_k(2) = 2 (λ - λ^k) / (1 - λ)`. -/
private lemma viCounterexample_iter_eval {lam : ℝ} (hlam1 : lam < 1) (k : ℕ) :
    viCounterexampleGame.viIter viCounterexampleReward lam k 1 = (1 - lam ^ k) / (1 - lam) ∧
    viCounterexampleGame.viIter viCounterexampleReward lam k 3 = 2 * (1 - lam ^ k) / (1 - lam) ∧
    (1 ≤ k → viCounterexampleGame.viIter viCounterexampleReward lam k 2 =
      2 * (lam - lam ^ k) / (1 - lam)) := by
  have h1m : 1 - lam ≠ 0 := by linarith
  induction k with
  | zero =>
    simp [viCounterexampleGame.viIter_zero]
  | succ k ih =>
    rcases ih with ⟨h1, h3, _⟩
    have hown : ∀ v : Fin 4, viCounterexampleGame.owner v = .one := fun _ ↦ rfl
    have hev1 : viCounterexampleGame.viIter viCounterexampleReward lam (k + 1) 1 =
        (1 - lam ^ (k + 1)) / (1 - lam) := by
      rw [viCounterexampleGame.viIter_succ,
        viCounterexampleGame.bellmanOp_of_owner_one _ _ _ (hown 1)]
      simp only [viCounterexample_succs_1, Finset.sup'_singleton, viCounterexampleReward,
        h1]
      norm_num
      field_simp [h1m]
      ring
    have hev3 : viCounterexampleGame.viIter viCounterexampleReward lam (k + 1) 3 =
        2 * (1 - lam ^ (k + 1)) / (1 - lam) := by
      rw [viCounterexampleGame.viIter_succ,
        viCounterexampleGame.bellmanOp_of_owner_one _ _ _ (hown 3)]
      simp only [viCounterexample_succs_3, Finset.sup'_singleton, viCounterexampleReward,
        h3]
      norm_num
      field_simp [h1m]
      ring
    have hev2 : viCounterexampleGame.viIter viCounterexampleReward lam (k + 1) 2 =
        2 * (lam - lam ^ (k + 1)) / (1 - lam) := by
      rw [viCounterexampleGame.viIter_succ,
        viCounterexampleGame.bellmanOp_of_owner_one _ _ _ (hown 2)]
      simp only [viCounterexample_succs_2, Finset.sup'_singleton, viCounterexampleReward,
        h3]
      norm_num
      field_simp [h1m]
      ring
    exact ⟨hev1, hev3, fun _ ↦ hev2⟩

/-- Case-1 counterexample to a precision-independent exact Value Iteration bound (Theorem 3.1(1)):
on the fixed 4-vertex, `W = 2` game `viCounterexampleGame`, for every iteration budget `K : ℕ`
there exists a dyadic discount factor `λ ∈ (1/2, 3/4)` (hence `1 / (1 - λ) ∈ (2, 4)` is bounded by
an absolute constant) such that greedy Bellman extraction `bellmanExtract₁` from `T^k(0)` is
strictly suboptimal at every iteration `1 ≤ k ≤ K`. -/
theorem vi_binary_discount_counterexample :
    viCounterexampleGame.maxAbsReward viCounterexampleReward = 2 ∧
    ∀ K : ℕ, ∃ lam : ℝ, 1 / 2 < lam ∧ lam < 3 / 4 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ K →
        ¬ viCounterexampleGame.IsOptimal₁ viCounterexampleReward lam
            (viCounterexampleGame.bellmanExtract₁ viCounterexampleReward lam
              (viCounterexampleGame.viIter viCounterexampleReward lam k)) := by
  constructor
  · apply le_antisymm
    · refine viCounterexampleGame.maxAbsReward_le fun v u hedge ↦ ?_
      fin_cases v <;> fin_cases u <;>
        simp [viCounterexampleGame, viCounterexampleReward] at hedge ⊢
    · have h33 : viCounterexampleGame.edge 3 3 := by simp [viCounterexampleGame]
      have hle := viCounterexampleGame.abs_reward_le_maxAbsReward viCounterexampleReward h33
      have hr33 : |viCounterexampleReward 3 3| = 2 := by simp [viCounterexampleReward]
      rw [hr33] at hle
      exact_mod_cast hle
  · intro K
    set lam : ℝ := 1 / 2 + (1 / 2 : ℝ) ^ (K + 3)
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (K + 3) := by positivity
    have hlam_gt : 1 / 2 < lam := by dsimp only [lam]; linarith
    have hlam_lt : lam < 3 / 4 := by
      have hlt : (1 / 2 : ℝ) ^ (K + 3) ≤ 1 / 8 := by
        have : (1 / 2 : ℝ) ^ (K + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        norm_num at this
        exact this
      dsimp only [lam]
      linarith
    have hlam0 : 0 ≤ lam := by linarith
    have hlam1 : lam < 1 := by linarith
    have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
    refine ⟨lam, hlam_gt, hlam_lt, fun k hk1 hkK hopt ↦ ?_⟩
    set fk := viCounterexampleGame.viIter viCounterexampleReward lam k
    set σk := viCounterexampleGame.bellmanExtract₁ viCounterexampleReward lam fk
    obtain ⟨hf1, _, hf2_fn⟩ := viCounterexample_iter_eval hlam1 k
    have hf2 := hf2_fn hk1
    have hpow_gt : 2 * lam - 1 < lam ^ k := by
      have h1 : 2 * lam - 1 = (1 / 2 : ℝ) ^ (K + 2) := by
        dsimp only [lam]
        rw [pow_succ']
        ring
      have h2 : (1 / 2 : ℝ) ^ (K + 2) < (1 / 2 : ℝ) ^ K :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have h3 : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hkK
      have h4 : (1 / 2 : ℝ) ^ k ≤ lam ^ k := pow_le_pow_left₀ (by norm_num) hlam_gt.le k
      linarith
    have hfk_cmp :
        (viCounterexampleReward 0 2 : ℝ) + lam * fk 2 <
          (viCounterexampleReward 0 1 : ℝ) + lam * fk 1 := by
      have hr01 : (viCounterexampleReward 0 1 : ℝ) = 0 := by simp [viCounterexampleReward]
      have hr02 : (viCounterexampleReward 0 2 : ℝ) = 0 := by simp [viCounterexampleReward]
      rw [hr01, hr02, zero_add, zero_add]
      dsimp only [fk]
      rw [hf1, hf2]
      have hdiff : lam * ((1 - lam ^ k) / (1 - lam)) - lam * (2 * (lam - lam ^ k) / (1 - lam)) =
          lam * (1 - 2 * lam + lam ^ k) / (1 - lam) := by
        field_simp [h1m.ne']
        ring
      have hpos : 0 < lam * (1 - 2 * lam + lam ^ k) / (1 - lam) := by
        have hlam_pos : 0 < lam := by linarith
        have hnum : 0 < 1 - 2 * lam + lam ^ k := by linarith
        positivity
      linarith
    have hσk0 : σk.next 0 rfl = 1 := by
      have hmem : σk.next 0 rfl ∈ ({1, 2} : Finset (Fin 4)) := by
        rw [← viCounterexample_succs_0]
        exact viCounterexampleGame.mem_succs.mpr (σk.mem_edge 0 rfl)
      have hmax := viCounterexampleGame.bellmanExtract₁_eval viCounterexampleReward lam fk
        (v := 0) rfl
      rw [viCounterexampleGame.bellmanOp_of_owner_one _ _ _ (v := 0) rfl] at hmax
      have hge1 : (viCounterexampleReward 0 1 : ℝ) + lam * fk 1 ≤
          (viCounterexampleReward 0 (σk.next 0 rfl) : ℝ) + lam * fk (σk.next 0 rfl) := by
        change (viCounterexampleReward 0 1 : ℝ) + lam * fk 1 ≤
          (viCounterexampleReward 0 ((viCounterexampleGame.bellmanExtract₁
            viCounterexampleReward lam fk).next 0 rfl) : ℝ) +
          lam * fk ((viCounterexampleGame.bellmanExtract₁
            viCounterexampleReward lam fk).next 0 rfl)
        rw [hmax]
        exact Finset.le_sup' (fun u ↦ (viCounterexampleReward 0 u : ℝ) + lam * fk u)
          (by rw [viCounterexample_succs_0]; simp)
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact h1
      · rw [Finset.mem_singleton.mp h2] at hge1
        linarith
    let σ₂ : Strategy₁ viCounterexampleGame :=
      { next := fun v _ ↦
          match v with
          | ⟨0, _⟩ => 2
          | ⟨1, _⟩ => 1
          | ⟨2, _⟩ => 3
          | ⟨3, _⟩ => 3
        mem_edge := fun v _ ↦ by fin_cases v <;> simp [viCounterexampleGame] }
    let τ₀ : Strategy₂ viCounterexampleGame :=
      { next := fun _ hv ↦ by cases hv
        mem_edge := fun _ hv ↦ by cases hv }
    have hpay_σk_1 : viCounterexampleGame.discountedPayoff viCounterexampleReward lam σk τ₀ 1 =
        1 / (1 - lam) := by
      have hstep1 := viCounterexampleGame.discountedPayoff_eq_step viCounterexampleReward hlam0
        hlam1 σk τ₀ 1
      have hs1 : viCounterexampleGame.step σk τ₀ 1 = 1 := by
        rw [viCounterexampleGame.step_of_owner_one _ _ rfl]
        have hmem := viCounterexampleGame.mem_succs.mpr (σk.mem_edge 1 rfl)
        rw [viCounterexample_succs_1, Finset.mem_singleton] at hmem
        exact hmem
      rw [hs1] at hstep1
      have hr11 : (viCounterexampleReward 1 1 : ℝ) = 1 := by simp [viCounterexampleReward]
      rw [hr11] at hstep1
      rw [eq_div_iff h1m.ne']
      linarith
    have hpay_σk_0 : viCounterexampleGame.discountedPayoff viCounterexampleReward lam σk τ₀ 0 =
        lam / (1 - lam) := by
      rw [viCounterexampleGame.discountedPayoff_eq_step viCounterexampleReward hlam0 hlam1 σk τ₀ 0,
        viCounterexampleGame.step_of_owner_one _ _ rfl, hσk0, hpay_σk_1]
      have hr01 : (viCounterexampleReward 0 1 : ℝ) = 0 := by simp [viCounterexampleReward]
      rw [hr01]
      ring
    have hpay_σ₂_3 : viCounterexampleGame.discountedPayoff viCounterexampleReward lam σ₂ τ₀ 3 =
        2 / (1 - lam) := by
      have hstep3 := viCounterexampleGame.discountedPayoff_eq_step viCounterexampleReward hlam0
        hlam1 σ₂ τ₀ 3
      have hs3 : viCounterexampleGame.step σ₂ τ₀ 3 = 3 :=
        viCounterexampleGame.step_of_owner_one _ _ rfl
      rw [hs3] at hstep3
      have hr33 : (viCounterexampleReward 3 3 : ℝ) = 2 := by simp [viCounterexampleReward]
      rw [hr33] at hstep3
      rw [eq_div_iff h1m.ne']
      linarith
    have hpay_σ₂_2 : viCounterexampleGame.discountedPayoff viCounterexampleReward lam σ₂ τ₀ 2 =
        2 * lam / (1 - lam) := by
      rw [viCounterexampleGame.discountedPayoff_eq_step viCounterexampleReward hlam0 hlam1 σ₂ τ₀ 2,
        viCounterexampleGame.step_of_owner_one _ _ rfl]
      change (viCounterexampleReward 2 3 : ℝ) +
        lam * viCounterexampleGame.discountedPayoff viCounterexampleReward lam σ₂ τ₀ 3 = _
      rw [hpay_σ₂_3]
      have hr23 : (viCounterexampleReward 2 3 : ℝ) = 0 := by simp [viCounterexampleReward]
      rw [hr23]
      ring
    have hpay_σ₂_0 : viCounterexampleGame.discountedPayoff viCounterexampleReward lam σ₂ τ₀ 0 =
        2 * lam ^ 2 / (1 - lam) := by
      rw [viCounterexampleGame.discountedPayoff_eq_step viCounterexampleReward hlam0 hlam1 σ₂ τ₀ 0,
        viCounterexampleGame.step_of_owner_one _ _ rfl]
      change (viCounterexampleReward 0 2 : ℝ) +
        lam * viCounterexampleGame.discountedPayoff viCounterexampleReward lam σ₂ τ₀ 2 = _
      rw [hpay_σ₂_2]
      have hr02 : (viCounterexampleReward 0 2 : ℝ) = 0 := by simp [viCounterexampleReward]
      rw [hr02]
      ring
    -- Every τ is equal to τ₀ since player 2 owns no vertices
    have hτ_uniq : ∀ τ : Strategy₂ viCounterexampleGame, τ = τ₀ := by
      intro τ
      ext v hv
      cases hv
    have hmin_σk : viCounterexampleGame.minPayoffFor₁ viCounterexampleReward lam σk 0 =
        lam / (1 - lam) := by
      have hbr : viCounterexampleGame.IsBestResponse₂ viCounterexampleReward lam σk τ₀ := by
        rw [viCounterexampleGame.isBestResponse₂_iff]
        intro τ' v
        rw [hτ_uniq τ']
      rw [viCounterexampleGame.minPayoffFor₁_eq_of_isBestResponse₂ _ _ hbr 0, hpay_σk_0]
    have hmin_σ₂ : viCounterexampleGame.minPayoffFor₁ viCounterexampleReward lam σ₂ 0 =
        2 * lam ^ 2 / (1 - lam) := by
      have hbr : viCounterexampleGame.IsBestResponse₂ viCounterexampleReward lam σ₂ τ₀ := by
        rw [viCounterexampleGame.isBestResponse₂_iff]
        intro τ' v
        rw [hτ_uniq τ']
      rw [viCounterexampleGame.minPayoffFor₁_eq_of_isBestResponse₂ _ _ hbr 0, hpay_σ₂_0]
    have hopt0 := (viCounterexampleGame.isOptimal₁_iff viCounterexampleReward lam σk).mp hopt 0
    have hle_val := viCounterexampleGame.minPayoffFor₁_le_gameValue viCounterexampleReward lam σ₂ 0
    rw [hmin_σk] at hopt0
    rw [hmin_σ₂, ← hopt0] at hle_val
    have hstrict : lam / (1 - lam) < 2 * lam ^ 2 / (1 - lam) := by
      rw [div_lt_div_iff_of_pos_right h1m]
      nlinarith
    linarith

end Papers.arxiv_2405_02479

end
