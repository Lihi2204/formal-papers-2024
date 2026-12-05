module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko,
   "Phase Transition of Degenerate Turán Problems in \(p\)-Norms", arXiv:2411.15579,
   https://arxiv.org/abs/2411.15579, DOI: https://doi.org/10.1137/25m1738401. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import PaperLib.Combinatorics.ExtremalGraphTheory.SemibipartiteHypergraphTuran
public import Papers.arxiv_2411_15579.Defs
public import Papers.arxiv_2411_15579.MainHypergraph

import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Concluding Remarks: Hypergraph Covering, Exponent Conjecture, and Books

This module formalizes the concluding remarks of Section 7 (lines 1640–1745) of `arXiv:2411.15579`
(*Phase transition of degenerate Turán problems in $p$-norms* by Jun Gao, Xizhi Liu, Jie Ma, and
Oleg Pikhurko), proved under standard Lean axioms inside `namespace Papers.arxiv_2411_15579`.

## Main declarations

- `remark_threeGraph_indep_lt_part`: existence of a `12`-vertex `3`-partite `3`-uniform hypergraph
  with `indepCoverNum = 3` and `partitionCoverNum = 4`.
- `conj_exponent_r_gp_implies_p_norm_tight`, `conj_exponent_r_gp_implies_p_norm_lower`:
  conditional consequences of `UniformHypergraph.DegenerateExponentConjecture` yielding
  $(r : \mathbb{R}) - 2 < \beta < (r : \mathbb{R}) - 1$, $\mathrm{ex}(n, \mathcal{F}) =
  \Theta(n^{1+\beta})$, the $\Omega(n^{1+p\beta})$ lower bound for all $p \ge 1$, and the matching
  $O(n^{1+p\beta})$ upper bound for all $1 < p < \frac{1}{r - 1 - \beta}$ from Theorem 1.2.
- `bookGraphTRPOneTwoIso`, `bookGraphTRP_one_two_iso_star`: isomorphism between the $(2, 1)$-book
  $B_{1, 2, k}$ and the star graph $K_{1, k}$.
- `copyCount_bookGraphTRP_le_cliqueExtensionPower_div_factorial`,
  `generalizedExtremalNumber_bookGraphTRP_le`: book copy-count and generalized Turán upper bounds in
  terms of the $(t, r, p)$-norm.
- `counterexample_bookGraphTRP_strict_copyCount`: concrete witness ($G = K_4$, $t = 1$, $r = 3$,
  $k = 3$) showing that $N(B_{t, r, k}, G) = \sum_{S \in \mathcal{K}_t(G)} \binom{d_{G, r}(S)}{k}$
  is in general a strict inequality when $r \ge t + 2$ (Formalization Note 3).

## Source correspondence

- `arXiv-version.tex`:
  - Section 7 (`lines 1640–1651`): `remark_threeGraph_indep_lt_part`.
  - Conjecture 7.2 (`lines 1657–1667`):
    `conj_exponent_r_gp_implies_p_norm_tight`, `conj_exponent_r_gp_implies_p_norm_lower`.
  - Section 7 (`lines 1710–1745`): `bookGraphTRPOneTwoIso`, `bookGraphTRP_one_two_iso_star`,
    `copyCount_bookGraphTRP_le_cliqueExtensionPower_div_factorial`,
    `generalizedExtremalNumber_bookGraphTRP_le`, `counterexample_bookGraphTRP_strict_copyCount`.

## Formalization notes

1. In `arXiv-version.tex` line 1740, $N(B_{t, r, k}, G) = \sum_{S \in \mathcal{K}_t(G)}
   \binom{d_{G, r}(S)}{k}$ holds with equality when $r = t + 1$ and $k \ge 2$ (or $t = 0, r = 1$),
   whereas for $r \ge t + 2$ distinct $r$-cliques containing $S$ may intersect outside $S$ (e.g.
   $G = K_4, t = 1, r = 3, k = 3$ has $0$ copies of $B_{1, 3, 3}$ while the binomial sum equals
   $4$, verified in `counterexample_bookGraphTRP_strict_copyCount`); the upper bound
   $N(B_{t, r, k}, G) \le \sum \binom{d_{G, r}(S)}{k} \le \|G\|_{t, r, k}/k!$ holds unconditionally
   for all $0 \le t < r$ and $k \ge 1$.
-/

public section

namespace Papers.arxiv_2411_15579

open Finset Filter TauCeti
open scoped SimpleGraph

section ConcludingRemarks

/-- Strict separation of independent and partition covering numbers for $3$-partite $3$-uniform
hypergraphs: there exists a $12$-vertex $3$-partite $3$-uniform hypergraph $F$ with
$\tau_{\mathrm{ind}}(F) = 3$ and $\tau_{\mathrm{part}}(F) = 4$. -/
theorem remark_threeGraph_indep_lt_part :
    ∃ F : UniformHypergraph 3 (Fin 12),
      F.IsPartite ∧ F.indepCoverNum = 3 ∧ F.partitionCoverNum = 4 :=
  UniformHypergraph.exists_threeGraph_indepCoverNum_lt_partitionCoverNum

private lemma mul_rpow_turanNumber_div_le_pNormTuranNumber (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    (n : ℝ) * ((r : ℝ) * (UniformHypergraph.turanNumber r ℱ n : ℝ) / (n : ℝ)) ^ p ≤
      UniformHypergraph.pNormTuranNumber r ℱ n p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_pos : 0 < p := by positivity
  rcases (UniformHypergraph.freeHypergraphs r ℱ n).eq_empty_or_nonempty with hemp | hne
  · rw [UniformHypergraph.turanNumber_def, hemp, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero,
      mul_zero, zero_div, Real.zero_rpow hp_pos.ne', mul_zero]
    exact UniformHypergraph.pNormTuranNumber_nonneg r ℱ n p
  · rcases Finset.exists_mem_eq_sup (UniformHypergraph.freeHypergraphs r ℱ n) hne
        (fun H ↦ #H.edges) with ⟨H, hHmem, hsup⟩
    have hHfree : H.IsFree ℱ := UniformHypergraph.mem_freeHypergraphs_iff.mp hHmem
    have hmean := H.degreePower_powerMean (by simp; omega) zero_lt_one hp
    simp only [Fintype.card_fin, div_one, Real.rpow_one] at hmean
    have h1_nonneg : 0 ≤ H.degreePower 1 / (n : ℝ) :=
      div_nonneg (H.degreePower_nonneg 1) hn_pos.le
    have hp_nonneg : 0 ≤ H.degreePower p / (n : ℝ) :=
      div_nonneg (H.degreePower_nonneg p) hn_pos.le
    have hpow : (H.degreePower 1 / (n : ℝ)) ^ p ≤ H.degreePower p / (n : ℝ) := by
      calc (H.degreePower 1 / (n : ℝ)) ^ p
          ≤ ((H.degreePower p / (n : ℝ)) ^ (1 / p)) ^ p :=
            Real.rpow_le_rpow h1_nonneg hmean hp_pos.le
        _ = H.degreePower p / (n : ℝ) := by
            rw [← Real.rpow_mul hp_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hmul : (n : ℝ) * (H.degreePower 1 / (n : ℝ)) ^ p ≤ H.degreePower p := by
      have := mul_le_mul_of_nonneg_left hpow hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    rw [H.degreePower_one, ← hsup, ← UniformHypergraph.turanNumber_def] at hmul
    exact hmul.trans (UniformHypergraph.degreePower_le_pNormTuranNumber hHfree p)

private lemma rpow_le_of_eventually_mul_rpow_le {a b c₀ C : ℝ} (hc₀ : 0 < c₀)
    (h : ∀ᶠ n : ℕ in Filter.atTop, c₀ * (n : ℝ) ^ a ≤ C * (n : ℝ) ^ b) :
    a ≤ b := by
  by_contra! hlt
  have hpos : 0 < a - b := sub_pos.mpr hlt
  let B : ℝ := ((|C| + 1) / c₀) ^ (1 / (a - b))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h
  let n : ℕ := max 1 (max N₁ (⌈B⌉₊ + 1))
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ineq := hN₁ n ((le_max_left _ _).trans (le_max_right _ _))
  have hBn : B < (n : ℝ) := by
    have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
    have h2 : (⌈B⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hrpow_gt : (|C| + 1) / c₀ < (n : ℝ) ^ (a - b) := by
    have hpow := Real.rpow_lt_rpow hB_nn hBn hpos
    dsimp only [B] at hpow
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hpos.ne', Real.rpow_one] at hpow
  have hdiv : C / c₀ < (n : ℝ) ^ (a - b) := by
    have h1 : C / c₀ ≤ |C| / c₀ := div_le_div_of_nonneg_right (le_abs_self C) hc₀.le
    have h2 : |C| / c₀ < (|C| + 1) / c₀ := div_lt_div_of_pos_right (by linarith) hc₀
    linarith
  have hmul_div : (n : ℝ) ^ a / (n : ℝ) ^ b ≤ C / c₀ := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos b) hc₀]
    linarith
  have hsub : (n : ℝ) ^ a / (n : ℝ) ^ b = (n : ℝ) ^ (a - b) := by
    rw [← Real.rpow_sub hn_pos]
  linarith

/-- Under `UniformHypergraph.DegenerateExponentConjecture`, any finite Turán-degenerate family
$\mathcal{F}$ of $r$-uniform hypergraphs ($r \ge 3$) satisfying $\mathrm{ex}(n, \mathcal{F}) \ge
c_0 n^{1+\alpha}$ eventually for some $\alpha > r - 2$ and $c_0 > 0$ admits
$\beta \in (r - 2, r - 1)$, $c > 0$, and $C > 0$ such that
$\mathrm{ex}(n, \mathcal{F}) = \Theta(n^{1+\beta})$,
$\mathrm{ex}_p(n, \mathcal{F}) \ge (r c)^p n^{1+p\beta}$ eventually for every $p \ge 1$,
and the matching Theorem 1.2 upper bound $\mathrm{ex}_p(n, \mathcal{F}) \le C_p n^{1+p\beta}$
eventually for every $1 < p < \frac{1}{r - 1 - \beta}$. -/
theorem conj_exponent_r_gp_implies_p_norm_tight
    (hConj : UniformHypergraph.DegenerateExponentConjecture)
    {r : ℕ} (hr : 3 ≤ r) {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hfin : ℱ.Finite) (hdeg : UniformHypergraph.IsTuranDegenerate r ℱ)
    (hlow : ∃ α : ℝ, (r : ℝ) - 2 < α ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        c₀ * (n : ℝ) ^ (1 + α) ≤ (UniformHypergraph.turanNumber r ℱ n : ℝ)) :
    ∃ β : ℝ, (r : ℝ) - 2 < β ∧ β < (r : ℝ) - 1 ∧
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) ^ (1 + β) ≤ (UniformHypergraph.turanNumber r ℱ n : ℝ) ∧
          (UniformHypergraph.turanNumber r ℱ n : ℝ) ≤ C * (n : ℝ) ^ (1 + β)) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ᶠ n : ℕ in Filter.atTop,
        ((r : ℝ) * c) ^ p * (n : ℝ) ^ (1 + p * β) ≤
          UniformHypergraph.pNormTuranNumber r ℱ n p) ∧
      (∀ p : ℝ, 1 < p → p < 1 / ((r : ℝ) - 1 - β) →
        ∃ C_p : ℝ, 0 < C_p ∧ ∀ᶠ n : ℕ in Filter.atTop,
          UniformHypergraph.pNormTuranNumber r ℱ n p ≤ C_p * (n : ℝ) ^ (1 + p * β)) := by
  obtain ⟨α, hα_lo, c₀, hc₀, hev_α⟩ := hlow
  obtain ⟨β, _, c, hc, C, hC, hev⟩ :=
    UniformHypergraph.degenerateExponentConjecture_iff.mp hConj r hr ℱ ⟨hfin, hdeg⟩
      ⟨α, hα_lo, c₀, hc₀, hev_α⟩
  have hα_le_β : α ≤ β := by
    have hcmp : 1 + α ≤ 1 + β := rpow_le_of_eventually_mul_rpow_le hc₀ <| by
      filter_upwards [hev_α, hev] with n hnα hnβ
      exact hnα.trans hnβ.2
    linarith
  have hβ_lo : (r : ℝ) - 2 < β := hα_lo.trans_le hα_le_β
  have hβ_hi : β < (r : ℝ) - 1 := by
    obtain ⟨δ, hδ, C₁, _, hC₁⟩ :=
      UniformHypergraph.exists_turanNumber_le_rpow_of_isTuranDegenerate (by omega : 2 ≤ r) hdeg
    have hcmp : 1 + β ≤ (r : ℝ) - δ := rpow_le_of_eventually_mul_rpow_le hc <| by
      filter_upwards [hev] with n hnβ
      exact hnβ.1.trans (hC₁ n)
    linarith
  refine ⟨β, hβ_lo, hβ_hi, c, hc, C, hC, hev, fun p hp ↦ ?_, fun p hp1 hp_lt ↦ ?_⟩
  · filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hrc_nonneg : 0 ≤ (r : ℝ) * c := by positivity
    have hdiv : ((r : ℝ) * c) * (n : ℝ) ^ β ≤
        (r : ℝ) * (UniformHypergraph.turanNumber r ℱ n : ℝ) / (n : ℝ) := by
      have h1 : (r : ℝ) * (c * (n : ℝ) ^ (1 + β)) ≤
          (r : ℝ) * (UniformHypergraph.turanNumber r ℱ n : ℝ) :=
        mul_le_mul_of_nonneg_left hn.1 (Nat.cast_nonneg r)
      rw [Real.rpow_add hn_pos 1 β, Real.rpow_one] at h1
      rw [le_div_iff₀ hn_pos]
      linarith
    have hpow : (((r : ℝ) * c) * (n : ℝ) ^ β) ^ p ≤
        ((r : ℝ) * (UniformHypergraph.turanNumber r ℱ n : ℝ) / (n : ℝ)) ^ p :=
      Real.rpow_le_rpow (by positivity) hdiv (by positivity)
    calc ((r : ℝ) * c) ^ p * (n : ℝ) ^ (1 + p * β)
        = (n : ℝ) * (((r : ℝ) * c) ^ p * ((n : ℝ) ^ β) ^ p) := by
          rw [← Real.rpow_mul hn_pos.le, show β * p = p * β by ring, Real.rpow_add hn_pos 1 (p * β),
            Real.rpow_one]
          ring
      _ = (n : ℝ) * (((r : ℝ) * c) * (n : ℝ) ^ β) ^ p := by
          rw [Real.mul_rpow hrc_nonneg (Real.rpow_nonneg hn_pos.le β)]
      _ ≤ (n : ℝ) * ((r : ℝ) * (UniformHypergraph.turanNumber r ℱ n : ℝ) / (n : ℝ)) ^ p :=
          mul_le_mul_of_nonneg_left hpow hn_pos.le
      _ ≤ UniformHypergraph.pNormTuranNumber r ℱ n p :=
          mul_rpow_turanNumber_div_le_pNormTuranNumber r ℱ hn1 hp
  · have hO : (fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (1 + β) := by
      refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      exact hn.2
    exact (thm_main_r_graph (by omega : 2 ≤ r) hβ_lo.le hβ_hi hp1 hdeg hO).1 hp_lt

/-- Conditional lower-bound projection of `conj_exponent_r_gp_implies_p_norm_tight`. -/
theorem conj_exponent_r_gp_implies_p_norm_lower
    (hConj : UniformHypergraph.DegenerateExponentConjecture)
    {r : ℕ} (hr : 3 ≤ r) {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hfin : ℱ.Finite) (hdeg : UniformHypergraph.IsTuranDegenerate r ℱ)
    (hlow : ∃ α : ℝ, (r : ℝ) - 2 < α ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        c₀ * (n : ℝ) ^ (1 + α) ≤ (UniformHypergraph.turanNumber r ℱ n : ℝ)) :
    ∃ β : ℝ, 0 < β ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) ^ (1 + β) ≤ (UniformHypergraph.turanNumber r ℱ n : ℝ) ∧
          (UniformHypergraph.turanNumber r ℱ n : ℝ) ≤ C * (n : ℝ) ^ (1 + β)) ∧
      ∀ p : ℝ, 1 ≤ p → ∀ᶠ n : ℕ in Filter.atTop,
        ((r : ℝ) * c) ^ p * (n : ℝ) ^ (1 + p * β) ≤
          UniformHypergraph.pNormTuranNumber r ℱ n p := by
  obtain ⟨β, hβ_lo, -, c, hc, C, hC, hev, hlow_p, -⟩ :=
    conj_exponent_r_gp_implies_p_norm_tight hConj hr hfin hdeg hlow
  have hβ_pos : 0 < β := by
    have : (0 : ℝ) ≤ (r : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      linarith
    linarith
  exact ⟨β, hβ_pos, c, hc, C, hC, hev, hlow_p⟩

/-- Explicit graph isomorphism between the $(2, 1)$-book $B_{1, 2, k}$ with $k$ pages and the star
graph $K_{1, k}$. -/
def bookGraphTRPOneTwoIso (k : ℕ) :
    bookGraphTRP 1 2 k ≃g completeBipartiteGraph (Fin 1) (Fin k) where
  toEquiv :=
    { toFun := Sum.map id Prod.fst
      invFun := Sum.map id fun i ↦ (i, ⟨0, by omega⟩)
      left_inv := fun x ↦ by
        rcases x with u | ⟨i, j⟩
        · rfl
        · exact congrArg (fun z ↦ Sum.inr (i, z)) (Fin.ext (by omega))
      right_inv := fun x ↦ by rcases x with u | i <;> rfl }
  map_rel_iff' := by
    intro x y
    rcases x with u | ⟨i₁, j₁⟩ <;> rcases y with v | ⟨i₂, j₂⟩
    · simp [Subsingleton.elim u v]
    · exact iff_of_true (by simp) (bookGraphTRP_adj_inl_inr u (i₂, j₂))
    · exact iff_of_true (by simp) (bookGraphTRP_adj_inr_inl (i₁, j₁) v)
    · constructor
      · intro h
        simp at h
      · intro h
        rcases bookGraphTRP_adj_inr_inr.mp h with ⟨hne, hi⟩
        exact False.elim (hne (Prod.ext hi (Fin.ext (by omega))))

@[simp]
lemma bookGraphTRPOneTwoIso_apply_inl (k : ℕ) (u : Fin 1) :
    bookGraphTRPOneTwoIso k (.inl u) = .inl u := by rfl

@[simp]
lemma bookGraphTRPOneTwoIso_apply_inr (k : ℕ) (p : Fin k × Fin (2 - 1)) :
    bookGraphTRPOneTwoIso k (.inr p) = .inr p.1 := by rfl

@[simp]
lemma bookGraphTRPOneTwoIso_symm_apply_inl (k : ℕ) (u : Fin 1) :
    (bookGraphTRPOneTwoIso k).symm (.inl u) = .inl u := by rfl

@[simp]
lemma bookGraphTRPOneTwoIso_symm_apply_inr (k : ℕ) (i : Fin k) :
    (bookGraphTRPOneTwoIso k).symm (.inr i) = .inr (i, ⟨0, by omega⟩) := by rfl

/-- The $(2, 1)$-book $B_{1, 2, k}$ with $k$ pages is isomorphic to the star graph $K_{1, k}$ with
$k$ edges. -/
theorem bookGraphTRP_one_two_iso_star (k : ℕ) :
    Nonempty (bookGraphTRP 1 2 k ≃g completeBipartiteGraph (Fin 1) (Fin k)) :=
  ⟨bookGraphTRPOneTwoIso k⟩

private def bookCopySpine {t r k : ℕ} {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (f : (bookGraphTRP t r k).Copy G) : Finset V :=
  univ.image fun u : Fin t ↦ f (.inl u)

private def bookCopyPage {t r k : ℕ} {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (f : (bookGraphTRP t r k).Copy G) (i : Fin k) : Finset V :=
  bookCopySpine f ∪ univ.image fun j : Fin (r - t) ↦ f (.inr (i, j))

private def bookCopyPages {t r k : ℕ} {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (f : (bookGraphTRP t r k).Copy G) : Finset (Finset V) :=
  univ.image (bookCopyPage f)

private lemma bookCopySpine_mem_cliqueFinset {t r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (f : (bookGraphTRP t r k).Copy G) :
    bookCopySpine f ∈ G.cliqueFinset t := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    rcases mem_image.mp hx with ⟨u, _, rfl⟩
    rcases mem_image.mp hy with ⟨v, _, rfl⟩
    have huv : u ≠ v := fun h ↦ hxy (by rw [h])
    exact f.toHom.map_adj (bookGraphTRP_adj_inl_inl.mpr huv)
  · have hinj : Function.Injective (fun u : Fin t ↦ f (.inl u)) :=
      fun u v h ↦ Sum.inl.inj (f.injective h)
    rw [bookCopySpine, card_image_of_injective _ hinj, card_fin]

private lemma bookCopyPage_adj {t r k : ℕ} {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (f : (bookGraphTRP t r k).Copy G) (i : Fin k) {x y : V} (hxy : x ≠ y)
    (hx : x ∈ bookCopyPage f i) (hy : y ∈ bookCopyPage f i) :
    ∃ a b : Fin t ⊕ (Fin k × Fin (r - t)), f a = x ∧ f b = y ∧ (bookGraphTRP t r k).Adj a b := by
  have hpre : ∀ z ∈ bookCopyPage f i,
      ∃ a : Fin t ⊕ (Fin k × Fin (r - t)), f a = z ∧ (∀ p, a = .inr p → p.1 = i) := by
    intro z hz
    rcases mem_union.mp hz with hzS | hzP
    · rcases mem_image.mp hzS with ⟨u, _, rfl⟩
      exact ⟨.inl u, rfl, fun _ h ↦ by cases h⟩
    · rcases mem_image.mp hzP with ⟨j, _, rfl⟩
      exact ⟨.inr (i, j), rfl, fun p hp ↦ by cases hp; rfl⟩
  rcases hpre x hx with ⟨a, rfl, ha⟩
  rcases hpre y hy with ⟨b, rfl, hb⟩
  have hab : a ≠ b := fun h ↦ hxy (by rw [h])
  refine ⟨a, b, rfl, rfl, ?_⟩
  rcases a with u | p <;> rcases b with v | q
  · exact bookGraphTRP_adj_inl_inl.mpr (fun h ↦ hab (by rw [h]))
  · exact bookGraphTRP_adj_inl_inr u q
  · exact bookGraphTRP_adj_inr_inl p v
  · exact bookGraphTRP_adj_inr_inr.mpr
      ⟨fun h ↦ hab (by rw [h]), (ha p rfl).trans (hb q rfl).symm⟩

private lemma bookCopyPage_mem_filter {t r k : ℕ} (htr : t < r) {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : (bookGraphTRP t r k).Copy G) (i : Fin k) :
    bookCopyPage f i ∈ (G.cliqueFinset r).filter (bookCopySpine f ⊆ ·) := by
  rw [mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  refine ⟨⟨fun _ hx _ hy hxy ↦ ?_, ?_⟩, subset_union_left⟩
  · rcases bookCopyPage_adj f i hxy hx hy with ⟨_, _, rfl, rfl, hadj⟩
    exact f.toHom.map_adj hadj
  · have hdisj : Disjoint (bookCopySpine f)
        (univ.image fun j : Fin (r - t) ↦ f (.inr (i, j))) := by
      rw [disjoint_left]
      intro z hzS hzP
      rcases mem_image.mp hzS with ⟨u, _, rfl⟩
      rcases mem_image.mp hzP with ⟨j, _, hEq⟩
      cases f.injective hEq
    have hinj₁ : Function.Injective (fun u : Fin t ↦ f (.inl u)) :=
      fun _ _ h ↦ Sum.inl.inj (f.injective h)
    have hinj₂ : Function.Injective (fun j : Fin (r - t) ↦ f (.inr (i, j))) :=
      fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (f.injective h))).2
    rw [bookCopyPage, card_union_of_disjoint hdisj, bookCopySpine,
      card_image_of_injective _ hinj₁, card_image_of_injective _ hinj₂, card_fin, card_fin]
    omega

private lemma bookCopyPages_mem_powersetCard {t r k : ℕ} (htr : t < r) {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : (bookGraphTRP t r k).Copy G) :
    bookCopyPages f ∈ ((G.cliqueFinset r).filter (bookCopySpine f ⊆ ·)).powersetCard k := by
  rw [mem_powersetCard]
  refine ⟨fun P hP ↦ ?_, ?_⟩
  · rcases mem_image.mp hP with ⟨i, _, rfl⟩
    exact bookCopyPage_mem_filter htr f i
  · have hinj : Function.Injective (bookCopyPage f) := by
      intro i₁ i₂ hEq
      have hmem : f (.inr (i₁, ⟨0, by omega⟩)) ∈ bookCopyPage f i₂ := by
        rw [← hEq, bookCopyPage]
        exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
      rcases mem_union.mp hmem with hS | hP
      · rcases mem_image.mp hS with ⟨u, _, hu⟩; cases f.injective hu
      · rcases mem_image.mp hP with ⟨j, _, hj⟩
        exact (Prod.mk.inj (Sum.inr.inj (f.injective hj))).1.symm
    rw [bookCopyPages, card_image_of_injective _ hinj, card_fin]

private lemma toSubgraph_verts_iff_mem_bookCopyPages {t r k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (f : (bookGraphTRP t r k).Copy G) (x : V) :
    x ∈ f.toSubgraph.verts ↔ ∃ P ∈ bookCopyPages f, x ∈ P := by
  rw [SimpleGraph.Copy.toSubgraph, SimpleGraph.Subgraph.map_verts]
  simp only [SimpleGraph.Subgraph.verts_top, Set.image_univ, Set.mem_range,
    SimpleGraph.Copy.coe_toHom, bookCopyPages, mem_image, mem_univ, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨a, rfl⟩
    rcases a with u | ⟨i, j⟩
    · exact ⟨⟨0, hk⟩, mem_union_left _ (mem_image_of_mem _ (mem_univ u))⟩
    · exact ⟨i, mem_union_right _ (mem_image_of_mem _ (mem_univ j))⟩
  · rintro ⟨i, hx⟩
    rcases mem_union.mp hx with hxS | hxP
    · rcases mem_image.mp hxS with ⟨u, _, rfl⟩; exact ⟨.inl u, rfl⟩
    · rcases mem_image.mp hxP with ⟨j, _, rfl⟩; exact ⟨.inr (i, j), rfl⟩

private lemma toSubgraph_adj_iff_mem_bookCopyPages {t r k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (f : (bookGraphTRP t r k).Copy G) (x y : V) :
    f.toSubgraph.Adj x y ↔ x ≠ y ∧ ∃ P ∈ bookCopyPages f, x ∈ P ∧ y ∈ P := by
  rw [SimpleGraph.Copy.toSubgraph, SimpleGraph.Subgraph.map_adj]
  simp only [SimpleGraph.Copy.coe_toHom, bookCopyPages, mem_image, mem_univ, true_and,
    exists_exists_eq_and]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    have hab' : (bookGraphTRP t r k).Adj a b := hab
    refine ⟨fun hEq ↦ hab'.ne (f.injective hEq), ?_⟩
    rcases a with u | ⟨i₁, j₁⟩ <;> rcases b with v | ⟨i₂, j₂⟩
    · exact ⟨⟨0, hk⟩, mem_union_left _ (mem_image_of_mem _ (mem_univ u)),
        mem_union_left _ (mem_image_of_mem _ (mem_univ v))⟩
    · exact ⟨i₂, mem_union_left _ (mem_image_of_mem _ (mem_univ u)),
        mem_union_right _ (mem_image_of_mem _ (mem_univ j₂))⟩
    · exact ⟨i₁, mem_union_right _ (mem_image_of_mem _ (mem_univ j₁)),
        mem_union_left _ (mem_image_of_mem _ (mem_univ v))⟩
    · have hi : i₁ = i₂ := (bookGraphTRP_adj_inr_inr.mp hab').2
      subst hi
      exact ⟨i₁, mem_union_right _ (mem_image_of_mem _ (mem_univ j₁)),
        mem_union_right _ (mem_image_of_mem _ (mem_univ j₂))⟩
  · rintro ⟨hxy, i, hx, hy⟩
    rcases bookCopyPage_adj f i hxy hx hy with ⟨a, b, rfl, rfl, hadj⟩
    exact ⟨a, b, hadj, rfl, rfl⟩

/-- For $0 \le t < r$ and $k \ge 1$, the number of unlabelled copies of $B_{t, r, k}$ in any finite
simple graph $G$ satisfies
$N(B_{t, r, k}, G) \le \sum_{S \in \mathcal{K}_t(G)} \binom{d_{G, r}(S)}{k} \le
\frac{\|G\|_{t, r, k}}{k!}$. -/
theorem copyCount_bookGraphTRP_le_cliqueExtensionPower_div_factorial
    {t r k : ℕ} (htr : t < r) (hk : 1 ≤ k)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.copyCount (bookGraphTRP t r k) : ℝ) ≤
        (∑ S ∈ G.cliqueFinset t, ((cliqueExtensionDegree G r S).choose k : ℝ)) ∧
      (∑ S ∈ G.cliqueFinset t, ((cliqueExtensionDegree G r S).choose k : ℝ)) ≤
        cliqueExtensionPower G t r (k : ℝ) / (k.factorial : ℝ) := by
  constructor
  · classical
    rw [G.copyCount_eq_card_image_copyToSubgraph]
    let img := (univ : Finset ((bookGraphTRP t r k).Copy G)).image SimpleGraph.Copy.toSubgraph
    let tgt : Finset (Σ _ : Finset V, Finset (Finset V)) :=
      (G.cliqueFinset t).sigma fun S ↦ ((G.cliqueFinset r).filter (S ⊆ ·)).powersetCard k
    let φ : G.Subgraph → Σ _ : Finset V, Finset (Finset V) := fun H ↦
      if h : H ∈ img then
        let f := Classical.choose (mem_image.mp h)
        ⟨bookCopySpine f, bookCopyPages f⟩
      else ⟨∅, ∅⟩
    have hmaps : Set.MapsTo φ img tgt := by
      intro H hH
      have hH' : H ∈ img := mem_coe.mp hH
      rw [mem_coe]
      simp only [φ, hH', ↓reduceDIte, tgt, mem_sigma]
      let f := Classical.choose (mem_image.mp hH')
      exact ⟨bookCopySpine_mem_cliqueFinset f, bookCopyPages_mem_powersetCard htr f⟩
    have hinj : Set.InjOn φ img := by
      intro H₁ hH₁ H₂ hH₂ hEq
      have hH₁' : H₁ ∈ img := mem_coe.mp hH₁
      have hH₂' : H₂ ∈ img := mem_coe.mp hH₂
      simp only [φ, hH₁', hH₂', ↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq] at hEq
      let f₁ := Classical.choose (mem_image.mp hH₁')
      let f₂ := Classical.choose (mem_image.mp hH₂')
      have hf₁ : f₁.toSubgraph = H₁ := (Classical.choose_spec (mem_image.mp hH₁')).2
      have hf₂ : f₂.toSubgraph = H₂ := (Classical.choose_spec (mem_image.mp hH₂')).2
      have hpages : bookCopyPages f₁ = bookCopyPages f₂ := hEq.2
      rw [← hf₁, ← hf₂]
      refine SimpleGraph.Subgraph.ext ?_ ?_
      · ext x
        rw [toSubgraph_verts_iff_mem_bookCopyPages hk f₁,
          toSubgraph_verts_iff_mem_bookCopyPages hk f₂, hpages]
      · ext x y
        rw [toSubgraph_adj_iff_mem_bookCopyPages hk f₁,
          toSubgraph_adj_iff_mem_bookCopyPages hk f₂, hpages]
    have hcard : #img ≤ #tgt := card_le_card_of_injOn φ hmaps hinj
    have htgt : #tgt = ∑ S ∈ G.cliqueFinset t, (cliqueExtensionDegree G r S).choose k := by
      simp only [tgt, card_sigma, card_powersetCard, cliqueExtensionDegree_def]
    exact_mod_cast hcard.trans_eq htgt
  · rw [cliqueExtensionPower_def, sum_div]
    refine sum_le_sum fun S _ ↦ ?_
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [le_div_iff₀ hfac, Real.rpow_natCast, mul_comm]
    have hnat : k.factorial * (cliqueExtensionDegree G r S).choose k ≤
        (cliqueExtensionDegree G r S) ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow _ _
    exact_mod_cast hnat

/-- Generalized Turán upper bound for $(r, t)$-books with $k$ pages: for $0 \le t < r$, $k \ge 1$,
$n : \mathbb{N}$, and any graph $F$,
$\mathrm{ex}(n, B_{t, r, k}, F) \le \frac{\mathrm{ex}_{t, r, k}(n, F)}{k!}$. -/
theorem generalizedExtremalNumber_bookGraphTRP_le {t r k : ℕ} (htr : t < r) (hk : 1 ≤ k)
    (n : ℕ) {W : Type*} (F : SimpleGraph W) :
    (SimpleGraph.generalizedExtremalNumber n (bookGraphTRP t r k) F : ℝ) ≤
      cliqueExtensionTuranNumber t r n F (k : ℝ) / (k.factorial : ℝ) := by
  classical
  by_cases hbot : F.Free (⊥ : SimpleGraph (Fin n))
  · obtain ⟨G, hG, hEq⟩ :=
      SimpleGraph.exists_free_copyCount_eq_generalizedExtremalNumber
        (H := bookGraphTRP t r k) ⟨⊥, hbot⟩
    rw [← hEq]
    have h1 := copyCount_bookGraphTRP_le_cliqueExtensionPower_div_factorial htr hk G
    exact (h1.1.trans h1.2).trans
      (div_le_div_of_nonneg_right (cliqueExtensionPower_le_cliqueExtensionTuranNumber hG (k : ℝ))
        (Nat.cast_nonneg _))
  · have hnone : ∀ G : SimpleGraph (Fin n), ¬ F.Free G := fun G hG ↦ hbot <| by
      intro ⟨φ⟩
      exact hG ⟨⟨{ toFun := φ, map_rel' := fun h ↦ absurd (φ.toHom.map_adj h) (by simp) },
        φ.injective⟩⟩
    have hset_gen : {m : ℕ | ∃ G : SimpleGraph (Fin n),
        F.Free G ∧ G.copyCount (bookGraphTRP t r k) = m} = ∅ := by
      ext m
      exact ⟨fun ⟨G, hG, _⟩ ↦ hnone G hG, False.elim⟩
    rw [SimpleGraph.generalizedExtremalNumber_def, hset_gen, csSup_empty, Nat.bot_eq_zero,
      Nat.cast_zero]
    exact div_nonneg (cliqueExtensionTuranNumber_nonneg t r n F (k : ℝ)) (Nat.cast_nonneg _)

/-- Concrete witness ($G = K_4$, $t = 1$, $r = 3$, $k = 3$) demonstrating that the equality
$N(B_{t, r, k}, G) = \sum_{S \in \mathcal{K}_t(G)} \binom{d_{G, r}(S)}{k}$ fails in general when
$r \ge t + 2$ (Formalization Note 3): $K_4$ has $0$ copies of $B_{1, 3, 3}$ (which has $7$
vertices),
whereas $\sum_{S \in \mathcal{K}_1(K_4)} \binom{d_{K_4, 3}(S)}{3} = 4$. -/
theorem counterexample_bookGraphTRP_strict_copyCount :
    let G : SimpleGraph (Fin 4) := ⊤
    G.copyCount (bookGraphTRP 1 3 3) = 0 ∧
      ∑ S ∈ G.cliqueFinset 1, (cliqueExtensionDegree G 3 S).choose 3 = 4 := by
  intro G
  constructor
  · classical
    rw [SimpleGraph.copyCount_eq_card_image_copyToSubgraph, card_eq_zero, image_eq_empty,
      eq_empty_iff_forall_notMem]
    intro f _
    have hle := Fintype.card_le_of_injective f f.injective
    simp at hle
  · have hdeg : ∀ v : Fin 4, cliqueExtensionDegree G 3 ({v} : Finset (Fin 4)) = 3 := fun v ↦ by
      rw [cliqueExtensionDegree_def]
      have hcard : #((univ.erase v).powersetCard 2) = 3 := by
        rw [card_powersetCard, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
        norm_num
      refine (card_bij (fun S _ ↦ S.erase v) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_)
        fun T hT ↦ ?_).trans hcard
      · rcases mem_filter.mp hS with ⟨hScl, hvS⟩
        have hS3 : #S = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp hScl).card_eq
        refine mem_powersetCard.mpr ⟨fun x hx ↦ mem_erase.mpr
          ⟨(mem_erase.mp hx).1, mem_univ _⟩, ?_⟩
        rw [card_erase_of_mem (hvS (mem_singleton_self v)), hS3]
      · have hv₁ : v ∈ S₁ := (mem_filter.mp hS₁).2 (mem_singleton_self v)
        have hv₂ : v ∈ S₂ := (mem_filter.mp hS₂).2 (mem_singleton_self v)
        rw [← insert_erase hv₁, ← insert_erase hv₂, hEq]
      · rcases mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
        have hvT : v ∉ T := fun hv ↦ (mem_erase.mp (hTsub hv)).1 rfl
        refine ⟨insert v T, mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩,
          erase_insert hvT⟩
        · intro x _ y _ hxy
          simp [G, hxy]
        · rw [card_insert_of_notMem hvT, hTcard]
        · exact singleton_subset_iff.mpr (mem_insert_self v T)
    have hcl1 : G.cliqueFinset 1 = univ.image (fun v : Fin 4 ↦ ({v} : Finset (Fin 4))) := by
      ext S
      rw [SimpleGraph.mem_cliqueFinset_iff, mem_image]
      constructor
      · intro hS
        rcases card_eq_one.mp hS.card_eq with ⟨v, rfl⟩
        exact ⟨v, mem_univ v, rfl⟩
      · rintro ⟨v, _, rfl⟩
        exact SimpleGraph.isNClique_singleton.mpr rfl
    rw [hcl1, sum_image (fun _ _ _ _ h ↦ singleton_injective h)]
    simp_rw [hdeg]
    simp

end ConcludingRemarks

end Papers.arxiv_2411_15579
