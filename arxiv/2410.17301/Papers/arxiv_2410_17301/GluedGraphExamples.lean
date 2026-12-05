module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suei-Wen Chen, "A Fuzzy Decomposition
   Method to Establish Functional Inequalities", arXiv:2410.17301,
   https://arxiv.org/abs/2410.17301. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17301.GluedGraphBounds

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Concrete Glued-Graph Instantiations and Erratum Counterexample (Example 2.1)

Concrete instantiations of the glued two-copy functional inequality bounds from
`GluedGraphBounds.lean` on:
1. The 5-vertex graph `fiveVertexGraph` with glued subset `fiveVertexGluedSet = {0, 2}` from
   Figure 1 (`main.tex`, line 165), yielding explicit projection thresholds $1/2$, $1$, and $1/4$
   for $\lambda(Q)$, $\alpha(Q)$, and $\rho(Q)$ respectively (`fiveVertexGluedGraph_bounds`).
2. The complete graph $G = K_{120}$ (`⊤ : SimpleGraph (Fin 120)`) with glued subset $H = \{0\}$,
   proving that $\max_{v \in V \setminus H} d_G(v) + 1 = 120$ and $\rho(Q_i) > 2 / 120$ for
   both block chains $i \in \mathrm{Fin}\,2$, whereas the glued simple random walk satisfies
   $\rho(Q) \le 1 / 80 < 2 / 120$ (`erratum_lsi_factor_two_counterexample`), refuting the
   factor-of-$2$ log-Sobolev claim in `main.tex` lines 257–261.

## Main declarations

- `Papers.arxiv_2410_17301.fiveVertexGluedGraph_bounds`: Poincaré, MLSI, and LSI lower bounds on
  the Figure 1 glued graph.
- `Papers.arxiv_2410_17301.erratum_lsi_factor_two_counterexample`: counterexample on $K_{120}$
  with $H = \{0\}$ refuting $\rho(Q) \ge \min\{2 / (\max_{v \in V \setminus H} d_G(v) + 1),
  \min_i \rho(Q_i)\}$.

## Source correspondence

`main.tex` (`arXiv:2410.17301`):
- Section 2, Figure 1 (line 165) and Example 2.1 (lines 257–261):
  `fiveVertexGluedGraph_bounds`, `erratum_lsi_factor_two_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2410_17301

open scoped BigOperators
open Finset ProbabilityTheory SimpleGraph

/-! ### 1. Instantiation on Figure 1 (`fiveVertexGraph`) -/

section FiveVertexExample

/-- Joint instantiation of `gluedGraph_poincare_bound`, `gluedGraph_mlsi_bound`, and
`gluedGraph_lsi_bound` on the concrete 5-vertex graph `fiveVertexGraph` with glued subset
`fiveVertexGluedSet = {0, 2}` from Figure 1 (`main.tex`, line 165). Here
$\max_{v \in V \setminus H} d_G(v) + 1 = 4$. -/
theorem fiveVertexGluedGraph_bounds
    [DecidableRel (gluedGraph fiveVertexGraph fiveVertexGluedSet).Adj] :
    let Q := srwGen (gluedGraph fiveVertexGraph fiveVertexGluedSet)
    let π := srwStationaryDist (gluedGraph fiveVertexGraph fiveVertexGluedSet)
    let a := gluedFuzzyPart fiveVertexGluedSet
    (min (1 / 2 : ℝ)
      (univ.inf' univ_nonempty fun i : Fin 2 ↦
        poincareConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)) ≤
      poincareConstant Q π) ∧
    (min (1 : ℝ)
      (univ.inf' univ_nonempty fun i : Fin 2 ↦
        mlsiConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)) ≤
      mlsiConstant Q π) ∧
    (min (1 / 4 : ℝ)
      (univ.inf' univ_nonempty fun i : Fin 2 ↦
        lsiConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)) ≤
      lsiConstant Q π) := by
  have hne : (univ.filter (fun x : Fin 5 ↦ x ∉ fiveVertexGluedSet)).Nonempty :=
    ⟨1, by decide⟩
  have hsup : ((univ.filter (fun x : Fin 5 ↦ x ∉ fiveVertexGluedSet)).sup' hne
      (fun v ↦ fiveVertexGraph.degree v + 1) : ℕ) = 4 := by
    decide +revert
  have hP := gluedGraph_poincare_bound fiveVertexGraph connected_fiveVertexGraph
    isIndepVertexSet_fiveVertexGluedSet hne
  have hM := gluedGraph_mlsi_bound fiveVertexGraph connected_fiveVertexGraph
    isIndepVertexSet_fiveVertexGluedSet hne
  have hL := gluedGraph_lsi_bound fiveVertexGraph connected_fiveVertexGraph
    isIndepVertexSet_fiveVertexGluedSet hne
  rw [hsup] at hP hM hL
  norm_num at hP hM hL ⊢
  exact ⟨hP, hM, hL⟩

end FiveVertexExample

/-! ### 2. Finite-State Log-Sobolev Comparison and $K_{120}$ Counterexample -/

section K120Counterexample

/-- Helper: in any nontrivial connected simple graph, every vertex has positive degree. -/
private lemma connected_nontrivial_degree_pos {W : Type*} [Fintype W] [Nontrivial W]
    {G : SimpleGraph W} (hG : G.Connected) [DecidableRel G.Adj] (u : W) :
    0 < G.degree u := by
  obtain ⟨w, huw⟩ := exists_ne u
  obtain ⟨p⟩ := hG u w
  cases p with
  | nil => exact absurd rfl huw
  | @cons _ b _ hadj _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨b, by rw [mem_neighborFinset]; exact hadj⟩

private instance instNontrivialGluedVertexK120 :
    Nontrivial (GluedVertex ({0} : Set (Fin 120))) :=
  ⟨⟨gluedMk ({0} : Set (Fin 120)) 1 0, gluedMk ({0} : Set (Fin 120)) 1 1,
    fun h ↦ absurd ((gluedMk_inj_of_not_mem (by decide)).mp h).2 (by decide)⟩⟩

private lemma fin2_eq_one_sub_of_ne {j m : Fin 2} (hjm : j ≠ m) : m = 1 - j := by
  revert j m hjm; decide

/-- Bregman-divergence representation of relative entropy $\mathrm{Ent}_\pi(f)$. -/
private lemma entropy_eq_sum_bregman {W : Type*} [Fintype W] {π : W → ℝ} (hπ : IsProbDist π)
    {f : W → ℝ} (hf : ∀ x, 0 < f x) (hm_pos : 0 < expectation π f) :
    entropy π f =
      ∑ x : W, π x * expectation π f *
        ((f x / expectation π f) * Real.log (f x / expectation π f) -
          (f x / expectation π f - 1)) := by
  set m : ℝ := expectation π f
  have hterm : ∀ x : W, π x * m * ((f x / m) * Real.log (f x / m) - (f x / m - 1)) =
      π x * (f x * Real.log (f x)) - (π x * f x) * Real.log m -
        (π x * f x - π x * m) := by
    intro x
    rw [Real.log_div (hf x).ne' hm_pos.ne']
    field_simp [hm_pos.ne']
  rw [sum_congr rfl fun x _ ↦ hterm x]
  simp only [sum_sub_distrib, ← sum_mul, hπ.sum_eq_one, one_mul]
  rw [entropy_def]
  dsimp only [m]
  simp only [expectation_def]
  ring

/-- Any strictly positive probability distribution on a nontrivial finite space admits a strictly
positive function with strictly positive entropy. -/
private lemma exists_pos_entropy_of_nontrivial {W : Type*} [Fintype W] [Nontrivial W]
    {π : W → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    ∃ f : W → ℝ, (∀ x, 0 < f x) ∧ 0 < entropy π f := by
  classical
  obtain ⟨u₀⟩ := (inferInstance : Nonempty W)
  obtain ⟨u₁, hu10⟩ := exists_ne u₀
  let f : W → ℝ := fun u ↦ if u = u₀ then 2 else 1
  have hf_pos : ∀ u, 0 < f u := fun u ↦ by dsimp only [f]; split_ifs <;> norm_num
  refine ⟨f, hf_pos, ?_⟩
  set m : ℝ := expectation π f
  have hm_pos : 0 < m := expectation_pos hπ hπ_pos hf_pos
  have hm_lt_two : m < 2 := by
    have hle : ∀ u, π u * f u ≤ π u * 2 := fun u ↦
      mul_le_mul_of_nonneg_left (by dsimp only [f]; split_ifs <;> norm_num) (hπ_pos u).le
    have hlt : π u₁ * f u₁ < π u₁ * 2 := by
      have hf1 : f u₁ = 1 := by dsimp only [f]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hu10
      rw [hf1]; exact mul_lt_mul_of_pos_left (by norm_num) (hπ_pos u₁)
    have hsum_lt := Finset.sum_lt_sum (fun u _ ↦ hle u) ⟨u₁, mem_univ u₁, hlt⟩
    rw [← sum_mul, hπ.sum_eq_one, one_mul] at hsum_lt
    exact hsum_lt
  rw [entropy_eq_sum_bregman hπ hf_pos hm_pos]
  have hterm_nn : ∀ u, 0 ≤ π u * m * ((f u / m) * Real.log (f u / m) - (f u / m - 1)) := by
    intro u
    refine mul_nonneg (mul_nonneg (hπ_pos u).le hm_pos.le) ?_
    set r : ℝ := f u / m
    have hr : 0 < r := div_pos (hf_pos u) hm_pos
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hr)
    rw [one_div, Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left (neg_le.mp hlog) hr.le
    have hcancel : r * -(r⁻¹ - 1) = r - 1 := by field_simp [hr.ne']; ring
    linarith
  have hpos_u0 : 0 < π u₀ * m * ((f u₀ / m) * Real.log (f u₀ / m) - (f u₀ / m - 1)) := by
    refine mul_pos (mul_pos (hπ_pos u₀) hm_pos) ?_
    have hf0 : f u₀ = 2 := by dsimp only [f]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [hf0]
    set r : ℝ := 2 / m
    have hr : 1 < r := (one_lt_div hm_pos).mpr hm_lt_two
    have hr_pos : 0 < r := zero_lt_one.trans hr
    have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr hr_pos) (inv_ne_one.mpr hr.ne')
    rw [Real.log_inv] at hlog
    have hmul := mul_lt_mul_of_pos_left (neg_lt.mp hlog) hr_pos
    have hcancel : r * -(r⁻¹ - 1) = r - 1 := by field_simp [hr_pos.ne']; ring
    linarith
  exact lt_of_lt_of_le hpos_u0 (single_le_sum (fun u _ ↦ hterm_nn u) (mem_univ u₀))

/-- Elementary finite-state log-Sobolev comparison with the variance of $\sqrt{f}$: for any
finite probability distribution $\pi$ with minimum atom $\pi_{\min} > 0$ satisfying
$\log(1 / \pi_{\min}) \le 7$,
$\mathrm{Ent}_\pi(f) \le \max\{16, (8 / 7)(2 / \sqrt{\pi_{\min}} + 1)\}
\mathrm{Var}_\pi(\sqrt{f})$ for all $f > 0$. -/
private lemma entropy_le_const_mul_variance_sqrt
    {W : Type*} [Fintype W] {π : W → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {pmin : ℝ} (hpmin_pos : 0 < pmin) (hpmin_le : ∀ x, pmin ≤ π x)
    (hlog_pmin : Real.log (1 / pmin) ≤ 7)
    {f : W → ℝ} (hf : ∀ x, 0 < f x) :
    entropy π f ≤
      max (16 : ℝ) ((8 / 7 : ℝ) * (2 / Real.sqrt pmin + 1)) *
        variance π (fun x ↦ Real.sqrt (f x)) := by
  set m : ℝ := expectation π f
  set μ : ℝ := ∑ x : W, π x * Real.sqrt (f x)
  have hm_pos : 0 < m := expectation_pos hπ hπ_pos hf
  have hsqrt_m : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hμ_nonneg : 0 ≤ μ :=
    sum_nonneg fun x _ ↦ mul_nonneg (hπ_pos x).le (Real.sqrt_nonneg _)
  have hsq_id : ∑ x : W, π x * Real.sqrt (f x) ^ 2 = m := by
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Real.sq_sqrt (hf x).le]
  have hvar_eq : variance π (fun x ↦ Real.sqrt (f x)) = m - μ ^ 2 := by
    rw [variance_def, expectation_def, expectation_def, hsq_id]
  have hfx_le : ∀ x : W, f x ≤ m / pmin := by
    intro x
    have hatom : π x * f x ≤ m :=
      single_le_sum (fun y _ ↦ mul_nonneg (hπ_pos y).le (hf y).le) (mem_univ x)
    have h1 : pmin * f x ≤ m :=
      le_trans (mul_le_mul_of_nonneg_right (hpmin_le x) (hf x).le) hatom
    rwa [le_div_iff₀' hpmin_pos]
  by_cases hμ_le : μ ≤ (3 / 4 : ℝ) * Real.sqrt m
  · have hvar_ge : (7 / 16 : ℝ) * m ≤ variance π (fun x ↦ Real.sqrt (f x)) := by
      rw [hvar_eq]
      have hsq : μ ^ 2 ≤ ((3 / 4 : ℝ) * Real.sqrt m) ^ 2 :=
        pow_le_pow_left₀ hμ_nonneg hμ_le 2
      have hrhs : ((3 / 4 : ℝ) * Real.sqrt m) ^ 2 = (9 / 16 : ℝ) * m := by
        rw [mul_pow, Real.sq_sqrt hm_pos.le]; ring
      linarith
    have hent_le_7m : entropy π f ≤ 7 * m := by
      rw [entropy_def, expectation_def, expectation_def, sum_mul, ← sum_sub_distrib]
      calc ∑ x : W, (π x * (f x * Real.log (f x)) -
              (π x * f x) * Real.log (∑ y : W, π y * f y))
          = ∑ x : W, (π x * f x) * Real.log (f x / m) := by
            refine sum_congr rfl fun x _ ↦ ?_
            change π x * (f x * Real.log (f x)) - (π x * f x) * Real.log m = _
            rw [Real.log_div (hf x).ne' hm_pos.ne']; ring
        _ ≤ ∑ x : W, (π x * f x) * 7 := by
            refine sum_le_sum fun x _ ↦ ?_
            have hdiv_le : f x / m ≤ 1 / pmin := by
              rw [div_le_div_iff₀ hm_pos hpmin_pos]
              have h1 := hfx_le x
              rw [le_div_iff₀' hpmin_pos] at h1
              linarith [mul_comm (f x) pmin, mul_comm m (1 : ℝ)]
            have hlog_le : Real.log (f x / m) ≤ 7 :=
              (Real.log_le_log (div_pos (hf x) hm_pos) hdiv_le).trans hlog_pmin
            exact mul_le_mul_of_nonneg_left hlog_le
              (mul_nonneg (hπ_pos x).le (hf x).le)
        _ = 7 * m := by rw [← sum_mul]; dsimp only [m, expectation_def]; ring
    have hc_le : (16 : ℝ) ≤ max (16 : ℝ) ((8 / 7 : ℝ) * (2 / Real.sqrt pmin + 1)) :=
      le_max_left _ _
    have hvar_nn : 0 ≤ variance π (fun x ↦ Real.sqrt (f x)) := by linarith
    calc entropy π f ≤ 7 * m := hent_le_7m
      _ ≤ (16 : ℝ) * variance π (fun x ↦ Real.sqrt (f x)) := by linarith
      _ ≤ max (16 : ℝ) ((8 / 7 : ℝ) * (2 / Real.sqrt pmin + 1)) *
            variance π (fun x ↦ Real.sqrt (f x)) :=
          mul_le_mul_of_nonneg_right hc_le hvar_nn
  · have hμ_gt : (3 / 4 : ℝ) * Real.sqrt m < μ := lt_of_not_ge hμ_le
    have hent_eq : entropy π f =
        ∑ x : W, π x * m * ((f x / m) * Real.log (f x / m) - (f x / m - 1)) :=
      entropy_eq_sum_bregman hπ hf hm_pos
    have hsum_sq_eq : ∑ x : W, π x * (Real.sqrt (f x) - Real.sqrt m) ^ 2 =
        2 * Real.sqrt m * (Real.sqrt m - μ) := by
      have hexp : ∀ x : W, π x * (Real.sqrt (f x) - Real.sqrt m) ^ 2 =
          π x * f x - 2 * Real.sqrt m * (π x * Real.sqrt (f x)) + π x * m := by
        intro x
        rw [sub_sq, Real.sq_sqrt (hf x).le, Real.sq_sqrt hm_pos.le]
        ring
      simp only [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hπ.sum_eq_one,
        one_mul]
      change m - 2 * Real.sqrt m * μ + m = 2 * Real.sqrt m * (Real.sqrt m - μ)
      calc m - 2 * Real.sqrt m * μ + m
          = 2 * Real.sqrt m ^ 2 - 2 * Real.sqrt m * μ := by
            rw [Real.sq_sqrt hm_pos.le]; ring
        _ = 2 * Real.sqrt m * (Real.sqrt m - μ) := by ring
    have hent_le_sum : entropy π f ≤
        (2 / Real.sqrt pmin + 1) * ∑ x : W, π x * (Real.sqrt (f x) - Real.sqrt m) ^ 2 := by
      rw [hent_eq, mul_sum]
      refine sum_le_sum fun x _ ↦ ?_
      set s : ℝ := Real.sqrt (f x) / Real.sqrt m
      have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr (hf x)) hsqrt_m
      have hs_sq : s ^ 2 = f x / m := by
        dsimp only [s]; rw [div_pow, Real.sq_sqrt (hf x).le, Real.sq_sqrt hm_pos.le]
      have hpt : m * ((f x / m) * Real.log (f x / m) - (f x / m - 1)) ≤
          (2 * s + 1) * (Real.sqrt (f x) - Real.sqrt m) ^ 2 := by
        rw [← hs_sq, Real.log_pow, Nat.cast_ofNat]
        have hlog := Real.log_le_sub_one_of_pos hs_pos
        have hlog_mul : s ^ 2 * (2 * Real.log s) ≤ s ^ 2 * (2 * (s - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
        have hpoly : s ^ 2 * (2 * (s - 1)) - (s ^ 2 - 1) = (2 * s + 1) * (s - 1) ^ 2 := by ring
        have hdiff : m * (s - 1) ^ 2 = (Real.sqrt (f x) - Real.sqrt m) ^ 2 := by
          calc m * (s - 1) ^ 2
              = Real.sqrt m ^ 2 * (Real.sqrt (f x) / Real.sqrt m - 1) ^ 2 := by
                rw [Real.sq_sqrt hm_pos.le]
            _ = (Real.sqrt (f x) - Real.sqrt m) ^ 2 := by
                field_simp [hsqrt_m.ne']
        calc m * (s ^ 2 * (2 * Real.log s) - (s ^ 2 - 1))
            ≤ m * (s ^ 2 * (2 * (s - 1)) - (s ^ 2 - 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
          _ = (2 * s + 1) * (m * (s - 1) ^ 2) := by rw [hpoly]; ring
          _ = (2 * s + 1) * (Real.sqrt (f x) - Real.sqrt m) ^ 2 := by rw [hdiff]
      have hs_le : s ≤ 1 / Real.sqrt pmin := by
        have hdiv_le : f x / m ≤ 1 / pmin := by
          rw [div_le_div_iff₀ hm_pos hpmin_pos]
          have h1 := hfx_le x
          rw [le_div_iff₀' hpmin_pos] at h1
          linarith [mul_comm (f x) pmin, mul_comm m (1 : ℝ)]
        have hsqrt_le : Real.sqrt (f x / m) ≤ Real.sqrt (1 / pmin) := Real.sqrt_le_sqrt hdiv_le
        rw [Real.sqrt_div (hf x).le, Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt_le
        exact hsqrt_le
      have hcoeff : 2 * s + 1 ≤ 2 / Real.sqrt pmin + 1 := by
        have h1 : s ≤ 1 / Real.sqrt pmin := hs_le
        have h2 : 2 * (1 / Real.sqrt pmin) = 2 / Real.sqrt pmin := by ring
        linarith
      calc π x * m * ((f x / m) * Real.log (f x / m) - (f x / m - 1))
          = π x * (m * ((f x / m) * Real.log (f x / m) - (f x / m - 1))) := by ring
        _ ≤ π x * ((2 * s + 1) * (Real.sqrt (f x) - Real.sqrt m) ^ 2) :=
            mul_le_mul_of_nonneg_left hpt (hπ_pos x).le
        _ ≤ π x * ((2 / Real.sqrt pmin + 1) * (Real.sqrt (f x) - Real.sqrt m) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)) (hπ_pos x).le
        _ = (2 / Real.sqrt pmin + 1) * (π x * (Real.sqrt (f x) - Real.sqrt m) ^ 2) := by ring
    have hdiff_nn : 0 ≤ Real.sqrt m - μ := by
      have hsq_nn : 0 ≤ ∑ x : W, π x * (Real.sqrt (f x) - Real.sqrt m) ^ 2 :=
        sum_nonneg fun x _ ↦ mul_nonneg (hπ_pos x).le (sq_nonneg _)
      rw [hsum_sq_eq] at hsq_nn
      nlinarith
    have hsum_le_var : ∑ x : W, π x * (Real.sqrt (f x) - Real.sqrt m) ^ 2 ≤
        (8 / 7 : ℝ) * variance π (fun x ↦ Real.sqrt (f x)) := by
      rw [hsum_sq_eq, hvar_eq]
      have hfac : m - μ ^ 2 = (Real.sqrt m + μ) * (Real.sqrt m - μ) := by
        have h1 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
        nlinarith
      rw [hfac]
      nlinarith
    have hc_pos : 0 ≤ 2 / Real.sqrt pmin + 1 := by positivity
    have hc_le : (8 / 7 : ℝ) * (2 / Real.sqrt pmin + 1) ≤
        max (16 : ℝ) ((8 / 7 : ℝ) * (2 / Real.sqrt pmin + 1)) :=
      le_max_right _ _
    have hvar_nn : 0 ≤ variance π (fun x ↦ Real.sqrt (f x)) := by
      rw [hvar_eq]
      have hfac : m - μ ^ 2 = (Real.sqrt m + μ) * (Real.sqrt m - μ) := by
        have h1 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
        nlinarith
      rw [hfac]; nlinarith
    calc entropy π f
        ≤ (2 / Real.sqrt pmin + 1) * ∑ x : W, π x * (Real.sqrt (f x) - Real.sqrt m) ^ 2 :=
          hent_le_sum
      _ ≤ (2 / Real.sqrt pmin + 1) * ((8 / 7 : ℝ) * variance π (fun x ↦ Real.sqrt (f x))) :=
          mul_le_mul_of_nonneg_left hsum_le_var hc_pos
      _ = ((8 / 7 : ℝ) * (2 / Real.sqrt pmin + 1)) * variance π (fun x ↦ Real.sqrt (f x)) := by
          ring
      _ ≤ max (16 : ℝ) ((8 / 7 : ℝ) * (2 / Real.sqrt pmin + 1)) *
            variance π (fun x ↦ Real.sqrt (f x)) :=
          mul_le_mul_of_nonneg_right hc_le hvar_nn

private lemma k120_isIndepVertexSet :
    IsIndepVertexSet (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120)) := by
  intro x hx y hy hadj
  simp only [Set.mem_singleton_iff] at hx hy
  subst hx hy
  exact (⊤ : SimpleGraph (Fin 120)).loopless.irrefl 0 hadj

private lemma k120_fuzzyPart_zero (k i : Fin 2) :
    gluedFuzzyPart ({0} : Set (Fin 120)) (gluedMk ({0} : Set (Fin 120)) 0 k) i = 1 / 2 :=
  gluedFuzzyPart_mk_mem (Set.mem_singleton 0) k i

private lemma k120_fuzzyPart_of_ne {x : Fin 120} (hx : x ≠ 0) (k i : Fin 2) :
    gluedFuzzyPart ({0} : Set (Fin 120)) (gluedMk ({0} : Set (Fin 120)) x k) i =
      if k = i then 1 else 0 :=
  gluedFuzzyPart_mk_not_mem (Set.notMem_singleton_iff.mpr hx) k i

private lemma fin_fuzzyBlock_copy_eq {n : ℕ} [NeZero n] {i : Fin 2}
    {u : FuzzyBlock (gluedFuzzyPart ({0} : Set (Fin n))) i}
    {x : Fin n} (hx : x ≠ 0) {k : Fin 2}
    (hux : u.1 = gluedMk ({0} : Set (Fin n)) x k) : k = i := by
  have hmem : u.1 ∈ fuzzyClass (gluedFuzzyPart ({0} : Set (Fin n))) i := u.2
  rw [mem_fuzzyClass, hux, gluedFuzzyPart_mk_not_mem (Set.notMem_singleton_iff.mpr hx) k i] at hmem
  by_contra hki
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hki] at hmem
  exact absurd hmem (lt_irrefl 0)

private abbrev k120_fuzzyBlock_copy_eq {i : Fin 2}
    {u : FuzzyBlock (gluedFuzzyPart ({0} : Set (Fin 120))) i}
    {x : Fin 120} (hx : x ≠ 0) {k : Fin 2}
    (hux : u.1 = gluedMk ({0} : Set (Fin 120)) x k) : k = i :=
  fin_fuzzyBlock_copy_eq hx hux

private lemma k120_glued_total_degree
    [DecidableRel (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).Adj] :
    (∑ u : GluedVertex ({0} : Set (Fin 120)),
      ((gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).degree u : ℝ)) = 28798 ∧
    ((gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).degree
      (gluedMk ({0} : Set (Fin 120)) 0 0) : ℝ) = 238 ∧
    (∀ {x : Fin 120}, x ≠ 0 → ∀ j : Fin 2,
      ((gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).degree
        (gluedMk ({0} : Set (Fin 120)) x j) : ℝ) = 120) := by
  have hH := k120_isIndepVertexSet
  have hdegG : ∀ x : Fin 120, (⊤ : SimpleGraph (Fin 120)).degree x = 119 := by
    intro x
    have hnb : (⊤ : SimpleGraph (Fin 120)).neighborFinset x = univ.erase x := by
      ext y; simp [ne_comm]
    rw [← card_neighborFinset_eq_degree, hnb, card_erase_of_mem (mem_univ x),
      card_univ, Fintype.card_fin]
  have hcard_not : (univ.filter (fun x : Fin 120 ↦ x ∉ ({0} : Set (Fin 120)))).card = 119 := by
    have hsub : univ.filter (fun x : Fin 120 ↦ x ∉ ({0} : Set (Fin 120))) = univ.erase 0 := by
      ext x
      simp only [mem_filter, mem_univ, true_and, and_true, mem_erase, ne_eq,
        Set.mem_singleton_iff]
    rw [hsub, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · have hsum_deg : ∑ x : Fin 120, (⊤ : SimpleGraph (Fin 120)).degree x = 120 * 119 := by
      simp [hdegG]
    have hnat : ∑ u : GluedVertex ({0} : Set (Fin 120)),
        (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).degree u = 28798 := by
      calc ∑ u : GluedVertex ({0} : Set (Fin 120)),
            (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).degree u
          = 2 * ∑ x : Fin 120, (⊤ : SimpleGraph (Fin 120)).degree x +
              2 * (univ.filter (fun x : Fin 120 ↦ x ∉ ({0} : Set (Fin 120)))).card := by
            convert sum_degree_gluedGraph (⊤ : SimpleGraph (Fin 120)) hH
        _ = 28798 := by rw [hsum_deg, hcard_not]
    exact_mod_cast hnat
  · have hd : (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).degree
        (gluedMk ({0} : Set (Fin 120)) 0 0) =
        2 * (⊤ : SimpleGraph (Fin 120)).degree 0 := by
      have h1 := degree_gluedGraph (⊤ : SimpleGraph (Fin 120)) hH 0 0
      split_ifs at h1 with h0
      · convert h1
      · exact absurd (Set.mem_singleton 0) h0
    rw [hd, hdegG 0]; norm_num
  · intro x hx j
    have hd : (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).degree
        (gluedMk ({0} : Set (Fin 120)) x j) =
        (⊤ : SimpleGraph (Fin 120)).degree x + 1 := by
      have h1 := degree_gluedGraph (⊤ : SimpleGraph (Fin 120)) hH x j
      split_ifs at h1 with h0
      · exact absurd h0 (Set.notMem_singleton_iff.mpr hx)
      · convert h1
    rw [hd, hdegG x]; norm_num

private lemma k120_glued_block_lsi_gt
    [DecidableRel (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).Adj]
    (i : Fin 2) :
    let G : SimpleGraph (Fin 120) := ⊤
    let H : Set (Fin 120) := {0}
    let Q := srwGen (gluedGraph G H)
    let π := srwStationaryDist (gluedGraph G H)
    let a := gluedFuzzyPart H
    2 / 120 < lsiConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i) := by
  dsimp only
  let G : SimpleGraph (Fin 120) := ⊤
  let H : Set (Fin 120) := {0}
  let Q := srwGen (gluedGraph G H)
  let π := srwStationaryDist (gluedGraph G H)
  let a := gluedFuzzyPart H
  have hG : G.Connected := SimpleGraph.connected_top
  have hH := k120_isIndepVertexSet
  have ha := isFuzzyPartition_gluedFuzzyPart (V := Fin 120) H
  have hconn := gluedGraph_connected hG H
  have hdeg : ∀ u : GluedVertex H, 0 < (gluedGraph G H).degree u :=
    connected_nontrivial_degree_pos hconn
  have hπ_pos : ∀ u, 0 < π u := srwStationaryDist_pos (gluedGraph G H) hdeg
  have hQ := isMarkovGenerator_srwGen (gluedGraph G H) hdeg
  have hrev := isReversibleMeasure_srwGen (gluedGraph G H) hdeg
  have hproj := fuzzyProjMeasure_gluedGraph G hG hH
  obtain ⟨hD_val, hdeg_zero, hdeg_nonzero⟩ := k120_glued_total_degree
  have hπ_zero : π (gluedMk H 0 0) = 238 / 28798 := by
    dsimp only [π]; rw [srwStationaryDist_def, hdeg_zero, hD_val]
  have hπ_nonzero : ∀ {x : Fin 120}, x ≠ 0 → ∀ j : Fin 2, π (gluedMk H x j) = 120 / 28798 := by
    intro x hx j
    dsimp only [π]; rw [srwStationaryDist_def, hdeg_nonzero hx j, hD_val]
  have hQi := isMarkovGenerator_fuzzyRestrGen hQ ha i
  have hrevi := isReversibleMeasure_fuzzyRestrGen (a := a) hrev i
  have hπi := isProbDist_fuzzyBlockMeasure hπ_pos ha i
  have hπi_pos := fuzzyBlockMeasure_pos hπ_pos ha i
  have ha_ge : ∀ u : FuzzyBlock a i, 1 / 2 ≤ a u.1 i := by
    intro u
    obtain ⟨x, k, hux⟩ := exists_gluedMk u.1
    by_cases hx0 : x = 0
    · subst hx0
      dsimp only [a]; rw [hux]; exact le_of_eq (k120_fuzzyPart_zero k i).symm
    · have hk : k = i := k120_fuzzyBlock_copy_eq hx0 hux
      dsimp only [a]; rw [hux, hk, k120_fuzzyPart_of_ne hx0,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      norm_num
  have hπi_bounds : ∀ u : FuzzyBlock a i,
      1 / 121 ≤ fuzzyBlockMeasure π a i u ∧ fuzzyBlockMeasure π a i u ≤ 120 / 14399 := by
    intro u
    obtain ⟨x, k, hux⟩ := exists_gluedMk u.1
    rw [fuzzyBlockMeasure_def, hproj]; simp only [uniformFinTwo_apply]
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : (0 : Fin 120) ∈ H := Set.mem_singleton 0
      have hu0 : u.1 = gluedMk H 0 0 := by
        rw [hux]; fin_cases k <;> dsimp only
        · rfl
        · exact (gluedMk_zero_eq_one h0).symm
      have ha0 : a u.1 i = 1 / 2 := by dsimp only [a]; rw [hu0]; exact k120_fuzzyPart_zero 0 i
      rw [ha0, hu0, hπ_zero]; constructor <;> norm_num
    · have hk : k = i := k120_fuzzyBlock_copy_eq hx0 hux
      have hux' : u.1 = gluedMk H x i := by rw [hux, hk]
      have ha1 : a u.1 i = 1 := by
        dsimp only [a]; rw [hux', k120_fuzzyPart_of_ne hx0,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [ha1, hux', hπ_nonzero hx0 i]; constructor <;> norm_num
  have hadj_all : ∀ {u w : FuzzyBlock a i}, u ≠ w → (gluedGraph G H).Adj u.1 w.1 := by
    intro u w huw
    obtain ⟨x, k, hux⟩ := exists_gluedMk u.1
    obtain ⟨y, m, hwy⟩ := exists_gluedMk w.1
    have hxy : x ≠ y := by
      rintro rfl; apply huw; apply Subtype.ext
      by_cases hx0 : x = 0
      · subst hx0
        have h0 : (0 : Fin 120) ∈ H := Set.mem_singleton 0
        have hu0 : u.1 = gluedMk H 0 0 := by
          rw [hux]; fin_cases k <;> dsimp only
          · rfl
          · exact (gluedMk_zero_eq_one h0).symm
        have hw0 : w.1 = gluedMk H 0 0 := by
          rw [hwy]; fin_cases m <;> dsimp only
          · rfl
          · exact (gluedMk_zero_eq_one h0).symm
        rw [hu0, hw0]
      · have hk : k = i := k120_fuzzyBlock_copy_eq hx0 hux
        have hm : m = i := k120_fuzzyBlock_copy_eq hx0 hwy
        rw [hux, hwy, hk, hm]
    have hadjG : G.Adj x y := hxy
    rw [hux, hwy]
    by_cases hx0 : x = 0
    · subst hx0
      exact (gluedGraph_adj_mk_iff G H 0 y k m).mpr
        (Or.inl ⟨hadjG, Or.inr (Or.inl (Set.mem_singleton 0))⟩)
    · by_cases hy0 : y = 0
      · subst hy0
        exact (gluedGraph_adj_mk_iff G H x 0 k m).mpr
          (Or.inl ⟨hadjG, Or.inr (Or.inr (Set.mem_singleton 0))⟩)
      · have hk : k = i := k120_fuzzyBlock_copy_eq hx0 hux
        have hm : m = i := k120_fuzzyBlock_copy_eq hy0 hwy
        rw [hk, hm]; exact (gluedGraph_adj_same_copy G H i).mpr hadjG
  have hprod_ge : ∀ {u w : FuzzyBlock a i}, u ≠ w → (1 : ℝ) / 2 ≤ a u.1 i * a w.1 i := by
    intro u w huw
    by_cases hu0 : gluedBase H u.1 = 0
    · have hw0 : gluedBase H w.1 ≠ 0 := by
        intro hw0; apply huw; apply Subtype.ext
        obtain ⟨x, k, hux⟩ := exists_gluedMk u.1
        obtain ⟨y, m, hwy⟩ := exists_gluedMk w.1
        have hx : x = 0 := by rwa [hux, gluedBase_mk] at hu0
        have hy : y = 0 := by rwa [hwy, gluedBase_mk] at hw0
        subst hx hy
        have h0 : (0 : Fin 120) ∈ H := Set.mem_singleton 0
        rw [hux, hwy]
        fin_cases k <;> fin_cases m
        · rfl
        · change gluedMk H 0 0 = gluedMk H 0 1; exact gluedMk_zero_eq_one h0
        · change gluedMk H 0 1 = gluedMk H 0 0; exact (gluedMk_zero_eq_one h0).symm
        · rfl
      obtain ⟨y, m, hwy⟩ := exists_gluedMk w.1
      have hy : y ≠ 0 := by rwa [hwy, gluedBase_mk] at hw0
      have hm : m = i := k120_fuzzyBlock_copy_eq hy hwy
      have haw : a w.1 i = 1 := by
        dsimp only [a]; rw [hwy, hm, k120_fuzzyPart_of_ne hy,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [haw, mul_one]; exact ha_ge u
    · obtain ⟨x, k, hux⟩ := exists_gluedMk u.1
      have hx : x ≠ 0 := by rwa [hux, gluedBase_mk] at hu0
      have hk : k = i := k120_fuzzyBlock_copy_eq hx hux
      have hau : a u.1 i = 1 := by
        dsimp only [a]; rw [hux, hk, k120_fuzzyPart_of_ne hx,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [hau, one_mul]; exact ha_ge w
  let u₀ : FuzzyBlock a i := ⟨gluedMk H 0 i, by
    rw [mem_fuzzyClass]; dsimp only [a]; rw [k120_fuzzyPart_zero]; norm_num⟩
  let u₁ : FuzzyBlock a i := ⟨gluedMk H 1 i, by
    rw [mem_fuzzyClass]; dsimp only [a]
    rw [k120_fuzzyPart_of_ne (by decide), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; norm_num⟩
  have hu01 : u₀ ≠ u₁ := by
    intro h
    have hb : gluedBase H u₀.1 = gluedBase H u₁.1 :=
      congrArg (fun z : FuzzyBlock a i ↦ gluedBase H z.1) h
    change (0 : Fin 120) = 1 at hb
    exact absurd hb (by decide)
  have : Nontrivial (FuzzyBlock a i) := ⟨⟨u₀, u₁, hu01⟩⟩
  have hex_ent : ∃ f : FuzzyBlock a i → ℝ, (∀ u, 0 < f u) ∧
      0 < entropy (fuzzyBlockMeasure π a i) f :=
    exists_pos_entropy_of_nontrivial hπi hπi_pos
  have hge_block : (100793 : ℝ) / 5299200 ≤
      lsiConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i) := by
    refine le_lsiConstant_of_exists_pos hex_ent (by norm_num) fun f hf ↦ ?_
    have hlog121 : Real.log (1 / (1 / 121 : ℝ)) ≤ 7 := by
      rw [one_div_one_div, Real.log_le_iff_le_exp (by norm_num)]
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp7 : (2 : ℝ) ^ 7 ≤ Real.exp 7 := by
        calc (2 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) hexp1 7
          _ = Real.exp ((7 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 7).symm
          _ = Real.exp 7 := by norm_num
      linarith [show (121 : ℝ) ≤ (2 : ℝ) ^ 7 by norm_num]
    have hent_le := entropy_le_const_mul_variance_sqrt hπi hπi_pos
      (pmin := 1 / 121) (by norm_num) (fun u ↦ (hπi_bounds u).1) hlog121 hf
    have hsqrt121 : Real.sqrt (1 / 121 : ℝ) = 1 / 11 := by
      have h1 : (1 / 121 : ℝ) = (1 / 11 : ℝ) ^ 2 := by norm_num
      rw [h1, Real.sqrt_sq (by norm_num)]
    rw [hsqrt121] at hent_le
    have hmax_val : max (16 : ℝ) ((8 / 7 : ℝ) * (2 / (1 / 11 : ℝ) + 1)) = 184 / 7 := by
      norm_num
    rw [hmax_val] at hent_le
    have hvar_le : variance (fuzzyBlockMeasure π a i) (fun u ↦ Real.sqrt (f u)) ≤
        (28800 / 14399 : ℝ) *
          dirichletForm (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)
            (fun u ↦ Real.sqrt (f u)) (fun u ↦ Real.sqrt (f u)) := by
      rw [variance_eq_half_sum hπi, dirichletForm_eq_half_sum hQi hrevi]
      have hmul_assoc : (28800 / 14399 : ℝ) * ((1 / 2 : ℝ) *
          ∑ u : FuzzyBlock a i, ∑ w : FuzzyBlock a i,
            fuzzyBlockMeasure π a i u * fuzzyRestrGen Q a i u w *
              (Real.sqrt (f u) - Real.sqrt (f w)) * (Real.sqrt (f u) - Real.sqrt (f w))) =
          (1 / 2 : ℝ) * ∑ u : FuzzyBlock a i, ∑ w : FuzzyBlock a i,
            ((28800 / 14399 : ℝ) * (fuzzyBlockMeasure π a i u * fuzzyRestrGen Q a i u w)) *
              (Real.sqrt (f u) - Real.sqrt (f w)) ^ 2 := by
        rw [mul_left_comm, mul_sum]
        refine congrArg ((1 / 2 : ℝ) * ·) (sum_congr rfl fun _ _ ↦ ?_)
        rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
      rw [hmul_assoc]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ ↦ sum_le_sum fun w _ ↦ ?_)
        (by norm_num)
      by_cases huw : u = w
      · subst huw; rw [sub_self, zero_pow two_ne_zero, mul_zero, mul_zero]
      · have huw1 : u.1 ≠ w.1 := fun h ↦ huw (Subtype.ext h)
        have hwt : fuzzyBlockMeasure π a i u * fuzzyRestrGen Q a i u w =
            2 * (a u.1 i * a w.1 i) * (π u.1 * Q u.1 w.1) := by
          rw [fuzzyRestrGen_apply_of_ne Q a i huw, fuzzyBlockMeasure_def, hproj]
          simp only [uniformFinTwo_apply]; ring
        have hπQ : π u.1 * Q u.1 w.1 = 1 / 28798 := by
          dsimp only [π, Q]
          rw [srwStationaryDist_mul_srwGen (gluedGraph G H) hdeg huw1,
            ite_eq_left_iff.mpr fun h ↦ absurd (hadj_all huw) h, hD_val]
        have hwt_ge : (1 : ℝ) / 28798 ≤
            fuzzyBlockMeasure π a i u * fuzzyRestrGen Q a i u w := by
          rw [hwt, hπQ]; have hp := hprod_ge huw; linarith
        have hπ_prod_le : fuzzyBlockMeasure π a i u * fuzzyBlockMeasure π a i w ≤
            (120 / 14399 : ℝ) * (120 / 14399) :=
          mul_le_mul (hπi_bounds u).2 (hπi_bounds w).2 (hπi_pos w).le (by norm_num)
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        linarith
    nlinarith
  linarith

/-- Odd test function $g(0) = 0$, $g((x, 0)) = 1$, $g((x, 1)) = -1$ ($x \ne 0$) on the glued
$K_{120}$ graph. -/
private def k120TestFunc (u : GluedVertex ({0} : Set (Fin 120))) : ℝ :=
  Quotient.liftOn u
    (fun p : Fin 120 × Fin 2 ↦ if p.1 = 0 then 0 else if p.2 = 0 then 1 else -1)
    (by
      rintro p q (rfl | ⟨h1, h2⟩)
      · rfl
      · simp only [Set.mem_singleton_iff] at h2
        simp [h2, h1 ▸ h2])

private lemma k120TestFunc_zero :
    k120TestFunc (gluedMk ({0} : Set (Fin 120)) 0 0) = 0 :=
  rfl

private lemma k120TestFunc_zero_any (j : Fin 2) :
    k120TestFunc (gluedMk ({0} : Set (Fin 120)) 0 j) = 0 := by
  change (if (0 : Fin 120) = 0 then (0 : ℝ) else if j = 0 then 1 else -1) = 0
  simp

private lemma k120TestFunc_mk {x : Fin 120} (hx : x ≠ 0) (j : Fin 2) :
    k120TestFunc (gluedMk ({0} : Set (Fin 120)) x j) = if j = 0 then 1 else -1 := by
  change (if x = 0 then (0 : ℝ) else if j = 0 then 1 else -1) = if j = 0 then 1 else -1
  simp [hx]

private lemma k120TestFunc_ge (u : GluedVertex ({0} : Set (Fin 120))) :
    -1 ≤ k120TestFunc u := by
  induction u using gluedVertex_ind with
  | mk x j =>
    by_cases hx0 : x = 0
    · subst hx0
      rw [k120TestFunc_zero_any j]; norm_num
    · rw [k120TestFunc_mk hx0 j]; split_ifs <;> norm_num

private lemma k120TestFunc_swap (u : GluedVertex ({0} : Set (Fin 120))) :
    k120TestFunc (swapGluedCopy ({0} : Set (Fin 120)) u) = -k120TestFunc u := by
  induction u using gluedVertex_ind with
  | mk x j =>
    rw [swapGluedCopy_mk]
    by_cases hx0 : x = 0
    · subst hx0
      rw [k120TestFunc_zero_any (1 - j), k120TestFunc_zero_any j]; ring
    · rw [k120TestFunc_mk hx0 (1 - j), k120TestFunc_mk hx0 j]
      fin_cases j <;> dsimp only <;> norm_num

private lemma k120TestFunc_var
    [DecidableRel (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).Adj] :
    variance (srwStationaryDist (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))))
      k120TestFunc = 28560 / 28798 := by
  let G : SimpleGraph (Fin 120) := ⊤
  let H : Set (Fin 120) := {0}
  let π := srwStationaryDist (gluedGraph G H)
  have hG : G.Connected := SimpleGraph.connected_top
  have hH := k120_isIndepVertexSet
  have hconn := gluedGraph_connected hG H
  have hdeg : ∀ u : GluedVertex H, 0 < (gluedGraph G H).degree u :=
    connected_nontrivial_degree_pos hconn
  have hD : 0 < ∑ u : GluedVertex H, ((gluedGraph G H).degree u : ℝ) :=
    sum_pos (fun u _ ↦ Nat.cast_pos.mpr (hdeg u)) univ_nonempty
  have hπ := isProbDist_srwStationaryDist (gluedGraph G H) hD
  obtain ⟨hD_val, hdeg_zero, _⟩ := k120_glued_total_degree
  have hπ_zero : π (gluedMk H 0 0) = 238 / 28798 := by
    dsimp only [π]; rw [srwStationaryDist_def, hdeg_zero, hD_val]
  have hexp_zero : expectation π k120TestFunc = 0 := by
    have hsym : expectation π k120TestFunc = -expectation π k120TestFunc := by
      simp only [expectation_def]
      conv_lhs => rw [← Equiv.sum_comp (swapGluedCopy H)]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      dsimp only [π]
      rw [srwStationaryDist_swapGluedCopy G hH, k120TestFunc_swap]; ring
    linarith
  have hg_sq : ∀ u : GluedVertex H,
      k120TestFunc u ^ 2 = if u = gluedMk H 0 0 then 0 else 1 := by
    intro u
    induction u using gluedVertex_ind with
    | mk x j =>
      by_cases hx0 : x = 0
      · subst hx0
        have hu0 : gluedMk H 0 j = gluedMk H 0 0 := by
          fin_cases j <;> dsimp only
          · rfl
          · exact (gluedMk_zero_eq_one (Set.mem_singleton 0)).symm
        rw [hu0, k120TestFunc_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; norm_num
      · have hne0 : gluedMk H x j ≠ gluedMk H 0 0 := fun h ↦ hx0 (congrArg (gluedBase H) h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
        change k120TestFunc (gluedMk ({0} : Set (Fin 120)) x j) ^ 2 = 1
        rw [k120TestFunc_mk hx0 j]; split_ifs <;> norm_num
  rw [variance_def, hexp_zero, expectation_def]
  simp only [hg_sq, mul_ite, mul_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero]
  have hterm : ∀ u : GluedVertex H,
      (if u = gluedMk H 0 0 then (0 : ℝ) else π u) =
        π u - if u = gluedMk H 0 0 then π u else 0 := by
    intro u
    by_cases hu0 : u = gluedMk H 0 0
    · subst hu0; simp
    · simp [hu0]
  have hsum_eq : ∑ u : GluedVertex H, (if u = gluedMk H 0 0 then (0 : ℝ) else π u) =
      ∑ u : GluedVertex H, (π u - if u = gluedMk H 0 0 then π u else 0) :=
    sum_congr rfl fun u _ ↦ hterm u
  rw [hsum_eq, sum_sub_distrib, sum_ite_eq']
  simp only [mem_univ, ↓reduceIte, hπ_zero]
  dsimp only [π]
  rw [hπ.sum_eq_one]
  norm_num

private lemma k120_card_gluedVertex :
    Fintype.card (GluedVertex ({0} : Set (Fin 120))) = 239 := by
  let H : Set (Fin 120) := {0}
  have hcard_not : (univ.filter (fun x : Fin 120 ↦ x ∉ H)).card = 119 := by
    have hsub : univ.filter (fun x : Fin 120 ↦ x ∉ H) = univ.erase 0 := by
      ext x
      dsimp only [H]
      simp only [mem_filter, mem_univ, true_and, and_true, mem_erase, ne_eq,
        Set.mem_singleton_iff]
    rw [hsub, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin]
  let sH : Finset (GluedVertex H) := {gluedMk H 0 0}
  let s0 : Finset (GluedVertex H) :=
    (univ.filter (fun x : Fin 120 ↦ x ∉ H)).image (fun x ↦ gluedMk H x 0)
  let s1 : Finset (GluedVertex H) :=
    (univ.filter (fun x : Fin 120 ↦ x ∉ H)).image (fun x ↦ gluedMk H x 1)
  have huniv : (univ : Finset (GluedVertex H)) = sH ∪ (s0 ∪ s1) := by
    ext u
    simp only [mem_univ, true_iff, mem_union, mem_singleton, mem_image, mem_filter,
      true_and, sH, s0, s1]
    obtain ⟨x, k, rfl⟩ := exists_gluedMk u
    by_cases hx0 : x = 0
    · subst hx0
      refine Or.inl ?_
      fin_cases k
      · rfl
      · exact (gluedMk_zero_eq_one (Set.mem_singleton 0)).symm
    · have hxH : x ∉ H := Set.notMem_singleton_iff.mpr hx0
      fin_cases k
      · exact Or.inr (Or.inl ⟨x, hxH, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, hxH, rfl⟩)
  have hdisj01 : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]; intro u hu0 hu1
    simp only [mem_image, mem_filter, mem_univ, true_and, s0, s1] at hu0 hu1
    obtain ⟨x, hxH, rfl⟩ := hu0; obtain ⟨y, _, heq⟩ := hu1
    exact absurd ((gluedMk_inj_of_not_mem hxH).mp heq.symm).2 (by decide)
  have hdisjH : Disjoint sH (s0 ∪ s1) := by
    rw [Finset.disjoint_left]; intro u huH hu01
    simp only [mem_singleton, mem_union, mem_image, mem_filter, mem_univ, true_and,
      sH, s0, s1] at huH hu01
    subst huH
    rcases hu01 with ⟨y, hyH, heq⟩ | ⟨y, hyH, heq⟩
    · exact hyH (by
        have hy0 : y = 0 := congrArg (gluedBase H) heq
        subst hy0; exact Set.mem_singleton 0)
    · exact hyH (by
        have hy0 : y = 0 := congrArg (gluedBase H) heq
        subst hy0; exact Set.mem_singleton 0)
  have hinj0 : Set.InjOn (fun x : Fin 120 ↦ gluedMk H x 0)
      (univ.filter (fun x : Fin 120 ↦ x ∉ H)) :=
    fun _ _ _ _ h ↦ congrArg (gluedBase H) h
  have hinj1 : Set.InjOn (fun x : Fin 120 ↦ gluedMk H x 1)
      (univ.filter (fun x : Fin 120 ↦ x ∉ H)) :=
    fun _ _ _ _ h ↦ congrArg (gluedBase H) h
  rw [← card_univ, huniv, card_union_of_disjoint hdisjH, card_union_of_disjoint hdisj01]
  simp only [sH, s0, s1, card_singleton, card_image_of_injOn hinj0,
    card_image_of_injOn hinj1, hcard_not]

private lemma k120TestFunc_dir
    [DecidableRel (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).Adj] :
    dirichletForm (srwGen (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))))
      (srwStationaryDist (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))))
      k120TestFunc k120TestFunc = 714 / 28798 := by
  have hG : (⊤ : SimpleGraph (Fin 120)).Connected := SimpleGraph.connected_top
  have hconn := gluedGraph_connected hG ({0} : Set (Fin 120))
  have hdeg : ∀ u : GluedVertex ({0} : Set (Fin 120)),
      0 < (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).degree u :=
    connected_nontrivial_degree_pos hconn
  have hQ :=
    isMarkovGenerator_srwGen (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))) hdeg
  have hrev :=
    isReversibleMeasure_srwGen (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))) hdeg
  obtain ⟨hD_val, _, _⟩ := k120_glued_total_degree
  rw [dirichletForm_eq_half_sum hQ hrev]
  have hrow : ∀ u : GluedVertex ({0} : Set (Fin 120)),
      ∑ w : GluedVertex ({0} : Set (Fin 120)),
        srwStationaryDist (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))) u *
          srwGen (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))) u w *
          (k120TestFunc u - k120TestFunc w) * (k120TestFunc u - k120TestFunc w) =
        if u = gluedMk ({0} : Set (Fin 120)) 0 0 then 238 / 28798 else 5 / 28798 := by
    intro u
    have hrow_adj : ∑ w : GluedVertex ({0} : Set (Fin 120)),
        srwStationaryDist (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))) u *
          srwGen (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))) u w *
          (k120TestFunc u - k120TestFunc w) * (k120TestFunc u - k120TestFunc w) =
        (1 / 28798 : ℝ) *
          ∑ w : GluedVertex ({0} : Set (Fin 120)),
            if (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).Adj u w then
              (k120TestFunc u - k120TestFunc w) ^ 2
            else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun w _ ↦ ?_
      by_cases huw : u = w
      · subst huw
        have hnot : ¬(gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).Adj u u :=
          (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).loopless.irrefl u
        simp
      · have hmul := srwStationaryDist_mul_srwGen
          (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))) hdeg huw
        split_ifs at hmul with hadj
        · simp only [hadj, ↓reduceIte]
          rw [hmul, hD_val]; ring
        · simp [hadj, hmul]
    rw [hrow_adj]
    induction u using gluedVertex_ind with
    | mk x j =>
      by_cases hx0 : x = 0
      · subst hx0
        have h0 : (0 : Fin 120) ∈ ({0} : Set (Fin 120)) := Set.mem_singleton 0
        have hu0 : gluedMk ({0} : Set (Fin 120)) 0 j = gluedMk ({0} : Set (Fin 120)) 0 0 := by
          fin_cases j <;> dsimp only
          · rfl
          · exact (gluedMk_zero_eq_one h0).symm
        rw [hu0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hterm0 : ∀ w : GluedVertex ({0} : Set (Fin 120)),
            (if (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).Adj
                (gluedMk ({0} : Set (Fin 120)) 0 0) w then
              (k120TestFunc (gluedMk ({0} : Set (Fin 120)) 0 0) - k120TestFunc w) ^ 2
            else 0) =
            (1 : ℝ) - if w = gluedMk ({0} : Set (Fin 120)) 0 0 then 1 else 0 := by
          intro w
          by_cases hw0_eq : w = gluedMk ({0} : Set (Fin 120)) 0 0
          · subst hw0_eq
            have hnot :
                ¬(gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).Adj
                  (gluedMk ({0} : Set (Fin 120)) 0 0) (gluedMk ({0} : Set (Fin 120)) 0 0) :=
              (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).loopless.irrefl _
            simp
          · obtain ⟨y, m, rfl⟩ := exists_gluedMk w
            have hy0 : y ≠ 0 := fun hy ↦ by
              subst hy; apply hw0_eq
              fin_cases m <;> dsimp only
              · rfl
              · exact (gluedMk_zero_eq_one h0).symm
            have hadj :
                (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).Adj
                  (gluedMk ({0} : Set (Fin 120)) 0 0) (gluedMk ({0} : Set (Fin 120)) y m) :=
              (gluedGraph_adj_mk_iff (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120)) 0 y 0 m).mpr
                (Or.inl ⟨hy0.symm, Or.inr (Or.inl h0)⟩)
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hw0_eq, sub_zero, k120TestFunc_zero]
            change (0 - k120TestFunc (gluedMk ({0} : Set (Fin 120)) y m)) ^ 2 = 1
            rw [k120TestFunc_mk hy0 m]; split_ifs <;> norm_num
        simp_rw [hterm0]
        rw [sum_sub_distrib, sum_ite_eq']
        simp only [mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul, mul_one,
          k120_card_gluedVertex]
        norm_num
      · have hne0 : gluedMk ({0} : Set (Fin 120)) x j ≠ gluedMk ({0} : Set (Fin 120)) 0 0 :=
          fun h ↦ hx0 (congrArg (gluedBase ({0} : Set (Fin 120))) h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
        have hxH : x ∉ ({0} : Set (Fin 120)) := Set.notMem_singleton_iff.mpr hx0
        let w_zero : GluedVertex ({0} : Set (Fin 120)) := gluedMk ({0} : Set (Fin 120)) 0 0
        let w_twin : GluedVertex ({0} : Set (Fin 120)) := gluedMk ({0} : Set (Fin 120)) x (1 - j)
        have hw_zero_adj :
            (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).Adj
              (gluedMk ({0} : Set (Fin 120)) x j) w_zero :=
          (gluedGraph_adj_mk_iff (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120)) x 0 j 0).mpr
            (Or.inl ⟨hx0, Or.inr (Or.inr (Set.mem_singleton 0))⟩)
        have hw_twin_adj :
            (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).Adj
              (gluedMk ({0} : Set (Fin 120)) x j) w_twin := by
          refine
            (gluedGraph_adj_diff_copy (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120)) ?_).mpr
              (Or.inr ⟨rfl, hxH⟩)
          fin_cases j <;> decide
        have hw_ne : w_zero ≠ w_twin :=
          fun h ↦ hx0 (congrArg (gluedBase ({0} : Set (Fin 120))) h).symm
        have hd0 :
            (k120TestFunc (gluedMk ({0} : Set (Fin 120)) x j) - k120TestFunc w_zero) ^ 2 = 1 := by
          dsimp only [w_zero]; rw [k120TestFunc_zero, k120TestFunc_mk hx0 j]
          split_ifs <;> norm_num
        have hd1 :
            (k120TestFunc (gluedMk ({0} : Set (Fin 120)) x j) - k120TestFunc w_twin) ^ 2 = 4 := by
          dsimp only [w_twin]; rw [k120TestFunc_mk hx0 j, k120TestFunc_mk hx0 (1 - j)]
          fin_cases j <;> dsimp only <;> norm_num
        have hterm_x : ∀ w : GluedVertex ({0} : Set (Fin 120)),
            (if (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).Adj
                (gluedMk ({0} : Set (Fin 120)) x j) w then
              (k120TestFunc (gluedMk ({0} : Set (Fin 120)) x j) - k120TestFunc w) ^ 2
            else 0) =
            (if w = w_zero then (1 : ℝ) else 0) + (if w = w_twin then (4 : ℝ) else 0) := by
          intro w
          by_cases hw0 : w = w_zero
          · subst hw0
            simp [hw_zero_adj, hw_ne, hd0]
          · by_cases hwt : w = w_twin
            · subst hwt
              simp [hw_twin_adj, Ne.symm hw_ne, hd1]
            · simp only [hw0, hwt, ↓reduceIte, add_zero]
              split_ifs with hadj
              · obtain ⟨y, m, rfl⟩ := exists_gluedMk w
                have hy0 : y ≠ 0 := fun hy ↦ by
                  subst hy; apply hw0
                  fin_cases m <;> dsimp only
                  · rfl
                  · exact (gluedMk_zero_eq_one (Set.mem_singleton 0)).symm
                rcases
                  (gluedGraph_adj_mk_iff (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120)) x y j
                    m).mp hadj with ⟨_, hcond⟩ | ⟨rfl, _, hjm⟩
                · have hmj : m = j := by
                    rcases hcond with rfl | hxH' | hyH'
                    · rfl
                    · exact absurd hxH' hxH
                    · exact absurd hyH' (Set.notMem_singleton_iff.mpr hy0)
                  subst hmj
                  change (k120TestFunc (gluedMk ({0} : Set (Fin 120)) x m) -
                    k120TestFunc (gluedMk ({0} : Set (Fin 120)) y m)) ^ 2 = 0
                  rw [k120TestFunc_mk hx0 m, k120TestFunc_mk hy0 m]; split_ifs <;> norm_num
                · have hm1j : m = 1 - j := fin2_eq_one_sub_of_ne hjm
                  have heq_twin : gluedMk ({0} : Set (Fin 120)) x m = w_twin := by
                    change
                      gluedMk ({0} : Set (Fin 120)) x m = gluedMk ({0} : Set (Fin 120)) x (1 - j)
                    rw [hm1j]
                  exact absurd heq_twin hwt
              · rfl
        simp_rw [hterm_x]
        rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
        simp only [mem_univ, ↓reduceIte]
        norm_num
  have hsplit : ∀ u : GluedVertex ({0} : Set (Fin 120)),
      (if u = gluedMk ({0} : Set (Fin 120)) 0 0 then (238 / 28798 : ℝ) else 5 / 28798) =
        (if u = gluedMk ({0} : Set (Fin 120)) 0 0 then 233 / 28798 else 0) + 5 / 28798 := by
    intro u; split_ifs <;> norm_num
  simp_rw [hrow]
  simp_rw [hsplit]
  rw [sum_add_distrib, sum_ite_eq']
  simp only [mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
  rw [k120_card_gluedVertex]; norm_num

private lemma k120_glued_walk_lsi_lt
    [DecidableRel (gluedGraph (⊤ : SimpleGraph (Fin 120)) ({0} : Set (Fin 120))).Adj] :
    let G : SimpleGraph (Fin 120) := ⊤
    let H : Set (Fin 120) := {0}
    let Q := srwGen (gluedGraph G H)
    let π := srwStationaryDist (gluedGraph G H)
    lsiConstant Q π < 2 / 120 := by
  let G : SimpleGraph (Fin 120) := ⊤
  let H : Set (Fin 120) := {0}
  let Q := srwGen (gluedGraph G H)
  let π := srwStationaryDist (gluedGraph G H)
  have hG : G.Connected := SimpleGraph.connected_top
  have hconn := gluedGraph_connected hG H
  have hdeg : ∀ u : GluedVertex H, 0 < (gluedGraph G H).degree u :=
    connected_nontrivial_degree_pos hconn
  have hπ_pos : ∀ u, 0 < π u := srwStationaryDist_pos (gluedGraph G H) hdeg
  have hD : 0 < ∑ u : GluedVertex H, ((gluedGraph G H).degree u : ℝ) :=
    sum_pos (fun u _ ↦ Nat.cast_pos.mpr (hdeg u)) univ_nonempty
  have hπ := isProbDist_srwStationaryDist (gluedGraph G H) hD
  have hQ := isMarkovGenerator_srwGen (gluedGraph G H) hdeg
  have hrev := isReversibleMeasure_srwGen (gluedGraph G H) hdeg
  let g' : GluedVertex H → ℝ := fun u ↦ k120TestFunc u + 2
  have hg'_pos : ∀ u : GluedVertex H, 0 < g' u := fun u ↦ by
    dsimp only [g']; linarith [k120TestFunc_ge u]
  have hP_le : poincareConstant Q π ≤ 1 / 40 := by
    have h1 := poincareConstant_mul_variance_le hQ hrev hπ.nonneg hg'_pos
    rw [variance_add_const hπ k120TestFunc 2, dirichletForm_add_const hQ hrev k120TestFunc 2,
      k120TestFunc_var, k120TestFunc_dir] at h1
    linarith
  have hL_le : lsiConstant Q π ≤ 1 / 80 := by
    have hex_ent : ∃ f : GluedVertex H → ℝ, (∀ u, 0 < f u) ∧ 0 < entropy π f :=
      exists_pos_entropy_of_nontrivial hπ hπ_pos
    have hex_var : ∃ f : GluedVertex H → ℝ, (∀ u, 0 < f u) ∧ 0 < variance π f :=
      ⟨g', hg'_pos, by rw [variance_add_const hπ k120TestFunc 2, k120TestFunc_var]; norm_num⟩
    have h1 := four_mul_lsiConstant_le_mlsiConstant hQ hrev hπ.nonneg hex_ent
    have h2 := mlsiConstant_le_two_mul_poincareConstant hQ hrev hπ hex_var
    linarith
  linarith

/-- Counterexample to the factor-of-$2$ log-Sobolev claim in Example 2.1 (`main.tex`,
lines 257–261): for the complete graph $G = K_{120}$ (`⊤ : SimpleGraph (Fin 120)`) with glued
subset $H = \{0\}$, we have $\max_{v \in V \setminus H} d_G(v) + 1 = 120$, both block
log-Sobolev constants satisfy $\rho(Q_i) > 2 / 120$, and yet the glued walk satisfies
$\rho(Q) \le 1 / 80 < 2 / 120$. -/
theorem erratum_lsi_factor_two_counterexample :
    let G : SimpleGraph (Fin 120) := ⊤
    let H : Set (Fin 120) := {0}
    let Q := srwGen (gluedGraph G H)
    let π := srwStationaryDist (gluedGraph G H)
    let a := gluedFuzzyPart H
    (∀ i : Fin 2, 2 / 120 < lsiConstant (fuzzyRestrGen Q a i) (fuzzyBlockMeasure π a i)) ∧
    lsiConstant Q π < 2 / 120 :=
  ⟨k120_glued_block_lsi_gt, k120_glued_walk_lsi_lt⟩

end K120Counterexample

end Papers.arxiv_2410_17301
