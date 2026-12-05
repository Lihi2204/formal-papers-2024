module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Goh, "The Overlap Gap Property limits
   limit swapping in the QAOA", arXiv:2404.06087, https://arxiv.org/abs/2404.06087, DOI:
   https://doi.org/10.2478/qic-2025-0018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BoundedDifferences
public import CslibFrontier.Probability.Chernoff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2404_06087.Defs

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 4.1: High-Probability Edge-Removal Bound for Erdős–Rényi Hypergraphs

Formalization of Lemma 4.1 (`main.tex`, Section 4.1, lines
377–420): trimming high-degree vertices above `λ' = ⌈λ + √λ log λ⌉` in a `q`-uniform
Erdős–Rényi hypergraph `G^q_{ER}(n, m)` with average degree `λ` removes at most
`n · O_λ(1 / λ^{c log λ})` edges with high probability as `n → ∞`.

We prove this unconditionally under standard Lean axioms using the multiplicative Chernoff bound
(`Cslib.Probability.PMF.pi_sum_ge_one_add_mul`) and McDiarmid's bounded-differences inequality
(`Cslib.Probability.HasBoundedDifferences.pi_ge_mean_add`), with explicit constants `c = 1 / 6`
and `C = 15`. We also prove the local-trimming bound (deleting all edges incident to vertices of
degree `> λ'`) and the Bernoulli Erdős–Rényi `G^q_{ER}(n, p)` counterpart.

## Main definitions

- `excessThreshold`: degree cap `λ' = ⌈λ + √λ log λ⌉` (`main.tex:377`).
- `totalExcess`: upper bound `∑_v max(d_v - λ', 0)` on the number of edges removed (`main.tex:415`).
- `localTrimRemoved`: number of edges incident to at least one vertex of degree `> λ'`.

## Main results

- `expect_excessDeg_le`: per-vertex excess degree expectation `≤ 14 · λ^{-(log λ)/6}`.
- `expect_totalExcess_le`: expected total excess `≤ 14 · n · λ^{-(log λ)/6}`.
- `hasBoundedDifferences_totalExcess`: changing one hyperedge changes `totalExcess` by at most `q`.
- `lemma_4_3_edges_removed_whp`: Lemma 4.3 (`main.tex:385-387`) — with probability converging to
  `1` as `n → ∞`, `totalExcess λ' G ≤ 15 · n · λ^{-(log λ)/6}`.
- `expect_er_excessIncident_le`: Bernoulli `G^q_{ER}(n, p)` local-trimming expectation bound.
-/

public section

namespace Papers.arxiv_2404_06087

open Finset Filter TauCeti Cslib.Probability Cslib.Probability.PMF
open scoped Topology NNReal ENNReal

/-! ### Degree threshold and excess edge counts -/

/-- The trimming degree threshold `λ' = ⌈λ + √λ log λ⌉` (`main.tex:377`). -/
noncomputable def excessThreshold (lam : ℝ) : ℕ :=
  Nat.ceil (lam + Real.sqrt lam * Real.log lam)

/-- The trimming threshold `excessThreshold lam` is at least `lam + √lam * log lam`. -/
theorem le_excessThreshold (lam : ℝ) :
    lam + Real.sqrt lam * Real.log lam ≤ (excessThreshold lam : ℝ) :=
  Nat.le_ceil _

/-- Total excess vertex degree `∑_v max(d_v - λ', 0)` in an `m`-edge multi-hypergraph
(`main.tex:415`), which upper-bounds the number of edges removed to enforce `∀ v, d_v ≤ λ'`. -/
def totalExcess {n q m : ℕ} (lam' : ℕ) (G : MultiUniformHypergraph n q m) : ℕ :=
  ∑ v : Fin n, (multiVertexDegree G v - lam')

/-- Number of edges incident to at least one vertex of degree `> λ'` (1-local trimming). -/
def localTrimRemoved {n q m : ℕ} (lam' : ℕ) (G : MultiUniformHypergraph n q m) : ℕ :=
  (Finset.univ.filter (fun i : Fin m ↦ ∃ v ∈ (G i).1, lam' < multiVertexDegree G v)).card

/-- `localTrimRemoved` is bounded above by the sum of degrees of vertices exceeding `λ'`. -/
theorem localTrimRemoved_le_sum_excess_deg {n q m : ℕ} (lam' : ℕ)
    (G : MultiUniformHypergraph n q m) :
    localTrimRemoved lam' G ≤
      ∑ v : Fin n, if lam' < multiVertexDegree G v then multiVertexDegree G v else 0 := by
  classical
  calc localTrimRemoved lam' G
      = ∑ i : Fin m, if ∃ v ∈ (G i).1, lam' < multiVertexDegree G v then 1 else 0 := by
        rw [localTrimRemoved, Finset.card_filter]
    _ ≤ ∑ i : Fin m, ∑ v : Fin n,
          if v ∈ (G i).1 ∧ lam' < multiVertexDegree G v then 1 else 0 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with h
        · obtain ⟨v, hv, hdeg⟩ := h
          have h1 : (if v ∈ (G i).1 ∧ lam' < multiVertexDegree G v then 1 else 0) = 1 := by
            simp [hv, hdeg]
          calc 1 = (if v ∈ (G i).1 ∧ lam' < multiVertexDegree G v then 1 else 0) := h1.symm
            _ ≤ ∑ w : Fin n, if w ∈ (G i).1 ∧ lam' < multiVertexDegree G w then 1 else 0 :=
                Finset.single_le_sum
                  (f := fun w : Fin n ↦ if w ∈ (G i).1 ∧ lam' < multiVertexDegree G w then 1 else 0)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
        · exact Nat.zero_le _
    _ = ∑ v : Fin n, ∑ i : Fin m,
          if v ∈ (G i).1 ∧ lam' < multiVertexDegree G v then 1 else 0 := Finset.sum_comm
    _ = ∑ v : Fin n, if lam' < multiVertexDegree G v then multiVertexDegree G v else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hdeg : lam' < multiVertexDegree G v
        · simp only [hdeg, and_true, ↓reduceIte]
          rw [multiVertexDegree_eq_card_filter, Finset.card_filter]
        · simp [hdeg]

/-! ### Elementary analytic inequalities for Chernoff tail sums -/

/-- For every `x > 0`, `log x < √x`. -/
theorem log_lt_sqrt {x : ℝ} (hx : 0 < x) : Real.log x < Real.sqrt x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x / 2) ≤ Real.sqrt x / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog2 : Real.log 2 < 1 := by
    have hlt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) hlt
      _ = 1 := Real.log_exp 1
  have hsplit : Real.log x = 2 * Real.log (Real.sqrt x / 2) + 2 * Real.log 2 := by
    have hpow : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx.le).symm
    have hdiv : Real.sqrt x = (Real.sqrt x / 2) * 2 := by ring
    conv_lhs => rw [hpow, Real.log_pow, hdiv, Real.log_mul (by positivity) (by norm_num)]
    push_cast
    ring
  linarith

/-- For every `x ≥ 1`, `(log x)^2 ≤ x`. -/
theorem sq_log_le_self {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ x := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlt : Real.log x ≤ Real.sqrt x := (log_lt_sqrt (by linarith)).le
  calc Real.log x ^ 2 ≤ (Real.sqrt x) ^ 2 := by nlinarith
    _ = x := Real.sq_sqrt (by linarith)

/-- For every `x ≥ 1`, `x * exp (-(log x)^2 / 3) ≤ 5 * x ^ (-(log x) / 6)`. -/
theorem mul_exp_neg_sq_log_div_three_le {x : ℝ} (hx : 1 ≤ x) :
    x * Real.exp (-(Real.log x ^ 2 / 3)) ≤ 5 * x ^ (-(Real.log x / 6)) := by
  have hxpos : 0 < x := by linarith
  have hpow : x ^ (-(Real.log x / 6)) = Real.exp (-(Real.log x ^ 2 / 6)) := by
    rw [Real.rpow_def_of_pos hxpos]
    congr 1
    ring
  rw [hpow]
  have h1 : x * Real.exp (-(Real.log x ^ 2 / 3)) =
      Real.exp (Real.log x - Real.log x ^ 2 / 3) := by
    rw [show x * Real.exp (-(Real.log x ^ 2 / 3)) =
        Real.exp (Real.log x) * Real.exp (-(Real.log x ^ 2 / 3)) by rw [Real.exp_log hxpos],
      ← Real.exp_add, sub_eq_add_neg]
  have h2 : Real.log x - Real.log x ^ 2 / 3 ≤ 3 / 2 - Real.log x ^ 2 / 6 := by
    nlinarith [sq_nonneg (Real.log x - 3)]
  have hexp32 : Real.exp (3 / 2 : ℝ) ≤ 5 := by
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; norm_num
    have h25 : Real.exp 1 ^ 3 < 25 := by
      calc Real.exp 1 ^ 3 < (2.72 : ℝ) ^ 3 :=
            pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        _ < 25 := by norm_num
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  calc x * Real.exp (-(Real.log x ^ 2 / 3))
      = Real.exp (Real.log x - Real.log x ^ 2 / 3) := h1
    _ ≤ Real.exp (3 / 2 - Real.log x ^ 2 / 6) := Real.exp_le_exp.mpr h2
    _ = Real.exp (3 / 2) * Real.exp (-(Real.log x ^ 2 / 6)) := by
        rw [← Real.exp_add]; congr 1
    _ ≤ 5 * Real.exp (-(Real.log x ^ 2 / 6)) :=
        mul_le_mul_of_nonneg_right hexp32 (Real.exp_pos _).le

/-- Geometric tail sum bound: `∑_{j=0}^{m-1} exp (-(λ + j) / 3) ≤ 4 * exp (-λ / 3)`. -/
private lemma sum_exp_neg_div_three_le (lam : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, Real.exp (-((lam + (j : ℝ)) / 3)) ≤ 4 * Real.exp (-(lam / 3)) := by
  have hfact : ∀ j : ℕ,
      Real.exp (-((lam + (j : ℝ)) / 3)) =
        Real.exp (-(lam / 3)) * (Real.exp (-(1 / 3 : ℝ))) ^ j := by
    intro j
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  simp_rw [hfact]
  rw [← Finset.mul_sum]
  have hr_pos : 0 ≤ Real.exp (-(1 / 3 : ℝ)) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-(1 / 3 : ℝ)) ≤ 3 / 4 := by
    have h43 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3 : ℝ) := by
      have h := Real.add_one_le_exp (1 / 3 : ℝ)
      linarith
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hgeom : ∑ j ∈ Finset.range m, (Real.exp (-(1 / 3 : ℝ))) ^ j ≤ 4 := by
    have hle : ∑ j ∈ Finset.range m, (Real.exp (-(1 / 3 : ℝ))) ^ j ≤
        ∑ j ∈ Finset.range m, (3 / 4 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hr_pos hr_lt j
    have hsum : ∑ j ∈ Finset.range m, (3 / 4 : ℝ) ^ j = 4 * (1 - (3 / 4 : ℝ) ^ m) := by
      rw [geom_sum_eq (by norm_num)]
      ring
    have hpow0 : 0 ≤ (3 / 4 : ℝ) ^ m := by positivity
    linarith
  calc Real.exp (-(lam / 3)) * ∑ j ∈ Finset.range m, (Real.exp (-(1 / 3 : ℝ))) ^ j
      ≤ Real.exp (-(lam / 3)) * 4 :=
        mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
    _ = 4 * Real.exp (-(lam / 3)) := mul_comm _ _

/-! ### Per-vertex degree mean, tail bounds, and excess expectation -/

/-- Exact inclusion probability `P(v ∈ e) = q / n` for a uniformly random `q`-edge `e` on
`Fin n`. -/
theorem prob_mem_uniform_qEdge {n q : ℕ} (hn : 0 < n) [Nonempty (QEdge n q)] (v : Fin n) :
    ∑ e : QEdge n q,
      ((uniformOfFintype (QEdge n q) e).toReal * if v ∈ e.1 then (1 : ℝ) else 0) =
      (q : ℝ) / (n : ℝ) := by
  have hsym : ∀ u w : Fin n,
      (Finset.univ.filter (fun e : QEdge n q ↦ u ∈ e.1)).card =
        (Finset.univ.filter (fun e : QEdge n q ↦ w ∈ e.1)).card := by
    intro u w
    let σ := Equiv.swap u w
    refine Finset.card_bij
      (fun e _ ↦ ⟨e.1.map σ.toEmbedding, by rw [Finset.card_map]; exact e.2⟩)
      (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_) (fun e he ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rw [Finset.mem_map]
      exact ⟨u, he, by simp [σ]⟩
    · apply Subtype.ext
      have h1 := congrArg Subtype.val h
      exact Finset.map_injective σ.toEmbedding h1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨⟨e.1.map σ.toEmbedding, by rw [Finset.card_map]; exact e.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨w, he, by simp [σ]⟩
      · apply Subtype.ext
        ext x
        simp [σ]
  have hdouble :
      n * (Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1)).card =
        q * Fintype.card (QEdge n q) := by
    calc n * (Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1)).card
        = ∑ u : Fin n, (Finset.univ.filter (fun e : QEdge n q ↦ u ∈ e.1)).card := by
          simp_rw [hsym _ v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = ∑ u : Fin n, ∑ e : QEdge n q, if u ∈ e.1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ by rw [Finset.card_filter]
      _ = ∑ e : QEdge n q, ∑ u : Fin n, if u ∈ e.1 then 1 else 0 := Finset.sum_comm
      _ = ∑ e : QEdge n q, e.1.card := by
          refine Finset.sum_congr rfl fun e _ ↦ by
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ _e : QEdge n q, q := Finset.sum_congr rfl fun e _ ↦ e.2
      _ = q * Fintype.card (QEdge n q) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hcard_pos : (0 : ℝ) < Fintype.card (QEdge n q) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum :
      ∑ e : QEdge n q,
        ((uniformOfFintype (QEdge n q) e).toReal * if v ∈ e.1 then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1)).card : ℝ) /
        (Fintype.card (QEdge n q) : ℝ) := by
    have hunif : ∀ e : QEdge n q,
        (uniformOfFintype (QEdge n q) e).toReal = (Fintype.card (QEdge n q) : ℝ)⁻¹ := by
      intro e
      rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hunif, ← Finset.mul_sum]
    rw [div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  rw [hsum]
  have hdR : (n : ℝ) * ((Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1)).card : ℝ) =
      (q : ℝ) * (Fintype.card (QEdge n q) : ℝ) := by exact_mod_cast hdouble
  field_simp
  linarith

/-- Tail-sum formula for `max(d - lam', 0)` on a finite `PMF`:
`E[(d - lam')_+] = ∑_{k = lam' + 1}^{m} P(d ≥ k)`. -/
private lemma expect_sub_eq_sum_tail {α : Type*} [Fintype α] (μ : PMF α) (d : α → ℕ)
    (lam' m : ℕ) (hbound : ∀ x, d x ≤ m) :
    ∑ x : α, (μ x).toReal * ((d x - lam' : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc (lam' + 1) m, (μ.toOuterMeasure {x | k ≤ d x}).toReal := by
  classical
  have hpt : ∀ x : α,
      ((d x - lam' : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc (lam' + 1) m, if k ≤ d x then (1 : ℝ) else 0 := by
    intro x
    have hcard :
        (Finset.Icc (lam' + 1) m).filter (fun k ↦ k ≤ d x) = Finset.Icc (lam' + 1) (d x) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hx := hbound x
      omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.card_Icc]
    have heq : d x + 1 - (lam' + 1) = d x - lam' := by omega
    rw [heq]
  simp_rw [hpt, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [toOuterMeasure_toReal_eq_sum_ite]
  rfl

/-- Per-vertex Chernoff upper tail bound for `multiVertexDegree G v` under `erdosRenyiMultiPMF`. -/
theorem multiVertexDegree_tail_le {n q m : ℕ} (hn : 0 < n) [Nonempty (QEdge n q)]
    {lam : ℝ} (hlam : 1 ≤ lam) (hm : (m : ℝ) * (q : ℝ) / (n : ℝ) ≤ lam)
    (v : Fin n) {k : ℕ} (hk : lam ≤ (k : ℝ)) :
    ((erdosRenyiMultiPMF n q m).toOuterMeasure {G | k ≤ multiVertexDegree G v}).toReal ≤
      Real.exp (-(((k : ℝ) - lam) ^ 2 / (2 * lam + ((k : ℝ) - lam)))) := by
  classical
  let score : Fin m → QEdge n q → ℝ := fun _ e ↦ if v ∈ e.1 then 1 else 0
  have hscore : ∀ i a, a ∈ (uniformOfFintype (QEdge n q)).support → score i a ∈ Set.Icc 0 1 := by
    intro _ a _
    simp only [score, Set.mem_Icc]
    split_ifs <;> norm_num
  have hmean : ∑ i : Fin m, ∑ a : QEdge n q,
      (uniformOfFintype (QEdge n q) a).toReal * score i a ≤ lam := by
    have h1 : ∀ i : Fin m, ∑ a : QEdge n q,
        (uniformOfFintype (QEdge n q) a).toReal * score i a = (q : ℝ) / (n : ℝ) :=
      fun _ ↦ prob_mem_uniform_qEdge hn v
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (m : ℝ) * ((q : ℝ) / (n : ℝ)) = (m : ℝ) * (q : ℝ) / (n : ℝ) := by ring
      _ ≤ lam := hm
  let δ : ℝ := ((k : ℝ) - lam) / lam
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hk) (by linarith)
  have hlam_pos : 0 < lam := by linarith
  have hset : {G : MultiUniformHypergraph n q m | k ≤ multiVertexDegree G v} =
      {G : MultiUniformHypergraph n q m | (1 + δ) * lam ≤ ∑ i : Fin m, score i (G i)} := by
    ext G
    simp only [Set.mem_ofPred_eq, score]
    have hsumG : (∑ i : Fin m, if v ∈ (G i).1 then (1 : ℝ) else 0) =
        (multiVertexDegree G v : ℝ) := by
      rw [multiVertexDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    have h1d : (1 + δ) * lam = (k : ℝ) := by
      simp only [δ]; field_simp; ring
    rw [hsumG, h1d, Nat.cast_le]
  rw [erdosRenyiMultiPMF_eq, hset]
  refine (pi_sum_ge_one_add_mul (fun _ : Fin m ↦ uniformOfFintype (QEdge n q)) score hscore
    hmean hδ).trans (Real.exp_le_exp.mpr ?_)
  have hexp : δ ^ 2 * lam / (2 + δ) = ((k : ℝ) - lam) ^ 2 / (2 * lam + ((k : ℝ) - lam)) := by
    have h2 : 0 < 2 + δ := by linarith
    have h2l : 0 < 2 * lam + ((k : ℝ) - lam) := by linarith
    simp only [δ]
    field_simp
  rw [hexp]

/-- Per-vertex excess-degree expectation bound (`main.tex:391-413`):
`E[max(d_v - λ', 0)] ≤ 14 · λ^{-(log λ)/6}` for every `λ ≥ 1`. -/
theorem expect_excessDeg_le {n q m : ℕ} (hn : 0 < n) [Nonempty (QEdge n q)]
    {lam : ℝ} (hlam : 1 ≤ lam) (hm : (m : ℝ) * (q : ℝ) / (n : ℝ) ≤ lam) (v : Fin n) :
    ∑ G : MultiUniformHypergraph n q m,
      (erdosRenyiMultiPMF n q m G).toReal *
        ((multiVertexDegree G v - excessThreshold lam : ℕ) : ℝ) ≤
      14 * lam ^ (-(Real.log lam / 6)) := by
  classical
  let lam' := excessThreshold lam
  have hbound : ∀ G : MultiUniformHypergraph n q m, multiVertexDegree G v ≤ m := fun G ↦ by
    rw [multiVertexDegree_eq_card_filter]
    simpa [Fintype.card_fin] using Finset.card_filter_le Finset.univ
      (fun i : Fin m ↦ v ∈ (G i).1)
  rw [expect_sub_eq_sum_tail (erdosRenyiMultiPMF n q m) (fun G ↦ multiVertexDegree G v) lam' m
    hbound]
  -- Split `Icc (lam' + 1) m` into `k ≤ ⌊2 * lam⌋` and `k > ⌊2 * lam⌋`
  let K2 := Nat.floor (2 * lam)
  let S_mid := (Finset.Icc (lam' + 1) m).filter (fun k ↦ k ≤ K2)
  let S_hi := (Finset.Icc (lam' + 1) m).filter (fun k ↦ ¬k ≤ K2)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (lam' + 1) m) (fun k ↦ k ≤ K2)]
  -- 1. Middle range: `lam' < k ≤ 2 * lam`
  have hmid : ∑ k ∈ S_mid,
      ((erdosRenyiMultiPMF n q m).toOuterMeasure {G | k ≤ multiVertexDegree G v}).toReal ≤
      2 * lam * Real.exp (-(Real.log lam ^ 2 / 3)) := by
    have hpt : ∀ k ∈ S_mid,
        ((erdosRenyiMultiPMF n q m).toOuterMeasure {G | k ≤ multiVertexDegree G v}).toReal ≤
          Real.exp (-(Real.log lam ^ 2 / 3)) := by
      intro k hk
      have hk1 : lam' + 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hk2 : k ≤ K2 := (Finset.mem_filter.mp hk).2
      have hkl : lam + Real.sqrt lam * Real.log lam ≤ (k : ℝ) := by
        have hceil : lam + Real.sqrt lam * Real.log lam ≤ (lam' : ℝ) := Nat.le_ceil _
        have hkk : (lam' : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : lam' ≤ k)
        linarith
      have hge_lam : lam ≤ (k : ℝ) := by
        have hnn : 0 ≤ Real.sqrt lam * Real.log lam :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hlam)
        linarith
      have hle_2lam : (k : ℝ) ≤ 2 * lam := by
        have hfl : (K2 : ℝ) ≤ 2 * lam := Nat.floor_le (by linarith)
        have hkk : (k : ℝ) ≤ (K2 : ℝ) := by exact_mod_cast hk2
        linarith
      refine (multiVertexDegree_tail_le hn hlam hm v hge_lam).trans (Real.exp_le_exp.mpr ?_)
      rw [neg_le_neg_iff]
      have hnum : lam * Real.log lam ^ 2 ≤ ((k : ℝ) - lam) ^ 2 := by
        have hdiff : Real.sqrt lam * Real.log lam ≤ (k : ℝ) - lam := by linarith
        have hnn : 0 ≤ Real.sqrt lam * Real.log lam :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hlam)
        calc lam * Real.log lam ^ 2
            = (Real.sqrt lam * Real.log lam) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by linarith)]
          _ ≤ ((k : ℝ) - lam) ^ 2 := by nlinarith
      have hden : 2 * lam + ((k : ℝ) - lam) ≤ 3 * lam := by linarith
      have hden_pos : 0 < 2 * lam + ((k : ℝ) - lam) := by linarith
      calc Real.log lam ^ 2 / 3
          = (lam * Real.log lam ^ 2) / (3 * lam) := by field_simp
        _ ≤ ((k : ℝ) - lam) ^ 2 / (3 * lam) :=
            div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ ((k : ℝ) - lam) ^ 2 / (2 * lam + ((k : ℝ) - lam)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden
    calc ∑ k ∈ S_mid,
          ((erdosRenyiMultiPMF n q m).toOuterMeasure {G | k ≤ multiVertexDegree G v}).toReal
        ≤ ∑ _k ∈ S_mid, Real.exp (-(Real.log lam ^ 2 / 3)) := Finset.sum_le_sum hpt
      _ = (S_mid.card : ℝ) * Real.exp (-(Real.log lam ^ 2 / 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K2 : ℝ) * Real.exp (-(Real.log lam ^ 2 / 3)) := by
          have hsub : S_mid ⊆ Finset.Icc 1 K2 := by
            intro k hk
            have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
            have h2 := (Finset.mem_filter.mp hk).2
            exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
          have hcard : S_mid.card ≤ K2 := by
            simpa [Nat.card_Icc] using Finset.card_le_card hsub
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le
      _ ≤ (2 * lam) * Real.exp (-(Real.log lam ^ 2 / 3)) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Real.exp_pos _).le
  -- 2. High tail range: `k > ⌊2 * lam⌋` (so `k > 2 * lam`)
  have hhi : ∑ k ∈ S_hi,
      ((erdosRenyiMultiPMF n q m).toOuterMeasure {G | k ≤ multiVertexDegree G v}).toReal ≤
      4 * Real.exp (-(lam / 3)) := by
    have hpt : ∀ k ∈ S_hi,
        ((erdosRenyiMultiPMF n q m).toOuterMeasure {G | k ≤ multiVertexDegree G v}).toReal ≤
          Real.exp (-(((k : ℝ) - lam) / 3)) := by
      intro k hk
      have hkgt : K2 < k := Nat.lt_of_not_le (Finset.mem_filter.mp hk).2
      have hk2lam : 2 * lam < (k : ℝ) := by
        have hfl : 2 * lam < (K2 : ℝ) + 1 := Nat.lt_floor_add_one (2 * lam)
        have hkk : (K2 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkgt
        linarith
      refine (multiVertexDegree_tail_le hn hlam hm v (by linarith)).trans (Real.exp_le_exp.mpr ?_)
      rw [neg_le_neg_iff]
      have hdiff : lam < (k : ℝ) - lam := by linarith
      have hden : 2 * lam + ((k : ℝ) - lam) ≤ 3 * ((k : ℝ) - lam) := by linarith
      have hden_pos : 0 < 2 * lam + ((k : ℝ) - lam) := by linarith
      calc ((k : ℝ) - lam) / 3
          = ((k : ℝ) - lam) ^ 2 / (3 * ((k : ℝ) - lam)) := by
            have hne : (k : ℝ) - lam ≠ 0 := by linarith
            field_simp
        _ ≤ ((k : ℝ) - lam) ^ 2 / (2 * lam + ((k : ℝ) - lam)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden
    calc ∑ k ∈ S_hi,
          ((erdosRenyiMultiPMF n q m).toOuterMeasure {G | k ≤ multiVertexDegree G v}).toReal
        ≤ ∑ k ∈ S_hi, Real.exp (-(((k : ℝ) - lam) / 3)) := Finset.sum_le_sum hpt
      _ ≤ ∑ j ∈ Finset.range (m + 1), Real.exp (-((lam + (j : ℝ)) / 3)) := by
          -- Map `k ∈ S_hi` injectively to `j = k - (K2 + 1) ∈ range (m + 1)`
          have hinj : ∀ k ∈ S_hi, k - (K2 + 1) ∈ Finset.range (m + 1) := by
            intro k hk
            have hkm := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
            rw [Finset.mem_range]; omega
          calc ∑ k ∈ S_hi, Real.exp (-(((k : ℝ) - lam) / 3))
              ≤ ∑ k ∈ S_hi, Real.exp (-((lam + ((k - (K2 + 1) : ℕ) : ℝ)) / 3)) := by
                refine Finset.sum_le_sum fun k hk ↦ Real.exp_le_exp.mpr ?_
                have hkgt : K2 + 1 ≤ k := Nat.lt_of_not_le (Finset.mem_filter.mp hk).2
                have hfl : 2 * lam < (K2 : ℝ) + 1 := Nat.lt_floor_add_one (2 * lam)
                have hsub : ((k - (K2 + 1) : ℕ) : ℝ) = (k : ℝ) - ((K2 : ℝ) + 1) := by
                  rw [Nat.cast_sub hkgt, Nat.cast_add, Nat.cast_one]
                rw [hsub]
                linarith
            _ = ∑ j ∈ S_hi.image (fun k ↦ k - (K2 + 1)), Real.exp (-((lam + (j : ℝ)) / 3)) := by
                rw [Finset.sum_image]
                intro a ha b hb hab
                have ha' : K2 + 1 ≤ a := Nat.lt_of_not_le (Finset.mem_filter.mp ha).2
                have hb' : K2 + 1 ≤ b := Nat.lt_of_not_le (Finset.mem_filter.mp hb).2
                dsimp only at hab
                omega
            _ ≤ ∑ j ∈ Finset.range (m + 1), Real.exp (-((lam + (j : ℝ)) / 3)) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
                  (fun _ _ _ ↦ (Real.exp_pos _).le)
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
                exact hinj k hk
      _ ≤ 4 * Real.exp (-(lam / 3)) := sum_exp_neg_div_three_le lam (m + 1)
  -- Combine middle and high ranges
  have hhi2 : Real.exp (-(lam / 3)) ≤ lam ^ (-(Real.log lam / 6)) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.mpr ?_
    have hsq := sq_log_le_self hlam
    nlinarith [sq_nonneg (Real.log lam)]
  have hmid2 := mul_exp_neg_sq_log_div_three_le hlam
  calc ∑ k ∈ S_mid,
        ((erdosRenyiMultiPMF n q m).toOuterMeasure {G | k ≤ multiVertexDegree G v}).toReal +
      ∑ k ∈ S_hi,
        ((erdosRenyiMultiPMF n q m).toOuterMeasure {G | k ≤ multiVertexDegree G v}).toReal
      ≤ 2 * (lam * Real.exp (-(Real.log lam ^ 2 / 3))) + 4 * Real.exp (-(lam / 3)) := by
        linarith
    _ ≤ 2 * (5 * lam ^ (-(Real.log lam / 6))) + 4 * lam ^ (-(Real.log lam / 6)) := by
        linarith
    _ = 14 * lam ^ (-(Real.log lam / 6)) := by ring

/-- Expected total excess degree `E[∑_v max(d_v - λ', 0)] ≤ 14 · n · λ^{-(log λ)/6}`. -/
theorem expect_totalExcess_le {n q m : ℕ} (hn : 0 < n) [Nonempty (QEdge n q)]
    {lam : ℝ} (hlam : 1 ≤ lam) (hm : (m : ℝ) * (q : ℝ) / (n : ℝ) ≤ lam) :
    ∑ G : MultiUniformHypergraph n q m,
      (erdosRenyiMultiPMF n q m G).toReal * (totalExcess (excessThreshold lam) G : ℝ) ≤
      14 * (n : ℝ) * lam ^ (-(Real.log lam / 6)) := by
  have hexp :
      ∑ G : MultiUniformHypergraph n q m,
        (erdosRenyiMultiPMF n q m G).toReal * (totalExcess (excessThreshold lam) G : ℝ) =
      ∑ v : Fin n, ∑ G : MultiUniformHypergraph n q m,
        (erdosRenyiMultiPMF n q m G).toReal *
          ((multiVertexDegree G v - excessThreshold lam : ℕ) : ℝ) := by
    simp only [totalExcess, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hexp]
  calc ∑ v : Fin n, ∑ G : MultiUniformHypergraph n q m,
        (erdosRenyiMultiPMF n q m G).toReal *
          ((multiVertexDegree G v - excessThreshold lam : ℕ) : ℝ)
      ≤ ∑ _v : Fin n, (14 * lam ^ (-(Real.log lam / 6))) :=
        Finset.sum_le_sum fun v _ ↦ expect_excessDeg_le hn hlam hm v
    _ = 14 * (n : ℝ) * lam ^ (-(Real.log lam / 6)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Changing a single hyperedge changes `totalExcess lam' G` by at most `q`. -/
theorem hasBoundedDifferences_totalExcess {n q m : ℕ} (lam' : ℕ) :
    HasBoundedDifferences
      (fun G : MultiUniformHypergraph n q m ↦ (totalExcess lam' G : ℝ))
      (fun _ : Fin m ↦ (q : ℝ)) := by
  intro G i e'
  let G' := Function.update G i e'
  have hdeg_diff : ∀ v : Fin n,
      (multiVertexDegree G' v : ℤ) - (multiVertexDegree G v : ℤ) =
        (if v ∈ e'.1 then (1 : ℤ) else 0) - (if v ∈ (G i).1 then 1 else 0) := by
    intro v
    have h1 : multiVertexDegree G' v =
        (∑ j ∈ Finset.univ.erase i, if v ∈ (G j).1 then 1 else 0) +
          if v ∈ e'.1 then 1 else 0 := by
      rw [multiVertexDegree_eq_card_filter, Finset.card_filter,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [G', hji]
      · simp [G']
    have h2 : multiVertexDegree G v =
        (∑ j ∈ Finset.univ.erase i, if v ∈ (G j).1 then 1 else 0) +
          if v ∈ (G i).1 then 1 else 0 := by
      rw [multiVertexDegree_eq_card_filter, Finset.card_filter,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
    rw [h1, h2]
    push_cast
    ring
  have hpt_le : ∀ v : Fin n,
      ((multiVertexDegree G' v - lam' : ℕ) : ℝ) - ((multiVertexDegree G v - lam' : ℕ) : ℝ) ≤
        if v ∈ e'.1 then 1 else 0 := by
    intro v
    have hd := hdeg_diff v
    by_cases he : v ∈ e'.1 <;> by_cases hg : v ∈ (G i).1 <;> simp only [he, hg, ↓reduceIte] at hd ⊢
    · have heq : multiVertexDegree G' v = multiVertexDegree G v := by omega
      rw [heq]; norm_num
    · have hsucc : multiVertexDegree G' v = multiVertexDegree G v + 1 := by omega
      rw [hsucc]
      have hnat : (multiVertexDegree G v + 1 - lam' : ℕ) ≤
          (multiVertexDegree G v - lam' : ℕ) + 1 := by
        omega
      have hr : ((multiVertexDegree G v + 1 - lam' : ℕ) : ℝ) ≤
          ((multiVertexDegree G v - lam' : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    · have hpred : multiVertexDegree G' v + 1 = multiVertexDegree G v := by omega
      have hnat : multiVertexDegree G' v - lam' ≤ multiVertexDegree G v - lam' := by omega
      have hr : ((multiVertexDegree G' v - lam' : ℕ) : ℝ) ≤
          ((multiVertexDegree G v - lam' : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    · have heq : multiVertexDegree G' v = multiVertexDegree G v := by omega
      rw [heq]; norm_num
  have hpt_ge : ∀ v : Fin n,
      ((multiVertexDegree G v - lam' : ℕ) : ℝ) - ((multiVertexDegree G' v - lam' : ℕ) : ℝ) ≤
        if v ∈ (G i).1 then 1 else 0 := by
    intro v
    have hd := hdeg_diff v
    by_cases he : v ∈ e'.1 <;> by_cases hg : v ∈ (G i).1 <;> simp only [he, hg, ↓reduceIte] at hd ⊢
    · have heq : multiVertexDegree G' v = multiVertexDegree G v := by omega
      rw [heq]; norm_num
    · have hsucc : multiVertexDegree G' v = multiVertexDegree G v + 1 := by omega
      have hnat : multiVertexDegree G v - lam' ≤ multiVertexDegree G' v - lam' := by omega
      have hr : ((multiVertexDegree G v - lam' : ℕ) : ℝ) ≤
          ((multiVertexDegree G' v - lam' : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    · have hpred : multiVertexDegree G v = multiVertexDegree G' v + 1 := by omega
      rw [hpred]
      have hnat : (multiVertexDegree G' v + 1 - lam' : ℕ) ≤
          (multiVertexDegree G' v - lam' : ℕ) + 1 := by omega
      have hr : ((multiVertexDegree G' v + 1 - lam' : ℕ) : ℝ) ≤
          ((multiVertexDegree G' v - lam' : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    · have heq : multiVertexDegree G' v = multiVertexDegree G v := by omega
      rw [heq]; norm_num
  have hsum_card : ∀ (e : QEdge n q), (∑ v : Fin n, if v ∈ e.1 then (1 : ℝ) else 0) = (q : ℝ) := by
    intro e
    have h1 : (∑ v : Fin n, if v ∈ e.1 then (1 : ℝ) else 0) = (e.1.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1, e.2]
  rw [abs_le]
  constructor
  · have hup : (totalExcess lam' G : ℝ) - (totalExcess lam' G' : ℝ) ≤ (q : ℝ) := by
      simp only [totalExcess, Nat.cast_sum, ← Finset.sum_sub_distrib]
      calc ∑ v : Fin n,
            (((multiVertexDegree G v - lam' : ℕ) : ℝ) - ((multiVertexDegree G' v - lam' : ℕ) : ℝ))
          ≤ ∑ v : Fin n, if v ∈ (G i).1 then (1 : ℝ) else 0 := Finset.sum_le_sum fun v _ ↦ hpt_ge v
        _ = (q : ℝ) := hsum_card (G i)
    linarith
  · simp only [totalExcess, Nat.cast_sum, ← Finset.sum_sub_distrib]
    calc ∑ v : Fin n,
          (((multiVertexDegree G' v - lam' : ℕ) : ℝ) - ((multiVertexDegree G v - lam' : ℕ) : ℝ))
        ≤ ∑ v : Fin n, if v ∈ e'.1 then (1 : ℝ) else 0 := Finset.sum_le_sum fun v _ ↦ hpt_le v
      _ = (q : ℝ) := hsum_card e'

/-- Nonemptiness helper for `QEdge n q` when `q ≤ n`. -/
lemma nonempty_qEdge_of_le {n q : ℕ} (hqn : q ≤ n) : Nonempty (QEdge n q) := by
  refine ⟨⟨Finset.univ.filter (fun i : Fin n ↦ i.1 < q), ?_⟩⟩
  have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.1 < q)).card =
      (Finset.univ : Finset (Fin q)).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (congrArg (fun x : Fin q ↦ x.1) h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hqn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- **Lemma 4.3** (`main.tex:385-420`): for fixed uniformity `q ≥ 1` and average degree `λ ≥ 1`,
in the `m(n) = ⌊λ n / q⌋`-edge Erdős–Rényi hypergraph `G^q_{ER}(n, m(n))`, the total excess
degree `totalExcess λ' G` (upper-bounding the number of edges removed to enforce `∀ v, d_v ≤ λ'`)
is at most `15 · n · λ^{-(log λ)/6}` with probability converging to `1` as `n → ∞`. -/
theorem lemma_4_3_edges_removed_whp (q : ℕ) (hq : 1 ≤ q) (lam : ℝ) (hlam : 1 ≤ lam) :
    Tendsto
      (fun n : ℕ ↦
        if hn : q ≤ n then
          have : Nonempty (QEdge n q) := nonempty_qEdge_of_le hn
          ((erdosRenyiMultiPMF n q (Nat.floor (lam * n / q))).toOuterMeasure
            {G | (totalExcess (excessThreshold lam) G : ℝ) ≤
              15 * (n : ℝ) * lam ^ (-(Real.log lam / 6))}).toReal
        else 0)
      atTop (𝓝 1) := by
  let c0 : ℝ := 2 * (lam ^ (-(Real.log lam / 6))) ^ 2 / (lam * (q : ℝ))
  have hc0 : 0 < c0 := by
    have hlam_pos : 0 < lam := by linarith
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hpow_pos : 0 < lam ^ (-(Real.log lam / 6)) := Real.rpow_pos_of_pos hlam_pos _
    positivity
  have hexp_tend : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(c0 * (n : ℝ)))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ -(c0 * (n : ℝ))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc0)
    have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-(c0 * (n : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using tendsto_const_nhds.sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max q 1)] with n hn
    have hqn : q ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : 0 < n := by omega
    simp only [hqn, ↓reduceDIte]
    set m := Nat.floor (lam * n / q)
    have : Nonempty (QEdge n q) := nonempty_qEdge_of_le hqn
    have hm_le : (m : ℝ) * (q : ℝ) / (n : ℝ) ≤ lam := by
      have hfl : (m : ℝ) ≤ lam * n / q := Nat.floor_le (by positivity)
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have h1 : (m : ℝ) * (q : ℝ) ≤ lam * n := by
        calc (m : ℝ) * (q : ℝ) ≤ (lam * n / q) * q := mul_le_mul_of_nonneg_right hfl hq_pos.le
          _ = lam * n := div_mul_cancel₀ _ hq_pos.ne'
      exact (div_le_iff₀ hnR).mpr h1
    let μ := erdosRenyiMultiPMF n q m
    let good : Set (MultiUniformHypergraph n q m) :=
      {G | (totalExcess (excessThreshold lam) G : ℝ) ≤ 15 * (n : ℝ) * lam ^ (-(Real.log lam / 6))}
    have hcompl := toOuterMeasure_toReal_add_compl μ good
    have hbad : (μ.toOuterMeasure goodᶜ).toReal ≤ Real.exp (-(c0 * (n : ℝ))) := by
      by_cases hm0 : m = 0
      · have hemp : goodᶜ = ∅ := by
          ext G
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_not, good]
          have h0 : totalExcess (excessThreshold lam) G = 0 := by
            simp [totalExcess, multiVertexDegree_eq_card_filter, hm0]
          rw [h0, Nat.cast_zero]
          have hpow : 0 ≤ lam ^ (-(Real.log lam / 6)) := Real.rpow_nonneg (by linarith) _
          positivity
        rw [hemp, toOuterMeasure_toReal_eq_sum_ite]
        simp only [Set.mem_empty_iff_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        exact (Real.exp_pos _).le
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        let f : MultiUniformHypergraph n q m → ℝ :=
          fun G ↦ (totalExcess (excessThreshold lam) G : ℝ)
        let ε : ℝ := (n : ℝ) * lam ^ (-(Real.log lam / 6))
        have hε : 0 ≤ ε := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
        have hmean := expect_totalExcess_le hn_pos hlam hm_le
        have hsub : goodᶜ ⊆ {G | (∑ G', (μ G').toReal * f G') + ε ≤ f G} := by
          intro G hG
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, good] at hG
          simp only [Set.mem_ofPred_eq, f, ε]
          linarith
        have hmono : (μ.toOuterMeasure goodᶜ).toReal ≤
            (μ.toOuterMeasure {G | (∑ G', (μ G').toReal * f G') + ε ≤ f G}).toReal :=
          ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)
        refine hmono.trans ?_
        have hmcd := (hasBoundedDifferences_totalExcess (n := n) (q := q) (m := m)
          (excessThreshold lam)).pi_ge_mean_add
          (fun _ : Fin m ↦ uniformOfFintype (QEdge n q)) hε
        rw [← erdosRenyiMultiPMF_eq] at hmcd
        refine hmcd.trans (Real.exp_le_exp.mpr ?_)
        have hsum_c : (∑ _i : Fin m, ((q : ℝ)) ^ 2) = (m : ℝ) * (q : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hsum_c]
        have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
        have hden_le : (m : ℝ) * (q : ℝ) ^ 2 ≤ lam * (n : ℝ) * (q : ℝ) := by
          have h1 : (m : ℝ) * (q : ℝ) ≤ lam * (n : ℝ) := by
            have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
            exact (div_le_iff₀ hnR).mp hm_le
          nlinarith
        have hnum : 2 * ε ^ 2 = 2 * (n : ℝ) ^ 2 * (lam ^ (-(Real.log lam / 6))) ^ 2 := by
          simp only [ε]; ring
        have hgoal : c0 * (n : ℝ) ≤ 2 * ε ^ 2 / ((m : ℝ) * (q : ℝ) ^ 2) := by
          rw [hnum]
          calc c0 * (n : ℝ)
              = 2 * (n : ℝ) ^ 2 * (lam ^ (-(Real.log lam / 6))) ^ 2 /
                  (lam * (n : ℝ) * (q : ℝ)) := by
                have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
                simp only [c0]
                field_simp
            _ ≤ 2 * (n : ℝ) ^ 2 * (lam ^ (-(Real.log lam / 6))) ^ 2 /
                  ((m : ℝ) * (q : ℝ) ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        rw [show -2 * ε ^ 2 / ((m : ℝ) * (q : ℝ) ^ 2) =
            -(2 * ε ^ 2 / ((m : ℝ) * (q : ℝ) ^ 2)) by ring]
        linarith
    linarith
  · filter_upwards [Filter.eventually_ge_atTop q] with n hqn
    simp only [hqn, ↓reduceDIte]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact toOuterMeasure_le_one _ _)

/-! ### Bernoulli Erdős–Rényi `G^q_{ER}(n, p)` degree tail and local-trimming bound -/

/-- Exact number of `q`-edges in `Fin n` containing a fixed vertex `v` is `(n - 1).choose (q - 1)`
(proved cleanly by symmetry: `n * count = q * n.choose q`). -/
theorem card_qEdges_containing {n q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) (v : Fin n) :
    (Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1)).card = (n - 1).choose (q - 1) := by
  have hpos : 0 < n := by omega
  have : Nonempty (QEdge n q) := nonempty_qEdge_of_le hqn
  have hprob := prob_mem_uniform_qEdge (n := n) (q := q) hpos v
  have hunif : ∀ e : QEdge n q,
      (uniformOfFintype (QEdge n q) e).toReal = (Fintype.card (QEdge n q) : ℝ)⁻¹ := by
    intro e
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hunif, ← Finset.mul_sum] at hprob
  have hsum : (∑ e : QEdge n q, if v ∈ e.1 then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  rw [hsum, card_qEdge] at hprob
  have hchoose_pos : 0 < n.choose q := Nat.choose_pos hqn
  have hchoose_eq : n * (n - 1).choose (q - 1) = q * n.choose q := by
    cases n with
    | zero => omega
    | succ n' =>
      cases q with
      | zero => omega
      | succ q' =>
        have h := Nat.add_one_mul_choose_eq n' q'
        simpa [Nat.succ_sub_one, mul_comm] using h
  have hR : (n : ℝ) * ((Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1)).card : ℝ) =
      (q : ℝ) * (n.choose q : ℝ) := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hcR : (n.choose q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hchoose_pos.ne'
    field_simp at hprob
    linarith
  have hnat : n * (Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1)).card = q * n.choose q := by
    exact_mod_cast hR
  exact Nat.eq_of_mul_eq_mul_left hpos (hnat.trans hchoose_eq.symm)

/-- In `G^q_{ER}(n, p)` with `p * (n - 1).choose (q - 1) ≤ λ` (`λ ≥ 1`), the expected number of
edges incident to a vertex `v` when `d_v > λ'` satisfies
`E[d_v · 1_{d_v > λ'}] ≤ 25 · λ^{-(log λ)/6}`. -/
theorem expect_er_excessIncident_le {n q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n)
    (p : ℝ≥0) (hp : p ≤ 1) {lam : ℝ} (hlam : 1 ≤ lam)
    (hmean : ((n - 1).choose (q - 1) : ℝ) * (p : ℝ) ≤ lam) (v : Fin n) :
    ∑ x : QEdge n q → Bool,
      (pi (fun _ : QEdge n q ↦ bernoulliPMF p hp) x).toReal *
        (if excessThreshold lam < vertexDegree (indicatorToHypergraph x) v then
          (vertexDegree (indicatorToHypergraph x) v : ℝ) else 0) ≤
      25 * lam ^ (-(Real.log lam / 6)) := by
  classical
  let μ := pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)
  let degX : (QEdge n q → Bool) → ℕ := fun x ↦ vertexDegree (indicatorToHypergraph x) v
  change ∑ x : QEdge n q → Bool,
      (μ x).toReal * (if excessThreshold lam < degX x then (degX x : ℝ) else 0) ≤ _
  -- Express `degX x` as sum of independent `{0, 1}` scores on `QEdge n q`
  let score : QEdge n q → Bool → ℝ := fun e b ↦ if v ∈ e.1 ∧ b = true then 1 else 0
  have hdegX : ∀ x : QEdge n q → Bool, (degX x : ℝ) = ∑ e : QEdge n q, score e (x e) := by
    intro x
    simp only [degX, vertexDegree_eq_card_filter, score]
    have hbij :
        (indicatorToHypergraph x).edges.filter (v ∈ ·) =
          (Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1 ∧ x e = true)).map
            ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨he, hv⟩
        have he' : e.card = q := (indicatorToHypergraph x).edge_card e he
        exact ⟨⟨e, he'⟩, ⟨hv, (mem_indicatorToHypergraph_iff x ⟨e, he'⟩).mp he⟩, rfl⟩
      · rintro ⟨e', ⟨hv, hx⟩, rfl⟩
        exact ⟨(mem_indicatorToHypergraph_iff x e').mpr hx, hv⟩
    have hcard :
        ((indicatorToHypergraph x).edges.filter (v ∈ ·)).card =
          (Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1 ∧ x e = true)).card := by
      rw [hbij, Finset.card_map]
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  have hscore : ∀ e b, b ∈ (bernoulliPMF p hp).support → score e b ∈ Set.Icc 0 1 := by
    intro e b _; simp only [score, Set.mem_Icc]; split_ifs <;> norm_num
  have hscore_mean :
      ∑ e : QEdge n q, ∑ b : Bool, (bernoulliPMF p hp b).toReal * score e b ≤ lam := by
    have hpt : ∀ e : QEdge n q,
        ∑ b : Bool, (bernoulliPMF p hp b).toReal * score e b =
          if v ∈ e.1 then (p : ℝ) else 0 := by
      intro e
      rw [Fintype.sum_bool]
      by_cases hv : v ∈ e.1
      · simp [score, hv]
      · simp [score, hv]
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_qEdges_containing hq hqn v]
    exact hmean
  -- Chernoff tail for `degX`
  have htail : ∀ k : ℕ, lam ≤ (k : ℝ) →
      (μ.toOuterMeasure {x | k ≤ degX x}).toReal ≤
        Real.exp (-(((k : ℝ) - lam) ^ 2 / (2 * lam + ((k : ℝ) - lam)))) := by
    intro k hk
    let δ : ℝ := ((k : ℝ) - lam) / lam
    have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hk) (by linarith)
    have hlam_pos : 0 < lam := by linarith
    have hset : {x : QEdge n q → Bool | k ≤ degX x} =
        {x | (1 + δ) * lam ≤ ∑ e : QEdge n q, score e (x e)} := by
      ext x
      simp only [Set.mem_ofPred_eq, ← hdegX x]
      have h1d : (1 + δ) * lam = (k : ℝ) := by simp only [δ]; field_simp; ring
      rw [h1d, Nat.cast_le]
    rw [hset]
    refine (pi_sum_ge_one_add_mul (fun _ : QEdge n q ↦ bernoulliPMF p hp) score hscore
      hscore_mean hδ).trans (Real.exp_le_exp.mpr ?_)
    have hexp : δ ^ 2 * lam / (2 + δ) = ((k : ℝ) - lam) ^ 2 / (2 * lam + ((k : ℝ) - lam)) := by
      have h2 : 0 < 2 + δ := by linarith
      have h2l : 0 < 2 * lam + ((k : ℝ) - lam) := by linarith
      simp only [δ]; field_simp
    rw [hexp]
  -- Decompose `d · 1_{d > λ'} = λ' · 1_{d ≥ λ' + 1} + (d - λ')_+`
  let lam' := excessThreshold lam
  have hdecomp :
      ∑ x : QEdge n q → Bool,
        (μ x).toReal * (if lam' < degX x then (degX x : ℝ) else 0) =
      (lam' : ℝ) * (μ.toOuterMeasure {x | lam' + 1 ≤ degX x}).toReal +
        ∑ x : QEdge n q → Bool, (μ x).toReal * ((degX x - lam' : ℕ) : ℝ) := by
    rw [toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : lam' < degX x
    · have h1 : lam' + 1 ≤ degX x := h
      have hsub : ((degX x - lam' : ℕ) : ℝ) = (degX x : ℝ) - (lam' : ℝ) := by
        rw [Nat.cast_sub h.le]
      simp only [h, Set.mem_ofPred_eq, h1, ↓reduceIte, mul_one, hsub]
      ring
    · have hsub : degX x - lam' = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)
      have h1 : ¬(lam' + 1 ≤ degX x) := by omega
      simp only [h, Set.mem_ofPred_eq, h1, ↓reduceIte, hsub, Nat.cast_zero, mul_zero, add_zero]
  rw [hdecomp]
  -- Bound the first term `lam' * P(d ≥ lam' + 1)`
  have hlam'_le : (lam' : ℝ) ≤ 2 * lam + 1 := by
    have hnn0 : 0 ≤ lam + Real.sqrt lam * Real.log lam :=
      add_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hlam))
    have hlt : (lam' : ℝ) < (lam + Real.sqrt lam * Real.log lam) + 1 :=
      Nat.ceil_lt_add_one hnn0
    have hls := log_lt_sqrt (by linarith : 0 < lam)
    have hsq : Real.sqrt lam * Real.log lam ≤ lam := by
      calc Real.sqrt lam * Real.log lam ≤ Real.sqrt lam * Real.sqrt lam :=
            mul_le_mul_of_nonneg_left hls.le (Real.sqrt_nonneg _)
        _ = lam := Real.mul_self_sqrt (by linarith)
    linarith
  have hp_gt : (μ.toOuterMeasure {x | lam' + 1 ≤ degX x}).toReal ≤
      Real.exp (-(Real.log lam ^ 2 / 3)) := by
    have hceil : lam + Real.sqrt lam * Real.log lam ≤ (lam' : ℝ) := Nat.le_ceil _
    have hnn : 0 ≤ Real.sqrt lam * Real.log lam :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hlam)
    by_cases h2 : ((lam' + 1 : ℕ) : ℝ) ≤ 2 * lam
    · refine (htail (lam' + 1) (by push_cast; linarith)).trans (Real.exp_le_exp.mpr ?_)
      rw [neg_le_neg_iff]
      have hnum : lam * Real.log lam ^ 2 ≤ (((lam' + 1 : ℕ) : ℝ) - lam) ^ 2 := by
        have hdiff : Real.sqrt lam * Real.log lam ≤ ((lam' + 1 : ℕ) : ℝ) - lam := by
          push_cast; linarith
        calc lam * Real.log lam ^ 2
            = (Real.sqrt lam * Real.log lam) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]
          _ ≤ (((lam' + 1 : ℕ) : ℝ) - lam) ^ 2 := by nlinarith
      have hden : 2 * lam + (((lam' + 1 : ℕ) : ℝ) - lam) ≤ 3 * lam := by linarith
      calc Real.log lam ^ 2 / 3 = (lam * Real.log lam ^ 2) / (3 * lam) := by field_simp
        _ ≤ (((lam' + 1 : ℕ) : ℝ) - lam) ^ 2 / (3 * lam) :=
            div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ (((lam' + 1 : ℕ) : ℝ) - lam) ^ 2 / (2 * lam + (((lam' + 1 : ℕ) : ℝ) - lam)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by push_cast; linarith) hden
    · push Not at h2
      refine (htail (lam' + 1) (by push_cast; linarith)).trans (Real.exp_le_exp.mpr ?_)
      rw [neg_le_neg_iff]
      have hsq := sq_log_le_self hlam
      have hden : 2 * lam + (((lam' + 1 : ℕ) : ℝ) - lam) ≤ 3 * (((lam' + 1 : ℕ) : ℝ) - lam) := by
        linarith
      have hpos : 0 < ((lam' + 1 : ℕ) : ℝ) - lam := by linarith
      calc Real.log lam ^ 2 / 3 ≤ lam / 3 := by linarith
        _ ≤ (((lam' + 1 : ℕ) : ℝ) - lam) / 3 := by linarith
        _ = (((lam' + 1 : ℕ) : ℝ) - lam) ^ 2 / (3 * (((lam' + 1 : ℕ) : ℝ) - lam)) := by
            field_simp
        _ ≤ (((lam' + 1 : ℕ) : ℝ) - lam) ^ 2 / (2 * lam + (((lam' + 1 : ℕ) : ℝ) - lam)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hden
  have hterm1 : (lam' : ℝ) * (μ.toOuterMeasure {x | lam' + 1 ≤ degX x}).toReal ≤
      11 * lam ^ (-(Real.log lam / 6)) := by
    have h1 := mul_exp_neg_sq_log_div_three_le hlam
    have h2 : Real.exp (-(Real.log lam ^ 2 / 3)) ≤ lam ^ (-(Real.log lam / 6)) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg (Real.log lam)]
    calc (lam' : ℝ) * (μ.toOuterMeasure {x | lam' + 1 ≤ degX x}).toReal
        ≤ (2 * lam + 1) * Real.exp (-(Real.log lam ^ 2 / 3)) :=
          mul_le_mul hlam'_le hp_gt ENNReal.toReal_nonneg (by positivity)
      _ = 2 * (lam * Real.exp (-(Real.log lam ^ 2 / 3))) + Real.exp (-(Real.log lam ^ 2 / 3)) := by
          ring
      _ ≤ 2 * (5 * lam ^ (-(Real.log lam / 6))) + lam ^ (-(Real.log lam / 6)) := by linarith
      _ = 11 * lam ^ (-(Real.log lam / 6)) := by ring
  -- Bound the second term `E[(d - lam')_+]` via the exact same mid + high tail split
  let M := Fintype.card (QEdge n q)
  have hboundM : ∀ x : QEdge n q → Bool, degX x ≤ M := fun x ↦ by
    have h1 : degX x ≤ (indicatorToHypergraph x).edges.card := by
      rw [show degX x = vertexDegree (indicatorToHypergraph x) v from rfl,
        vertexDegree_eq_card_filter]
      exact Finset.card_filter_le _ _
    have h2 : (indicatorToHypergraph x).edges.card ≤ n.choose q :=
      (indicatorToHypergraph x).card_edges_le.trans (by simp)
    rw [← card_qEdge] at h2
    exact h1.trans h2
  rw [expect_sub_eq_sum_tail μ degX lam' M hboundM]
  let K2 := Nat.floor (2 * lam)
  let S_mid := (Finset.Icc (lam' + 1) M).filter (fun k ↦ k ≤ K2)
  let S_hi := (Finset.Icc (lam' + 1) M).filter (fun k ↦ ¬k ≤ K2)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (lam' + 1) M) (fun k ↦ k ≤ K2)]
  have hmid : ∑ k ∈ S_mid, (μ.toOuterMeasure {x | k ≤ degX x}).toReal ≤
      2 * lam * Real.exp (-(Real.log lam ^ 2 / 3)) := by
    have hpt : ∀ k ∈ S_mid, (μ.toOuterMeasure {x | k ≤ degX x}).toReal ≤
        Real.exp (-(Real.log lam ^ 2 / 3)) := by
      intro k hk
      have hk1 : lam' + 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hk2 : k ≤ K2 := (Finset.mem_filter.mp hk).2
      have hceil : lam + Real.sqrt lam * Real.log lam ≤ (lam' : ℝ) := Nat.le_ceil _
      have hkk : (lam' : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : lam' ≤ k)
      have hnn : 0 ≤ Real.sqrt lam * Real.log lam :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hlam)
      have hle2 : (k : ℝ) ≤ 2 * lam :=
        le_trans (by exact_mod_cast hk2) (Nat.floor_le (by linarith))
      refine (htail k (by linarith)).trans (Real.exp_le_exp.mpr ?_)
      rw [neg_le_neg_iff]
      have hnum : lam * Real.log lam ^ 2 ≤ ((k : ℝ) - lam) ^ 2 := by
        calc lam * Real.log lam ^ 2
            = (Real.sqrt lam * Real.log lam) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]
          _ ≤ ((k : ℝ) - lam) ^ 2 := by nlinarith
      calc Real.log lam ^ 2 / 3 = (lam * Real.log lam ^ 2) / (3 * lam) := by field_simp
        _ ≤ ((k : ℝ) - lam) ^ 2 / (3 * lam) := div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ ((k : ℝ) - lam) ^ 2 / (2 * lam + ((k : ℝ) - lam)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
    calc ∑ k ∈ S_mid, (μ.toOuterMeasure {x | k ≤ degX x}).toReal
        ≤ (S_mid.card : ℝ) * Real.exp (-(Real.log lam ^ 2 / 3)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpt
      _ ≤ (K2 : ℝ) * Real.exp (-(Real.log lam ^ 2 / 3)) := by
          have hsub : S_mid ⊆ Finset.Icc 1 K2 := fun k hk ↦
            Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1; omega,
              (Finset.mem_filter.mp hk).2⟩
          have hcard : S_mid.card ≤ K2 := by simpa [Nat.card_Icc] using Finset.card_le_card hsub
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le
      _ ≤ (2 * lam) * Real.exp (-(Real.log lam ^ 2 / 3)) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Real.exp_pos _).le
  have hhi : ∑ k ∈ S_hi, (μ.toOuterMeasure {x | k ≤ degX x}).toReal ≤
      4 * Real.exp (-(lam / 3)) := by
    have hpt : ∀ k ∈ S_hi, (μ.toOuterMeasure {x | k ≤ degX x}).toReal ≤
        Real.exp (-((lam + ((k - (K2 + 1) : ℕ) : ℝ)) / 3)) := by
      intro k hk
      have hkgt : K2 + 1 ≤ k := Nat.lt_of_not_le (Finset.mem_filter.mp hk).2
      have hfl : 2 * lam < (K2 : ℝ) + 1 := Nat.lt_floor_add_one (2 * lam)
      have hk2lam : 2 * lam < (k : ℝ) := by
        have hkk : (K2 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkgt
        linarith
      refine (htail k (by linarith)).trans (Real.exp_le_exp.mpr ?_)
      rw [neg_le_neg_iff]
      have hsub : ((k - (K2 + 1) : ℕ) : ℝ) = (k : ℝ) - ((K2 : ℝ) + 1) := by
        rw [Nat.cast_sub hkgt, Nat.cast_add, Nat.cast_one]
      have h1 : (lam + ((k - (K2 + 1) : ℕ) : ℝ)) / 3 ≤ ((k : ℝ) - lam) / 3 := by
        rw [hsub]; linarith
      have hne : (k : ℝ) - lam ≠ 0 := by linarith
      calc (lam + ((k - (K2 + 1) : ℕ) : ℝ)) / 3 ≤ ((k : ℝ) - lam) / 3 := h1
        _ = ((k : ℝ) - lam) ^ 2 / (3 * ((k : ℝ) - lam)) := by field_simp
        _ ≤ ((k : ℝ) - lam) ^ 2 / (2 * lam + ((k : ℝ) - lam)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
    calc ∑ k ∈ S_hi, (μ.toOuterMeasure {x | k ≤ degX x}).toReal
        ≤ ∑ k ∈ S_hi, Real.exp (-((lam + ((k - (K2 + 1) : ℕ) : ℝ)) / 3)) := Finset.sum_le_sum hpt
      _ = ∑ j ∈ S_hi.image (fun k ↦ k - (K2 + 1)), Real.exp (-((lam + (j : ℝ)) / 3)) := by
          rw [Finset.sum_image]
          intro a ha b hb hab
          have ha' : K2 + 1 ≤ a := Nat.lt_of_not_le (Finset.mem_filter.mp ha).2
          have hb' : K2 + 1 ≤ b := Nat.lt_of_not_le (Finset.mem_filter.mp hb).2
          dsimp only at hab
          omega
      _ ≤ ∑ j ∈ Finset.range (M + 1), Real.exp (-((lam + (j : ℝ)) / 3)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
            (fun _ _ _ ↦ (Real.exp_pos _).le)
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          have hkm := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
          rw [Finset.mem_range]; omega
      _ ≤ 4 * Real.exp (-(lam / 3)) := sum_exp_neg_div_three_le lam (M + 1)
  have hhi2 : Real.exp (-(lam / 3)) ≤ lam ^ (-(Real.log lam / 6)) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.mpr ?_
    have hsq := sq_log_le_self hlam
    nlinarith [sq_nonneg (Real.log lam)]
  have hmid2 := mul_exp_neg_sq_log_div_three_le hlam
  linarith

end Papers.arxiv_2404_06087
