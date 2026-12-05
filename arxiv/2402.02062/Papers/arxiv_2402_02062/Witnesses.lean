module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Parsimonious Learning-Augmented Approximations for Dense Instances of
   $\mathcal{NP}$-hard Problems", arXiv:2402.02062, https://arxiv.org/abs/2402.02062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02062.Applications
public import Papers.arxiv_2402_02062.GraphApplications
public import Papers.arxiv_2402_02062.LaaCut

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Joint Intended-Domain Non-Vacuity Witnesses (`arXiv:2402.02062`)

This module constructs concrete, non-degenerate intended-domain witnesses jointly inhabiting all
hypotheses of every headline theorem of the formalization:

* `Papers.arxiv_2402_02062.laPtasCut_approx_nonvacuous`: Theorem `ptas_0` on `K_n`.
* `Papers.arxiv_2402_02062.laaCut_guarantee_nonvacuous`: Theorem `MaxcutTime` on `K_n` with
  strictly positive joint success probability `p ≥ 1 / 4`.
* `Papers.arxiv_2402_02062.laPtas_densestSubgraph_and_general_nonvacuous`: Theorems
  `general_theorem`, `laPtasFixedError_approx_feasible`, `general-fixed-time`, and
  `laPtas_densestSubgraph_approx` on a constrained smooth degree-2 PIP (`k`-Densest Subgraph on
  `K_n`, `m = 1`, `k = n / 2`).
* `Papers.arxiv_2402_02062.laPtas_maxKSat_approx_nonvacuous`: dense `Max-2-SAT` with all
  positive `2`-clauses (`δ = 1 / 4`).
* `Papers.arxiv_2402_02062.laPtas_maxDicut_approx_nonvacuous`: dense oriented transitive
  tournament `Max-DICUT` (`c = 1`, `δ = 1 / 2`, exact `32 e` constant).
* `Papers.arxiv_2402_02062.laPtas_maxHypercut_approx_nonvacuous`: complete `3`-uniform
  hypergraph `Max-HYPERCUT(3)` (`δ = 1 / 12`).
* `Papers.arxiv_2402_02062.runtime_bounds_nonvacuous`: concrete LP/SDP solver costs inhabiting
  all four running-time theorems (`laPtasCut_runtime`, `laaCut_runtime`, `laPtas_runtime`,
  `laaGeneral_runtime`).
-/

public section

namespace Papers.arxiv_2402_02062

open MeasureTheory

/-! ### Shared Elementary Inequalities and Concrete Dense Families -/

/-- Elementary upper bound `Real.exp 1 ≤ 4`. -/
private theorem exp_one_le_four_w : Real.exp 1 ≤ 4 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 : ℝ) / 2) := by
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 2)]
  rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.exp_neg] at h1
  have hpos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [mul_inv_cancel₀ hpos.ne'] at h2
  have hsq : Real.exp 1 = Real.exp ((1 : ℝ) / 2) * Real.exp ((1 : ℝ) / 2) := by
    rw [← Real.exp_add]; norm_num
  rw [hsq]
  nlinarith

/-- Elementary bound `Real.exp (-1) ≤ 1 / 2`. -/
private theorem exp_neg_one_le_half : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_neg]
  have := inv_anti₀ zero_lt_two h2
  linarith

/-- For `n = M ^ 4` (`M ≥ 1`), `Real.log n ≤ 4 M`. -/
private theorem log_pow_four_le {M : ℕ} (hM : 1 ≤ M) :
    Real.log ((M ^ 4 : ℕ) : ℝ) ≤ 4 * (M : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow]
  have hpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlog : Real.log (M : ℝ) ≤ (M : ℝ) - 1 := Real.log_le_sub_one_of_pos hpos
  norm_num
  linarith

/-- For `n = M ^ 4` (`M ≥ 1`), `√(Real.log n) ≤ 2 M`. -/
private theorem sqrt_log_pow_four_le {M : ℕ} (hM : 1 ≤ M) :
    Real.sqrt (Real.log ((M ^ 4 : ℕ) : ℝ)) ≤ 2 * (M : ℝ) := by
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  calc
    Real.sqrt (Real.log ((M ^ 4 : ℕ) : ℝ))
      ≤ Real.sqrt (4 * (M : ℝ)) := Real.sqrt_le_sqrt (log_pow_four_le hM)
    _ ≤ Real.sqrt ((2 * (M : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 2 * (M : ℝ) := Real.sqrt_sq (by positivity)

/-- For `n = M ^ 4` (`M ≥ 1`, `d ≥ 1`), `n^(d - 1/2) * √(ln n) ≤ 2 * M^(4 d - 1)`. -/
private theorem pow_four_round_le {M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) :
    ((M ^ 4 : ℕ) : ℝ) ^ ((d : ℝ) - 1 / 2) * Real.sqrt (Real.log ((M ^ 4 : ℕ) : ℝ)) ≤
      2 * (M : ℝ) ^ (4 * d - 1) := by
  have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hpow : ((M ^ 4 : ℕ) : ℝ) ^ ((d : ℝ) - 1 / 2) = (M : ℝ) ^ (4 * d - 2) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) 4, ← Real.rpow_mul hM_nn]
    have hexp : ((4 : ℕ) : ℝ) * ((d : ℝ) - 1 / 2) = ((4 * d - 2 : ℕ) : ℝ) := by
      have h2 : 2 ≤ 4 * d := by omega
      push_cast [h2]
      ring
    rw [hexp, Real.rpow_natCast]
  rw [hpow]
  have hsq := sqrt_log_pow_four_le hM
  calc
    (M : ℝ) ^ (4 * d - 2) * Real.sqrt (Real.log ((M ^ 4 : ℕ) : ℝ))
      ≤ (M : ℝ) ^ (4 * d - 2) * (2 * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2 * ((M : ℝ) ^ (4 * d - 2) * (M : ℝ)) := by ring
    _ = 2 * (M : ℝ) ^ (4 * d - 1) := by
        rw [← pow_succ, show 4 * d - 2 + 1 = 4 * d - 1 by omega]

/-- The complete graph `⊤ : SimpleGraph (Fin n)` (`n ≥ 2`) is `1`-dense. -/
private theorem isDenseGraph_top {n : ℕ} (hn : 2 ≤ n) :
    IsDenseGraph (⊤ : SimpleGraph (Fin n)) 1 := by
  classical
  rw [isDenseGraph_iff, graphEdgeCount_eq_card_edgeFinset]
  have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    simpa only [Fintype.card_fin] using
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
  have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : 1 ≤ n := by omega
    have := congrArg (Nat.cast (R := ℝ)) h2
    push_cast [h1] at this
    exact this
  have hden : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    nlinarith
  rw [htop, hcast, div_self hden]

/-- All positive `2`-clauses on `Fin n`: `allPos2Sat n` has `n.choose 2` clauses. -/
def allPos2Sat (n : ℕ) : KSatFormula 2 n where
  clauses := ((Finset.univ : Finset (Fin n)).powersetCard 2).image
    fun e ↦ ⟨e, ∅, Finset.disjoint_empty_right e⟩
  size_le := fun c hc ↦ by
    rw [Finset.mem_image] at hc
    obtain ⟨e, he, rfl⟩ := hc
    simp [BoolClause.size_eq, (Finset.mem_powersetCard.mp he).2]

/-- `allPos2Sat n` is `(1 / 4)`-dense for every `n ≥ 2`. -/
private theorem isDenseKSat_allPos2 {n : ℕ} (hn : 2 ≤ n) :
    IsDenseKSat (allPos2Sat n) (1 / 4) := by
  rw [isDenseKSat_iff]
  have hcard : (allPos2Sat n).clauses.card = n.choose 2 := by
    have hinj : Function.Injective (fun e : Finset (Fin n) ↦
        (⟨e, ∅, Finset.disjoint_empty_right e⟩ : BoolClause n)) := fun e₁ e₂ h ↦
      congrArg BoolClause.pos h
    change (((Finset.univ : Finset (Fin n)).powersetCard 2).image _).card = n.choose 2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  rw [hcard]
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
  have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : 1 ≤ n := by omega
    have := congrArg (Nat.cast (R := ℝ)) h2
    push_cast [h1] at this
    exact this
  have hn_ge : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  nlinarith

/-- The oriented transitive tournament `u → v ↔ u.val < v.val` on `Fin n` is `(1 / 2)`-dense for
every `n ≥ 2`. -/
private theorem isDenseDigraph_tournament {n : ℕ} (hn : 2 ≤ n) :
    IsDenseDigraph (⟨fun u v : Fin n ↦ u.val < v.val⟩ : Digraph (Fin n)) (1 / 2) := by
  let D : Digraph (Fin n) := ⟨fun u v ↦ u.val < v.val⟩
  rw [isDenseDigraph_iff]
  refine ⟨fun v h ↦ lt_irrefl _ h, ?_⟩
  classical
  rw [digraphArcCount_eq_card_filter]
  let A := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1.val < p.2.val
  let B := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.2.val < p.1.val
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    exact lt_asymm (Finset.mem_filter.mp hpA).2 (Finset.mem_filter.mp hpB).2
  have hunion : A ∪ B = Finset.offDiag (Finset.univ : Finset (Fin n)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, A, B, ne_eq, Fin.ext_iff]
    omega
  have hcard_eq : B.card = A.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simpa [A, B] using (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      exact ⟨p.swap, by simpa [A, B] using (Finset.mem_filter.mp hp).2, Prod.swap_swap p⟩
  have h2A : 2 * A.card = n * (n - 1) := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard_eq, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h
    have hmul : n * n - n = n * (n - 1) := by rw [Nat.mul_sub_one]
    omega
  have hcast : (2 : ℝ) * (A.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : 1 ≤ n := by omega
    have := congrArg (Nat.cast (R := ℝ)) h2A
    push_cast [h1] at this
    exact this
  have hden : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    nlinarith
  have hA_eq : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ D.Adj p.1 p.2).card =
      A.card := rfl
  change (1 : ℝ) / 2 =
    (((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ D.Adj p.1 p.2).card : ℝ) /
      ((n : ℝ) * ((n : ℝ) - 1))
  rw [hA_eq, div_eq_div_iff (by norm_num) hden]
  linarith

/-- The complete `3`-uniform hypergraph on `Fin n` is `(1 / 12)`-dense for every `n ≥ 6`. -/
private theorem isDenseHypergraph_complete3 {n : ℕ} (hn : 6 ≤ n) :
    IsDenseHypergraph (TauCeti.UniformHypergraph.complete 3 (Fin n)) (1 / 12) := by
  rw [isDenseHypergraph_iff, TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
  have h6 : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    rw [show Nat.factorial 3 = 6 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one] at h
    linarith
  have hcast : (6 : ℝ) * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have h1 : 1 ≤ n := by omega
    have h2 : 2 ≤ n := by omega
    have := congrArg (Nat.cast (R := ℝ)) h6
    push_cast [h1, h2] at this
    exact this
  have hn_ge : (6 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hprod : (n : ℝ) ^ 3 / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    nlinarith [sq_nonneg ((n : ℝ) - 6)]
  linarith

/-! ### Max-CUT and `LAA-Cut` Witnesses (Theorems `ptas_0` and `MaxcutTime`) -/

/-- Joint non-vacuity witness for Theorem `ptas_0` (`laPtasCut_approx`) on `K_n` (`n = 1000^4`,
`δ = 1`, `ε = 1/2`), with guaranteed success probability at least `1 / 2`. -/
theorem laPtasCut_approx_nonvacuous :
    let G : SimpleGraph (Fin (1000 ^ 4)) := ⊤
    ∃ (s : ℕ) (a aHat : Fin (1000 ^ 4) → Bool),
      1 ≤ s ∧ maxCutCutVal G a = maxCutOpt G ∧
      (1 : ℝ) / 2 ≤
        ((laPtasCutPMF (s := s) G aHat (min ((1 : ℝ) / 2) 1 * 1 / 64)).toOuterMeasure
          {p | (1 - (1 : ℝ) / 2 - 8 * predictionError p.1 a aHat / (1 * (s : ℝ))) * maxCutOpt G ≤
                maxCutCutVal G p.2}).toReal := by
  intro G
  let n : ℕ := 1000 ^ 4
  have hn : 2 ≤ n := by norm_num [n]
  have hdense : IsDenseGraph G 1 := isDenseGraph_top hn
  obtain ⟨a, ha_opt⟩ := exists_maxCutOpt G
  let s : ℕ :=
    Nat.ceil (36 * Real.log n / (min (min ((1 : ℝ) / 2) 1 * 1 / 64) 1 ^ 2 * 1)) + 1
  refine ⟨s, a, fun _ ↦ false, by omega, ha_opt, ?_⟩
  have hs : 36 * Real.log n / (min (min ((1 : ℝ) / 2) 1 * 1 / 64) 1 ^ 2 * 1) ≤ (s : ℝ) := by
    have h1 := Nat.le_ceil
      (36 * Real.log n / (min (min ((1 : ℝ) / 2) 1 * 1 / 64) 1 ^ 2 * 1))
    have h2 : (Nat.ceil
        (36 * Real.log n / (min (min ((1 : ℝ) / 2) 1 * 1 / 64) 1 ^ 2 * 1)) : ℝ) ≤ (s : ℝ) := by
      dsimp only [s]; push_cast; linarith
    exact h1.trans h2
  have hn_round : 2 * Real.sqrt (3 * (n : ℝ) * Real.log n) ≤
      min ((1 : ℝ) / 2) 1 * 1 * (n : ℝ) / 16 := by
    have hlog := log_pow_four_le (M := 1000) (by norm_num)
    have hsq : Real.sqrt (3 * (n : ℝ) * Real.log n) ≤ 4 * (1000 : ℝ) ^ 3 := by
      calc
        Real.sqrt (3 * (n : ℝ) * Real.log n)
          ≤ Real.sqrt (3 * ((1000 ^ 4 : ℕ) : ℝ) * (4 * (1000 : ℝ))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog (by positivity))
        _ ≤ Real.sqrt ((4 * (1000 : ℝ) ^ 3) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 4 * (1000 : ℝ) ^ 3 := Real.sqrt_sq (by norm_num)
    rw [min_eq_left (by norm_num : (1 : ℝ) / 2 ≤ 1)]
    calc
      2 * Real.sqrt (3 * (n : ℝ) * Real.log n)
        ≤ 2 * (4 * (1000 : ℝ) ^ 3) := by linarith
      _ ≤ 1 / 2 * 1 * (n : ℝ) / 16 := by norm_num [n]
  have hn_parity : 32 ≤ min ((1 : ℝ) / 2) 1 * 1 * (n : ℝ) ^ 2 := by
    rw [min_eq_left (by norm_num : (1 : ℝ) / 2 ≤ 1)]
    norm_num [n]
  have hmain := laPtasCut_approx hn G hdense zero_lt_one (by norm_num) a (fun _ ↦ false) ha_opt
    hs hn_round hn_parity
  have hprob : (1 : ℝ) / 2 ≤ 1 - 3 / (n : ℝ) ^ 2 := by norm_num [n]
  exact hprob.trans hmain

/-- Joint non-vacuity witness for Theorem `MaxcutTime` (`laaCut_guarantee`) on `K_n` (`n = 1000^4`,
`δ = 1`, `ε = 1/2`), proving simultaneous `(1/2)`-consistency, smoothness, `0.878`-robustness,
and joint approximation with strictly positive success probability `p ≥ 1 / 4`. -/
theorem laaCut_guarantee_nonvacuous :
    let G : SimpleGraph (Fin (1000 ^ 4)) := ⊤
    ∃ (s k : ℕ) (_ : NeZero k) (a : Fin (1000 ^ 4) → Bool),
      1 ≤ s ∧ 1 ≤ k ∧ maxCutCutVal G a = maxCutOpt G ∧
      let ε' : ℝ := min ((1 : ℝ) / 2) 1 * 1 / 64
      let μ := laaCutMeasure (s := s) (k := k) G ε'
      let val : (Fin (1000 ^ 4) → Bool) → LaaCutSpace (1000 ^ 4) s k → ℝ :=
        fun _ ω ↦ laaCutVal G ω
      let p : ℝ := 1 - 3 / ((1000 ^ 4 : ℕ) : ℝ) ^ 2 - Real.exp (-gwSuccessProb * (k : ℝ))
      let γ : ℝ → ℝ := fun e ↦ 1 - (1 : ℝ) / 2 - 8 * e / (1 * (s : ℝ))
      (1 : ℝ) / 4 ≤ p ∧
      IsConsistent μ val a (maxCutOpt G) (1 - (1 : ℝ) / 2) p ∧
      IsSmoothApprox μ val (laaCutErr a) (maxCutOpt G) γ p ∧
      IsRobust μ val (maxCutOpt G) 0.878 p := by
  intro G
  let n : ℕ := 1000 ^ 4
  have hn : 2 ≤ n := by norm_num [n]
  have hdense : IsDenseGraph G 1 := isDenseGraph_top hn
  obtain ⟨a, ha_opt⟩ := exists_maxCutOpt G
  let s : ℕ :=
    Nat.ceil (36 * Real.log n / (min (min ((1 : ℝ) / 2) 1 * 1 / 64) 1 ^ 2 * 1)) + 1
  let k : ℕ := Nat.ceil (1 / gwSuccessProb) + 1
  have hk_nz : NeZero k := ⟨by positivity⟩
  refine ⟨s, k, hk_nz, a, by omega, by omega, ha_opt, ?_⟩
  have hs : 36 * Real.log n / (min (min ((1 : ℝ) / 2) 1 * 1 / 64) 1 ^ 2 * 1) ≤ (s : ℝ) := by
    have h1 := Nat.le_ceil
      (36 * Real.log n / (min (min ((1 : ℝ) / 2) 1 * 1 / 64) 1 ^ 2 * 1))
    have h2 : (Nat.ceil
        (36 * Real.log n / (min (min ((1 : ℝ) / 2) 1 * 1 / 64) 1 ^ 2 * 1)) : ℝ) ≤ (s : ℝ) := by
      dsimp only [s]; push_cast; linarith
    exact h1.trans h2
  have hn_round : 2 * Real.sqrt (3 * (n : ℝ) * Real.log n) ≤
      min ((1 : ℝ) / 2) 1 * 1 * (n : ℝ) / 16 := by
    have hlog := log_pow_four_le (M := 1000) (by norm_num)
    have hsq : Real.sqrt (3 * (n : ℝ) * Real.log n) ≤ 4 * (1000 : ℝ) ^ 3 := by
      calc
        Real.sqrt (3 * (n : ℝ) * Real.log n)
          ≤ Real.sqrt (3 * ((1000 ^ 4 : ℕ) : ℝ) * (4 * (1000 : ℝ))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog (by positivity))
        _ ≤ Real.sqrt ((4 * (1000 : ℝ) ^ 3) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 4 * (1000 : ℝ) ^ 3 := Real.sqrt_sq (by norm_num)
    rw [min_eq_left (by norm_num : (1 : ℝ) / 2 ≤ 1)]
    calc
      2 * Real.sqrt (3 * (n : ℝ) * Real.log n)
        ≤ 2 * (4 * (1000 : ℝ) ^ 3) := by linarith
      _ ≤ 1 / 2 * 1 * (n : ℝ) / 16 := by norm_num [n]
  have hn_parity : 32 ≤ min ((1 : ℝ) / 2) 1 * 1 * (n : ℝ) ^ 2 := by
    rw [min_eq_left (by norm_num : (1 : ℝ) / 2 ≤ 1)]
    norm_num [n]
  have hmain := laaCut_guarantee (k := k) hn G hdense zero_lt_one (by norm_num) a ha_opt hs
    hn_round hn_parity
  have hk_ge : 1 / gwSuccessProb ≤ (k : ℝ) := by
    have h1 := Nat.le_ceil (1 / gwSuccessProb)
    have h2 : (Nat.ceil (1 / gwSuccessProb) : ℝ) ≤ (k : ℝ) := by dsimp only [k]; push_cast; linarith
    exact h1.trans h2
  have hgk : 1 ≤ gwSuccessProb * (k : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hk_ge gwSuccessProb_pos.le
    rwa [mul_one_div_cancel gwSuccessProb_pos.ne'] at h
  have hexp_k : Real.exp (-gwSuccessProb * (k : ℝ)) ≤ 1 / 2 := by
    have hle : -gwSuccessProb * (k : ℝ) ≤ -1 := by linarith
    exact (Real.exp_le_exp.mpr hle).trans exp_neg_one_le_half
  have hp_ge : (1 : ℝ) / 4 ≤ 1 - 3 / (n : ℝ) ^ 2 - Real.exp (-gwSuccessProb * (k : ℝ)) := by
    have h3 : 3 / (n : ℝ) ^ 2 ≤ 1 / 4 := by norm_num [n]
    linarith
  exact ⟨hp_ge, hmain.1, hmain.2.1, hmain.2.2.1⟩

/-! ### General PIP & `k`-Densest Subgraph Witnesses (Theorems `general_theorem`,
`general-fixed-time`, and Section 5.4) -/

/-- Joint non-vacuity witness for `laPtas_approx`, `laPtasFixedError_approx_feasible`,
`laaGeneral_guarantee`, and `laPtas_densestSubgraph_approx` on the constrained smooth degree-2 PIP
`densestSubgraphPIP (⊤ : SimpleGraph (Fin n)) (n / 2)` (`n = 200000^4`, `m = 1`, `c = 1`, `d = 2`,
`γ = 1/2`, `δ = 1`, `ε = 1/2`, `f = 4`). -/
theorem laPtas_densestSubgraph_and_general_nonvacuous :
    let k : ℕ := (200000 ^ 4) / 2
    let G : SimpleGraph (Fin (200000 ^ 4)) := ⊤
    let P := densestSubgraphPIP G k
    ∃ (s T : ℕ) (a aHat : Fin (200000 ^ 4) → Bool),
      1 ≤ s ∧ P.IsFeasibleSol a ∧ P.evalObj a = P.optValue ∧
      let ε_pip : ℝ := ((1 : ℝ) / 2) ^ 2 * 1 * ((1 : ℝ) / 2) / 8
      (1 : ℝ) / 2 ≤
        ((laPtasPMF (s := s) P 1 (laPtasEps 1 ε_pip 2) 2 T 4 aHat).toOuterMeasure
          {q | ∃ z' : Fin (200000 ^ 4) → Bool,
                P.IsFeasibleSol z' ∧
                (1 - (1 : ℝ) / 2 - 16 * Real.exp 1 *
                  (predictionError q.1 a aHat / (((1 : ℝ) / 2) ^ 2 * 1 * (s : ℝ)))) *
                  densestSubgraphOpt G k ≤ densestSubgraphVal G z'}).toReal ∧
      (1 : ℝ) / 2 ≤
        ((laPtasFixedErrorPMF (s := s) P 1 (laPtasEps 1 ε_pip 2) 2 T
          (fun S ↦ predictionError S a aHat) aHat).toOuterMeasure
          {q | let tol := (ε_pip + 4 * 1 * Real.exp 1 * (2 : ℝ) * ((2 : ℝ) - 1) *
                  (predictionError q.1 a aHat / (s : ℝ))) * ((200000 ^ 4 : ℕ) : ℝ) ^ 2
               P.optValue - tol ≤ P.evalObj q.2 ∧
               ∀ j : Fin 1, P.lower j - tol ≤ MvPolynomial.eval (vecToReal q.2) (P.constr j) ∧
                 MvPolynomial.eval (vecToReal q.2) (P.constr j) ≤ P.upper j + tol}).toReal ∧
      (1 : ℝ) / 2 ≤
        (laaGeneralMeasure (s := s) P 1 (laPtasEps 1 ε_pip 2) 2 T 4 (Measure.dirac ()) aHat).real
          {ω | max (P.optValue -
                  (ε_pip + 4 * 1 * Real.exp 1 * (2 : ℝ) * ((2 : ℝ) - 1) *
                    (laaGeneralErr a aHat ω / (s : ℝ))) * ((200000 ^ 4 : ℕ) : ℝ) ^ 2)
                (((1 : ℝ) / 2) * P.optValue) ≤
              laaGeneralVal P (fun _ : Unit ↦ ((1 : ℝ) / 2) * P.optValue) ω} := by
  intro k G P
  let n : ℕ := 200000 ^ 4
  have hn : 2 ≤ n := by norm_num [n]
  have hk2 : 2 ≤ k := by norm_num [k]
  have hkn : k ≤ n := by norm_num [k, n]
  have hdense : IsDenseGraph G 1 := isDenseGraph_top hn
  obtain ⟨a, ha_feas, ha_opt⟩ := P.exists_optSol (isFeasible_densestSubgraphPIP G hkn)
  have ha_val : densestSubgraphVal G a = densestSubgraphOpt G k := by
    rw [← evalObj_densestSubgraphPIP G k a, densestSubgraphOpt_eq G k]
    exact ha_opt
  set ε_pip : ℝ := ((1 : ℝ) / 2) ^ 2 * 1 * ((1 : ℝ) / 2) / 8
  have hε_pip : 0 < ε_pip := by norm_num [ε_pip]
  have hβc : 2 * Real.exp 1 ≤ (8 : ℝ) := by linarith [exp_one_le_four_w]
  obtain ⟨T, hT0, _⟩ := exists_binarySearchSteps (n := n) (d := 2) hn (by norm_num)
    (c := 1) le_rfl (ε := ε_pip) (by norm_num [ε_pip, n])
  let s : ℕ :=
    Nat.ceil (6 * ((4 : ℝ) + 1) * (2 : ℝ) * 8 * Real.log n /
      min (laPtasEps 1 ε_pip 2) (laPtasEps 1 ε_pip 2 ^ 2)) + 1
  refine ⟨s, T, a, fun _ ↦ false, by omega, ha_feas, ha_opt, ?_⟩
  have hs : 6 * ((4 : ℝ) + 1) * (2 : ℝ) * 8 * Real.log n /
      min (laPtasEps 1 ε_pip 2) (laPtasEps 1 ε_pip 2 ^ 2) ≤ (s : ℝ) := by
    have h1 := Nat.le_ceil (6 * ((4 : ℝ) + 1) * (2 : ℝ) * 8 * Real.log n /
      min (laPtasEps 1 ε_pip 2) (laPtasEps 1 ε_pip 2 ^ 2))
    have h2 : (Nat.ceil (6 * ((4 : ℝ) + 1) * (2 : ℝ) * 8 * Real.log n /
        min (laPtasEps 1 ε_pip 2) (laPtasEps 1 ε_pip 2 ^ 2)) : ℝ) ≤ (s : ℝ) := by
      dsimp only [s]; push_cast; linarith
    exact h1.trans h2
  have hf_bound : 2 * ((1 : ℝ) + 1) * ((n : ℝ) + 4) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (4 + 1) := by
    norm_num [n]
  have hT : 4 * Real.exp 1 * (n : ℝ) ^ 2 / (2 : ℝ) ^ T ≤ ε_pip * (n : ℝ) ^ 2 / 4 := by
    simpa only [mul_one] using hT0
  have hn_round : (2 * Real.exp 1 * Real.sqrt (4 : ℕ)) * (2 : ℝ) *
      (n : ℝ) ^ ((2 : ℝ) - 1 / 2) * Real.sqrt (Real.log n) ≤ ε_pip * (n : ℝ) ^ 2 / 4 := by
    have hsq4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hr := pow_four_round_le (M := 200000) (d := 2) (by norm_num) (by norm_num)
    have hcoef : (2 * Real.exp 1 * Real.sqrt (4 : ℕ)) * (2 : ℝ) ≤ 32 := by
      rw [hsq4]; linarith [exp_one_le_four_w]
    have h1 : (2 * Real.exp 1 * Real.sqrt (4 : ℕ)) * (2 : ℝ) *
        ((n : ℝ) ^ ((2 : ℝ) - 1 / 2) * Real.sqrt (Real.log n)) ≤
        32 * (2 * (200000 : ℝ) ^ (4 * 2 - 1)) :=
      mul_le_mul hcoef hr (by positivity) (by norm_num)
    have h2 : 32 * (2 * (200000 : ℝ) ^ (4 * 2 - 1)) ≤ ε_pip * (n : ℝ) ^ 2 / 4 := by
      norm_num [ε_pip, n]
    linarith [h1.trans h2]
  have hn_repair : (Real.sqrt ((4 : ℝ) * (n : ℝ) * Real.log n) + 1) * (n : ℝ) ≤
      ((1 : ℝ) / 2) ^ 2 * 1 * ((1 : ℝ) / 2) * (n : ℝ) ^ 2 / 8 := by
    have hlog := log_pow_four_le (M := 200000) (by norm_num)
    have hsq : Real.sqrt ((4 : ℝ) * (n : ℝ) * Real.log n) ≤ 4 * (200000 : ℝ) ^ 3 := by
      calc
        Real.sqrt ((4 : ℝ) * (n : ℝ) * Real.log n)
          ≤ Real.sqrt ((4 : ℝ) * ((200000 ^ 4 : ℕ) : ℝ) * (4 * (200000 : ℝ))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog (by positivity))
        _ ≤ Real.sqrt ((4 * (200000 : ℝ) ^ 3) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 4 * (200000 : ℝ) ^ 3 := Real.sqrt_sq (by norm_num)
    have hmul : (Real.sqrt ((4 : ℝ) * (n : ℝ) * Real.log n) + 1) * (n : ℝ) ≤
        (4 * (200000 : ℝ) ^ 3 + 1) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact hmul.trans (by norm_num [n])
  have hn_parity : 2 * ((1 : ℝ) / 2) + 32 * Real.exp 1 / ((1 : ℝ) / 2) ≤
      ((1 : ℝ) / 2) ^ 2 * 1 * ((1 : ℝ) / 2) * (n : ℝ) := by
    have he := exp_one_le_four_w
    have hn_eq : (n : ℝ) = (200000 : ℝ) ^ 4 := by norm_num [n]
    rw [hn_eq]
    linarith [show (257 : ℝ) ≤ (1 / 2) ^ 2 * 1 * (1 / 2) * (200000 : ℝ) ^ 4 by norm_num]
  have hds := laPtas_densestSubgraph_approx (f := 4) hn hk2 hkn (by norm_num) (by omega) G
    (γ := 1 / 2) (by norm_num) (by norm_num [k, n]) hdense zero_lt_one (by norm_num) (by norm_num)
    a (fun _ ↦ false) ha_feas ha_val (by norm_num) hβc hf_bound hs hT hn_round hn_repair hn_parity
  have hfail_half : pipFailBound n 1 2 4 ≤ 1 / 2 := by
    rw [pipFailBound_eq]
    norm_num [n]
  have hT_pip : 4 * (1 : ℝ) * Real.exp 1 * (n : ℝ) ^ 2 / (2 : ℝ) ^ T ≤ ε_pip * (n : ℝ) ^ 2 / 4 := by
    simpa only [mul_one] using hT
  have hround_pip : (2 * (1 : ℝ) * Real.exp 1 * Real.sqrt (4 : ℕ)) * ((2 : ℕ) : ℝ) *
      (n : ℝ) ^ (((2 : ℕ) : ℝ) - 1 / 2) * Real.sqrt (Real.log n) ≤ ε_pip * (n : ℝ) ^ 2 / 4 := by
    simpa only [mul_one, Nat.cast_ofNat] using hn_round
  have hfe := laPtasFixedError_approx_feasible (f := 4) hn (by norm_num) (by omega) zero_le_one
    (by norm_num) (by linarith : 2 * (1 : ℝ) * Real.exp 1 ≤ 8) hε_pip P
    (isSmoothPIP_densestSubgraphPIP (by omega) G k) a (fun _ ↦ false) ha_feas ha_opt hs
    hT_pip hround_pip
  have hALG : 1 - (0 : ℝ) ≤
      (Measure.dirac ()).real
        {ω : Unit | ((1 : ℝ) / 2) * P.optValue ≤ ((1 : ℝ) / 2) * P.optValue} := by
    have : {ω : Unit | ((1 : ℝ) / 2) * P.optValue ≤ ((1 : ℝ) / 2) * P.optValue} = Set.univ := by
      ext _; simp
    rw [this]
    simp [Measure.real]
  have hgen := laaGeneral_guarantee (f := 4) hn (by norm_num) (by omega) zero_le_one
    (by norm_num) (by linarith : 2 * (1 : ℝ) * Real.exp 1 ≤ 8) hε_pip P
    (isSmoothPIP_densestSubgraphPIP (by omega) G k) a (fun _ ↦ false) ha_feas ha_opt
    (Measure.dirac ()) (fun _ : Unit ↦ ((1 : ℝ) / 2) * P.optValue) hALG hs
    hT_pip hround_pip
  exact ⟨hds, by simpa only [Nat.cast_ofNat] using (by linarith : (1 : ℝ) / 2 ≤ _),
    by simpa only [Nat.cast_ofNat] using (by linarith : (1 : ℝ) / 2 ≤ _)⟩

/-! ### Application 1 Witness: Dense `Max-2-SAT` -/

/-- Joint non-vacuity witness for `laPtas_maxKSat_approx` on the dense `2`-SAT formula containing
all `n.choose 2` positive `2`-clauses (`n = 500000^4`, `k = 2`, `δ = 1/4`, `ε = 1/2`, `f = 4`). -/
theorem laPtas_maxKSat_approx_nonvacuous :
    let F : KSatFormula 2 (500000 ^ 4) := allPos2Sat (500000 ^ 4)
    ∃ (s T : ℕ) (a aHat : Fin (500000 ^ 4) → Bool),
      1 ≤ s ∧ IsDenseKSat F (1 / 4) ∧ maxKSatVal F a = maxKSatOpt F ∧
      let c : ℝ := ((2 : ℝ) + 1) * (2 : ℝ) ^ 2
      (1 : ℝ) / 2 ≤
        ((laPtasPMF (s := s) (maxKSatPIP F) c (laPtasEps c ((1 / 4) * (1 / 2) / 4) 2) 2 T 4
          aHat).toOuterMeasure
          {q | (1 - (1 : ℝ) / 2 - 16 * c * Real.exp 1 * (2 : ℝ) * ((2 : ℝ) - 1) *
                  (predictionError q.1 a aHat / ((1 / 4 : ℝ) * (s : ℝ)))) * maxKSatOpt F ≤
                maxKSatVal F q.2}).toReal := by
  intro F
  let n : ℕ := 500000 ^ 4
  have hn : 2 ≤ n := by norm_num [n]
  have hdense : IsDenseKSat F (1 / 4) := isDenseKSat_allPos2 hn
  obtain ⟨a, _, ha_opt⟩ := (maxKSatPIP F).exists_optSol (isFeasible_maxKSatPIP F)
  have ha_val : maxKSatVal F a = maxKSatOpt F := by
    rw [← evalObj_maxKSatPIP, maxKSatOpt_eq]
    exact ha_opt
  set c : ℝ := ((2 : ℝ) + 1) * (2 : ℝ) ^ 2
  set ε_pip : ℝ := (1 / 4 : ℝ) * (1 / 2) / 4
  have hc_ge1 : 1 ≤ c := by norm_num [c]
  obtain ⟨T, hT, _⟩ := exists_binarySearchSteps (n := n) (d := 2) hn (by norm_num)
    hc_ge1 (ε := ε_pip) (by norm_num [ε_pip, n])
  let s : ℕ :=
    Nat.ceil (6 * ((4 : ℝ) + 1) * (2 : ℝ) * 96 * Real.log n /
      min (laPtasEps c ε_pip 2) (laPtasEps c ε_pip 2 ^ 2)) + 1
  refine ⟨s, T, a, fun _ ↦ false, by omega, hdense, ha_val, ?_⟩
  have hs : 6 * ((4 : ℝ) + 1) * (2 : ℝ) * 96 * Real.log n /
      min (laPtasEps c ε_pip 2) (laPtasEps c ε_pip 2 ^ 2) ≤ (s : ℝ) := by
    have h1 := Nat.le_ceil (6 * ((4 : ℝ) + 1) * (2 : ℝ) * 96 * Real.log n /
      min (laPtasEps c ε_pip 2) (laPtasEps c ε_pip 2 ^ 2))
    have h2 : (Nat.ceil (6 * ((4 : ℝ) + 1) * (2 : ℝ) * 96 * Real.log n /
        min (laPtasEps c ε_pip 2) (laPtasEps c ε_pip 2 ^ 2)) : ℝ) ≤ (s : ℝ) := by
      dsimp only [s]; push_cast; linarith
    exact h1.trans h2
  have hn_round : (2 * c * Real.exp 1 * Real.sqrt (4 : ℕ)) * (2 : ℝ) *
      (n : ℝ) ^ ((2 : ℝ) - 1 / 2) * Real.sqrt (Real.log n) ≤ ε_pip * (n : ℝ) ^ 2 / 4 := by
    have hsq4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hr := pow_four_round_le (M := 500000) (d := 2) (by norm_num) (by norm_num)
    have hcoef : (2 * c * Real.exp 1 * Real.sqrt (4 : ℕ)) * (2 : ℝ) ≤ 384 := by
      rw [hsq4]; dsimp only [c]; linarith [exp_one_le_four_w]
    have h1 : (2 * c * Real.exp 1 * Real.sqrt (4 : ℕ)) * (2 : ℝ) *
        ((n : ℝ) ^ ((2 : ℝ) - 1 / 2) * Real.sqrt (Real.log n)) ≤
        384 * (2 * (500000 : ℝ) ^ (4 * 2 - 1)) :=
      mul_le_mul hcoef hr (by positivity) (by norm_num)
    have h2 : 384 * (2 * (500000 : ℝ) ^ (4 * 2 - 1)) ≤ ε_pip * (n : ℝ) ^ 2 / 4 := by
      norm_num [ε_pip, n]
    linarith [h1.trans h2]
  have hβc : 2 * (((2 : ℝ) + 1) * (2 : ℝ) ^ 2) * Real.exp 1 ≤ 96 := by
    linarith [exp_one_le_four_w]
  exact laPtas_maxKSat_approx (k := 2) (f := 4) (by norm_num) hn (by norm_num) (by omega) F
    hdense (by norm_num) (by norm_num) (by norm_num [n]) a (fun _ ↦ false) ha_val
    (by norm_num) hβc (by norm_num [n]) hs hT hn_round

/-! ### Application 2 Witness: Dense Oriented `Max-DICUT` -/

/-- Joint non-vacuity witness for `laPtas_maxDicut_approx` on the oriented transitive tournament
`D = ⟨fun u v ↦ u.val < v.val⟩` (`n = 100000^4`, `c = 1`, `δ = 1/2`, `ε = 1/2`, `f = 4`),
witnessing the paper's exact `32 e` constant (`main.tex:704`). -/
theorem laPtas_maxDicut_approx_nonvacuous :
    let D : Digraph (Fin (100000 ^ 4)) := ⟨fun u v ↦ u.val < v.val⟩
    ∃ (s T : ℕ) (a aHat : Fin (100000 ^ 4) → Bool),
      1 ≤ s ∧ IsDenseDigraph D (1 / 2) ∧ IsSmooth 1 2 (maxDicutPoly D) ∧
      maxDicutVal D a = maxDicutOpt D ∧
      (1 : ℝ) / 2 ≤
        ((laPtasPMF (s := s) (maxDicutPIP D) 1 (laPtasEps 1 ((1 / 2) * (1 / 2) / 8) 2) 2 T 4
          aHat).toOuterMeasure
          {q | (1 - (1 : ℝ) / 2 - 32 * 1 * Real.exp 1 *
                  (predictionError q.1 a aHat / ((1 / 2 : ℝ) * (s : ℝ)))) * maxDicutOpt D ≤
                maxDicutVal D q.2}).toReal := by
  intro D
  let n : ℕ := 100000 ^ 4
  have hn : 2 ≤ n := by norm_num [n]
  have hsm : IsSmooth 1 2 (maxDicutPoly D) :=
    isSmooth_maxDicutPoly_oriented D fun u v h1 h2 ↦ lt_asymm h1 h2
  have hdense : IsDenseDigraph D (1 / 2) := isDenseDigraph_tournament hn
  obtain ⟨a, _, ha_opt⟩ := (maxDicutPIP D).exists_optSol (isFeasible_maxDicutPIP D)
  have ha_val : maxDicutVal D a = maxDicutOpt D := by
    rw [← evalObj_maxDicutPIP, maxDicutOpt_eq]
    exact ha_opt
  set ε_pip : ℝ := (1 / 2 : ℝ) * (1 / 2) / 8
  obtain ⟨T, hT, _⟩ := exists_binarySearchSteps (n := n) (d := 2) hn (by norm_num)
    (c := 1) le_rfl (ε := ε_pip) (by norm_num [ε_pip, n])
  let s : ℕ :=
    Nat.ceil (6 * ((4 : ℝ) + 1) * (2 : ℝ) * 8 * Real.log n /
      min (laPtasEps 1 ε_pip 2) (laPtasEps 1 ε_pip 2 ^ 2)) + 1
  refine ⟨s, T, a, fun _ ↦ false, by omega, hdense, hsm, ha_val, ?_⟩
  have hs : 6 * ((4 : ℝ) + 1) * (2 : ℝ) * 8 * Real.log n /
      min (laPtasEps 1 ε_pip 2) (laPtasEps 1 ε_pip 2 ^ 2) ≤ (s : ℝ) := by
    have h1 := Nat.le_ceil (6 * ((4 : ℝ) + 1) * (2 : ℝ) * 8 * Real.log n /
      min (laPtasEps 1 ε_pip 2) (laPtasEps 1 ε_pip 2 ^ 2))
    have h2 : (Nat.ceil (6 * ((4 : ℝ) + 1) * (2 : ℝ) * 8 * Real.log n /
        min (laPtasEps 1 ε_pip 2) (laPtasEps 1 ε_pip 2 ^ 2)) : ℝ) ≤ (s : ℝ) := by
      dsimp only [s]; push_cast; linarith
    exact h1.trans h2
  have hn_round : (2 * (1 : ℝ) * Real.exp 1 * Real.sqrt (4 : ℕ)) * (2 : ℝ) *
      (n : ℝ) ^ ((2 : ℝ) - 1 / 2) * Real.sqrt (Real.log n) ≤ ε_pip * (n : ℝ) ^ 2 / 4 := by
    have hsq4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hr := pow_four_round_le (M := 100000) (d := 2) (by norm_num) (by norm_num)
    have hcoef : (2 * (1 : ℝ) * Real.exp 1 * Real.sqrt (4 : ℕ)) * (2 : ℝ) ≤ 32 := by
      rw [hsq4]; linarith [exp_one_le_four_w]
    have h1 : (2 * (1 : ℝ) * Real.exp 1 * Real.sqrt (4 : ℕ)) * (2 : ℝ) *
        ((n : ℝ) ^ ((2 : ℝ) - 1 / 2) * Real.sqrt (Real.log n)) ≤
        32 * (2 * (100000 : ℝ) ^ (4 * 2 - 1)) :=
      mul_le_mul hcoef hr (by positivity) (by norm_num)
    have h2 : 32 * (2 * (100000 : ℝ) ^ (4 * 2 - 1)) ≤ ε_pip * (n : ℝ) ^ 2 / 4 := by
      norm_num [ε_pip, n]
    linarith [h1.trans h2]
  have hn_parity : 128 * (1 : ℝ) * Real.exp 1 ≤ (1 / 2 : ℝ) * (1 / 2) * (n : ℝ) ^ 2 := by
    have he := exp_one_le_four_w
    have hn_eq : (n : ℝ) = (100000 : ℝ) ^ 4 := by norm_num [n]
    rw [hn_eq]
    linarith [show (512 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 2) * ((100000 : ℝ) ^ 4) ^ 2 by norm_num]
  exact laPtas_maxDicut_approx (f := 4) hn (by norm_num) (by omega) D zero_le_one hsm hdense
    (by norm_num) (by norm_num) a (fun _ ↦ false) ha_val (by norm_num)
    (by linarith [exp_one_le_four_w]) (by norm_num [n]) hs hT hn_round hn_parity

/-! ### Application 3 Witness: Dense `Max-HYPERCUT(3)` -/

/-- Joint non-vacuity witness for `laPtas_maxHypercut_approx` on the complete `3`-uniform
hypergraph `TauCeti.UniformHypergraph.complete 3 (Fin n)` (`n = 500000^4`, `δ = 1/12`, `ε = 1/2`,
`f = 5`). -/
theorem laPtas_maxHypercut_approx_nonvacuous :
    let H : TauCeti.UniformHypergraph 3 (Fin (500000 ^ 4)) :=
      TauCeti.UniformHypergraph.complete 3 (Fin (500000 ^ 4))
    ∃ (s T : ℕ) (a aHat : Fin (500000 ^ 4) → Bool),
      1 ≤ s ∧ IsDenseHypergraph H (1 / 12) ∧ maxHypercutVal H a = maxHypercutOpt H ∧
      (1 : ℝ) / 2 ≤
        ((laPtasPMF (s := s) (maxHypercutPIP H) 2 (laPtasEps 2 ((1 / 12) * (1 / 2) / 2) 3) 3 T 5
          aHat).toOuterMeasure
          {q | (1 - (1 : ℝ) / 2 - 16 * Real.exp 1 * (3 : ℝ) * ((3 : ℝ) - 1) *
                  (predictionError q.1 a aHat / ((1 / 12 : ℝ) * (s : ℝ)))) * maxHypercutOpt H ≤
                maxHypercutVal H q.2}).toReal := by
  intro H
  let n : ℕ := 500000 ^ 4
  have hn : 2 ≤ n := by norm_num [n]
  have hdense : IsDenseHypergraph H (1 / 12) := isDenseHypergraph_complete3 (by norm_num [n])
  obtain ⟨a, _, ha_opt⟩ := (maxHypercutPIP H).exists_optSol (isFeasible_maxHypercutPIP H)
  have ha_val : maxHypercutVal H a = maxHypercutOpt H := by
    rw [← evalObj_maxHypercutPIP (by norm_num), maxHypercutOpt_eq]
    exact ha_opt
  set ε_pip : ℝ := (1 / 12 : ℝ) * (1 / 2) / 2
  obtain ⟨T, hT0, _⟩ := exists_binarySearchSteps (n := n) (d := 3) hn (by norm_num)
    (c := 2) (by norm_num) (ε := ε_pip) (by norm_num [ε_pip, n])
  let s : ℕ :=
    Nat.ceil (6 * ((5 : ℝ) + 1) * (3 : ℝ) * 16 * Real.log n /
      min (laPtasEps 2 ε_pip 3) (laPtasEps 2 ε_pip 3 ^ 2)) + 1
  refine ⟨s, T, a, fun _ ↦ false, by omega, hdense, ha_val, ?_⟩
  have hs : 6 * ((5 : ℝ) + 1) * (3 : ℝ) * 16 * Real.log n /
      min (laPtasEps 2 ε_pip 3) (laPtasEps 2 ε_pip 3 ^ 2) ≤ (s : ℝ) := by
    have h1 := Nat.le_ceil (6 * ((5 : ℝ) + 1) * (3 : ℝ) * 16 * Real.log n /
      min (laPtasEps 2 ε_pip 3) (laPtasEps 2 ε_pip 3 ^ 2))
    have h2 : (Nat.ceil (6 * ((5 : ℝ) + 1) * (3 : ℝ) * 16 * Real.log n /
        min (laPtasEps 2 ε_pip 3) (laPtasEps 2 ε_pip 3 ^ 2)) : ℝ) ≤ (s : ℝ) := by
      dsimp only [s]; push_cast; linarith
    exact h1.trans h2
  have hT : 8 * Real.exp 1 * (n : ℝ) ^ 3 / (2 : ℝ) ^ T ≤ ε_pip * (n : ℝ) ^ 3 / 4 := by
    linarith
  have hn_round : (4 * Real.exp 1 * Real.sqrt (5 : ℕ)) * (3 : ℝ) *
      (n : ℝ) ^ ((3 : ℝ) - 1 / 2) * Real.sqrt (Real.log n) ≤ ε_pip * (n : ℝ) ^ 3 / 4 := by
    have hsq5 : Real.sqrt ((5 : ℕ) : ℝ) ≤ 5 := by
      calc
        Real.sqrt ((5 : ℕ) : ℝ) ≤ Real.sqrt ((5 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 5 := Real.sqrt_sq (by norm_num)
    have hr := pow_four_round_le (M := 500000) (d := 3) (by norm_num) (by norm_num)
    have hcoef : (4 * Real.exp 1 * Real.sqrt (5 : ℕ)) * (3 : ℝ) ≤ 240 := by
      have he := exp_one_le_four_w
      have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith [Real.sqrt_nonneg ((5 : ℕ) : ℝ)]
    have h1 : (4 * Real.exp 1 * Real.sqrt (5 : ℕ)) * (3 : ℝ) *
        ((n : ℝ) ^ ((3 : ℝ) - 1 / 2) * Real.sqrt (Real.log n)) ≤
        240 * (2 * (500000 : ℝ) ^ (4 * 3 - 1)) :=
      mul_le_mul hcoef hr (by positivity) (by norm_num)
    have h2 : 240 * (2 * (500000 : ℝ) ^ (4 * 3 - 1)) ≤ ε_pip * (n : ℝ) ^ 3 / 4 := by
      norm_num [ε_pip, n]
    linarith [h1.trans h2]
  exact laPtas_maxHypercut_approx (d := 3) (f := 5) (by norm_num) hn (by norm_num) (by omega) H
    hdense (by norm_num) (by norm_num) a (fun _ ↦ false) ha_val (by norm_num)
    (by linarith [exp_one_le_four_w]) (by norm_num [n]) hs hT hn_round

/-! ### Running-Time Bounds Witness -/

/-- Joint non-vacuity witness for all four running-time theorems (`laPtasCut_runtime`,
`laaCut_runtime`, `laPtas_runtime`, and `laaGeneral_runtime`) using the concrete solver bounds
`T_LP v r = (max v r : ℝ) ^ (5/2)` and `T_GW n = n ^ (7/2)`. -/
theorem runtime_bounds_nonvacuous :
    let T_LP : ℕ → ℕ → ℝ := fun v r ↦ (max v r : ℝ) ^ ((5 : ℝ) / 2)
    let T_GW : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((7 : ℝ) / 2)
    ∃ T : ℕ,
      ((8 + 1 : ℕ) : ℝ) * T_LP 16 (2 * 16) ≤ 12 * 1 * (16 : ℝ) ^ ((7 : ℝ) / 2) ∧
      ((8 + 1 : ℕ) : ℝ) * T_LP 16 (2 * 16) + T_GW 16 ≤
        (12 * 1 + 1) * (16 : ℝ) ^ ((7 : ℝ) / 2) ∧
      ((8 + 1 : ℕ) : ℝ) * (T : ℝ) * T_LP 16 (4 * (1 + 1) * 16 ^ (2 - 1)) ≤
        64 * 1 * 12 * (16 : ℝ) * Real.log (1 * (16 : ℝ) ^ 2) *
          (((1 : ℝ) + 1) * (16 : ℝ) ^ (2 - 1)) ^ ((5 : ℝ) / 2) ∧
      max (((8 + 1 : ℕ) : ℝ) * (T : ℝ) * T_LP 16 (4 * (1 + 1) * 16 ^ (2 - 1))) (T_GW 16) ≤
        max (64 * 1 * 12 * (16 : ℝ) * Real.log (1 * (16 : ℝ) ^ 2) *
          (((1 : ℝ) + 1) * (16 : ℝ) ^ (2 - 1)) ^ ((5 : ℝ) / 2)) (T_GW 16) := by
  intro T_LP T_GW
  obtain ⟨T, _, hT_log⟩ := exists_binarySearchSteps (n := 16) (d := 2) (by norm_num) (by norm_num)
    (c := 1) le_rfl (ε := 1 / 2) (by norm_num)
  have hLP : ∀ v r : ℕ, T_LP v r ≤ (1 : ℝ) * (max v r : ℝ) ^ ((5 : ℝ) / 2) := fun v r ↦ by
    dsimp only [T_LP]; rw [one_mul]
  have hGW : T_GW 16 ≤ (1 : ℝ) * ((16 : ℕ) : ℝ) ^ ((7 : ℝ) / 2) := by
    dsimp only [T_GW]; rw [one_mul]
  have h1 := laPtasCut_runtime (n := 16) (s := 8) (by norm_num) (by norm_num) T_LP zero_le_one hLP
  have h2 := laaCut_runtime (n := 16) (s := 8) (by norm_num) (by norm_num) T_LP T_GW zero_le_one
    hLP hGW
  have h3 := laPtas_runtime (n := 16) (m := 1) (s := 8) (d := 2) (T := T) (by norm_num)
    (by norm_num) (by norm_num) zero_le_one hT_log T_LP hLP
  have h4 := laaGeneral_runtime (n := 16) (m := 1) (s := 8) (d := 2) (T := T) (by norm_num)
    (by norm_num) (by norm_num) zero_le_one hT_log T_LP hLP (T_ALG := T_GW 16)
  refine ⟨T, by simpa only [Nat.cast_ofNat, Nat.cast_one] using h1,
    by simpa only [Nat.cast_ofNat, Nat.cast_one] using h2,
    by simpa only [Nat.cast_ofNat, Nat.cast_one] using h3,
    by simpa only [Nat.cast_ofNat, Nat.cast_one] using h4⟩

end Papers.arxiv_2402_02062
