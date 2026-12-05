module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EERO RÄTY, ISTVÁN TOMON, "Large cuts in
   hypergraphs via energy", arXiv:2410.01682, https://arxiv.org/abs/2410.01682, DOI:
   https://doi.org/10.1017/s0305004125000362. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MaxCutUniform

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Probabilistic Construction of Nearly-Linear $3$-Uniform Hypergraphs with Small $3$-Cut Surplus

This module formalizes Section 2.2 of
Eero Räty and István Tomon, *Large Cuts in Hypergraphs via Energy* (`arXiv:2410.01682`).

Using Binomial $3$-uniform random hypergraphs on `Measure.pi` over `Ber((1 : ℕ), 0, p)` and
multiplicative Chernoff bounds (`PaperLib.Probability.Concentration.MultiplicativeChernoff`),
we prove the existence of $n$-vertex $3$-uniform hypergraphs (`TauCeti.UniformHypergraph 3 (Fin n)`)
throughout the regime $(10 \log n) / n^2 \le p \le 1 / n$ ($n \ge 2$) achieving simultaneously
$\Theta(p n^3)$ hyperedges, maximum vertex degree $O(p n^2)$, maximum pair codegree $O(\log n)$,
and $3$-cut surplus $\mathrm{sp}_3(H) = O(\sqrt{p} \, n^2)$, together with the $p = 1 / n$
specialization $\mathrm{sp}_3(H) = O(m^{3/4})$ witnessing near-tightness of the linear $3$-cut
surplus bound.

## Main declarations

- `Papers.arxiv_2410_01682.card_edges_fin_one_eq_zero`,
  `Papers.arxiv_2410_01682.not_lemma_construction_at_one`,
  `Papers.arxiv_2410_01682.not_exists_uniformHypergraph_linear_regime_unrestricted`:
  sharpness witnesses at $n = 1, p = 1$ showing necessity of the `2 ≤ n` guard.
- `Papers.arxiv_2410_01682.exists_uniformHypergraph_linear_regime`:
  probabilistic construction on
  `TauCeti.UniformHypergraph 3 (Fin n)` with universal positive constants across all $2 \le n$ and
  $(10 \log n) / n^2 \le p \le 1 / n$.
- `Papers.arxiv_2410_01682.exists_uniformHypergraph_linear_regime_maxDegree`:
  reformulation directly in terms of `UniformHypergraph.maxDegree` and pairwise
  `UniformHypergraph.codegree {u, v}`.
- `Papers.arxiv_2410_01682.ten_mul_log_div_sq_le_inv_of_thirty_six_le`,
  `Papers.arxiv_2410_01682.exists_uniformHypergraph_almost_linear_tightness`,
  `Papers.arxiv_2410_01682.exists_linear_regime_parameter_witness`:
  feasibility of $(10 \log n) / n^2 \le 1 / n$ for all $36 \le n$, the $p = 1 / n$ tightness
  corollary achieving $\mathrm{sp}_3(H) \le C m^{3/4}$, and concrete non-vacuity witnesses at
  $n = 36$ and $n = 1000$.

## Source correspondence

- `main.tex`:
  - Section 2.2 (`\label{sect:prob}`, lines 274–299):
    - `\label{lemma:construction}` (lines 278–297):
      `not_lemma_construction_at_one`,
      `not_exists_uniformHypergraph_linear_regime_unrestricted`,
      `exists_uniformHypergraph_linear_regime`,
      `exists_uniformHypergraph_linear_regime_maxDegree`.
    - Tightness specialization at $p = 1 / n$ (line 299):
      `ten_mul_log_div_sq_le_inv_of_thirty_six_le`,
      `exists_uniformHypergraph_almost_linear_tightness`,
      `exists_linear_regime_parameter_witness`.

## Formalization Notes

None. (In `main.tex` line 283, the proof assumes `n` is
sufficiently large; `not_lemma_construction_at_one` records the explicit sharpness check at
`n = 1, p = 1` explaining why the formal statement carries `2 ≤ n`.)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.UniformHypergraph
open scoped Finset ProbabilityTheory unitInterval

namespace Papers.arxiv_2410_01682

/-! ### Domain-boundary sharpness at `n = 1` -/

/-- Every `3`-uniform hypergraph on `Fin 1` has zero edges because `1 < 3`. -/
theorem card_edges_fin_one_eq_zero (H : UniformHypergraph 3 (Fin 1)) : #H.edges = 0 := by
  have hle := H.card_edges_le
  rw [Fintype.card_fin, Nat.choose_eq_zero_of_lt (by decide : 1 < 3), Nat.le_zero] at hle
  exact hle

/-- **Domain-boundary sharpness check at `n = 1, p = 1`**: the density bounds
`(10 * Real.log 1) / 1 ^ 2 ≤ 1 ≤ 1 / 1` hold, yet no `H : UniformHypergraph 3 (Fin 1)` and `c₁ > 0`
can satisfy `c₁ * (1 * 1 ^ 3) ≤ (#H.edges : ℝ)`. -/
theorem not_lemma_construction_at_one :
    (10 * Real.log ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ) ^ 2 ≤ 1 ∧
      (1 : ℝ) ≤ 1 / ((1 : ℕ) : ℝ) ∧
      ¬ ∃ (c₁ : ℝ) (H : UniformHypergraph 3 (Fin 1)),
        0 < c₁ ∧ c₁ * ((1 : ℝ) * ((1 : ℕ) : ℝ) ^ 3) ≤ (#H.edges : ℝ) := by
  refine ⟨by simp, by norm_num, ?_⟩
  rintro ⟨c₁, H, hc₁, hle⟩
  rw [card_edges_fin_one_eq_zero H] at hle
  norm_num at hle
  linarith

/-- **Unrestricted quantifier refutation**: without the vertex guard `2 ≤ n`, no positive constant
`c₁ > 0` can lower-bound `#H.edges` by `c₁ * (p * n ^ 3)` across all `n ≥ 1` and
`(10 * Real.log n) / n ^ 2 ≤ p ≤ 1 / n`. -/
theorem not_exists_uniformHypergraph_linear_regime_unrestricted :
    ¬ ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {p : ℝ},
        (10 * Real.log n) / (n : ℝ) ^ 2 ≤ p → p ≤ 1 / (n : ℝ) →
        ∃ H : UniformHypergraph 3 (Fin n),
          c₁ * (p * (n : ℝ) ^ 3) ≤ (#H.edges : ℝ) := by
  rintro ⟨c₁, hc₁, hall⟩
  obtain ⟨hlo, hhi, hno⟩ := not_lemma_construction_at_one
  obtain ⟨H, hH⟩ := hall (le_refl 1) hlo hhi
  exact hno ⟨c₁, H, hc₁, hH⟩

/-! ### Exponential, logarithmic, and binomial estimates -/

private lemma exp_one_fifth_lt_two : Real.exp (1 / 5 : ℝ) < 2 := by
  have hpow : (Real.exp (1 / 5 : ℝ)) ^ 5 < (2 : ℝ) ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  exact (pow_lt_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num) (by decide : 5 ≠ 0)).mp hpow

private lemma exp_seven_halves_lt_thirty_five : Real.exp (7 / 2 : ℝ) < 35 := by
  have he1 : Real.exp 1 < 68 / 25 := by linarith [Real.exp_one_lt_d9]
  have hpow7 : (Real.exp 1) ^ 7 < (68 / 25 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ he1 (Real.exp_nonneg 1) (by decide)
  have he7 : (Real.exp (7 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 7 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have hpow2 : (Real.exp (7 / 2 : ℝ)) ^ 2 < (35 : ℝ) ^ 2 := by
    rw [he7]
    exact hpow7.trans (by norm_num)
  exact (pow_lt_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num) (by decide : 2 ≠ 0)).mp hpow2

private lemma thirty_six_lt_exp_eighteen_fifths : (36 : ℝ) < Real.exp (18 / 5 : ℝ) := by
  have he1 : (19 / 7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow18 : (19 / 7 : ℝ) ^ 18 < (Real.exp 1) ^ 18 :=
    pow_lt_pow_left₀ he1 (by norm_num) (by decide)
  have he18 : (Real.exp (18 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 18 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have hpow5 : (36 : ℝ) ^ 5 < (Real.exp (18 / 5 : ℝ)) ^ 5 := by
    rw [he18]
    exact (by norm_num : (36 : ℝ) ^ 5 < (19 / 7 : ℝ) ^ 18).trans hpow18
  exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_nonneg _) (by decide : 5 ≠ 0)).mp hpow5

private lemma one_lt_log_thirty_six : 1 < Real.log 36 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

private lemma six_lt_log_of_thousand_le {n : ℕ} (hn : 1000 ≤ n) : 6 < Real.log n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [Real.lt_log_iff_exp_lt hn_pos]
  have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hpow : (Real.exp 1) ^ 6 < (3 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ he1 (Real.exp_nonneg 1) (by decide)
  have hn_cast : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [show (3 : ℝ) ^ 6 = 729 by norm_num]

private lemma three_mul_exp_neg_three_le_half : 3 * Real.exp (-3 : ℝ) ≤ 1 / 2 := by
  have he1 : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (271 / 100 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
    pow_lt_pow_left₀ he1 (by norm_num) (by decide)
  have he3 : (6 : ℝ) ≤ Real.exp 3 := by
    have h6 : (6 : ℝ) ≤ (271 / 100 : ℝ) ^ 3 := by norm_num
    have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have hmul := mul_le_mul_of_nonneg_right he3 (Real.exp_nonneg (-3 : ℝ))
  rw [← Real.exp_add] at hmul
  norm_num at hmul
  linarith

private lemma exp_neg_le_inv_add_one {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  rw [le_div_iff₀ h1x]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_nonneg (-x))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith

private lemma no_valid_p_of_le_thirty_five {n : ℕ} (hn2 : 2 ≤ n) (hn35 : n ≤ 35) {p : ℝ}
    (hlo : (10 * Real.log n) / (n : ℝ) ^ 2 ≤ p) (hhi : p ≤ 1 / (n : ℝ)) : False := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hx2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hx35 : (n : ℝ) ≤ 35 := by exact_mod_cast hn35
  have hle_div : (10 * Real.log n) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := hlo.trans hhi
  have hlog : Real.log n ≤ (n : ℝ) / 10 := by
    have hmul := mul_le_mul_of_nonneg_right hle_div (sq_nonneg (n : ℝ))
    have h1 : (10 * Real.log n) / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = 10 * Real.log n :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hn_pos.ne')
    have h2 : 1 / (n : ℝ) * (n : ℝ) ^ 2 = n := by
      field_simp [hn_pos.ne']
    linarith
  have hn_le_exp : (n : ℝ) ≤ Real.exp ((n : ℝ) / 10) := by
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log hn_pos] at h
  set a : ℝ := (35 - (n : ℝ)) / 33
  set b : ℝ := ((n : ℝ) - 2) / 33
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : a + b = 1 := by dsimp only [a, b]; ring
  have hcomb : a * (1 / 5 : ℝ) + b * (7 / 2 : ℝ) = (n : ℝ) / 10 := by
    dsimp only [a, b]; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (1 / 5 : ℝ)) (Set.mem_univ (7 / 2 : ℝ)) ha hb hab
  simp only [smul_eq_mul, hcomb] at hconv
  have hlin : a * (2 : ℝ) + b * 35 = n := by dsimp only [a, b]; ring
  have hb35 : b * Real.exp (7 / 2 : ℝ) ≤ b * 35 :=
    mul_le_mul_of_nonneg_left exp_seven_halves_lt_thirty_five.le hb
  rcases ha.eq_or_lt with ha0 | ha_pos
  · have hb1 : b = 1 := by linarith
    have ha0' : a = 0 := ha0.symm
    rw [ha0', hb1] at hconv hlin
    linarith [exp_seven_halves_lt_thirty_five]
  · have ha_strict : a * Real.exp (1 / 5 : ℝ) < a * 2 :=
      mul_lt_mul_of_pos_left exp_one_fifth_lt_two ha_pos
    linarith

/-- For every `n ≥ 36`, the regime `(10 * Real.log n) / n ^ 2 ≤ p ≤ 1 / n` is nonempty; in
particular `p = 1 / n` satisfies `(10 * Real.log n) / n ^ 2 ≤ 1 / n`. -/
theorem ten_mul_log_div_sq_le_inv_of_thirty_six_le {n : ℕ} (hn : 36 ≤ n) :
    (10 * Real.log n) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
  have hlin : ∀ m : ℕ, 36 ≤ m → 10 * Real.log m ≤ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hlog : Real.log 36 < 18 / 5 :=
        (Real.log_lt_iff_lt_exp (by norm_num)).mpr thirty_six_lt_exp_eighteen_fifths
      norm_num at hlog ⊢
      linarith
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast (by omega : 10 ≤ k)
      have h1k_pos : 0 < 1 + 1 / (k : ℝ) := by positivity
      have hsplit : ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + 1 / (k : ℝ)) := by
        push_cast; field_simp [hk_pos.ne']
      have hlog_add : Real.log ((k + 1 : ℕ) : ℝ) = Real.log k + Real.log (1 + 1 / (k : ℝ)) := by
        rw [hsplit, Real.log_mul hk_pos.ne' h1k_pos.ne']
      have hlog_1k : Real.log (1 + 1 / (k : ℝ)) ≤ 1 / (k : ℝ) := by
        have h := Real.log_le_sub_one_of_pos h1k_pos
        linarith
      have h10k : 10 * (1 / (k : ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_one hk_pos]
        exact hk10
      rw [hlog_add]
      push_cast
      linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have h10 := hlin n hn
  rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
  nlinarith

private lemma six_mul_choose_three_cast {n : ℕ} (hn : 3 ≤ n) :
    6 * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have hdesc : n.descFactorial 3 = 6 * n.choose 3 :=
    Nat.descFactorial_eq_factorial_mul_choose n 3
  have hexp : n.descFactorial 3 = (n - 2) * ((n - 1) * n) := by
    simp [Nat.descFactorial_succ]
  have hnat : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    rw [← hdesc, hexp]
    ring
  have hcast : ((6 * n.choose 3 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) :=
    congrArg Nat.cast hnat
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  simpa [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_sub hn2] using hcast

private lemma choose_three_cast_bounds {n : ℕ} (hn : 6 ≤ n) :
    (n : ℝ) ^ 3 / 12 ≤ (n.choose 3 : ℝ) ∧
      (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 ∧
      (n : ℝ) ^ 3 / 27 - (2 / 9 : ℝ) * (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 2 / 9 := by
  have h6 := six_mul_choose_three_cast (by omega : 3 ≤ n)
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma stirling_three_three_factor :
    ((Nat.stirlingSecond 3 3 : ℝ) * (Nat.factorial 3 : ℝ) / ((3 : ℕ) : ℝ) ^ 3) = 2 / 9 := by
  simp [Nat.stirlingSecond]
  norm_num

private lemma surplus_three_eq {n : ℕ} (H : UniformHypergraph 3 (Fin n)) :
    H.surplus 3 = (H.maxKCut 3 : ℝ) - (2 / 9 : ℝ) * (#H.edges : ℝ) := by
  rw [surplus_def, MultiHypergraph.surplus_def, ← maxKCut_def, toMultiHypergraph_edges,
    stirling_three_three_factor]

/-! ### Deterministic construction in the bounded intermediate window `36 ≤ n < 1000` -/

private lemma maxPairCodegree_toMultiHypergraph_le_card {n : ℕ}
    (H : UniformHypergraph 3 (Fin n)) :
    H.toMultiHypergraph.maxPairCodegree ≤ n := by
  rw [MultiHypergraph.maxPairCodegree_le_iff]
  intro u _ v _
  rw [pairCodegree_toMultiHypergraph]
  split_ifs with huv
  · exact Nat.zero_le n
  · have h := H.codegree_pair_le_choose (by decide : 2 ≤ 3) huv
    rw [Fintype.card_fin, show 3 - 2 = 1 from rfl, Nat.choose_one_right] at h
    exact h.trans (Nat.sub_le n 2)

private lemma maxDegree_toMultiHypergraph_le_card_edges {n : ℕ}
    (H : UniformHypergraph 3 (Fin n)) :
    H.toMultiHypergraph.maxDegree ≤ #H.edges := by
  rw [MultiHypergraph.maxDegree_le_iff]
  intro v _
  rw [degree_toMultiHypergraph, UniformHypergraph.degree_def, UniformHypergraph.incEdges_def]
  exact Finset.card_filter_le _ _

private lemma exists_uniformHypergraph_intermediate {n : ℕ} (hn36 : 36 ≤ n) (hn1000 : n < 1000)
    {p : ℝ} (hlo : (10 * Real.log n) / (n : ℝ) ^ 2 ≤ p) (hhi : p ≤ 1 / (n : ℝ)) :
    ∃ H : UniformHypergraph 3 (Fin n),
      (1 / 24 : ℝ) * (p * (n : ℝ) ^ 3) ≤ (#H.edges : ℝ) ∧
        (#H.edges : ℝ) ≤ (1 / 4 : ℝ) * (p * (n : ℝ) ^ 3) ∧
        (H.toMultiHypergraph.maxDegree : ℝ) ≤ 200 * (p * (n : ℝ) ^ 2) ∧
        (H.toMultiHypergraph.maxPairCodegree : ℝ) ≤ 1000 * Real.log n ∧
        H.surplus 3 ≤ 200 * (Real.sqrt p * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn36_cast : (36 : ℝ) ≤ n := by exact_mod_cast hn36
  have hn1000_cast : (n : ℝ) ≤ 1000 := by exact_mod_cast hn1000.le
  have hlog1 : 1 < Real.log n :=
    one_lt_log_thirty_six.trans_le (Real.log_le_log (by norm_num) hn36_cast)
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hlo
  have hp_le_one : p ≤ 1 := hhi.trans (div_le_one_of_le₀ (by linarith) hn_pos.le)
  set M : ℕ := n.choose 3
  obtain ⟨hM_lo, hM_hi, -⟩ := choose_three_cast_bounds (by omega : 6 ≤ n)
  set m : ℕ := ⌊p * (M : ℝ)⌋₊
  have hm_le_M : m ≤ M := Nat.floor_le_of_le (by nlinarith [ (Nat.cast_nonneg M : (0 : ℝ) ≤ M) ])
  have hcard_univ : #((Finset.univ : Finset (Fin n)).powersetCard 3) = M := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  obtain ⟨S, hS_sub, hS_card⟩ :=
    Finset.exists_subset_card_eq (hcard_univ ▸ hm_le_M)
  let H : UniformHypergraph 3 (Fin n) :=
    ⟨S, fun e he ↦ (Finset.mem_powersetCard.mp (hS_sub he)).2⟩
  have hH_edges : (#H.edges : ℝ) = m := by exact_mod_cast hS_card
  have hpn2 : 10 ≤ p * (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hlo (sq_nonneg (n : ℝ))
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn_pos.ne')] at hmul
    nlinarith
  have hpn3 : 360 ≤ p * (n : ℝ) ^ 3 := by nlinarith
  have hm_gt : p * (M : ℝ) - 1 < (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one (p * (M : ℝ))
    linarith
  have hm_le : (m : ℝ) ≤ p * (M : ℝ) := Nat.floor_le (by positivity)
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hH_edges]
    nlinarith
  · rw [hH_edges]
    nlinarith
  · have hdeg : (H.toMultiHypergraph.maxDegree : ℝ) ≤ (#H.edges : ℝ) := by
      exact_mod_cast maxDegree_toMultiHypergraph_le_card_edges H
    rw [hH_edges] at hdeg
    nlinarith
  · have hcodeg : (H.toMultiHypergraph.maxPairCodegree : ℝ) ≤ n := by
      exact_mod_cast maxPairCodegree_toMultiHypergraph_le_card H
    nlinarith
  · rw [surplus_three_eq]
    have hcut : (H.maxKCut 3 : ℝ) ≤ (#H.edges : ℝ) := by
      rw [maxKCut_def, ← toMultiHypergraph_edges]
      exact_mod_cast H.toMultiHypergraph.maxKCut_le_card_edges 3
    have hp_le_sqrt : p ≤ Real.sqrt p := by
      have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
      have hsqrt1 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp_le_one
      nlinarith [Real.sqrt_nonneg p]
    have hp_n3 : p * (n : ℝ) ^ 3 ≤ Real.sqrt p * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hp_le_sqrt (by positivity)
    rw [hH_edges] at hcut ⊢
    nlinarith [Real.sqrt_nonneg p]

/-! ### Multiplicative Chernoff upper-tail domination and 3-partition AM-GM -/

private lemma measureReal_sum_ge_one_add_mul_upper_le_exp
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {M δ₀ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hm_pos : 0 < ∑ i ∈ s, μ[X i] ∨ ∀ ω, ∑ i ∈ s, X i ω = 0)
    (hmM : ∑ i ∈ s, μ[X i] ≤ M) (hM : 0 < M) (hδ₀ : 0 < δ₀) :
    μ.real {ω | (1 + δ₀) * M ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-M * δ₀ ^ 2 / (2 + 2 * δ₀ / 3)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  rcases hm_pos with hm | hzero
  · set δ : ℝ := ((1 + δ₀) * M - m) / m
    have hδ_pos : 0 < δ := div_pos (by nlinarith) hm
    have hthresh : (1 + δ) * m = (1 + δ₀) * M := by
      dsimp only [δ]
      field_simp [hm.ne']
      ring
    rw [← hthresh]
    refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp hX h01 hδ_pos.le).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hmd : m * δ = M - m + M * δ₀ := by
      dsimp only [δ]
      field_simp [hm.ne']
      ring
    have hrate : M * δ₀ ^ 2 / (2 + 2 * δ₀ / 3) ≤ m * δ ^ 2 / (2 + 2 * δ / 3) := by
      have hd1 : 0 < 2 + 2 * δ₀ / 3 := by positivity
      have hd2 : 0 < 2 + 2 * δ / 3 := by positivity
      rw [div_le_div_iff₀ hd1 hd2]
      set u : ℝ := M - m
      set w : ℝ := M * δ₀
      have hu : 0 ≤ u := sub_nonneg.mpr hmM
      have hw : 0 < w := mul_pos hM hδ₀
      have h1 : m * δ ^ 2 * (2 + 2 * δ₀ / 3) * (m * M) =
          (u + w) ^ 2 * (2 * M + 2 * w / 3) := by
        have hm_eq : m * δ = u + w := hmd
        calc
          m * δ ^ 2 * (2 + 2 * δ₀ / 3) * (m * M)
            = (m * δ) ^ 2 * (2 * M + 2 * (M * δ₀) / 3) := by ring
          _ = (u + w) ^ 2 * (2 * M + 2 * w / 3) := by rw [hm_eq]
      have h2 : M * δ₀ ^ 2 * (2 + 2 * δ / 3) * (m * M) =
          w ^ 2 * (2 * (M - u) + 2 * (u + w) / 3) := by
        have hm_eq : m * δ = u + w := hmd
        have hm_u : M - u = m := by dsimp only [u]; ring
        calc
          M * δ₀ ^ 2 * (2 + 2 * δ / 3) * (m * M)
            = (M * δ₀) ^ 2 * (2 * m + 2 * (m * δ) / 3) := by ring
          _ = w ^ 2 * (2 * (M - u) + 2 * (u + w) / 3) := by rw [hm_eq, hm_u]
      have hdiff_id : (u + w) ^ 2 * (2 * M + 2 * w / 3) -
          w ^ 2 * (2 * (M - u) + 2 * (u + w) / 3) =
          (u ^ 2 + 2 * u * w) * (2 * M + 2 * w / 3) + 4 / 3 * u * w ^ 2 := by ring
      have hdiff_nn : 0 ≤ (u + w) ^ 2 * (2 * M + 2 * w / 3) -
          w ^ 2 * (2 * (M - u) + 2 * (u + w) / 3) := by
        rw [hdiff_id]
        positivity
      have hmul_le : M * δ₀ ^ 2 * (2 + 2 * δ / 3) * (m * M) ≤
          m * δ ^ 2 * (2 + 2 * δ₀ / 3) * (m * M) := by linarith
      exact le_of_mul_le_mul_right hmul_le (mul_pos hm hM)
    have hn1 : -m * δ ^ 2 / (2 + 2 * δ / 3) = -(m * δ ^ 2 / (2 + 2 * δ / 3)) := by ring
    have hn2 : -M * δ₀ ^ 2 / (2 + 2 * δ₀ / 3) = -(M * δ₀ ^ 2 / (2 + 2 * δ₀ / 3)) := by ring
    linarith
  · have hemp : {ω | (1 + δ₀) * M ≤ ∑ i ∈ s, X i ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hzero ω]
      linarith [mul_pos (by positivity : 0 < 1 + δ₀) hM]
    rw [hemp, measureReal_empty]
    exact Real.exp_nonneg _

private lemma twenty_seven_mul_le_cube_add {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    27 * (a * b * d) ≤ (a + b + d) ^ 3 := by
  have hmin : ∀ {x y z : ℝ}, 0 ≤ z → z ≤ x → z ≤ y →
      27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
    intro x y z hz hzx hzy
    have hux : 0 ≤ x - z := sub_nonneg.mpr hzx
    have huy : 0 ≤ y - z := sub_nonneg.mpr hzy
    have hid : (x + y + z) ^ 3 - 27 * (x * y * z) =
        9 * z * (x - y) ^ 2 + 9 * z * (x - z) * (y - z) + (x - z + (y - z)) ^ 3 := by ring
    have hnn : 0 ≤ 9 * z * (x - y) ^ 2 + 9 * z * (x - z) * (y - z) +
        (x - z + (y - z)) ^ 3 := by positivity
    linarith
  rcases le_total a b with hab | hba
  · rcases le_total a d with had | hda
    · have := hmin ha hab had
      linarith
    · exact hmin hd hda (hda.trans hab)
  · rcases le_total b d with hbd | hdb
    · have := hmin hb hba hbd
      linarith
    · exact hmin hd (hdb.trans hba) hdb

/-! ### Random `3`-uniform hypergraph on `Measure.pi` and subset edge sums -/

private abbrev edgeTriples (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard 3

private def randHypergraph {n : ℕ} (ω : ↥(edgeTriples n) → ℕ) :
    UniformHypergraph 3 (Fin n) where
  edges := (Finset.univ.filter fun e : ↥(edgeTriples n) ↦ ω e = 1).map
    ⟨Subtype.val, Subtype.val_injective⟩
  edge_card f hf := by
    rcases Finset.mem_map.mp hf with ⟨e, _, rfl⟩
    exact (Finset.mem_powersetCard.mp e.2).2

private def edgeInd {n : ℕ} (e : ↥(edgeTriples n)) (ω : ↥(edgeTriples n) → ℕ) : ℝ :=
  if ω e = 1 then 1 else 0

private lemma card_filter_randHypergraph_edges_eq_sum {n : ℕ} (ω : ↥(edgeTriples n) → ℕ)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    (#((randHypergraph ω).edges.filter P) : ℝ) =
      ∑ e ∈ Finset.univ.filter (fun e : ↥(edgeTriples n) ↦ P e.1), edgeInd e ω := by
  have hmap : (randHypergraph ω).edges.filter P =
      (((Finset.univ.filter fun e : ↥(edgeTriples n) ↦ P e.1).filter
        fun e ↦ ω e = 1).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    ext f
    simp [randHypergraph, and_comm]
  rw [hmap, Finset.card_map, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : ω e = 1 <;> simp [edgeInd, h]

private lemma card_filter_subtype_edgeTriples {n : ℕ} (P : Finset (Fin n) → Prop)
    [DecidablePred P] :
    #(Finset.univ.filter fun e : ↥(edgeTriples n) ↦ P e.1) =
      #((edgeTriples n).filter P) := by
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  congr 1
  ext f
  simp [and_comm]

private lemma edgeTriples_eq_complete_edges (n : ℕ) :
    edgeTriples n = (complete 3 (Fin n)).edges := by
  ext e
  simp [edgeTriples]

private lemma card_edgeTriples_contain_vertex_le {n : ℕ} (v : Fin n) :
    #((edgeTriples n).filter (v ∈ ·)) ≤ n ^ 2 := by
  rw [edgeTriples_eq_complete_edges, ← UniformHypergraph.incEdges_def,
    ← UniformHypergraph.degree_def, ← degree_toMultiHypergraph]
  set K := (complete 3 (Fin n)).toMultiHypergraph
  have hsum := K.sum_pairCodegree_right_of_isUniform
    (isUniform_toMultiHypergraph (complete 3 (Fin n))) v
  have hle : ∑ w ∈ K.verts, K.pairCodegree v w ≤ ∑ _w ∈ K.verts, n := by
    refine Finset.sum_le_sum fun w _ ↦ ?_
    exact (K.pairCodegree_le_maxPairCodegree v w).trans
      (maxPairCodegree_toMultiHypergraph_le_card (complete 3 (Fin n)))
  rw [hsum, Finset.sum_const, smul_eq_mul] at hle
  have hverts : #K.verts ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ K.verts
  have hmul : #K.verts * n ≤ n * n := Nat.mul_le_mul_right n hverts
  rw [sq]
  omega

private lemma card_edgeTriples_contain_pair_le {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    #((edgeTriples n).filter ({u, v} ⊆ ·)) ≤ n := by
  rw [edgeTriples_eq_complete_edges, ← UniformHypergraph.codegree_def]
  have h := (complete 3 (Fin n)).codegree_pair_le_choose (by decide : 2 ≤ 3) huv
  rw [Fintype.card_fin, show 3 - 2 = 1 from rfl, Nat.choose_one_right] at h
  exact h.trans (Nat.sub_le n 2)

private lemma kCutCard_eq_card_filter_edges {V : Type*} {m : ℕ}
    (H : UniformHypergraph m V) (k : ℕ) (c : V → Fin k) :
    H.kCutCard k c =
      #(@Finset.filter (Finset V) (fun f ↦ ∀ i : Fin k, ∃ v ∈ f, c v = i)
        (Classical.decPred _) H.edges) := by
  rw [kCutCard_def, MultiHypergraph.kCutCard_def]
  congr 1
  ext f
  rw [MultiHypergraph.mem_kCutEdges_iff, @Finset.mem_filter _ _ (Classical.decPred _),
    toMultiHypergraph_edges]
  exact and_congr_right fun hf ↦ forall_congr' fun _ ↦ exists_congr fun _ ↦
    and_congr_left fun _ ↦ by rw [toMultiHypergraph_inc_of_mem hf]

private lemma card_edgeTriples_cut_le_cube_div_twenty_seven {n : ℕ} (c : Fin n → Fin 3) :
    (#(@Finset.filter (Finset (Fin n)) (fun f ↦ ∀ i : Fin 3, ∃ v ∈ f, c v = i)
      (Classical.decPred _) (edgeTriples n)) : ℝ) ≤ (n : ℝ) ^ 3 / 27 := by
  classical
  let P : Fin 3 → Finset (Fin n) := fun i ↦ Finset.univ.filter fun v ↦ c v = i
  let triples : Finset (Finset (Fin n)) :=
    (P 0 ×ˢ (P 1 ×ˢ P 2)).image fun t ↦ {t.1, t.2.1, t.2.2}
  have hsub : @Finset.filter (Finset (Fin n)) (fun f ↦ ∀ i : Fin 3, ∃ v ∈ f, c v = i)
      (Classical.decPred _) (edgeTriples n) ⊆ triples := by
    intro f hf
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hf
    rcases hf with ⟨hf3, hcut⟩
    have hf_card : #f = 3 := (Finset.mem_powersetCard.mp hf3).2
    obtain ⟨v₀, hv₀, hc₀⟩ := hcut 0
    obtain ⟨v₁, hv₁, hc₁⟩ := hcut 1
    obtain ⟨v₂, hv₂, hc₂⟩ := hcut 2
    have h01 : v₀ ≠ v₁ := fun h ↦ by subst h; rw [hc₀] at hc₁; revert hc₁; decide
    have h02 : v₀ ≠ v₂ := fun h ↦ by subst h; rw [hc₀] at hc₂; revert hc₂; decide
    have h12 : v₁ ≠ v₂ := fun h ↦ by subst h; rw [hc₁] at hc₂; revert hc₂; decide
    have h3 : #({v₀, v₁, v₂} : Finset (Fin n)) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    have hsub_f : ({v₀, v₁, v₂} : Finset (Fin n)) ⊆ f := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have heq : ({v₀, v₁, v₂} : Finset (Fin n)) = f :=
      Finset.eq_of_subset_of_card_le hsub_f (hf_card.trans_le h3.ge)
    refine Finset.mem_image.mpr ⟨(v₀, (v₁, v₂)), ?_, heq⟩
    simp [P, hc₀, hc₁, hc₂]
  have hcard_nat : #(@Finset.filter (Finset (Fin n)) (fun f ↦ ∀ i : Fin 3, ∃ v ∈ f, c v = i)
      (Classical.decPred _) (edgeTriples n)) ≤ #(P 0) * #(P 1) * #(P 2) := by
    calc
      _ ≤ #triples := Finset.card_le_card hsub
      _ ≤ #(P 0 ×ˢ (P 1 ×ˢ P 2)) := Finset.card_image_le
      _ = #(P 0) * #(P 1) * #(P 2) := by
          rw [Finset.card_product, Finset.card_product, mul_assoc]
  have hdisj : Pairwise (Function.onFun Disjoint P) := fun i j hij ↦
    Finset.disjoint_left.mpr fun v hvi hvj ↦ hij <| by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
      exact hvi.symm.trans hvj
  have hcover : (Finset.univ : Finset (Fin 3)).biUnion P = Finset.univ := by
    ext v
    simp [P]
  have hsum_nat : #(P 0) + #(P 1) + #(P 2) = n := by
    have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin 3))) (t := P)
      (fun i _ j _ hij ↦ hdisj hij)
    rw [hcover, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at h
    exact h.symm
  have hcard_real : (#(@Finset.filter (Finset (Fin n)) (fun f ↦ ∀ i : Fin 3, ∃ v ∈ f, c v = i)
      (Classical.decPred _) (edgeTriples n)) : ℝ) ≤
      (#(P 0) : ℝ) * (#(P 1) : ℝ) * (#(P 2) : ℝ) := by exact_mod_cast hcard_nat
  have hsum_real : (#(P 0) : ℝ) + (#(P 1) : ℝ) + (#(P 2) : ℝ) = n := by
    exact_mod_cast hsum_nat
  have hamgm := twenty_seven_mul_le_cube_add (Nat.cast_nonneg #(P 0))
    (Nat.cast_nonneg #(P 1)) (Nat.cast_nonneg #(P 2))
  rw [hsum_real] at hamgm
  linarith

/-! ### Probabilistic construction for `n ≥ 1000` -/

private noncomputable abbrev randMeasure (n : ℕ) (pu : unitInterval) :
    Measure (↥(edgeTriples n) → ℕ) :=
  Measure.pi fun _ : ↥(edgeTriples n) ↦ Ber((1 : ℕ), 0, pu)

private lemma iIndepFun_edgeInd (n : ℕ) (pu : unitInterval) :
    iIndepFun (edgeInd (n := n)) (randMeasure n pu) := by
  let g : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
  exact (ProbabilityTheory.iIndepFun_eval_pi_bernoulliMeasure ↥(edgeTriples n) pu).comp
    (fun _ ↦ g) (fun _ ↦ Measurable.of_discrete)

private lemma aemeasurable_edgeInd (n : ℕ) (pu : unitInterval) (e : ↥(edgeTriples n)) :
    AEMeasurable (edgeInd e) (randMeasure n pu) := by
  let g : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
  exact (Measurable.of_discrete (f := g).comp (measurable_pi_apply e)).aemeasurable

private lemma ae_mem_Icc_edgeInd (n : ℕ) (pu : unitInterval) (e : ↥(edgeTriples n)) :
    ∀ᵐ ω ∂(randMeasure n pu), edgeInd e ω ∈ Set.Icc (0 : ℝ) 1 := by
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  by_cases h : ω e = 1 <;> simp [edgeInd, h]

private lemma integral_edgeInd (n : ℕ) (pu : unitInterval) (e : ↥(edgeTriples n)) :
    ∫ ω, edgeInd e ω ∂(randMeasure n pu) = (pu : ℝ) := by
  have hmeas : MeasurableSet {ω : ↥(edgeTriples n) → ℕ | ω e = 1} :=
    (measurableSet_singleton 1).preimage (measurable_pi_apply e)
  have hind : edgeInd e = {ω : ↥(edgeTriples n) → ℕ | ω e = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : ω e = 1 <;> simp [edgeInd, h]
  rw [hind, integral_indicator_const _ hmeas, smul_eq_mul, mul_one]
  exact ProbabilityTheory.measureReal_eq_one_of_hasLaw_bernoulliMeasure
    (ProbabilityTheory.hasLaw_eval_pi_bernoulliMeasure pu e)

private lemma sum_integral_edgeInd {n : ℕ} (pu : unitInterval)
    (s : Finset ↥(edgeTriples n)) :
    (∑ e ∈ s, ∫ ω, edgeInd e ω ∂(randMeasure n pu)) = (pu : ℝ) * (#s : ℝ) := by
  simp_rw [integral_edgeInd]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma sum_pos_or_zero_edgeInd {n : ℕ} {pu : unitInterval} (hp : 0 < (pu : ℝ))
    (s : Finset ↥(edgeTriples n)) :
    0 < (∑ e ∈ s, ∫ ω, edgeInd e ω ∂(randMeasure n pu)) ∨
      ∀ ω, ∑ e ∈ s, edgeInd e ω = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact Or.inr fun _ ↦ Finset.sum_empty
  · left
    rw [sum_integral_edgeInd]
    have hs : (0 : ℝ) < #s := Nat.cast_pos.mpr hne.card_pos
    positivity

private lemma prob_bad_edges_tails {n : ℕ} (hn : 1000 ≤ n) (pu : unitInterval)
    (hp_pos : 0 < (pu : ℝ))
    (hsqrt_n_ge : 6 ≤ Real.sqrt (pu : ℝ) * (n : ℝ)) :
    let m_e : ℝ := (pu : ℝ) * (n.choose 3 : ℝ)
    let δ_e : ℝ := 3 / (Real.sqrt (pu : ℝ) * (n : ℝ))
    (randMeasure n pu).real {ω | (#(randHypergraph ω).edges : ℝ) ≤ (1 - δ_e) * m_e} < 1 / 5 ∧
      (randMeasure n pu).real {ω | (1 + δ_e) * m_e ≤ (#(randHypergraph ω).edges : ℝ)} ≤ 1 / 5 := by
  intro m_e δ_e
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1000 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have h_indep := iIndepFun_edgeInd n pu
  obtain ⟨hch_lo, -, -⟩ := choose_three_cast_bounds (by omega : 6 ≤ n)
  have hδ_e_pos : 0 < δ_e := by positivity
  have hδ_e_le_half : δ_e ≤ 1 / 2 := by
    dsimp only [δ_e]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsum_univ_mean :
      (∑ e ∈ (Finset.univ : Finset ↥(edgeTriples n)), ∫ ω, edgeInd e ω ∂(randMeasure n pu)) =
        m_e := by
    rw [sum_integral_edgeInd, Finset.card_univ, Fintype.card_coe, edgeTriples,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hrate_e : (3 / 4 : ℝ) * (n : ℝ) ≤ m_e * δ_e ^ 2 := by
    have h1 : (n : ℝ) ^ 3 / 12 * (pu : ℝ) ≤ m_e := by
      dsimp only [m_e]
      linarith [mul_le_mul_of_nonneg_left hch_lo hp_pos.le]
    have h2 : m_e * δ_e ^ 2 = m_e * (9 / ((pu : ℝ) * (n : ℝ) ^ 2)) := by
      dsimp only [δ_e]
      rw [div_pow, mul_pow, Real.sq_sqrt hp_pos.le]
      norm_num
    have h3 : (n : ℝ) ^ 3 / 12 * (pu : ℝ) * (9 / ((pu : ℝ) * (n : ℝ) ^ 2)) =
        (3 / 4 : ℝ) * (n : ℝ) := by
      field_simp [hp_pos.ne', hn_pos.ne']
      ring
    rw [h2, ← h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  constructor
  · have hset : {ω | (#(randHypergraph ω).edges : ℝ) ≤ (1 - δ_e) * m_e} =
        {ω | ∑ e ∈ (Finset.univ : Finset ↥(edgeTriples n)), edgeInd e ω ≤
          (1 - δ_e) * (∑ e ∈ (Finset.univ : Finset ↥(edgeTriples n)),
            ∫ ω', edgeInd e ω' ∂(randMeasure n pu))} := by
      ext ω
      have hcard := card_filter_randHypergraph_edges_eq_sum ω (fun _ ↦ True)
      simp only [Finset.filter_true] at hcard
      simp only [Set.mem_ofPred_eq, hcard, hsum_univ_mean]
    rw [hset]
    have hle := h_indep.measureReal_sum_le_one_sub_mul_le_exp
      (s := (Finset.univ : Finset ↥(edgeTriples n)))
      (fun e _ ↦ aemeasurable_edgeInd n pu e)
      (fun e _ ↦ ae_mem_Icc_edgeInd n pu e) hδ_e_pos.le
    rw [hsum_univ_mean] at hle
    have hexp_le : Real.exp (-m_e * δ_e ^ 2 / 2) ≤ Real.exp (-300 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    have hinv : Real.exp (-300 : ℝ) < 1 / 5 :=
      (exp_neg_le_inv_add_one (by norm_num : (0 : ℝ) ≤ 300)).trans_lt (by norm_num)
    rw [hsum_univ_mean]
    exact (hle.trans hexp_le).trans_lt hinv
  · have hset : {ω | (1 + δ_e) * m_e ≤ (#(randHypergraph ω).edges : ℝ)} =
        {ω | (1 + δ_e) * (∑ e ∈ (Finset.univ : Finset ↥(edgeTriples n)),
            ∫ ω', edgeInd e ω' ∂(randMeasure n pu)) ≤
          ∑ e ∈ (Finset.univ : Finset ↥(edgeTriples n)), edgeInd e ω} := by
      ext ω
      have hcard := card_filter_randHypergraph_edges_eq_sum ω (fun _ ↦ True)
      simp only [Finset.filter_true] at hcard
      simp only [Set.mem_ofPred_eq, hcard, hsum_univ_mean]
    rw [hset]
    refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three
      (s := (Finset.univ : Finset ↥(edgeTriples n)))
      (fun e _ ↦ aemeasurable_edgeInd n pu e)
      (fun e _ ↦ ae_mem_Icc_edgeInd n pu e) hδ_e_pos.le (by linarith)).trans ?_
    rw [hsum_univ_mean]
    have hexp_le : Real.exp (-m_e * δ_e ^ 2 / 3) ≤ Real.exp (-200 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    exact hexp_le.trans
      ((exp_neg_le_inv_add_one (by norm_num : (0 : ℝ) ≤ 200)).trans (by norm_num))

private lemma prob_bad_degree_le {n : ℕ} (hn : 1000 ≤ n) (pu : unitInterval)
    (hp_pos : 0 < (pu : ℝ))
    (hlo : (10 * Real.log n) / (n : ℝ) ^ 2 ≤ (pu : ℝ)) :
    (randMeasure n pu).real
      (⋃ v : Fin n, {ω | 2 * ((pu : ℝ) * (n : ℝ) ^ 2) ≤ ((randHypergraph ω).degree v : ℝ)}) ≤
      1 / 5 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1000 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog6 : 6 < Real.log n := six_lt_log_of_thousand_le hn
  have h_indep := iIndepFun_edgeInd n pu
  have hv_bound : ∀ v : Fin n,
      (randMeasure n pu).real
        {ω | 2 * ((pu : ℝ) * (n : ℝ) ^ 2) ≤ ((randHypergraph ω).degree v : ℝ)} ≤
        1 / (n : ℝ) ^ 2 := by
    intro v
    set s : Finset ↥(edgeTriples n) := Finset.univ.filter fun e : ↥(edgeTriples n) ↦ v ∈ e.1
    have hset : {ω | 2 * ((pu : ℝ) * (n : ℝ) ^ 2) ≤ ((randHypergraph ω).degree v : ℝ)} =
        {ω | (1 + (1 : ℝ)) * ((pu : ℝ) * (n : ℝ) ^ 2) ≤ ∑ e ∈ s, edgeInd e ω} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, UniformHypergraph.degree_def,
        UniformHypergraph.incEdges_def, card_filter_randHypergraph_edges_eq_sum,
        show (1 + (1 : ℝ)) = 2 by norm_num]
    rw [hset]
    have hs_card : (#s : ℝ) ≤ (n : ℝ) ^ 2 := by
      dsimp only [s]
      rw [card_filter_subtype_edgeTriples (v ∈ ·)]
      exact_mod_cast card_edgeTriples_contain_vertex_le v
    have hm_le : (∑ e ∈ s, ∫ ω, edgeInd e ω ∂(randMeasure n pu)) ≤ (pu : ℝ) * (n : ℝ) ^ 2 := by
      rw [sum_integral_edgeInd]
      exact mul_le_mul_of_nonneg_left hs_card hp_pos.le
    refine (measureReal_sum_ge_one_add_mul_upper_le_exp h_indep
      (fun e _ ↦ aemeasurable_edgeInd n pu e) (fun e _ ↦ ae_mem_Icc_edgeInd n pu e)
      (sum_pos_or_zero_edgeInd hp_pos s) hm_le (by positivity) (by norm_num)).trans ?_
    have hexp_le : Real.exp (-((pu : ℝ) * (n : ℝ) ^ 2) * (1 : ℝ) ^ 2 / (2 + 2 * (1 : ℝ) / 3)) ≤
        Real.exp (-2 * Real.log n) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hlo (sq_nonneg (n : ℝ))
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn_pos.ne')] at hmul
      norm_num
      linarith
    have hexp_eq : Real.exp (-2 * Real.log n) = 1 / (n : ℝ) ^ 2 := by
      have hlog_inv : -2 * Real.log n = Real.log (1 / (n : ℝ) ^ 2) := by
        rw [one_div, Real.log_inv, Real.log_pow]
        ring
      rw [hlog_inv, Real.exp_log (by positivity)]
    exact hexp_eq ▸ hexp_le
  calc
    (randMeasure n pu).real
        (⋃ v : Fin n, {ω | 2 * ((pu : ℝ) * (n : ℝ) ^ 2) ≤ ((randHypergraph ω).degree v : ℝ)}) ≤
        ∑ v : Fin n, (randMeasure n pu).real
          {ω | 2 * ((pu : ℝ) * (n : ℝ) ^ 2) ≤ ((randHypergraph ω).degree v : ℝ)} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _v : Fin n, (1 / (n : ℝ) ^ 2) := Finset.sum_le_sum fun v _ ↦ hv_bound v
    _ = 1 / (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
    _ ≤ 1 / 5 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        linarith

private lemma prob_bad_codegree_le {n : ℕ} (hn : 1000 ≤ n) (pu : unitInterval)
    (hp_pos : 0 < (pu : ℝ)) (hhi : (pu : ℝ) ≤ 1 / (n : ℝ)) :
    (randMeasure n pu).real (⋃ q : Fin n × Fin n,
      {ω | 10 * Real.log n ≤ ((randHypergraph ω).toMultiHypergraph.pairCodegree q.1 q.2 : ℝ)}) ≤
      1 / 5 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1000 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog6 : 6 < Real.log n := six_lt_log_of_thousand_le hn
  have h_indep := iIndepFun_edgeInd n pu
  have hq_bound : ∀ q : Fin n × Fin n,
      (randMeasure n pu).real {ω | 10 * Real.log n ≤
        ((randHypergraph ω).toMultiHypergraph.pairCodegree q.1 q.2 : ℝ)} ≤
        1 / (n : ℝ) ^ 3 := by
    rintro ⟨u, v⟩
    by_cases huv : u = v
    · subst huv
      have hemp : {ω : ↥(edgeTriples n) → ℕ | 10 * Real.log n ≤
          ((randHypergraph ω).toMultiHypergraph.pairCodegree u u : ℝ)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          MultiHypergraph.pairCodegree_self, Nat.cast_zero]
        linarith
      rw [hemp, measureReal_empty]
      positivity
    · set s : Finset ↥(edgeTriples n) :=
        Finset.univ.filter fun e : ↥(edgeTriples n) ↦ {u, v} ⊆ e.1
      have hset : {ω | 10 * Real.log n ≤
          ((randHypergraph ω).toMultiHypergraph.pairCodegree u v : ℝ)} =
          {ω | (1 + (9 : ℝ)) * Real.log n ≤ ∑ e ∈ s, edgeInd e ω} := by
        ext ω
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, pairCodegree_toMultiHypergraph,
          ite_eq_right_iff.mpr fun h ↦ absurd h huv, UniformHypergraph.codegree_def,
          card_filter_randHypergraph_edges_eq_sum, show (1 + (9 : ℝ)) = 10 by norm_num]
      rw [hset]
      have hs_card : (#s : ℝ) ≤ n := by
        dsimp only [s]
        rw [card_filter_subtype_edgeTriples ({u, v} ⊆ ·)]
        exact_mod_cast card_edgeTriples_contain_pair_le huv
      have hm_le : (∑ e ∈ s, ∫ ω, edgeInd e ω ∂(randMeasure n pu)) ≤ Real.log n := by
        rw [sum_integral_edgeInd]
        have hpn : (pu : ℝ) * (#s : ℝ) ≤ (1 / (n : ℝ)) * n :=
          mul_le_mul hhi hs_card (Nat.cast_nonneg _) (by positivity)
        rw [one_div_mul_cancel hn_pos.ne'] at hpn
        linarith
      refine (measureReal_sum_ge_one_add_mul_upper_le_exp h_indep
        (fun e _ ↦ aemeasurable_edgeInd n pu e) (fun e _ ↦ ae_mem_Icc_edgeInd n pu e)
        (sum_pos_or_zero_edgeInd hp_pos s) hm_le (by linarith) (by norm_num)).trans ?_
      have hexp_le : Real.exp (-Real.log n * (9 : ℝ) ^ 2 / (2 + 2 * (9 : ℝ) / 3)) ≤
          Real.exp (-3 * Real.log n) := by
        refine Real.exp_le_exp.mpr ?_
        norm_num
        linarith
      have hexp_eq : Real.exp (-3 * Real.log n) = 1 / (n : ℝ) ^ 3 := by
        have hlog_inv : -3 * Real.log n = Real.log (1 / (n : ℝ) ^ 3) := by
          rw [one_div, Real.log_inv, Real.log_pow]
          ring
        rw [hlog_inv, Real.exp_log (by positivity)]
      exact hexp_eq ▸ hexp_le
  calc
    (randMeasure n pu).real (⋃ q : Fin n × Fin n,
        {ω | 10 * Real.log n ≤
          ((randHypergraph ω).toMultiHypergraph.pairCodegree q.1 q.2 : ℝ)}) ≤
        ∑ q : Fin n × Fin n, (randMeasure n pu).real {ω | 10 * Real.log n ≤
          ((randHypergraph ω).toMultiHypergraph.pairCodegree q.1 q.2 : ℝ)} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _q : Fin n × Fin n, (1 / (n : ℝ) ^ 3) := Finset.sum_le_sum fun q _ ↦ hq_bound q
    _ = 1 / (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        field_simp [hn_pos.ne']
    _ ≤ 1 / 5 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        linarith

private lemma prob_bad_kcut_le {n : ℕ} (hn : 1000 ≤ n) (pu : unitInterval)
    (hp_pos : 0 < (pu : ℝ))
    (hsqrt_n_ge : 6 ≤ Real.sqrt (pu : ℝ) * (n : ℝ)) :
    let M_c : ℝ := (pu : ℝ) * (n : ℝ) ^ 3 / 27
    let δ_c : ℝ := 18 / (Real.sqrt (pu : ℝ) * (n : ℝ))
    (randMeasure n pu).real
      (⋃ c : Fin n → Fin 3, {ω | (1 + δ_c) * M_c ≤ ((randHypergraph ω).kCutCard 3 c : ℝ)}) ≤
      1 / 5 := by
  intro M_c δ_c
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_pos : 0 < Real.sqrt (pu : ℝ) := Real.sqrt_pos.mpr hp_pos
  have h_indep := iIndepFun_edgeInd n pu
  have hδ_c_pos : 0 < δ_c := by positivity
  have hδ_c_le : δ_c ≤ 3 := by
    dsimp only [δ_c]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hMc_pos : 0 < M_c := by positivity
  have hrate_c : 3 * (n : ℝ) ≤ M_c * δ_c ^ 2 / (2 + 2 * δ_c / 3) := by
    have hnum : M_c * δ_c ^ 2 = 12 * (n : ℝ) := by
      dsimp only [M_c, δ_c]
      rw [div_pow, mul_pow, Real.sq_sqrt hp_pos.le]
      field_simp [hp_pos.ne', hn_pos.ne']
      ring
    rw [hnum, le_div_iff₀ (by positivity)]
    have h4 : 2 + 2 * δ_c / 3 ≤ 4 := by linarith
    calc
      3 * (n : ℝ) * (2 + 2 * δ_c / 3) ≤ 3 * (n : ℝ) * 4 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 12 * (n : ℝ) := by ring
  have hc_bound : ∀ c : Fin n → Fin 3,
      (randMeasure n pu).real {ω | (1 + δ_c) * M_c ≤ ((randHypergraph ω).kCutCard 3 c : ℝ)} ≤
        Real.exp (-3 * (n : ℝ)) := by
    intro c
    classical
    let P_c : Finset (Fin n) → Prop := fun f ↦ ∀ i : Fin 3, ∃ v ∈ f, c v = i
    set s : Finset ↥(edgeTriples n) := Finset.univ.filter fun e : ↥(edgeTriples n) ↦ P_c e.1
    have hset : {ω | (1 + δ_c) * M_c ≤ ((randHypergraph ω).kCutCard 3 c : ℝ)} =
        {ω | (1 + δ_c) * M_c ≤ ∑ e ∈ s, edgeInd e ω} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, kCutCard_eq_card_filter_edges,
        Subsingleton.elim (Classical.decPred P_c) inferInstance,
        card_filter_randHypergraph_edges_eq_sum]
    rw [hset]
    have hs_card : (#s : ℝ) ≤ (n : ℝ) ^ 3 / 27 := by
      dsimp only [s]
      rw [card_filter_subtype_edgeTriples P_c]
      convert card_edgeTriples_cut_le_cube_div_twenty_seven c
    have hm_le : (∑ e ∈ s, ∫ ω, edgeInd e ω ∂(randMeasure n pu)) ≤ M_c := by
      rw [sum_integral_edgeInd]
      dsimp only [M_c]
      linarith [mul_le_mul_of_nonneg_left hs_card hp_pos.le]
    refine (measureReal_sum_ge_one_add_mul_upper_le_exp h_indep
      (fun e _ ↦ aemeasurable_edgeInd n pu e) (fun e _ ↦ ae_mem_Icc_edgeInd n pu e)
      (sum_pos_or_zero_edgeInd hp_pos s) hm_le hMc_pos hδ_c_pos).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hn1 : -M_c * δ_c ^ 2 / (2 + 2 * δ_c / 3) =
        -(M_c * δ_c ^ 2 / (2 + 2 * δ_c / 3)) := by ring
    linarith
  calc
    (randMeasure n pu).real
        (⋃ c : Fin n → Fin 3, {ω | (1 + δ_c) * M_c ≤ ((randHypergraph ω).kCutCard 3 c : ℝ)}) ≤
        ∑ c : Fin n → Fin 3,
          (randMeasure n pu).real {ω | (1 + δ_c) * M_c ≤ ((randHypergraph ω).kCutCard 3 c : ℝ)} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _c : Fin n → Fin 3, Real.exp (-3 * (n : ℝ)) := Finset.sum_le_sum fun c _ ↦ hc_bound c
    _ = (3 * Real.exp (-3 : ℝ)) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow,
          ← Real.exp_nat_mul]
        congr 2
        ring
    _ ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_left₀ (by positivity) three_mul_exp_neg_three_le_half n
    _ ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ 1 / 5 := by norm_num

private lemma exists_uniformHypergraph_large {n : ℕ} (hn : 1000 ≤ n) {p : ℝ}
    (hlo : (10 * Real.log n) / (n : ℝ) ^ 2 ≤ p) (hhi : p ≤ 1 / (n : ℝ)) :
    ∃ H : UniformHypergraph 3 (Fin n),
      (1 / 24 : ℝ) * (p * (n : ℝ) ^ 3) ≤ (#H.edges : ℝ) ∧
        (#H.edges : ℝ) ≤ (1 / 4 : ℝ) * (p * (n : ℝ) ^ 3) ∧
        (H.toMultiHypergraph.maxDegree : ℝ) ≤ 2 * (p * (n : ℝ) ^ 2) ∧
        (H.toMultiHypergraph.maxPairCodegree : ℝ) ≤ 10 * Real.log n ∧
        H.surplus 3 ≤ Real.sqrt p * (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1000 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog6 : 6 < Real.log n := six_lt_log_of_thousand_le hn
  have hpn2 : 60 ≤ p * (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hlo (sq_nonneg (n : ℝ))
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn_pos.ne')] at hmul
    linarith
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hlo
  have hp_le_one : p ≤ 1 := hhi.trans (div_le_one_of_le₀ (by linarith) hn_pos.le)
  let pu : unitInterval := ⟨p, hp_pos.le, hp_le_one⟩
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqrt_n_ge : 6 ≤ Real.sqrt p * (n : ℝ) := by
    have hsq : (6 : ℝ) ^ 2 ≤ (Real.sqrt p * (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp_pos.le]
      linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 2 ≠ 0)).mp hsq
  have : IsProbabilityMeasure (randMeasure n pu) := (iIndepFun_edgeInd n pu).isProbabilityMeasure
  set m_e : ℝ := p * (n.choose 3 : ℝ)
  set δ_e : ℝ := 3 / (Real.sqrt p * (n : ℝ))
  set M_c : ℝ := p * (n : ℝ) ^ 3 / 27
  set δ_c : ℝ := 18 / (Real.sqrt p * (n : ℝ))
  obtain ⟨hB₁, hB₂⟩ := prob_bad_edges_tails hn pu hp_pos hsqrt_n_ge
  have hB₃ := prob_bad_degree_le hn pu hp_pos hlo
  have hB₄ := prob_bad_codegree_le hn pu hp_pos hhi
  have hB₅ := prob_bad_kcut_le hn pu hp_pos hsqrt_n_ge
  let B₁ : Set (↥(edgeTriples n) → ℕ) :=
    {ω | (#(randHypergraph ω).edges : ℝ) ≤ (1 - δ_e) * m_e}
  let B₂ : Set (↥(edgeTriples n) → ℕ) :=
    {ω | (1 + δ_e) * m_e ≤ (#(randHypergraph ω).edges : ℝ)}
  let B₃ : Set (↥(edgeTriples n) → ℕ) :=
    ⋃ v : Fin n, {ω | 2 * (p * (n : ℝ) ^ 2) ≤ ((randHypergraph ω).degree v : ℝ)}
  let B₄ : Set (↥(edgeTriples n) → ℕ) :=
    ⋃ q : Fin n × Fin n,
      {ω | 10 * Real.log n ≤ ((randHypergraph ω).toMultiHypergraph.pairCodegree q.1 q.2 : ℝ)}
  let B₅ : Set (↥(edgeTriples n) → ℕ) :=
    ⋃ c : Fin n → Fin 3, {ω | (1 + δ_c) * M_c ≤ ((randHypergraph ω).kCutCard 3 c : ℝ)}
  let B : Set (↥(edgeTriples n) → ℕ) := B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅)))
  have hB_lt_one : (randMeasure n pu).real B < 1 := by
    have u1 := measureReal_union_le (μ := randMeasure n pu) B₁ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅)))
    have u2 := measureReal_union_le (μ := randMeasure n pu) B₂ (B₃ ∪ (B₄ ∪ B₅))
    have u3 := measureReal_union_le (μ := randMeasure n pu) B₃ (B₄ ∪ B₅)
    have u4 := measureReal_union_le (μ := randMeasure n pu) B₄ B₅
    change (randMeasure n pu).real B₁ < 1 / 5 at hB₁
    change (randMeasure n pu).real B₂ ≤ 1 / 5 at hB₂
    change (randMeasure n pu).real B₃ ≤ 1 / 5 at hB₃
    change (randMeasure n pu).real B₄ ≤ 1 / 5 at hB₄
    change (randMeasure n pu).real B₅ ≤ 1 / 5 at hB₅
    linarith
  have hex_good : ∃ ω : ↥(edgeTriples n) → ℕ, ω ∉ B := by
    by_contra hall
    push Not at hall
    have huniv : B = Set.univ := Set.eq_univ_of_forall hall
    rw [huniv, probReal_univ] at hB_lt_one
    exact lt_irrefl 1 hB_lt_one
  obtain ⟨ω, hω⟩ := hex_good
  simp only [B, Set.mem_union, not_or] at hω
  rcases hω with ⟨hnot1, hnot2, hnot3, hnot4, hnot5⟩
  set H := randHypergraph ω
  have h1 : (1 - δ_e) * m_e ≤ (#H.edges : ℝ) := le_of_not_ge hnot1
  have h2 : (#H.edges : ℝ) ≤ (1 + δ_e) * m_e := le_of_not_ge hnot2
  simp only [B₃, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot3
  simp only [B₄, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot4
  simp only [B₅, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot5
  obtain ⟨hch_lo, hch_hi, hch_surp⟩ := choose_three_cast_bounds (by omega : 6 ≤ n)
  have hδ_e_le_half : δ_e ≤ 1 / 2 := by
    dsimp only [δ_e]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · have hhalf : (1 / 2 : ℝ) * m_e ≤ (1 - δ_e) * m_e :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hlo_me : (1 / 12 : ℝ) * (p * (n : ℝ) ^ 3) ≤ m_e := by
      dsimp only [m_e]
      linarith [mul_le_mul_of_nonneg_left hch_lo hp_pos.le]
    linarith
  · have hthree_halves : (1 + δ_e) * m_e ≤ (3 / 2 : ℝ) * m_e :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hhi_me : m_e ≤ (1 / 6 : ℝ) * (p * (n : ℝ) ^ 3) := by
      dsimp only [m_e]
      linarith [mul_le_mul_of_nonneg_left hch_hi hp_pos.le]
    linarith
  · obtain ⟨v, hv⟩ : ∃ v : Fin n, H.toMultiHypergraph.maxDegree ≤ H.degree v := by
      by_cases hemp : H.toMultiHypergraph.verts = ∅
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [MultiHypergraph.maxDegree_def, hemp, Finset.sup_empty]
        exact Nat.zero_le _
      · obtain ⟨v, _, hv_sup⟩ := Finset.exists_mem_eq_sup H.toMultiHypergraph.verts
          (Finset.nonempty_iff_ne_empty.mpr hemp) H.toMultiHypergraph.degree
        refine ⟨v, ?_⟩
        rw [MultiHypergraph.maxDegree_def, hv_sup, degree_toMultiHypergraph]
    have hv_real : (H.toMultiHypergraph.maxDegree : ℝ) ≤ (H.degree v : ℝ) := by exact_mod_cast hv
    exact hv_real.trans (hnot3 v).le
  · obtain ⟨u, v, huv_le⟩ : ∃ u v : Fin n,
        H.toMultiHypergraph.maxPairCodegree ≤ H.toMultiHypergraph.pairCodegree u v := by
      by_cases hemp : H.toMultiHypergraph.verts = ∅
      · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ?_⟩
        rw [MultiHypergraph.maxPairCodegree_def, hemp, Finset.sup_empty]
        exact Nat.zero_le _
      · have hne := Finset.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨u, _, hu_sup⟩ := Finset.exists_mem_eq_sup H.toMultiHypergraph.verts hne
          (fun x ↦ H.toMultiHypergraph.verts.sup fun w ↦ H.toMultiHypergraph.pairCodegree x w)
        obtain ⟨v, _, hv_sup⟩ := Finset.exists_mem_eq_sup H.toMultiHypergraph.verts hne
          (fun w ↦ H.toMultiHypergraph.pairCodegree u w)
        refine ⟨u, v, ?_⟩
        rw [MultiHypergraph.maxPairCodegree_def, hu_sup, hv_sup]
    have hreal : (H.toMultiHypergraph.maxPairCodegree : ℝ) ≤
        (H.toMultiHypergraph.pairCodegree u v : ℝ) := by exact_mod_cast huv_le
    exact hreal.trans (hnot4 (u, v)).le
  · rw [surplus_three_eq]
    obtain ⟨c, hc⟩ := H.toMultiHypergraph.exists_kCutCard_eq_maxKCut (by decide : 0 < 3)
    have hc_cut : (H.maxKCut 3 : ℝ) ≤ (1 + δ_c) * M_c := by
      rw [maxKCut_def, ← hc, ← kCutCard_def]
      exact (hnot5 c).le
    have hMc_expand : (1 + δ_c) * M_c =
        p * (n : ℝ) ^ 3 / 27 + (2 / 3 : ℝ) * (Real.sqrt p * (n : ℝ) ^ 2) := by
      rw [one_add_mul]
      congr 1
      dsimp only [M_c, δ_c]
      nth_rw 2 [← Real.sq_sqrt hp_pos.le]
      field_simp [hsqrt_pos.ne', hn_pos.ne']
      ring
    have hδ_me : δ_e * m_e ≤ (1 / 2 : ℝ) * (Real.sqrt p * (n : ℝ) ^ 2) := by
      have hme_le : m_e ≤ p * (n : ℝ) ^ 3 / 6 := by
        dsimp only [m_e]
        linarith [mul_le_mul_of_nonneg_left hch_hi hp_pos.le]
      have hprod : δ_e * (p * (n : ℝ) ^ 3 / 6) =
          (1 / 2 : ℝ) * (Real.sqrt p * (n : ℝ) ^ 2) := by
        dsimp only [δ_e]
        nth_rw 2 [← Real.sq_sqrt hp_pos.le]
        field_simp [hsqrt_pos.ne', hn_pos.ne']
        ring
      linarith [mul_le_mul_of_nonneg_left hme_le (by positivity : 0 ≤ δ_e)]
    have hmain_diff :
        p * (n : ℝ) ^ 3 / 27 - (2 / 9 : ℝ) * m_e ≤ (1 / 9 : ℝ) * (p * (n : ℝ) ^ 2) := by
      have hmul_surp := mul_le_mul_of_nonneg_left hch_surp hp_pos.le
      dsimp only [m_e]
      linarith
    have hp_le_sqrt : p * (n : ℝ) ^ 2 ≤ Real.sqrt p * (n : ℝ) ^ 2 := by
      have hsqrt1 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp_le_one
      have hle_p : p ≤ Real.sqrt p := by
        calc
          p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp_pos.le).symm
          _ ≤ Real.sqrt p * 1 := mul_le_mul_of_nonneg_left hsqrt1 (Real.sqrt_nonneg p)
          _ = Real.sqrt p := mul_one _
      exact mul_le_mul_of_nonneg_right hle_p (sq_nonneg _)
    linarith

/-! ### Main probabilistic construction theorem and corollaries -/

/-- **Probabilistic construction of nearly-linear `3`-uniform hypergraphs with small `3`-cut
surplus**: there exist universal positive constants `c₁, c₂, c₃, c₄, c₅ > 0` such that for every
`n ≥ 2` and every density `p` with `(10 * Real.log n) / n ^ 2 ≤ p ≤ 1 / n`, there exists an
`n`-vertex `3`-uniform hypergraph `H : UniformHypergraph 3 (Fin n)` with `Θ(p n ^ 3)` edges,
maximum degree `O(p n ^ 2)`, maximum pair codegree `O(log n)`, and `3`-cut surplus
`H.surplus 3 = O(√p n ^ 2)`. -/
theorem exists_uniformHypergraph_linear_regime :
    ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ},
        (10 * Real.log n) / (n : ℝ) ^ 2 ≤ p → p ≤ 1 / (n : ℝ) →
        ∃ H : UniformHypergraph 3 (Fin n),
          c₁ * (p * (n : ℝ) ^ 3) ≤ (#H.edges : ℝ) ∧
            (#H.edges : ℝ) ≤ c₂ * (p * (n : ℝ) ^ 3) ∧
            (H.toMultiHypergraph.maxDegree : ℝ) ≤ c₃ * (p * (n : ℝ) ^ 2) ∧
            (H.toMultiHypergraph.maxPairCodegree : ℝ) ≤ c₄ * Real.log n ∧
            H.surplus 3 ≤ c₅ * (Real.sqrt p * (n : ℝ) ^ 2) := by
  refine ⟨1 / 24, 1 / 4, 200, 1000, 200, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  intro n hn2 p hlo hhi
  by_cases hn35 : n ≤ 35
  · exact False.elim (no_valid_p_of_le_thirty_five hn2 hn35 hlo hhi)
  · by_cases hn1000 : n < 1000
    · exact exists_uniformHypergraph_intermediate (by omega) hn1000 hlo hhi
    · obtain ⟨H, h1, h2, h3, h4, h5⟩ := exists_uniformHypergraph_large (by omega) hlo hhi
      have hlog_pos : 0 < Real.log n :=
        lt_trans (by norm_num) (six_lt_log_of_thousand_le (by omega))
      have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hlo
      refine ⟨H, h1, h2, ?_, ?_, ?_⟩
      · nlinarith [ (by positivity : 0 ≤ p * (n : ℝ) ^ 2) ]
      · linarith
      · nlinarith [ (by positivity : 0 ≤ Real.sqrt p * (n : ℝ) ^ 2) ]

/-- Reformulation of `exists_uniformHypergraph_linear_regime` directly via
`UniformHypergraph.maxDegree` and pairwise `UniformHypergraph.codegree {u, v}`. -/
theorem exists_uniformHypergraph_linear_regime_maxDegree :
    ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧
      ∀ {n : ℕ} (hn2 : 2 ≤ n) {p : ℝ},
        (10 * Real.log n) / (n : ℝ) ^ 2 ≤ p → p ≤ 1 / (n : ℝ) →
        ∃ H : UniformHypergraph 3 (Fin n),
          c₁ * (p * (n : ℝ) ^ 3) ≤ (#H.edges : ℝ) ∧
            (#H.edges : ℝ) ≤ c₂ * (p * (n : ℝ) ^ 3) ∧
            (@UniformHypergraph.maxDegree 3 (Fin n) _ _ ⟨⟨0, by omega⟩⟩ H : ℝ) ≤
              c₃ * (p * (n : ℝ) ^ 2) ∧
            (∀ u v : Fin n, u ≠ v → (H.codegree {u, v} : ℝ) ≤ c₄ * Real.log n) ∧
            H.surplus 3 ≤ c₅ * (Real.sqrt p * (n : ℝ) ^ 2) := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, hc₁, hc₂, hc₃, hc₄, hc₅, hall⟩ :=
    exists_uniformHypergraph_linear_regime
  refine ⟨c₁, c₂, c₃, c₄, c₅, hc₁, hc₂, hc₃, hc₄, hc₅, ?_⟩
  intro n hn2 p hlo hhi
  have : NeZero n := ⟨by omega⟩
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := hall hn2 hlo hhi
  have hmax : H.maxDegree ≤ H.toMultiHypergraph.maxDegree :=
    maxDegree_le_of_forall_degree_le fun v ↦ by
      rw [← degree_toMultiHypergraph]
      exact H.toMultiHypergraph.degree_le_maxDegree v
  refine ⟨H, h1, h2, (Nat.cast_le.mpr hmax).trans h3, fun u v huv ↦ ?_, h5⟩
  have hcod : H.codegree {u, v} ≤ H.toMultiHypergraph.maxPairCodegree := by
    have heq := H.pairCodegree_toMultiHypergraph u v
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv] at heq
    rw [← heq]
    exact H.toMultiHypergraph.pairCodegree_le_maxPairCodegree u v
  exact (Nat.cast_le.mpr hcod).trans h4

/-- **Almost-linear `p = 1 / n` tightness specialization**: there exist universal constants
`c₁, c₂, c₃, c₄, c₅ > 0` such that for every `n ≥ 36`, there exists
`H : UniformHypergraph 3 (Fin n)` with `c₁ * n ^ 2 ≤ #H.edges ≤ c₂ * n ^ 2`, maximum degree at
most `c₃ * n`, maximum pair codegree at most `c₄ * log n`, and `3`-cut surplus
`H.surplus 3 ≤ c₅ * (#H.edges : ℝ) ^ (3 / 4 : ℝ)`. -/
theorem exists_uniformHypergraph_almost_linear_tightness :
    ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧
      ∀ {n : ℕ}, 36 ≤ n →
        ∃ H : UniformHypergraph 3 (Fin n),
          c₁ * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) ∧
            (#H.edges : ℝ) ≤ c₂ * (n : ℝ) ^ 2 ∧
            (H.toMultiHypergraph.maxDegree : ℝ) ≤ c₃ * (n : ℝ) ∧
            (H.toMultiHypergraph.maxPairCodegree : ℝ) ≤ c₄ * Real.log n ∧
            H.surplus 3 ≤ c₅ * (#H.edges : ℝ) ^ ((3 : ℝ) / 4) := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, hc₁, hc₂, hc₃, hc₄, hc₅, hall⟩ :=
    exists_uniformHypergraph_linear_regime
  have hc₁_rpow : 0 < c₁ ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hc₁ _
  refine ⟨c₁, c₂, c₃, c₄, c₅ / c₁ ^ ((3 : ℝ) / 4), hc₁, hc₂, hc₃, hc₄,
    div_pos hc₅ hc₁_rpow, ?_⟩
  intro n hn36
  have hn_pos : (0 : ℝ) < n := by positivity
  obtain ⟨H, h1, h2, h3, h4, h5⟩ :=
    hall (by omega : 2 ≤ n) (ten_mul_log_div_sq_le_inv_of_thirty_six_le hn36) (le_refl _)
  have h1' : c₁ * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) := by
    have h : (1 / (n : ℝ)) * (n : ℝ) ^ 3 = (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
    rwa [h] at h1
  have h2' : (#H.edges : ℝ) ≤ c₂ * (n : ℝ) ^ 2 := by
    have h : (1 / (n : ℝ)) * (n : ℝ) ^ 3 = (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
    rwa [h] at h2
  have h3' : (H.toMultiHypergraph.maxDegree : ℝ) ≤ c₃ * (n : ℝ) := by
    have h : (1 / (n : ℝ)) * (n : ℝ) ^ 2 = n := by field_simp [hn_pos.ne']
    rwa [h] at h3
  have hrpow_le : (c₁ * (n : ℝ) ^ 2) ^ ((3 : ℝ) / 4) ≤ (#H.edges : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) h1' (by norm_num)
  have hrpow_eq : (c₁ * (n : ℝ) ^ 2) ^ ((3 : ℝ) / 4) =
      c₁ ^ ((3 : ℝ) / 4) * (Real.sqrt (1 / (n : ℝ)) * (n : ℝ) ^ 2) := by
    rw [Real.mul_rpow hc₁.le (sq_nonneg _)]
    congr 1
    have hlhs : (((n : ℝ) ^ 2) ^ ((3 : ℝ) / 4)) ^ 2 = (n : ℝ) ^ 3 := by
      have hexp_eq : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 4 * (2 : ℕ)) = ((3 : ℕ) : ℝ) := by norm_num
      rw [← Real.rpow_natCast (((n : ℝ) ^ 2) ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul (sq_nonneg _),
        ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le, hexp_eq, Real.rpow_natCast]
    have hrhs : (Real.sqrt (1 / (n : ℝ)) * (n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne']
    exact (pow_left_inj₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
      (hlhs.trans hrhs.symm)
  refine ⟨H, h1', h2', h3', h4, ?_⟩
  have hscale := mul_le_mul_of_nonneg_left hrpow_le (div_nonneg hc₅.le hc₁_rpow.le)
  rw [hrpow_eq, ← mul_assoc, div_mul_cancel₀ _ hc₁_rpow.ne'] at hscale
  exact h5.trans hscale

/-- **Intended-domain joint non-vacuity witness** at `n = 36, p = 1 / 36` and
`n = 1000, p = 1 / 1000`, verifying joint consistency of `2 ≤ n`,
`(10 * Real.log n) / n ^ 2 ≤ p ≤ 1 / n`, and positive edge counts on both concrete vertices. -/
theorem exists_linear_regime_parameter_witness :
    ((2 ≤ (36 : ℕ) ∧
        (10 * Real.log (36 : ℕ)) / ((36 : ℕ) : ℝ) ^ 2 ≤ (1 / 36 : ℝ) ∧
        (1 / 36 : ℝ) ≤ 1 / ((36 : ℕ) : ℝ)) ∧
      ∃ H₃₆ : UniformHypergraph 3 (Fin 36), 0 < #H₃₆.edges) ∧
    ((2 ≤ (1000 : ℕ) ∧
        (10 * Real.log (1000 : ℕ)) / ((1000 : ℕ) : ℝ) ^ 2 ≤ (1 / 1000 : ℝ) ∧
        (1 / 1000 : ℝ) ≤ 1 / ((1000 : ℕ) : ℝ)) ∧
      ∃ H₁₀₀₀ : UniformHypergraph 3 (Fin 1000), 0 < #H₁₀₀₀.edges) := by
  obtain ⟨c₁, _, _, _, _, hc₁, _, _, _, _, hall⟩ := exists_uniformHypergraph_linear_regime
  have h36_lo : (10 * Real.log (36 : ℕ)) / ((36 : ℕ) : ℝ) ^ 2 ≤ (1 / 36 : ℝ) := by
    simpa using ten_mul_log_div_sq_le_inv_of_thirty_six_le (le_refl 36)
  have h1000_lo : (10 * Real.log (1000 : ℕ)) / ((1000 : ℕ) : ℝ) ^ 2 ≤ (1 / 1000 : ℝ) := by
    simpa using ten_mul_log_div_sq_le_inv_of_thirty_six_le (by decide : 36 ≤ 1000)
  obtain ⟨H₃₆, hH₃₆, -⟩ := hall (by decide : 2 ≤ 36) h36_lo (by norm_num)
  obtain ⟨H₁₀₀₀, hH₁₀₀₀, -⟩ := hall (by decide : 2 ≤ 1000) h1000_lo (by norm_num)
  have hpos36 : (0 : ℝ) < (#H₃₆.edges : ℝ) := lt_of_lt_of_le (by positivity) hH₃₆
  have hpos1000 : (0 : ℝ) < (#H₁₀₀₀.edges : ℝ) := lt_of_lt_of_le (by positivity) hH₁₀₀₀
  exact ⟨⟨⟨by decide, h36_lo, by norm_num⟩, H₃₆, Nat.cast_pos.mp hpos36⟩,
    ⟨⟨by decide, h1000_lo, by norm_num⟩, H₁₀₀₀, Nat.cast_pos.mp hpos1000⟩⟩

end Papers.arxiv_2410_01682
