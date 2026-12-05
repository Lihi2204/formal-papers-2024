/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Filipovski, "A partial proof of
   the Brouwer's conjecture", arXiv:2412.12952, https://arxiv.org/abs/2412.12952, DOI:
   https://doi.org/10.1016/j.laa.2026.05.024. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12952.PartialSumBounds

/-!
# Sparse-Regime Partial Proof of Brouwer's Conjecture (`arXiv:2412.12952`)

Formalization under standard Lean axioms of the sparse-graph regime (Theorem 5 and Remark 6) of
Slobodan Filipovski, *A partial proof of the Brouwer's conjecture* (`arXiv:2412.12952`):

1. **Sparse-regime Brouwer bound and interval non-emptiness (Theorem 5)**:
   - Establishes the strict upper bound (`\eqref{bitna}`)
     $$S_k(G) < m + \sqrt{k\left(\frac{2m^2}{n - 1} + mn + \frac{n^2}{4}\right)}$$
     whenever $\lvert V\rvert \le \lvert E(G)\rvert$ on a nonempty finite vertex set and $1 \le k$.
   - Proves `Papers.arxiv_2412_12952.satisfiesBrouwerBound_of_cube_root_le`: for any finite simple
     graph `G` with $\lvert V\rvert \le \lvert E(G)\rvert$, Brouwer's bound
     $S_k(G) \le \lvert E(G)\rvert + \binom{k + 1}{2}$ holds for every natural number
     $k \ge \sqrt[3]{\frac{8m^2}{n - 1} + 4mn + n^2}$.
   - Characterizes the strict upper endpoint $\sqrt[3]{\frac{8m^2}{n - 1} + 4mn + n^2} < n$ via the
     quadratic inequality $8m^2 + 4mn(n - 1) - n^2(n - 1)^2 < 0$ (`\eqref{quadratic}`), and proves
     `Papers.arxiv_2412_12952.cube_root_lt_card_of_le_sqrt_three_bound` under
     $n \le m \le \frac{\sqrt{3} - 1}{4}(n - 1)n$ (using irrationality of $\sqrt{3}$ in the form
     $a^2 \ne 3b^2$ for positive integers $b$ to upgrade weak $\le$ to strict $<$).
   - Bundles both conclusions in
     `Papers.arxiv_2412_12952.cube_root_lt_card_and_satisfiesBrouwerBound`.
2. **Illustrations on $100$-vertex graphs (Remark 6)**:
   - Proves the exact integer edge-count range equivalence
     $100 \le m \le \frac{\sqrt{3} - 1}{4} \cdot 100 \cdot 99 \iff 100 \le m \le 1811$
     (`sparse_edge_range_fin_hundred_iff` and
     `card_le_edgeFinset_and_le_sqrt_three_bound_fin_hundred_iff`).
   - Proves a general ceiling characterization `cube_root_fin_hundred_interval_iff` for the
     $n = 100$ cube-root $k$-interval and instantiates both the exact integer $k$-interval
     equivalence and Brouwer's bound on `SimpleGraph (Fin 100)` across all seven rows
     $(m, k_{\min}) \in \{(100, 38), (200, 46), (300, 52), (400, 57), (500, 62), (600, 66),
     (700, 70)\}$ (`sparse_table_fin_hundred_interval_iff` and
     `satisfiesBrouwerBound_fin_hundred_of_sparse_table`).
3. **Intended-domain non-vacuity witnesses**:
   - Proves `exists_connected_nondeg_fin_hundred_sparse_table_witness`: for each of the seven pairs
     $(m, k_{\min})$ in Remark 6's table, constructs a connected, non-edgeless, non-complete,
     non-star graph `G : SimpleGraph (Fin 100)` with `#G.edgeFinset = m` jointly satisfying all
     hypotheses of Theorem 5 and satisfying Brouwer's bound at interior indices
     $k = k_{\min} \le 70 < 97$.
   - Proves `cycleGraph_seven_sparse_regime_witness`: concrete minimal nonempty witness on
     `cycleGraph 7` ($n = 7$, $m = 7$).

## Main declarations

- **Theorem 5 (sparse-regime Brouwer bound & quadratic endpoint analysis)**:
  `Papers.arxiv_2412_12952.laplacianEigenvalueSum_lt_card_edgeFinset_add_sqrt`,
  `Papers.arxiv_2412_12952.satisfiesBrouwerBound_of_cube_root_le`,
  `Papers.arxiv_2412_12952.cube_root_lt_card_iff_quadratic_neg`,
  `Papers.arxiv_2412_12952.cube_root_lt_card_of_le_sqrt_three_bound`,
  `Papers.arxiv_2412_12952.cube_root_lt_card_and_satisfiesBrouwerBound`.
- **Remark 6 ($n = 100$ edge range & 7-row $k$-interval table)**:
  `Papers.arxiv_2412_12952.sparse_edge_range_fin_hundred_iff`,
  `Papers.arxiv_2412_12952.card_le_edgeFinset_and_le_sqrt_three_bound_fin_hundred_iff`,
  `Papers.arxiv_2412_12952.cube_root_fin_hundred_interval_iff`,
  `Papers.arxiv_2412_12952.sparse_table_fin_hundred_interval_iff`,
  `Papers.arxiv_2412_12952.satisfiesBrouwerBound_fin_hundred_of_sparse_table`.
- **Non-degenerate intended-domain witnesses**:
  `Papers.arxiv_2412_12952.exists_connected_nondeg_fin_hundred_sparse_table_witness`,
  `Papers.arxiv_2412_12952.cycleGraph_seven_sparse_regime_witness`.

## Source correspondence

Corresponds to `main.tex` (lines 203–253):
- Theorem 5 (`main.tex` lines 203–224):
  - `\eqref{bitna}` (lines 206–209): `laplacianEigenvalueSum_lt_card_edgeFinset_add_sqrt`.
  - Cube-root lower-bound sufficiency (lines 210–213): `satisfiesBrouwerBound_of_cube_root_le`.
  - `\eqref{quadratic}` equivalence and strict upper-endpoint verification (lines 214–220):
    `cube_root_lt_card_iff_quadratic_neg`, `cube_root_lt_card_of_le_sqrt_three_bound`.
  - Full bundled Theorem 5 statement (lines 203–205): `cube_root_lt_card_and_satisfiesBrouwerBound`.
- Remark 6 (`main.tex` lines 226–251):
  - $n = 100$ edge-count range $100 \le m \le 1811$ (lines 226–227):
    `sparse_edge_range_fin_hundred_iff`,
    `card_le_edgeFinset_and_le_sqrt_three_bound_fin_hundred_iff`.
  - 7-row $(m, k)$ table for $m \in \{100, 200, 300, 400, 500, 600, 700\}$ (lines 228–250):
    `cube_root_fin_hundred_interval_iff`, `sparse_table_fin_hundred_interval_iff`,
    `satisfiesBrouwerBound_fin_hundred_of_sparse_table`.
- Intended-domain non-vacuity witnesses:
  `exists_connected_nondeg_fin_hundred_sparse_table_witness`,
  `cycleGraph_seven_sparse_regime_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_12952

open SimpleGraph
open scoped Finset

/-! ### 1. Sparse-Regime Partial Proof of Brouwer's Conjecture -/

section SparseRegime

private lemma rpow_one_third_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ ((1 : ℝ) / 3) ≤ y ↔ x ≤ y ^ 3 := by
  constructor
  · intro h
    have h3 : (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ y ^ 3 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hx _) h 3
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hx,
      show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h3
  · intro h
    have h3 : x ^ ((1 : ℝ) / 3) ≤ (y ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hx h (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hy,
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h3

private lemma rpow_one_third_lt_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ ((1 : ℝ) / 3) < y ↔ x < y ^ 3 := by
  constructor
  · intro h
    have h3 : (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < y ^ 3 :=
      pow_lt_pow_left₀ h (Real.rpow_nonneg hx _) (by decide)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hx,
      show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h3
  · intro h
    have h3 : x ^ ((1 : ℝ) / 3) < (y ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow hx h (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hy,
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h3

private lemma two_le_card_of_card_le_edgeFinset {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnm : (Fintype.card V : ℝ) ≤ (#G.edgeFinset : ℝ)) :
    2 ≤ Fintype.card V := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hnm_nat : Fintype.card V ≤ #G.edgeFinset := by exact_mod_cast hnm
  have hch : #G.edgeFinset ≤ (Fintype.card V).choose 2 := G.card_edgeFinset_le_card_choose_two
  by_contra hlt
  have heq : Fintype.card V = 1 := by omega
  rw [heq] at hnm_nat hch
  rw [show (1 : ℕ).choose 2 = 0 by decide] at hch
  omega

private lemma sq_div_two_le_choose_succ_two (k : ℕ) :
    (k : ℝ) ^ 2 / 2 ≤ ((k + 1).choose 2 : ℝ) := by
  have hnat : k ^ 2 ≤ 2 * (k + 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have heven : Even ((k + 1) * k) := Nat.even_mul_pred_self (k + 1)
    obtain ⟨c, hc⟩ := heven
    rw [hc, ← two_mul, Nat.mul_div_cancel_left _ (by omega)]
    linarith [hc]
  have hreal : (k : ℝ) ^ 2 ≤ 2 * ((k + 1).choose 2 : ℝ) := by exact_mod_cast hnat
  linarith

private lemma sq_ne_three_mul_sq : ∀ b a : ℕ, 0 < b → a ^ 2 ≠ 3 * b ^ 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a hb heq
    have ha3 : a % 3 = 0 := by
      have hmod : a % 3 * (a % 3) % 3 = 0 := by
        rw [← Nat.mul_mod, ← sq, heq]
        omega
      have hlt : a % 3 < 3 := Nat.mod_lt a (by omega)
      interval_cases a % 3 <;> omega
    set q := a / 3
    have haq : a = 3 * q := by omega
    have hb_eq : b ^ 2 = 3 * q ^ 2 := by
      rw [haq] at heq
      nlinarith
    have hq_pos : 0 < q := by nlinarith
    have hq_lt : q < b := by nlinarith
    exact ih q hq_lt b hq_pos hb_eq

/-- Strict upper bound on `G.laplacianEigenvalueSum k` (`1 ≤ k`) for any finite simple graph `G` on
a nonempty vertex set satisfying `|V| ≤ |E(G)|`:
$$S_k(G) < \lvert E(G)\rvert + \sqrt{k\left(\frac{2\lvert E(G)\rvert^2}{\lvert V\rvert - 1} +
  \lvert E(G)\rvert\lvert V\rvert + \frac{\lvert V\rvert^2}{4}\right)}.$$ -/
theorem laplacianEigenvalueSum_lt_card_edgeFinset_add_sqrt {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnm : (Fintype.card V : ℝ) ≤ (#G.edgeFinset : ℝ)) {k : ℕ} (hk : 1 ≤ k) :
    G.laplacianEigenvalueSum k <
      (#G.edgeFinset : ℝ) +
        Real.sqrt ((k : ℝ) *
          (2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
            (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
            (Fintype.card V : ℝ) ^ 2 / 4)) := by
  have hn2 : 2 ≤ Fintype.card V := two_le_card_of_card_le_edgeFinset G hnm
  have hn2_real : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn2
  have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  set A : ℝ :=
    2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
      (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
      (Fintype.card V : ℝ) ^ 2 / 4
  have hA_pos : 0 < A := by
    have hdiv_nn : 0 ≤ 2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) :=
      div_nonneg (by positivity) (by linarith)
    have hmul_nn : 0 ≤ (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) := by positivity
    have hsq_pos : 0 < (Fintype.card V : ℝ) ^ 2 / 4 := by nlinarith
    exact add_pos_of_nonneg_of_pos (add_nonneg hdiv_nn hmul_nn) hsq_pos
  have hsqrt_lt : Real.sqrt (((k : ℝ) - 1) * A) < Real.sqrt ((k : ℝ) * A) :=
    Real.sqrt_lt_sqrt (mul_nonneg hk1_nn hA_pos.le) (by linarith)
  exact lt_of_le_of_lt (laplacianEigenvalueSum_le_card_add_sqrt G hn2 hk) (by linarith)

/-- For any finite simple graph `G` with `(Fintype.card V : ℝ) ≤ (#G.edgeFinset : ℝ)` and any
natural number `k` satisfying `((8 * m ^ 2 / (n - 1) + 4 * m * n + n ^ 2) ^ (1 / 3) ≤ k)`,
Brouwer's `k`-th eigenvalue sum bound `G.SatisfiesBrouwerBound k` holds. -/
theorem satisfiesBrouwerBound_of_cube_root_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnm : (Fintype.card V : ℝ) ≤ (#G.edgeFinset : ℝ)) {k : ℕ}
    (hk_lo :
      (8 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
        4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
        (Fintype.card V : ℝ) ^ 2) ^ ((1 : ℝ) / 3) ≤ (k : ℝ)) :
    G.SatisfiesBrouwerBound k := by
  by_cases h0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    rw [G.satisfiesBrouwerBound_iff, G.laplacianEigenvalueSum_isEmpty]
    positivity
  · have hne : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h0)
    have hn2 : 2 ≤ Fintype.card V := two_le_card_of_card_le_edgeFinset G hnm
    have hn2_real : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn2
    set B : ℝ :=
      8 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
        4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
        (Fintype.card V : ℝ) ^ 2
    have hB_pos : 0 < B := by
      have hdiv_nn : 0 ≤ 8 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) :=
        div_nonneg (by positivity) (by linarith)
      have hmul_nn : 0 ≤ 4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) := by positivity
      have hsq_pos : 0 < (Fintype.card V : ℝ) ^ 2 := by nlinarith
      exact add_pos_of_nonneg_of_pos (add_nonneg hdiv_nn hmul_nn) hsq_pos
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_zero : k = 0 := by omega
      have hrpow_pos : 0 < B ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hB_pos _
      rw [hk_zero, Nat.cast_zero] at hk_lo
      linarith
    have hB_le : B ≤ (k : ℝ) ^ 3 :=
      (rpow_one_third_le_iff hB_pos.le (Nat.cast_nonneg k)).mp hk_lo
    have hrad_le :
        (k : ℝ) *
            (2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
              (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
              (Fintype.card V : ℝ) ^ 2 / 4) ≤
          ((k : ℝ) ^ 2 / 2) ^ 2 := by
      have hquarter :
          2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
            (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
            (Fintype.card V : ℝ) ^ 2 / 4 = B / 4 := by
        dsimp [B]
        ring
      rw [hquarter]
      have hmul := mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg k)
      linarith
    have hsqrt_le :
        Real.sqrt ((k : ℝ) *
          (2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
            (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
            (Fintype.card V : ℝ) ^ 2 / 4)) ≤ (k : ℝ) ^ 2 / 2 := by
      calc
        Real.sqrt _ ≤ Real.sqrt (((k : ℝ) ^ 2 / 2) ^ 2) := Real.sqrt_le_sqrt hrad_le
        _ = (k : ℝ) ^ 2 / 2 := Real.sqrt_sq (by positivity)
    have hlt := laplacianEigenvalueSum_lt_card_edgeFinset_add_sqrt G hnm hk_pos
    have hch := sq_div_two_le_choose_succ_two k
    rw [G.satisfiesBrouwerBound_iff]
    linarith

/-- On any finite simple graph `G` with `2 ≤ Fintype.card V`, the strict cube-root inequality
`((8 * m ^ 2 / (n - 1) + 4 * m * n + n ^ 2) ^ (1 / 3) < n)` holds if and only if the quadratic
expression `8 * m ^ 2 + 4 * m * n * (n - 1) - n ^ 2 * (n - 1) ^ 2` is strictly negative. -/
theorem cube_root_lt_card_iff_quadratic_neg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    (8 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
        4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
        (Fintype.card V : ℝ) ^ 2) ^ ((1 : ℝ) / 3) < (Fintype.card V : ℝ) ↔
      8 * (#G.edgeFinset : ℝ) ^ 2 +
        4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) -
        (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1) ^ 2 < 0 := by
  have hn2_card : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (#G.edgeFinset : ℝ)
  have hn1_pos : 0 < n - 1 := by dsimp [n]; linarith
  have hB_nn : 0 ≤ 8 * m ^ 2 / (n - 1) + 4 * m * n + n ^ 2 :=
    add_nonneg (add_nonneg (div_nonneg (by positivity) hn1_pos.le) (by positivity)) (by positivity)
  rw [rpow_one_third_lt_iff hB_nn (by positivity)]
  have hmul_iff :
      8 * m ^ 2 / (n - 1) + 4 * m * n + n ^ 2 < n ^ 3 ↔
        (8 * m ^ 2 / (n - 1) + 4 * m * n + n ^ 2) * (n - 1) < n ^ 3 * (n - 1) :=
    (mul_lt_mul_iff_left₀ hn1_pos).symm
  rw [hmul_iff]
  have hlhs :
      (8 * m ^ 2 / (n - 1) + 4 * m * n + n ^ 2) * (n - 1) =
        8 * m ^ 2 + 4 * m * n * (n - 1) + n ^ 2 * (n - 1) := by
    rw [add_mul, add_mul, div_mul_cancel₀ _ hn1_pos.ne']
  rw [hlhs]
  constructor <;> intro h <;> nlinarith

/-- For any finite simple graph `G` on a nonempty vertex set satisfying
`|V| ≤ |E(G)| ≤ (\sqrt{3} - 1) / 4 * (|V| - 1) * |V|`, the cube-root lower endpoint is strictly
less than `|V|`. -/
theorem cube_root_lt_card_of_le_sqrt_three_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnm : (Fintype.card V : ℝ) ≤ (#G.edgeFinset : ℝ))
    (hm_hi :
      (#G.edgeFinset : ℝ) ≤
        (Real.sqrt 3 - 1) / 4 * ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ)) :
    (8 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
      4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
      (Fintype.card V : ℝ) ^ 2) ^ ((1 : ℝ) / 3) < (Fintype.card V : ℝ) := by
  have hn2 : 2 ≤ Fintype.card V := two_le_card_of_card_le_edgeFinset G hnm
  rw [cube_root_lt_card_iff_quadratic_neg G hn2]
  set n : ℕ := Fintype.card V
  set m : ℕ := #G.edgeFinset
  set N : ℕ := n * (n - 1)
  have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hN_cast : (N : ℝ) = ((n : ℝ) - 1) * (n : ℝ) := by
    dsimp [N]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, mul_comm]
  have hlin : 4 * (m : ℝ) + (N : ℝ) ≤ Real.sqrt 3 * (N : ℝ) := by
    rw [hN_cast]
    linarith
  have hsq_real : (4 * (m : ℝ) + (N : ℝ)) ^ 2 ≤ 3 * (N : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hlin 2
    have h3 : (Real.sqrt 3 * (N : ℝ)) ^ 2 = 3 * (N : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hsq_nat : (4 * m + N) ^ 2 ≤ 3 * N ^ 2 := by exact_mod_cast hsq_real
  have hsq_lt_nat : (4 * m + N) ^ 2 < 3 * N ^ 2 :=
    lt_of_le_of_ne hsq_nat (sq_ne_three_mul_sq N (4 * m + N) hN_pos)
  have hsq_lt_real : (4 * (m : ℝ) + (N : ℝ)) ^ 2 < 3 * (N : ℝ) ^ 2 := by
    exact_mod_cast hsq_lt_nat
  rw [hN_cast] at hsq_lt_real
  nlinarith

/-- Sparse-regime partial verification of Brouwer's conjecture: for every finite simple graph `G`
on a nonempty vertex set `V` with `n = Fintype.card V` and `m = #G.edgeFinset` satisfying
`n ≤ m ≤ (\sqrt{3} - 1) / 4 * (n - 1) * n`, the interval
`[(8 * m ^ 2 / (n - 1) + 4 * m * n + n ^ 2) ^ (1 / 3), n]` has strictly smaller lower endpoint
than `n`, and every natural number `k` in that interval satisfies `G.SatisfiesBrouwerBound k`. -/
theorem cube_root_lt_card_and_satisfiesBrouwerBound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnm : (Fintype.card V : ℝ) ≤ (#G.edgeFinset : ℝ))
    (hm_hi :
      (#G.edgeFinset : ℝ) ≤
        (Real.sqrt 3 - 1) / 4 * ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ)) :
    ((8 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
        4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
        (Fintype.card V : ℝ) ^ 2) ^ ((1 : ℝ) / 3) < (Fintype.card V : ℝ)) ∧
      ∀ k : ℕ,
        (8 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
          4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
          (Fintype.card V : ℝ) ^ 2) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) →
        k ≤ Fintype.card V →
        G.SatisfiesBrouwerBound k :=
  ⟨cube_root_lt_card_of_le_sqrt_three_bound G hnm hm_hi,
    fun _ hk_lo _ ↦ satisfiesBrouwerBound_of_cube_root_le G hnm hk_lo⟩

end SparseRegime

/-! ### 2. Illustration on `100`-Vertex Graphs and Seven-Row Table -/

section HundredVertexTable

/-- For natural numbers `m`, the `100`-vertex sparse-regime edge-count condition
`100 ≤ (m : ℝ) ≤ (\sqrt{3} - 1) / 4 * 100 * 99` holds if and only if `100 ≤ m ≤ 1811`. -/
theorem sparse_edge_range_fin_hundred_iff (m : ℕ) :
    (100 ≤ (m : ℝ) ∧ (m : ℝ) ≤ (Real.sqrt 3 - 1) / 4 * 100 * 99) ↔
      100 ≤ m ∧ m ≤ 1811 := by
  have hsqrt_sq : (2475 * Real.sqrt 3) ^ 2 = (18376875 : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨by exact_mod_cast hlo, ?_⟩
    by_contra hgt
    have hm1812 : (1812 : ℝ) ≤ (m : ℝ) := by
      have : 1812 ≤ m := by omega
      exact_mod_cast this
    have h4287 : (4287 : ℝ) ≤ 2475 * Real.sqrt 3 := by linarith
    have hsq : (4287 : ℝ) ^ 2 ≤ (2475 * Real.sqrt 3) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h4287 2
    linarith
  · rintro ⟨hlo, hhi⟩
    refine ⟨by exact_mod_cast hlo, ?_⟩
    have hm1811 : (m : ℝ) ≤ 1811 := by exact_mod_cast hhi
    have hnn : 0 ≤ 2475 * Real.sqrt 3 := by positivity
    have h4286 : (4286 : ℝ) ≤ 2475 * Real.sqrt 3 := by nlinarith
    linarith

/-- On `SimpleGraph (Fin 100)`, the sparse-regime edge-count bounds
`|V| ≤ |E(G)| ≤ (\sqrt{3} - 1) / 4 * (|V| - 1) * |V|` are equivalent to
`100 ≤ #G.edgeFinset ≤ 1811`. -/
theorem card_le_edgeFinset_and_le_sqrt_three_bound_fin_hundred_iff
    (G : SimpleGraph (Fin 100)) [DecidableRel G.Adj] :
    ((Fintype.card (Fin 100) : ℝ) ≤ (#G.edgeFinset : ℝ) ∧
      (#G.edgeFinset : ℝ) ≤
        (Real.sqrt 3 - 1) / 4 *
          ((Fintype.card (Fin 100) : ℝ) - 1) * (Fintype.card (Fin 100) : ℝ)) ↔
      100 ≤ #G.edgeFinset ∧ #G.edgeFinset ≤ 1811 := by
  rw [Fintype.card_fin]
  have hrhs :
      (Real.sqrt 3 - 1) / 4 * (((100 : ℕ) : ℝ) - 1) * ((100 : ℕ) : ℝ) =
        (Real.sqrt 3 - 1) / 4 * 100 * 99 := by
    norm_num
    ring
  rw [hrhs]
  simpa using sparse_edge_range_fin_hundred_iff #G.edgeFinset

/-- General integer-ceiling characterization for the `100`-vertex sparse-regime cube-root interval:
whenever `99 * (k_min - 1) ^ 3 < 8 * m ^ 2 + 39600 * m + 990000 ≤ 99 * k_min ^ 3`, a natural number
`k` lies in `[(8 * m ^ 2 / 99 + 400 * m + 10000) ^ (1 / 3), 100]` if and only if `k_min ≤ k ≤ 100`.
-/
theorem cube_root_fin_hundred_interval_iff {m k_min k : ℕ}
    (hlo : 99 * (k_min - 1) ^ 3 < 8 * m ^ 2 + 39600 * m + 990000)
    (hhi : 8 * m ^ 2 + 39600 * m + 990000 ≤ 99 * k_min ^ 3) :
    ((8 * (m : ℝ) ^ 2 / 99 + 400 * (m : ℝ) + 10000) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) ∧ k ≤ 100) ↔
      k_min ≤ k ∧ k ≤ 100 := by
  refine and_congr_left fun _ ↦ ?_
  set B : ℝ := 8 * (m : ℝ) ^ 2 / 99 + 400 * (m : ℝ) + 10000
  have hB_nn : 0 ≤ B := by positivity
  rw [rpow_one_third_le_iff hB_nn (Nat.cast_nonneg k)]
  have h99 : 99 * B = ((8 * m ^ 2 + 39600 * m + 990000 : ℕ) : ℝ) := by
    dsimp [B]
    push_cast
    ring
  have hnat_iff : B ≤ (k : ℝ) ^ 3 ↔ 8 * m ^ 2 + 39600 * m + 990000 ≤ 99 * k ^ 3 := by
    have hmul : B ≤ (k : ℝ) ^ 3 ↔ 99 * B ≤ 99 * (k : ℝ) ^ 3 :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hmul, h99]
    norm_cast
  rw [hnat_iff]
  have hk_min_pos : 1 ≤ k_min := by
    by_contra hk0
    have h0 : k_min = 0 := by omega
    rw [h0] at hhi
    omega
  constructor
  · intro hle
    by_contra hlt
    have hk_le : k ≤ k_min - 1 := by omega
    have hpow : k ^ 3 ≤ (k_min - 1) ^ 3 := Nat.pow_le_pow_left hk_le 3
    omega
  · intro hge
    have hpow : k_min ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hge 3
    omega

private lemma sparse_table_fin_hundred_bounds {m k_min : ℕ}
    (hmem : (m, k_min) ∈
      ({(100, 38), (200, 46), (300, 52), (400, 57), (500, 62), (600, 66), (700, 70)} :
        Finset (ℕ × ℕ))) :
    100 ≤ m ∧ m ≤ 700 ∧ 38 ≤ k_min ∧ k_min ≤ 70 ∧
      99 * (k_min - 1) ^ 3 < 8 * m ^ 2 + 39600 * m + 990000 ∧
      8 * m ^ 2 + 39600 * m + 990000 ≤ 99 * k_min ^ 3 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- Exact integer `k`-interval characterization across all seven rows
`(m, k_min) ∈ {(100, 38), (200, 46), (300, 52), (400, 57), (500, 62), (600, 66), (700, 70)}` of the
`100`-vertex sparse-regime table. -/
theorem sparse_table_fin_hundred_interval_iff {m k_min k : ℕ}
    (hmem : (m, k_min) ∈
      ({(100, 38), (200, 46), (300, 52), (400, 57), (500, 62), (600, 66), (700, 70)} :
        Finset (ℕ × ℕ))) :
    ((8 * (m : ℝ) ^ 2 / 99 + 400 * (m : ℝ) + 10000) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) ∧ k ≤ 100) ↔
      k_min ≤ k ∧ k ≤ 100 := by
  obtain ⟨_, _, _, _, hlo, hhi⟩ := sparse_table_fin_hundred_bounds hmem
  exact cube_root_fin_hundred_interval_iff hlo hhi

/-- Graph-level `k`-interval equivalence and Brouwer-bound verification on `SimpleGraph (Fin 100)`
for all seven rows `(m, k_min)` in
`{(100, 38), (200, 46), (300, 52), (400, 57), (500, 62), (600, 66), (700, 70)}`. -/
theorem satisfiesBrouwerBound_fin_hundred_of_sparse_table {m k_min : ℕ}
    (hmem : (m, k_min) ∈
      ({(100, 38), (200, 46), (300, 52), (400, 57), (500, 62), (600, 66), (700, 70)} :
        Finset (ℕ × ℕ)))
    (G : SimpleGraph (Fin 100)) [DecidableRel G.Adj] (hm : #G.edgeFinset = m) :
    (∀ k : ℕ,
      ((8 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card (Fin 100) : ℝ) - 1) +
          4 * (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) +
          (Fintype.card (Fin 100) : ℝ) ^ 2) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) ∧
        k ≤ Fintype.card (Fin 100)) ↔
        k_min ≤ k ∧ k ≤ 100) ∧
    (∀ k : ℕ, k_min ≤ k → k ≤ 100 → G.SatisfiesBrouwerBound k) := by
  obtain ⟨hm100, hm700, _, _, hlo, hhi⟩ := sparse_table_fin_hundred_bounds hmem
  have hexpr :
      8 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card (Fin 100) : ℝ) - 1) +
          4 * (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) +
          (Fintype.card (Fin 100) : ℝ) ^ 2 =
        8 * (m : ℝ) ^ 2 / 99 + 400 * (m : ℝ) + 10000 := by
    rw [hm, Fintype.card_fin]
    norm_num
    ring
  have hiff : ∀ k : ℕ,
      ((8 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card (Fin 100) : ℝ) - 1) +
          4 * (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) +
          (Fintype.card (Fin 100) : ℝ) ^ 2) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) ∧
        k ≤ Fintype.card (Fin 100)) ↔
        k_min ≤ k ∧ k ≤ 100 := fun k ↦ by
    rw [hexpr, Fintype.card_fin]
    exact cube_root_fin_hundred_interval_iff hlo hhi
  have hedge_bounds :
      (Fintype.card (Fin 100) : ℝ) ≤ (#G.edgeFinset : ℝ) ∧
        (#G.edgeFinset : ℝ) ≤
          (Real.sqrt 3 - 1) / 4 *
            ((Fintype.card (Fin 100) : ℝ) - 1) * (Fintype.card (Fin 100) : ℝ) := by
    rw [card_le_edgeFinset_and_le_sqrt_three_bound_fin_hundred_iff, hm]
    exact ⟨hm100, by omega⟩
  refine ⟨hiff, fun k hk_min hk100 ↦ ?_⟩
  have hk_cube :
      (8 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card (Fin 100) : ℝ) - 1) +
        4 * (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) +
        (Fintype.card (Fin 100) : ℝ) ^ 2) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) :=
    ((hiff k).mpr ⟨hk_min, hk100⟩).1
  exact satisfiesBrouwerBound_of_cube_root_le G hedge_bounds.1 hk_cube

end HundredVertexTable

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witness across all seven rows
`(m, k_min) ∈ {(100, 38), (200, 46), (300, 52), (400, 57), (500, 62), (600, 66), (700, 70)}`:
constructs a connected, non-edgeless, non-complete, non-star graph `G : SimpleGraph (Fin 100)` with
`#G.edgeFinset = m` satisfying all sparse-regime hypotheses simultaneously and satisfying Brouwer's
bound for every `k_min ≤ k ≤ 100` (including interior index `38 ≤ k_min ≤ 70 < 97`). -/
theorem exists_connected_nondeg_fin_hundred_sparse_table_witness {m k_min : ℕ}
    (hmem : (m, k_min) ∈
      ({(100, 38), (200, 46), (300, 52), (400, 57), (500, 62), (600, 66), (700, 70)} :
        Finset (ℕ × ℕ))) :
    ∃ (G : SimpleGraph (Fin 100)) (_ : DecidableRel G.Adj),
      G.Connected ∧
      #G.edgeFinset = m ∧
      G ≠ ⊥ ∧
      G ≠ ⊤ ∧
      (∀ r : Fin 100, G ≠ starGraph r) ∧
      (Fintype.card (Fin 100) : ℝ) ≤ (#G.edgeFinset : ℝ) ∧
      (#G.edgeFinset : ℝ) ≤
        (Real.sqrt 3 - 1) / 4 *
          ((Fintype.card (Fin 100) : ℝ) - 1) * (Fintype.card (Fin 100) : ℝ) ∧
      (8 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card (Fin 100) : ℝ) - 1) +
        4 * (#G.edgeFinset : ℝ) * (Fintype.card (Fin 100) : ℝ) +
        (Fintype.card (Fin 100) : ℝ) ^ 2) ^ ((1 : ℝ) / 3) < (Fintype.card (Fin 100) : ℝ) ∧
      38 ≤ k_min ∧ k_min ≤ 70 ∧
      (∀ k : ℕ, k_min ≤ k → k ≤ 100 → G.SatisfiesBrouwerBound k) := by
  obtain ⟨hm100, hm700, hk38, hk70, _, _⟩ := sparse_table_fin_hundred_bounds hmem
  have hch : (100 : ℕ).choose 2 = 4950 := by decide
  obtain ⟨G, instG, hconn, hm, hbot, htop, hstar⟩ :=
    exists_connected_nondeg_simpleGraph_fin_card_edgeFinset (n := 100) (m := m)
      (by omega) (by omega) (by omega)
  have hedge :
      (Fintype.card (Fin 100) : ℝ) ≤ (#G.edgeFinset : ℝ) ∧
        (#G.edgeFinset : ℝ) ≤
          (Real.sqrt 3 - 1) / 4 *
            ((Fintype.card (Fin 100) : ℝ) - 1) * (Fintype.card (Fin 100) : ℝ) := by
    rw [card_le_edgeFinset_and_le_sqrt_three_bound_fin_hundred_iff, hm]
    exact ⟨hm100, by omega⟩
  have htable := satisfiesBrouwerBound_fin_hundred_of_sparse_table hmem G hm
  exact ⟨G, instG, hconn, hm, hbot, htop, hstar, hedge.1, hedge.2,
    cube_root_lt_card_of_le_sqrt_three_bound G hedge.1 hedge.2,
    hk38, hk70, htable.2⟩

/-- Concrete minimal nonempty witness for the sparse-regime theorem on the `7`-cycle
`cycleGraph 7` (`SimpleGraph (Fin 7)`, `n = 7`, `m = 7`): connected, non-edgeless, non-complete,
non-star, jointly satisfying `7 ≤ 7 ≤ (\sqrt{3} - 1) / 4 * 6 * 7`, with exact integer interval
`{7}` and `SatisfiesBrouwerBound 7`. -/
theorem cycleGraph_seven_sparse_regime_witness :
    (cycleGraph 7).Connected ∧
      #(cycleGraph 7).edgeFinset = 7 ∧
      cycleGraph 7 ≠ ⊥ ∧
      cycleGraph 7 ≠ ⊤ ∧
      (∀ r : Fin 7, cycleGraph 7 ≠ starGraph r) ∧
      (Fintype.card (Fin 7) : ℝ) ≤ (#(cycleGraph 7).edgeFinset : ℝ) ∧
      (#(cycleGraph 7).edgeFinset : ℝ) ≤
        (Real.sqrt 3 - 1) / 4 *
          ((Fintype.card (Fin 7) : ℝ) - 1) * (Fintype.card (Fin 7) : ℝ) ∧
      (8 * (#(cycleGraph 7).edgeFinset : ℝ) ^ 2 / ((Fintype.card (Fin 7) : ℝ) - 1) +
        4 * (#(cycleGraph 7).edgeFinset : ℝ) * (Fintype.card (Fin 7) : ℝ) +
        (Fintype.card (Fin 7) : ℝ) ^ 2) ^ ((1 : ℝ) / 3) < (Fintype.card (Fin 7) : ℝ) ∧
      (∀ k : ℕ,
        ((8 * (#(cycleGraph 7).edgeFinset : ℝ) ^ 2 / ((Fintype.card (Fin 7) : ℝ) - 1) +
            4 * (#(cycleGraph 7).edgeFinset : ℝ) * (Fintype.card (Fin 7) : ℝ) +
            (Fintype.card (Fin 7) : ℝ) ^ 2) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) ∧
          k ≤ Fintype.card (Fin 7)) ↔ k = 7) ∧
      (cycleGraph 7).SatisfiesBrouwerBound 7 := by
  have hedge : #(cycleGraph 7).edgeFinset = 7 := by decide
  have hne_bot : cycleGraph 7 ≠ ⊥ := fun h ↦ by
    have hadj : (cycleGraph 7).Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj
  have hne_top : cycleGraph 7 ≠ ⊤ := fun h ↦ by
    have hnadj : ¬ (cycleGraph 7).Adj 0 2 := by decide
    rw [h] at hnadj
    exact hnadj (by decide)
  have hne_star : ∀ r : Fin 7, cycleGraph 7 ≠ starGraph r := fun r h ↦ by
    have h01 : (cycleGraph 7).Adj 0 1 := by decide
    have h23 : (cycleGraph 7).Adj 2 3 := by decide
    rw [h, starGraph_adj] at h01 h23
    rcases h01.2 with rfl | rfl <;> rcases h23.2 with hr | hr <;> revert hr <;> decide
  have hnm : (Fintype.card (Fin 7) : ℝ) ≤ (#(cycleGraph 7).edgeFinset : ℝ) := by
    rw [Fintype.card_fin, hedge]
  have hm_hi :
      (#(cycleGraph 7).edgeFinset : ℝ) ≤
        (Real.sqrt 3 - 1) / 4 *
          ((Fintype.card (Fin 7) : ℝ) - 1) * (Fintype.card (Fin 7) : ℝ) := by
    rw [Fintype.card_fin, hedge]
    have hsq : (21 * Real.sqrt 3) ^ 2 = (1323 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hnn : 0 ≤ 21 * Real.sqrt 3 := by positivity
    have h35 : (35 : ℝ) ≤ 21 * Real.sqrt 3 := by nlinarith
    linarith
  have hmain := cube_root_lt_card_and_satisfiesBrouwerBound (cycleGraph 7) hnm hm_hi
  have hint : ∀ k : ℕ,
      ((8 * (#(cycleGraph 7).edgeFinset : ℝ) ^ 2 / ((Fintype.card (Fin 7) : ℝ) - 1) +
          4 * (#(cycleGraph 7).edgeFinset : ℝ) * (Fintype.card (Fin 7) : ℝ) +
          (Fintype.card (Fin 7) : ℝ) ^ 2) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) ∧
        k ≤ Fintype.card (Fin 7)) ↔ k = 7 := fun k ↦ by
    rw [hedge, Fintype.card_fin]
    have hval :
        8 * ((7 : ℕ) : ℝ) ^ 2 / (((7 : ℕ) : ℝ) - 1) +
          4 * ((7 : ℕ) : ℝ) * ((7 : ℕ) : ℝ) + ((7 : ℕ) : ℝ) ^ 2 = (931 : ℝ) / 3 := by
      norm_num
    rw [hval, rpow_one_third_le_iff (by norm_num) (Nat.cast_nonneg k)]
    have hnat : (931 : ℝ) / 3 ≤ (k : ℝ) ^ 3 ↔ 931 ≤ 3 * k ^ 3 := by
      constructor
      · intro h
        have h3 : (931 : ℝ) ≤ 3 * (k : ℝ) ^ 3 := by linarith
        exact_mod_cast h3
      · intro h
        have h3 : (931 : ℝ) ≤ 3 * (k : ℝ) ^ 3 := by exact_mod_cast h
        linarith
    rw [hnat]
    constructor
    · rintro ⟨hk3, hk7⟩
      interval_cases k <;> omega
    · rintro rfl
      norm_num
  have hconn : (cycleGraph 7).Connected := by
    have h01 : (cycleGraph 7).Reachable 0 1 := Adj.reachable (by decide)
    have h12 : (cycleGraph 7).Reachable 1 2 := Adj.reachable (by decide)
    have h23 : (cycleGraph 7).Reachable 2 3 := Adj.reachable (by decide)
    have h34 : (cycleGraph 7).Reachable 3 4 := Adj.reachable (by decide)
    have h45 : (cycleGraph 7).Reachable 4 5 := Adj.reachable (by decide)
    have h56 : (cycleGraph 7).Reachable 5 6 := Adj.reachable (by decide)
    have h0 : ∀ v : Fin 7, (cycleGraph 7).Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Reachable.refl 0
      · exact h01
      · exact h01.trans h12
      · exact (h01.trans h12).trans h23
      · exact ((h01.trans h12).trans h23).trans h34
      · exact (((h01.trans h12).trans h23).trans h34).trans h45
      · exact ((((h01.trans h12).trans h23).trans h34).trans h45).trans h56
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  exact ⟨hconn, hedge, hne_bot, hne_top, hne_star, hnm, hm_hi,
    hmain.1, hint, hmain.2 7 ((hint 7).mpr rfl).1 (by decide)⟩

end NonVacuityWitnesses

end Papers.arxiv_2412_12952
