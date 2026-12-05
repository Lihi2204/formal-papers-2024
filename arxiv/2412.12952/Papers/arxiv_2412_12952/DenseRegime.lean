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
# Dense-Regime Partial Proof of Brouwer's Conjecture (`arXiv:2412.12952`)

Formalization under standard Lean axioms of the dense-graph regime (Theorem 7) of
Slobodan Filipovski, *A partial proof of the Brouwer's conjecture* (`arXiv:2412.12952`):

1. **Quadratic monotonicity inequality (`\eqref{nerav}`)**: proves
   $n^2(k - 1)(2t - 1)^2 \le \frac{8m^2}{n - 1} + 4mn + 4n^2 t(1 - t)$ for $t \in [0, 1]$,
   $2 \le n$, and $1 \le k \le 1 + \frac{8m^2}{n^2(n - 1)} + \frac{4m}{n}$
   (`Papers.arxiv_2412_12952.card_sq_mul_sub_one_mul_sq_le_of_le_upper`).
2. **Monotonicity of $g(t)$ on $[0, 1]$ and upper endpoint evaluation**: proves algebraically that
   $g(t) = nt + \sqrt{(k - 1)(\frac{2m^2}{n - 1} + mn + n^2 t(1 - t))}$ is monotone on $[0, 1]$
   (`Papers.arxiv_2412_12952.monotoneOn_card_mul_add_sqrt_of_le_upper`), yielding
   $S_k(G) \le n + \sqrt{(k - 1)(\frac{2m^2}{n - 1} + mn)}$
   (`Papers.arxiv_2412_12952.laplacianEigenvalueSum_le_card_add_sqrt_of_le_upper`).
3. **Dense-regime Brouwer bound (Theorem 7)**: proves
   `Papers.arxiv_2412_12952.satisfiesBrouwerBound_of_sqrt_interval` for all natural numbers
   $k \le n$ in
   $[\sqrt{2n - 2m + 2\sqrt{2m^2 + mn(n - 1)}},\; 1 + \frac{8m^2}{n^2(n - 1)} + \frac{4m}{n}]$.

## Main declarations

- `Papers.arxiv_2412_12952.card_sq_mul_sub_one_mul_sq_le_of_le_upper`
- `Papers.arxiv_2412_12952.monotoneOn_card_mul_add_sqrt_of_le_upper`
- `Papers.arxiv_2412_12952.laplacianEigenvalueSum_le_card_add_sqrt_of_le_upper`
- `Papers.arxiv_2412_12952.satisfiesBrouwerBound_of_sqrt_interval`

## Source correspondence

Corresponds to `main.tex` (lines 254–275):
- Theorem 7 (`main.tex` lines 254–275):
  - `\eqref{hm}`–`\eqref{nerav}` (lines 260–267): `card_sq_mul_sub_one_mul_sq_le_of_le_upper`.
  - Monotonicity of $g(t)$ on $[0, 1]$ (lines 257–268): `monotoneOn_card_mul_add_sqrt_of_le_upper`.
  - Evaluation $S_k(G) \le g(1)$ (line 269): `laplacianEigenvalueSum_le_card_add_sqrt_of_le_upper`.
  - Main dense-regime Brouwer bound (lines 254–256, 270–273):
    `satisfiesBrouwerBound_of_sqrt_interval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_12952

open SimpleGraph
open scoped Finset

/-! ### Dense-Regime Monotonicity and Brouwer Bound -/

section DenseRegime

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

private lemma card_sq_mul_sub_one_le_four_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) {k : ℕ}
    (hk_hi :
      (k : ℝ) ≤
        1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
            ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) +
          4 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) :
    (Fintype.card V : ℝ) ^ 2 * ((k : ℝ) - 1) ≤
      4 * (2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
        (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ)) := by
  have hn2_card : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (#G.edgeFinset : ℝ)
  have hn2 : (2 : ℝ) ≤ n := hn2_card
  have hn_pos : 0 < n := by linarith
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hn1_ne : n - 1 ≠ 0 := by linarith
  have hsub :
      (k : ℝ) - 1 ≤ 8 * m ^ 2 / (n ^ 2 * (n - 1)) + 4 * m / n := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsub (sq_nonneg n)
  have hrhs :
      n ^ 2 * (8 * m ^ 2 / (n ^ 2 * (n - 1)) + 4 * m / n) =
        4 * (2 * m ^ 2 / (n - 1) + m * n) := by
    field_simp
    ring
  linarith

/-- For any finite simple graph `G` on `2 ≤ |V|` vertices, any `1 ≤ k` bounded above by
`1 + 8 |E(G)|^2 / (|V|^2 (|V| - 1)) + 4 |E(G)| / |V|`, and any `t ∈ Set.Icc 0 1`, the quadratic
inequality
$$\lvert V\rvert^2 (k - 1) (2t - 1)^2 \le
  \frac{8 \lvert E(G)\rvert^2}{\lvert V\rvert - 1} +
  4 \lvert E(G)\rvert \lvert V\rvert + 4 \lvert V\rvert^2 t(1 - t)$$
holds. -/
theorem card_sq_mul_sub_one_mul_sq_le_of_le_upper {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_hi :
      (k : ℝ) ≤
        1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
            ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) +
          4 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Fintype.card V : ℝ) ^ 2 * ((k : ℝ) - 1) * (2 * t - 1) ^ 2 ≤
      8 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
        4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
        4 * (Fintype.card V : ℝ) ^ 2 * t * (1 - t) := by
  have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hbase := card_sq_mul_sub_one_le_four_mul G hn hk_hi
  have ht_sq : (2 * t - 1) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hprod_le :
      (Fintype.card V : ℝ) ^ 2 * ((k : ℝ) - 1) * (2 * t - 1) ^ 2 ≤
        (Fintype.card V : ℝ) ^ 2 * ((k : ℝ) - 1) := by
    nlinarith [mul_nonneg (sq_nonneg (Fintype.card V : ℝ)) hk1_nn]
  have ht_nn : 0 ≤ 4 * (Fintype.card V : ℝ) ^ 2 * t * (1 - t) :=
    mul_nonneg (mul_nonneg (by positivity) ht.1) (by linarith [ht.2])
  have hexp :
      4 * (2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
        (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ)) =
      8 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
        4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) := by
    ring
  linarith

/-- For any finite simple graph `G` on `2 ≤ |V|` vertices and any `1 ≤ k` satisfying
`k ≤ 1 + 8 |E(G)|^2 / (|V|^2 (|V| - 1)) + 4 |E(G)| / |V|`, the auxiliary function
$$t \mapsto \lvert V\rvert t +
  \sqrt{(k - 1)\left(\frac{2\lvert E(G)\rvert^2}{\lvert V\rvert - 1} +
  \lvert E(G)\rvert\lvert V\rvert + \lvert V\rvert^2 t(1 - t)\right)}$$
is monotone nondecreasing on `Set.Icc 0 1`. -/
theorem monotoneOn_card_mul_add_sqrt_of_le_upper {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_hi :
      (k : ℝ) ≤
        1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
            ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) +
          4 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) :
    MonotoneOn
      (fun t : ℝ ↦
        (Fintype.card V : ℝ) * t +
          Real.sqrt
            (((k : ℝ) - 1) *
              (2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
                (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
                (Fintype.card V : ℝ) ^ 2 * t * (1 - t))))
      (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have hn2_card : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (#G.edgeFinset : ℝ)
  have hn2 : (2 : ℝ) ≤ n := hn2_card
  have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  set A : ℝ := 2 * m ^ 2 / (n - 1) + m * n
  have hA_nn : 0 ≤ A := add_nonneg (div_nonneg (by positivity) (by linarith)) (by positivity)
  set B : ℝ := ((k : ℝ) - 1) * A
  set C : ℝ := ((k : ℝ) - 1) * n ^ 2
  have hB_nn : 0 ≤ B := mul_nonneg hk1_nn hA_nn
  have hC_nn : 0 ≤ C := mul_nonneg hk1_nn (sq_nonneg n)
  have hC_le : C ≤ 4 * A := by
    have h := card_sq_mul_sub_one_le_four_mul G hn hk_hi
    dsimp [C, A, n, m]
    linarith
  have hkn_le_B : ((k : ℝ) - 1) * n ≤ 2 * Real.sqrt B := by
    have hmul := mul_le_mul_of_nonneg_left hC_le hk1_nn
    have hsq_le : (((k : ℝ) - 1) * n) ^ 2 ≤ 4 * B := by
      dsimp [B, C] at hmul ⊢
      linarith
    have hrhs_sq : (2 * Real.sqrt B) ^ 2 = 4 * B := by
      rw [mul_pow, Real.sq_sqrt hB_nn]
      ring
    have hnn1 : 0 ≤ ((k : ℝ) - 1) * n := mul_nonneg hk1_nn (by positivity)
    have hnn2 : 0 ≤ 2 * Real.sqrt B := by positivity
    nlinarith
  set R₂ : ℝ := Real.sqrt (B + C * t₂ * (1 - t₂))
  have ht₂_nn : 0 ≤ C * t₂ * (1 - t₂) :=
    mul_nonneg (mul_nonneg hC_nn ht₂.1) (by linarith [ht₂.2])
  have hsqrtB_le : Real.sqrt B ≤ R₂ := Real.sqrt_le_sqrt (by linarith)
  have hC_le_R₂ : C ≤ 2 * n * R₂ := by
    have h1 : ((k : ℝ) - 1) * n ≤ 2 * R₂ := hkn_le_B.trans (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ n)
    dsimp [C]
    linarith
  have hdiff_t : t₁ * (1 - t₁) - t₂ * (1 - t₂) ≤ t₂ - t₁ := by
    have hid : t₁ * (1 - t₁) - t₂ * (1 - t₂) = (t₂ - t₁) * (t₁ + t₂ - 1) := by ring
    rw [hid]
    nlinarith [ht₁.2, ht₂.2]
  have hrad_le : B + C * t₁ * (1 - t₁) ≤ (n * (t₂ - t₁) + R₂) ^ 2 := by
    have hR₂_sq : R₂ ^ 2 = B + C * t₂ * (1 - t₂) := Real.sq_sqrt (by linarith)
    have h1 : C * (t₁ * (1 - t₁) - t₂ * (1 - t₂)) ≤ C * (t₂ - t₁) :=
      mul_le_mul_of_nonneg_left hdiff_t hC_nn
    have h2 : C * (t₂ - t₁) ≤ 2 * n * R₂ * (t₂ - t₁) :=
      mul_le_mul_of_nonneg_right hC_le_R₂ (by linarith)
    have hsq_nn : 0 ≤ (n * (t₂ - t₁)) ^ 2 := sq_nonneg _
    nlinarith
  have hrhs_nn : 0 ≤ n * (t₂ - t₁) + R₂ :=
    add_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.sqrt_nonneg _)
  have hsqrt_le : Real.sqrt (B + C * t₁ * (1 - t₁)) ≤ n * (t₂ - t₁) + R₂ :=
    (Real.sqrt_le_iff).mpr ⟨hrhs_nn, hrad_le⟩
  have heq₁ : ((k : ℝ) - 1) * (A + n ^ 2 * t₁ * (1 - t₁)) = B + C * t₁ * (1 - t₁) := by
    dsimp [B, C]; ring
  have heq₂ : ((k : ℝ) - 1) * (A + n ^ 2 * t₂ * (1 - t₂)) = B + C * t₂ * (1 - t₂) := by
    dsimp [B, C]; ring
  change n * t₁ + Real.sqrt (((k : ℝ) - 1) * (A + n ^ 2 * t₁ * (1 - t₁))) ≤
    n * t₂ + Real.sqrt (((k : ℝ) - 1) * (A + n ^ 2 * t₂ * (1 - t₂)))
  rw [heq₁, heq₂]
  change n * t₁ + Real.sqrt (B + C * t₁ * (1 - t₁)) ≤ n * t₂ + R₂
  linarith

/-- Upper bound on the `k`-th Laplacian eigenvalue partial sum `G.laplacianEigenvalueSum k` for any
finite simple graph `G` on `2 ≤ |V|` vertices and any `1 ≤ k` satisfying
`k ≤ 1 + 8 |E(G)|^2 / (|V|^2 (|V| - 1)) + 4 |E(G)| / |V|`:
$$S_k(G) \le \lvert V\rvert +
  \sqrt{(k - 1)\left(\frac{2\lvert E(G)\rvert^2}{\lvert V\rvert - 1} +
  \lvert E(G)\rvert\lvert V\rvert\right)}.$$ -/
theorem laplacianEigenvalueSum_le_card_add_sqrt_of_le_upper {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_hi :
      (k : ℝ) ≤
        1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
            ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) +
          4 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) :
    G.laplacianEigenvalueSum k ≤
      (Fintype.card V : ℝ) +
        Real.sqrt
          (((k : ℝ) - 1) *
            (2 * (#G.edgeFinset : ℝ) ^ 2 / ((Fintype.card V : ℝ) - 1) +
              (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ))) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have ht : G.maxLapEigenvalue / (Fintype.card V : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    maxLapEigenvalue_div_card_mem_Icc G
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmono := monotoneOn_card_mul_add_sqrt_of_le_upper G hn hk1 hk_hi ht h1 ht.2
  have hdeCaen := laplacianEigenvalueSum_le_maxLapEigenvalue_add_sqrt_deCaen G hn hk1
  refine hdeCaen.trans (hmono.trans ?_)
  simp

/-- Dense-regime partial verification of Brouwer's conjecture: for any finite simple graph `G` on
`2 ≤ |V|` vertices and any natural number `k ≤ |V|` satisfying
$$\sqrt{2\lvert V\rvert - 2\lvert E(G)\rvert +
  2\sqrt{2\lvert E(G)\rvert^2 + \lvert E(G)\rvert\lvert V\rvert(\lvert V\rvert - 1)}} \le k \le
  1 + \frac{8\lvert E(G)\rvert^2}{\lvert V\rvert^2(\lvert V\rvert - 1)} +
  \frac{4\lvert E(G)\rvert}{\lvert V\rvert},$$
Brouwer's `k`-th Laplacian eigenvalue sum bound `G.SatisfiesBrouwerBound k` holds. -/
theorem satisfiesBrouwerBound_of_sqrt_interval {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    {k : ℕ} (hkn : k ≤ Fintype.card V)
    (hk_lo :
      Real.sqrt
        (2 * (Fintype.card V : ℝ) - 2 * (#G.edgeFinset : ℝ) +
          2 * Real.sqrt
            (2 * (#G.edgeFinset : ℝ) ^ 2 +
              (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) *
                ((Fintype.card V : ℝ) - 1))) ≤ (k : ℝ))
    (hk_hi :
      (k : ℝ) ≤
        1 + 8 * (#G.edgeFinset : ℝ) ^ 2 /
            ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) +
          4 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) :
    G.SatisfiesBrouwerBound k := by
  have hn2_card : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hkn_card : (k : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hkn
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (#G.edgeFinset : ℝ)
  have hn2 : (2 : ℝ) ≤ n := hn2_card
  have hn1_pos : 0 < n - 1 := by linarith
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  have hinner_ge : m ≤ Real.sqrt (2 * m ^ 2 + m * n * (n - 1)) := by
    have hprod_nn : 0 ≤ m * n * (n - 1) :=
      mul_nonneg (mul_nonneg hm_nn (by linarith)) hn1_pos.le
    calc
      m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm_nn).symm
      _ ≤ Real.sqrt (2 * m ^ 2 + m * n * (n - 1)) := Real.sqrt_le_sqrt (by nlinarith)
  have houter_ge_four :
      (2 : ℝ) ^ 2 ≤ 2 * n - 2 * m + 2 * Real.sqrt (2 * m ^ 2 + m * n * (n - 1)) := by
    linarith
  have hk_ge_two : (2 : ℝ) ≤ (k : ℝ) := by
    have h2 :
        (2 : ℝ) ≤
          Real.sqrt (2 * n - 2 * m + 2 * Real.sqrt (2 * m ^ 2 + m * n * (n - 1))) := by
      calc
        (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 * n - 2 * m + 2 * Real.sqrt (2 * m ^ 2 + m * n * (n - 1))) :=
          Real.sqrt_le_sqrt houter_ge_four
    exact h2.trans hk_lo
  have hk1 : 1 ≤ k := by
    have hk2 : 2 ≤ k := by exact_mod_cast hk_ge_two
    omega
  have hk_sq :
      2 * n - 2 * m + 2 * Real.sqrt (2 * m ^ 2 + m * n * (n - 1)) ≤ (k : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk_lo 2
    rwa [Real.sq_sqrt (by linarith)] at hsq
  have hrad_k_le :
      Real.sqrt (((k : ℝ) - 1) * (2 * m ^ 2 / (n - 1) + m * n)) ≤
        Real.sqrt (2 * m ^ 2 + m * n * (n - 1)) := by
    refine Real.sqrt_le_sqrt ?_
    have hkn_real : (k : ℝ) - 1 ≤ n - 1 := by linarith
    have hA_nn : 0 ≤ 2 * m ^ 2 / (n - 1) + m * n :=
      add_nonneg (div_nonneg (by positivity) hn1_pos.le) (by positivity)
    calc
      ((k : ℝ) - 1) * (2 * m ^ 2 / (n - 1) + m * n)
          ≤ (n - 1) * (2 * m ^ 2 / (n - 1) + m * n) :=
        mul_le_mul_of_nonneg_right hkn_real hA_nn
      _ = 2 * m ^ 2 + m * n * (n - 1) := by
        rw [mul_add, mul_div_cancel₀ _ hn1_pos.ne']
        ring
  have hsum_le := laplacianEigenvalueSum_le_card_add_sqrt_of_le_upper G hn hk1 hk_hi
  have hch := sq_div_two_le_choose_succ_two k
  rw [G.satisfiesBrouwerBound_iff]
  change G.laplacianEigenvalueSum k ≤ m + ((k + 1).choose 2 : ℝ)
  linarith

end DenseRegime

end Papers.arxiv_2412_12952
