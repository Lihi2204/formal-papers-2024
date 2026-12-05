module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Lenoir, "Isomorphisms between random
   $d$-hypergraphs", arXiv:2405.04670 (v1), https://arxiv.org/abs/2405.04670v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2405_04670.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# First Moment Asymptotics and Upper Bound for Common Induced $d$-Hypergraphs

This module formalizes the first-moment asymptotic expansions and the upper-tail concentration
bound for Théo Lenoir, *Isomorphisms between random $d$-hypergraphs*, `arXiv:2405.04670v1`, in
standard Lean axioms:

1. **Exponent function `exponentU` ($U_{\alpha, N_1}$)**:
   definition, exact combinatorial bridge $\ell U_{1, N_1} = 2 \ell \log N - \binom{\ell}{d} \log 2$
   at integer points, monotonicity of the falling-factorial polynomial on $[d - 1, \infty)$, and
   asymptotic expansions at general $\alpha \in \mathbb{R}$ (in particular $\alpha \in (0, 1]$) and
   at $\alpha = 1$.
2. **Falling-factorial ratio and first-moment asymptotics**:
   exact expectation $\mathbb{E}[W] = (N_1)_\ell (N_2)_\ell 2^{-\binom{\ell}{d}}$, uniform bounds
   $e^{-\ell} \le (M)_\ell / M^\ell \le 1$ when $1 \le \ell \le M$, convergence
   $(N_1)_\ell / N_1^\ell \to 1$ when $\ell^2 / N_1 \to 0$, and the two asymptotic forms of
   $\mathbb{E}[W]$.
3. **Markov first-moment inequality and upper bound**:
   Markov's inequality $\mathbb{P}(W > 0) \le \mathbb{E}[W]$ and the upper-tail bound showing that
   with high probability no common induced subhypergraph of size
   $\lfloor x_{N_1} + \varepsilon_{N_1} \rfloor + 1$ exists whenever $\varepsilon_{N_1}$ is bounded
   and $\varepsilon_{N_1} \gg (\log N)^{-1/(d - 1)}$.

## Main declarations

- `Papers.arxiv_2405_04670.exponentU`, `exponentU_def`, `mul_exponentU_one_eq`,
  `fallingPoly_mono`
- `Papers.arxiv_2405_04670.eventually_tendsto_ell_atTop`, `ell_isBigO_rpow_log`,
  `tendsto_ell_sq_div_left_zero`
- `Papers.arxiv_2405_04670.exponentU_asymptotic`, `exponentU_one_asymptotic`,
  `mul_exponentU_one_asymptotic`
- `Papers.arxiv_2405_04670.integral_commonTupleCount_eq`,
  `integral_commonTupleCount_eq_zero_of_lt`, `descFactorial_div_pow_bounds`,
  `tendsto_descFactorial_div_pow_one`, `first_moment_asymptotic`
- `Papers.arxiv_2405_04670.pairMeasure_real_hasCommonInducedSubgraph_le_integral`,
  `tendsto_prob_hasCommonInducedSubgraph_upper_zero`,
  `tendsto_prob_largestCommonInducedSize_le_floor_add`

## Source correspondence

- `main.tex`, first-moment section (lines 209–295):
  - Line 211 ($U_{\alpha, N_1}$): `exponentU`, `exponentU_def`, `mul_exponentU_one_eq`,
    `fallingPoly_mono`.
  - Lines 213–231 (asymptotic expansion of $U_{\alpha, N_1}$): `exponentU_asymptotic`,
    `exponentU_one_asymptotic`, `mul_exponentU_one_asymptotic`.
  - Lines 235–270 (asymptotic estimates for $\mathbb{E}[W]$): `integral_commonTupleCount_eq`,
    `integral_commonTupleCount_eq_zero_of_lt`, `descFactorial_div_pow_bounds`,
    `tendsto_descFactorial_div_pow_one`, `first_moment_asymptotic`.
  - Lines 272–294 (first-moment upper bound):
    `pairMeasure_real_hasCommonInducedSubgraph_le_integral`,
    `tendsto_prob_hasCommonInducedSubgraph_upper_zero`,
    `tendsto_prob_largestCommonInducedSize_le_floor_add`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04670

open Asymptotics Bornology Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### 1. Exponent function `exponentU` and falling-polynomial combinatorics -/

/-- The first-moment exponent auxiliary function
$U_{\alpha, N_1} = 2 \log N - \frac{(\alpha \ell - 1)\cdots(\alpha \ell - (d - 1))}{d!} \log 2$,
where $N = \sqrt{N_1 N_2}$. -/
noncomputable def exponentU (d N₁ N₂ ℓ : ℕ) (α : ℝ) : ℝ :=
  2 * Real.log (geomMeanSize N₁ N₂) -
    (∏ k ∈ Finset.Icc 1 (d - 1), (α * (ℓ : ℝ) - (k : ℝ))) / (d.factorial : ℝ) * Real.log 2

/-- Definitional unfolding of `exponentU`. -/
theorem exponentU_def (d N₁ N₂ ℓ : ℕ) (α : ℝ) :
    exponentU d N₁ N₂ ℓ α =
      2 * Real.log (geomMeanSize N₁ N₂) -
        (∏ k ∈ Finset.Icc 1 (d - 1), (α * (ℓ : ℝ) - (k : ℝ))) / (d.factorial : ℝ) *
          Real.log 2 := rfl

private theorem mul_prod_Icc_sub_eq_choose_mul_factorial :
    ∀ {d : ℕ} (_ : 1 ≤ d) (j : ℕ),
      (j : ℝ) * ∏ k ∈ Finset.Icc 1 (d - 1), ((j : ℝ) - (k : ℝ)) =
        (j.choose d : ℝ) * (d.factorial : ℝ)
  | 0, hd, _ => absurd hd (by omega)
  | 1, _, _ => by simp
  | m + 2, _, j => by
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    have ih := mul_prod_Icc_sub_eq_choose_mul_factorial (by omega : 1 ≤ m + 1) j
    rw [show m + 1 - 1 = m by omega] at ih
    rw [show m + 2 - 1 = m + 1 by omega, hIcc, Finset.prod_insert hnotmem, ← mul_assoc,
      mul_comm (j : ℝ) ((j : ℝ) - ((m + 1 : ℕ) : ℝ)), mul_assoc, ih]
    rcases lt_or_ge j (m + 1) with hlt | hge
    · simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega : j < m + 2)]
    · have hchoose : j.choose (m + 2) * (m + 2) = j.choose (m + 1) * (j - (m + 1)) := by
        simpa [Nat.mul_comm] using Nat.choose_succ_right_eq j (m + 1)
      have hcast : (j.choose (m + 2) : ℝ) * ((m + 2 : ℕ) : ℝ) =
          (j.choose (m + 1) : ℝ) * ((j : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
        have h0 := congrArg (Nat.cast (R := ℝ)) hchoose
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hge] at h0
        exact h0
      rw [Nat.factorial_succ (m + 1)]
      calc
        ((j : ℝ) - ((m + 1 : ℕ) : ℝ)) * ((j.choose (m + 1) : ℝ) * ((m + 1).factorial : ℝ))
          = ((j.choose (m + 1) : ℝ) * ((j : ℝ) - ((m + 1 : ℕ) : ℝ))) *
              ((m + 1).factorial : ℝ) := by ring
        _ = ((j.choose (m + 2) : ℝ) * ((m + 2 : ℕ) : ℝ)) * ((m + 1).factorial : ℝ) := by rw [hcast]
        _ = (j.choose (m + 2) : ℝ) * (((m + 1 + 1) * (m + 1).factorial : ℕ) : ℝ) := by
              push_cast; ring

/-- At $\alpha = 1$ and any integer $j \in \mathbb{N}$ (with $d \ge 1$), multiplying
`exponentU d N₁ N₂ j 1` by $j$ yields $2 j \log N - \binom{j}{d} \log 2$. -/
theorem mul_exponentU_one_eq {d N₁ N₂ j : ℕ} (hd : 1 ≤ d) :
    (j : ℝ) * exponentU d N₁ N₂ j 1 =
      2 * (j : ℝ) * Real.log (geomMeanSize N₁ N₂) - (j.choose d : ℝ) * Real.log 2 := by
  have hdf : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  rw [exponentU_def]
  simp only [one_mul]
  calc
    (j : ℝ) * (2 * Real.log (geomMeanSize N₁ N₂) -
        (∏ k ∈ Finset.Icc 1 (d - 1), ((j : ℝ) - (k : ℝ))) / (d.factorial : ℝ) * Real.log 2)
      = 2 * (j : ℝ) * Real.log (geomMeanSize N₁ N₂) -
          ((j : ℝ) * ∏ k ∈ Finset.Icc 1 (d - 1), ((j : ℝ) - (k : ℝ))) /
            (d.factorial : ℝ) * Real.log 2 := by ring
    _ = 2 * (j : ℝ) * Real.log (geomMeanSize N₁ N₂) -
          ((j.choose d : ℝ) * (d.factorial : ℝ)) / (d.factorial : ℝ) * Real.log 2 := by
          rw [mul_prod_Icc_sub_eq_choose_mul_factorial hd j]
    _ = 2 * (j : ℝ) * Real.log (geomMeanSize N₁ N₂) - (j.choose d : ℝ) * Real.log 2 := by
          rw [mul_div_cancel_right₀ _ hdf]

/-- The falling-factorial polynomial $x \mapsto \prod_{k = 1}^{d - 1} (x - k)$ is monotone
nondecreasing on $[d - 1, \infty)$ for $d \ge 1$. -/
theorem fallingPoly_mono {d : ℕ} (hd : 1 ≤ d) {x y : ℝ} (hx : (d : ℝ) - 1 ≤ x) (hxy : x ≤ y) :
    (∏ k ∈ Finset.Icc 1 (d - 1), (x - (k : ℝ))) ≤
      ∏ k ∈ Finset.Icc 1 (d - 1), (y - (k : ℝ)) := by
  refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun _ _ ↦ by linarith)
  have hk_cast : (k : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  rw [Nat.cast_sub hd, Nat.cast_one] at hk_cast
  linarith

/-! ### 2. Asymptotic scale helpers and expansions of `exponentU` -/

/-- Under the standing scale $\ell_{N_1} = (a \log N)^{1/(d - 1)} + \beta_{N_1}$ with bounded
$\beta$ and $d \ge 3$, $\ell_{N_1} \to +\infty$ as $N_1 \to \infty$. -/
theorem eventually_tendsto_ell_atTop {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) {ℓ : ℕ → ℕ} {β : ℕ → ℝ}
    (hβ : IsBounded (Set.range β))
    (hℓ : ∀ᶠ N₁ in atTop,
      (ℓ N₁ : ℝ) =
        (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) + β N₁) :
    Tendsto ℓ atTop atTop := by
  rcases hβ.subset_closedBall 0 with ⟨B, hB⟩
  have hB_bound : ∀ N₁, |β N₁| ≤ B := fun N₁ ↦ by
    simpa [Real.dist_eq] using hB (Set.mem_range_self N₁)
  have hd_pos : 0 < 1 / ((d : ℝ) - 1) := by
    have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    exact div_pos one_pos (sub_pos.mpr hd_gt)
  have hlog : Tendsto (fun N₁ ↦ scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁)))
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop (scaleConst_pos d) (tendsto_log_geomMeanSize_atTop hN₂_pos)
  have hrpow : Tendsto
      (fun N₁ ↦ (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)))
      atTop atTop :=
    (tendsto_rpow_atTop hd_pos).comp hlog
  have hreal : Tendsto (fun N₁ ↦ (ℓ N₁ : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-B) hrpow)
    filter_upwards [hℓ] with N₁ hN₁
    have hneg : -B ≤ β N₁ := neg_le_of_abs_le (hB_bound N₁)
    linarith
  exact tendsto_natCast_atTop_iff.mp hreal

/-- Under $\ell_{N_1} = (a \log N)^{1/(d - 1)} + \beta_{N_1}$ with bounded $\beta$ and $d \ge 3$,
$\ell_{N_1} = O((\log N)^{1/(d - 1)})$ as $N_1 \to \infty$. -/
theorem ell_isBigO_rpow_log {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) {ℓ : ℕ → ℕ} {β : ℕ → ℝ}
    (hβ : IsBounded (Set.range β))
    (hℓ : ∀ᶠ N₁ in atTop,
      (ℓ N₁ : ℝ) =
        (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) + β N₁) :
    (fun N₁ ↦ (ℓ N₁ : ℝ)) =O[atTop]
      fun N₁ ↦ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) := by
  rcases hβ.subset_closedBall 0 with ⟨B, hB⟩
  have hB_bound : ∀ N₁, |β N₁| ≤ B := fun N₁ ↦ by
    simpa [Real.dist_eq] using hB (Set.mem_range_self N₁)
  have hB_nonneg : 0 ≤ B := (abs_nonneg (β 0)).trans (hB_bound 0)
  have hexp_nonneg : 0 ≤ 1 / ((d : ℝ) - 1) := by
    have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    exact (div_pos one_pos (sub_pos.mpr hd_gt)).le
  have hlog_ge_one : ∀ᶠ N₁ in atTop, 1 ≤ Real.log (geomMeanSize N₁ (N₂ N₁)) :=
    (tendsto_log_geomMeanSize_atTop hN₂_pos).eventually_ge_atTop 1
  refine IsBigO.of_bound ((scaleConst d) ^ (1 / ((d : ℝ) - 1)) + B) ?_
  filter_upwards [hℓ, hlog_ge_one] with N₁ hN₁ hL1
  have hL0 : 0 ≤ Real.log (geomMeanSize N₁ (N₂ N₁)) := zero_le_one.trans hL1
  have hrpow1 : (1 : ℝ) ≤ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) := by
    simpa using Real.rpow_le_rpow zero_le_one hL1 hexp_nonneg
  have hrpow_nonneg : 0 ≤ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) :=
    zero_le_one.trans hrpow1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg, hN₁,
    Real.mul_rpow (scaleConst_pos d).le hL0]
  have h1 : 0 ≤ (scaleConst d) ^ (1 / ((d : ℝ) - 1)) *
      (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) :=
    mul_nonneg (Real.rpow_nonneg (scaleConst_pos d).le _) hrpow_nonneg
  calc
    |(scaleConst d) ^ (1 / ((d : ℝ) - 1)) *
        (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) + β N₁|
      ≤ |(scaleConst d) ^ (1 / ((d : ℝ) - 1)) *
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))| + |β N₁| :=
        abs_add_le _ _
    _ ≤ (scaleConst d) ^ (1 / ((d : ℝ) - 1)) *
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) +
        B * (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) := by
        rw [abs_of_nonneg h1]
        exact add_le_add le_rfl
          ((hB_bound N₁).trans (le_mul_of_one_le_right hB_nonneg hrpow1))
    _ = ((scaleConst d) ^ (1 / ((d : ℝ) - 1)) + B) *
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) := by ring

/-- Under $N_2(N_1) \le N_1$ and $\ell_{N_1} = (a \log N)^{1/(d - 1)} + \beta_{N_1}$ with bounded
$\beta$ and $d \ge 3$, we have $\ell_{N_1}^2 / N_1 \to 0$ as $N_1 \to \infty$. -/
theorem tendsto_ell_sq_div_left_zero {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    {ℓ : ℕ → ℕ} {β : ℕ → ℝ} (hβ : IsBounded (Set.range β))
    (hℓ : ∀ᶠ N₁ in atTop,
      (ℓ N₁ : ℝ) =
        (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) + β N₁) :
    Tendsto (fun N₁ ↦ (ℓ N₁ : ℝ) ^ 2 / (N₁ : ℝ)) atTop (𝓝 0) := by
  have hell_O := ell_isBigO_rpow_log hd hN₂_pos hβ hℓ
  rcases hell_O.exists_nonneg with ⟨C, _, hC⟩
  rw [isBigOWith_iff] at hC
  have hexp2_nonneg : 0 ≤ 2 / ((d : ℝ) - 1) := by
    have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    exact (div_pos two_pos (sub_pos.mpr hd_gt)).le
  have hlog_little :
      (fun x : ℝ ↦ (Real.log x) ^ (2 / ((d : ℝ) - 1))) =o[atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (2 / ((d : ℝ) - 1)) one_pos
  have hdiv_real : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (2 / ((d : ℝ) - 1)) / x) atTop (𝓝 0) := by
    refine hlog_little.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
    rw [Real.rpow_one]
  have hdiv_nat :
      Tendsto (fun N₁ : ℕ ↦ C ^ 2 * ((Real.log (N₁ : ℝ)) ^ (2 / ((d : ℝ) - 1)) / (N₁ : ℝ)))
        atTop (𝓝 0) := by
    have hcomp :
        Tendsto (fun N₁ : ℕ ↦ (Real.log (N₁ : ℝ)) ^ (2 / ((d : ℝ) - 1)) / (N₁ : ℝ))
          atTop (𝓝 0) := hdiv_real.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using tendsto_const_nhds.mul hcomp
  have hlog_ge_one : ∀ᶠ N₁ in atTop, 1 ≤ Real.log (geomMeanSize N₁ (N₂ N₁)) :=
    (tendsto_log_geomMeanSize_atTop hN₂_pos).eventually_ge_atTop 1
  refine squeeze_zero' (Eventually.of_forall fun N₁ ↦ by positivity) ?_ hdiv_nat
  filter_upwards [hC, hlog_ge_one, eventually_ge_atTop 1] with N₁ hCN₁ hL1 hN₁
  have hL0 : 0 ≤ Real.log (geomMeanSize N₁ (N₂ N₁)) := zero_le_one.trans hL1
  have hrpow0 : 0 ≤ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) :=
    Real.rpow_nonneg hL0 _
  have h_ell_le : (ℓ N₁ : ℝ) ≤ C * (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) := by
    rw [Real.norm_natCast, Real.norm_of_nonneg hrpow0] at hCN₁
    exact hCN₁
  have hsq_le : (ℓ N₁ : ℝ) ^ 2 ≤
      C ^ 2 * (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (2 / ((d : ℝ) - 1)) := by
    have hrpow_sq :
        ((Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))) ^ 2 =
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (2 / ((d : ℝ) - 1)) := by
      rw [← Real.rpow_natCast ((Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))) 2,
        ← Real.rpow_mul hL0]
      congr 1
      push_cast
      ring
    calc
      (ℓ N₁ : ℝ) ^ 2
        ≤ (C * (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h_ell_le 2
      _ = C ^ 2 * ((Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))) ^ 2 := by ring
      _ = C ^ 2 * (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (2 / ((d : ℝ) - 1)) := by rw [hrpow_sq]
  have hlog_le : Real.log (geomMeanSize N₁ (N₂ N₁)) ≤ Real.log (N₁ : ℝ) :=
    Real.log_le_log (geomMeanSize_pos hN₁ (hN₂_pos N₁ hN₁)) (geomMeanSize_le_left (hN₂_le N₁ hN₁))
  have hrpow_le :
      (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (2 / ((d : ℝ) - 1)) ≤
        (Real.log (N₁ : ℝ)) ^ (2 / ((d : ℝ) - 1)) :=
    Real.rpow_le_rpow hL0 hlog_le hexp2_nonneg
  calc
    (ℓ N₁ : ℝ) ^ 2 / (N₁ : ℝ)
      ≤ (C ^ 2 * (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (2 / ((d : ℝ) - 1))) / (N₁ : ℝ) :=
        div_le_div_of_nonneg_right hsq_le (Nat.cast_nonneg N₁)
    _ ≤ (C ^ 2 * (Real.log (N₁ : ℝ)) ^ (2 / ((d : ℝ) - 1))) / (N₁ : ℝ) := by
        gcongr
    _ = C ^ 2 * ((Real.log (N₁ : ℝ)) ^ (2 / ((d : ℝ) - 1)) / (N₁ : ℝ)) :=
        mul_div_assoc _ _ _

private theorem fallingPoly_approx_scale :
    ∀ {d : ℕ} (_ : 3 ≤ d) (α : ℝ),
      ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
        |(∏ k ∈ Finset.Icc 1 (d - 1), (α * t - (k : ℝ))) -
          (α ^ (d - 1) * t ^ (d - 1) - (d.choose 2 : ℝ) * α ^ (d - 2) * t ^ (d - 2))| ≤
          C * t ^ (d - 3)
  | 0, hd, _ => absurd hd (by omega)
  | 1, hd, _ => absurd hd (by omega)
  | 2, hd, _ => absurd hd (by omega)
  | 3, _, α => by
    refine ⟨3, by norm_num, fun t _ ↦ ?_⟩
    have hIcc : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
    have hc2 : (3 : ℕ).choose 2 = 3 := by decide
    rw [hIcc, Finset.prod_pair (by decide), hc2]
    norm_num
    have hsub : (α * t - 1) * (α * t - 2) - (α ^ 2 * t ^ 2 - 3 * α * t) = 2 := by ring
    rw [hsub]
    norm_num
  | m + 4, _, α => by
    have hm3 : 3 ≤ m + 3 := by omega
    rcases fallingPoly_approx_scale hm3 α with ⟨C, hCpos, hC⟩
    let K : ℝ := (|α| + ((m + 3 : ℕ) : ℝ)) * C +
      ((m + 3 : ℕ) : ℝ) * ((m + 3).choose 2 : ℝ) * |α| ^ (m + 1) + 1
    refine ⟨K, by positivity, fun t ht ↦ ?_⟩
    have hsub1 : m + 4 - 1 = m + 3 := by omega
    have hsub2 : m + 4 - 2 = m + 2 := by omega
    have hsub3 : m + 4 - 3 = m + 1 := by omega
    have hm_sub1 : m + 3 - 1 = m + 2 := by omega
    have hm_sub2 : m + 3 - 2 = m + 1 := by omega
    have hm_sub3 : m + 3 - 3 = m := by omega
    have hIcc : Finset.Icc 1 (m + 3) = insert (m + 3) (Finset.Icc 1 (m + 2)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 3 ∉ Finset.Icc 1 (m + 2) := by
      simp only [Finset.mem_Icc]
      omega
    have hchoose : ((m + 4).choose 2 : ℝ) = ((m + 3).choose 2 : ℝ) + ((m + 3 : ℕ) : ℝ) := by
      have hc : (m + 4).choose 2 = (m + 3).choose 2 + (m + 3) := by
        have h0 : (m + 3 + 1).choose 2 = (m + 3).choose 1 + (m + 3).choose 2 :=
          Nat.choose_succ_succ (m + 3) 1
        have h1 : (m + 3).choose 1 = m + 3 := Nat.choose_one_right (m + 3)
        have h2 : m + 3 + 1 = m + 4 := by omega
        rw [h2, h1] at h0
        omega
      have hcast : (((m + 4).choose 2 : ℕ) : ℝ) =
          (((m + 3).choose 2 + (m + 3) : ℕ) : ℝ) := congrArg (Nat.cast (R := ℝ)) hc
      simpa only [Nat.cast_add] using hcast
    let P := ∏ k ∈ Finset.Icc 1 (m + 2), (α * t - (k : ℝ))
    let R := P - (α ^ (m + 2) * t ^ (m + 2) -
      ((m + 3).choose 2 : ℝ) * α ^ (m + 1) * t ^ (m + 1))
    have hR : |R| ≤ C * t ^ m := by
      simpa [P, R, hm_sub1, hm_sub2, hm_sub3] using hC t ht
    rw [hsub1, hsub2, hsub3, hIcc, Finset.prod_insert hnotmem, hchoose]
    change |(α * t - ((m + 3 : ℕ) : ℝ)) * P -
        (α ^ (m + 3) * t ^ (m + 3) -
          (((m + 3).choose 2 : ℝ) + ((m + 3 : ℕ) : ℝ)) * α ^ (m + 2) * t ^ (m + 2))| ≤
      K * t ^ (m + 1)
    have hid : (α * t - ((m + 3 : ℕ) : ℝ)) * P -
        (α ^ (m + 3) * t ^ (m + 3) -
          (((m + 3).choose 2 : ℝ) + ((m + 3 : ℕ) : ℝ)) * α ^ (m + 2) * t ^ (m + 2)) =
      (α * t * R - ((m + 3 : ℕ) : ℝ) * R) +
        ((m + 3 : ℕ) : ℝ) * ((m + 3).choose 2 : ℝ) * α ^ (m + 1) * t ^ (m + 1) := by
      dsimp only [R]
      ring
    rw [hid]
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hpow_le : t ^ m ≤ t ^ (m + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg ht0 m) ht
    have h1 : |α * t * R| ≤ |α| * C * t ^ (m + 1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht0]
      calc
        |α| * t * |R| ≤ |α| * t * (C * t ^ m) :=
          mul_le_mul_of_nonneg_left hR (mul_nonneg (abs_nonneg α) ht0)
        _ = |α| * C * t ^ (m + 1) := by rw [pow_succ]; ring
    have h2 : |((m + 3 : ℕ) : ℝ) * R| ≤ ((m + 3 : ℕ) : ℝ) * C * t ^ (m + 1) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        ((m + 3 : ℕ) : ℝ) * |R| ≤ ((m + 3 : ℕ) : ℝ) * (C * t ^ m) :=
          mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
        _ ≤ ((m + 3 : ℕ) : ℝ) * (C * t ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_le hCpos.le) (Nat.cast_nonneg _)
        _ = ((m + 3 : ℕ) : ℝ) * C * t ^ (m + 1) := by ring
    have h3 : |((m + 3 : ℕ) : ℝ) * ((m + 3).choose 2 : ℝ) * α ^ (m + 1) * t ^ (m + 1)| =
        ((m + 3 : ℕ) : ℝ) * ((m + 3).choose 2 : ℝ) * |α| ^ (m + 1) * t ^ (m + 1) := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg ht0 _)]
    have hpow0 : 0 ≤ t ^ (m + 1) := pow_nonneg ht0 _
    calc
      |(α * t * R - ((m + 3 : ℕ) : ℝ) * R) +
          ((m + 3 : ℕ) : ℝ) * ((m + 3).choose 2 : ℝ) * α ^ (m + 1) * t ^ (m + 1)|
        ≤ |α * t * R - ((m + 3 : ℕ) : ℝ) * R| +
            |((m + 3 : ℕ) : ℝ) * ((m + 3).choose 2 : ℝ) * α ^ (m + 1) * t ^ (m + 1)| :=
          abs_add_le _ _
      _ ≤ (|α * t * R| + |((m + 3 : ℕ) : ℝ) * R|) +
            ((m + 3 : ℕ) : ℝ) * ((m + 3).choose 2 : ℝ) * |α| ^ (m + 1) * t ^ (m + 1) := by
          rw [h3]
          exact add_le_add (abs_sub _ _) le_rfl
      _ ≤ (|α| * C * t ^ (m + 1) + ((m + 3 : ℕ) : ℝ) * C * t ^ (m + 1)) +
            ((m + 3 : ℕ) : ℝ) * ((m + 3).choose 2 : ℝ) * |α| ^ (m + 1) * t ^ (m + 1) :=
          add_le_add (add_le_add h1 h2) le_rfl
      _ ≤ K * t ^ (m + 1) := by
          dsimp only [K]
          nlinarith

private theorem add_pow_sub_first_bound :
    ∀ (k : ℕ) {B : ℝ} (_ : 0 ≤ B),
      ∃ C > 0, ∀ (A b : ℝ), 1 ≤ A → |b| ≤ B →
        |(A + b) ^ (k + 1) - A ^ (k + 1)| ≤ C * A ^ k
  | 0, B, hB => by
    refine ⟨B + 1, by linarith, fun A b _ hb ↦ ?_⟩
    simpa using hb.trans (by linarith)
  | k + 1, B, hB => by
    rcases add_pow_sub_first_bound k hB with ⟨C, hCpos, hC⟩
    let K : ℝ := (1 + B) * C + B + 1
    refine ⟨K, by positivity, fun A b hA hb ↦ ?_⟩
    have hA0 : 0 ≤ A := zero_le_one.trans hA
    let R := (A + b) ^ (k + 1) - A ^ (k + 1)
    have hR : |R| ≤ C * A ^ k := hC A b hA hb
    have hid : (A + b) ^ (k + 2) - A ^ (k + 2) = A * R + b * R + b * A ^ (k + 1) := by
      dsimp only [R]
      ring
    rw [hid]
    have hpow_le : A ^ k ≤ A ^ (k + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hA0 k) hA
    have h1 : |A * R| ≤ C * A ^ (k + 1) := by
      rw [abs_mul, abs_of_nonneg hA0]
      calc
        A * |R| ≤ A * (C * A ^ k) := mul_le_mul_of_nonneg_left hR hA0
        _ = C * A ^ (k + 1) := by rw [pow_succ]; ring
    have h2 : |b * R| ≤ B * C * A ^ (k + 1) := by
      rw [abs_mul]
      calc
        |b| * |R| ≤ B * (C * A ^ k) :=
          mul_le_mul hb hR (abs_nonneg R) hB
        _ ≤ B * (C * A ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hCpos.le) hB
        _ = B * C * A ^ (k + 1) := by ring
    have h3 : |b * A ^ (k + 1)| ≤ B * A ^ (k + 1) := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hA0 _)]
      exact mul_le_mul_of_nonneg_right hb (pow_nonneg hA0 _)
    have hpow0 : 0 ≤ A ^ (k + 1) := pow_nonneg hA0 _
    calc
      |A * R + b * R + b * A ^ (k + 1)|
        ≤ |A * R + b * R| + |b * A ^ (k + 1)| := abs_add_le _ _
      _ ≤ (|A * R| + |b * R|) + |b * A ^ (k + 1)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (C * A ^ (k + 1) + B * C * A ^ (k + 1)) + B * A ^ (k + 1) :=
          add_le_add (add_le_add h1 h2) h3
      _ ≤ K * A ^ (k + 1) := by
          dsimp only [K]
          nlinarith

private theorem add_pow_sub_second_bound :
    ∀ (k : ℕ) {B : ℝ} (_ : 0 ≤ B),
      ∃ C > 0, ∀ (A b : ℝ), 1 ≤ A → |b| ≤ B →
        |(A + b) ^ (k + 2) - (A ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * b * A ^ (k + 1))| ≤ C * A ^ k
  | 0, B, hB => by
    refine ⟨B ^ 2 + 1, by positivity, fun A b _ hb ↦ ?_⟩
    have hid : (A + b) ^ 2 - (A ^ 2 + ((2 : ℕ) : ℝ) * b * A ^ 1) = b ^ 2 := by
      push_cast
      ring
    rw [hid, pow_zero, mul_one, abs_of_nonneg (sq_nonneg b), ← sq_abs]
    have hsq : |b| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg b) hb 2
    linarith
  | k + 1, B, hB => by
    rcases add_pow_sub_second_bound k hB with ⟨C₂, _, hC₂⟩
    rcases add_pow_sub_first_bound (k + 1) hB with ⟨C₁, _, hC₁⟩
    let K : ℝ := C₂ + B * C₁ + B ^ 2 * ((k + 2 : ℕ) : ℝ) + 1
    refine ⟨K, by positivity, fun A b hA hb ↦ ?_⟩
    have hA0 : 0 ≤ A := zero_le_one.trans hA
    let R₂ := (A + b) ^ (k + 2) - (A ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * b * A ^ (k + 1))
    let R₁ := (A + b) ^ (k + 2) - A ^ (k + 2)
    have hR₂ : |R₂| ≤ C₂ * A ^ k := hC₂ A b hA hb
    have hR₁ : |R₁| ≤ C₁ * A ^ (k + 1) := hC₁ A b hA hb
    have hid : (A + b) ^ (k + 3) - (A ^ (k + 3) + ((k + 3 : ℕ) : ℝ) * b * A ^ (k + 2)) =
        A * R₂ + b * R₁ := by
      dsimp only [R₂, R₁]
      push_cast
      ring
    rw [hid]
    have h1 : |A * R₂| ≤ C₂ * A ^ (k + 1) := by
      rw [abs_mul, abs_of_nonneg hA0]
      calc
        A * |R₂| ≤ A * (C₂ * A ^ k) := mul_le_mul_of_nonneg_left hR₂ hA0
        _ = C₂ * A ^ (k + 1) := by rw [pow_succ]; ring
    have h2 : |b * R₁| ≤ B * C₁ * A ^ (k + 1) := by
      rw [abs_mul]
      calc
        |b| * |R₁| ≤ B * (C₁ * A ^ (k + 1)) :=
          mul_le_mul hb hR₁ (abs_nonneg R₁) hB
        _ = B * C₁ * A ^ (k + 1) := by ring
    have hpow0 : 0 ≤ A ^ (k + 1) := pow_nonneg hA0 _
    have hB2 : 0 ≤ B ^ 2 * ((k + 2 : ℕ) : ℝ) := by positivity
    calc
      |A * R₂ + b * R₁| ≤ |A * R₂| + |b * R₁| := abs_add_le _ _
      _ ≤ C₂ * A ^ (k + 1) + B * C₁ * A ^ (k + 1) := add_le_add h1 h2
      _ ≤ K * A ^ (k + 1) := by
          dsimp only [K]
          nlinarith

/-- **Asymptotic expansion of $U_{\alpha, N_1}$**: for $d \ge 3$, positive vertex counts
$N_2(N_1) \ge 1$, bounded $\beta_{N_1}$ with
$\ell_{N_1} = (a \log N)^{1/(d - 1)} + \beta_{N_1}$ eventually, and any fixed $\alpha \in
\mathbb{R}$ (in particular every $\alpha \in (0, 1]$),
$$U_{\alpha, N_1} = (2 - 2 \alpha^{d - 1}) \log N +
  \alpha^{d - 2} \frac{d - 1}{2} \frac{a^{(d - 2)/(d - 1)} \log 2}{d!} (d - 2 \alpha \beta_{N_1})
  (\log N)^{(d - 2)/(d - 1)} + O((\log N)^{(d - 3)/(d - 1)}).$$ -/
theorem exponentU_asymptotic {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) {ℓ : ℕ → ℕ} {β : ℕ → ℝ}
    (hβ : IsBounded (Set.range β))
    (hℓ : ∀ᶠ N₁ in atTop,
      (ℓ N₁ : ℝ) =
        (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) + β N₁)
    (α : ℝ) :
    (fun N₁ ↦
      exponentU d N₁ (N₂ N₁) (ℓ N₁) α -
        ((2 - 2 * α ^ (d - 1)) * Real.log (geomMeanSize N₁ (N₂ N₁)) +
          α ^ (d - 2) * (((d : ℝ) - 1) / 2) *
            ((scaleConst d) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log 2 / (d.factorial : ℝ)) *
            ((d : ℝ) - 2 * α * β N₁) *
            (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)))) =O[atTop]
      fun N₁ ↦ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) := by
  rcases hβ.subset_closedBall 0 with ⟨B_raw, hB_raw⟩
  let B : ℝ := max B_raw 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB_bound : ∀ N₁, |β N₁| ≤ B := fun N₁ ↦ by
    have h0 : |β N₁| ≤ B_raw := by simpa [Real.dist_eq] using hB_raw (Set.mem_range_self N₁)
    exact h0.trans (le_max_left _ _)
  let k : ℕ := d - 3
  have hdk1 : d - 1 = k + 2 := by omega
  have hdk2 : d - 2 = k + 1 := by omega
  rcases fallingPoly_approx_scale hd α with ⟨C_P, hCP_pos, hCP⟩
  rcases add_pow_sub_second_bound k hB0 with ⟨C₂, _, hC₂⟩
  rcases add_pow_sub_first_bound k hB0 with ⟨C₁, _, hC₁⟩
  have hell_tendsto := eventually_tendsto_ell_atTop hd hN₂_pos hβ hℓ
  have hell_ge_one : ∀ᶠ N₁ in atTop, 1 ≤ ℓ N₁ := hell_tendsto.eventually_ge_atTop 1
  have hA_tendsto : Tendsto
      (fun N₁ ↦ (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)))
      atTop atTop := by
    have hd_pos : 0 < 1 / ((d : ℝ) - 1) := by
      have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      exact div_pos one_pos (sub_pos.mpr hd_gt)
    exact (tendsto_rpow_atTop hd_pos).comp
      (Filter.Tendsto.const_mul_atTop (scaleConst_pos d) (tendsto_log_geomMeanSize_atTop hN₂_pos))
  have hA_ge_one : ∀ᶠ N₁ in atTop,
      1 ≤ (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) :=
    hA_tendsto.eventually_ge_atTop 1
  have hlog_ge_one : ∀ᶠ N₁ in atTop, 1 ≤ Real.log (geomMeanSize N₁ (N₂ N₁)) :=
    (tendsto_log_geomMeanSize_atTop hN₂_pos).eventually_ge_atTop 1
  have hdf_pos : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr d.factorial_pos
  have hdf_ne : (d.factorial : ℝ) ≠ 0 := hdf_pos.ne'
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hd_sub1_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  have hd_choose2 : (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    have hc : d.choose 2 * 2 = d * (d - 1) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose d 2
      rw [Nat.descFactorial_succ, Nat.descFactorial_one] at h1
      have h2 : (2 : ℕ).factorial = 2 := rfl
      rw [h2] at h1
      linarith
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hcast : ((d.choose 2 * 2 : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) :=
      congrArg (Nat.cast (R := ℝ)) hc
    rw [Nat.cast_mul, Nat.cast_mul, hsub] at hcast
    push_cast at hcast
    linarith
  let A_fn : ℕ → ℝ :=
    fun N₁ ↦ (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))
  have h_ell_O_A : (fun N₁ ↦ (ℓ N₁ : ℝ)) =O[atTop] A_fn := by
    refine IsBigO.of_bound (1 + B) ?_
    filter_upwards [hℓ, hA_ge_one] with N₁ hN₁ hA1
    have hA0 : 0 ≤ A_fn N₁ := zero_le_one.trans hA1
    rw [Real.norm_natCast, Real.norm_of_nonneg hA0, hN₁]
    have hb : β N₁ ≤ B * A_fn N₁ :=
      (le_abs_self _).trans ((hB_bound N₁).trans (le_mul_of_one_le_right hB0 hA1))
    linarith
  rcases h_ell_O_A.exists_nonneg with ⟨M_ell, _, hM_ell⟩
  rw [isBigOWith_iff] at hM_ell
  let K_tot : ℝ :=
    (C_P * M_ell ^ k + |α| ^ (d - 1) * C₂ + (d.choose 2 : ℝ) * |α| ^ (d - 2) * C₁) *
      (scaleConst d) ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) *
      (Real.log 2 / (d.factorial : ℝ))
  refine IsBigO.of_bound K_tot ?_
  filter_upwards [hℓ, hell_ge_one, hA_ge_one, hlog_ge_one, hM_ell] with
    N₁ hN₁ hell1 hA1 hL1 hM_bound
  let L := Real.log (geomMeanSize N₁ (N₂ N₁))
  let A := A_fn N₁
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have ha0 : 0 ≤ scaleConst d := (scaleConst_pos d).le
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have h_aL_nonneg : 0 ≤ scaleConst d * L := mul_nonneg ha0 hL0
  have hA_pow_d1 : A ^ (d - 1) = scaleConst d * L := by
    dsimp only [A, A_fn]
    rw [← Real.rpow_natCast _ (d - 1), ← Real.rpow_mul h_aL_nonneg]
    have hexp : 1 / ((d : ℝ) - 1) * ((d - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      exact one_div_mul_cancel hd_sub1_ne
    rw [hexp, Real.rpow_one]
  have hA_pow_d2 : A ^ (d - 2) =
      (scaleConst d) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
    dsimp only [A, A_fn]
    rw [← Real.rpow_natCast _ (d - 2), ← Real.rpow_mul h_aL_nonneg]
    have hexp : 1 / ((d : ℝ) - 1) * ((d - 2 : ℕ) : ℝ) = ((d : ℝ) - 2) / ((d : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega : 2 ≤ d)]
      push_cast
      ring
    rw [hexp, Real.mul_rpow ha0 hL0]
  have hA_pow_k : A ^ k =
      (scaleConst d) ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) * L ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) := by
    dsimp only [A, A_fn]
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul h_aL_nonneg]
    have hexp : 1 / ((d : ℝ) - 1) * (k : ℝ) = ((d : ℝ) - 3) / ((d : ℝ) - 1) := by
      have hk_eq : (k : ℝ) = (d : ℝ) - 3 := by
        dsimp only [k]
        rw [Nat.cast_sub hd]
        push_cast
        rfl
      rw [hk_eq]
      ring
    rw [hexp, Real.mul_rpow ha0 hL0]
  have h_main_coeff : scaleConst d * (Real.log 2 / (d.factorial : ℝ)) = 2 := by
    rw [scaleConst_def]
    field_simp [hlog2_ne, hdf_ne]
  let P_val := ∏ j ∈ Finset.Icc 1 (d - 1), (α * (ℓ N₁ : ℝ) - (j : ℝ))
  let E_P := P_val - (α ^ (d - 1) * (ℓ N₁ : ℝ) ^ (d - 1) -
    (d.choose 2 : ℝ) * α ^ (d - 2) * (ℓ N₁ : ℝ) ^ (d - 2))
  let E_2 := (ℓ N₁ : ℝ) ^ (d - 1) -
    (A ^ (d - 1) + ((d : ℝ) - 1) * β N₁ * A ^ (d - 2))
  let E_1 := (ℓ N₁ : ℝ) ^ (d - 2) - A ^ (d - 2)
  have hEP_bound : |E_P| ≤ C_P * M_ell ^ k * A ^ k := by
    have h1 := hCP (ℓ N₁ : ℝ) (by exact_mod_cast hell1)
    have h_ell_le : (ℓ N₁ : ℝ) ≤ M_ell * A := by
      rw [Real.norm_natCast, Real.norm_of_nonneg hA0] at hM_bound
      exact hM_bound
    have hpow : (ℓ N₁ : ℝ) ^ (d - 3) ≤ M_ell ^ k * A ^ k := by
      change (ℓ N₁ : ℝ) ^ k ≤ M_ell ^ k * A ^ k
      calc
        (ℓ N₁ : ℝ) ^ k ≤ (M_ell * A) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) h_ell_le k
        _ = M_ell ^ k * A ^ k := mul_pow M_ell A k
    calc
      |E_P| ≤ C_P * (ℓ N₁ : ℝ) ^ (d - 3) := h1
      _ ≤ C_P * (M_ell ^ k * A ^ k) := mul_le_mul_of_nonneg_left hpow hCP_pos.le
      _ = C_P * M_ell ^ k * A ^ k := by ring
  have hE2_bound : |E_2| ≤ C₂ * A ^ k := by
    have hcoeff : ((k + 2 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [← hdk1, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have h := hC₂ A (β N₁) hA1 (hB_bound N₁)
    simpa [E_2, A, A_fn, hN₁, hdk1, hdk2, hcoeff] using h
  have hE1_bound : |E_1| ≤ C₁ * A ^ k := by
    have h := hC₁ A (β N₁) hA1 (hB_bound N₁)
    simpa [E_1, A, A_fn, hN₁, hdk2] using h
  have h_alg :
      exponentU d N₁ (N₂ N₁) (ℓ N₁) α -
        ((2 - 2 * α ^ (d - 1)) * L +
          α ^ (d - 2) * (((d : ℝ) - 1) / 2) *
            ((scaleConst d) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log 2 / (d.factorial : ℝ)) *
            ((d : ℝ) - 2 * α * β N₁) *
            L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))) =
      -(E_P + α ^ (d - 1) * E_2 - (d.choose 2 : ℝ) * α ^ (d - 2) * E_1) *
        (Real.log 2 / (d.factorial : ℝ)) := by
    rw [exponentU_def]
    change (2 * L - P_val / (d.factorial : ℝ) * Real.log 2) - _ = _
    have hP_eq : P_val = E_P + α ^ (d - 1) * (E_2 + A ^ (d - 1) +
        ((d : ℝ) - 1) * β N₁ * A ^ (d - 2)) -
        (d.choose 2 : ℝ) * α ^ (d - 2) * (E_1 + A ^ (d - 2)) := by
      dsimp only [E_P, E_2, E_1]
      ring
    have hpow_alpha : α ^ (d - 1) = α ^ (d - 2) * α := by
      rw [hdk1, hdk2, pow_succ]
    rw [hP_eq, hA_pow_d1, hA_pow_d2, hd_choose2]
    have hterm1 : α ^ (d - 1) * (scaleConst d * L) * (Real.log 2 / (d.factorial : ℝ)) =
        2 * α ^ (d - 1) * L := by
      calc
        α ^ (d - 1) * (scaleConst d * L) * (Real.log 2 / (d.factorial : ℝ))
          = α ^ (d - 1) * L * (scaleConst d * (Real.log 2 / (d.factorial : ℝ))) := by ring
        _ = 2 * α ^ (d - 1) * L := by rw [h_main_coeff]; ring
    calc
      (2 * L - (E_P + α ^ (d - 1) * (E_2 + scaleConst d * L +
          ((d : ℝ) - 1) * β N₁ *
            ((scaleConst d) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) *
              L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)))) -
          (d : ℝ) * ((d : ℝ) - 1) / 2 * α ^ (d - 2) *
            (E_1 + (scaleConst d) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) *
              L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)))) / (d.factorial : ℝ) * Real.log 2) -
        ((2 - 2 * α ^ (d - 1)) * L +
          α ^ (d - 2) * (((d : ℝ) - 1) / 2) *
            ((scaleConst d) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log 2 / (d.factorial : ℝ)) *
            ((d : ℝ) - 2 * α * β N₁) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)))
        = 2 * α ^ (d - 1) * L -
            α ^ (d - 1) * (scaleConst d * L) * (Real.log 2 / (d.factorial : ℝ)) -
            (α ^ (d - 1) - α ^ (d - 2) * α) * ((d : ℝ) - 1) * β N₁ *
              (scaleConst d) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) *
              L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * (Real.log 2 / (d.factorial : ℝ)) -
            (E_P + α ^ (d - 1) * E_2 -
              (d : ℝ) * ((d : ℝ) - 1) / 2 * α ^ (d - 2) * E_1) *
              (Real.log 2 / (d.factorial : ℝ)) := by ring
      _ = -(E_P + α ^ (d - 1) * E_2 -
            (d : ℝ) * ((d : ℝ) - 1) / 2 * α ^ (d - 2) * E_1) *
            (Real.log 2 / (d.factorial : ℝ)) := by
            rw [hterm1, hpow_alpha]
            ring
  have hrpow3_0 : 0 ≤ L ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) := Real.rpow_nonneg hL0 _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrpow3_0]
  change |exponentU d N₁ (N₂ N₁) (ℓ N₁) α - _| ≤ K_tot * L ^ (((d : ℝ) - 3) / ((d : ℝ) - 1))
  rw [h_alg, neg_mul, abs_neg, abs_mul, abs_of_pos (div_pos hlog2_pos hdf_pos)]
  have hsum_err :
      |E_P + α ^ (d - 1) * E_2 - (d.choose 2 : ℝ) * α ^ (d - 2) * E_1| ≤
        (C_P * M_ell ^ k + |α| ^ (d - 1) * C₂ + (d.choose 2 : ℝ) * |α| ^ (d - 2) * C₁) *
          A ^ k := by
    have h_a2 : |α ^ (d - 1) * E_2| ≤ |α| ^ (d - 1) * C₂ * A ^ k := by
      rw [abs_mul, abs_pow]
      calc
        |α| ^ (d - 1) * |E_2| ≤ |α| ^ (d - 1) * (C₂ * A ^ k) :=
          mul_le_mul_of_nonneg_left hE2_bound (by positivity)
        _ = |α| ^ (d - 1) * C₂ * A ^ k := by ring
    have h_a1 : |(d.choose 2 : ℝ) * α ^ (d - 2) * E_1| ≤
        (d.choose 2 : ℝ) * |α| ^ (d - 2) * C₁ * A ^ k := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      calc
        (d.choose 2 : ℝ) * |α| ^ (d - 2) * |E_1|
          ≤ (d.choose 2 : ℝ) * |α| ^ (d - 2) * (C₁ * A ^ k) :=
            mul_le_mul_of_nonneg_left hE1_bound (by positivity)
        _ = (d.choose 2 : ℝ) * |α| ^ (d - 2) * C₁ * A ^ k := by ring
    calc
      |E_P + α ^ (d - 1) * E_2 - (d.choose 2 : ℝ) * α ^ (d - 2) * E_1|
        ≤ |E_P + α ^ (d - 1) * E_2| + |(d.choose 2 : ℝ) * α ^ (d - 2) * E_1| :=
          abs_sub _ _
      _ ≤ (|E_P| + |α ^ (d - 1) * E_2|) + |(d.choose 2 : ℝ) * α ^ (d - 2) * E_1| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (C_P * M_ell ^ k * A ^ k + |α| ^ (d - 1) * C₂ * A ^ k) +
            (d.choose 2 : ℝ) * |α| ^ (d - 2) * C₁ * A ^ k :=
          add_le_add (add_le_add hEP_bound h_a2) h_a1
      _ = (C_P * M_ell ^ k + |α| ^ (d - 1) * C₂ + (d.choose 2 : ℝ) * |α| ^ (d - 2) * C₁) *
            A ^ k := by ring
  calc
    |E_P + α ^ (d - 1) * E_2 - (d.choose 2 : ℝ) * α ^ (d - 2) * E_1| *
        (Real.log 2 / (d.factorial : ℝ))
      ≤ ((C_P * M_ell ^ k + |α| ^ (d - 1) * C₂ + (d.choose 2 : ℝ) * |α| ^ (d - 2) * C₁) *
          A ^ k) * (Real.log 2 / (d.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum_err (div_pos hlog2_pos hdf_pos).le
    _ = K_tot * L ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) := by
        rw [hA_pow_k]
        dsimp only [K_tot]
        ring

/-- **Asymptotic expansion of $U_{1, N_1}$**: for $d \ge 3$, positive vertex counts
$N_2(N_1) \ge 1$, and bounded $\beta_{N_1}$ with
$\ell_{N_1} = (a \log N)^{1/(d - 1)} + \beta_{N_1}$ eventually,
$$U_{1, N_1} = \frac{d - 1}{2} \frac{a^{(d - 2)/(d - 1)} \log 2}{d!} (d - 2 \beta_{N_1})
  (\log N)^{(d - 2)/(d - 1)} + O((\log N)^{(d - 3)/(d - 1)}).$$ -/
theorem exponentU_one_asymptotic {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) {ℓ : ℕ → ℕ} {β : ℕ → ℝ}
    (hβ : IsBounded (Set.range β))
    (hℓ : ∀ᶠ N₁ in atTop,
      (ℓ N₁ : ℝ) =
        (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) + β N₁) :
    (fun N₁ ↦
      exponentU d N₁ (N₂ N₁) (ℓ N₁) 1 -
        (((d : ℝ) - 1) / 2) *
          ((scaleConst d) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log 2 / (d.factorial : ℝ)) *
          ((d : ℝ) - 2 * β N₁) *
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))) =O[atTop]
      fun N₁ ↦ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) := by
  simpa using exponentU_asymptotic hd hN₂_pos hβ hℓ 1

/-- **Multiplied asymptotic expansion of $\ell_{N_1} U_{1, N_1}$**: for $d \ge 3$, positive vertex
counts $N_2(N_1) \ge 1$, and bounded $\beta_{N_1}$ with
$\ell_{N_1} = (a \log N)^{1/(d - 1)} + \beta_{N_1}$ eventually,
$$\ell_{N_1} U_{1, N_1} = (d - 1)(d - 2 \beta_{N_1}) \log N + O((\log N)^{(d - 2)/(d - 1)}).$$ -/
theorem mul_exponentU_one_asymptotic {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) {ℓ : ℕ → ℕ} {β : ℕ → ℝ}
    (hβ : IsBounded (Set.range β))
    (hℓ : ∀ᶠ N₁ in atTop,
      (ℓ N₁ : ℝ) =
        (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) + β N₁) :
    (fun N₁ ↦
      (ℓ N₁ : ℝ) * exponentU d N₁ (N₂ N₁) (ℓ N₁) 1 -
        ((d : ℝ) - 1) * ((d : ℝ) - 2 * β N₁) * Real.log (geomMeanSize N₁ (N₂ N₁))) =O[atTop]
      fun N₁ ↦ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
  have hU1 := exponentU_one_asymptotic hd hN₂_pos hβ hℓ
  have hell_O := ell_isBigO_rpow_log hd hN₂_pos hβ hℓ
  rcases hU1.exists_nonneg with ⟨C_U, _, hCU⟩
  rcases hell_O.exists_nonneg with ⟨C_ell, hCell0, hCell⟩
  rw [isBigOWith_iff] at hCU hCell
  rcases hβ.subset_closedBall 0 with ⟨B_raw, hB_raw⟩
  let B : ℝ := max B_raw 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB_bound : ∀ N₁, |β N₁| ≤ B := fun N₁ ↦ by
    have h0 : |β N₁| ≤ B_raw := by simpa [Real.dist_eq] using hB_raw (Set.mem_range_self N₁)
    exact h0.trans (le_max_left _ _)
  have hdf_pos : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr d.factorial_pos
  have hdf_ne : (d.factorial : ℝ) ≠ 0 := hdf_pos.ne'
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hd_sub1_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  have hlog_ge_one : ∀ᶠ N₁ in atTop, 1 ≤ Real.log (geomMeanSize N₁ (N₂ N₁)) :=
    (tendsto_log_geomMeanSize_atTop hN₂_pos).eventually_ge_atTop 1
  let c_mid : ℝ :=
    (((d : ℝ) - 1) / 2) *
      ((scaleConst d) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log 2 / (d.factorial : ℝ))
  have hc_mid_nonneg : 0 ≤ c_mid := by
    dsimp only [c_mid]
    have hd1 : 0 ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      linarith
    have ha_rpow : 0 ≤ (scaleConst d) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) :=
      Real.rpow_nonneg (scaleConst_pos d).le _
    positivity
  let K_tot : ℝ := C_ell * C_U + B * c_mid * ((d : ℝ) + 2 * B)
  refine IsBigO.of_bound K_tot ?_
  filter_upwards [hℓ, hlog_ge_one, hCU, hCell] with N₁ hN₁ hL1 hCU_N hCell_N
  let L := Real.log (geomMeanSize N₁ (N₂ N₁))
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hL0 : 0 ≤ L := hL_pos.le
  have ha_pos : 0 < scaleConst d := scaleConst_pos d
  let R_U := exponentU d N₁ (N₂ N₁) (ℓ N₁) 1 -
    c_mid * ((d : ℝ) - 2 * β N₁) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))
  have hU_eq : exponentU d N₁ (N₂ N₁) (ℓ N₁) 1 =
      c_mid * ((d : ℝ) - 2 * β N₁) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) + R_U := by
    dsimp only [R_U]
    ring
  have ha_prod : (scaleConst d) ^ (1 / ((d : ℝ) - 1)) *
      (scaleConst d) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) = scaleConst d := by
    rw [← Real.rpow_add ha_pos]
    have hexp : 1 / ((d : ℝ) - 1) + ((d : ℝ) - 2) / ((d : ℝ) - 1) = 1 := by
      field_simp [hd_sub1_ne]
      ring
    rw [hexp, Real.rpow_one]
  have hL_prod : L ^ (1 / ((d : ℝ) - 1)) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) = L := by
    rw [← Real.rpow_add hL_pos]
    have hexp : 1 / ((d : ℝ) - 1) + ((d : ℝ) - 2) / ((d : ℝ) - 1) = 1 := by
      field_simp [hd_sub1_ne]
      ring
    rw [hexp, Real.rpow_one]
  have hmain :
      (scaleConst d * L) ^ (1 / ((d : ℝ) - 1)) *
        (c_mid * ((d : ℝ) - 2 * β N₁) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))) =
      ((d : ℝ) - 1) * ((d : ℝ) - 2 * β N₁) * L := by
    rw [Real.mul_rpow ha_pos.le hL0]
    dsimp only [c_mid]
    calc
      (scaleConst d) ^ (1 / ((d : ℝ) - 1)) * L ^ (1 / ((d : ℝ) - 1)) *
          ((((d : ℝ) - 1) / 2) *
            ((scaleConst d) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) * Real.log 2 / (d.factorial : ℝ)) *
            ((d : ℝ) - 2 * β N₁) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)))
        = (((d : ℝ) - 1) / 2) * ((d : ℝ) - 2 * β N₁) *
            ((scaleConst d) ^ (1 / ((d : ℝ) - 1)) *
              (scaleConst d) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))) *
            (Real.log 2 / (d.factorial : ℝ)) *
            (L ^ (1 / ((d : ℝ) - 1)) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))) := by ring
      _ = (((d : ℝ) - 1) / 2) * ((d : ℝ) - 2 * β N₁) *
            scaleConst d * (Real.log 2 / (d.factorial : ℝ)) * L := by
            rw [ha_prod, hL_prod]
      _ = ((d : ℝ) - 1) * ((d : ℝ) - 2 * β N₁) * L := by
            rw [scaleConst_def]
            field_simp [hlog2_ne, hdf_ne]
  have hid :
      (ℓ N₁ : ℝ) * exponentU d N₁ (N₂ N₁) (ℓ N₁) 1 -
        ((d : ℝ) - 1) * ((d : ℝ) - 2 * β N₁) * L =
      (ℓ N₁ : ℝ) * R_U +
        β N₁ * c_mid * ((d : ℝ) - 2 * β N₁) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
    rw [hU_eq, mul_add, hN₁, add_mul, hmain]
    ring
  have hrpow2_0 : 0 ≤ L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := Real.rpow_nonneg hL0 _
  have hrpow3_0 : 0 ≤ L ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) := Real.rpow_nonneg hL0 _
  have hrpow1_0 : 0 ≤ L ^ (1 / ((d : ℝ) - 1)) := Real.rpow_nonneg hL0 _
  have hRU_le : |R_U| ≤ C_U * L ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hrpow3_0] at hCU_N
    exact hCU_N
  have hell_le : (ℓ N₁ : ℝ) ≤ C_ell * L ^ (1 / ((d : ℝ) - 1)) := by
    rw [Real.norm_natCast, Real.norm_of_nonneg hrpow1_0] at hCell_N
    exact hCell_N
  have hL_prod_err :
      L ^ (1 / ((d : ℝ) - 1)) * L ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) =
        L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
    rw [← Real.rpow_add hL_pos]
    congr 1
    field_simp [hd_sub1_ne]
    ring
  have hterm1 : |(ℓ N₁ : ℝ) * R_U| ≤ C_ell * C_U * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      (ℓ N₁ : ℝ) * |R_U|
        ≤ (C_ell * L ^ (1 / ((d : ℝ) - 1))) * (C_U * L ^ (((d : ℝ) - 3) / ((d : ℝ) - 1))) :=
          mul_le_mul hell_le hRU_le (abs_nonneg _) (mul_nonneg hCell0 hrpow1_0)
      _ = C_ell * C_U * (L ^ (1 / ((d : ℝ) - 1)) * L ^ (((d : ℝ) - 3) / ((d : ℝ) - 1))) := by
          ring
      _ = C_ell * C_U * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by rw [hL_prod_err]
  have hd_2beta : |(d : ℝ) - 2 * β N₁| ≤ (d : ℝ) + 2 * B := by
    calc
      |(d : ℝ) - 2 * β N₁| ≤ |(d : ℝ)| + |2 * β N₁| := abs_sub _ _
      _ = (d : ℝ) + 2 * |β N₁| := by
          rw [abs_of_nonneg (Nat.cast_nonneg d), abs_mul, abs_of_pos two_pos]
      _ ≤ (d : ℝ) + 2 * B := by linarith [hB_bound N₁]
  have hterm2 :
      |β N₁ * c_mid * ((d : ℝ) - 2 * β N₁) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))| ≤
        B * c_mid * ((d : ℝ) + 2 * B) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc_mid_nonneg, abs_of_nonneg hrpow2_0]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (hB_bound N₁) hc_mid_nonneg) hd_2beta
        (abs_nonneg _) (mul_nonneg hB0 hc_mid_nonneg))
      hrpow2_0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrpow2_0]
  change |(ℓ N₁ : ℝ) * exponentU d N₁ (N₂ N₁) (ℓ N₁) 1 -
      ((d : ℝ) - 1) * ((d : ℝ) - 2 * β N₁) * L| ≤
    K_tot * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))
  rw [hid]
  calc
    |(ℓ N₁ : ℝ) * R_U +
        β N₁ * c_mid * ((d : ℝ) - 2 * β N₁) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))|
      ≤ |(ℓ N₁ : ℝ) * R_U| +
          |β N₁ * c_mid * ((d : ℝ) - 2 * β N₁) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))| :=
        abs_add_le _ _
    _ ≤ C_ell * C_U * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) +
          B * c_mid * ((d : ℝ) + 2 * B) * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) :=
        add_le_add hterm1 hterm2
    _ = K_tot * L ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
        dsimp only [K_tot]
        ring

/-! ### 3. Exact first moment, falling-factorial ratio bounds, and `first_moment_asymptotic` -/

/-- Exact expectation of `commonTupleCount`:
$$\mathbb{E}[W] = (N_1)_\ell (N_2)_\ell 2^{-\binom{\ell}{d}}.$$ -/
theorem integral_commonTupleCount_eq (d N₁ N₂ ℓ : ℕ) :
    ∫ p, (commonTupleCount d N₁ N₂ ℓ p : ℝ) ∂(pairMeasure d N₁ N₂) =
      (N₁.descFactorial ℓ : ℝ) * (N₂.descFactorial ℓ : ℝ) * ((2 : ℝ) ^ ℓ.choose d)⁻¹ := by
  simp_rw [commonTupleCount_eq_sum_ite]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hterm : ∀ (I : Fin ℓ ↪ Fin N₁) (J : Fin ℓ ↪ Fin N₂),
      (∫ p, (if induceTuple p.1 I = induceTuple p.2 J then (1 : ℝ) else 0)
        ∂(pairMeasure d N₁ N₂)) = ((2 : ℝ) ^ ℓ.choose d)⁻¹ := by
    intro I J
    have hind : (fun p : TauCeti.UniformHypergraph d (Fin N₁) ×
          TauCeti.UniformHypergraph d (Fin N₂) ↦
        if induceTuple p.1 I = induceTuple p.2 J then (1 : ℝ) else 0) =
        {p | induceTuple p.1 I = induceTuple p.2 J}.indicator
          (1 : TauCeti.UniformHypergraph d (Fin N₁) ×
            TauCeti.UniformHypergraph d (Fin N₂) → ℝ) := by
      ext p
      by_cases h : induceTuple p.1 I = induceTuple p.2 J <;> simp [h]
    rw [hind, integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _),
      pairMeasure_real_induceTuple_eq]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_embedding_fin, nsmul_eq_mul]
  ring

/-- When $N_2 < \ell$, the expected number of matching $\ell$-tuple pairs vanishes. -/
theorem integral_commonTupleCount_eq_zero_of_lt {d N₁ N₂ ℓ : ℕ} (h : N₂ < ℓ) :
    ∫ p, (commonTupleCount d N₁ N₂ ℓ p : ℝ) ∂(pairMeasure d N₁ N₂) = 0 := by
  rw [integral_commonTupleCount_eq, Nat.descFactorial_eq_zero_iff_lt.mpr h]
  simp

private theorem descFactorial_div_pow_eq_prod {M ℓ : ℕ} (hle : ℓ ≤ M) (hM : 0 < M) :
    (M.descFactorial ℓ : ℝ) / (M : ℝ) ^ ℓ =
      ∏ i ∈ Finset.range ℓ, (1 - (i : ℝ) / (M : ℝ)) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hpow : (M : ℝ) ^ ℓ = ∏ _i ∈ Finset.range ℓ, (M : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi_lt : i < ℓ := Finset.mem_range.mp hi
  rw [Nat.cast_sub (by omega : i ≤ M), sub_div, div_self hM_ne]

private theorem prod_one_sub_ge_one_sub_sum :
    ∀ {k : ℕ} {f : ℕ → ℝ},
      (∀ i ∈ Finset.range k, 0 ≤ f i ∧ f i ≤ 1) →
      1 - ∑ i ∈ Finset.range k, f i ≤ ∏ i ∈ Finset.range k, (1 - f i)
  | 0, _, _ => by simp
  | k + 1, f, hf => by
    have hfk : 0 ≤ f k ∧ f k ≤ 1 := hf k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have ih := prod_one_sub_ge_one_sub_sum (k := k) (f := f) fun i hi ↦
      hf i (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self k)))
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range k, f i :=
      Finset.sum_nonneg fun i hi ↦
        (hf i (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self k)))).1
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    calc
      1 - (∑ i ∈ Finset.range k, f i + f k)
        ≤ 1 - (∑ i ∈ Finset.range k, f i + f k) + (∑ i ∈ Finset.range k, f i) * f k :=
          le_add_of_nonneg_right (mul_nonneg hsum_nonneg hfk.1)
      _ = (1 - ∑ i ∈ Finset.range k, f i) * (1 - f k) := by ring
      _ ≤ (∏ i ∈ Finset.range k, (1 - f i)) * (1 - f k) :=
          mul_le_mul_of_nonneg_right ih (by linarith)

/-- For $1 \le \ell \le M$, the falling-factorial ratio satisfies
$e^{-\ell} \le (M)_\ell / M^\ell \le 1$. -/
theorem descFactorial_div_pow_bounds {M ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hle : ℓ ≤ M) :
    Real.exp (-(ℓ : ℝ)) ≤ (M.descFactorial ℓ : ℝ) / (M : ℝ) ^ ℓ ∧
      (M.descFactorial ℓ : ℝ) / (M : ℝ) ^ ℓ ≤ 1 := by
  have hM : 0 < M := by omega
  have hℓ_pos : 0 < ℓ := by omega
  rw [descFactorial_div_pow_eq_prod hle hM]
  refine ⟨?_, ?_⟩
  · have h_fact_prod : ((ℓ.factorial : ℝ) / (ℓ : ℝ) ^ ℓ) =
        ∏ i ∈ Finset.range ℓ, (1 - (i : ℝ) / (ℓ : ℝ)) := by
      rw [← Nat.descFactorial_self ℓ]
      exact descFactorial_div_pow_eq_prod le_rfl hℓ_pos
    have h_mono : ∏ i ∈ Finset.range ℓ, (1 - (i : ℝ) / (ℓ : ℝ)) ≤
        ∏ i ∈ Finset.range ℓ, (1 - (i : ℝ) / (M : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
      · have hi_lt : (i : ℝ) < (ℓ : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
        linarith [div_le_one_of_le₀ hi_lt.le (Nat.cast_nonneg ℓ)]
      · have hle_cast : (ℓ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
        linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg i) (Nat.cast_pos.mpr hℓ_pos) hle_cast]
    have h_exp : Real.exp (-(ℓ : ℝ)) ≤ (ℓ.factorial : ℝ) / (ℓ : ℝ) ^ ℓ := by
      have hpow_pos : 0 < (ℓ : ℝ) ^ ℓ := pow_pos (Nat.cast_pos.mpr hℓ_pos) ℓ
      have hfact_pos : 0 < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr ℓ.factorial_pos
      have hexp_bound : (ℓ : ℝ) ^ ℓ / (ℓ.factorial : ℝ) ≤ Real.exp (ℓ : ℝ) :=
        Real.pow_div_factorial_le_exp (x := (ℓ : ℝ)) (Nat.cast_nonneg ℓ) ℓ
      have hmul : (ℓ : ℝ) ^ ℓ ≤ Real.exp (ℓ : ℝ) * (ℓ.factorial : ℝ) :=
        (div_le_iff₀ hfact_pos).mp hexp_bound
      rw [le_div_iff₀ hpow_pos]
      calc
        Real.exp (-(ℓ : ℝ)) * (ℓ : ℝ) ^ ℓ
          ≤ Real.exp (-(ℓ : ℝ)) * (Real.exp (ℓ : ℝ) * (ℓ.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (Real.exp (-(ℓ : ℝ)) * Real.exp (ℓ : ℝ)) * (ℓ.factorial : ℝ) := by ring
        _ = (ℓ.factorial : ℝ) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    exact h_exp.trans (h_fact_prod.le.trans h_mono)
  · refine Finset.prod_le_one₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
    · have hi_lt : i < ℓ := Finset.mem_range.mp hi
      have hi_le : (i : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : i ≤ M)
      linarith [div_le_one_of_le₀ hi_le (Nat.cast_nonneg M)]
    · have hdiv : (0 : ℝ) ≤ (i : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg M)
      linarith

/-- Whenever $\ell_{N_1} \ge 1$ eventually and $\ell_{N_1}^2 / N_1 \to 0$, the falling-factorial
ratio satisfies $(N_1)_{\ell_{N_1}} / N_1^{\ell_{N_1}} \to 1$ as $N_1 \to \infty$. -/
theorem tendsto_descFactorial_div_pow_one {ℓ : ℕ → ℕ}
    (hℓ_pos : ∀ᶠ N₁ in atTop, 1 ≤ ℓ N₁)
    (hsq : Tendsto (fun N₁ : ℕ ↦ (ℓ N₁ : ℝ) ^ 2 / (N₁ : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N₁ : ℕ ↦ (N₁.descFactorial (ℓ N₁) : ℝ) / (N₁ : ℝ) ^ (ℓ N₁)) atTop (𝓝 1) := by
  have hsq_lt_one : ∀ᶠ N₁ : ℕ in atTop, (ℓ N₁ : ℝ) ^ 2 / (N₁ : ℝ) < 1 :=
    hsq.eventually (gt_mem_nhds zero_lt_one)
  have hlow_tendsto : Tendsto (fun N₁ : ℕ ↦ 1 - (ℓ N₁ : ℝ) ^ 2 / (N₁ : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [hℓ_pos, hsq_lt_one, eventually_ge_atTop 1] with N₁ hℓ1 hlt hN1
    have hN1_pos : 0 < (N₁ : ℝ) := Nat.cast_pos.mpr hN1
    have hsq_le_N1 : (ℓ N₁ : ℝ) ^ 2 ≤ (N₁ : ℝ) := (div_lt_one hN1_pos).mp hlt |>.le
    have h1 : (1 : ℝ) ≤ (ℓ N₁ : ℝ) := by exact_mod_cast hℓ1
    have hle : ℓ N₁ ≤ N₁ := by
      exact_mod_cast (by nlinarith : (ℓ N₁ : ℝ) ≤ (ℓ N₁ : ℝ) ^ 2).trans hsq_le_N1
    rw [descFactorial_div_pow_eq_prod hle hN1]
    have hbern := prod_one_sub_ge_one_sub_sum (k := ℓ N₁)
      (f := fun i ↦ (i : ℝ) / (N₁ : ℝ)) fun i hi ↦ by
        have hi_lt : i < ℓ N₁ := Finset.mem_range.mp hi
        have hi_le : (i : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast (by omega : i ≤ N₁)
        exact ⟨div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N₁),
          div_le_one_of_le₀ hi_le (Nat.cast_nonneg N₁)⟩
    have hsum_le :
        ∑ i ∈ Finset.range (ℓ N₁), (i : ℝ) / (N₁ : ℝ) ≤ (ℓ N₁ : ℝ) ^ 2 / (N₁ : ℝ) := by
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N₁)
      calc
        ∑ i ∈ Finset.range (ℓ N₁), (i : ℝ)
          ≤ ∑ _i ∈ Finset.range (ℓ N₁), (ℓ N₁ : ℝ) :=
            Finset.sum_le_sum fun i hi ↦ by exact_mod_cast (Finset.mem_range.mp hi).le
        _ = (ℓ N₁ : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
    linarith
  · filter_upwards [hℓ_pos, hsq_lt_one, eventually_ge_atTop 1] with N₁ hℓ1 hlt hN1
    have hN1_pos : 0 < (N₁ : ℝ) := Nat.cast_pos.mpr hN1
    have hsq_le_N1 : (ℓ N₁ : ℝ) ^ 2 ≤ (N₁ : ℝ) := (div_lt_one hN1_pos).mp hlt |>.le
    have h1 : (1 : ℝ) ≤ (ℓ N₁ : ℝ) := by exact_mod_cast hℓ1
    have hle : ℓ N₁ ≤ N₁ := by
      exact_mod_cast (by nlinarith : (ℓ N₁ : ℝ) ≤ (ℓ N₁ : ℝ) ^ 2).trans hsq_le_N1
    exact (descFactorial_div_pow_bounds hℓ1 hle).2

/-- **First-moment asymptotic estimates**: for $d \ge 3$, positive vertex counts
$1 \le N_2(N_1) \le N_1$, and $\ell_{N_1} = (a \log N)^{1/(d - 1)} + \beta_{N_1}$ with bounded
$\beta$:
1. Whenever $N_2(N_1) < \ell_{N_1}$, $\mathbb{E}[W] = 0$;
2. There exist sequences $o_{N_1} \to 0$ and $R_{N_1} = O((\log N)^{(d - 2)/(d - 1)})$ such that
   eventually whenever $\ell_{N_1} \le N_2(N_1)$,
   $$\mathbb{E}[W] = 2^{-\binom{\ell}{d}} N^{2 \ell} \frac{(N_2)_\ell}{N_2^\ell} (1 + o_{N_1})
     = \exp\bigl((d - 1)(d - 2 \beta_{N_1}) \log N + R_{N_1}\bigr).$$ -/
theorem first_moment_asymptotic {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    {ℓ : ℕ → ℕ} {β : ℕ → ℝ} (hβ : IsBounded (Set.range β))
    (hℓ : ∀ᶠ N₁ in atTop,
      (ℓ N₁ : ℝ) =
        (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) + β N₁) :
    (∀ N₁, N₂ N₁ < ℓ N₁ →
      ∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁)) = 0) ∧
    ∃ (o R : ℕ → ℝ),
      Tendsto o atTop (𝓝 0) ∧
      R =O[atTop] (fun N₁ ↦
        (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))) ∧
      ∀ᶠ N₁ in atTop, ℓ N₁ ≤ N₂ N₁ →
        ∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁)) =
          ((2 : ℝ) ^ (ℓ N₁).choose d)⁻¹ * (geomMeanSize N₁ (N₂ N₁)) ^ (2 * ℓ N₁) *
            (((N₂ N₁).descFactorial (ℓ N₁) : ℝ) / (N₂ N₁ : ℝ) ^ (ℓ N₁)) * (1 + o N₁) ∧
        ∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁)) =
          Real.exp (((d : ℝ) - 1) * ((d : ℝ) - 2 * β N₁) *
            Real.log (geomMeanSize N₁ (N₂ N₁)) + R N₁) := by
  refine ⟨fun N₁ hlt ↦ integral_commonTupleCount_eq_zero_of_lt hlt, ?_⟩
  have hell_pos : ∀ᶠ N₁ in atTop, 1 ≤ ℓ N₁ :=
    (eventually_tendsto_ell_atTop hd hN₂_pos hβ hℓ).eventually_ge_atTop 1
  have hdesc1 := tendsto_descFactorial_div_pow_one hell_pos
    (tendsto_ell_sq_div_left_zero hd hN₂_pos hN₂_le hβ hℓ)
  let o : ℕ → ℝ := fun N₁ ↦ (N₁.descFactorial (ℓ N₁) : ℝ) / (N₁ : ℝ) ^ (ℓ N₁) - 1
  have ho_zero : Tendsto o atTop (𝓝 0) := by simpa [o] using hdesc1.sub_const 1
  have h1o_one : Tendsto (fun N₁ ↦ 1 + o N₁) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add ho_zero
  have h1o_pos : ∀ᶠ N₁ in atTop, 0 < 1 + o N₁ := h1o_one.eventually (lt_mem_nhds zero_lt_one)
  let r_N2 : ℕ → ℝ := fun N₁ ↦
    if ℓ N₁ ≤ N₂ N₁ then
      Real.log (((N₂ N₁).descFactorial (ℓ N₁) : ℝ) / (N₂ N₁ : ℝ) ^ (ℓ N₁))
    else 0
  let R_U : ℕ → ℝ := fun N₁ ↦
    (ℓ N₁ : ℝ) * exponentU d N₁ (N₂ N₁) (ℓ N₁) 1 -
      ((d : ℝ) - 1) * ((d : ℝ) - 2 * β N₁) * Real.log (geomMeanSize N₁ (N₂ N₁))
  let R : ℕ → ℝ := fun N₁ ↦ R_U N₁ + r_N2 N₁ + Real.log (1 + o N₁)
  have hRU_O : R_U =O[atTop] fun N₁ ↦
      (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) :=
    mul_exponentU_one_asymptotic hd hN₂_pos hβ hℓ
  have hell_O_d2 : (fun N₁ ↦ (ℓ N₁ : ℝ)) =O[atTop] fun N₁ ↦
      (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
    refine (ell_isBigO_rpow_log hd hN₂_pos hβ hℓ).trans (Eventually.isBigO ?_)
    filter_upwards [(tendsto_log_geomMeanSize_atTop hN₂_pos).eventually_ge_atTop 1] with N₁ hL1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hL1) _)]
    refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hrN2_O : r_N2 =O[atTop] fun N₁ ↦
      (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
    refine (IsBigO.of_bound 1 ?_).trans hell_O_d2
    filter_upwards [hell_pos] with N₁ hℓ1
    dsimp only [r_N2]
    rw [one_mul, Real.norm_natCast]
    split_ifs with hle
    · have hb := descFactorial_div_pow_bounds hℓ1 hle
      have hpos : 0 < ((N₂ N₁).descFactorial (ℓ N₁) : ℝ) / (N₂ N₁ : ℝ) ^ (ℓ N₁) :=
        (Real.exp_pos _).trans_le hb.1
      have hlog_le0 := Real.log_nonpos hpos.le hb.2
      have hlog_ge : -(ℓ N₁ : ℝ) ≤
          Real.log (((N₂ N₁).descFactorial (ℓ N₁) : ℝ) / (N₂ N₁ : ℝ) ^ (ℓ N₁)) := by
        have h := Real.log_le_log (Real.exp_pos _) hb.1
        rwa [Real.log_exp] at h
      rw [Real.norm_eq_abs, abs_of_nonpos hlog_le0]
      linarith
    · simp
  have hlog1o_tendsto : Tendsto (fun N₁ ↦ Real.log (1 + o N₁)) atTop (𝓝 0) := by
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp h1o_one
    rwa [Real.log_one] at hcomp
  have hlog1o_O : (fun N₁ ↦ Real.log (1 + o N₁)) =O[atTop] fun N₁ ↦
      (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hlog1o_tendsto.eventually (Metric.ball_mem_nhds 0 one_pos),
      (tendsto_log_geomMeanSize_atTop hN₂_pos).eventually_ge_atTop 1] with N₁ hball hL1
    have hnorm_lt : ‖Real.log (1 + o N₁)‖ < 1 := by simpa using hball
    have hexp_nonneg : 0 ≤ ((d : ℝ) - 2) / ((d : ℝ) - 1) := by
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact div_nonneg (by linarith) (by linarith)
    have hrpow1 : 1 ≤ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
      simpa using Real.rpow_le_rpow zero_le_one hL1 hexp_nonneg
    rw [one_mul, Real.norm_of_nonneg (zero_le_one.trans hrpow1)]
    exact hnorm_lt.le.trans hrpow1
  refine ⟨o, R, ho_zero, (hRU_O.add hrN2_O).add hlog1o_O, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hell_pos, h1o_pos] with N₁ hN1 hℓ1 h1o hle
  have hN2_pos_N : 0 < N₂ N₁ := hN₂_pos N₁ hN1
  have hN1_pow_ne : (N₁ : ℝ) ^ (ℓ N₁) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hN2_pow_ne : (N₂ N₁ : ℝ) ^ (ℓ N₁) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hN2_pos_N.ne')
  have hgeom_pow : (geomMeanSize N₁ (N₂ N₁)) ^ (2 * ℓ N₁) =
      (N₁ : ℝ) ^ (ℓ N₁) * (N₂ N₁ : ℝ) ^ (ℓ N₁) := by
    rw [geomMeanSize_def, pow_mul,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), mul_pow]
  have h1o_eq : 1 + o N₁ = (N₁.descFactorial (ℓ N₁) : ℝ) / (N₁ : ℝ) ^ (ℓ N₁) := by
    dsimp only [o]; ring
  have hfirst :
      ∫ p, (commonTupleCount d N₁ (N₂ N₁) (ℓ N₁) p : ℝ) ∂(pairMeasure d N₁ (N₂ N₁)) =
        ((2 : ℝ) ^ (ℓ N₁).choose d)⁻¹ * (geomMeanSize N₁ (N₂ N₁)) ^ (2 * ℓ N₁) *
          (((N₂ N₁).descFactorial (ℓ N₁) : ℝ) / (N₂ N₁ : ℝ) ^ (ℓ N₁)) * (1 + o N₁) := by
    rw [integral_commonTupleCount_eq, hgeom_pow, h1o_eq]
    field_simp [hN1_pow_ne, hN2_pow_ne]
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  have hgeom_pos : 0 < geomMeanSize N₁ (N₂ N₁) := geomMeanSize_pos hN1 hN2_pos_N
  have h2pow_eq : ((2 : ℝ) ^ (ℓ N₁).choose d)⁻¹ =
      Real.exp (-((ℓ N₁).choose d : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast 2 ((ℓ N₁).choose d), Real.rpow_def_of_pos two_pos, ← Real.exp_neg]
    ring_nf
  have hgeom_exp : (geomMeanSize N₁ (N₂ N₁)) ^ (2 * ℓ N₁) =
      Real.exp (2 * (ℓ N₁ : ℝ) * Real.log (geomMeanSize N₁ (N₂ N₁))) := by
    rw [← Real.rpow_natCast (geomMeanSize N₁ (N₂ N₁)) (2 * ℓ N₁),
      Real.rpow_def_of_pos hgeom_pos]
    push_cast
    ring_nf
  have hrN2_pos : 0 < ((N₂ N₁).descFactorial (ℓ N₁) : ℝ) / (N₂ N₁ : ℝ) ^ (ℓ N₁) :=
    (Real.exp_pos _).trans_le (descFactorial_div_pow_bounds hℓ1 hle).1
  have hrN2_exp : (((N₂ N₁).descFactorial (ℓ N₁) : ℝ) / (N₂ N₁ : ℝ) ^ (ℓ N₁)) =
      Real.exp (r_N2 N₁) := by
    dsimp only [r_N2]
    simp [hle, Real.exp_log hrN2_pos]
  have h1o_exp : 1 + o N₁ = Real.exp (Real.log (1 + o N₁)) := (Real.exp_log h1o).symm
  rw [h2pow_eq, hgeom_exp, hrN2_exp, h1o_exp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hU_bridge := mul_exponentU_one_eq (N₁ := N₁) (N₂ := N₂ N₁) (j := ℓ N₁)
    (by omega : 1 ≤ d)
  dsimp only [R, R_U]
  linarith

/-! ### 4. Markov first-moment bound and upper-tail theorem -/

/-- Markov's first-moment inequality for common induced subhypergraphs:
$$\mathbb{P}(\exists (I, J), \Gamma_{1, I} = \Gamma_{2, J}) = \mathbb{P}(W > 0) \le
\mathbb{E}[W].$$ -/
theorem pairMeasure_real_hasCommonInducedSubgraph_le_integral (d N₁ N₂ ℓ : ℕ) :
    (pairMeasure d N₁ N₂).real {p | HasCommonInducedSubgraph p.1 p.2 ℓ} ≤
      ∫ p, (commonTupleCount d N₁ N₂ ℓ p : ℝ) ∂(pairMeasure d N₁ N₂) := by
  rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun p ↦ ?_
  by_cases h : HasCommonInducedSubgraph p.1 p.2 ℓ
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    exact_mod_cast commonTupleCount_pos_iff.mpr h
  · rw [Set.indicator_of_notMem h]
    exact Nat.cast_nonneg _

private theorem eventually_nonneg_of_div_rpow_tendsto_atTop {d : ℕ} {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) {ε : ℕ → ℝ}
    (hε_gg : Tendsto
      (fun N₁ ↦ ε N₁ / (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (-(1 / ((d : ℝ) - 1))))
      atTop atTop) :
    ∀ᶠ N₁ in atTop, 0 ≤ ε N₁ := by
  filter_upwards [hε_gg.eventually_ge_atTop 0,
    (tendsto_log_geomMeanSize_atTop hN₂_pos).eventually_gt_atTop 0] with N₁ hgg hL
  have hrpow_pos : 0 < (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (-(1 / ((d : ℝ) - 1))) :=
    Real.rpow_pos_of_pos hL _
  exact (div_nonneg_iff.mp hgg).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le_of_gt hrpow_pos))

/-- **First-moment upper bound**: let $d \ge 3$, $1 \le N_2(N_1) \le N_1$, and let
$(\varepsilon_{N_1})$ be a bounded sequence satisfying
$\varepsilon_{N_1} \gg (\log N)^{-1/(d - 1)}$ as $N_1 \to \infty$. Then
$$\mathbb{P}\bigl(\exists (I, J) \in
  \mathcal{A}_{N_1, \lfloor x_{N_1} + \varepsilon_{N_1}\rfloor + 1}
  \times \mathcal{A}_{N_2(N_1), \lfloor x_{N_1} + \varepsilon_{N_1}\rfloor + 1},\;
  \Gamma_{1, I} = \Gamma_{2, J}\bigr) \longrightarrow 0.$$ -/
theorem tendsto_prob_hasCommonInducedSubgraph_upper_zero {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    {ε : ℕ → ℝ} (hε_bdd : IsBounded (Set.range ε))
    (hε_gg : Tendsto
      (fun N₁ ↦ ε N₁ / (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (-(1 / ((d : ℝ) - 1))))
      atTop atTop) :
    Tendsto
      (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real
        {p | ∃ (I : Fin (⌊targetX d N₁ (N₂ N₁) + ε N₁⌋ + 1).toNat ↪ Fin N₁)
          (J : Fin (⌊targetX d N₁ (N₂ N₁) + ε N₁⌋ + 1).toNat ↪ Fin (N₂ N₁)),
          induceTuple p.1 I = induceTuple p.2 J})
      atTop (𝓝 0) := by
  let ℓ : ℕ → ℕ := fun N₁ ↦ (⌊targetX d N₁ (N₂ N₁) + ε N₁⌋ + 1).toNat
  let β : ℕ → ℝ := fun N₁ ↦
    (⌊(scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) +
      (d : ℝ) / 2 + ε N₁⌋ : ℝ) + 1 -
      (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))
  rcases hε_bdd.subset_closedBall 0 with ⟨E, hE⟩
  have hE_bound : ∀ N₁, |ε N₁| ≤ E := fun N₁ ↦ by
    simpa [Real.dist_eq] using hE (Set.mem_range_self N₁)
  have hβ_bdd : IsBounded (Set.range β) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(d : ℝ) / 2 + E + 2, ?_⟩
    rintro _ ⟨N₁, rfl⟩
    let u := (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))
    have hfl_le : (⌊u + (d : ℝ) / 2 + ε N₁⌋ : ℝ) ≤ u + (d : ℝ) / 2 + ε N₁ := Int.floor_le _
    have hfl_gt : u + (d : ℝ) / 2 + ε N₁ - 1 < (⌊u + (d : ℝ) / 2 + ε N₁⌋ : ℝ) :=
      Int.sub_one_lt_floor _
    have hβ_le : β N₁ ≤ (d : ℝ) / 2 + ε N₁ + 1 := by dsimp only [β]; linarith
    have hβ_gt : (d : ℝ) / 2 + ε N₁ < β N₁ := by dsimp only [β]; linarith
    have hε_low : -E ≤ ε N₁ := neg_le_of_abs_le (hE_bound N₁)
    have hε_high : ε N₁ ≤ E := le_of_abs_le (hE_bound N₁)
    have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hE0 : 0 ≤ E := (abs_nonneg (ε 0)).trans (hE_bound 0)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hε_pos_ev := eventually_nonneg_of_div_rpow_tendsto_atTop hN₂_pos hε_gg
  have hℓ_ev : ∀ᶠ N₁ in atTop,
      (ℓ N₁ : ℝ) =
        (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) + β N₁ := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_log_geomMeanSize_atTop hN₂_pos).eventually_ge_atTop 0,
      hε_pos_ev] with N₁ hN1 hL0 hε0
    have htx := rpow_scaleConst_mul_log_add_eq_targetX d hN1 (hN₂_pos N₁ hN1)
    have hu0 : 0 ≤ (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) :=
      Real.rpow_nonneg (mul_nonneg (scaleConst_pos d).le hL0) _
    have hsum_nonneg : 0 ≤ targetX d N₁ (N₂ N₁) + ε N₁ := by
      rw [← htx]; have : 0 ≤ (d : ℝ) / 2 := by positivity
      linarith
    have hfl_nonneg : 0 ≤ ⌊targetX d N₁ (N₂ N₁) + ε N₁⌋ + 1 := by
      have := Int.floor_nonneg.mpr hsum_nonneg; omega
    dsimp only [ℓ, β]
    have hcast : ((⌊targetX d N₁ (N₂ N₁) + ε N₁⌋ + 1).toNat : ℝ) =
        (⌊targetX d N₁ (N₂ N₁) + ε N₁⌋ : ℝ) + 1 := by
      exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
    rw [hcast]
    have harg : (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) +
        (d : ℝ) / 2 + ε N₁ = targetX d N₁ (N₂ N₁) + ε N₁ := by rw [htx]
    rw [harg]
    ring
  rcases first_moment_asymptotic hd hN₂_pos hN₂_le hβ_bdd hℓ_ev with
    ⟨hzero_lt, o, R, _, hR_O, hev_fm⟩
  rcases hR_O.exists_nonneg with ⟨C_R, _, hCR⟩
  rw [isBigOWith_iff] at hCR
  have hd_2β : ∀ N₁, (d : ℝ) - 2 * β N₁ ≤ -2 * ε N₁ := fun N₁ ↦ by
    let u := (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1))
    have hfl_gt : u + (d : ℝ) / 2 + ε N₁ - 1 < (⌊u + (d : ℝ) / 2 + ε N₁⌋ : ℝ) :=
      Int.sub_one_lt_floor _
    have hβ_gt : (d : ℝ) / 2 + ε N₁ < β N₁ := by dsimp only [β]; linarith
    linarith
  have hexp_atBot : Tendsto
      (fun N₁ ↦ -2 * ((d : ℝ) - 1) * ε N₁ * Real.log (geomMeanSize N₁ (N₂ N₁)) +
        C_R * (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)))
      atTop atBot := by
    have hd1_pos : 0 < (d : ℝ) - 1 := by
      have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      linarith
    have hlog_atTop := tendsto_log_geomMeanSize_atTop hN₂_pos
    have hrpow_atTop : Tendsto
        (fun N₁ ↦ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)))
        atTop atTop := by
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact (tendsto_rpow_atTop (div_pos (by linarith) hd1_pos)).comp hlog_atTop
    have hfactor_atBot : Tendsto
        (fun N₁ ↦ -2 * ((d : ℝ) - 1) *
          (ε N₁ / (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (-(1 / ((d : ℝ) - 1)))) + C_R)
        atTop atBot :=
      tendsto_atBot_add_const_right atTop C_R
        (tendsto_const_mul_atBot_of_neg (by linarith) |>.mpr hε_gg)
    refine (Filter.Tendsto.atBot_mul_atTop₀ hfactor_atBot hrpow_atTop).congr' ?_
    filter_upwards [hlog_atTop.eventually_gt_atTop 0] with N₁ hL_pos
    have hrpow_combine :
        (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) /
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (-(1 / ((d : ℝ) - 1))) =
        Real.log (geomMeanSize N₁ (N₂ N₁)) := by
      rw [← Real.rpow_sub hL_pos]
      have hexp : ((d : ℝ) - 2) / ((d : ℝ) - 1) - -(1 / ((d : ℝ) - 1)) = 1 := by
        field_simp [hd1_pos.ne']; ring
      rw [hexp, Real.rpow_one]
    calc
      (-2 * ((d : ℝ) - 1) *
          (ε N₁ / (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (-(1 / ((d : ℝ) - 1)))) + C_R) *
          (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))
        = -2 * ((d : ℝ) - 1) * ε N₁ *
            ((Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) /
              (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (-(1 / ((d : ℝ) - 1)))) +
            C_R * (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
            ring
      _ = -2 * ((d : ℝ) - 1) * ε N₁ * Real.log (geomMeanSize N₁ (N₂ N₁)) +
            C_R * (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
            rw [hrpow_combine]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (Real.tendsto_exp_atBot.comp hexp_atBot)
  filter_upwards [hev_fm, hCR,
    (tendsto_log_geomMeanSize_atTop hN₂_pos).eventually_ge_atTop 1] with N₁ hfm hCR_N hL1
  change (pairMeasure d N₁ (N₂ N₁)).real {p | HasCommonInducedSubgraph p.1 p.2 (ℓ N₁)} ≤ _
  have hmarkov := pairMeasure_real_hasCommonInducedSubgraph_le_integral d N₁ (N₂ N₁) (ℓ N₁)
  rcases lt_or_ge (N₂ N₁) (ℓ N₁) with hlt | hge
  · rw [hzero_lt N₁ hlt] at hmarkov
    exact hmarkov.trans (Real.exp_pos _).le
  · rw [(hfm hge).2] at hmarkov
    refine hmarkov.trans (Real.exp_le_exp.mpr ?_)
    have hL0 : 0 ≤ Real.log (geomMeanSize N₁ (N₂ N₁)) := zero_le_one.trans hL1
    have hrpow0 : 0 ≤ (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) :=
      Real.rpow_nonneg hL0 _
    have hR_le : R N₁ ≤
        C_R * (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hrpow0] at hCR_N
      exact (le_abs_self _).trans hCR_N
    have hd1_0 : 0 ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      linarith
    have hmain_le : ((d : ℝ) - 1) * ((d : ℝ) - 2 * β N₁) * Real.log (geomMeanSize N₁ (N₂ N₁)) ≤
        -2 * ((d : ℝ) - 1) * ε N₁ * Real.log (geomMeanSize N₁ (N₂ N₁)) := by
      have h1 : ((d : ℝ) - 1) * ((d : ℝ) - 2 * β N₁) ≤ -2 * ((d : ℝ) - 1) * ε N₁ := by
        linarith [mul_le_mul_of_nonneg_left (hd_2β N₁) hd1_0]
      exact mul_le_mul_of_nonneg_right h1 hL0
    linarith

/-- **High-probability upper bound on `largestCommonInducedSize`**: under the hypotheses of
`tendsto_prob_hasCommonInducedSubgraph_upper_zero`, the largest common induced subhypergraph of
$\Gamma_1$ and $\Gamma_2$ has size at most $\lfloor x_{N_1} + \varepsilon_{N_1} \rfloor$ with
probability tending to $1$ as $N_1 \to \infty$. -/
theorem tendsto_prob_largestCommonInducedSize_le_floor_add {d : ℕ} (hd : 3 ≤ d) {N₂ : ℕ → ℕ}
    (hN₂_pos : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) (hN₂_le : ∀ N₁, 1 ≤ N₁ → N₂ N₁ ≤ N₁)
    {ε : ℕ → ℝ} (hε_bdd : IsBounded (Set.range ε))
    (hε_gg : Tendsto
      (fun N₁ ↦ ε N₁ / (Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (-(1 / ((d : ℝ) - 1))))
      atTop atTop) :
    Tendsto
      (fun N₁ ↦ (pairMeasure d N₁ (N₂ N₁)).real
        {p | (largestCommonInducedSize p.1 p.2 : ℤ) ≤ ⌊targetX d N₁ (N₂ N₁) + ε N₁⌋})
      atTop (𝓝 1) := by
  have hzero := tendsto_prob_hasCommonInducedSubgraph_upper_zero hd hN₂_pos hN₂_le hε_bdd hε_gg
  have hone : Tendsto
      (fun N₁ ↦ 1 - (pairMeasure d N₁ (N₂ N₁)).real
        {p | ∃ (I : Fin (⌊targetX d N₁ (N₂ N₁) + ε N₁⌋ + 1).toNat ↪ Fin N₁)
          (J : Fin (⌊targetX d N₁ (N₂ N₁) + ε N₁⌋ + 1).toNat ↪ Fin (N₂ N₁)),
          induceTuple p.1 I = induceTuple p.2 J})
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hzero
  refine hone.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_log_geomMeanSize_atTop hN₂_pos).eventually_ge_atTop 0,
    eventually_nonneg_of_div_rpow_tendsto_atTop hN₂_pos hε_gg] with N₁ hN1 hL0 hε0
  have htx := rpow_scaleConst_mul_log_add_eq_targetX d hN1 (hN₂_pos N₁ hN1)
  have hu0 : 0 ≤ (scaleConst d * Real.log (geomMeanSize N₁ (N₂ N₁))) ^ (1 / ((d : ℝ) - 1)) :=
    Real.rpow_nonneg (mul_nonneg (scaleConst_pos d).le hL0) _
  have hsum_nonneg : 0 ≤ targetX d N₁ (N₂ N₁) + ε N₁ := by
    rw [← htx]; have : 0 ≤ (d : ℝ) / 2 := by positivity
    linarith
  have hfl_nonneg : 0 ≤ ⌊targetX d N₁ (N₂ N₁) + ε N₁⌋ := Int.floor_nonneg.mpr hsum_nonneg
  let k : ℕ := (⌊targetX d N₁ (N₂ N₁) + ε N₁⌋ + 1).toNat
  have hk_int : (k : ℤ) = ⌊targetX d N₁ (N₂ N₁) + ε N₁⌋ + 1 := Int.toNat_of_nonneg (by omega)
  have hcompl :
      ({p : TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin (N₂ N₁)) |
        (largestCommonInducedSize p.1 p.2 : ℤ) ≤ ⌊targetX d N₁ (N₂ N₁) + ε N₁⌋}) =
      ({p | ∃ (I : Fin k ↪ Fin N₁) (J : Fin k ↪ Fin (N₂ N₁)),
        induceTuple p.1 I = induceTuple p.2 J})ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, ← hasCommonInducedSubgraph_iff,
      ← largestCommonInducedSize_lt_iff (by omega : 1 ≤ d)]
    omega
  rw [hcompl, probReal_compl_eq_one_sub (DiscreteMeasurableSpace.forall_measurableSet _)]

end Papers.arxiv_2405_04670
