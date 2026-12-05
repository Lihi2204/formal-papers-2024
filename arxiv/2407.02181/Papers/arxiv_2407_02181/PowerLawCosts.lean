module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Giordano, "A mathematical definition
   of complex adaptive system as interaction space", arXiv:2407.02181 (v1),
   https://arxiv.org/abs/2407.02181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02181.PowerLaw

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Rank-Dependent Cost Function Families for Power-Law Distributions

This module formalizes the four rank-dependent cost families (inverse-power rank-bit costs,
Mandelbrot's shifted logarithmic costs, Conrad–Mitzenmacher unshifted logarithmic costs, and
rank-only constant costs) together with a concrete non-uniform Zipf power-law witness on `Fin 4`
from Paolo Giordano, *A mathematical definition of complex adaptive system as interaction space*
(`arXiv:2407.02181v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_02181.rankLinearCost`,
  `Papers.arxiv_2407_02181.coordPartialDeriv_rankLinearCost`: state-linear expected cost for
  rank-only component costs and its exact coordinate partial derivative.
- `Papers.arxiv_2407_02181.inversePowerRankCost`,
  `Papers.arxiv_2407_02181.inversePowerRankCost_eq_sum_div_rpow`,
  `Papers.arxiv_2407_02181.coordPartialDeriv_inversePowerRankCost`,
  `Papers.arxiv_2407_02181.coordPartialDeriv_zero_inversePowerRankCost`: inverse-power rank-bit
  expected cost and its partial derivatives.
- `Papers.arxiv_2407_02181.mandelbrot_add_le_rpow_logb`,
  `Papers.arxiv_2407_02181.mandelbrot_logb_add_le_logb_two`,
  `Papers.arxiv_2407_02181.mandelbrot_shifted_cost_bound`,
  `Papers.arxiv_2407_02181.mandelbrotShiftedCost`,
  `Papers.arxiv_2407_02181.coordPartialDeriv_mandelbrotShiftedCost_le`: Mandelbrot's shifted
  logarithmic cost bounds and equality-case linear functional.
- `Papers.arxiv_2407_02181.conradMitzenmacher_cost_bound`,
  `Papers.arxiv_2407_02181.constant_rank_cost_bound`: Conrad–Mitzenmacher unshifted logarithmic
  and constant rank-only cost bounds on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2407_02181.exists_intended_powerLaw_witness`: non-uniform Zipf power-law witness
  on `Fin 4` jointly satisfying all hypotheses of `powerLaw_of_nonneg_first_partial`.

## Source correspondence

- `IS_cas.tex` (`arXiv:2407.02181v1`), Subsection 6.1: `rankLinearCost`,
  `coordPartialDeriv_rankLinearCost`, `inversePowerRankCost`,
  `inversePowerRankCost_eq_sum_div_rpow`, `coordPartialDeriv_inversePowerRankCost`,
  `coordPartialDeriv_zero_inversePowerRankCost`, `mandelbrot_add_le_rpow_logb`,
  `mandelbrot_logb_add_le_logb_two`, `mandelbrot_shifted_cost_bound`, `mandelbrotShiftedCost`,
  `coordPartialDeriv_mandelbrotShiftedCost_le`, `conradMitzenmacher_cost_bound`,
  `constant_rank_cost_bound`.
- `IS_cas.tex` (`arXiv:2407.02181v1`), Section 6 (Theorem 3):
  `exists_intended_powerLaw_witness`.
-/

public section

namespace Papers.arxiv_2407_02181

open InformationTheory ProbabilityTheory

private lemma coord_hasFDerivAt {n : ℕ} (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) (EuclideanSpace.proj (𝕜 := ℝ) j) y :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt

private lemma coord_continuous {n : ℕ} (j : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

private lemma coord_contDiff_one {n : ℕ} (j : Fin n) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

private lemma stateDiversification_pos_of_pos {d : ℕ} (hd : 2 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx_pos : ∀ j : Fin d, 0 < x j)
    (hx_sum : ∑ j : Fin d, x j = 1) :
    0 < stateDiversification (fun j z ↦ z j) x := by
  rw [stateDiversification_eq_finiteShannonEntropy_div_log_two]
  refine div_pos ?_ (Real.log_pos one_lt_two)
  rw [finiteShannonEntropy_eq_sum_negMulLog]
  let j0 : Fin d := ⟨0, by omega⟩
  let j1 : Fin d := ⟨1, by omega⟩
  have h01 : j0 ≠ j1 := by simp [j0, j1]
  have hprob : IsProbDist (fun j : Fin d ↦ x j) := ⟨fun j ↦ (hx_pos j).le, hx_sum⟩
  have hx0_lt : x j0 < 1 := by
    have hpair : x j0 + x j1 ≤ ∑ j : Fin d, x j := by
      simpa [Finset.sum_pair h01] using Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ {j0, j1}) fun j _ _ ↦ (hx_pos j).le
    linarith [hx_pos j1]
  have h0_pos : 0 < Real.negMulLog (x j0) := by
    rw [Real.negMulLog]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hx_pos j0)) (Real.log_neg (hx_pos j0) hx0_lt)
  exact Finset.sum_pos' (fun j _ ↦ Real.negMulLog_nonneg (hx_pos j).le (hprob.le_one j))
    ⟨j0, Finset.mem_univ j0, h0_pos⟩

/-! ### State-linear rank cost functionals -/

/-- Expected cost `E_P(x) = \sum_{k=0}^{n-1} \gamma_k x_k` when each rank cost `\gamma_k` is
independent of the state vector `x`. -/
noncomputable def rankLinearCost {n : ℕ} (γ : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin n, γ k * x k

lemma rankLinearCost_def {n : ℕ} (γ : Fin n → ℝ) :
    rankLinearCost γ = fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ k : Fin n, γ k * x k := by rfl

@[simp]
lemma rankLinearCost_apply {n : ℕ} (γ : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rankLinearCost γ x = ∑ k : Fin n, γ k * x k := by rfl

/-- When each component cost `\gamma_k` does not depend on `y_k`, the `k`-th coordinate partial
derivative of `rankLinearCost γ` equals `\gamma_k`. -/
theorem coordPartialDeriv_rankLinearCost {n : ℕ} (γ : Fin n → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    coordPartialDeriv k (rankLinearCost γ) y = γ k := by
  have hf : HasFDerivAt (rankLinearCost γ)
      (∑ j : Fin n, γ j • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    rw [rankLinearCost_def]
    exact HasFDerivAt.fun_sum fun j _ ↦ (coord_hasFDerivAt j y).const_mul (γ j)
  rw [coordPartialDeriv_apply, hf.fderiv]
  have hproj : ∀ j : Fin n,
      (EuclideanSpace.proj (𝕜 := ℝ) j) (EuclideanSpace.single k (1 : ℝ)) =
        if j = k then 1 else 0 := fun j ↦ by simp
  simp [hproj]

/-! ### Family (i): Inverse-power rank-bit cost -/

/-- Inverse-power rank-bit expected cost `E_P(x) = \sum_{k=0}^{n-1} a x_k^{1 - s} \log_2(k + 1)`. -/
noncomputable def inversePowerRankCost {n : ℕ} (a s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin n, a * (x k) ^ (1 - s) * Real.logb 2 (k.1 + 1)

lemma inversePowerRankCost_def {n : ℕ} (a s : ℝ) :
    inversePowerRankCost (n := n) a s =
      fun x ↦ ∑ k : Fin n, a * (x k) ^ (1 - s) * Real.logb 2 (k.1 + 1) := by rfl

@[simp]
lemma inversePowerRankCost_apply {n : ℕ} (a s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    inversePowerRankCost a s x = ∑ k : Fin n, a * (x k) ^ (1 - s) * Real.logb 2 (k.1 + 1) := by
  rfl

/-- Probability-weighted average representation `\sum_k c_k(x) x_k` of `inversePowerRankCost`. -/
theorem inversePowerRankCost_eq_sum_div_rpow {n : ℕ} (a s : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ k : Fin n, 0 < x k) :
    inversePowerRankCost a s x =
      ∑ k : Fin n, ((a / (x k) ^ s) * Real.logb 2 (k.1 + 1)) * x k := by
  rw [inversePowerRankCost_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.rpow_sub (hx k), Real.rpow_one]; ring

/-- Partial derivative `\partial_{x_k} E_P(y) = (a / y_k^s) (1 - s) \log_2(k + 1)` of
`inversePowerRankCost` at a strictly positive vector `y`. -/
theorem coordPartialDeriv_inversePowerRankCost {n : ℕ} (a s : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ∀ j : Fin n, 0 < y j) (k : Fin n) :
    coordPartialDeriv k (inversePowerRankCost a s) y =
      (a / (y k) ^ s) * (1 - s) * Real.logb 2 (k.1 + 1) := by
  have hf : HasFDerivAt (inversePowerRankCost a s)
      (∑ j : Fin n, Real.logb 2 (j.1 + 1) • a • ((1 - s) * (y j) ^ (1 - s - 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    rw [inversePowerRankCost_def]
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    exact (((Real.hasDerivAt_rpow_const (Or.inl (hy j).ne')).comp_hasFDerivAt y
      (coord_hasFDerivAt j y)).const_mul a).mul_const (Real.logb 2 (j.1 + 1))
  rw [coordPartialDeriv_apply, hf.fderiv]
  have hproj : ∀ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j) (EuclideanSpace.single k (1 : ℝ)) =
      if j = k then 1 else 0 := fun j ↦ by simp
  simp only [sum_apply, smul_apply, smul_eq_mul, hproj,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [show 1 - s - 1 = -s by ring, Real.rpow_neg (hy k).le]; ring

/-- The first coordinate partial derivative (`k = 0`) of `inversePowerRankCost` vanishes. -/
theorem coordPartialDeriv_zero_inversePowerRankCost {n : ℕ} [NeZero n] (a s : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ∀ j : Fin n, 0 < y j) :
    coordPartialDeriv 0 (inversePowerRankCost a s) y = 0 := by
  rw [coordPartialDeriv_inversePowerRankCost a s hy 0]; simp

/-! ### Family (ii): Mandelbrot's shifted logarithmic cost -/

/-- Mandelbrot's power inequality `k + k_0 ≤ k^{\log_2 b}` for `k ≥ 2`, `b > 2`, `k_0 ≤ b - 2`. -/
theorem mandelbrot_add_le_rpow_logb {k : ℕ} (hk : 2 ≤ k) {b k₀ : ℝ} (hb : 2 < b)
    (hk₀ : k₀ ≤ b - 2) : (k : ℝ) + k₀ ≤ (k : ℝ) ^ Real.logb 2 b := by
  let p : ℝ := Real.logb 2 b
  have hp : 1 < p :=
    Real.logb_self_eq_one one_lt_two ▸ Real.logb_lt_logb one_lt_two zero_lt_two hb
  have h2p : (2 : ℝ) ^ p = b := Real.rpow_logb zero_lt_two (by norm_num) (by linarith)
  let f : ℝ → ℝ := fun u ↦ u ^ p - u
  have hf_mono : MonotoneOn f (Set.Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      ((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦
        Or.inr (zero_le_one.trans hp.le)).sub continuousOn_id) ?_ ?_
    · rw [interior_Ici]
      exact fun u hu ↦ ((Real.hasDerivAt_rpow_const
        (Or.inl (zero_lt_one.trans hu).ne')).differentiableAt.sub
          differentiableAt_id).differentiableWithinAt
    · rw [interior_Ici]
      intro u hu
      have hd : HasDerivAt f (p * u ^ (p - 1) - 1) u :=
        (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans hu).ne')).sub (hasDerivAt_id u)
      rw [hd.deriv]; nlinarith [Real.one_le_rpow hu.le (by linarith : 0 ≤ p - 1)]
  have hle2 := hf_mono (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 2))
    (Set.mem_Ici.mpr (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk] : (1 : ℝ) ≤ k))
    (by exact_mod_cast hk)
  simp only [f, h2p] at hle2; linarith

/-- Logarithmic form `\log_b(k + k_0) ≤ \log_2 k` of Mandelbrot's shifted-rank inequality. -/
theorem mandelbrot_logb_add_le_logb_two {k : ℕ} (hk : 2 ≤ k) {b k₀ : ℝ} (hb : 2 < b)
    (hk₀ : k₀ ≤ b - 2) (hpos : 0 < (k : ℝ) + k₀) :
    Real.logb b ((k : ℝ) + k₀) ≤ Real.logb 2 k := by
  have hb1 : 1 < b := by linarith
  calc Real.logb b ((k : ℝ) + k₀)
      ≤ Real.logb b ((k : ℝ) ^ Real.logb 2 b) :=
        Real.logb_le_logb_of_le hb1 hpos (mandelbrot_add_le_rpow_logb hk hb hk₀)
    _ = Real.logb 2 k := by
        have hlogb_ne : Real.log b ≠ 0 := (Real.log_pos hb1).ne'
        rw [Real.logb, Real.log_rpow (by positivity : (0 : ℝ) < k), Real.logb, Real.logb]
        field_simp [hlogb_ne]

/-- Mandelbrot's shifted logarithmic cost bound on `EuclideanSpace ℝ (Fin n)` at ranks `k.1 ≥ 1`,
yielding positive constant rate `a + j_0`. -/
theorem mandelbrot_shifted_cost_bound {n : ℕ} {E_P : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {k : Fin n} (hk : 1 ≤ k.1) {a j₀ b k₀ : ℝ}
    (ha : 0 < a) (hj₀ : 0 < j₀) (hb : 2 < b) (hk₀ : k₀ ≤ b - 2)
    (hpos : 0 < (k.1 + 1 : ℝ) + k₀)
    (hdE : coordPartialDeriv k E_P y ≤ c k y)
    (hc : c k y ≤ a * Real.logb b ((k.1 + 1 : ℝ) + k₀) + j₀) :
    0 < a + j₀ ∧ coordPartialDeriv k E_P y ≤ (a + j₀) * Real.logb 2 (k.1 + 1) := by
  have hk2 : 2 ≤ k.1 + 1 := Nat.succ_le_succ hk
  have hcast : ((k.1 + 1 : ℕ) : ℝ) = (k.1 + 1 : ℝ) := by push_cast; rfl
  have hlog2_ge_one : 1 ≤ Real.logb 2 (k.1 + 1) :=
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 (k.1 + 1) :=
        Real.logb_le_logb_of_le one_lt_two zero_lt_two (hcast ▸ by exact_mod_cast hk2)
  have hlogb : Real.logb b ((k.1 + 1 : ℝ) + k₀) ≤ Real.logb 2 (k.1 + 1) := by
    simpa [hcast] using mandelbrot_logb_add_le_logb_two hk2 hb hk₀ (by simpa [hcast] using hpos)
  refine ⟨add_pos ha hj₀, hdE.trans (hc.trans ?_)⟩
  calc a * Real.logb b ((k.1 + 1 : ℝ) + k₀) + j₀
      ≤ a * Real.logb 2 (k.1 + 1) + j₀ * Real.logb 2 (k.1 + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hlogb ha.le)
          (le_mul_of_one_le_right hj₀.le hlog2_ge_one)
    _ = (a + j₀) * Real.logb 2 (k.1 + 1) := by ring

/-- Mandelbrot's shifted logarithmic expected cost
`E_P(x) = \sum_{k=0}^{n-1} (a \log_b((k + 1) + k_0) + j_0) x_k`. -/
noncomputable def mandelbrotShiftedCost {n : ℕ} (a b k₀ j₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  rankLinearCost (fun k ↦ a * Real.logb b ((k.1 + 1 : ℝ) + k₀) + j₀) x

lemma mandelbrotShiftedCost_def {n : ℕ} (a b k₀ j₀ : ℝ) :
    mandelbrotShiftedCost (n := n) a b k₀ j₀ =
      rankLinearCost (fun k ↦ a * Real.logb b ((k.1 + 1 : ℝ) + k₀) + j₀) := by rfl

@[simp]
lemma mandelbrotShiftedCost_apply {n : ℕ} (a b k₀ j₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mandelbrotShiftedCost a b k₀ j₀ x =
      ∑ k : Fin n, (a * Real.logb b ((k.1 + 1 : ℝ) + k₀) + j₀) * x k := by rfl

/-- Coordinate partial derivative bound for `mandelbrotShiftedCost` at ranks `k.1 ≥ 1`. -/
theorem coordPartialDeriv_mandelbrotShiftedCost_le {n : ℕ} {a b k₀ j₀ : ℝ}
    (y : EuclideanSpace ℝ (Fin n)) {k : Fin n} (hk : 1 ≤ k.1)
    (ha : 0 < a) (hj₀ : 0 < j₀) (hb : 2 < b) (hk₀ : k₀ ≤ b - 2)
    (hpos : 0 < (k.1 + 1 : ℝ) + k₀) :
    coordPartialDeriv k (mandelbrotShiftedCost a b k₀ j₀) y ≤
      (a + j₀) * Real.logb 2 (k.1 + 1) := by
  have hdE : coordPartialDeriv k (mandelbrotShiftedCost a b k₀ j₀) y =
      a * Real.logb b ((k.1 + 1 : ℝ) + k₀) + j₀ := by
    rw [mandelbrotShiftedCost_def, coordPartialDeriv_rankLinearCost]
  exact (mandelbrot_shifted_cost_bound
    (c := fun j _ ↦ a * Real.logb b ((j.1 + 1 : ℝ) + k₀) + j₀)
    hk ha hj₀ hb hk₀ hpos hdE.le le_rfl).2

/-! ### Family (iii): Conrad–Mitzenmacher unshifted logarithmic cost -/

/-- Conrad–Mitzenmacher unshifted logarithmic cost bound on `EuclideanSpace ℝ (Fin n)` at ranks
`k.1 ≥ 1`, yielding positive constant rate `a \log_b 2 + j_0`. -/
theorem conradMitzenmacher_cost_bound {n : ℕ} {E_P : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {k : Fin n} (hk : 1 ≤ k.1) {a j₀ b : ℝ} (ha : 0 < a) (hj₀ : 0 < j₀) (hb : 1 < b)
    (hdE : coordPartialDeriv k E_P y ≤ c k y)
    (hc : c k y ≤ j₀ + a * Real.logb b (k.1 + 1)) :
    0 < a * Real.logb b 2 + j₀ ∧
      coordPartialDeriv k E_P y ≤ (a * Real.logb b 2 + j₀) * Real.logb 2 (k.1 + 1) := by
  have hge2 : (2 : ℝ) ≤ (k.1 + 1 : ℝ) := by
    simpa [Nat.cast_add_one] using (show (2 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) by
      exact_mod_cast Nat.succ_le_succ hk)
  have hlog2_ge_one : 1 ≤ Real.logb 2 (k.1 + 1) :=
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 (k.1 + 1) := Real.logb_le_logb_of_le one_lt_two zero_lt_two hge2
  have hchange : Real.logb b (k.1 + 1) = Real.logb b 2 * Real.logb 2 (k.1 + 1) := by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [Real.logb, Real.logb, Real.logb]; field_simp [hlog2_ne]
  refine ⟨add_pos (mul_pos ha (Real.logb_pos hb one_lt_two)) hj₀, hdE.trans (hc.trans ?_)⟩
  calc j₀ + a * Real.logb b (k.1 + 1)
      = j₀ + a * (Real.logb b 2 * Real.logb 2 (k.1 + 1)) := by rw [hchange]
    _ ≤ j₀ * Real.logb 2 (k.1 + 1) + a * (Real.logb b 2 * Real.logb 2 (k.1 + 1)) :=
        add_le_add (le_mul_of_one_le_right hj₀.le hlog2_ge_one) le_rfl
    _ = (a * Real.logb b 2 + j₀) * Real.logb 2 (k.1 + 1) := by ring

/-! ### Family (iv): Rank-only constant cost -/

/-- Constant rank-only cost bound on `EuclideanSpace ℝ (Fin n)` at ranks `k.1 ≥ 1`: for
`0 < γ k` and `γ k / \log_2(k + 1) ≤ α k y`, the linear expected cost `rankLinearCost γ` satisfies
`\partial_{x_k} E_P(y) = γ k`, `0 < α k y`, and `\partial_{x_k} E_P(y) ≤ α k y \log_2(k + 1)`. -/
theorem constant_rank_cost_bound {n : ℕ} {γ : Fin n → ℝ}
    {α : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {k : Fin n} (hk : 1 ≤ k.1) (hγ : 0 < γ k)
    (hα : γ k / Real.logb 2 (k.1 + 1) ≤ α k y) :
    coordPartialDeriv k (rankLinearCost γ) y = γ k ∧
      0 < α k y ∧
      coordPartialDeriv k (rankLinearCost γ) y ≤ α k y * Real.logb 2 (k.1 + 1) := by
  have hge2 : (2 : ℝ) ≤ (k.1 + 1 : ℝ) := by
    simpa [Nat.cast_add_one] using (show (2 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) by
      exact_mod_cast Nat.succ_le_succ hk)
  have hlog_pos : 0 < Real.logb 2 (k.1 + 1) :=
    Real.logb_pos one_lt_two (lt_of_lt_of_le one_lt_two hge2)
  have hd : coordPartialDeriv k (rankLinearCost γ) y = γ k :=
    coordPartialDeriv_rankLinearCost γ y k
  exact ⟨hd, (div_pos hγ hlog_pos).trans_le hα, hd.trans_le ((div_le_iff₀ hlog_pos).mp hα)⟩

/-! ### Non-uniform intended-domain power-law witness -/

/-- Non-uniform Zipf power-law witness on `Fin 4` with exponent `1 / 2`: all hypotheses of
`powerLaw_of_nonneg_first_partial` and `powerLaw_of_simplex_min` hold simultaneously together with
`Real.exp 1 ≤ 1 / q 0 y` and strict rank decay `q 3 y < q 0 y`. -/
theorem exists_intended_powerLaw_witness :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 4))) (y : EuclideanSpace ℝ (Fin 4))
      (q : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ) (E_P : EuclideanSpace ℝ (Fin 4) → ℝ)
      (α : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ),
      let S_P := {x ∈ U | ∑ j : Fin 4, x j = 1}
      IsOpen U ∧ y ∈ S_P ∧ (∀ x ∈ S_P, IsProbDist (fun j : Fin 4 ↦ q j x)) ∧
      (∀ x ∈ S_P, ∀ j : Fin 4, q j x = x j) ∧ ContDiffOn ℝ 1 E_P U ∧
      (∀ x ∈ S_P, 0 < E_P x) ∧ 0 < E_P y / stateDiversification q y ∧
      (∀ x ∈ S_P, E_P y / stateDiversification q y ≤ E_P x / stateDiversification q x) ∧
      0 ≤ coordPartialDeriv 0 E_P y ∧
      (∀ k : Fin 4, 1 ≤ k.1 → coordPartialDeriv k E_P y ≤ α k y * Real.logb 2 (k.1 + 1)) ∧
      Real.exp 1 ≤ 1 / q 0 y ∧ 1 / q 0 y ≤ powerLawNorm q E_P α y ∧ q 3 y < q 0 y := by
  let w : Fin 4 → ℝ := fun k ↦ ((k.1 + 1 : ℝ)) ^ (-(1 / 2 : ℝ))
  let Z : ℝ := ∑ k : Fin 4, w k
  have hw_pos : ∀ k : Fin 4, 0 < w k := fun k ↦ Real.rpow_pos_of_pos (by positivity) _
  have hw3 : w 3 = 1 / 2 := by
    have hval : (((3 : Fin 4).1 : ℝ) + 1) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    simp only [w, hval, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hZ_gt : 277 / 100 < Z := by
    have h0 : w 0 = 1 := by simp [w]
    have h1 : 7 / 10 < w 1 := by
      have hlt := Real.rpow_lt_rpow (by positivity)
        (by norm_num : (7 / 10 : ℝ) ^ (2 : ℝ) < (2 : ℝ) ^ (-1 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hlt
      have hval : (((1 : Fin 4).1 : ℝ) + 1) = 2 := by norm_num
      simp only [w, hval]; norm_num at hlt ⊢; exact hlt
    have h2 : 57 / 100 < w 2 := by
      have hlt := Real.rpow_lt_rpow (by positivity)
        (by norm_num : (57 / 100 : ℝ) ^ (2 : ℝ) < (3 : ℝ) ^ (-1 : ℝ))
        (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hlt
      have hval : (((2 : Fin 4).1 : ℝ) + 1) = 3 := by norm_num
      simp only [w, hval]; norm_num at hlt ⊢; exact hlt
    simp only [Z, Fin.sum_univ_four]; linarith
  have hZ_pos : 0 < Z := by linarith
  let U : Set (EuclideanSpace ℝ (Fin 4)) := {x | ∀ j : Fin 4, 0 < x j}
  let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun k : Fin 4 ↦ w k / Z)
  let q : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ := fun j x ↦ x j
  let E_P : EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun x ↦ Real.logb 2 Z + ∑ k : Fin 4, x k * ((1 / 2 : ℝ) * Real.logb 2 (k.1 + 1))
  let α : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ := fun _ _ ↦ 1 / 2
  have hU : IsOpen U := by
    have hU_eq : U = ⋂ j : Fin 4, {x : EuclideanSpace ℝ (Fin 4) | 0 < x j} := by ext x; simp [U]
    exact hU_eq ▸ isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (coord_continuous j)
  have hy_pos : ∀ k : Fin 4, 0 < y k := fun k ↦ div_pos (hw_pos k) hZ_pos
  have hy_sum : ∑ k : Fin 4, y k = 1 := by
    change (∑ k : Fin 4, w k / Z) = 1; rw [← Finset.sum_div]; exact div_self hZ_pos.ne'
  have hy : y ∈ {x ∈ U | ∑ j : Fin 4, x j = 1} := ⟨hy_pos, hy_sum⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hE_pos : ∀ x ∈ {x ∈ U | ∑ j : Fin 4, x j = 1}, 0 < E_P x := fun x hx ↦
    add_pos_of_pos_of_nonneg (Real.logb_pos one_lt_two (by linarith))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hx.1 k).le
        (mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two (by linarith [Nat.zero_le k.1]))))
  have hD_le_E : ∀ x ∈ {x ∈ U | ∑ j : Fin 4, x j = 1}, stateDiversification q x ≤ E_P x := by
    intro x hx
    have hkl := discreteKLDiv_nonneg (fun k ↦ (hx.1 k).le) (fun k ↦ (hy_pos k).le)
      hx.2 hy_sum (fun k hk ↦ absurd hk (hy_pos k).ne')
    rw [discreteKLDiv_eq_sum] at hkl
    have hterm : ∀ k : Fin 4, x k * Real.log (x k / y k) =
        x k * Real.log (x k) + x k * (Real.log Z + (1 / 2 : ℝ) * Real.log (k.1 + 1)) := fun k ↦ by
      have hyk : Real.log (y k) = -(1 / 2 : ℝ) * Real.log (k.1 + 1) - Real.log Z := by
        change Real.log (w k / Z) = _
        rw [Real.log_div (hw_pos k).ne' hZ_pos.ne', Real.log_rpow (by positivity)]
      rw [Real.log_div (hx.1 k).ne' (hy_pos k).ne', hyk]; ring
    simp_rw [hterm, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hx.2, one_mul] at hkl
    rw [stateDiversification_eq_finiteShannonEntropy_div_log_two, finiteShannonEntropy_def,
      div_le_iff₀ hlog2]
    have hE_mul : E_P x * Real.log 2 =
        Real.log Z + ∑ k : Fin 4, x k * ((1 / 2 : ℝ) * Real.log (k.1 + 1)) := by
      simp only [E_P, Real.logb, add_mul, Finset.sum_mul]
      exact congrArg₂ (· + ·) (div_mul_cancel₀ _ hlog2.ne')
        (Finset.sum_congr rfl fun k _ ↦ by field_simp [hlog2.ne'])
    linarith
  have hDy_eq : stateDiversification q y = E_P y := by
    rw [stateDiversification_apply, ← Finset.sum_neg_distrib]; dsimp only [q, E_P]
    have hterm : ∀ k : Fin 4, -(y k * Real.logb 2 (y k)) =
        y k * Real.logb 2 Z + y k * ((1 / 2 : ℝ) * Real.logb 2 (k.1 + 1)) := fun k ↦ by
      have hyk : Real.logb 2 (y k) = -(1 / 2 : ℝ) * Real.logb 2 (k.1 + 1) - Real.logb 2 Z := by
        change Real.log (w k / Z) / Real.log 2 = _; simp only [w, Real.logb]
        rw [Real.log_div (hw_pos k).ne' hZ_pos.ne', Real.log_rpow (by positivity)]; ring
      rw [hyk]; ring
    simp_rw [hterm, Finset.sum_add_distrib]; rw [← Finset.sum_mul, hy_sum, one_mul]
  have hderiv : ∀ k : Fin 4, coordPartialDeriv k E_P y = (1 / 2 : ℝ) * Real.logb 2 (k.1 + 1) := by
    intro k
    have hf : HasFDerivAt E_P (0 + ∑ j : Fin 4, ((1 / 2 : ℝ) * Real.logb 2 (j.1 + 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) j) y :=
      (hasFDerivAt_const _ y).fun_add (HasFDerivAt.fun_sum fun j _ ↦
        (coord_hasFDerivAt j y).mul_const ((1 / 2 : ℝ) * Real.logb 2 (j.1 + 1)))
    rw [coordPartialDeriv_apply, hf.fderiv]
    have hproj : ∀ j : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) j) (EuclideanSpace.single k (1 : ℝ)) =
        if j = k then 1 else 0 := fun j ↦ by simp
    simp [hproj]
  have hEy_pos : 0 < E_P y := hE_pos y hy
  have hratio_y : E_P y / stateDiversification q y = 1 := by rw [hDy_eq]; exact div_self hEy_pos.ne'
  have hinv_q0 : 1 / q 0 y = Z := by change 1 / (w 0 / Z) = Z; simp [w]
  have hnorm_eq : powerLawNorm q E_P α y = Z := by
    rw [powerLawNorm_apply, hDy_eq, div_self hEy_pos.ne']
    exact Finset.sum_congr rfl fun k _ ↦ by simp [α, w]
  refine ⟨U, y, q, E_P, α, hU, hy, fun x hx ↦ ⟨fun j ↦ (hx.1 j).le, hx.2⟩, fun _ _ _ ↦ rfl,
    (contDiff_const.add (ContDiff.sum fun j _ ↦
      (coord_contDiff_one j).mul contDiff_const)).contDiffOn,
    hE_pos, by rw [hratio_y]; exact zero_lt_one,
    fun x hx ↦ by
      rw [hratio_y, one_le_div (stateDiversification_pos_of_pos (by decide) hx.1 hx.2)]
      exact hD_le_E x hx,
    by rw [hderiv 0]; simp, fun k _ ↦ by rw [hderiv k],
    by rw [hinv_q0]; linarith [Real.exp_one_lt_d9],
    le_of_eq (hinv_q0.trans hnorm_eq.symm), ?_⟩
  change w 3 / Z < w 0 / Z
  have hw0 : w 0 = 1 := by simp [w]
  rw [hw3, hw0]; exact div_lt_div_of_pos_right (by norm_num) hZ_pos

end Papers.arxiv_2407_02181
