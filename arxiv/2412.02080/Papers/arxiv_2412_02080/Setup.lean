module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Gao, "Lower bounds for negative
   moments of Dirichlet $L$-functions to a fixed modulus", arXiv:2412.02080,
   https://arxiv.org/abs/2412.02080v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.TruncExpBounds
public import PaperLib.NumberTheory.DirichletCharacter.PrimitiveCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities

/-!
# Setup and Lower Bounds Principle Reduction for Negative Moments of Dirichlet $L$-Functions

Formalizes the Setup and Lower Bounds Principle reduction of Peng Gao's preprint
`arXiv:2412.02080v1` (*Lower bounds for negative moments of Dirichlet $L$-functions to a fixed
modulus*) under standard Lean axioms:

1. The iterated even-integer sequence `ell q N j` ($\ell_1 = 2 \lceil N \log \log q \rceil$,
   $\ell_{j+1} = 2 \lceil N \log \ell_j \rceil$), the cutoff index `Rparam q N M`, existence of
   threshold $M_0(N)$ ensuring $\ell_{j+1}^2 < \ell_j$ whenever $\ell_j > 10^M$, and the
   geometric-ratio estimate $\sum_{j=1}^R 1 / \ell_j \le 2 / \ell_R$.
2. Prime intervals `primeSet q N j` ($P_1$ odd primes $\le q^{1/\ell_1^2}$, and $P_j$ primes in
   $(q^{1/\ell_{j-1}^2}, q^{1/\ell_j^2}]$ for $2 \le j \le R$), pairwise disjointness on
   $[1, R]$, and union identity
   $\bigcup_{j=1}^R P_j = \{p \text{ prime} : 2 < p \le q^{1/\ell_R^2}\}$.
3. Prime Dirichlet polynomials `polyP` ($\mathcal{P}_j(\chi)$), barrier terms `polyQ`
   ($\mathcal{Q}_j(\chi, k)$), and truncated exponential products `curlyN_j`, `curlyN`,
   `curlyM_j`, `curlyM`, together with positivity $\mathcal{M}(\chi, \alpha) > 0$ and the
   product lower bound $\mathcal{M}(\chi, \alpha)\,\mathcal{M}(\chi, -\alpha) \ge 1$.
4. The Heap–Soundararajan three-factor Hölder decomposition (`\eqref{firstdecomp}`,
   `\eqref{basiclowerbound}`), its specialization at $c = -k / (1 - k)$
   (`\eqref{basiclowerbound1}`), and the rearrangement deduction `thmlowerbound_of_props` from
   the three moment propositions.
5. Joint non-vacuity of all parameter and prime-interval hypotheses for arbitrarily large primes
   $q$.

## Main declarations

- `Papers.arxiv_2412_02080.ell`, `ell_zero`, `ell_one`, `ell_succ_succ`, `ell_succ_of_one_le`,
  `intCast_ell_one`, `intCast_ell_succ_of_one_le`, `even_ell`, `exists_M_large_for_N`, `Rparam`,
  `Rparam_def`, `one_le_Rparam`, `pow_ten_lt_ell_of_mem_Icc`, `ell_succ_sq_lt_of_mem_Ico`,
  `sum_one_div_ell_le`, `sum_one_div_ell_Rparam_lt`.
- `Papers.arxiv_2412_02080.primeCutoff`, `primeSet`, `mem_primeSet_one`,
  `mem_primeSet_of_two_le`, `primeSet_pairwiseDisjoint`, `biUnion_primeSet_eq`.
- `Papers.arxiv_2412_02080.polyP`, `polyQ`, `norm_polyQ_of_le`, `curlyN_j`, `curlyN`,
  `curlyM_j`, `curlyM`, `re_curlyM_j_pos`, `re_curlyM_pos`, `one_le_re_curlyM_mul_neg`.
- `Papers.arxiv_2412_02080.cpow_neg_mul_mul_cpow`, `finset_sum_mul_three_le_holder`,
  `sum_primitive_norm_sq_curlyN_le_firstdecomp`, `sum_primitive_norm_sq_curlyN_le_holder`,
  `sum_primitive_norm_sq_curlyN_le_half_k`, `thmlowerbound_of_props`,
  `exists_thmlowerbound_of_props`, `exists_prime_params_valid`.

## Source correspondence

`LowerBoundsNMDirichletLfcnsmodq_020.tex` (`arXiv:2412.02080v1`,
`\label{sec 2'}` Setup):
- `\label{sec 2'}` ($\ell_j$ ceiling recurrence): `ell`, `intCast_ell_one`,
  `intCast_ell_succ_of_one_le`.
- `\eqref{sumoverell}`: `sum_one_div_ell_le`, `sum_one_div_ell_Rparam_lt`.
- `\eqref{defN}`, `\eqref{defM}`: `curlyN_j`, `curlyN`, `curlyM_j`, `curlyM`,
  `re_curlyM_j_pos`, `re_curlyM_pos`, `one_le_re_curlyM_mul_neg`.
- `\eqref{firstdecomp}`, `\eqref{ccond}`, `\eqref{basiclowerbound}`:
  `sum_primitive_norm_sq_curlyN_le_firstdecomp`, `sum_primitive_norm_sq_curlyN_le_holder`.
- `\eqref{basiclowerbound1}` and reduction from `\ref{Prop4}`, `\ref{Prop5}`, `\ref{Prop6}` to
  `\ref{thmlowerbound}`: `sum_primitive_norm_sq_curlyN_le_half_k`, `thmlowerbound_of_props`,
  `exists_thmlowerbound_of_props`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_02080

/-! ### Section 1: Parameter Sequence `ell`, Cutoff `Rparam`, and Geometric Sum Bound -/

/-- The iterated even-integer sequence `ell q N j` ($\ell_j$ for $j \ge 1$, extended by `0` at
`j = 0`), defined by $\ell_1 = 2 \lceil N \log \log q \rceil$ and
$\ell_{j+1} = 2 \lceil N \log \ell_j \rceil$ for $j \ge 1$. -/
noncomputable def ell (q N : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 2 * ⌈(N : ℝ) * Real.log (Real.log (q : ℝ))⌉₊
  | j + 2 => 2 * ⌈(N : ℝ) * Real.log ((ell q N (j + 1) : ℝ))⌉₊

/-- Unfolded value of `ell q N` at index `0`. -/
@[simp, grind =]
lemma ell_zero (q N : ℕ) : ell q N 0 = 0 := rfl

/-- Unfolded value of `ell q N` at index `1`. -/
@[simp, grind =]
lemma ell_one (q N : ℕ) :
    ell q N 1 = 2 * ⌈(N : ℝ) * Real.log (Real.log (q : ℝ))⌉₊ := rfl

/-- Recurrence of `ell q N` at index `j + 2`. -/
@[simp, grind =]
lemma ell_succ_succ (q N j : ℕ) :
    ell q N (j + 2) = 2 * ⌈(N : ℝ) * Real.log ((ell q N (j + 1) : ℝ))⌉₊ := rfl

/-- Recurrence of `ell q N` at `j + 1` for every `1 ≤ j`. -/
lemma ell_succ_of_one_le (q N : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ell q N (j + 1) = 2 * ⌈(N : ℝ) * Real.log ((ell q N j : ℝ))⌉₊ := by
  cases j with
  | zero => omega
  | succ k => rfl

/-- Every term `ell q N j` is an even natural number. -/
theorem even_ell (q N j : ℕ) : Even (ell q N j) := by
  cases j with
  | zero => exact ⟨0, rfl⟩
  | succ k =>
    cases k with
    | zero => exact even_two_mul _
    | succ m => exact even_two_mul _

/-- Writing `ell q N j` explicitly as `2 * (ell q N j / 2)`. -/
lemma two_mul_ell_div_two (q N j : ℕ) : 2 * (ell q N j / 2) = ell q N j :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_ell q N j))

/-- For `1 ≤ N` and `3 ≤ q`, the initial term satisfies `2 ≤ ell q N 1`. -/
lemma two_le_ell_one {q N : ℕ} (hN : 1 ≤ N) (hq : 3 ≤ q) : 2 ≤ ell q N 1 := by
  have he : Real.exp 1 < (q : ℝ) := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith [Real.exp_one_lt_d9]
  have hlogq : 1 < Real.log (q : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he
  have hpos : 0 < (N : ℝ) * Real.log (Real.log (q : ℝ)) :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos hlogq)
  have hceil : 1 ≤ ⌈(N : ℝ) * Real.log (Real.log (q : ℝ))⌉₊ := Nat.ceil_pos.mpr hpos
  rw [ell_one]
  omega

/-- For `1 ≤ N`, `3 ≤ q`, and every `1 ≤ j`, we have `2 ≤ ell q N j`. -/
lemma two_le_ell_of_one_le {q N j : ℕ} (hN : 1 ≤ N) (hq : 3 ≤ q) (hj : 1 ≤ j) :
    2 ≤ ell q N j := by
  induction j, hj using Nat.le_induction with
  | base => exact two_le_ell_one hN hq
  | succ k hk ih =>
    rw [ell_succ_of_one_le q N hk]
    have hlog : 0 < Real.log (ell q N k : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < ell q N k))
    have hceil : 1 ≤ ⌈(N : ℝ) * Real.log (ell q N k : ℝ)⌉₊ :=
      Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hN) hlog)
    omega

/-- Compatibility of `Nat.ceil` in `ell q N 1` with `Int.ceil` for `3 ≤ q`. -/
theorem intCast_ell_one {q N : ℕ} (hq : 3 ≤ q) :
    (ell q N 1 : ℤ) = 2 * ⌈(N : ℝ) * Real.log (Real.log (q : ℝ))⌉ := by
  have he : Real.exp 1 < (q : ℝ) := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith [Real.exp_one_lt_d9]
  have hlogq : 1 < Real.log (q : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he
  have hnn : 0 ≤ (N : ℝ) * Real.log (Real.log (q : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg hlogq.le)
  rw [ell_one, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_ceil_eq_ceil hnn]

/-- Compatibility of `Nat.ceil` in `ell q N (j + 1)` with `Int.ceil` for `1 ≤ N`, `3 ≤ q`, and
`1 ≤ j`. -/
theorem intCast_ell_succ_of_one_le {q N j : ℕ} (hN : 1 ≤ N) (hq : 3 ≤ q) (hj : 1 ≤ j) :
    (ell q N (j + 1) : ℤ) = 2 * ⌈(N : ℝ) * Real.log (ell q N j : ℝ)⌉ := by
  have h2 : 2 ≤ ell q N j := two_le_ell_of_one_le hN hq hj
  have hnn : 0 ≤ (N : ℝ) * Real.log (ell q N j : ℝ) :=
    mul_nonneg (Nat.cast_nonneg N)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ell q N j)))
  rw [ell_succ_of_one_le q N hj, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_ceil_eq_ceil hnn]

private lemma ell_eq_zero_of_prev_eq_zero (q N : ℕ) {j : ℕ} (hj : 1 ≤ j) (h0 : ell q N j = 0) :
    ell q N (j + 1) = 0 := by
  rw [ell_succ_of_one_le q N hj, h0]
  simp

/-- If `0 < ell q N R`, then `0 < ell q N j` for every `1 ≤ j ≤ R`. -/
lemma ell_pos_of_pos_top {q N R j : ℕ} (hj1 : 1 ≤ j) (hjR : j ≤ R) (hR : 0 < ell q N R) :
    0 < ell q N j := by
  by_contra h0
  have hj0 : ell q N j = 0 := Nat.eq_zero_of_not_pos h0
  have hzero : ∀ t : ℕ, j ≤ t → ell q N t = 0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hj0
    | succ m hm ih => exact ell_eq_zero_of_prev_eq_zero q N (hj1.trans hm) ih
  have := hzero R hjR
  omega

/-- If `0 < ell q N R`, then `2 ≤ ell q N j` for every `1 ≤ j ≤ R`. -/
lemma two_le_ell_of_pos_top {q N R j : ℕ} (hj1 : 1 ≤ j) (hjR : j ≤ R) (hR : 0 < ell q N R) :
    2 ≤ ell q N j := by
  have hpos := ell_pos_of_pos_top hj1 hjR hR
  obtain ⟨m, hm⟩ := even_ell q N j
  omega

/-- Monotonicity of the step map `j ↦ ell q N (j + 1)` on positive values. -/
lemma ell_step_mono (q N : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : ell q N a ≤ ell q N b)
    (ha_pos : 1 ≤ ell q N a) : ell q N (a + 1) ≤ ell q N (b + 1) := by
  have hb : 1 ≤ b := by
    by_contra hb0
    have h0 : b = 0 := by omega
    subst h0
    rw [ell_zero] at hab
    omega
  rw [ell_succ_of_one_le q N ha, ell_succ_of_one_le q N hb]
  refine Nat.mul_le_mul_left 2 (Nat.ceil_mono ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
  exact Real.log_le_log (by exact_mod_cast ha_pos) (by exact_mod_cast hab)

private lemma log_lt_four_mul_fourth_root {x : ℝ} (hx : 0 < x) :
    Real.log x < 4 * Real.sqrt (Real.sqrt x) := by
  set y : ℝ := Real.sqrt (Real.sqrt x)
  have hy : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have hy4 : y ^ 4 = x := by
    calc y ^ 4 = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
      _ = x := Real.sq_sqrt hx.le
  have hlog : Real.log x = 4 * Real.log y := by
    rw [← hy4, Real.log_pow]
    norm_num
  have h1 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy
  linarith

private lemma nat_le_ten_pow (k : ℕ) : k ≤ 10 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
    rw [pow_succ']
    nlinarith

/-- For every `N : ℕ`, there exists a threshold `M₀ ≥ 1` such that for all `M ≥ M₀` and all
`x ≥ 10 ^ M`, we have `(2 * (N * log x + 1)) ^ 2 < x`. -/
theorem exists_M_large_for_N (N : ℕ) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ∀ M : ℕ, M₀ ≤ M → ∀ x : ℝ, (10 ^ M : ℝ) ≤ x →
        (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x := by
  refine ⟨(8 * N + 2) ^ 4 + 1, by omega, fun M hM x hx ↦ ?_⟩
  have h10_pow : (8 * N + 2) ^ 4 ≤ 10 ^ M := by
    calc (8 * N + 2) ^ 4 ≤ M := by omega
      _ ≤ 10 ^ M := nat_le_ten_pow M
  have h10_real : ((8 * (N : ℝ) + 2) ^ 4) ≤ (10 ^ M : ℝ) := by exact_mod_cast h10_pow
  have hx_ge : (8 * (N : ℝ) + 2) ^ 4 ≤ x := h10_real.trans hx
  have h2a : (2 : ℝ) ≤ 8 * (N : ℝ) + 2 := by
    linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
  have h2b : (16 : ℝ) ≤ (8 * (N : ℝ) + 2) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (8 * (N : ℝ) + 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h2a 4
  have hx16 : (16 : ℝ) ≤ x := h2b.trans hx_ge
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  set y : ℝ := Real.sqrt (Real.sqrt x)
  have hy2 : 2 ≤ y :=
    Real.le_sqrt_of_sq_le (by linarith [Real.le_sqrt_of_sq_le (by linarith : (4 : ℝ) ^ 2 ≤ x)])
  have hlog : Real.log x < 4 * y := log_lt_four_mul_fourth_root hx0
  have hNlog : (N : ℝ) * Real.log x ≤ (N : ℝ) * (4 * y) :=
    mul_le_mul_of_nonneg_left hlog.le (Nat.cast_nonneg N)
  have hbound : 2 * ((N : ℝ) * Real.log x + 1) < (8 * (N : ℝ) + 2) * y := by linarith
  have hpos_lhs : 0 < 2 * ((N : ℝ) * Real.log x + 1) := by
    have : 0 ≤ (N : ℝ) * Real.log x := mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg hx1)
    linarith
  have hsq : (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < ((8 * (N : ℝ) + 2) * y) ^ 2 :=
    pow_lt_pow_left₀ hbound hpos_lhs.le (by norm_num)
  have hy_sq : y ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hsqrt_ge : (8 * (N : ℝ) + 2) ^ 2 ≤ Real.sqrt x := by
    refine Real.le_sqrt_of_sq_le ?_
    simpa [← pow_mul] using hx_ge
  calc (2 * ((N : ℝ) * Real.log x + 1)) ^ 2
      < (8 * (N : ℝ) + 2) ^ 2 * y ^ 2 := by simpa [mul_pow] using hsq
    _ = (8 * (N : ℝ) + 2) ^ 2 * Real.sqrt x := by rw [hy_sq]
    _ ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg x)
    _ = x := Real.mul_self_sqrt hx0.le

/-- When `(2 * (N * log x + 1)) ^ 2 < x` holds for all `x ≥ 10 ^ M` and `10 ^ M < ell q N j`
with `1 ≤ j`, we have `ell q N (j + 1) ^ 2 < ell q N j` and `ell q N (j + 1) < ell q N j`. -/
lemma ell_succ_sq_lt_of_bound {q N M j : ℕ} (hj : 1 ≤ j)
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (hgt : 10 ^ M < ell q N j) :
    ell q N (j + 1) ^ 2 < ell q N j ∧ ell q N (j + 1) < ell q N j := by
  have hx_ge : (10 ^ M : ℝ) ≤ (ell q N j : ℝ) := by exact_mod_cast hgt.le
  have h1_le : (1 : ℝ) ≤ (ell q N j : ℝ) := by
    have : (1 : ℝ) ≤ (10 ^ M : ℝ) := by exact_mod_cast Nat.one_le_pow M 10 (by norm_num)
    exact this.trans hx_ge
  have harg_nn : 0 ≤ (N : ℝ) * Real.log (ell q N j : ℝ) :=
    mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg h1_le)
  have hceil_lt : (⌈(N : ℝ) * Real.log (ell q N j : ℝ)⌉₊ : ℝ) <
      (N : ℝ) * Real.log (ell q N j : ℝ) + 1 := Nat.ceil_lt_add_one harg_nn
  have hnext_lt : (ell q N (j + 1) : ℝ) < 2 * ((N : ℝ) * Real.log (ell q N j : ℝ) + 1) := by
    rw [ell_succ_of_one_le q N hj]
    push_cast
    linarith
  have hsq_real : ((ell q N (j + 1) : ℝ)) ^ 2 < (ell q N j : ℝ) :=
    (pow_lt_pow_left₀ hnext_lt (Nat.cast_nonneg _) (by norm_num)).trans
      (hM_bound (ell q N j : ℝ) hx_ge)
  have hsq_nat : ell q N (j + 1) ^ 2 < ell q N j := by exact_mod_cast hsq_real
  have hlt_nat : ell q N (j + 1) < ell q N j :=
    lt_of_le_of_lt (Nat.le_self_pow (by norm_num) _) hsq_nat
  exact ⟨hsq_nat, hlt_nat⟩

/-- The cutoff index `Rparam q N M`, defined as the largest natural number `j ≥ 1` satisfying
`10 ^ M < ell q N j`, and `0` if `ell q N 1 ≤ 10 ^ M`. -/
noncomputable def Rparam (q N M : ℕ) : ℕ :=
  if 10 ^ M < ell q N 1 then sSup {j : ℕ | 1 ≤ j ∧ 10 ^ M < ell q N j} else 0

/-- Defining equation for `Rparam`. -/
lemma Rparam_def (q N M : ℕ) :
    Rparam q N M =
      if 10 ^ M < ell q N 1 then sSup {j : ℕ | 1 ≤ j ∧ 10 ^ M < ell q N j} else 0 := rfl

/-- When `ell q N 1 ≤ 10 ^ M`, `Rparam q N M = 0`. -/
@[grind =]
lemma Rparam_eq_zero_of_ell_one_le {q N M : ℕ} (h : ell q N 1 ≤ 10 ^ M) :
    Rparam q N M = 0 := by
  rw [Rparam_def, ite_eq_right (not_lt.mpr h)]

private lemma exists_drop_le_pow_ten_of_gt {q N M : ℕ}
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (h1 : 10 ^ M < ell q N 1) :
    ∃ r : ℕ, 1 ≤ r ∧ ell q N (r + 1) ≤ 10 ^ M := by
  by_contra hall
  push Not at hall
  have hgt : ∀ j : ℕ, 1 ≤ j → 10 ^ M < ell q N j := fun j hj ↦ by
    cases j with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact h1
      | succ m => exact hall (m + 1) (by omega)
  have hdec : ∀ k : ℕ, ell q N (k + 1) ≤ ell q N 1 - k := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have hlt : ell q N (m + 1 + 1) < ell q N (m + 1) :=
        (ell_succ_sq_lt_of_bound (by omega : 1 ≤ m + 1) hM_bound (hgt (m + 1) (by omega))).2
      omega
  have h1' : 10 ^ M < ell q N (ell q N 1 + 1) := hgt (ell q N 1 + 1) (by omega)
  have h2' : ell q N (ell q N 1 + 1) ≤ 0 := by simpa using hdec (ell q N 1)
  have h10 : 1 ≤ 10 ^ M := Nat.one_le_pow M 10 (by norm_num)
  omega

private lemma ell_antitone_tail {q N r : ℕ} (hN : 1 ≤ N) (hq : 3 ≤ q) (hr : 1 ≤ r)
    (hstep : ell q N (r + 1) ≤ ell q N r) :
    ∀ k : ℕ, ell q N (r + k + 1) ≤ ell q N (r + k) := fun k ↦ by
  induction k with
  | zero => simpa using hstep
  | succ m ih =>
    have hge2 : 2 ≤ ell q N (r + m + 1) := two_le_ell_of_one_le hN hq (by omega)
    simpa [Nat.add_assoc] using ell_step_mono q N (by omega : 1 ≤ r + m + 1) ih (by omega)

private lemma ell_le_tail {q N M r : ℕ} (hN : 1 ≤ N) (hq : 3 ≤ q) (hr : 1 ≤ r)
    (hstep : ell q N (r + 1) ≤ ell q N r) (hr1 : ell q N (r + 1) ≤ 10 ^ M) :
    ∀ j : ℕ, r < j → ell q N j ≤ 10 ^ M := by
  intro j hj
  obtain ⟨k, rfl⟩ : ∃ k, j = r + 1 + k := ⟨j - (r + 1), by omega⟩
  induction k with
  | zero => simpa using hr1
  | succ m ih =>
    have ih' : ell q N (r + 1 + m) ≤ 10 ^ M := ih (by omega)
    calc ell q N (r + 1 + (m + 1)) = ell q N (r + (m + 1) + 1) := by ring_nf
      _ ≤ ell q N (r + (m + 1)) := ell_antitone_tail hN hq hr hstep (m + 1)
      _ = ell q N (r + 1 + m) := by ring_nf
      _ ≤ 10 ^ M := ih'

private lemma Rparam_characterization {q N M : ℕ} (hN : 1 ≤ N) (hq : 3 ≤ q)
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (h1 : 10 ^ M < ell q N 1) :
    BddAbove {j : ℕ | 1 ≤ j ∧ 10 ^ M < ell q N j} ∧ 1 ≤ Rparam q N M ∧
      (∀ j ∈ Finset.Icc 1 (Rparam q N M), 10 ^ M < ell q N j) ∧
      (∀ j > Rparam q N M, ell q N j ≤ 10 ^ M) := by
  classical
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ell q N (r + 1) ≤ 10 ^ M :=
    exists_drop_le_pow_ten_of_gt hM_bound h1
  let r₀ : ℕ := Nat.find hex
  have hr₀_spec : 1 ≤ r₀ ∧ ell q N (r₀ + 1) ≤ 10 ^ M := Nat.find_spec hex
  have hbelow : ∀ j : ℕ, 1 ≤ j → j ≤ r₀ → 10 ^ M < ell q N j := by
    intro j hj1 hjr
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · exact h1
    · by_contra hle
      push Not at hle
      have hnot := Nat.find_min hex (by omega : j - 1 < r₀)
      push Not at hnot
      have hj_eq : j - 1 + 1 = j := by omega
      have hlt := hnot (by omega : 1 ≤ j - 1)
      rw [hj_eq] at hlt
      omega
  have hr₀_gt : 10 ^ M < ell q N r₀ := hbelow r₀ hr₀_spec.1 le_rfl
  have hr₀_dec : ell q N (r₀ + 1) < ell q N r₀ :=
    (ell_succ_sq_lt_of_bound hr₀_spec.1 hM_bound hr₀_gt).2
  have htail : ∀ j > r₀, ell q N j ≤ 10 ^ M :=
    ell_le_tail hN hq hr₀_spec.1 hr₀_dec.le hr₀_spec.2
  let S : Set ℕ := {j : ℕ | 1 ≤ j ∧ 10 ^ M < ell q N j}
  have hS_eq : S = Set.Icc 1 r₀ := by
    ext j
    simp only [S, Set.mem_ofPred_eq, Set.mem_Icc]
    refine ⟨fun ⟨hj1, hjgt⟩ ↦ ⟨hj1, ?_⟩, fun ⟨hj1, hjr⟩ ↦ ⟨hj1, hbelow j hj1 hjr⟩⟩
    by_contra hj_lt
    push Not at hj_lt
    exact (not_le.mpr hjgt) (htail j hj_lt)
  have hS_bdd : BddAbove S := ⟨r₀, fun j hj ↦ by rw [hS_eq] at hj; exact hj.2⟩
  have hS_ne : S.Nonempty := ⟨1, le_rfl, h1⟩
  have hR_eq : Rparam q N M = r₀ := by
    rw [Rparam_def, ite_eq_left h1]
    have hmem : sSup {j : ℕ | 1 ≤ j ∧ 10 ^ M < ell q N j} ∈ Set.Icc 1 r₀ :=
      hS_eq ▸ Nat.sSup_mem hS_ne hS_bdd
    have hle1 : sSup {j : ℕ | 1 ≤ j ∧ 10 ^ M < ell q N j} ≤ r₀ := hmem.2
    have hle2 : r₀ ≤ sSup {j : ℕ | 1 ≤ j ∧ 10 ^ M < ell q N j} :=
      le_csSup hS_bdd ⟨hr₀_spec.1, hr₀_gt⟩
    omega
  refine ⟨hS_bdd, ?_, ?_, ?_⟩
  · rw [hR_eq]; exact hr₀_spec.1
  · intro j hj
    rw [Finset.mem_Icc, hR_eq] at hj
    exact hbelow j hj.1 hj.2
  · intro j hj
    rw [hR_eq] at hj
    exact htail j hj

/-- The set `{j : ℕ | 1 ≤ j ∧ 10 ^ M < ell q N j}` is bounded above under the large-`M`
condition. -/
theorem bddAbove_ell_gt_pow_ten {q N M : ℕ} (hN : 1 ≤ N) (hq : 3 ≤ q)
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x) :
    BddAbove {j : ℕ | 1 ≤ j ∧ 10 ^ M < ell q N j} := by
  by_cases h1 : 10 ^ M < ell q N 1
  · exact (Rparam_characterization hN hq hM_bound h1).1
  · have hle_all : ∀ j : ℕ, 1 ≤ j → ell q N j ≤ 10 ^ M := by
      intro j hj1
      induction j, hj1 using Nat.le_induction with
      | base => exact not_lt.mp h1
      | succ k hk ih =>
        have hk_pos : 1 ≤ ell q N k := by
          have := two_le_ell_of_one_le hN hq hk
          omega
        have hle_x : (ell q N k : ℝ) ≤ (10 ^ M : ℝ) := by exact_mod_cast ih
        have hlog_le : Real.log (ell q N k : ℝ) ≤ Real.log (10 ^ M : ℝ) :=
          Real.log_le_log (by exact_mod_cast hk_pos) hle_x
        have hM_nn : 0 ≤ (N : ℝ) * Real.log (10 ^ M : ℝ) :=
          mul_nonneg (Nat.cast_nonneg N)
            (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow M 10 (by norm_num)))
        have hceil_lt : (⌈(N : ℝ) * Real.log (10 ^ M : ℝ)⌉₊ : ℝ) <
            (N : ℝ) * Real.log (10 ^ M : ℝ) + 1 := Nat.ceil_lt_add_one hM_nn
        have hstep_le : ell q N (k + 1) ≤ 2 * ⌈(N : ℝ) * Real.log (10 ^ M : ℝ)⌉₊ := by
          rw [ell_succ_of_one_le q N hk]
          exact Nat.mul_le_mul_left 2 (Nat.ceil_mono
            (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg N)))
        have hsq_lt : (2 * ((N : ℝ) * Real.log (10 ^ M : ℝ) + 1)) ^ 2 < (10 ^ M : ℝ) :=
          hM_bound (10 ^ M : ℝ) le_rfl
        have h10_ge1 : (1 : ℝ) ≤ (10 ^ M : ℝ) := by
          exact_mod_cast Nat.one_le_pow M 10 (by norm_num)
        have hlt_x : 2 * ((N : ℝ) * Real.log (10 ^ M : ℝ) + 1) < (10 ^ M : ℝ) := by
          nlinarith [show (0 : ℝ) < 2 * ((N : ℝ) * Real.log (10 ^ M : ℝ) + 1) by linarith]
        have hcast_lt : ((ell q N (k + 1) : ℕ) : ℝ) < ((10 ^ M : ℕ) : ℝ) := by
          have hcast : (ell q N (k + 1) : ℝ) ≤ 2 * (⌈(N : ℝ) * Real.log (10 ^ M : ℝ)⌉₊ : ℝ) := by
            exact_mod_cast hstep_le
          push_cast
          linarith
        exact (Nat.cast_lt.mp hcast_lt).le
    have hemp : {j : ℕ | 1 ≤ j ∧ 10 ^ M < ell q N j} = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hj1
      exact not_lt.mpr (hle_all j hj1)
    rw [hemp]
    exact bddAbove_empty

/-- Under the large-`M` condition and `10 ^ M < ell q N 1`, we have `1 ≤ Rparam q N M`. -/
theorem one_le_Rparam {q N M : ℕ} (hN : 1 ≤ N) (hq : 3 ≤ q)
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (h1 : 10 ^ M < ell q N 1) :
    1 ≤ Rparam q N M :=
  (Rparam_characterization hN hq hM_bound h1).2.1

/-- Every `j ∈ Finset.Icc 1 (Rparam q N M)` satisfies `10 ^ M < ell q N j` under the large-`M`
condition and `10 ^ M < ell q N 1`. -/
theorem pow_ten_lt_ell_of_mem_Icc {q N M j : ℕ} (hN : 1 ≤ N) (hq : 3 ≤ q)
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (h1 : 10 ^ M < ell q N 1) (hj : j ∈ Finset.Icc 1 (Rparam q N M)) :
    10 ^ M < ell q N j :=
  (Rparam_characterization hN hq hM_bound h1).2.2.1 j hj

/-- Every `j ∈ Finset.Ico 1 (Rparam q N M)` satisfies `ell q N (j + 1) ^ 2 < ell q N j` under the
large-`M` condition and `10 ^ M < ell q N 1`. -/
theorem ell_succ_sq_lt_of_mem_Ico {q N M j : ℕ} (hN : 1 ≤ N) (hq : 3 ≤ q)
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (h1 : 10 ^ M < ell q N 1) (hj : j ∈ Finset.Ico 1 (Rparam q N M)) :
    ell q N (j + 1) ^ 2 < ell q N j := by
  have hj_mem : j ∈ Finset.Icc 1 (Rparam q N M) := Finset.Ico_subset_Icc_self hj
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  exact (ell_succ_sq_lt_of_bound hj1 hM_bound
    (pow_ten_lt_ell_of_mem_Icc hN hq hM_bound h1 hj_mem)).1

/-- Every `j > Rparam q N M` satisfies `ell q N j ≤ 10 ^ M` under the large-`M` condition and
`10 ^ M < ell q N 1`. -/
theorem ell_le_pow_ten_of_Rparam_lt {q N M j : ℕ} (hN : 1 ≤ N) (hq : 3 ≤ q)
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (h1 : 10 ^ M < ell q N 1) (hj : Rparam q N M < j) :
    ell q N j ≤ 10 ^ M :=
  (Rparam_characterization hN hq hM_bound h1).2.2.2 j hj

/-- Geometric-ratio upper bound for reciprocals of `ell`: if `1 ≤ R`, `0 < ell q N R`, and
`ell q N (j + 1) ^ 2 < ell q N j` for all `1 ≤ j < R`, then
$\sum_{j=1}^R 1 / \ell_j \le 2 / \ell_R$. -/
theorem sum_one_div_ell_le {q N R : ℕ} (hR1 : 1 ≤ R)
    (hsq : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ^ 2 < ell q N j)
    (hR_pos : 0 < ell q N R) :
    ∑ j ∈ Finset.Icc 1 R, (1 / (ell q N j : ℝ)) ≤ 2 / (ell q N R : ℝ) := by
  induction R, hR1 using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hpos : (0 : ℝ) < (ell q N 1 : ℝ) := by exact_mod_cast hR_pos
    exact div_le_div_of_nonneg_right (by norm_num) hpos.le
  | succ k hk ih =>
    have hsq_sub : ∀ j ∈ Finset.Ico 1 k, ell q N (j + 1) ^ 2 < ell q N j :=
      fun j hj ↦ hsq j (Finset.Ico_subset_Ico_right (Nat.le_succ k) hj)
    have hsq_k : ell q N (k + 1) ^ 2 < ell q N k :=
      hsq k (Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_self k⟩)
    have hk_pos : 0 < ell q N k := lt_of_le_of_lt (Nat.zero_le _) hsq_k
    have hih := ih hsq_sub hk_pos
    have hk1_ge2 : 2 ≤ ell q N (k + 1) := by
      obtain ⟨m, hm⟩ := even_ell q N (k + 1)
      omega
    have h2mul : 2 * ell q N (k + 1) < ell q N k := by
      have h2le : 2 * ell q N (k + 1) ≤ ell q N (k + 1) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ hk1_ge2
      exact lt_of_le_of_lt h2le hsq_k
    have hk_real_pos : (0 : ℝ) < (ell q N k : ℝ) := by exact_mod_cast hk_pos
    have hk1_real_pos : (0 : ℝ) < (ell q N (k + 1) : ℝ) := by exact_mod_cast hR_pos
    have hratio : 2 / (ell q N k : ℝ) ≤ 1 / (ell q N (k + 1) : ℝ) := by
      rw [div_le_div_iff₀ hk_real_pos hk1_real_pos, one_mul]
      exact_mod_cast h2mul.le
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hsum2 : 1 / (ell q N (k + 1) : ℝ) + 1 / (ell q N (k + 1) : ℝ) =
        2 / (ell q N (k + 1) : ℝ) := by ring
    linarith

/-- Specialization of `sum_one_div_ell_le` at `R = Rparam q N M`, giving
$\sum_{j=1}^R 1 / \ell_j < 2 / 10^M$. -/
theorem sum_one_div_ell_Rparam_lt {q N M : ℕ} (hN : 1 ≤ N) (hq : 3 ≤ q)
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (h1 : 10 ^ M < ell q N 1) :
    ∑ j ∈ Finset.Icc 1 (Rparam q N M), (1 / (ell q N j : ℝ)) < 2 / (10 ^ M : ℝ) := by
  have hR1 : 1 ≤ Rparam q N M := one_le_Rparam hN hq hM_bound h1
  have hR_gt : 10 ^ M < ell q N (Rparam q N M) :=
    pow_ten_lt_ell_of_mem_Icc hN hq hM_bound h1 (Finset.mem_Icc.mpr ⟨hR1, le_rfl⟩)
  have hR_pos : 0 < ell q N (Rparam q N M) := lt_of_le_of_lt (Nat.zero_le _) hR_gt
  have hle := sum_one_div_ell_le hR1
    (fun j hj ↦ ell_succ_sq_lt_of_mem_Ico hN hq hM_bound h1 hj) hR_pos
  have h10_pos : (0 : ℝ) < (10 ^ M : ℝ) := by positivity
  have hdiv : 2 / (ell q N (Rparam q N M) : ℝ) < 2 / (10 ^ M : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) h10_pos (by exact_mod_cast hR_gt)
  exact lt_of_le_of_lt hle hdiv

/-! ### Section 2: Prime Intervals `primeSet` -/

/-- The upper cutoff $q^{1/\ell_j^2}$ defining the prime interval $P_j$. -/
noncomputable def primeCutoff (q N j : ℕ) : ℝ :=
  (q : ℝ) ^ ((1 : ℝ) / (ell q N j : ℝ) ^ 2)

/-- Unfolded formula for `primeCutoff`. -/
lemma primeCutoff_def (q N j : ℕ) :
    primeCutoff q N j = (q : ℝ) ^ ((1 : ℝ) / (ell q N j : ℝ) ^ 2) := rfl

/-- Nonnegativity of `primeCutoff`. -/
lemma primeCutoff_nonneg (q N j : ℕ) : 0 ≤ primeCutoff q N j :=
  Real.rpow_nonneg (Nat.cast_nonneg q) _

/-- The prime interval $P_j$ for $1 \le j \le R$ (extended by $\emptyset$ at $j = 0$):
$P_1$ consists of odd primes $p \le q^{1/\ell_1^2}$, and for $j \ge 2$, $P_j$ consists of primes
$p \in (q^{1/\ell_{j-1}^2}, q^{1/\ell_j^2}]$. -/
noncomputable def primeSet (q N : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => (Nat.primesBelow (⌊primeCutoff q N 1⌋₊ + 1)).filter (2 < ·)
  | j + 2 =>
      (Nat.primesBelow (⌊primeCutoff q N (j + 2)⌋₊ + 1)).filter
        fun p : ℕ ↦ primeCutoff q N (j + 1) < (p : ℝ)

/-- At index `0`, `primeSet` is empty. -/
@[simp, grind =]
lemma primeSet_zero (q N : ℕ) : primeSet q N 0 = ∅ := rfl

/-- Formula for `primeSet` at index `1`. -/
lemma primeSet_one (q N : ℕ) :
    primeSet q N 1 = (Nat.primesBelow (⌊primeCutoff q N 1⌋₊ + 1)).filter (2 < ·) := rfl

/-- Formula for `primeSet` at index `j + 2`. -/
lemma primeSet_succ_succ (q N j : ℕ) :
    primeSet q N (j + 2) =
      (Nat.primesBelow (⌊primeCutoff q N (j + 2)⌋₊ + 1)).filter
        fun p : ℕ ↦ primeCutoff q N (j + 1) < (p : ℝ) := rfl

/-- Membership characterization for `primeSet q N 1`. -/
lemma mem_primeSet_one {q N p : ℕ} :
    p ∈ primeSet q N 1 ↔ p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ primeCutoff q N 1 := by
  rw [primeSet_one, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff,
    Nat.le_floor_iff (primeCutoff_nonneg q N 1)]
  tauto

/-- Membership characterization for `primeSet q N j` when `2 ≤ j`. -/
lemma mem_primeSet_of_two_le {q N j p : ℕ} (hj : 2 ≤ j) :
    p ∈ primeSet q N j ↔
      p.Prime ∧ primeCutoff q N (j - 1) < (p : ℝ) ∧ (p : ℝ) ≤ primeCutoff q N j := by
  cases j with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ m =>
      rw [primeSet_succ_succ, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff,
        Nat.le_floor_iff (primeCutoff_nonneg q N (m + 2))]
      simp only [Nat.add_sub_cancel]
      tauto

/-- Every element of `primeSet q N j` is prime. -/
lemma prime_of_mem_primeSet {q N j p : ℕ} (hp : p ∈ primeSet q N j) : p.Prime := by
  rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj2
  · have : j = 0 := by omega
    subst this; simp at hp
  · exact (mem_primeSet_one.mp hp).1
  · exact (mem_primeSet_of_two_le hj2 |>.mp hp).1

/-- Every element `p ∈ primeSet q N j` satisfies `(p : ℝ) ≤ primeCutoff q N j`. -/
lemma le_primeCutoff_of_mem_primeSet {q N j p : ℕ} (hp : p ∈ primeSet q N j) :
    (p : ℝ) ≤ primeCutoff q N j := by
  rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj2
  · have : j = 0 := by omega
    subst this; simp at hp
  · exact (mem_primeSet_one.mp hp).2.2
  · exact (mem_primeSet_of_two_le hj2 |>.mp hp).2.2

/-- Monotonicity of `primeCutoff q N` on `Finset.Icc 1 R` when `1 ≤ q`, `0 < ell q N R`, and
`ell q N` is nonincreasing along `Finset.Ico 1 R`. -/
lemma primeCutoff_monoOn {q N R : ℕ} (hq : 1 ≤ q)
    (hanti : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ≤ ell q N j) (hR_pos : 0 < ell q N R) :
    MonotoneOn (primeCutoff q N) (Finset.Icc 1 R) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  have hanti_all : ell q N b ≤ ell q N a := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hk_mem : k ∈ Finset.Ico 1 R := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      exact (hanti k hk_mem).trans (ih (by omega))
  have hb_pos : 0 < ell q N b := ell_pos_of_pos_top hb.1 hb.2 hR_pos
  have ha_pos : 0 < ell q N a := lt_of_lt_of_le hb_pos hanti_all
  have hexp : (1 : ℝ) / (ell q N a : ℝ) ^ 2 ≤ (1 : ℝ) / (ell q N b : ℝ) ^ 2 := by
    refine one_div_le_one_div_of_le (sq_pos_of_pos (by exact_mod_cast hb_pos)) ?_
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hanti_all) 2
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) hexp

/-- Every element of `primeSet q N j` for `j ∈ Finset.Icc 1 R` is an odd prime (`2 < p`) once
`1 ≤ q`, `ell` is positive and nonincreasing on `Icc 1 R`, and `2 ≤ primeCutoff q N 1`. -/
theorem two_lt_of_mem_primeSet {q N R j p : ℕ} (hj : j ∈ Finset.Icc 1 R)
    (hp : p ∈ primeSet q N j) (hq : 1 ≤ q)
    (hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i) (hR_pos : 0 < ell q N R)
    (hcut : 2 ≤ primeCutoff q N 1) : 2 < p := by
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · exact (mem_primeSet_one.mp hp).2.1
  · have hmono := primeCutoff_monoOn hq hanti hR_pos
    have hj_prev : j - 1 ∈ (Finset.Icc 1 R : Set ℕ) := by
      simp only [Finset.coe_Icc, Set.mem_Icc]
      have := (Finset.mem_Icc.mp hj).2
      omega
    have h1_mem : 1 ∈ (Finset.Icc 1 R : Set ℕ) := by
      simp only [Finset.coe_Icc, Set.mem_Icc]
      have := (Finset.mem_Icc.mp hj).2
      omega
    have hle : primeCutoff q N 1 ≤ primeCutoff q N (j - 1) :=
      hmono h1_mem hj_prev (by omega)
    have hlt := (mem_primeSet_of_two_le hj2 |>.mp hp).2.1
    exact_mod_cast (hcut.trans hle).trans_lt hlt

/-- Every element of `primeSet q N j` for `j ∈ Finset.Icc 1 R` is an odd prime (`Odd p`) under
the hypotheses of `two_lt_of_mem_primeSet`. -/
theorem odd_of_mem_primeSet {q N R j p : ℕ} (hj : j ∈ Finset.Icc 1 R)
    (hp : p ∈ primeSet q N j) (hq : 1 ≤ q)
    (hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i) (hR_pos : 0 < ell q N R)
    (hcut : 2 ≤ primeCutoff q N 1) : Odd p :=
  (prime_of_mem_primeSet hp).odd_of_ne_two
    (two_lt_of_mem_primeSet hj hp hq hanti hR_pos hcut).ne'

/-- Pairwise disjointness of `primeSet q N` on `Finset.Icc 1 R`. -/
theorem primeSet_pairwiseDisjoint {q N R : ℕ} (hq : 1 ≤ q)
    (hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i) (hR_pos : 0 < ell q N R) :
    (Finset.Icc 1 R : Set ℕ).PairwiseDisjoint (primeSet q N) := by
  have hmono := primeCutoff_monoOn hq hanti hR_pos
  have hlt_disj : ∀ i j : ℕ, i ∈ Finset.Icc 1 R → j ∈ Finset.Icc 1 R → i < j →
      Disjoint (primeSet q N i) (primeSet q N j) := by
    intro i j hi hj hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hpi_le : (p : ℝ) ≤ primeCutoff q N i := le_primeCutoff_of_mem_primeSet hpi
    have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hi).1; omega
    have hpj_gt : primeCutoff q N (j - 1) < (p : ℝ) :=
      (mem_primeSet_of_two_le hj2 |>.mp hpj).2.1
    have hj_prev : j - 1 ∈ (Finset.Icc 1 R : Set ℕ) := by
      simp only [Finset.coe_Icc, Set.mem_Icc]
      have := (Finset.mem_Icc.mp hj).2
      omega
    have hle_cut : primeCutoff q N i ≤ primeCutoff q N (j - 1) :=
      hmono hi hj_prev (by omega)
    linarith
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt_disj i j hi hj h
  · exact (hlt_disj j i hj hi h).symm

/-- The union $\bigcup_{j=1}^R P_j$ equals the set of all odd primes $2 < p \le q^{1/\ell_R^2}$. -/
theorem biUnion_primeSet_eq {q N R : ℕ} (hR1 : 1 ≤ R) (hq : 1 ≤ q)
    (hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i) (hR_pos : 0 < ell q N R)
    (hcut : 2 ≤ primeCutoff q N 1) :
    (Finset.Icc 1 R).biUnion (primeSet q N) =
      (Nat.primesBelow (⌊primeCutoff q N R⌋₊ + 1)).filter (2 < ·) := by
  classical
  have hmono := primeCutoff_monoOn hq hanti hR_pos
  ext p
  rw [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff,
    Nat.le_floor_iff (primeCutoff_nonneg q N R)]
  constructor
  · rintro ⟨j, hj, hpj⟩
    have hp_prime : p.Prime := prime_of_mem_primeSet hpj
    have hp_gt2 : 2 < p := two_lt_of_mem_primeSet hj hpj hq hanti hR_pos hcut
    have hp_le : (p : ℝ) ≤ primeCutoff q N R :=
      (le_primeCutoff_of_mem_primeSet hpj).trans
        (hmono hj (Finset.mem_Icc.mpr ⟨hR1, le_rfl⟩) (Finset.mem_Icc.mp hj).2)
    exact ⟨⟨hp_le, hp_prime⟩, hp_gt2⟩
  · rintro ⟨⟨hp_le, hp_prime⟩, hp_gt2⟩
    let T : Finset ℕ := (Finset.Icc 1 R).filter fun j ↦ (p : ℝ) ≤ primeCutoff q N j
    have hT_ne : T.Nonempty := ⟨R, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hR1, le_rfl⟩, hp_le⟩⟩
    let j₀ : ℕ := T.min' hT_ne
    have hj₀_mem : j₀ ∈ T := Finset.min'_mem T hT_ne
    have hj₀_Icc : j₀ ∈ Finset.Icc 1 R := (Finset.mem_filter.mp hj₀_mem).1
    have hj₀_le : (p : ℝ) ≤ primeCutoff q N j₀ := (Finset.mem_filter.mp hj₀_mem).2
    have hj₀_1 : 1 ≤ j₀ := (Finset.mem_Icc.mp hj₀_Icc).1
    refine ⟨j₀, hj₀_Icc, ?_⟩
    rcases eq_or_lt_of_le hj₀_1 with hj₀_eq | hj₀_2
    · rw [← hj₀_eq] at hj₀_le ⊢
      exact mem_primeSet_one.mpr ⟨hp_prime, hp_gt2, hj₀_le⟩
    · have hnot : j₀ - 1 ∉ T := fun hmem ↦ by
        have hmin := Finset.min'_le T (j₀ - 1) hmem
        change j₀ ≤ j₀ - 1 at hmin
        omega
      rw [Finset.mem_filter, not_and] at hnot
      have hj_prev_Icc : j₀ - 1 ∈ Finset.Icc 1 R := by
        have := (Finset.mem_Icc.mp hj₀_Icc).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hgt_prev : primeCutoff q N (j₀ - 1) < (p : ℝ) :=
        lt_of_not_ge (hnot hj_prev_Icc)
      exact (mem_primeSet_of_two_le hj₀_2).mpr ⟨hp_prime, hgt_prev, hj₀_le⟩

/-- Membership characterization for `(Finset.Icc 1 R).biUnion (primeSet q N)`. -/
theorem mem_biUnion_primeSet_iff {q N R p : ℕ} (hR1 : 1 ≤ R) (hq : 1 ≤ q)
    (hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i) (hR_pos : 0 < ell q N R)
    (hcut : 2 ≤ primeCutoff q N 1) :
    p ∈ (Finset.Icc 1 R).biUnion (primeSet q N) ↔
      p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ primeCutoff q N R := by
  rw [biUnion_primeSet_eq hR1 hq hanti hR_pos hcut, Finset.mem_filter, Nat.mem_primesBelow,
    Nat.lt_succ_iff, Nat.le_floor_iff (primeCutoff_nonneg q N R)]
  tauto

/-! ### Section 3: Paper Polynomials and Truncated Exponentials -/

/-- The prime Dirichlet polynomial $\mathcal{P}_j(\chi) = \sum_{p \in P_j} p^{-1/2} \chi(p)$. -/
noncomputable def polyP (q N j : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ primeSet q N j, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * χ p

/-- Defining equation for `polyP`. -/
lemma polyP_def (q N j : ℕ) (χ : DirichletCharacter ℂ q) :
    polyP q N j χ = ∑ p ∈ primeSet q N j, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * χ p := rfl

/-- At `j = 0`, `polyP` vanishes. -/
@[simp, grind =]
lemma polyP_zero (q N : ℕ) (χ : DirichletCharacter ℂ q) : polyP q N 0 χ = 0 := by
  simp [polyP]

/-- Alternative `1 / √p` representation of `polyP`. -/
lemma polyP_eq_sum_inv_sqrt (q N j : ℕ) (χ : DirichletCharacter ℂ q) :
    polyP q N j χ = ∑ p ∈ primeSet q N j, ((1 / Real.sqrt (p : ℝ) : ℝ) : ℂ) * χ p := by
  rw [polyP_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_rhs => rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg p)]

/-- The barrier term $\mathcal{Q}_j(\chi, k)$ for $j \le R$, and $1$ when $j = R + 1$. -/
noncomputable def polyQ (q N j R : ℕ) (k : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  if j = R + 1 then 1
  else
    (((12 * (1 + |k|) : ℝ) : ℂ) * polyP q N j χ / (ell q N j : ℂ)) ^
      (((2 - k / (1 - k)) * (ell q N j : ℝ) : ℝ) : ℂ)

/-- Defining equation for `polyQ`. -/
lemma polyQ_def (q N j R : ℕ) (k : ℝ) (χ : DirichletCharacter ℂ q) :
    polyQ q N j R k χ =
      if j = R + 1 then 1
      else
        (((12 * (1 + |k|) : ℝ) : ℂ) * polyP q N j χ / (ell q N j : ℂ)) ^
          (((2 - k / (1 - k)) * (ell q N j : ℝ) : ℝ) : ℂ) := rfl

/-- At `j = R + 1`, `polyQ` equals `1`. -/
@[simp, grind =]
lemma polyQ_top (q N R : ℕ) (k : ℝ) (χ : DirichletCharacter ℂ q) :
    polyQ q N (R + 1) R k χ = 1 :=
  ite_eq_left rfl

/-- Evaluation of `polyQ` when `j ≠ R + 1`. -/
lemma polyQ_of_ne {q N j R : ℕ} (hj : j ≠ R + 1) (k : ℝ) (χ : DirichletCharacter ℂ q) :
    polyQ q N j R k χ =
      (((12 * (1 + |k|) : ℝ) : ℂ) * polyP q N j χ / (ell q N j : ℂ)) ^
        (((2 - k / (1 - k)) * (ell q N j : ℝ) : ℝ) : ℂ) :=
  ite_eq_right hj

/-- Norm identity for `polyQ` whenever `j ≠ R + 1`. -/
theorem norm_polyQ_of_ne {q N j R : ℕ} (hj : j ≠ R + 1) (k : ℝ)
    (χ : DirichletCharacter ℂ q) :
    ‖polyQ q N j R k χ‖ =
      (12 * (1 + |k|) * ‖polyP q N j χ‖ / (ell q N j : ℝ)) ^
        ((2 - k / (1 - k)) * (ell q N j : ℝ)) := by
  rw [polyQ_of_ne hj, Complex.norm_cpow_real, norm_div, norm_mul, Complex.norm_real,
    Complex.norm_natCast, Real.norm_of_nonneg (by positivity)]

/-- Norm identity for `polyQ` whenever `j ≤ R`. -/
theorem norm_polyQ_of_le {q N j R : ℕ} (hj : j ≤ R) (k : ℝ)
    (χ : DirichletCharacter ℂ q) :
    ‖polyQ q N j R k χ‖ =
      (12 * (1 + |k|) * ‖polyP q N j χ‖ / (ell q N j : ℝ)) ^
        ((2 - k / (1 - k)) * (ell q N j : ℝ)) :=
  norm_polyQ_of_ne (by omega) k χ

/-- The $j$-th complex truncated-exponential factor
$\mathcal{N}_j(\chi, \alpha) = E_{\ell_j}(\alpha\,\mathcal{P}_j(\chi))$. -/
noncomputable def curlyN_j (q N j : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) : ℂ :=
  AnalyticNumberTheory.truncExp (ell q N j) ((α : ℂ) * polyP q N j χ)

/-- Defining equation for `curlyN_j`. -/
lemma curlyN_j_def (q N j : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    curlyN_j q N j χ α =
      AnalyticNumberTheory.truncExp (ell q N j) ((α : ℂ) * polyP q N j χ) := rfl

/-- The complex mollifier-type product
$\mathcal{N}(\chi, \alpha) = \prod_{j=1}^R \mathcal{N}_j(\chi, \alpha)$. -/
noncomputable def curlyN (q N R : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 R, curlyN_j q N j χ α

/-- Defining equation for `curlyN`. -/
lemma curlyN_def (q N R : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    curlyN q N R χ α = ∏ j ∈ Finset.Icc 1 R, curlyN_j q N j χ α := rfl

/-- At `R = 0`, `curlyN` is the empty product `1`. -/
@[simp, grind =]
lemma curlyN_zero (q N : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    curlyN q N 0 χ α = 1 := by
  simp [curlyN]

/-- The $j$-th real-argument truncated-exponential factor
$\mathcal{M}_j(\chi, \alpha) = E_{\ell_j}(\alpha\,\mathrm{Re}\,\mathcal{P}_j(\chi))$. -/
noncomputable def curlyM_j (q N j : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) : ℂ :=
  AnalyticNumberTheory.truncExp (ell q N j) ((α : ℂ) * ((polyP q N j χ).re : ℂ))

/-- Defining equation for `curlyM_j`. -/
lemma curlyM_j_def (q N j : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    curlyM_j q N j χ α =
      AnalyticNumberTheory.truncExp (ell q N j) ((α : ℂ) * ((polyP q N j χ).re : ℂ)) := rfl

/-- Real-argument rewriting for `curlyM_j`. -/
lemma curlyM_j_eq_ofReal (q N j : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    curlyM_j q N j χ α =
      AnalyticNumberTheory.truncExp (ell q N j) ((α * (polyP q N j χ).re : ℝ) : ℂ) := by
  rw [curlyM_j_def, Complex.ofReal_mul]

/-- The real-argument truncated-exponential product
$\mathcal{M}(\chi, \alpha) = \prod_{j=1}^R \mathcal{M}_j(\chi, \alpha)$. -/
noncomputable def curlyM (q N R : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 R, curlyM_j q N j χ α

/-- Defining equation for `curlyM`. -/
lemma curlyM_def (q N R : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    curlyM q N R χ α = ∏ j ∈ Finset.Icc 1 R, curlyM_j q N j χ α := rfl

/-- At `R = 0`, `curlyM` is the empty product `1`. -/
@[simp, grind =]
lemma curlyM_zero (q N : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    curlyM q N 0 χ α = 1 := by
  simp [curlyM]

/-- The imaginary part of `curlyM_j q N j χ α` vanishes. -/
theorem im_curlyM_j_eq_zero (q N j : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    (curlyM_j q N j χ α).im = 0 := by
  rw [curlyM_j_eq_ofReal]
  exact AnalyticNumberTheory.im_truncExp_ofReal _ _

/-- `curlyM_j q N j χ α` equals its real part coerced to `ℂ`. -/
lemma curlyM_j_eq_ofReal_re (q N j : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    curlyM_j q N j χ α = ((curlyM_j q N j χ α).re : ℂ) :=
  Complex.ext rfl (im_curlyM_j_eq_zero q N j χ α)

/-- Since `ell q N j` is even, `(curlyM_j q N j χ α).re > 0` for all `α : ℝ`. -/
theorem re_curlyM_j_pos (q N j : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    0 < (curlyM_j q N j χ α).re := by
  rw [curlyM_j_eq_ofReal, ← two_mul_ell_div_two q N j]
  exact AnalyticNumberTheory.truncExp_even_pos (ell q N j / 2) (α * (polyP q N j χ).re)

/-- Norm of `curlyM_j q N j χ α` equals its real part. -/
lemma norm_curlyM_j_eq_re (q N j : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    ‖curlyM_j q N j χ α‖ = (curlyM_j q N j χ α).re := by
  conv_lhs => rw [curlyM_j_eq_ofReal_re]
  rw [Complex.norm_real, Real.norm_of_nonneg (re_curlyM_j_pos q N j χ α).le]

private lemma re_prod_of_im_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, (f i).im = 0) :
    (∏ i ∈ s, f i).re = (∏ i ∈ s, (f i).re) ∧ (∏ i ∈ s, f i).im = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a : (f a).im = 0 := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, (f i).im = 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih_re, ih_im⟩ := ih hf_s
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.mul_re, Complex.mul_im,
      hf_a, ih_im, ih_re]
    exact ⟨by ring, by ring⟩

/-- The imaginary part of `curlyM q N R χ α` vanishes. -/
theorem im_curlyM_eq_zero (q N R : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    (curlyM q N R χ α).im = 0 :=
  (re_prod_of_im_zero (Finset.Icc 1 R) (fun j ↦ curlyM_j q N j χ α)
    (fun j _ ↦ im_curlyM_j_eq_zero q N j χ α)).2

/-- `curlyM q N R χ α` equals its real part coerced to `ℂ`. -/
lemma curlyM_eq_ofReal_re (q N R : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    curlyM q N R χ α = ((curlyM q N R χ α).re : ℂ) :=
  Complex.ext rfl (im_curlyM_eq_zero q N R χ α)

/-- The real part of `curlyM q N R χ α` factors as the product of the real parts of `curlyM_j`. -/
lemma re_curlyM_eq_prod (q N R : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    (curlyM q N R χ α).re = ∏ j ∈ Finset.Icc 1 R, (curlyM_j q N j χ α).re :=
  (re_prod_of_im_zero (Finset.Icc 1 R) (fun j ↦ curlyM_j q N j χ α)
    (fun j _ ↦ im_curlyM_j_eq_zero q N j χ α)).1

/-- Strict positivity `(curlyM q N R χ α).re > 0` for all `α : ℝ`. -/
theorem re_curlyM_pos (q N R : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    0 < (curlyM q N R χ α).re := by
  rw [re_curlyM_eq_prod]
  exact Finset.prod_pos fun j _ ↦ re_curlyM_j_pos q N j χ α

/-- Norm of `curlyM q N R χ α` equals its real part. -/
lemma norm_curlyM_eq_re (q N R : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    ‖curlyM q N R χ α‖ = (curlyM q N R χ α).re := by
  conv_lhs => rw [curlyM_eq_ofReal_re]
  rw [Complex.norm_real, Real.norm_of_nonneg (re_curlyM_pos q N R χ α).le]

/-- Product lower bound `(curlyM_j q N j χ α).re * (curlyM_j q N j χ (-α)).re ≥ 1`. -/
theorem one_le_re_curlyM_j_mul_neg (q N j : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    1 ≤ (curlyM_j q N j χ α).re * (curlyM_j q N j χ (-α)).re := by
  rw [curlyM_j_eq_ofReal, curlyM_j_eq_ofReal, ← two_mul_ell_div_two q N j]
  simpa [neg_mul] using
    AnalyticNumberTheory.one_le_truncExp_even_mul_neg (ell q N j / 2) (α * (polyP q N j χ).re)

/-- Product lower bound `(curlyM q N R χ α).re * (curlyM q N R χ (-α)).re ≥ 1` for all
`α : ℝ`. -/
theorem one_le_re_curlyM_mul_neg (q N R : ℕ) (χ : DirichletCharacter ℂ q) (α : ℝ) :
    1 ≤ (curlyM q N R χ α).re * (curlyM q N R χ (-α)).re := by
  rw [re_curlyM_eq_prod, re_curlyM_eq_prod, ← Finset.prod_mul_distrib]
  have h1 : (1 : ℝ) = ∏ _j ∈ Finset.Icc 1 R, (1 : ℝ) := by simp
  rw [h1]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
    (fun j _ ↦ one_le_re_curlyM_j_mul_neg q N j χ α)

/-! ### Section 4: Lower Bounds Principle Decomposition and Reduction -/

/-- Branch-cut-free complex power identity: for `z ≠ 0` and `0 < m`,
$z^{-c}\,(z m)^c = m^c$ for every $c \in \mathbb{C}$. -/
theorem cpow_neg_mul_mul_cpow {z : ℂ} {m : ℝ} (hz : z ≠ 0) (hm : 0 < m) (c : ℂ) :
    z ^ (-c) * (z * (m : ℂ)) ^ c = (m : ℂ) ^ c := by
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero (mul_ne_zero hz hm_ne),
    Complex.cpow_def_of_ne_zero hm_ne, ← Complex.exp_add, Complex.log_mul_ofReal m hm z hz,
    ← Complex.ofReal_log hm.le]
  congr 1
  ring

/-- Three-factor Hölder inequality over finite sets for nonnegative real functions `f, g, h` and
positive exponents `p, q, r` satisfying `1 / p + 1 / q + 1 / r = 1`. -/
theorem finset_sum_mul_three_le_holder {ι : Type*} (s : Finset ι) (f g h : ι → ℝ)
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpqr : 1 / p + 1 / q + 1 / r = 1)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) (hh : ∀ i ∈ s, 0 ≤ h i) :
    ∑ i ∈ s, f i * g i * h i ≤
      (∑ i ∈ s, f i ^ p) ^ (1 / p) *
        (∑ i ∈ s, g i ^ q) ^ (1 / q) *
        (∑ i ∈ s, h i ^ r) ^ (1 / r) := by
  let u : ℝ := (1 / p + 1 / q)⁻¹
  have hu_inv : u⁻¹ = 1 / p + 1 / q := inv_inv _
  have hu_pos : 0 < u := inv_pos.mpr (add_pos (one_div_pos.mpr hp) (one_div_pos.mpr hq))
  have htriple : p.HolderTriple q u := by
    simpa [u, one_div] using Real.HolderTriple.of_pos hp hq
  have hconj : u.HolderConjugate r :=
    { inv_add_inv_eq_inv := by rw [hu_inv]; simpa [one_div] using hpqr
      left_pos := hu_pos
      right_pos := hr }
  have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg (s := s) hconj
    (fun i hi ↦ mul_nonneg (hf i hi) (hg i hi)) hh
  have h2 := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg s htriple hf hg
  have hfg_nn : 0 ≤ ∑ i ∈ s, (f i * g i) ^ u :=
    Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (mul_nonneg (hf i hi) (hg i hi)) u
  have hf_nn : 0 ≤ ∑ i ∈ s, f i ^ p := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) p
  have hg_nn : 0 ≤ ∑ i ∈ s, g i ^ q := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hg i hi) q
  have h3 := Real.rpow_le_rpow hfg_nn h2 (one_div_nonneg.mpr hu_pos.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hf_nn _) (Real.rpow_nonneg hg_nn _),
    ← Real.rpow_mul hf_nn, ← Real.rpow_mul hg_nn] at h3
  have hup : (u / p) * (1 / u) = 1 / p := by field_simp [hu_pos.ne']
  have huq : (u / q) * (1 / u) = 1 / q := by field_simp [hu_pos.ne']
  rw [hup, huq] at h3
  have hh_nn : 0 ≤ (∑ i ∈ s, h i ^ r) ^ (1 / r) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hh i hi) r) _
  exact h1.trans (mul_le_mul_of_nonneg_right h3 hh_nn)

/-- Algebraic factorization for the first decomposition: when `z ≠ 0` and `0 < m₁`, `0 < m₂` with
`1 ≤ m₁ * m₂` and `0 < c`, we have
$\lVert z^{-c}\rVert\,\lVert (z m_1)^c\rVert\,m_2^c \ge 1$ and the exact complex identity
$z^{-c} (z m_1)^c m_2^c = (m_1 m_2)^c$. -/
lemma firstdecomp_pointwise {z : ℂ} {m₁ m₂ c : ℝ} (hz : z ≠ 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hm_prod : 1 ≤ m₁ * m₂) (hc : 0 < c) :
    1 ≤ ‖z ^ (-(c : ℂ))‖ * ‖(z * (m₁ : ℂ)) ^ (c : ℂ)‖ * (m₂ ^ c) ∧
      z ^ (-(c : ℂ)) * (z * (m₁ : ℂ)) ^ (c : ℂ) * ((m₂ : ℂ) ^ (c : ℂ)) =
        (((m₁ * m₂) ^ c : ℝ) : ℂ) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_lhs : ‖z ^ (-(c : ℂ))‖ * ‖(z * (m₁ : ℂ)) ^ (c : ℂ)‖ * (m₂ ^ c) =
      (m₁ * m₂) ^ c := by
    rw [← Complex.ofReal_neg, Complex.norm_cpow_real, Complex.norm_cpow_real, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hm₁.le, Real.mul_rpow hz_pos.le hm₁.le, ← mul_assoc,
      ← Real.rpow_add hz_pos, neg_add_cancel, Real.rpow_zero, one_mul,
      ← Real.mul_rpow hm₁.le hm₂.le]
  refine ⟨?_, ?_⟩
  · rw [hnorm_lhs]
    exact Real.one_le_rpow hm_prod hc.le
  · rw [cpow_neg_mul_mul_cpow hz hm₁ (c : ℂ),
      ← Complex.ofReal_cpow hm₁.le c, ← Complex.ofReal_cpow hm₂.le c,
      ← Complex.ofReal_mul, Real.mul_rpow hm₁.le hm₂.le]

/-- First decomposition for primitive sums of `‖curlyN‖ ^ 2`: for any `c > 0` and nonvanishing
primitive $L$-values `L(1/2, χ) ≠ 0`,
$$\sum_{\chi}^{\star} |\mathcal{N}(\chi, k)|^2
  \le \sum_{\chi}^{\star} |\mathcal{N}(\chi, k)|^2 (\mathcal{M}(\chi, k-1)\mathcal{M}(\chi, 1-k))^c
  = \sum_{\chi}^{\star} L(\tfrac12, \chi)^{-c} (L(\tfrac12, \chi)\mathcal{M}(\chi, k-1))^c
    |\mathcal{N}(\chi, k)|^2 \mathcal{M}(\chi, 1-k)^c.$$ -/
theorem sum_primitive_norm_sq_curlyN_le_firstdecomp {q N R : ℕ} [NeZero q] (k c : ℝ)
    (hc : 0 < c)
    (hL : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ.LFunction (1 / 2) ≠ 0) :
    ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖curlyN q N R χ k‖ ^ 2 ≤
      ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
        ‖curlyN q N R χ k‖ ^ 2 *
          ((curlyM q N R χ (k - 1)).re * (curlyM q N R χ (1 - k)).re) ^ c ∧
      ((∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ‖curlyN q N R χ k‖ ^ 2 *
            ((curlyM q N R χ (k - 1)).re * (curlyM q N R χ (1 - k)).re) ^ c : ℝ) : ℂ) =
        ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          χ.LFunction (1 / 2) ^ (-(c : ℂ)) *
            (χ.LFunction (1 / 2) * curlyM q N R χ (k - 1)) ^ (c : ℂ) *
            ((‖curlyN q N R χ k‖ ^ 2 : ℝ) : ℂ) *
            curlyM q N R χ (1 - k) ^ (c : ℂ) := by
  refine ⟨?_, ?_⟩
  · refine Finset.sum_le_sum fun χ _ ↦ ?_
    have hprod : 1 ≤ (curlyM q N R χ (k - 1)).re * (curlyM q N R χ (1 - k)).re := by
      simpa [show -(k - 1) = 1 - k by ring] using one_le_re_curlyM_mul_neg q N R χ (k - 1)
    have hpow : 1 ≤ ((curlyM q N R χ (k - 1)).re * (curlyM q N R χ (1 - k)).re) ^ c :=
      Real.one_le_rpow hprod hc.le
    simpa using mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
  · push_cast
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have hprim : χ.IsPrimitive := DirichletCharacter.mem_primitiveFinset_iff.mp hχ
    have hz : χ.LFunction (1 / 2) ≠ 0 := hL χ hprim
    have hm₁ : 0 < (curlyM q N R χ (k - 1)).re := re_curlyM_pos q N R χ (k - 1)
    have hm₂ : 0 < (curlyM q N R χ (1 - k)).re := re_curlyM_pos q N R χ (1 - k)
    have hprod : 1 ≤ (curlyM q N R χ (k - 1)).re * (curlyM q N R χ (1 - k)).re := by
      simpa [show -(k - 1) = 1 - k by ring] using one_le_re_curlyM_mul_neg q N R χ (k - 1)
    have hpt := (firstdecomp_pointwise hz hm₁ hm₂ hprod hc).2
    rw [← curlyM_eq_ofReal_re q N R χ (k - 1), ← curlyM_eq_ofReal_re q N R χ (1 - k)] at hpt
    rw [← hpt]
    ring

/-- Three-factor Hölder lower-bound reduction: for `[NeZero q]`, `k < 0`, `c > 0` satisfying
`0 < c / 2 - c / (2 * k) < 1`, and nonvanishing `L(1/2, χ) ≠ 0` for all primitive characters
`χ` modulo `q`,
$$\sum_{\chi}^{\star} |\mathcal{N}(\chi, k)|^2
  \le \Big(\sum_{\chi}^{\star} |L(\tfrac12, \chi)|^{2k}\Big)^{-c/(2k)}
    \Big(\sum_{\chi}^{\star} |L(\tfrac12, \chi)|^2 |\mathcal{M}(\chi, k-1)|^2\Big)^{c/2}
    \Big(\sum_{\chi}^{\star} |\mathcal{N}(\chi, k)^2 \mathcal{M}(\chi, 1-k)^c|^{r}\Big)^{1/r}$$
with $r = (1 + (1 - k)c / (2k))^{-1}$. -/
theorem sum_primitive_norm_sq_curlyN_le_holder {q N R : ℕ} [NeZero q] {k c : ℝ}
    (hk : k < 0) (hc : 0 < c)
    (hc_cond : 0 < c / 2 - c / (2 * k) ∧ c / 2 - c / (2 * k) < 1)
    (hL : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ.LFunction (1 / 2) ≠ 0) :
    ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖curlyN q N R χ k‖ ^ 2 ≤
      (∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖χ.LFunction (1 / 2)‖ ^ (2 * k)) ^
          (-c / (2 * k)) *
        (∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            ‖χ.LFunction (1 / 2)‖ ^ 2 * ‖curlyM q N R χ (k - 1)‖ ^ 2) ^
          (c / 2) *
        (∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            ‖curlyN q N R χ k ^ 2 * curlyM q N R χ (1 - k) ^ (c : ℂ)‖ ^
              (1 + (1 - k) * c / (2 * k))⁻¹) ^
          (1 + (1 - k) * c / (2 * k)) := by
  let s := DirichletCharacter.primitiveFinset ℂ q
  let r_inv : ℝ := 1 + (1 - k) * c / (2 * k)
  have hr_inv_eq : r_inv = 1 - (c / 2 - c / (2 * k)) := by
    dsimp [r_inv]; field_simp [hk.ne]; ring
  have hr_inv_pos : 0 < r_inv := by linarith [hc_cond.2]
  let p : ℝ := -2 * k / c
  let q_exp : ℝ := 2 / c
  let r : ℝ := r_inv⁻¹
  have hp_pos : 0 < p := div_pos (by linarith) hc
  have hq_pos : 0 < q_exp := div_pos zero_lt_two hc
  have hr_pos : 0 < r := inv_pos.mpr hr_inv_pos
  have hr_inv_eq' : 1 / r = r_inv := by dsimp [r]; rw [one_div, inv_inv]
  have hpqr : 1 / p + 1 / q_exp + 1 / r = 1 := by
    rw [hr_inv_eq']
    dsimp [p, q_exp, r_inv]
    field_simp [hc.ne', hk.ne]
    ring
  let f : DirichletCharacter ℂ q → ℝ := fun χ ↦ ‖χ.LFunction (1 / 2)‖ ^ (-c)
  let g : DirichletCharacter ℂ q → ℝ :=
    fun χ ↦ (‖χ.LFunction (1 / 2)‖ * ‖curlyM q N R χ (k - 1)‖) ^ c
  let h : DirichletCharacter ℂ q → ℝ :=
    fun χ ↦ ‖curlyN q N R χ k ^ 2 * curlyM q N R χ (1 - k) ^ (c : ℂ)‖
  have hf_nn : ∀ χ ∈ s, 0 ≤ f χ := fun χ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hg_nn : ∀ χ ∈ s, 0 ≤ g χ := fun χ _ ↦ Real.rpow_nonneg (by positivity) _
  have hh_nn : ∀ χ ∈ s, 0 ≤ h χ := fun χ _ ↦ norm_nonneg _
  have hstep1 : ∑ χ ∈ s, ‖curlyN q N R χ k‖ ^ 2 ≤ ∑ χ ∈ s, f χ * g χ * h χ := by
    refine Finset.sum_le_sum fun χ hχ ↦ ?_
    have hprim : χ.IsPrimitive := DirichletCharacter.mem_primitiveFinset_iff.mp hχ
    have hz : χ.LFunction (1 / 2) ≠ 0 := hL χ hprim
    have hz_pos : 0 < ‖χ.LFunction (1 / 2)‖ := norm_pos_iff.mpr hz
    have hm₁ : 0 < (curlyM q N R χ (k - 1)).re := re_curlyM_pos q N R χ (k - 1)
    have hm₂ : 0 < (curlyM q N R χ (1 - k)).re := re_curlyM_pos q N R χ (1 - k)
    have hprod : 1 ≤ (curlyM q N R χ (k - 1)).re * (curlyM q N R χ (1 - k)).re := by
      simpa [show -(k - 1) = 1 - k by ring] using one_le_re_curlyM_mul_neg q N R χ (k - 1)
    have hfg : f χ * g χ = (curlyM q N R χ (k - 1)).re ^ c := by
      dsimp [f, g]
      rw [norm_curlyM_eq_re q N R χ (k - 1), Real.mul_rpow hz_pos.le hm₁.le, ← mul_assoc,
        ← Real.rpow_add hz_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hh_eq : h χ = ‖curlyN q N R χ k‖ ^ 2 * (curlyM q N R χ (1 - k)).re ^ c := by
      dsimp [h]
      rw [norm_mul, norm_pow, Complex.norm_cpow_real, norm_curlyM_eq_re q N R χ (1 - k)]
    rw [hfg, hh_eq]
    have hge1 : 1 ≤ ((curlyM q N R χ (k - 1)).re * (curlyM q N R χ (1 - k)).re) ^ c :=
      Real.one_le_rpow hprod hc.le
    calc ‖curlyN q N R χ k‖ ^ 2
        ≤ ‖curlyN q N R χ k‖ ^ 2 *
            ((curlyM q N R χ (k - 1)).re * (curlyM q N R χ (1 - k)).re) ^ c := by
          simpa using mul_le_mul_of_nonneg_left hge1 (sq_nonneg _)
      _ = (curlyM q N R χ (k - 1)).re ^ c *
            (‖curlyN q N R χ k‖ ^ 2 * (curlyM q N R χ (1 - k)).re ^ c) := by
          rw [Real.mul_rpow hm₁.le hm₂.le]; ring
  have hholder := finset_sum_mul_three_le_holder s f g h hp_pos hq_pos hr_pos hpqr hf_nn hg_nn hh_nn
  have hsum_f : ∑ χ ∈ s, f χ ^ p = ∑ χ ∈ s, ‖χ.LFunction (1 / 2)‖ ^ (2 * k) := by
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    dsimp [f, p]
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1
    field_simp [hc.ne']
  have hsum_g : ∑ χ ∈ s, g χ ^ q_exp =
      ∑ χ ∈ s, ‖χ.LFunction (1 / 2)‖ ^ 2 * ‖curlyM q N R χ (k - 1)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    dsimp [g, q_exp]
    rw [← Real.rpow_mul (by positivity),
      show c * (2 / c) = (2 : ℝ) by field_simp [hc.ne'], Real.rpow_two, mul_pow]
  have hp_inv : 1 / p = -c / (2 * k) := by
    dsimp [p]; field_simp [hc.ne', hk.ne]
  have hq_inv : 1 / q_exp = c / 2 := by
    dsimp [q_exp]; field_simp [hc.ne']
  refine hstep1.trans (hholder.trans_eq ?_)
  rw [hsum_f, hsum_g, hp_inv, hq_inv, hr_inv_eq']

/-- The choice $c = -k / (1 - k)$ satisfies the exponent admissibility condition for all
$k < 0$. -/
lemma ccond_half_k {k : ℝ} (hk : k < 0) :
    0 < -k / (1 - k) ∧
      0 < (-k / (1 - k)) / 2 - (-k / (1 - k)) / (2 * k) ∧
      (-k / (1 - k)) / 2 - (-k / (1 - k)) / (2 * k) < 1 := by
  have h1k : 0 < 1 - k := by linarith
  have hhalf : (-k / (1 - k)) / 2 - (-k / (1 - k)) / (2 * k) = 1 / 2 := by
    field_simp [hk.ne, h1k.ne']
    ring
  refine ⟨div_pos (neg_pos.mpr hk) h1k, ?_, ?_⟩ <;> rw [hhalf] <;> norm_num

/-- Specialized three-factor Hölder bound at $c = -k / (1 - k)$:
$$\sum_{\chi}^{\star} |\mathcal{N}(\chi, k)|^2
  \le \Big(\sum_{\chi}^{\star} |L(\tfrac12, \chi)|^{2k}\Big)^{1/(2(1-k))}
    \Big(\sum_{\chi}^{\star} |L(\tfrac12, \chi)|^2 |\mathcal{M}(\chi, k-1)|^2\Big)^{-k/(2(1-k))}
    \Big(\sum_{\chi}^{\star}
      |\mathcal{N}(\chi, k)^2 \mathcal{M}(\chi, 1-k)^{-k/(1-k)}|^2\Big)^{1/2}.$$ -/
theorem sum_primitive_norm_sq_curlyN_le_half_k {q N R : ℕ} [NeZero q] {k : ℝ} (hk : k < 0)
    (hL : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ.LFunction (1 / 2) ≠ 0) :
    ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖curlyN q N R χ k‖ ^ 2 ≤
      (∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖χ.LFunction (1 / 2)‖ ^ (2 * k)) ^
          (1 / (2 * (1 - k))) *
        (∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            ‖χ.LFunction (1 / 2)‖ ^ 2 * ‖curlyM q N R χ (k - 1)‖ ^ 2) ^
          (-k / (2 * (1 - k))) *
        (∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            ‖curlyN q N R χ k ^ 2 * curlyM q N R χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)‖ ^
              2) ^
          (1 / 2 : ℝ) := by
  obtain ⟨hc_pos, hc_cond1, hc_cond2⟩ := ccond_half_k hk
  have h1k : 0 < 1 - k := by linarith
  have h := sum_primitive_norm_sq_curlyN_le_holder (N := N) (R := R) hk hc_pos
    ⟨hc_cond1, hc_cond2⟩ hL
  have hexp1 : -(-k / (1 - k)) / (2 * k) = 1 / (2 * (1 - k)) := by
    field_simp [hk.ne, h1k.ne']
  have hexp2 : (-k / (1 - k)) / 2 = -k / (2 * (1 - k)) := by
    field_simp [h1k.ne']
  have hexp3 : 1 + (1 - k) * (-k / (1 - k)) / (2 * k) = 1 / 2 := by
    field_simp [hk.ne, h1k.ne']
    ring
  rw [hexp1, hexp2, hexp3] at h
  simpa [Real.rpow_two] using h

/-- Lower bounds principle rearrangement: if the three moment bounds matching the three main
propositions hold for `(q, N, R)` with positive constants `C4, C5, C6`, then the $2k$-th negative
moment lower bound holds with the explicit positive constant
`(C4 / (C6 ^ (-k / (2 * (1 - k))) * C5 ^ (1 / 2 : ℝ))) ^ (2 * (1 - k))` depending only on
`k, C4, C5, C6`. -/
theorem thmlowerbound_of_props {q N R : ℕ} [NeZero q] {k C4 C5 C6 : ℝ}
    (hk : k < 0) (hC4 : 0 < C4) (hC5 : 0 < C5) (hC6 : 0 < C6)
    (hL : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ.LFunction (1 / 2) ≠ 0)
    (h4 : C4 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log q ^ (k ^ 2) ≤
      ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖curlyN q N R χ k‖ ^ 2)
    (h5 : ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
        ‖curlyN q N R χ k ^ 2 * curlyM q N R χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)‖ ^ 2 ≤
      C5 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log q ^ (k ^ 2))
    (h6 : ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
        ‖χ.LFunction (1 / 2) * curlyM q N R χ (k - 1)‖ ^ 2 ≤
      C6 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log q ^ (k ^ 2)) :
    (C4 / (C6 ^ (-k / (2 * (1 - k))) * C5 ^ (1 / 2 : ℝ))) ^ (2 * (1 - k)) *
        (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log q ^ (k ^ 2) ≤
      ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖χ.LFunction (1 / 2)‖ ^ (2 * k) := by
  let s := DirichletCharacter.primitiveFinset ℂ q
  let X : ℝ := ∑ χ ∈ s, ‖χ.LFunction (1 / 2)‖ ^ (2 * k)
  let B : ℝ := ∑ χ ∈ s, ‖χ.LFunction (1 / 2)‖ ^ 2 * ‖curlyM q N R χ (k - 1)‖ ^ 2
  let D : ℝ := ∑ χ ∈ s,
    ‖curlyN q N R χ k ^ 2 * curlyM q N R χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)‖ ^ 2
  let T : ℝ := (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log q ^ (k ^ 2)
  have h1k : 0 < 1 - k := by linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT_nn : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.log_nonneg hq1) _)
  have hX_nn : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB_eq : B = ∑ χ ∈ s, ‖χ.LFunction (1 / 2) * curlyM q N R χ (k - 1)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [norm_mul, mul_pow]
  have hB_le : B ≤ C6 * T := by
    rw [hB_eq]; simpa [T, mul_assoc] using h6
  have hD_le : D ≤ C5 * T := by simpa [D, T, mul_assoc] using h5
  have hT_le : C4 * T ≤
      X ^ (1 / (2 * (1 - k))) * B ^ (-k / (2 * (1 - k))) * D ^ (1 / 2 : ℝ) := by
    have h4' : C4 * T ≤ ∑ χ ∈ s, ‖curlyN q N R χ k‖ ^ 2 := by simpa [T, mul_assoc] using h4
    exact h4'.trans (sum_primitive_norm_sq_curlyN_le_half_k hk hL)
  have hb_pos : 0 < -k / (2 * (1 - k)) := div_pos (neg_pos.mpr hk) (by positivity)
  have hc_pos : (0 : ℝ) < 1 / 2 := by norm_num
  rcases eq_or_lt_of_le hT_nn with hT0 | hT_pos
  · rw [mul_assoc]
    change (C4 / (C6 ^ (-k / (2 * (1 - k))) * C5 ^ (1 / 2 : ℝ))) ^ (2 * (1 - k)) * T ≤ X
    rw [← hT0, mul_zero]
    exact hX_nn
  · have hB_pow : B ^ (-k / (2 * (1 - k))) ≤ (C6 * T) ^ (-k / (2 * (1 - k))) :=
      Real.rpow_le_rpow hB_nn hB_le hb_pos.le
    have hD_pow : D ^ (1 / 2 : ℝ) ≤ (C5 * T) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hD_nn hD_le hc_pos.le
    have hX_pow_nn : 0 ≤ X ^ (1 / (2 * (1 - k))) := Real.rpow_nonneg hX_nn _
    have hbound : C4 * T ≤
        X ^ (1 / (2 * (1 - k))) * (C6 * T) ^ (-k / (2 * (1 - k))) * (C5 * T) ^ (1 / 2 : ℝ) := by
      refine hT_le.trans ?_
      calc X ^ (1 / (2 * (1 - k))) * B ^ (-k / (2 * (1 - k))) * D ^ (1 / 2 : ℝ)
          ≤ X ^ (1 / (2 * (1 - k))) * (C6 * T) ^ (-k / (2 * (1 - k))) * D ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_pow hX_pow_nn)
              (Real.rpow_nonneg hD_nn _)
        _ ≤ X ^ (1 / (2 * (1 - k))) * (C6 * T) ^ (-k / (2 * (1 - k))) * (C5 * T) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hD_pow
              (mul_nonneg hX_pow_nn (Real.rpow_nonneg (mul_nonneg hC6.le hT_nn) _))
    rw [Real.mul_rpow hC6.le hT_nn, Real.mul_rpow hC5.le hT_nn] at hbound
    have hT_split : T =
        T ^ (1 / (2 * (1 - k))) * T ^ (-k / (2 * (1 - k))) * T ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
      have hexp_sum : 1 / (2 * (1 - k)) + (-k / (2 * (1 - k))) + 1 / 2 = 1 := by
        field_simp [h1k.ne']; ring
      rw [hexp_sum, Real.rpow_one]
    let M : ℝ := C6 ^ (-k / (2 * (1 - k))) * C5 ^ (1 / 2 : ℝ)
    have hM_pos : 0 < M := mul_pos (Real.rpow_pos_of_pos hC6 _) (Real.rpow_pos_of_pos hC5 _)
    have hT_prod_pos : 0 < T ^ (-k / (2 * (1 - k))) * T ^ (1 / 2 : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hT_pos _) (Real.rpow_pos_of_pos hT_pos _)
    have hsimp_le : (C4 * T ^ (1 / (2 * (1 - k)))) * (T ^ (-k / (2 * (1 - k))) * T ^ (1 / 2 : ℝ)) ≤
        (X ^ (1 / (2 * (1 - k))) * M) * (T ^ (-k / (2 * (1 - k))) * T ^ (1 / 2 : ℝ)) := by
      calc (C4 * T ^ (1 / (2 * (1 - k)))) * (T ^ (-k / (2 * (1 - k))) * T ^ (1 / 2 : ℝ))
          = C4 * (T ^ (1 / (2 * (1 - k))) * T ^ (-k / (2 * (1 - k))) * T ^ (1 / 2 : ℝ)) := by ring
        _ = C4 * T := by rw [← hT_split]
        _ ≤ X ^ (1 / (2 * (1 - k))) * (C6 ^ (-k / (2 * (1 - k))) * T ^ (-k / (2 * (1 - k)))) *
              (C5 ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) := hbound
        _ = (X ^ (1 / (2 * (1 - k))) * M) * (T ^ (-k / (2 * (1 - k))) * T ^ (1 / 2 : ℝ)) := by
            dsimp [M]; ring
    have hcancel : C4 * T ^ (1 / (2 * (1 - k))) ≤ X ^ (1 / (2 * (1 - k))) * M :=
      le_of_mul_le_mul_right hsimp_le hT_prod_pos
    have hdiv : (C4 / M) * T ^ (1 / (2 * (1 - k))) ≤ X ^ (1 / (2 * (1 - k))) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
      exact hcancel
    have hpow := Real.rpow_le_rpow (mul_nonneg (div_nonneg hC4.le hM_pos.le)
      (Real.rpow_nonneg hT_nn _)) hdiv (by positivity : 0 ≤ 2 * (1 - k))
    rw [Real.mul_rpow (div_nonneg hC4.le hM_pos.le) (Real.rpow_nonneg hT_nn _),
      ← Real.rpow_mul hT_nn, ← Real.rpow_mul hX_nn,
      show 1 / (2 * (1 - k)) * (2 * (1 - k)) = 1 by field_simp [h1k.ne'],
      Real.rpow_one, Real.rpow_one] at hpow
    simpa [M, X, T, mul_assoc] using hpow

/-- Existential-constant form of `thmlowerbound_of_props`: given uniform constants `C4, C5, C6`
for a family of moduli `q`, yields a uniform constant `C > 0` independent of `q`. -/
theorem exists_thmlowerbound_of_props {k C4 C5 C6 : ℝ}
    (hk : k < 0) (hC4 : 0 < C4) (hC5 : 0 < C5) (hC6 : 0 < C6) :
    ∃ C > 0, ∀ (q N R : ℕ) [NeZero q],
      (∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ.LFunction (1 / 2) ≠ 0) →
      (C4 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log q ^ (k ^ 2) ≤
        ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖curlyN q N R χ k‖ ^ 2) →
      (∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ‖curlyN q N R χ k ^ 2 * curlyM q N R χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)‖ ^ 2 ≤
        C5 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log q ^ (k ^ 2)) →
      (∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ‖χ.LFunction (1 / 2) * curlyM q N R χ (k - 1)‖ ^ 2 ≤
        C6 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log q ^ (k ^ 2)) →
      C * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log q ^ (k ^ 2) ≤
        ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖χ.LFunction (1 / 2)‖ ^ (2 * k) := by
  have h1k : 0 < 1 - k := by linarith
  refine ⟨(C4 / (C6 ^ (-k / (2 * (1 - k))) * C5 ^ (1 / 2 : ℝ))) ^ (2 * (1 - k)), ?_, ?_⟩
  · exact Real.rpow_pos_of_pos (div_pos hC4
      (mul_pos (Real.rpow_pos_of_pos hC6 _) (Real.rpow_pos_of_pos hC5 _))) _
  · intro q N R _ hL h4 h5 h6
    exact thmlowerbound_of_props hk hC4 hC5 hC6 hL h4 h5 h6

/-! ### Section 5: Joint Non-Vacuity Witness for Parameters and Prime Intervals -/

/-- For every `N ≥ 1`, there exist `M ≥ 1` and a prime modulus `q ≥ 3` satisfying every parameter
and prime-interval hypothesis simultaneously: `10 ^ M < ell q N 1`, `3 ≤ primeCutoff q N 1`,
`1 ≤ Rparam q N M`, `ell q N (j + 1) ^ 2 < ell q N j` for all `1 ≤ j < Rparam q N M`,
$\sum_{j=1}^R 1 / \ell_j < 2 / 10^M$, pairwise disjointness of `primeSet q N` on `[1, R]`, and the
exact union identity for `primeSet q N` over `(2, primeCutoff q N R]`. -/
theorem exists_prime_params_valid {N : ℕ} (hN : 1 ≤ N) :
    ∃ M ≥ 1, ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧
      10 ^ M < ell q N 1 ∧
      3 ≤ primeCutoff q N 1 ∧
      1 ≤ Rparam q N M ∧
      (∀ j ∈ Finset.Ico 1 (Rparam q N M), ell q N (j + 1) ^ 2 < ell q N j) ∧
      (∑ j ∈ Finset.Icc 1 (Rparam q N M), (1 / (ell q N j : ℝ)) < 2 / (10 ^ M : ℝ)) ∧
      (Finset.Icc 1 (Rparam q N M) : Set ℕ).PairwiseDisjoint (primeSet q N) ∧
      (Finset.Icc 1 (Rparam q N M)).biUnion (primeSet q N) =
        (Nat.primesBelow (⌊primeCutoff q N (Rparam q N M)⌋₊ + 1)).filter (2 < ·) := by
  obtain ⟨M, hM1, hM_bound⟩ := exists_M_large_for_N N
  let B : ℝ := max (Real.exp (10 ^ M : ℝ)) (((8 * (N : ℝ) + 2) ^ 2 * 2) ^ 2)
  let q₀ : ℕ := ⌈Real.exp B⌉₊ + 3
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes q₀
  have hq3 : 3 ≤ q := by omega
  have hq_exp : Real.exp B < (q : ℝ) := by
    have hlt : Real.exp B ≤ (⌈Real.exp B⌉₊ : ℝ) := Nat.le_ceil _
    have hq0 : (⌈Real.exp B⌉₊ : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp B⌉₊ < q)
    linarith
  have hu_gt : B < Real.log (q : ℝ) := by
    rw [← Real.log_exp B]
    exact Real.log_lt_log (Real.exp_pos B) hq_exp
  have hu_exp : Real.exp (10 ^ M : ℝ) < Real.log (q : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hu_gt
  have hu_pos : 0 < Real.log (q : ℝ) := lt_trans (Real.exp_pos _) hu_exp
  have hloglog : (10 ^ M : ℝ) < Real.log (Real.log (q : ℝ)) := by
    rw [← Real.log_exp (10 ^ M : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hu_exp
  have h10M_lt_ell1 : 10 ^ M < ell q N 1 := by
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h10_pos : (0 : ℝ) < (10 ^ M : ℝ) := by positivity
    have h10_lt : (10 ^ M : ℝ) < (N : ℝ) * Real.log (Real.log (q : ℝ)) := by
      have hmul : 1 * (10 ^ M : ℝ) < (N : ℝ) * Real.log (Real.log (q : ℝ)) :=
        mul_lt_mul' hN_real hloglog h10_pos.le (by positivity)
      linarith
    have hceil : (N : ℝ) * Real.log (Real.log (q : ℝ)) ≤
        (⌈(N : ℝ) * Real.log (Real.log (q : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : ((10 ^ M : ℕ) : ℝ) < (ell q N 1 : ℝ) := by
      rw [ell_one]; push_cast; linarith
    exact_mod_cast hcast
  have hlog3_le : (ell q N 1 : ℝ) ^ 2 * Real.log 3 ≤ Real.log (q : ℝ) := by
    have hu_ge1 : 1 ≤ Real.log (q : ℝ) := by
      have : (1 : ℝ) ≤ Real.exp (10 ^ M : ℝ) := Real.one_le_exp (by positivity)
      linarith
    have hy1 : 1 ≤ Real.sqrt (Real.sqrt (Real.log (q : ℝ))) :=
      Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hu_ge1)
    have hlog_u : Real.log (Real.log (q : ℝ)) <
        4 * Real.sqrt (Real.sqrt (Real.log (q : ℝ))) := log_lt_four_mul_fourth_root hu_pos
    have harg_nn : 0 ≤ (N : ℝ) * Real.log (Real.log (q : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg hu_ge1)
    have hell1_lt : (ell q N 1 : ℝ) <
        (8 * (N : ℝ) + 2) * Real.sqrt (Real.sqrt (Real.log (q : ℝ))) := by
      rw [ell_one]
      push_cast
      have hceil_lt := Nat.ceil_lt_add_one harg_nn
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    have hell1_sq : (ell q N 1 : ℝ) ^ 2 <
        (8 * (N : ℝ) + 2) ^ 2 * Real.sqrt (Real.log (q : ℝ)) := by
      have hsq :=
        pow_lt_pow_left₀ hell1_lt (Nat.cast_nonneg (ell q N 1)) (by norm_num : (2 : ℕ) ≠ 0)
      rwa [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)] at hsq
    have hu_sq_bound : ((8 * (N : ℝ) + 2) ^ 2 * 2) ^ 2 < Real.log (q : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hu_gt
    have hsqrt_bound : (8 * (N : ℝ) + 2) ^ 2 * 2 ≤ Real.sqrt (Real.log (q : ℝ)) :=
      Real.le_sqrt_of_sq_le hu_sq_bound.le
    have hlog3_lt2 : Real.log 3 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (27 / 10 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq
      linarith
    calc (ell q N 1 : ℝ) ^ 2 * Real.log 3
        ≤ ((8 * (N : ℝ) + 2) ^ 2 * Real.sqrt (Real.log (q : ℝ))) * 2 :=
          mul_le_mul hell1_sq.le hlog3_lt2.le (Real.log_nonneg (by norm_num)) (by positivity)
      _ = ((8 * (N : ℝ) + 2) ^ 2 * 2) * Real.sqrt (Real.log (q : ℝ)) := by ring
      _ ≤ Real.sqrt (Real.log (q : ℝ)) * Real.sqrt (Real.log (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hsqrt_bound (Real.sqrt_nonneg _)
      _ = Real.log (q : ℝ) := Real.mul_self_sqrt hu_pos.le
  have hcut3 : 3 ≤ primeCutoff q N 1 := by
    have hell1_pos : 0 < (ell q N 1 : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h10M_lt_ell1
    have hdiv : Real.log 3 ≤ Real.log (q : ℝ) / (ell q N 1 : ℝ) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hell1_pos)).mpr (by linarith)
    have hcut_pos : 0 < primeCutoff q N 1 :=
      Real.rpow_pos_of_pos (by exact_mod_cast hq_prime.pos) _
    rw [← Real.log_le_log_iff (by norm_num) hcut_pos, primeCutoff_def,
      Real.log_rpow (by exact_mod_cast hq_prime.pos)]
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  have hM_self : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x :=
    hM_bound M le_rfl
  have hR1 : 1 ≤ Rparam q N M := one_le_Rparam hN hq3 hM_self h10M_lt_ell1
  have hsq_Ico : ∀ j ∈ Finset.Ico 1 (Rparam q N M), ell q N (j + 1) ^ 2 < ell q N j :=
    fun j hj ↦ ell_succ_sq_lt_of_mem_Ico hN hq3 hM_self h10M_lt_ell1 hj
  have hanti : ∀ j ∈ Finset.Ico 1 (Rparam q N M), ell q N (j + 1) ≤ ell q N j :=
    fun j hj ↦ (lt_of_le_of_lt (Nat.le_self_pow (by norm_num) _) (hsq_Ico j hj)).le
  have hR_pos : 0 < ell q N (Rparam q N M) :=
    lt_of_le_of_lt (Nat.zero_le _)
      (pow_ten_lt_ell_of_mem_Icc hN hq3 hM_self h10M_lt_ell1 (Finset.mem_Icc.mpr ⟨hR1, le_rfl⟩))
  refine ⟨M, hM1, q, hq_prime, hq3, h10M_lt_ell1, hcut3, hR1, hsq_Ico, ?_, ?_, ?_⟩
  · exact sum_one_div_ell_Rparam_lt hN hq3 hM_self h10M_lt_ell1
  · exact primeSet_pairwiseDisjoint (by omega) hanti hR_pos
  · exact biUnion_primeSet_eq hR1 (by omega) hanti hR_pos (by linarith)

end Papers.arxiv_2412_02080
