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

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Papers.arxiv_2412_02080.Prop6

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Negative Moments of Primitive Dirichlet $L$-Functions Modulo a Prime

Completes the formalization of Peng Gao's preprint `arXiv:2412.02080v1`
(*Lower bounds for negative moments of Dirichlet $L$-functions to a fixed modulus*) under standard
Lean axioms:

1. **Simultaneous moment bounds (`exists_params_prop4_prop5_prop6`)**: for every real $k < 0$,
   there exist parameters $(N, M)$ and positive constants $(C_4, C_5, C_6)$ depending only on $k$,
   together with a modulus threshold $Q_0$, such that for every prime $q \ge Q_0$ and
   $R = \mathrm{Rparam}(q, N, M)$, Propositions \ref{Prop4}, \ref{Prop5}, and \ref{Prop6} hold
   simultaneously for the same choice of $(N, M, R)$.
2. **Main theorem (`thmlowerbound`)**: for every real $k < 0$, there exist $C > 0$ and $Q_0 \in
   \mathbb{N}$ depending only on $k$ such that for every prime $q \ge Q_0$ satisfying
   $L(\tfrac{1}{2}, \chi) \neq 0$ for all primitive Dirichlet characters $\chi \pmod q$,
   $$\sum_{\chi \pmod q}^{\star} \left|L(\tfrac{1}{2}, \chi)\right|^{2k}
     \ge C \, \phi^\star(q) (\log q)^{k^2}.$$
3. **Extended-real unconditional formulation (`thmlowerbound_ennreal`)**: interpreting
   $0^{2k} = +\infty$ in $\mathbb{R}_{\ge 0}^\infty$ for $k < 0$, the lower bound of Theorem
   \ref{thmlowerbound} holds unconditionally for every prime $q \ge Q_0$ without assuming central
   non-vanishing.
4. **Unconditional central non-vanishing and joint non-vacuity witnesses
   (`exists_isPrimitive_LFunction_half_ne_zero_of_large_prime`,
   `exists_infinite_primes_negative_moment_witness`)**: unconditionally for all sufficiently large
   primes $q$, at least one primitive Dirichlet character modulo $q$ has $L(\tfrac{1}{2}, \chi)
   \neq 0$, and infinitely many primes $q$ simultaneously inhabit the positivity of
   $\phi^\star(q)$, all three moment propositions, and the extended-real negative moment bound.

## Main declarations

- `Papers.arxiv_2412_02080.exists_params_prop4_prop5_prop6`: simultaneous parameter choice for
  Propositions \ref{Prop4}, \ref{Prop5}, and \ref{Prop6}.
- `Papers.arxiv_2412_02080.thmlowerbound`: Theorem \ref{thmlowerbound} of `arXiv:2412.02080v1`.
- `Papers.arxiv_2412_02080.thmlowerbound_ennreal`: unconditional $\mathbb{R}_{\ge 0}^\infty$
  negative moment lower bound with $0^{2k} = \top$.
- `Papers.arxiv_2412_02080.exists_isPrimitive_LFunction_half_ne_zero_of_large_prime`:
  unconditional existence of a primitive character with $L(\tfrac{1}{2}, \chi) \neq 0$ for all
  sufficiently large primes $q$.
- `Papers.arxiv_2412_02080.exists_infinite_primes_negative_moment_witness`: intended-domain
  joint non-vacuity across infinitely many prime moduli.

## Source correspondence

- `LowerBoundsNMDirichletLfcnsmodq_020.tex` (`arXiv:2412.02080v1`):
  - Section 1, Theorem `\label{thmlowerbound}` (lines 177–184):
    `Papers.arxiv_2412_02080.thmlowerbound`.
  - Section 1, post-Theorem `\ref{thmlowerbound}` $0^{2k} = +\infty$ remark (line 186):
    `Papers.arxiv_2412_02080.thmlowerbound_ennreal`.
  - Section 2.1 (`Setup`, lines 195–312):
    `Papers.arxiv_2412_02080.exists_params_prop4_prop5_prop6`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_02080

open scoped ENNReal NNReal

private lemma ell_one_and_primeCutoff_three_of_large_q {N M q : ℕ} (hN1 : 1 ≤ N) (hq : q.Prime)
    (hq_exp_ge : Nat.ceil (Real.exp (max (Real.exp (10 ^ M : ℝ))
      (((8 * (N : ℝ) + 2) ^ 2 * 2) ^ 2))) + 3 ≤ q) :
    10 ^ M < ell q N 1 ∧ 3 ≤ primeCutoff q N 1 := by
  set B : ℝ := max (Real.exp (10 ^ M : ℝ)) (((8 * (N : ℝ) + 2) ^ 2 * 2) ^ 2)
  have hq_exp : Real.exp B < (q : ℝ) := by
    have hlt : Real.exp B ≤ (⌈Real.exp B⌉₊ : ℝ) := Nat.le_ceil _
    have hq0 : (⌈Real.exp B⌉₊ : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp B⌉₊ < q)
    linarith
  have hu_gt : B < Real.log (q : ℝ) := by
    rw [← Real.log_exp B]; exact Real.log_lt_log (Real.exp_pos B) hq_exp
  have hu_exp : Real.exp (10 ^ M : ℝ) < Real.log (q : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hu_gt
  have hu_pos : 0 < Real.log (q : ℝ) := lt_trans (Real.exp_pos _) hu_exp
  have hloglog : (10 ^ M : ℝ) < Real.log (Real.log (q : ℝ)) := by
    rw [← Real.log_exp (10 ^ M : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hu_exp
  have h1 : 10 ^ M < ell q N 1 := by
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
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
  have hcut : 3 ≤ primeCutoff q N 1 := by
    have hu_ge1 : 1 ≤ Real.log (q : ℝ) := by
      have : (1 : ℝ) ≤ Real.exp (10 ^ M : ℝ) := Real.one_le_exp (by positivity)
      linarith
    have hlog3_le : (ell q N 1 : ℝ) ^ 2 * Real.log 3 ≤ Real.log (q : ℝ) := by
      have hlog_u : Real.log (Real.log (q : ℝ)) <
          4 * Real.sqrt (Real.sqrt (Real.log (q : ℝ))) := by
        set y := Real.sqrt (Real.sqrt (Real.log (q : ℝ)))
        have hy : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hu_pos)
        have hy4 : y ^ 4 = Real.log (q : ℝ) := by
          calc y ^ 4 = (Real.sqrt (Real.sqrt (Real.log (q : ℝ))) ^ 2) ^ 2 := by ring
            _ = Real.sqrt (Real.log (q : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
            _ = Real.log (q : ℝ) := Real.sq_sqrt hu_pos.le
        have hlog : Real.log (Real.log (q : ℝ)) = 4 * Real.log y := by
          rw [← hy4, Real.log_pow]; norm_num
        linarith [Real.log_le_sub_one_of_pos hy]
      have harg_nn : 0 ≤ (N : ℝ) * Real.log (Real.log (q : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg hu_ge1)
      have hell1_lt : (ell q N 1 : ℝ) <
          (8 * (N : ℝ) + 2) * Real.sqrt (Real.sqrt (Real.log (q : ℝ))) := by
        rw [ell_one]; push_cast
        have hceil_lt := Nat.ceil_lt_add_one harg_nn
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity,
          show (1 : ℝ) ≤ Real.sqrt (Real.sqrt (Real.log (q : ℝ))) from
            Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hu_ge1)]
      have hell1_sq : (ell q N 1 : ℝ) ^ 2 <
          (8 * (N : ℝ) + 2) ^ 2 * Real.sqrt (Real.log (q : ℝ)) := by
        have hsq' := pow_lt_pow_left₀ hell1_lt (Nat.cast_nonneg (ell q N 1)) (by norm_num : 2 ≠ 0)
        rwa [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)] at hsq'
      have hu_sq_bound : ((8 * (N : ℝ) + 2) ^ 2 * 2) ^ 2 < Real.log (q : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hu_gt
      have hsqrt_bound : (8 * (N : ℝ) + 2) ^ 2 * 2 ≤ Real.sqrt (Real.log (q : ℝ)) :=
        Real.le_sqrt_of_sq_le hu_sq_bound.le
      have hlog3_lt2 : Real.log 3 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq' : (27 / 10 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
          pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hsq'
        norm_num at hsq'
        linarith
      calc (ell q N 1 : ℝ) ^ 2 * Real.log 3
          ≤ ((8 * (N : ℝ) + 2) ^ 2 * Real.sqrt (Real.log (q : ℝ))) * 2 :=
            mul_le_mul hell1_sq.le hlog3_lt2.le (Real.log_nonneg (by norm_num)) (by positivity)
        _ = ((8 * (N : ℝ) + 2) ^ 2 * 2) * Real.sqrt (Real.log (q : ℝ)) := by ring
        _ ≤ Real.sqrt (Real.log (q : ℝ)) * Real.sqrt (Real.log (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hsqrt_bound (Real.sqrt_nonneg _)
        _ = Real.log (q : ℝ) := Real.mul_self_sqrt hu_pos.le
    have hell1_pos : 0 < (ell q N 1 : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h1
    have hdiv : Real.log 3 ≤ Real.log (q : ℝ) / (ell q N 1 : ℝ) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hell1_pos)).mpr (by linarith)
    have hcut_pos : 0 < primeCutoff q N 1 :=
      Real.rpow_pos_of_pos (by exact_mod_cast hq.pos) _
    rw [← Real.log_le_log_iff (by norm_num) hcut_pos, primeCutoff_def,
      Real.log_rpow (by exact_mod_cast hq.pos)]
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  exact ⟨h1, hcut⟩

/-- Simultaneous parameter-choice theorem: for any real `k < 0`, there exist `N M : ℕ`, positive
constants `C4, C5, C6`, and a prime threshold `Q₀` depending only on `k` such that for every prime
`q ≥ Q₀` with `R = Rparam q N M`, the mean-square lower bound for `curlyN`, the mixed
fourth/weight moment upper bound, and the mollified twisted second moment upper bound all hold
simultaneously for the same `(N, M, R)`. -/
theorem exists_params_prop4_prop5_prop6 {k : ℝ} (hk : k < 0) :
    ∃ N M : ℕ, ∃ C4 C5 C6 : ℝ, 0 < C4 ∧ 0 < C5 ∧ 0 < C6 ∧
      ∃ Q₀ : ℕ, ∀ {q : ℕ} [NeZero q], q.Prime → Q₀ ≤ q →
        let R := Rparam q N M
        (C4 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) ≤
          ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖curlyN q N R χ k‖ ^ 2) ∧
        (∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            ‖curlyN q N R χ k ^ 2 *
              curlyM q N R χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)‖ ^ 2 ≤
          C5 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2)) ∧
        (∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            ‖χ.LFunction (1 / 2) * curlyM q N R χ (k - 1)‖ ^ 2 ≤
          C6 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2)) := by
  let N : ℕ := max (Nat.ceil (10 * k ^ 2) + 1)
    (Nat.ceil (max (100 * (12 * (1 + |k|)) ^ 2) (2 * prop6RankinCoeff k)) + 1)
  have hN4 : Nat.ceil (10 * k ^ 2) + 1 ≤ N := le_max_left _ _
  have hN6 : Nat.ceil (max (100 * (12 * (1 + |k|)) ^ 2) (2 * prop6RankinCoeff k)) + 1 ≤ N :=
    le_max_right _ _
  have hN5 : Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) + 1 ≤ N := by
    have hmono : Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) ≤
        Nat.ceil (max (100 * (12 * (1 + |k|)) ^ 2) (2 * prop6RankinCoeff k)) :=
      Nat.ceil_mono (le_max_left _ _)
    omega
  obtain ⟨M₀, _, hM₀⟩ := exists_M_large_for_N N
  let req6 : ℝ := max (200 * (1 + |k|) + 5)
    (max (100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr)
      (max (2 * prop6RankinCoeff k * mertensBlockErr)
        (25 * (prop6SmallPrimeCut k : ℝ) * (2 + 2 * (1 + |k|) / 3))))
  let reqM : ℝ := max (10 * (2 * k ^ 2 * mertensBlockErr + k ^ 4 / 2)) req6
  let M_req : ℕ := max M₀ (max 2 (Nat.ceil reqM + 1))
  have hM2 : 2 ≤ M_req := (le_max_left 2 _).trans (le_max_right M₀ _)
  have hM_bound : ∀ x : ℝ, (10 ^ M_req : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x :=
    hM₀ M_req (le_max_left _ _)
  have hreqM : reqM ≤ (10 ^ M_req : ℝ) := by
    have h1 : Nat.ceil reqM + 1 ≤ M_req := (le_max_right 2 _).trans (le_max_right M₀ _)
    have hpow : M_req ≤ 10 ^ M_req := by
      have : ∀ m : ℕ, m ≤ 10 ^ m := fun m ↦ by
        induction m with
        | zero => norm_num
        | succ m ih =>
          have h10m : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
          rw [pow_succ']; nlinarith
      exact this M_req
    have hceil : reqM ≤ (Nat.ceil reqM : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil reqM : ℝ) ≤ (10 ^ M_req : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil reqM ≤ 10 ^ M_req)
    linarith
  have hM4 : 10 * (2 * k ^ 2 * mertensBlockErr + k ^ 4 / 2) ≤ (10 ^ M_req : ℝ) :=
    (le_max_left _ _).trans hreqM
  have hM6 : req6 ≤ (10 ^ M_req : ℝ) := (le_max_right _ _).trans hreqM
  have hM5 : 100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr ≤ (10 ^ M_req : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hM6
  let C4 : ℝ := (1 / 2 : ℝ) *
    Real.exp (-2 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ -
      k ^ 2 * ((10 ^ M_req : ℝ) / (N : ℝ) + mertensBlockErr) - k ^ 4 / 2)
  let C5 : ℝ := 2 * Real.exp (20 * (1 - Real.exp (-1 : ℝ))⁻¹ +
    2 * (1 - Real.exp (-2 : ℝ))⁻¹ + k ^ 2 * mertensBlockErr)
  let C6 : ℝ := prop6Const k N M_req
  let B : ℝ := max (Real.exp (10 ^ M_req : ℝ)) (((8 * (N : ℝ) + 2) ^ 2 * 2) ^ 2)
  let Q₀ : ℕ := max (⌈Real.exp B⌉₊ + 3) (⌈prop6ErrThreshold k⌉₊ + 1)
  refine ⟨N, M_req, C4, C5, C6, by positivity, by positivity, prop6Const_pos k N M_req,
    Q₀, fun {q} _ hq hqQ ↦ ?_⟩
  have hq3 : 3 ≤ q := by omega
  have hq_tw : prop6ErrThreshold k ≤ (q : ℝ) := by
    have h1 := Nat.le_ceil (prop6ErrThreshold k)
    have h2 : (⌈prop6ErrThreshold k⌉₊ : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (by omega : ⌈prop6ErrThreshold k⌉₊ ≤ q)
    linarith
  obtain ⟨h1, hcut3⟩ := ell_one_and_primeCutoff_three_of_large_q (M := M_req)
    (by omega : 1 ≤ N) hq ((le_max_left _ _).trans hqQ)
  have hcut2 : 2 ≤ primeCutoff q N 1 := by linarith
  exact ⟨(prop4_of_params hN4 hM2 hM4 hM_bound hq hq3 h1 hcut3).2,
    (prop5_of_params hk hN5 hM5 hM2 hM_bound hq hq3 h1 hcut2).2,
    (prop6_of_params hk hN6 hM6 hM2 hM_bound hq hq3 h1 hcut2 hq_tw).2⟩

/-- Lower bound for negative moments of central values of primitive Dirichlet $L$-functions modulo a
prime: for any real `k < 0`, there exist `C > 0` and `Q₀ : ℕ` depending only on `k` such that for
every prime `q ≥ Q₀` satisfying `χ.LFunction (1 / 2) ≠ 0` for all primitive `χ : DirichletCharacter
ℂ q`,
$$\sum_{\chi \pmod q}^{\star} |L(\tfrac{1}{2}, \chi)|^{2k}
  \ge C \, \phi^\star(q) (\log q)^{k^2}.$$ -/
theorem thmlowerbound {k : ℝ} (hk : k < 0) :
    ∃ C > 0, ∃ Q₀ : ℕ, ∀ {q : ℕ} [NeZero q], q.Prime → Q₀ ≤ q →
      (∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ.LFunction (1 / 2) ≠ 0) →
      C * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) ≤
        ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖χ.LFunction (1 / 2)‖ ^ (2 * k) := by
  obtain ⟨N, M, C4, C5, C6, hC4, hC5, hC6, Q₀, hprops⟩ := exists_params_prop4_prop5_prop6 hk
  obtain ⟨C, hC, hded⟩ := exists_thmlowerbound_of_props hk hC4 hC5 hC6
  refine ⟨C, hC, Q₀, fun {q} _ hq hqQ hL ↦ ?_⟩
  obtain ⟨h4, h5, h6⟩ := hprops hq hqQ
  exact hded q N (Rparam q N M) hL h4 h5 h6

/-- Unconditional extended-real (`ℝ≥0∞`) lower bound for negative moments of central values of
primitive Dirichlet $L$-functions modulo a prime: interpreting `0 ^ (2 * k) = ⊤` for `k < 0`, for
every real `k < 0` there exist `C > 0` and `Q₀ : ℕ` depending only on `k` such that for every prime
`q ≥ Q₀`,
$$C \, \phi^\star(q) (\log q)^{k^2}
  \le \sum_{\chi \pmod q}^{\star} \|L(\tfrac{1}{2}, \chi)\|_{\ge 0}^{2k}$$
in `ℝ≥0∞` without assuming central non-vanishing. -/
theorem thmlowerbound_ennreal {k : ℝ} (hk : k < 0) :
    ∃ C > 0, ∃ Q₀ : ℕ, ∀ {q : ℕ} [NeZero q], q.Prime → Q₀ ≤ q →
      ENNReal.ofReal C * (DirichletCharacter.primitiveCard ℂ q : ℝ≥0∞) *
          ENNReal.ofReal (Real.log (q : ℝ)) ^ (k ^ 2) ≤
        ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          (‖χ.LFunction (1 / 2)‖₊ : ℝ≥0∞) ^ (2 * k) := by
  obtain ⟨C, hC, Q₀, hthm⟩ := thmlowerbound hk
  refine ⟨C, hC, max Q₀ 3, fun {q} _ hq hqQ ↦ ?_⟩
  classical
  by_cases hzero : ∃ χ ∈ DirichletCharacter.primitiveFinset ℂ q, χ.LFunction (1 / 2) = 0
  · rcases hzero with ⟨χ₀, hχ₀, hz⟩
    have htop : (‖χ₀.LFunction (1 / 2)‖₊ : ℝ≥0∞) ^ (2 * k) = ⊤ := by
      rw [hz, nnNorm_zero, ENNReal.coe_zero, ENNReal.zero_rpow_of_neg (by linarith : 2 * k < 0)]
    have hle_sum : (‖χ₀.LFunction (1 / 2)‖₊ : ℝ≥0∞) ^ (2 * k) ≤
        ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          (‖χ.LFunction (1 / 2)‖₊ : ℝ≥0∞) ^ (2 * k) :=
      Finset.single_le_sum
        (f := fun χ : DirichletCharacter ℂ q ↦ (‖χ.LFunction (1 / 2)‖₊ : ℝ≥0∞) ^ (2 * k))
        (fun _ _ ↦ zero_le) hχ₀
    rw [htop, top_le_iff] at hle_sum
    rw [hle_sum]
    exact le_top
  · push Not at hzero
    have hL : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ.LFunction (1 / 2) ≠ 0 :=
      fun χ hχ ↦ hzero χ (DirichletCharacter.mem_primitiveFinset_iff.mpr hχ)
    have hqQ₀ : Q₀ ≤ q := (le_max_left Q₀ 3).trans hqQ
    have hq3 : 3 ≤ q := (le_max_right Q₀ 3).trans hqQ
    have hreal := hthm hq hqQ₀ hL
    have hle := ENNReal.ofReal_le_ofReal hreal
    have hlog_pos : 0 < Real.log (q : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    have hlhs : ENNReal.ofReal
          (C * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2)) =
        ENNReal.ofReal C * (DirichletCharacter.primitiveCard ℂ q : ℝ≥0∞) *
          ENNReal.ofReal (Real.log (q : ℝ)) ^ (k ^ 2) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hC.le (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul hC.le, ENNReal.ofReal_natCast,
        ENNReal.ofReal_rpow_of_pos hlog_pos]
    have hrhs : ENNReal.ofReal
          (∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖χ.LFunction (1 / 2)‖ ^ (2 * k)) =
        ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          (‖χ.LFunction (1 / 2)‖₊ : ℝ≥0∞) ^ (2 * k) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
      refine Finset.sum_congr rfl fun χ hχ ↦ ?_
      have hpos : 0 < ‖χ.LFunction (1 / 2)‖ := norm_pos_iff.mpr (hzero χ hχ)
      rw [← ENNReal.ofReal_rpow_of_pos hpos, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    rwa [hlhs, hrhs] at hle

/-- Unconditional central non-vanishing for at least one primitive character modulo every
sufficiently large prime `q`, deduced from the second moment asymptotic at polynomial length
`L = 1`. -/
theorem exists_isPrimitive_LFunction_half_ne_zero_of_large_prime :
    ∃ Q₁ : ℕ, ∀ {q : ℕ} [NeZero q], q.Prime → Q₁ ≤ q →
      ∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧ χ.LFunction (1 / 2) ≠ 0 := by
  obtain ⟨hC_pos, hasymp⟩ := twistedErrConst_pos_and_spec
  let R_thr : ℝ := max (Real.exp (1 + |twistedCMain.re|))
    ((4 * twistedErrConst + 1) ^ (20 : ℕ))
  let Q₁ : ℕ := max 3 (⌈R_thr⌉₊ + 1)
  refine ⟨Q₁, fun {q} _ hq hqQ ↦ ?_⟩
  have : Fact q.Prime := ⟨hq⟩
  have hq3 : 3 ≤ q := (le_max_left 3 _).trans hqQ
  have hq_gt : R_thr < (q : ℝ) := by
    have h1 := Nat.le_ceil R_thr
    have h2 : (⌈R_thr⌉₊ : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : ⌈R_thr⌉₊ < q)
    linarith
  have hL1 : ((1 : ℕ) : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) := by
    simpa using Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ q) (by norm_num)
  have hbd := hasymp q 1 hq3 hL1 (fun m ↦ if m = 1 then 1 else 0)
  simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, map_one, mul_one, one_mul,
    Nat.gcd_self, Nat.cast_one, one_pow, Real.sqrt_one, div_one, Complex.ofReal_one, norm_one]
    at hbd
  rw [star_one, one_mul, ← Complex.ofReal_sum] at hbd
  have hre_bd : |(∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖χ.LFunction (1 / 2)‖ ^ 2) -
      (q.totient : ℝ) * (Real.log (q : ℝ) + twistedCMain.re)| ≤
      twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) := by
    have hre := (Complex.abs_re_le_norm _).trans hbd
    simpa only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re] using hre
  have hlog_ge : 1 ≤ Real.log (q : ℝ) + twistedCMain.re := by
    have hexp_lt : Real.exp (1 + |twistedCMain.re|) < (q : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hq_gt
    have hlog_gt : 1 + |twistedCMain.re| < Real.log (q : ℝ) := by
      rw [← Real.log_exp (1 + |twistedCMain.re|)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    linarith [neg_abs_le twistedCMain.re]
  have htot_ge : (q : ℝ) / 2 ≤ (q.totient : ℝ) := by
    rw [Nat.totient_prime hq, Nat.cast_sub (by omega : 1 ≤ q)]
    have hq3' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    push_cast; linarith
  have hq20 : 4 * twistedErrConst + 1 < (q : ℝ) ^ (1 / 20 : ℝ) := by
    have hpow : (4 * twistedErrConst + 1) ^ (20 : ℕ) < (q : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hq_gt
    have h1 := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 1 / 20)
    rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by positivity)] at h1
    push_cast at h1
    rwa [show (20 : ℝ) * (1 / 20 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have herr_lt : twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) < (q : ℝ) / 2 := by
    have hq_pos : 0 < (q : ℝ) := by positivity
    have hsplit : (q : ℝ) = (q : ℝ) ^ (1 / 20 : ℝ) * (q : ℝ) ^ (19 / 20 : ℝ) := by
      rw [← Real.rpow_add hq_pos, show (1 / 20 : ℝ) + 19 / 20 = 1 by norm_num, Real.rpow_one]
    have hq19_pos : 0 < (q : ℝ) ^ (19 / 20 : ℝ) := by positivity
    have hmul : (2 * twistedErrConst) * (q : ℝ) ^ (19 / 20 : ℝ) <
        (q : ℝ) ^ (1 / 20 : ℝ) * (q : ℝ) ^ (19 / 20 : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) hq19_pos
    linarith [hsplit]
  have hmain_ge : (q : ℝ) / 2 ≤ (q.totient : ℝ) * (Real.log (q : ℝ) + twistedCMain.re) := by
    calc (q : ℝ) / 2 = ((q : ℝ) / 2) * 1 := (mul_one _).symm
      _ ≤ (q.totient : ℝ) * (Real.log (q : ℝ) + twistedCMain.re) :=
          mul_le_mul htot_ge hlog_ge zero_le_one (Nat.cast_nonneg _)
  have hsum_pos : 0 < ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖χ.LFunction (1 / 2)‖ ^ 2 := by
    linarith [(abs_le.mp hre_bd).1]
  obtain ⟨χ, hχ_mem, hχ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
  exact ⟨χ, DirichletCharacter.mem_primitiveFinset_iff.mp hχ_mem,
    fun hz ↦ hχ_ne (by rw [hz, norm_zero, sq, zero_mul])⟩

/-- Joint intended-domain non-vacuity witness across infinitely many prime moduli: for every
`k < 0` and every lower bound `Q : ℕ`, there exist `q ≥ Q` prime (`3 ≤ q`) with positive primitive
character count `0 < primitiveCard ℂ q`, at least one primitive character satisfying
`χ.LFunction (1 / 2) ≠ 0`, and positive parameters/constants witnessing the three moment bounds and
the extended-real negative moment lower bound simultaneously. -/
theorem exists_infinite_primes_negative_moment_witness {k : ℝ} (hk : k < 0) (Q : ℕ) :
    ∃ (q : ℕ), Q ≤ q ∧ ∃ (hq : q.Prime), 3 ≤ q ∧
      let _ : NeZero q := ⟨hq.ne_zero⟩
      0 < DirichletCharacter.primitiveCard ℂ q ∧
      (∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧ χ.LFunction (1 / 2) ≠ 0) ∧
      ∃ (N M : ℕ) (C C4 C5 C6 : ℝ), 0 < C ∧ 0 < C4 ∧ 0 < C5 ∧ 0 < C6 ∧
        let R := Rparam q N M
        (C4 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) ≤
          ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q, ‖curlyN q N R χ k‖ ^ 2) ∧
        (∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            ‖curlyN q N R χ k ^ 2 *
              curlyM q N R χ (1 - k) ^ ((-k / (1 - k) : ℝ) : ℂ)‖ ^ 2 ≤
          C5 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2)) ∧
        (∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            ‖χ.LFunction (1 / 2) * curlyM q N R χ (k - 1)‖ ^ 2 ≤
          C6 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2)) ∧
        0 < ENNReal.ofReal C * (DirichletCharacter.primitiveCard ℂ q : ℝ≥0∞) *
          ENNReal.ofReal (Real.log (q : ℝ)) ^ (k ^ 2) ∧
        ENNReal.ofReal C * (DirichletCharacter.primitiveCard ℂ q : ℝ≥0∞) *
            ENNReal.ofReal (Real.log (q : ℝ)) ^ (k ^ 2) ≤
          ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            (‖χ.LFunction (1 / 2)‖₊ : ℝ≥0∞) ^ (2 * k) := by
  obtain ⟨N, M, C4, C5, C6, hC4, hC5, hC6, Q₀, hprops⟩ := exists_params_prop4_prop5_prop6 hk
  obtain ⟨C, hC, Q_enn, henn⟩ := thmlowerbound_ennreal hk
  obtain ⟨Q₁, hnv⟩ := exists_isPrimitive_LFunction_half_ne_zero_of_large_prime
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (max (max Q 3) (max Q₀ (max Q_enn Q₁)))
  have hQ : Q ≤ q := ((le_max_left Q 3).trans (le_max_left _ _)).trans hq_ge
  have hq3 : 3 ≤ q := ((le_max_right Q 3).trans (le_max_left _ _)).trans hq_ge
  have hQ₀ : Q₀ ≤ q := ((le_max_left Q₀ _).trans (le_max_right _ _)).trans hq_ge
  have hQ_enn : Q_enn ≤ q :=
    ((le_max_left Q_enn Q₁).trans ((le_max_right Q₀ _).trans (le_max_right _ _))).trans hq_ge
  have hQ₁ : Q₁ ≤ q :=
    ((le_max_right Q_enn Q₁).trans ((le_max_right Q₀ _).trans (le_max_right _ _))).trans hq_ge
  let _ : NeZero q := ⟨hq.ne_zero⟩
  have hprim_pos : 0 < DirichletCharacter.primitiveCard ℂ q := by
    rw [DirichletCharacter.primitiveCard_complex_prime hq]
    omega
  obtain ⟨h4, h5, h6⟩ := hprops hq hQ₀
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hlhs_pos : 0 < ENNReal.ofReal C * (DirichletCharacter.primitiveCard ℂ q : ℝ≥0∞) *
      ENNReal.ofReal (Real.log (q : ℝ)) ^ (k ^ 2) := by
    have hlhs_eq : ENNReal.ofReal
          (C * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2)) =
        ENNReal.ofReal C * (DirichletCharacter.primitiveCard ℂ q : ℝ≥0∞) *
          ENNReal.ofReal (Real.log (q : ℝ)) ^ (k ^ 2) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hC.le (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul hC.le, ENNReal.ofReal_natCast,
        ENNReal.ofReal_rpow_of_pos hlog_pos]
    rw [← hlhs_eq]
    have hcard_pos : (0 : ℝ) < (DirichletCharacter.primitiveCard ℂ q : ℝ) :=
      Nat.cast_pos.mpr hprim_pos
    exact ENNReal.ofReal_pos.mpr (by positivity)
  exact ⟨q, hQ, hq, hq3, hprim_pos, hnv hq hQ₁, N, M, C, C4, C5, C6,
    hC, hC4, hC5, hC6, h4, h5, h6, hlhs_pos, henn hq hQ_enn⟩

end Papers.arxiv_2412_02080
