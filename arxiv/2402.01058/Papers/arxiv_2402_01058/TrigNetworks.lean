module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shakil Rafi, Joshua Lee Padgett, Ukash
   Nakarmi, "Towards an Algebraic Framework For Approximating Functions Using Neural Network
   Polynomials", arXiv:2402.01058 (v1), https://arxiv.org/abs/2402.01058. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01058.PowerPoly
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cosine and Sine Neural Networks

Formalizes Section 2.8 and Appendix A.4 (lines 598–615 and 1925–2066) of Rafi, Padgett, and
Nakarmi (`arXiv:2402.01058v1`, `main.tex`) under standard Lean
axioms:
- `cosTaylor` and its Lagrange Taylor remainder bound `abs_cos_sub_cosTaylor_le` (and
  `abs_cos_sub_cosTaylor_le_of_mem_Icc` on `[a, b] ⊆ [0, ∞)`),
- `csnSummand` and `csnNet` (`\mathsf{Csn}_n^{q,\varepsilon}`), all four items of
  Lemma `\label{sne_properties}` (lines 1927–1951), the linear rate `O(\varepsilon)`
  (`isBigO_csnNet_sub_cosTaylor`), counterexample `not_isBigO_csnNet_one_sub_cosTaylor` refuting
  `O(\varepsilon^{2q(2n-1)})`, and the repaired unlabelled cosine accuracy lemma (lines 1992–2015)
  with counterexample `cos_taylor_degree_erratum_counterexample` to the `b^{n+1}/(n+1)!` remainder,
- `sneNet` (`\mathsf{Sne}_n^{q,\varepsilon}`) and `sinTaylor`, all four items of
  Lemma `\label{csn_properties}` (lines 2019–2047), the linear rate `O(\varepsilon)`
  (`isBigO_sneNet_sub_sinTaylor`), counterexample `not_isBigO_sneNet_one_sub_sinTaylor`, and the
  repaired sine accuracy lemma (`\label{sin_diff}`, lines 2049–2065) with counterexample
  `sin_diff_n_zero_counterexample`.

## Main declarations

- `Papers.arxiv_2402_01058.cosTaylor`, `Papers.arxiv_2402_01058.abs_cos_sub_cosTaylor_le`,
  `Papers.arxiv_2402_01058.abs_cos_sub_cosTaylor_le_of_mem_Icc`.
- `Papers.arxiv_2402_01058.csnSummand`, `Papers.arxiv_2402_01058.csnNet`,
  `Papers.arxiv_2402_01058.evalScalar_csnNet`,
  `Papers.arxiv_2402_01058.continuous_evalScalar_csnNet`,
  `Papers.arxiv_2402_01058.length_csnNet_le_max`, `Papers.arxiv_2402_01058.length_csnNet_le`,
  `Papers.arxiv_2402_01058.maxHiddenWidth_csnNet_le`,
  `Papers.arxiv_2402_01058.paramCount_csnNet_zero`,
  `Papers.arxiv_2402_01058.paramCount_csnNet_le_max`,
  `Papers.arxiv_2402_01058.paramCount_csnNet_le`,
  `Papers.arxiv_2402_01058.abs_cosTaylor_sub_evalScalar_csnNet_le`,
  `Papers.arxiv_2402_01058.abs_cosTaylor_sub_evalScalar_csnNet_le_of_le_one`,
  `Papers.arxiv_2402_01058.isBigO_csnNet_sub_cosTaylor`,
  `Papers.arxiv_2402_01058.abs_cos_sub_evalScalar_csnNet_le`,
  `Papers.arxiv_2402_01058.abs_cos_sub_evalScalar_csnNet_le_of_le_one`.
- `Papers.arxiv_2402_01058.sneNet`, `Papers.arxiv_2402_01058.sinTaylor`,
  `Papers.arxiv_2402_01058.dims_sneNet`, `Papers.arxiv_2402_01058.evalScalar_sneNet`,
  `Papers.arxiv_2402_01058.continuous_evalScalar_sneNet`,
  `Papers.arxiv_2402_01058.length_sneNet_le_max`, `Papers.arxiv_2402_01058.length_sneNet_le`,
  `Papers.arxiv_2402_01058.paramCount_sneNet_zero`,
  `Papers.arxiv_2402_01058.paramCount_sneNet_le_max`,
  `Papers.arxiv_2402_01058.paramCount_sneNet_le`,
  `Papers.arxiv_2402_01058.abs_sinTaylor_sub_evalScalar_sneNet_le`,
  `Papers.arxiv_2402_01058.abs_sinTaylor_sub_evalScalar_sneNet_le_of_le_one`,
  `Papers.arxiv_2402_01058.isBigO_sneNet_sub_sinTaylor`,
  `Papers.arxiv_2402_01058.abs_sin_sub_cosTaylor_shift_le`,
  `Papers.arxiv_2402_01058.abs_sin_sub_evalScalar_sneNet_le`,
  `Papers.arxiv_2402_01058.abs_sin_sub_evalScalar_sneNet_le_of_le_one`.

## Formalization Notes

- Definition `\label{def:csn}` (line 602) writes `\max_i \{\dep(\pwr_i)\}` in the tunneling
  depth subscript for summand `\pwr_{2i}`, whereas the maximum depth over `0 ≤ i ≤ n` is
  `\dep(\pwr_{2n})` (line 1981). Definition `\label{def:sne}` (line 608) omits the subscript
  `n` on `\csn_n^{q,\varepsilon}` in the display equation.
- Lemma `\label{sne_properties}` (lines 1927–1951, for `csnNet`) and Lemma `\label{csn_properties}`
  (lines 2019–2047, for `sneNet`) have swapped LaTeX labels; both omit `max 0` on
  `\log_2(\varepsilon^{-1})` for `\varepsilon > 1`, omit the `\varepsilon` factor multiplying
  `|x|^q + \mathfrak{p}_{2i-1}^q` in item (4), and claim `O(\varepsilon^{2q(2n-1)})` instead of
  `O(\varepsilon)` (`not_isBigO_csnNet_one_sub_cosTaylor`, `not_isBigO_sneNet_one_sub_sinTaylor`).
- The unlabelled cosine accuracy lemma (lines 1992–2015) writes Taylor remainder
  `b^{n+1}/(n+1)!` instead of `b^{2n+2}/(2n+2)!` (`cos_taylor_degree_erratum_counterexample`),
  omits `|...|` on `(-1)^i/(2i)!` in line 1995, and writes index `n - 1` instead of `2i - 1`.
- Lemma `\label{csn_properties}` item (4) (line 2033) and Lemma `\label{sin_diff}` (lines
  2053–2054) write `\pwr_{i-1}`, `\mathfrak{p}_{i-1}(x)`, and `|x|^q` instead of `\pwr_{2i-1}`,
  `\mathfrak{p}_{2i-1}(x - \pi/2)`, and `|x - \pi/2|^q`, and `\label{sin_diff}` writes Taylor
  remainder `b^{n+1}/(n+1)!` around `0` instead of `|x - \pi/2|^{2n+2}/(2n+2)!` around `\pi/2`
  (`sin_diff_n_zero_counterexample`).
-/

public section

namespace Papers.arxiv_2402_01058

open NeuralNetwork NeuralNetwork.ANN Set

/-! ### Cosine Taylor Polynomial and Lagrange Remainder -/

/-- Degree-`2n` Maclaurin polynomial of `Real.cos`:
`∑ i : Fin (n + 1), ((-1 : ℝ) ^ i.val / ((2 * i.val).factorial : ℝ)) * x ^ (2 * i.val)`. -/
noncomputable def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), ((-1 : ℝ) ^ i.val / ((2 * i.val).factorial : ℝ)) * x ^ (2 * i.val)

lemma cosTaylor_def (n : ℕ) (x : ℝ) :
    cosTaylor n x =
      ∑ i : Fin (n + 1), ((-1 : ℝ) ^ i.val / ((2 * i.val).factorial : ℝ)) * x ^ (2 * i.val) := by
  rfl

@[simp, grind =] lemma cosTaylor_zero (x : ℝ) : cosTaylor 0 x = 1 := by
  simp [cosTaylor_def]

@[simp, grind =] lemma cosTaylor_apply_zero (n : ℕ) : cosTaylor n 0 = 1 := by
  rw [cosTaylor_def, Fin.sum_univ_succ]
  simp

lemma cosTaylor_succ (n : ℕ) (x : ℝ) :
    cosTaylor (n + 1) x =
      cosTaylor n x + ((-1 : ℝ) ^ (n + 1) / ((2 * (n + 1)).factorial : ℝ)) * x ^ (2 * (n + 1)) := by
  rw [cosTaylor_def, cosTaylor_def, Fin.sum_univ_castSucc]
  simp

private lemma cosTaylor_eq_taylorWithinEval {x : ℝ} (hx : x ≠ 0) :
    ∀ n : ℕ, cosTaylor n x = taylorWithinEval Real.cos (2 * n + 1) (uIcc 0 x) 0 x
  | 0 => by
    have hlt : min (0 : ℝ) x < max 0 x := min_lt_max.mpr hx.symm
    have h0 : (0 : ℝ) ∈ Icc (min 0 x) (max 0 x) := left_mem_uIcc
    rw [cosTaylor_zero, taylorWithinEval_succ, taylor_within_zero_eval, Real.cos_zero,
      show uIcc (0 : ℝ) x = Icc (min 0 x) (max 0 x) from rfl,
      Real.iteratedDerivWithin_cos_Icc 1 hlt h0]
    have hd1 : iteratedDeriv 1 Real.cos 0 = 0 := by
      simp
    rw [hd1]
    simp
  | m + 1 => by
    have hlt : min (0 : ℝ) x < max 0 x := min_lt_max.mpr hx.symm
    have h0 : (0 : ℝ) ∈ Icc (min 0 x) (max 0 x) := left_mem_uIcc
    have ih := cosTaylor_eq_taylorWithinEval hx m
    rw [cosTaylor_succ,
      show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      taylorWithinEval_succ, taylorWithinEval_succ, ← ih,
      show uIcc (0 : ℝ) x = Icc (min 0 x) (max 0 x) from rfl,
      Real.iteratedDerivWithin_cos_Icc ((2 * m + 1) + 1) hlt h0,
      Real.iteratedDerivWithin_cos_Icc ((2 * m + 1) + 1 + 1) hlt h0]
    have hde : iteratedDeriv ((2 * m + 1) + 1) Real.cos 0 = (-1 : ℝ) ^ (m + 1) := by
      rw [show (2 * m + 1) + 1 = 2 * (m + 1) by omega]
      simp [Real.iteratedDeriv_even_cos]
    have hdo : iteratedDeriv ((2 * m + 1) + 1 + 1) Real.cos 0 = 0 := by
      rw [show (2 * m + 1) + 1 + 1 = 2 * (m + 1) + 1 by omega]
      simp
    rw [hde, hdo]
    simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
    congr 1
    have hfac : ((2 * (m + 1)).factorial : ℝ) =
        ((2 * m + 1 : ℕ) + 1 : ℝ) * ((2 * m + 1).factorial : ℝ) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
    have hpow : (2 * m + 1) + 1 = 2 * (m + 1) := by omega
    rw [hfac, hpow, div_eq_mul_inv]
    push_cast
    ring

/-- Lagrange remainder bound for the degree-`2n` Maclaurin polynomial `cosTaylor n x` of
`Real.cos`: `|Real.cos x - cosTaylor n x| ≤ |x| ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ)`. -/
theorem abs_cos_sub_cosTaylor_le (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x| ≤ |x| ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Real.cos_zero, cosTaylor_apply_zero, sub_self, abs_zero]
    positivity
  · obtain ⟨x', _, hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := Real.cos)
      (x₀ := 0) (x := x) (n := 2 * n + 1) hx.symm Real.contDiff_cos.contDiffOn
    rw [cosTaylor_eq_taylorWithinEval hx n, hx',
      show (2 * n + 1) + 1 = 2 * n + 2 by omega, sub_zero, abs_div, abs_mul, abs_pow,
      show |((2 * n + 2).factorial : ℝ)| = ((2 * n + 2).factorial : ℝ) from
        abs_of_nonneg (Nat.cast_nonneg _)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc |iteratedDeriv (2 * n + 2) Real.cos x'| * |x| ^ (2 * n + 2)
        ≤ 1 * |x| ^ (2 * n + 2) :=
          mul_le_mul_of_nonneg_right (Real.abs_iteratedDeriv_cos_le_one (2 * n + 2) x')
            (by positivity)
      _ = |x| ^ (2 * n + 2) := one_mul _

/-- Uniform Taylor remainder bound for `cosTaylor n x` on `[a, b] ⊆ [0, ∞)`:
`|Real.cos x - cosTaylor n x| ≤ b ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ)`. -/
theorem abs_cos_sub_cosTaylor_le_of_mem_Icc {n : ℕ} {a b x : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Set.Icc a b) :
    |Real.cos x - cosTaylor n x| ≤ b ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) := by
  refine (abs_cos_sub_cosTaylor_le n x).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hx0 : 0 ≤ x := ha.trans hx.1
  rw [abs_of_nonneg hx0]
  exact pow_le_pow_left₀ hx0 hx.2 (2 * n + 2)

/-! ### Cosine Neural Network `csnNet` and Properties -/

/-- The `i`-th summand `((-1)^i / (2i)!) ▷ (Tun_{L + 1 - D(Pwr_{2i})} • Pwr_{2i})` of
`csnNet q ε n`, padded to the maximum power-network depth `L = (pwrNet q ε (2 * n)).length`. -/
noncomputable def csnSummand (q ε : ℝ) (n : ℕ) (i : Fin (n + 1)) : ANN :=
  scalarLeftMul ((-1 : ℝ) ^ i.val / ((2 * i.val).factorial : ℝ))
    (padScalarANN (pwrNet q ε (2 * n)).length (pwrNet q ε (2 * i.val))
      (outDim_pwrNet q ε (2 * i.val)))

lemma csnSummand_def (q ε : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    csnSummand q ε n i =
      scalarLeftMul ((-1 : ℝ) ^ i.val / ((2 * i.val).factorial : ℝ))
        (padScalarANN (pwrNet q ε (2 * n)).length (pwrNet q ε (2 * i.val))
          (outDim_pwrNet q ε (2 * i.val))) := by
  rfl

@[simp, grind =] lemma inDim_csnSummand (q ε : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    (csnSummand q ε n i).inDim = 1 := by
  rw [csnSummand_def, inDim_scalarLeftMul, inDim_padScalarANN, inDim_pwrNet]

@[simp, grind =] lemma outDim_csnSummand (q ε : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    (csnSummand q ε n i).outDim = 1 := by
  rw [csnSummand_def, outDim_scalarLeftMul, outDim_padScalarANN]

@[simp, grind =] lemma length_csnSummand (q ε : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    (csnSummand q ε n i).length = (pwrNet q ε (2 * n)).length := by
  rw [csnSummand_def, length_scalarLeftMul,
    length_padScalarANN _ _ _ (length_pwrNet_mono (by omega))]

@[simp, grind =] theorem evalScalar_csnSummand (q ε : ℝ) (n : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    evalScalar (csnSummand q ε n i) relu (inDim_csnSummand q ε n i)
        (outDim_csnSummand q ε n i) x =
      ((-1 : ℝ) ^ i.val / ((2 * i.val).factorial : ℝ)) *
        evalScalar (pwrNet q ε (2 * i.val)) relu
          (inDim_pwrNet q ε (2 * i.val)) (outDim_pwrNet q ε (2 * i.val)) x := by
  change evalScalar (scalarLeftMul ((-1 : ℝ) ^ i.val / ((2 * i.val).factorial : ℝ))
      (padScalarANN (pwrNet q ε (2 * n)).length (pwrNet q ε (2 * i.val))
        (outDim_pwrNet q ε (2 * i.val))))
    relu (inDim_csnSummand q ε n i) (outDim_csnSummand q ε n i) x = _
  rw [evalScalar_scalarLeftMul _ _ (by simp) (by simp), evalScalar_padScalarANN]

/-- Cosine neural network `\mathsf{Csn}_n^{q,\varepsilon}` approximating `Real.cos` on `ℝ`. -/
noncomputable def csnNet (q ε : ℝ) (n : ℕ) : ANN :=
  sameDepthSum (pwrNet q ε (2 * n)).length 1 1 (csnSummand q ε n)
    (length_csnSummand q ε n) (inDim_csnSummand q ε n) (outDim_csnSummand q ε n)

lemma csnNet_def (q ε : ℝ) (n : ℕ) :
    csnNet q ε n =
      sameDepthSum (pwrNet q ε (2 * n)).length 1 1 (csnSummand q ε n)
        (length_csnSummand q ε n) (inDim_csnSummand q ε n) (outDim_csnSummand q ε n) := by
  rfl

@[simp, grind =] lemma inDim_csnNet (q ε : ℝ) (n : ℕ) : (csnNet q ε n).inDim = 1 := by rfl

@[simp, grind =] lemma outDim_csnNet (q ε : ℝ) (n : ℕ) : (csnNet q ε n).outDim = 1 := by rfl

/-- Exact depth of `csnNet q ε n`: equals `(pwrNet q ε (2 * n)).length`. -/
@[simp, grind =] theorem length_csnNet (q ε : ℝ) (n : ℕ) :
    (csnNet q ε n).length = (pwrNet q ε (2 * n)).length :=
  length_sameDepthSum (pwrNet q ε (2 * n)).one_le_length 1 1 _ _ _ _

/-- Exact scalar ReLU evaluation of `csnNet q ε n`. -/
@[simp, grind =] theorem evalScalar_csnNet (q ε : ℝ) (n : ℕ) (x : ℝ) :
    evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x =
      ∑ i : Fin (n + 1), ((-1 : ℝ) ^ i.val / ((2 * i.val).factorial : ℝ)) *
        evalScalar (pwrNet q ε (2 * i.val)) relu
          (inDim_pwrNet q ε (2 * i.val)) (outDim_pwrNet q ε (2 * i.val)) x := by
  rw [evalScalar_apply]
  have hS : (csnNet q ε n).realizeAt relu
      (inDim_csnNet q ε n) (outDim_csnNet q ε n) (fun _ ↦ x) =
      ∑ i : Fin (n + 1), (csnSummand q ε n i).realizeAt relu
        (inDim_csnSummand q ε n i) (outDim_csnSummand q ε n i) (fun _ ↦ x) := by
    change (sameDepthSum (pwrNet q ε (2 * n)).length 1 1 (csnSummand q ε n)
        (length_csnSummand q ε n) (inDim_csnSummand q ε n)
        (outDim_csnSummand q ε n)).realizeAt relu
        (inDim_sameDepthSum _ _ _ _ _ _ _) (outDim_sameDepthSum _ _ _ _ _ _ _) (fun _ ↦ x) = _
    exact realizeAt_sameDepthSum _ 1 1 _ _ _ _ relu _ _ (fun _ ↦ x)
  have h0 := congrFun hS 0
  rw [Finset.sum_apply] at h0
  refine h0.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simpa only [← evalScalar_apply] using evalScalar_csnSummand q ε n i x

/-- Item (1) of `\label{sne_properties}`: continuity of `evalScalar (csnNet q ε n) relu` on `ℝ`. -/
theorem continuous_evalScalar_csnNet (q ε : ℝ) (n : ℕ) :
    Continuous (evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n)) :=
  continuous_evalScalar (csnNet q ε n) continuous_relu (inDim_csnNet q ε n) (outDim_csnNet q ε n)

/-- Item (2) of `\label{sne_properties}` (all `0 < ε`): depth upper bound for `csnNet q ε n`. -/
theorem length_csnNet_le_max {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (n : ℕ) :
    ((csnNet q ε n).length : ℝ) ≤
      if n = 0 then 1
      else (2 * (n : ℝ)) * ((q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q) - 1) + 1 := by
  rw [length_csnNet]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn]
    have h := length_pwrNet_le_max hε hq (2 * n)
    push_cast at h
    exact h

/-- Item (2) of `\label{sne_properties}` (`0 < ε ≤ 1`): depth upper bound for `csnNet q ε n`. -/
theorem length_csnNet_le {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 < q) (n : ℕ) :
    ((csnNet q ε n).length : ℝ) ≤
      if n = 0 then 1
      else (2 * (n : ℝ)) * ((q / (q - 2)) * (Real.logb 2 (ε⁻¹) + q) - 1) + 1 := by
  have h := length_csnNet_le_max hε hq n
  rwa [max_eq_right (Real.logb_nonneg (by norm_num) ((one_le_inv₀ hε).mpr hε1))] at h

private lemma dimAt_csnSummand_of_lt {q ε : ℝ} {n k : ℕ}
    (hkL : k < (pwrNet q ε (2 * n)).length) (i : Fin (n + 1)) :
    (csnSummand q ε n i).dimAt k =
      if k < (pwrNet q ε (2 * i.val)).length then (pwrNet q ε (2 * i.val)).dimAt k else 2 := by
  rw [csnSummand_def, dimAt_scalarLeftMul, padScalarANN_def, dimAt_comp]
  split_ifs with hlt
  · rfl
  · have hle : (pwrNet q ε (2 * i.val)).length ≤ k := Nat.le_of_not_lt hlt
    have h2 : 2 ≤ (pwrNet q ε (2 * n)).length + 1 - (pwrNet q ε (2 * i.val)).length := by omega
    rw [dimAt_tunNet_of_two_le h2 (by omega), ite_eq_right_iff.mpr (by omega)]

private lemma dimAt_csnNet_of_lt {q ε : ℝ} {n k : ℕ} (hk1 : 1 ≤ k)
    (hkL : k < (pwrNet q ε (2 * n)).length) :
    (csnNet q ε n).dimAt k =
      ∑ i : Fin (n + 1),
        if k < (pwrNet q ε (2 * i.val)).length then (pwrNet q ε (2 * i.val)).dimAt k else 2 := by
  rw [csnNet_def, dimAt_sameDepthSum_of_lt _ _ _ _ _ _ _ hk1 hkL]
  exact Finset.sum_congr rfl fun i _ ↦ dimAt_csnSummand_of_lt hkL i

private lemma sum_cos_first_widths :
    ∀ n : ℕ, 2 + ∑ i ∈ Finset.Icc 1 n, (24 + 2 * (2 * i - 1)) = 2 * n ^ 2 + 24 * n + 2
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ← add_assoc, sum_cos_first_widths m]
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsub]
    ring

/-- Maximum hidden width of `csnNet q ε n` is at most `2 * n ^ 2 + 24 * n + 2`. -/
theorem maxHiddenWidth_csnNet_le (q ε : ℝ) (n : ℕ) :
    (csnNet q ε n).maxHiddenWidth ≤ 2 * n ^ 2 + 24 * n + 2 := by
  refine (maxHiddenWidth_le_iff _).mpr fun k hk1 hkL ↦ ?_
  rw [length_csnNet] at hkL
  rw [dimAt_csnNet_of_lt hk1 hkL, Fin.sum_univ_succ]
  have h0 : (if k < (pwrNet q ε (2 * (0 : Fin (n + 1)).val)).length
      then (pwrNet q ε (2 * (0 : Fin (n + 1)).val)).dimAt k else 2) = 2 := by
    rw [Fin.val_zero, mul_zero, length_pwrNet_zero, ite_eq_right_iff.mpr (by omega)]
  have htail : ∑ j : Fin n,
      (if k < (pwrNet q ε (2 * j.succ.val)).length
        then (pwrNet q ε (2 * j.succ.val)).dimAt k else 2) ≤
      ∑ i ∈ Finset.Icc 1 n, (24 + 2 * (2 * i - 1)) := by
    have hbij : ∑ j : Fin n, (24 + 2 * (2 * j.succ.val - 1)) =
        ∑ i ∈ Finset.Icc 1 n, (24 + 2 * (2 * i - 1)) := by
      refine Finset.sum_bij (fun j _ ↦ j.val + 1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ h; ext; omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro j _; simp [Fin.val_succ]
    rw [← hbij]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hlt
    · exact dimAt_pwrNet_le_of_lt (by simp [Fin.val_succ]; omega) hk1 hlt
    · omega
  have hsum := sum_cos_first_widths n
  rw [h0]
  omega

/-- Item (3) of `\label{sne_properties}` (`n = 0`): exact parameter count of `csnNet q ε 0`
is `2`. -/
@[simp, grind =] theorem paramCount_csnNet_zero (q ε : ℝ) : (csnNet q ε 0).paramCount = 2 := by
  have hlen : (csnNet q ε 0).length = 1 := by simp
  have hdim1 : (csnNet q ε 0).dimAt 1 = 1 := by
    calc (csnNet q ε 0).dimAt 1
        = (csnNet q ε 0).dimAt (csnNet q ε 0).length := by rw [hlen]
      _ = (csnNet q ε 0).outDim := dimAt_length _
      _ = 1 := outDim_csnNet _ _ _
  rw [paramCount_eq_sum_dimAt, hlen, Finset.sum_range_one, dimAt_zero, inDim_csnNet, hdim1]

/-- Item (3) of `\label{sne_properties}` (all `0 < ε`, `1 ≤ n`): parameter count upper bound for
`csnNet q ε n`. -/
theorem paramCount_csnNet_le_max {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) {n : ℕ} (hn : 1 ≤ n) :
    ((csnNet q ε n).paramCount : ℝ) ≤
      (2 * (n : ℝ) + 1) *
        ((4 : ℝ) ^ (2 * (n : ℝ) + 3 / 2) +
          (((4 : ℝ) ^ (2 * n + 1) - 1) / 3) *
            ((360 * q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q + 1) + 372)) := by
  have h := paramCount_le_sum_pwr_bound (csnNet q ε n) (m := 2 * n) (by omega) hε hq
    (inDim_csnNet q ε n) (outDim_csnNet q ε n)
    (length_csnNet q ε n) ((maxHiddenWidth_csnNet_le q ε n).trans (by nlinarith))
  push_cast at h
  exact h

/-- Item (3) of `\label{sne_properties}` (`0 < ε ≤ 1`, `1 ≤ n`): parameter count upper bound. -/
theorem paramCount_csnNet_le {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 < q)
    {n : ℕ} (hn : 1 ≤ n) :
    ((csnNet q ε n).paramCount : ℝ) ≤
      (2 * (n : ℝ) + 1) *
        ((4 : ℝ) ^ (2 * (n : ℝ) + 3 / 2) +
          (((4 : ℝ) ^ (2 * n + 1) - 1) / 3) *
            ((360 * q / (q - 2)) * (Real.logb 2 (ε⁻¹) + q + 1) + 372)) := by
  have h := paramCount_csnNet_le_max hε hq hn
  rwa [max_eq_right (Real.logb_nonneg (by norm_num) ((one_le_inv₀ hε).mpr hε1))] at h

/-- Exact cancellation of the constant (`i = 0`) term in `cosTaylor n x - evalScalar csnNet`. -/
theorem cosTaylor_sub_evalScalar_csnNet (q ε : ℝ) (n : ℕ) (x : ℝ) :
    cosTaylor n x -
        evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x =
      ∑ i ∈ Finset.Icc 1 n,
        ((-1 : ℝ) ^ i / ((2 * i).factorial : ℝ)) *
          (x ^ (2 * i) -
            evalScalar (pwrNet q ε (2 * i)) relu
              (inDim_pwrNet q ε (2 * i)) (outDim_pwrNet q ε (2 * i)) x) := by
  rw [cosTaylor_def, evalScalar_csnNet, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  have h0 : ((-1 : ℝ) ^ (0 : Fin (n + 1)).val / ((2 * (0 : Fin (n + 1)).val).factorial : ℝ)) *
      x ^ (2 * (0 : Fin (n + 1)).val) -
      ((-1 : ℝ) ^ (0 : Fin (n + 1)).val / ((2 * (0 : Fin (n + 1)).val).factorial : ℝ)) *
        evalScalar (pwrNet q ε (2 * (0 : Fin (n + 1)).val)) relu
          (inDim_pwrNet q ε _) (outDim_pwrNet q ε _) x = 0 := by
    simp
  rw [h0, zero_add]
  refine Finset.sum_bij (fun j _ ↦ j.val + 1) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h; ext; omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro j _
    simp only [Fin.val_succ]
    ring

/-- Sharp repaired Item (4) of `\label{sne_properties}` (`0 < ε`, `2 < q`). -/
theorem abs_cosTaylor_sub_evalScalar_csnNet_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q)
    (n : ℕ) (x : ℝ) :
    |cosTaylor n x -
        evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x| ≤
      ∑ i ∈ Finset.Icc 1 n,
        |(-1 : ℝ) ^ i / ((2 * i).factorial : ℝ)| *
          (|x * (x ^ (2 * i - 1) -
            evalScalar (pwrNet q ε (2 * i - 1)) relu
              (inDim_pwrNet q ε (2 * i - 1)) (outDim_pwrNet q ε (2 * i - 1)) x)| +
            ε * (1 + |x| ^ q + (pwrBoundSeq ε x (2 * i - 1)) ^ q)) := by
  rw [cosTaylor_sub_evalScalar_csnNet]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [Finset.mem_Icc] at hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_pow_sub_evalScalar_pwrNet_le hε hq (by omega : 1 ≤ 2 * i) x) (abs_nonneg _)

/-- Repaired Item (4) of `\label{sne_properties}` for `0 < ε ≤ 1`. -/
theorem abs_cosTaylor_sub_evalScalar_csnNet_le_of_le_one {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 2 < q) (n : ℕ) (x : ℝ) :
    |cosTaylor n x -
        evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x| ≤
      ∑ i ∈ Finset.Icc 1 n,
        |(-1 : ℝ) ^ i / ((2 * i).factorial : ℝ)| *
          (|x * (x ^ (2 * i - 1) -
            evalScalar (pwrNet q ε (2 * i - 1)) relu
              (inDim_pwrNet q ε (2 * i - 1)) (outDim_pwrNet q ε (2 * i - 1)) x)| +
            ε + |x| ^ q + (pwrBoundSeq ε x (2 * i - 1)) ^ q) := by
  refine (abs_cosTaylor_sub_evalScalar_csnNet_le hε hq n x).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := Real.rpow_nonneg (abs_nonneg x) q
  have := Real.rpow_nonneg (pwrBoundSeq_nonneg hε.le x (2 * i - 1)) q
  nlinarith

/-- Uniform linear error bound on `ε ∈ (0, 1]` for `csnNet q ε n` at fixed `q > 2`, `n`, `x`. -/
theorem exists_const_abs_cosTaylor_sub_evalScalar_csnNet_le {q : ℝ} (hq : 2 < q) (n : ℕ) (x : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      |cosTaylor n x -
          evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x| ≤
        B * ε := by
  choose C hC0 hC using fun i : ℕ ↦ exists_const_abs_pow_sub_evalScalar_pwrNet_le hq (2 * i) x
  refine ⟨∑ i ∈ Finset.Icc 1 n, |(-1 : ℝ) ^ i / ((2 * i).factorial : ℝ)| * C i,
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hC0 i), fun ε hε ↦ ?_⟩
  rw [cosTaylor_sub_evalScalar_csnNet, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC i ε hε) (abs_nonneg _)

/-- For fixed `q > 2`, `n`, and `x`, the approximation error of `csnNet q ε n` to `cosTaylor n x`
is `O(ε)` as `ε → 0⁺`. -/
theorem isBigO_csnNet_sub_cosTaylor {q : ℝ} (hq : 2 < q) (n : ℕ) (x : ℝ) :
    (fun ε ↦ |cosTaylor n x -
      evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x|) =O[
        nhdsWithin 0 (Ioi 0)] id := by
  obtain ⟨B, _, hB⟩ := exists_const_abs_cosTaylor_sub_evalScalar_csnNet_le hq n x
  refine Asymptotics.IsBigO.of_bound B ?_
  have hmem : Ioc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    Metric.mem_nhdsWithin_iff.mpr ⟨1, zero_lt_one, fun ε hε ↦ ⟨hε.2, by
      have hb := hε.1
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hε.2] at hb
      exact hb.le⟩⟩
  refine Filter.mem_of_superset hmem fun ε hε ↦ ?_
  change ‖|_ - _|‖ ≤ B * ‖id ε‖
  rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, id_eq, abs_of_pos hε.1]
  exact hB ε hε

/-- Counterexample refuting `O(ε ^ (2 * q * (2 * n - 1)))` in `\label{sne_properties}` item (4) at
`q = 3`, `n = 1`, and `x = 1 / 3`. -/
theorem not_isBigO_csnNet_one_sub_cosTaylor :
    ¬ ((fun ε ↦ |cosTaylor 1 (1 / 3) -
          evalScalar (csnNet 3 ε 1) relu (inDim_csnNet 3 ε 1) (outDim_csnNet 3 ε 1) (1 / 3)|) =O[
            nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ (2 * (3 : ℝ) * (2 * (1 : ℝ) - 1)))) := by
  refine not_isBigO_rpow_of_linear_seq (c := 1 / 45) (by norm_num) (by norm_num) fun m hm ↦ ?_
  have heq : |cosTaylor 1 (1 / 3) -
      evalScalar (csnNet 3 (10 * (4⁻¹ : ℝ) ^ m) 1) relu
        (inDim_csnNet 3 _ 1) (outDim_csnNet 3 _ 1) (1 / 3)| =
      (1 / 2 : ℝ) * |(1 / 3 : ℝ) ^ 2 -
        evalScalar (pwrNet 3 (10 * (4⁻¹ : ℝ) ^ m) 2) relu
          (inDim_pwrNet 3 _ 2) (outDim_pwrNet 3 _ 2) (1 / 3)| := by
    rw [cosTaylor_sub_evalScalar_csnNet, Finset.Icc_self, Finset.sum_singleton]
    have hcoeff : (-1 : ℝ) ^ (1 : ℕ) / ((2 * (1 : ℕ)).factorial : ℝ) = -(1 / 2 : ℝ) := by
      norm_num [Nat.factorial]
    rw [hcoeff, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [heq, abs_sq_sub_evalScalar_pwrNet_two_one_third hm]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * (2 / 45 * (10 * (4⁻¹ : ℝ) ^ m)))]
  linarith

/-- Repaired unlabelled cosine accuracy lemma (lines 1992–2015) for `0 < ε`, `2 < q`, and
`x ∈ [a, b] ⊆ [0, ∞)`. -/
theorem abs_cos_sub_evalScalar_csnNet_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q)
    {n : ℕ} {a b x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Set.Icc a b) :
    |Real.cos x -
        evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x| ≤
      (∑ i ∈ Finset.Icc 1 n,
        |(-1 : ℝ) ^ i / ((2 * i).factorial : ℝ)| *
          (|x * (x ^ (2 * i - 1) -
            evalScalar (pwrNet q ε (2 * i - 1)) relu
              (inDim_pwrNet q ε (2 * i - 1)) (outDim_pwrNet q ε (2 * i - 1)) x)| +
            ε * (1 + |x| ^ q + (pwrBoundSeq ε x (2 * i - 1)) ^ q))) +
        b ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) := by
  have htri : |Real.cos x -
      evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x| ≤
      |cosTaylor n x -
        evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x| +
      |Real.cos x - cosTaylor n x| := by
    rw [show Real.cos x -
        evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x =
      (cosTaylor n x -
        evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x) +
      (Real.cos x - cosTaylor n x) by ring]
    exact abs_add_le _ _
  exact htri.trans (add_le_add (abs_cosTaylor_sub_evalScalar_csnNet_le hε hq n x)
    (abs_cos_sub_cosTaylor_le_of_mem_Icc ha hx))

/-- Repaired unlabelled cosine accuracy lemma for `0 < ε ≤ 1`, `2 < q`, and
`x ∈ [a, b] ⊆ [0, ∞)`. -/
theorem abs_cos_sub_evalScalar_csnNet_le_of_le_one {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 2 < q) {n : ℕ} {a b x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Set.Icc a b) :
    |Real.cos x -
        evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x| ≤
      (∑ i ∈ Finset.Icc 1 n,
        |(-1 : ℝ) ^ i / ((2 * i).factorial : ℝ)| *
          (|x * (x ^ (2 * i - 1) -
            evalScalar (pwrNet q ε (2 * i - 1)) relu
              (inDim_pwrNet q ε (2 * i - 1)) (outDim_pwrNet q ε (2 * i - 1)) x)| +
            ε + |x| ^ q + (pwrBoundSeq ε x (2 * i - 1)) ^ q)) +
        b ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) := by
  have htri : |Real.cos x -
      evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x| ≤
      |cosTaylor n x -
        evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x| +
      |Real.cos x - cosTaylor n x| := by
    rw [show Real.cos x -
        evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x =
      (cosTaylor n x -
        evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n) x) +
      (Real.cos x - cosTaylor n x) by ring]
    exact abs_add_le _ _
  exact htri.trans (add_le_add (abs_cosTaylor_sub_evalScalar_csnNet_le_of_le_one hε hε1 hq n x)
    (abs_cos_sub_cosTaylor_le_of_mem_Icc ha hx))

/-- Counterexample refuting the `b ^ (n + 1) / (n + 1)!` Taylor remainder bound in lines 1995,
2006, and 2011 at `n = 2`, `x = 10`, `b = 10`: `|Real.cos 10 - cosTaylor 2 10| > 10 ^ 3 / 3!`. -/
theorem cos_taylor_degree_erratum_counterexample :
    |Real.cos 10 - cosTaylor 2 10| > (10 : ℝ) ^ (2 + 1) / ((2 + 1).factorial : ℝ) := by
  have hval : cosTaylor 2 10 = 1103 / 3 := by
    rw [cosTaylor_def, Fin.sum_univ_three]
    norm_num [Nat.factorial]
  have hcos : Real.cos 10 ≤ 1 := Real.cos_le_one 10
  have habs : (1100 : ℝ) / 3 ≤ |Real.cos 10 - cosTaylor 2 10| := by
    rw [hval, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hrhs : (10 : ℝ) ^ (2 + 1) / ((2 + 1).factorial : ℝ) = 500 / 3 := by
    norm_num [Nat.factorial]
  linarith

/-! ### Sine Network `sneNet`, `\label{sin_diff}` -/

/-- Sine neural network
`\mathsf{Sne}_n^{q,\varepsilon} := \mathsf{Csn}_n^{q,\varepsilon} \bullet \mathrm{Aff}_{1, -\pi/2}`
approximating `Real.sin` on `ℝ` via `sin x = cos (x - π / 2)`. -/
noncomputable def sneNet (q ε : ℝ) (n : ℕ) : ANN :=
  (csnNet q ε n).comp (affNet (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ -(Real.pi / 2)))
    (by simp)

lemma sneNet_def (q ε : ℝ) (n : ℕ) :
    sneNet q ε n =
      (csnNet q ε n).comp (affNet (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ -(Real.pi / 2)))
        (by simp) := by
  rfl

@[simp, grind =] lemma inDim_sneNet (q ε : ℝ) (n : ℕ) : (sneNet q ε n).inDim = 1 := by
  rw [sneNet_def, inDim_comp, inDim_affNet]

@[simp, grind =] lemma outDim_sneNet (q ε : ℝ) (n : ℕ) : (sneNet q ε n).outDim = 1 := by
  rw [sneNet_def, outDim_comp, outDim_csnNet]

/-- Precomposing `csnNet q ε n` with the single-layer shift `affNet 1 (fun _ ↦ -π / 2)` preserves
all layer dimensions. -/
@[simp, grind =] theorem dims_sneNet (q ε : ℝ) (n : ℕ) :
    (sneNet q ε n).dims = (csnNet q ε n).dims :=
  dims_comp_vectorANN _ _ _

/-- Exact depth of `sneNet q ε n`: equals `(csnNet q ε n).length`. -/
@[simp, grind =] theorem length_sneNet (q ε : ℝ) (n : ℕ) :
    (sneNet q ε n).length = (csnNet q ε n).length := by
  rw [sneNet_def, length_comp, length_affNet]
  omega

/-- Exact layer dimensions of `sneNet q ε n`: equal those of `csnNet q ε n`. -/
@[simp, grind =] theorem dimAt_sneNet (q ε : ℝ) (n k : ℕ) :
    (sneNet q ε n).dimAt k = (csnNet q ε n).dimAt k :=
  dimAt_eq_of_dims_eq (dims_sneNet q ε n) k

/-- Exact parameter count of `sneNet q ε n`: equals `(csnNet q ε n).paramCount`. -/
@[simp, grind =] theorem paramCount_sneNet (q ε : ℝ) (n : ℕ) :
    (sneNet q ε n).paramCount = (csnNet q ε n).paramCount :=
  paramCount_eq_of_dims_eq (dims_sneNet q ε n)

/-- Exact scalar ReLU evaluation of `sneNet q ε n`: shifts the input by `-(π / 2)`. -/
@[simp, grind =] theorem evalScalar_sneNet (q ε : ℝ) (n : ℕ) (x : ℝ) :
    evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n) x =
      evalScalar (csnNet q ε n) relu (inDim_csnNet q ε n) (outDim_csnNet q ε n)
        (x - Real.pi / 2) := by
  have hshift :
      evalScalar (affNet (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ -(Real.pi / 2))) relu
        (inDim_affNet _ _) (outDim_affNet _ _) x = x - Real.pi / 2 := by
    have h0 : ((affNet (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ -(Real.pi / 2))).realize relu
        (fun _ : Fin 1 ↦ x)) (0 : Fin 1) = x - Real.pi / 2 := by
      rw [realize_affNet]
      simp [sub_eq_add_neg]
    rw [evalScalar_apply, realizeAt_apply]
    exact h0
  have h := evalScalar_comp (csnNet q ε n)
    (affNet (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ -(Real.pi / 2)))
    (by simp) (inDim_csnNet q ε n) (outDim_csnNet q ε n)
    (inDim_affNet _ _) (outDim_affNet _ _) relu x
  rw [hshift] at h
  exact h

/-- Shifted degree-`2n` Taylor polynomial `cosTaylor n (x - π / 2)` approximating `Real.sin x`
around `π / 2`. -/
noncomputable def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  cosTaylor n (x - Real.pi / 2)

lemma sinTaylor_def (n : ℕ) (x : ℝ) :
    sinTaylor n x = cosTaylor n (x - Real.pi / 2) := by
  rfl

@[simp, grind =] lemma sinTaylor_zero (x : ℝ) : sinTaylor 0 x = 1 := by
  simp [sinTaylor_def]

/-- Item (1) of `\label{csn_properties}`: continuity of `evalScalar (sneNet q ε n) relu` on `ℝ`. -/
theorem continuous_evalScalar_sneNet (q ε : ℝ) (n : ℕ) :
    Continuous (evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n)) :=
  continuous_evalScalar (sneNet q ε n) continuous_relu (inDim_sneNet q ε n) (outDim_sneNet q ε n)

/-- Item (2) of `\label{csn_properties}` (all `0 < ε`): depth upper bound for `sneNet q ε n`. -/
theorem length_sneNet_le_max {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (n : ℕ) :
    ((sneNet q ε n).length : ℝ) ≤
      if n = 0 then 1
      else (2 * (n : ℝ)) * ((q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q) - 1) + 1 := by
  rw [length_sneNet]
  exact length_csnNet_le_max hε hq n

/-- Item (2) of `\label{csn_properties}` (`0 < ε ≤ 1`): depth upper bound for `sneNet q ε n`. -/
theorem length_sneNet_le {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 < q) (n : ℕ) :
    ((sneNet q ε n).length : ℝ) ≤
      if n = 0 then 1
      else (2 * (n : ℝ)) * ((q / (q - 2)) * (Real.logb 2 (ε⁻¹) + q) - 1) + 1 := by
  rw [length_sneNet]
  exact length_csnNet_le hε hε1 hq n

/-- Item (3) of `\label{csn_properties}` (`n = 0`): exact parameter count of `sneNet q ε 0`
is `2`. -/
theorem paramCount_sneNet_zero (q ε : ℝ) : (sneNet q ε 0).paramCount = 2 := by
  rw [paramCount_sneNet, paramCount_csnNet_zero]

/-- Item (3) of `\label{csn_properties}` (all `0 < ε`, `1 ≤ n`): parameter count upper bound for
`sneNet q ε n`. -/
theorem paramCount_sneNet_le_max {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) {n : ℕ} (hn : 1 ≤ n) :
    ((sneNet q ε n).paramCount : ℝ) ≤
      (2 * (n : ℝ) + 1) *
        ((4 : ℝ) ^ (2 * (n : ℝ) + 3 / 2) +
          (((4 : ℝ) ^ (2 * n + 1) - 1) / 3) *
            ((360 * q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q + 1) + 372)) := by
  rw [paramCount_sneNet]
  exact paramCount_csnNet_le_max hε hq hn

/-- Item (3) of `\label{csn_properties}` (`0 < ε ≤ 1`, `1 ≤ n`): parameter count upper bound. -/
theorem paramCount_sneNet_le {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 < q)
    {n : ℕ} (hn : 1 ≤ n) :
    ((sneNet q ε n).paramCount : ℝ) ≤
      (2 * (n : ℝ) + 1) *
        ((4 : ℝ) ^ (2 * (n : ℝ) + 3 / 2) +
          (((4 : ℝ) ^ (2 * n + 1) - 1) / 3) *
            ((360 * q / (q - 2)) * (Real.logb 2 (ε⁻¹) + q + 1) + 372)) := by
  rw [paramCount_sneNet]
  exact paramCount_csnNet_le hε hε1 hq hn

/-- Sharp repaired Item (4) of `\label{csn_properties}` (`0 < ε`, `2 < q`). -/
theorem abs_sinTaylor_sub_evalScalar_sneNet_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q)
    (n : ℕ) (x : ℝ) :
    |sinTaylor n x -
        evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n) x| ≤
      ∑ i ∈ Finset.Icc 1 n,
        |(-1 : ℝ) ^ i / ((2 * i).factorial : ℝ)| *
          (|(x - Real.pi / 2) * ((x - Real.pi / 2) ^ (2 * i - 1) -
            evalScalar (pwrNet q ε (2 * i - 1)) relu
              (inDim_pwrNet q ε (2 * i - 1)) (outDim_pwrNet q ε (2 * i - 1))
              (x - Real.pi / 2))| +
            ε * (1 + |x - Real.pi / 2| ^ q +
              (pwrBoundSeq ε (x - Real.pi / 2) (2 * i - 1)) ^ q)) := by
  rw [sinTaylor_def, evalScalar_sneNet]
  exact abs_cosTaylor_sub_evalScalar_csnNet_le hε hq n (x - Real.pi / 2)

/-- Repaired Item (4) of `\label{csn_properties}` for `0 < ε ≤ 1`. -/
theorem abs_sinTaylor_sub_evalScalar_sneNet_le_of_le_one {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 2 < q) (n : ℕ) (x : ℝ) :
    |sinTaylor n x -
        evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n) x| ≤
      ∑ i ∈ Finset.Icc 1 n,
        |(-1 : ℝ) ^ i / ((2 * i).factorial : ℝ)| *
          (|(x - Real.pi / 2) * ((x - Real.pi / 2) ^ (2 * i - 1) -
            evalScalar (pwrNet q ε (2 * i - 1)) relu
              (inDim_pwrNet q ε (2 * i - 1)) (outDim_pwrNet q ε (2 * i - 1))
              (x - Real.pi / 2))| +
            ε + |x - Real.pi / 2| ^ q + (pwrBoundSeq ε (x - Real.pi / 2) (2 * i - 1)) ^ q) := by
  rw [sinTaylor_def, evalScalar_sneNet]
  exact abs_cosTaylor_sub_evalScalar_csnNet_le_of_le_one hε hε1 hq n (x - Real.pi / 2)

/-- For fixed `q > 2`, `n`, and `x`, the approximation error of `sneNet q ε n` to `sinTaylor n x`
is `O(ε)` as `ε → 0⁺`. -/
theorem isBigO_sneNet_sub_sinTaylor {q : ℝ} (hq : 2 < q) (n : ℕ) (x : ℝ) :
    (fun ε ↦ |sinTaylor n x -
      evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n) x|) =O[
        nhdsWithin 0 (Ioi 0)] id := by
  simpa only [sinTaylor_def, evalScalar_sneNet] using
    isBigO_csnNet_sub_cosTaylor hq n (x - Real.pi / 2)

/-- Counterexample refuting `O(ε ^ (2 * q * (2 * n - 1)))` in `\label{csn_properties}` item (4) at
`q = 3`, `n = 1`, and `x = 1 / 3 + π / 2`. -/
theorem not_isBigO_sneNet_one_sub_sinTaylor :
    ¬ ((fun ε ↦ |sinTaylor 1 (1 / 3 + Real.pi / 2) -
          evalScalar (sneNet 3 ε 1) relu (inDim_sneNet 3 ε 1) (outDim_sneNet 3 ε 1)
            (1 / 3 + Real.pi / 2)|) =O[nhdsWithin 0 (Ioi 0)]
        (fun ε ↦ ε ^ (2 * (3 : ℝ) * (2 * (1 : ℝ) - 1)))) := by
  have heq : ∀ ε : ℝ,
      |sinTaylor 1 (1 / 3 + Real.pi / 2) -
          evalScalar (sneNet 3 ε 1) relu (inDim_sneNet 3 ε 1) (outDim_sneNet 3 ε 1)
            (1 / 3 + Real.pi / 2)| =
        |cosTaylor 1 (1 / 3) -
          evalScalar (csnNet 3 ε 1) relu (inDim_csnNet 3 ε 1) (outDim_csnNet 3 ε 1) (1 / 3)| := by
    intro ε
    rw [sinTaylor_def, evalScalar_sneNet, add_sub_cancel_right]
  simp_rw [heq]
  exact not_isBigO_csnNet_one_sub_cosTaylor

/-- Shifted Lagrange remainder bound for `sinTaylor n x = cosTaylor n (x - π / 2)` approximating
`Real.sin x = Real.cos (x - π / 2)`. -/
theorem abs_sin_sub_cosTaylor_shift_le (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x| ≤
      |x - Real.pi / 2| ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) := by
  rw [← Real.cos_sub_pi_div_two x, sinTaylor_def]
  exact abs_cos_sub_cosTaylor_le n (x - Real.pi / 2)

/-- Repaired Sine Accuracy Lemma (`\label{sin_diff}`, lines 2049–2056) for `0 < ε` and `2 < q`. -/
theorem abs_sin_sub_evalScalar_sneNet_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (n : ℕ) (x : ℝ) :
    |Real.sin x -
        evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n) x| ≤
      (∑ i ∈ Finset.Icc 1 n,
        |(-1 : ℝ) ^ i / ((2 * i).factorial : ℝ)| *
          (|(x - Real.pi / 2) * ((x - Real.pi / 2) ^ (2 * i - 1) -
            evalScalar (pwrNet q ε (2 * i - 1)) relu
              (inDim_pwrNet q ε (2 * i - 1)) (outDim_pwrNet q ε (2 * i - 1))
              (x - Real.pi / 2))| +
            ε * (1 + |x - Real.pi / 2| ^ q +
              (pwrBoundSeq ε (x - Real.pi / 2) (2 * i - 1)) ^ q))) +
        |x - Real.pi / 2| ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) := by
  have htri : |Real.sin x -
      evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n) x| ≤
      |sinTaylor n x -
        evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n) x| +
      |Real.sin x - sinTaylor n x| := by
    rw [show Real.sin x -
        evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n) x =
      (sinTaylor n x -
        evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n) x) +
      (Real.sin x - sinTaylor n x) by ring]
    exact abs_add_le _ _
  exact htri.trans (add_le_add (abs_sinTaylor_sub_evalScalar_sneNet_le hε hq n x)
    (abs_sin_sub_cosTaylor_shift_le n x))

/-- Repaired Sine Accuracy Lemma (`\label{sin_diff}`, lines 2049–2056) for `0 < ε ≤ 1` and
`2 < q`. -/
theorem abs_sin_sub_evalScalar_sneNet_le_of_le_one {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 2 < q) (n : ℕ) (x : ℝ) :
    |Real.sin x -
        evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n) x| ≤
      (∑ i ∈ Finset.Icc 1 n,
        |(-1 : ℝ) ^ i / ((2 * i).factorial : ℝ)| *
          (|(x - Real.pi / 2) * ((x - Real.pi / 2) ^ (2 * i - 1) -
            evalScalar (pwrNet q ε (2 * i - 1)) relu
              (inDim_pwrNet q ε (2 * i - 1)) (outDim_pwrNet q ε (2 * i - 1))
              (x - Real.pi / 2))| +
            ε + |x - Real.pi / 2| ^ q + (pwrBoundSeq ε (x - Real.pi / 2) (2 * i - 1)) ^ q)) +
        |x - Real.pi / 2| ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) := by
  have htri : |Real.sin x -
      evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n) x| ≤
      |sinTaylor n x -
        evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n) x| +
      |Real.sin x - sinTaylor n x| := by
    rw [show Real.sin x -
        evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n) x =
      (sinTaylor n x -
        evalScalar (sneNet q ε n) relu (inDim_sneNet q ε n) (outDim_sneNet q ε n) x) +
      (Real.sin x - sinTaylor n x) by ring]
    exact abs_add_le _ _
  exact htri.trans (add_le_add (abs_sinTaylor_sub_evalScalar_sneNet_le_of_le_one hε hε1 hq n x)
    (abs_sin_sub_cosTaylor_shift_le n x))

/-- Counterexample refuting `\label{sin_diff}` (lines 2053–2054) at `n = 0`, `x = 0`, `a = 0`,
`b = 0`: `|Real.sin 0 - evalScalar (sneNet q ε 0) relu _ _ 0| = 1`, whereas the claimed RHS
evaluates to `0`. -/
theorem sin_diff_n_zero_counterexample (q ε : ℝ) :
    |Real.sin 0 -
        evalScalar (sneNet q ε 0) relu (inDim_sneNet q ε 0) (outDim_sneNet q ε 0) 0| = 1 ∧
    ¬ (|Real.sin 0 -
          evalScalar (sneNet q ε 0) relu (inDim_sneNet q ε 0) (outDim_sneNet q ε 0) 0| ≤
        (∑ i ∈ Finset.Icc 1 0,
          |(-1 : ℝ) ^ i / ((2 * i).factorial : ℝ)| *
            (|(0 - Real.pi / 2) * ((0 - Real.pi / 2) ^ (2 * i - 1) -
              evalScalar (pwrNet q ε (i - 1)) relu
                (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1))
                (0 - Real.pi / 2))| +
              ε + |(0 : ℝ)| ^ q + (pwrBoundSeq ε 0 (i - 1)) ^ q)) +
          (0 : ℝ) ^ (0 + 1) / ((0 + 1).factorial : ℝ)) := by
  have hval : |Real.sin 0 -
      evalScalar (sneNet q ε 0) relu (inDim_sneNet q ε 0) (outDim_sneNet q ε 0) 0| = 1 := by
    rw [Real.sin_zero, evalScalar_sneNet, zero_sub, evalScalar_csnNet, Fin.sum_univ_one]
    simp
  refine ⟨hval, fun hle ↦ ?_⟩
  rw [hval] at hle
  simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty] at hle
  norm_num at hle

end Papers.arxiv_2402_01058
