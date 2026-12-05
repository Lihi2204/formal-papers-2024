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

public import Papers.arxiv_2402_01058.PowerNetworks
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.Algebra.Polynomial

/-!
# Neural Network Polynomials

Formalizes Section 2.7 and Appendix A.3 (lines 576–585 and 1659–1760) of Rafi, Padgett, and
Nakarmi (`arXiv:2402.01058v1`, `main.tex`) under standard Lean
axioms:
- `polyEvalFin` and `toPolynomial` bridging `Fin (n + 1) → ℝ` coefficient polynomials to
  Mathlib's `Polynomial ℝ` (`polyEvalFin_eq_eval_toPolynomial`),
- `pnmSummand` and `pnmNet` (`\mathsf{Pnm}_{n,C}^{q,\varepsilon}`),
- all six items of Lemma `\label{6.2.9}` / `\label{nn_poly}` / `\label{pnm_prop}`,
- the linear convergence rate `O(\varepsilon)` (`isBigO_pnmNet_sub_polyEvalFin`) and
  counterexamples witnessing all source discrepancies in Section 2.7 / Appendix A.3.

## Main declarations

- `Papers.arxiv_2402_01058.polyEvalFin`, `Papers.arxiv_2402_01058.toPolynomial`,
  `Papers.arxiv_2402_01058.polyEvalFin_eq_eval_toPolynomial`.
- `Papers.arxiv_2402_01058.pnmSummand`, `Papers.arxiv_2402_01058.pnmNet`,
  `Papers.arxiv_2402_01058.evalScalar_pnmNet`.
- `Papers.arxiv_2402_01058.continuous_evalScalar_pnmNet`,
  `Papers.arxiv_2402_01058.length_pnmNet`, `Papers.arxiv_2402_01058.length_pnmNet_le_max`,
  `Papers.arxiv_2402_01058.length_pnmNet_le`.
- `Papers.arxiv_2402_01058.paramCount_pnmNet_zero`,
  `Papers.arxiv_2402_01058.paramCount_pnmNet_le_max`,
  `Papers.arxiv_2402_01058.paramCount_pnmNet_le`.
- `Papers.arxiv_2402_01058.abs_polyEvalFin_sub_evalScalar_pnmNet_le`,
  `Papers.arxiv_2402_01058.abs_polyEvalFin_sub_evalScalar_pnmNet_le_of_le_one`,
  `Papers.arxiv_2402_01058.isBigO_pnmNet_sub_polyEvalFin`.
- `Papers.arxiv_2402_01058.dimAt_pnmNet_one`,
  `Papers.arxiv_2402_01058.dimAt_pnmNet_hiddenLength`,
  `Papers.arxiv_2402_01058.maxHiddenWidth_pnmNet_le`.

## Formalization Notes

- Lemma `\label{pnm_prop}` item (2) and (3) (lines 1667, 1671) omit `max 0` on `log_2(ε⁻¹)`
  when `ε > 1` (`length_pnmNet_le_max`, `paramCount_pnmNet_le_max`); `length_pnmNet_le` and
  `paramCount_pnmNet_le` prove the exact source inequalities for `0 < ε ≤ 1`.
- Lemma `\label{pnm_prop}` item (4) (line 1673) omits absolute values on `c_i` and omits the
  factor `ε` multiplying `|x|^q + \mathfrak{p}_{i-1}^q` (repaired in
  `abs_polyEvalFin_sub_evalScalar_pnmNet_le` and
  `abs_polyEvalFin_sub_evalScalar_pnmNet_le_of_le_one`, while
  `pnmNet_missing_abs_counterexample` refutes the signed RHS for `c = ![0, -1]`).
- Line 1681 claims `O(ε^{2q(n-1)})`; the true rate is `O(ε)` (`isBigO_pnmNet_sub_polyEvalFin`),
  refuted at `q = 3`, `n = 2`, `c = ![0, 0, 1]`, `x = 1/3` (`not_isBigO_pnmNet_two_sub_sq`).
- Lemma `\label{pnm_prop}` item (5) (line 1683) writes `W_1(Pnm_{n,C}^{q,ε}) = 2 + 23n + n^2`
  without separating `n = 0`: at `n = 0`, `Pnm_{0,C}^{q,ε}` has depth `1` so
  `W_1 = outDim = 1 ≠ 2` (`dimAt_pnmNet_one_zero_ne_claim`), whereas for `n ≥ 1` the formula holds
  exactly (`dimAt_pnmNet_one_of_pos`).
-/

public section

namespace Papers.arxiv_2402_01058

open NeuralNetwork NeuralNetwork.ANN Set

/-! ### Polynomial Evaluation and Canonical `Polynomial ℝ` Bridge -/

/-- Evaluate a polynomial `∑ i : Fin (n + 1), c i * x ^ i.val` at `x : ℝ`. -/
def polyEvalFin {n : ℕ} (c : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), c i * x ^ i.val

lemma polyEvalFin_def {n : ℕ} (c : Fin (n + 1) → ℝ) (x : ℝ) :
    polyEvalFin c x = ∑ i : Fin (n + 1), c i * x ^ i.val := by rfl

/-- Canonical `Polynomial ℝ` associated with a coefficient tuple `c : Fin (n + 1) → ℝ`. -/
noncomputable def toPolynomial {n : ℕ} (c : Fin (n + 1) → ℝ) : Polynomial ℝ :=
  ∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ i.val

lemma toPolynomial_def {n : ℕ} (c : Fin (n + 1) → ℝ) :
    toPolynomial c = ∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ i.val := by rfl

/-- `polyEvalFin c x` coincides with `(toPolynomial c).eval x`. -/
theorem polyEvalFin_eq_eval_toPolynomial {n : ℕ} (c : Fin (n + 1) → ℝ) (x : ℝ) :
    polyEvalFin c x = (toPolynomial c).eval x := by
  rw [toPolynomial_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, polyEvalFin_def]

/-- Continuity of `polyEvalFin c` on `ℝ`. -/
theorem continuous_polyEvalFin {n : ℕ} (c : Fin (n + 1) → ℝ) :
    Continuous (fun x ↦ polyEvalFin c x) := by
  simp_rw [polyEvalFin_eq_eval_toPolynomial]
  exact (toPolynomial c).continuous

/-! ### Neural Network Polynomials `pnmNet` -/

/-- The `i`-th summand `c_i ▷ (Tun_{L + 1 - D(Pwr_i)} • Pwr_i)` of `pnmNet q ε n c`, padded to
the maximum power-network depth `L = (pwrNet q ε n).length`. -/
noncomputable def pnmSummand (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ANN :=
  scalarLeftMul (c i)
    (padScalarANN (pwrNet q ε n).length (pwrNet q ε i.val) (outDim_pwrNet q ε i.val))

lemma pnmSummand_def (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    pnmSummand q ε n c i =
      scalarLeftMul (c i)
        (padScalarANN (pwrNet q ε n).length (pwrNet q ε i.val) (outDim_pwrNet q ε i.val)) := by
  rfl

@[simp, grind =] lemma inDim_pnmSummand (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : (pnmSummand q ε n c i).inDim = 1 := by
  rw [pnmSummand_def, inDim_scalarLeftMul, inDim_padScalarANN, inDim_pwrNet]

@[simp, grind =] lemma outDim_pnmSummand (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : (pnmSummand q ε n c i).outDim = 1 := by
  rw [pnmSummand_def, outDim_scalarLeftMul, outDim_padScalarANN]

/-- Supremum of depths of `pwrNet q ε i` over `i : Fin (n + 1)` equals `(pwrNet q ε n).length`. -/
theorem sup_length_pwrNet (q ε : ℝ) (n : ℕ) :
    Finset.univ.sup (fun i : Fin (n + 1) ↦ (pwrNet q ε i.val).length) = (pwrNet q ε n).length :=
  le_antisymm
    (Finset.sup_le fun i _ ↦ length_pwrNet_mono (Nat.lt_succ_iff.mp i.isLt))
    (Finset.le_sup (f := fun i : Fin (n + 1) ↦ (pwrNet q ε i.val).length)
      (Finset.mem_univ (Fin.last n)))

@[simp, grind =] lemma length_pnmSummand (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : (pnmSummand q ε n c i).length = (pwrNet q ε n).length := by
  rw [pnmSummand_def, length_scalarLeftMul,
    length_padScalarANN _ _ _ (length_pwrNet_mono (Nat.lt_succ_iff.mp i.isLt))]

@[simp, grind =] theorem evalScalar_pnmSummand (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (x : ℝ) :
    evalScalar (pnmSummand q ε n c i) relu (inDim_pnmSummand q ε n c i)
        (outDim_pnmSummand q ε n c i) x =
      c i * evalScalar (pwrNet q ε i.val) relu
        (inDim_pwrNet q ε i.val) (outDim_pwrNet q ε i.val) x := by
  change evalScalar (scalarLeftMul (c i)
      (padScalarANN (pwrNet q ε n).length (pwrNet q ε i.val) (outDim_pwrNet q ε i.val)))
    relu (inDim_pnmSummand q ε n c i) (outDim_pnmSummand q ε n c i) x = _
  rw [evalScalar_scalarLeftMul (c i) _ (by simp) (by simp), evalScalar_padScalarANN]

/-- Neural network polynomial `\mathsf{Pnm}_{n,C}^{q,\varepsilon}` realizing
`∑ i : Fin (n + 1), c i * evalScalar (pwrNet q ε i.val) relu _ _ x`. -/
noncomputable def pnmNet (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) : ANN :=
  sameDepthSum (pwrNet q ε n).length 1 1 (pnmSummand q ε n c)
    (length_pnmSummand q ε n c) (inDim_pnmSummand q ε n c) (outDim_pnmSummand q ε n c)

lemma pnmNet_def (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    pnmNet q ε n c =
      sameDepthSum (pwrNet q ε n).length 1 1 (pnmSummand q ε n c)
        (length_pnmSummand q ε n c) (inDim_pnmSummand q ε n c) (outDim_pnmSummand q ε n c) := by
  rfl

@[simp, grind =] lemma inDim_pnmNet (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    (pnmNet q ε n c).inDim = 1 := by rfl

@[simp, grind =] lemma outDim_pnmNet (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    (pnmNet q ε n c).outDim = 1 := by rfl

/-- Exact depth of `pnmNet q ε n c`: equals `(pwrNet q ε n).length`. -/
@[simp, grind =] theorem length_pnmNet (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    (pnmNet q ε n c).length = (pwrNet q ε n).length :=
  length_sameDepthSum (pwrNet q ε n).one_le_length 1 1 _ _ _ _

/-- Exact scalar ReLU evaluation of `pnmNet q ε n c`. -/
@[simp, grind =] theorem evalScalar_pnmNet (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) (x : ℝ) :
    evalScalar (pnmNet q ε n c) relu (inDim_pnmNet q ε n c) (outDim_pnmNet q ε n c) x =
      ∑ i : Fin (n + 1), c i * evalScalar (pwrNet q ε i.val) relu
        (inDim_pwrNet q ε i.val) (outDim_pwrNet q ε i.val) x := by
  rw [evalScalar_apply]
  have hS : (pnmNet q ε n c).realizeAt relu
      (inDim_pnmNet q ε n c) (outDim_pnmNet q ε n c) (fun _ ↦ x) =
      ∑ i : Fin (n + 1), (pnmSummand q ε n c i).realizeAt relu
        (inDim_pnmSummand q ε n c i) (outDim_pnmSummand q ε n c i) (fun _ ↦ x) := by
    change (sameDepthSum (pwrNet q ε n).length 1 1 (pnmSummand q ε n c)
        (length_pnmSummand q ε n c) (inDim_pnmSummand q ε n c)
        (outDim_pnmSummand q ε n c)).realizeAt relu
        (inDim_sameDepthSum _ _ _ _ _ _ _) (outDim_sameDepthSum _ _ _ _ _ _ _) (fun _ ↦ x) = _
    exact realizeAt_sameDepthSum _ 1 1 _ _ _ _ relu _ _ (fun _ ↦ x)
  have h0 := congrFun hS 0
  rw [Finset.sum_apply] at h0
  refine h0.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simpa only [← evalScalar_apply] using evalScalar_pnmSummand q ε n c i x

/-! ### Continuity, Depth, Widths, and Parameter Count Bounds -/

/-- Item (1) of `\label{pnm_prop}`: continuity of `evalScalar (pnmNet q ε n c) relu` on `ℝ`. -/
theorem continuous_evalScalar_pnmNet (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    Continuous (evalScalar (pnmNet q ε n c) relu (inDim_pnmNet q ε n c) (outDim_pnmNet q ε n c)) :=
  continuous_evalScalar (pnmNet q ε n c) continuous_relu
    (inDim_pnmNet q ε n c) (outDim_pnmNet q ε n c)

/-- Item (2) of `\label{pnm_prop}` (all `0 < ε`): depth upper bound for `pnmNet q ε n c`. -/
theorem length_pnmNet_le_max {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    ((pnmNet q ε n c).length : ℝ) ≤
      if n = 0 then 1
      else (n : ℝ) * ((q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q) - 1) + 1 := by
  rw [length_pnmNet]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn]; exact length_pwrNet_le_max hε hq n

/-- Item (2) of `\label{pnm_prop}` (`0 < ε ≤ 1`): depth upper bound for `pnmNet q ε n c`. -/
theorem length_pnmNet_le {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 < q)
    (n : ℕ) (c : Fin (n + 1) → ℝ) :
    ((pnmNet q ε n c).length : ℝ) ≤
      if n = 0 then 1
      else (n : ℝ) * ((q / (q - 2)) * (Real.logb 2 (ε⁻¹) + q) - 1) + 1 := by
  have h := length_pnmNet_le_max hε hq n c
  rwa [max_eq_right (Real.logb_nonneg (by norm_num) ((one_le_inv₀ hε).mpr hε1))] at h

private lemma dimAt_pnmSummand_of_lt {q ε : ℝ} {n k : ℕ}
    (hkL : k < (pwrNet q ε n).length) (c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (pnmSummand q ε n c i).dimAt k =
      if k < (pwrNet q ε i.val).length then (pwrNet q ε i.val).dimAt k else 2 := by
  rw [pnmSummand_def, dimAt_scalarLeftMul, padScalarANN_def, dimAt_comp]
  split_ifs with hlt
  · rfl
  · have hle : (pwrNet q ε i.val).length ≤ k := Nat.le_of_not_lt hlt
    have h2 : 2 ≤ (pwrNet q ε n).length + 1 - (pwrNet q ε i.val).length := by omega
    rw [dimAt_tunNet_of_two_le h2 (by omega), ite_eq_right_iff.mpr (by omega)]

private lemma dimAt_pnmNet_of_lt {q ε : ℝ} {n k : ℕ} (hk1 : 1 ≤ k)
    (hkL : k < (pwrNet q ε n).length) (c : Fin (n + 1) → ℝ) :
    (pnmNet q ε n c).dimAt k =
      ∑ i : Fin (n + 1),
        if k < (pwrNet q ε i.val).length then (pwrNet q ε i.val).dimAt k else 2 := by
  rw [pnmNet_def, dimAt_sameDepthSum_of_lt _ _ _ _ _ _ _ hk1 hkL]
  exact Finset.sum_congr rfl fun i _ ↦ dimAt_pnmSummand_of_lt hkL c i

private lemma sum_poly_first_widths :
    ∀ n : ℕ, 2 + ∑ j ∈ Finset.range n, (24 + 2 * j) = n ^ 2 + 23 * n + 2
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_range_succ, ← add_assoc, sum_poly_first_widths m]; ring

/-- Item (5) of `\label{pnm_prop}` for `n ≥ 1`: exact first hidden-layer width
`(pnmNet q ε n c).dimAt 1 = n ^ 2 + 23 * n + 2`. -/
theorem dimAt_pnmNet_one_of_pos (q ε : ℝ) {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1) → ℝ) :
    (pnmNet q ε n c).dimAt 1 = n ^ 2 + 23 * n + 2 := by
  rw [dimAt_pnmNet_of_lt le_rfl (two_le_length_pwrNet hn) c, Fin.sum_univ_succ]
  have h0 : (if 1 < (pwrNet q ε 0).length then (pwrNet q ε 0).dimAt 1 else 2) = 2 := by
    rw [length_pwrNet_zero, ite_eq_right_iff.mpr (by omega)]
  have htail : ∑ j : Fin n,
      (if 1 < (pwrNet q ε (j.succ : ℕ)).length
        then (pwrNet q ε (j.succ : ℕ)).dimAt 1 else 2) =
      ∑ j ∈ Finset.range n, (24 + 2 * j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ 24 + 2 * j) n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : 1 ≤ (j.succ : ℕ) := Nat.succ_pos j.val
    rw [ite_eq_left (by have := two_le_length_pwrNet (q := q) (ε := ε) hj; omega),
      dimAt_pwrNet_one_of_pos q ε hj]
    simp [Fin.val_succ]
  rw [Fin.val_zero, h0, htail, sum_poly_first_widths n]

/-- Exact first-layer output dimension at depth 1 for `n = 0`: `(pnmNet q ε 0 c).dimAt 1 = 1`. -/
@[simp, grind =] theorem dimAt_pnmNet_one_zero (q ε : ℝ) (c : Fin 1 → ℝ) :
    (pnmNet q ε 0 c).dimAt 1 = 1 := by
  have hlen : (pnmNet q ε 0 c).length = 1 := by simp
  calc (pnmNet q ε 0 c).dimAt 1
      = (pnmNet q ε 0 c).dimAt (pnmNet q ε 0 c).length := by rw [hlen]
    _ = (pnmNet q ε 0 c).outDim := dimAt_length _
    _ = 1 := outDim_pnmNet _ _ _ _

/-- Piecewise formula for `(pnmNet q ε n c).dimAt 1`. -/
theorem dimAt_pnmNet_one (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    (pnmNet q ε n c).dimAt 1 = if n = 0 then 1 else n ^ 2 + 23 * n + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right (by omega), dimAt_pnmNet_one_of_pos q ε hn c]

/-- Counterexample showing `(pnmNet q ε 0 c).dimAt 1 = 1 ≠ 2 + 23 * 0 + 0 ^ 2`. -/
theorem dimAt_pnmNet_one_zero_ne_claim (q ε : ℝ) (c : Fin 1 → ℝ) :
    (pnmNet q ε 0 c).dimAt 1 = 1 ∧ (pnmNet q ε 0 c).dimAt 1 ≠ 2 + 23 * 0 + 0 ^ 2 := by
  rw [dimAt_pnmNet_one_zero]; exact ⟨rfl, by decide⟩

/-- Item (6) of `\label{pnm_prop}`: exact penultimate hidden-layer width of `pnmNet q ε n c`
(`1` for `n = 0`, `24 + 2 * n` for `n ≥ 1`). -/
theorem dimAt_pnmNet_hiddenLength (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    (pnmNet q ε n c).dimAt (pnmNet q ε n c).hiddenLength =
      if n = 0 then 1 else 24 + 2 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ite_eq_left rfl, hiddenLength_def, length_pnmNet, length_pwrNet_zero, Nat.sub_self,
      dimAt_zero, inDim_pnmNet]
  · have h2L := two_le_length_pwrNet (q := q) (ε := ε) hn
    rw [ite_eq_right (by omega), hiddenLength_def, length_pnmNet,
      dimAt_pnmNet_of_lt (by omega) (by omega) c, Fin.sum_univ_castSucc]
    have hlast : (if (pwrNet q ε n).length - 1 < (pwrNet q ε (Fin.last n).val).length
        then (pwrNet q ε (Fin.last n).val).dimAt ((pwrNet q ε n).length - 1) else 2) = 24 := by
      rw [Fin.val_last, ite_eq_left (by omega)]
      have h := dimAt_pwrNet_hiddenLength q ε n
      rw [ite_eq_right (by omega), hiddenLength_def] at h
      exact h
    have hprev : ∑ i : Fin n,
        (if (pwrNet q ε n).length - 1 < (pwrNet q ε i.castSucc.val).length
          then (pwrNet q ε i.castSucc.val).dimAt ((pwrNet q ε n).length - 1) else 2) =
        2 * n := by
      calc ∑ i : Fin n,
            (if (pwrNet q ε n).length - 1 < (pwrNet q ε i.castSucc.val).length
              then (pwrNet q ε i.castSucc.val).dimAt ((pwrNet q ε n).length - 1) else 2)
          = ∑ _ : Fin n, 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hlt := length_pwrNet_strictMono (q := q) (ε := ε) i.isLt
            rw [Fin.val_castSucc, ite_eq_right_iff.mpr (by omega)]
        _ = 2 * n := by simp; ring
    rw [hlast, hprev]; ring

/-- Maximum hidden width of `pnmNet q ε n c` is at most `n ^ 2 + 23 * n + 2`. -/
theorem maxHiddenWidth_pnmNet_le (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    (pnmNet q ε n c).maxHiddenWidth ≤ n ^ 2 + 23 * n + 2 := by
  refine (maxHiddenWidth_le_iff _).mpr fun k hk1 hkL ↦ ?_
  rw [length_pnmNet] at hkL
  rw [dimAt_pnmNet_of_lt hk1 hkL c, Fin.sum_univ_succ]
  have h0 : (if k < (pwrNet q ε 0).length then (pwrNet q ε 0).dimAt k else 2) = 2 := by
    rw [length_pwrNet_zero, ite_eq_right_iff.mpr (by omega)]
  have htail : ∑ j : Fin n,
      (if k < (pwrNet q ε (j.succ : ℕ)).length
        then (pwrNet q ε (j.succ : ℕ)).dimAt k else 2) ≤
      ∑ j ∈ Finset.range n, (24 + 2 * j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ 24 + 2 * j) n]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hlt
    · have hj : 1 ≤ (j.succ : ℕ) := Nat.succ_pos j.val
      exact (dimAt_pwrNet_le_of_lt hj hk1 hlt).trans_eq (by simp [Fin.val_succ])
    · omega
  have hsum := sum_poly_first_widths n
  rw [Fin.val_zero, h0]
  omega

/-- Item (3) of `\label{pnm_prop}` (`n = 0`): exact parameter count of `pnmNet q ε 0 c` is `2`. -/
@[simp, grind =] theorem paramCount_pnmNet_zero (q ε : ℝ) (c : Fin 1 → ℝ) :
    (pnmNet q ε 0 c).paramCount = 2 := by
  rw [paramCount_eq_sum_dimAt, length_pnmNet, length_pwrNet_zero, Finset.sum_range_one,
    dimAt_zero, inDim_pnmNet, dimAt_pnmNet_one_zero]

/-- Item (3) of `\label{pnm_prop}` (all `0 < ε`, `1 ≤ n`): parameter count upper bound for
`pnmNet q ε n c`. -/
theorem paramCount_pnmNet_le_max {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) {n : ℕ} (hn : 1 ≤ n)
    (c : Fin (n + 1) → ℝ) :
    ((pnmNet q ε n c).paramCount : ℝ) ≤
      ((n : ℝ) + 1) *
        ((4 : ℝ) ^ ((n : ℝ) + 3 / 2) +
          (((4 : ℝ) ^ (n + 1) - 1) / 3) *
            ((360 * q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q + 1) + 372)) :=
  paramCount_le_sum_pwr_bound (pnmNet q ε n c) hn hε hq
    (inDim_pnmNet q ε n c) (outDim_pnmNet q ε n c)
    (length_pnmNet q ε n c) (maxHiddenWidth_pnmNet_le q ε n c)

/-- Item (3) of `\label{pnm_prop}` (`0 < ε ≤ 1`, `1 ≤ n`): parameter count upper bound. -/
theorem paramCount_pnmNet_le {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 < q)
    {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1) → ℝ) :
    ((pnmNet q ε n c).paramCount : ℝ) ≤
      ((n : ℝ) + 1) *
        ((4 : ℝ) ^ ((n : ℝ) + 3 / 2) +
          (((4 : ℝ) ^ (n + 1) - 1) / 3) *
            ((360 * q / (q - 2)) * (Real.logb 2 (ε⁻¹) + q + 1) + 372)) := by
  have h := paramCount_pnmNet_le_max hε hq hn c
  rwa [max_eq_right (Real.logb_nonneg (by norm_num) ((one_le_inv₀ hε).mpr hε1))] at h

/-! ### Pointwise Approximation Error, `O(ε)` Rate, and Counterexamples -/

/-- Exact cancellation of the constant (`i = 0`) term in `polyEvalFin c x - evalScalar pnmNet`. -/
theorem polyEvalFin_sub_evalScalar_pnmNet (q ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) (x : ℝ) :
    polyEvalFin c x -
        evalScalar (pnmNet q ε n c) relu (inDim_pnmNet q ε n c) (outDim_pnmNet q ε n c) x =
      ∑ i : Fin n,
        c i.succ *
          (x ^ (i.val + 1) -
            evalScalar (pwrNet q ε (i.val + 1)) relu
              (inDim_pwrNet q ε (i.val + 1)) (outDim_pwrNet q ε (i.val + 1)) x) := by
  rw [polyEvalFin_def, evalScalar_pnmNet, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  have h0 : c 0 * x ^ (0 : Fin (n + 1)).val -
      c 0 * evalScalar (pwrNet q ε (0 : Fin (n + 1)).val) relu
        (inDim_pwrNet q ε _) (outDim_pwrNet q ε _) x = 0 := by
    simp
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.val_succ]
  ring

/-- Sharp repaired Item (4) of `\label{pnm_prop}` (`0 < ε`, `2 < q`). -/
theorem abs_polyEvalFin_sub_evalScalar_pnmNet_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q)
    (n : ℕ) (c : Fin (n + 1) → ℝ) (x : ℝ) :
    |polyEvalFin c x -
        evalScalar (pnmNet q ε n c) relu (inDim_pnmNet q ε n c) (outDim_pnmNet q ε n c) x| ≤
      ∑ i ∈ Finset.Icc 1 n,
        |if h : i ≤ n then c ⟨i, Nat.lt_succ_of_le h⟩ else 0| *
          (|x * (x ^ (i - 1) -
            evalScalar (pwrNet q ε (i - 1)) relu
              (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1)) x)| +
            ε * (1 + |x| ^ q + (pwrBoundSeq ε x (i - 1)) ^ q)) := by
  rw [polyEvalFin_sub_evalScalar_pnmNet]
  have hsum : ∑ i : Fin n,
      |c i.succ| *
        (|x * (x ^ i.val -
          evalScalar (pwrNet q ε i.val) relu (inDim_pwrNet q ε i.val)
            (outDim_pwrNet q ε i.val) x)| +
          ε * (1 + |x| ^ q + (pwrBoundSeq ε x i.val) ^ q)) =
      ∑ i ∈ Finset.Icc 1 n,
        |if h : i ≤ n then c ⟨i, Nat.lt_succ_of_le h⟩ else 0| *
          (|x * (x ^ (i - 1) -
            evalScalar (pwrNet q ε (i - 1)) relu
              (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1)) x)| +
            ε * (1 + |x| ^ q + (pwrBoundSeq ε x (i - 1)) ^ q)) := by
    refine Finset.sum_bij (fun i _ ↦ i.val + 1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h; ext; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro i _
      have hle : i.val + 1 ≤ n := by omega
      simp only [dite_eq_left_of_eq_true (eq_true hle), Nat.add_sub_cancel]
      rfl
  rw [← hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa only [Nat.add_sub_cancel] using
    abs_pow_sub_evalScalar_pwrNet_le hε hq (by omega : 1 ≤ i.val + 1) x

/-- Repaired Item (4) of `\label{pnm_prop}` for `0 < ε ≤ 1`. -/
theorem abs_polyEvalFin_sub_evalScalar_pnmNet_le_of_le_one {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 2 < q) (n : ℕ) (c : Fin (n + 1) → ℝ) (x : ℝ) :
    |polyEvalFin c x -
        evalScalar (pnmNet q ε n c) relu (inDim_pnmNet q ε n c) (outDim_pnmNet q ε n c) x| ≤
      ∑ i ∈ Finset.Icc 1 n,
        |if h : i ≤ n then c ⟨i, Nat.lt_succ_of_le h⟩ else 0| *
          (|x * (x ^ (i - 1) -
            evalScalar (pwrNet q ε (i - 1)) relu
              (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1)) x)| +
            ε + |x| ^ q + (pwrBoundSeq ε x (i - 1)) ^ q) := by
  refine (abs_polyEvalFin_sub_evalScalar_pnmNet_le hε hq n c x).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := Real.rpow_nonneg (abs_nonneg x) q
  have := Real.rpow_nonneg (pwrBoundSeq_nonneg hε.le x (i - 1)) q
  nlinarith

/-- Uniform linear error bound on `ε ∈ (0, 1]` for `pnmNet q ε n c` at fixed `q > 2`, `n`, `c`,
`x`. -/
theorem exists_const_abs_polyEvalFin_sub_evalScalar_pnmNet_le {q : ℝ} (hq : 2 < q) (n : ℕ)
    (c : Fin (n + 1) → ℝ) (x : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      |polyEvalFin c x -
          evalScalar (pnmNet q ε n c) relu (inDim_pnmNet q ε n c) (outDim_pnmNet q ε n c) x| ≤
        B * ε := by
  choose C hC0 hC using fun i : Fin n ↦
    exists_const_abs_pow_sub_evalScalar_pwrNet_le hq (i.val + 1) x
  refine ⟨∑ i : Fin n, |c i.succ| * C i,
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hC0 i), fun ε hε ↦ ?_⟩
  rw [polyEvalFin_sub_evalScalar_pnmNet, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC i ε hε) (abs_nonneg _)

/-- For fixed `q > 2`, `n`, `c`, and `x`, the approximation error of `pnmNet q ε n c` at `x` is
`O(ε)` as `ε → 0⁺`. -/
theorem isBigO_pnmNet_sub_polyEvalFin {q : ℝ} (hq : 2 < q) (n : ℕ)
    (c : Fin (n + 1) → ℝ) (x : ℝ) :
    (fun ε ↦ |polyEvalFin c x -
      evalScalar (pnmNet q ε n c) relu (inDim_pnmNet q ε n c) (outDim_pnmNet q ε n c) x|) =O[
        nhdsWithin 0 (Ioi 0)] id := by
  obtain ⟨B, _, hB⟩ := exists_const_abs_polyEvalFin_sub_evalScalar_pnmNet_le hq n c x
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

/-- Counterexample refuting the unsigned `c_i` bound in `\label{pnm_prop}` item (4) at `n = 1`,
`c = ![0, -1]`, `x = 0` (the RHS is strictly negative while the LHS is nonnegative). -/
theorem pnmNet_missing_abs_counterexample {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) :
    let c : Fin 2 → ℝ := ![0, -1]
    ¬ (|polyEvalFin c 0 -
          evalScalar (pnmNet q ε 1 c) relu (inDim_pnmNet q ε 1 c) (outDim_pnmNet q ε 1 c) 0| ≤
        ∑ i ∈ Finset.Icc 1 1,
          (if h : i ≤ 1 then c ⟨i, Nat.lt_succ_of_le h⟩ else 0) *
            (|(0 : ℝ) * (0 ^ (i - 1) -
              evalScalar (pwrNet q ε (i - 1)) relu
                (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1)) 0)| +
              ε + |(0 : ℝ)| ^ q + (pwrBoundSeq ε 0 (i - 1)) ^ q)) := by
  intro c h
  have h0 : (0 : ℝ) ≤ |polyEvalFin c 0 -
      evalScalar (pnmNet q ε 1 c) relu (inDim_pnmNet q ε 1 c) (outDim_pnmNet q ε 1 c) 0| :=
    abs_nonneg _
  have hrhs : ∑ i ∈ Finset.Icc 1 1,
      (if h : i ≤ 1 then c ⟨i, Nat.lt_succ_of_le h⟩ else 0) *
        (|(0 : ℝ) * (0 ^ (i - 1) -
          evalScalar (pwrNet q ε (i - 1)) relu
            (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1)) 0)| +
          ε + |(0 : ℝ)| ^ q + (pwrBoundSeq ε 0 (i - 1)) ^ q) =
      -(ε + 1) := by
    have hq0 : q ≠ 0 := by linarith
    simp [c, Finset.Icc_self, hq0]
  linarith

/-- Counterexample refuting `O(ε ^ (2 * q * (n - 1)))` in `\label{pnm_prop}` item (4) at `q = 3`,
`n = 2`, `c = ![0, 0, 1]`, and `x = 1 / 3`. -/
theorem not_isBigO_pnmNet_two_sub_sq :
    let c : Fin 3 → ℝ := ![0, 0, 1]
    ¬ ((fun ε ↦ |polyEvalFin c (1 / 3) -
          evalScalar (pnmNet 3 ε 2 c) relu (inDim_pnmNet 3 ε 2 c)
            (outDim_pnmNet 3 ε 2 c) (1 / 3)|) =O[nhdsWithin 0 (Ioi 0)]
        (fun ε ↦ ε ^ (2 * (3 : ℝ) * ((2 : ℝ) - 1)))) := by
  intro c
  have heq : ∀ ε : ℝ,
      |polyEvalFin c (1 / 3) -
          evalScalar (pnmNet 3 ε 2 c) relu (inDim_pnmNet 3 ε 2 c)
            (outDim_pnmNet 3 ε 2 c) (1 / 3)| =
        |(1 / 3 : ℝ) ^ 2 -
          evalScalar (pwrNet 3 ε 2) relu (inDim_pwrNet 3 ε 2) (outDim_pwrNet 3 ε 2) (1 / 3)| := by
    intro ε
    rw [polyEvalFin_sub_evalScalar_pnmNet, Fin.sum_univ_two]
    simp [c]
  simp_rw [heq]
  exact not_isBigO_pwrNet_two_sub_sq

end Papers.arxiv_2402_01058
