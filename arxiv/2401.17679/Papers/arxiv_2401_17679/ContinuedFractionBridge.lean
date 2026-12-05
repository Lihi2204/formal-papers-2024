module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs
public import Papers.arxiv_2401_17679.AlphaConvergents
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bridge to Classical Continued Fractions and Comparison of $B_1$ with $\tilde{B}$

Canonical bridge between the $\alpha = 1$ continued fraction expansion in `Defs` and
`PaperLib.Algebra.ContinuedFractions.Evaluation`, together with the two-sided $O(1)$
comparison between $B_1$ and the classical Brjuno series $\tilde{B}$.

## Main declarations

- `classicalBrjunoSeries`, `classicalBrjunoSeries_def`, `classicalBrjunoSeries_of_not_irrational`,
  `classicalBrjunoSeries_of_irrational`, `classicalBrjunoSeries_add_intCast`: classical Brjuno
  series $\tilde{B}(x) = \sum_{k=0}^\infty (\log a_{k+1}) / q_k$.
- `alphaOrbit_one_eq_iterate_gaussMap`, `alphaDigit_one_zero`, `alphaDigit_one_succ`,
  `alphaSign_one`, `alphaNumSeq_one_eq_cfNumSeqInt`, `alphaDenSeq_one_eq_cfDenSeq`: exact bridge
  at $\alpha = 1$ to `GenContFract.gaussMap`, `cfDigit`, `cfNumSeqInt`, and `cfDenSeq`.
- `brjunoFun_one_le_classicalBrjunoSeries_add`, `classicalBrjunoSeries_le_brjunoFun_one_add`,
  `brjunoFun_one_ne_top_iff_classicalBrjunoSeries_ne_top`: $|B_1(x) - \tilde{B}(x)| \le 4$.

## Source correspondence

In `BCM.tex` (`arXiv:2401.17679v2`):
- Section 3.3 (`BCM.tex:621-624`, $\tilde{B}$): `classicalBrjunoSeries`.
- Section 3.3 (`BCM.tex:639`, $|B_1 - \tilde{B}|$ bounded):
  `brjunoFun_one_le_classicalBrjunoSeries_add`, `classicalBrjunoSeries_le_brjunoFun_one_add`,
  `brjunoFun_one_ne_top_iff_classicalBrjunoSeries_ne_top`.
-/

public section

open Finset Set
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Classical Brjuno Series and $\alpha = 1$ Bridge to `Evaluation` -/

section ClassicalBridge

/-- The classical Brjuno series
$\tilde{B}(x) = \sum_{k=0}^\infty \frac{\log a_{k+1}}{q_k}$ for irrational $x$, and $\top$
for non-irrational $x$. -/
noncomputable def classicalBrjunoSeries (x : ℝ) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (Irrational x) (Classical.propDecidable (Irrational x))
    (∑' k : ℕ, ENNReal.ofReal
      (Real.log (GenContFract.cfDigit (Int.fract x) (k + 1) : ℝ) /
        (GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract x)) k : ℝ)))
    ⊤

theorem classicalBrjunoSeries_def (x : ℝ) :
    classicalBrjunoSeries x =
      @ite ℝ≥0∞ (Irrational x) (Classical.propDecidable (Irrational x))
        (∑' k : ℕ, ENNReal.ofReal
          (Real.log (GenContFract.cfDigit (Int.fract x) (k + 1) : ℝ) /
            (GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract x)) k : ℝ)))
        ⊤ := by rfl

@[simp]
theorem classicalBrjunoSeries_of_not_irrational {x : ℝ} (hx : ¬ Irrational x) :
    classicalBrjunoSeries x = ⊤ := by simp [classicalBrjunoSeries_def, hx]

theorem classicalBrjunoSeries_of_irrational {x : ℝ} (hx : Irrational x) :
    classicalBrjunoSeries x =
      ∑' k : ℕ, ENNReal.ofReal
        (Real.log (GenContFract.cfDigit (Int.fract x) (k + 1) : ℝ) /
          (GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract x)) k : ℝ)) := by
  simp [classicalBrjunoSeries_def, hx]

@[simp]
theorem classicalBrjunoSeries_add_intCast (x : ℝ) (k : ℤ) :
    classicalBrjunoSeries (x + k) = classicalBrjunoSeries x := by
  by_cases hx : Irrational x
  · rw [classicalBrjunoSeries_of_irrational (hx.add_intCast k),
      classicalBrjunoSeries_of_irrational hx, Int.fract_add_intCast]
  · have hxk : ¬ Irrational (x + k) := fun h ↦ hx (by simpa using h.add_intCast (-k))
    rw [classicalBrjunoSeries_of_not_irrational hxk, classicalBrjunoSeries_of_not_irrational hx]

/-- At $\alpha = 1$, `alphaOrbit 1 x k` equals the `k`-th Gauss iterate of `Int.fract x`. -/
theorem alphaOrbit_one_eq_iterate_gaussMap (x : ℝ) (k : ℕ) :
    alphaOrbit 1 x k = GenContFract.gaussMap^[k] (Int.fract x) := by
  induction k with
  | zero =>
    rw [alphaOrbit_zero, alphaMod_def, alphaBar_one, Function.iterate_zero_apply]
    simp only [sub_add_cancel, Int.fract]
    exact abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))
  | succ k ih =>
    have hmem : GenContFract.gaussMap^[k] (Int.fract x) ∈ Ico (0 : ℝ) 1 :=
      GenContFract.iterate_gaussMap_mem_Ico ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ k
    rw [alphaOrbit_succ, ih, Function.iterate_succ_apply',
      alphaGaussMap_one_eq_gaussMap hmem.1 hmem.2.le]

/-- At $\alpha = 1$, the initial quotient `alphaDigit 1 x 0` is `⌊x⌋`. -/
theorem alphaDigit_one_zero (x : ℝ) : alphaDigit 1 x 0 = ⌊x⌋ := by simp [alphaDigit_zero]

/-- At $\alpha = 1$, `alphaDigit 1 x (k + 1)` coincides with
`GenContFract.cfDigit (Int.fract x) (k + 1)`. -/
theorem alphaDigit_one_succ (x : ℝ) (k : ℕ) :
    alphaDigit 1 x (k + 1) = (GenContFract.cfDigit (Int.fract x) (k + 1) : ℤ) := by
  have hxmem : Int.fract x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  rw [GenContFract.cfDigit_succ_cast_int hxmem k, alphaDigit_succ,
    alphaOrbit_one_eq_iterate_gaussMap]
  split_ifs with h0
  · rw [h0, GenContFract.gaussDigit_zero]
  · rw [GenContFract.gaussDigit_eq_floor_inv]; simp

/-- At $\alpha = 1$, every sign `alphaSign 1 x n` equals `1`. -/
@[simp]
theorem alphaSign_one (x : ℝ) (n : ℕ) : alphaSign 1 x n = 1 := by
  cases n with
  | zero =>
    rw [alphaSign_zero, alphaDigit_one_zero]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Int.floor_le x) h
  | succ k =>
    rw [alphaSign_succ]
    split_ifs with h0 hle
    · rfl
    · rfl
    · exfalso; apply hle
      rw [alphaDigit_succ]; simp only [h0, ↓reduceIte, sub_add_cancel]; exact Int.floor_le _

/-- At $\alpha = 1$, `alphaNumSeq 1 x k` coincides with `GenContFract.cfNumSeqInt`. -/
theorem alphaNumSeq_one_eq_cfNumSeqInt (x : ℝ) (k : ℕ) :
    alphaNumSeq 1 x k =
      GenContFract.cfNumSeqInt ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 =>
      rw [alphaNumSeq_succ, alphaNumSeq_zero, alphaNumPrev_zero, alphaDigit_one_zero,
        alphaDigit_one_succ, alphaSign_one, GenContFract.cfNumSeqInt_one]; ring
    | m + 2 =>
      rw [alphaNumSeq_succ, alphaNumPrev_succ, GenContFract.cfNumSeqInt_add_two,
        alphaDigit_one_succ, alphaSign_one, ih (m + 1) (by omega), ih m (by omega)]; ring

/-- At $\alpha = 1$, `alphaDenSeq 1 x k` coincides with `GenContFract.cfDenSeq`. -/
theorem alphaDenSeq_one_eq_cfDenSeq (x : ℝ) (k : ℕ) :
    alphaDenSeq 1 x k =
      (GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract x)) k : ℤ) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 =>
      rw [alphaDenSeq_succ, alphaDenSeq_zero, alphaDenPrev_zero, alphaDigit_one_succ,
        alphaSign_one, GenContFract.cfDenSeq_one]; ring
    | m + 2 =>
      rw [alphaDenSeq_succ, alphaDenPrev_succ, GenContFract.cfDenSeq_add_two,
        alphaDigit_one_succ, alphaSign_one, ih (m + 1) (by omega), ih m (by omega)]
      push_cast; ring

end ClassicalBridge

/-! ### Comparison Between $B_1(x)$ and $\tilde{B}(x)$ -/

section ClassicalComparison

/-- Every iterate `alphaOrbit 1 x j` lies strictly below `1`. -/
theorem alphaOrbit_one_lt_one (x : ℝ) (j : ℕ) : alphaOrbit 1 x j < 1 := by
  rw [alphaOrbit_one_eq_iterate_gaussMap]
  exact (GenContFract.iterate_gaussMap_mem_Ico ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ j).2

/-- For irrational `x`, every regular partial quotient `cfDigit (Int.fract x) n` (`1 ≤ n`) is at
least `1`. -/
theorem one_le_cfDigit_fract {x : ℝ} (hx : Irrational x) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ GenContFract.cfDigit (Int.fract x) n := by
  have hirr : Irrational (Int.fract x) := by rw [Int.fract]; exact hx.sub_intCast ⌊x⌋
  exact (GenContFract.irrational_iff_forall_one_le_cfDigit
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).mp hirr n hn

/-- Elementary bound $u \log(1 / u) \le 1 / 2$ for $u > 0$. -/
theorem mul_log_one_div_le_half {u : ℝ} (hu : 0 < u) :
    u * Real.log (1 / u) ≤ 1 / 2 := by
  have hv : 0 < (Real.exp 1 * u)⁻¹ := inv_pos.mpr (mul_pos (Real.exp_pos 1) hu)
  have hlog := Real.log_le_sub_one_of_pos hv
  rw [Real.log_inv, Real.log_mul (Real.exp_ne_zero 1) hu.ne', Real.log_exp] at hlog
  have h1 : -Real.log u ≤ (Real.exp 1 * u)⁻¹ := by linarith
  have hinv : u * Real.log (1 / u) ≤ (Real.exp 1)⁻¹ := by
    rw [one_div, Real.log_inv]
    exact (mul_le_mul_of_nonneg_left h1 hu.le).trans_eq
      (by field_simp [hu.ne', Real.exp_ne_zero 1])
  refine hinv.trans ?_
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le

/-- Uniform bound $\sum_{j=0}^\infty \beta_j(x) \le 4$ for $\alpha = 1$ and irrational $x$. -/
theorem tsum_alphaBeta_one_le_four {x : ℝ} (hx : Irrational x) :
    ∑' j : ℕ, ENNReal.ofReal (alphaBeta 1 x j) ≤ 4 := by
  rw [tsum_eq_zero_add' CompleteLattice.summable, alphaBeta_zero, ENNReal.ofReal_one]
  have htail : ∑' k : ℕ, ENNReal.ofReal (alphaBeta 1 x (k + 1)) ≤
      ∑' k : ℕ, (ENNReal.ofReal goldenInv) ^ k :=
    tsum_le_tsum fun k ↦ by
      rw [← ENNReal.ofReal_pow goldenInv_pos.le]
      exact ENNReal.ofReal_le_ofReal
        ((alphaBeta_le_alpha_mul_goldenInv_pow goldenInv_lt_one le_rfl hx k).trans_eq
          (one_mul _))
  rw [ENNReal.tsum_geometric, inv_eq_one_div, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 goldenInv_pos.le,
    ← ENNReal.ofReal_div_of_pos (sub_pos.mpr goldenInv_lt_one)] at htail
  have hsqrt : Real.sqrt 5 < 7 / 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hg_lt : goldenInv < 2 / 3 := by rw [goldenInv_def]; linarith
  have hdiv_le : 1 / (1 - goldenInv) ≤ 3 :=
    (div_le_iff₀ (sub_pos.mpr goldenInv_lt_one)).mpr (by linarith)
  have h3 : ENNReal.ofReal (1 / (1 - goldenInv)) ≤ 3 :=
    (ENNReal.ofReal_le_ofReal hdiv_le).trans (by norm_num)
  exact (add_le_add le_rfl (htail.trans h3)).trans (by norm_num)

private lemma alphaBeta_one_le_inv_cfDenSeq {x : ℝ} (hx : Irrational x) (j : ℕ) :
    alphaBeta 1 x j ≤ 1 / (GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract x)) j : ℝ) := by
  cases j with
  | zero => simp
  | succ k =>
    have hbd := (alphaBeta_mul_den_bounds (by norm_num : (1 : ℝ) / 2 ≤ 1) le_rfl hx k).2
    rw [alphaDenSeq_one_eq_cfDenSeq, Int.cast_natCast, div_one] at hbd
    have hQpos : (0 : ℝ) < GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract x)) (k + 1) :=
      by exact_mod_cast GenContFract.cfDenSeq_pos fun m hm _ ↦ one_le_cfDigit_fract hx hm
    exact (le_div_iff₀ hQpos).mpr hbd.le

/-- Uniform bound $\sum_{k=0}^\infty q_{k+1}^{-1} \le 3$ for regular continued fraction
denominators with positive digits. -/
theorem tsum_inv_cfDenSeq_succ_le_three {a : ℕ → ℕ} (ha : ∀ j, 1 ≤ j → 1 ≤ a j) :
    ∑' k : ℕ, ENNReal.ofReal (1 / (GenContFract.cfDenSeq a (k + 1) : ℝ)) ≤ 3 := by
  have hhalf : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (1 / (GenContFract.cfDenSeq a (k + 1) : ℝ)) ≤
        (1 / 2 : ℝ≥0∞) ^ ((k + 1) / 2) := fun k ↦ by
    have hpow : (2 : ℝ) ^ ((k + 1) / 2) ≤ (GenContFract.cfDenSeq a (k + 1) : ℝ) := by
      rw [GenContFract.cfDenSeq_def]
      exact_mod_cast GenContFract.two_pow_half_le_cfDen (R := ℕ)
        fun i _ ↦ ha (i + 1) (by omega)
    have hle : 1 / (GenContFract.cfDenSeq a (k + 1) : ℝ) ≤ (1 / 2 : ℝ) ^ ((k + 1) / 2) := by
      rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) hpow
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq
      (by rw [ENNReal.ofReal_pow (by norm_num), hhalf])
  have hsum_even : ∀ N : ℕ,
      ∑ k ∈ Finset.range (2 * N + 1), (1 / 2 : ℝ≥0∞) ^ ((k + 1) / 2) =
        1 + ∑ m ∈ Finset.range N, (1 / 2 : ℝ≥0∞) ^ m := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have h2h : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
        rw [one_div]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      have hpair : (1 / 2 : ℝ≥0∞) ^ (N + 1) + (1 / 2 : ℝ≥0∞) ^ (N + 1) = (1 / 2 : ℝ≥0∞) ^ N := by
        rw [← two_mul, pow_succ', ← mul_assoc, h2h, one_mul]
      rw [show (2 * N + 1 + 1) / 2 = N + 1 by omega,
        show (2 * N + 1 + 1 + 1) / 2 = N + 1 by omega, add_assoc, add_assoc, hpair, ← add_assoc]
  have hgeom : ∑' m : ℕ, (1 / 2 : ℝ≥0∞) ^ m = 2 := by rw [ENNReal.tsum_geometric]; norm_num
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun M ↦ ?_
  have hsub := Finset.sum_le_sum_of_subset (f := fun k ↦ (1 / 2 : ℝ≥0∞) ^ ((k + 1) / 2))
    (Finset.range_mono (by omega : M ≤ 2 * M + 1))
  rw [hsum_even M] at hsub
  exact hsub.trans ((add_le_add le_rfl (sum_le_tsum _)).trans (by rw [hgeom]; norm_num))

/-- Upper bound $B_1(x) \le \tilde{B}(x) + 4$. -/
theorem brjunoFun_one_le_classicalBrjunoSeries_add (x : ℝ) :
    brjunoFun 1 x ≤ classicalBrjunoSeries x + 4 := by
  by_cases hx : Irrational x
  · rw [brjunoFun_of_irrational hx, classicalBrjunoSeries_of_irrational hx]
    set a := GenContFract.cfDigit (Int.fract x)
    have hterm : ∀ j : ℕ,
        ENNReal.ofReal (alphaBeta 1 x j * Real.log (1 / alphaOrbit 1 x j)) ≤
          ENNReal.ofReal (Real.log (a (j + 1) : ℝ) / (GenContFract.cfDenSeq a j : ℝ)) +
            ENNReal.ofReal (alphaBeta 1 x j * Real.log 2) := fun j ↦ by
      have hy_pos := alphaOrbit_pos_of_irrational (α := 1) hx j
      have hy1_pos := alphaOrbit_pos_of_irrational (α := 1) hx (j + 1)
      have hy1_lt := alphaOrbit_one_lt_one x (j + 1)
      have ha_ge : (1 : ℝ) ≤ (a (j + 1) : ℝ) := by
        exact_mod_cast one_le_cfDigit_fract hx (by omega)
      have hQ_pos : (0 : ℝ) < GenContFract.cfDenSeq a j := by
        exact_mod_cast GenContFract.cfDenSeq_pos fun m hm _ ↦ one_le_cfDigit_fract hx hm
      have hinv := inv_alphaOrbit_eq_digit_add_sign_mul (α := 1) hy_pos.ne'
      rw [alphaDigit_one_succ, alphaSign_one, Int.cast_one, Int.cast_natCast, one_mul] at hinv
      have hlog_le : Real.log (1 / alphaOrbit 1 x j) ≤
          Real.log (a (j + 1) : ℝ) + Real.log 2 := by
        rw [one_div, hinv, ← Real.log_mul (by linarith) (by norm_num)]
        exact Real.log_le_log (by linarith) (by linarith)
      have hlog_nn := Real.log_nonneg ha_ge
      have hbeta_nn := alphaBeta_nonneg 1 x j
      have h1 := mul_le_mul_of_nonneg_left hlog_le hbeta_nn
      have h2 := mul_le_mul_of_nonneg_right (alphaBeta_one_le_inv_cfDenSeq hx j) hlog_nn
      rw [mul_add] at h1; rw [one_div_mul_eq_div] at h2
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq
        (ENNReal.ofReal_add (div_nonneg hlog_nn hQ_pos.le)
          (mul_nonneg hbeta_nn (Real.log_nonneg (by norm_num))))
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have herr : ∑' j : ℕ, ENNReal.ofReal (alphaBeta 1 x j * Real.log 2) ≤ 4 :=
      (tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (alphaBeta_nonneg 1 x j) hlog2)).trans
        (tsum_alphaBeta_one_le_four hx)
    exact ((tsum_le_tsum hterm).trans_eq tsum_add).trans (add_le_add le_rfl herr)
  · simp [hx]

/-- Lower bound $\tilde{B}(x) \le B_1(x) + 4$. -/
theorem classicalBrjunoSeries_le_brjunoFun_one_add (x : ℝ) :
    classicalBrjunoSeries x ≤ brjunoFun 1 x + 4 := by
  by_cases hx : Irrational x
  · rw [classicalBrjunoSeries_of_irrational hx, brjunoFun_of_irrational hx]
    set a := GenContFract.cfDigit (Int.fract x)
    let err : ℕ → ℝ≥0∞
      | 0 => 0
      | k + 1 => ENNReal.ofReal (1 / (GenContFract.cfDenSeq a (k + 1) : ℝ))
    have hterm : ∀ j : ℕ,
        ENNReal.ofReal (Real.log (a (j + 1) : ℝ) / (GenContFract.cfDenSeq a j : ℝ)) ≤
          ENNReal.ofReal (alphaBeta 1 x j * Real.log (1 / alphaOrbit 1 x j)) + err j := fun j ↦ by
      have hy_pos := alphaOrbit_pos_of_irrational (α := 1) hx j
      have hy1_pos := alphaOrbit_pos_of_irrational (α := 1) hx (j + 1)
      have ha_ge : (1 : ℝ) ≤ (a (j + 1) : ℝ) := by
        exact_mod_cast one_le_cfDigit_fract hx (by omega)
      have hlog_nn := Real.log_nonneg ha_ge
      have hinv := inv_alphaOrbit_eq_digit_add_sign_mul (α := 1) hy_pos.ne'
      rw [alphaDigit_one_succ, alphaSign_one, Int.cast_one, Int.cast_natCast, one_mul] at hinv
      have hlog_le : Real.log (a (j + 1) : ℝ) ≤ Real.log (1 / alphaOrbit 1 x j) := by
        rw [one_div, hinv]; exact Real.log_le_log (by linarith) (by linarith)
      cases j with
      | zero =>
        simp only [GenContFract.cfDenSeq_zero, Nat.cast_one, div_one, alphaBeta_zero, one_mul,
          err, add_zero]
        exact ENNReal.ofReal_le_ofReal hlog_le
      | succ k =>
        have hden : 0 < (alphaDenSeq 1 x k : ℝ) +
            (alphaDenPrev 1 x k : ℝ) * (alphaSign 1 x k : ℝ) * alphaOrbit 1 x k := by
          cases k with
          | zero => simp
          | succ r =>
            have hq1 : (0 : ℝ) < alphaDenSeq 1 x (r + 1) := by
              have h := one_le_alphaDenSeq (by norm_num) le_rfl hx (r + 1)
              exact_mod_cast (by omega : (0 : ℤ) < alphaDenSeq 1 x (r + 1))
            have hq0 : (0 : ℝ) ≤ alphaDenSeq 1 x r := by
              have h := one_le_alphaDenSeq (by norm_num) le_rfl hx r
              exact_mod_cast (by omega : (0 : ℤ) ≤ alphaDenSeq 1 x r)
            rw [alphaDenPrev_succ, alphaSign_one, Int.cast_one, mul_one]
            exact add_pos_of_pos_of_nonneg hq1 (mul_nonneg hq0 (alphaOrbit_nonneg 1 x (r + 1)))
        have hbeta_eq : alphaBeta 1 x (k + 1) =
            1 / ((GenContFract.cfDenSeq a (k + 1) : ℝ) +
              (GenContFract.cfDenSeq a k : ℝ) * alphaOrbit 1 x (k + 1)) := by
          rw [alphaBeta_succ_eq_abs_sub hden fun m _ ↦ (irrational_alphaOrbit hx m).ne_zero,
            abs_alphaDenSeq_mul_sub_alphaNumSeq (by norm_num) le_rfl hx k,
            alphaDenSeq_one_eq_cfDenSeq, alphaDenSeq_one_eq_cfDenSeq, alphaSign_one,
            Int.cast_one, Int.cast_natCast, Int.cast_natCast, one_mul]
        have hQk_pos : (0 : ℝ) < GenContFract.cfDenSeq a k := by
          exact_mod_cast GenContFract.cfDenSeq_pos fun m hm _ ↦ one_le_cfDigit_fract hx hm
        have hQk1_pos : (0 : ℝ) < GenContFract.cfDenSeq a (k + 1) := by
          exact_mod_cast GenContFract.cfDenSeq_pos fun m hm _ ↦ one_le_cfDigit_fract hx hm
        have hQk_le : (GenContFract.cfDenSeq a k : ℝ) ≤ GenContFract.cfDenSeq a (k + 1) := by
          exact_mod_cast GenContFract.cfDenSeq_mono (fun m hm _ ↦ one_le_cfDigit_fract hx hm)
            (Nat.le_succ k)
        set D : ℝ := (GenContFract.cfDenSeq a (k + 1) : ℝ) +
          (GenContFract.cfDenSeq a k : ℝ) * alphaOrbit 1 x (k + 1)
        have hD_pos : 0 < D := by dsimp [D]; positivity
        have hdiff_le : 1 / (GenContFract.cfDenSeq a (k + 1) : ℝ) - alphaBeta 1 x (k + 1) ≤
            alphaOrbit 1 x (k + 1) / (GenContFract.cfDenSeq a (k + 1) : ℝ) := by
          rw [hbeta_eq, one_div, one_div, inv_sub_inv hQk1_pos.ne' hD_pos.ne',
            show D - (GenContFract.cfDenSeq a (k + 1) : ℝ) =
              (GenContFract.cfDenSeq a k : ℝ) * alphaOrbit 1 x (k + 1) by dsimp [D]; ring,
            div_le_div_iff₀ (mul_pos hQk1_pos hD_pos) hQk1_pos]
          have hQk_le_D : (GenContFract.cfDenSeq a k : ℝ) ≤ D := by
            have := mul_nonneg hQk_pos.le hy_pos.le; dsimp [D]; linarith
          have hprod := mul_le_mul_of_nonneg_right hQk_le_D (mul_nonneg hy_pos.le hQk1_pos.le)
          linarith
        have h1 : Real.log (a (k + 2) : ℝ) / (GenContFract.cfDenSeq a (k + 1) : ℝ) =
            alphaBeta 1 x (k + 1) * Real.log (a (k + 2) : ℝ) +
              (1 / (GenContFract.cfDenSeq a (k + 1) : ℝ) - alphaBeta 1 x (k + 1)) *
                Real.log (a (k + 2) : ℝ) := by ring
        have h2 := mul_le_mul_of_nonneg_left hlog_le (alphaBeta_nonneg 1 x (k + 1))
        have h3 := mul_le_mul hdiff_le hlog_le hlog_nn (div_nonneg hy_pos.le hQk1_pos.le)
        have h4 := (mul_log_one_div_le_half hy_pos).trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
        have h5 := (mul_le_mul_of_nonneg_left h4 (div_nonneg zero_le_one hQk1_pos.le)).trans_eq
          (mul_one _)
        have h6 : (alphaOrbit 1 x (k + 1) / (GenContFract.cfDenSeq a (k + 1) : ℝ)) *
            Real.log (1 / alphaOrbit 1 x (k + 1)) =
            (1 / (GenContFract.cfDenSeq a (k + 1) : ℝ)) *
              (alphaOrbit 1 x (k + 1) * Real.log (1 / alphaOrbit 1 x (k + 1))) := by ring
        have hbeta_term_nn : 0 ≤ alphaBeta 1 x (k + 1) * Real.log (1 / alphaOrbit 1 x (k + 1)) :=
          mul_nonneg (alphaBeta_nonneg 1 x (k + 1))
            (Real.log_nonneg ((one_le_div hy_pos).mpr (alphaOrbit_one_lt_one x (k + 1)).le))
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq
          (ENNReal.ofReal_add hbeta_term_nn (div_nonneg zero_le_one hQk1_pos.le))
    have herr_sum : ∑' j : ℕ, err j ≤ 4 := by
      rw [tsum_eq_zero_add' CompleteLattice.summable]; simp only [err, zero_add]
      exact (tsum_inv_cfDenSeq_succ_le_three fun j hj ↦ one_le_cfDigit_fract hx hj).trans
        (by norm_num)
    exact ((tsum_le_tsum hterm).trans_eq tsum_add).trans (add_le_add le_rfl herr_sum)
  · simp [hx]

/-- Finiteness equivalence between $B_1(x)$ and $\tilde{B}(x)$. -/
theorem brjunoFun_one_ne_top_iff_classicalBrjunoSeries_ne_top (x : ℝ) :
    brjunoFun 1 x ≠ ⊤ ↔ classicalBrjunoSeries x ≠ ⊤ := by
  constructor <;> intro h htop
  · exact ((classicalBrjunoSeries_le_brjunoFun_one_add x).trans_lt
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr h, by norm_num⟩)).ne htop
  · exact ((brjunoFun_one_le_classicalBrjunoSeries_add x).trans_lt
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr h, by norm_num⟩)).ne htop

end ClassicalComparison

end Papers.arxiv_2401_17679
