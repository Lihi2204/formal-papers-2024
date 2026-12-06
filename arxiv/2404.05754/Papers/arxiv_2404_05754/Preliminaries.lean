module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, "Existence and
   approximation of fixed points of enriched contractions in quasi-Banach spaces",
   arXiv:2404.05754 (v1), https://arxiv.org/abs/2404.05754. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.CoifmanWeiss.SingularIntegral
public import PaperLib.Analysis.NormedSpace.QuasiBanach

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Preliminaries on Quasi-Normed Spaces, Induced Quasimetrics, and Series Completeness

Formalization of Section 2 (`Preliminaries`) of Vasile Berinde, *"Existence and approximation
of fixed points of enriched contractions in quasi-Banach spaces"*, `arXiv:2404.05754v1`.

## Main declarations

* `Papers.arxiv_2404_05754.quasiNormDist`,
  `Papers.arxiv_2404_05754.isQuasiMetric_quasiNormDist`: the quasimetric `d(x, y) = ‖x - y‖`
  induced by a `C`-quasi-norm (`main.tex:126-162`).
* `Papers.arxiv_2404_05754.EllHalfSeq`: Tychonoff's sequence space $\ell_{1/2}$ equipped with
  the `2`-quasi-norm `‖x‖ = (∑' n, √|x n|)²`, together with `isQuasiNorm_ellHalfSeq` and
  `isQuasiComplete_ellHalfSeq` (`main.tex:164-175`).
* `Papers.arxiv_2404_05754.isQuasiComplete_iff_summable_series`: Maligranda's series
  characterization of completeness in `C`-quasi-normed spaces (`main.tex:209-259`, repaired with
  the `C ^ (n + 1)` weight used in the proof at `main.tex:229`).
* `Papers.arxiv_2404_05754.isQuasiCauchy_of_step_ratio_le`: sequential Cauchy criterion for
  sequences with geometrically decaying step norms `‖x (n + 2) - x (n + 1)‖ ≤ γ * ‖x (n + 1) - x n‖`
  for `γ ∈ [0, 1)` (Lemma 1, Equation (4), `main.tex:266-272`).

## Source correspondence

* Definition 1 (`main.tex:126-135`): `NormedSpace.IsQuasiNorm ℝ X C`.
* Definition 2, Equation (1) (`main.tex:145-162`): `CoifmanWeiss.IsQuasiMetric d K` and
  `isQuasiMetric_quasiNormDist`.
* Section 2, Equation (2) (`main.tex:164-175`): `EllHalfSeq`, `isQuasiNorm_ellHalfSeq`,
  `isQuasiComplete_ellHalfSeq`.
* Theorem 1 (`main.tex:209-217`, proof `main.tex:218-259`): `isQuasiComplete_iff_summable_series`.
* Lemma 1, Equation (4) (`main.tex:266-272`): `isQuasiCauchy_of_step_ratio_le`.

## Formalization Notes

* At `main.tex:209-217`, the statement of Maligranda's series completeness characterization omits
  the exponential weight `C ^ n` in the summability hypothesis `∑' n, ‖x n‖ < ∞` (whereas the
  proof at `main.tex:229` assumes `∑' n, C ^ n * ‖x n‖ < ∞`). `isQuasiComplete_iff_summable_series`
  states the sharp weighted equivalence; `Counterexamples.lean` disproves the unweighted form on
  `EllHalfSeq`.
-/

public section

open Filter Finset Function PaperLib Set
open scoped Topology

namespace Papers.arxiv_2404_05754

/-! ### Induced Quasimetric from a Quasi-Norm -/

section InducedQuasiMetric

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X]

/-- The quasimetric `d(x, y) = ‖x - y‖` induced by a quasi-norm on `X` (`main.tex:159-162`). -/
@[expose] def quasiNormDist (x y : X) : ℝ := ‖x - y‖

omit [Module ℝ X] in
theorem quasiNormDist_def : (quasiNormDist : X → X → ℝ) = fun x y ↦ ‖x - y‖ := rfl

omit [Module ℝ X] in
@[simp, grind =]
theorem quasiNormDist_apply (x y : X) : quasiNormDist x y = ‖x - y‖ := rfl

/-- Any `C`-quasi-norm induces a symmetric `C`-quasimetric `d(x, y) = ‖x - y‖`
(Definition 2, Equation (1), `main.tex:145-162`). -/
theorem isQuasiMetric_quasiNormDist {C : ℝ} (hX : NormedSpace.IsQuasiNorm ℝ X C) :
    CoifmanWeiss.IsQuasiMetric (quasiNormDist : X → X → ℝ) C := by
  refine ⟨hX.one_le, fun x y ↦ hX.norm_nonneg (x - y), fun x y ↦ ?_,
    fun x y ↦ hX.norm_sub_rev x y, fun x y z ↦ hX.norm_sub_le_sub_add_sub x y z⟩
  rw [quasiNormDist_apply, hX.norm_eq_zero, sub_eq_zero]

end InducedQuasiMetric

/-! ### Geometric Step-Ratio Quasi-Cauchy Lemma -/

section StepRatioLemma

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X]

omit [Module ℝ X] in
private lemma step_norm_le_pow_mul {x : ℕ → X} {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hstep : ∀ n : ℕ, ‖x (n + 2) - x (n + 1)‖ ≤ γ * ‖x (n + 1) - x n‖) (k : ℕ) :
    ‖x (k + 1) - x k‖ ≤ γ ^ k * ‖x 1 - x 0‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ‖x (k + 1 + 1) - x (k + 1)‖
        ≤ γ * ‖x (k + 1) - x k‖ := hstep k
      _ ≤ γ * (γ ^ k * ‖x 1 - x 0‖) := mul_le_mul_of_nonneg_left ih hγ0
      _ = γ ^ (k + 1) * ‖x 1 - x 0‖ := by rw [pow_succ']; ring

/-- **Lemma 1** (Equation (4), `main.tex:266-272`): if `{x_n}` in a `C`-quasi-normed space
satisfies `‖x_{n+2} - x_{n+1}‖ ≤ γ * ‖x_{n+1} - x_n‖` for all `n : ℕ` with `γ ∈ [0, 1)`, then
`{x_n}` is quasi-Cauchy (`NormedSpace.IsQuasiCauchy x`). Holds for arbitrary `C ≥ 1`. -/
theorem isQuasiCauchy_of_step_ratio_le {C : ℝ} (hX : NormedSpace.IsQuasiNorm ℝ X C)
    {x : ℕ → X} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hstep : ∀ n : ℕ, ‖x (n + 2) - x (n + 1)‖ ≤ γ * ‖x (n + 1) - x n‖) :
    NormedSpace.IsQuasiCauchy x := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp hpow) (1 / (2 * C))
    (div_pos one_pos (mul_pos two_pos hX.pos))
  set m := max m₀ 1
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right m₀ 1)
  have hγm_lt : γ ^ m < 1 / (2 * C) := by
    simpa only [Real.dist_0_eq_abs, abs_of_nonneg (pow_nonneg hγ0 m)] using
      hm₀ m (le_max_left m₀ 1)
  have hCγm : C * γ ^ m < 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_left hγm_lt hX.pos
    have hcancel : C * (1 / (2 * C)) = 1 / 2 := by field_simp [hX.pos.ne']
    rwa [hcancel] at hmul
  have hCγm_lt1 : C * γ ^ m < 1 := lt_trans hCγm (by norm_num)
  have h1_sub_pos : 0 < 1 - C * γ ^ m := sub_pos.mpr hCγm_lt1
  set M : ℝ := ∑ j ∈ Finset.range m, C ^ (j + 1) * γ ^ j
  have hM_nn : 0 ≤ M :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hX.pos.le _) (pow_nonneg hγ0 _)
  have hblock : ∀ k r : ℕ, r ≤ m → ‖x (k + r) - x k‖ ≤ M * γ ^ k * ‖x 1 - x 0‖ := by
    intro k r hr
    calc ‖x (k + r) - x k‖ = ‖x k - x (k + r)‖ := hX.norm_sub_rev _ _
      _ ≤ ∑ j ∈ Finset.range r, C ^ (j + 1) * ‖x (k + j) - x (k + j + 1)‖ :=
          hX.norm_sub_le_sum x k r
      _ ≤ ∑ j ∈ Finset.range r, C ^ (j + 1) * (γ ^ (k + j) * ‖x 1 - x 0‖) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hX.pos.le _)
          rw [hX.norm_sub_rev]
          exact step_norm_le_pow_mul hγ0 hstep (k + j)
      _ = (∑ j ∈ Finset.range r, C ^ (j + 1) * γ ^ j) * γ ^ k * ‖x 1 - x 0‖ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add]; ring
      _ ≤ M * γ ^ k * ‖x 1 - x 0‖ := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hγ0 k)) (hX.norm_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr)
            fun j _ _ ↦ mul_nonneg (pow_nonneg hX.pos.le _) (pow_nonneg hγ0 _)
  have hchain : ∀ a q : ℕ, ‖x (a + q * m) - x a‖ ≤
      C * M / (1 - C * γ ^ m) * γ ^ a * ‖x 1 - x 0‖ := by
    intro a q
    let y : ℕ → X := fun s ↦ x (a + s * m)
    have hCγm_nn : 0 ≤ C * γ ^ m := mul_nonneg hX.pos.le (pow_nonneg hγ0 m)
    have hgeom : ∑ s ∈ Finset.range q, (C * γ ^ m) ^ s ≤ 1 / (1 - C * γ ^ m) := by
      rw [geom_sum_eq hCγm_lt1.ne,
        show ((C * γ ^ m) ^ q - 1) / (C * γ ^ m - 1) = (1 - (C * γ ^ m) ^ q) / (1 - C * γ ^ m) by
          have : C * γ ^ m - 1 ≠ 0 := by linarith
          have : 1 - C * γ ^ m ≠ 0 := h1_sub_pos.ne'
          field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hCγm_nn q]) h1_sub_pos.le
    have hy_sum := hX.norm_sub_le_sum y 0 q
    rw [zero_add] at hy_sum
    calc ‖x (a + q * m) - x a‖ = ‖y 0 - y q‖ := by simp [y, hX.norm_sub_rev]
      _ ≤ ∑ s ∈ Finset.range q, C ^ (s + 1) * ‖y (0 + s) - y (0 + s + 1)‖ := hy_sum
      _ ≤ ∑ s ∈ Finset.range q, C ^ (s + 1) * (M * γ ^ (a + s * m) * ‖x 1 - x 0‖) := by
          refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hX.pos.le _)
          have hidx : a + (s + 1) * m = (a + s * m) + m := by ring
          dsimp only [y]
          rw [zero_add, hX.norm_sub_rev, hidx]
          exact hblock (a + s * m) m le_rfl
      _ = C * M * γ ^ a * ‖x 1 - x 0‖ * ∑ s ∈ Finset.range q, (C * γ ^ m) ^ s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [pow_succ', pow_add, mul_comm s m, pow_mul, mul_pow]; ring
      _ ≤ C * M * γ ^ a * ‖x 1 - x 0‖ * (1 / (1 - C * γ ^ m)) :=
          mul_le_mul_of_nonneg_left hgeom
            (mul_nonneg (mul_nonneg (mul_nonneg hX.pos.le hM_nn) (pow_nonneg hγ0 a))
              (hX.norm_nonneg _))
      _ = C * M / (1 - C * γ ^ m) * γ ^ a * ‖x 1 - x 0‖ := by ring
  set K₀ : ℝ := C * M * (1 + C / (1 - C * γ ^ m)) * ‖x 1 - x 0‖
  have hK₀_nn : 0 ≤ K₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg hX.pos.le hM_nn)
      (add_nonneg zero_le_one (div_nonneg hX.pos.le h1_sub_pos.le))) (hX.norm_nonneg _)
  have htail : ∀ a b : ℕ, a ≤ b → ‖x a - x b‖ ≤ K₀ * γ ^ a := by
    intro a b hab
    set d := b - a
    set q := d / m
    set r := d % m
    have hd : b = (a + q * m) + r := by
      have hdiv : q * m + r = d := Nat.div_add_mod' d m
      omega
    have hr_lt : r < m := Nat.mod_lt d hm_pos
    have hrem : ‖x b - x (a + q * m)‖ ≤ M * γ ^ a * ‖x 1 - x 0‖ := by
      rw [hd]
      calc ‖x (a + q * m + r) - x (a + q * m)‖
          ≤ M * γ ^ (a + q * m) * ‖x 1 - x 0‖ := hblock (a + q * m) r hr_lt.le
        _ ≤ M * γ ^ a * ‖x 1 - x 0‖ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ?_ hM_nn) (hX.norm_nonneg _)
            rw [pow_add]
            exact mul_le_of_le_one_right (pow_nonneg hγ0 a) (pow_le_one₀ hγ0 hγ1.le)
    calc ‖x a - x b‖ = ‖x b - x a‖ := hX.norm_sub_rev _ _
      _ ≤ C * (‖x b - x (a + q * m)‖ + ‖x (a + q * m) - x a‖) :=
          hX.norm_sub_le_sub_add_sub _ _ _
      _ ≤ C * (M * γ ^ a * ‖x 1 - x 0‖ + C * M / (1 - C * γ ^ m) * γ ^ a * ‖x 1 - x 0‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hrem (hchain a q)) hX.pos.le
      _ = K₀ * γ ^ a := by simp only [K₀]; ring
  have htend : Filter.Tendsto (fun a : ℕ ↦ K₀ * γ ^ a) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul K₀
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  have hlt : ∀ a : ℕ, N ≤ a → K₀ * γ ^ a < ε := fun a ha ↦ by
    simpa only [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg hK₀_nn (pow_nonneg hγ0 a))] using
      hN a ha
  rcases le_total i j with hij | hji
  · exact (htail i j hij).trans_lt (hlt i hi)
  · rw [hX.norm_sub_rev]
    exact (htail j i hji).trans_lt (hlt j hj)

end StepRatioLemma

/-! ### Maligranda's Series Completeness Characterization (`main.tex:209-259`) -/

section SeriesCompleteness

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X]

/-- Finite partial-sum bound in a `C`-quasi-normed space (`main.tex:219-228` and `247-248`):
`‖∑ k ∈ range n, x k‖ ≤ ∑ k ∈ range n, C ^ (k + 1) * ‖x k‖`. -/
theorem norm_sum_range_le_weighted {C : ℝ} (hX : NormedSpace.IsQuasiNorm ℝ X C)
    (x : ℕ → X) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, x k‖ ≤ ∑ k ∈ Finset.range n, C ^ (k + 1) * ‖x k‖ := by
  have h := hX.norm_sub_le_sum (fun m ↦ ∑ k ∈ Finset.range m, x k) 0 n
  simp only [Finset.range_zero, Finset.sum_empty, zero_sub, hX.norm_neg, zero_add] at h
  refine h.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Finset.sum_range_succ, sub_add_cancel_left, hX.norm_neg]

/-- Forward direction of Maligranda's series completeness theorem (`main.tex:229-256`):
in a sequentially quasi-complete `C`-quasi-normed space, every sequence `x : ℕ → X` with
`Summable (fun n ↦ C ^ (n + 1) * ‖x n‖)` has quasi-convergent partial sums `s` satisfying
`‖s‖ ≤ ∑' n, C ^ (n + 2) * ‖x n‖`. -/
theorem exists_quasiTendsto_sum_range_of_isQuasiComplete {C : ℝ}
    (hX : NormedSpace.IsQuasiNorm ℝ X C) (hcomp : NormedSpace.IsQuasiComplete X)
    {x : ℕ → X} (hsum : Summable (fun n ↦ C ^ (n + 1) * ‖x n‖)) :
    ∃ s : X, NormedSpace.QuasiTendsto (fun n ↦ ∑ k ∈ Finset.range n, x k) s ∧
      ‖s‖ ≤ ∑' n, C ^ (n + 2) * ‖x n‖ := by
  let S : ℕ → X := fun n ↦ ∑ k ∈ Finset.range n, x k
  have hS_cauchy : NormedSpace.IsQuasiCauchy S := by
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat)
      (ε / (2 * C)) (div_pos hε (mul_pos two_pos hX.pos))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle : ∀ a b : ℕ, N ≤ a → a ≤ b → ‖S a - S b‖ < ε := by
      intro a b ha hab
      have hdiff : S b - S a = ∑ j ∈ Finset.range (b - a), x (a + j) := by
        have hb : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
        dsimp [S]
        conv_lhs => rw [hb, Finset.sum_range_add, add_sub_cancel_left]
      have hbound :
          ‖S a - S b‖ ≤ C * ∑ j ∈ Finset.range (b - a), C ^ (a + j + 1) * ‖x (a + j)‖ := by
        rw [hX.norm_sub_rev, hdiff]
        refine (norm_sum_range_le_weighted hX (fun j ↦ x (a + j)) (b - a)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpow : C ^ (j + 1) ≤ C * C ^ (a + j + 1) := by
          have : j + 1 ≤ a + j + 2 := by omega
          calc C ^ (j + 1) ≤ C ^ (a + j + 2) := pow_le_pow_right₀ hX.one_le this
            _ = C * C ^ (a + j + 1) := by rw [pow_succ']
        calc C ^ (j + 1) * ‖x (a + j)‖ ≤ (C * C ^ (a + j + 1)) * ‖x (a + j)‖ :=
              mul_le_mul_of_nonneg_right hpow (hX.norm_nonneg _)
          _ = C * (C ^ (a + j + 1) * ‖x (a + j)‖) := by ring
      have htail_eq : ∑ j ∈ Finset.range (b - a), C ^ (a + j + 1) * ‖x (a + j)‖ =
          (∑ k ∈ Finset.range b, C ^ (k + 1) * ‖x k‖) -
            ∑ k ∈ Finset.range a, C ^ (k + 1) * ‖x k‖ := by
        have hb : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
        conv_rhs => rw [hb, Finset.sum_range_add, add_sub_cancel_left]
      set L := ∑' k, C ^ (k + 1) * ‖x k‖
      have h1 : |∑ k ∈ Finset.range a, C ^ (k + 1) * ‖x k‖ - L| < ε / (2 * C) := by
        simpa only [Real.dist_eq, L] using hN a ha
      have h2 : |∑ k ∈ Finset.range b, C ^ (k + 1) * ‖x k‖ - L| < ε / (2 * C) := by
        simpa only [Real.dist_eq, L] using hN b (ha.trans hab)
      have hlt_tail : ∑ j ∈ Finset.range (b - a), C ^ (a + j + 1) * ‖x (a + j)‖ < ε / C := by
        rw [htail_eq]
        have h1' := abs_lt.mp h1
        have h2' := abs_lt.mp h2
        have hhalf : ε / (2 * C) + ε / (2 * C) = ε / C := by field_simp [hX.pos.ne']; ring
        linarith [h1'.1, h2'.2]
      calc ‖S a - S b‖ ≤ C * ∑ j ∈ Finset.range (b - a), C ^ (a + j + 1) * ‖x (a + j)‖ := hbound
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hlt_tail hX.pos
        _ = ε := mul_div_cancel₀ ε hX.pos.ne'
    rcases le_total m n with hmn | hnm
    · exact hle m n hm hmn
    · rw [hX.norm_sub_rev]; exact hle n m hn hnm
  obtain ⟨s, hs⟩ := hcomp S hS_cauchy
  refine ⟨s, hs, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (hX.quasiTendsto_iff_forall_lt.mp hs) (ε / C) (div_pos hε hX.pos)
  have hSn : ‖S N‖ ≤ ∑' n, C ^ (n + 1) * ‖x n‖ :=
    (norm_sum_range_le_weighted hX x N).trans
      (hsum.sum_le_tsum (Finset.range N) fun k _ ↦
        mul_nonneg (pow_nonneg hX.pos.le _) (hX.norm_nonneg _))
  have htsum_mul : C * ∑' n, C ^ (n + 1) * ‖x n‖ = ∑' n, C ^ (n + 2) * ‖x n‖ := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ']; ring
  calc ‖s‖ = ‖s - 0‖ := by rw [sub_zero]
    _ ≤ C * (‖s - S N‖ + ‖S N - 0‖) := hX.norm_sub_le_sub_add_sub s (S N) 0
    _ = C * ‖S N - s‖ + C * ‖S N‖ := by rw [hX.norm_sub_rev s (S N), sub_zero]; ring
    _ ≤ C * (ε / C) + C * ∑' n, C ^ (n + 1) * ‖x n‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hN N le_rfl).le hX.pos.le)
          (mul_le_mul_of_nonneg_left hSn hX.pos.le)
    _ = (∑' n, C ^ (n + 2) * ‖x n‖) + ε := by
        rw [mul_div_cancel₀ ε hX.pos.ne', htsum_mul, add_comm]

private def chooseSubseq (N₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => N₀ 0
  | n + 1 => max (chooseSubseq N₀ n + 1) (N₀ (n + 1))

private lemma chooseSubseq_strictMono (N₀ : ℕ → ℕ) : StrictMono (chooseSubseq N₀) :=
  strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (chooseSubseq N₀ n)) (le_max_left _ _)

private lemma le_chooseSubseq (N₀ : ℕ → ℕ) : ∀ n : ℕ, N₀ n ≤ chooseSubseq N₀ n
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

/-- Reverse direction of Maligranda's series completeness theorem (`main.tex:258`):
if every sequence `x : ℕ → X` with `Summable (fun n ↦ C ^ (n + 1) * ‖x n‖)` has quasi-convergent
partial sums, then `X` is sequentially quasi-complete. -/
theorem isQuasiComplete_of_summable_series {C : ℝ} (hX : NormedSpace.IsQuasiNorm ℝ X C)
    (hseries : ∀ x : ℕ → X, Summable (fun n ↦ C ^ (n + 1) * ‖x n‖) →
      ∃ s : X, NormedSpace.QuasiTendsto (fun n ↦ ∑ k ∈ Finset.range n, x k) s) :
    NormedSpace.IsQuasiComplete X := by
  intro u hu
  have h2C_pos : 0 < 2 * C := mul_pos two_pos hX.pos
  have hex : ∀ n : ℕ, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, ‖u p - u q‖ < (1 / (2 * C)) ^ (n + 1) :=
    fun n ↦ hu ((1 / (2 * C)) ^ (n + 1)) (pow_pos (div_pos one_pos h2C_pos) _)
  choose N₀ hN₀ using hex
  let idx := chooseSubseq N₀
  have hidx_mono : StrictMono idx := chooseSubseq_strictMono N₀
  have hidx_ge : ∀ n : ℕ, N₀ n ≤ idx n := le_chooseSubseq N₀
  let x : ℕ → X
    | 0 => u (idx 0)
    | n + 1 => u (idx (n + 1)) - u (idx n)
  have hx_sum : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), x k = u (idx n) := by
    intro n; induction n with
    | zero => simp [x]
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp [x]
  have hx_bound : ∀ n : ℕ, C ^ (n + 2) * ‖x (n + 1)‖ ≤ C * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have hstep : ‖x (n + 1)‖ ≤ (1 / (2 * C)) ^ (n + 1) := by
      have hp : N₀ n ≤ idx (n + 1) := (hidx_ge n).trans (hidx_mono.monotone (Nat.le_succ n))
      exact (hN₀ n (idx (n + 1)) hp (idx n) (hidx_ge n)).le
    calc C ^ (n + 2) * ‖x (n + 1)‖
        ≤ C ^ (n + 2) * (1 / (2 * C)) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg hX.pos.le _)
      _ = C * (C * (1 / (2 * C))) ^ (n + 1) := by rw [pow_succ', mul_pow]; ring
      _ = C * (1 / 2 : ℝ) ^ (n + 1) := by
          have : C * (1 / (2 * C)) = 1 / 2 := by field_simp [hX.pos.ne']
          rw [this]
  have hsum_x : Summable (fun n ↦ C ^ (n + 1) * ‖x n‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (pow_nonneg hX.pos.le _) (hX.norm_nonneg _))
      (fun n ↦ hx_bound n) ?_
    exact ((summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))).mul_left C
  obtain ⟨s, hs⟩ := hseries x hsum_x
  refine ⟨s, ?_⟩
  rw [hX.quasiTendsto_iff_forall_lt]
  intro ε hε
  have hδ : 0 < ε / (2 * C) := div_pos hε h2C_pos
  obtain ⟨M₁, hM₁⟩ := (hX.quasiTendsto_iff_forall_lt.mp hs) (ε / (2 * C)) hδ
  obtain ⟨M₂, hM₂⟩ := hu (ε / (2 * C)) hδ
  let K := max M₁ M₂
  refine ⟨idx K, fun m hm ↦ ?_⟩
  have h1 : ‖u (idx K) - s‖ < ε / (2 * C) := by
    have := hM₁ (K + 1) (Nat.le_succ_of_le (le_max_left M₁ M₂))
    rwa [hx_sum K] at this
  have h2 : ‖u m - u (idx K)‖ < ε / (2 * C) :=
    hM₂ m ((le_max_right M₁ M₂).trans (hidx_mono.id_le K) |>.trans hm)
      (idx K) ((le_max_right M₁ M₂).trans (hidx_mono.id_le K))
  calc ‖u m - s‖ ≤ C * (‖u m - u (idx K)‖ + ‖u (idx K) - s‖) :=
        hX.norm_sub_le_sub_add_sub _ _ _
    _ < C * (ε / (2 * C) + ε / (2 * C)) := mul_lt_mul_of_pos_left (add_lt_add h2 h1) hX.pos
    _ = ε := by field_simp [hX.pos.ne']; ring

/-- **Maligranda's Series Completeness Characterization** (`main.tex:209-259`, repaired with the
exponential weight `C ^ (n + 1)` from the proof at `main.tex:229`): a `C`-quasi-normed space is
sequentially quasi-complete if and only if every sequence `x : ℕ → X` with
`Summable (fun n ↦ C ^ (n + 1) * ‖x n‖)` has quasi-convergent partial sums `s` satisfying
`‖s‖ ≤ ∑' n, C ^ (n + 2) * ‖x n‖`. -/
theorem isQuasiComplete_iff_summable_series {C : ℝ} (hX : NormedSpace.IsQuasiNorm ℝ X C) :
    NormedSpace.IsQuasiComplete X ↔
      ∀ x : ℕ → X, Summable (fun n ↦ C ^ (n + 1) * ‖x n‖) →
        ∃ s : X, NormedSpace.QuasiTendsto (fun n ↦ ∑ k ∈ Finset.range n, x k) s ∧
          ‖s‖ ≤ ∑' n, C ^ (n + 2) * ‖x n‖ :=
  ⟨fun hcomp _ hsum ↦ exists_quasiTendsto_sum_range_of_isQuasiComplete hX hcomp hsum,
   fun h ↦ isQuasiComplete_of_summable_series hX fun x hx ↦
     let ⟨s, hs, _⟩ := h x hx; ⟨s, hs⟩⟩

end SeriesCompleteness

/-! ### Tychonoff's Sequence Space $\ell_{1/2}$ (Section 2, Equation (2), `main.tex:164-175`) -/

lemma sqrt_abs_add_le (a b : ℝ) : Real.sqrt |a + b| ≤ Real.sqrt |a| + Real.sqrt |b| := by
  refine (Real.sqrt_le_sqrt (abs_add_le a b)).trans ?_
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt (abs_nonneg a), Real.sq_sqrt (abs_nonneg b),
    mul_nonneg (Real.sqrt_nonneg |a|) (Real.sqrt_nonneg |b|)]

/-- Tychonoff's quasi-Banach sequence space $\ell_{1/2}$ (Section 2, Equation (2),
`main.tex:164-175`), consisting of real sequences `x : ℕ → ℝ` with
`Summable (fun n ↦ √|x n|)` equipped with the `2`-quasi-norm `‖x‖ = (∑' n, √|x n|)²`. -/
@[ext]
structure EllHalfSeq where
  /-- Underlying real sequence. -/
  toFun : ℕ → ℝ
  /-- Summability of square-root moduli `∑' n, √|x n|`. -/
  summable_sqrt : Summable (fun n ↦ Real.sqrt |toFun n|)

namespace EllHalfSeq

instance : CoeFun EllHalfSeq (fun _ ↦ ℕ → ℝ) := ⟨toFun⟩

instance : Zero EllHalfSeq where
  zero := ⟨0, by simp [summable_zero]⟩

instance : Add EllHalfSeq where
  add x y := ⟨x.toFun + y.toFun, Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _)
    (fun n ↦ sqrt_abs_add_le (x.toFun n) (y.toFun n)) (x.summable_sqrt.add y.summable_sqrt)⟩

instance : Neg EllHalfSeq where
  neg x := ⟨-x.toFun, by simpa using x.summable_sqrt⟩

instance : Sub EllHalfSeq where
  sub x y := ⟨fun n ↦ x.toFun n - y.toFun n,
    Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _)
      (fun n ↦ by
        rw [sub_eq_add_neg]
        simpa only [abs_neg] using sqrt_abs_add_le (x.toFun n) (-y.toFun n))
      (x.summable_sqrt.add y.summable_sqrt)⟩

instance : SMul ℝ EllHalfSeq where
  smul c x := ⟨fun n ↦ c * x.toFun n, by
    have heq : (fun n ↦ Real.sqrt |c * x.toFun n|) =
        fun n ↦ Real.sqrt |c| * Real.sqrt |x.toFun n| :=
      funext fun n ↦ by simp only [abs_mul, Real.sqrt_mul (abs_nonneg c)]
    rw [heq]
    exact x.summable_sqrt.mul_left _⟩

noncomputable instance : AddCommGroup EllHalfSeq where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext n; exact add_assoc _ _ _
  zero_add _ := by ext n; exact zero_add _
  add_zero _ := by ext n; exact add_zero _
  add_comm _ _ := by ext n; exact add_comm _ _
  neg_add_cancel _ := by ext n; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext n; exact sub_eq_add_neg _ _

instance : Module ℝ EllHalfSeq where
  one_smul _ := by ext n; exact one_mul _
  mul_smul _ _ _ := by ext n; exact mul_assoc _ _ _
  smul_zero _ := by ext n; exact mul_zero _
  smul_add _ _ _ := by ext n; exact mul_add _ _ _
  add_smul _ _ _ := by ext n; exact add_mul _ _ _
  zero_smul _ := by ext n; exact zero_mul _

@[simp, grind =] theorem zero_apply (n : ℕ) : (0 : EllHalfSeq).toFun n = 0 := rfl
@[simp, grind =] theorem add_apply (x y : EllHalfSeq) (n : ℕ) :
    (x + y).toFun n = x.toFun n + y.toFun n := rfl
@[simp, grind =] theorem neg_apply (x : EllHalfSeq) (n : ℕ) : (-x).toFun n = -x.toFun n := rfl
@[simp, grind =] theorem sub_apply (x y : EllHalfSeq) (n : ℕ) :
    (x - y).toFun n = x.toFun n - y.toFun n := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]
@[simp, grind =] theorem smul_apply (c : ℝ) (x : EllHalfSeq) (n : ℕ) :
    (c • x).toFun n = c * x.toFun n := rfl

/-- Standard unit basis vector `single k` of `EllHalfSeq` supported at `k : ℕ`. -/
@[expose] noncomputable def single (k : ℕ) : EllHalfSeq where
  toFun n := if n = k then 1 else 0
  summable_sqrt := by
    refine summable_of_ne_finset_zero (s := {k}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [hn]

@[simp, grind =]
theorem single_apply (k n : ℕ) : (single k).toFun n = if n = k then 1 else 0 := rfl

/-- Tychonoff's quasi-norm `‖x‖ = (∑' n, √|x n|)²` on `EllHalfSeq`. -/
noncomputable instance : Norm EllHalfSeq where
  norm x := (∑' n, Real.sqrt |x.toFun n|) ^ 2

theorem norm_def (x : EllHalfSeq) : ‖x‖ = (∑' n, Real.sqrt |x.toFun n|) ^ 2 := rfl

theorem tsum_sqrt_nonneg (x : EllHalfSeq) : 0 ≤ ∑' n, Real.sqrt |x.toFun n| :=
  tsum_nonneg fun _ ↦ Real.sqrt_nonneg _

@[simp, grind =]
theorem norm_single (k : ℕ) : ‖single k‖ = 1 := by
  rw [norm_def]
  have hsum : ∑' n, Real.sqrt |(single k).toFun n| = 1 := by
    rw [tsum_eq_single k]
    · simp
    · intro n hn; simp [hn]
  rw [hsum, one_pow]

/-- Coordinatewise bound `|x n| ≤ ‖x‖`. -/
theorem abs_apply_le_norm (x : EllHalfSeq) (n : ℕ) : |x.toFun n| ≤ ‖x‖ := by
  have h1 : Real.sqrt |x.toFun n| ≤ ∑' k, Real.sqrt |x.toFun k| :=
    x.summable_sqrt.le_tsum n fun _ _ ↦ Real.sqrt_nonneg _
  calc |x.toFun n| = (Real.sqrt |x.toFun n|) ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
    _ ≤ (∑' k, Real.sqrt |x.toFun k|) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    _ = ‖x‖ := (norm_def x).symm

end EllHalfSeq

/-- Tychonoff's space `EllHalfSeq` ($\ell_{1/2}$) is a `2`-quasi-normed real vector space
(Section 2, Equation (2), `main.tex:164-175`). -/
theorem isQuasiNorm_ellHalfSeq : NormedSpace.IsQuasiNorm ℝ EllHalfSeq 2 := by
  refine ⟨by norm_num, fun x ↦ sq_nonneg _, fun x ↦ ?_, fun c x ↦ ?_, fun x y ↦ ?_⟩
  · rw [EllHalfSeq.norm_def, sq_eq_zero_iff]
    refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
    ext n
    have h0 : Real.sqrt |x.toFun n| = 0 :=
      le_antisymm ((x.summable_sqrt.le_tsum n fun _ _ ↦ Real.sqrt_nonneg _).trans_eq h)
        (Real.sqrt_nonneg _)
    exact abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg _)).mp h0)
  · rw [EllHalfSeq.norm_def, EllHalfSeq.norm_def, Real.norm_eq_abs]
    have hsum : ∑' n, Real.sqrt |(c • x).toFun n| =
        Real.sqrt |c| * ∑' n, Real.sqrt |x.toFun n| := by
      have heq : (fun n ↦ Real.sqrt |(c • x).toFun n|) =
          fun n ↦ Real.sqrt |c| * Real.sqrt |x.toFun n| :=
        funext fun n ↦ by
          simp only [EllHalfSeq.smul_apply, abs_mul, Real.sqrt_mul (abs_nonneg c)]
      rw [heq, tsum_mul_left]
    rw [hsum, mul_pow, Real.sq_sqrt (abs_nonneg c)]
  · rw [EllHalfSeq.norm_def, EllHalfSeq.norm_def, EllHalfSeq.norm_def]
    have hsum : ∑' n, Real.sqrt |(x + y).toFun n| ≤
        (∑' n, Real.sqrt |x.toFun n|) + ∑' n, Real.sqrt |y.toFun n| := by
      rw [← x.summable_sqrt.tsum_add y.summable_sqrt]
      exact (x + y).summable_sqrt.tsum_le_tsum
        (fun n ↦ sqrt_abs_add_le (x.toFun n) (y.toFun n)) (x.summable_sqrt.add y.summable_sqrt)
    set S := ∑' n, Real.sqrt |x.toFun n|
    set T := ∑' n, Real.sqrt |y.toFun n|
    have hsq : (∑' n, Real.sqrt |(x + y).toFun n|) ^ 2 ≤ (S + T) ^ 2 :=
      pow_le_pow_left₀ (EllHalfSeq.tsum_sqrt_nonneg _) hsum 2
    nlinarith [sq_nonneg (S - T)]

private lemma tendsto_finset_sum_real {α : Type*} (s : Finset α) {f : α → ℕ → ℝ} {g : α → ℝ}
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (𝓝 (g a))) :
    Filter.Tendsto (fun n ↦ ∑ a ∈ s, f a n) Filter.atTop (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Tychonoff's space `EllHalfSeq` ($\ell_{1/2}$) is sequentially quasi-complete
(`IsQuasiComplete`), hence a `2`-quasi-Banach space (Section 2, Equation (2),
`main.tex:164-175`). -/
theorem isQuasiComplete_ellHalfSeq : NormedSpace.IsQuasiComplete EllHalfSeq := by
  intro u hu
  have hcoord_cauchy : ∀ k : ℕ, CauchySeq (fun m ↦ (u m).toFun k) := fun k ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq, ← EllHalfSeq.sub_apply]
    exact (EllHalfSeq.abs_apply_le_norm (u m - u n) k).trans_lt (hN m hm n hn)
  choose a ha using fun k ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy k)
  obtain ⟨N₀, hN₀⟩ := hu 1 zero_lt_one
  set M : ℝ := Real.sqrt (2 * (1 + ‖u N₀‖))
  have hu_tsum_le : ∀ m ≥ N₀, ∑' k, Real.sqrt |(u m).toFun k| ≤ M := fun m hm ↦ by
    have hnorm : ‖u m‖ ≤ 2 * (1 + ‖u N₀‖) := by
      calc ‖u m‖ = ‖(u m - u N₀) + u N₀‖ := by rw [sub_add_cancel]
        _ ≤ 2 * (‖u m - u N₀‖ + ‖u N₀‖) := isQuasiNorm_ellHalfSeq.norm_add_le _ _
        _ ≤ 2 * (1 + ‖u N₀‖) := by linarith [(hN₀ m hm N₀ le_rfl).le]
    calc ∑' k, Real.sqrt |(u m).toFun k|
        = Real.sqrt ((∑' k, Real.sqrt |(u m).toFun k|) ^ 2) :=
          (Real.sqrt_sq (EllHalfSeq.tsum_sqrt_nonneg _)).symm
      _ = Real.sqrt ‖u m‖ := by rw [EllHalfSeq.norm_def]
      _ ≤ M := Real.sqrt_le_sqrt hnorm
  have ha_summable : Summable (fun k ↦ Real.sqrt |a k|) := by
    refine summable_of_sum_le (c := M) (fun _ ↦ Real.sqrt_nonneg _) fun s ↦ ?_
    have htend : Filter.Tendsto (fun m ↦ ∑ k ∈ s, Real.sqrt |(u m).toFun k|) Filter.atTop
        (𝓝 (∑ k ∈ s, Real.sqrt |a k|)) :=
      tendsto_finset_sum_real s fun k _ ↦ (ha k).abs.sqrt
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N₀, fun m hm ↦ ?_⟩)
    exact ((u m).summable_sqrt.sum_le_tsum s fun _ _ ↦ Real.sqrt_nonneg _).trans (hu_tsum_le m hm)
  let lim : EllHalfSeq := ⟨a, ha_summable⟩
  refine ⟨lim, ?_⟩
  rw [isQuasiNorm_ellHalfSeq.quasiTendsto_iff_forall_lt]
  intro ε hε
  set η : ℝ := Real.sqrt (ε / 2)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (half_pos hε)
  obtain ⟨N, hN⟩ := hu (η ^ 2) (sq_pos_of_pos hη_pos)
  refine ⟨N, fun m hm ↦ ?_⟩
  have htsum_le : ∑' k, Real.sqrt |(u m - lim).toFun k| ≤ η := by
    refine (u m - lim).summable_sqrt.tsum_le_of_sum_le fun s ↦ ?_
    have htend : Filter.Tendsto (fun n ↦ ∑ k ∈ s, Real.sqrt |(u m - u n).toFun k|) Filter.atTop
        (𝓝 (∑ k ∈ s, Real.sqrt |(u m - lim).toFun k|)) := by
      simpa only [EllHalfSeq.sub_apply] using
        tendsto_finset_sum_real s fun k _ ↦ (tendsto_const_nhds.sub (ha k)).abs.sqrt
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hle_tsum := (u m - u n).summable_sqrt.sum_le_tsum s fun _ _ ↦ Real.sqrt_nonneg _
    have hnorm_lt : ‖u m - u n‖ < η ^ 2 := hN m hm n hn
    have htsum_lt : ∑' k, Real.sqrt |(u m - u n).toFun k| ≤ η := by
      calc ∑' k, Real.sqrt |(u m - u n).toFun k|
          = Real.sqrt ‖u m - u n‖ := by
            rw [EllHalfSeq.norm_def, Real.sqrt_sq (EllHalfSeq.tsum_sqrt_nonneg _)]
        _ ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt hnorm_lt.le
        _ = η := Real.sqrt_sq hη_pos.le
    exact hle_tsum.trans htsum_lt
  calc ‖u m - lim‖ = (∑' k, Real.sqrt |(u m - lim).toFun k|) ^ 2 := EllHalfSeq.norm_def _
    _ ≤ η ^ 2 := pow_le_pow_left₀ (EllHalfSeq.tsum_sqrt_nonneg _) htsum_le 2
    _ = ε / 2 := Real.sq_sqrt (half_pos hε).le
    _ < ε := half_lt_self hε

end Papers.arxiv_2404_05754
