module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Taha Sant'Ana, Hui Liu, "Two-spinon
   effects on the thermal Tonks-Girardeau gas", arXiv:2410.20929 (v4),
   https://arxiv.org/abs/2410.20929, DOI: https://doi.org/10.1088/1402-4896/ae24c1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20929.BetheThermal
public import Papers.arxiv_2410_20929.XiRegularization
public import Papers.arxiv_2410_20929.FredholmDeterminant
public import PaperLib.Probability.RandomMatrixUniversality.FredholmDet
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thermodynamic Limit, Discrete Correlator Sums, and Nyström Fredholm Convergence

Formalization of Appendix A (`main.tex:708–797`) of Sant'Ana and Liu (`arXiv:2410.20929v4`):
finite-size discrete sums `tgDiscreteUpsilon` and `tgDiscreteXi` (`main.tex:716`) and
odd-symmetry vanishing; literal `main.tex:710–713` determinant correlator
`tgCorrelatorMatrixPaper` and `tgCorrelatorSumPaper` with the $\det(M(0))$ prefactor; uniform
midpoint Riemann sum limits to `tgUpsilon` and `tgXi` (`main.tex:783`); complex step-kernel
Fredholm determinant evaluation and dominated convergence; and Nyström convergence of
`det(1 + K_n)`, `det(1 + V_n(ξ))`, and `tgNystromCorrelator` to `tgFredholmCorrelatorV`
(`main.tex:771–794`). Standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20929

open Filter MeasureTheory Set
open scoped BigOperators Matrix Nat Topology

/-! ### 1. Finite-Size Discrete Sums (`main.tex:716`) -/

/-- Finite-size discrete sum $\Upsilon_L(x, t) = \frac{2\pi}{L}\sum_{\mu \in M}
e^{i(t\mu^2 - x\mu)}$ from `main.tex:716`. -/
def tgDiscreteUpsilon (L : ℝ) (M : Finset ℝ) (x t : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) / (L : ℂ)) *
    ∑ μ ∈ M, Complex.exp (Complex.I * ((t * μ ^ 2 - x * μ : ℝ) : ℂ))

/-- Unapplied defining equation for `tgDiscreteUpsilon`. -/
theorem tgDiscreteUpsilon_def :
    tgDiscreteUpsilon = fun (L : ℝ) (M : Finset ℝ) (x t : ℝ) ↦ ((2 * Real.pi : ℂ) / (L : ℂ)) *
      ∑ μ ∈ M, Complex.exp (Complex.I * ((t * μ ^ 2 - x * μ : ℝ) : ℂ)) := by
  funext L M x t; simp [tgDiscreteUpsilon]

/-- Evaluation of `tgDiscreteUpsilon`. -/
@[simp] theorem tgDiscreteUpsilon_apply (L : ℝ) (M : Finset ℝ) (x t : ℝ) :
    tgDiscreteUpsilon L M x t = ((2 * Real.pi : ℂ) / (L : ℂ)) *
      ∑ μ ∈ M, Complex.exp (Complex.I * ((t * μ ^ 2 - x * μ : ℝ) : ℂ)) := by
  simp [tgDiscreteUpsilon]

/-- Finite-size discrete sum $\Xi_L(x, t, q) = \frac{2\pi}{L}\sum_{\mu \in M}
\frac{e^{i(t\mu^2 - x\mu)}}{\mu - q}$ from `main.tex:716`. -/
def tgDiscreteXi (L : ℝ) (M : Finset ℝ) (x t q : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) / (L : ℂ)) *
    ∑ μ ∈ M, Complex.exp (Complex.I * ((t * μ ^ 2 - x * μ : ℝ) : ℂ)) / ((μ : ℂ) - (q : ℂ))

/-- Unapplied defining equation for `tgDiscreteXi`. -/
theorem tgDiscreteXi_def :
    tgDiscreteXi = fun (L : ℝ) (M : Finset ℝ) (x t q : ℝ) ↦ ((2 * Real.pi : ℂ) / (L : ℂ)) *
      ∑ μ ∈ M, Complex.exp (Complex.I * ((t * μ ^ 2 - x * μ : ℝ) : ℂ)) / ((μ : ℂ) - (q : ℂ)) := by
  funext L M x t q; simp [tgDiscreteXi]

/-- Evaluation of `tgDiscreteXi`. -/
@[simp] theorem tgDiscreteXi_apply (L : ℝ) (M : Finset ℝ) (x t q : ℝ) :
    tgDiscreteXi L M x t q = ((2 * Real.pi : ℂ) / (L : ℂ)) *
      ∑ μ ∈ M, Complex.exp (Complex.I * ((t * μ ^ 2 - x * μ : ℝ) : ℂ)) / ((μ : ℂ) - (q : ℂ)) := by
  simp [tgDiscreteXi]

/-- Odd-symmetry vanishing $\Xi_L(0, t, 0) = 0$ for any reflection-symmetric set `M` with
`0 ∉ M` and nonzero `L`. -/
theorem tgDiscreteXi_zero_of_neg_mem {L : ℝ} (hL : L ≠ 0) {M : Finset ℝ} (h0 : (0 : ℝ) ∉ M)
    (hM : ∀ μ ∈ M, -μ ∈ M) (t : ℝ) : tgDiscreteXi L M 0 t 0 = 0 := by
  have _ := hL
  rw [tgDiscreteXi_apply]
  suffices hsum : (∑ μ ∈ M, Complex.exp (Complex.I * ((t * μ ^ 2 - 0 * μ : ℝ) : ℂ)) /
      ((μ : ℂ) - ((0 : ℝ) : ℂ))) = 0 by rw [hsum, mul_zero]
  refine Finset.sum_involution (fun μ _ ↦ -μ) ?_ ?_ (fun μ hμ ↦ hM μ hμ) (fun μ _ ↦ neg_neg μ)
  · intro μ hμ
    have hμ0 : μ ≠ 0 := fun h ↦ h0 (h ▸ hμ)
    simp only [zero_mul, sub_zero, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_pow, neg_sq]
    rw [div_neg, add_neg_cancel]
  · intro μ hμ _ heq
    have hμ0 : μ = 0 := by linarith
    exact (h0 (hμ0 ▸ hμ)).elim

/-! ### 2. Literal `main.tex:710–713` Finite-Size Correlator Matrix and Sum -/

/-- Literal finite-size matrix in `main.tex:710–713` of `arXiv:2410.20929v4` with parameter
`ξ`. -/
def tgCorrelatorMatrixPaper (L : ℝ) (M : Finset ℝ) (x t : ℝ) {N : ℕ} (lam : Fin N → ℝ)
    (ξ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j l ↦
    (if j = l then
      (2 * tgDiscreteXi L M x t (lam l) / ((Real.pi : ℂ) * (L : ℂ))) *
        Complex.exp (Complex.I * ((t * (lam l) ^ 2 - x * (lam l) : ℝ) : ℂ))
    else
      Complex.exp (Complex.I * ((-t * (lam l) ^ 2 + x * (lam l) : ℝ) : ℂ)) *
        (2 / ((Real.pi : ℂ) * (L : ℂ) * ((lam j : ℂ) - (lam l : ℂ)))) *
        (tgDiscreteXi L M x t (lam j) - tgDiscreteXi L M x t (lam l))) -
      (ξ / ((L : ℂ) * (Real.pi : ℂ) ^ 2)) *
        tgDiscreteXi L M x t (lam j) * tgDiscreteXi L M x t (lam l)

/-- Unapplied defining equation for `tgCorrelatorMatrixPaper`. -/
theorem tgCorrelatorMatrixPaper_def :
    @tgCorrelatorMatrixPaper =
      fun (L : ℝ) (M : Finset ℝ) (x t : ℝ) {N : ℕ} (lam : Fin N → ℝ) (ξ : ℂ) ↦
        Matrix.of fun j l ↦
          (if j = l then
            (2 * tgDiscreteXi L M x t (lam l) / ((Real.pi : ℂ) * (L : ℂ))) *
              Complex.exp (Complex.I * ((t * (lam l) ^ 2 - x * (lam l) : ℝ) : ℂ))
          else
            Complex.exp (Complex.I * ((-t * (lam l) ^ 2 + x * (lam l) : ℝ) : ℂ)) *
              (2 / ((Real.pi : ℂ) * (L : ℂ) * ((lam j : ℂ) - (lam l : ℂ)))) *
              (tgDiscreteXi L M x t (lam j) - tgDiscreteXi L M x t (lam l))) -
            (ξ / ((L : ℂ) * (Real.pi : ℂ) ^ 2)) *
              tgDiscreteXi L M x t (lam j) * tgDiscreteXi L M x t (lam l) := by
  funext L M x t N lam ξ; simp [tgCorrelatorMatrixPaper]

/-- Entrywise evaluation of `tgCorrelatorMatrixPaper`. -/
@[simp] theorem tgCorrelatorMatrixPaper_apply (L : ℝ) (M : Finset ℝ) (x t : ℝ) {N : ℕ}
    (lam : Fin N → ℝ) (ξ : ℂ) (j l : Fin N) :
    tgCorrelatorMatrixPaper L M x t lam ξ j l =
      (if j = l then
        (2 * tgDiscreteXi L M x t (lam l) / ((Real.pi : ℂ) * (L : ℂ))) *
          Complex.exp (Complex.I * ((t * (lam l) ^ 2 - x * (lam l) : ℝ) : ℂ))
      else
        Complex.exp (Complex.I * ((-t * (lam l) ^ 2 + x * (lam l) : ℝ) : ℂ)) *
          (2 / ((Real.pi : ℂ) * (L : ℂ) * ((lam j : ℂ) - (lam l : ℂ)))) *
          (tgDiscreteXi L M x t (lam j) - tgDiscreteXi L M x t (lam l))) -
        (ξ / ((L : ℂ) * (Real.pi : ℂ) ^ 2)) *
          tgDiscreteXi L M x t (lam j) * tgDiscreteXi L M x t (lam l) := by
  simp [tgCorrelatorMatrixPaper]

/-- Literal finite-size correlator formula in `main.tex:710–713` of `arXiv:2410.20929v4`
including the $\det(M(0))$ factor multiplying $\frac{1}{2\pi}\Upsilon_L$. -/
def tgCorrelatorSumPaper (L eta : ℝ) (M : Finset ℝ) (x t : ℝ) {N : ℕ} (lam : Fin N → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((eta * t : ℝ) : ℂ)) *
    ((1 / (2 * (Real.pi : ℂ))) * tgDiscreteUpsilon L M x t *
        (tgCorrelatorMatrixPaper L M x t lam 0).det +
      deriv (fun ξ : ℂ ↦ (tgCorrelatorMatrixPaper L M x t lam ξ).det) 0)

/-- Unapplied defining equation for `tgCorrelatorSumPaper`. -/
theorem tgCorrelatorSumPaper_def :
    @tgCorrelatorSumPaper =
      fun (L eta : ℝ) (M : Finset ℝ) (x t : ℝ) {N : ℕ} (lam : Fin N → ℝ) ↦
        Complex.exp (Complex.I * ((eta * t : ℝ) : ℂ)) *
          ((1 / (2 * (Real.pi : ℂ))) * tgDiscreteUpsilon L M x t *
              (tgCorrelatorMatrixPaper L M x t lam 0).det +
            deriv (fun ξ : ℂ ↦ (tgCorrelatorMatrixPaper L M x t lam ξ).det) 0) := by
  funext L eta M x t N lam; simp [tgCorrelatorSumPaper]

/-- Evaluation of `tgCorrelatorSumPaper`. -/
@[simp] theorem tgCorrelatorSumPaper_apply (L eta : ℝ) (M : Finset ℝ) (x t : ℝ) {N : ℕ}
    (lam : Fin N → ℝ) :
    tgCorrelatorSumPaper L eta M x t lam =
      Complex.exp (Complex.I * ((eta * t : ℝ) : ℂ)) *
        ((1 / (2 * (Real.pi : ℂ))) * tgDiscreteUpsilon L M x t *
            (tgCorrelatorMatrixPaper L M x t lam 0).det +
          deriv (fun ξ : ℂ ↦ (tgCorrelatorMatrixPaper L M x t lam ξ).det) 0) := by
  simp [tgCorrelatorSumPaper]

/-- Exact vanishing of the literal `main.tex:710–713` sum (with the $\det(M(0))$ prefactor) for
$N = 1$, $\lambda = ![0]$, $x = 0$, nonzero `L`, and any reflection-symmetric set `M` with
`0 ∉ M`. -/
theorem tgCorrelatorSumPaper_eq_zero_of_neg_mem {L : ℝ} (hL : L ≠ 0) (eta : ℝ) {M : Finset ℝ}
    (h0 : (0 : ℝ) ∉ M) (hM : ∀ μ ∈ M, -μ ∈ M) (t : ℝ) :
    tgCorrelatorSumPaper L eta M 0 t ![0] = 0 := by
  have hdet0 : ∀ ξ : ℂ, (tgCorrelatorMatrixPaper L M 0 t ![0] ξ).det = 0 := fun ξ ↦ by
    rw [Matrix.det_unique, tgCorrelatorMatrixPaper_apply]
    have hxi0 := tgDiscreteXi_zero_of_neg_mem hL h0 hM t
    simp only [↓reduceIte, Matrix.cons_val_fin_one, hxi0, mul_zero, zero_mul, zero_div, sub_zero]
  rw [tgCorrelatorSumPaper_apply, hdet0 0, mul_zero, zero_add,
    show (fun ξ : ℂ ↦ (tgCorrelatorMatrixPaper L M 0 t ![0] ξ).det) = fun _ ↦ 0 from
      funext hdet0,
    deriv_const', mul_zero]

/-! ### 3. Uniform Midpoint Riemann Sums and Continuum Limits for `Υ` and `Ξ` (`main.tex:783`) -/

/-- Midpoint evaluation point on the `m`-th uniform subinterval of `[a, b]` with `K`
subintervals. -/
def nystromPoint (a b : ℝ) (K : ℕ) (m : Fin K) : ℝ :=
  a + ((m : ℝ) + 1 / 2) * ((b - a) / (K : ℝ))

/-- Unapplied defining equation for `nystromPoint`. -/
theorem nystromPoint_def : nystromPoint = fun (a b : ℝ) (K : ℕ) (m : Fin K) ↦
    a + ((m : ℝ) + 1 / 2) * ((b - a) / (K : ℝ)) := by funext a b K m; simp [nystromPoint]

/-- Evaluation of `nystromPoint`. -/
@[simp] theorem nystromPoint_apply (a b : ℝ) (K : ℕ) (m : Fin K) :
    nystromPoint a b K m = a + ((m : ℝ) + 1 / 2) * ((b - a) / (K : ℝ)) := by simp [nystromPoint]

/-- Uniform midpoint grid `midpointGrid a b K` on `[a, b]` with `K` subintervals. -/
def midpointGrid (a b : ℝ) (K : ℕ) : Finset ℝ :=
  Finset.univ.image (fun m : Fin K ↦ a + ((m : ℝ) + 1 / 2) * ((b - a) / (K : ℝ)))

/-- Unapplied defining equation for `midpointGrid`. -/
theorem midpointGrid_def : midpointGrid = fun (a b : ℝ) (K : ℕ) ↦
    Finset.univ.image (fun m : Fin K ↦ a + ((m : ℝ) + 1 / 2) * ((b - a) / (K : ℝ))) := by
  funext a b K; simp [midpointGrid]

/-- Evaluation of `midpointGrid`. -/
@[simp] theorem midpointGrid_apply (a b : ℝ) (K : ℕ) : midpointGrid a b K =
    Finset.univ.image (fun m : Fin K ↦ a + ((m : ℝ) + 1 / 2) * ((b - a) / (K : ℝ))) := by
  simp [midpointGrid]

private lemma nystromPoint_injective {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K) :
    Function.Injective (nystromPoint a b K) := by
  intro m₁ m₂ hm; rw [nystromPoint_apply, nystromPoint_apply] at hm
  have hstep : 0 < (b - a) / (K : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hK)
  have h2 := mul_right_cancel₀ hstep.ne' (by linarith :
    ((m₁ : ℝ) + 1 / 2) * ((b - a) / (K : ℝ)) = ((m₂ : ℝ) + 1 / 2) * ((b - a) / (K : ℝ)))
  exact Fin.ext (by exact_mod_cast (by linarith : (m₁ : ℝ) = (m₂ : ℝ)))

private lemma nystromPoint_mem_Ioo {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K) (m : Fin K) :
    nystromPoint a b K m ∈ Set.Ioo a b := by
  have hstep : 0 < (b - a) / (K : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hK)
  have hm_lt : (m : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.isLt
  have hmul : ((m : ℝ) + 1 / 2) * ((b - a) / (K : ℝ)) < (K : ℝ) * ((b - a) / (K : ℝ)) :=
    mul_lt_mul_of_pos_right (by linarith) hstep
  have hKeq : (K : ℝ) * ((b - a) / (K : ℝ)) = b - a :=
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hK).ne'
  rw [nystromPoint_apply]
  exact ⟨by linarith [mul_pos (by positivity : 0 < (m : ℝ) + 1 / 2) hstep], by linarith⟩

private lemma sum_midpointGrid {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K) (f : ℝ → ℂ) :
    ∑ μ ∈ midpointGrid a b K, f μ = ∑ m : Fin K, f (nystromPoint a b K m) := by
  rw [midpointGrid_apply, Finset.sum_image]
  · exact Finset.sum_congr rfl fun m _ ↦ by rw [nystromPoint_apply]
  · intro m₁ _ m₂ _ h
    exact nystromPoint_injective hab hK (by simpa only [nystromPoint_apply] using h)

/-- Convergence of the uniform midpoint Riemann sum to the complex-valued `intervalIntegral`
for any function continuous on `[a, b]`. -/
theorem tendsto_midpointRiemannSum_intervalIntegral {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (fun K : ℕ ↦ ((b - a : ℝ) / (K : ℝ) : ℂ) *
        ∑ m : Fin K, f (a + ((m : ℝ) + 1 / 2) * ((b - a) / (K : ℝ))))
      atTop (𝓝 (∫ k in a..b, f k)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; have hba_pos : 0 < b - a := sub_pos.mpr hab
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / (2 * (b - a))) (by positivity)
  obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt (div_pos hδ_pos hba_pos)
  refine ⟨K₁ + 1, fun K hK ↦ ?_⟩
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le (Nat.succ_pos K₁) hK
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  set h : ℝ := (b - a) / (K : ℝ)
  have hh_pos : 0 < h := div_pos hba_pos hK_real_pos
  have hh_lt_δ : h < δ := by
    have hinv : 1 / (K : ℝ) ≤ 1 / ((K₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hK)
    exact ((lt_div_iff₀ hba_pos).mp (hinv.trans_lt hK₁)).trans_eq' (by dsimp only [h]; ring)
  let x : ℕ → ℝ := fun m ↦ a + (m : ℝ) * h
  have hx_mem : ∀ m : ℕ, m ≤ K → x m ∈ Set.Icc a b := fun m hm ↦ by
    have hmul : (m : ℝ) * h ≤ (K : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hh_pos.le
    have hKh : (K : ℝ) * h = b - a := by dsimp only [h]; exact mul_div_cancel₀ _ hK_real_pos.ne'
    exact ⟨by dsimp only [x]; linarith [mul_nonneg (Nat.cast_nonneg m) hh_pos.le],
      by dsimp only [x]; linarith⟩
  have hf_int : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, IntervalIntegrable f volume u v :=
    fun u hu v hv ↦ (hf.mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
  have hsplit : ∀ n : ℕ, n ≤ K →
      (∑ m ∈ Finset.range n, ∫ k in (x m)..(x (m + 1)), f k) = ∫ k in a..(x n), f k := by
    intro n; induction n with
    | zero => intro _; simp [x]
    | succ n ih =>
      intro hn; rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn)]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf_int a ⟨le_rfl, hab.le⟩ (x n) (hx_mem n (Nat.le_of_succ_le hn)))
        (hf_int (x n) (hx_mem n (Nat.le_of_succ_le hn)) (x (n + 1)) (hx_mem (n + 1) hn))
  have hxK : x K = b := by dsimp only [x, h]; rw [mul_div_cancel₀ _ hK_real_pos.ne']; ring
  have hfull_int :
      (∫ k in a..b, f k) = ∑ m : Fin K, ∫ k in (x (m : ℕ))..(x ((m : ℕ) + 1)), f k := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ ∫ k in (x m)..(x (m + 1)), f k) K, hsplit K le_rfl, hxK]
  have hdiff_sub : ∀ m : Fin K, x ((m : ℕ) + 1) - x (m : ℕ) = h := fun m ↦ by
    dsimp only [x]; push_cast; ring
  have hrhs_sum : ((h : ℝ) : ℂ) * ∑ m : Fin K, f (a + ((m : ℝ) + 1 / 2) * h) =
      ∑ m : Fin K, ∫ k in (x (m : ℕ))..(x ((m : ℕ) + 1)), f (a + ((m : ℝ) + 1 / 2) * h) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const, hdiff_sub m, Complex.real_smul]
  have hdiff_eq : ((h : ℝ) : ℂ) * ∑ m : Fin K, f (a + ((m : ℝ) + 1 / 2) * h) - ∫ k in a..b, f k =
      ∑ m : Fin K,
        ∫ k in (x (m : ℕ))..(x ((m : ℕ) + 1)), (f (a + ((m : ℝ) + 1 / 2) * h) - f k) := by
    rw [hrhs_sum, hfull_int, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ (intervalIntegral.integral_sub intervalIntegrable_const
      (hf_int _ (hx_mem m.1 m.isLt.le) _ (hx_mem (m.1 + 1) m.isLt))).symm
  have hterm_le : ∀ m : Fin K,
      ‖∫ k in (x (m : ℕ))..(x ((m : ℕ) + 1)), (f (a + ((m : ℝ) + 1 / 2) * h) - f k)‖ ≤
        (ε / (2 * (b - a))) * h := fun m ↦ by
    have hxm_le : x (m : ℕ) ≤ x ((m : ℕ) + 1) := by dsimp only [x]; push_cast; linarith
    have hc_sub : a + ((m : ℝ) + 1 / 2) * h ∈ Set.Icc (x (m : ℕ)) (x ((m : ℕ) + 1)) := by
      dsimp only [x]; constructor <;> [linarith; (push_cast; linarith)]
    have hc_mem := Set.Icc_subset_Icc (hx_mem m.1 m.isLt.le).1 (hx_mem (m.1 + 1) m.isLt).2 hc_sub
    have hbd : ∀ k ∈ Set.uIoc (x (m : ℕ)) (x ((m : ℕ) + 1)),
        ‖f (a + ((m : ℝ) + 1 / 2) * h) - f k‖ ≤ ε / (2 * (b - a)) := fun k hk ↦ by
      rw [Set.uIoc_of_le hxm_le] at hk
      have hk_sub : k ∈ Set.Icc (x (m : ℕ)) (x ((m : ℕ) + 1)) := ⟨hk.1.le, hk.2⟩
      have hk_mem := Set.Icc_subset_Icc (hx_mem m.1 m.isLt.le).1 (hx_mem (m.1 + 1) m.isLt).2 hk_sub
      have hdist_k : dist (a + ((m : ℝ) + 1 / 2) * h) k < δ := by
        rw [Real.dist_eq]
        exact (abs_sub_le_iff.mpr ⟨by linarith [hc_sub.2, hk_sub.1, hdiff_sub m],
          by linarith [hc_sub.1, hk_sub.2, hdiff_sub m]⟩).trans_lt hh_lt_δ
      simpa [dist_eq_norm] using (huc _ hc_mem _ hk_mem hdist_k).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [hdiff_sub m, abs_of_pos hh_pos] at hnorm
  rw [dist_eq_norm,
    show ((b - a : ℝ) / (K : ℝ) : ℂ) = ((h : ℝ) : ℂ) by dsimp only [h]; push_cast; rfl, hdiff_eq]
  refine (norm_sum_le _ _).trans_lt ?_
  calc ∑ m : Fin K,
        ‖∫ k in (x (m : ℕ))..(x ((m : ℕ) + 1)), (f (a + ((m : ℝ) + 1 / 2) * h) - f k)‖
      ≤ ∑ _m : Fin K, (ε / (2 * (b - a))) * h := Finset.sum_le_sum fun m _ ↦ hterm_le m
    _ = (K : ℝ) * ((ε / (2 * (b - a))) * ((b - a) / (K : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul, h]
    _ = ε / 2 := by field_simp [hK_real_pos.ne', hba_pos.ne']
    _ < ε := half_lt_self hε

/-- Midpoint Riemann-sum convergence of `tgDiscreteUpsilon` (`main.tex:716`) to the
finite-cutoff Fresnel integral on `[-R, R]` for any `R > 0`. -/
theorem tendsto_tgDiscreteUpsilon_intervalIntegral {R : ℝ} (hR : 0 < R) (x t : ℝ) :
    Tendsto (fun K : ℕ ↦
        tgDiscreteUpsilon (2 * Real.pi * (K : ℝ) / (2 * R)) (midpointGrid (-R) R K) x t)
      atTop (𝓝 (∫ k in (-R)..R,
        Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 - Complex.I * (x : ℂ) * (k : ℂ)))) := by
  let f : ℝ → ℂ := fun k ↦
    Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 - Complex.I * (x : ℂ) * (k : ℂ))
  refine (tendsto_midpointRiemannSum_intervalIntegral (f := f) (by linarith : -R < R)
    (by dsimp only [f]; fun_prop)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hKc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr hK).ne'
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [tgDiscreteUpsilon_apply, sum_midpointGrid (by linarith : -R < R) hK,
    show ((2 * Real.pi : ℂ) / ((2 * Real.pi * (K : ℝ) / (2 * R) : ℝ) : ℂ)) =
        ((R - (-R) : ℝ) / (K : ℝ) : ℂ) by push_cast; field_simp [hpi, hKc, hRc]; ring]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [nystromPoint_apply]; dsimp only [f]; congr 2; push_cast; ring

/-- Iterated thermodynamic limit of `tgDiscreteUpsilon` to the regularized continuum `tgUpsilon x t`
(`main.tex:716 → 783`). -/
theorem tendsto_tgDiscreteUpsilon_iterated {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    ∀ δ > 0, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      ‖tgDiscreteUpsilon (2 * Real.pi * (K : ℝ) / (2 * R)) (midpointGrid (-R) R K) x t -
          tgUpsilon x t‖ < δ := by
  intro δ hδ
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp (tendsto_intervalIntegral_upsilon ht x)
    (δ / 2) (half_pos hδ)
  refine ⟨max R₁ 1, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right R₁ 1) hR)
  have hI_dist := hR₁ R (le_trans (le_max_left R₁ 1) hR); rw [dist_eq_norm] at hI_dist
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_tgDiscreteUpsilon_intervalIntegral hR_pos x t) (δ / 2) (half_pos hδ)
  refine ⟨K₀, fun K hK ↦ ?_⟩
  have hK_dist := hK₀ K hK; rw [dist_eq_norm] at hK_dist
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hK_dist hI_dist).trans_eq (add_halves δ))

/-- Midpoint Riemann-sum convergence of `tgDiscreteXi` (`main.tex:716`) on the punctured symmetric
grid `midpointGrid (q - R) (q - ε) K ∪ midpointGrid (q + ε) (q + R) K` to the punctured Cauchy PV
integrals on `(q - R, q - ε) ∪ (q + ε, q + R)`. -/
theorem tendsto_tgDiscreteXi_cauchyPV_interval {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (x t q : ℝ) :
    Tendsto (fun K : ℕ ↦ tgDiscreteXi (2 * Real.pi * (K : ℝ) / (R - ε))
        (midpointGrid (q - R) (q - ε) K ∪ midpointGrid (q + ε) (q + R) K) x t q)
      atTop (𝓝 ((∫ k in (q - R)..(q - ε),
          Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 - Complex.I * (x : ℂ) * k) /
            ((k - q : ℝ) : ℂ)) +
        (∫ k in (q + ε)..(q + R),
          Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 - Complex.I * (x : ℂ) * k) /
            ((k - q : ℝ) : ℂ)))) := by
  let g : ℝ → ℂ := fun k ↦
    Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 - Complex.I * (x : ℂ) * k) / ((k - q : ℝ) : ℂ)
  have hg_left : ContinuousOn g (Set.Icc (q - R) (q - ε)) := ContinuousOn.div (by fun_prop)
    (by fun_prop) fun k hk ↦ Complex.ofReal_ne_zero.mpr (by linarith [hk.2])
  have hg_right : ContinuousOn g (Set.Icc (q + ε) (q + R)) := ContinuousOn.div (by fun_prop)
    (by fun_prop) fun k hk ↦ Complex.ofReal_ne_zero.mpr (by linarith [hk.1])
  refine ((tendsto_midpointRiemannSum_intervalIntegral (f := g) (by linarith) hg_left).add
    (tendsto_midpointRiemannSum_intervalIntegral (f := g) (by linarith) hg_right)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hdisj : Disjoint (midpointGrid (q - R) (q - ε) K) (midpointGrid (q + ε) (q + R) K) := by
    rw [Finset.disjoint_left]; intro μ hμ1 hμ2; rw [midpointGrid_apply] at hμ1 hμ2
    obtain ⟨m₁, _, hm₁⟩ := Finset.mem_image.mp hμ1; obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp hμ2
    have h1 := (nystromPoint_mem_Ioo (by linarith : q - R < q - ε) hK m₁).2
    have h2 := (nystromPoint_mem_Ioo (by linarith : q + ε < q + R) hK m₂).1
    rw [nystromPoint_apply] at h1 h2; linarith
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hKc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr hK).ne'
  have hRε : ((R - ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hεR).ne'
  have hcoef : ((2 * Real.pi : ℂ) / ((2 * Real.pi * (K : ℝ) / (R - ε) : ℝ) : ℂ)) =
      (((R - ε) / (K : ℝ) : ℝ) : ℂ) := by push_cast; field_simp [hpi, hKc, hRε]
  have hcoef1 : ((q - ε - (q - R) : ℝ) / (K : ℝ) : ℂ) = (((R - ε) / (K : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  have hcoef2 : ((q + R - (q + ε) : ℝ) / (K : ℝ) : ℂ) = (((R - ε) / (K : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  have hpt : ∀ μ : ℝ,
      Complex.exp (Complex.I * ((t * μ ^ 2 - x * μ : ℝ) : ℂ)) / ((μ : ℂ) - (q : ℂ)) = g μ :=
    fun μ ↦ by dsimp only [g]; congr 2 <;> [push_cast; push_cast] <;> ring
  rw [tgDiscreteXi_apply, hcoef, Finset.sum_union hdisj,
    sum_midpointGrid (by linarith : q - R < q - ε) hK,
    sum_midpointGrid (by linarith : q + ε < q + R) hK, hcoef1, hcoef2, mul_add]
  congr 1 <;> [congr 1; congr 1] <;>
    exact Finset.sum_congr rfl fun m _ ↦ by rw [nystromPoint_apply]; exact (hpt _).symm

/-- Iterated Cauchy principal value convergence of `tgDiscreteXi` (`main.tex:716`) to the
regularized continuum `tgXi x t q` (`main.tex:783`). -/
theorem tendsto_tgDiscreteXi_iterated {t : ℝ} (ht : t ≠ 0) (x q : ℝ) :
    ∀ δ > 0, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∃ ε₀ ∈ Set.Ioo 0 R, ∀ ε ∈ Set.Ioo 0 ε₀,
      ∃ K₀ : ℕ, ∀ K ≥ K₀,
        ‖tgDiscreteXi (2 * Real.pi * (K : ℝ) / (R - ε))
            (midpointGrid (q - R) (q - ε) K ∪ midpointGrid (q + ε) (q + R) K) x t q -
            tgXi x t q‖ < δ := by
  intro δ hδ
  obtain ⟨R₁, hR₁⟩ := cauchyPV_tgXi_iterated ht x q (δ / 2) (half_pos hδ)
  refine ⟨max R₁ 1, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right R₁ 1) hR)
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hR₁ R (le_trans (le_max_left R₁ 1) hR)
  refine ⟨min ε₁ (R / 2), ⟨lt_min hε₁_pos (half_pos hR_pos),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR_pos)⟩, fun ε hε_mem ↦ ?_⟩
  have hεR_lt : ε < R :=
    lt_of_lt_of_le hε_mem.2 ((min_le_right _ _).trans (half_lt_self hR_pos).le)
  have hPV := hε₁ ε ⟨hε_mem.1, lt_of_lt_of_le hε_mem.2 (min_le_left _ _)⟩
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_tgDiscreteXi_cauchyPV_interval hε_mem.1 hεR_lt x t q) (δ / 2) (half_pos hδ)
  refine ⟨K₀, fun K hK ↦ ?_⟩
  have hK_dist := hK₀ K hK; rw [dist_eq_norm] at hK_dist
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hK_dist hPV).trans_eq (add_halves δ))

/-! ### 4. Complex Step-Kernel Fredholm Determinant and Dominated Convergence -/

/-- Complex step kernel `twStepKerC E M x y = ∑ i j, M i j * (E i).indicator 1 x *
(E j).indicator 1 y` supported on measurable sets `E : Fin N → Set α`. -/
def twStepKerC {α : Type*} {N : ℕ} (E : Fin N → Set α) (M : Matrix (Fin N) (Fin N) ℂ)
    (x y : α) : ℂ :=
  ∑ i : Fin N, ∑ j : Fin N, M i j * (E i).indicator 1 x * (E j).indicator 1 y

/-- Unapplied defining equation for `twStepKerC`. -/
theorem twStepKerC_def {α : Type*} {N : ℕ} (E : Fin N → Set α) (M : Matrix (Fin N) (Fin N) ℂ) :
    twStepKerC E M = fun x y ↦
      ∑ i : Fin N, ∑ j : Fin N, M i j * (E i).indicator 1 x * (E j).indicator 1 y := by
  ext x y; simp [twStepKerC]

/-- Evaluation of `twStepKerC`. -/
@[simp] theorem twStepKerC_apply {α : Type*} {N : ℕ} (E : Fin N → Set α)
    (M : Matrix (Fin N) (Fin N) ℂ) (x y : α) : twStepKerC E M x y =
    ∑ i : Fin N, ∑ j : Fin N, M i j * (E i).indicator 1 x * (E j).indicator 1 y := by
  simp [twStepKerC]

private lemma twStepKerC_measurable {α : Type*} [MeasurableSpace α] {N : ℕ}
    {E : Fin N → Set α} (hEm : ∀ i, MeasurableSet (E i)) (M : Matrix (Fin N) (Fin N) ℂ) :
    Measurable (Function.uncurry (twStepKerC E M)) := by
  rw [show Function.uncurry (twStepKerC E M) = fun p : α × α ↦
      ∑ i : Fin N, ∑ j : Fin N, M i j * (E i).indicator 1 p.1 * (E j).indicator 1 p.2 from
    funext fun p ↦ twStepKerC_apply ..]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (((measurable_const.indicator (hEm i)).comp measurable_fst).const_mul _).mul
      ((measurable_const.indicator (hEm j)).comp measurable_snd)

private lemma twStepKerC_eval_of_mem {α : Type*} {N : ℕ} {E : Fin N → Set α}
    (hEd : Pairwise (fun i j ↦ Disjoint (E i) (E j))) (M : Matrix (Fin N) (Fin N) ℂ)
    {i j : Fin N} {x y : α} (hx : x ∈ E i) (hy : y ∈ E j) : twStepKerC E M x y = M i j := by
  rw [twStepKerC_apply, Finset.sum_eq_single i
    (fun _ _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hEd hi'.symm) hx)])
    (fun h ↦ absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single j
      (fun _ _ hj' ↦ by simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hEd hj'.symm) hy)])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp [Set.indicator_of_mem hx, Set.indicator_of_mem hy]

private lemma twStepKerC_eq_zero_of_not_mem {α : Type*} {N : ℕ} {E : Fin N → Set α}
    (M : Matrix (Fin N) (Fin N) ℂ) {x y : α} (hxy : (∀ i, x ∉ E i) ∨ (∀ j, y ∉ E j)) :
    twStepKerC E M x y = 0 := by
  rw [twStepKerC_apply]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rcases hxy with hx | hy
  · simp [Set.indicator_of_notMem (hx i)]
  · simp [Set.indicator_of_notMem (hy j)]

private lemma det_one_sub_eq_sum_minors {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    (1 - A).det = ∑ S : Finset (Fin n), (-1 : R) ^ S.card *
      (A.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)).det := by
  rw [Matrix.det_apply]
  have hexp : ∀ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (1 - A) (σ i) i = ∑ S : Finset (Fin n),
      (∏ i ∈ S, (-A (σ i) i)) * (∏ i ∈ Sᶜ, (1 : Matrix (Fin n) (Fin n) R) (σ i) i) := fun σ ↦ by
    simp_rw [show ∀ i : Fin n, (1 - A) (σ i) i = (-A (σ i) i) + (1 : Matrix _ _ R) (σ i) i
      from fun i ↦ by simp [sub_eq_add_neg, add_comm], Finset.prod_add, Finset.powerset_univ]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [Finset.compl_eq_univ_sdiff]
  simp_rw [hexp, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hfix : ∀ σ : Equiv.Perm (Fin n), (∏ i ∈ Sᶜ, (1 : Matrix (Fin n) (Fin n) R) (σ i) i) =
      if ∀ i : Fin n, i ∉ S → σ i = i then 1 else 0 := fun σ ↦ by
    split_ifs with h
    · exact Finset.prod_eq_one fun i hi ↦ by
        rw [h i (Finset.mem_compl.mp hi), Matrix.one_apply_eq]
    · push Not at h; obtain ⟨i, hiS, hne⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_compl.mpr hiS) (Matrix.one_apply_ne hne)
  simp_rw [hfix, mul_ite, mul_one, mul_zero, smul_ite, smul_zero, ← Finset.sum_filter]
  rw [Matrix.det_apply, Finset.mul_sum]
  refine (Finset.sum_bij (fun (τ : Equiv.Perm S) _ ↦ Equiv.Perm.ofSubtype τ)
    (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦
      Equiv.Perm.ofSubtype_apply_of_not_mem τ hi⟩)
    (fun _ _ _ _ h ↦ Equiv.Perm.ofSubtype_injective h)
    (fun σ hσ ↦ by
      have hfix' : ∀ i : Fin n, i ∉ S → σ i = i := (Finset.mem_filter.mp hσ).2
      have hmem : ∀ i : Fin n, σ i ∈ S ↔ i ∈ S := fun i ↦ by
        by_cases hi : i ∈ S
        · exact ⟨fun _ ↦ hi, fun _ ↦ by
            by_contra hnot; exact hnot ((σ.injective (hfix' (σ i) hnot)).symm ▸ hi)⟩
        · rw [hfix' i hi]
      refine ⟨σ.subtypePerm hmem, Finset.mem_univ _, ?_⟩; ext i
      by_cases hi : i ∈ S
      · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hi]
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi, hfix' i hi])
    (fun τ _ ↦ by
      rw [Equiv.Perm.sign_ofSubtype, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
      have hprod : ∏ i ∈ S, (-A (Equiv.Perm.ofSubtype τ i) i) =
          (-1 : R) ^ S.card * ∏ i : S, A (τ i) i := by
        rw [← Finset.prod_coe_sort S (fun i ↦ -A (Equiv.Perm.ofSubtype τ i) i)]
        have h1 : ∀ i : S, -A (Equiv.Perm.ofSubtype τ i) i = (-1 : R) * A (τ i) i :=
          fun i ↦ by rw [Equiv.Perm.ofSubtype_apply_coe]; ring
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [hprod]; simp only [Matrix.submatrix_apply]; ring)).symm

/-- Exact matrix-determinant evaluation of `ProbabilityTheory.measureFredholmDetC` for a complex
step kernel on pairwise disjoint finite-measure sets `E`. -/
theorem measureFredholmDetC_step {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {N : ℕ} {E : Fin N → Set α} (hEm : ∀ i, MeasurableSet (E i))
    (hEd : Pairwise (fun i j ↦ Disjoint (E i) (E j))) (hEf : ∀ i, μ (E i) ≠ ⊤)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    ProbabilityTheory.measureFredholmDetC μ (twStepKerC E M) =
      (1 - M * Matrix.diagonal (fun j ↦ ((μ (E j)).toReal : ℂ))).det := by
  let m : Fin N → ℂ := fun j ↦ ((μ (E j)).toReal : ℂ)
  let A : Matrix (Fin N) (Fin N) ℂ := M * Matrix.diagonal m
  have hterm : ∀ k : ℕ, ProbabilityTheory.measureFredholmTermC μ (twStepKerC E M) k =
      (k.factorial : ℂ) * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
        (A.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det := fun k ↦ by
    let P : (Fin k → Fin N) → Set (Fin k → α) := fun f ↦ Set.univ.pi (fun a ↦ E (f a))
    have hPm : ∀ f, MeasurableSet (P f) := fun f ↦ MeasurableSet.univ_pi fun a ↦ hEm (f a)
    have hPd : Pairwise (fun f g ↦ Disjoint (P f) (P g)) := fun f g hfg ↦
      Set.disjoint_left.mpr fun x hxf hxg ↦ hfg <| funext fun a ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (hEd hne) (hxf a (Set.mem_univ a)) (hxg a (Set.mem_univ a))
    have hdet_on : ∀ f : Fin k → Fin N, ∀ x ∈ P f,
        (Matrix.of fun a b : Fin k ↦ twStepKerC E M (x a) (x b)).det = (M.submatrix f f).det :=
      fun f x hx ↦ congrArg Matrix.det <| Matrix.ext fun a b ↦
        twStepKerC_eval_of_mem hEd M (hx a (Set.mem_univ a)) (hx b (Set.mem_univ b))
    have hdet_off : ∀ x : Fin k → α, x ∉ ⋃ f : Fin k → Fin N, P f →
        (Matrix.of fun a b : Fin k ↦ twStepKerC E M (x a) (x b)).det = 0 := fun x hx ↦ by
      have hex : ∃ a : Fin k, ∀ i : Fin N, x a ∉ E i := by
        by_contra hall; push Not at hall; choose f hf using hall
        exact hx (Set.mem_iUnion.mpr ⟨f, fun a _ ↦ hf a⟩)
      obtain ⟨a₀, ha₀⟩ := hex
      exact Matrix.det_eq_zero_of_row_eq_zero a₀
        fun _ ↦ twStepKerC_eq_zero_of_not_mem M (Or.inl ha₀)
    have hU_eq : ∫ x : Fin k → α,
        (Matrix.of fun a b : Fin k ↦ twStepKerC E M (x a) (x b)).det ∂Measure.pi (fun _ ↦ μ) =
        ∑ f : Fin k → Fin N, (A.submatrix f f).det := by
      have hsupp : ∫ x : Fin k → α,
          (Matrix.of fun a b : Fin k ↦ twStepKerC E M (x a) (x b)).det ∂Measure.pi (fun _ ↦ μ) =
          ∫ x in ⋃ f ∈ (Finset.univ : Finset (Fin k → Fin N)), P f,
            (Matrix.of fun a b : Fin k ↦ twStepKerC E M (x a) (x b)).det
            ∂Measure.pi (fun _ ↦ μ) := by
        rw [show (⋃ f ∈ (Finset.univ : Finset (Fin k → Fin N)), P f) =
            ⋃ f : Fin k → Fin N, P f from by ext x; simp,
          ← integral_indicator (MeasurableSet.iUnion hPm)]
        congr 1; funext x; by_cases hx : x ∈ ⋃ f : Fin k → Fin N, P f
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hdet_off x hx]
      rw [hsupp, integral_biUnion_finset Finset.univ (fun f _ ↦ hPm f) (fun f _ g _ hfg ↦ hPd hfg)
        (fun f _ ↦ by
          have hfin : Measure.pi (fun _ : Fin k ↦ μ) (P f) < ⊤ := by
            rw [Measure.pi_pi]
            exact ENNReal.prod_lt_top fun a _ ↦ lt_top_iff_ne_top.mpr (hEf (f a))
          exact (integrableOn_const (C := (M.submatrix f f).det) (hs := hfin.ne)).congr_fun
            (fun x hx ↦ (hdet_on f x hx).symm) (hPm f))]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [setIntegral_congr_fun (hPm f) (hdet_on f), setIntegral_const, Complex.real_smul,
        Measure.real, Measure.pi_pi, ENNReal.toReal_prod, Complex.ofReal_prod]
      have hdiag : A.submatrix f f = M.submatrix f f * Matrix.diagonal (fun a ↦ m (f a)) := by
        ext a b; simp [A, Matrix.mul_diagonal]
      rw [hdiag, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
    rw [ProbabilityTheory.measureFredholmTermC_def, hU_eq]
    have hnoninj : ∀ f : Fin k → Fin N, ¬Function.Injective f → (A.submatrix f f).det = 0 := by
      intro f hf; simp only [Function.Injective, not_forall] at hf; obtain ⟨a, b, hab, hne⟩ := hf
      exact Matrix.det_zero_of_row_eq hne (funext fun c ↦ by simp [Matrix.submatrix_apply, hab])
    rw [← Finset.sum_filter_of_ne (p := fun f : Fin k → Fin N ↦ Function.Injective f)
      (fun f _ hf ↦ by by_contra hni; exact hf (hnoninj f hni)),
      ← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun f : Fin k → Fin N ↦ Function.Injective f))
        (t := Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k))
        (g := fun f : Fin k → Fin N ↦ Finset.univ.image f)
        (fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ,
            Fintype.card_fin]⟩),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hScard : S.card = k := (Finset.mem_filter.mp hS).2
    let mkEquiv : ∀ (f : Fin k → Fin N), Function.Injective f → Finset.univ.image f = S →
        Fin k ≃ S := fun f hf_inj hf_img ↦ Equiv.ofBijective
      (fun a ↦ ⟨f a, hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ hf_inj (by
        simpa using congrArg Subtype.val h), by simp [hScard]⟩)
    have hconst : ∀ f ∈ (Finset.univ.filter (fun f : Fin k → Fin N ↦ Function.Injective f)).filter
        (fun f ↦ Finset.univ.image f = S), (A.submatrix f f).det =
          (A.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det := fun f hf ↦ by
      let e := mkEquiv f (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        (Finset.mem_filter.mp hf).2
      have hsub : A.submatrix f f =
          (A.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).submatrix e e :=
        Matrix.ext fun _ _ ↦ rfl
      rw [hsub, Matrix.det_submatrix_equiv_self]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; congr 1
    have hbij : ((Finset.univ.filter (fun f : Fin k → Fin N ↦ Function.Injective f)).filter
        (fun f ↦ Finset.univ.image f = S)).card = Fintype.card (Fin k ≃ S) :=
      (Finset.card_bij (fun (e : Fin k ≃ S) _ ↦ fun idx ↦ (e idx : Fin N))
        (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Subtype.val_injective.comp e.injective⟩, by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (e a).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩⟩)
        (fun _ _ _ _ h ↦ by ext idx; exact congrArg Fin.val (congrFun h idx))
        (fun f hf ↦ ⟨mkEquiv f (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩)).symm
    exact_mod_cast hbij.trans <| (Fintype.card_equiv
      (Fintype.equivOfCardEq (by simp [hScard] : Fintype.card (Fin k) = Fintype.card S))).trans
      (by simp)
  rw [ProbabilityTheory.measureFredholmDetC_def, det_one_sub_eq_sum_minors A,
    tsum_eq_sum (s := Finset.range (N + 1)) fun k hk ↦ by
      have hkN : N < k := Nat.lt_of_succ_le (Nat.not_lt.mp (by simpa [Finset.mem_range] using hk))
      rw [hterm k, Finset.filter_eq_empty_iff.mpr fun S _ ↦ by
        have hle : S.card ≤ N := by simpa using S.card_le_univ
        omega, Finset.sum_empty, mul_zero, mul_zero]]
  have hclean : ∀ k ∈ Finset.range (N + 1), (-1 : ℂ) ^ k / (k.factorial : ℂ) *
        ProbabilityTheory.measureFredholmTermC μ (twStepKerC E M) k =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k), (-1 : ℂ) ^ S.card *
        (A.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det := fun k _ ↦ by
    rw [hterm k, ← mul_assoc,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hclean,
    Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (N + 1))
      (g := fun S : Finset (Fin N) ↦ S.card)
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]

private lemma measurable_det_kernel_complex {α : Type*} [MeasurableSpace α]
    {K : α → α → ℂ} (hKm : Measurable (Function.uncurry K)) (k : ℕ) :
    Measurable (fun x : Fin k → α ↦ (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det) := by
  have hdet : (fun x : Fin k → α ↦ (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det) = fun x ↦
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin k, Function.uncurry K (x (σ i), x i) := funext fun x ↦ by
    rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [hdet]
  refine Finset.measurable_sum _ fun σ _ ↦ (Finset.measurable_prod _ fun i _ ↦
    hKm.comp ((measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i))).const_mul _

/-- Dominated convergence theorem for `ProbabilityTheory.measureFredholmDetC`. -/
theorem tendsto_measureFredholmDetC_of_dominated {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {K : ℕ → α → α → ℂ} {K₀ : α → α → ℂ} {w₁ w₂ : α → ℝ}
    (hKm : ∀ n, Measurable (Function.uncurry (K n))) (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hK : ∀ n x y, ‖K n x y‖ ≤ w₁ x * w₂ y)
    (hint : MeasureTheory.Integrable (fun x ↦ w₁ x * w₂ x) μ)
    (hlim : ∀ x y, Tendsto (fun n ↦ K n x y) atTop (𝓝 (K₀ x y))) :
    Tendsto (fun n ↦ ProbabilityTheory.measureFredholmDetC μ (K n)) atTop
      (𝓝 (ProbabilityTheory.measureFredholmDetC μ K₀)) := by
  have hterm : ∀ k : ℕ, Tendsto (fun n ↦ ProbabilityTheory.measureFredholmTermC μ (K n) k) atTop
      (𝓝 (ProbabilityTheory.measureFredholmTermC μ K₀ k)) := fun k ↦ by
    simp_rw [ProbabilityTheory.measureFredholmTermC_def]
    refine tendsto_integral_of_dominated_convergence
      (fun x : Fin k → α ↦ (k : ℝ) ^ ((k : ℝ) / 2) * ∏ i : Fin k, (w₁ (x i) * w₂ (x i)))
      (fun n ↦ (measurable_det_kernel_complex (hKm n) k).aestronglyMeasurable)
      ((Integrable.fintype_prod (f := fun _ : Fin k ↦ fun y ↦ w₁ y * w₂ y)
        (fun _ ↦ hint)).const_mul _)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        have h := ProbabilityTheory.norm_det_le_of_le_mul_complex
          (M := Matrix.of fun i j : Fin k ↦ K n (x i) (x j))
          (a := fun i ↦ w₁ (x i)) (b := fun j ↦ w₂ (x j)) (fun i ↦ hw₁ (x i)) (fun j ↦ hw₂ (x j))
          (fun i j ↦ hK n (x i) (x j))
        rwa [mul_assoc, ← Finset.prod_mul_distrib] at h)
      (Eventually.of_forall fun x ↦ ((Continuous.matrix_det continuous_id).tendsto
          (Matrix.of fun i j : Fin k ↦ K₀ (x i) (x j))).comp
          (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hlim (x i) (x j)))
  have hI0 : 0 ≤ ∫ x, w₁ x * w₂ x ∂μ := integral_nonneg fun x ↦ mul_nonneg (hw₁ x) (hw₂ x)
  simp_rw [ProbabilityTheory.measureFredholmDetC_def]
  refine tendsto_tsum_of_dominated_convergence
    (ProbabilityTheory.summable_pow_mul_rpow_div_factorial (∫ x, w₁ x * w₂ x ∂μ))
    (fun k ↦ (hterm k).const_mul _) (Eventually.of_forall fun n k ↦ ?_)
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
    abs_of_nonneg hI0]
  have hle := ProbabilityTheory.norm_measureFredholmTermC_le (hKm n) hw₁ hw₂ (hK n) hint k
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

/-! ### 5. Nyström Step-Kernel Discretization and Correlator Limit (`main.tex:771–797`) -/

/-- Half-open `m`-th Nyström partition subinterval of `[a, b)` with `K` uniform bins. -/
def nystromInterval (a b : ℝ) (K : ℕ) (m : Fin K) : Set ℝ :=
  Set.Ico (a + (m : ℝ) * ((b - a) / (K : ℝ))) (a + ((m : ℝ) + 1) * ((b - a) / (K : ℝ)))

/-- Unapplied defining equation for `nystromInterval`. -/
theorem nystromInterval_def : nystromInterval = fun (a b : ℝ) (K : ℕ) (m : Fin K) ↦
    Set.Ico (a + (m : ℝ) * ((b - a) / (K : ℝ))) (a + ((m : ℝ) + 1) * ((b - a) / (K : ℝ))) := by
  funext a b K m; simp [nystromInterval]

/-- Evaluation of `nystromInterval`. -/
@[simp] theorem nystromInterval_apply (a b : ℝ) (K : ℕ) (m : Fin K) : nystromInterval a b K m =
    Set.Ico (a + (m : ℝ) * ((b - a) / (K : ℝ))) (a + ((m : ℝ) + 1) * ((b - a) / (K : ℝ))) := by
  simp [nystromInterval]

/-- Finite Nyström matrix for `tgFredholmK` on `[-R, R]` with `K` midpoint nodes. -/
def tgNystromMatrixK (beta eta x t R : ℝ) (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j ↦ tgFredholmK beta eta x t (nystromPoint (-R) R K i) (nystromPoint (-R) R K j)

/-- Unapplied defining equation for `tgNystromMatrixK`. -/
theorem tgNystromMatrixK_def : tgNystromMatrixK = fun (beta eta x t R : ℝ) (K : ℕ) ↦ Matrix.of
    fun i j ↦ tgFredholmK beta eta x t (nystromPoint (-R) R K i) (nystromPoint (-R) R K j) := by
  funext beta eta x t R K; simp [tgNystromMatrixK]

/-- Entrywise evaluation of `tgNystromMatrixK`. -/
@[simp] theorem tgNystromMatrixK_apply (beta eta x t R : ℝ) (K : ℕ) (i j : Fin K) :
    tgNystromMatrixK beta eta x t R K i j =
      tgFredholmK beta eta x t (nystromPoint (-R) R K i) (nystromPoint (-R) R K j) := by
  simp [tgNystromMatrixK]

/-- Finite Nyström matrix for `tgFredholmW` on `[-R, R]` with `K` midpoint nodes. -/
def tgNystromMatrixW (beta eta x t R : ℝ) (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j ↦ tgFredholmW beta eta x t (nystromPoint (-R) R K i) (nystromPoint (-R) R K j)

/-- Unapplied defining equation for `tgNystromMatrixW`. -/
theorem tgNystromMatrixW_def : tgNystromMatrixW = fun (beta eta x t R : ℝ) (K : ℕ) ↦ Matrix.of
    fun i j ↦ tgFredholmW beta eta x t (nystromPoint (-R) R K i) (nystromPoint (-R) R K j) := by
  funext beta eta x t R K; simp [tgNystromMatrixW]

/-- Entrywise evaluation of `tgNystromMatrixW`. -/
@[simp] theorem tgNystromMatrixW_apply (beta eta x t R : ℝ) (K : ℕ) (i j : Fin K) :
    tgNystromMatrixW beta eta x t R K i j =
      tgFredholmW beta eta x t (nystromPoint (-R) R K i) (nystromPoint (-R) R K j) := by
  simp [tgNystromMatrixW]

/-- Finite Nyström matrix for `tgFredholmV` on `[-R, R]` with `K` midpoint nodes. -/
def tgNystromMatrixV (beta eta x t R : ℝ) (K : ℕ) (ξ : ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j ↦ tgFredholmV beta eta x t ξ (nystromPoint (-R) R K i) (nystromPoint (-R) R K j)

/-- Unapplied defining equation for `tgNystromMatrixV`. -/
theorem tgNystromMatrixV_def :
    tgNystromMatrixV = fun (beta eta x t R : ℝ) (K : ℕ) (ξ : ℂ) ↦ Matrix.of fun i j ↦
      tgFredholmV beta eta x t ξ (nystromPoint (-R) R K i) (nystromPoint (-R) R K j) := by
  funext beta eta x t R K ξ; simp [tgNystromMatrixV]

/-- Entrywise evaluation of `tgNystromMatrixV`. -/
@[simp] theorem tgNystromMatrixV_apply (beta eta x t R : ℝ) (K : ℕ) (ξ : ℂ) (i j : Fin K) :
    tgNystromMatrixV beta eta x t R K ξ i j =
      tgFredholmV beta eta x t ξ (nystromPoint (-R) R K i) (nystromPoint (-R) R K j) := by
  simp [tgNystromMatrixV]

/-- Finite-matrix Nyström determinant correlator with weight matrix `2R / K * I` and
approximation `upsilonVal` to $\Upsilon(x, t)$ (`main.tex:772, 777–778`). -/
def tgNystromCorrelator (beta eta x t R : ℝ) (K : ℕ) (upsilonVal : ℂ) : ℂ :=
  let D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun _ ↦ ((2 * R / (K : ℝ) : ℝ) : ℂ)
  Complex.exp (Complex.I * (eta : ℂ) * (t : ℂ)) *
    ((1 / (2 * (Real.pi : ℂ))) * upsilonVal * (1 + tgNystromMatrixV beta eta x t R K 0 * D).det +
      deriv (fun ξ : ℂ ↦ (1 + tgNystromMatrixV beta eta x t R K ξ * D).det) 0)

/-- Unapplied defining equation for `tgNystromCorrelator`. -/
theorem tgNystromCorrelator_def :
    tgNystromCorrelator = fun (beta eta x t R : ℝ) (K : ℕ) (upsilonVal : ℂ) ↦
      let D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun _ ↦ ((2 * R / (K : ℝ) : ℝ) : ℂ)
      Complex.exp (Complex.I * (eta : ℂ) * (t : ℂ)) * ((1 / (2 * (Real.pi : ℂ))) * upsilonVal *
          (1 + tgNystromMatrixV beta eta x t R K 0 * D).det +
        deriv (fun ξ : ℂ ↦ (1 + tgNystromMatrixV beta eta x t R K ξ * D).det) 0) := by
  funext beta eta x t R K upsilonVal; simp [tgNystromCorrelator]

/-- Evaluation of `tgNystromCorrelator`. -/
@[simp] theorem tgNystromCorrelator_apply (beta eta x t R : ℝ) (K : ℕ) (upsilonVal : ℂ) :
    tgNystromCorrelator beta eta x t R K upsilonVal =
      let D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun _ ↦ ((2 * R / (K : ℝ) : ℝ) : ℂ)
      Complex.exp (Complex.I * (eta : ℂ) * (t : ℂ)) * ((1 / (2 * (Real.pi : ℂ))) * upsilonVal *
          (1 + tgNystromMatrixV beta eta x t R K 0 * D).det +
        deriv (fun ξ : ℂ ↦ (1 + tgNystromMatrixV beta eta x t R K ξ * D).det) 0) := by
  simp [tgNystromCorrelator]

/-- Exact algebraic reduction of the finite-matrix $\xi$-derivative in `tgNystromCorrelator` via
`add_deriv_det_one_add_sub_rankOne`. -/
theorem tgNystromCorrelator_eq (beta eta x t R : ℝ) (K : ℕ) (upsilonVal : ℂ) :
    let D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun _ ↦ ((2 * R / (K : ℝ) : ℝ) : ℂ)
    tgNystromCorrelator beta eta x t R K upsilonVal =
      Complex.exp (Complex.I * (eta : ℂ) * (t : ℂ)) *
        ((1 + tgNystromMatrixK beta eta x t R K * D).det *
            ((1 / (2 * (Real.pi : ℂ))) * upsilonVal - 1) +
          (1 + tgNystromMatrixV beta eta x t R K 1 * D).det) := by
  intro D
  let Kmat : Matrix (Fin K) (Fin K) ℂ := tgNystromMatrixK beta eta x t R K * D
  let u : Fin K → ℂ := fun i ↦
    (1 / (2 * (Real.pi : ℂ) ^ 3)) * tgFredholmU beta eta x t (nystromPoint (-R) R K i)
  let v : Fin K → ℂ := fun j ↦
    tgFredholmU beta eta x t (nystromPoint (-R) R K j) * ((2 * R / (K : ℝ) : ℝ) : ℂ)
  have hV_eq : ∀ ξ : ℂ, 1 + tgNystromMatrixV beta eta x t R K ξ * D =
      1 + Kmat - ξ • Matrix.of fun i j ↦ u i * v j := fun ξ ↦ by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_diagonal, tgNystromMatrixV_apply, tgFredholmV_apply, tgFredholmW_apply, Kmat,
      tgNystromMatrixK_apply, D, u, v, Matrix.of_apply, smul_eq_mul]; ring
  have hadd := add_deriv_det_one_add_sub_rankOne Kmat u v ((1 / (2 * (Real.pi : ℂ))) * upsilonVal)
  dsimp only at hadd
  have hfun : (fun ξ : ℂ ↦ (1 + tgNystromMatrixV beta eta x t R K ξ * D).det) =
      fun ξ : ℂ ↦ (1 + Kmat - ξ • Matrix.of fun i j ↦ u i * v j).det :=
    funext fun ξ ↦ congrArg Matrix.det (hV_eq ξ)
  have hV1 : (1 + Kmat - Matrix.of fun i j ↦ u i * v j) =
      1 + tgNystromMatrixV beta eta x t R K 1 * D := by
    rw [← one_smul ℂ (Matrix.of fun i j ↦ u i * v j), ← hV_eq 1]
  rw [tgNystromCorrelator_apply]; dsimp only; rw [hfun, hV_eq 0, hadd, hV1]

private lemma pairwise_disjoint_nystromInterval {a b : ℝ} (hab : a < b) (K : ℕ) :
    Pairwise (fun i j : Fin K ↦ Disjoint (nystromInterval a b K i) (nystromInterval a b K j)) := by
  have hlt : ∀ {u v : Fin K}, u < v →
      Disjoint (nystromInterval a b K u) (nystromInterval a b K v) := fun {u v} huv ↦ by
    have hK : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 u
    have hstep : 0 < (b - a) / (K : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hK)
    rw [Set.disjoint_left]; intro q hqu hqv; rw [nystromInterval_apply] at hqu hqv
    have hmul : ((u : ℝ) + 1) * ((b - a) / (K : ℝ)) ≤ (v : ℝ) * ((b - a) / (K : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt huv) hstep.le
    linarith [hqu.2, hqv.1]
  intro i j hij; rcases lt_or_gt_of_ne hij with h | h; exacts [hlt h, (hlt h).symm]

private lemma volume_nystromInterval (a b : ℝ) (K : ℕ) (m : Fin K) :
    volume (nystromInterval a b K m) = ENNReal.ofReal ((b - a) / (K : ℝ)) := by
  rw [nystromInterval_apply, Real.volume_Ico]; congr 1; ring

private lemma abs_sub_nystromPoint_le {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    {m : Fin K} {q : ℝ} (hq : q ∈ nystromInterval a b K m) :
    |q - nystromPoint a b K m| ≤ ((b - a) / (K : ℝ)) / 2 := by
  rw [nystromInterval_apply] at hq; rw [nystromPoint_apply]
  have hstep : 0 ≤ (b - a) / (K : ℝ) := (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hK)).le
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;> linarith [hq.1, hq.2]

private lemma exists_mem_nystromInterval {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    {q : ℝ} (hq : q ∈ Set.Ico a b) : ∃ m : Fin K, q ∈ nystromInterval a b K m := by
  have hstep : 0 < (b - a) / (K : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hK)
  let r : ℝ := (q - a) / ((b - a) / (K : ℝ))
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hq.1) hstep.le
  have hrK : r < (K : ℝ) := by
    rw [div_lt_iff₀ hstep]
    have hKeq : (K : ℝ) * ((b - a) / (K : ℝ)) = b - a := mul_div_cancel₀ _ (Nat.cast_pos.mpr hK).ne'
    linarith [hq.2]
  let m : Fin K := ⟨Nat.floor r, (Nat.floor_lt hr0).mpr hrK⟩
  have hm_val : (m : ℝ) = Nat.floor r := by simp [m]
  have hm1 : (Nat.floor r : ℝ) * ((b - a) / (K : ℝ)) ≤ q - a :=
    (le_div_iff₀ hstep).mp (Nat.floor_le hr0)
  have hm2 : q - a < ((Nat.floor r : ℝ) + 1) * ((b - a) / (K : ℝ)) :=
    (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one r)
  refine ⟨m, ?_⟩; rw [nystromInterval_apply, hm_val]; exact ⟨by linarith, by linarith⟩

private lemma particleDensity_le_of_dist_le_one {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ)
    {q p : ℝ} (hqp : |q - p| ≤ 1) :
    Real.sqrt (tonksGirardeauParticleDensity beta eta p) ≤
      Real.sqrt (Real.exp (beta * eta + beta) / (2 * Real.pi)) *
        Real.exp (-(beta / 4) * q ^ 2) := by
  have h1 : (q - p) ^ 2 ≤ 1 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (q - p)]) hqp
  have hp2 : q ^ 2 / 2 - 1 ≤ p ^ 2 := by nlinarith [sq_nonneg (q - 2 * p)]
  have hexp_p : Real.exp (-beta * p ^ 2) ≤ Real.exp (beta - (beta / 2) * q ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hρ_le : tonksGirardeauParticleDensity beta eta p ≤
      (Real.exp (beta * eta + beta) / (2 * Real.pi)) * Real.exp (-(beta / 2) * q ^ 2) := by
    rw [tonksGirardeauParticleDensity_apply]
    have h2 : 1 / (2 * Real.pi * (1 + Real.exp (beta * (p ^ 2 - eta)))) ≤
        1 / (2 * Real.pi * Real.exp (beta * (p ^ 2 - eta))) := one_div_le_one_div_of_le
      (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h3 : 1 / (2 * Real.pi * Real.exp (beta * (p ^ 2 - eta))) =
        (Real.exp (beta * eta) / (2 * Real.pi)) * Real.exp (-beta * p ^ 2) := by
      rw [show beta * (p ^ 2 - eta) = beta * p ^ 2 - beta * eta by ring, Real.exp_sub,
        show -beta * p ^ 2 = -(beta * p ^ 2) by ring, Real.exp_neg]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hpi, (Real.exp_pos (beta * p ^ 2)).ne', (Real.exp_pos (beta * eta)).ne']
    refine (h2.trans_eq h3).trans ((mul_le_mul_of_nonneg_left hexp_p (by positivity)).trans_eq ?_)
    rw [show beta - (beta / 2) * q ^ 2 = beta + -(beta / 2) * q ^ 2 by ring,
      Real.exp_add, Real.exp_add]; ring
  have hsqrt_exp : Real.sqrt (Real.exp (-(beta / 2) * q ^ 2)) = Real.exp (-(beta / 4) * q ^ 2) := by
    rw [show -(beta / 2) * q ^ 2 = -(beta / 4) * q ^ 2 + -(beta / 4) * q ^ 2 by ring,
      Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
  exact (Real.sqrt_le_sqrt hρ_le).trans_eq (by rw [Real.sqrt_mul (by positivity), hsqrt_exp])

private lemma integrable_two_add_abs_sq_mul_exp {beta : ℝ} (hbeta : 0 < beta) :
    MeasureTheory.Integrable
      (fun q : ℝ ↦ (2 + |q|) ^ 2 * Real.exp (-(beta / 2) * q ^ 2)) volume := by
  have hgauss := integrable_exp_neg_mul_sq (by positivity : 0 < beta / 4)
  set C : ℝ := 2 * (4 + 4 / beta)
  have hmeas : Measurable (fun q : ℝ ↦ (2 + |q|) ^ 2 * Real.exp (-(beta / 2) * q ^ 2)) := by
    fun_prop
  refine (hgauss.const_mul C).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
  have hsq1 : (2 + |q|) ^ 2 ≤ 2 * (4 + q ^ 2) := by nlinarith [sq_nonneg (|q| - 2), sq_abs q]
  have hexp_y := Real.add_one_le_exp ((beta / 4) * q ^ 2)
  have hq2 : q ^ 2 ≤ (4 / beta) * Real.exp ((beta / 4) * q ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : (beta / 4) * q ^ 2 ≤ Real.exp ((beta / 4) * q ^ 2))
      (by positivity : 0 ≤ 4 / beta)
    rwa [show (4 / beta) * ((beta / 4) * q ^ 2) = q ^ 2 by field_simp [hbeta.ne']] at hmul
  have hone : 1 ≤ Real.exp ((beta / 4) * q ^ 2) := by
    linarith [show 0 ≤ (beta / 4) * q ^ 2 by positivity]
  have hcomb : (2 + |q|) ^ 2 ≤ C * Real.exp ((beta / 4) * q ^ 2) := by dsimp only [C]; linarith
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)

private lemma continuous_tgFredholmV (beta eta x t : ℝ) (ξ : ℂ) :
    Continuous (Function.uncurry (tgFredholmV beta eta x t ξ)) := by
  have hphase : Continuous (tgFredholmPhase x t) := by
    rw [funext fun q ↦ tgFredholmPhase_apply x t q]; fun_prop
  have hsqrt : Continuous (fun q ↦ Real.sqrt (tonksGirardeauParticleDensity beta eta q)) := by
    rw [funext fun q ↦ tonksGirardeauParticleDensity_apply beta eta q]
    exact Continuous.sqrt (continuous_const.div (continuous_const.mul (continuous_const.add
      (Real.continuous_exp.comp (continuous_const.mul ((continuous_pow 2).sub continuous_const)))))
      fun _ ↦ by positivity)
  have hU : Continuous (tgFredholmU beta eta x t) := by
    rw [funext fun q ↦ tgFredholmU_apply beta eta x t q]
    exact (hphase.mul (Complex.continuous_ofReal.comp hsqrt)).mul
      (differentiable_tgXi x t).continuous
  have hK : Continuous (Function.uncurry (tgFredholmK beta eta x t)) := by
    rw [show Function.uncurry (tgFredholmK beta eta x t) = fun p : ℝ × ℝ ↦
        (tgFredholmPhase x t p.1 *
          ((Real.sqrt (tonksGirardeauParticleDensity beta eta p.1) : ℝ) : ℂ)) *
        (tgXiDividedDiff x t p.1 p.2 / ((Real.pi : ℂ) ^ 2)) *
        (((Real.sqrt (tonksGirardeauParticleDensity beta eta p.2) : ℝ) : ℂ) *
          tgFredholmPhase x t p.2) from funext fun ⟨q₁, q₂⟩ ↦ by simp [mul_assoc]]
    exact (((hphase.comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp hsqrt).comp continuous_fst)).mul
      ((continuous_tgXiDividedDiff x t).div_const _)).mul
      (((Complex.continuous_ofReal.comp hsqrt).comp continuous_snd).mul
        (hphase.comp continuous_snd))
  have hW : Continuous (Function.uncurry (tgFredholmW beta eta x t)) := by
    rw [show Function.uncurry (tgFredholmW beta eta x t) = fun p : ℝ × ℝ ↦
        ((1 / (2 * (Real.pi : ℂ) ^ 3)) * tgFredholmU beta eta x t p.1) *
          tgFredholmU beta eta x t p.2 from funext fun ⟨q₁, q₂⟩ ↦ tgFredholmW_apply ..]
    exact (continuous_const.mul (hU.comp continuous_fst)).mul (hU.comp continuous_snd)
  rw [show Function.uncurry (tgFredholmV beta eta x t ξ) = fun p : ℝ × ℝ ↦
      tgFredholmK beta eta x t p.1 p.2 - ξ * tgFredholmW beta eta x t p.1 p.2 from
    funext fun ⟨q₁, q₂⟩ ↦ tgFredholmV_apply ..]
  exact hK.sub (continuous_const.mul hW)

private lemma norm_tgFredholmV_le (beta eta x : ℝ) {t : ℝ} (ht : t ≠ 0) (ξ : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p₁ p₂ : ℝ, ‖tgFredholmV beta eta x t ξ p₁ p₂‖ ≤
      (1 + ‖ξ‖) * (A * (1 + |p₁|) * Real.sqrt (tonksGirardeauParticleDensity beta eta p₁)) *
        (A * (1 + |p₂|) * Real.sqrt (tonksGirardeauParticleDensity beta eta p₂)) := by
  obtain ⟨M, _, hM⟩ := exists_norm_tgXi_le x ht
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_tgXiDividedDiff_le x ht
  have hpi_gt : 1 < Real.pi := by linarith [Real.two_le_pi]
  have hpi2 : 1 ≤ Real.pi ^ 2 := by nlinarith
  have hpi3 : 1 ≤ 2 * Real.pi ^ 3 := by nlinarith
  set A : ℝ := max 1 (max (Real.sqrt C) M)
  have hA_nn : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hC_A2 : C ≤ A ^ 2 := (Real.sq_sqrt hC_nn).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_trans (le_max_left _ _) (le_max_right _ _)) 2)
  have hM_A : M ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨A, hA_nn, fun p₁ p₂ ↦ ?_⟩
  have hK_le : ‖tgFredholmK beta eta x t p₁ p₂‖ ≤
      (A * (1 + |p₁|) * Real.sqrt (tonksGirardeauParticleDensity beta eta p₁)) *
        (A * (1 + |p₂|) * Real.sqrt (tonksGirardeauParticleDensity beta eta p₂)) := by
    rw [tgFredholmK_apply, norm_mul, norm_mul, norm_mul, norm_mul, norm_tgFredholmPhase,
      norm_tgFredholmPhase, one_mul, mul_one, norm_div, norm_pow, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos Real.pi_pos]
    have h12 : 0 ≤ (1 + |p₁|) * (1 + |p₂|) := by positivity
    have hdiv : ‖tgXiDividedDiff x t p₁ p₂‖ / Real.pi ^ 2 ≤ A ^ 2 * (1 + |p₁|) * (1 + |p₂|) :=
      ((div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hpi2).trans_eq (div_one _)).trans
        (((hC p₁ p₂).trans_eq (mul_assoc _ _ _)).trans
          ((mul_le_mul_of_nonneg_right hC_A2 h12).trans_eq (by ring)))
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hU_le : ∀ p : ℝ, ‖tgFredholmU beta eta x t p‖ ≤
      A * (1 + |p|) * Real.sqrt (tonksGirardeauParticleDensity beta eta p) := fun p ↦ by
    rw [tgFredholmU_apply, norm_mul, norm_mul, norm_tgFredholmPhase, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hMA : M ≤ A * (1 + |p|) :=
      hM_A.trans (le_mul_of_one_le_right hA_nn (by linarith [abs_nonneg p]))
    exact (mul_le_mul_of_nonneg_left ((hM p).trans hMA) (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hW_le : ‖tgFredholmW beta eta x t p₁ p₂‖ ≤
      (A * (1 + |p₁|) * Real.sqrt (tonksGirardeauParticleDensity beta eta p₁)) *
        (A * (1 + |p₂|) * Real.sqrt (tonksGirardeauParticleDensity beta eta p₂)) := by
    rw [tgFredholmW_apply, norm_mul, norm_mul, one_div, norm_inv, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (mul_le_mul (mul_le_mul (inv_le_one_of_one_le₀ hpi3) (hU_le p₁) (norm_nonneg _)
      zero_le_one) (hU_le p₂) (norm_nonneg _) (by positivity)).trans_eq (by rw [one_mul])
  rw [tgFredholmV_apply]; refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_left hW_le (norm_nonneg ξ)]

private lemma tendsto_measureFredholmDetC_tgFredholmV_nystrom_gen {beta : ℝ} (hbeta : 0 < beta)
    (eta x : ℝ) {t : ℝ} (ht : t ≠ 0) (ξ : ℂ) {R : ℕ → ℝ} {K : ℕ → ℕ}
    (hRK : ∀ n, K n = 0 ∨ (0 < R n ∧ R n ≤ (K n : ℝ)))
    (hK_ev : ∀ᶠ n in atTop, 0 < K n) (hR_top : Tendsto R atTop atTop)
    (hmesh : Tendsto (fun n ↦ R n / (K n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (1 + tgNystromMatrixV beta eta x t (R n) (K n) ξ *
        Matrix.diagonal fun _ : Fin (K n) ↦ ((2 * R n / (K n : ℝ) : ℝ) : ℂ)).det)
      atTop (𝓝 (ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
        (fun q₁ q₂ : ℝ ↦ -tgFredholmV beta eta x t ξ q₁ q₂))) := by
  obtain ⟨A, hA_nn, hV_bound⟩ := norm_tgFredholmV_le beta eta x ht ξ
  set B : ℝ := A * Real.sqrt (Real.exp (beta * eta + beta) / (2 * Real.pi))
  let W₀ : ℝ → ℝ := fun q ↦ B * (2 + |q|) * Real.exp (-(beta / 4) * q ^ 2)
  let w₁ : ℝ → ℝ := fun q ↦ (1 + ‖ξ‖) * W₀ q
  have hw₀_nn : ∀ q, 0 ≤ W₀ q := fun q ↦ by dsimp only [W₀, B]; positivity
  have hw₁_nn : ∀ q, 0 ≤ w₁ q := fun q ↦ mul_nonneg (by positivity) (hw₀_nn q)
  let E : ∀ n : ℕ, Fin (K n) → Set ℝ := fun n ↦ nystromInterval (-R n) (R n) (K n)
  let M_n : ∀ n : ℕ, Matrix (Fin (K n)) (Fin (K n)) ℂ :=
    fun n ↦ -tgNystromMatrixV beta eta x t (R n) (K n) ξ
  let K_seq : ℕ → ℝ → ℝ → ℂ := fun n ↦ twStepKerC (E n) (M_n n)
  have hEm : ∀ n i, MeasurableSet (E n i) := fun _ _ ↦ measurableSet_Ico
  have hEd : ∀ n, Pairwise (fun i j ↦ Disjoint (E n i) (E n j)) := fun n ↦ by
    rcases hRK n with hK0 | ⟨hRn, _⟩
    · exact fun i ↦ Fin.elim0 (hK0 ▸ i)
    · exact pairwise_disjoint_nystromInterval (by linarith : -R n < R n) (K n)
  have hEf : ∀ n i, volume (E n i) ≠ ⊤ := fun n i ↦ by
    dsimp only [E]; rw [volume_nystromInterval]; exact ENNReal.ofReal_ne_top
  have hK_bd : ∀ n q₁ q₂, ‖K_seq n q₁ q₂‖ ≤ w₁ q₁ * W₀ q₂ := fun n q₁ q₂ ↦ by
    rcases hRK n with hK0 | ⟨hRn, hRK_le⟩
    · rw [show K_seq n q₁ q₂ = 0 from twStepKerC_eq_zero_of_not_mem _
          (Or.inl fun i ↦ Fin.elim0 (hK0 ▸ i)), norm_zero]
      exact mul_nonneg (hw₁_nn q₁) (hw₀_nn q₂)
    · have hKn_pos : 0 < K n := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, Nat.cast_zero] at hRK_le; linarith
      by_cases hmem1 : ∃ i, q₁ ∈ E n i
      · by_cases hmem2 : ∃ j, q₂ ∈ E n j
        · obtain ⟨i, hi⟩ := hmem1; obtain ⟨j, hj⟩ := hmem2
          have hhalf : ((R n - (-R n)) / (K n : ℝ)) / 2 ≤ 1 := by
            rw [show (R n - (-R n)) / (K n : ℝ) / 2 = R n / (K n : ℝ) by ring]
            exact (div_le_one (Nat.cast_pos.mpr hKn_pos)).mpr hRK_le
          have hfactor : ∀ q p : ℝ, |q - p| ≤ 1 →
              A * (1 + |p|) * Real.sqrt (tonksGirardeauParticleDensity beta eta p) ≤ W₀ q := by
            intro q p hqp
            have h1p : 1 + |p| ≤ 2 + |q| := by
              linarith [abs_sub_abs_le_abs_sub p q, abs_sub_comm p q]
            dsimp only [W₀, B]
            exact (mul_le_mul (mul_le_mul_of_nonneg_left h1p hA_nn)
              (particleDensity_le_of_dist_le_one hbeta eta hqp) (Real.sqrt_nonneg _)
              (by positivity)).trans_eq (by ring)
          dsimp only [K_seq, M_n]
          rw [twStepKerC_eval_of_mem (hEd n) _ hi hj, Matrix.neg_apply, tgNystromMatrixV_apply,
            norm_neg]
          refine (hV_bound _ _).trans ((mul_assoc _ _ _).le.trans ?_)
          exact (mul_le_mul_of_nonneg_left (mul_le_mul
            (hfactor q₁ _ ((abs_sub_nystromPoint_le (by linarith) hKn_pos hi).trans hhalf))
            (hfactor q₂ _ ((abs_sub_nystromPoint_le (by linarith) hKn_pos hj).trans hhalf))
            (by positivity) (hw₀_nn q₁)) (by positivity : 0 ≤ 1 + ‖ξ‖)).trans_eq
            (by dsimp only [w₁]; ring)
        · push Not at hmem2
          rw [show K_seq n q₁ q₂ = 0 from twStepKerC_eq_zero_of_not_mem _ (Or.inr hmem2), norm_zero]
          exact mul_nonneg (hw₁_nn q₁) (hw₀_nn q₂)
      · push Not at hmem1
        rw [show K_seq n q₁ q₂ = 0 from twStepKerC_eq_zero_of_not_mem _ (Or.inl hmem1), norm_zero]
        exact mul_nonneg (hw₁_nn q₁) (hw₀_nn q₂)
  have hint : MeasureTheory.Integrable (fun q ↦ w₁ q * W₀ q) volume := by
    have heq : (fun q : ℝ ↦ w₁ q * W₀ q) = fun q ↦
        ((1 + ‖ξ‖) * B ^ 2) * ((2 + |q|) ^ 2 * Real.exp (-(beta / 2) * q ^ 2)) := by
      ext q; dsimp only [w₁, W₀]
      rw [show -(beta / 2) * q ^ 2 = -(beta / 4) * q ^ 2 + -(beta / 4) * q ^ 2 by ring,
        Real.exp_add]; ring
    rw [heq]; exact (integrable_two_add_abs_sq_mul_exp hbeta).const_mul _
  have hlim : ∀ q₁ q₂ : ℝ,
      Tendsto (fun n ↦ K_seq n q₁ q₂) atTop (𝓝 (-tgFredholmV beta eta x t ξ q₁ q₂)) := by
    intro q₁ q₂; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, huc⟩ := Metric.continuousAt_iff.mp
      ((continuous_tgFredholmV beta eta x t ξ).neg.continuousAt (x := (q₁, q₂))) ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_atTop.mp hR_top) (max (|q₁| + 1) (|q₂| + 1) + 1))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hK_ev
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hmesh δ hδ_pos
    refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
    have hMn := hN₁ n (le_trans (le_max_left _ _) hn)
    have hKn := hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have hmesh_n := hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    have hq1_lt : |q₁| < R n := by linarith [le_max_left (|q₁| + 1) (|q₂| + 1)]
    have hq2_lt : |q₂| < R n := by linarith [le_max_right (|q₁| + 1) (|q₂| + 1)]
    have hRn_pos : 0 < R n := by linarith [abs_nonneg q₁]
    rw [dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hRn_pos.le (Nat.cast_nonneg _))] at hmesh_n
    obtain ⟨i, hi⟩ := exists_mem_nystromInterval (by linarith : -R n < R n) hKn
      ⟨(abs_lt.mp hq1_lt).1.le, (abs_lt.mp hq1_lt).2⟩
    obtain ⟨j, hj⟩ := exists_mem_nystromInterval (by linarith : -R n < R n) hKn
      ⟨(abs_lt.mp hq2_lt).1.le, (abs_lt.mp hq2_lt).2⟩
    have hhalf : ((R n - (-R n)) / (K n : ℝ)) / 2 = R n / (K n : ℝ) := by ring
    have hd1 : dist (nystromPoint (-R n) (R n) (K n) i) q₁ < δ := by
      rw [Real.dist_eq, abs_sub_comm]
      linarith [abs_sub_nystromPoint_le (by linarith : -R n < R n) hKn hi]
    have hd2 : dist (nystromPoint (-R n) (R n) (K n) j) q₂ < δ := by
      rw [Real.dist_eq, abs_sub_comm]
      linarith [abs_sub_nystromPoint_le (by linarith : -R n < R n) hKn hj]
    dsimp only [K_seq, M_n]
    rw [twStepKerC_eval_of_mem (hEd n) _ hi hj, Matrix.neg_apply, tgNystromMatrixV_apply]
    exact huc (x := (nystromPoint (-R n) (R n) (K n) i, nystromPoint (-R n) (R n) (K n) j))
      (by simpa only [Prod.dist_eq] using max_lt hd1 hd2)
  refine (tendsto_measureFredholmDetC_of_dominated
    (fun n ↦ twStepKerC_measurable (hEm n) (M_n n)) hw₁_nn hw₀_nn hK_bd hint hlim).congr
    fun n ↦ ?_
  rw [measureFredholmDetC_step (hEm n) (hEd n) (hEf n) (M_n n)]
  have hm_eq : Matrix.diagonal (fun j : Fin (K n) ↦ ((volume (E n j)).toReal : ℂ)) =
      Matrix.diagonal fun _ : Fin (K n) ↦ ((2 * R n / (K n : ℝ) : ℝ) : ℂ) := by
    rcases hRK n with hK0 | ⟨hRn, _⟩
    · ext i j; exact Fin.elim0 (hK0 ▸ i)
    · congr 1; funext j; dsimp only [E]
      rw [volume_nystromInterval,
        ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr (by linarith)) (Nat.cast_nonneg _))]
      congr 1; ring
  dsimp only [M_n]; rw [hm_eq, Matrix.neg_mul, sub_neg_eq_add]

private lemma nystrom_sq_RK (n : ℕ) :
    n ^ 2 = 0 ∨ (0 < (n : ℝ) ∧ (n : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · left; simp
  · right; have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine ⟨by positivity, ?_⟩; push_cast; nlinarith

private lemma nystrom_sq_mesh : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n ^ 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
  refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; push_cast; field_simp [hn_ne]

/-- Nyström step-kernel convergence of $\det(1 + K_n)$ on `[-n, n]` with `n ^ 2` midpoint bins
(mesh `2 / n → 0`) to `measureFredholmDetC volume (-tgFredholmK beta eta x t)` (`main.tex:771–797`).
-/
theorem tendsto_measureFredholmDetC_tgFredholmK_nystrom {beta : ℝ} (hbeta : 0 < beta)
    (eta x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n : ℕ ↦ (1 + tgNystromMatrixK beta eta x t (n : ℝ) (n ^ 2) *
          Matrix.diagonal fun _ : Fin (n ^ 2) ↦
            ((2 * (n : ℝ) / ((n ^ 2 : ℕ) : ℝ) : ℝ) : ℂ)).det)
      atTop (𝓝 (ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
        (fun q₁ q₂ : ℝ ↦ -tgFredholmK beta eta x t q₁ q₂))) := by
  have hV0 := tendsto_measureFredholmDetC_tgFredholmV_nystrom_gen hbeta eta x ht (0 : ℂ)
    nystrom_sq_RK (eventually_atTop.mpr ⟨1, fun n hn ↦ by positivity⟩)
    tendsto_natCast_atTop_atTop nystrom_sq_mesh
  rw [show (fun q₁ q₂ : ℝ ↦ -tgFredholmV beta eta x t 0 q₁ q₂) =
      fun q₁ q₂ ↦ -tgFredholmK beta eta x t q₁ q₂ from by ext q₁ q₂; simp] at hV0
  exact hV0.congr fun n ↦ by congr 3; ext i j; simp

/-- Nyström step-kernel convergence of $\det(1 + V_n(\xi))$ on `[-n, n]` with `n ^ 2` midpoint
bins (mesh `2 / n → 0`) to `measureFredholmDetC volume (-tgFredholmV beta eta x t ξ)`. -/
theorem tendsto_measureFredholmDetC_tgFredholmV_nystrom {beta : ℝ} (hbeta : 0 < beta)
    (eta x : ℝ) {t : ℝ} (ht : t ≠ 0) (ξ : ℂ) :
    Tendsto (fun n : ℕ ↦ (1 + tgNystromMatrixV beta eta x t (n : ℝ) (n ^ 2) ξ *
          Matrix.diagonal fun _ : Fin (n ^ 2) ↦
            ((2 * (n : ℝ) / ((n ^ 2 : ℕ) : ℝ) : ℝ) : ℂ)).det)
      atTop (𝓝 (ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
        (fun q₁ q₂ : ℝ ↦ -tgFredholmV beta eta x t ξ q₁ q₂))) :=
  tendsto_measureFredholmDetC_tgFredholmV_nystrom_gen hbeta eta x ht ξ
    nystrom_sq_RK (eventually_atTop.mpr ⟨1, fun n hn ↦ by positivity⟩)
    tendsto_natCast_atTop_atTop nystrom_sq_mesh

/-- Nyström finite-matrix correlator convergence to `tgFredholmCorrelatorV beta eta x t` (and
`tgFredholmCorrelatorKW beta eta x t`) for any sequence `upsilonSeq → tgUpsilon x t` via the
algebraic rank-1 determinant reduction (`main.tex:772, 787`). -/
theorem tendsto_tgFredholmCorrelator_nystrom_of_tendsto {beta : ℝ} (hbeta : 0 < beta)
    (eta x : ℝ) {t : ℝ} (ht : t ≠ 0) {upsilonSeq : ℕ → ℂ}
    (hups : Tendsto upsilonSeq atTop (𝓝 (tgUpsilon x t))) :
    Tendsto (fun n : ℕ ↦ tgNystromCorrelator beta eta x t (n : ℝ) (n ^ 2) (upsilonSeq n))
      atTop (𝓝 (tgFredholmCorrelatorV beta eta x t)) := by
  have hK := tendsto_measureFredholmDetC_tgFredholmK_nystrom hbeta eta x ht
  have hV1 := tendsto_measureFredholmDetC_tgFredholmV_nystrom hbeta eta x ht (1 : ℂ)
  have hα : Tendsto (fun n : ℕ ↦ (1 / (2 * (Real.pi : ℂ))) * upsilonSeq n - 1) atTop
      (𝓝 ((1 / (2 * (Real.pi : ℂ))) * tgUpsilon x t - 1)) :=
    (tendsto_const_nhds.mul hups).sub tendsto_const_nhds
  have hcomb := (tendsto_const_nhds (x := Complex.exp (Complex.I * (eta : ℂ) * (t : ℂ)))).mul
    ((hK.mul hα).add hV1)
  rw [tgFredholmCorrelatorV_eq_tgFredholmCorrelatorKW hbeta eta x ht, tgFredholmCorrelatorKW_apply]
  have hV1_eq : (fun q₁ q₂ : ℝ ↦ -tgFredholmV beta eta x t 1 q₁ q₂) =
      fun q₁ q₂ : ℝ ↦ -(tgFredholmK beta eta x t q₁ q₂ - tgFredholmW beta eta x t q₁ q₂) := by
    ext q₁ q₂; simp
  rw [hV1_eq] at hcomb; exact hcomb.congr fun n ↦
    (tgNystromCorrelator_eq beta eta x t (n : ℝ) (n ^ 2) (upsilonSeq n)).symm

/-- Nyström finite-matrix correlator convergence to `tgFredholmCorrelatorV beta eta x t` for
all $\beta > 0$, $t \ne 0$, and $\eta, x \in \mathbb{R}$. -/
theorem tendsto_tgFredholmCorrelator_nystrom {beta : ℝ} (hbeta : 0 < beta)
    (eta x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n : ℕ ↦ tgNystromCorrelator beta eta x t (n : ℝ) (n ^ 2) (tgUpsilon x t))
      atTop (𝓝 (tgFredholmCorrelatorV beta eta x t)) :=
  tendsto_tgFredholmCorrelator_nystrom_of_tendsto hbeta eta x ht tendsto_const_nhds

end Papers.arxiv_2410_20929

end
