module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Unique Subedi, Ambuj Tewari, "Controlling
   Statistical, Discretization, and Truncation Errors in Learning Fourier Linear Operators",
   arXiv:2408.09004 (v1), https://arxiv.org/abs/2408.09004v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09004.Operators
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.Monomial

/-!
# Uniform Grid DFT, Constrained Least-Squares Estimator $\widehat{T}_K^N$, and Excess Risk

This module formalizes Section 3.1, Section 3.2,
and the Appendix D risk functionals of `arXiv:2408.09004v1`:

* the $N$-uniform torus grid $G = \{j / N : j \in \{0, \dots, N - 1\}^d\}$ and discrete Fourier
  transform $\mathrm{DFT}(u^N)$;
* closed-form disk radial projection `projDisk` and the constrained empirical DFT least-squares
  estimator $\widehat{T}_K^N$ (`dftLeastSquaresEstimator`), together with feasibility, global
  optimality over $\mathcal{T}_K$, modewise uniqueness when the DFT denominator is positive, and
  Borel measurability;
* population risk $r(T)$, empirical risk $\widehat{r}(T)$, discretized empirical risk
  $\widehat{r}_N(T)$, and expected excess risk $\mathcal{E}_n(\widehat{T}_K^N, \mathcal{T}, \mu)$.

## Main declarations

* `Papers.arxiv_2408_09004.gridPoint`, `Papers.arxiv_2408_09004.gridValues`,
  `Papers.arxiv_2408_09004.gridDFT`.
* `Papers.arxiv_2408_09004.projDisk`, `Papers.arxiv_2408_09004.dftEmpiricalObjective`,
  `Papers.arxiv_2408_09004.dftModeEstimator`,
  `Papers.arxiv_2408_09004.dftLeastSquaresEstimator`.
* `Papers.arxiv_2408_09004.popRisk`, `Papers.arxiv_2408_09004.empRisk`,
  `Papers.arxiv_2408_09004.discEmpRisk`, `Papers.arxiv_2408_09004.excessRisk`,
  `Papers.arxiv_2408_09004.l2PopRisk`, `Papers.arxiv_2408_09004.l2ExcessRisk`.

## Source correspondence

* `main.tex` (`arXiv:2408.09004v1`), Sections 3.1–3.2
  (`main.tex:309-374`) and Appendix D (`main.tex:836-875`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09004

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace Real

/-! ### 1. Uniform Grid $G$ and Discrete Fourier Transform $\mathrm{DFT}$ -/

/-- Point $j / N \in \mathbb{T}^d$ of the $N$-uniform grid
$G = \{j / N : j \in \{0, \dots, N - 1\}^d\}$ (`main.tex:325`). -/
def gridPoint {d N : ℕ} (j : Fin d → Fin N) : UnitAddTorus (Fin d) :=
  fun i ↦ (((j i : ℕ) : ℝ) / (N : ℝ) : UnitAddCircle)

theorem gridPoint_def {d N : ℕ} (j : Fin d → Fin N) :
    gridPoint j = fun i ↦ (((j i : ℕ) : ℝ) / (N : ℝ) : UnitAddCircle) := by rfl

/-- Grid evaluations $u^N = \{u(x) : x \in G\}$ of a function $u : \mathbb{T}^d \to \mathbb{R}$ on
the $N$-uniform grid (`main.tex:363`). -/
def gridValues {d : ℕ} (N : ℕ) (u : UnitAddTorus (Fin d) → ℝ) : (Fin d → Fin N) → ℝ :=
  fun j ↦ u (gridPoint j)

@[simp]
theorem gridValues_apply {d : ℕ} (N : ℕ) (u : UnitAddTorus (Fin d) → ℝ) (j : Fin d → Fin N) :
    gridValues N u j = u (gridPoint j) := by rfl

/-- Discrete Fourier Transform $\mathrm{DFT}(u^N)(m) = \frac{1}{N^d} \sum_{x \in G} u(x)
e^{2\pi i \langle x, m\rangle}$, so that $\mathrm{DFT}(u^N)(-m) = \frac{1}{N^d} \sum_{x \in G}
u(x) e^{-2\pi i \langle x, m\rangle}$ matches `main.tex:367` and `main.tex:771`. -/
def gridDFT {d N : ℕ} (uN : (Fin d → Fin N) → ℝ) (m : Fin d → ℤ) : ℂ :=
  ((N : ℂ) ^ d)⁻¹ * ∑ j : Fin d → Fin N, (uN j : ℂ) * mFourier m (gridPoint j)

theorem gridDFT_def {d N : ℕ} (uN : (Fin d → Fin N) → ℝ) (m : Fin d → ℤ) :
    gridDFT uN m =
      ((N : ℂ) ^ d)⁻¹ * ∑ j : Fin d → Fin N, (uN j : ℂ) * mFourier m (gridPoint j) := by rfl

theorem gridDFT_neg_eq_conj {d N : ℕ} (uN : (Fin d → Fin N) → ℝ) (m : Fin d → ℤ) :
    gridDFT uN (-m) = conj (gridDFT uN m) := by
  simp [gridDFT, mFourier_neg]

theorem continuous_gridDFT {d N : ℕ} (m : Fin d → ℤ) :
    Continuous (fun uN : (Fin d → Fin N) → ℝ ↦ gridDFT uN m) := by
  unfold gridDFT
  refine continuous_const.mul ?_
  classical
  refine Finset.induction_on (Finset.univ : Finset (Fin d → Fin N)) continuous_const ?_
  intro j s hj ih
  simp only [Finset.sum_insert hj]
  exact ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const).add ih

/-! ### 2. Constrained Empirical DFT Least-Squares Estimator $\widehat{T}_K^N$ -/

/-- Radial projection onto the closed complex disk $\{z \in \mathbb{C} : \|z\| \le C\}$. -/
def projDisk (C : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ C then z else ((C / ‖z‖ : ℝ) : ℂ) * z

theorem projDisk_of_norm_le {C : ℝ} {z : ℂ} (h : ‖z‖ ≤ C) : projDisk C z = z := by
  simp [projDisk, h]

theorem norm_projDisk_le {C : ℝ} (hC : 0 ≤ C) (z : ℂ) : ‖projDisk C z‖ ≤ C := by
  unfold projDisk
  split_ifs with hz
  · exact hz
  · have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hC (not_le.1 hz)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hC hz_pos.le),
      div_mul_cancel₀ _ hz_pos.ne']

/-- Pythagorean projection inequality onto the disk $\{w \in \mathbb{C} : \|w\| \le C\}$. -/
theorem norm_sub_projDisk_sq_add_le {C : ℝ} (hC : 0 ≤ C) (z : ℂ) {w : ℂ} (hw : ‖w‖ ≤ C) :
    ‖w - projDisk C z‖ ^ 2 + ‖projDisk C z - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
  unfold projDisk
  split_ifs with hz
  · simp
  · have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hC (not_le.1 hz)
    have hz_gt : C < ‖z‖ := not_le.1 hz
    set p : ℂ := ((C / ‖z‖ : ℝ) : ℂ) * z
    have hsplit : w - z = (w - p) + (p - z) := by ring
    have hexpand : ‖(w - p) + (p - z)‖ ^ 2 =
        ‖w - p‖ ^ 2 + ‖p - z‖ ^ 2 + 2 * (⟪w - p, p - z⟫_ℂ).re := by
      have := @norm_add_sq ℂ _ _ _ _ (w - p) (p - z)
      rw [RCLike.re_eq_complex_re] at this
      linarith
    rw [hsplit, hexpand]
    suffices hre : 0 ≤ (⟪w - p, p - z⟫_ℂ).re by linarith
    have hpz : p - z = -(((1 - C / ‖z‖ : ℝ) : ℂ) * z) := by
      simp only [p]
      push_cast
      ring
    have hinner : (⟪w - p, p - z⟫_ℂ).re =
        (1 - C / ‖z‖) * (C * ‖z‖ - (z * conj w).re) := by
      rw [hpz, RCLike.inner_apply]
      have hzz : (z * conj z).re = ‖z‖ ^ 2 := by
        rw [← RCLike.inner_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
      have h1 : -(((1 - C / ‖z‖ : ℝ) : ℂ) * z) * conj (w - p) =
          ((1 - C / ‖z‖ : ℝ) : ℂ) * (((C / ‖z‖ : ℝ) : ℂ) * (z * conj z) - z * conj w) := by
        simp only [p, map_sub, map_mul, conj_ofReal]
        ring
      rw [h1, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, hzz]
      congr 1
      field_simp [hz_pos.ne']
    rw [hinner]
    refine mul_nonneg ?_ ?_
    · have : C / ‖z‖ ≤ 1 := (div_le_one hz_pos).2 hz_gt.le
      linarith
    · have hcs : (z * conj w).re ≤ ‖z‖ * ‖w‖ :=
        (Complex.re_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])
      nlinarith

/-- Empirical DFT least-squares objective
$\frac{1}{n} \sum_{i=1}^n \sum_{m \in \mathbb{Z}^d_{\le K}} |\lambda_m \mathrm{DFT}(v_i^N)(-m) -
\mathrm{DFT}(w_i^N)(-m)|^2$ (`main.tex:364`). -/
def dftEmpiricalObjective {d n N : ℕ} (K : ℕ) (vG wG : Fin n → (Fin d → Fin N) → ℝ)
    (lam : (Fin d → ℤ) → ℂ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ m ∈ modesLe d K,
    ‖lam m * gridDFT (vG i) (-m) - gridDFT (wG i) (-m)‖ ^ 2

/-- Closed-form modewise constrained least-squares multiplier $\widehat{\lambda}_m(N)$ minimizing
`dftEmpiricalObjective` over $\{|\lambda_m| \le C\}$. -/
def dftModeEstimator {d n N : ℕ} (C : ℝ) (vG wG : Fin n → (Fin d → Fin N) → ℝ)
    (m : Fin d → ℤ) : ℂ :=
  let denom : ℝ := ∑ i : Fin n, ‖gridDFT (vG i) (-m)‖ ^ 2
  let numer : ℂ := ∑ i : Fin n, conj (gridDFT (vG i) (-m)) * gridDFT (wG i) (-m)
  if denom = 0 then 0 else projDisk C (numer / (denom : ℂ))

theorem norm_dftModeEstimator_le {d n N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (vG wG : Fin n → (Fin d → Fin N) → ℝ) (m : Fin d → ℤ) :
    ‖dftModeEstimator C vG wG m‖ ≤ C := by
  unfold dftModeEstimator
  dsimp only
  split_ifs
  · simpa using hC
  · exact norm_projDisk_le hC _

private theorem mode_lsq_complete_sq {n : ℕ} (a b : Fin n → ℂ) (lam : ℂ)
    (hpos : 0 < ∑ i : Fin n, ‖a i‖ ^ 2) :
    (∑ i : Fin n, ‖lam * a i - b i‖ ^ 2) =
      (∑ i : Fin n, ‖a i‖ ^ 2) *
        ‖lam - (∑ i : Fin n, conj (a i) * b i) / ((∑ i : Fin n, ‖a i‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 +
      ((∑ i : Fin n, ‖b i‖ ^ 2) -
        (∑ i : Fin n, ‖a i‖ ^ 2) *
          ‖(∑ i : Fin n, conj (a i) * b i) / ((∑ i : Fin n, ‖a i‖ ^ 2 : ℝ) : ℂ)‖ ^ 2) := by
  set A : ℝ := ∑ i : Fin n, ‖a i‖ ^ 2
  set B : ℂ := ∑ i : Fin n, conj (a i) * b i
  set z : ℂ := B / (A : ℂ)
  have hA_ne : A ≠ 0 := hpos.ne'
  have hAz : (A : ℂ) * z = B :=
    (mul_comm _ _).trans (div_mul_cancel₀ B (Complex.ofReal_ne_zero.2 hA_ne))
  have hterm (i : Fin n) : ‖lam * a i - b i‖ ^ 2 =
      ‖lam‖ ^ 2 * ‖a i‖ ^ 2 - 2 * (lam * conj (conj (a i) * b i)).re + ‖b i‖ ^ 2 := by
    have h1 := @norm_sub_sq ℂ _ _ _ _ (lam * a i) (b i)
    rw [RCLike.re_eq_complex_re, norm_mul, mul_pow, RCLike.inner_apply] at h1
    have hre : (b i * conj (lam * a i)).re = (lam * conj (conj (a i) * b i)).re := by
      have hc : conj (b i * conj (lam * a i)) = lam * conj (conj (a i) * b i) := by
        simp; ring
      rw [← Complex.conj_re (b i * conj (lam * a i)), hc]
    linarith
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_re : (∑ i : Fin n, (lam * conj (conj (a i) * b i)).re) = (lam * conj B).re := by
    simp only [B, map_sum, Finset.mul_sum]
    exact (map_sum Complex.reCLM _ _).symm
  rw [hsum_re]
  have hnorm_sub : ‖lam - z‖ ^ 2 = ‖lam‖ ^ 2 - 2 * (lam * conj z).re + ‖z‖ ^ 2 := by
    have h1 := @norm_sub_sq ℂ _ _ _ _ lam z
    rw [RCLike.re_eq_complex_re, RCLike.inner_apply] at h1
    have hre : (z * conj lam).re = (lam * conj z).re := by
      rw [← Complex.conj_re (z * conj lam)]; simp [mul_comm]
    linarith
  have hBz : B = (A : ℂ) * z := hAz.symm
  have hre_Bz : (lam * conj B).re = A * (lam * conj z).re := by
    rw [hBz, map_mul, conj_ofReal]
    have : lam * ((A : ℂ) * conj z) = (A : ℂ) * (lam * conj z) := by ring
    rw [this, Complex.re_ofReal_mul]
  rw [hre_Bz, hnorm_sub]
  ring

/-- Modewise quadratic optimality and strong-convexity gap of `dftModeEstimator` for every mode $m$
and every $\lambda \in \mathbb{C}$ with $\|\lambda\| \le C$. -/
theorem sum_dftModeEstimator_sq_add_le {d n N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (vG wG : Fin n → (Fin d → Fin N) → ℝ) (m : Fin d → ℤ) {lam : ℂ} (hlam : ‖lam‖ ≤ C) :
    (∑ i : Fin n, ‖dftModeEstimator C vG wG m * gridDFT (vG i) (-m) - gridDFT (wG i) (-m)‖ ^ 2) +
        (∑ i : Fin n, ‖gridDFT (vG i) (-m)‖ ^ 2) * ‖lam - dftModeEstimator C vG wG m‖ ^ 2 ≤
      ∑ i : Fin n, ‖lam * gridDFT (vG i) (-m) - gridDFT (wG i) (-m)‖ ^ 2 := by
  set a : Fin n → ℂ := fun i ↦ gridDFT (vG i) (-m)
  set b : Fin n → ℂ := fun i ↦ gridDFT (wG i) (-m)
  set A : ℝ := ∑ i : Fin n, ‖a i‖ ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have ha0 : ∀ i : Fin n, a i = 0 := by
      intro i
      have hle : ‖a i‖ ^ 2 ≤ 0 := by
        rw [hA0]
        exact Finset.single_le_sum (f := fun j : Fin n ↦ ‖a j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg (a i)])
    have hA_zero : (∑ i : Fin n, ‖gridDFT (vG i) (-m)‖ ^ 2) = 0 := hA0.symm
    have hhat0 : dftModeEstimator C vG wG m = 0 := by
      unfold dftModeEstimator; simp [hA_zero]
    have ha0' : ∀ i : Fin n, gridDFT (vG i) (-m) = 0 := ha0
    simp [ha0', hhat0, ← hA0]
  · have hhat : dftModeEstimator C vG wG m =
        projDisk C ((∑ i : Fin n, conj (a i) * b i) / (A : ℂ)) := by
      unfold dftModeEstimator
      simp [hA_pos.ne', a, b, A]
    rw [hhat, mode_lsq_complete_sq a b _ hA_pos, mode_lsq_complete_sq a b lam hA_pos]
    have hpyth := norm_sub_projDisk_sq_add_le hC
      ((∑ i : Fin n, conj (a i) * b i) / (A : ℂ)) hlam
    nlinarith

/-- Global optimality of `dftModeEstimator` for the constrained empirical DFT least-squares
problem (`main.tex:364-365`). -/
theorem dftEmpiricalObjective_dftModeEstimator_le {d n N : ℕ} (K : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (vG wG : Fin n → (Fin d → Fin N) → ℝ) (lam : (Fin d → ℤ) → ℂ)
    (hlam : ∀ m ∈ modesLe d K, ‖lam m‖ ≤ C) :
    dftEmpiricalObjective K vG wG (dftModeEstimator C vG wG) ≤
      dftEmpiricalObjective K vG wG lam := by
  unfold dftEmpiricalObjective
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have h := sum_dftModeEstimator_sq_add_le hC vG wG m (hlam m hm)
  have hnn : 0 ≤ (∑ i : Fin n, ‖gridDFT (vG i) (-m)‖ ^ 2) *
      ‖lam m - dftModeEstimator C vG wG m‖ ^ 2 :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  linarith

/-- Uniqueness of the $m$-th mode of any constrained DFT least-squares minimizer whenever
$\sum_{i=1}^n |\mathrm{DFT}(v_i^N)(-m)|^2 > 0$. -/
theorem eq_dftModeEstimator_of_isMin {d n N : ℕ} (K : ℕ) {C : ℝ} (hC : 0 ≤ C) (hn : 0 < n)
    (vG wG : Fin n → (Fin d → Fin N) → ℝ) {lam : (Fin d → ℤ) → ℂ}
    (hlam : ∀ k ∈ modesLe d K, ‖lam k‖ ≤ C)
    (hmin : dftEmpiricalObjective K vG wG lam ≤
      dftEmpiricalObjective K vG wG (dftModeEstimator C vG wG))
    {m : Fin d → ℤ} (hm : m ∈ modesLe d K)
    (hdenom : 0 < ∑ i : Fin n, ‖gridDFT (vG i) (-m)‖ ^ 2) :
    lam m = dftModeEstimator C vG wG m := by
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hn)
  unfold dftEmpiricalObjective at hmin
  have hsum_le : (∑ k ∈ modesLe d K, ∑ i : Fin n,
        ‖lam k * gridDFT (vG i) (-k) - gridDFT (wG i) (-k)‖ ^ 2) ≤
      ∑ k ∈ modesLe d K, ∑ i : Fin n,
        ‖dftModeEstimator C vG wG k * gridDFT (vG i) (-k) - gridDFT (wG i) (-k)‖ ^ 2 := by
    rw [Finset.sum_comm (s := modesLe d K), Finset.sum_comm (s := modesLe d K)]
    exact le_of_mul_le_mul_left hmin hn_pos
  have hgap : (∑ i : Fin n, ‖gridDFT (vG i) (-m)‖ ^ 2) *
      ‖lam m - dftModeEstimator C vG wG m‖ ^ 2 ≤ 0 := by
    have hmode := sum_dftModeEstimator_sq_add_le hC vG wG m (hlam m hm)
    have hrest : ∀ k ∈ (modesLe d K).erase m,
        (∑ i : Fin n,
          ‖dftModeEstimator C vG wG k * gridDFT (vG i) (-k) - gridDFT (wG i) (-k)‖ ^ 2) ≤
        ∑ i : Fin n, ‖lam k * gridDFT (vG i) (-k) - gridDFT (wG i) (-k)‖ ^ 2 := by
      intro k hk
      have hk_mem := Finset.mem_of_mem_erase hk
      have hk_ineq := sum_dftModeEstimator_sq_add_le hC vG wG k (hlam k hk_mem)
      have hnn : 0 ≤ (∑ i : Fin n, ‖gridDFT (vG i) (-k)‖ ^ 2) *
          ‖lam k - dftModeEstimator C vG wG k‖ ^ 2 :=
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      linarith
    have h1 := Finset.add_sum_erase (modesLe d K)
      (fun k ↦ ∑ i : Fin n, ‖lam k * gridDFT (vG i) (-k) - gridDFT (wG i) (-k)‖ ^ 2) hm
    have h2 := Finset.add_sum_erase (modesLe d K)
      (fun k ↦ ∑ i : Fin n,
        ‖dftModeEstimator C vG wG k * gridDFT (vG i) (-k) - gridDFT (wG i) (-k)‖ ^ 2) hm
    have hrest_sum := Finset.sum_le_sum hrest
    linarith
  have hsq0 : ‖lam m - dftModeEstimator C vG wG m‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hgap hdenom
  exact sub_eq_zero.1 <| norm_eq_zero.1 <| by
    nlinarith [norm_nonneg (lam m - dftModeEstimator C vG wG m)]

/-- Measurability of `projDisk C` on `ℂ`. -/
theorem measurable_projDisk (C : ℝ) : Measurable (projDisk C) := by
  unfold projDisk
  refine Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_id ?_
  exact (Complex.continuous_ofReal.measurable.comp
    (measurable_const.div continuous_norm.measurable)).mul measurable_id

/-- Measurability of `(vG, wG) ↦ dftModeEstimator C vG wG m` on finite grid tables. -/
theorem measurable_dftModeEstimator {d n N : ℕ} (C : ℝ) (m : Fin d → ℤ) :
    Measurable (fun p : (Fin n → (Fin d → Fin N) → ℝ) × (Fin n → (Fin d → Fin N) → ℝ) ↦
      dftModeEstimator C p.1 p.2 m) := by
  unfold dftModeEstimator
  dsimp only
  have hm_v (i : Fin n) : Measurable (fun p :
      (Fin n → (Fin d → Fin N) → ℝ) × (Fin n → (Fin d → Fin N) → ℝ) ↦
      gridDFT (p.1 i) (-m)) :=
    (continuous_gridDFT (-m)).measurable.comp ((measurable_pi_apply i).comp measurable_fst)
  have hm_w (i : Fin n) : Measurable (fun p :
      (Fin n → (Fin d → Fin N) → ℝ) × (Fin n → (Fin d → Fin N) → ℝ) ↦
      gridDFT (p.2 i) (-m)) :=
    (continuous_gridDFT (-m)).measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  have hdenom : Measurable (fun p :
      (Fin n → (Fin d → Fin N) → ℝ) × (Fin n → (Fin d → Fin N) → ℝ) ↦
      ∑ i : Fin n, ‖gridDFT (p.1 i) (-m)‖ ^ 2) :=
    Finset.measurable_sum _ fun i _ ↦ ((continuous_norm.pow 2).measurable.comp (hm_v i))
  have hnumer : Measurable (fun p :
      (Fin n → (Fin d → Fin N) → ℝ) × (Fin n → (Fin d → Fin N) → ℝ) ↦
      ∑ i : Fin n, conj (gridDFT (p.1 i) (-m)) * gridDFT (p.2 i) (-m)) :=
    Finset.measurable_sum _ fun i _ ↦
      ((conjCLE : ℂ ≃L[ℝ] ℂ).continuous.measurable.comp (hm_v i)).mul (hm_w i)
  refine Measurable.ite (hdenom (measurableSet_singleton 0)) measurable_const ?_
  exact (measurable_projDisk C).comp
    (hnumer.div (Complex.continuous_ofReal.measurable.comp hdenom))

/-- **The Constrained Empirical DFT Least-Squares Estimator $\widehat{T}_K^N$**
(`\label{eqn:estimator}`, `main.tex:370-372`): given $n$ samples
$S_n = \{(v_i, w_i)\}_{i=1}^n \in (\mathcal{H}^s \times \mathcal{H}^s)^n$ evaluated on the
$N$-uniform grid $G$, returns $\sum_{m \in \mathbb{Z}^d_{\le K}} \widehat{\lambda}_m(N)
(\varphi_m \otimes \varphi_{-m}) \in \mathcal{T}_K$. -/
def dftLeastSquaresEstimator {d s n : ℕ} (K N : ℕ) (C : ℝ)
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) : FourierOp d :=
  truncatedFourierOp K
    (dftModeEstimator C (fun i ↦ gridValues N (S i).1.eval) (fun i ↦ gridValues N (S i).2.eval))

theorem dftLeastSquaresEstimator_def {d s n : ℕ} (K N : ℕ) (C : ℝ)
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) :
    dftLeastSquaresEstimator K N C S =
      truncatedFourierOp K
        (dftModeEstimator C (fun i ↦ gridValues N (S i).1.eval)
          (fun i ↦ gridValues N (S i).2.eval)) := by rfl

theorem dftModeEstimator_def {d n N : ℕ} (C : ℝ) (vG wG : Fin n → (Fin d → Fin N) → ℝ)
    (m : Fin d → ℤ) :
    dftModeEstimator C vG wG m =
      if (∑ i : Fin n, ‖gridDFT (vG i) (-m)‖ ^ 2) = 0 then 0
      else projDisk C
        ((∑ i : Fin n, conj (gridDFT (vG i) (-m)) * gridDFT (wG i) (-m)) /
          ((∑ i : Fin n, ‖gridDFT (vG i) (-m)‖ ^ 2 : ℝ) : ℂ)) := by rfl

theorem dftEmpiricalObjective_def {d n N : ℕ} (K : ℕ) (vG wG : Fin n → (Fin d → Fin N) → ℝ)
    (lam : (Fin d → ℤ) → ℂ) :
    dftEmpiricalObjective K vG wG lam =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ m ∈ modesLe d K,
        ‖lam m * gridDFT (vG i) (-m) - gridDFT (wG i) (-m)‖ ^ 2 := by rfl

theorem dftLeastSquaresEstimator_mem_truncatedFourierOpClass {d s n : ℕ} (K N : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (S : Fin n → SobolevTorus d s × SobolevTorus d s) :
    dftLeastSquaresEstimator K N C S ∈ truncatedFourierOpClass d K C := by
  rw [mem_truncatedFourierOpClass_iff]
  exact ⟨_, fun m _ ↦ norm_dftModeEstimator_le hC _ _ m, rfl⟩

/-! ### 3. Population, Empirical, Discretized, and Expected Excess Risks -/

/-- Scoped Borel measurable space on $L^2(\mathbb{T}^d, \mathbb{R})$ for Section 3 probability
distributions over $L^2 \times L^2$. -/
scoped instance instMeasurableSpaceL2RealTorus (d : ℕ) : MeasurableSpace (L2RealTorus d) :=
  borel (L2RealTorus d)

scoped instance instBorelSpaceL2RealTorus (d : ℕ) : BorelSpace (L2RealTorus d) := ⟨rfl⟩

/-- Population risk $r(T) = \mathbb{E}_{(v,w) \sim \mu}[\|Tv - w\|_{L^2}^2]$ on $L^2 \times L^2$. -/
def l2PopRisk {d : ℕ} (μ : Measure (L2RealTorus d × L2RealTorus d)) (T : FourierOp d) : ℝ :=
  ∫ p, ‖T p.1 - realToComplexL2 p.2‖ ^ 2 ∂μ

theorem l2PopRisk_def {d : ℕ} (μ : Measure (L2RealTorus d × L2RealTorus d)) (T : FourierOp d) :
    l2PopRisk μ T = ∫ p, ‖T p.1 - realToComplexL2 p.2‖ ^ 2 ∂μ := by rfl

/-- Expected excess risk $\mathcal{E}_n(\widehat{T}, \mathcal{T}, \mu)$ on $L^2 \times L^2$ for an
arbitrary sample-based estimator $\widehat{T}$ (`main.tex:315-318`). -/
def l2ExcessRisk {d n : ℕ} (C : ℝ) (μ : Measure (L2RealTorus d × L2RealTorus d))
    (est : (Fin n → L2RealTorus d × L2RealTorus d) → FourierOp d) : ℝ :=
  ∫ S, (l2PopRisk μ (est S) - sInf (l2PopRisk μ '' fourierOpClass d C)) ∂
    Measure.pi (fun _ : Fin n ↦ μ)

theorem l2ExcessRisk_def {d n : ℕ} (C : ℝ) (μ : Measure (L2RealTorus d × L2RealTorus d))
    (est : (Fin n → L2RealTorus d × L2RealTorus d) → FourierOp d) :
    l2ExcessRisk C μ est =
      ∫ S, (l2PopRisk μ (est S) - sInf (l2PopRisk μ '' fourierOpClass d C)) ∂
        Measure.pi (fun _ : Fin n ↦ μ) := by rfl

/-- Population risk $r(T) = \mathbb{E}_{(v,w) \sim \mu}[\|Tv - w\|_{L^2}^2]$ on
$\mathcal{H}^s(\mathbb{T}^d, \mathbb{R}) \times \mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$
(`main.tex:840`). -/
def popRisk {d s : ℕ} (μ : Measure (SobolevTorus d s × SobolevTorus d s)) (T : FourierOp d) : ℝ :=
  ∫ p, ‖T p.1.toL2 - realToComplexL2 p.2.toL2‖ ^ 2 ∂μ

theorem popRisk_def {d s : ℕ} (μ : Measure (SobolevTorus d s × SobolevTorus d s))
    (T : FourierOp d) :
    popRisk μ T = ∫ p, ‖T p.1.toL2 - realToComplexL2 p.2.toL2‖ ^ 2 ∂μ := by rfl

theorem popRisk_nonneg {d s : ℕ} (μ : Measure (SobolevTorus d s × SobolevTorus d s))
    (T : FourierOp d) : 0 ≤ popRisk μ T :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem bddBelow_image_popRisk {d s : ℕ} (μ : Measure (SobolevTorus d s × SobolevTorus d s))
    (U : Set (FourierOp d)) : BddBelow (popRisk μ '' U) :=
  ⟨0, by rintro _ ⟨T, -, rfl⟩; exact popRisk_nonneg μ T⟩

/-- Exact empirical risk $\widehat{r}(T) = \frac{1}{n} \sum_{i=1}^n \|Tv_i - w_i\|_{L^2}^2$
(`main.tex:841`). -/
def empRisk {d s n : ℕ} (S : Fin n → SobolevTorus d s × SobolevTorus d s) (T : FourierOp d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖T (S i).1.toL2 - realToComplexL2 (S i).2.toL2‖ ^ 2

theorem empRisk_def {d s n : ℕ} (S : Fin n → SobolevTorus d s × SobolevTorus d s)
    (T : FourierOp d) :
    empRisk S T =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖T (S i).1.toL2 - realToComplexL2 (S i).2.toL2‖ ^ 2 := by rfl

/-- Discretized empirical risk $\widehat{r}_N(T)$ (`main.tex:871`):
$\frac{1}{n} \sum_{i=1}^n \sum_{m \in \mathbb{Z}^d_{\le K}} |\lambda_m \mathrm{DFT}(v_i^N)(-m) -
\mathrm{DFT}(w_i^N)(-m)|^2 + \frac{1}{n} \sum_{i=1}^n \sum_{m \in \mathbb{Z}^d_{> K}}
|(\mathcal{F}w_i)(m)|^2$. -/
def discEmpRisk {d s n : ℕ} (K N : ℕ) (S : Fin n → SobolevTorus d s × SobolevTorus d s)
    (T : FourierOp d) : ℝ :=
  dftEmpiricalObjective K (fun i ↦ gridValues N (S i).1.eval) (fun i ↦ gridValues N (S i).2.eval)
    (opModeCoeff T) +
    (n : ℝ)⁻¹ * ∑ i : Fin n, ∑' m : Fin d → ℤ,
      if m ∈ modesLe d K then 0 else ‖realFourierCoeff (S i).2.toL2 m‖ ^ 2

theorem discEmpRisk_def {d s n : ℕ} (K N : ℕ) (S : Fin n → SobolevTorus d s × SobolevTorus d s)
    (T : FourierOp d) :
    discEmpRisk K N S T =
      dftEmpiricalObjective K (fun i ↦ gridValues N (S i).1.eval)
        (fun i ↦ gridValues N (S i).2.eval) (opModeCoeff T) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑' m : Fin d → ℤ,
        if m ∈ modesLe d K then 0 else ‖realFourierCoeff (S i).2.toL2 m‖ ^ 2 := by rfl

/-- `dftLeastSquaresEstimator` minimizes `discEmpRisk` over the entire truncated class
$\mathcal{T}_K$ (`main.tex:874`). -/
theorem discEmpRisk_dftLeastSquaresEstimator_le {d s n : ℕ} (K N : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (S : Fin n → SobolevTorus d s × SobolevTorus d s) {T : FourierOp d}
    (hT : T ∈ truncatedFourierOpClass d K C) :
    discEmpRisk K N S (dftLeastSquaresEstimator K N C S) ≤ discEmpRisk K N S T := by
  rw [mem_truncatedFourierOpClass_iff] at hT
  rcases hT with ⟨lam, hlam, rfl⟩
  unfold discEmpRisk dftLeastSquaresEstimator
  refine add_le_add ?_ le_rfl
  have hop1 : dftEmpiricalObjective K (fun i ↦ gridValues N (S i).1.eval)
      (fun i ↦ gridValues N (S i).2.eval)
      (opModeCoeff (truncatedFourierOp K (dftModeEstimator C (fun i ↦ gridValues N (S i).1.eval)
        (fun i ↦ gridValues N (S i).2.eval)))) =
      dftEmpiricalObjective K (fun i ↦ gridValues N (S i).1.eval)
        (fun i ↦ gridValues N (S i).2.eval)
        (dftModeEstimator C (fun i ↦ gridValues N (S i).1.eval)
          (fun i ↦ gridValues N (S i).2.eval)) := by
    unfold dftEmpiricalObjective
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    simp [opModeCoeff_truncatedFourierOp, hm]
  have hop2 : dftEmpiricalObjective K (fun i ↦ gridValues N (S i).1.eval)
      (fun i ↦ gridValues N (S i).2.eval) (opModeCoeff (truncatedFourierOp K lam)) =
      dftEmpiricalObjective K (fun i ↦ gridValues N (S i).1.eval)
        (fun i ↦ gridValues N (S i).2.eval) lam := by
    unfold dftEmpiricalObjective
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    simp [opModeCoeff_truncatedFourierOp, hm]
  rw [hop1, hop2]
  exact dftEmpiricalObjective_dftModeEstimator_le K hC _ _ lam hlam

/-- **Expected Excess Risk $\mathcal{E}_n(\widehat{T}_K^N, \mathcal{T}, \mu)$** (`main.tex:315-318`,
`401`, `425`):
$\mathbb{E}_{S_n \sim \mu^n}[r(\widehat{T}_K^N(S_n)) - \inf_{T \in \mathcal{T}} r(T)]$. -/
def excessRisk {d s : ℕ} (n K N : ℕ) (C : ℝ)
    (μ : Measure (SobolevTorus d s × SobolevTorus d s)) : ℝ :=
  ∫ S, (popRisk μ (dftLeastSquaresEstimator K N C S) - sInf (popRisk μ '' fourierOpClass d C)) ∂
    Measure.pi (fun _ : Fin n ↦ μ)

theorem excessRisk_def {d s : ℕ} (n K N : ℕ) (C : ℝ)
    (μ : Measure (SobolevTorus d s × SobolevTorus d s)) :
    excessRisk n K N C μ =
      ∫ S, (popRisk μ (dftLeastSquaresEstimator K N C S) - sInf (popRisk μ '' fourierOpClass d C)) ∂
        Measure.pi (fun _ : Fin n ↦ μ) := by rfl

end Papers.arxiv_2408_09004
