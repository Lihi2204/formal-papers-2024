module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, José M. Ramón, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Weighted Essentially Non-Oscillatory Shepard method",
   arXiv:2412.02286, https://arxiv.org/abs/2412.02286v3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.Sequence
public import Papers.arxiv_2412_02286.DiscontinuityCapture
public import Papers.arxiv_2412_02286.LevelSetGeometry
public import Papers.arxiv_2412_02286.SmoothnessIndicators
public import Papers.arxiv_2412_02286.Weights

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Numerical Error Metrics, Dyadic Grid Invariants, Halton Points, and 2D Benchmarks

Formalization under standard Lean axioms of the discrete $\ell^\infty$ and $\ell^2$ error
norms, empirical convergence rates, regular dyadic grid fill-distance and separation-radius
identities on $[0, 1]^2$, 2D Halton low-discrepancy node sets, Franke's smooth test function,
and piecewise-smooth test problems across diagonal, circular, and square interfaces.

## Main declarations

* **Error norms and convergence rates**: `discreteMAE`, `discreteMAE_def`,
  `discreteMAE_nonneg`, `discreteMAE_le_of_forall`, `discreteRMSE`, `discreteRMSE_def`,
  `discreteRMSE_nonneg`, `discreteRMSE_le_of_forall`, `discreteRMSE_le_discreteMAE`,
  `convergenceRate`, `convergenceRate_def`, `convergenceRate_pow`.
* **Unit square, dyadic grids, and Halton points**: `unitSquare2D`, `unitSquare2D_def`,
  `bounded_unitSquare2D`, `regularGrid2D`, `regularGrid2D_def`, `regularGrid2D_injective`,
  `regularGrid2D_mem_unitSquare`, `fillDistance_regularGrid2D`, `separationRadius_regularGrid2D`,
  `wendlandShapeParam`, `wendlandShapeParam_def`,
  `wendlandShape_mul_fillDistance_regularGrid2D`, `haltonPoints2D`, `haltonPoints2D_def`,
  `haltonPoints2D_mem_unitSquare2D`, `haltonGrid2D`, `haltonGrid2D_def`,
  `haltonGrid2D_mem_unitSquare2D`.
* **Benchmark functions**: `frankeFunction`, `frankeFunction_def`,
  `contDiff_frankeFunction`, `diagCurve`, `diagCurve_def`, `contDiff_diagCurve`, `circleCurve`,
  `circleCurve_def`, `contDiff_circleCurve`, `squareRegion`, `squareRegion_def`, `squareCurve`,
  `squareCurve_def`, `continuous_squareCurve`, `nonneg_squareCurve_eq_squareRegion`,
  `piecewiseFranke`, `piecewiseFranke_def`.

## Source correspondence

`nonlinearshepard_v3.tex` (`arXiv:2412.02286v3`):
* Section 4.1 (`\label{NE}`, Order of accuracy): `discreteMAE`, `discreteRMSE`,
  `convergenceRate`, `regularGrid2D`, `fillDistance_regularGrid2D`,
  `separationRadius_regularGrid2D`, `haltonPoints2D`, `haltonGrid2D`, `wendlandShapeParam`,
  `wendlandShape_mul_fillDistance_regularGrid2D`, `frankeFunction`, and `contDiff_frankeFunction`.
* Section 4.2 (`\label{funciontildef}`, Approximation of piecewise smooth functions):
  `diagCurve`, `circleCurve`, `squareRegion`, `squareCurve`, `piecewiseFranke`.

## Formalization Notes

Statement discrepancies in `arXiv:2412.02286v3` are documented with standing-assumption
counterexamples and sharp repairs in `README.md#formalization-notes`. None of the error
metrics, grid identities, or test functions in this module are affected.
-/

@[expose] public section

namespace Papers.arxiv_2412_02286

/-! ### 1. Discrete Error Metrics and Empirical Convergence Rates -/

section ErrorMetrics

/-- Discrete maximum absolute error
$\mathrm{MAE} = \max_{1 \le i \le M} |f(z_i) - \mathcal{I}(z_i)|$ on
`evalPts : Fin M → EuclideanSpace ℝ (Fin n)` (with `0` if `M = 0`). -/
noncomputable def discreteMAE {n M : ℕ} (f interp : EuclideanSpace ℝ (Fin n) → ℝ)
    (evalPts : Fin M → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < M then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun i ↦ |f (evalPts i) - interp (evalPts i)|)
  else 0

/-- Definitional unfolding of `discreteMAE`. -/
theorem discreteMAE_def {n M : ℕ} (f interp : EuclideanSpace ℝ (Fin n) → ℝ)
    (evalPts : Fin M → EuclideanSpace ℝ (Fin n)) :
    discreteMAE f interp evalPts =
      if h : 0 < M then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
          (fun i ↦ |f (evalPts i) - interp (evalPts i)|)
      else 0 := rfl

/-- Nonnegativity of `discreteMAE`. -/
theorem discreteMAE_nonneg {n M : ℕ} (f interp : EuclideanSpace ℝ (Fin n) → ℝ)
    (evalPts : Fin M → EuclideanSpace ℝ (Fin n)) :
    0 ≤ discreteMAE f interp evalPts := by
  rw [discreteMAE_def]
  split_ifs with h
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i ↦ |f (evalPts i) - interp (evalPts i)|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Pointwise uniform error bound implies the same upper bound for `discreteMAE`. -/
theorem discreteMAE_le_of_forall {n M : ℕ} (f interp : EuclideanSpace ℝ (Fin n) → ℝ)
    (evalPts : Fin M → EuclideanSpace ℝ (Fin n)) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ i : Fin M, |f (evalPts i) - interp (evalPts i)| ≤ B) :
    discreteMAE f interp evalPts ≤ B := by
  rw [discreteMAE_def]
  split_ifs with h
  · exact Finset.sup'_le _ _ fun i _ ↦ hle i
  · exact hB

/-- Discrete root-mean-square error
$\mathrm{RMSE} = \bigl(\frac{1}{M} \sum_{i=1}^M (f(z_i) - \mathcal{I}(z_i))^2\bigr)^{1/2}$. -/
noncomputable def discreteRMSE {n M : ℕ} (f interp : EuclideanSpace ℝ (Fin n) → ℝ)
    (evalPts : Fin M → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt ((1 / (M : ℝ)) * ∑ i : Fin M, (f (evalPts i) - interp (evalPts i)) ^ 2)

/-- Definitional unfolding of `discreteRMSE`. -/
theorem discreteRMSE_def {n M : ℕ} (f interp : EuclideanSpace ℝ (Fin n) → ℝ)
    (evalPts : Fin M → EuclideanSpace ℝ (Fin n)) :
    discreteRMSE f interp evalPts =
      Real.sqrt ((1 / (M : ℝ)) * ∑ i : Fin M, (f (evalPts i) - interp (evalPts i)) ^ 2) := rfl

/-- Nonnegativity of `discreteRMSE`. -/
theorem discreteRMSE_nonneg {n M : ℕ} (f interp : EuclideanSpace ℝ (Fin n) → ℝ)
    (evalPts : Fin M → EuclideanSpace ℝ (Fin n)) :
    0 ≤ discreteRMSE f interp evalPts :=
  Real.sqrt_nonneg _

/-- Pointwise uniform error bound implies the same upper bound for `discreteRMSE`. -/
theorem discreteRMSE_le_of_forall {n M : ℕ} (f interp : EuclideanSpace ℝ (Fin n) → ℝ)
    (evalPts : Fin M → EuclideanSpace ℝ (Fin n)) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ i : Fin M, |f (evalPts i) - interp (evalPts i)| ≤ B) :
    discreteRMSE f interp evalPts ≤ B := by
  rw [discreteRMSE_def, Real.sqrt_le_iff]
  refine ⟨hB, ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [sq_nonneg B]
  · have hsq_le : ∀ i : Fin M, (f (evalPts i) - interp (evalPts i)) ^ 2 ≤ B ^ 2 := fun i ↦
      (sq_abs (f (evalPts i) - interp (evalPts i))).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (hle i) 2)
    have hsum : ∑ i : Fin M, (f (evalPts i) - interp (evalPts i)) ^ 2 ≤ (M : ℝ) * B ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ hsq_le i).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    calc (1 / (M : ℝ)) * ∑ i : Fin M, (f (evalPts i) - interp (evalPts i)) ^ 2
        ≤ (1 / (M : ℝ)) * ((M : ℝ) * B ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B ^ 2 := by have hne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'; field_simp

/-- Discrete $\ell^2$ RMSE is dominated by the discrete $\ell^\infty$ MAE: `RMSE ≤ MAE`. -/
theorem discreteRMSE_le_discreteMAE {n M : ℕ} (f interp : EuclideanSpace ℝ (Fin n) → ℝ)
    (evalPts : Fin M → EuclideanSpace ℝ (Fin n)) :
    discreteRMSE f interp evalPts ≤ discreteMAE f interp evalPts :=
  discreteRMSE_le_of_forall f interp evalPts (discreteMAE_nonneg f interp evalPts) fun i ↦ by
    rw [discreteMAE_def]
    split_ifs with h
    · exact Finset.le_sup' (fun j ↦ |f (evalPts j) - interp (evalPts j)|) (Finset.mem_univ i)
    · exact absurd (Fin.pos i) h

/-- Empirical numerical convergence rate
$r = \log(E_{\mathrm{prev}} / E_{\mathrm{curr}}) / \log(h_{\mathrm{prev}} / h_{\mathrm{curr}})$. -/
noncomputable def convergenceRate (E_prev E_curr h_prev h_curr : ℝ) : ℝ :=
  Real.log (E_prev / E_curr) / Real.log (h_prev / h_curr)

/-- Definitional unfolding of `convergenceRate`. -/
theorem convergenceRate_def (E_prev E_curr h_prev h_curr : ℝ) :
    convergenceRate E_prev E_curr h_prev h_curr =
      Real.log (E_prev / E_curr) / Real.log (h_prev / h_curr) := rfl

/-- Exact recovery of exponent $p$ when $E_{\mathrm{prev}} / E_{\mathrm{curr}} =
(h_{\mathrm{prev}} / h_{\mathrm{curr}})^p$. -/
theorem convergenceRate_pow {E_prev E_curr h_prev h_curr p : ℝ}
    (hh_curr : 0 < h_curr) (hh_lt : h_curr < h_prev)
    (hEq : E_prev / E_curr = (h_prev / h_curr) ^ p) :
    convergenceRate E_prev E_curr h_prev h_curr = p := by
  have hratio_pos : 0 < h_prev / h_curr := div_pos (hh_curr.trans hh_lt) hh_curr
  have hlog_pos : 0 < Real.log (h_prev / h_curr) := Real.log_pos ((one_lt_div hh_curr).mpr hh_lt)
  rw [convergenceRate_def, hEq, Real.log_rpow hratio_pos]
  exact mul_div_cancel_right₀ p hlog_pos.ne'

end ErrorMetrics

/-! ### 2. Regular Dyadic Grids on $[0, 1]^2$ and Fill-Distance Invariants -/

section GridInvariants

/-- The two-dimensional unit square domain $\Omega = [0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitSquare2D`. -/
theorem unitSquare2D_def :
    unitSquare2D = {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Boundedness of `unitSquare2D` in $\mathbb{R}^2$. -/
theorem bounded_unitSquare2D : Bornology.IsBounded unitSquare2D := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
    (r := Real.sqrt 2)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq

/-- Regular dyadic grid $\chi_{2^l + 1} = \{(i / 2^l, j / 2^l) : 0 \le i, j \le 2^l\}$ on
$[0, 1]^2$. -/
noncomputable def regularGrid2D (l : ℕ) :
    Fin ((2 ^ l + 1) * (2 ^ l + 1)) → EuclideanSpace ℝ (Fin 2) :=
  fun idx ↦
    let ij := finProdFinEquiv.symm idx
    !₂[((ij.1 : ℕ) : ℝ) / (2 ^ l : ℝ), ((ij.2 : ℕ) : ℝ) / (2 ^ l : ℝ)]

/-- Definitional unfolding of `regularGrid2D`. -/
theorem regularGrid2D_def (l : ℕ) (idx : Fin ((2 ^ l + 1) * (2 ^ l + 1))) :
    regularGrid2D l idx =
      let ij := finProdFinEquiv.symm idx
      !₂[((ij.1 : ℕ) : ℝ) / (2 ^ l : ℝ), ((ij.2 : ℕ) : ℝ) / (2 ^ l : ℝ)] := rfl

/-- Injectivity of the regular dyadic grid parameterization `regularGrid2D l`. -/
theorem regularGrid2D_injective (l : ℕ) : Function.Injective (regularGrid2D l) := by
  intro a b hab
  have h2l : (2 ^ l : ℝ) ≠ 0 := by positivity
  have h0 : (((finProdFinEquiv.symm a).1 : ℕ) : ℝ) / (2 ^ l : ℝ) =
      (((finProdFinEquiv.symm b).1 : ℕ) : ℝ) / (2 ^ l : ℝ) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hab
  have h1 : (((finProdFinEquiv.symm a).2 : ℕ) : ℝ) / (2 ^ l : ℝ) =
      (((finProdFinEquiv.symm b).2 : ℕ) : ℝ) / (2 ^ l : ℝ) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hab
  have ha1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 :=
    Fin.ext (Nat.cast_inj.mp ((div_left_inj₀ h2l).mp h0))
  have ha2 : (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 :=
    Fin.ext (Nat.cast_inj.mp ((div_left_inj₀ h2l).mp h1))
  exact finProdFinEquiv.symm.injective (Prod.ext ha1 ha2)

/-- Every node of `regularGrid2D l` lies in `unitSquare2D`. -/
theorem regularGrid2D_mem_unitSquare (l : ℕ) (idx : Fin ((2 ^ l + 1) * (2 ^ l + 1))) :
    regularGrid2D l idx ∈ unitSquare2D := by
  have h2l : (0 : ℝ) < 2 ^ l := by positivity
  have hle : ∀ k : Fin (2 ^ l + 1), (k : ℝ) / (2 ^ l : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨div_nonneg (Nat.cast_nonneg _) h2l.le,
      (div_le_one h2l).mpr (by exact_mod_cast Nat.lt_succ_iff.mp k.isLt)⟩
  simp only [unitSquare2D_def, regularGrid2D_def, Set.mem_ofPred_eq]
  exact ⟨hle _, hle _⟩

private lemma exists_gridCoord_dist_le (l : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ i : Fin (2 ^ l + 1), |t - (i : ℝ) / (2 ^ l : ℝ)| ≤ 1 / (2 ^ (l + 1) : ℝ) := by
  have h2l : (0 : ℝ) < 2 ^ l := by positivity
  have h2l1_pos : (0 : ℝ) < 2 ^ (l + 1) := by positivity
  have h2l1 : (2 ^ (l + 1) : ℝ) = 2 * (2 ^ l : ℝ) := by rw [pow_succ]; ring
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
  · refine ⟨⟨2 ^ l, Nat.lt_succ_self _⟩, ?_⟩
    change |1 - ((2 ^ l : ℕ) : ℝ) / (2 ^ l : ℝ)| ≤ 1 / (2 ^ (l + 1) : ℝ)
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self h2l.ne', sub_self, abs_zero]
    exact div_nonneg zero_le_one h2l1_pos.le
  · set k : ℕ := Nat.floor ((2 ^ l : ℝ) * t)
    have hk_lt : k < 2 ^ l := by
      rw [Nat.floor_lt (mul_nonneg h2l.le ht0)]
      exact (mul_lt_mul_of_pos_left ht_lt1 h2l).trans_eq (by push_cast; ring)
    have hlow : (k : ℝ) / (2 ^ l : ℝ) ≤ t :=
      (div_le_iff₀' h2l).mpr (Nat.floor_le (mul_nonneg h2l.le ht0))
    have hhigh : t < ((k + 1 : ℕ) : ℝ) / (2 ^ l : ℝ) := by
      rw [lt_div_iff₀' h2l]
      push_cast
      exact Nat.lt_floor_add_one ((2 ^ l : ℝ) * t)
    by_cases hmid : t - (k : ℝ) / (2 ^ l : ℝ) ≤ 1 / (2 ^ (l + 1) : ℝ)
    · refine ⟨⟨k, by omega⟩, ?_⟩
      change |t - (k : ℝ) / (2 ^ l : ℝ)| ≤ 1 / (2 ^ (l + 1) : ℝ)
      rwa [abs_of_nonneg (sub_nonneg.mpr hlow)]
    · push Not at hmid
      refine ⟨⟨k + 1, by omega⟩, ?_⟩
      change |t - ((k + 1 : ℕ) : ℝ) / (2 ^ l : ℝ)| ≤ 1 / (2 ^ (l + 1) : ℝ)
      rw [abs_of_neg (sub_neg.mpr hhigh), neg_sub]
      have hstep : ((k + 1 : ℕ) : ℝ) / (2 ^ l : ℝ) - (k : ℝ) / (2 ^ l : ℝ) = 1 / (2 ^ l : ℝ) := by
        push_cast; ring
      have hhalf : 1 / (2 ^ (l + 1) : ℝ) + 1 / (2 ^ (l + 1) : ℝ) = 1 / (2 ^ l : ℝ) := by
        rw [h2l1]; ring
      linarith

/-- Exact fill distance $h_{\chi_{2^l+1}, [0,1]^2} = \sqrt{2} / 2^{l+1}$ of the regular dyadic grid
`regularGrid2D l` on `unitSquare2D`. -/
theorem fillDistance_regularGrid2D (l : ℕ) :
    Metric.fillDistance (Set.range (regularGrid2D l)) unitSquare2D =
      Real.sqrt 2 / (2 ^ (l + 1) : ℝ) := by
  have h2l : (0 : ℝ) < 2 ^ l := by positivity
  have h2l1_pos : (0 : ℝ) < 2 ^ (l + 1) := by positivity
  have h2l1_eq : (2 ^ (l + 1) : ℝ) = 2 * (2 ^ l : ℝ) := by rw [pow_succ]; ring
  have hsq_half : (Real.sqrt 2 / (2 ^ (l + 1) : ℝ)) ^ 2 =
      (1 / (2 ^ (l + 1) : ℝ)) ^ 2 + (1 / (2 ^ (l + 1) : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  refine le_antisymm ?_ ?_
  · have hunit_ne : unitSquare2D.Nonempty := ⟨0, by simp [unitSquare2D]⟩
    rw [Metric.fillDistance_def]
    refine csSup_le (hunit_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := exists_gridCoord_dist_le l hx.1.1 hx.1.2
    obtain ⟨j, hj⟩ := exists_gridCoord_dist_le l hx.2.1 hx.2.2
    obtain ⟨idx, hidx_def⟩ : ∃ idx, idx = finProdFinEquiv (i, j) := ⟨_, rfl⟩
    have hidx_eq : regularGrid2D l idx =
        !₂[((i : ℕ) : ℝ) / (2 ^ l : ℝ), ((j : ℕ) : ℝ) / (2 ^ l : ℝ)] := by
      simp [regularGrid2D_def, hidx_def]
    have hi_sq : |x 0 - (i : ℝ) / (2 ^ l : ℝ)| ^ 2 ≤ (1 / (2 ^ (l + 1) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hi 2
    have hj_sq : |x 1 - (j : ℝ) / (2 ^ l : ℝ)| ^ 2 ≤ (1 / (2 ^ (l + 1) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hj 2
    have hdist_sq : dist x (regularGrid2D l idx) ^ 2 ≤
        (Real.sqrt 2 / (2 ^ (l + 1) : ℝ)) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, hidx_eq, hsq_half]
      simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact add_le_add hi_sq hj_sq
    have hdist_nn : (0 : ℝ) ≤ dist x (regularGrid2D l idx) := dist_nonneg
    have hmem : regularGrid2D l idx ∈ Set.range (regularGrid2D l) := ⟨idx, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hmem).trans
      ((sq_le_sq₀ hdist_nn (by positivity)).mp hdist_sq)
  · let x₀ : EuclideanSpace ℝ (Fin 2) :=
      !₂[(1 : ℝ) / (2 ^ (l + 1) : ℝ), (1 : ℝ) / (2 ^ (l + 1) : ℝ)]
    have hx₀_mem : x₀ ∈ unitSquare2D := by
      have hinv : (2 ^ (l + 1) : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (l + 1)))
      simp [unitSquare2D, x₀, hinv, h2l1_pos.le]
    refine le_trans ?_ (Metric.le_fillDistance_of_mem bounded_unitSquare2D hx₀_mem)
    refine (Metric.le_infDist (Set.range_nonempty _)).mpr ?_
    rintro _ ⟨idx, rfl⟩
    obtain ⟨⟨i, j⟩, hidx⟩ : ∃ ij, finProdFinEquiv.symm idx = ij := ⟨_, rfl⟩
    have hidx_eq : regularGrid2D l idx =
        !₂[((i : ℕ) : ℝ) / (2 ^ l : ℝ), ((j : ℕ) : ℝ) / (2 ^ l : ℝ)] := by
      simp [regularGrid2D_def, hidx]
    have hcoord : ∀ k : ℕ,
        1 / (2 ^ (l + 1) : ℝ) ≤ |1 / (2 ^ (l + 1) : ℝ) - (k : ℝ) / (2 ^ l : ℝ)| := by
      intro k
      have heq : 1 / (2 ^ (l + 1) : ℝ) - (k : ℝ) / (2 ^ l : ℝ) =
          (((1 - 2 * (k : ℤ) : ℤ) : ℝ)) / (2 ^ (l + 1) : ℝ) := by
        rw [h2l1_eq]; push_cast; ring
      have habs_ge : (1 : ℝ) ≤ |((1 - 2 * (k : ℤ) : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (by omega : (1 - 2 * (k : ℤ)) ≠ 0)
      rw [heq, abs_div, abs_of_pos h2l1_pos]
      exact div_le_div_of_nonneg_right habs_ge h2l1_pos.le
    have hi_sq : (1 / (2 ^ (l + 1) : ℝ)) ^ 2 ≤
        |1 / (2 ^ (l + 1) : ℝ) - (i : ℝ) / (2 ^ l : ℝ)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hcoord i.1) 2
    have hj_sq : (1 / (2 ^ (l + 1) : ℝ)) ^ 2 ≤
        |1 / (2 ^ (l + 1) : ℝ) - (j : ℝ) / (2 ^ l : ℝ)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hcoord j.1) 2
    have hdist_sq : (Real.sqrt 2 / (2 ^ (l + 1) : ℝ)) ^ 2 ≤ dist x₀ (regularGrid2D l idx) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, hidx_eq, hsq_half]
      simp only [x₀, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact add_le_add hi_sq hj_sq
    have hdist_nn : (0 : ℝ) ≤ dist x₀ (regularGrid2D l idx) := dist_nonneg
    exact (sq_le_sq₀ (by positivity) hdist_nn).mp hdist_sq

/-- Exact separation radius $q_{\chi_{2^l+1}} = 1 / 2^{l+1}$ of `regularGrid2D l`. -/
theorem separationRadius_regularGrid2D (l : ℕ) :
    Metric.separationRadius (Set.range (regularGrid2D l)) = 1 / (2 ^ (l + 1) : ℝ) := by
  have h2l : (0 : ℝ) < 2 ^ l := by positivity
  have h2l1 : (2 ^ (l + 1) : ℝ) = 2 * (2 ^ l : ℝ) := by rw [pow_succ]; ring
  set X := Set.range (regularGrid2D l)
  set S := (fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}
  have h1_lt : 1 < 2 ^ l + 1 := Nat.lt_add_of_pos_left Nat.one_le_two_pow
  obtain ⟨idx₀, hidx₀_def⟩ : ∃ idx₀ : Fin ((2 ^ l + 1) * (2 ^ l + 1)),
      idx₀ = finProdFinEquiv (⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩) := ⟨_, rfl⟩
  obtain ⟨idx₁, hidx₁_def⟩ : ∃ idx₁ : Fin ((2 ^ l + 1) * (2 ^ l + 1)),
      idx₁ = finProdFinEquiv (⟨1, h1_lt⟩, ⟨0, Nat.zero_lt_succ _⟩) := ⟨_, rfl⟩
  have hidx₀ : regularGrid2D l idx₀ = !₂[(0 : ℝ) / (2 ^ l : ℝ), (0 : ℝ) / (2 ^ l : ℝ)] := by
    simp only [regularGrid2D_def, hidx₀_def, Equiv.symm_apply_apply, CharP.cast_eq_zero]
  have hidx₁ : regularGrid2D l idx₁ = !₂[(1 : ℝ) / (2 ^ l : ℝ), (0 : ℝ) / (2 ^ l : ℝ)] := by
    simp only [regularGrid2D_def, hidx₁_def, Equiv.symm_apply_apply,
      Nat.cast_one, CharP.cast_eq_zero]
  have hdist₀₁ : dist (regularGrid2D l idx₀) (regularGrid2D l idx₁) = 1 / (2 ^ l : ℝ) := by
    have hsq : dist (regularGrid2D l idx₀) (regularGrid2D l idx₁) ^ 2 = (1 / (2 ^ l : ℝ)) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, hidx₀, hidx₁]
      simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_div, sub_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, zero_sub, abs_neg, sq_abs]
    have hdist_nn : (0 : ℝ) ≤ dist (regularGrid2D l idx₀) (regularGrid2D l idx₁) := dist_nonneg
    exact (sq_eq_sq₀ hdist_nn (by positivity)).mp hsq
  have hne_pt : regularGrid2D l idx₀ ≠ regularGrid2D l idx₁ := by
    intro heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    rw [hidx₀, hidx₁] at h0
    simp only [Matrix.cons_val_zero, zero_div, one_div] at h0
    exact absurd h0.symm (inv_ne_zero h2l.ne')
  have hne₀₁ : (⟨regularGrid2D l idx₀, ⟨idx₀, rfl⟩⟩ : X) ≠ ⟨regularGrid2D l idx₁, ⟨idx₁, rfl⟩⟩ :=
    fun heq ↦ hne_pt (congrArg Subtype.val heq)
  have hmem₀₁ : 1 / (2 ^ l : ℝ) ∈ S :=
    ⟨(⟨regularGrid2D l idx₀, ⟨idx₀, rfl⟩⟩, ⟨regularGrid2D l idx₁, ⟨idx₁, rfl⟩⟩), hne₀₁, hdist₀₁⟩
  have hsInf_eq : sInf S = 1 / (2 ^ l : ℝ) := by
    refine le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩ hmem₀₁)
      (le_csInf ⟨1 / (2 ^ l : ℝ), hmem₀₁⟩ ?_)
    rintro _ ⟨⟨⟨_, ⟨a, rfl⟩⟩, ⟨_, ⟨b, rfl⟩⟩⟩, hab, rfl⟩
    have hij_ne : finProdFinEquiv.symm a ≠ finProdFinEquiv.symm b :=
      fun h ↦ hab (Subtype.ext (congrArg (regularGrid2D l) (finProdFinEquiv.symm.injective h)))
    obtain ⟨⟨ia, ja⟩, ha⟩ : ∃ ij, finProdFinEquiv.symm a = ij := ⟨_, rfl⟩
    obtain ⟨⟨ib, jb⟩, hb⟩ : ∃ ij, finProdFinEquiv.symm b = ij := ⟨_, rfl⟩
    have ha_eq : regularGrid2D l a =
        !₂[((ia : ℕ) : ℝ) / (2 ^ l : ℝ), ((ja : ℕ) : ℝ) / (2 ^ l : ℝ)] := by
      simp only [regularGrid2D_def, ha]
    have hb_eq : regularGrid2D l b =
        !₂[((ib : ℕ) : ℝ) / (2 ^ l : ℝ), ((jb : ℕ) : ℝ) / (2 ^ l : ℝ)] := by
      simp only [regularGrid2D_def, hb]
    have hcoord : ∀ m n : ℕ, m ≠ n →
        (1 / (2 ^ l : ℝ)) ^ 2 ≤ ((m : ℝ) / (2 ^ l : ℝ) - (n : ℝ) / (2 ^ l : ℝ)) ^ 2 := by
      intro m n hmn
      have heq : (m : ℝ) / (2 ^ l : ℝ) - (n : ℝ) / (2 ^ l : ℝ) =
          (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) / (2 ^ l : ℝ) := by push_cast; ring
      have habs_ge : (1 : ℝ) ≤ |(((m : ℤ) - (n : ℤ) : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hmn))
      rw [heq, div_pow, div_pow, one_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← sq_abs (((m : ℤ) - (n : ℤ) : ℤ) : ℝ)]
      exact one_le_pow₀ habs_ge
    have hsq : (1 / (2 ^ l : ℝ)) ^ 2 ≤ dist (regularGrid2D l a) (regularGrid2D l b) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, ha_eq, hb_eq]
      simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, sq_abs]
      rcases ne_or_eq ia ib with hia | rfl
      · exact le_add_of_le_of_nonneg (hcoord ia.1 ib.1 (Fin.val_ne_of_ne hia)) (sq_nonneg _)
      · have hja : ja ≠ jb := fun h ↦ hij_ne (by rw [ha, hb, h])
        exact le_add_of_nonneg_of_le (sq_nonneg _) (hcoord ja.1 jb.1 (Fin.val_ne_of_ne hja))
    have hdist_nn : (0 : ℝ) ≤ dist (regularGrid2D l a) (regularGrid2D l b) := dist_nonneg
    exact (sq_le_sq₀ (by positivity) hdist_nn).mp hsq
  rw [Metric.separationRadius_def, hsInf_eq, h2l1]
  ring

/-- Experimental Wendland shape parameter
$\varepsilon_l = \lfloor (2^l + 1) / 2 \rfloor / \sqrt{2}$. -/
noncomputable def wendlandShapeParam (l : ℕ) : ℝ :=
  ((Nat.floor (((2 ^ l + 1 : ℕ) : ℝ) / 2) : ℕ) : ℝ) / Real.sqrt 2

/-- Definitional unfolding of `wendlandShapeParam`. -/
theorem wendlandShapeParam_def (l : ℕ) :
    wendlandShapeParam l =
      ((Nat.floor (((2 ^ l + 1 : ℕ) : ℝ) / 2) : ℕ) : ℝ) / Real.sqrt 2 := rfl

/-- For $l \ge 1$, the experimental Wendland shape parameter satisfies
$\varepsilon_l \, h_{\chi_{2^l+1}, [0,1]^2} = 1/4$, corresponding to support parameter
$c = 1 / (\varepsilon_l h_l) = 4 \ge 2$. -/
theorem wendlandShape_mul_fillDistance_regularGrid2D (l : ℕ) (hl : 1 ≤ l) :
    wendlandShapeParam l * Metric.fillDistance (Set.range (regularGrid2D l)) unitSquare2D =
      1 / 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hfloor : Nat.floor (((2 ^ (k + 1) + 1 : ℕ) : ℝ) / 2) = 2 ^ k := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · push_cast; rw [pow_succ]; linarith
    · push_cast; rw [pow_succ]; linarith
  rw [wendlandShapeParam_def, hfloor, fillDistance_regularGrid2D]
  push_cast
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h2k : (2 ^ k : ℝ) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (k + 1 + 1) = 4 * (2 : ℝ) ^ k := by ring
  rw [hpow]
  field_simp

/-- The $N$-point 2D Halton low-discrepancy node set `Fin N → EuclideanSpace ℝ (Fin 2)` using
`NumberTheory.Discrepancy.haltonSeq 2` (bases $p_0 = 2$, $p_1 = 3$). -/
noncomputable def haltonPoints2D (N : ℕ) : Fin N → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦
    !₂[NumberTheory.Discrepancy.haltonSeq 2 k.val 0,
      NumberTheory.Discrepancy.haltonSeq 2 k.val 1]

/-- Definitional unfolding of `haltonPoints2D`. -/
theorem haltonPoints2D_def (N : ℕ) (k : Fin N) :
    haltonPoints2D N k =
      !₂[NumberTheory.Discrepancy.haltonSeq 2 k.val 0,
        NumberTheory.Discrepancy.haltonSeq 2 k.val 1] := rfl

/-- Every node of `haltonPoints2D N` lies in `unitSquare2D`. -/
theorem haltonPoints2D_mem_unitSquare2D (N : ℕ) (k : Fin N) :
    haltonPoints2D N k ∈ unitSquare2D := by
  have h0 : NumberTheory.Discrepancy.haltonSeq 2 k.val 0 ∈ Set.Ico (0 : ℝ) 1 := by
    rw [NumberTheory.Discrepancy.haltonSeq_def]
    exact NumberTheory.Discrepancy.radicalInverse_mem_Ico _ _
  have h1 : NumberTheory.Discrepancy.haltonSeq 2 k.val 1 ∈ Set.Ico (0 : ℝ) 1 := by
    rw [NumberTheory.Discrepancy.haltonSeq_def]
    exact NumberTheory.Discrepancy.radicalInverse_mem_Ico _ _
  simp only [unitSquare2D_def, haltonPoints2D_def, Set.mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact ⟨⟨h0.1, h0.2.le⟩, ⟨h1.1, h1.2.le⟩⟩

/-- The $(2^l + 1)^2$-point 2D Halton scattered dataset in $[0, 1]^2$ at refinement level $l$. -/
noncomputable def haltonGrid2D (l : ℕ) :
    Fin ((2 ^ l + 1) * (2 ^ l + 1)) → EuclideanSpace ℝ (Fin 2) :=
  haltonPoints2D ((2 ^ l + 1) * (2 ^ l + 1))

/-- Definitional unfolding of `haltonGrid2D`. -/
theorem haltonGrid2D_def (l : ℕ) :
    haltonGrid2D l = haltonPoints2D ((2 ^ l + 1) * (2 ^ l + 1)) := rfl

/-- Every point of `haltonGrid2D l` lies in `unitSquare2D`. -/
theorem haltonGrid2D_mem_unitSquare2D (l : ℕ) (k : Fin ((2 ^ l + 1) * (2 ^ l + 1))) :
    haltonGrid2D l k ∈ unitSquare2D :=
  haltonPoints2D_mem_unitSquare2D ((2 ^ l + 1) * (2 ^ l + 1)) k

end GridInvariants

/-! ### 3. Benchmark Functions -/

section Benchmarks

private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

/-- Franke's two-dimensional smooth test function on $\mathbb{R}^2$. -/
noncomputable def frankeFunction (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 4 : ℝ) * Real.exp (-((9 * p 0 - 2) ^ 2 + (9 * p 1 - 2) ^ 2) / 4) +
    (3 / 4 : ℝ) * Real.exp (-(9 * p 0 + 1) ^ 2 / 49 - (9 * p 1 + 1) / 10) +
    (1 / 2 : ℝ) * Real.exp (-((9 * p 0 - 7) ^ 2 + (9 * p 1 - 3) ^ 2) / 4) -
    (1 / 5 : ℝ) * Real.exp (-((9 * p 0 - 4) ^ 2 + (9 * p 1 - 7) ^ 2))

/-- Definitional unfolding of `frankeFunction`. -/
theorem frankeFunction_def (p : EuclideanSpace ℝ (Fin 2)) :
    frankeFunction p =
      (3 / 4 : ℝ) * Real.exp (-((9 * p 0 - 2) ^ 2 + (9 * p 1 - 2) ^ 2) / 4) +
        (3 / 4 : ℝ) * Real.exp (-(9 * p 0 + 1) ^ 2 / 49 - (9 * p 1 + 1) / 10) +
        (1 / 2 : ℝ) * Real.exp (-((9 * p 0 - 7) ^ 2 + (9 * p 1 - 3) ^ 2) / 4) -
        (1 / 5 : ℝ) * Real.exp (-((9 * p 0 - 4) ^ 2 + (9 * p 1 - 7) ^ 2)) := rfl

/-- Global $C^2(\mathbb{R}^2)$ regularity of `frankeFunction`. -/
theorem contDiff_frankeFunction : ContDiff ℝ 2 frankeFunction := by
  have hx : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := (coordCLM 0).contDiff
  have hy : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := (coordCLM 1).contDiff
  have ht1 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ (3 / 4 : ℝ) *
      Real.exp (-((9 * p 0 - 2) ^ 2 + (9 * p 1 - 2) ^ 2) / 4)) :=
    contDiff_const.mul (Real.contDiff_exp.comp
      (((((contDiff_const.mul hx).sub contDiff_const).pow 2).add
        (((contDiff_const.mul hy).sub contDiff_const).pow 2)).neg.div_const 4))
  have ht2 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ (3 / 4 : ℝ) *
      Real.exp (-(9 * p 0 + 1) ^ 2 / 49 - (9 * p 1 + 1) / 10)) :=
    contDiff_const.mul (Real.contDiff_exp.comp
      (((((contDiff_const.mul hx).add contDiff_const).pow 2).neg.div_const 49).sub
        (((contDiff_const.mul hy).add contDiff_const).div_const 10)))
  have ht3 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) *
      Real.exp (-((9 * p 0 - 7) ^ 2 + (9 * p 1 - 3) ^ 2) / 4)) :=
    contDiff_const.mul (Real.contDiff_exp.comp
      (((((contDiff_const.mul hx).sub contDiff_const).pow 2).add
        (((contDiff_const.mul hy).sub contDiff_const).pow 2)).neg.div_const 4))
  have ht4 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ (1 / 5 : ℝ) *
      Real.exp (-((9 * p 0 - 4) ^ 2 + (9 * p 1 - 7) ^ 2))) :=
    contDiff_const.mul (Real.contDiff_exp.comp
      ((((contDiff_const.mul hx).sub contDiff_const).pow 2).add
        (((contDiff_const.mul hy).sub contDiff_const).pow 2)).neg)
  exact ((ht1.add ht2).add ht3).sub ht4

/-- Diagonal discontinuity level-set function $\gamma_1(x, y) = 1 - x - y$ on $\mathbb{R}^2$. -/
noncomputable def diagCurve (p : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 - p 0 - p 1

/-- Definitional unfolding of `diagCurve`. -/
theorem diagCurve_def (p : EuclideanSpace ℝ (Fin 2)) :
    diagCurve p = 1 - p 0 - p 1 := rfl

/-- Global $C^2(\mathbb{R}^2)$ regularity of `diagCurve`. -/
theorem contDiff_diagCurve : ContDiff ℝ 2 diagCurve :=
  (contDiff_const.sub (coordCLM 0).contDiff).sub (coordCLM 1).contDiff

/-- Circular discontinuity level-set function $\gamma_2(x, y) = 0.25^2 - x^2 - y^2$ on
$\mathbb{R}^2$. -/
noncomputable def circleCurve (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) ^ 2 - p 0 ^ 2 - p 1 ^ 2

/-- Definitional unfolding of `circleCurve`. -/
theorem circleCurve_def (p : EuclideanSpace ℝ (Fin 2)) :
    circleCurve p = (1 / 4 : ℝ) ^ 2 - p 0 ^ 2 - p 1 ^ 2 := rfl

/-- Global $C^2(\mathbb{R}^2)$ regularity of `circleCurve`. -/
theorem contDiff_circleCurve : ContDiff ℝ 2 circleCurve :=
  (contDiff_const.sub ((coordCLM 0).contDiff.pow 2)).sub ((coordCLM 1).contDiff.pow 2)

/-- Square subdomain $[0.5, 1]^2$ with vertices $(0.5, 0.5), (0.5, 1), (1, 0.5), (1, 1)$. -/
def squareRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ p 1 ∈ Set.Icc (1 / 2 : ℝ) 1}

/-- Definitional unfolding of `squareRegion`. -/
theorem squareRegion_def :
    squareRegion = {p | p 0 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ p 1 ∈ Set.Icc (1 / 2 : ℝ) 1} := rfl

/-- Continuous level-set function
$\gamma_3(x, y) = \min(\min(x - 1/2, 1 - x), \min(y - 1/2, 1 - y))$ cutting out the square
$[0.5, 1]^2 = \{(x, y) : \gamma_3(x, y) \ge 0\}$. -/
noncomputable def squareCurve (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min (min (p 0 - 1 / 2) (1 - p 0)) (min (p 1 - 1 / 2) (1 - p 1))

/-- Definitional unfolding of `squareCurve`. -/
theorem squareCurve_def (p : EuclideanSpace ℝ (Fin 2)) :
    squareCurve p = min (min (p 0 - 1 / 2) (1 - p 0)) (min (p 1 - 1 / 2) (1 - p 1)) := rfl

/-- Continuity of `squareCurve` on $\mathbb{R}^2$. -/
theorem continuous_squareCurve : Continuous squareCurve := by
  have hx : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := (coordCLM 0).continuous
  have hy : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := (coordCLM 1).continuous
  exact ((hx.sub continuous_const).min (continuous_const.sub hx)).min
    ((hy.sub continuous_const).min (continuous_const.sub hy))

/-- Level-set equivalence `{p | 0 ≤ squareCurve p} = squareRegion`. -/
@[simp, grind =]
theorem nonneg_squareCurve_eq_squareRegion :
    {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ squareCurve p} = squareRegion := by
  ext p
  simp only [Set.mem_ofPred_eq, squareCurve_def, squareRegion_def, Set.mem_Icc,
    le_min_iff, sub_nonneg]

/-- Piecewise-smooth Franke benchmark $\tilde{f}(x, y)$ jumping by $+1$ on
$\{0 \le \gamma(x, y)\}$. -/
noncomputable def piecewiseFranke (γ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  piecewiseJumpFunc γ (fun p ↦ 1 + frankeFunction p) frankeFunction

/-- Definitional unfolding of `piecewiseFranke`. -/
theorem piecewiseFranke_def (γ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    piecewiseFranke γ = piecewiseJumpFunc γ (fun p ↦ 1 + frankeFunction p) frankeFunction := rfl

end Benchmarks

end Papers.arxiv_2412_02286
