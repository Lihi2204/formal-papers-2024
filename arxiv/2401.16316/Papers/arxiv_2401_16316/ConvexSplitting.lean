module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v1),
   https://arxiv.org/abs/2401.16316v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16316.GridSpaces
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Flory--Huggins Free Energy and Convex-Splitting Finite-Difference Scheme

Flory--Huggins logarithmic entropy density $(1+s)\ln(1+s) + (1-s)\ln(1-s)$, discrete free energy
$E_h(\phi)$, the first-order-in-time convex-splitting finite-difference scheme (2.6), discrete
energy dissipation, and uniform-in-time $H_h^1$ stability (Theorem 2.3).

## Main declarations

- `Papers.arxiv_2401_16316.floryHugginsPotential`,
  `Papers.arxiv_2401_16316.floryHugginsDeriv`,
  `Papers.arxiv_2401_16316.floryHugginsSecondDeriv`: Flory--Huggins entropy density and its
  first two derivatives on $(-1, 1)$.
- `Papers.arxiv_2401_16316.discreteFreeEnergy`: discrete Flory--Huggins free energy $E_h(\phi)$.
- `Papers.arxiv_2401_16316.chemicalPotential` and
  `Papers.arxiv_2401_16316.IsConvexSplittingStep`: discrete chemical potential $\mu^{k+1}$ and
  the first-order convex-splitting scheme (2.6).
- `Papers.arxiv_2401_16316.inAdmissibleSet`, `Papers.arxiv_2401_16316.toMeanZero`, and
  `Papers.arxiv_2401_16316.hMinusOneSq`: admissible affine hyperplane $W_h$, mean-zero
  projection, and squared $H_h^{-1}$ seminorm.
- `Papers.arxiv_2401_16316.discreteFreeEnergy_dissipation` and
  `Papers.arxiv_2401_16316.uniform_gradNorm_bound`: discrete energy dissipation and uniform
  $H_h^1$ stability (Theorem 2.3).

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v1), Sections 2.2 and 3:
  `\label{eqn:scheme}`,
  `\label{eqn:admissible-set}`.

## Formalization notes

None in the statements formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open Finset

/-- Flory--Huggins logarithmic entropy density $(1+s)\ln(1+s) + (1-s)\ln(1-s)$. -/
def floryHugginsPotential (s : ℝ) : ℝ :=
  (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s)

/-- First derivative $\ln(1+s) - \ln(1-s)$ of the Flory--Huggins entropy density on $(-1,1)$. -/
def floryHugginsDeriv (s : ℝ) : ℝ :=
  Real.log (1 + s) - Real.log (1 - s)

/-- Second derivative $\frac{1}{1+s} + \frac{1}{1-s} = \frac{2}{1-s^2}$ on $(-1,1)$. -/
def floryHugginsSecondDeriv (s : ℝ) : ℝ :=
  1 / (1 + s) + 1 / (1 - s)

lemma floryHugginsPotential_def (s : ℝ) :
    floryHugginsPotential s = (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s) := by
  unfold floryHugginsPotential; rfl

lemma floryHugginsDeriv_def (s : ℝ) :
    floryHugginsDeriv s = Real.log (1 + s) - Real.log (1 - s) := by
  unfold floryHugginsDeriv; rfl

lemma floryHugginsSecondDeriv_def (s : ℝ) :
    floryHugginsSecondDeriv s = 1 / (1 + s) + 1 / (1 - s) := by
  unfold floryHugginsSecondDeriv; rfl

private lemma mul_log_sub_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (Real.log y + 1) * (x - y) ≤ x * Real.log x - y * Real.log y := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [zero_mul, zero_sub]
    nlinarith
  · have hlog : Real.log (y / x) ≤ y / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hy hx_pos)
    have hdiv : Real.log (y / x) = Real.log y - Real.log x :=
      Real.log_div (ne_of_gt hy) (ne_of_gt hx_pos)
    have hmul : x * (Real.log y - Real.log x) ≤ x * (y / x - 1) :=
      mul_le_mul_of_nonneg_left (hdiv ▸ hlog) hx
    have hxy : x * (y / x - 1) = y - x := by
      field_simp [ne_of_gt hx_pos]
    linarith

lemma floryHugginsPotential_sub_ge {x y : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1)
    (hy1 : -1 < y) (hy2 : y < 1) :
    floryHugginsDeriv y * (x - y) ≤ floryHugginsPotential x - floryHugginsPotential y := by
  have h1 := mul_log_sub_ge (x := 1 + x) (y := 1 + y) (by linarith) (by linarith)
  have h2 := mul_log_sub_ge (x := 1 - x) (y := 1 - y) (by linarith) (by linarith)
  unfold floryHugginsPotential floryHugginsDeriv
  linarith

lemma floryHugginsPotential_nonneg {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    0 ≤ floryHugginsPotential x := by
  have h := floryHugginsPotential_sub_ge hx1 hx2 (y := 0) (by norm_num) (by norm_num)
  unfold floryHugginsDeriv at h
  simp only [add_zero, sub_zero, Real.log_one, sub_self, zero_mul] at h
  have h0 : floryHugginsPotential 0 = 0 := by
    unfold floryHugginsPotential
    simp
  linarith

lemma floryHugginsDeriv_sub_mul_ge {x y : ℝ} (hx1 : -1 < x) (hx2 : x < 1)
    (hy1 : -1 < y) (hy2 : y < 1) :
    0 ≤ (floryHugginsDeriv x - floryHugginsDeriv y) * (x - y) := by
  have hxy := floryHugginsPotential_sub_ge (le_of_lt hx1) (le_of_lt hx2) hy1 hy2
  have hyx := floryHugginsPotential_sub_ge (le_of_lt hy1) (le_of_lt hy2) hx1 hx2
  linarith

lemma floryHugginsSecondDeriv_pos {s : ℝ} (hs1 : -1 < s) (hs2 : s < 1) :
    0 < floryHugginsSecondDeriv s := by
  unfold floryHugginsSecondDeriv
  exact add_pos (div_pos zero_lt_one (by linarith)) (div_pos zero_lt_one (by linarith))

lemma floryHugginsSecondDeriv_le_eight_inv {s ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hs1 : ε₀ / 4 ≤ 1 + s) (hs2 : ε₀ / 4 ≤ 1 - s) :
    floryHugginsSecondDeriv s ≤ 8 * ε₀⁻¹ := by
  unfold floryHugginsSecondDeriv
  have hpos1 : 0 < 1 + s := by linarith
  have hpos2 : 0 < 1 - s := by linarith
  have hprod : ε₀ / 4 ≤ (1 + s) * (1 - s) := by
    rcases le_or_gt 1 (1 + s) with hge | hlt
    · nlinarith
    · have hge2 : 1 ≤ 1 - s := by linarith
      nlinarith
  have heq : 1 / (1 + s) + 1 / (1 - s) = 2 / ((1 + s) * (1 - s)) := by
    field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
    ring
  rw [heq, div_le_iff₀ (by positivity)]
  have hcancel : ε₀ * ε₀⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hε₀)
  nlinarith

lemma continuous_floryHugginsPotential : Continuous floryHugginsPotential := by
  unfold floryHugginsPotential
  have h1 : Continuous (fun s : ℝ ↦ (1 + s) * Real.log (1 + s)) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  have h2 : Continuous (fun s : ℝ ↦ (1 - s) * Real.log (1 - s)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact h1.add h2

/-- Logarithmic boundary barrier estimate used to exclude boundary minimizers $|u^*_p| = 1$. -/
lemma mul_log_boundary_barrier {c : ℝ} (hc1 : -1 < c) (hc2 : c < 1) :
    ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      (floryHugginsPotential ((1 - t) * 1 + t * c) - floryHugginsPotential 1 ≤
        t * ((1 - c) * Real.log (t * (1 - c)))) ∧
      (floryHugginsPotential ((1 - t) * (-1) + t * c) - floryHugginsPotential (-1) ≤
        t * ((1 + c) * Real.log (t * (1 + c)))) := by
  intro t ht0 ht1
  refine ⟨?_, ?_⟩
  · have h1m : 1 - ((1 - t) * 1 + t * c) = t * (1 - c) := by ring
    have h1p : 1 + ((1 - t) * 1 + t * c) = 2 - t * (1 - c) := by ring
    unfold floryHugginsPotential
    rw [h1m, h1p]
    simp only [show (1 : ℝ) + 1 = 2 by norm_num, sub_self, zero_mul, Real.log_zero, add_zero]
    have hy_nn : 0 ≤ t * (1 - c) := mul_nonneg (le_of_lt ht0) (by linarith)
    have hge1 : 1 ≤ 2 - t * (1 - c) := by nlinarith
    have hlog := mul_log_sub_ge (x := 2) (y := 2 - t * (1 - c)) (by norm_num) (by linarith)
    have hsub : 2 - (2 - t * (1 - c)) = t * (1 - c) := by ring
    rw [hsub] at hlog
    have hlog_nn : 0 ≤ Real.log (2 - t * (1 - c)) := Real.log_nonneg hge1
    have hnonpos : (2 - t * (1 - c)) * Real.log (2 - t * (1 - c)) - 2 * Real.log 2 ≤ 0 := by
      nlinarith
    linarith [show t * ((1 - c) * Real.log (t * (1 - c))) =
      t * (1 - c) * Real.log (t * (1 - c)) by ring]
  · have h1p : 1 + ((1 - t) * (-1) + t * c) = t * (1 + c) := by ring
    have h1m : 1 - ((1 - t) * (-1) + t * c) = 2 - t * (1 + c) := by ring
    unfold floryHugginsPotential
    rw [h1p, h1m]
    norm_num
    have hy_nn : 0 ≤ t * (1 + c) := mul_nonneg (le_of_lt ht0) (by linarith)
    have hge1 : 1 ≤ 2 - t * (1 + c) := by nlinarith
    have hlog := mul_log_sub_ge (x := 2) (y := 2 - t * (1 + c)) (by norm_num) (by linarith)
    have hsub : 2 - (2 - t * (1 + c)) = t * (1 + c) := by ring
    rw [hsub] at hlog
    have hlog_nn : 0 ≤ Real.log (2 - t * (1 + c)) := Real.log_nonneg hge1
    have hnonpos : (2 - t * (1 + c)) * Real.log (2 - t * (1 + c)) - 2 * Real.log 2 ≤ 0 := by
      nlinarith
    linarith [show t * ((1 + c) * Real.log (t * (1 + c))) =
      t * (1 + c) * Real.log (t * (1 + c)) by ring]

/-- Discrete Flory--Huggins free energy $E_h(\phi)$ (Equation (2.8)). -/
def discreteFreeEnergy {N : ℕ} [NeZero N] (θ₀ ε : ℝ) (u : GridFun N) : ℝ :=
  cellInner (fun p ↦ floryHugginsPotential (u p)) (fun _ ↦ 1) -
    (θ₀ / 2) * (l2Norm u) ^ 2 + (ε ^ 2 / 2) * (gradNorm u) ^ 2

lemma discreteFreeEnergy_def {N : ℕ} [NeZero N] (θ₀ ε : ℝ) (u : GridFun N) :
    discreteFreeEnergy θ₀ ε u =
      cellInner (fun p ↦ floryHugginsPotential (u p)) (fun _ ↦ 1) -
        (θ₀ / 2) * (l2Norm u) ^ 2 + (ε ^ 2 / 2) * (gradNorm u) ^ 2 := by
  unfold discreteFreeEnergy; rfl

/-- Discrete chemical potential $\mu^{k+1}$ in the first-order convex-splitting scheme (2.6). -/
def chemicalPotential {N : ℕ} (θ₀ ε : ℝ) (uPrev uNext : GridFun N) : GridFun N :=
  fun p ↦ floryHugginsDeriv (uNext p) - θ₀ * uPrev p - ε ^ 2 * discreteLaplacian uNext p

lemma chemicalPotential_apply {N : ℕ} (θ₀ ε : ℝ) (uPrev uNext : GridFun N)
    (p : GridIdx N) :
    chemicalPotential θ₀ ε uPrev uNext p =
      floryHugginsDeriv (uNext p) - θ₀ * uPrev p - ε ^ 2 * discreteLaplacian uNext p := by
  unfold chemicalPotential; rfl

/-- Predicate asserting that `uNext` solves one time step of the first-order convex-splitting
scheme (2.6) starting from `uPrev`. -/
def IsConvexSplittingStep {N : ℕ} (θ₀ ε dt : ℝ) (uPrev uNext : GridFun N) : Prop :=
  ∀ p : GridIdx N,
    (uNext p - uPrev p) / dt = discreteLaplacian (chemicalPotential θ₀ ε uPrev uNext) p

lemma isConvexSplittingStep_iff {N : ℕ} (θ₀ ε dt : ℝ) (uPrev uNext : GridFun N) :
    IsConvexSplittingStep θ₀ ε dt uPrev uNext ↔
      ∀ p : GridIdx N,
        (uNext p - uPrev p) / dt = discreteLaplacian (chemicalPotential θ₀ ε uPrev uNext) p := by
  unfold IsConvexSplittingStep; rfl

/-- Admissible affine hyperplane $W_h = \{\phi \in \mathcal{C}_{\mathrm{per}} \mid
\overline{\phi - \phi^k} = 0\}$ (Equation (3.5)). -/
def inAdmissibleSet {N : ℕ} [NeZero N] (uPrev u : GridFun N) : Prop :=
  gridMean (u - uPrev) = 0

lemma inAdmissibleSet_iff {N : ℕ} [NeZero N] (uPrev u : GridFun N) :
    inAdmissibleSet uPrev u ↔ gridMean (u - uPrev) = 0 := by
  unfold inAdmissibleSet; rfl

/-- Mean-zero projection $\phi - \overline{\phi}$ in $\mathring{\mathcal{C}}_{\mathrm{per}}$. -/
def toMeanZero {N : ℕ} [NeZero N] (w : GridFun N) : MeanZeroGrid N :=
  ⟨fun p ↦ w p - gridMean w, by
    rw [mem_meanZeroGrid_iff]
    have hsub : (fun p ↦ w p - gridMean w) = w - fun _ ↦ gridMean w := rfl
    rw [hsub, gridMean_sub, gridMean_const, sub_self]⟩

@[simp]
lemma toMeanZero_apply {N : ℕ} [NeZero N] (w : GridFun N) (p : GridIdx N) :
    (toMeanZero w).1 p = w p - gridMean w := by
  unfold toMeanZero; rfl

lemma toMeanZero_val_of_mean_zero {N : ℕ} [NeZero N] {w : GridFun N} (hw : gridMean w = 0) :
    (toMeanZero w).1 = w := by
  ext p
  simp [hw]

/-- Squared $H_h^{-1}$ seminorm $\|w - \overline{w}\|_{-1,h}^2$ defined for all
$w \in \mathcal{C}_{\mathrm{per}}$. -/
def hMinusOneSq {N : ℕ} [NeZero N] (w : GridFun N) : ℝ :=
  hMinusOneInner (toMeanZero w) (toMeanZero w)

lemma hMinusOneSq_def {N : ℕ} [NeZero N] (w : GridFun N) :
    hMinusOneSq w = hMinusOneInner (toMeanZero w) (toMeanZero w) := by
  unfold hMinusOneSq; rfl

lemma hMinusOneSq_eq_sq_norm {N : ℕ} [NeZero N] (u : MeanZeroGrid N) :
    hMinusOneSq u.1 = (hMinusOneNorm u) ^ 2 := by
  rw [sq_hMinusOneNorm, hMinusOneSq_def]
  have hu : toMeanZero u.1 = u :=
    Subtype.ext (toMeanZero_val_of_mean_zero ((mem_meanZeroGrid_iff u.1).mp u.2))
  rw [hu]

lemma gradNorm_sq_sub_ge {N : ℕ} [NeZero N] (u v : GridFun N) :
    2 * edgeInner (discreteGrad v) (discreteGrad (u - v)) ≤
      (gradNorm u) ^ 2 - (gradNorm v) ^ 2 := by
  rw [sq_gradNorm, sq_gradNorm]
  have hu : u = v + (u - v) := (add_sub_cancel v u).symm
  have hdiff : edgeInner (discreteGrad u) (discreteGrad u) -
      edgeInner (discreteGrad v) (discreteGrad v) =
      2 * edgeInner (discreteGrad v) (discreteGrad (u - v)) +
      edgeInner (discreteGrad (u - v)) (discreteGrad (u - v)) := by
    conv_lhs => rw [hu]
    simp only [edgeInner_grad_add_left, edgeInner_grad_add_right]
    rw [edgeInner_grad_comm (u - v) v]
    ring
  have hnonneg : 0 ≤ edgeInner (discreteGrad (u - v)) (discreteGrad (u - v)) := by
    rw [← sq_gradNorm]
    exact sq_nonneg _
  linarith

/-- Theorem 2.3 (energy dissipation): along any step satisfying the convex-splitting scheme (2.6)
with $\|\phi^{k+1}\|_\infty < 1$, $\theta_0 > 0$, and $\Delta t > 0$,
$E_h(\phi^{k+1}) + \Delta t \|\nabla_h \mu^{k+1}\|_2^2 \le E_h(\phi^k)$. -/
theorem discreteFreeEnergy_dissipation {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hθ₀ : 0 < θ₀)
    (hdt : 0 < dt) {uPrev uNext : GridFun N}
    (hstep : IsConvexSplittingStep θ₀ ε dt uPrev uNext)
    (hprev : ∀ p, |uPrev p| ≤ 1) (hnext : ∀ p, |uNext p| < 1) :
    discreteFreeEnergy θ₀ ε uNext + dt * (gradNorm (chemicalPotential θ₀ ε uPrev uNext)) ^ 2 ≤
      discreteFreeEnergy θ₀ ε uPrev := by
  have hlog : cellInner (fun p ↦ floryHugginsPotential (uNext p)) (fun _ ↦ 1) -
      cellInner (fun p ↦ floryHugginsPotential (uPrev p)) (fun _ ↦ 1) ≤
      cellInner (fun p ↦ floryHugginsDeriv (uNext p)) (uNext - uPrev) := by
    rw [cellInner_def, cellInner_def, cellInner_def, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (sq_nonneg _)
    have hp1 := abs_le.mp (hprev p)
    have hp2 := abs_lt.mp (hnext p)
    have hpot := floryHugginsPotential_sub_ge hp1.1 hp1.2 hp2.1 hp2.2
    simp only [Pi.sub_apply, mul_one]
    linarith
  have hl2 : -((θ₀ / 2) * (l2Norm uNext) ^ 2 - (θ₀ / 2) * (l2Norm uPrev) ^ 2) ≤
      -θ₀ * cellInner uPrev (uNext - uPrev) := by
    rw [sq_l2Norm, sq_l2Norm, cellInner_def, cellInner_def, cellInner_def]
    have hsq : ∑ p : GridIdx N, (uPrev p * uPrev p - uNext p * uNext p) ≤
        2 * ∑ p : GridIdx N, uPrev p * (uPrev p - uNext p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      nlinarith [sq_nonneg (uPrev p - uNext p)]
    have hsub : ∑ p : GridIdx N, uPrev p * (uPrev p - uNext p) =
        -(∑ p : GridIdx N, uPrev p * (uNext - uPrev) p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by simp; ring
    have hrew : -((θ₀ / 2) * ((meshSize N) ^ 2 * ∑ p : GridIdx N, uNext p * uNext p) -
        (θ₀ / 2) * ((meshSize N) ^ 2 * ∑ p : GridIdx N, uPrev p * uPrev p)) =
        (θ₀ / 2) * (meshSize N) ^ 2 * ∑ p : GridIdx N, (uPrev p * uPrev p - uNext p * uNext p) := by
      rw [Finset.sum_sub_distrib]; ring
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (θ₀ / 2) * (meshSize N) ^ 2)
    rw [hsub] at hmul
    linarith
  have hgrad : (ε ^ 2 / 2) * (gradNorm uNext) ^ 2 - (ε ^ 2 / 2) * (gradNorm uPrev) ^ 2 ≤
      -(ε ^ 2 * cellInner (discreteLaplacian uNext) (uNext - uPrev)) := by
    have hg := gradNorm_sq_sub_ge uPrev uNext
    have hneg : uPrev - uNext = -(uNext - uPrev) := by ext p; simp
    rw [hneg, edgeInner_grad_neg_right] at hg
    have hibp : cellInner (discreteLaplacian uNext) (uNext - uPrev) =
        -edgeInner (discreteGrad uNext) (discreteGrad (uNext - uPrev)) := by
      rw [cellInner_comm, inner_discreteLaplacian_eq_neg, edgeInner_grad_comm]
    have he2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    nlinarith
  have hmu : cellInner (chemicalPotential θ₀ ε uPrev uNext) (uNext - uPrev) =
      -dt * (gradNorm (chemicalPotential θ₀ ε uPrev uNext)) ^ 2 := by
    have hdiff : uNext - uPrev = dt • discreteLaplacian (chemicalPotential θ₀ ε uPrev uNext) := by
      ext p
      have hp := hstep p
      rw [div_eq_iff (ne_of_gt hdt)] at hp
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [hdiff, cellInner_smul_right, inner_discreteLaplacian_eq_neg, sq_gradNorm]
    ring
  have hdecomp : cellInner (chemicalPotential θ₀ ε uPrev uNext) (uNext - uPrev) =
      cellInner (fun p ↦ floryHugginsDeriv (uNext p)) (uNext - uPrev) -
        θ₀ * cellInner uPrev (uNext - uPrev) -
        ε ^ 2 * cellInner (discreteLaplacian uNext) (uNext - uPrev) := by
    rw [cellInner_def, cellInner_def, cellInner_def, cellInner_def]
    simp only [chemicalPotential_apply, sub_mul, Finset.sum_sub_distrib, mul_sub, mul_assoc,
      ← Finset.mul_sum]
    ring
  unfold discreteFreeEnergy
  linarith

/-- Theorem 2.3 (uniform $H_h^1$ stability): along any discrete trajectory $\{\phi^m\}$
generated by (2.6) with $\|\phi^m\|_\infty < 1$,
$\|\nabla_h \phi^m\|_2^2 \le \frac{2}{\varepsilon^2}(E_h(\phi^0) + \frac{\theta_0}{2})$. -/
theorem uniform_gradNorm_bound {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hθ₀ : 0 < θ₀) (hε : 0 < ε)
    (hdt : 0 < dt) {φ : ℕ → GridFun N}
    (hstep : ∀ m, IsConvexSplittingStep θ₀ ε dt (φ m) (φ (m + 1)))
    (hbnd : ∀ m p, |φ m p| < 1) (m : ℕ) :
    (gradNorm (φ m)) ^ 2 ≤ (2 / ε ^ 2) * (discreteFreeEnergy θ₀ ε (φ 0) + θ₀ / 2) := by
  have henergy : discreteFreeEnergy θ₀ ε (φ m) ≤ discreteFreeEnergy θ₀ ε (φ 0) := by
    induction m with
    | zero => exact le_rfl
    | succ k ih =>
      have hdiss := discreteFreeEnergy_dissipation hθ₀ hdt (hstep k)
        (fun p ↦ le_of_lt (hbnd k p)) (hbnd (k + 1))
      have hnonneg : 0 ≤ dt * (gradNorm (chemicalPotential θ₀ ε (φ k) (φ (k + 1)))) ^ 2 :=
        mul_nonneg (le_of_lt hdt) (sq_nonneg _)
      linarith
  have hpot_nonneg : 0 ≤ cellInner (fun p ↦ floryHugginsPotential (φ m p)) (fun _ ↦ 1) := by
    refine cellInner_nonneg_of_nonneg (fun p ↦ ?_) (fun _ ↦ zero_le_one)
    have hp := abs_lt.mp (hbnd m p)
    exact floryHugginsPotential_nonneg (le_of_lt hp.1) (le_of_lt hp.2)
  have hl2_le : (l2Norm (φ m)) ^ 2 ≤ 1 := by
    have hlinf : linfNorm (φ m) ≤ 1 :=
      (linfNorm_le_iff (φ m)).mpr fun p ↦ le_of_lt (hbnd m p)
    have h := l2Norm_le_linfNorm (φ m)
    have hnn : 0 ≤ l2Norm (φ m) := l2Norm_nonneg (φ m)
    nlinarith
  rw [discreteFreeEnergy_def] at henergy
  have hgrad : (ε ^ 2 / 2) * (gradNorm (φ m)) ^ 2 ≤
      discreteFreeEnergy θ₀ ε (φ 0) + θ₀ / 2 := by
    nlinarith
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [div_mul_eq_mul_div, le_div_iff₀' hε2]
  linarith

end Papers.arxiv_2401_16316
