module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexey Bufetov and Kailun Chen, "Local central limit theorem for Mallows measure",
arXiv:2409.10415 (v1), https://arxiv.org/abs/2409.10415. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import PaperLib.NumberTheory.MultipleZeta.Dilogarithm

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Dilogarithm Identities and Domain Bounds for the Mallows Height Parameters

This module formalizes the analytic parameters, domain bounds, and Section 2.3 / Lemma 4.5
dilogarithm functional equations for the height function of the Mallows measure in
Alexey Bufetov and Kailun Chen, *Local central limit theorem for Mallows measure*
(`arXiv:2409.10415v1`):

* the limiting height $h_\beta(x, y)$, log-precision parameter $d_\beta(x, y)$, precision
  $\sigma_\beta(x, y)$, scaling $\sigma_{N,\beta}(x, y)$, large deviation rate function
  $a_\beta(x, y; \delta)$, conditional-shift parameters $u_\beta(x, y)$, $v_\beta(x, y)$,
  $\mu_\beta(x, y; \gamma)$, and covariance profile $w_\beta(y)$;
* fundamental exponential factorizations and strict domain bounds for $h_\beta(x, y)$ on
  $(0, 1)^2$ and $\beta > 0$;
* Section 2.3 dilogarithm integral representation, derivative, Euler reflection, Abel's five-term
  identity, Mantel's nine-term functional equation (both cut-free literal and Euler-inverted
  forms), and Lemma 4.5 ($a_\beta(x, y; h_\beta(x, y)) = 0$).

## Main declarations

* `Papers.arxiv_2409_10415.heightLimit`, `Papers.arxiv_2409_10415.dBeta`,
  `Papers.arxiv_2409_10415.sigmaBeta`, `Papers.arxiv_2409_10415.sigmaN`,
  `Papers.arxiv_2409_10415.rateFun`, `Papers.arxiv_2409_10415.rateFunDeriv`,
  `Papers.arxiv_2409_10415.rateFunSecondDeriv`, `Papers.arxiv_2409_10415.uBeta`,
  `Papers.arxiv_2409_10415.vBeta`, `Papers.arxiv_2409_10415.muBeta`,
  `Papers.arxiv_2409_10415.wParam`, `Papers.arxiv_2409_10415.realDilog`:
  analytic parameters, rate function, and real cut-free dilogarithm
* `Papers.arxiv_2409_10415.one_sub_exp_neg_pos`,
  `Papers.arxiv_2409_10415.one_sub_exp_neg_mul_heightLimit`,
  `Papers.arxiv_2409_10415.heightLimit_pos`, `Papers.arxiv_2409_10415.heightLimit_lt_left`,
  `Papers.arxiv_2409_10415.heightLimit_lt_right`,
  `Papers.arxiv_2409_10415.add_sub_one_lt_heightLimit`,
  `Papers.arxiv_2409_10415.heightLimit_mem_Ioo`,
  `Papers.arxiv_2409_10415.sigmaBeta_pos`, `Papers.arxiv_2409_10415.sigmaBeta_sq`,
  `Papers.arxiv_2409_10415.wParam_pos`, `Papers.arxiv_2409_10415.strictMonoOn_wParam`:
  exponential factorizations and domain bounds
* `Papers.arxiv_2409_10415.polylog_two_eq_neg_integral_log`,
  `Papers.arxiv_2409_10415.realDilog_eq_neg_integral_log`,
  `Papers.arxiv_2409_10415.polylog_two_real_eq_neg_integral_log`,
  `Papers.arxiv_2409_10415.deriv_polylog_two_complex`,
  `Papers.arxiv_2409_10415.hasDerivAt_realDilog`,
  `Papers.arxiv_2409_10415.deriv_realDilog`,
  `Papers.arxiv_2409_10415.deriv_polylog_two_real`,
  `Papers.arxiv_2409_10415.polylog_two_inv_eq`,
  `Papers.arxiv_2409_10415.realDilog_inv_eq`,
  `Papers.arxiv_2409_10415.abel_dilogarithm_identity`,
  `Papers.arxiv_2409_10415.mantel_nine_term_cut_free`,
  `Papers.arxiv_2409_10415.mantel_dilogarithm_identity`:
  Section 2.3 integral representation, derivative, Euler reflection, Abel, and Mantel identities
* `Papers.arxiv_2409_10415.li2_heightLimit_eq`,
  `Papers.arxiv_2409_10415.rateFun_heightLimit_eq_zero`: Lemma 4.5 and vanishing of
  $a_\beta(x, y; h_\beta(x, y))$

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.10415v1`):
* Section 2.3:
  `polylog_two_eq_neg_integral_log`, `realDilog_eq_neg_integral_log`,
  `polylog_two_real_eq_neg_integral_log`, `deriv_polylog_two_complex`, `deriv_realDilog`,
  `deriv_polylog_two_real`, `polylog_two_inv_eq`, `realDilog_inv_eq`,
  `abel_dilogarithm_identity`, `mantel_nine_term_cut_free`, `mantel_dilogarithm_identity`
* Section 4.2: `heightLimit`,
  `rateFun`, `dBeta`, `sigmaBeta`, `sigmaN`
* Lemma 4.5 and Lemma 4.6:
  `li2_heightLimit_eq`, `rateFun_heightLimit_eq_zero`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_10415

open Filter Set Real
open scoped Topology

/-! ### Core Definitions -/

section Definitions

/-- Limiting height function $h_\beta(x, y)$ of the Mallows measure for inverse temperature
$\beta > 0$ and $(x, y) \in (0, 1)^2$. -/
noncomputable def heightLimit (β x y : ℝ) : ℝ :=
  (1 / β) * (Real.log (1 - Real.exp (-β)) -
    Real.log (Real.exp (-β * x) + Real.exp (-β * y) -
      Real.exp (-β * (x + y)) - Real.exp (-β)))

/-- Defining equation for `heightLimit`. -/
theorem heightLimit_def (β x y : ℝ) :
    heightLimit β x y =
      (1 / β) * (Real.log (1 - Real.exp (-β)) -
        Real.log (Real.exp (-β * x) + Real.exp (-β * y) -
          Real.exp (-β * (x + y)) - Real.exp (-β))) :=
  rfl

/-- Log-precision parameter $d_\beta(x, y)$ governing the variance of the Mallows height
function. -/
noncomputable def dBeta (β x y : ℝ) : ℝ :=
  (1 / 2) * Real.log (1 - Real.exp (-β)) -
    (1 / 2) * Real.log (1 - Real.exp (-β * (x - heightLimit β x y))) -
    (1 / 2) * Real.log (1 - Real.exp (-β * (y - heightLimit β x y)))

/-- Defining equation for `dBeta`. -/
theorem dBeta_def (β x y : ℝ) :
    dBeta β x y =
      (1 / 2) * Real.log (1 - Real.exp (-β)) -
        (1 / 2) * Real.log (1 - Real.exp (-β * (x - heightLimit β x y))) -
        (1 / 2) * Real.log (1 - Real.exp (-β * (y - heightLimit β x y))) :=
  rfl

/-- Limiting precision $\sigma_\beta(x, y)$ appearing in the single- and multi-point local
central limit theorems. -/
noncomputable def sigmaBeta (β x y : ℝ) : ℝ :=
  Real.sqrt (β * (1 - Real.exp (-β)) /
    ((1 - Real.exp (-β * (x - heightLimit β x y))) *
      (1 - Real.exp (-β * (y - heightLimit β x y)))))

/-- Defining equation for `sigmaBeta`. -/
theorem sigmaBeta_def (β x y : ℝ) :
    sigmaBeta β x y =
      Real.sqrt (β * (1 - Real.exp (-β)) /
        ((1 - Real.exp (-β * (x - heightLimit β x y))) *
          (1 - Real.exp (-β * (y - heightLimit β x y))))) :=
  rfl

/-- Standard deviation scaling $\sigma_{N,\beta}(x, y) = \sqrt{N} / (\sqrt{\beta} e^{d_\beta(x,y)})$
for the height function of a Mallows permutation of size $N$. -/
noncomputable def sigmaN (N : ℕ) (β x y : ℝ) : ℝ :=
  Real.sqrt N / (Real.sqrt β * Real.exp (dBeta β x y))

/-- Defining equation for `sigmaN`. -/
theorem sigmaN_def (N : ℕ) (β x y : ℝ) :
    sigmaN N β x y = Real.sqrt N / (Real.sqrt β * Real.exp (dBeta β x y)) :=
  rfl

/-- Large deviation rate function $a_\beta(x, y; \delta)$ for the Mallows height function. -/
noncomputable def rateFun (β x y δ : ℝ) : ℝ :=
  (1 / β) * (β ^ 2 * (x - δ) * (y - δ) - Real.pi ^ 2 / 6 +
    MultipleZeta.polylog 2 (Real.exp (-β * δ)) +
    MultipleZeta.polylog 2 (Real.exp (-β * (x - δ))) +
    MultipleZeta.polylog 2 (Real.exp (-β * (y - δ))) +
    MultipleZeta.polylog 2 (Real.exp (-β * (1 - x - y + δ))) +
    MultipleZeta.polylog 2 (Real.exp (-β)) -
    MultipleZeta.polylog 2 (Real.exp (-β * x)) -
    MultipleZeta.polylog 2 (Real.exp (-β * y)) -
    MultipleZeta.polylog 2 (Real.exp (-β * (1 - x))) -
    MultipleZeta.polylog 2 (Real.exp (-β * (1 - y))))

/-- Defining equation for `rateFun`. -/
theorem rateFun_def (β x y δ : ℝ) :
    rateFun β x y δ =
      (1 / β) * (β ^ 2 * (x - δ) * (y - δ) - Real.pi ^ 2 / 6 +
        MultipleZeta.polylog 2 (Real.exp (-β * δ)) +
        MultipleZeta.polylog 2 (Real.exp (-β * (x - δ))) +
        MultipleZeta.polylog 2 (Real.exp (-β * (y - δ))) +
        MultipleZeta.polylog 2 (Real.exp (-β * (1 - x - y + δ))) +
        MultipleZeta.polylog 2 (Real.exp (-β)) -
        MultipleZeta.polylog 2 (Real.exp (-β * x)) -
        MultipleZeta.polylog 2 (Real.exp (-β * y)) -
        MultipleZeta.polylog 2 (Real.exp (-β * (1 - x))) -
        MultipleZeta.polylog 2 (Real.exp (-β * (1 - y)))) :=
  rfl

/-- First derivative formula for $a_\beta(x, y; \delta)$ with respect to $\delta$. -/
noncomputable def rateFunDeriv (β x y δ : ℝ) : ℝ :=
  β * (2 * δ - x - y) - Real.log (1 - Real.exp (-(x - δ) * β)) -
    Real.log (1 - Real.exp (-(y - δ) * β)) + Real.log (1 - Real.exp (-δ * β)) +
    Real.log (1 - Real.exp (-(1 - x - y + δ) * β))

/-- Defining equation for `rateFunDeriv`. -/
theorem rateFunDeriv_def (β x y δ : ℝ) :
    rateFunDeriv β x y δ =
      β * (2 * δ - x - y) - Real.log (1 - Real.exp (-(x - δ) * β)) -
        Real.log (1 - Real.exp (-(y - δ) * β)) + Real.log (1 - Real.exp (-δ * β)) +
        Real.log (1 - Real.exp (-(1 - x - y + δ) * β)) :=
  rfl

/-- Second derivative formula for $a_\beta(x, y; \delta)$ with respect to $\delta$. -/
noncomputable def rateFunSecondDeriv (β x y δ : ℝ) : ℝ :=
  β * (2 + Real.exp (-δ * β) / (1 - Real.exp (-δ * β)) +
    Real.exp (-(x - δ) * β) / (1 - Real.exp (-(x - δ) * β)) +
    Real.exp (-(y - δ) * β) / (1 - Real.exp (-(y - δ) * β)) +
    Real.exp (-(1 - x - y + δ) * β) / (1 - Real.exp (-(1 - x - y + δ) * β)))

/-- Defining equation for `rateFunSecondDeriv`. -/
theorem rateFunSecondDeriv_def (β x y δ : ℝ) :
    rateFunSecondDeriv β x y δ =
      β * (2 + Real.exp (-δ * β) / (1 - Real.exp (-δ * β)) +
        Real.exp (-(x - δ) * β) / (1 - Real.exp (-(x - δ) * β)) +
        Real.exp (-(y - δ) * β) / (1 - Real.exp (-(y - δ) * β)) +
        Real.exp (-(1 - x - y + δ) * β) / (1 - Real.exp (-(1 - x - y + δ) * β))) :=
  rfl

/-- Cross-term coefficient $u_\beta(x, y)$ in the perturbed local central limit theorem. -/
noncomputable def uBeta (β x y : ℝ) : ℝ :=
  (1 - Real.exp (-(1 - x) * β)) /
    ((1 - Real.exp (-(y - heightLimit β x y) * β)) *
      (1 - Real.exp (-(1 - x - y + heightLimit β x y) * β)))

/-- Defining equation for `uBeta`. -/
theorem uBeta_def (β x y : ℝ) :
    uBeta β x y =
      (1 - Real.exp (-(1 - x) * β)) /
        ((1 - Real.exp (-(y - heightLimit β x y) * β)) *
          (1 - Real.exp (-(1 - x - y + heightLimit β x y) * β))) :=
  rfl

/-- Quadratic perturbation coefficient $v_\beta(x, y)$ in the perturbed local central limit
theorem. -/
noncomputable def vBeta (β x y : ℝ) : ℝ :=
  (Real.exp (-β * y) * (1 - Real.exp (-β)) * (1 - Real.exp (-β * x))) /
    (Real.exp (-β * x) * (1 - Real.exp (-β * y)) *
      (1 - Real.exp (-β * (1 - x))) * (1 - Real.exp (-β * (1 - y))))

/-- Defining equation for `vBeta`. -/
theorem vBeta_def (β x y : ℝ) :
    vBeta β x y =
      (Real.exp (-β * y) * (1 - Real.exp (-β)) * (1 - Real.exp (-β * x))) /
        (Real.exp (-β * x) * (1 - Real.exp (-β * y)) *
          (1 - Real.exp (-β * (1 - x))) * (1 - Real.exp (-β * (1 - y)))) :=
  rfl

/-- Conditional mean shift $\mu_\beta(x, y; \gamma)$ in the perturbed local central limit
theorem. -/
noncomputable def muBeta (β x y γ : ℝ) : ℝ :=
  Real.sqrt (β * vBeta β x y) / sigmaBeta β x y * γ

/-- Defining equation for `muBeta`. -/
theorem muBeta_def (β x y γ : ℝ) :
    muBeta β x y γ = Real.sqrt (β * vBeta β x y) / sigmaBeta β x y * γ :=
  rfl

/-- Strictly positive, strictly increasing profile
$w_\beta(y) = (e^{-\beta(1-y)} - e^{-\beta}) / (1 - e^{-\beta(1-y)})$ governing the multi-point
covariance matrix. -/
noncomputable def wParam (β y : ℝ) : ℝ :=
  (Real.exp (-β * (1 - y)) - Real.exp (-β)) / (1 - Real.exp (-β * (1 - y)))

/-- Defining equation for `wParam`. -/
theorem wParam_def (β y : ℝ) :
    wParam β y = (Real.exp (-β * (1 - y)) - Real.exp (-β)) / (1 - Real.exp (-β * (1 - y))) :=
  rfl

/-- Symmetry of the limiting height function: $h_\beta(x, y) = h_\beta(y, x)$. -/
theorem heightLimit_symm (β x y : ℝ) : heightLimit β x y = heightLimit β y x := by
  simp only [heightLimit_def]
  ring_nf

/-- Symmetry of $d_\beta(x, y) = d_\beta(y, x)$. -/
theorem dBeta_symm (β x y : ℝ) : dBeta β x y = dBeta β y x := by
  simp only [dBeta_def, heightLimit_symm β x y]
  ring

/-- Symmetry of $\sigma_\beta(x, y) = \sigma_\beta(y, x)$. -/
theorem sigmaBeta_symm (β x y : ℝ) : sigmaBeta β x y = sigmaBeta β y x := by
  simp only [sigmaBeta_def, heightLimit_symm β x y]
  ring_nf

/-- Symmetry of $\sigma_{N,\beta}(x, y) = \sigma_{N,\beta}(y, x)$. -/
theorem sigmaN_symm (N : ℕ) (β x y : ℝ) : sigmaN N β x y = sigmaN N β y x := by
  simp only [sigmaN_def, dBeta_symm]

/-- Symmetry of the rate function $a_\beta(x, y; \delta) = a_\beta(y, x; \delta)$. -/
theorem rateFun_symm (β x y δ : ℝ) : rateFun β x y δ = rateFun β y x δ := by
  simp only [rateFun_def]
  have h1 : 1 - x - y + δ = 1 - y - x + δ := by ring
  rw [h1]
  ring

end Definitions

/-! ### Fundamental Exponential Factorizations and Domain Bounds -/

section DomainBounds

/-- Positivity of $1 - e^{-t}$ for $t > 0$. -/
theorem one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) := by
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]

/-- Positivity of the denominator
$e^{-\beta x} + e^{-\beta y} - e^{-\beta(x+y)} - e^{-\beta}$ appearing in $h_\beta(x, y)$
for $\beta > 0$ and $x, y \in (0, 1)$. -/
theorem heightLimit_denom_pos {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < Real.exp (-β * x) + Real.exp (-β * y) - Real.exp (-β * (x + y)) - Real.exp (-β) := by
  have h1 : Real.exp (-β * (x + y)) = Real.exp (-β * x) * Real.exp (-β * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfact : Real.exp (-β * x) + Real.exp (-β * y) -
        Real.exp (-β * (x + y)) - Real.exp (-β) =
      (1 - Real.exp (-β * x)) * (Real.exp (-β * y) - Real.exp (-β)) +
        Real.exp (-β * x) * (1 - Real.exp (-β)) := by
    rw [h1]; ring
  rw [hfact]
  have ha : 0 < 1 - Real.exp (-β * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.1]))
  have hb : 0 < Real.exp (-β * y) - Real.exp (-β) := by
    have : -β < -β * y := by nlinarith [hy.2]
    linarith [Real.exp_lt_exp.mpr this]
  have hc : 0 < Real.exp (-β * x) := Real.exp_pos _
  have hd : 0 < 1 - Real.exp (-β) := one_sub_exp_neg_pos hβ
  positivity

/-- Explicit formula for $e^{-\beta h_\beta(x, y)}$. -/
theorem exp_neg_mul_heightLimit {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-β * heightLimit β x y) =
      (Real.exp (-β * x) + Real.exp (-β * y) - Real.exp (-β * (x + y)) - Real.exp (-β)) /
        (1 - Real.exp (-β)) := by
  have hden := heightLimit_denom_pos hβ hx hy
  have h1β := one_sub_exp_neg_pos hβ
  have hexp : -β * heightLimit β x y =
      Real.log (Real.exp (-β * x) + Real.exp (-β * y) -
        Real.exp (-β * (x + y)) - Real.exp (-β)) - Real.log (1 - Real.exp (-β)) := by
    rw [heightLimit_def]
    field_simp [hβ.ne']
    ring
  rw [hexp, Real.exp_sub, Real.exp_log hden, Real.exp_log h1β]

/-- Key factorization $(1 - e^{-\beta})(1 - e^{-\beta h_\beta(x, y)}) =
(1 - e^{-\beta x})(1 - e^{-\beta y})$. -/
theorem one_sub_exp_neg_mul_heightLimit {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    1 - Real.exp (-β * heightLimit β x y) =
      (1 - Real.exp (-β * x)) * (1 - Real.exp (-β * y)) / (1 - Real.exp (-β)) := by
  rw [exp_neg_mul_heightLimit hβ hx hy]
  have h1β : 1 - Real.exp (-β) ≠ 0 := (one_sub_exp_neg_pos hβ).ne'
  have hxy : Real.exp (-β * (x + y)) = Real.exp (-β * x) * Real.exp (-β * y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hxy]
  field_simp [h1β]
  ring

/-- Explicit formula for $1 - e^{-\beta (x - h_\beta(x, y))}$. -/
theorem one_sub_exp_neg_mul_sub_left {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    1 - Real.exp (-β * (x - heightLimit β x y)) =
      (1 - Real.exp (-β * x)) * (1 - Real.exp (-β * (1 - y))) * Real.exp (-β * y) /
        (Real.exp (-β * x) + Real.exp (-β * y) - Real.exp (-β * (x + y)) - Real.exp (-β)) := by
  have hden := heightLimit_denom_pos hβ hx hy
  have h1β := one_sub_exp_neg_pos hβ
  have heh : Real.exp (-β * (x - heightLimit β x y)) =
      Real.exp (-β * x) / Real.exp (-β * heightLimit β x y) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [heh, exp_neg_mul_heightLimit hβ hx hy, div_div_eq_mul_div, one_sub_div hden.ne']
  congr 1
  have hxy : Real.exp (-β * (x + y)) = Real.exp (-β * x) * Real.exp (-β * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1y : Real.exp (-β * (1 - y)) * Real.exp (-β * y) = Real.exp (-β) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination -hxy + h1y - Real.exp (-β * x) * h1y

/-- Explicit formula for $1 - e^{-\beta (y - h_\beta(x, y))}$. -/
theorem one_sub_exp_neg_mul_sub_right {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    1 - Real.exp (-β * (y - heightLimit β x y)) =
      (1 - Real.exp (-β * (1 - x))) * (1 - Real.exp (-β * y)) * Real.exp (-β * x) /
        (Real.exp (-β * x) + Real.exp (-β * y) - Real.exp (-β * (x + y)) - Real.exp (-β)) := by
  rw [heightLimit_symm β x y, one_sub_exp_neg_mul_sub_left hβ hy hx]
  have h1 : x + y = y + x := add_comm x y
  rw [h1]
  ring

/-- Explicit formula for $1 - e^{-\beta (1 - x - y + h_\beta(x, y))}$. -/
theorem one_sub_exp_neg_mul_complement {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    1 - Real.exp (-β * (1 - x - y + heightLimit β x y)) =
      (1 - Real.exp (-β * (1 - x))) * (1 - Real.exp (-β * (1 - y))) / (1 - Real.exp (-β)) := by
  have h1β := one_sub_exp_neg_pos hβ
  have hec : Real.exp (-β * (1 - x - y + heightLimit β x y)) =
      Real.exp (-β * (1 - x - y)) * Real.exp (-β * heightLimit β x y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hec, exp_neg_mul_heightLimit hβ hx hy]
  have h1 : Real.exp (-(β * (1 - x - y))) * Real.exp (-(β * x)) =
      Real.exp (-(β * (1 - y))) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(β * (1 - x - y))) * Real.exp (-(β * y)) =
      Real.exp (-(β * (1 - x))) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(β * (1 - x - y))) * Real.exp (-(β * (x + y))) = Real.exp (-β) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-(β * (1 - x - y))) * Real.exp (-β) =
      Real.exp (-(β * (1 - x))) * Real.exp (-(β * (1 - y))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  field_simp [h1β.ne']
  linear_combination -h1 - h2 + h3 + h4

/-- Strict positivity of the limiting height: $0 < h_\beta(x, y)$. -/
theorem heightLimit_pos {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < heightLimit β x y := by
  have hpos : 0 < 1 - Real.exp (-β * heightLimit β x y) := by
    rw [one_sub_exp_neg_mul_heightLimit hβ hx hy]
    have hx' : 0 < 1 - Real.exp (-β * x) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.1]))
    have hy' : 0 < 1 - Real.exp (-β * y) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hy.1]))
    have hβ' : 0 < 1 - Real.exp (-β) := one_sub_exp_neg_pos hβ
    positivity
  have hlt : -β * heightLimit β x y < 0 := Real.exp_lt_one_iff.mp (by linarith)
  nlinarith

/-- Strict upper bound $h_\beta(x, y) < x$. -/
theorem heightLimit_lt_left {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : heightLimit β x y < x := by
  have hpos : 0 < 1 - Real.exp (-β * (x - heightLimit β x y)) := by
    rw [one_sub_exp_neg_mul_sub_left hβ hx hy]
    have hx' : 0 < 1 - Real.exp (-β * x) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.1]))
    have hy' : 0 < 1 - Real.exp (-β * (1 - y)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hy.2]))
    have hden := heightLimit_denom_pos hβ hx hy
    positivity
  have hlt : -β * (x - heightLimit β x y) < 0 := Real.exp_lt_one_iff.mp (by linarith)
  nlinarith

/-- Strict upper bound $h_\beta(x, y) < y$. -/
theorem heightLimit_lt_right {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : heightLimit β x y < y := by
  rw [heightLimit_symm]
  exact heightLimit_lt_left hβ hy hx

/-- Strict lower bound $x + y - 1 < h_\beta(x, y)$. -/
theorem add_sub_one_lt_heightLimit {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : x + y - 1 < heightLimit β x y := by
  have hpos : 0 < 1 - Real.exp (-β * (1 - x - y + heightLimit β x y)) := by
    rw [one_sub_exp_neg_mul_complement hβ hx hy]
    have hx' : 0 < 1 - Real.exp (-β * (1 - x)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.2]))
    have hy' : 0 < 1 - Real.exp (-β * (1 - y)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hy.2]))
    have hβ' : 0 < 1 - Real.exp (-β) := one_sub_exp_neg_pos hβ
    positivity
  have hlt : -β * (1 - x - y + heightLimit β x y) < 0 := Real.exp_lt_one_iff.mp (by linarith)
  nlinarith

/-- The limiting height lies in the open admissible interval
$(\max(x + y - 1, 0), \min(x, y))$. -/
theorem heightLimit_mem_Ioo {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    heightLimit β x y ∈ Ioo (max (x + y - 1) 0) (min x y) :=
  ⟨max_lt (add_sub_one_lt_heightLimit hβ hx hy) (heightLimit_pos hβ hx hy),
    lt_min (heightLimit_lt_left hβ hx hy) (heightLimit_lt_right hβ hx hy)⟩

/-- Positivity of $\sigma_\beta(x, y)$ for $\beta > 0$ and $x, y \in (0, 1)$. -/
theorem sigmaBeta_pos {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < sigmaBeta β x y := by
  rw [sigmaBeta_def]
  have h1β := one_sub_exp_neg_pos hβ
  have hxh : 0 < 1 - Real.exp (-β * (x - heightLimit β x y)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [heightLimit_lt_left hβ hx hy]))
  have hyh : 0 < 1 - Real.exp (-β * (y - heightLimit β x y)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [heightLimit_lt_right hβ hx hy]))
  exact Real.sqrt_pos.mpr (by positivity)

/-- Squared precision identity $\sigma_\beta(x, y)^2 = \beta e^{2 d_\beta(x, y)}$. -/
theorem sigmaBeta_sq {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    sigmaBeta β x y ^ 2 = β * Real.exp (2 * dBeta β x y) := by
  have h1β := one_sub_exp_neg_pos hβ
  have hxh : 0 < 1 - Real.exp (-β * (x - heightLimit β x y)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [heightLimit_lt_left hβ hx hy]))
  have hyh : 0 < 1 - Real.exp (-β * (y - heightLimit β x y)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [heightLimit_lt_right hβ hx hy]))
  rw [sigmaBeta_def, Real.sq_sqrt (by positivity), dBeta_def]
  have h2d : 2 * ((1 / 2) * Real.log (1 - Real.exp (-β)) -
      (1 / 2) * Real.log (1 - Real.exp (-β * (x - heightLimit β x y))) -
      (1 / 2) * Real.log (1 - Real.exp (-β * (y - heightLimit β x y)))) =
      Real.log (1 - Real.exp (-β)) -
        Real.log (1 - Real.exp (-β * (x - heightLimit β x y))) -
        Real.log (1 - Real.exp (-β * (y - heightLimit β x y))) := by ring
  rw [h2d, Real.exp_sub, Real.exp_sub, Real.exp_log h1β, Real.exp_log hxh, Real.exp_log hyh]
  field_simp [hxh.ne', hyh.ne']

/-- Relation $\sigma_\beta(x, y) = \sqrt{\beta} e^{d_\beta(x, y)}$. -/
theorem sigmaBeta_eq_sqrt_mul_exp_dBeta {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    sigmaBeta β x y = Real.sqrt β * Real.exp (dBeta β x y) := by
  have hsq := sigmaBeta_sq hβ hx hy
  have hpos1 := sigmaBeta_pos hβ hx hy
  have hpos2 : 0 < Real.sqrt β * Real.exp (dBeta β x y) := by positivity
  have hsq2 : (Real.sqrt β * Real.exp (dBeta β x y)) ^ 2 = β * Real.exp (2 * dBeta β x y) := by
    rw [mul_pow, Real.sq_sqrt hβ.le, ← Real.exp_nat_mul]
    norm_num
  nlinarith

/-- Positivity of $\sigma_{N,\beta}(x, y)$ for $N > 0$, $\beta > 0$, and $x, y \in (0, 1)$. -/
theorem sigmaN_pos {N : ℕ} (hN : 0 < N) {β x y : ℝ} (hβ : 0 < β) :
    0 < sigmaN N β x y := by
  rw [sigmaN_def]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  positivity

/-- Identity $\sigma_{N,\beta}(x, y) = \sqrt{N} / \sigma_\beta(x, y)$. -/
theorem sigmaN_eq_sqrt_div_sigmaBeta (N : ℕ) {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    sigmaN N β x y = Real.sqrt N / sigmaBeta β x y := by
  rw [sigmaN_def, sigmaBeta_eq_sqrt_mul_exp_dBeta hβ hx hy]

/-- Strict positivity of $w_\beta(y)$ for $\beta > 0$ and $y \in (0, 1)$. -/
theorem wParam_pos {β y : ℝ} (hβ : 0 < β) (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < wParam β y := by
  rw [wParam_def]
  have hnum : 0 < Real.exp (-β * (1 - y)) - Real.exp (-β) := by
    have : -β < -β * (1 - y) := by nlinarith [hy.1]
    linarith [Real.exp_lt_exp.mpr this]
  have hden : 0 < 1 - Real.exp (-β * (1 - y)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hy.2]))
  exact div_pos hnum hden

/-- Strict monotonicity of $w_\beta$ on $(0, 1)$ for $\beta > 0$. -/
theorem strictMonoOn_wParam {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (wParam β) (Ioo (0 : ℝ) 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [wParam_def, wParam_def]
  have hd1 : 0 < 1 - Real.exp (-β * (1 - y₁)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hy₁.2]))
  have hd2 : 0 < 1 - Real.exp (-β * (1 - y₂)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hy₂.2]))
  rw [div_lt_div_iff₀ hd1 hd2]
  have hexp : Real.exp (-β * (1 - y₁)) < Real.exp (-β * (1 - y₂)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have h1β : 0 < 1 - Real.exp (-β) := one_sub_exp_neg_pos hβ
  nlinarith

/-- Strict inequality $w_\beta(y_1) < w_\beta(y_2)$ for $0 < y_1 < y_2 < 1$ and $\beta > 0$. -/
theorem wParam_lt_of_lt {β y₁ y₂ : ℝ} (hβ : 0 < β) (hy₁ : y₁ ∈ Ioo (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Ioo (0 : ℝ) 1) (hlt : y₁ < y₂) : wParam β y₁ < wParam β y₂ :=
  strictMonoOn_wParam hβ hy₁ hy₂ hlt

end DomainBounds

/-! ### Dilogarithm Integral Representation, Derivative, and Euler Reflection -/

section Section23

/-- Real-valued dilogarithm $\mathrm{Li}_2(x) = \mathrm{Re}\,\mathrm{Li}_2(x)$ defined on the
real line, analytic on $(-\infty, 1)$ and continuous on $(-\infty, 1]$. -/
noncomputable def realDilog (x : ℝ) : ℝ :=
  (TauCeti.Polylog.polylog 2 (x : ℂ)).re

/-- Defining equation for `realDilog`. -/
theorem realDilog_def (x : ℝ) : realDilog x = (TauCeti.Polylog.polylog 2 (x : ℂ)).re :=
  rfl

/-- On $[-1, 1]$, `realDilog` agrees with the power-series dilogarithm `MultipleZeta.polylog 2`. -/
theorem realDilog_eq_polylog_two {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    realDilog x = MultipleZeta.polylog 2 x := by
  have habs : |x| ≤ 1 := abs_le.mpr hx
  have hnorm : ‖(x : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using habs
  have h1 := TauCeti.Polylog.hasSum_polylog_two hnorm
  have h2 := Complex.ofRealCLM.hasSum
    (MultipleZeta.hasSum_polylog_of_abs_le_one (k := 2) le_rfl habs)
  have hfun : (fun n : ℕ ↦ (x : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2)) =
      (fun n : ℕ ↦ Complex.ofRealCLM (x ^ (n + 1) / ((n + 1 : ℝ) ^ 2))) := by
    ext n; simp [Complex.ofRealCLM]
  rw [hfun] at h1
  simpa [realDilog_def, Complex.ofRealCLM] using congrArg Complex.re (h1.unique h2)

/-- Value of `realDilog` at $0$. -/
@[simp] theorem realDilog_zero : realDilog 0 = 0 := by
  rw [realDilog_eq_polylog_two ⟨by norm_num, by norm_num⟩, MultipleZeta.polylog_two_zero]

/-- Value of `realDilog` at $1$: $\mathrm{Li}_2(1) = \pi^2 / 6$. -/
@[simp] theorem realDilog_one : realDilog 1 = Real.pi ^ 2 / 6 := by
  rw [realDilog_eq_polylog_two ⟨by norm_num, le_rfl⟩, MultipleZeta.polylog_two_one]

/-- Continuity of `realDilog` on $(-\infty, 1]$. -/
theorem continuousOn_realDilog : ContinuousOn realDilog (Iic 1) := by
  intro x hx
  rcases lt_or_eq_of_le hx with hlt | rfl
  · have hopen : IsOpen {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
    have hslit : 1 - (x : ℂ) ∈ Complex.slitPlane := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]; linarith
    have hc : ContinuousAt (TauCeti.Polylog.polylog 2) (x : ℂ) :=
      TauCeti.Polylog.continuousOn_polylog_two_slit.continuousAt (hopen.mem_nhds hslit)
    exact (Complex.continuous_re.continuousAt.comp
      (hc.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  · have hc : ContinuousWithinAt (MultipleZeta.polylog 2) (Icc (-1 : ℝ) 1) 1 :=
      MultipleZeta.continuousOn_polylog_of_two_le le_rfl 1 ⟨by norm_num, le_rfl⟩
    have hmem : Icc (-1 : ℝ) 1 ∈ 𝓝[≤] (1 : ℝ) := Icc_mem_nhdsLE (by norm_num)
    have hc' : ContinuousWithinAt (MultipleZeta.polylog 2) (Iic 1) 1 :=
      hc.mono_of_mem_nhdsWithin hmem
    refine hc'.congr_of_eventuallyEq ?_ (realDilog_eq_polylog_two ⟨by norm_num, le_rfl⟩)
    filter_upwards [hmem] with y hy using realDilog_eq_polylog_two hy

/-- Complex integral representation of the dilogarithm:
$\mathrm{Li}_2(z) = -\int_0^1 \frac{\log(1 - tz)}{t}\,dt$. -/
theorem polylog_two_eq_neg_integral_log (z : ℂ) :
    TauCeti.Polylog.polylog 2 z =
      -∫ t : ℝ in (0 : ℝ)..1, Complex.log (1 - (t : ℂ) * z) / (t : ℂ) := by
  rw [TauCeti.Polylog.polylog_two_eq_integral z, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- Real interval integral representation of the dilogarithm on $(-\infty, 1]$:
$\mathrm{Li}_2(z) = -\int_0^z \frac{\ln(1 - t)}{t}\,dt$. -/
theorem realDilog_eq_neg_integral_log {z : ℝ} (hz : z ≤ 1) :
    realDilog z = -∫ t : ℝ in (0 : ℝ)..z, Real.log (1 - t) / t := by
  have hunit : realDilog z = -∫ t : ℝ in (0 : ℝ)..1, Real.log (1 - t * z) / t := by
    have hcongr : EqOn (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * (z : ℂ))) / (t : ℂ))
        (fun t : ℝ ↦ (((-Real.log (1 - t * z) / t) : ℝ) : ℂ)) (uIcc 0 1) := by
      intro t ht
      dsimp only
      rw [uIcc_of_le zero_le_one] at ht
      have htz : t * z ≤ 1 := by
        rcases le_or_gt z 0 with hz0 | hz0
        · exact (mul_nonpos_of_nonneg_of_nonpos ht.1 hz0).trans zero_le_one
        · nlinarith [ht.1, ht.2, hz]
      have hsub : 0 ≤ 1 - t * z := sub_nonneg.mpr htz
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_log hsub]
      push_cast; ring
    rw [realDilog_def, TauCeti.Polylog.polylog_two_eq_integral,
      intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal,
      Complex.ofReal_re, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · rw [hunit]
    congr 1
    have hcomp := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
      (fun u : ℝ ↦ Real.log (1 - u) / u) hz0
    simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
    have hmul : ∫ u : ℝ in (0 : ℝ)..z, Real.log (1 - u) / u =
        ∫ t : ℝ in (0 : ℝ)..1, z * (Real.log (1 - t * z) / (t * z)) := by
      rw [intervalIntegral.integral_const_mul, hcomp, mul_inv_cancel_left₀ hz0]
    rw [hmul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [eq_comm, ← mul_div_assoc, mul_comm t z, mul_div_mul_left _ _ hz0]

/-- Real interval integral representation of `MultipleZeta.polylog 2` on $[-1, 1]$:
$\mathrm{Li}_2(z) = -\int_0^z \frac{\ln(1 - t)}{t}\,dt$. -/
theorem polylog_two_real_eq_neg_integral_log {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    MultipleZeta.polylog 2 z = -∫ t : ℝ in (0 : ℝ)..z, Real.log (1 - t) / t := by
  rw [← realDilog_eq_polylog_two hz, realDilog_eq_neg_integral_log hz.2]

/-- Complex derivative of the dilogarithm away from $[1, +\infty)$ and $0$:
$\frac{d}{dz}\mathrm{Li}_2(z) = -\frac{\log(1 - z)}{z}$. -/
theorem deriv_polylog_two_complex {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) (hz0 : z ≠ 0) :
    deriv (TauCeti.Polylog.polylog 2) z = -Complex.log (1 - z) / z :=
  (TauCeti.Polylog.hasDerivAt_polylog_two hz hz0).deriv

/-- Derivative of `realDilog` on $(-\infty, 1) \setminus \{0\}$:
$\mathrm{Li}_2'(x) = -\frac{\ln(1 - x)}{x}$. -/
theorem hasDerivAt_realDilog {x : ℝ} (hx : x < 1) (hx0 : x ≠ 0) :
    HasDerivAt realDilog (-Real.log (1 - x) / x) x := by
  have hslit : 1 - (x : ℂ) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]; linarith
  have hc := TauCeti.Polylog.hasDerivAt_polylog_two hslit (Complex.ofReal_ne_zero.mpr hx0)
  have hcomp : HasDerivAt (fun t : ℝ ↦ TauCeti.Polylog.polylog 2 (t : ℂ))
      (-Complex.log (1 - (x : ℂ)) / (x : ℂ) * 1) x :=
    hc.comp x Complex.ofRealCLM.hasDerivAt
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcomp).congr_deriv ?_
  have hsub : 0 ≤ 1 - x := by linarith
  rw [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log hsub,
    ← Complex.ofReal_neg, ← Complex.ofReal_div]
  simp [Complex.reCLM]

/-- Explicit `deriv` formula for `realDilog` on $(-\infty, 1) \setminus \{0\}$. -/
theorem deriv_realDilog {x : ℝ} (hx : x < 1) (hx0 : x ≠ 0) :
    deriv realDilog x = -Real.log (1 - x) / x :=
  (hasDerivAt_realDilog hx hx0).deriv

/-- Explicit `deriv` formula for `MultipleZeta.polylog 2` on $(-1, 1) \setminus \{0\}$. -/
theorem deriv_polylog_two_real {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    deriv (MultipleZeta.polylog 2) x = -Real.log (1 - x) / x :=
  (MultipleZeta.hasDerivAt_polylog_two hx0 (abs_lt.mpr hx)).deriv

/-- Euler's complex dilogarithm reflection formula:
$\mathrm{Li}_2(1/z) = -\mathrm{Li}_2(z) - \frac{\pi^2}{6} - \frac{1}{2}\log^2(-z)$
for $-z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem polylog_two_inv_eq {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    TauCeti.Polylog.polylog 2 z⁻¹ =
      -TauCeti.Polylog.polylog 2 z - (Real.pi ^ 2 / 6 : ℂ) -
        (1 / 2 : ℂ) * Complex.log (-z) ^ 2 := by
  linear_combination TauCeti.Polylog.polylog_two_add_polylog_two_inv hz

/-- Euler's real cut-free dilogarithm reflection formula for $x < 0$:
$\mathrm{Li}_2(1/x) = -\mathrm{Li}_2(x) - \frac{\pi^2}{6} - \frac{1}{2}\ln^2(-x)$. -/
theorem realDilog_inv_eq {x : ℝ} (hx : x < 0) :
    realDilog x⁻¹ = -realDilog x - Real.pi ^ 2 / 6 - (1 / 2) * Real.log (-x) ^ 2 := by
  have hslit : -(x : ℂ) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_neg, Complex.ofReal_mem_slitPlane]; linarith
  have h := polylog_two_inv_eq hslit
  have hlog : (1 / 2 : ℂ) * Complex.log (-(x : ℂ)) ^ 2 =
      (((1 / 2) * Real.log (-x) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_log (by linarith)]
    push_cast; ring
  rw [← Complex.ofReal_inv, hlog] at h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, ← Complex.ofReal_pow,
    Complex.ofReal_re, ← realDilog_def] at hre
  exact hre

end Section23

/-! ### Abel's Five-Term and Mantel's Nine-Term Dilogarithm Identities -/

section MantelIdentity

private lemma hasDerivAt_polylog_comp {g : ℝ → ℝ} {g' x : ℝ}
    (hg : HasDerivAt g g' x) (hg0 : g x ≠ 0) (hg_abs : |g x| < 1) :
    HasDerivAt (fun t : ℝ ↦ MultipleZeta.polylog 2 (g t))
      (-Real.log (1 - g x) / g x * g') x :=
  (MultipleZeta.hasDerivAt_polylog_two hg0 hg_abs).comp x hg

private lemma abel_arg1_mem_Ioo {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    u * (1 - v) / (1 - u * v) ∈ Ioo (0 : ℝ) 1 := by
  have huv1 : 0 < 1 - u * v := by nlinarith [hu.1, hu.2, hv.1, hv.2]
  refine ⟨div_pos (mul_pos hu.1 (sub_pos.mpr hv.2)) huv1, (div_lt_one huv1).mpr ?_⟩
  nlinarith [hu.2]

private lemma abel_arg2_mem_Ioo {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    v * (1 - u) / (1 - u * v) ∈ Ioo (0 : ℝ) 1 := by
  simpa only [mul_comm v u] using abel_arg1_mem_Ioo hv hu

/-- Abel's five-term dilogarithm identity on $(0, 1)^2$:
$$\mathrm{Li}_2(u) + \mathrm{Li}_2(v) - \mathrm{Li}_2(uv) -
\mathrm{Li}_2\!\left(\frac{u(1-v)}{1-uv}\right) - \mathrm{Li}_2\!\left(\frac{v(1-u)}{1-uv}\right) =
\log\!\left(\frac{1-u}{1-uv}\right)\log\!\left(\frac{1-v}{1-uv}\right).$$ -/
theorem abel_dilogarithm_identity {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    MultipleZeta.polylog 2 u + MultipleZeta.polylog 2 v -
      MultipleZeta.polylog 2 (u * v) -
      MultipleZeta.polylog 2 (u * (1 - v) / (1 - u * v)) -
      MultipleZeta.polylog 2 (v * (1 - u) / (1 - u * v)) =
    Real.log ((1 - u) / (1 - u * v)) * Real.log ((1 - v) / (1 - u * v)) := by
  let f : ℝ → ℝ := fun t ↦
    MultipleZeta.polylog 2 t + MultipleZeta.polylog 2 v -
    MultipleZeta.polylog 2 (t * v) -
    MultipleZeta.polylog 2 (t * (1 - v) / (1 - t * v)) -
    MultipleZeta.polylog 2 (v * (1 - t) / (1 - t * v)) -
    Real.log ((1 - t) / (1 - t * v)) * Real.log ((1 - v) / (1 - t * v))
  have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hv0 : v ≠ 0 := hv.1.ne'
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1v : 0 < 1 - v := sub_pos.mpr hv.2
    have htv0 : 0 < t * v := mul_pos ht.1 hv.1
    have htv1 : t * v < 1 := by nlinarith [ht.1, ht.2, hv.1, hv.2]
    have h1tv : 0 < 1 - t * v := sub_pos.mpr htv1
    have ha1 := abel_arg1_mem_Ioo ht hv
    have ha2 := abel_arg2_mem_Ioo ht hv
    have hd1 : HasDerivAt (MultipleZeta.polylog 2) (-Real.log (1 - t) / t) t :=
      MultipleZeta.hasDerivAt_polylog_two ht0 (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)
    have hd2 : HasDerivAt (fun _ : ℝ ↦ MultipleZeta.polylog 2 v) 0 t := hasDerivAt_const t _
    have hmul : HasDerivAt (fun s : ℝ ↦ s * v) (1 * v) t := (hasDerivAt_id t).mul_const v
    have hd3 := hasDerivAt_polylog_comp hmul htv0.ne'
      (abs_lt.mpr ⟨by linarith, htv1⟩)
    have hg1 : HasDerivAt (fun s : ℝ ↦ s * (1 - v) / (1 - s * v))
        (((1 * (1 - v)) * (1 - t * v) - (t * (1 - v)) * (0 - 1 * v)) / (1 - t * v) ^ 2) t :=
      ((hasDerivAt_id t).mul_const (1 - v)).fun_div
        ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).mul_const v)) h1tv.ne'
    have hd4 := hasDerivAt_polylog_comp hg1 ha1.1.ne'
      (abs_lt.mpr ⟨by linarith [ha1.1], ha1.2⟩)
    have hg2 : HasDerivAt (fun s : ℝ ↦ v * (1 - s) / (1 - s * v))
        (((v * (0 - 1)) * (1 - t * v) - (v * (1 - t)) * (0 - 1 * v)) / (1 - t * v) ^ 2) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).const_mul v).fun_div
        ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).mul_const v)) h1tv.ne'
    have hd5 := hasDerivAt_polylog_comp hg2 ha2.1.ne'
      (abs_lt.mpr ⟨by linarith [ha2.1], ha2.2⟩)
    have hq1 : HasDerivAt (fun s : ℝ ↦ (1 - s) / (1 - s * v))
        (((0 - 1) * (1 - t * v) - (1 - t) * (0 - 1 * v)) / (1 - t * v) ^ 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_div
        ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).mul_const v)) h1tv.ne'
    have hq2 : HasDerivAt (fun s : ℝ ↦ (1 - v) / (1 - s * v))
        ((0 * (1 - t * v) - (1 - v) * (0 - 1 * v)) / (1 - t * v) ^ 2) t :=
      (hasDerivAt_const t (1 - v)).fun_div
        ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).mul_const v)) h1tv.ne'
    have hl1 := hq1.log (div_pos h1t h1tv).ne'
    have hl2 := hq2.log (div_pos h1v h1tv).ne'
    have hd6 := hl1.fun_mul hl2
    refine (((((hd1.fun_add hd2).fun_sub hd3).fun_sub hd4).fun_sub hd5).fun_sub
      hd6).congr_deriv ?_
    have h1g1 : 1 - t * (1 - v) / (1 - t * v) = (1 - t) / (1 - t * v) := by
      rw [sub_div' h1tv.ne']; ring
    have h1g2 : 1 - v * (1 - t) / (1 - t * v) = (1 - v) / (1 - t * v) := by
      rw [sub_div' h1tv.ne']; ring
    rw [h1g1, h1g2, Real.log_div h1t.ne' h1tv.ne', Real.log_div h1v.ne' h1tv.ne']
    field_simp [ht0, hv0, h1t.ne', h1v.ne', h1tv.ne']
    ring
  have hf_const : ∀ t ∈ Ioo (0 : ℝ) 1, f t = f u := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hf_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hf_deriv s hs).deriv) ht hu
  have hlim_const : Tendsto f (𝓝[>] 0) (𝓝 (f u)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (hf_const t ht).symm
  have hcont : ContinuousOn (MultipleZeta.polylog 2) (Icc (-1) 1) :=
    MultipleZeta.continuousOn_polylog_of_two_le le_rfl
  have hcomp_lim : ∀ (g : ℝ → ℝ) (y₀ : ℝ), ContinuousAt g 0 → g 0 = y₀ → y₀ ∈ Ioo (-1 : ℝ) 1 →
      Tendsto (fun t ↦ MultipleZeta.polylog 2 (g t)) (𝓝[>] 0) (𝓝 (MultipleZeta.polylog 2 y₀)) := by
    intro g y₀ hg hgy hy_mem
    have h0 : ContinuousAt (MultipleZeta.polylog 2) (g 0) := by
      rw [hgy]
      exact hcont.continuousAt (Icc_mem_nhds hy_mem.1 hy_mem.2)
    have hcomp : ContinuousAt (fun t ↦ MultipleZeta.polylog 2 (g t)) 0 := h0.comp hg
    simpa only [hgy] using hcomp.tendsto.mono_left nhdsWithin_le_nhds
  have hl1 : Tendsto (fun t ↦ MultipleZeta.polylog 2 t) (𝓝[>] 0) (𝓝 0) := by
    simpa [MultipleZeta.polylog_two_zero] using
      hcomp_lim id 0 continuous_id.continuousAt rfl ⟨by norm_num, by norm_num⟩
  have hl2 : Tendsto (fun t ↦ MultipleZeta.polylog 2 (t * v)) (𝓝[>] 0) (𝓝 0) := by
    simpa [MultipleZeta.polylog_two_zero] using
      hcomp_lim (fun t ↦ t * v) 0 (continuous_id.mul continuous_const).continuousAt (zero_mul v)
        ⟨by norm_num, by norm_num⟩
  have hl3 : Tendsto (fun t ↦ MultipleZeta.polylog 2 (t * (1 - v) / (1 - t * v)))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t * (1 - v) / (1 - t * v)) 0 :=
      ((continuous_id.mul continuous_const).continuousAt).div
        ((continuous_const.sub (continuous_id.mul continuous_const)).continuousAt) (by norm_num)
    simpa [MultipleZeta.polylog_two_zero] using
      hcomp_lim _ 0 hc (by simp) ⟨by norm_num, by norm_num⟩
  have hl4 : Tendsto (fun t ↦ MultipleZeta.polylog 2 (v * (1 - t) / (1 - t * v)))
      (𝓝[>] 0) (𝓝 (MultipleZeta.polylog 2 v)) := by
    have hc : ContinuousAt (fun t : ℝ ↦ v * (1 - t) / (1 - t * v)) 0 :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt).div
        ((continuous_const.sub (continuous_id.mul continuous_const)).continuousAt) (by norm_num)
    exact hcomp_lim _ v hc (by simp) ⟨by linarith [hv.1], hv.2⟩
  have hl5 : Tendsto (fun t ↦ Real.log ((1 - t) / (1 - t * v)) *
      Real.log ((1 - v) / (1 - t * v))) (𝓝[>] 0) (𝓝 0) := by
    have hc1 : ContinuousAt (fun t : ℝ ↦ Real.log ((1 - t) / (1 - t * v))) 0 :=
      (((continuous_const.sub continuous_id).continuousAt).div
        ((continuous_const.sub (continuous_id.mul continuous_const)).continuousAt)
        (by norm_num)).log (by norm_num)
    have hc2 : ContinuousAt (fun t : ℝ ↦ Real.log ((1 - v) / (1 - t * v))) 0 :=
      ((continuous_const.continuousAt).div
        ((continuous_const.sub (continuous_id.mul continuous_const)).continuousAt)
        (by norm_num)).log (by simp; linarith [hv.2])
    have hc : ContinuousAt (fun t : ℝ ↦ Real.log ((1 - t) / (1 - t * v)) *
        Real.log ((1 - v) / (1 - t * v))) 0 := hc1.fun_mul hc2
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_zero : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hsum := ((((hl1.add (tendsto_const_nhds (x := MultipleZeta.polylog 2 v))).sub
      hl2).sub hl3).sub hl4).sub hl5
    have hzero : (0 : ℝ) + MultipleZeta.polylog 2 v - 0 - 0 -
        MultipleZeta.polylog 2 v - 0 = 0 := by ring
    rwa [hzero] at hsum
  have hfu : f u = 0 := tendsto_nhds_unique hlim_const hlim_zero
  dsimp only [f] at hfu
  linarith

private lemma mantel_sub_prod_eq {a b u v : ℝ}
    (hrel : (1 - a) * (1 - b) = (1 - u) * (1 - v)) :
    (1 - a) * (u * v - a * b) = (u - a) * (v - a) ∧
      (1 - b) * (u * v - a * b) = (b - u) * (b - v) :=
  ⟨by linear_combination a * hrel, by linear_combination b * hrel⟩

private lemma mantel_prod_mem_Ioo {a b u v : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hub : u < b) (hvb : v < b)
    (hrel : (1 - a) * (1 - b) = (1 - u) * (1 - v)) :
    a * b / (u * v) ∈ Ioo (0 : ℝ) 1 := by
  have huv : 0 < u * v := mul_pos hu.1 hv.1
  have hdiff : 0 < u * v - a * b := by
    have h1b : 0 < 1 - b := sub_pos.mpr hb.2
    have hprod : 0 < (1 - b) * (u * v - a * b) := by
      rw [(mantel_sub_prod_eq hrel).2]
      exact mul_pos (sub_pos.mpr hub) (sub_pos.mpr hvb)
    exact pos_of_mul_pos_right hprod h1b.le
  exact ⟨div_pos (mul_pos ha.1 hb.1) huv, (div_lt_one huv).mpr (sub_pos.mp hdiff)⟩

private lemma mantel_endpoint_eq_zero {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    let t₀ := max 1 ((1 - v) / (1 - u))
    let a₀ := 1 - (1 - u) * t₀
    let b₀ := 1 - (1 - v) / t₀
    MultipleZeta.polylog 2 (a₀ / u) - MultipleZeta.polylog 2 (v / b₀) +
      MultipleZeta.polylog 2 (a₀ / v) - MultipleZeta.polylog 2 (u / b₀) +
      MultipleZeta.polylog 2 u + MultipleZeta.polylog 2 v -
      MultipleZeta.polylog 2 a₀ - MultipleZeta.polylog 2 b₀ -
      MultipleZeta.polylog 2 (a₀ * b₀ / (u * v)) +
      Real.pi ^ 2 / 6 - Real.log (b₀ / u) * Real.log (b₀ / v) = 0 := by
  dsimp only
  have hu0 : u ≠ 0 := hu.1.ne'
  have hv0 : v ≠ 0 := hv.1.ne'
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  rcases le_total u v with huv | hvu
  · have hle : (1 - v) / (1 - u) ≤ 1 :=
      (div_le_one (sub_pos.mpr hu.2)).mpr (by linarith)
    rw [max_eq_left hle]
    have ha0 : 1 - (1 - u) * 1 = u := by ring
    have hb0 : 1 - (1 - v) / 1 = v := by ring
    rw [ha0, hb0, div_self hu0, div_self hv0,
      show u * v / (u * v) = 1 by field_simp [hu0, hv0],
      Real.log_one, mul_zero, MultipleZeta.polylog_two_one]
    ring
  · have hge : 1 ≤ (1 - v) / (1 - u) :=
      (le_div_iff₀ (sub_pos.mpr hu.2)).mpr (by linarith)
    have ht0_pos : 0 < (1 - v) / (1 - u) := zero_lt_one.trans_le hge
    rw [max_eq_right hge]
    have ha0 : 1 - (1 - u) * ((1 - v) / (1 - u)) = v := by
      field_simp [h1u]; ring
    have hb0 : 1 - (1 - v) / ((1 - v) / (1 - u)) = u := by
      have h1v : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
      field_simp [h1u, h1v]; ring
    rw [ha0, hb0, div_self hv0, div_self hu0,
      show v * u / (u * v) = 1 by field_simp [hu0, hv0],
      Real.log_one, zero_mul, MultipleZeta.polylog_two_one]
    ring

/-- Mantel's nine-term dilogarithm functional equation in Euler-inverted form for real
parameters $0 < a < \min(u, v)$ with $u, v \in (0, 1)$ and $(1 - a)(1 - b) = (1 - u)(1 - v)$:
$$\mathrm{Li}_2\!\left(\frac{ab}{uv}\right) = \mathrm{Li}_2\!\left(\frac{a}{u}\right) -
\mathrm{Li}_2\!\left(\frac{v}{b}\right) + \mathrm{Li}_2\!\left(\frac{a}{v}\right) -
\mathrm{Li}_2\!\left(\frac{u}{b}\right) + \mathrm{Li}_2(u) + \mathrm{Li}_2(v) -
\mathrm{Li}_2(a) - \mathrm{Li}_2(b) + \frac{\pi^2}{6} -
\log\!\left(\frac{b}{u}\right)\log\!\left(\frac{b}{v}\right).$$ -/
theorem mantel_dilogarithm_identity {a b u v : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hau : a < u) (hav : a < v)
    (hrel : (1 - a) * (1 - b) = (1 - u) * (1 - v)) :
    MultipleZeta.polylog 2 (a * b / (u * v)) =
      MultipleZeta.polylog 2 (a / u) - MultipleZeta.polylog 2 (v / b) +
      MultipleZeta.polylog 2 (a / v) - MultipleZeta.polylog 2 (u / b) +
      MultipleZeta.polylog 2 u + MultipleZeta.polylog 2 v -
      MultipleZeta.polylog 2 a - MultipleZeta.polylog 2 b +
      Real.pi ^ 2 / 6 - Real.log (b / u) * Real.log (b / v) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have h1v : 0 < 1 - v := sub_pos.mpr hv.2
  set t₀ : ℝ := max 1 ((1 - v) / (1 - u))
  set t₁ : ℝ := (1 - a) / (1 - u)
  set t₂ : ℝ := 1 / (1 - u)
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le (le_max_left _ _)
  have ht₀_lt : t₀ < t₁ := by
    refine max_lt ((one_lt_div h1u).mpr (by linarith)) ?_
    exact div_lt_div_of_pos_right (by linarith) h1u
  have ht₁_lt : t₁ < t₂ := div_lt_div_of_pos_right (by linarith [ha.1]) h1u
  let af : ℝ → ℝ := fun t ↦ 1 - (1 - u) * t
  let bf : ℝ → ℝ := fun t ↦ 1 - (1 - v) / t
  have hcurve : ∀ t ∈ Ioo t₀ t₂,
      af t ∈ Ioo (0 : ℝ) 1 ∧ bf t ∈ Ioo (0 : ℝ) 1 ∧
      af t < u ∧ af t < v ∧ u < bf t ∧ v < bf t ∧
      (1 - af t) * (1 - bf t) = (1 - u) * (1 - v) := by
    intro t ht
    have ht1 : 1 < t := (le_max_left _ _).trans_lt ht.1
    have htv : (1 - v) / (1 - u) < t := (le_max_right _ _).trans_lt ht.1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have h_ut : (1 - u) * t < 1 := by linarith [(lt_div_iff₀ h1u).mp ht.2]
    have h_vt : 1 - v < (1 - u) * t := by linarith [(div_lt_iff₀ h1u).mp htv]
    refine ⟨⟨by dsimp [af]; linarith, by dsimp [af]; nlinarith⟩,
      ⟨by dsimp [bf]; rw [sub_pos, div_lt_one ht0]; linarith [hv.1],
       by dsimp [bf]; linarith [div_pos h1v ht0]⟩,
      by dsimp [af]; nlinarith, by dsimp [af]; linarith, ?_, ?_, ?_⟩
    · dsimp [bf]
      have hdiv : (1 - v) / t < 1 - u := (div_lt_iff₀ ht0).mpr (by linarith)
      linarith
    · dsimp [bf]
      have hdiv' : (1 - v) / t < 1 - v := div_lt_self h1v ht1
      linarith
    · dsimp [af, bf]; field_simp [ht0.ne']; ring
  let M : ℝ → ℝ := fun t ↦
    MultipleZeta.polylog 2 (af t / u) - MultipleZeta.polylog 2 (v / bf t) +
    MultipleZeta.polylog 2 (af t / v) - MultipleZeta.polylog 2 (u / bf t) +
    MultipleZeta.polylog 2 u + MultipleZeta.polylog 2 v -
    MultipleZeta.polylog 2 (af t) - MultipleZeta.polylog 2 (bf t) -
    MultipleZeta.polylog 2 (af t * bf t / (u * v)) +
    Real.pi ^ 2 / 6 - Real.log (bf t / u) * Real.log (bf t / v)
  have hM_deriv : ∀ t ∈ Ioo t₀ t₂, HasDerivAt M 0 t := by
    intro t ht
    rcases hcurve t ht with ⟨hat, hbt, hat_u, hat_v, hu_bt, hv_bt, hrel_t⟩
    have ht0 : t ≠ 0 := (ht₀_pos.trans ht.1).ne'
    have hu0 : u ≠ 0 := hu.1.ne'
    have hv0 : v ≠ 0 := hv.1.ne'
    have ha0 : af t ≠ 0 := hat.1.ne'
    have hb0 : bf t ≠ 0 := hbt.1.ne'
    have h1a : 0 < 1 - af t := sub_pos.mpr hat.2
    have h1b : 0 < 1 - bf t := sub_pos.mpr hbt.2
    have hprod_mem := mantel_prod_mem_Ioo hat hbt hu hv hu_bt hv_bt hrel_t
    have haf_d : HasDerivAt af (-(1 - u)) t := by
      simpa using ((hasDerivAt_id t).const_mul (1 - u)).const_sub (1 : ℝ)
    have hbf_d : HasDerivAt bf ((1 - v) / t ^ 2) t := by
      have hd := (hasDerivAt_const t (1 - v)).fun_div (hasDerivAt_id t) ht0
      refine (hd.const_sub (1 : ℝ)).congr_deriv ?_
      simp [div_eq_mul_inv]; ring
    have hd1 := hasDerivAt_polylog_comp (haf_d.div_const u)
      (div_pos hat.1 hu.1).ne'
      (abs_lt.mpr ⟨by linarith [div_pos hat.1 hu.1], (div_lt_one hu.1).mpr hat_u⟩)
    have hd2 := hasDerivAt_polylog_comp ((hasDerivAt_const t v).fun_div hbf_d hb0)
      (div_pos hv.1 hbt.1).ne'
      (abs_lt.mpr ⟨by linarith [div_pos hv.1 hbt.1], (div_lt_one hbt.1).mpr hv_bt⟩)
    have hd3 := hasDerivAt_polylog_comp (haf_d.div_const v)
      (div_pos hat.1 hv.1).ne'
      (abs_lt.mpr ⟨by linarith [div_pos hat.1 hv.1], (div_lt_one hv.1).mpr hat_v⟩)
    have hd4 := hasDerivAt_polylog_comp ((hasDerivAt_const t u).fun_div hbf_d hb0)
      (div_pos hu.1 hbt.1).ne'
      (abs_lt.mpr ⟨by linarith [div_pos hu.1 hbt.1], (div_lt_one hbt.1).mpr hu_bt⟩)
    have hd5 := hasDerivAt_polylog_comp haf_d ha0
      (abs_lt.mpr ⟨by linarith [hat.1], hat.2⟩)
    have hd6 := hasDerivAt_polylog_comp hbf_d hb0
      (abs_lt.mpr ⟨by linarith [hbt.1], hbt.2⟩)
    have hd7 := hasDerivAt_polylog_comp ((haf_d.fun_mul hbf_d).div_const (u * v))
      hprod_mem.1.ne'
      (abs_lt.mpr ⟨by linarith [hprod_mem.1], hprod_mem.2⟩)
    have hl1 := (hbf_d.div_const u).log (div_pos hbt.1 hu.1).ne'
    have hl2 := (hbf_d.div_const v).log (div_pos hbt.1 hv.1).ne'
    have hd8 := hl1.fun_mul hl2
    refine ((((((((((hd1.fun_sub hd2).fun_add hd3).fun_sub hd4).fun_add
      (hasDerivAt_const t _)).fun_add (hasDerivAt_const t _)).fun_sub hd5).fun_sub hd6).fun_sub
      hd7).fun_add (hasDerivAt_const t _)).fun_sub hd8).congr_deriv ?_
    have h_g1 : 1 - af t / u = (u - af t) / u := by field_simp [hu0]
    have h_g2 : 1 - v / bf t = (bf t - v) / bf t := by field_simp [hb0]
    have h_g3 : 1 - af t / v = (v - af t) / v := by field_simp [hv0]
    have h_g4 : 1 - u / bf t = (bf t - u) / bf t := by field_simp [hb0]
    have h_g7 : 1 - af t * bf t / (u * v) = (u * v - af t * bf t) / (u * v) := by
      field_simp [hu0, hv0]
    have hsub_eq := mantel_sub_prod_eq hrel_t
    have hprod_pos : 0 < u * v - af t * bf t := by
      have hp : 0 < (1 - af t) * (u * v - af t * bf t) := by
        rw [hsub_eq.1]; exact mul_pos (sub_pos.mpr hat_u) (sub_pos.mpr hat_v)
      exact pos_of_mul_pos_right hp h1a.le
    have hlog_a : Real.log ((u - af t) / u) + Real.log ((v - af t) / v) -
        Real.log (1 - af t) - Real.log ((u * v - af t * bf t) / (u * v)) = 0 := by
      have h1 : Real.log ((u * v - af t * bf t) / (u * v)) =
          Real.log ((u - af t) * (v - af t) / (u * v * (1 - af t))) := by
        congr 1; field_simp [hu0, hv0, h1a.ne']; linarith [hsub_eq.1]
      rw [h1, Real.log_div (sub_pos.mpr hat_u).ne' hu0,
        Real.log_div (sub_pos.mpr hat_v).ne' hv0,
        Real.log_div (mul_pos (sub_pos.mpr hat_u) (sub_pos.mpr hat_v)).ne'
          (mul_pos (mul_pos hu.1 hv.1) h1a).ne',
        Real.log_mul (sub_pos.mpr hat_u).ne' (sub_pos.mpr hat_v).ne',
        Real.log_mul (mul_pos hu.1 hv.1).ne' h1a.ne',
        Real.log_mul hu0 hv0]
      ring
    have hlog_b : Real.log ((bf t - v) / bf t) + Real.log ((bf t - u) / bf t) -
        Real.log (1 - bf t) - Real.log ((u * v - af t * bf t) / (u * v)) +
        Real.log (bf t / u) + Real.log (bf t / v) = 0 := by
      have h1 : Real.log ((u * v - af t * bf t) / (u * v)) =
          Real.log ((bf t - u) * (bf t - v) / (u * v * (1 - bf t))) := by
        congr 1; field_simp [hu0, hv0, h1b.ne']; linarith [hsub_eq.2]
      rw [h1, Real.log_div (sub_pos.mpr hv_bt).ne' hb0,
        Real.log_div (sub_pos.mpr hu_bt).ne' hb0,
        Real.log_div (mul_pos (sub_pos.mpr hu_bt) (sub_pos.mpr hv_bt)).ne'
          (mul_pos (mul_pos hu.1 hv.1) h1b).ne',
        Real.log_mul (sub_pos.mpr hu_bt).ne' (sub_pos.mpr hv_bt).ne',
        Real.log_mul (mul_pos hu.1 hv.1).ne' h1b.ne',
        Real.log_mul hu0 hv0, Real.log_div hb0 hu0, Real.log_div hb0 hv0]
      ring
    rw [h_g1, h_g2, h_g3, h_g4, h_g7]
    calc
      -Real.log ((u - af t) / u) / (af t / u) * (-(1 - u) / u) -
          -Real.log ((bf t - v) / bf t) / (v / bf t) *
            ((0 * bf t - v * ((1 - v) / t ^ 2)) / bf t ^ 2) +
          -Real.log ((v - af t) / v) / (af t / v) * (-(1 - u) / v) -
          -Real.log ((bf t - u) / bf t) / (u / bf t) *
            ((0 * bf t - u * ((1 - v) / t ^ 2)) / bf t ^ 2) +
          0 + 0 - -Real.log (1 - af t) / af t * -(1 - u) -
          -Real.log (1 - bf t) / bf t * ((1 - v) / t ^ 2) -
          -Real.log ((u * v - af t * bf t) / (u * v)) / (af t * bf t / (u * v)) *
            ((-(1 - u) * bf t + af t * ((1 - v) / t ^ 2)) / (u * v)) + 0 -
          ((1 - v) / t ^ 2 / u / (bf t / u) * Real.log (bf t / v) +
            Real.log (bf t / u) * ((1 - v) / t ^ 2 / v / (bf t / v)))
        = ((1 - u) / af t) * (Real.log ((u - af t) / u) + Real.log ((v - af t) / v) -
            Real.log (1 - af t) - Real.log ((u * v - af t * bf t) / (u * v))) -
          ((1 - v) / (t ^ 2 * bf t)) * (Real.log ((bf t - v) / bf t) +
            Real.log ((bf t - u) / bf t) -
            Real.log (1 - bf t) - Real.log ((u * v - af t * bf t) / (u * v)) +
            Real.log (bf t / u) + Real.log (bf t / v)) := by
            field_simp [hu0, hv0, ha0, hb0, ht0]; ring
      _ = 0 := by rw [hlog_a, hlog_b]; ring
  have hM_const : ∀ t ∈ Ioo t₀ t₂, M t = M t₁ := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hM_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hM_deriv s hs).deriv) ht ⟨ht₀_lt, ht₁_lt⟩
  have hlim_const : Tendsto M (𝓝[>] t₀) (𝓝 (M t₁)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with t ht
    exact (hM_const t ⟨ht.1, ht.2.trans ht₁_lt⟩).symm
  have hcont : ContinuousOn (MultipleZeta.polylog 2) (Icc (-1) 1) :=
    MultipleZeta.continuousOn_polylog_of_two_le le_rfl
  have hpoly_lim : ∀ (g : ℝ → ℝ), ContinuousAt g t₀ →
      (∀ t ∈ Ioo t₀ t₂, g t ∈ Ioo (0 : ℝ) 1) →
      Tendsto (fun t ↦ MultipleZeta.polylog 2 (g t)) (𝓝[>] t₀)
        (𝓝 (MultipleZeta.polylog 2 (g t₀))) := by
    intro g hg hmem
    have hg_tend : Tendsto g (𝓝[>] t₀) (𝓝 (g t₀)) := hg.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] t₀, g t ∈ Icc (-1 : ℝ) 1 := by
      filter_upwards [Ioo_mem_nhdsGT (ht₀_lt.trans ht₁_lt)] with t ht
      exact ⟨by linarith [(hmem t ht).1], (hmem t ht).2.le⟩
    have hg0_mem : g t₀ ∈ Icc (-1 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hg_tend hev
    exact (hcont (g t₀) hg0_mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hg_tend, hev⟩)
  have hb0_pos : 0 < bf t₀ := by
    dsimp [bf]
    have h1 : (1 - v) / t₀ ≤ 1 - v := div_le_self h1v.le (le_max_left 1 ((1 - v) / (1 - u)))
    linarith [hv.1]
  have ha_cont : ContinuousAt af t₀ :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  have hb_cont : ContinuousAt bf t₀ :=
    continuousAt_const.sub (continuousAt_const.div continuousAt_id ht₀_pos.ne')
  have hM_lim : Tendsto M (𝓝[>] t₀) (𝓝 (M t₀)) := by
    refine ((((((((((hpoly_lim _ (ha_cont.div_const u) fun t ht ↦
      ⟨div_pos (hcurve t ht).1.1 hu.1, (div_lt_one hu.1).mpr (hcurve t ht).2.2.1⟩).sub
      (hpoly_lim _ (continuousAt_const.div hb_cont hb0_pos.ne') fun t ht ↦
        ⟨div_pos hv.1 (hcurve t ht).2.1.1,
         (div_lt_one (hcurve t ht).2.1.1).mpr (hcurve t ht).2.2.2.2.2.1⟩)).add
      (hpoly_lim _ (ha_cont.div_const v) fun t ht ↦
        ⟨div_pos (hcurve t ht).1.1 hv.1, (div_lt_one hv.1).mpr (hcurve t ht).2.2.2.1⟩)).sub
      (hpoly_lim _ (continuousAt_const.div hb_cont hb0_pos.ne') fun t ht ↦
        ⟨div_pos hu.1 (hcurve t ht).2.1.1,
         (div_lt_one (hcurve t ht).2.1.1).mpr (hcurve t ht).2.2.2.2.1⟩)).add
      (tendsto_const_nhds (x := MultipleZeta.polylog 2 u))).add
      (tendsto_const_nhds (x := MultipleZeta.polylog 2 v))).sub
      (hpoly_lim _ ha_cont fun t ht ↦ (hcurve t ht).1)).sub
      (hpoly_lim _ hb_cont fun t ht ↦ (hcurve t ht).2.1)).sub
      (hpoly_lim _ ((ha_cont.fun_mul hb_cont).div_const (u * v)) fun t ht ↦ by
        rcases hcurve t ht with ⟨hat, hbt, _, _, hu_bt, hv_bt, hrel_t⟩
        exact mantel_prod_mem_Ioo hat hbt hu hv hu_bt hv_bt hrel_t)).add
      (tendsto_const_nhds (x := Real.pi ^ 2 / 6))).sub
      ((((hb_cont.div_const u).log (div_pos hb0_pos hu.1).ne').fun_mul
        ((hb_cont.div_const v).log (div_pos hb0_pos hv.1).ne')).tendsto.mono_left
        nhdsWithin_le_nhds)
  have hMt1 : M t₁ = 0 := by
    rw [tendsto_nhds_unique hlim_const hM_lim]
    exact mantel_endpoint_eq_zero hu hv
  have hat₁ : af t₁ = a := by dsimp [af, t₁]; field_simp [h1u.ne']; ring
  have hbt₁ : bf t₁ = b := by
    dsimp [bf, t₁]
    have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha.2).ne'
    field_simp [h1u.ne', h1a]
    linear_combination hrel
  dsimp only [M] at hMt1
  rw [hat₁, hbt₁] at hMt1
  linarith

private lemma hasDerivAt_realDilog_comp {g : ℝ → ℝ} {g' x : ℝ}
    (hg : HasDerivAt g g' x) (hg1 : g x < 1) (hg0 : g x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ realDilog (g t)) (-Real.log (1 - g x) / g x * g') x :=
  (hasDerivAt_realDilog hg1 hg0).comp x hg

/-- Mantel's literal nine-term dilogarithm functional equation on the cut-free real locus
$u < 0$, $0 < b < v < 1$, $a < 0$, and $(1 - a)(1 - b) = (1 - u)(1 - v)$:
$$\mathrm{Li}_2\!\left(\frac{ab}{uv}\right) = \mathrm{Li}_2\!\left(\frac{a}{u}\right) +
\mathrm{Li}_2\!\left(\frac{b}{v}\right) + \mathrm{Li}_2\!\left(\frac{a}{v}\right) +
\mathrm{Li}_2\!\left(\frac{b}{u}\right) + \mathrm{Li}_2(u) + \mathrm{Li}_2(v) -
\mathrm{Li}_2(a) - \mathrm{Li}_2(b) + \frac{1}{2}\ln^2\!\left(-\frac{u}{v}\right).$$ -/
theorem mantel_nine_term_cut_free {a b u v : ℝ}
    (hu : u < 0) (hv : v ∈ Ioo (0 : ℝ) 1)
    (ha : a < 0) (hb : b ∈ Ioo (0 : ℝ) v)
    (hrel : (1 - a) * (1 - b) = (1 - u) * (1 - v)) :
    realDilog (a * b / (u * v)) =
      realDilog (a / u) + realDilog (b / v) + realDilog (a / v) + realDilog (b / u) +
        realDilog u + realDilog v - realDilog a - realDilog b +
        (1 / 2) * Real.log (-u / v) ^ 2 := by
  have h1u : 0 < 1 - u := by linarith
  have h1v : 0 < 1 - v := sub_pos.mpr hv.2
  have h1b : 0 < 1 - b := by linarith [hb.2, hv.2]
  set t₀ : ℝ := max 0 (1 - (1 - u) * (1 - v))
  have ht₀_b : t₀ < b := by
    refine max_lt hb.1 ?_
    have hlt : 1 - b < (1 - a) * (1 - b) := by nlinarith
    linarith [hrel]
  have ht₀_v : t₀ < v := ht₀_b.trans hb.2
  let af : ℝ → ℝ := fun t ↦ 1 - (1 - u) * (1 - v) / (1 - t)
  have hcurve : ∀ t ∈ Ioo t₀ v,
      af t < 0 ∧ u < af t ∧ 0 < t ∧ t < v ∧
      (1 - af t) * (1 - t) = (1 - u) * (1 - v) := by
    intro t ht
    have ht0 : 0 < t := (le_max_left 0 _).trans_lt ht.1
    have htr : 1 - (1 - u) * (1 - v) < t := (le_max_right 0 _).trans_lt ht.1
    have h1t : 0 < 1 - t := by linarith [ht.2, hv.2]
    have hdiv_gt : 1 < (1 - u) * (1 - v) / (1 - t) := (one_lt_div h1t).mpr (by linarith)
    have hdiv_lt : (1 - u) * (1 - v) / (1 - t) < 1 - u :=
      (div_lt_iff₀ h1t).mpr (by nlinarith [ht.2])
    refine ⟨by dsimp [af]; linarith, by dsimp [af]; linarith, ht0, ht.2, ?_⟩
    dsimp [af]; field_simp [h1t.ne']; ring
  let N : ℝ → ℝ := fun t ↦
    realDilog (af t * t / (u * v)) - realDilog (af t / u) - realDilog (t / v) -
      realDilog (af t / v) - realDilog (t / u) - realDilog u - realDilog v +
      realDilog (af t) + realDilog t - (1 / 2) * Real.log (-u / v) ^ 2
  have hN_deriv : ∀ t ∈ Ioo t₀ v, HasDerivAt N 0 t := by
    intro t ht
    rcases hcurve t ht with ⟨hat0, hu_at, ht0, htv, hrel_t⟩
    have hu0 : u ≠ 0 := hu.ne
    have hv0 : v ≠ 0 := hv.1.ne'
    have ha0 : af t ≠ 0 := hat0.ne
    have ht_ne : t ≠ 0 := ht0.ne'
    have h1t : 0 < 1 - t := by linarith [htv, hv.2]
    have h1a : 0 < 1 - af t := by linarith
    have hau_pos : 0 < af t / u := div_pos_of_neg_of_neg hat0 hu
    have hau_lt1 : af t / u < 1 := (div_lt_one_of_neg hu).mpr hu_at
    have htv_pos : 0 < t / v := div_pos ht0 hv.1
    have htv_lt1 : t / v < 1 := (div_lt_one hv.1).mpr htv
    have hprod_eq : af t * t / (u * v) = (af t / u) * (t / v) := by ring
    have hprod_pos : 0 < af t * t / (u * v) := by rw [hprod_eq]; exact mul_pos hau_pos htv_pos
    have hprod_lt1 : af t * t / (u * v) < 1 := by
      rw [hprod_eq]; nlinarith
    have haf_d : HasDerivAt af (-(1 - u) * (1 - v) / (1 - t) ^ 2) t := by
      have hd := (hasDerivAt_const t ((1 - u) * (1 - v))).fun_div
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)) h1t.ne'
      refine (hd.const_sub (1 : ℝ)).congr_deriv ?_
      ring
    have hd0 := hasDerivAt_realDilog_comp
      ((haf_d.fun_mul (hasDerivAt_id' t)).div_const (u * v)) hprod_lt1 hprod_pos.ne'
    have hd1 := hasDerivAt_realDilog_comp (haf_d.div_const u) hau_lt1 hau_pos.ne'
    have hd2 := hasDerivAt_realDilog_comp ((hasDerivAt_id' t).div_const v) htv_lt1 htv_pos.ne'
    have hd3 := hasDerivAt_realDilog_comp (haf_d.div_const v)
      ((div_neg_of_neg_of_pos hat0 hv.1).trans zero_lt_one)
      (div_neg_of_neg_of_pos hat0 hv.1).ne
    have hd4 := hasDerivAt_realDilog_comp ((hasDerivAt_id' t).div_const u)
      ((div_neg_of_pos_of_neg ht0 hu).trans zero_lt_one)
      (div_neg_of_pos_of_neg ht0 hu).ne
    have hd5 := hasDerivAt_realDilog_comp haf_d (hat0.trans zero_lt_one) ha0
    have hd6 := hasDerivAt_realDilog_comp (hasDerivAt_id' t) (htv.trans hv.2) ht_ne
    refine (((((((((hd0.fun_sub hd1).fun_sub hd2).fun_sub hd3).fun_sub hd4).fun_sub
      (hasDerivAt_const t _)).fun_sub (hasDerivAt_const t _)).fun_add hd5).fun_add hd6).fun_sub
      (hasDerivAt_const t _)).congr_deriv ?_
    set a' : ℝ := -(1 - u) * (1 - v) / (1 - t) ^ 2
    have hsub_eq := mantel_sub_prod_eq hrel_t
    have h1au_pos : 0 < 1 - af t / u := sub_pos.mpr hau_lt1
    have h1av_pos : 0 < 1 - af t / v := by linarith [div_neg_of_neg_of_pos hat0 hv.1]
    have h1tv_pos : 0 < 1 - t / v := sub_pos.mpr htv_lt1
    have h1tu_pos : 0 < 1 - t / u := by linarith [div_neg_of_pos_of_neg ht0 hu]
    have hc1 : -Real.log (1 - af t * t / (u * v)) +
        Real.log (1 - af t / u) + Real.log (1 - af t / v) - Real.log (1 - af t) = 0 := by
      have heq : 1 - af t * t / (u * v) = (1 - af t / u) * (1 - af t / v) / (1 - af t) := by
        field_simp [hu0, hv0, h1a.ne']
        linear_combination hsub_eq.1
      rw [heq, Real.log_div (mul_pos h1au_pos h1av_pos).ne' h1a.ne',
        Real.log_mul h1au_pos.ne' h1av_pos.ne']
      ring
    have hc2 : -Real.log (1 - af t * t / (u * v)) +
        Real.log (1 - t / v) + Real.log (1 - t / u) - Real.log (1 - t) = 0 := by
      have heq : 1 - af t * t / (u * v) = (1 - t / v) * (1 - t / u) / (1 - t) := by
        field_simp [hu0, hv0, h1t.ne']
        linear_combination hsub_eq.2
      rw [heq, Real.log_div (mul_pos h1tv_pos h1tu_pos).ne' h1t.ne',
        Real.log_mul h1tv_pos.ne' h1tu_pos.ne']
      ring
    calc
      -Real.log (1 - af t * t / (u * v)) / (af t * t / (u * v)) *
          ((a' * t + af t * 1) / (u * v)) -
        -Real.log (1 - af t / u) / (af t / u) * (a' / u) -
        -Real.log (1 - t / v) / (t / v) * (1 / v) -
        -Real.log (1 - af t / v) / (af t / v) * (a' / v) -
        -Real.log (1 - t / u) / (t / u) * (1 / u) - 0 - 0 +
        -Real.log (1 - af t) / af t * a' +
        -Real.log (1 - t) / t * 1 - 0
        = (a' / af t) * (-Real.log (1 - af t * t / (u * v)) +
            Real.log (1 - af t / u) + Real.log (1 - af t / v) - Real.log (1 - af t)) +
          (1 / t) * (-Real.log (1 - af t * t / (u * v)) +
            Real.log (1 - t / v) + Real.log (1 - t / u) - Real.log (1 - t)) := by
          field_simp [hu0, hv0, ha0, ht_ne]; ring
      _ = 0 := by rw [hc1, hc2]; ring
  have hN_const : ∀ t ∈ Ioo t₀ v, N t = N b := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hN_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hN_deriv s hs).deriv) ht ⟨ht₀_b, hb.2⟩
  have hlim_const : Tendsto N (𝓝[<] v) (𝓝 (N b)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀_v] with t ht
    exact (hN_const t ht).symm
  have hdilog_lim : ∀ (g : ℝ → ℝ), ContinuousAt g v →
      (∀ t ∈ Ioo t₀ v, g t ≤ 1) →
      Tendsto (fun t ↦ realDilog (g t)) (𝓝[<] v) (𝓝 (realDilog (g v))) := by
    intro g hg hmem
    have hg_tend : Tendsto g (𝓝[<] v) (𝓝 (g v)) := hg.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[<] v, g t ∈ Iic (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_v] with t ht using hmem t ht
    have hgv_mem : g v ∈ Iic (1 : ℝ) := isClosed_Iic.mem_of_tendsto hg_tend hev
    exact (continuousOn_realDilog (g v) hgv_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hg_tend, hev⟩)
  have ha_cont : ContinuousAt af v :=
    continuousAt_const.sub
      (continuousAt_const.div (continuousAt_const.sub (continuousAt_id' v)) h1v.ne')
  have hN_lim : Tendsto N (𝓝[<] v) (𝓝 (N v)) := by
    refine ((((((((((hdilog_lim _ ((ha_cont.fun_mul (continuousAt_id' v)).div_const (u * v))
      fun t ht ↦ by
        rcases hcurve t ht with ⟨hat0, hu_at, _, htv, _⟩
        have h1 : af t / u < 1 := (div_lt_one_of_neg hu).mpr hu_at
        have h2 : t / v < 1 := (div_lt_one hv.1).mpr htv
        have h3 : 0 ≤ af t / u := (div_pos_of_neg_of_neg hat0 hu).le
        rw [show af t * t / (u * v) = (af t / u) * (t / v) by ring]
        nlinarith).sub
      (hdilog_lim _ (ha_cont.div_const u) fun t ht ↦
        ((div_lt_one_of_neg hu).mpr (hcurve t ht).2.1).le)).sub
      (hdilog_lim _ ((continuousAt_id' v).div_const v) fun t ht ↦
        ((div_lt_one hv.1).mpr (hcurve t ht).2.2.2.1).le)).sub
      (hdilog_lim _ (ha_cont.div_const v) fun t ht ↦
        ((div_neg_of_neg_of_pos (hcurve t ht).1 hv.1).trans zero_lt_one).le)).sub
      (hdilog_lim _ ((continuousAt_id' v).div_const u) fun t ht ↦
        ((div_neg_of_pos_of_neg (hcurve t ht).2.2.1 hu).trans zero_lt_one).le)).sub
      (tendsto_const_nhds (x := realDilog u))).sub
      (tendsto_const_nhds (x := realDilog v))).add
      (hdilog_lim _ ha_cont fun t ht ↦ ((hcurve t ht).1.trans zero_lt_one).le)).add
      (hdilog_lim _ (continuousAt_id' v) fun t ht ↦
        ((hcurve t ht).2.2.2.1.trans hv.2).le)).sub
      (tendsto_const_nhds (x := (1 / 2) * Real.log (-u / v) ^ 2)))
  have hNv : N v = 0 := by
    dsimp only [N]
    have haf_v : af v = u := by dsimp [af]; field_simp [h1v.ne']; ring
    have huv_neg : u / v < 0 := div_neg_of_neg_of_pos hu hv.1
    have hinv := realDilog_inv_eq huv_neg
    rw [haf_v, div_self hu.ne, div_self hv.1.ne',
      show u * v / (u * v) = 1 by field_simp [hu.ne, hv.1.ne'],
      show v / u = (u / v)⁻¹ by rw [inv_div],
      show -u / v = -(u / v) by ring,
      realDilog_one, hinv]
    ring
  have hNb : N b = 0 := by
    rw [tendsto_nhds_unique hlim_const hN_lim]
    exact hNv
  have haf_b : af b = a := by
    dsimp [af]
    field_simp [h1b.ne']
    linear_combination hrel
  dsimp only [N] at hNb
  rw [haf_b] at hNb
  linarith

/-- Ten-term dilogarithm identity satisfied by the limiting height $\delta = h_\beta(x, y)$. -/
theorem li2_heightLimit_eq {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    MultipleZeta.polylog 2 (Real.exp (-β * (1 - x - y + heightLimit β x y))) =
      Real.pi ^ 2 / 6 - β ^ 2 * (x - heightLimit β x y) * (y - heightLimit β x y) -
        MultipleZeta.polylog 2 (Real.exp (-β * heightLimit β x y)) -
        MultipleZeta.polylog 2 (Real.exp (-β * (x - heightLimit β x y))) -
        MultipleZeta.polylog 2 (Real.exp (-β * (y - heightLimit β x y))) -
        MultipleZeta.polylog 2 (Real.exp (-β)) +
        MultipleZeta.polylog 2 (Real.exp (-β * x)) +
        MultipleZeta.polylog 2 (Real.exp (-β * y)) +
        MultipleZeta.polylog 2 (Real.exp (-β * (1 - x))) +
        MultipleZeta.polylog 2 (Real.exp (-β * (1 - y))) := by
  set δ := heightLimit β x y
  have ha : Real.exp (-β) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hu : Real.exp (-β * x) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [hx.1])⟩
  have hv : Real.exp (-β * y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [hy.1])⟩
  have hrel : (1 - Real.exp (-β)) * (1 - Real.exp (-β * δ)) =
      (1 - Real.exp (-β * x)) * (1 - Real.exp (-β * y)) := by
    rw [one_sub_exp_neg_mul_heightLimit hβ hx hy]
    field_simp [(one_sub_exp_neg_pos hβ).ne']
  have hm := mantel_dilogarithm_identity ha hu hv
    (Real.exp_lt_exp.mpr (by nlinarith [hx.2]))
    (Real.exp_lt_exp.mpr (by nlinarith [hy.2])) hrel
  have h1 : Real.exp (-β) * Real.exp (-β * δ) / (Real.exp (-β * x) * Real.exp (-β * y)) =
      Real.exp (-β * (1 - x - y + δ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  have h2 : Real.exp (-β) / Real.exp (-β * x) = Real.exp (-β * (1 - x)) := by
    rw [← Real.exp_sub]; congr 1; ring
  have h3 : Real.exp (-β * y) / Real.exp (-β * δ) = Real.exp (-β * (y - δ)) := by
    rw [← Real.exp_sub]; congr 1; ring
  have h4 : Real.exp (-β) / Real.exp (-β * y) = Real.exp (-β * (1 - y)) := by
    rw [← Real.exp_sub]; congr 1; ring
  have h5 : Real.exp (-β * x) / Real.exp (-β * δ) = Real.exp (-β * (x - δ)) := by
    rw [← Real.exp_sub]; congr 1; ring
  have h6 : Real.exp (-β * δ) / Real.exp (-β * x) = Real.exp (β * (x - δ)) := by
    rw [← Real.exp_sub]; congr 1; ring
  have h7 : Real.exp (-β * δ) / Real.exp (-β * y) = Real.exp (β * (y - δ)) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [h1, h2, h3, h4, h5, h6, h7, Real.log_exp, Real.log_exp] at hm
  linarith

/-- Vanishing of the large deviation rate function at the limiting height:
$a_\beta(x, y; h_\beta(x, y)) = 0$. -/
theorem rateFun_heightLimit_eq_zero {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    rateFun β x y (heightLimit β x y) = 0 := by
  rw [rateFun_def, li2_heightLimit_eq hβ hx hy]
  ring

end MantelIdentity

end Papers.arxiv_2409_10415
