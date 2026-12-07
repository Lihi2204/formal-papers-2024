module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Roberts, Emir Sezik, Eloise Lardet,
   "Ratchet-mediated resetting: Current, efficiency, and exact solution", arXiv:2405.10698 (v2),
   https://arxiv.org/abs/2405.10698, DOI: https://doi.org/10.1088/1751-8121/ad62c9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10698.SteadyStateDensities
public import Mathlib.Data.Matrix.Mul

/-!
# Time-Dependent Laplace-Space Solutions, Total Conservation, and Final Value Limits

This module formalizes Appendix B (`App:Sec:DensitySolutions`, `main.tex` lines 587–772) of
`arXiv:2405.10698v2`: the Laplace-transformed diffusion-phase density $\hat{P}_D(x, s)$ and
normalization $\hat{A}_D(s)$, the resetting-phase homogeneous basis $\hat{h}_{a_i}, \hat{h}_{b_i}$
and particular solutions $\hat{g}^{[i]}$, the $4 \times 4$ boundary-condition matrix system, the
total probability conservation identity $\int_0^L \hat{P}_D + \int_0^L \hat{P}_R = 1/s$, and the
$s \to 0^+$ integral Final Value Theorem equivalence, together with formal disproofs and
repairs of the algebraic and typographic errata in Appendix B.

## Main declarations

* `Papers.arxiv_2405_10698.laplaceDiffDensity`, `laplaceDiffNormConst`, `laplaceDiffConstB`,
  `laplaceDiffConstC`, `printedLaplaceCD_ne_repair`: diffusion-phase Laplace solution and `(B12b)`.
* `Papers.arxiv_2405_10698.laplaceHomA1`, `laplaceHomB1`, `laplaceHomA2`, `laplaceHomB2`,
  `printedLaplaceHomA2_ode_false`, `printedLaplaceHomB2_ode_false`: resetting-phase homogeneous
  basis and `(B18c)`–`(B18d)` errata.
* `Papers.arxiv_2405_10698.laplacePart1`, `laplacePart2`, `printedLaplacePart1_ode_false`,
  `printedLaplacePart2_ode_false`: particular solutions and `(B19a)`–`(B19b)` errata.
* `Papers.arxiv_2405_10698.laplaceMatrix`, `laplaceRHS`, `laplaceMatrix_mulVec_iff`,
  `printedLaplaceMatrix_row3_false`: boundary-condition system and `(B22)` row-3 erratum.
* `Papers.arxiv_2405_10698.laplace_total_prob_conservation`,
  `tendsto_s_mul_integral_laplaceDiffDensity_iff`, `printedFVT_false`:
  origin jump `(B23)`, total conservation `1/s`, and Final Value Theorem erratum (full BVP
  solution and unconditional FVT limits are proved in `TimeDependentLaplaceSolution`).

## Source correspondence

* Appendix B (`App:Sec:DensitySolutions`), Eqs. `(B9)`–`(B24)` (`eq:jumpcondition_D`,
  `eq:ConstantsRelationAppendix`, `eq:ExpressionNormalisationConstant_Appendix`,
  `eq:DiffusionLaplaceSolution`, `eq:ResettingPhasePDEs`, `eq:BCsMatrixEq_Appendix`,
  `eq:JumpConditionResettingOrigin_Appendix`, `eq:FinalValueTheorem`) of `main.tex`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Laplace-space diffusion-phase solution `(B9)`–`(B14)` and `(B12b)` erratum -/

/-- Laplace diffusion decay rate $q(s) = \sqrt{(s + r) / D_0}$. -/
noncomputable def laplaceRate (s r D₀ : ℝ) : ℝ := Real.sqrt ((s + r) / D₀)

theorem laplaceRate_def (s r D₀ : ℝ) :
    laplaceRate s r D₀ = Real.sqrt ((s + r) / D₀) := by rfl

theorem laplaceRate_pos {s r D₀ : ℝ} (hD : 0 < D₀) (hrs : 0 < r + s) :
    0 < laplaceRate s r D₀ := by
  rw [laplaceRate_def]; exact Real.sqrt_pos.mpr (div_pos (by linarith) hD)

theorem laplaceRate_sq {s r D₀ : ℝ} (hD : 0 ≤ D₀) (hrs : 0 ≤ r + s) :
    laplaceRate s r D₀ ^ 2 = (s + r) / D₀ := by
  rw [laplaceRate_def]; exact Real.sq_sqrt (div_nonneg (by linarith) hD)

/-- Diffusion-phase normalization constant $\hat{A}_D(s)$ in Eq. `(B13)`. -/
noncomputable def laplaceDiffNormConst (s r D₀ jDiff : ℝ) : ℝ :=
  (1 + jDiff) / (2 * Real.sqrt (D₀ * (r + s)))

theorem laplaceDiffNormConst_def (s r D₀ jDiff : ℝ) :
    laplaceDiffNormConst s r D₀ jDiff =
      (1 + jDiff) / (2 * Real.sqrt (D₀ * (r + s))) := by rfl

/-- Coefficient $\hat{B}_D(s)$ in Eq. `(B12a)`. -/
noncomputable def laplaceDiffConstB (L s r D₀ jDiff : ℝ) : ℝ :=
  (1 + jDiff) / (2 * Real.sqrt (D₀ * (r + s)) * (Real.exp (laplaceRate s r D₀ * L) - 1))

theorem laplaceDiffConstB_def (L s r D₀ jDiff : ℝ) :
    laplaceDiffConstB L s r D₀ jDiff =
      (1 + jDiff) /
        (2 * Real.sqrt (D₀ * (r + s)) * (Real.exp (laplaceRate s r D₀ * L) - 1)) := by rfl

/-- Repaired coefficient $\hat{C}_D(s) = e^{q L} \hat{B}_D(s)$ repairing Eq. `(B12b)`. -/
noncomputable def laplaceDiffConstC (L s r D₀ jDiff : ℝ) : ℝ :=
  Real.exp (laplaceRate s r D₀ * L) * (1 + jDiff) /
    (2 * Real.sqrt (D₀ * (r + s)) * (Real.exp (laplaceRate s r D₀ * L) - 1))

theorem laplaceDiffConstC_def (L s r D₀ jDiff : ℝ) :
    laplaceDiffConstC L s r D₀ jDiff =
      Real.exp (laplaceRate s r D₀ * L) * (1 + jDiff) /
        (2 * Real.sqrt (D₀ * (r + s)) * (Real.exp (laplaceRate s r D₀ * L) - 1)) := by rfl

/-- Printed coefficient $\hat{C}_D^{\mathrm{printed}}(s)$ in Eq. `(B12b)` with `-q L`. -/
noncomputable def printedLaplaceCD (L s r D₀ jDiff : ℝ) : ℝ :=
  Real.exp (-laplaceRate s r D₀ * L) * (1 + jDiff) /
    (2 * Real.sqrt (D₀ * (r + s)) * (Real.exp (laplaceRate s r D₀ * L) - 1))

theorem printedLaplaceCD_def (L s r D₀ jDiff : ℝ) :
    printedLaplaceCD L s r D₀ jDiff =
      Real.exp (-laplaceRate s r D₀ * L) * (1 + jDiff) /
        (2 * Real.sqrt (D₀ * (r + s)) * (Real.exp (laplaceRate s r D₀ * L) - 1)) := by rfl

private lemma exp_sub_one_ne_zero_of_ne {u : ℝ} (hu : u ≠ 0) : Real.exp u - 1 ≠ 0 :=
  sub_ne_zero.mpr (mt (Real.exp_eq_one_iff u).mp hu)

private lemma one_sub_exp_neg_ne_zero_of_ne {u : ℝ} (hu : u ≠ 0) : 1 - Real.exp (-u) ≠ 0 :=
  sub_ne_zero.mpr (ne_comm.mp (mt (Real.exp_eq_one_iff (-u)).mp (neg_ne_zero.mpr hu)))

/-- Eq. `(B11)` (`eq:ConstantsRelationAppendix`) holds for `laplaceDiffConstB` and the
repaired `laplaceDiffConstC`. -/
theorem laplaceDiffConst_relation {L s r D₀ : ℝ} (jDiff : ℝ)
    (hL : 0 < L) (hD : 0 < D₀) (hrs : 0 < r + s) :
    laplaceDiffConstC L s r D₀ jDiff =
      ((Real.exp (laplaceRate s r D₀ * L) - 1) / (1 - Real.exp (-laplaceRate s r D₀ * L))) *
        laplaceDiffConstB L s r D₀ jDiff := by
  set q := laplaceRate s r D₀
  have hqL : q * L ≠ 0 := (mul_pos (laplaceRate_pos hD hrs) hL).ne'
  have h1 : 1 - Real.exp (-q * L) ≠ 0 := by
    rw [neg_mul]; exact one_sub_exp_neg_ne_zero_of_ne hqL
  have hm : Real.exp (q * L) * Real.exp (-q * L) = 1 := by
    rw [← Real.exp_add, show q * L + -q * L = 0 by ring, Real.exp_zero]
  have hratio : (Real.exp (q * L) - 1) / (1 - Real.exp (-q * L)) = Real.exp (q * L) :=
    (div_eq_iff h1).mpr (by rw [mul_sub, mul_one, hm])
  rw [laplaceDiffConstC_def, laplaceDiffConstB_def, hratio]
  ring

/-- Erratum disproof `(B12b)`: the printed coefficient with $e^{-qL}$ violates `(B11)`. -/
theorem printedLaplaceCD_ne_repair {L s r D₀ jDiff : ℝ}
    (hL : 0 < L) (hD : 0 < D₀) (hrs : 0 < r + s) (hj : 1 + jDiff ≠ 0) :
    printedLaplaceCD L s r D₀ jDiff ≠
      ((Real.exp (laplaceRate s r D₀ * L) - 1) / (1 - Real.exp (-laplaceRate s r D₀ * L))) *
        laplaceDiffConstB L s r D₀ jDiff := by
  rw [← laplaceDiffConst_relation jDiff hL hD hrs, printedLaplaceCD_def, laplaceDiffConstC_def]
  have hq : 0 < laplaceRate s r D₀ := laplaceRate_pos hD hrs
  have h2 : Real.exp (laplaceRate s r D₀ * L) - 1 ≠ 0 :=
    exp_sub_one_ne_zero_of_ne (mul_pos hq hL).ne'
  have hsq : Real.sqrt (D₀ * (r + s)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hD hrs)).ne'
  have hden : 2 * Real.sqrt (D₀ * (r + s)) * (Real.exp (laplaceRate s r D₀ * L) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hsq) h2
  intro heq
  have hnum := congrArg (· * (2 * Real.sqrt (D₀ * (r + s)) *
    (Real.exp (laplaceRate s r D₀ * L) - 1))) heq
  simp only [div_mul_cancel₀ _ hden] at hnum
  have hexp := mul_right_cancel₀ hj hnum
  have hqL : 0 < laplaceRate s r D₀ * L := mul_pos hq hL
  exact (Real.exp_lt_exp.mpr (by linarith : -laplaceRate s r D₀ * L < laplaceRate s r D₀ * L)).ne
    hexp

/-- Concrete non-vacuity witness for `printedLaplaceCD_ne_repair`. -/
theorem printedLaplaceCD_witness :
    printedLaplaceCD 1 1 1 1 0 ≠
      ((Real.exp (laplaceRate 1 1 1 * 1) - 1) / (1 - Real.exp (-laplaceRate 1 1 1 * 1))) *
        laplaceDiffConstB 1 1 1 1 0 :=
  printedLaplaceCD_ne_repair one_pos one_pos (by norm_num) (by norm_num)

/-- Laplace-transformed diffusion-phase probability density $\hat{P}_D(x, s)$ in Eq. `(B14)`. -/
noncomputable def laplaceDiffDensity (L s r D₀ jDiff x : ℝ) : ℝ :=
  laplaceDiffNormConst s r D₀ jDiff *
    (Real.cosh (laplaceRate s r D₀ * (x - L / 2)) / Real.sinh (laplaceRate s r D₀ * (L / 2)))

theorem laplaceDiffDensity_def (L s r D₀ jDiff x : ℝ) :
    laplaceDiffDensity L s r D₀ jDiff x =
      laplaceDiffNormConst s r D₀ jDiff *
        (Real.cosh (laplaceRate s r D₀ * (x - L / 2)) /
          Real.sinh (laplaceRate s r D₀ * (L / 2))) := by rfl

/-- Spatial derivative $\partial_x \hat{P}_D(x, s)$. -/
noncomputable def laplaceDiffDensityDeriv (L s r D₀ jDiff x : ℝ) : ℝ :=
  laplaceDiffNormConst s r D₀ jDiff * laplaceRate s r D₀ *
    (Real.sinh (laplaceRate s r D₀ * (x - L / 2)) / Real.sinh (laplaceRate s r D₀ * (L / 2)))

theorem laplaceDiffDensityDeriv_def (L s r D₀ jDiff x : ℝ) :
    laplaceDiffDensityDeriv L s r D₀ jDiff x =
      laplaceDiffNormConst s r D₀ jDiff * laplaceRate s r D₀ *
        (Real.sinh (laplaceRate s r D₀ * (x - L / 2)) /
          Real.sinh (laplaceRate s r D₀ * (L / 2))) := by rfl

/-- Equivalence of exponential ansatz `(B10)` with repaired `(B12a)`–`(B12b)` and `(B14)`. -/
theorem laplaceDiffDensity_eq_BC {L s r D₀ : ℝ} (jDiff x : ℝ)
    (hL : L ≠ 0) (hD : 0 < D₀) (hrs : 0 < r + s) :
    laplaceDiffConstB L s r D₀ jDiff * Real.exp (laplaceRate s r D₀ * x) +
        laplaceDiffConstC L s r D₀ jDiff * Real.exp (-laplaceRate s r D₀ * x) =
      laplaceDiffDensity L s r D₀ jDiff x := by
  set q := laplaceRate s r D₀
  have hq : 0 < q := laplaceRate_pos hD hrs
  have hqL : q * L ≠ 0 := mul_ne_zero hq.ne' hL
  have hAB := diffDensity_eq_AB ((1 + jDiff) / Real.sqrt (D₀ * (r + s))) (q * L) (q * x) hqL
  have hdiff : diffDensity ((1 + jDiff) / Real.sqrt (D₀ * (r + s))) (q * L) (q * x) =
      laplaceDiffDensity L s r D₀ jDiff x := by
    rw [diffDensity_def, laplaceDiffDensity_def, laplaceDiffNormConst_def]
    rw [show q * x - q * L / 2 = q * (x - L / 2) by ring, show q * L / 2 = q * (L / 2) by ring]
    ring
  rw [hdiff] at hAB
  rw [hAB, laplaceDiffConstB_def, laplaceDiffConstC_def, Real.exp_neg, neg_mul, Real.exp_neg]
  dsimp only [q] at hqL ⊢
  have hsq : Real.sqrt (D₀ * (r + s)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hD hrs)).ne'
  have hexp : Real.exp (laplaceRate s r D₀ * L) - 1 ≠ 0 := exp_sub_one_ne_zero_of_ne hqL
  have hden : 2 * Real.sqrt (D₀ * (r + s)) * (Real.exp (laplaceRate s r D₀ * L) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hsq) hexp
  have hex : Real.exp (laplaceRate s r D₀ * x) ≠ 0 := Real.exp_ne_zero _
  field_simp [hsq, hexp, hden, hex]

theorem hasDerivAt_laplaceDiffDensity (L s r D₀ jDiff x : ℝ) :
    HasDerivAt (laplaceDiffDensity L s r D₀ jDiff)
      (laplaceDiffDensityDeriv L s r D₀ jDiff x) x := by
  set q := laplaceRate s r D₀
  have hlin : HasDerivAt (fun t : ℝ ↦ q * (t - L / 2)) q x := by
    simpa using ((hasDerivAt_id x).sub_const (L / 2)).const_mul q
  have h2 := (hlin.cosh.div_const (Real.sinh (q * (L / 2)))).const_mul
    (laplaceDiffNormConst s r D₀ jDiff)
  refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
    (laplaceDiffDensity_def L s r D₀ jDiff t).symm)).congr_deriv ?_
  rw [laplaceDiffDensityDeriv_def]; ring

theorem hasDerivAt_laplaceDiffDensityDeriv {L s r D₀ : ℝ} (jDiff x : ℝ)
    (hD : 0 < D₀) (hrs : 0 ≤ r + s) :
    HasDerivAt (laplaceDiffDensityDeriv L s r D₀ jDiff)
      (((s + r) / D₀) * laplaceDiffDensity L s r D₀ jDiff x) x := by
  set q := laplaceRate s r D₀
  have hlin : HasDerivAt (fun t : ℝ ↦ q * (t - L / 2)) q x := by
    simpa using ((hasDerivAt_id x).sub_const (L / 2)).const_mul q
  have h2 := (hlin.sinh.div_const (Real.sinh (q * (L / 2)))).const_mul
    (laplaceDiffNormConst s r D₀ jDiff * q)
  refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
    (laplaceDiffDensityDeriv_def L s r D₀ jDiff t).symm)).congr_deriv ?_
  rw [laplaceDiffDensity_def, ← laplaceRate_sq hD.le hrs]; ring

theorem continuous_laplaceDiffDensity (L s r D₀ jDiff : ℝ) :
    Continuous (laplaceDiffDensity L s r D₀ jDiff) :=
  continuous_iff_continuousAt.mpr
    (fun x ↦ (hasDerivAt_laplaceDiffDensity L s r D₀ jDiff x).continuousAt)

theorem laplaceDiffDensity_periodic (L s r D₀ jDiff : ℝ) :
    laplaceDiffDensity L s r D₀ jDiff 0 = laplaceDiffDensity L s r D₀ jDiff L := by
  rw [laplaceDiffDensity_def, laplaceDiffDensity_def,
    show laplaceRate s r D₀ * (0 - L / 2) = -(laplaceRate s r D₀ * (L - L / 2)) by ring,
    Real.cosh_neg]

/-- Origin jump condition `(B9)` (`eq:jumpcondition_D`). -/
theorem laplaceDiffDensity_jump {L s r D₀ : ℝ} (jDiff : ℝ)
    (hL : L ≠ 0) (hD : 0 < D₀) (hrs : 0 < r + s) :
    D₀ * (laplaceDiffDensityDeriv L s r D₀ jDiff 0 - laplaceDiffDensityDeriv L s r D₀ jDiff L) =
      -(1 + jDiff) := by
  set q := laplaceRate s r D₀
  have hs : Real.sinh (q * (L / 2)) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero (laplaceRate_pos hD hrs).ne' (div_ne_zero hL two_ne_zero))
  have hsq : Real.sqrt (D₀ * (r + s)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hD hrs)).ne'
  have hprod : D₀ * q = Real.sqrt (D₀ * (r + s)) := by
    rw [show q = Real.sqrt ((s + r) / D₀) from laplaceRate_def s r D₀]
    calc D₀ * Real.sqrt ((s + r) / D₀)
        = Real.sqrt (D₀ ^ 2) * Real.sqrt ((s + r) / D₀) := by rw [Real.sqrt_sq hD.le]
      _ = Real.sqrt (D₀ ^ 2 * ((s + r) / D₀)) := (Real.sqrt_mul (sq_nonneg D₀) _).symm
      _ = Real.sqrt (D₀ * (r + s)) := by congr 1; field_simp [hD.ne']; ring
  rw [laplaceDiffDensityDeriv_def, laplaceDiffDensityDeriv_def, laplaceDiffNormConst_def,
    show q * (0 - L / 2) = -(q * (L / 2)) by ring, show q * (L - L / 2) = q * (L / 2) by ring,
    Real.sinh_neg, neg_div, div_self hs]
  calc D₀ * ((1 + jDiff) / (2 * Real.sqrt (D₀ * (r + s))) * q * -1 -
        (1 + jDiff) / (2 * Real.sqrt (D₀ * (r + s))) * q * 1)
      = -(1 + jDiff) * (D₀ * q) / Real.sqrt (D₀ * (r + s)) := by ring
    _ = -(1 + jDiff) := by rw [hprod, mul_div_cancel_right₀ _ hsq]

/-- Total diffusion-phase Laplace mass:
$\int_0^L \hat{P}_D(x, s)\,dx = (1 + j_{\mathrm{diff}}) / (s + r)$. -/
theorem integral_laplaceDiffDensity {L s r D₀ : ℝ} (jDiff : ℝ)
    (hL : L ≠ 0) (hD : 0 < D₀) (hrs : 0 < r + s) :
    ∫ x in (0 : ℝ)..L, laplaceDiffDensity L s r D₀ jDiff x = (1 + jDiff) / (s + r) := by
  have hsr : s + r ≠ 0 := by linarith
  have hint : IntervalIntegrable (laplaceDiffDensity L s r D₀ jDiff) volume 0 L :=
    (continuous_laplaceDiffDensity L s r D₀ jDiff).continuousOn.intervalIntegrable
  have hd : ∀ x ∈ Set.uIcc 0 L,
      HasDerivAt (fun t ↦ (D₀ / (s + r)) * laplaceDiffDensityDeriv L s r D₀ jDiff t)
        (laplaceDiffDensity L s r D₀ jDiff x) x := fun x _ ↦ by
    have h := (hasDerivAt_laplaceDiffDensityDeriv (L := L) jDiff x hD hrs.le).const_mul
      (D₀ / (s + r))
    convert h using 1; field_simp [hD.ne', hsr]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have h_eq : (D₀ / (s + r)) * laplaceDiffDensityDeriv L s r D₀ jDiff L -
      (D₀ / (s + r)) * laplaceDiffDensityDeriv L s r D₀ jDiff 0 =
      -(D₀ * (laplaceDiffDensityDeriv L s r D₀ jDiff 0 -
        laplaceDiffDensityDeriv L s r D₀ jDiff L)) / (s + r) := by ring
  rw [h_eq, laplaceDiffDensity_jump jDiff hL hD hrs]; ring

/-! ### Resetting-phase homogeneous and particular solutions `(B15)`–`(B19)` & errata -/

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x := by
  have hc : HasDerivAt (fun t : ℝ ↦ c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
  exact hc.exp.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_exp_ode {c d b s : ℝ} (x : ℝ) (hd : d ≠ 0)
    (hchar : d * c ^ 2 + b * c - s = 0) :
    HasDerivAt (fun t : ℝ ↦ c * Real.exp (c * t))
      ((s * Real.exp (c * x) - b * (c * Real.exp (c * x))) / d) x := by
  have heq : c * (c * Real.exp (c * x)) =
      (s * Real.exp (c * x) - b * (c * Real.exp (c * x))) / d := by
    rw [eq_div_iff hd]; linear_combination Real.exp (c * x) * hchar
  rw [← heq]; exact (hasDerivAt_exp_mul c x).const_mul c

private lemma exp_char_root {h v D₀ s σ sgn : ℝ} (hv : v ≠ 0) (hD : 0 < D₀) (hs : 0 ≤ s)
    (hσ : σ = 1 ∨ σ = -1) (hsgn : sgn = 1 ∨ sgn = -1) :
    let R := Real.sqrt (h ^ 2 + 4 * D₀ * v ^ 2 * s)
    let c := σ * (h + sgn * R) / (2 * D₀ * v)
    D₀ * c ^ 2 + (-σ * (h / v)) * c - s = 0 := by
  intro R c
  have hR2 : R ^ 2 = h ^ 2 + 4 * D₀ * v ^ 2 * s := Real.sq_sqrt (by positivity)
  dsimp [c]
  rcases hσ with rfl | rfl <;> rcases hsgn with rfl | rfl <;>
    field_simp [hD.ne', hv] <;> linear_combination hR2

/-- Region-1 homogeneous basis solution $\hat{h}_{a_1}(x, s)$ in Eq. `(B18a)`. -/
noncomputable def laplaceHomA1 (h a D₀ s x : ℝ) : ℝ :=
  Real.exp (-x / (2 * D₀ * a) * (h + Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)))

theorem laplaceHomA1_def (h a D₀ s x : ℝ) :
    laplaceHomA1 h a D₀ s x =
      Real.exp (-x / (2 * D₀ * a) * (h + Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s))) := by rfl

/-- Region-1 homogeneous basis solution $\hat{h}_{b_1}(x, s)$ in Eq. `(B18b)`. -/
noncomputable def laplaceHomB1 (h a D₀ s x : ℝ) : ℝ :=
  Real.exp (-x / (2 * D₀ * a) * (h - Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)))

theorem laplaceHomB1_def (h a D₀ s x : ℝ) :
    laplaceHomB1 h a D₀ s x =
      Real.exp (-x / (2 * D₀ * a) * (h - Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s))) := by rfl

/-- Repaired region-2 homogeneous basis solution $\hat{h}_{a_2}(x, s)$ repairing `(B18c)`. -/
noncomputable def laplaceHomA2 (h a L D₀ s x : ℝ) : ℝ :=
  Real.exp (x / (2 * D₀ * (L - a)) * (h + Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)))

theorem laplaceHomA2_def (h a L D₀ s x : ℝ) :
    laplaceHomA2 h a L D₀ s x =
      Real.exp (x / (2 * D₀ * (L - a)) *
        (h + Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s))) := by rfl

/-- Repaired region-2 homogeneous basis solution $\hat{h}_{b_2}(x, s)$ repairing `(B18d)`. -/
noncomputable def laplaceHomB2 (h a L D₀ s x : ℝ) : ℝ :=
  Real.exp (x / (2 * D₀ * (L - a)) * (h - Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)))

theorem laplaceHomB2_def (h a L D₀ s x : ℝ) :
    laplaceHomB2 h a L D₀ s x =
      Real.exp (x / (2 * D₀ * (L - a)) *
        (h - Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s))) := by rfl

/-- Spatial derivative $\partial_x \hat{h}_{a_1}(x, s)$. -/
noncomputable def laplaceHomA1Deriv (h a D₀ s x : ℝ) : ℝ :=
  (-(h + Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * a)) * laplaceHomA1 h a D₀ s x

theorem laplaceHomA1Deriv_def (h a D₀ s x : ℝ) :
    laplaceHomA1Deriv h a D₀ s x =
      (-(h + Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * a)) *
        laplaceHomA1 h a D₀ s x := by rfl

/-- Spatial derivative $\partial_x \hat{h}_{b_1}(x, s)$. -/
noncomputable def laplaceHomB1Deriv (h a D₀ s x : ℝ) : ℝ :=
  (-(h - Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * a)) * laplaceHomB1 h a D₀ s x

theorem laplaceHomB1Deriv_def (h a D₀ s x : ℝ) :
    laplaceHomB1Deriv h a D₀ s x =
      (-(h - Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * a)) *
        laplaceHomB1 h a D₀ s x := by rfl

/-- Spatial derivative $\partial_x \hat{h}_{a_2}(x, s)$. -/
noncomputable def laplaceHomA2Deriv (h a L D₀ s x : ℝ) : ℝ :=
  ((h + Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) / (2 * D₀ * (L - a))) *
    laplaceHomA2 h a L D₀ s x

theorem laplaceHomA2Deriv_def (h a L D₀ s x : ℝ) :
    laplaceHomA2Deriv h a L D₀ s x =
      ((h + Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) / (2 * D₀ * (L - a))) *
        laplaceHomA2 h a L D₀ s x := by rfl

/-- Spatial derivative $\partial_x \hat{h}_{b_2}(x, s)$. -/
noncomputable def laplaceHomB2Deriv (h a L D₀ s x : ℝ) : ℝ :=
  ((h - Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) / (2 * D₀ * (L - a))) *
    laplaceHomB2 h a L D₀ s x

theorem laplaceHomB2Deriv_def (h a L D₀ s x : ℝ) :
    laplaceHomB2Deriv h a L D₀ s x =
      ((h - Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) / (2 * D₀ * (L - a))) *
        laplaceHomB2 h a L D₀ s x := by rfl

theorem hasDerivAt_laplaceHomA1 (h a D₀ s x : ℝ) :
    HasDerivAt (laplaceHomA1 h a D₀ s) (laplaceHomA1Deriv h a D₀ s x) x := by
  have hd := hasDerivAt_exp_mul (-(h + Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * a)) x
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [laplaceHomA1_def]; congr 1; ring
  · rw [laplaceHomA1Deriv_def, laplaceHomA1_def]; congr 2; ring

theorem hasDerivAt_laplaceHomB1 (h a D₀ s x : ℝ) :
    HasDerivAt (laplaceHomB1 h a D₀ s) (laplaceHomB1Deriv h a D₀ s x) x := by
  have hd := hasDerivAt_exp_mul (-(h - Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * a)) x
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [laplaceHomB1_def]; congr 1; ring
  · rw [laplaceHomB1Deriv_def, laplaceHomB1_def]; congr 2; ring

theorem hasDerivAt_laplaceHomA2 (h a L D₀ s x : ℝ) :
    HasDerivAt (laplaceHomA2 h a L D₀ s) (laplaceHomA2Deriv h a L D₀ s x) x := by
  have hd := hasDerivAt_exp_mul
    ((h + Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) / (2 * D₀ * (L - a))) x
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [laplaceHomA2_def]; congr 1; ring
  · rw [laplaceHomA2Deriv_def, laplaceHomA2_def]; congr 2; ring

theorem hasDerivAt_laplaceHomB2 (h a L D₀ s x : ℝ) :
    HasDerivAt (laplaceHomB2 h a L D₀ s) (laplaceHomB2Deriv h a L D₀ s x) x := by
  have hd := hasDerivAt_exp_mul
    ((h - Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) / (2 * D₀ * (L - a))) x
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [laplaceHomB2_def]; congr 1; ring
  · rw [laplaceHomB2Deriv_def, laplaceHomB2_def]; congr 2; ring

theorem hasDerivAt_laplaceHomA1_ode {h a D₀ s : ℝ} (x : ℝ)
    (ha : a ≠ 0) (hD : 0 < D₀) (hs : 0 ≤ s) :
    HasDerivAt (laplaceHomA1Deriv h a D₀ s)
      ((s * laplaceHomA1 h a D₀ s x - (h / a) * laplaceHomA1Deriv h a D₀ s x) / D₀) x := by
  have hchar := exp_char_root (h := h) (v := a) (s := s) ha hD hs (Or.inr rfl) (Or.inl rfl)
  dsimp only at hchar
  rw [show -(-1 : ℝ) * (h / a) = h / a by ring,
    show (-1 : ℝ) * (h + 1 * Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * a) =
      -(h + Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * a) by ring] at hchar
  have hd := hasDerivAt_exp_ode x hD.ne' hchar
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [laplaceHomA1Deriv_def, laplaceHomA1_def]; congr 2; ring
  · rw [laplaceHomA1Deriv_def, laplaceHomA1_def]
    rw [show -(h + Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * a) * x =
      -x / (2 * D₀ * a) * (h + Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) by ring]

theorem hasDerivAt_laplaceHomB1_ode {h a D₀ s : ℝ} (x : ℝ)
    (ha : a ≠ 0) (hD : 0 < D₀) (hs : 0 ≤ s) :
    HasDerivAt (laplaceHomB1Deriv h a D₀ s)
      ((s * laplaceHomB1 h a D₀ s x - (h / a) * laplaceHomB1Deriv h a D₀ s x) / D₀) x := by
  have hchar := exp_char_root (h := h) (v := a) (s := s) ha hD hs (Or.inr rfl) (Or.inr rfl)
  dsimp only at hchar
  rw [show -(-1 : ℝ) * (h / a) = h / a by ring,
    show (-1 : ℝ) * (h + (-1 : ℝ) * Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * a) =
      -(h - Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * a) by ring] at hchar
  have hd := hasDerivAt_exp_ode x hD.ne' hchar
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [laplaceHomB1Deriv_def, laplaceHomB1_def]; congr 2; ring
  · rw [laplaceHomB1Deriv_def, laplaceHomB1_def]
    rw [show -(h - Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * a) * x =
      -x / (2 * D₀ * a) * (h - Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) by ring]

theorem hasDerivAt_laplaceHomA2_ode {h a L D₀ s : ℝ} (x : ℝ)
    (haL : L - a ≠ 0) (hD : 0 < D₀) (hs : 0 ≤ s) :
    HasDerivAt (laplaceHomA2Deriv h a L D₀ s)
      ((s * laplaceHomA2 h a L D₀ s x + (h / (L - a)) * laplaceHomA2Deriv h a L D₀ s x) / D₀)
      x := by
  have hchar := exp_char_root (h := h) (v := L - a) (s := s) haL hD hs (Or.inl rfl) (Or.inl rfl)
  dsimp only at hchar
  rw [show -(1 : ℝ) * (h / (L - a)) = -h / (L - a) by ring,
    show (1 : ℝ) * (h + 1 * Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) /
      (2 * D₀ * (L - a)) =
      (h + Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) / (2 * D₀ * (L - a)) by ring] at hchar
  have hd := hasDerivAt_exp_ode x hD.ne' hchar
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [laplaceHomA2Deriv_def, laplaceHomA2_def]; congr 2; ring
  · rw [laplaceHomA2Deriv_def, laplaceHomA2_def]
    rw [show (h + Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) / (2 * D₀ * (L - a)) * x =
      x / (2 * D₀ * (L - a)) * (h + Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) by ring]
    ring

theorem hasDerivAt_laplaceHomB2_ode {h a L D₀ s : ℝ} (x : ℝ)
    (haL : L - a ≠ 0) (hD : 0 < D₀) (hs : 0 ≤ s) :
    HasDerivAt (laplaceHomB2Deriv h a L D₀ s)
      ((s * laplaceHomB2 h a L D₀ s x + (h / (L - a)) * laplaceHomB2Deriv h a L D₀ s x) / D₀)
      x := by
  have hchar := exp_char_root (h := h) (v := L - a) (s := s) haL hD hs (Or.inl rfl) (Or.inr rfl)
  dsimp only at hchar
  rw [show -(1 : ℝ) * (h / (L - a)) = -h / (L - a) by ring,
    show (1 : ℝ) * (h + (-1 : ℝ) * Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) /
      (2 * D₀ * (L - a)) =
      (h - Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) / (2 * D₀ * (L - a)) by ring] at hchar
  have hd := hasDerivAt_exp_ode x hD.ne' hchar
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [laplaceHomB2Deriv_def, laplaceHomB2_def]; congr 2; ring
  · rw [laplaceHomB2Deriv_def, laplaceHomB2_def]
    rw [show (h - Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) / (2 * D₀ * (L - a)) * x =
      x / (2 * D₀ * (L - a)) * (h - Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) by ring]
    ring

/-- Printed $\hat{h}_{a_2}^{\mathrm{printed}}(x, s)$ in `(B18c)` with $a^2$ instead of
$(L - a)^2$. -/
noncomputable def printedLaplaceHomA2 (h a L D₀ s x : ℝ) : ℝ :=
  Real.exp (x / (2 * D₀ * (L - a)) * (h + Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)))

theorem printedLaplaceHomA2_def (h a L D₀ s x : ℝ) :
    printedLaplaceHomA2 h a L D₀ s x =
      Real.exp (x / (2 * D₀ * (L - a)) *
        (h + Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s))) := by rfl

/-- Printed $\hat{h}_{b_2}^{\mathrm{printed}}(x, s)$ in `(B18d)` with $a^2$ instead of
$(L - a)^2$. -/
noncomputable def printedLaplaceHomB2 (h a L D₀ s x : ℝ) : ℝ :=
  Real.exp (x / (2 * D₀ * (L - a)) * (h - Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)))

theorem printedLaplaceHomB2_def (h a L D₀ s x : ℝ) :
    printedLaplaceHomB2 h a L D₀ s x =
      Real.exp (x / (2 * D₀ * (L - a)) *
        (h - Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s))) := by rfl

private lemma exp_printedHom2_ode_false {h a L D₀ s x sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hD : 0 < D₀) (ha0 : 0 < a) (haL : a < L) (hs : 0 < s) (hasym : a ≠ L - a) :
    let c := (h + sgn * Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * (L - a))
    D₀ * deriv (deriv (fun t : ℝ ↦ Real.exp (c * t))) x -
        (h / (L - a)) * deriv (fun t : ℝ ↦ Real.exp (c * t)) x - s * Real.exp (c * x) ≠ 0 := by
  set R := Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)
  intro c
  have hd1 : deriv (fun t : ℝ ↦ Real.exp (c * t)) = fun t : ℝ ↦ c * Real.exp (c * t) :=
    funext (fun t ↦ (hasDerivAt_exp_mul c t).deriv)
  have hd2 : deriv (deriv (fun t : ℝ ↦ Real.exp (c * t))) x = c * (c * Real.exp (c * x)) := by
    rw [hd1]; exact ((hasDerivAt_exp_mul c x).const_mul c).deriv
  rw [hd2, hd1]
  have hLa : L - a ≠ 0 := (sub_pos.mpr haL).ne'
  have hR2 : R ^ 2 = h ^ 2 + 4 * D₀ * a ^ 2 * s := Real.sq_sqrt (by positivity)
  have hres : D₀ * (c * (c * Real.exp (c * x))) - (h / (L - a)) * (c * Real.exp (c * x)) -
        s * Real.exp (c * x) =
      (s * (a ^ 2 - (L - a) ^ 2) / (L - a) ^ 2) * Real.exp (c * x) := by
    set E := Real.exp (c * x)
    dsimp [c]
    rcases hsgn with rfl | rfl <;> field_simp [hD.ne', hLa] <;>
      linear_combination E * hR2
  rw [hres]
  have hfac : a ^ 2 - (L - a) ^ 2 = (a + (L - a)) * (a - (L - a)) := by ring
  have hsq_ne : a ^ 2 - (L - a) ^ 2 ≠ 0 := by
    rw [hfac]; exact mul_ne_zero (by linarith) (sub_ne_zero.mpr hasym)
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hs.ne' hsq_ne) (pow_ne_zero 2 hLa))
    (Real.exp_ne_zero _)

/-- Erratum disproof `(B18c)`: printed $\hat{h}_{a_2}$ fails the region-2 homogeneous ODE
whenever $a \neq L - a$ and $s > 0$. -/
theorem printedLaplaceHomA2_ode_false {h a L D₀ s : ℝ} (x : ℝ)
    (hD : 0 < D₀) (ha0 : 0 < a) (haL : a < L) (hs : 0 < s) (hasym : a ≠ L - a) :
    D₀ * deriv (deriv (printedLaplaceHomA2 h a L D₀ s)) x -
        (h / (L - a)) * deriv (printedLaplaceHomA2 h a L D₀ s) x -
        s * printedLaplaceHomA2 h a L D₀ s x ≠ 0 := by
  rw [show printedLaplaceHomA2 h a L D₀ s = fun t : ℝ ↦
      Real.exp (((h + 1 * Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * (L - a))) * t)
      from funext (fun t ↦ by rw [printedLaplaceHomA2_def]; congr 1; ring)]
  exact exp_printedHom2_ode_false (Or.inl rfl) hD ha0 haL hs hasym

/-- Erratum disproof `(B18d)`: printed $\hat{h}_{b_2}$ fails the region-2 homogeneous ODE
whenever $a \neq L - a$ and $s > 0$. -/
theorem printedLaplaceHomB2_ode_false {h a L D₀ s : ℝ} (x : ℝ)
    (hD : 0 < D₀) (ha0 : 0 < a) (haL : a < L) (hs : 0 < s) (hasym : a ≠ L - a) :
    D₀ * deriv (deriv (printedLaplaceHomB2 h a L D₀ s)) x -
        (h / (L - a)) * deriv (printedLaplaceHomB2 h a L D₀ s) x -
        s * printedLaplaceHomB2 h a L D₀ s x ≠ 0 := by
  rw [show printedLaplaceHomB2 h a L D₀ s = fun t : ℝ ↦
      Real.exp (((h + (-1) * Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) /
        (2 * D₀ * (L - a))) * t) from
      funext (fun t ↦ by rw [printedLaplaceHomB2_def]; congr 1; ring)]
  exact exp_printedHom2_ode_false (Or.inr rfl) hD ha0 haL hs hasym

/-- Concrete non-vacuity witness for `(B18c)`–`(B18d)` erratum disproofs. -/
theorem printedLaplaceHom2_ode_witness :
    (1 : ℝ) * deriv (deriv (printedLaplaceHomA2 1 (1 / 3) 1 1 1)) 0 -
        (1 / (1 - 1 / 3)) * deriv (printedLaplaceHomA2 1 (1 / 3) 1 1 1) 0 -
        1 * printedLaplaceHomA2 1 (1 / 3) 1 1 1 0 ≠ 0 ∧
      (1 : ℝ) * deriv (deriv (printedLaplaceHomB2 1 (1 / 3) 1 1 1)) 0 -
        (1 / (1 - 1 / 3)) * deriv (printedLaplaceHomB2 1 (1 / 3) 1 1 1) 0 -
        1 * printedLaplaceHomB2 1 (1 / 3) 1 1 1 0 ≠ 0 :=
  ⟨printedLaplaceHomA2_ode_false 0 one_pos (by norm_num) (by norm_num) one_pos (by norm_num),
    printedLaplaceHomB2_ode_false 0 one_pos (by norm_num) (by norm_num) one_pos (by norm_num)⟩

/-- Repaired region-1 particular solution $\hat{g}^{[1]}(x, s)$ repairing Eq. `(B19a)` with
denominator $(r+s) h^2 - D_0 r^2 a^2$. -/
noncomputable def laplacePart1 (h a L D₀ s r jDiff x : ℝ) : ℝ :=
  laplaceDiffNormConst s r D₀ jDiff *
    ((D₀ * r * a ^ 2) / ((r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2)) *
    ((r * Real.cosh (laplaceRate s r D₀ * (x - L / 2)) -
      laplaceRate s r D₀ * (h / a) * Real.sinh (laplaceRate s r D₀ * (x - L / 2))) /
      Real.sinh (laplaceRate s r D₀ * (L / 2)))

theorem laplacePart1_def (h a L D₀ s r jDiff x : ℝ) :
    laplacePart1 h a L D₀ s r jDiff x =
      laplaceDiffNormConst s r D₀ jDiff *
        ((D₀ * r * a ^ 2) / ((r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2)) *
        ((r * Real.cosh (laplaceRate s r D₀ * (x - L / 2)) -
          laplaceRate s r D₀ * (h / a) * Real.sinh (laplaceRate s r D₀ * (x - L / 2))) /
          Real.sinh (laplaceRate s r D₀ * (L / 2))) := by rfl

/-- Spatial derivative $\partial_x \hat{g}^{[1]}(x, s)$. -/
noncomputable def laplacePart1Deriv (h a L D₀ s r jDiff x : ℝ) : ℝ :=
  laplaceDiffNormConst s r D₀ jDiff *
    ((D₀ * r * a ^ 2) / ((r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2)) *
    ((r * laplaceRate s r D₀ * Real.sinh (laplaceRate s r D₀ * (x - L / 2)) -
      laplaceRate s r D₀ ^ 2 * (h / a) * Real.cosh (laplaceRate s r D₀ * (x - L / 2))) /
      Real.sinh (laplaceRate s r D₀ * (L / 2)))

theorem laplacePart1Deriv_def (h a L D₀ s r jDiff x : ℝ) :
    laplacePart1Deriv h a L D₀ s r jDiff x =
      laplaceDiffNormConst s r D₀ jDiff *
        ((D₀ * r * a ^ 2) / ((r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2)) *
        ((r * laplaceRate s r D₀ * Real.sinh (laplaceRate s r D₀ * (x - L / 2)) -
          laplaceRate s r D₀ ^ 2 * (h / a) * Real.cosh (laplaceRate s r D₀ * (x - L / 2))) /
          Real.sinh (laplaceRate s r D₀ * (L / 2))) := by rfl

/-- Repaired region-2 particular solution $\hat{g}^{[2]}(x, s)$ repairing Eq. `(B19b)` with
denominator $(r+s) h^2 - D_0 r^2 (L - a)^2$. -/
noncomputable def laplacePart2 (h a L D₀ s r jDiff x : ℝ) : ℝ :=
  laplaceDiffNormConst s r D₀ jDiff *
    ((D₀ * r * (L - a) ^ 2) / ((r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2)) *
    ((r * Real.cosh (laplaceRate s r D₀ * (x - L / 2)) +
      laplaceRate s r D₀ * (h / (L - a)) * Real.sinh (laplaceRate s r D₀ * (x - L / 2))) /
      Real.sinh (laplaceRate s r D₀ * (L / 2)))

theorem laplacePart2_def (h a L D₀ s r jDiff x : ℝ) :
    laplacePart2 h a L D₀ s r jDiff x =
      laplaceDiffNormConst s r D₀ jDiff *
        ((D₀ * r * (L - a) ^ 2) / ((r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2)) *
        ((r * Real.cosh (laplaceRate s r D₀ * (x - L / 2)) +
          laplaceRate s r D₀ * (h / (L - a)) * Real.sinh (laplaceRate s r D₀ * (x - L / 2))) /
          Real.sinh (laplaceRate s r D₀ * (L / 2))) := by rfl

/-- Spatial derivative $\partial_x \hat{g}^{[2]}(x, s)$. -/
noncomputable def laplacePart2Deriv (h a L D₀ s r jDiff x : ℝ) : ℝ :=
  laplaceDiffNormConst s r D₀ jDiff *
    ((D₀ * r * (L - a) ^ 2) / ((r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2)) *
    ((r * laplaceRate s r D₀ * Real.sinh (laplaceRate s r D₀ * (x - L / 2)) +
      laplaceRate s r D₀ ^ 2 * (h / (L - a)) * Real.cosh (laplaceRate s r D₀ * (x - L / 2))) /
      Real.sinh (laplaceRate s r D₀ * (L / 2)))

theorem laplacePart2Deriv_def (h a L D₀ s r jDiff x : ℝ) :
    laplacePart2Deriv h a L D₀ s r jDiff x =
      laplaceDiffNormConst s r D₀ jDiff *
        ((D₀ * r * (L - a) ^ 2) / ((r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2)) *
        ((r * laplaceRate s r D₀ * Real.sinh (laplaceRate s r D₀ * (x - L / 2)) +
          laplaceRate s r D₀ ^ 2 * (h / (L - a)) * Real.cosh (laplaceRate s r D₀ * (x - L / 2))) /
          Real.sinh (laplaceRate s r D₀ * (L / 2))) := by rfl

private lemma hasDerivAt_hyp_lin (q L α β x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ α * Real.cosh (q * (t - L / 2)) + β * Real.sinh (q * (t - L / 2)))
      (α * q * Real.sinh (q * (x - L / 2)) + β * q * Real.cosh (q * (x - L / 2))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ q * (t - L / 2)) q x := by
    simpa using ((hasDerivAt_id x).sub_const (L / 2)).const_mul q
  exact ((hlin.cosh.const_mul α).fun_add (hlin.sinh.const_mul β)).congr_deriv (by ring)

private lemma hasDerivAt_part_pair (K r v h q L sgn x : ℝ) :
    let S0 := Real.sinh (q * (L / 2))
    let g := fun t : ℝ ↦ K * ((r * Real.cosh (q * (t - L / 2)) -
      sgn * q * (h / v) * Real.sinh (q * (t - L / 2))) / S0)
    let g' := fun t : ℝ ↦ K * ((r * q * Real.sinh (q * (t - L / 2)) -
      sgn * q ^ 2 * (h / v) * Real.cosh (q * (t - L / 2))) / S0)
    HasDerivAt g (g' x) x ∧
      HasDerivAt g' (K * ((r * q ^ 2 * Real.cosh (q * (x - L / 2)) -
        sgn * q ^ 3 * (h / v) * Real.sinh (q * (x - L / 2))) / S0)) x := by
  intro S0 g g'
  constructor
  · have hd := ((hasDerivAt_hyp_lin q L r (-sgn * q * (h / v)) x).div_const S0).const_mul K
    rw [show (fun t : ℝ ↦ K * ((r * Real.cosh (q * (t - L / 2)) +
        (-sgn * q * (h / v)) * Real.sinh (q * (t - L / 2))) / S0)) = g from
        funext (fun t ↦ by dsimp [g]; ring)] at hd
    convert hd using 1; dsimp [g']; ring
  · have hd := ((hasDerivAt_hyp_lin q L (-sgn * q ^ 2 * (h / v)) (r * q) x).div_const
      S0).const_mul K
    rw [show (fun t : ℝ ↦ K * (((-sgn * q ^ 2 * (h / v)) * Real.cosh (q * (t - L / 2)) +
        (r * q) * Real.sinh (q * (t - L / 2))) / S0)) = g' from
        funext (fun t ↦ by dsimp [g']; ring)] at hd
    convert hd using 1; ring

private lemma hasDerivAt_part_ode_rhs {A r D₀ v h q L s sgn x : ℝ}
    (hv : v ≠ 0) (hD : D₀ ≠ 0) (hq2 : q ^ 2 = (s + r) / D₀) (hsgn : sgn = 1 ∨ sgn = -1)
    (hden : (r + s) * h ^ 2 - D₀ * r ^ 2 * v ^ 2 ≠ 0) :
    let K := A * (D₀ * r * v ^ 2 / ((r + s) * h ^ 2 - D₀ * r ^ 2 * v ^ 2))
    let S0 := Real.sinh (q * (L / 2))
    let gx := K * ((r * Real.cosh (q * (x - L / 2)) -
      sgn * q * (h / v) * Real.sinh (q * (x - L / 2))) / S0)
    let gx' := K * ((r * q * Real.sinh (q * (x - L / 2)) -
      sgn * q ^ 2 * (h / v) * Real.cosh (q * (x - L / 2))) / S0)
    let pD := A * (Real.cosh (q * (x - L / 2)) / S0)
    K * ((r * q ^ 2 * Real.cosh (q * (x - L / 2)) -
        sgn * q ^ 3 * (h / v) * Real.sinh (q * (x - L / 2))) / S0) =
      ((s * gx - r * pD) - sgn * (h / v) * gx') / D₀ := by
  intro K S0 gx gx' pD
  dsimp [K, gx, gx', pD]
  rw [show q ^ 3 = q ^ 2 * q by ring, hq2]
  by_cases hS0 : S0 = 0
  · simp [hS0]
  · set C := Real.cosh (q * (x - L / 2))
    set S := Real.sinh (q * (x - L / 2))
    rcases hsgn with rfl | rfl <;> field_simp [hv, hD, hden, hS0] <;> ring

theorem hasDerivAt_laplacePart1 (h a L D₀ s r jDiff x : ℝ) :
    HasDerivAt (laplacePart1 h a L D₀ s r jDiff)
      (laplacePart1Deriv h a L D₀ s r jDiff x) x := by
  have hd := (hasDerivAt_part_pair (laplaceDiffNormConst s r D₀ jDiff *
    ((D₀ * r * a ^ 2) / ((r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2)))
    r a h (laplaceRate s r D₀) L 1 x).1
  rw [show (fun t : ℝ ↦ _ * ((r * Real.cosh (laplaceRate s r D₀ * (t - L / 2)) -
      1 * laplaceRate s r D₀ * (h / a) * Real.sinh (laplaceRate s r D₀ * (t - L / 2))) /
      Real.sinh (laplaceRate s r D₀ * (L / 2)))) = laplacePart1 h a L D₀ s r jDiff from
      funext (fun t ↦ by rw [laplacePart1_def]; ring)] at hd
  convert hd using 1; rw [laplacePart1Deriv_def]; ring

theorem hasDerivAt_laplacePart2 (h a L D₀ s r jDiff x : ℝ) :
    HasDerivAt (laplacePart2 h a L D₀ s r jDiff)
      (laplacePart2Deriv h a L D₀ s r jDiff x) x := by
  have hd := (hasDerivAt_part_pair (laplaceDiffNormConst s r D₀ jDiff *
    ((D₀ * r * (L - a) ^ 2) / ((r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2)))
    r (L - a) h (laplaceRate s r D₀) L (-1) x).1
  rw [show (fun t : ℝ ↦ _ * ((r * Real.cosh (laplaceRate s r D₀ * (t - L / 2)) -
      (-1) * laplaceRate s r D₀ * (h / (L - a)) * Real.sinh (laplaceRate s r D₀ * (t - L / 2))) /
      Real.sinh (laplaceRate s r D₀ * (L / 2)))) = laplacePart2 h a L D₀ s r jDiff from
      funext (fun t ↦ by rw [laplacePart2_def]; ring)] at hd
  convert hd using 1; rw [laplacePart2Deriv_def]; ring

theorem hasDerivAt_laplacePart1_ode {h a L D₀ s r : ℝ} (jDiff x : ℝ)
    (ha : a ≠ 0) (hD : 0 < D₀) (hrs : 0 ≤ r + s)
    (hden : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0) :
    HasDerivAt (laplacePart1Deriv h a L D₀ s r jDiff)
      (((s * laplacePart1 h a L D₀ s r jDiff x - r * laplaceDiffDensity L s r D₀ jDiff x) -
        (h / a) * laplacePart1Deriv h a L D₀ s r jDiff x) / D₀) x := by
  have hd := (hasDerivAt_part_pair (laplaceDiffNormConst s r D₀ jDiff *
    ((D₀ * r * a ^ 2) / ((r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2)))
    r a h (laplaceRate s r D₀) L 1 x).2
  have hrhs := hasDerivAt_part_ode_rhs (A := laplaceDiffNormConst s r D₀ jDiff) (r := r)
    (v := a) (h := h) (L := L) (s := s) (x := x)
    ha hD.ne' (laplaceRate_sq hD.le hrs) (Or.inl rfl) hden
  rw [show (fun t : ℝ ↦ _ * ((r * laplaceRate s r D₀ *
      Real.sinh (laplaceRate s r D₀ * (t - L / 2)) -
      1 * laplaceRate s r D₀ ^ 2 * (h / a) * Real.cosh (laplaceRate s r D₀ * (t - L / 2))) /
      Real.sinh (laplaceRate s r D₀ * (L / 2)))) = laplacePart1Deriv h a L D₀ s r jDiff from
      funext (fun t ↦ by rw [laplacePart1Deriv_def]; ring)] at hd
  rw [hrhs] at hd
  convert hd using 2
  rw [laplacePart1_def, laplacePart1Deriv_def, laplaceDiffDensity_def]; ring

theorem hasDerivAt_laplacePart2_ode {h a L D₀ s r : ℝ} (jDiff x : ℝ)
    (haL : L - a ≠ 0) (hD : 0 < D₀) (hrs : 0 ≤ r + s)
    (hden : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) :
    HasDerivAt (laplacePart2Deriv h a L D₀ s r jDiff)
      (((s * laplacePart2 h a L D₀ s r jDiff x - r * laplaceDiffDensity L s r D₀ jDiff x) +
        (h / (L - a)) * laplacePart2Deriv h a L D₀ s r jDiff x) / D₀) x := by
  have hd := (hasDerivAt_part_pair (laplaceDiffNormConst s r D₀ jDiff *
    ((D₀ * r * (L - a) ^ 2) / ((r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2)))
    r (L - a) h (laplaceRate s r D₀) L (-1) x).2
  have hrhs := hasDerivAt_part_ode_rhs (A := laplaceDiffNormConst s r D₀ jDiff) (r := r)
    (v := L - a) (h := h) (L := L) (s := s) (x := x)
    haL hD.ne' (laplaceRate_sq hD.le hrs) (Or.inr rfl) hden
  rw [show (fun t : ℝ ↦ _ * ((r * laplaceRate s r D₀ *
      Real.sinh (laplaceRate s r D₀ * (t - L / 2)) -
      (-1) * laplaceRate s r D₀ ^ 2 * (h / (L - a)) *
        Real.cosh (laplaceRate s r D₀ * (t - L / 2))) /
      Real.sinh (laplaceRate s r D₀ * (L / 2)))) = laplacePart2Deriv h a L D₀ s r jDiff from
      funext (fun t ↦ by rw [laplacePart2Deriv_def]; ring)] at hd
  rw [hrhs] at hd
  convert hd using 2
  rw [laplacePart2_def, laplacePart2Deriv_def, laplaceDiffDensity_def]; ring

/-- Printed region-1 particular solution $\hat{g}^{[1]}_{\mathrm{printed}}(x, s)$ in Eq. `(B19a)`
with $(r + s) h^2 - D_0 r a^2$ in place of $(r + s) h^2 - D_0 r^2 a^2$. -/
noncomputable def printedLaplacePart1 (h a L D₀ s r jDiff x : ℝ) : ℝ :=
  laplaceDiffNormConst s r D₀ jDiff *
    ((D₀ * r * a ^ 2) / ((r + s) * h ^ 2 - D₀ * r * a ^ 2)) *
    ((r * Real.cosh (laplaceRate s r D₀ * (x - L / 2)) -
      laplaceRate s r D₀ * (h / a) * Real.sinh (laplaceRate s r D₀ * (x - L / 2))) /
      Real.sinh (laplaceRate s r D₀ * (L / 2)))

theorem printedLaplacePart1_def (h a L D₀ s r jDiff x : ℝ) :
    printedLaplacePart1 h a L D₀ s r jDiff x =
      laplaceDiffNormConst s r D₀ jDiff *
        ((D₀ * r * a ^ 2) / ((r + s) * h ^ 2 - D₀ * r * a ^ 2)) *
        ((r * Real.cosh (laplaceRate s r D₀ * (x - L / 2)) -
          laplaceRate s r D₀ * (h / a) * Real.sinh (laplaceRate s r D₀ * (x - L / 2))) /
          Real.sinh (laplaceRate s r D₀ * (L / 2))) := by rfl

/-- Erratum disproof `(B19a)`: the printed particular solution fails `(B16a)` whenever
$r \neq 1$, $r \neq 0$, $1 + j_{\mathrm{diff}} \neq 0$, and the printed denominator is nonzero. -/
theorem printedLaplacePart1_ode_false {h a L D₀ s r jDiff : ℝ} (x : ℝ)
    (hL : L ≠ 0) (ha : a ≠ 0) (hD : 0 < D₀) (hrs : 0 < r + s)
    (hr : r ≠ 0) (hr1 : r ≠ 1) (hj : 1 + jDiff ≠ 0)
    (hden : (r + s) * h ^ 2 - D₀ * r * a ^ 2 ≠ 0) :
    D₀ * deriv (deriv (printedLaplacePart1 h a L D₀ s r jDiff)) x +
        (h / a) * deriv (printedLaplacePart1 h a L D₀ s r jDiff) x -
        s * printedLaplacePart1 h a L D₀ s r jDiff x +
        r * laplaceDiffDensity L s r D₀ jDiff x ≠ 0 := by
  set q := laplaceRate s r D₀
  set K := laplaceDiffNormConst s r D₀ jDiff *
    ((D₀ * r * a ^ 2) / ((r + s) * h ^ 2 - D₀ * r * a ^ 2))
  set S0 := Real.sinh (q * (L / 2))
  have hd1 : deriv (printedLaplacePart1 h a L D₀ s r jDiff) = fun t ↦ K *
      ((r * q * Real.sinh (q * (t - L / 2)) - q ^ 2 * (h / a) * Real.cosh (q * (t - L / 2))) /
        S0) := by
    ext t
    have hp := (hasDerivAt_part_pair K r a h q L 1 t).1
    rw [show (fun u : ℝ ↦ K * ((r * Real.cosh (q * (u - L / 2)) -
        1 * q * (h / a) * Real.sinh (q * (u - L / 2))) / S0)) =
        printedLaplacePart1 h a L D₀ s r jDiff from
        funext (fun u ↦ by rw [printedLaplacePart1_def]; ring)] at hp
    simpa [mul_one, one_mul] using hp.deriv
  have hd2 : deriv (deriv (printedLaplacePart1 h a L D₀ s r jDiff)) x =
      K * ((r * q ^ 2 * Real.cosh (q * (x - L / 2)) -
        q ^ 3 * (h / a) * Real.sinh (q * (x - L / 2))) / S0) := by
    rw [hd1]
    have hp := (hasDerivAt_part_pair K r a h q L 1 x).2
    simpa [one_mul] using hp.deriv
  rw [hd2, hd1, printedLaplacePart1_def, laplaceDiffDensity_def]
  have hS0 : S0 ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero (laplaceRate_pos hD hrs).ne' (div_ne_zero hL two_ne_zero))
  have hq2 : q ^ 2 = (s + r) / D₀ := laplaceRate_sq hD.le hrs.le
  have hres :
      D₀ * (K * ((r * q ^ 2 * Real.cosh (q * (x - L / 2)) -
          q ^ 3 * (h / a) * Real.sinh (q * (x - L / 2))) / S0)) +
        (h / a) * (K * ((r * q * Real.sinh (q * (x - L / 2)) -
          q ^ 2 * (h / a) * Real.cosh (q * (x - L / 2))) / S0)) -
        s * (laplaceDiffNormConst s r D₀ jDiff *
          ((D₀ * r * a ^ 2) / ((r + s) * h ^ 2 - D₀ * r * a ^ 2)) *
          ((r * Real.cosh (q * (x - L / 2)) -
            q * (h / a) * Real.sinh (q * (x - L / 2))) / S0)) +
        r * (laplaceDiffNormConst s r D₀ jDiff * (Real.cosh (q * (x - L / 2)) / S0)) =
      (D₀ * r ^ 2 * (r - 1) * a ^ 2 / ((r + s) * h ^ 2 - D₀ * r * a ^ 2)) *
        (laplaceDiffNormConst s r D₀ jDiff * (Real.cosh (q * (x - L / 2)) / S0)) := by
    dsimp [K]; rw [show q ^ 3 = q ^ 2 * q by ring, hq2]; field_simp [hD.ne', ha, hden, hS0]; ring
  rw [hres]
  have hA : laplaceDiffNormConst s r D₀ jDiff ≠ 0 := by
    rw [laplaceDiffNormConst_def]
    exact div_ne_zero hj (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (mul_pos hD hrs)).ne')
  exact mul_ne_zero
    (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hD.ne' (pow_ne_zero 2 hr))
      (sub_ne_zero.mpr hr1)) (pow_ne_zero 2 ha)) hden)
    (mul_ne_zero hA (div_ne_zero (Real.cosh_pos _).ne' hS0))

/-- Concrete non-vacuity witness for `printedLaplacePart1_ode_false`. -/
theorem printedLaplacePart1_ode_false_witness :
    (1 : ℝ) * deriv (deriv (printedLaplacePart1 1 (1 / 2) 2 1 1 2 0)) (1 / 4) +
        (1 / (1 / 2)) * deriv (printedLaplacePart1 1 (1 / 2) 2 1 1 2 0) (1 / 4) -
        1 * printedLaplacePart1 1 (1 / 2) 2 1 1 2 0 (1 / 4) +
        2 * laplaceDiffDensity 2 1 2 1 0 (1 / 4) ≠ 0 :=
  printedLaplacePart1_ode_false (1 / 4) (by norm_num) (by norm_num) one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Printed region-2 particular solution $\hat{g}^{[2]}_{\mathrm{printed}}(x, s)$ in Eq.
`(B19b)` with $(r + s) h^2 - D_0 r (L - a)^2$ in place of
$(r + s) h^2 - D_0 r^2 (L - a)^2$. -/
noncomputable def printedLaplacePart2 (h a L D₀ s r jDiff x : ℝ) : ℝ :=
  laplaceDiffNormConst s r D₀ jDiff *
    ((D₀ * r * (L - a) ^ 2) / ((r + s) * h ^ 2 - D₀ * r * (L - a) ^ 2)) *
    ((r * Real.cosh (laplaceRate s r D₀ * (x - L / 2)) +
      laplaceRate s r D₀ * (h / (L - a)) * Real.sinh (laplaceRate s r D₀ * (x - L / 2))) /
      Real.sinh (laplaceRate s r D₀ * (L / 2)))

theorem printedLaplacePart2_def (h a L D₀ s r jDiff x : ℝ) :
    printedLaplacePart2 h a L D₀ s r jDiff x =
      laplaceDiffNormConst s r D₀ jDiff *
        ((D₀ * r * (L - a) ^ 2) / ((r + s) * h ^ 2 - D₀ * r * (L - a) ^ 2)) *
        ((r * Real.cosh (laplaceRate s r D₀ * (x - L / 2)) +
          laplaceRate s r D₀ * (h / (L - a)) * Real.sinh (laplaceRate s r D₀ * (x - L / 2))) /
          Real.sinh (laplaceRate s r D₀ * (L / 2))) := by rfl

/-- Erratum disproof `(B19b)`: the printed particular solution fails `(B16b)` whenever
$L \neq 0$, $L - a \neq 0$, $D_0 > 0$, $r + s > 0$, $r \neq 0$, $r \neq 1$,
$1 + j_{\mathrm{diff}} \neq 0$, and the printed denominator is nonzero. -/
theorem printedLaplacePart2_ode_false {h a L D₀ s r jDiff : ℝ} (x : ℝ)
    (hL : L ≠ 0) (haL : L - a ≠ 0) (hD : 0 < D₀) (hrs : 0 < r + s)
    (hr : r ≠ 0) (hr1 : r ≠ 1) (hj : 1 + jDiff ≠ 0)
    (hden : (r + s) * h ^ 2 - D₀ * r * (L - a) ^ 2 ≠ 0) :
    D₀ * deriv (deriv (printedLaplacePart2 h a L D₀ s r jDiff)) x -
        (h / (L - a)) * deriv (printedLaplacePart2 h a L D₀ s r jDiff) x -
        s * printedLaplacePart2 h a L D₀ s r jDiff x +
        r * laplaceDiffDensity L s r D₀ jDiff x ≠ 0 := by
  set q := laplaceRate s r D₀
  set K := laplaceDiffNormConst s r D₀ jDiff *
    ((D₀ * r * (L - a) ^ 2) / ((r + s) * h ^ 2 - D₀ * r * (L - a) ^ 2))
  set S0 := Real.sinh (q * (L / 2))
  have hd1 : deriv (printedLaplacePart2 h a L D₀ s r jDiff) = fun t ↦ K *
      ((r * q * Real.sinh (q * (t - L / 2)) +
        q ^ 2 * (h / (L - a)) * Real.cosh (q * (t - L / 2))) / S0) := by
    ext t
    have hp := (hasDerivAt_part_pair K r (L - a) h q L (-1) t).1
    rw [show (fun u : ℝ ↦ K * ((r * Real.cosh (q * (u - L / 2)) -
        (-1) * q * (h / (L - a)) * Real.sinh (q * (u - L / 2))) / S0)) =
        printedLaplacePart2 h a L D₀ s r jDiff from
        funext (fun u ↦ by rw [printedLaplacePart2_def]; ring)] at hp
    simpa [neg_mul, sub_neg_eq_add] using hp.deriv
  have hd2 : deriv (deriv (printedLaplacePart2 h a L D₀ s r jDiff)) x =
      K * ((r * q ^ 2 * Real.cosh (q * (x - L / 2)) +
        q ^ 3 * (h / (L - a)) * Real.sinh (q * (x - L / 2))) / S0) := by
    rw [hd1]
    have hp := (hasDerivAt_part_pair K r (L - a) h q L (-1) x).2
    have hp' : HasDerivAt (fun t ↦ K * ((r * q * Real.sinh (q * (t - L / 2)) +
        q ^ 2 * (h / (L - a)) * Real.cosh (q * (t - L / 2))) / S0))
        (K * ((r * q ^ 2 * Real.cosh (q * (x - L / 2)) +
          q ^ 3 * (h / (L - a)) * Real.sinh (q * (x - L / 2))) / S0)) x :=
      (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)).congr_deriv
        (by ring)
    exact hp'.deriv
  rw [hd2, hd1, printedLaplacePart2_def, laplaceDiffDensity_def]
  have hS0 : S0 ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero (laplaceRate_pos hD hrs).ne' (div_ne_zero hL two_ne_zero))
  have hq2 : q ^ 2 = (s + r) / D₀ := laplaceRate_sq hD.le hrs.le
  have hres :
      D₀ * (K * ((r * q ^ 2 * Real.cosh (q * (x - L / 2)) +
          q ^ 3 * (h / (L - a)) * Real.sinh (q * (x - L / 2))) / S0)) -
        (h / (L - a)) * (K * ((r * q * Real.sinh (q * (x - L / 2)) +
          q ^ 2 * (h / (L - a)) * Real.cosh (q * (x - L / 2))) / S0)) -
        s * (laplaceDiffNormConst s r D₀ jDiff *
          ((D₀ * r * (L - a) ^ 2) / ((r + s) * h ^ 2 - D₀ * r * (L - a) ^ 2)) *
          ((r * Real.cosh (q * (x - L / 2)) +
            q * (h / (L - a)) * Real.sinh (q * (x - L / 2))) / S0)) +
        r * (laplaceDiffNormConst s r D₀ jDiff * (Real.cosh (q * (x - L / 2)) / S0)) =
      (D₀ * r ^ 2 * (r - 1) * (L - a) ^ 2 / ((r + s) * h ^ 2 - D₀ * r * (L - a) ^ 2)) *
        (laplaceDiffNormConst s r D₀ jDiff * (Real.cosh (q * (x - L / 2)) / S0)) := by
    dsimp [K]
    rw [show q ^ 3 = q ^ 2 * q by ring, hq2]
    set C := Real.cosh (q * (x - L / 2))
    set S := Real.sinh (q * (x - L / 2))
    field_simp [hD.ne', haL, hden, hS0]; ring
  rw [hres]
  have hA : laplaceDiffNormConst s r D₀ jDiff ≠ 0 := by
    rw [laplaceDiffNormConst_def]
    exact div_ne_zero hj (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (mul_pos hD hrs)).ne')
  exact mul_ne_zero
    (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hD.ne' (pow_ne_zero 2 hr))
      (sub_ne_zero.mpr hr1)) (pow_ne_zero 2 haL)) hden)
    (mul_ne_zero hA (div_ne_zero (Real.cosh_pos _).ne' hS0))

/-- Concrete non-vacuity witness for `printedLaplacePart2_ode_false`. -/
theorem printedLaplacePart2_ode_false_witness :
    (1 : ℝ) * deriv (deriv (printedLaplacePart2 1 1 2 1 1 2 0)) (3 / 2) -
        (1 / (2 - 1)) * deriv (printedLaplacePart2 1 1 2 1 1 2 0) (3 / 2) -
        1 * printedLaplacePart2 1 1 2 1 1 2 0 (3 / 2) +
        2 * laplaceDiffDensity 2 1 2 1 0 (3 / 2) ≠ 0 :=
  printedLaplacePart2_ode_false (3 / 2) (by norm_num) (by norm_num) one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Repaired `4 × 4` boundary-condition matrix `(B22)` and row-3 erratum -/

/-- Region-1 resetting-phase candidate solution $\hat{P}_R^{[1]}(x, s)$ in Eq. `(B17a)`. -/
noncomputable def laplacePR1 (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ) : ℝ :=
  laplacePart1 h a L D₀ s r jDiff x + c 0 * laplaceHomA1 h a D₀ s x + c 1 * laplaceHomB1 h a D₀ s x

theorem laplacePR1_def (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ) :
    laplacePR1 h a L D₀ s r jDiff c x =
      laplacePart1 h a L D₀ s r jDiff x + c 0 * laplaceHomA1 h a D₀ s x +
        c 1 * laplaceHomB1 h a D₀ s x := by rfl

/-- Spatial derivative $\partial_x \hat{P}_R^{[1]}(x, s)$. -/
noncomputable def laplacePR1Deriv (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ) : ℝ :=
  laplacePart1Deriv h a L D₀ s r jDiff x +
    c 0 * laplaceHomA1Deriv h a D₀ s x + c 1 * laplaceHomB1Deriv h a D₀ s x

theorem laplacePR1Deriv_def (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ) :
    laplacePR1Deriv h a L D₀ s r jDiff c x =
      laplacePart1Deriv h a L D₀ s r jDiff x +
        c 0 * laplaceHomA1Deriv h a D₀ s x + c 1 * laplaceHomB1Deriv h a D₀ s x := by rfl

/-- Region-2 resetting-phase candidate solution $\hat{P}_R^{[2]}(x, s)$ in Eq. `(B17b)`. -/
noncomputable def laplacePR2 (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ) : ℝ :=
  laplacePart2 h a L D₀ s r jDiff x +
    c 2 * laplaceHomA2 h a L D₀ s x + c 3 * laplaceHomB2 h a L D₀ s x

theorem laplacePR2_def (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ) :
    laplacePR2 h a L D₀ s r jDiff c x =
      laplacePart2 h a L D₀ s r jDiff x +
        c 2 * laplaceHomA2 h a L D₀ s x + c 3 * laplaceHomB2 h a L D₀ s x := by rfl

/-- Spatial derivative $\partial_x \hat{P}_R^{[2]}(x, s)$. -/
noncomputable def laplacePR2Deriv (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ) : ℝ :=
  laplacePart2Deriv h a L D₀ s r jDiff x +
    c 2 * laplaceHomA2Deriv h a L D₀ s x + c 3 * laplaceHomB2Deriv h a L D₀ s x

theorem laplacePR2Deriv_def (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ) :
    laplacePR2Deriv h a L D₀ s r jDiff c x =
      laplacePart2Deriv h a L D₀ s r jDiff x +
        c 2 * laplaceHomA2Deriv h a L D₀ s x + c 3 * laplaceHomB2Deriv h a L D₀ s x := by rfl

/-- Repaired $4 \times 4$ boundary-condition matrix $\mathsf{M}(s)$ in Eq. `(B22)` with signs
$-\hat{h}_{a_2}(a, s), -\hat{h}_{b_2}(a, s)$ in row 3 (index `2`). -/
noncomputable def laplaceMatrix (h a L D₀ s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![laplaceHomA1 h a D₀ s 0, laplaceHomB1 h a D₀ s 0, 0, 0],
    ![0, 0, laplaceHomA2 h a L D₀ s L, laplaceHomB2 h a L D₀ s L],
    ![laplaceHomA1 h a D₀ s a, laplaceHomB1 h a D₀ s a,
      -laplaceHomA2 h a L D₀ s a, -laplaceHomB2 h a L D₀ s a],
    ![(h / a + h / (L - a)) / D₀ * laplaceHomA1 h a D₀ s a + laplaceHomA1Deriv h a D₀ s a,
      (h / a + h / (L - a)) / D₀ * laplaceHomB1 h a D₀ s a + laplaceHomB1Deriv h a D₀ s a,
      -laplaceHomA2Deriv h a L D₀ s a, -laplaceHomB2Deriv h a L D₀ s a]]

theorem laplaceMatrix_def (h a L D₀ s : ℝ) :
    laplaceMatrix h a L D₀ s =
      ![![laplaceHomA1 h a D₀ s 0, laplaceHomB1 h a D₀ s 0, 0, 0],
        ![0, 0, laplaceHomA2 h a L D₀ s L, laplaceHomB2 h a L D₀ s L],
        ![laplaceHomA1 h a D₀ s a, laplaceHomB1 h a D₀ s a,
          -laplaceHomA2 h a L D₀ s a, -laplaceHomB2 h a L D₀ s a],
        ![(h / a + h / (L - a)) / D₀ * laplaceHomA1 h a D₀ s a + laplaceHomA1Deriv h a D₀ s a,
          (h / a + h / (L - a)) / D₀ * laplaceHomB1 h a D₀ s a + laplaceHomB1Deriv h a D₀ s a,
          -laplaceHomA2Deriv h a L D₀ s a, -laplaceHomB2Deriv h a L D₀ s a]] := by rfl

/-- Right-hand side vector $\mathbf{u}(s)$ in Eq. `(B22)`. -/
noncomputable def laplaceRHS (h a L D₀ s r jDiff : ℝ) : Fin 4 → ℝ :=
  ![-laplacePart1 h a L D₀ s r jDiff 0,
    -laplacePart2 h a L D₀ s r jDiff L,
    -(laplacePart1 h a L D₀ s r jDiff a - laplacePart2 h a L D₀ s r jDiff a),
    -(laplacePart1Deriv h a L D₀ s r jDiff a - laplacePart2Deriv h a L D₀ s r jDiff a +
      (h / a + h / (L - a)) / D₀ * laplacePart1 h a L D₀ s r jDiff a)]

theorem laplaceRHS_def (h a L D₀ s r jDiff : ℝ) :
    laplaceRHS h a L D₀ s r jDiff =
      ![-laplacePart1 h a L D₀ s r jDiff 0,
        -laplacePart2 h a L D₀ s r jDiff L,
        -(laplacePart1 h a L D₀ s r jDiff a - laplacePart2 h a L D₀ s r jDiff a),
        -(laplacePart1Deriv h a L D₀ s r jDiff a - laplacePart2Deriv h a L D₀ s r jDiff a +
          (h / a + h / (L - a)) / D₀ * laplacePart1 h a L D₀ s r jDiff a)] := by rfl

/-- Equivalence between the repaired $4 \times 4$ matrix system `(B22)` and the four boundary
and apex continuity/jump conditions `(B4b)`, `(B20a)`, `(B21)`. -/
theorem laplaceMatrix_mulVec_iff {h a L D₀ s r jDiff : ℝ} (hD : D₀ ≠ 0) (c : Fin 4 → ℝ) :
    (laplaceMatrix h a L D₀ s).mulVec c = laplaceRHS h a L D₀ s r jDiff ↔
      laplacePR1 h a L D₀ s r jDiff c 0 = 0 ∧
        laplacePR2 h a L D₀ s r jDiff c L = 0 ∧
        laplacePR1 h a L D₀ s r jDiff c a = laplacePR2 h a L D₀ s r jDiff c a ∧
        D₀ * (laplacePR2Deriv h a L D₀ s r jDiff c a - laplacePR1Deriv h a L D₀ s r jDiff c a) =
          (h / a + h / (L - a)) * laplacePR1 h a L D₀ s r jDiff c a := by
  have hvec : (laplaceMatrix h a L D₀ s).mulVec c = laplaceRHS h a L D₀ s r jDiff ↔
      (laplaceMatrix h a L D₀ s).mulVec c 0 = laplaceRHS h a L D₀ s r jDiff 0 ∧
        (laplaceMatrix h a L D₀ s).mulVec c 1 = laplaceRHS h a L D₀ s r jDiff 1 ∧
        (laplaceMatrix h a L D₀ s).mulVec c 2 = laplaceRHS h a L D₀ s r jDiff 2 ∧
        (laplaceMatrix h a L D₀ s).mulVec c 3 = laplaceRHS h a L D₀ s r jDiff 3 := by
    refine ⟨fun heq ↦ by rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨h0, h1, h2, h3⟩; ext i; fin_cases i <;> assumption
  rw [hvec]
  simp only [laplaceMatrix_def, laplaceRHS_def, laplacePR1_def, laplacePR2_def,
    laplacePR1Deriv_def, laplacePR2Deriv_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  refine and_congr (by constructor <;> intro H <;> linarith)
    (and_congr (by constructor <;> intro H <;> linarith)
      (and_congr (by constructor <;> intro H <;> linarith) ?_))
  have hm : D₀ * ((h / a + h / (L - a)) / D₀) = h / a + h / (L - a) := mul_div_cancel₀ _ hD
  constructor
  · intro H
    have hmul := congrArg (D₀ * ·) H
    linear_combination -hmul + (c 0 * laplaceHomA1 h a D₀ s a +
      c 1 * laplaceHomB1 h a D₀ s a + laplacePart1 h a L D₀ s r jDiff a) * hm
  · intro H
    have hdiv := congrArg (· / D₀) H
    have hD_cancel : ∀ z : ℝ, (D₀ * z) / D₀ = z := fun z ↦ mul_div_cancel_left₀ z hD
    rw [hD_cancel] at hdiv
    linear_combination -hdiv

/-- Printed $4 \times 4$ matrix $\mathsf{M}_{\mathrm{printed}}(s)$ in Eq. `(B22)` with `+`
signs in row 3 (index `2`). -/
noncomputable def printedLaplaceMatrix (h a L D₀ s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![laplaceHomA1 h a D₀ s 0, laplaceHomB1 h a D₀ s 0, 0, 0],
    ![0, 0, laplaceHomA2 h a L D₀ s L, laplaceHomB2 h a L D₀ s L],
    ![laplaceHomA1 h a D₀ s a, laplaceHomB1 h a D₀ s a,
      laplaceHomA2 h a L D₀ s a, laplaceHomB2 h a L D₀ s a],
    ![(h / a + h / (L - a)) / D₀ * laplaceHomA1 h a D₀ s a + laplaceHomA1Deriv h a D₀ s a,
      (h / a + h / (L - a)) / D₀ * laplaceHomB1 h a D₀ s a + laplaceHomB1Deriv h a D₀ s a,
      -laplaceHomA2Deriv h a L D₀ s a, -laplaceHomB2Deriv h a L D₀ s a]]

theorem printedLaplaceMatrix_def (h a L D₀ s : ℝ) :
    printedLaplaceMatrix h a L D₀ s =
      ![![laplaceHomA1 h a D₀ s 0, laplaceHomB1 h a D₀ s 0, 0, 0],
        ![0, 0, laplaceHomA2 h a L D₀ s L, laplaceHomB2 h a L D₀ s L],
        ![laplaceHomA1 h a D₀ s a, laplaceHomB1 h a D₀ s a,
          laplaceHomA2 h a L D₀ s a, laplaceHomB2 h a L D₀ s a],
        ![(h / a + h / (L - a)) / D₀ * laplaceHomA1 h a D₀ s a + laplaceHomA1Deriv h a D₀ s a,
          (h / a + h / (L - a)) / D₀ * laplaceHomB1 h a D₀ s a + laplaceHomB1Deriv h a D₀ s a,
          -laplaceHomA2Deriv h a L D₀ s a, -laplaceHomB2Deriv h a L D₀ s a]] := by rfl

/-- Erratum disproof `(B22)`: any solution satisfying apex continuity $\hat{P}_R^{[1]}(a) =
\hat{P}_R^{[2]}(a)$ violates row 3 of `printedLaplaceMatrix` whenever the region-2 homogeneous
contribution at $x = a$ is nonzero. -/
theorem printedLaplaceMatrix_row3_false {h a L D₀ s r jDiff : ℝ} {c : Fin 4 → ℝ}
    (hcont : laplacePR1 h a L D₀ s r jDiff c a = laplacePR2 h a L D₀ s r jDiff c a)
    (hhom : c 2 * laplaceHomA2 h a L D₀ s a + c 3 * laplaceHomB2 h a L D₀ s a ≠ 0) :
    (printedLaplaceMatrix h a L D₀ s).mulVec c 2 ≠ laplaceRHS h a L D₀ s r jDiff 2 := by
  rw [laplacePR1_def, laplacePR2_def] at hcont
  simp only [printedLaplaceMatrix_def, laplaceRHS_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val, Fin.isValue]
  intro heq; apply hhom; linarith

/-! ### Origin jump `(B23)`, total conservation `1/s`, and FVT erratum (`main.tex:772`) -/

/-- Region-1 resetting-phase Laplace current
$\hat{J}_R^{[1]}(x, s) = -D_0 \partial_x \hat{P}_R^{[1]} - \frac{h}{a} \hat{P}_R^{[1]}$. -/
noncomputable def laplaceResetCurrent1 (h a D₀ : ℝ) (P P' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -D₀ * P' x - (h / a) * P x

theorem laplaceResetCurrent1_def (h a D₀ : ℝ) (P P' : ℝ → ℝ) (x : ℝ) :
    laplaceResetCurrent1 h a D₀ P P' x = -D₀ * P' x - (h / a) * P x := by rfl

/-- Region-2 resetting-phase Laplace current
$\hat{J}_R^{[2]}(x, s) = -D_0 \partial_x \hat{P}_R^{[2]} + \frac{h}{L - a} \hat{P}_R^{[2]}$. -/
noncomputable def laplaceResetCurrent2 (h a L D₀ : ℝ) (P P' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -D₀ * P' x + (h / (L - a)) * P x

theorem laplaceResetCurrent2_def (h a L D₀ : ℝ) (P P' : ℝ → ℝ) (x : ℝ) :
    laplaceResetCurrent2 h a L D₀ P P' x = -D₀ * P' x + (h / (L - a)) * P x := by rfl

/-- Origin jump condition `(B23)` (`eq:JumpConditionResettingOrigin_Appendix`): under absorbing BCs
$\hat{P}_R^{[1]}(0) = \hat{P}_R^{[2]}(L) = 0$, $D_0 (\hat{P}_R^{[1]\prime}(0) -
\hat{P}_R^{[2]\prime}(L)) = \hat{J}_R^{[2]}(L) - \hat{J}_R^{[1]}(0)$. -/
theorem laplace_resetting_origin_jump {h a L D₀ : ℝ} {P_R1 P_R1' P_R2 P_R2' : ℝ → ℝ}
    (hbc0 : P_R1 0 = 0) (hbcL : P_R2 L = 0) :
    D₀ * (P_R1' 0 - P_R2' L) =
      laplaceResetCurrent2 h a L D₀ P_R2 P_R2' L -
        laplaceResetCurrent1 h a D₀ P_R1 P_R1' 0 := by
  rw [laplaceResetCurrent2_def, laplaceResetCurrent1_def, hbc0, hbcL]; ring

/-- Total Laplace-space probability conservation: any $C^1$ / piecewise-$C^2$ solution of
`(B9)`, `(B16a)`–`(B16b)`, `(B4b)`, `(B20)`–`(B21)`, and `(B23)` satisfies
$\int_0^L \hat{P}_D + \int_0^a \hat{P}_R^{[1]} + \int_a^L \hat{P}_R^{[2]} = 1 / s$. -/
theorem laplace_total_prob_conservation
    {h a L D₀ s r jDiff : ℝ} {P_D P_D' P_R1 P_R1' P_R2 P_R2' : ℝ → ℝ}
    (ha0 : 0 < a) (haL : a < L) (hD : D₀ ≠ 0) (hs : s ≠ 0)
    (hPD_cont : ContinuousOn P_D (Set.Icc 0 L))
    (hPD'_cont : ContinuousOn P_D' (Set.Icc 0 L))
    (hPD''_d : ∀ x ∈ Set.Ioo 0 L, HasDerivAt P_D' (((s + r) / D₀) * P_D x) x)
    (hPR1_cont : ContinuousOn P_R1 (Set.Icc 0 a))
    (hPR1'_cont : ContinuousOn P_R1' (Set.Icc 0 a))
    (hPR1_d : ∀ x ∈ Set.Ioo 0 a, HasDerivAt P_R1 (P_R1' x) x)
    (hPR1''_d : ∀ x ∈ Set.Ioo 0 a,
      HasDerivAt P_R1' (((s * P_R1 x - r * P_D x) - (h / a) * P_R1' x) / D₀) x)
    (hPR2_cont : ContinuousOn P_R2 (Set.Icc a L))
    (hPR2'_cont : ContinuousOn P_R2' (Set.Icc a L))
    (hPR2_d : ∀ x ∈ Set.Ioo a L, HasDerivAt P_R2 (P_R2' x) x)
    (hPR2''_d : ∀ x ∈ Set.Ioo a L,
      HasDerivAt P_R2' (((s * P_R2 x - r * P_D x) + (h / (L - a)) * P_R2' x) / D₀) x)
    (hbc0 : P_R1 0 = 0) (hbcL : P_R2 L = 0)
    (hcont_a : P_R1 a = P_R2 a)
    (hjump_a : D₀ * (P_R2' a - P_R1' a) = (h / a + h / (L - a)) * P_R1 a)
    (hjump_D : D₀ * (P_D' 0 - P_D' L) = -(1 + jDiff))
    (hjDiff : jDiff =
      laplaceResetCurrent2 h a L D₀ P_R2 P_R2' L -
        laplaceResetCurrent1 h a D₀ P_R1 P_R1' 0) :
    (∫ x in (0 : ℝ)..L, P_D x) + (∫ x in (0 : ℝ)..a, P_R1 x) +
      (∫ x in a..L, P_R2 x) = 1 / s := by
  have hL : 0 ≤ L := (ha0.trans haL).le
  have hPD_int : IntervalIntegrable P_D volume 0 L := hPD_cont.intervalIntegrable_of_Icc hL
  have hPD_int_0a : IntervalIntegrable P_D volume 0 a :=
    (hPD_cont.mono (Set.Icc_subset_Icc_right haL.le)).intervalIntegrable_of_Icc ha0.le
  have hPD_int_aL : IntervalIntegrable P_D volume a L :=
    (hPD_cont.mono (Set.Icc_subset_Icc_left ha0.le)).intervalIntegrable_of_Icc haL.le
  have hPR1_int : IntervalIntegrable P_R1 volume 0 a := hPR1_cont.intervalIntegrable_of_Icc ha0.le
  have hPR2_int : IntervalIntegrable P_R2 volume a L := hPR2_cont.intervalIntegrable_of_Icc haL.le
  have hI_D : ∫ x in (0 : ℝ)..L, (s + r) * P_D x = D₀ * (P_D' L - P_D' 0) := by
    have hd : ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun t ↦ D₀ * P_D' t) ((s + r) * P_D x) x :=
      fun x hx ↦ ((hPD''_d x hx).const_mul D₀).congr_deriv
        (by rw [← mul_assoc, mul_div_cancel₀ _ hD])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL (hPD'_cont.const_mul D₀) hd
      (hPD_int.const_mul (s + r))]
    ring
  have hI_R1 : ∫ x in (0 : ℝ)..a, (s * P_R1 x - r * P_D x) =
      (D₀ * P_R1' a + (h / a) * P_R1 a) - (D₀ * P_R1' 0 + (h / a) * P_R1 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha0.le
      ((hPR1'_cont.const_mul D₀).add (hPR1_cont.const_mul (h / a)))
      (fun x hx ↦ by
        have h1 := ((hPR1''_d x hx).const_mul D₀).add ((hPR1_d x hx).const_mul (h / a))
        rwa [mul_div_cancel₀ _ hD, sub_add_cancel] at h1)
      ((hPR1_int.const_mul s).sub (hPD_int_0a.const_mul r))
  have hI_R2 : ∫ x in a..L, (s * P_R2 x - r * P_D x) =
      (D₀ * P_R2' L - (h / (L - a)) * P_R2 L) - (D₀ * P_R2' a - (h / (L - a)) * P_R2 a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le haL.le
      ((hPR2'_cont.const_mul D₀).sub (hPR2_cont.const_mul (h / (L - a))))
      (fun x hx ↦ by
        have h1 := ((hPR2''_d x hx).const_mul D₀).sub ((hPR2_d x hx).const_mul (h / (L - a)))
        rwa [mul_div_cancel₀ _ hD, add_sub_cancel_right] at h1)
      ((hPR2_int.const_mul s).sub (hPD_int_aL.const_mul r))
  have hD_split := (intervalIntegral.integral_add_adjacent_intervals hPD_int_0a hPD_int_aL).symm
  have hB23 : D₀ * (P_R1' 0 - P_R2' L) = jDiff := by
    rw [hjDiff]; exact laplace_resetting_origin_jump hbc0 hbcL
  have hI_D' : (s + r) * ∫ x in (0 : ℝ)..L, P_D x = 1 + D₀ * (P_R1' 0 - P_R2' L) := by
    rw [← intervalIntegral.integral_const_mul, hI_D, hB23]; linarith [hjump_D]
  have hI_R1' : s * (∫ x in (0 : ℝ)..a, P_R1 x) - r * (∫ x in (0 : ℝ)..a, P_D x) =
      (D₀ * P_R1' a + (h / a) * P_R1 a) - D₀ * P_R1' 0 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hPR1_int.const_mul s) (hPD_int_0a.const_mul r), hI_R1,
      hbc0]; ring
  have hI_R2' : s * (∫ x in a..L, P_R2 x) - r * (∫ x in a..L, P_D x) =
      D₀ * P_R2' L - (D₀ * P_R2' a - (h / (L - a)) * P_R2 a) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hPR2_int.const_mul s) (hPD_int_aL.const_mul r), hI_R2,
      hbcL]; ring
  have hsum : s * ((∫ x in (0 : ℝ)..L, P_D x) + (∫ x in (0 : ℝ)..a, P_R1 x) +
      (∫ x in a..L, P_R2 x)) = 1 := by
    linear_combination hI_D' + hI_R1' + hI_R2' - r * hD_split - hjump_a - (h / (L - a)) * hcont_a
  exact (eq_div_iff hs).mpr (by linarith)

/-- Equivalence between the $s \to 0^+$ limit $s \int_0^L \hat{P}_D(x, s)\,dx \to p_D$ and
$s (1 + j_{\mathrm{diff}}(s)) \to r p_D$. -/
theorem tendsto_s_mul_integral_laplaceDiffDensity_iff {L D₀ r p_D : ℝ} (jDiff : ℝ → ℝ)
    (hL : L ≠ 0) (hD : 0 < D₀) (hr : 0 < r) :
    Tendsto (fun s ↦ s * ∫ x in (0 : ℝ)..L, laplaceDiffDensity L s r D₀ (jDiff s) x)
        (𝓝[>] 0) (𝓝 p_D) ↔
      Tendsto (fun s ↦ s * (1 + jDiff s)) (𝓝[>] 0) (𝓝 (r * p_D)) := by
  have h_eq : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s * ∫ x in (0 : ℝ)..L, laplaceDiffDensity L s r D₀ (jDiff s) x =
        (s * (1 + jDiff s)) / (s + r) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [integral_laplaceDiffDensity (jDiff s) hL hD (by linarith)]; ring
  have h_sr : Tendsto (fun s : ℝ ↦ s + r) (𝓝[>] 0) (𝓝 r) := by
    simpa using ((continuousAt_id (x := (0 : ℝ))).add_const r).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [tendsto_congr' h_eq]
  refine ⟨fun hlim ↦ ?_, fun hlim ↦ ?_⟩
  · have h_eq2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ((s * (1 + jDiff s)) / (s + r)) * (s + r) =
        s * (1 + jDiff s) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact div_mul_cancel₀ _ (by linarith)
    convert (hlim.mul h_sr).congr' h_eq2 using 1; rw [mul_comm p_D r]
  · convert hlim.div h_sr hr.ne' using 1; field_simp [hr.ne']

/-- Erratum disproof (`main.tex:772`): the dimensionful limit $\lim_{s \to 0^+} s \hat{A}_D(s) =
\frac{p_D}{2} \sqrt{r / D_0}$ differs from the printed claim $p_D / 2$ whenever $r \neq D_0$
and $p_D > 0$. -/
theorem printedFVT_false {p_D D₀ r : ℝ} (hp : 0 < p_D) (hD : 0 < D₀) (hr : 0 < r) (hrD : r ≠ D₀) :
    (p_D / 2) * Real.sqrt (r / D₀) ≠ p_D / 2 := by
  intro heq
  have hsqrt : Real.sqrt (r / D₀) = 1 :=
    mul_left_cancel₀ (half_pos hp).ne' (by simpa using heq : (p_D / 2) * Real.sqrt (r / D₀) =
      (p_D / 2) * 1)
  have hsq : r / D₀ = 1 := by
    calc r / D₀ = Real.sqrt (r / D₀) ^ 2 := (Real.sq_sqrt (div_pos hr hD).le).symm
      _ = 1 := by rw [hsqrt, one_pow]
  exact hrD ((div_eq_one_iff_eq hD.ne').mp hsq)

/-- Concrete non-vacuity witness for `printedFVT_false`. -/
theorem printedFVT_false_witness : ((1 : ℝ) / 2) * Real.sqrt (4 / 1) ≠ (1 : ℝ) / 2 :=
  printedFVT_false one_pos one_pos (by norm_num) (by norm_num)

end

end Papers.arxiv_2405_10698
