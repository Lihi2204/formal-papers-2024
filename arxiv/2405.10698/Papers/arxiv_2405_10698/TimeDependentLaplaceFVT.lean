module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Roberts, Emir Sezik, Eloise Lardet,
   "Ratchet-mediated resetting: Current, efficiency, and exact solution", arXiv:2405.10698 (v1),
   https://arxiv.org/abs/2405.10698, DOI: https://doi.org/10.1088/1751-8121/ad62c9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10698.TimeDependentLaplaceClosure
public import Papers.arxiv_2405_10698.SteadyStateLimits
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Instances.Matrix

/-!
# Full Laplace-Space BVP Solution: Unsmuggled Final Value Theorem Limits

This module completes Appendix B (`App:Sec:DensitySolutions`, `main.tex` lines 767–782) of
`arXiv:2405.10698v1` by deriving the $s \to 0^+$ Final Value Theorem limits unconditionally from
the explicit `(B22)`–`(B23)` Laplace-space solution under the non-resonance conditions
$h / a \neq \sqrt{D_0 r}$ and $h / (L - a) \neq \sqrt{D_0 r}$:
1. $s \to 0^+$ convergence of the unit-forcing resetting-phase density to the stationary density
   normalized by $1 / r$ (`laplaceUnitPR_zero_eq_dimful`), continuity of $\mathsf{M}(s)^{-1}$ on
   a neighborhood $[0, \delta_0]$ of $0$, and dominated-convergence limits of the spatial integrals.
2. Unsmuggled Final Value Theorem limits:
   * `tendsto_s_mul_laplaceJDiff`: $s(1 + j_{\mathrm{diff}}(s)) \to r p_D$,
   * `tendsto_s_mul_laplaceDiffNormConst`: $s \hat{A}_D(s) \to \frac{p_D}{2}\sqrt{r / D_0}$,
   * `tendsto_s_mul_laplaceDiffDensity`: $s \hat{P}_D(x, s) \to P_D(x)$,
   * `tendsto_s_mul_laplacePR1`, `tendsto_s_mul_laplacePR2`, `tendsto_s_mul_laplacePR`:
     $s \hat{P}_R^{[i]}(x, s) \to P_R^{[i]}(x)$ and $s \hat{P}_R(x, s) \to P_R(x)$.

## Source correspondence

* Appendix B (`App:Sec:DensitySolutions`), Eq. `(B24)` (`eq:FinalValueTheorem`),
  Eqs. `(B25)`–`(B26)`, and text lines 767–782 of `main.tex`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Unsmuggled $s \to 0^+$ Final Value Theorem limits -/

private lemma res_denom_ne_zero_of_nonres {h v D₀ r : ℝ}
    (hh : 0 < h) (hv : 0 < v) (_hD : 0 < D₀) (hr : 0 < r)
    (hres : h / v ≠ Real.sqrt (D₀ * r)) :
    r * h ^ 2 - D₀ * r ^ 2 * v ^ 2 ≠ 0 := by
  intro heq
  have hsq : (h / v) ^ 2 = D₀ * r := by
    have h1 : r * h ^ 2 = D₀ * r ^ 2 * v ^ 2 := sub_eq_zero.mp heq
    have h2 : h ^ 2 = D₀ * r * v ^ 2 := mul_left_cancel₀ hr.ne' (by linear_combination h1)
    field_simp [hv.ne']; rw [h2]; ring
  exact hres (by rw [← hsq, Real.sqrt_sq (div_pos hh hv).le])

private lemma lambda1Minus_ne_zero_of_nonres {h a L D₀ r : ℝ}
    (_hh : 0 < h) (ha0 : 0 < a) (hL : 0 < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres1 : h / a ≠ Real.sqrt (D₀ * r)) :
    lambda1Minus (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L) ≠ 0 := by
  rw [lambda1Minus_def, rescaledLength_def, couplingStrength_def, asymmetryParam_def]
  let σ := diffLengthScale D₀ r
  have hσ := diffLengthScale_pos hD hr
  intro heq
  have hha : h / a = D₀ / σ := by
    dsimp only [σ]
    field_simp [hD.ne', ha0.ne', hL.ne', hσ.ne'] at heq ⊢; linear_combination heq
  have hsq : (D₀ / σ) ^ 2 = D₀ * r := by
    rw [div_pow, diffLengthScale_sq hD.le hr]; field_simp [hD.ne', hr.ne']
  exact hres1 (by rw [hha, ← hsq, Real.sqrt_sq (div_pos hD hσ).le])

private lemma lambda2Minus_ne_zero_of_nonres {h a L D₀ r : ℝ}
    (_hh : 0 < h) (haL : a < L) (hL : 0 < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres2 : h / (L - a) ≠ Real.sqrt (D₀ * r)) :
    lambda2Minus (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L) ≠ 0 := by
  rw [lambda2Minus_def, rescaledLength_def, couplingStrength_def, asymmetryParam_def]
  let σ := diffLengthScale D₀ r
  have hσ := diffLengthScale_pos hD hr
  have hLa := sub_pos.mpr haL
  intro heq
  have hha : h / (L - a) = D₀ / σ := by
    dsimp only [σ]
    field_simp [hD.ne', hLa.ne', hL.ne', hσ.ne'] at heq ⊢; linear_combination heq
  have hsq : (D₀ / σ) ^ 2 = D₀ * r := by
    rw [div_pow, diffLengthScale_sq hD.le hr]; field_simp [hD.ne', hr.ne']
  exact hres2 (by rw [hha, ← hsq, Real.sqrt_sq (div_pos hD hσ).le])

private lemma hyp_ratios_eq_exp {ℓ y : ℝ} (hℓ : ℓ ≠ 0) :
    (Real.exp y + Real.exp (ℓ - y)) / (Real.exp ℓ - 1) =
        Real.cosh (y - ℓ / 2) / Real.sinh (ℓ / 2) ∧
      (Real.exp (ℓ - y) - Real.exp y) / (Real.exp ℓ - 1) =
        -(Real.sinh (y - ℓ / 2) / Real.sinh (ℓ / 2)) := by
  have hd := diffDensity_eq_exp 1 ℓ y hℓ
  have hc := diffCurrent_eq_exp 1 ℓ y hℓ
  rw [diffDensity_def] at hd; rw [diffCurrent_def] at hc
  exact ⟨by linarith, by linarith⟩

private lemma r_mul_laplacePart1_zero_eq {h a L D₀ r : ℝ} (x : ℝ)
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres1 : h / a ≠ Real.sqrt (D₀ * r)) :
    let σ := diffLengthScale D₀ r
    let ℓ := rescaledLength L D₀ r
    let κ := couplingStrength h D₀
    let δ := asymmetryParam a L
    r * laplacePart1 h a L D₀ 0 r 0 x = resetParticular1 1 ℓ κ δ (x / σ) / σ := by
  intro σ ℓ κ δ
  have hL : 0 < L := ha0.trans haL
  have hσ := diffLengthScale_pos hD hr
  have hℓ := rescaledLength_pos hL hD hr
  have hσ2 : σ ^ 2 = D₀ / r := diffLengthScale_sq hD.le hr
  have h1m := lambda1Minus_ne_zero_of_nonres hh ha0 hL hD hr hres1
  have h1p := (lambda1Plus_pos hℓ (couplingStrength_pos hh hD)
    (asymmetryParam_mem_Ioo ha0 haL).1).ne'
  have hden := res_denom_ne_zero_of_nonres hh ha0 hD hr hres1
  rw [resetParticular1_eq_gen h1m, resetParticular1Gen_def]
  set y := x / σ
  have hsh : Real.sinh (ℓ / 2) ≠ 0 := Real.sinh_ne_zero.mpr (half_pos hℓ).ne'
  have h1m' : κ - δ * ℓ ≠ 0 := by rw [← lambda1Minus_def]; exact h1m
  have h1p' : κ + δ * ℓ ≠ 0 := by rw [← lambda1Plus_def]; exact h1p
  have hexp_comb : Real.exp (ℓ - y) / lambda1Minus ℓ κ δ - Real.exp y / lambda1Plus ℓ κ δ =
      ((δ * ℓ) * (Real.exp y + Real.exp (ℓ - y)) + κ * (Real.exp (ℓ - y) - Real.exp y)) /
        (lambda1Minus ℓ κ δ * lambda1Plus ℓ κ δ) := by
    rw [lambda1Minus_def, lambda1Plus_def, div_sub_div _ _ h1m' h1p']
    congr 1; ring
  obtain ⟨h_sum_exp, h_diff_exp⟩ := hyp_ratios_eq_exp (y := y) hℓ.ne'
  rw [hexp_comb, show (1 / 2 : ℝ) * (δ * ℓ / (Real.exp ℓ - 1)) *
      (((δ * ℓ) * (Real.exp y + Real.exp (ℓ - y)) + κ * (Real.exp (ℓ - y) - Real.exp y)) /
        (lambda1Minus ℓ κ δ * lambda1Plus ℓ κ δ)) / σ =
      ((δ * ℓ) / (2 * σ * (lambda1Minus ℓ κ δ * lambda1Plus ℓ κ δ))) *
        ((δ * ℓ) * ((Real.exp y + Real.exp (ℓ - y)) / (Real.exp ℓ - 1)) +
          κ * ((Real.exp (ℓ - y) - Real.exp y) / (Real.exp ℓ - 1))) by ring,
    h_sum_exp, h_diff_exp]
  have hq_eq : laplaceRate 0 r D₀ = 1 / σ := by
    dsimp only [σ]; rw [laplaceRate_def, zero_add, diffLengthScale_def, one_div,
      ← Real.sqrt_inv, inv_div]
  have hrσ : r * σ = Real.sqrt (D₀ * r) := by
    calc r * σ = Real.sqrt (r ^ 2) * Real.sqrt (D₀ / r) := by
          dsimp only [σ]; rw [Real.sqrt_sq hr.le, diffLengthScale_def]
      _ = Real.sqrt (r ^ 2 * (D₀ / r)) := (Real.sqrt_mul (sq_nonneg r) _).symm
      _ = Real.sqrt (D₀ * r) := by congr 1; field_simp [hr.ne']
  have harg1 : laplaceRate 0 r D₀ * (x - L / 2) = y - ℓ / 2 := by
    rw [hq_eq]; dsimp only [y, ℓ]; rw [rescaledLength_def]; ring
  have harg2 : laplaceRate 0 r D₀ * (L / 2) = ℓ / 2 := by
    rw [hq_eq]; dsimp only [ℓ, σ]; rw [rescaledLength_def]; ring
  rw [laplacePart1_def, laplaceDiffNormConst_def, harg1, harg2, hq_eq]
  simp only [add_zero]
  have hdl : δ * ℓ = a / σ := by
    dsimp only [δ, ℓ, σ]; rw [asymmetryParam_def, rescaledLength_def]; field_simp [hL.ne']
  have hlam_eq : lambda1Minus ℓ κ δ * lambda1Plus ℓ κ δ =
      (r * h ^ 2 - D₀ * r ^ 2 * a ^ 2) / (r * D₀ ^ 2) := by
    rw [lambda1Minus_def, lambda1Plus_def, hdl]; dsimp only [κ]; rw [couplingStrength_def]
    calc (h / D₀ - a / σ) * (h / D₀ + a / σ) = h ^ 2 / D₀ ^ 2 - a ^ 2 / σ ^ 2 := by ring
      _ = h ^ 2 / D₀ ^ 2 - a ^ 2 / (D₀ / r) := by rw [hσ2]
      _ = _ := by field_simp [hD.ne', hr.ne']
  rw [hdl, hlam_eq, ← hrσ]; dsimp only [κ]; rw [couplingStrength_def]
  set C := Real.cosh (y - ℓ / 2); set S := Real.sinh (y - ℓ / 2)
  set D := r * h ^ 2 - D₀ * r ^ 2 * a ^ 2
  have hden' : D ≠ 0 := hden
  set H := Real.sinh (ℓ / 2)
  have hsh' : H ≠ 0 := hsh
  have hrσ2 : r * σ ^ 2 = D₀ := by rw [hσ2]; field_simp [hr.ne']
  field_simp [hr.ne', ha0.ne', hD.ne', hσ.ne', hden', hsh']
  have hσ' : σ ≠ 0 := hσ.ne'
  rw [← hrσ2]; field_simp [hσ']; ring

private lemma r_mul_laplacePart2_zero_eq {h a L D₀ r : ℝ} (x : ℝ)
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres2 : h / (L - a) ≠ Real.sqrt (D₀ * r)) :
    let σ := diffLengthScale D₀ r
    let ℓ := rescaledLength L D₀ r
    let κ := couplingStrength h D₀
    let δ := asymmetryParam a L
    r * laplacePart2 h a L D₀ 0 r 0 x = resetParticular2 1 ℓ κ δ (x / σ) / σ := by
  intro σ ℓ κ δ
  have hL : 0 < L := ha0.trans haL
  have hLa : 0 < L - a := sub_pos.mpr haL
  have hσ := diffLengthScale_pos hD hr
  have hℓ := rescaledLength_pos hL hD hr
  have hσ2 : σ ^ 2 = D₀ / r := diffLengthScale_sq hD.le hr
  have h2m := lambda2Minus_ne_zero_of_nonres hh haL hL hD hr hres2
  have h2p := (lambda2Plus_pos hℓ (couplingStrength_pos hh hD)
    (asymmetryParam_mem_Ioo ha0 haL).2).ne'
  have hden := res_denom_ne_zero_of_nonres hh hLa hD hr hres2
  rw [resetParticular2_eq_gen h2m, resetParticular2Gen_def]
  set y := x / σ
  have hsh : Real.sinh (ℓ / 2) ≠ 0 := Real.sinh_ne_zero.mpr (half_pos hℓ).ne'
  have h2m' : κ - (1 - δ) * ℓ ≠ 0 := by rw [← lambda2Minus_def]; exact h2m
  have h2p' : κ + (1 - δ) * ℓ ≠ 0 := by rw [← lambda2Plus_def]; exact h2p
  have hexp_comb : Real.exp y / lambda2Minus ℓ κ δ - Real.exp (ℓ - y) / lambda2Plus ℓ κ δ =
      (((1 - δ) * ℓ) * (Real.exp y + Real.exp (ℓ - y)) -
        κ * (Real.exp (ℓ - y) - Real.exp y)) / (lambda2Minus ℓ κ δ * lambda2Plus ℓ κ δ) := by
    rw [lambda2Minus_def, lambda2Plus_def, div_sub_div _ _ h2m' h2p']
    congr 1; ring
  obtain ⟨h_sum_exp, h_diff_exp⟩ := hyp_ratios_eq_exp (y := y) hℓ.ne'
  rw [hexp_comb, show (1 / 2 : ℝ) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
      ((((1 - δ) * ℓ) * (Real.exp y + Real.exp (ℓ - y)) -
        κ * (Real.exp (ℓ - y) - Real.exp y)) /
        (lambda2Minus ℓ κ δ * lambda2Plus ℓ κ δ)) / σ =
      (((1 - δ) * ℓ) / (2 * σ * (lambda2Minus ℓ κ δ * lambda2Plus ℓ κ δ))) *
        (((1 - δ) * ℓ) * ((Real.exp y + Real.exp (ℓ - y)) / (Real.exp ℓ - 1)) -
          κ * ((Real.exp (ℓ - y) - Real.exp y) / (Real.exp ℓ - 1))) by ring,
    h_sum_exp, h_diff_exp]
  have hq_eq : laplaceRate 0 r D₀ = 1 / σ := by
    dsimp only [σ]; rw [laplaceRate_def, zero_add, diffLengthScale_def, one_div,
      ← Real.sqrt_inv, inv_div]
  have hrσ : r * σ = Real.sqrt (D₀ * r) := by
    calc r * σ = Real.sqrt (r ^ 2) * Real.sqrt (D₀ / r) := by
          dsimp only [σ]; rw [Real.sqrt_sq hr.le, diffLengthScale_def]
      _ = Real.sqrt (r ^ 2 * (D₀ / r)) := (Real.sqrt_mul (sq_nonneg r) _).symm
      _ = Real.sqrt (D₀ * r) := by congr 1; field_simp [hr.ne']
  have harg1 : laplaceRate 0 r D₀ * (x - L / 2) = y - ℓ / 2 := by
    rw [hq_eq]; dsimp only [y, ℓ]; rw [rescaledLength_def]; ring
  have harg2 : laplaceRate 0 r D₀ * (L / 2) = ℓ / 2 := by
    rw [hq_eq]; dsimp only [ℓ, σ]; rw [rescaledLength_def]; ring
  rw [laplacePart2_def, laplaceDiffNormConst_def, harg1, harg2, hq_eq]
  simp only [add_zero]
  have hdl : (1 - δ) * ℓ = (L - a) / σ := by
    dsimp only [δ, ℓ, σ]; rw [asymmetryParam_def, rescaledLength_def]; field_simp [hL.ne']
  have hlam_eq : lambda2Minus ℓ κ δ * lambda2Plus ℓ κ δ =
      (r * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2) / (r * D₀ ^ 2) := by
    rw [lambda2Minus_def, lambda2Plus_def, hdl]; dsimp only [κ]; rw [couplingStrength_def]
    calc (h / D₀ - (L - a) / σ) * (h / D₀ + (L - a) / σ) =
          h ^ 2 / D₀ ^ 2 - (L - a) ^ 2 / σ ^ 2 := by ring
      _ = h ^ 2 / D₀ ^ 2 - (L - a) ^ 2 / (D₀ / r) := by rw [hσ2]
      _ = _ := by field_simp [hD.ne', hr.ne']
  rw [hdl, hlam_eq, ← hrσ]; dsimp only [κ]; rw [couplingStrength_def]
  set C := Real.cosh (y - ℓ / 2); set S := Real.sinh (y - ℓ / 2)
  set D := r * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2
  have hden' : D ≠ 0 := hden
  set H := Real.sinh (ℓ / 2)
  have hsh' : H ≠ 0 := hsh
  have hrσ2 : r * σ ^ 2 = D₀ := by rw [hσ2]; field_simp [hr.ne']
  field_simp [hr.ne', hLa.ne', hD.ne', hσ.ne', hden', hsh']
  have hσ' : σ ≠ 0 := hσ.ne'
  rw [← hrσ2]; field_simp [hσ']; ring

private lemma laplaceUnitPR_zero_eq_dimful {h a L D₀ r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres1 : h / a ≠ Real.sqrt (D₀ * r)) (hres2 : h / (L - a) ≠ Real.sqrt (D₀ * r)) :
    (∀ x : ℝ, r * laplacePR1 h a L D₀ 0 r 0 (laplaceUnitCoeffs h a L D₀ 0 r) x =
        dimfulResetDensity1 1 L a h D₀ r x) ∧
      (∀ x : ℝ, r * laplacePR2 h a L D₀ 0 r 0 (laplaceUnitCoeffs h a L D₀ 0 r) x =
        dimfulResetDensity2 1 L a h D₀ r x) := by
  have hL : 0 < L := ha0.trans haL
  have hLa : 0 < L - a := sub_pos.mpr haL
  have hσ := diffLengthScale_pos hD hr
  let σ := diffLengthScale D₀ r
  let ℓ := rescaledLength L D₀ r
  let κ := couplingStrength h D₀
  let δ := asymmetryParam a L
  let c_stat : Fin 4 → ℝ :=
    ![resetConstA1 1 ℓ κ δ / (r * σ), resetConstB1 1 ℓ κ δ / (r * σ),
      resetConstA2 1 ℓ κ δ / (r * σ), resetConstB2 1 ℓ κ δ / (r * σ)]
  have hR1_0 : Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * 0) = h := by
    rw [mul_zero, add_zero, Real.sqrt_sq hh.le]
  have hR2_0 : Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * 0) = h := by
    rw [mul_zero, add_zero, Real.sqrt_sq hh.le]
  have hPR1_stat : ∀ x : ℝ, r * laplacePR1 h a L D₀ 0 r 0 c_stat x =
      dimfulResetDensity1 1 L a h D₀ r x := fun x ↦ by
    rw [laplacePR1_def, dimfulResetDensity1_def, resetDensity1_def, mul_add, mul_add,
      r_mul_laplacePart1_zero_eq x hh ha0 haL hD hr hres1]
    have hc0 : c_stat 0 = resetConstA1 1 ℓ κ δ / (r * σ) := rfl
    have hc1 : c_stat 1 = resetConstB1 1 ℓ κ δ / (r * σ) := rfl
    rw [hc0, hc1, laplaceHomA1_def, laplaceHomB1_def, hR1_0, sub_self, mul_zero, Real.exp_zero,
      dimlessGrad1_def]
    rw [show -x / (2 * D₀ * a) * (h + h) = -(κ / (δ * ℓ)) * (x / σ) by
      dsimp only [κ, δ, ℓ, σ]
      rw [couplingStrength_def, asymmetryParam_def, rescaledLength_def]
      field_simp [hD.ne', ha0.ne', hL.ne', hσ.ne']; ring]
    dsimp only [κ, δ, ℓ, σ]; field_simp [hr.ne', hσ.ne']
  have hPR2_stat : ∀ x : ℝ, r * laplacePR2 h a L D₀ 0 r 0 c_stat x =
      dimfulResetDensity2 1 L a h D₀ r x := fun x ↦ by
    rw [laplacePR2_def, dimfulResetDensity2_def, resetDensity2_def, mul_add, mul_add,
      r_mul_laplacePart2_zero_eq x hh ha0 haL hD hr hres2]
    have hc2 : c_stat 2 = resetConstA2 1 ℓ κ δ / (r * σ) := rfl
    have hc3 : c_stat 3 = resetConstB2 1 ℓ κ δ / (r * σ) := rfl
    rw [hc2, hc3, laplaceHomA2_def, laplaceHomB2_def, hR2_0, sub_self, mul_zero, Real.exp_zero,
      dimlessGrad2_def]
    rw [show x / (2 * D₀ * (L - a)) * (h + h) = -(-(κ / ((1 - δ) * ℓ))) * (x / σ) by
      dsimp only [κ, δ, ℓ, σ]
      rw [couplingStrength_def, asymmetryParam_def, rescaledLength_def]
      field_simp [hD.ne', hLa.ne', hL.ne', hσ.ne']; ring]
    dsimp only [κ, δ, ℓ, σ]; field_simp [hr.ne', hσ.ne']
  have hδ0 : δ ≠ 0 := by dsimp only [δ]; rw [asymmetryParam_def]; exact (div_pos ha0 hL).ne'
  have h1δ : 1 - δ ≠ 0 := by
    dsimp only [δ]; rw [asymmetryParam_def]; exact (sub_pos.mpr ((div_lt_one hL).mpr haL)).ne'
  have hbc0 : laplacePR1 h a L D₀ 0 r 0 c_stat 0 = 0 := by
    have h0 := hPR1_stat 0
    rw [dimfulResetDensity1_def, zero_div, resetDensity1_zero, zero_div] at h0
    exact (mul_eq_zero.mp h0).resolve_left hr.ne'
  have hbcL : laplacePR2 h a L D₀ 0 r 0 c_stat L = 0 := by
    have hL0 := hPR2_stat L
    rw [dimfulResetDensity2_def, ← rescaledLength_def L D₀ r] at hL0
    change r * laplacePR2 h a L D₀ 0 r 0 c_stat L =
      resetDensity2 1 ℓ κ δ ℓ / diffLengthScale D₀ r at hL0
    rw [resetDensity2_length (rescaledLength_pos hL hD hr).ne' h1δ, zero_div] at hL0
    exact (mul_eq_zero.mp hL0).resolve_left hr.ne'
  have hapex_eq : δ * ℓ = a / σ := by
    dsimp only [δ, ℓ, σ]; rw [asymmetryParam_def, rescaledLength_def]; field_simp [hL.ne', hσ.ne']
  have hcont_a : laplacePR1 h a L D₀ 0 r 0 c_stat a = laplacePR2 h a L D₀ 0 r 0 c_stat a := by
    have ha1 := hPR1_stat a; have ha2 := hPR2_stat a
    rw [dimfulResetDensity1_def] at ha1
    rw [← hapex_eq, resetDensity_apex (p_D := (1 : ℝ))
      (rescaledLength_pos hL hD hr).ne' (couplingStrength_pos hh hD).ne' hδ0 h1δ,
      hapex_eq, ← dimfulResetDensity2_def] at ha1
    exact mul_left_cancel₀ hr.ne' (ha1.trans ha2.symm)
  have hjump_a : D₀ * (laplacePR2Deriv h a L D₀ 0 r 0 c_stat a -
      laplacePR1Deriv h a L D₀ 0 r 0 c_stat a) =
      (h / a + h / (L - a)) * laplacePR1 h a L D₀ 0 r 0 c_stat a := by
    have hd1_lap := (hasDerivAt_laplacePR1 h a L D₀ 0 r 0 c_stat a).const_mul r
    have hd1_dim : HasDerivAt (fun t ↦ r * laplacePR1 h a L D₀ 0 r 0 c_stat t)
        (-(dimfulResetCurrent1 1 L a h D₀ r a +
          (h / a) * dimfulResetDensity1 1 L a h D₀ r a) / D₀) a :=
      (dimfulResetCurrent1_eq_fick hL ha0 hh hD hr).congr_of_eventuallyEq
        (Eventually.of_forall hPR1_stat)
    have hd2_lap := (hasDerivAt_laplacePR2 h a L D₀ 0 r 0 c_stat a).const_mul r
    have hd2_dim : HasDerivAt (fun t ↦ r * laplacePR2 h a L D₀ 0 r 0 c_stat t)
        (-(dimfulResetCurrent2 1 L a h D₀ r a -
          (h / (L - a)) * dimfulResetDensity2 1 L a h D₀ r a) / D₀) a :=
      (dimfulResetCurrent2_eq_fick hL haL hh hD hr).congr_of_eventuallyEq
        (Eventually.of_forall hPR2_stat)
    have hcurr_eq : dimfulResetCurrent1 1 L a h D₀ r a = dimfulResetCurrent2 1 L a h D₀ r a := by
      rw [dimfulResetCurrent1_def, dimfulResetCurrent2_def, ← hapex_eq,
        resetCurrent_apex (rescaledLength_pos hL hD hr).ne' hδ0 h1δ]
    have hdens_eq : dimfulResetDensity1 1 L a h D₀ r a = dimfulResetDensity2 1 L a h D₀ r a := by
      rw [← hPR1_stat a, ← hPR2_stat a, hcont_a]
    have hmul_r : D₀ * (r * laplacePR2Deriv h a L D₀ 0 r 0 c_stat a -
        r * laplacePR1Deriv h a L D₀ 0 r 0 c_stat a) =
        (h / a + h / (L - a)) * (r * laplacePR1 h a L D₀ 0 r 0 c_stat a) := by
      rw [hd1_lap.unique hd1_dim, hd2_lap.unique hd2_dim, hcurr_eq, hdens_eq, ← hPR2_stat a,
        ← hcont_a]
      field_simp [hD.ne']; ring
    exact mul_left_cancel₀ hr.ne' (by linear_combination hmul_r)
  rw [← laplaceUnitCoeffs_unique hh ha0 haL hD le_rfl
    ((laplaceMatrix_mulVec_iff hD.ne' c_stat).mpr ⟨hbc0, hbcL, hcont_a, hjump_a⟩)]
  exact ⟨hPR1_stat, hPR2_stat⟩

private lemma integral_laplaceUnitPR_zero {h a L D₀ r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres1 : h / a ≠ Real.sqrt (D₀ * r)) (hres2 : h / (L - a) ≠ Real.sqrt (D₀ * r)) :
    let ℓ := rescaledLength L D₀ r
    let κ := couplingStrength h D₀
    let δ := asymmetryParam a L
    (∫ x in (0 : ℝ)..a, laplacePR1 h a L D₀ 0 r 0 (laplaceUnitCoeffs h a L D₀ 0 r) x) +
      (∫ x in a..L, laplacePR2 h a L D₀ 0 r 0 (laplaceUnitCoeffs h a L D₀ 0 r) x) =
      resetProb 1 ℓ κ δ / r := by
  intro ℓ κ δ
  have hL : 0 < L := ha0.trans haL
  let σ := diffLengthScale D₀ r
  have hσ := diffLengthScale_pos hD hr
  obtain ⟨h1, h2⟩ := laplaceUnitPR_zero_eq_dimful hh ha0 haL hD hr hres1 hres2
  have hapex : a / σ = δ * ℓ := by
    dsimp only [δ, ℓ, σ]; rw [asymmetryParam_def, rescaledLength_def]; field_simp [hL.ne', hσ.ne']
  have hL_eq : L / σ = ℓ := (rescaledLength_def L D₀ r).symm
  have hI1 : r * ∫ x in (0 : ℝ)..a,
      laplacePR1 h a L D₀ 0 r 0 (laplaceUnitCoeffs h a L D₀ 0 r) x = resetProb1 1 ℓ κ δ := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun x _ ↦ by rw [h1 x, dimfulResetDensity1_def],
      intervalIntegral.integral_div,
      intervalIntegral.integral_comp_div (fun y ↦ resetDensity1 1 ℓ κ δ y) hσ.ne',
      zero_div, hapex, smul_eq_mul, resetProb1_def]
    field_simp [hσ.ne']
  have hI2 : r * ∫ x in a..L,
      laplacePR2 h a L D₀ 0 r 0 (laplaceUnitCoeffs h a L D₀ 0 r) x = resetProb2 1 ℓ κ δ := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun x _ ↦ by rw [h2 x, dimfulResetDensity2_def],
      intervalIntegral.integral_div,
      intervalIntegral.integral_comp_div (fun y ↦ resetDensity2 1 ℓ κ δ y) hσ.ne',
      hapex, hL_eq, smul_eq_mul, resetProb2_def]
    field_simp [hσ.ne']
  rw [resetProb_def]; exact (eq_div_iff hr.ne').mpr (by linear_combination hI1 + hI2)

private lemma continuous_laplaceRate (r D₀ : ℝ) : Continuous (fun s : ℝ ↦ laplaceRate s r D₀) := by
  simp_rw [laplaceRate_def]; exact ((continuous_id.add continuous_const).div_const D₀).sqrt

private lemma continuousOn_laplacePart_core {h v L D₀ r sgn : ℝ} {S : Set ℝ}
    (hD : 0 < D₀) (hr : 0 < r) (hL : 0 < L) (hs0 : ∀ s ∈ S, 0 ≤ s)
    (hden : ∀ s ∈ S, (r + s) * h ^ 2 - D₀ * r ^ 2 * v ^ 2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      ((1 + (0 : ℝ)) / (2 * Real.sqrt (D₀ * (r + p.1)))) *
        ((D₀ * r * v ^ 2) / ((r + p.1) * h ^ 2 - D₀ * r ^ 2 * v ^ 2)) *
        ((r * Real.cosh (laplaceRate p.1 r D₀ * (p.2 - L / 2)) +
          sgn * (laplaceRate p.1 r D₀ * (h / v) *
            Real.sinh (laplaceRate p.1 r D₀ * (p.2 - L / 2)))) /
          Real.sinh (laplaceRate p.1 r D₀ * (L / 2)))) (S ×ˢ Set.univ) := by
  have hq : Continuous (fun p : ℝ × ℝ ↦ laplaceRate p.1 r D₀) :=
    (continuous_laplaceRate r D₀).comp continuous_fst
  have hrad : Continuous (fun p : ℝ × ℝ ↦ 2 * Real.sqrt (D₀ * (r + p.1))) :=
    (((continuous_const : Continuous fun _ : ℝ × ℝ ↦ r).add
      continuous_fst).const_mul D₀).sqrt.const_mul 2 |>.congr fun p ↦ by
        simp only [Pi.add_apply]
  have hsq : ContinuousOn (fun p : ℝ × ℝ ↦ (1 + (0 : ℝ)) / (2 * Real.sqrt (D₀ * (r + p.1))))
      (S ×ˢ Set.univ) :=
    continuousOn_const.div hrad.continuousOn fun p hp ↦
      mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (mul_pos hD (by linarith [hs0 p.1 hp.1]))).ne'
  have hfrac : ContinuousOn
      (fun p : ℝ × ℝ ↦ (D₀ * r * v ^ 2) / ((r + p.1) * h ^ 2 - D₀ * r ^ 2 * v ^ 2))
      (S ×ˢ Set.univ) :=
    continuousOn_const.div
      (((((continuous_const : Continuous fun _ : ℝ × ℝ ↦ r).add
        continuous_fst).mul_const (h ^ 2)).sub
          (continuous_const : Continuous fun _ : ℝ × ℝ ↦ D₀ * r ^ 2 * v ^ 2)).congr fun p ↦ by
            simp only [Pi.sub_apply, Pi.add_apply]).continuousOn
      fun p hp ↦ hden p.1 hp.1
  have harg : Continuous (fun p : ℝ × ℝ ↦ laplaceRate p.1 r D₀ * (p.2 - L / 2)) :=
    hq.mul (continuous_snd.sub continuous_const)
  have hhyp : ContinuousOn (fun p : ℝ × ℝ ↦
      (r * Real.cosh (laplaceRate p.1 r D₀ * (p.2 - L / 2)) +
        sgn * (laplaceRate p.1 r D₀ * (h / v) *
          Real.sinh (laplaceRate p.1 r D₀ * (p.2 - L / 2)))) /
        Real.sinh (laplaceRate p.1 r D₀ * (L / 2))) (S ×ˢ Set.univ) :=
    ((((Real.continuous_cosh.comp harg).const_mul r).add
      (((hq.mul_const (h / v)).mul (Real.continuous_sinh.comp harg)).const_mul
        sgn)).continuousOn).div (Real.continuous_sinh.comp (hq.mul_const (L / 2))).continuousOn
      fun p hp ↦ (Real.sinh_pos_iff.mpr (mul_pos (laplaceRate_pos hD (by linarith [hs0 p.1 hp.1]))
        (half_pos hL))).ne'
  exact (hsq.mul hfrac).mul hhyp

private lemma continuousOn_laplacePart1_prod {h a L D₀ r : ℝ} {S : Set ℝ}
    (hD : 0 < D₀) (hr : 0 < r) (hL : 0 < L) (hs0 : ∀ s ∈ S, 0 ≤ s)
    (hden1 : ∀ s ∈ S, (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦ laplacePart1 h a L D₀ p.1 r 0 p.2) (S ×ˢ Set.univ) := by
  simpa only [laplacePart1_def, laplaceDiffNormConst_def, sub_eq_add_neg, neg_one_mul] using
    continuousOn_laplacePart_core (sgn := -1) hD hr hL hs0 hden1

private lemma continuousOn_laplacePart2_prod {h a L D₀ r : ℝ} {S : Set ℝ}
    (hD : 0 < D₀) (hr : 0 < r) (hL : 0 < L) (hs0 : ∀ s ∈ S, 0 ≤ s)
    (hden2 : ∀ s ∈ S, (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦ laplacePart2 h a L D₀ p.1 r 0 p.2) (S ×ˢ Set.univ) := by
  simpa only [laplacePart2_def, laplaceDiffNormConst_def, one_mul] using
    continuousOn_laplacePart_core (sgn := 1) hD hr hL hs0 hden2

private lemma continuous_laplaceMatrix (h a L D₀ : ℝ) : Continuous (laplaceMatrix h a L D₀) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hR1 : Continuous (fun s : ℝ ↦ Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).sqrt
  have hR2 : Continuous (fun s : ℝ ↦ Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).sqrt
  have hA1 : ∀ x, Continuous (fun s ↦ laplaceHomA1 h a D₀ s x) := fun x ↦ by
    simp_rw [laplaceHomA1_def]; exact (continuous_const.mul (continuous_const.add hR1)).rexp
  have hB1 : ∀ x, Continuous (fun s ↦ laplaceHomB1 h a D₀ s x) := fun x ↦ by
    simp_rw [laplaceHomB1_def]; exact (continuous_const.mul (continuous_const.sub hR1)).rexp
  have hA2 : ∀ x, Continuous (fun s ↦ laplaceHomA2 h a L D₀ s x) := fun x ↦ by
    simp_rw [laplaceHomA2_def]; exact (continuous_const.mul (continuous_const.add hR2)).rexp
  have hB2 : ∀ x, Continuous (fun s ↦ laplaceHomB2 h a L D₀ s x) := fun x ↦ by
    simp_rw [laplaceHomB2_def]; exact (continuous_const.mul (continuous_const.sub hR2)).rexp
  fin_cases i <;> fin_cases j <;> simp only [laplaceMatrix_def]
  · exact hA1 0
  · exact hB1 0
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact hA2 L
  · exact hB2 L
  · exact hA1 a
  · exact hB1 a
  · exact (hA2 a).neg
  · exact (hB2 a).neg
  · simp_rw [laplaceHomA1Deriv_def]
    exact (continuous_const.mul (hA1 a)).add
      (((continuous_const.add hR1).neg.div_const _).mul (hA1 a))
  · simp_rw [laplaceHomB1Deriv_def]
    exact (continuous_const.mul (hB1 a)).add
      (((continuous_const.sub hR1).neg.div_const _).mul (hB1 a))
  · simp_rw [laplaceHomA2Deriv_def]
    exact (((continuous_const.add hR2).div_const _).mul (hA2 a)).neg
  · simp_rw [laplaceHomB2Deriv_def]
    exact (((continuous_const.sub hR2).div_const _).mul (hB2 a)).neg

private lemma continuousOn_laplaceUnitCoeffs {h a L D₀ r : ℝ} {S : Set ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) (hs0 : ∀ s ∈ S, 0 ≤ s)
    (hden1 : ∀ s ∈ S, (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0)
    (hden2 : ∀ s ∈ S, (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) :
    ContinuousOn (fun s ↦ laplaceUnitCoeffs h a L D₀ s r) S := by
  have hL : 0 < L := ha0.trans haL
  have hinv : ContinuousOn (fun s ↦ (laplaceMatrix h a L D₀ s)⁻¹) S := fun s hs ↦
    ((continuous_laplaceMatrix h a L D₀).continuousAt.matrix_inv
      (laplaceMatrix_det_ne_zero hh ha0 haL hD (hs0 s hs))).continuousWithinAt
  have hp1 := continuousOn_laplacePart1_prod (h := h) (a := a) hD hr hL hs0 hden1
  have hp2 := continuousOn_laplacePart2_prod (h := h) (a := a) hD hr hL hs0 hden2
  have hp1_s : ∀ x, ContinuousOn (fun s ↦ laplacePart1 h a L D₀ s r 0 x) S := fun x ↦
    hp1.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, trivial⟩
  have hp2_s : ∀ x, ContinuousOn (fun s ↦ laplacePart2 h a L D₀ s r 0 x) S := fun x ↦
    hp2.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, trivial⟩
  have hrhs : ContinuousOn (fun s ↦ laplaceRHS h a L D₀ s r 0) S := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hq := continuous_laplaceRate r D₀
    have hrad : Continuous (fun s : ℝ ↦ 2 * Real.sqrt (D₀ * (r + s))) :=
      (((continuous_const : Continuous fun _ : ℝ ↦ r).add
        continuous_id).const_mul D₀).sqrt.const_mul 2 |>.congr fun s ↦ by
          simp only [Pi.add_apply, id_eq]
    have hsq : ContinuousOn (fun s : ℝ ↦ (1 + (0 : ℝ)) / (2 * Real.sqrt (D₀ * (r + s)))) S :=
      continuousOn_const.div hrad.continuousOn fun s hs ↦
        mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (mul_pos hD (by linarith [hs0 s hs]))).ne'
    have hsh : ContinuousOn (fun s : ℝ ↦ Real.sinh (laplaceRate s r D₀ * (L / 2))) S :=
      (Real.continuous_sinh.comp (hq.mul_const (L / 2))).continuousOn
    have hsh_ne : ∀ s ∈ S, Real.sinh (laplaceRate s r D₀ * (L / 2)) ≠ 0 := fun s hs ↦
      (Real.sinh_pos_iff.mpr
        (mul_pos (laplaceRate_pos hD (by linarith [hs0 s hs])) (half_pos hL))).ne'
    have hden1_cont : Continuous (fun s : ℝ ↦ (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2) :=
      ((((continuous_const : Continuous fun _ : ℝ ↦ r).add continuous_id).mul_const
        (h ^ 2)).sub
          (continuous_const : Continuous fun _ : ℝ ↦ D₀ * r ^ 2 * a ^ 2)).congr fun s ↦ by
            simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    have hden2_cont : Continuous (fun s : ℝ ↦ (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2) :=
      ((((continuous_const : Continuous fun _ : ℝ ↦ r).add continuous_id).mul_const
        (h ^ 2)).sub
          (continuous_const : Continuous fun _ : ℝ ↦ D₀ * r ^ 2 * (L - a) ^ 2)).congr fun s ↦ by
            simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    have hp1'_cont : ContinuousOn (fun s ↦ laplacePart1Deriv h a L D₀ s r 0 a) S := by
      simp_rw [laplacePart1Deriv_def, laplaceDiffNormConst_def]
      refine (hsq.mul (continuousOn_const.div hden1_cont.continuousOn hden1)).mul
        (((((hq.const_mul r).mul (Real.continuous_sinh.comp (hq.mul_const _))).sub
          (((hq.pow 2).mul_const (h / a)).mul
            (Real.continuous_cosh.comp (hq.mul_const _)))).continuousOn).div hsh hsh_ne)
    have hp2'_cont : ContinuousOn (fun s ↦ laplacePart2Deriv h a L D₀ s r 0 a) S := by
      simp_rw [laplacePart2Deriv_def, laplaceDiffNormConst_def]
      refine (hsq.mul (continuousOn_const.div hden2_cont.continuousOn hden2)).mul
        (((((hq.const_mul r).mul (Real.continuous_sinh.comp (hq.mul_const _))).add
          (((hq.pow 2).mul_const (h / (L - a))).mul
            (Real.continuous_cosh.comp (hq.mul_const _)))).continuousOn).div hsh hsh_ne)
    fin_cases i <;> simp only [laplaceRHS_def]
    · exact (hp1_s 0).neg
    · exact (hp2_s L).neg
    · exact ((hp1_s a).sub (hp2_s a)).neg
    · exact ((hp1'_cont.sub hp2'_cont).add (continuousOn_const.mul (hp1_s a))).neg
  have heq : (fun s ↦ laplaceUnitCoeffs h a L D₀ s r) =
      fun s i ↦ ∑ j : Fin 4, (laplaceMatrix h a L D₀ s)⁻¹ i j * laplaceRHS h a L D₀ s r 0 j := by
    ext s i; rw [laplaceUnitCoeffs_def, Matrix.mulVec, dotProduct]
  rw [heq]
  refine continuousOn_pi.mpr fun i ↦ ?_
  simp_rw [Fin.sum_univ_four]
  have hterm : ∀ j : Fin 4, ContinuousOn (fun s ↦
      (laplaceMatrix h a L D₀ s)⁻¹ i j * laplaceRHS h a L D₀ s r 0 j) S := fun j ↦
    (continuousOn_pi.mp (continuousOn_pi.mp hinv i) j).mul (continuousOn_pi.mp hrhs j)
  exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)

private lemma nonres_interval_aux {h a L D₀ r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres1 : h / a ≠ Real.sqrt (D₀ * r)) (hres2 : h / (L - a) ≠ Real.sqrt (D₀ * r)) :
    ∃ δ₀ > 0,
      (∀ s ∈ Set.Icc 0 δ₀, (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0) ∧
      (∀ s ∈ Set.Icc 0 δ₀, (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) := by
  let d₁0 := r * h ^ 2 - D₀ * r ^ 2 * a ^ 2
  let d₂0 := r * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2
  have hd₁0 := res_denom_ne_zero_of_nonres hh ha0 hD hr hres1
  have hd₂0 := res_denom_ne_zero_of_nonres hh (sub_pos.mpr haL) hD hr hres2
  refine ⟨min (|d₁0| / (2 * h ^ 2)) (|d₂0| / (2 * h ^ 2)),
    lt_min (div_pos (abs_pos.mpr hd₁0) (by positivity))
      (div_pos (abs_pos.mpr hd₂0) (by positivity)),
    fun s hs heq ↦ ?_, fun s hs heq ↦ ?_⟩
  · have hle := mul_le_mul_of_nonneg_right (hs.2.trans (min_le_left _ _)) (sq_nonneg h)
    have hdiv : |d₁0| / (2 * h ^ 2) * h ^ 2 = |d₁0| / 2 := by field_simp [hh.ne']
    have habs : |d₁0| ≤ s * h ^ 2 := by
      have hsub : d₁0 = -(s * h ^ 2) := by dsimp only [d₁0]; linear_combination heq
      rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg hs.1 (sq_nonneg h))]
    linarith [abs_pos.mpr hd₁0]
  · have hle := mul_le_mul_of_nonneg_right (hs.2.trans (min_le_right _ _)) (sq_nonneg h)
    have hdiv : |d₂0| / (2 * h ^ 2) * h ^ 2 = |d₂0| / 2 := by field_simp [hh.ne']
    have habs : |d₂0| ≤ s * h ^ 2 := by
      have hsub : d₂0 = -(s * h ^ 2) := by dsimp only [d₂0]; linear_combination heq
      rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg hs.1 (sq_nonneg h))]
    linarith [abs_pos.mpr hd₂0]

private lemma tendsto_laplaceUnitPR_pointwise {h a L D₀ r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres1 : h / a ≠ Real.sqrt (D₀ * r)) (hres2 : h / (L - a) ≠ Real.sqrt (D₀ * r)) :
    (∀ x : ℝ, Tendsto (fun s ↦ laplacePR1 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x)
        (𝓝[>] 0) (𝓝 (laplacePR1 h a L D₀ 0 r 0 (laplaceUnitCoeffs h a L D₀ 0 r) x))) ∧
      (∀ x : ℝ, Tendsto (fun s ↦ laplacePR2 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x)
        (𝓝[>] 0) (𝓝 (laplacePR2 h a L D₀ 0 r 0 (laplaceUnitCoeffs h a L D₀ 0 r) x))) := by
  obtain ⟨δ₀, hδ₀, hden1, hden2⟩ := nonres_interval_aux hh ha0 haL hD hr hres1 hres2
  have hL : 0 < L := ha0.trans haL
  have hc_cont := continuousOn_laplaceUnitCoeffs (S := Set.Icc 0 δ₀) hh ha0 haL hD hr
    (fun _ hs ↦ hs.1) hden1 hden2
  have hp1 := continuousOn_laplacePart1_prod (S := Set.Icc 0 δ₀) (h := h) (a := a) hD hr hL
    (fun _ hs ↦ hs.1) hden1
  have hp2 := continuousOn_laplacePart2_prod (S := Set.Icc 0 δ₀) (h := h) (a := a) hD hr hL
    (fun _ hs ↦ hs.1) hden2
  have hnhds : Set.Icc 0 δ₀ ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE hδ₀
  have hmono : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≥] 0 := nhdsWithin_mono 0 fun _ ht ↦ le_of_lt ht
  have hR1 : Continuous (fun s : ℝ ↦ Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).sqrt
  have hR2 : Continuous (fun s : ℝ ↦ Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).sqrt
  constructor <;> intro x
  · have hA1 : Continuous (fun s ↦ laplaceHomA1 h a D₀ s x) := by
      simp_rw [laplaceHomA1_def]; exact (continuous_const.mul (continuous_const.add hR1)).rexp
    have hB1 : Continuous (fun s ↦ laplaceHomB1 h a D₀ s x) := by
      simp_rw [laplaceHomB1_def]; exact (continuous_const.mul (continuous_const.sub hR1)).rexp
    have hPR1 : ContinuousOn
        (fun s ↦ laplacePR1 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x) (Set.Icc 0 δ₀) := by
      simp_rw [laplacePR1_def]
      exact ((hp1.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, trivial⟩).add
        ((continuousOn_pi.mp hc_cont 0).mul hA1.continuousOn)).add
        ((continuousOn_pi.mp hc_cont 1).mul hB1.continuousOn)
    exact ((hPR1.continuousWithinAt ⟨le_rfl,
      hδ₀.le⟩).mono_of_mem_nhdsWithin hnhds).tendsto.mono_left
      hmono
  · have hA2 : Continuous (fun s ↦ laplaceHomA2 h a L D₀ s x) := by
      simp_rw [laplaceHomA2_def]; exact (continuous_const.mul (continuous_const.add hR2)).rexp
    have hB2 : Continuous (fun s ↦ laplaceHomB2 h a L D₀ s x) := by
      simp_rw [laplaceHomB2_def]; exact (continuous_const.mul (continuous_const.sub hR2)).rexp
    have hPR2 : ContinuousOn
        (fun s ↦ laplacePR2 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x) (Set.Icc 0 δ₀) := by
      simp_rw [laplacePR2_def]
      exact ((hp2.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, trivial⟩).add
        ((continuousOn_pi.mp hc_cont 2).mul hA2.continuousOn)).add
        ((continuousOn_pi.mp hc_cont 3).mul hB2.continuousOn)
    exact ((hPR2.continuousWithinAt ⟨le_rfl,
      hδ₀.le⟩).mono_of_mem_nhdsWithin hnhds).tendsto.mono_left
      hmono

private lemma tendsto_integral_laplaceUnitPR {h a L D₀ r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres1 : h / a ≠ Real.sqrt (D₀ * r)) (hres2 : h / (L - a) ≠ Real.sqrt (D₀ * r)) :
    (Tendsto (fun s ↦ ∫ x in (0 : ℝ)..a,
        laplacePR1 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x)
      (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..a,
        laplacePR1 h a L D₀ 0 r 0 (laplaceUnitCoeffs h a L D₀ 0 r) x))) ∧
    (Tendsto (fun s ↦ ∫ x in a..L,
        laplacePR2 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x)
      (𝓝[>] 0)
      (𝓝 (∫ x in a..L,
        laplacePR2 h a L D₀ 0 r 0 (laplaceUnitCoeffs h a L D₀ 0 r) x))) := by
  have hL : 0 < L := ha0.trans haL
  obtain ⟨δ₀, hδ₀, hden1, hden2⟩ := nonres_interval_aux hh ha0 haL hD hr hres1 hres2
  have hc_cont := continuousOn_laplaceUnitCoeffs (S := Set.Icc 0 δ₀) hh ha0 haL hD hr
    (fun _ hs ↦ hs.1) hden1 hden2
  let K := Set.Icc (0 : ℝ) δ₀ ×ˢ Set.Icc (0 : ℝ) L
  have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ laplacePart1 h a L D₀ p.1 r 0 p.2) K :=
    (continuousOn_laplacePart1_prod (S := Set.Icc 0 δ₀) (h := h) (a := a) hD hr hL
      (fun _ hs ↦ hs.1) hden1).mono fun _ hp ↦ ⟨hp.1, trivial⟩
  have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ laplacePart2 h a L D₀ p.1 r 0 p.2) K :=
    (continuousOn_laplacePart2_prod (S := Set.Icc 0 δ₀) (h := h) (a := a) hD hr hL
      (fun _ hs ↦ hs.1) hden2).mono fun _ hp ↦ ⟨hp.1, trivial⟩
  obtain ⟨hlim1, hlim2⟩ := tendsto_laplaceUnitPR_pointwise hh ha0 haL hD hr hres1 hres2
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hF₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      laplacePR1 h a L D₀ p.1 r 0 (laplaceUnitCoeffs h a L D₀ p.1 r) p.2) K := by
    simp_rw [laplacePR1_def, laplaceHomA1_def, laplaceHomB1_def]
    have hR1 : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * p.1)) :=
      (continuous_const.add (continuous_const.mul continuous_fst)).sqrt
    exact (hp1.add
      (((continuousOn_pi.mp hc_cont 0).comp continuousOn_fst fun _ (hp : _ ∈ K) ↦ hp.1).mul
        ((continuous_snd.neg.div_const _).mul (continuous_const.add hR1)).rexp.continuousOn)).add
      (((continuousOn_pi.mp hc_cont 1).comp continuousOn_fst fun _ (hp : _ ∈ K) ↦ hp.1).mul
        ((continuous_snd.neg.div_const _).mul (continuous_const.sub hR1)).rexp.continuousOn)
  have hF₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      laplacePR2 h a L D₀ p.1 r 0 (laplaceUnitCoeffs h a L D₀ p.1 r) p.2) K := by
    simp_rw [laplacePR2_def, laplaceHomA2_def, laplaceHomB2_def]
    have hR2 : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * p.1)) :=
      (continuous_const.add (continuous_const.mul continuous_fst)).sqrt
    exact (hp2.add
      (((continuousOn_pi.mp hc_cont 2).comp continuousOn_fst fun _ (hp : _ ∈ K) ↦ hp.1).mul
        ((continuous_snd.div_const _).mul (continuous_const.add hR2)).rexp.continuousOn)).add
      (((continuousOn_pi.mp hc_cont 3).comp continuousOn_fst fun _ (hp : _ ∈ K) ↦ hp.1).mul
        ((continuous_snd.div_const _).mul (continuous_const.sub hR2)).rexp.continuousOn)
  obtain ⟨M₁, hM₁⟩ := hK_cpt.exists_bound_of_continuousOn hF₁_cont
  obtain ⟨M₂, hM₂⟩ := hK_cpt.exists_bound_of_continuousOn hF₂_cont
  constructor
  · simp_rw [intervalIntegral.integral_of_le ha0.le]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M₁)
      (Eventually.of_forall fun s ↦
        (continuous_laplacePR1 h a L D₀ s r 0
          (laplaceUnitCoeffs h a L D₀ s r)).aestronglyMeasurable)
      ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ hlim1 x)
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with s hs
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
      hM₁ (s, x) ⟨⟨hs.1.le, hs.2.le⟩, ⟨hx.1.le, hx.2.trans haL.le⟩⟩
  · simp_rw [intervalIntegral.integral_of_le haL.le]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M₂)
      (Eventually.of_forall fun s ↦
        (continuous_laplacePR2 h a L D₀ s r 0
          (laplaceUnitCoeffs h a L D₀ s r)).aestronglyMeasurable)
      ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ hlim2 x)
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with s hs
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
      hM₂ (s, x) ⟨⟨hs.1.le, hs.2.le⟩, ⟨ha0.le.trans hx.1.le, hx.2⟩⟩

/-- Unsmuggled Final Value Theorem limit for the resetting origin jump:
$\lim_{s \to 0^+} s (1 + j_{\mathrm{diff}}(s)) = r p_D$ (`main.tex:772`). -/
theorem tendsto_s_mul_laplaceJDiff {h a L D₀ r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres1 : h / a ≠ Real.sqrt (D₀ * r)) (hres2 : h / (L - a) ≠ Real.sqrt (D₀ * r)) :
    Tendsto (fun s ↦ s * (1 + laplaceJDiff h a L D₀ s r)) (𝓝[>] 0)
      (𝓝 (r * normDiffProb (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)))
        := by
  have hL : 0 < L := ha0.trans haL
  obtain ⟨δ₀, hδ₀, hden1, hden2⟩ := nonres_interval_aux hh ha0 haL hD hr hres1 hres2
  let G : ℝ → ℝ := fun s ↦
    1 / (s + r) +
      ((∫ x in (0 : ℝ)..a, laplacePR1 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x) +
        (∫ x in a..L, laplacePR2 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x))
  have h_eq : ∀ᶠ s in 𝓝[>] (0 : ℝ), s * (1 + laplaceJDiff h a L D₀ s r) = (G s)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with s hs
    have hs_icc : s ∈ Set.Icc 0 δ₀ := ⟨hs.1.le, hs.2.le⟩
    have hne := (one_sub_laplaceUnitJump_pos hh ha0 haL hD hr hs.1
      (hden1 s hs_icc) (hden2 s hs_icc)).ne'
    have h1m := one_sub_laplaceUnitJump_eq hh ha0 haL hD hr hs.1.le
      (hden1 s hs_icc) (hden2 s hs_icc)
    dsimp only at h1m
    rw [one_add_laplaceJDiff_eq hne, h1m,
      show s / (s + r) +
          s * ((∫ x in (0 : ℝ)..a, laplacePR1 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x) +
            (∫ x in a..L, laplacePR2 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x)) =
          s * G s by dsimp only [G]; ring,
      one_div, mul_inv, mul_inv_cancel_left₀ hs.1.ne']
  obtain ⟨hI1_lim, hI2_lim⟩ := tendsto_integral_laplaceUnitPR hh ha0 haL hD hr hres1 hres2
  have hsr_lim : Tendsto (fun s : ℝ ↦ 1 / (s + r)) (𝓝[>] 0) (𝓝 (1 / r)) := by
    have hc : ContinuousAt (fun s : ℝ ↦ 1 / (s + r)) 0 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by simpa using hr.ne')
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hG_lim : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := by
    have h0 : G 0 = 1 / r +
        ((∫ x in (0 : ℝ)..a, laplacePR1 h a L D₀ 0 r 0 (laplaceUnitCoeffs h a L D₀ 0 r) x) +
          (∫ x in a..L, laplacePR2 h a L D₀ 0 r 0 (laplaceUnitCoeffs h a L D₀ 0 r) x)) := by
      dsimp only [G]; rw [zero_add]
    rw [h0]; exact hsr_lim.add (hI1_lim.add hI2_lim)
  have hG0_val : G 0 =
      (1 + resetProb 1 (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)) /
        r := by
    dsimp only [G]; rw [zero_add, integral_laplaceUnitPR_zero hh ha0 haL hD hr hres1 hres2]; ring
  have hG0_pos : 0 < G 0 := by
    rw [hG0_val]
    have hδ := asymmetryParam_mem_Ioo ha0 haL
    have hrp := resetProb_pos zero_lt_one (rescaledLength_pos hL hD hr)
      (couplingStrength_pos hh hD) hδ.1 hδ.2
    positivity
  rw [tendsto_congr' h_eq]
  convert hG_lim.inv₀ hG0_pos.ne' using 2
  rw [hG0_val, inv_div, normDiffProb_def]; ring

/-- Unsmuggled Final Value Theorem limit for $\hat{A}_D(s)$:
$\lim_{s \to 0^+} s \hat{A}_D(s) = \frac{p_D}{2} \sqrt{r / D_0}$ (`main.tex:772`). -/
theorem tendsto_s_mul_laplaceDiffNormConst {h a L D₀ r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres1 : h / a ≠ Real.sqrt (D₀ * r)) (hres2 : h / (L - a) ≠ Real.sqrt (D₀ * r)) :
    let p_D := normDiffProb (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
    Tendsto (fun s ↦ s * laplaceDiffNormConst s r D₀ (laplaceJDiff h a L D₀ s r)) (𝓝[>] 0)
      (𝓝 ((p_D / 2) * Real.sqrt (r / D₀))) := by
  intro p_D
  have hnum := tendsto_s_mul_laplaceJDiff hh ha0 haL hD hr hres1 hres2
  have hden : Tendsto (fun s : ℝ ↦ 2 * Real.sqrt (D₀ * (r + s))) (𝓝[>] 0)
      (𝓝 (2 * Real.sqrt (D₀ * r))) := by
    have hc : Continuous (fun s : ℝ ↦ 2 * Real.sqrt (D₀ * (r + s))) :=
      ((continuous_id.add
        (continuous_const : Continuous fun _ : ℝ ↦ r)).const_mul D₀).sqrt.const_mul 2 |>.congr
        fun s ↦ by simp only [Pi.add_apply, id_eq]; ring_nf
    simpa [add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have h_eq : (fun s ↦ s * laplaceDiffNormConst s r D₀ (laplaceJDiff h a L D₀ s r)) =
      fun s ↦ (s * (1 + laplaceJDiff h a L D₀ s r)) / (2 * Real.sqrt (D₀ * (r + s))) := by
    ext s; rw [laplaceDiffNormConst_def]; ring
  rw [h_eq]
  convert hnum.div hden (by positivity) using 2
  have hsqrt : Real.sqrt (r / D₀) = r / Real.sqrt (D₀ * r) := by
    rw [Real.sqrt_div hr.le, Real.sqrt_mul hD.le r]
    field_simp [(Real.sqrt_pos.mpr hD).ne', (Real.sqrt_pos.mpr hr).ne']
    rw [Real.sq_sqrt hr.le]
  rw [hsqrt]; ring

/-- Unsmuggled Final Value Theorem limit for the diffusion-phase density:
$\lim_{s \to 0^+} s \hat{P}_D(x, s) = P_D(x)$ (`main.tex:775`). -/
theorem tendsto_s_mul_laplaceDiffDensity {h a L D₀ r : ℝ} (x : ℝ)
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres1 : h / a ≠ Real.sqrt (D₀ * r)) (hres2 : h / (L - a) ≠ Real.sqrt (D₀ * r)) :
    let p_D := normDiffProb (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
    Tendsto (fun s ↦ s * laplaceDiffDensity L s r D₀ (laplaceJDiff h a L D₀ s r) x) (𝓝[>] 0)
      (𝓝 (dimfulDiffDensity p_D L D₀ r x)) := by
  intro p_D
  have hL : 0 < L := ha0.trans haL
  have hA := tendsto_s_mul_laplaceDiffNormConst hh ha0 haL hD hr hres1 hres2
  have hq := continuous_laplaceRate r D₀
  have hq0 : laplaceRate 0 r D₀ = Real.sqrt (r / D₀) := by rw [laplaceRate_def, zero_add]
  have hsh0 : Real.sinh (laplaceRate 0 r D₀ * (L / 2)) ≠ 0 := by
    rw [hq0]; exact (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (div_pos hr hD))
      (half_pos hL))).ne'
  have hfac : Tendsto (fun s : ℝ ↦
      Real.cosh (laplaceRate s r D₀ * (x - L / 2)) / Real.sinh (laplaceRate s r D₀ * (L / 2)))
      (𝓝[>] 0)
      (𝓝 (Real.cosh (Real.sqrt (r / D₀) * (x - L / 2)) /
        Real.sinh (Real.sqrt (r / D₀) * (L / 2)))) := by
    have hc : ContinuousAt (fun s : ℝ ↦
        Real.cosh (laplaceRate s r D₀ * (x - L / 2)) /
          Real.sinh (laplaceRate s r D₀ * (L / 2))) 0 :=
      ((Real.continuous_cosh.comp (hq.mul_const (x - L / 2))).continuousAt).div
        ((Real.continuous_sinh.comp (hq.mul_const (L / 2))).continuousAt) hsh0
    simpa [hq0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h_eq : (fun s ↦ s * laplaceDiffDensity L s r D₀ (laplaceJDiff h a L D₀ s r) x) =
      fun s ↦ (s * laplaceDiffNormConst s r D₀ (laplaceJDiff h a L D₀ s r)) *
        (Real.cosh (laplaceRate s r D₀ * (x - L / 2)) /
          Real.sinh (laplaceRate s r D₀ * (L / 2))) := by
    ext s; rw [laplaceDiffDensity_def]; ring
  rw [h_eq]
  convert hA.mul hfac using 2
  dsimp only [p_D]
  rw [dimfulDiffDensity_def, diffDensity_def, rescaledLength_def, diffLengthScale_def]
  have hinv : (Real.sqrt (D₀ / r))⁻¹ = Real.sqrt (r / D₀) := by rw [← Real.sqrt_inv, inv_div]
  have harg1 : x / Real.sqrt (D₀ / r) - L / Real.sqrt (D₀ / r) / 2 =
      Real.sqrt (r / D₀) * (x - L / 2) := by rw [← hinv]; ring
  have harg2 : L / Real.sqrt (D₀ / r) / 2 = Real.sqrt (r / D₀) * (L / 2) := by rw [← hinv]; ring
  rw [harg1, harg2, div_eq_mul_inv _ (Real.sqrt (D₀ / r)), hinv]; ring

/-- Unsmuggled Final Value Theorem limit for the region-1 resetting-phase density:
$\lim_{s \to 0^+} s \hat{P}_R^{[1]}(x, s) = P_R^{[1]}(x)$ (`main.tex:778`). -/
theorem tendsto_s_mul_laplacePR1 {h a L D₀ r : ℝ} (x : ℝ)
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres1 : h / a ≠ Real.sqrt (D₀ * r)) (hres2 : h / (L - a) ≠ Real.sqrt (D₀ * r)) :
    let p_D := normDiffProb (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
    Tendsto
      (fun s ↦ s * laplacePR1 h a L D₀ s r (laplaceJDiff h a L D₀ s r)
        (laplaceCoeffs h a L D₀ s r) x) (𝓝[>] 0)
      (𝓝 (dimfulResetDensity1 p_D L a h D₀ r x)) := by
  intro p_D
  have h1 := tendsto_s_mul_laplaceJDiff hh ha0 haL hD hr hres1 hres2
  have h2 := (tendsto_laplaceUnitPR_pointwise hh ha0 haL hD hr hres1 hres2).1 x
  have h_eq : (fun s ↦ s * laplacePR1 h a L D₀ s r (laplaceJDiff h a L D₀ s r)
        (laplaceCoeffs h a L D₀ s r) x) =
      fun s ↦ (s * (1 + laplaceJDiff h a L D₀ s r)) *
        laplacePR1 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x := by
    ext s; rw [laplaceCoeffs_def, laplacePR1_smul]; ring
  rw [h_eq]
  convert h1.mul h2 using 2
  have h0 := (laplaceUnitPR_zero_eq_dimful hh ha0 haL hD hr hres1 hres2).1 x
  have hscale : dimfulResetDensity1 p_D L a h D₀ r x =
      p_D * dimfulResetDensity1 1 L a h D₀ r x := by
    rw [dimfulResetDensity1_def, dimfulResetDensity1_def, ← mul_div_assoc,
      ← resetDensity1_mul_left, mul_one]
  dsimp only [p_D] at hscale ⊢
  rw [hscale, ← h0]
  ring

/-- Unsmuggled Final Value Theorem limit for the region-2 resetting-phase density:
$\lim_{s \to 0^+} s \hat{P}_R^{[2]}(x, s) = P_R^{[2]}(x)$ (`main.tex:779`). -/
theorem tendsto_s_mul_laplacePR2 {h a L D₀ r : ℝ} (x : ℝ)
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres1 : h / a ≠ Real.sqrt (D₀ * r)) (hres2 : h / (L - a) ≠ Real.sqrt (D₀ * r)) :
    let p_D := normDiffProb (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
    Tendsto
      (fun s ↦ s * laplacePR2 h a L D₀ s r (laplaceJDiff h a L D₀ s r)
        (laplaceCoeffs h a L D₀ s r) x) (𝓝[>] 0)
      (𝓝 (dimfulResetDensity2 p_D L a h D₀ r x)) := by
  intro p_D
  have h1 := tendsto_s_mul_laplaceJDiff hh ha0 haL hD hr hres1 hres2
  have h2 := (tendsto_laplaceUnitPR_pointwise hh ha0 haL hD hr hres1 hres2).2 x
  have h_eq : (fun s ↦ s * laplacePR2 h a L D₀ s r (laplaceJDiff h a L D₀ s r)
        (laplaceCoeffs h a L D₀ s r) x) =
      fun s ↦ (s * (1 + laplaceJDiff h a L D₀ s r)) *
        laplacePR2 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x := by
    ext s; rw [laplaceCoeffs_def, laplacePR2_smul]; ring
  rw [h_eq]
  convert h1.mul h2 using 2
  have h0 := (laplaceUnitPR_zero_eq_dimful hh ha0 haL hD hr hres1 hres2).2 x
  have hscale : dimfulResetDensity2 p_D L a h D₀ r x =
      p_D * dimfulResetDensity2 1 L a h D₀ r x := by
    rw [dimfulResetDensity2_def, dimfulResetDensity2_def, ← mul_div_assoc,
      ← resetDensity2_mul_left, mul_one]
  dsimp only [p_D] at hscale ⊢
  rw [hscale, ← h0]
  ring

/-- Piecewise Final Value Theorem limit for the resetting-phase probability density:
$\lim_{s \to 0^+} s \hat{P}_R(x, s) = P_R(x)$ (`main.tex:776–780`). -/
theorem tendsto_s_mul_laplacePR {h a L D₀ r : ℝ} (x : ℝ)
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r)
    (hres1 : h / a ≠ Real.sqrt (D₀ * r)) (hres2 : h / (L - a) ≠ Real.sqrt (D₀ * r)) :
    let p_D := normDiffProb (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
    Tendsto
      (fun s ↦ s * (if x < a then
        laplacePR1 h a L D₀ s r (laplaceJDiff h a L D₀ s r) (laplaceCoeffs h a L D₀ s r) x
      else
        laplacePR2 h a L D₀ s r (laplaceJDiff h a L D₀ s r) (laplaceCoeffs h a L D₀ s r) x))
      (𝓝[>] 0)
      (𝓝 (dimfulResetDensity p_D L a h D₀ r x)) := by
  intro p_D
  rw [dimfulResetDensity_apply (ha0.trans haL) hD hr]
  split_ifs
  · exact tendsto_s_mul_laplacePR1 x hh ha0 haL hD hr hres1 hres2
  · exact tendsto_s_mul_laplacePR2 x hh ha0 haL hD hr hres1 hres2

end

end Papers.arxiv_2405_10698
