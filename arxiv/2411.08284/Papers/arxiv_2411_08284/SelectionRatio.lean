module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Feng Sun, Yun-Bin Zhao, Jin-Chuan
   Zhou, Zheng-Hai Huang, "Dynamic thresholding algorithm with memory for linear inverse
   problems", arXiv:2411.08284, https://arxiv.org/abs/2411.08284, DOI:
   https://doi.org/10.1088/1361-6420/ad9d73. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08284.GeneralizedMean

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Benchmark Generalized Mean Families, Taylor Bounds, and DTAM Selection Ratios

Explicit constructions and Lemma 2.5 regularity verifications for the benchmark generalized mean
families (log-sum-exp, shifted power, and $\Delta_{1,1}$/$\Delta_{1,2}$), second-order Taylor and
first-order convexity bounds on $[0, 1]^k$, and the DTAM selection-ratio lower bound $g(\gamma)$
from Zhong-Feng Sun, Yun-Bin Zhao, Jin-Chuan Zhou, and Zheng-Hai Huang, *Dynamic Thresholding
Algorithm with Memory for Linear Inverse Problems* (`arXiv:2411.08284`).

## Main declarations

* **Example 2.6 (`Convex`)**: `genMean_exp_eq`, `genMean_exp_regularity`,
  `genMean_shiftedPower_eq`, `genMean_shiftedPower_regularity`, `delta11`, `delta11_def`,
  `delta12`, `delta12_def`, `genMean_delta11_delta12_eq`, `genMean_delta11_delta12_regularity`.
* **Selection-ratio and Taylor bounds (`Convex`)**: `minCoordDerivZero`,
  `minCoordDerivZero_def`, `maxCubeHessianEigenval`, `maxCubeHessianEigenval_def`,
  `dtamSelectionRatio`, `dtamSelectionRatio_def`, `minCoordDerivZero_pos`,
  `minCoordDerivZero_le_norm_coordGrad`, `maxCubeHessianEigenval_nonneg`,
  `dtamSelectionRatio_pos`, `dtamSelectionRatio_le_one`, `dtamSelectionRatio_lt_one_iff`,
  `dtamSelectionRatio_lt_one`, `centeredGenMean_le_taylor`, `minCoordDerivZero_mul_norm_le_sum`,
  `minCoordDerivZero_mul_sum_le_centeredGenMean`, `dtamSelectionRatio_le_norm_of_ge`.

## Source correspondence & errata

Anchored to `SZZH_IOP_2024aXr.tex`.
* `\label{lem-rp_Omg_qk}` claims $g(\gamma) < 1$ unconditionally, failing at
  $k = 1, \gamma = 1, \Psi = \phi_1 = \exp, \theta_1 = 1$ ($g(1) = 1$); we prove $g(\gamma) \le 1$
  and characterize $g(\gamma) < 1$ via `dtamSelectionRatio_lt_one_iff`.
-/

public section

namespace Papers.arxiv_2411_08284

open Filter Set
open scoped Topology ContDiff _root_.Matrix

namespace Convex

/-! ### 3. Benchmark Generalized Mean Families -/
/-- Closed-form evaluation of the log-sum-exp generalized mean
($\Psi = \phi_i = \exp(\cdot/\sigma)$). -/
theorem genMean_exp_eq {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k,
    0 < θ i) (z : EuclideanSpace ℝ (Fin k)) : genMean Set.univ θ (fun t ↦ Real.exp (t / σ)) (fun _
    t ↦ Real.exp (t / σ)) z = σ * Real.log (∑ i : Fin k, θ i * Real.exp (z i / σ)) := by
  have hS_pos : 0 < ∑ i : Fin k, θ i * Real.exp (z i / σ) :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hθ i) (Real.exp_pos _)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  refine genMean_eq_of_apply_eq
    (fun _ _ _ _ hab ↦ Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hab hσ)) (Set.mem_univ _) ?_
  rw [mul_div_cancel_left₀ _ hσ.ne', Real.exp_log hS_pos]
/-- Full Lemma 2.5 regularity verification for the log-sum-exp generalized mean family. -/
theorem genMean_exp_regularity {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) {θ : Fin k → ℝ} (hθ : ∀ i
    : Fin k, 0 < θ i) : unitCube k ⊆ boxDomain Set.univ k ∧ ConvexOn ℝ (boxDomain Set.univ k)
    (genMean Set.univ θ (fun t ↦ Real.exp (t / σ)) (fun _ t ↦ Real.exp (t / σ))) ∧ (∀ z₁ ∈
    boxDomain Set.univ k, ∀ z₂ ∈ boxDomain Set.univ k, (∀ i : Fin k, z₁ i ≤ z₂ i) → z₁ ≠ z₂ →
    genMean Set.univ θ (fun t ↦ Real.exp (t / σ)) (fun _ t ↦ Real.exp (t / σ)) z₁ < genMean
    Set.univ θ (fun t ↦ Real.exp (t / σ)) (fun _ t ↦ Real.exp (t / σ)) z₂) ∧ ContDiffOn ℝ 2
    (genMean Set.univ θ (fun t ↦ Real.exp (t / σ)) (fun _ t ↦ Real.exp (t / σ))) (boxDomain
    Set.univ k) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (t / σ)
  have hg_mono : StrictMonoOn g Set.univ := fun _ _ _ _ hab ↦
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hab hσ)
  have hg_cd : ContDiffOn ℝ 2 g Set.univ := ((contDiff_id.div_const σ).exp).contDiffOn
  have hlin : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x / σ) (1 / σ) t :=
    fun t ↦ by simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (σ⁻¹)
  have hg_d1 : ∀ t : ℝ, deriv g t = (1 / σ) * Real.exp (t / σ) :=
    fun t ↦ by rw [show g = fun x : ℝ ↦ Real.exp (x / σ) from rfl, (hlin t).exp.deriv]; ring
  have hg_d2 : ∀ t : ℝ, deriv (deriv g) t = (1 / σ ^ 2) * Real.exp (t / σ) := fun t ↦ by
    rw [show deriv g = fun x ↦ (1 / σ) * Real.exp (x / σ) from funext hg_d1,
      ((hlin t).exp.const_mul (1 / σ)).deriv]; ring
  have hg_sconv := strictConvexOn_of_deriv2_pos' convex_univ hg_cd.continuousOn
    fun t _ ↦ by change 0 < deriv (deriv g) t; rw [hg_d2 t]; positivity
  have hcurv : ∀ t : ℝ, (deriv g t) ^ 2 = 1 * g t * deriv (deriv g) t :=
    fun t ↦ by rw [hg_d1 t, hg_d2 t]; dsimp only [g]; field_simp [hσ.ne']
  have hτ : ∃ τ : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧
      (∀ i : Fin k, ∀ t ∈ (Set.univ : Set ℝ), (deriv g t) ^ 2 ≤ τVec i * g t * deriv (deriv g) t) ∧
      (∀ t ∈ (Set.univ : Set ℝ), τ * g t * deriv (deriv g) t ≤ (deriv g t) ^ 2) :=
    ⟨1, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ ↦ le_rfl,
      fun _ t _ ↦ (hcurv t).le, fun t _ ↦ (hcurv t).ge⟩
  have hrange : ∀ z ∈ boxDomain Set.univ k, (∑ i : Fin k, θ i * g (z i)) ∈ g '' Set.univ :=
    fun z _ ↦ ⟨σ * Real.log (∑ i : Fin k, θ i * g (z i)), Set.mem_univ _, by
      dsimp only [g]; rw [mul_div_cancel_left₀ _ hσ.ne', Real.exp_log
        (Finset.sum_pos (fun i _ ↦ mul_pos (hθ i) (Real.exp_pos _)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩)]⟩
  exact genMean_convex_strictMono_contDiff hk isOpen_univ convex_univ (Set.subset_univ _) hθ
    hg_mono hg_cd hg_sconv.convexOn (fun _ ↦ hg_mono) (fun _ ↦ hg_cd) (fun _ ↦ hg_sconv) hτ hrange
/-- Closed-form evaluation of the shifted power mean ($\Psi(t) = \phi_i(t) = (t + \sigma)^l$,
$l > 1$) on $(-\sigma, +\infty)^k$. -/
theorem genMean_shiftedPower_eq {k : ℕ} (hk : 1 ≤ k) {σ l : ℝ} (_hσ : 0 < σ) (hl : 1 < l) {θ : Fin
    k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i) {z : EuclideanSpace ℝ (Fin k)} (hz : z ∈ boxDomain (Set.Ioi
    (-σ)) k) : genMean (Set.Ioi (-σ)) θ (fun t ↦ (t + σ) ^ l) (fun _ t ↦ (t + σ) ^ l) z = (∑ i :
    Fin k, θ i * (z i + σ) ^ l) ^ (1 / l) - σ := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hS_pos : 0 < ∑ i : Fin k, θ i * (z i + σ) ^ l :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hθ i)
      (Real.rpow_pos_of_pos (by linarith [Set.mem_Ioi.mp ((mem_boxDomain_iff.mp hz) i)]) l))
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  refine genMean_eq_of_apply_eq
    (fun _ ha _ _ hab ↦ Real.rpow_lt_rpow (by linarith [Set.mem_Ioi.mp ha]) (by linarith) hl0)
    (show -σ < _ - σ by linarith [Real.rpow_pos_of_pos hS_pos (1 / l)]) ?_
  rw [sub_add_cancel, ← Real.rpow_mul hS_pos.le, one_div_mul_cancel hl0.ne', Real.rpow_one]
private lemma rpow_shifted_contDiffOn {σ p : ℝ} : ContDiffOn ℝ 2 (fun t : ℝ ↦ (t + σ) ^ p)
    (Set.Ioi (-σ)) := fun t ht ↦ by
  have hne : t + σ ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
  exact ((Real.contDiffAt_rpow_const_of_ne hne).comp t
    (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt
private lemma rpow_shifted_deriv {σ p t : ℝ} (ht : t ∈ Set.Ioi (-σ)) : deriv (fun x : ℝ ↦ (x + σ)
    ^ p) t = p * (t + σ) ^ (p - 1) := by
  have hne : t + σ ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
  have hlin : HasDerivAt (fun x : ℝ ↦ x + σ) 1 t := by simpa using (hasDerivAt_id t).add_const σ
  simpa [Function.comp_def] using (HasDerivAt.comp t
    (Real.hasStrictDerivAt_rpow_const_of_ne hne p).hasDerivAt hlin).deriv
private lemma rpow_shifted_deriv2 {σ p t : ℝ} (ht : t ∈ Set.Ioi (-σ)) : deriv (deriv (fun x : ℝ ↦
    (x + σ) ^ p)) t = p * (p - 1) * (t + σ) ^ (p - 2) := by
  have hev : (fun x : ℝ ↦ p * (x + σ) ^ (p - 1)) =ᶠ[𝓝 t] deriv (fun x : ℝ ↦ (x + σ) ^ p) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx; exact (rpow_shifted_deriv hx).symm
  have hne : t + σ ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
  have hlin : HasDerivAt (fun x : ℝ ↦ x + σ) 1 t := by simpa using (hasDerivAt_id t).add_const σ
  have hrp : HasDerivAt (fun x : ℝ ↦ p * (x + σ) ^ (p - 1))
      (p * ((p - 1) * (t + σ) ^ (p - 1 - 1) * 1)) t := by
    change HasDerivAt (fun x ↦ p * ((fun y : ℝ ↦ y ^ (p - 1)) ∘ (fun x : ℝ ↦ x + σ)) x) _ t
    exact (HasDerivAt.comp t (Real.hasStrictDerivAt_rpow_const_of_ne hne (p - 1)).hasDerivAt
      hlin).const_mul p
  rw [← hev.deriv_eq, hrp.deriv, show p - 1 - 1 = p - 2 by ring]; ring
private lemma rpow_psi_props {σ : ℝ} (hσ : 0 < σ) (l : ℝ) (hl : 1 < l) :
    let Λ := Set.Ioi (-σ); let Ψ : ℝ → ℝ := fun t ↦ (t + σ) ^ l
    Set.Icc (0 : ℝ) 1 ⊆ Λ ∧ StrictMonoOn Ψ Λ ∧ ContDiffOn ℝ 2 Ψ Λ ∧ StrictConvexOn ℝ Λ Ψ ∧
      (∀ t ∈ Λ, (deriv Ψ t) ^ 2 = (l / (l - 1)) * Ψ t * deriv (deriv Ψ) t) := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  refine ⟨fun t ht ↦ by change -σ < t; linarith [ht.1],
    fun _ ha _ _ hab ↦ Real.rpow_lt_rpow (by linarith [Set.mem_Ioi.mp ha]) (by linarith) hl0,
    rpow_shifted_contDiffOn,
    strictConvexOn_of_deriv2_pos' (convex_Ioi (-σ)) rpow_shifted_contDiffOn.continuousOn
      fun t ht ↦ by
        change 0 < deriv (deriv fun x ↦ (x + σ) ^ l) t; rw [rpow_shifted_deriv2 ht]
        exact mul_pos (mul_pos hl0 (sub_pos.mpr hl))
          (Real.rpow_pos_of_pos (by linarith [Set.mem_Ioi.mp ht]) _),
    fun t ht ↦ by
      have hts : 0 < t + σ := by linarith [Set.mem_Ioi.mp ht]
      rw [rpow_shifted_deriv ht, rpow_shifted_deriv2 ht]
      have hlsub : l - 1 ≠ 0 := (sub_pos.mpr hl).ne'
      calc (l * (t + σ) ^ (l - 1)) ^ 2 = l ^ 2 * ((t + σ) ^ (l - 1) * (t + σ) ^ (l - 1)) := by ring
        _ = l ^ 2 * ((t + σ) ^ l * (t + σ) ^ (l - 2)) := by
              rw [← Real.rpow_add hts, show l - 1 + (l - 1) = l + (l - 2) by ring,
                Real.rpow_add hts]
        _ = (l / (l - 1)) * (t + σ) ^ l * (l * (l - 1) * (t + σ) ^ (l - 2)) := by
              field_simp [hlsub]⟩
/-- Full Lemma 2.5 regularity verification for the shifted power generalized mean family. -/
theorem genMean_shiftedPower_regularity {k : ℕ} (hk : 1 ≤ k) {σ l : ℝ} (hσ : 0 < σ) (hl : 1 < l)
    {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i) : unitCube k ⊆ boxDomain (Set.Ioi (-σ)) k ∧
    ConvexOn ℝ (boxDomain (Set.Ioi (-σ)) k) (genMean (Set.Ioi (-σ)) θ (fun t ↦ (t + σ) ^ l) (fun _
    t ↦ (t + σ) ^ l)) ∧ (∀ z₁ ∈ boxDomain (Set.Ioi (-σ)) k, ∀ z₂ ∈ boxDomain (Set.Ioi (-σ)) k, (∀
    i : Fin k, z₁ i ≤ z₂ i) → z₁ ≠ z₂ → genMean (Set.Ioi (-σ)) θ (fun t ↦ (t + σ) ^ l) (fun _ t ↦
    (t + σ) ^ l) z₁ < genMean (Set.Ioi (-σ)) θ (fun t ↦ (t + σ) ^ l) (fun _ t ↦ (t + σ) ^ l) z₂) ∧
    ContDiffOn ℝ 2 (genMean (Set.Ioi (-σ)) θ (fun t ↦ (t + σ) ^ l) (fun _ t ↦ (t + σ) ^ l))
    (boxDomain (Set.Ioi (-σ)) k) := by
  let Λ := Set.Ioi (-σ); let g : ℝ → ℝ := fun t ↦ (t + σ) ^ l; have hl0 := zero_lt_one.trans hl
  rcases rpow_psi_props hσ l hl with ⟨hIcc, hg_mono, hg_cd, hg_sconv, hcurv⟩
  have hτ : ∃ τ : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧
      (∀ i : Fin k, ∀ t ∈ Λ, (deriv g t) ^ 2 ≤ τVec i * g t * deriv (deriv g) t) ∧
      (∀ t ∈ Λ, τ * g t * deriv (deriv g) t ≤ (deriv g t) ^ 2) :=
    ⟨l / (l - 1), fun _ ↦ l / (l - 1), fun _ ↦ div_pos hl0 (sub_pos.mpr hl),
      fun _ ↦ le_rfl, fun _ t ht ↦ (hcurv t ht).le, fun t ht ↦ (hcurv t ht).ge⟩
  have hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * g (z i)) ∈ g '' Λ := fun z hz ↦ by
    have hS : 0 < ∑ i : Fin k, θ i * g (z i) := Finset.sum_pos (fun i _ ↦ mul_pos (hθ i)
      (Real.rpow_pos_of_pos (by linarith [Set.mem_Ioi.mp ((mem_boxDomain_iff.mp hz) i)]) l))
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    refine ⟨(∑ i : Fin k, θ i * g (z i)) ^ (1 / l) - σ, Set.mem_Ioi.mpr
      (by linarith [Real.rpow_pos_of_pos hS (1 / l)]), ?_⟩
    dsimp only [g]; rw [sub_add_cancel, ← Real.rpow_mul hS.le, one_div_mul_cancel hl0.ne',
      Real.rpow_one]
  exact genMean_convex_strictMono_contDiff hk isOpen_Ioi (convex_Ioi (-σ)) hIcc hθ
    hg_mono hg_cd hg_sconv.convexOn (fun _ ↦ hg_mono) (fun _ ↦ hg_cd) (fun _ ↦ hg_sconv) hτ hrange
/-- Auxiliary function $\Delta_{1,1}(\hat{t}) = \hat{t}^2 / 2 - \hat{t} + \ln(\hat{t} + 1)$. -/
noncomputable def delta11 (t : ℝ) : ℝ := t ^ 2 / 2 - t + Real.log (t + 1)
theorem delta11_def (t : ℝ) : delta11 t = t ^ 2 / 2 - t + Real.log (t + 1) := by rfl
/-- Auxiliary function
$\Delta_{1,2}(\hat{t}) = \frac{1}{2}[(\hat{t} + 1)^2 - (\hat{t} + 1)^{-1} - 3\hat{t}]$. -/
noncomputable def delta12 (t : ℝ) : ℝ := ((t + 1) ^ 2 - (t + 1)⁻¹ - 3 * t) / 2
theorem delta12_def (t : ℝ) : delta12 t = ((t + 1) ^ 2 - (t + 1)⁻¹ - 3 * t) / 2 := by rfl
private lemma delta11_contDiffOn : ContDiffOn ℝ 2 delta11 (Set.Ioi 0) := fun t ht ↦ by
  have hne : t + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
  exact ((((contDiffAt_id.pow 2).div_const 2).sub contDiffAt_id).add
    ((Real.contDiffAt_log.mpr hne).comp t (contDiffAt_id.add contDiffAt_const))).contDiffWithinAt
private lemma delta11_hasDerivAt {t : ℝ} (ht : t + 1 ≠ 0) :
    HasDerivAt delta11 (t ^ 2 / (t + 1)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - x) (t - 1) t := by
    simpa [Pi.sub_def, show ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 - 1 = t - 1 by norm_num] using
      ((hasDerivAt_pow 2 t).div_const 2).sub (hasDerivAt_id t)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (x + 1)) (1 / (t + 1)) t := by
    simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).log ht
  have hsum := h1.add h2
  rw [show t - 1 + 1 / (t + 1) = t ^ 2 / (t + 1) by field_simp [ht]; ring] at hsum; exact hsum
private lemma delta11_deriv {t : ℝ} (ht : 0 < t) : deriv delta11 t = t ^ 2 / (t + 1) :=
  (delta11_hasDerivAt (by linarith)).deriv
private lemma delta11_deriv2 {t : ℝ} (ht : 0 < t) :
    deriv (deriv delta11) t = t * (t + 2) / (t + 1) ^ 2 := by
  have hpos : t + 1 ≠ 0 := by linarith
  have hev : (fun x : ℝ ↦ x ^ 2 / (x + 1)) =ᶠ[𝓝 t] deriv delta11 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx; exact (delta11_deriv hx).symm
  have hdiv := (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t).div
    (by simpa using (hasDerivAt_id t).add_const (1 : ℝ) : HasDerivAt (fun x : ℝ ↦ x + 1) 1 t) hpos
  rw [← hev.deriv_eq, (by simpa [Pi.div_def] using hdiv :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / (x + 1)) _ t).deriv]; field_simp [hpos]; ring
private lemma delta11_pos {t : ℝ} (ht : 0 < t) : 0 < delta11 t := by
  have hcont : ContinuousOn delta11 (Set.Ici 0) := fun x hx ↦ by
    have hx1 : x + 1 ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    exact ((((continuousAt_id.pow 2).div_const 2).sub continuousAt_id).add
      ((continuousAt_id.add continuousAt_const).log hx1)).continuousWithinAt
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun x hx ↦ by
    have hp : 0 < x := by simpa [interior_Ici] using hx
    rw [delta11_deriv hp]; exact div_pos (sq_pos_of_pos hp) (by linarith)
  rw [← (by simp [delta11] : delta11 0 = 0)]; exact hmono Set.self_mem_Ici ht.le ht
private lemma delta11_curv {t : ℝ} (ht : 0 < t) : (deriv delta11 t) ^ 2 ≤ 2 * delta11 t * deriv
    (deriv delta11) t := by
  let g : ℝ → ℝ := fun x ↦ delta11 x - x ^ 3 / (2 * (x + 2))
  have hg_cont : ContinuousOn g (Set.Ici 0) := fun x hx ↦ by
    have hx1 : x + 1 ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have hx2 : 2 * (x + 2) ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    exact (((((continuousAt_id.pow 2).div_const 2).sub continuousAt_id).add
      ((continuousAt_id.add continuousAt_const).log hx1)).sub ((continuousAt_id.pow 3).div
      (continuousAt_const.mul (continuousAt_id.add continuousAt_const)) hx2)).continuousWithinAt
  have hg_mono : StrictMonoOn g (Set.Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont
    fun x hx ↦ by
      have hx_pos : 0 < x := by simpa [interior_Ici] using hx
      have hx1 : x + 1 ≠ 0 := by linarith
      have hx2 : x + 2 ≠ 0 := by linarith
      have hd2 := (by simpa using hasDerivAt_pow 3 x : HasDerivAt (fun y : ℝ ↦ y ^ 3)
        (3 * x ^ 2) x).div (by simpa using ((hasDerivAt_id x).add_const (2 : ℝ)).const_mul 2 :
        HasDerivAt (fun y : ℝ ↦ 2 * (y + 2)) 2 x) (by positivity)
      have hg_d : HasDerivAt g (x ^ 2 / (x + 1) - (3 * x ^ 2 * (2 * (x + 2)) - x ^ 3 * 2) /
          (2 * (x + 2)) ^ 2) x := by
        simpa [g, Pi.sub_def] using (delta11_hasDerivAt hx1).sub (by simpa [Pi.div_def] using hd2)
      rw [hg_d.deriv, show x ^ 2 / (x + 1) - (3 * x ^ 2 * (2 * (x + 2)) - x ^ 3 * 2) /
        (2 * (x + 2)) ^ 2 = x ^ 2 / ((x + 1) * (x + 2) ^ 2) by field_simp [hx1, hx2]; ring]
      positivity
  have hbound : t ^ 3 / (2 * (t + 2)) ≤ delta11 t := by
    have hp : 0 < g t := by
      rw [← (by simp [g, delta11] : g 0 = 0)]; exact hg_mono Set.self_mem_Ici ht.le ht
    dsimp only [g] at hp; linarith
  rw [delta11_deriv ht, delta11_deriv2 ht, show (t ^ 2 / (t + 1)) ^ 2 = 2 * (t ^ 3 / (2 * (t + 2)))
    * (t * (t + 2) / (t + 1) ^ 2) by field_simp [(by linarith : t + 1 ≠ 0), (by linarith :
      t + 2 ≠ 0)]]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound zero_le_two) (by positivity)
private lemma delta12_contDiffOn : ContDiffOn ℝ 2 delta12 (Set.Ioi 0) := fun t ht ↦ by
  have hadd : ContDiffAt ℝ 2 (fun x : ℝ ↦ x + 1) t := contDiffAt_id.add contDiffAt_const
  exact ((((hadd.pow 2).sub (hadd.inv (by linarith [Set.mem_Ioi.mp ht]))).sub
    (contDiffAt_const.mul contDiffAt_id)).div_const 2).contDiffWithinAt
private lemma delta12_eq_div {t : ℝ} (ht : 0 < t) : delta12 t = t ^ 3 / (2 * (t + 1)) := by
  have hpos : t + 1 ≠ 0 := by linarith
  dsimp only [delta12]; field_simp [hpos]; ring
private lemma delta12_deriv {t : ℝ} (ht : 0 < t) : deriv delta12 t = t ^ 2 * (2 * t + 3) / (2 * (t
    + 1) ^ 2) := by
  have hev : (fun x : ℝ ↦ x ^ 3 / (2 * (x + 1))) =ᶠ[𝓝 t] delta12 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx; exact (delta12_eq_div hx).symm
  have hpos : t + 1 ≠ 0 := by linarith
  have hdiv := (by simpa using hasDerivAt_pow 3 t :
      HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t).div
    (by simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).const_mul 2 :
      HasDerivAt (fun x : ℝ ↦ 2 * (x + 1)) 2 t) (by positivity)
  rw [← hev.deriv_eq, (by simpa [Pi.div_def] using hdiv :
    HasDerivAt (fun x : ℝ ↦ x ^ 3 / (2 * (x + 1))) _ t).deriv]; field_simp [hpos]; ring
private lemma delta12_deriv2 {t : ℝ} (ht : 0 < t) :
    deriv (deriv delta12) t = (t ^ 3 + 3 * t ^ 2 + 3 * t) / (t + 1) ^ 3 := by
  have hev : (fun x : ℝ ↦ x ^ 2 * (2 * x + 3) / (2 * (x + 1) ^ 2)) =ᶠ[𝓝 t] deriv delta12 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx; exact (delta12_deriv hx).symm
  have hpos : t + 1 ≠ 0 := by linarith
  have hnum := (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t).mul
    (by simpa using ((hasDerivAt_id t).const_mul 2).add_const 3 :
      HasDerivAt (fun x : ℝ ↦ 2 * x + 3) 2 t)
  have hden := (HasDerivAt.comp t (by simpa using hasDerivAt_pow 2 (t + 1))
    (by simpa using (hasDerivAt_id t).add_const (1 : ℝ)) :
    HasDerivAt ((fun y : ℝ ↦ y ^ 2) ∘ (fun x : ℝ ↦ x + 1)) (2 * (t + 1) ^ 1 * 1) t).const_mul 2
  rw [← hev.deriv_eq, (by simpa [Pi.div_def] using hnum.div hden (by dsimp; positivity) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 * (2 * x + 3) / (2 * (x + 1) ^ 2)) _ t).deriv]
  field_simp [hpos]; ring
private lemma delta12_curv {t : ℝ} (ht : 0 < t) : (deriv delta12 t) ^ 2 ≤ 2 * delta12 t * deriv
    (deriv delta12) t := by
  have hpos : t + 1 ≠ 0 := by linarith
  rw [delta12_eq_div ht, delta12_deriv ht, delta12_deriv2 ht, ← sub_nonneg,
    show 2 * (t ^ 3 / (2 * (t + 1))) * ((t ^ 3 + 3 * t ^ 2 + 3 * t) / (t + 1) ^ 3) -
      (t ^ 2 * (2 * t + 3) / (2 * (t + 1) ^ 2)) ^ 2 = 3 * t ^ 4 / (4 * (t + 1) ^ 4) by
    field_simp [hpos]; ring]
  positivity
private lemma delta_branch_props (b : Bool) (σ : ℝ) :
    let fn : ℝ → ℝ := fun t ↦ if b then delta11 (t + σ) else delta12 (t + σ)
    ContDiffOn ℝ 2 fn (Set.Ioi (-σ)) ∧ (∀ t ∈ Set.Ioi (-σ), 0 < fn t) ∧
      (∀ t ∈ Set.Ioi (-σ), 0 < deriv fn t) ∧ (∀ t ∈ Set.Ioi (-σ), 0 < deriv (deriv fn) t) ∧
      (∀ t ∈ Set.Ioi (-σ), (deriv fn t) ^ 2 ≤ 2 * fn t * deriv (deriv fn) t) := by
  have hsd : ∀ (g : ℝ → ℝ) (t : ℝ), deriv (fun x ↦ g (x + σ)) t = deriv g (t + σ) :=
    fun g t ↦ by simpa [add_comm] using deriv_comp_add_const g σ t
  have hsd2 : ∀ (g : ℝ → ℝ) (t : ℝ),
      deriv (deriv (fun x ↦ g (x + σ))) t = deriv (deriv g) (t + σ) := fun g t ↦ by
    rw [show deriv (fun x ↦ g (x + σ)) = fun x ↦ deriv g (x + σ) from funext (hsd g)]; exact hsd _ t
  cases b
  · refine ⟨fun t ht ↦ ((delta12_contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds
      (by change 0 < t + σ; linarith [Set.mem_Ioi.mp ht]))).comp t
      (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt,
      fun t ht ↦ by have h : 0 < t + σ := by linarith [Set.mem_Ioi.mp ht]
                    change 0 < delta12 (t + σ); rw [delta12_eq_div h]; positivity,
      fun t ht ↦ by have h : 0 < t + σ := by linarith [Set.mem_Ioi.mp ht]
                    change 0 < deriv (fun x ↦ delta12 (x + σ)) t
                    rw [hsd, delta12_deriv h]; positivity,
      fun t ht ↦ by have h : 0 < t + σ := by linarith [Set.mem_Ioi.mp ht]
                    change 0 < deriv (deriv (fun x ↦ delta12 (x + σ))) t
                    rw [hsd2, delta12_deriv2 h]; positivity,
      fun t ht ↦ by have h : 0 < t + σ := by linarith [Set.mem_Ioi.mp ht]
                    change (deriv (fun x ↦ delta12 (x + σ)) t) ^ 2 ≤
                      2 * delta12 (t + σ) * deriv (deriv (fun x ↦ delta12 (x + σ))) t
                    rw [hsd, hsd2]; exact delta12_curv h⟩
  · refine ⟨fun t ht ↦ ((delta11_contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds
      (by change 0 < t + σ; linarith [Set.mem_Ioi.mp ht]))).comp t
      (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt,
      fun t ht ↦ delta11_pos (by linarith [Set.mem_Ioi.mp ht]),
      fun t ht ↦ by have h : 0 < t + σ := by linarith [Set.mem_Ioi.mp ht]
                    change 0 < deriv (fun x ↦ delta11 (x + σ)) t
                    rw [hsd, delta11_deriv h]; positivity,
      fun t ht ↦ by have h : 0 < t + σ := by linarith [Set.mem_Ioi.mp ht]
                    change 0 < deriv (deriv (fun x ↦ delta11 (x + σ))) t
                    rw [hsd2, delta11_deriv2 h]; positivity,
      fun t ht ↦ by have h : 0 < t + σ := by linarith [Set.mem_Ioi.mp ht]
                    change (deriv (fun x ↦ delta11 (x + σ)) t) ^ 2 ≤
                      2 * delta11 (t + σ) * deriv (deriv (fun x ↦ delta11 (x + σ))) t
                    rw [hsd, hsd2]; exact delta11_curv h⟩
/-- Closed-form evaluation of the generalized mean for Example 2.6(iii). -/
theorem genMean_delta11_delta12_eq {k : ℕ} (hk : 1 ≤ k) {σ l : ℝ} (_hσ : 0 < σ) (hl : 1 < l)
    (choice : Fin k → Bool) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i) {z : EuclideanSpace ℝ (Fin
    k)} (hz : z ∈ boxDomain (Set.Ioi (-σ)) k) : genMean (Set.Ioi (-σ)) θ (fun t ↦ (t + σ) ^ l) (fun
    i t ↦ if choice i then delta11 (t + σ) else delta12 (t + σ)) z = (∑ i : Fin k, θ i * (if choice
    i then delta11 (z i + σ) else delta12 (z i + σ))) ^ (1 / l) - σ := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hS_pos : 0 < ∑ i : Fin k,
      θ i * (if choice i then delta11 (z i + σ) else delta12 (z i + σ)) :=
    Finset.sum_pos (fun i _ ↦
      mul_pos (hθ i) ((delta_branch_props (choice i) σ).2.1 (z i) ((mem_boxDomain_iff.mp hz) i)))
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  refine genMean_eq_of_apply_eq
    (fun _ ha _ _ hab ↦ Real.rpow_lt_rpow (by linarith [Set.mem_Ioi.mp ha]) (by linarith) hl0)
    (show -σ < _ - σ by linarith [Real.rpow_pos_of_pos hS_pos (1 / l)]) ?_
  rw [sub_add_cancel, ← Real.rpow_mul hS_pos.le, one_div_mul_cancel hl0.ne', Real.rpow_one]
/-- Full Lemma 2.5 regularity verification for the mixed $\Delta_{1,1}$ / $\Delta_{1,2}$ family. -/
theorem genMean_delta11_delta12_regularity {k : ℕ} (hk : 1 ≤ k) {σ l : ℝ} (hσ : 0 < σ) (hl1 : 1 <
    l) (_hl2 : l ≤ 2) (choice : Fin k → Bool) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i) :
    unitCube k ⊆ boxDomain (Set.Ioi (-σ)) k ∧ ConvexOn ℝ (boxDomain (Set.Ioi (-σ)) k) (genMean
    (Set.Ioi (-σ)) θ (fun t ↦ (t + σ) ^ l) (fun i t ↦ if choice i then delta11 (t + σ) else delta12
    (t + σ))) ∧ (∀ z₁ ∈ boxDomain (Set.Ioi (-σ)) k, ∀ z₂ ∈ boxDomain (Set.Ioi (-σ)) k, (∀ i : Fin
    k, z₁ i ≤ z₂ i) → z₁ ≠ z₂ → genMean (Set.Ioi (-σ)) θ (fun t ↦ (t + σ) ^ l) (fun i t ↦ if choice
    i then delta11 (t + σ) else delta12 (t + σ)) z₁ < genMean (Set.Ioi (-σ)) θ (fun t ↦ (t + σ) ^
    l) (fun i t ↦ if choice i then delta11 (t + σ) else delta12 (t + σ)) z₂) ∧ ContDiffOn ℝ 2
    (genMean (Set.Ioi (-σ)) θ (fun t ↦ (t + σ) ^ l) (fun i t ↦ if choice i then delta11 (t + σ) else
    delta12 (t + σ))) (boxDomain (Set.Ioi (-σ)) k) := by
  let Λ := Set.Ioi (-σ); let Ψ : ℝ → ℝ := fun t ↦ (t + σ) ^ l; have hl0 := zero_lt_one.trans hl1
  let φ : Fin k → ℝ → ℝ := fun i t ↦ if choice i then delta11 (t + σ) else delta12 (t + σ)
  rcases rpow_psi_props hσ l hl1 with ⟨hIcc, hΨ_mono, hΨ_cd, hΨ_sconv, hΨ_curv⟩
  have hφ_cd : ∀ i, ContDiffOn ℝ 2 (φ i) Λ := fun i ↦ (delta_branch_props (choice i) σ).1
  have hφ_sc : ∀ i, StrictConvexOn ℝ Λ (φ i) := fun i ↦ strictConvexOn_of_deriv2_pos'
    (convex_Ioi (-σ)) (hφ_cd i).continuousOn (delta_branch_props (choice i) σ).2.2.2.1
  have hφ_mo : ∀ i, StrictMonoOn (φ i) Λ := fun i ↦ strictMonoOn_of_deriv_pos
    (convex_Ioi (-σ)) (hφ_cd i).continuousOn fun t ht ↦
      (delta_branch_props (choice i) σ).2.2.1 t (interior_subset ht)
  have hτ : ∃ τ : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧
      (∀ i, ∀ t ∈ Λ, (deriv (φ i) t) ^ 2 ≤ τVec i * φ i t * deriv (deriv (φ i)) t) ∧
      (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤ (deriv Ψ t) ^ 2) :=
    ⟨l / (l - 1), fun _ ↦ 2, fun _ ↦ two_pos,
      fun _ ↦ (le_div_iff₀ (sub_pos.mpr hl1)).mpr (by linarith),
      fun i t ht ↦ (delta_branch_props (choice i) σ).2.2.2.2 t ht, fun t ht ↦ (hΨ_curv t ht).ge⟩
  have hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ := fun z hz ↦ by
    have hS : 0 < ∑ i : Fin k, θ i * φ i (z i) := Finset.sum_pos (fun i _ ↦
      mul_pos (hθ i) ((delta_branch_props (choice i) σ).2.1 (z i) ((mem_boxDomain_iff.mp hz) i)))
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    refine ⟨(∑ i : Fin k, θ i * φ i (z i)) ^ (1 / l) - σ, Set.mem_Ioi.mpr
      (by linarith [Real.rpow_pos_of_pos hS (1 / l)]), ?_⟩
    dsimp only [Ψ]; rw [sub_add_cancel, ← Real.rpow_mul hS.le, one_div_mul_cancel hl0.ne',
      Real.rpow_one]
  exact genMean_convex_strictMono_contDiff hk isOpen_Ioi (convex_Ioi (-σ)) hIcc hθ
    hΨ_mono hΨ_cd hΨ_sconv.convexOn hφ_mo hφ_cd hφ_sc hτ hrange

/-! ### 4. Spectral, Gradient, Hessian, and Dynamic Selection-Ratio Infrastructure -/
/-- Minimum partial derivative at the origin $c = \min_{1 \le i \le k} \partial_i f(0)$, defaulting
to $0$ when $k = 0$. -/
noncomputable def minCoordDerivZero {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ := by
  classical exact if h : Nonempty (Fin k) then
    Finset.univ.inf' (@Finset.univ_nonempty _ _ h) (fun i ↦ EuclideanSpace.coordGrad f 0 i) else 0
theorem minCoordDerivZero_def {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ) :
    minCoordDerivZero f = by
      classical exact if h : Nonempty (Fin k) then
        Finset.univ.inf' (@Finset.univ_nonempty _ _ h) (fun i ↦ EuclideanSpace.coordGrad f 0 i)
        else 0 := by rfl
/-- Largest Hessian eigenvalue over the closed unit hypercube,
$\lambda_* = \sup_{z \in [0, 1]^k} \lambda_{\max}(\nabla^2 f(z))$. -/
noncomputable def maxCubeHessianEigenval {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  sSup ((fun z ↦ Matrix.maxSymmEigenval (EuclideanSpace.coordHessian f z)) '' unitCube k)
theorem maxCubeHessianEigenval_def {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ) :
    maxCubeHessianEigenval f = sSup ((fun z ↦
      Matrix.maxSymmEigenval (EuclideanSpace.coordHessian f z))
    '' unitCube k) := by rfl
/-- Dynamic thresholding selection-ratio function
$g(\gamma) = \frac{2\gamma c}{\sqrt{\|\nabla f(0)\|_2^2 + 2\gamma c \lambda_*}
+ \|\nabla f(0)\|_2}$. -/
noncomputable def dtamSelectionRatio {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ : ℝ) : ℝ :=
  2 * γ * minCoordDerivZero f /
    (Real.sqrt (‖EuclideanSpace.coordGrad f 0‖ ^ 2 +
      2 * γ * minCoordDerivZero f * maxCubeHessianEigenval f) + ‖EuclideanSpace.coordGrad f 0‖)
theorem dtamSelectionRatio_def {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ) (γ : ℝ) :
    dtamSelectionRatio f γ = 2 * γ * minCoordDerivZero f / (Real.sqrt (‖EuclideanSpace.coordGrad f
    0‖ ^ 2 + 2 * γ * minCoordDerivZero f * maxCubeHessianEigenval f) + ‖EuclideanSpace.coordGrad f
    0‖) := by rfl
private lemma coordGrad_centeredGenMean_apply {k : ℕ} {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv :
    Convex ℝ Λ) {θ : Fin k → ℝ} {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2
    Ψ Λ) (hΨ_conv : ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ → ℝ} (hφ_diff : ∀ i : Fin k, ContDiffOn ℝ 2 (φ
    i) Λ) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) {z :
    EuclideanSpace ℝ (Fin k)} (hz : z ∈ boxDomain Λ k) (i : Fin k) : EuclideanSpace.coordGrad
    (centeredGenMean Λ θ Ψ φ) z i = θ i * deriv (φ i) (z i) / deriv Ψ (genMean Λ θ Ψ φ z) := by
  let g := genMean Λ θ Ψ φ; let f := centeredGenMean Λ θ Ψ φ
  let γ : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦ z + t • EuclideanSpace.single i 1
  have hγ : HasDerivAt γ (EuclideanSpace.single i 1) 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add z
    rw [one_smul] at h0; exact h0
  have hf_at := ((contDiffOn_centeredGenMean hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv hφ_diff
    hrange z hz).contDiffAt ((isOpen_boxDomain hΛ_open).mem_nhds hz)).differentiableAt two_ne_zero
  have hg_comp : HasDerivAt (fun t ↦ g (γ t)) (fderiv ℝ f z (EuclideanSpace.single i 1)) 0 := by
    have hγ0 : γ 0 = z := by simp [γ]
    simpa [f, centeredGenMean_def] using (by simpa [hγ0] using (by simpa [hγ0] using
      hf_at.hasFDerivAt : HasFDerivAt f _ (γ 0)).comp_hasDerivAt 0 hγ :
      HasDerivAt (f ∘ γ) _ 0).add_const (g 0)
  have hΨ_mem : g z ∈ Λ := genMean_mem (hrange z hz)
  have hΨg : HasDerivAt (fun t ↦ Ψ (g (γ t)))
      (deriv Ψ (g z) * fderiv ℝ f z (EuclideanSpace.single i 1)) 0 := by
    have hgz : g (γ 0) = g z := by simp [γ]
    have hΨ_at := (hΨ_diff.contDiffAt (hΛ_open.mem_nhds hΨ_mem)).differentiableAt two_ne_zero
    change HasDerivAt (Ψ ∘ fun t ↦ g (γ t)) _ 0
    simpa [hgz] using (by simpa [hgz] using hΨ_at.hasDerivAt : HasDerivAt Ψ _ (g (γ 0))).comp
      0 hg_comp
  have h_id : (fun t ↦ ∑ j : Fin k, θ j * φ j ((γ t) j)) =ᶠ[𝓝 0] fun t ↦ Ψ (g (γ t)) := by
    filter_upwards [(by continuity : Continuous γ).continuousAt.eventually
      ((isOpen_boxDomain hΛ_open).mem_nhds (by simpa [γ] using hz))] with t ht
    exact (apply_genMean_eq (hrange _ ht)).symm
  have hrhs : HasDerivAt (fun t ↦ ∑ j : Fin k, θ j * φ j ((γ t) j))
      (θ i * deriv (φ i) (z i)) 0 := by
    have hsum : HasDerivAt (fun t ↦ ∑ j : Fin k, θ j * φ j ((γ t) j))
        (∑ j : Fin k, θ j * deriv (φ j) (z j) * (EuclideanSpace.single i (1 : ℝ)) j) 0 :=
      HasDerivAt.fun_sum fun j _ ↦ by
        have hj : HasDerivAt (fun t : ℝ ↦ (γ t) j) ((EuclideanSpace.single i (1 : ℝ)) j) 0 := by
          rw [show (fun t : ℝ ↦ (γ t) j) = fun t ↦ z j + t * (EuclideanSpace.single i (1 : ℝ)) j
            from funext fun t ↦ by simp [γ]]
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
            ((EuclideanSpace.single i (1 : ℝ)) j)).const_add (z j)
        have hφ0 : HasDerivAt (φ j) (deriv (φ j) (z j)) ((γ 0) j) := by
          rw [(by simp [γ] : (γ 0) j = z j)]; exact ((hφ_diff j).contDiffAt
            (hΛ_open.mem_nhds
      ((mem_boxDomain_iff.mp hz) j))).differentiableAt two_ne_zero |>.hasDerivAt
        simpa [Function.comp_def, mul_assoc] using (hφ0.comp 0 hj).const_mul (θ j)
    convert hsum using 1; rw [Finset.sum_eq_single i] <;> simp +contextual
  have heq := (hΨg.congr_of_eventuallyEq h_id).unique hrhs
  rw [EuclideanSpace.coordGrad_apply]
  exact eq_div_of_mul_eq (deriv_psi_pos hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv hΨ_mem).ne'
    (by linarith)
/-- Strict positivity $c = \min_i \partial_i f(0) > 0$ for the centered generalized mean. -/
theorem minCoordDerivZero_pos {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv :
    Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i) {Ψ :
    ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv : ConvexOn ℝ Λ Ψ)
    {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀ i : Fin k,
    ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i)) (hrange : ∀ z ∈
    boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) : 0 < minCoordDerivZero (centeredGenMean
    Λ θ Ψ φ) := by
  classical
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h0_mem := unitCube_subset_boxDomain hΛ_Icc (zero_mem_unitCube k)
  rw [minCoordDerivZero, dite_eq_left_of_eq_true (eq_true hne), Finset.lt_inf'_iff]; intro i _
  rw [coordGrad_centeredGenMean_apply hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv hφ_diff hrange
    h0_mem i]
  exact div_pos (mul_pos (hθ i)
    (deriv_phi_pos hΛ_open hΛ_conv hφ_mono hφ_diff hφ_conv i ((mem_boxDomain_iff.mp h0_mem) i)))
    (deriv_psi_pos hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv (genMean_mem (hrange 0 h0_mem)))
/-- For any $1 \le k$, $c \le \|\nabla f(0)\|_2$. -/
theorem minCoordDerivZero_le_norm_coordGrad {k : ℕ} (hk : 1 ≤ k) (f : EuclideanSpace ℝ (Fin k) → ℝ)
    : minCoordDerivZero f ≤ ‖EuclideanSpace.coordGrad f 0‖ := by
  classical
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩; let i₀ : Fin k := ⟨0, hk⟩
  calc minCoordDerivZero f ≤ EuclideanSpace.coordGrad f 0 i₀ := by
        rw [minCoordDerivZero, dite_eq_left_of_eq_true (eq_true hne)]
        exact Finset.inf'_le _ (Finset.mem_univ i₀)
    _ ≤ |EuclideanSpace.coordGrad f 0 i₀| := le_abs_self _
    _ ≤ ‖EuclideanSpace.coordGrad f 0‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (EuclideanSpace.coordGrad f 0) i₀
private lemma contDiffOn_coordHessian {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ} {s : Set
    (EuclideanSpace ℝ (Fin k))} (hs_open : IsOpen s) (hf : ContDiffOn ℝ 2 f s) : ContinuousOn
    (EuclideanSpace.coordHessian f) s := fun z hz ↦ by
  have hf_at := (hf z hz).contDiffAt (hs_open.mem_nhds hz)
  have hfd := ((hf_at.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2)).fderiv_right
    (le_rfl : (0 + 1 : ℕ∞ω) ≤ 1)).continuousAt
  rw [continuousWithinAt_iff_continuousAt (hs_open.mem_nhds hz)]
  refine (continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
        (EuclideanSpace.single i 1)).continuous.continuousAt.comp hfd)).congr ?_
  filter_upwards [hf_at.eventually (by simp)] with w hw
  ext i j; exact (EuclideanSpace.coordHessian_eq_sndFDeriv hw i j).symm
private lemma maxCubeHessianEigenval_bddAbove {k : ℕ} {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_Icc :
    Set.Icc (0 : ℝ) 1 ⊆ Λ) {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf_cd : ContDiffOn ℝ 2 f (boxDomain
    Λ k)) : BddAbove ((fun z ↦
      Matrix.maxSymmEigenval (EuclideanSpace.coordHessian f z)) '' unitCube k) :=
  ((isCompact_unitCube k).image_of_continuousOn
    ((Matrix.continuousOn_maxSymmEigenval k).comp
      ((contDiffOn_coordHessian (isOpen_boxDomain hΛ_open) hf_cd).mono
        (unitCube_subset_boxDomain hΛ_Icc))
      fun z hz ↦ EuclideanSpace.isHermitian_coordHessian
        ((hf_cd z (unitCube_subset_boxDomain hΛ_Icc hz)).contDiffAt
          ((isOpen_boxDomain hΛ_open).mem_nhds (unitCube_subset_boxDomain hΛ_Icc hz))))).bddAbove
private lemma deriv_line_eq_fderiv {k : ℕ} {Λ : Set ℝ} (hΛ_open : IsOpen Λ) {f : EuclideanSpace ℝ
    (Fin k) → ℝ} (hf_cd : ContDiffOn ℝ 2 f (boxDomain Λ k)) (w : EuclideanSpace ℝ (Fin k)) {t₀ : ℝ}
    (ht₀ : t₀ • w ∈ boxDomain Λ k) : ∀ᶠ t in 𝓝 t₀, deriv (fun s ↦ f (s • w)) t = fderiv ℝ f (t •
    w) w := by
  have hI_open : IsOpen {t : ℝ | t • w ∈ boxDomain Λ k} :=
    (isOpen_boxDomain hΛ_open).preimage (continuous_id.smul continuous_const)
  filter_upwards [hI_open.mem_nhds ht₀] with t ht
  have hft := ((hf_cd (t • w) ht).contDiffAt
    ((isOpen_boxDomain hΛ_open).mem_nhds ht)).differentiableAt two_ne_zero
  exact (hft.hasFDerivAt.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const w)).deriv
private lemma deriv2_line_eq_hessian {k : ℕ} {Λ : Set ℝ} (hΛ_open : IsOpen Λ) {f : EuclideanSpace
    ℝ (Fin k) → ℝ} (hf_cd : ContDiffOn ℝ 2 f (boxDomain Λ k)) (w : EuclideanSpace ℝ (Fin k)) {t₀ :
    ℝ} (ht₀ : t₀ • w ∈ boxDomain Λ k) : deriv (deriv (fun s ↦ f (s • w))) t₀ = inner ℝ w
    ((EuclideanSpace.coordHessian f (t₀ • w)).toEuclideanLin w) := by
  have hf_at := (hf_cd (t₀ • w) ht₀).contDiffAt ((isOpen_boxDomain hΛ_open).mem_nhds ht₀)
  have hfd := (hf_at.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  let ev : (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (t • w) w)
      (fderiv ℝ (fderiv ℝ f) (t₀ • w) w w) t₀ :=
    ev.hasFDerivAt.comp_hasDerivAt t₀ (hfd.hasFDerivAt.comp_hasDerivAt t₀
      (by simpa using (hasDerivAt_id t₀).smul_const w : HasDerivAt (fun s : ℝ ↦ s • w) w t₀))
  rw [← (Filter.EventuallyEq.symm (deriv_line_eq_fderiv hΛ_open hf_cd w ht₀)).deriv_eq,
    hcomp.deriv, EuclideanSpace.inner_toEuclideanLin_coordHessian hf_at w w]
private lemma line_convexOn_of_centeredGenMean {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen
    Λ) (hΛ_conv : Convex ℝ Λ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i) {Ψ : ℝ → ℝ} (hΨ_mono :
    StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv : ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ →
    ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀ i : Fin k, ContDiffOn ℝ 2 (φ i)
    Λ) (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i)) (hτ : ∃ τ : ℝ, ∃ τVec : Fin k → ℝ, (∀ i,
    0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧ (∀ i, ∀ t ∈ Λ, (deriv (φ i) t) ^ 2 ≤ τVec i * φ i t * deriv
    (deriv (φ i)) t) ∧ (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤ (deriv Ψ t) ^ 2)) (hrange : ∀ z ∈
    boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) (w : EuclideanSpace ℝ (Fin k)) :
    let f := centeredGenMean Λ θ Ψ φ; let I : Set ℝ := {t : ℝ | t • w ∈ boxDomain Λ k}
    Convex ℝ I ∧ ConvexOn ℝ I (fun t : ℝ ↦ f (t • w)) ∧
      ContDiffOn ℝ 2 (fun t : ℝ ↦ f (t • w)) I := by
  have hf_conv := convexOn_centeredGenMean hk hΛ_open hΛ_conv hθ hΨ_mono hΨ_diff hΨ_conv hφ_mono
    hφ_diff hφ_conv hτ hrange
  have hf_cd := contDiffOn_centeredGenMean hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv hφ_diff hrange
  have hI : Convex ℝ {t : ℝ | t • w ∈ boxDomain Λ k} :=
    fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ mem_boxDomain_iff.mpr fun i ↦ by
      rw [show ((a • t₁ + b • t₂) • w) i = a * (t₁ • w) i + b * (t₂ • w) i by
        simp [smul_eq_mul]; ring]
      exact hΛ_conv ((mem_boxDomain_iff.mp ht₁) i) ((mem_boxDomain_iff.mp ht₂) i) ha hb hab
  refine ⟨hI, ⟨hI, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
    dsimp only; rw [show (a • t₁ + b • t₂) • w = a • (t₁ • w) + b • (t₂ • w) by
      simp [add_smul, mul_smul]]; exact hf_conv.2 ht₁ ht₂ ha hb hab⟩,
    hf_cd.comp (contDiff_id.smul_const w).contDiffOn (fun _ ht ↦ ht)⟩

/-- Nonnegativity $\lambda_* \ge 0$ of the maximal Hessian eigenvalue over the unit hypercube. -/
theorem maxCubeHessianEigenval_nonneg {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen Λ)
    (hΛ_conv : Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 <
    θ i) {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv :
    ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀
    i : Fin k, ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i)) (hτ : ∃ τ
    : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧ (∀ i, ∀ t ∈ Λ, (deriv (φ i)
    t) ^ 2 ≤ τVec i * φ i t * deriv (deriv (φ i)) t) ∧ (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤
    (deriv Ψ t) ^ 2)) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) : 0 ≤
    maxCubeHessianEigenval (centeredGenMean Λ θ Ψ φ) := by
  let f := centeredGenMean Λ θ Ψ φ
  have hf_cd := contDiffOn_centeredGenMean hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv hφ_diff hrange
  have h0_psd : ∀ v : EuclideanSpace ℝ (Fin k),
      0 ≤ inner ℝ v ((EuclideanSpace.coordHessian f 0).toEuclideanLin v) := fun v ↦ by
    have h0_mem : (0 : ℝ) • v ∈ boxDomain Λ k := by
      rw [zero_smul]; exact unitCube_subset_boxDomain hΛ_Icc (zero_mem_unitCube k)
    have hline := line_convexOn_of_centeredGenMean hk hΛ_open hΛ_conv hθ hΨ_mono hΨ_diff hΨ_conv
      hφ_mono hφ_diff hφ_conv hτ hrange v
    have hnn := deriv_deriv_nonneg_of_convexOn
      ((isOpen_boxDomain hΛ_open).preimage (by continuity)) hline.2.2 hline.2.1 h0_mem
    change 0 ≤ deriv (deriv (fun s : ℝ ↦ f (s • v))) 0 at hnn
    rw [deriv2_line_eq_hessian hΛ_open hf_cd v h0_mem, zero_smul] at hnn; exact hnn
  exact (Matrix.maxSymmEigenval_nonneg h0_psd).trans (le_csSup
    (maxCubeHessianEigenval_bddAbove hΛ_open hΛ_Icc hf_cd) ⟨0, zero_mem_unitCube k, rfl⟩)
private lemma dtamSelectionRatio_params {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen Λ)
    (hΛ_conv : Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 <
    θ i) {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv :
    ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀
    i : Fin k, ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i)) (hτ : ∃ τ
    : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧ (∀ i, ∀ t ∈ Λ, (deriv (φ i)
    t) ^ 2 ≤ τVec i * φ i t * deriv (deriv (φ i)) t) ∧ (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤
    (deriv Ψ t) ^ 2)) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ)
    {γ : ℝ} (hγ0 : 0 < γ) : let f := centeredGenMean Λ θ Ψ φ
    let r := Real.sqrt (‖EuclideanSpace.coordGrad f 0‖ ^ 2 +
      2 * γ * minCoordDerivZero f * maxCubeHessianEigenval f)
    0 < minCoordDerivZero f ∧ minCoordDerivZero f ≤ ‖EuclideanSpace.coordGrad f 0‖ ∧
      0 < ‖EuclideanSpace.coordGrad f 0‖ ∧ 0 ≤ maxCubeHessianEigenval f ∧
      ‖EuclideanSpace.coordGrad f 0‖ ≤ r ∧ 0 < r + ‖EuclideanSpace.coordGrad f 0‖ := by
  have hc := minCoordDerivZero_pos hk hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono hΨ_diff hΨ_conv hφ_mono
    hφ_diff hφ_conv hrange
  have hle := minCoordDerivZero_le_norm_coordGrad hk (centeredGenMean Λ θ Ψ φ)
  have hnorm := hc.trans_le hle; have hlam := maxCubeHessianEigenval_nonneg hk hΛ_open hΛ_conv
    hΛ_Icc hθ hΨ_mono hΨ_diff hΨ_conv hφ_mono hφ_diff hφ_conv hτ hrange
  have hr : ‖EuclideanSpace.coordGrad (centeredGenMean Λ θ Ψ φ) 0‖ ≤
      Real.sqrt (‖EuclideanSpace.coordGrad (centeredGenMean Λ θ Ψ φ) 0‖ ^ 2 +
        2 * γ * minCoordDerivZero (centeredGenMean Λ θ Ψ φ) *
          maxCubeHessianEigenval (centeredGenMean Λ θ Ψ φ)) := by
    conv_lhs => rw [← Real.sqrt_sq hnorm.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hγ0.le) hc.le) hlam))
  exact ⟨hc, hle, hnorm, hlam, hr, by linarith⟩
/-- Strict positivity $0 < g(\gamma)$ for $0 < \gamma$. -/
theorem dtamSelectionRatio_pos {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv :
    Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i) {Ψ :
    ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv : ConvexOn ℝ Λ Ψ)
    {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀ i : Fin k,
    ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i)) (hrange : ∀ z ∈
    boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) {γ : ℝ} (hγ : 0 < γ) : 0 <
    dtamSelectionRatio (centeredGenMean Λ θ Ψ φ) γ := by
  let f := centeredGenMean Λ θ Ψ φ
  have hc_pos := minCoordDerivZero_pos hk hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono hΨ_diff hΨ_conv
    hφ_mono hφ_diff hφ_conv hrange
  have hnorm_pos := hc_pos.trans_le (minCoordDerivZero_le_norm_coordGrad hk f)
  rw [dtamSelectionRatio_def]
  exact div_pos (by positivity) (by linarith [Real.sqrt_nonneg (‖EuclideanSpace.coordGrad f 0‖ ^ 2 +
    2 * γ * minCoordDerivZero f * maxCubeHessianEigenval f)])
/-- Non-strict upper bound $g(\gamma) \le 1$ for $0 < \gamma \le 1$. -/
theorem dtamSelectionRatio_le_one {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv :
    Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i) {Ψ :
    ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv : ConvexOn ℝ Λ Ψ)
    {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀ i : Fin k,
    ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i)) (hτ : ∃ τ : ℝ, ∃
    τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧ (∀ i, ∀ t ∈ Λ, (deriv (φ i) t) ^ 2 ≤
    τVec i * φ i t * deriv (deriv (φ i)) t) ∧ (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤ (deriv Ψ t)
    ^ 2)) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) {γ : ℝ} (hγ0 : 0
    < γ) (hγ1 : γ ≤ 1) : dtamSelectionRatio (centeredGenMean Λ θ Ψ φ) γ ≤ 1 := by
  let f := centeredGenMean Λ θ Ψ φ
  rcases dtamSelectionRatio_params hk hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono hΨ_diff hΨ_conv hφ_mono
    hφ_diff hφ_conv hτ hrange hγ0 with ⟨hc_pos, hc_le, hnorm_pos, hlam_nn, hrt_ge, hden_pos⟩
  rw [dtamSelectionRatio_def, div_le_one hden_pos]; nlinarith
/-- Exact characterization of strict inequality $g(\gamma) < 1$ for $0 < \gamma \le 1$:
it holds iff $\gamma < 1 \lor 0 < \lambda_* \lor c < \|\nabla f(0)\|_2$. -/
theorem dtamSelectionRatio_lt_one_iff {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen Λ)
    (hΛ_conv : Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 <
    θ i) {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv :
    ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀
    i : Fin k, ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i)) (hτ : ∃ τ
    : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧ (∀ i, ∀ t ∈ Λ, (deriv (φ i)
    t) ^ 2 ≤ τVec i * φ i t * deriv (deriv (φ i)) t) ∧ (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤
    (deriv Ψ t) ^ 2)) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) {γ :
    ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : dtamSelectionRatio (centeredGenMean Λ θ Ψ φ) γ < 1 ↔ γ < 1 ∨
    0 < maxCubeHessianEigenval (centeredGenMean Λ θ Ψ φ) ∨ minCoordDerivZero (centeredGenMean Λ θ
    Ψ φ) < ‖EuclideanSpace.coordGrad (centeredGenMean Λ θ Ψ φ) 0‖ := by
  let f := centeredGenMean Λ θ Ψ φ
  rcases dtamSelectionRatio_params hk hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono hΨ_diff hΨ_conv hφ_mono
    hφ_diff hφ_conv hτ hrange hγ0 with ⟨hc_pos, hc_le, hnorm_pos, hlam_nn, hrt_ge, hden_pos⟩
  let r := Real.sqrt (‖EuclideanSpace.coordGrad f 0‖ ^ 2 +
    2 * γ * minCoordDerivZero f * maxCubeHessianEigenval f)
  rw [dtamSelectionRatio_def, div_lt_one hden_pos]
  refine ⟨fun hlt ↦ ?_, fun hdisj ↦ ?_⟩
  · by_contra hnot; push Not at hnot; rcases hnot with ⟨hγ_ge, hlam_le, hnorm_le⟩
    have hr_eq : r = ‖EuclideanSpace.coordGrad f 0‖ := by
      dsimp only [r]
      rw [le_antisymm hlam_le hlam_nn, mul_zero, add_zero, Real.sqrt_sq hnorm_pos.le]
    nlinarith
  · rcases hdisj with hγ_lt | hlam_pos | hc_lt
    · nlinarith
    · have hr_gt : ‖EuclideanSpace.coordGrad f 0‖ < r := by
        rw [← Real.sqrt_sq hnorm_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _)
          (by linarith [mul_pos (mul_pos (by positivity : 0 < 2 * γ) hc_pos) hlam_pos])
      nlinarith
    · nlinarith
/-- Corollary: $g(\gamma) < 1$ whenever $2 \le k$, $\gamma < 1$, or $0 < \lambda_*$. -/
theorem dtamSelectionRatio_lt_one {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv :
    Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 < θ i) {Ψ :
    ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv : ConvexOn ℝ Λ Ψ)
    {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀ i : Fin k,
    ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i)) (hτ : ∃ τ : ℝ, ∃
    τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧ (∀ i, ∀ t ∈ Λ, (deriv (φ i) t) ^ 2 ≤
    τVec i * φ i t * deriv (deriv (φ i)) t) ∧ (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤ (deriv Ψ t)
    ^ 2)) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) {γ : ℝ} (hγ0 : 0
    < γ) (hγ1 : γ ≤ 1) (hcond : 2 ≤ k ∨ γ < 1 ∨ 0 < maxCubeHessianEigenval (centeredGenMean Λ θ Ψ
    φ)) : dtamSelectionRatio (centeredGenMean Λ θ Ψ φ) γ < 1 := by
  classical
  let f := centeredGenMean Λ θ Ψ φ
  rw [dtamSelectionRatio_lt_one_iff hk hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono hΨ_diff hΨ_conv hφ_mono
    hφ_diff hφ_conv hτ hrange hγ0 hγ1]
  rcases hcond with hk2 | hγ_lt | hlam_pos
  · right; right
    have h0_mem := unitCube_subset_boxDomain hΛ_Icc (zero_mem_unitCube k)
    have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hmin_eq : minCoordDerivZero f = Finset.univ.inf' (@Finset.univ_nonempty _ _ hne)
        (fun i ↦ EuclideanSpace.coordGrad f 0 i) :=
      by rw [minCoordDerivZero]; exact dite_eq_left_of_eq_true (eq_true hne)
    rcases Finset.exists_mem_eq_inf' (@Finset.univ_nonempty _ _ hne)
        (fun i ↦ EuclideanSpace.coordGrad f 0 i) with ⟨i₀, _, hi₀⟩
    rcases (if h0 : i₀ = ⟨0, hk⟩ then ⟨⟨1, hk2⟩, fun h ↦ absurd (congr_arg Fin.val (h ▸ h0))
      Nat.one_ne_zero⟩ else ⟨⟨0, hk⟩, Ne.symm h0⟩ : ∃ j₀ : Fin k, j₀ ≠ i₀) with ⟨j₀, hj₀⟩
    have hj_pos : 0 < EuclideanSpace.coordGrad f 0 j₀ := by
      rw [coordGrad_centeredGenMean_apply hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv hφ_diff hrange
        h0_mem j₀]
      exact div_pos (mul_pos (hθ j₀) (deriv_phi_pos hΛ_open hΛ_conv hφ_mono hφ_diff hφ_conv j₀
        ((mem_boxDomain_iff.mp h0_mem) j₀))) (deriv_psi_pos hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv
          (genMean_mem (hrange 0 h0_mem)))
    have hsq_lt : (minCoordDerivZero f) ^ 2 < ‖EuclideanSpace.coordGrad f 0‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, hmin_eq, hi₀]
      have hin := Finset.add_sum_erase Finset.univ
        (fun i ↦ (EuclideanSpace.coordGrad f 0 i) ^ 2) (Finset.mem_univ i₀)
      have hle_j : (EuclideanSpace.coordGrad f 0 j₀) ^ 2 ≤
          ∑ i ∈ Finset.univ.erase i₀, (EuclideanSpace.coordGrad f 0 i) ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩)
      linarith [sq_pos_of_pos hj_pos]
    exact (abs_lt_of_sq_lt_sq' hsq_lt (norm_nonneg _)).2
  · exact Or.inl hγ_lt
  · exact Or.inr (Or.inl hlam_pos)
/-- Second-order Taylor upper bound on the unit hypercube:
$f(w) \le \|\nabla f(0)\|_2 \|w\|_2 + \frac{\lambda_*}{2} \|w\|_2^2$ for all $w \in [0, 1]^k$. -/
theorem centeredGenMean_le_taylor {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen Λ) (hΛ_conv :
    Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ) {θ : Fin k → ℝ} (_hθ : ∀ i : Fin k, 0 < θ i) {Ψ :
    ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv : ConvexOn ℝ Λ Ψ)
    {φ : Fin k → ℝ → ℝ} (_hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀ i : Fin k,
    ContDiffOn ℝ 2 (φ i) Λ) (_hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i)) (hrange : ∀ z ∈
    boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) {w : EuclideanSpace ℝ (Fin k)} (hw : w ∈
    unitCube k) : centeredGenMean Λ θ Ψ φ w ≤ ‖EuclideanSpace.coordGrad (centeredGenMean Λ θ Ψ φ)
    0‖ * ‖w‖ + maxCubeHessianEigenval (centeredGenMean Λ θ Ψ φ) / 2 * ‖w‖ ^ 2 := by
  let f := centeredGenMean Λ θ Ψ φ; let g : ℝ → ℝ := fun t ↦ f (t • w)
  have hf_cd := contDiffOn_centeredGenMean hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv hφ_diff hrange
  have hseg_c : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • w ∈ unitCube k := fun t ht ↦ by
    rw [show t • w = (1 - t) • (0 : EuclideanSpace ℝ (Fin k)) + t • w by simp]
    exact (convex_unitCube k) (zero_mem_unitCube k) hw (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hseg_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • w ∈ boxDomain Λ k :=
    fun t ht ↦ unitCube_subset_boxDomain hΛ_Icc (hseg_c t ht)
  let I : Set ℝ := {t : ℝ | t • w ∈ boxDomain Λ k}
  have hI_o : IsOpen I := (isOpen_boxDomain hΛ_open).preimage (by continuity)
  have hg_cd : ContDiffOn ℝ 2 g I := hf_cd.comp (contDiff_id.smul_const w).contDiffOn fun _ h ↦ h
  have h0_I : (0 : ℝ) ∈ I := hseg_d 0 ⟨le_rfl, zero_le_one⟩
  rcases taylor_mean_remainder_lagrange_iteratedDeriv (zero_ne_one : (0 : ℝ) ≠ 1)
      (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hg_cd.mono hseg_d :
        ContDiffOn ℝ (1 + 1 : ℕ) g (Set.uIcc 0 1)) with ⟨ξ, hξ_u, hξ_eq⟩
  have hξ_c : ξ • w ∈ unitCube k := hseg_c ξ
    (Set.Ioo_subset_Icc_self (by simpa [Set.uIoo_of_lt (zero_lt_one : (0 : ℝ) < 1)] using hξ_u))
  have hξ_d : ξ • w ∈ boxDomain Λ k := unitCube_subset_boxDomain hΛ_Icc hξ_c
  have hdg_w : iteratedDerivWithin 1 g (Set.uIcc 0 1) 0 = deriv g 0 := by
    rw [iteratedDerivWithin_one]; exact ((hg_cd 0 h0_I).contDiffAt
      (hI_o.mem_nhds h0_I)).differentiableAt two_ne_zero |>.hasDerivAt.hasDerivWithinAt
      |>.derivWithin ((uniqueDiffOn_uIcc (zero_ne_one : (0 : ℝ) ≠ 1)) 0 (by simp))
  have htay : taylorWithinEval g 1 (Set.uIcc 0 1) 0 1 = g 0 + deriv g 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, one_mul, one_mul, iteratedDerivWithin_zero, hdg_w,
      sub_zero, pow_zero, pow_one, one_smul, one_smul]
  have hdg0 : deriv g 0 = inner ℝ (EuclideanSpace.coordGrad f 0) w := by
    rw [(deriv_line_eq_fderiv hΛ_open hf_cd w h0_I).self_of_nhds, zero_smul,
      EuclideanSpace.inner_coordGrad_eq_fderiv]
  have hd2_ξ : iteratedDeriv 2 g ξ =
      inner ℝ w ((EuclideanSpace.coordHessian f (ξ • w)).toEuclideanLin w) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact deriv2_line_eq_hessian hΛ_open hf_cd w hξ_d
  have hquad := (Matrix.inner_toEuclideanLin_le_maxSymmEigenval hk
    (EuclideanSpace.isHermitian_coordHessian ((hf_cd (ξ • w) hξ_d).contDiffAt
      ((isOpen_boxDomain hΛ_open).mem_nhds hξ_d))) w).trans (mul_le_mul_of_nonneg_right
    (le_csSup (maxCubeHessianEigenval_bddAbove hΛ_open hΛ_Icc hf_cd) ⟨ξ • w, hξ_c, rfl⟩)
    (sq_nonneg _))
  change inner ℝ w ((EuclideanSpace.coordHessian f (ξ • w)).toEuclideanLin w) ≤
    maxCubeHessianEigenval f * ‖w‖ ^ 2 at hquad
  have hinner := real_inner_le_norm (EuclideanSpace.coordGrad f 0) w
  rw [htay, (by simp [g, f] : g 0 = 0), zero_add, hdg0, hd2_ξ, (by simp [g] : g 1 = f w), sub_zero,
    one_pow, mul_one, (by norm_num : ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 2)] at hξ_eq
  change f w ≤ ‖EuclideanSpace.coordGrad f 0‖ * ‖w‖ + maxCubeHessianEigenval f / 2 * ‖w‖ ^ 2
  linarith
/-- Coordinate sum inequality $c \|w\|_2 \le c \sum_i w_i$ for nonnegative vectors $w$. -/
theorem minCoordDerivZero_mul_norm_le_sum {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen Λ)
    (hΛ_conv : Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 <
    θ i) {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv :
    ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀
    i : Fin k, ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i)) (hrange :
    ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) {w : EuclideanSpace ℝ (Fin k)} (hw
    : ∀ i : Fin k, 0 ≤ w i) : minCoordDerivZero (centeredGenMean Λ θ Ψ φ) * ‖w‖ ≤ minCoordDerivZero
    (centeredGenMean Λ θ Ψ φ) * ∑ i : Fin k, w i := by
  refine mul_le_mul_of_nonneg_left ?_ (minCoordDerivZero_pos hk hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono
    hΨ_diff hΨ_conv hφ_mono hφ_diff hφ_conv hrange).le
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ hw i)]
  refine Real.le_sqrt_of_sq_le ?_; rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin k, (w i) ^ 2 ≤ ∑ i : Fin k, (∑ j : Fin k, w j) * w i :=
        Finset.sum_le_sum fun i _ ↦ by
          nlinarith [hw i, Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i)]
    _ = (∑ i : Fin k, w i) ^ 2 := by rw [← Finset.mul_sum, sq]
/-- Convexity first-order lower bound $c \sum_i w_i \le f(w)$ for nonnegative $w \in \Lambda^k$. -/
theorem minCoordDerivZero_mul_sum_le_centeredGenMean {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open :
    IsOpen Λ) (hΛ_conv : Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ) {θ : Fin k → ℝ} (hθ : ∀ i :
    Fin k, 0 < θ i) {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ)
    (hΨ_conv : ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ)
    (hφ_diff : ∀ i : Fin k, ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ
    i)) (hτ : ∃ τ : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧ (∀ i, ∀ t ∈ Λ,
    (deriv (φ i) t) ^ 2 ≤ τVec i * φ i t * deriv (deriv (φ i)) t) ∧ (∀ t ∈ Λ, τ * Ψ t * deriv
    (deriv Ψ) t ≤ (deriv Ψ t) ^ 2)) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈
    Ψ '' Λ) {w : EuclideanSpace ℝ (Fin k)} (hw_dom : w ∈ boxDomain Λ k) (hw_nn : ∀ i : Fin k, 0 ≤ w
    i) : minCoordDerivZero (centeredGenMean Λ θ Ψ φ) * (∑ i : Fin k, w i) ≤ centeredGenMean Λ θ Ψ
    φ w := by
  classical
  let f := centeredGenMean Λ θ Ψ φ; let g : ℝ → ℝ := fun t ↦ f (t • w)
  let I : Set ℝ := {t : ℝ | t • w ∈ boxDomain Λ k}
  have hf_cd := contDiffOn_centeredGenMean hΛ_open hΛ_conv hΨ_mono hΨ_diff hΨ_conv hφ_diff hrange
  have hline := line_convexOn_of_centeredGenMean hk hΛ_open hΛ_conv hθ hΨ_mono hΨ_diff hΨ_conv
    hφ_mono hφ_diff hφ_conv hτ hrange w
  have hg_diff : ∀ t ∈ I, DifferentiableAt ℝ g t := fun t ht ↦ by
    have hft := ((hf_cd (t • w) ht).contDiffAt
      ((isOpen_boxDomain hΛ_open).mem_nhds ht)).differentiableAt two_ne_zero
    exact (hft.hasFDerivAt.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const w) :
      HasDerivAt (f ∘ fun s : ℝ ↦ s • w) (fderiv ℝ f (t • w) w) t).differentiableAt
  have h0_I : (0 : ℝ) ∈ I := by
    change (0 : ℝ) • w ∈ boxDomain Λ k; rw [zero_smul]
    exact unitCube_subset_boxDomain hΛ_Icc (zero_mem_unitCube k)
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ I := by
    rw [← segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)]
    exact hline.1.segment_subset h0_I (by simpa [I] using hw_dom)
  rcases exists_deriv_eq_slope g zero_lt_one
      (fun t ht ↦ (hg_diff t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_diff t (hsub (Set.Ioo_subset_Icc_self ht))).differentiableWithinAt) with
    ⟨ξ, hξ, hξ_eq⟩
  have hdg0_le : deriv g 0 ≤ f w := by
    have h1 := (hline.2.1.monotoneOn_deriv hg_diff) h0_I (hsub (Set.Ioo_subset_Icc_self hξ))
      hξ.1.le
    rw [hξ_eq, (by simp [g, f] : g 0 = 0), (by simp [g] : g 1 = f w), sub_zero, sub_zero,
      div_one] at h1; exact h1
  have hdg0_eq : deriv g 0 = ∑ i : Fin k, EuclideanSpace.coordGrad f 0 i * w i := by
    rw [(deriv_line_eq_fderiv hΛ_open hf_cd w h0_I).self_of_nhds, zero_smul,
      ← EuclideanSpace.inner_coordGrad_eq_fderiv]; simp [PiLp.inner_apply, mul_comm, f]
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hsum_ge : minCoordDerivZero f * ∑ i : Fin k, w i ≤
      ∑ i : Fin k, EuclideanSpace.coordGrad f 0 i * w i := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hw_nn i)
    rw [show minCoordDerivZero f = Finset.univ.inf' (@Finset.univ_nonempty _ _ hne)
      (fun j ↦ EuclideanSpace.coordGrad f 0 j) by
      rw [minCoordDerivZero]; exact dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  exact hsum_ge.trans (hdg0_eq ▸ hdg0_le)
/-- Core dynamic index-selection norm bound of Lemma 3.1: for $w, v \in [0, 1]^k$ with
$\|v\|_2 = 1$, $\gamma \in (0, 1]$, and $\gamma f(v) \le f(w)$, one has $g(\gamma) \le \|w\|_2$. -/
theorem dtamSelectionRatio_le_norm_of_ge {k : ℕ} (hk : 1 ≤ k) {Λ : Set ℝ} (hΛ_open : IsOpen Λ)
    (hΛ_conv : Convex ℝ Λ) (hΛ_Icc : Set.Icc (0 : ℝ) 1 ⊆ Λ) {θ : Fin k → ℝ} (hθ : ∀ i : Fin k, 0 <
    θ i) {Ψ : ℝ → ℝ} (hΨ_mono : StrictMonoOn Ψ Λ) (hΨ_diff : ContDiffOn ℝ 2 Ψ Λ) (hΨ_conv :
    ConvexOn ℝ Λ Ψ) {φ : Fin k → ℝ → ℝ} (hφ_mono : ∀ i : Fin k, StrictMonoOn (φ i) Λ) (hφ_diff : ∀
    i : Fin k, ContDiffOn ℝ 2 (φ i) Λ) (hφ_conv : ∀ i : Fin k, StrictConvexOn ℝ Λ (φ i)) (hτ : ∃ τ
    : ℝ, ∃ τVec : Fin k → ℝ, (∀ i, 0 < τVec i) ∧ (∀ i, τVec i ≤ τ) ∧ (∀ i, ∀ t ∈ Λ, (deriv (φ i)
    t) ^ 2 ≤ τVec i * φ i t * deriv (deriv (φ i)) t) ∧ (∀ t ∈ Λ, τ * Ψ t * deriv (deriv Ψ) t ≤
    (deriv Ψ t) ^ 2)) (hrange : ∀ z ∈ boxDomain Λ k, (∑ i : Fin k, θ i * φ i (z i)) ∈ Ψ '' Λ) {w v
    : EuclideanSpace ℝ (Fin k)} (hw : w ∈ unitCube k) (hv : v ∈ unitCube k) (hv_norm : ‖v‖ = 1) {γ
    : ℝ} (hγ0 : 0 < γ) (hge : γ * centeredGenMean Λ θ Ψ φ v ≤ centeredGenMean Λ θ Ψ φ w) :
    dtamSelectionRatio (centeredGenMean Λ θ Ψ φ) γ ≤ ‖w‖ := by
  let f := centeredGenMean Λ θ Ψ φ; let c := minCoordDerivZero f
  let gNorm := ‖EuclideanSpace.coordGrad f 0‖; let lam := maxCubeHessianEigenval f
  rcases dtamSelectionRatio_params hk hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono hΨ_diff hΨ_conv hφ_mono
    hφ_diff hφ_conv hτ hrange hγ0 with ⟨hc_pos, _, hgNorm_pos, hlam_nn, _, hden_pos⟩
  have hfv_ge : c ≤ f v := by
    have h1 := minCoordDerivZero_mul_norm_le_sum hk hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono hΨ_diff
      hΨ_conv hφ_mono hφ_diff hφ_conv hrange (fun i ↦ ((mem_unitCube_iff.mp hv) i).1)
    rw [hv_norm, mul_one] at h1
    exact h1.trans (minCoordDerivZero_mul_sum_le_centeredGenMean hk hΛ_open hΛ_conv hΛ_Icc hθ
      hΨ_mono hΨ_diff hΨ_conv hφ_mono hφ_diff hφ_conv hτ hrange
      (unitCube_subset_boxDomain hΛ_Icc hv) (fun i ↦ ((mem_unitCube_iff.mp hv) i).1))
  have hfw_le := centeredGenMean_le_taylor hk hΛ_open hΛ_conv hΛ_Icc hθ hΨ_mono hΨ_diff hΨ_conv
    hφ_mono hφ_diff hφ_conv hrange hw
  have hquad : 0 ≤ lam / 2 * ‖w‖ ^ 2 + gNorm * ‖w‖ - γ * c := by
    have hgc : γ * c ≤ γ * f v := mul_le_mul_of_nonneg_left hfv_ge hγ0.le; linarith
  let r := Real.sqrt (gNorm ^ 2 + 2 * γ * c * lam)
  by_cases hlam0 : lam = 0
  · have hratio : dtamSelectionRatio f γ = γ * c / gNorm := by
      rw [dtamSelectionRatio_def]; change 2 * γ * c / (r + gNorm) = γ * c / gNorm
      rw [(by dsimp only [r]; rw [hlam0, mul_zero, add_zero, Real.sqrt_sq hgNorm_pos.le] :
        r = gNorm)]; field_simp [hgNorm_pos.ne']; ring
    rw [hratio, div_le_iff₀ hgNorm_pos]; rw [hlam0, zero_div, zero_mul, zero_add] at hquad; linarith
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
    have hr_sq : r ^ 2 = gNorm ^ 2 + 2 * γ * c * lam := Real.sq_sqrt (by positivity)
    have hroot : (r - gNorm) / lam = dtamSelectionRatio f γ := by
      rw [dtamSelectionRatio_def]; change (r - gNorm) / lam = 2 * γ * c / (r + gNorm)
      rw [div_eq_div_iff hlam_pos.ne' hden_pos.ne']; nlinarith [hr_sq]
    have h_abs := Real.sqrt_le_sqrt (by
      have hmul : 0 ≤ 2 * lam * (lam / 2 * ‖w‖ ^ 2 + gNorm * ‖w‖ - γ * c) :=
        mul_nonneg (by positivity) hquad
      linarith [show (lam * ‖w‖ + gNorm) ^ 2 - r ^ 2 =
        2 * lam * (lam / 2 * ‖w‖ ^ 2 + gNorm * ‖w‖ - γ * c) by rw [hr_sq]; ring] :
      r ^ 2 ≤ (lam * ‖w‖ + gNorm) ^ 2)
    rw [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (by positivity)] at h_abs
    rw [← hroot, div_le_iff₀ hlam_pos]; linarith

end Convex

end Papers.arxiv_2411_08284
