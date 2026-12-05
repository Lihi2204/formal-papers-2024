module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "Numerical solution of FDE-IVPs by using Fractional HBVMs: the fhbvm code",
   arXiv:2403.04916 (v1), https://arxiv.org/abs/2403.04916, DOI:
   https://doi.org/10.1007/s11075-024-01884-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04916.JacobiQuadrature
public import Papers.arxiv_2403_04916.PiecewiseVolterra

import Mathlib.Topology.Algebra.Polynomial

/-!
# Piecewise Quasi-Polynomial Approximations for Caputo FDE-IVPs

Formalizes Section 2.1 (lines 368–466) of L. Brugnano, G. Gurioli, and F. Iavernaro,
*Numerical solution of FDE-IVPs by using Fractional HBVMs: the `fhbvm` code*
(`arXiv:2403.04916v1`, `fhbvm_code1.tex`):

1. **Vector-valued shifted Fourier–Jacobi coefficients**:
   `vecFourierJacobiCoeff` and orthonormal modal recovery
   `vecFourierJacobiCoeff_sum_fhbvmJacobiPoly`.
2. **Local truncated Caputo problem**:
   `caputoDeriv_localFracIntegral_div`, `caputoDeriv_localQuasiPoly`, and `localQuasiPoly_zero`.
3. **Graded and uniform quasi-polynomial Volterra derivations and step updates**:
   `quasiPolyGradedHistory`, `quasiPolyUniformHistory`, `volterra_graded_quasiPoly_eq`,
   `quasiPoly_graded_integral_eq`, `volterra_uniform_quasiPoly_eq`, `quasiPoly_uniform_integral_eq`,
   `sum_localFracIntegral_one_smul`, `quasiPolyGraded_step_update`, and
   `quasiPolyUniform_step_update`.

## Main declarations

- `Papers.arxiv_2403_04916.vecFourierJacobiCoeff`,
  `Papers.arxiv_2403_04916.vecFourierJacobiCoeff_sum_fhbvmJacobiPoly`.
- `Papers.arxiv_2403_04916.caputoDeriv_localFracIntegral_div`,
  `Papers.arxiv_2403_04916.caputoDeriv_localQuasiPoly`,
  `Papers.arxiv_2403_04916.localQuasiPoly_zero`.
- `Papers.arxiv_2403_04916.quasiPolyGradedHistory`,
  `Papers.arxiv_2403_04916.quasiPolyUniformHistory`,
  `Papers.arxiv_2403_04916.volterra_graded_quasiPoly_eq`,
  `Papers.arxiv_2403_04916.volterra_uniform_quasiPoly_eq`,
  `Papers.arxiv_2403_04916.quasiPolyGraded_step_update`,
  `Papers.arxiv_2403_04916.quasiPolyUniform_step_update`.

## Source correspondence

* `fhbvm_code1.tex`:
  Section 2.1 (`\label{sigma}`–`\label{ynew}`), lines 368–466.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_04916

open Filter MeasureTheory Set
open scoped Interval Topology Pointwise

/-! ### 1. Quasi-Polynomial Approximation (Section 2.1) -/

section QuasiPolynomial

section VecFourierCoeffs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vector-valued continuous shifted Fourier–Jacobi coefficient
$\gamma_j(g) = \int_0^1 \omega(\tau) P_j(\tau) g(\tau)\,\mathrm{d}\tau$. -/
noncomputable def vecFourierJacobiCoeff (α : ℝ) (j : ℕ) (g : ℝ → E) : E :=
  ∫ τ in (0 : ℝ)..1, (fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ) • g τ

theorem vecFourierJacobiCoeff_def (α : ℝ) (j : ℕ) (g : ℝ → E) :
    vecFourierJacobiCoeff α j g =
      ∫ τ in (0 : ℝ)..1, (fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ) • g τ := rfl

@[simp, grind =] theorem vecFourierJacobiCoeff_zero (α : ℝ) (j : ℕ) :
    vecFourierJacobiCoeff α j (0 : ℝ → E) = 0 := by simp [vecFourierJacobiCoeff_def]

@[simp, grind =] theorem vecFourierJacobiCoeff_neg (α : ℝ) (j : ℕ) (g : ℝ → E) :
    vecFourierJacobiCoeff α j (-g) = -vecFourierJacobiCoeff α j g := by
  simp [vecFourierJacobiCoeff_def, intervalIntegral.integral_neg]

@[simp, grind =] theorem vecFourierJacobiCoeff_smul (α c : ℝ) (j : ℕ) (g : ℝ → E) :
    vecFourierJacobiCoeff α j (c • g) = c • vecFourierJacobiCoeff α j g := by
  rw [vecFourierJacobiCoeff_def, vecFourierJacobiCoeff_def, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun τ _ ↦ smul_comm _ c (g τ)

private lemma intervalIntegrable_smul_const {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume a b) (v : E) :
    IntervalIntegrable (fun τ ↦ φ τ • v) volume a b := ⟨hφ.1.smul_const v, hφ.2.smul_const v⟩

private lemma intervalIntegrable_finset_sum {ι F : Type*} [NormedAddCommGroup F]
    (S : Finset ι) {a b : ℝ} {f : ι → ℝ → F} (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ S, f i x) volume a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegrable_fhbvmWeight_poly_smul {α : ℝ} (hα : 0 < α) (j : ℕ) {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 1)) :
    IntervalIntegrable (fun τ ↦ (fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ) • g τ)
      volume 0 1 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hscalar := (intervalIntegrable_fhbvmWeight_mul hα
    (fhbvmJacobiPoly α j).continuous.continuousOn).abs.const_mul M
  have hmeas : AEStronglyMeasurable (fun τ ↦ (fhbvmWeight α τ *
        (fhbvmJacobiPoly α j).eval τ) • g τ) (volume.restrict (Ι (0 : ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hw : ContinuousOn (fhbvmWeight α) (Ioo 0 1) := by
      rw [show fhbvmWeight α = fun x ↦ α * (1 - x) ^ (α - 1) from funext (fhbvmWeight_def α)]
      exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun x hx ↦ Or.inl (sub_pos.mpr hx.2).ne')
    exact (hw.mul (fhbvmJacobiPoly α j).continuous.continuousOn).smul (hg.mono Ioo_subset_Icc_self)
  refine hscalar.mono_fun' hmeas ?_; filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
  rw [uIoc_of_le zero_le_one] at hτ; rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM τ ⟨hτ.1.le, hτ.2⟩) (abs_nonneg _)

@[simp] theorem vecFourierJacobiCoeff_add_of_intervalIntegrable {α : ℝ} {j : ℕ} {f g : ℝ → E}
    (hf : IntervalIntegrable (fun τ ↦ (fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ) • f τ)
      volume 0 1)
    (hg : IntervalIntegrable (fun τ ↦ (fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ) • g τ)
      volume 0 1) :
    vecFourierJacobiCoeff α j (f + g) =
      vecFourierJacobiCoeff α j f + vecFourierJacobiCoeff α j g := by
  simp only [vecFourierJacobiCoeff_def, Pi.add_apply, smul_add]
  exact intervalIntegral.integral_add hf hg

/-- Additivity of `vecFourierJacobiCoeff` on functions continuous on $[0, 1]$ for $\alpha > 0$. -/
theorem vecFourierJacobiCoeff_add {α : ℝ} (hα : 0 < α) (j : ℕ) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    vecFourierJacobiCoeff α j (f + g) = vecFourierJacobiCoeff α j f + vecFourierJacobiCoeff α j g :=
  vecFourierJacobiCoeff_add_of_intervalIntegrable
    (intervalIntegrable_fhbvmWeight_poly_smul hα j hf)
    (intervalIntegrable_fhbvmWeight_poly_smul hα j hg)

@[simp, grind =] theorem vecFourierJacobiCoeff_real_eq (α : ℝ) (j : ℕ) (g : ℝ → ℝ) :
    vecFourierJacobiCoeff α j g = fourierJacobiCoeff α j g := by
  simp [vecFourierJacobiCoeff_def, fourierJacobiCoeff_def, smul_eq_mul]

/-- Orthonormal recovery: for $\alpha > 0$, `vecFourierJacobiCoeff` evaluated on a finite
shifted-Jacobi polynomial combination $\tau \mapsto \sum_{m=0}^{s-1} P_m(\tau) \gamma_m$ recovers
$\gamma_j$. -/
theorem vecFourierJacobiCoeff_sum_fhbvmJacobiPoly [CompleteSpace E] {α : ℝ} (hα : 0 < α) {s : ℕ}
    (γ : Fin s → E) (j : Fin s) :
    vecFourierJacobiCoeff α j (fun τ ↦ ∑ m : Fin s, (fhbvmJacobiPoly α m).eval τ • γ m) = γ j := by
  rw [vecFourierJacobiCoeff_def]
  have hfun : (fun τ : ℝ ↦ (fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ) •
        ∑ m : Fin s, (fhbvmJacobiPoly α m).eval τ • γ m) = fun τ : ℝ ↦ ∑ m : Fin s,
        (fhbvmWeight α τ * (fhbvmJacobiPoly α j).eval τ * (fhbvmJacobiPoly α m).eval τ) • γ m := by
    ext τ; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul, mul_assoc]
  rw [hfun, intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_eq_single j]
    · rw [intervalIntegral.integral_smul_const, integral_fhbvmWeight_mul_fhbvmJacobiPoly hα j j]
      simp
    · intro m _ hmj
      rw [intervalIntegral.integral_smul_const, integral_fhbvmWeight_mul_fhbvmJacobiPoly hα j m]
      simp [Fin.val_ne_of_ne hmj.symm]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  · intro m _
    have hw := intervalIntegrable_fhbvmWeight_mul hα
      ((fhbvmJacobiPoly α j).continuous.mul (fhbvmJacobiPoly α m).continuous).continuousOn
    exact intervalIntegrable_smul_const (by simpa [mul_assoc] using hw) (γ m)

end VecFourierCoeffs

section LocalCaputoProblem

private lemma localFracIntegral_eq_sum_rpow {α : ℝ} (hα : 0 < α) (j : ℕ) {u : ℝ} (hu : 0 < u) :
    localFracIntegral α j u =
      ∑ r ∈ Finset.range (j + 1), (fhbvmJacobiPoly α j).coeff r *
        (Real.Gamma ((r : ℝ) + 1) / Real.Gamma (α + (r : ℝ) + 1)) * u ^ (α + (r : ℝ)) := by
  let P := fhbvmJacobiPoly α j
  have hint (r : ℕ) : IntervalIntegrable (fun τ : ℝ ↦ (u - τ) ^ (α - 1) * τ ^ r) volume 0 u := by
    have h0 : IntervalIntegrable (fun v : ℝ ↦ v ^ (α - 1)) volume 0 u :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact (by simpa [sub_self, sub_zero] using (h0.comp_sub_left u).symm :
      IntervalIntegrable (fun τ : ℝ ↦ (u - τ) ^ (α - 1)) volume 0 u).mul_continuousOn
      (continuous_pow r).continuousOn
  rw [localFracIntegral_eq_intervalIntegral hu.le]
  have hexp : (fun τ : ℝ ↦ (u - τ) ^ (α - 1) * P.eval τ) =
      fun τ : ℝ ↦ ∑ r ∈ Finset.range (j + 1), P.coeff r * ((u - τ) ^ (α - 1) * τ ^ r) := by
    ext τ
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_fhbvmJacobiPoly hα j).le),
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, intervalIntegral.integral_finsetSum (fun r _ ↦ (hint r).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [intervalIntegral.integral_const_mul]
  have hrl : (Real.Gamma α)⁻¹ * ∫ τ in (0 : ℝ)..u, (u - τ) ^ (α - 1) * τ ^ r =
      riemannLiouvilleIntegral α 0 (fun τ ↦ (τ - 0) ^ (r : ℝ)) u := by
    rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hu.le,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
      rw [sub_zero, Real.rpow_natCast, smul_eq_mul]; ring
  rw [show (Real.Gamma α)⁻¹ * (P.coeff r * ∫ τ in (0 : ℝ)..u, (u - τ) ^ (α - 1) * τ ^ r) =
      P.coeff r * ((Real.Gamma α)⁻¹ * ∫ τ in (0 : ℝ)..u, (u - τ) ^ (α - 1) * τ ^ r) by ring,
    hrl, riemannLiouvilleIntegral_sub_rpow hα
      (by linarith [Nat.cast_nonneg (α := ℝ) r] : -1 < (r : ℝ)) hu, sub_zero]; ring

private lemma hasDerivAt_scaled_localFracIntegral {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (j : ℕ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t ↦ h ^ α * localFracIntegral α j (t / h))
      (∑ r ∈ Finset.range (j + 1), (fhbvmJacobiPoly α j).coeff r * (h ^ r)⁻¹ *
        (Real.Gamma ((r : ℝ) + 1) / Real.Gamma (α + (r : ℝ) + 1)) *
        ((α + (r : ℝ)) * s ^ (α + (r : ℝ) - 1))) s := by
  have hev : (fun t ↦ h ^ α * localFracIntegral α j (t / h)) =ᶠ[𝓝 s]
      fun t ↦ ∑ r ∈ Finset.range (j + 1), ((fhbvmJacobiPoly α j).coeff r * (h ^ r)⁻¹ *
        (Real.Gamma ((r : ℝ) + 1) / Real.Gamma (α + (r : ℝ) + 1))) * t ^ (α + (r : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [localFracIntegral_eq_sum_rpow hα j (div_pos ht hh), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpow : h ^ α * (t / h) ^ (α + (r : ℝ)) = (h ^ r)⁻¹ * t ^ (α + (r : ℝ)) := by
      rw [Real.div_rpow ht.le hh.le, Real.rpow_add hh, Real.rpow_natCast]
      field_simp [(Real.rpow_pos_of_pos hh α).ne', (pow_pos hh r).ne']
    calc h ^ α * ((fhbvmJacobiPoly α j).coeff r *
            (Real.Gamma ((r : ℝ) + 1) / Real.Gamma (α + (r : ℝ) + 1)) * (t / h) ^ (α + (r : ℝ)))
        = (fhbvmJacobiPoly α j).coeff r * (Real.Gamma ((r : ℝ) + 1) /
            Real.Gamma (α + (r : ℝ) + 1)) * (h ^ α * (t / h) ^ (α + (r : ℝ))) := by ring
      _ = _ := by rw [hpow]; ring
  refine (HasDerivAt.fun_sum fun r _ ↦ ?_).congr_of_eventuallyEq hev
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ (α + (r : ℝ)))
      ((α + (r : ℝ)) * s ^ (α + (r : ℝ) - 1)) s := by
    simpa using (hasDerivAt_id' s).rpow_const (p := α + (r : ℝ)) (Or.inl hs.ne')
  simpa [mul_assoc] using hd.const_mul ((fhbvmJacobiPoly α j).coeff r * (h ^ r)⁻¹ *
    (Real.Gamma ((r : ℝ) + 1) / Real.Gamma (α + (r : ℝ) + 1)))

private lemma intervalIntegrable_sub_rpow_mul_rpow {p q x : ℝ} (hp : -1 < p) (hq : -1 < q)
    (hx : 0 < x) : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ p * s ^ q) volume 0 x := by
  have hx2 : 0 < x / 2 := half_pos hx
  have h1 : IntervalIntegrable (fun s : ℝ ↦ s ^ q * (x - s) ^ p) volume 0 (x / 2) := by
    refine (intervalIntegral.intervalIntegrable_rpow' hq).mul_continuousOn ?_
    rw [uIcc_of_le hx2.le]; exact (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (by dsimp; linarith [hs.2])
  have h2_shift : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ p) volume (x / 2) x := by
    simpa [sub_self] using
      ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := x - x / 2) hp).comp_sub_left
        x).symm
  have h2 : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ p * s ^ q) volume (x / 2) x := by
    refine h2_shift.mul_continuousOn ?_; rw [uIcc_of_le (by linarith : x / 2 ≤ x)]
    exact continuousOn_id.rpow_const fun s hs ↦ Or.inl (by dsimp; linarith [hs.1])
  exact (by simpa [mul_comm] using h1 : IntervalIntegrable _ volume 0 (x / 2)).trans h2

private lemma intervalIntegrable_deriv_scaled_localFracIntegral
    {α h x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hh : 0 < h) (hx : 0 < x) (j : ℕ) :
    IntervalIntegrable (fun s : ℝ ↦ ((x - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
      deriv (fun t ↦ h ^ α * localFracIntegral α j (t / h)) s) volume 0 x := by
  have hsum : IntervalIntegrable (fun s : ℝ ↦ ∑ r ∈ Finset.range (j + 1),
        (((fhbvmJacobiPoly α j).coeff r * (h ^ r)⁻¹ * (Real.Gamma ((r : ℝ) + 1) /
          Real.Gamma (α + (r : ℝ) + 1)) * (α + (r : ℝ))) / Real.Gamma (1 - α)) *
          ((x - s) ^ (1 - α - 1) * s ^ (α + (r : ℝ) - 1))) volume 0 x :=
    intervalIntegrable_finset_sum _ fun r _ ↦ (intervalIntegrable_sub_rpow_mul_rpow (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) r]) hx).const_mul _
  refine hsum.congr_ae ?_; rw [uIoc_of_le hx.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [(hasDerivAt_scaled_localFracIntegral hα0 hh j hs.1).deriv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Scalar Caputo inversion of `localFracIntegral`: for $0 < \alpha < 1$, $h > 0$, and $c > 0$,
the Caputo derivative of $t \mapsto h^\alpha I^\alpha P_j(t / h)$ at $c h$ equals $P_j(c)$. -/
theorem caputoDeriv_localFracIntegral_div {α h c : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hh : 0 < h) (hc : 0 < c) (j : ℕ) :
    caputoDeriv α 0 (fun t ↦ h ^ α * localFracIntegral α j (t / h)) (c * h) =
      (fhbvmJacobiPoly α j).eval c := by
  let x := c * h; have hx : 0 < x := mul_pos hc hh; rw [caputoDeriv_def]
  have hd_rpow : ∀ r : ℕ, ∀ s ∈ Ioo (0 : ℝ) x,
      deriv (fun t : ℝ ↦ (t - 0) ^ (α + (r : ℝ))) s = (α + (r : ℝ)) * s ^ (α + (r : ℝ) - 1) :=
    fun r s hs ↦ by simpa [sub_zero] using (((hasDerivAt_id' s).sub_const 0).rpow_const
      (p := α + (r : ℝ)) (Or.inl (by linarith [hs.1]))).deriv
  have hcongr : riemannLiouvilleIntegral (1 - α) 0 (deriv fun t ↦ h ^ α *
        localFracIntegral α j (t / h)) x = riemannLiouvilleIntegral (1 - α) 0 (fun s ↦
        ∑ r ∈ Finset.range (j + 1), ((fhbvmJacobiPoly α j).coeff r * (h ^ r)⁻¹ * (Real.Gamma
          ((r : ℝ) + 1) / Real.Gamma (α + (r : ℝ) + 1))) •
          deriv (fun t : ℝ ↦ (t - 0) ^ (α + (r : ℝ))) s) x := by
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    rw [(hasDerivAt_scaled_localFracIntegral hα0 hh j hs.1).deriv]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hd_rpow r s hs, smul_eq_mul, mul_assoc]
  rw [hcongr, riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hx.le]
  have hpull : (fun s : ℝ ↦ ((x - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • ∑ r ∈ Finset.range
        (j + 1), ((fhbvmJacobiPoly α j).coeff r * (h ^ r)⁻¹ * (Real.Gamma ((r : ℝ) + 1) /
          Real.Gamma (α + (r : ℝ) + 1))) • deriv (fun t : ℝ ↦ (t - 0) ^ (α + (r : ℝ))) s) =
      fun s : ℝ ↦ ∑ r ∈ Finset.range (j + 1), ((fhbvmJacobiPoly α j).coeff r * (h ^ r)⁻¹ *
        (Real.Gamma ((r : ℝ) + 1) / Real.Gamma (α + (r : ℝ) + 1))) * (((x - s) ^ (1 - α - 1) /
          Real.Gamma (1 - α)) * deriv (fun t : ℝ ↦ (t - 0) ^ (α + (r : ℝ))) s) := by
    ext s; rw [smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_eq_mul]; ring
  have hterm_int : ∀ r ∈ Finset.range (j + 1), IntervalIntegrable (fun s : ℝ ↦
      ((fhbvmJacobiPoly α j).coeff r * (h ^ r)⁻¹ * (Real.Gamma ((r : ℝ) + 1) /
        Real.Gamma (α + (r : ℝ) + 1))) * (((x - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
          deriv (fun t : ℝ ↦ (t - 0) ^ (α + (r : ℝ))) s)) volume 0 x := fun r _ ↦ by
    refine IntervalIntegrable.const_mul ?_ _
    have hbase := (intervalIntegrable_sub_rpow_mul_rpow (p := 1 - α - 1) (q := α + (r : ℝ) - 1)
      (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) r]) hx).const_mul
      ((α + (r : ℝ)) / Real.Gamma (1 - α))
    refine hbase.congr_ae ?_; rw [uIoc_of_le hx.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; rw [hd_rpow r s hs]; ring
  rw [hpull, intervalIntegral.integral_finsetSum hterm_int,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_fhbvmJacobiPoly hα0 j).le)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [intervalIntegral.integral_const_mul]
  have hcap_eq : ∫ s in (0 : ℝ)..x, ((x - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
        deriv (fun t : ℝ ↦ (t - 0) ^ (α + (r : ℝ))) s =
      caputoDeriv α 0 (fun t : ℝ ↦ (t - 0) ^ (α + (r : ℝ))) x := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hx.le,
      integral_Ioc_eq_integral_Ioo]; rfl
  rw [hcap_eq, caputoDeriv_sub_rpow hα1 (by linarith [Nat.cast_nonneg (α := ℝ) r]) hx, sub_zero,
    show α + (r : ℝ) + 1 - α = (r : ℝ) + 1 by ring, show α + (r : ℝ) - α = (r : ℝ) by ring,
    Real.rpow_natCast]; dsimp only [x]; rw [mul_pow]
  have hG1 : Real.Gamma ((r : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])).ne'
  have hG2 : Real.Gamma (α + (r : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])).ne'
  field_simp [hG1, hG2, (pow_pos hh r).ne']

/-- **Local truncated Caputo problem**: on a real Banach space $E$, for
$0 < \alpha < 1$, $h > 0$, $c \in (0, 1)$, $y_0 \in E$, and $\gamma : \mathrm{Fin}\,s \to E$,
the local quasi-polynomial Volterra curve
$t \mapsto y_0 + h^\alpha \sum_{j=0}^{s-1} I^\alpha P_j(t / h)\,\gamma_j$ has Caputo fractional
derivative $\sum_{j=0}^{s-1} P_j(c)\,\gamma_j$ at $t = c h$. -/
theorem caputoDeriv_localQuasiPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α h c : ℝ} {s : ℕ} (hα0 : 0 < α) (hα1 : α < 1) (hh : 0 < h)
    (hc : c ∈ Ioo (0 : ℝ) 1) (y₀ : E) (γ : Fin s → E) :
    caputoDeriv α 0
        (fun t ↦ y₀ + h ^ α • ∑ j : Fin s, localFracIntegral α j (t / h) • γ j) (c * h) =
      ∑ j : Fin s, (fhbvmJacobiPoly α j).eval c • γ j := by
  let g : Fin s → ℝ → ℝ := fun j t ↦ h ^ α * localFracIntegral α j (t / h)
  have hcurve : (fun t ↦ y₀ + h ^ α • ∑ j : Fin s, localFracIntegral α j (t / h) • γ j) =
      fun t ↦ y₀ + ∑ j : Fin s, g j t • γ j := by
    ext t; rw [Finset.smul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
  rw [hcurve, caputoDeriv_def]; have hx : 0 < c * h := mul_pos hc.1 hh
  have hcongr : riemannLiouvilleIntegral (1 - α) 0 (deriv fun t ↦ y₀ + ∑ j : Fin s, g j t • γ j)
        (c * h) = riemannLiouvilleIntegral (1 - α) 0 (fun u ↦ ∑ j : Fin s, deriv (g j) u • γ j)
        (c * h) := by
    refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
    have hd_sum : HasDerivAt (fun t ↦ ∑ j : Fin s, g j t • γ j)
        (∑ j : Fin s, deriv (g j) u • γ j) u := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hd_j := hasDerivAt_scaled_localFracIntegral hα0 hh j hu.1
      rw [hd_j.deriv]; exact hd_j.smul_const (γ j)
    have hd_tot := (hasDerivAt_const u y₀).add hd_sum; rw [zero_add] at hd_tot; exact hd_tot.deriv
  rw [hcongr, riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hx.le]
  have hpull : (fun u : ℝ ↦ ((c * h - u) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
        ∑ j : Fin s, deriv (g j) u • γ j) = fun u : ℝ ↦ ∑ j : Fin s,
        (((c * h - u) ^ (1 - α - 1) / Real.Gamma (1 - α)) * deriv (g j) u) • γ j := by
    ext u; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
  rw [hpull, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [intervalIntegral.integral_smul_const]
    have hsc : ∫ u in (0 : ℝ)..(c * h), ((c * h - u) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
        deriv (g j) u = caputoDeriv α 0 (g j) (c * h) := by
      rw [caputoDeriv_def, riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hx.le,
        integral_Ioc_eq_integral_Ioo]; rfl
    rw [hsc, caputoDeriv_localFracIntegral_div hα0 hα1 hh hc.1 j]
  · intro j _; exact intervalIntegrable_smul_const
      (intervalIntegrable_deriv_scaled_localFracIntegral hα0 hα1 hh hx j) (γ j)

/-- Initial condition at $t = 0$ for the local quasi-polynomial Volterra curve. -/
theorem localQuasiPoly_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α h : ℝ) {s : ℕ} (y₀ : E) (γ : Fin s → E) :
    (y₀ + h ^ α • ∑ j : Fin s, localFracIntegral α j ((0 : ℝ) / h) • γ j) = y₀ := by simp

end LocalCaputoProblem

section HistoryAndStepUpdate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Graded-mesh quasi-polynomial history term $\phi_{n-1}^{\alpha, s}(c; h_1, r, \sigma)$. -/
noncomputable def quasiPolyGradedHistory (α h₁ r : ℝ) {N s : ℕ} (y₀ : E)
    (γ : Fin N → Fin s → E) (n : Fin N) (c : ℝ) : E :=
  y₀ + ∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
    (h₁ ^ α * r ^ (α * (ν : ℝ))) • ∑ j : Fin s,
      historyFracIntegral α j ((r ^ (n.1 - ν.1) - 1) / (r - 1) + c * r ^ (n.1 - ν.1)) • γ ν j

theorem quasiPolyGradedHistory_def (α h₁ r : ℝ) {N s : ℕ} (y₀ : E)
    (γ : Fin N → Fin s → E) (n : Fin N) (c : ℝ) :
    quasiPolyGradedHistory α h₁ r y₀ γ n c =
      y₀ + ∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
        (h₁ ^ α * r ^ (α * (ν : ℝ))) • ∑ j : Fin s,
          historyFracIntegral α j
            ((r ^ (n.1 - ν.1) - 1) / (r - 1) + c * r ^ (n.1 - ν.1)) • γ ν j := rfl

@[simp, grind =] theorem quasiPolyGradedHistory_zero_step (α h₁ r : ℝ) {N s : ℕ} (hN : 0 < N)
    (y₀ : E) (γ : Fin N → Fin s → E) (c : ℝ) :
    quasiPolyGradedHistory α h₁ r y₀ γ ⟨0, hN⟩ c = y₀ := by
  have hempty : Finset.univ.filter (fun ν : Fin N ↦ ν < ⟨0, hN⟩) = ∅ := by
    ext ν; simp [Fin.lt_def]
  simp [quasiPolyGradedHistory_def, hempty]

/-- Uniform-mesh quasi-polynomial history term $\phi_{n-1}^{\alpha, s}(c; h_1, 1, \sigma)$. -/
noncomputable def quasiPolyUniformHistory (α h₁ : ℝ) {N s : ℕ} (y₀ : E)
    (γ : Fin N → Fin s → E) (n : Fin N) (c : ℝ) : E :=
  y₀ + ∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
    h₁ ^ α • ∑ j : Fin s, historyFracIntegral α j ((n.1 - ν.1 : ℝ) + c) • γ ν j

theorem quasiPolyUniformHistory_def (α h₁ : ℝ) {N s : ℕ} (y₀ : E)
    (γ : Fin N → Fin s → E) (n : Fin N) (c : ℝ) :
    quasiPolyUniformHistory α h₁ y₀ γ n c =
      y₀ + ∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
        h₁ ^ α • ∑ j : Fin s, historyFracIntegral α j ((n.1 - ν.1 : ℝ) + c) • γ ν j := rfl

@[simp, grind =] theorem quasiPolyUniformHistory_zero_step (α h₁ : ℝ) {N s : ℕ} (hN : 0 < N)
    (y₀ : E) (γ : Fin N → Fin s → E) (c : ℝ) :
    quasiPolyUniformHistory α h₁ y₀ γ ⟨0, hN⟩ c = y₀ := by
  have hempty : Finset.univ.filter (fun ν : Fin N ↦ ν < ⟨0, hN⟩) = ∅ := by
    ext ν; simp [Fin.lt_def]
  simp [quasiPolyUniformHistory_def, hempty]

private lemma history_integral_sum_fhbvmJacobiPoly [CompleteSpace E] {α x : ℝ} {s : ℕ}
    (hα : 0 < α) (hx : 1 ≤ x) (γ : Fin s → E) :
    (Real.Gamma α)⁻¹ • ∫ τ in (0 : ℝ)..1,
        (x - τ) ^ (α - 1) • ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ j =
      ∑ j : Fin s, historyFracIntegral α j x • γ j := by
  have hint_ker : IntervalIntegrable (fun τ : ℝ ↦ (x - τ) ^ (α - 1)) volume 0 1 := by
    rcases eq_or_lt_of_le hx with rfl | hx1
    · simpa [sub_self, sub_zero] using ((intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := 1) (by linarith)).comp_sub_left 1).symm
    · refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
      exact (continuousOn_const.sub continuousOn_id).rpow_const fun τ hτ ↦
        Or.inl (by dsimp; linarith [hτ.2])
  have hpull : (fun τ : ℝ ↦ (x - τ) ^ (α - 1) •
        ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ j) =
      fun τ : ℝ ↦ ∑ j : Fin s, ((x - τ) ^ (α - 1) * (fhbvmJacobiPoly α j).eval τ) • γ j := by
    ext τ; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
  rw [hpull, intervalIntegral.integral_finsetSum, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_smul_const, smul_smul, ← historyFracIntegral_def]
  · intro j _; exact intervalIntegrable_smul_const
      (hint_ker.mul_continuousOn (fhbvmJacobiPoly α j).continuous.continuousOn) (γ j)

private lemma local_integral_sum_fhbvmJacobiPoly [CompleteSpace E] {α c : ℝ} {s : ℕ}
    (hα : 0 < α) (hc : 0 ≤ c) (γ : Fin s → E) :
    (Real.Gamma α)⁻¹ • ∫ τ in (0 : ℝ)..c,
        (c - τ) ^ (α - 1) • ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ j =
      ∑ j : Fin s, localFracIntegral α j c • γ j := by
  have hint_ker : IntervalIntegrable (fun τ : ℝ ↦ (c - τ) ^ (α - 1)) volume 0 c := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 c :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    simpa [sub_self, sub_zero] using (h0.comp_sub_left c).symm
  have hpull : (fun τ : ℝ ↦ (c - τ) ^ (α - 1) •
        ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ j) =
      fun τ : ℝ ↦ ∑ j : Fin s, ((c - τ) ^ (α - 1) * (fhbvmJacobiPoly α j).eval τ) • γ j := by
    ext τ; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
  rw [hpull, intervalIntegral.integral_finsetSum, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_smul_const, smul_smul, ← localFracIntegral_eq_intervalIntegral hc]
  · intro j _; exact intervalIntegrable_smul_const
      (hint_ker.mul_continuousOn (fhbvmJacobiPoly α j).continuous.continuousOn) (γ j)

private lemma volterra_mesh_quasiPoly_decomp [CompleteSpace E] {α : ℝ} {N s : ℕ}
    (M : TimeMesh N) (n : Fin N) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (y₀ : E)
    (γ : Fin N → Fin s → E) {g : ℝ → E} (hα : 0 < α)
    (hg : ∀ ν : Fin N, ∀ τ ∈ Ioo (0 : ℝ) 1,
      M.piecewiseRestrict g ν (τ * M.step ν) = ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ ν j) :
    y₀ + riemannLiouvilleIntegral α 0 g (M.node n.castSucc + c * M.step n) =
      y₀ + (∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n), (M.step ν) ^ α • ∑ j : Fin s,
          historyFracIntegral α j ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n),
            M.step i / M.step ν) + c * (M.step n / M.step ν)) • γ ν j) +
        (M.step n) ^ α • ∑ j : Fin s, localFracIntegral α j c • γ n j := by
  let t := M.node n.castSucc + c * M.step n
  have ht_ge : 0 ≤ t := add_nonneg (M.node_nonneg n.castSucc) (mul_nonneg hc.1 (M.step_pos n).le)
  let F : ℝ → E := fun x ↦ (t - x) ^ (α - 1) • g x
  let G_step : Fin N → ℝ → E := fun ν x ↦
    ∑ j : Fin s, (fhbvmJacobiPoly α j).eval ((x - M.node ν.castSucc) / M.step ν) • γ ν j
  have hF_ae_step : ∀ (ν : Fin N) {b : ℝ}, M.node ν.castSucc ≤ b → b ≤ M.node ν.succ →
      (fun x ↦ (t - x) ^ (α - 1) • G_step ν x) =ᵐ[volume.restrict (Ι (M.node ν.castSucc) b)] F := by
    intro ν b h1 _; rw [uIoc_of_le h1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hsp := M.step_pos ν; have hsucc := M.node_succ_eq_add_step ν
    let τ := (x - M.node ν.castSucc) / M.step ν
    have hτ : τ ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hx.1) hsp, (div_lt_one hsp).mpr (by linarith [hx.2])⟩
    have hx_eq : M.node ν.castSucc + τ * M.step ν = x := by
      dsimp only [τ]; field_simp [hsp.ne']; ring
    have hg_x := hg ν τ hτ; rw [TimeMesh.piecewiseRestrict_apply, hx_eq] at hg_x
    dsimp only [F, G_step]; rw [hg_x]
  have hF_int_step : ∀ (ν : Fin N) {b : ℝ},
      M.node ν.castSucc ≤ b → b ≤ M.node ν.succ → b ≤ t →
      IntervalIntegrable F volume (M.node ν.castSucc) b := fun ν b h1 h2 hbt ↦ by
    have hker : IntervalIntegrable (fun x : ℝ ↦ (t - x) ^ (α - 1))
        volume (M.node ν.castSucc) b := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1))
          volume (t - b) (t - M.node ν.castSucc) := by
        rcases lt_or_eq_of_le hbt with hlt | rfl
        · refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by linarith)]
          exact continuousOn_id.rpow_const fun u hu ↦ Or.inl (by dsimp; linarith [hu.1])
        · rw [sub_self]; exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa using (h0.comp_sub_left t).symm
    have hpull : (fun x ↦ (t - x) ^ (α - 1) • G_step ν x) = fun x ↦ ∑ j : Fin s,
        ((t - x) ^ (α - 1) * (fhbvmJacobiPoly α j).eval
          ((x - M.node ν.castSucc) / M.step ν)) • γ ν j := by
      ext x; dsimp only [G_step]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    have hintG : IntervalIntegrable (fun x ↦ (t - x) ^ (α - 1) • G_step ν x)
        volume (M.node ν.castSucc) b := by
      rw [hpull]; exact intervalIntegrable_finset_sum _ fun j _ ↦ intervalIntegrable_smul_const
        (hker.mul_continuousOn ((fhbvmJacobiPoly α j).continuous.comp
          ((continuous_id.sub continuous_const).div_const (M.step ν))).continuousOn) (γ ν j)
    exact hintG.congr_ae (hF_ae_step ν h1 h2)
  have hrescale : ∀ (ν : Fin N) (u : ℝ) (hu0 : 0 ≤ u) (S : ℝ)
      (hS : u ≤ S) (hdiff : t - M.node ν.castSucc = M.step ν * S)
      (hle : M.node ν.castSucc + u * M.step ν ≤ M.node ν.succ),
      (Real.Gamma α)⁻¹ • ∫ x in M.node ν.castSucc..(M.node ν.castSucc + u * M.step ν), F x =
        (M.step ν) ^ α • ((Real.Gamma α)⁻¹ • ∫ τ in (0 : ℝ)..u,
          (S - τ) ^ (α - 1) • ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ ν j) := by
    intro ν u hu0 S hS hdiff hle; have hsp := M.step_pos ν; have hne := hsp.ne'
    have hcongr : ∫ x in M.node ν.castSucc..(M.node ν.castSucc + u * M.step ν), F x =
        ∫ x in M.node ν.castSucc..(M.node ν.castSucc + u * M.step ν),
          (t - x) ^ (α - 1) • G_step ν x :=
      (intervalIntegral.integral_congr_ae_restrict
        (hF_ae_step ν (le_add_of_nonneg_right (mul_nonneg hu0 hsp.le)) hle)).symm
    rw [hcongr]
    have hcomp := intervalIntegral.smul_integral_comp_mul_add
      (fun x : ℝ ↦ (t - x) ^ (α - 1) • G_step ν x) (M.step ν) (M.node ν.castSucc) (a := 0) (b := u)
    simp only [mul_zero, zero_add] at hcomp
    rw [show M.step ν * u + M.node ν.castSucc = M.node ν.castSucc + u * M.step ν by ring] at hcomp
    rw [← hcomp]
    have hpull : ∫ τ in (0 : ℝ)..u, (t - (M.step ν * τ + M.node ν.castSucc)) ^ (α - 1) •
          G_step ν (M.step ν * τ + M.node ν.castSucc) = (M.step ν) ^ (α - 1) • ∫ τ in (0 : ℝ)..u,
            (S - τ) ^ (α - 1) • ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ ν j := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_; rw [uIcc_of_le hu0] at hτ
      have hG_τ : G_step ν (M.step ν * τ + M.node ν.castSucc) =
          ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ ν j := by
        dsimp only [G_step]; rw [show (M.step ν * τ + M.node ν.castSucc - M.node ν.castSucc) /
          M.step ν = τ by field_simp [hne]; ring]
      rw [show t - (M.step ν * τ + M.node ν.castSucc) = M.step ν * (S - τ) by
          calc t - (M.step ν * τ + M.node ν.castSucc) = (t - M.node ν.castSucc) - M.step ν * τ := by
                ring
            _ = M.step ν * (S - τ) := by rw [hdiff]; ring,
        hG_τ, Real.mul_rpow hsp.le (sub_nonneg.mpr (hτ.2.trans hS)), smul_smul]
    rw [hpull, smul_smul, smul_smul, mul_assoc,
      ← Real.rpow_one_add' hsp.le (by linarith : 1 + (α - 1) ≠ 0), add_sub_cancel,
      mul_comm (Real.Gamma α)⁻¹, ← smul_smul]
  let a : ℕ → ℝ := fun k ↦ if hk : k < N + 1 then M.node ⟨k, hk⟩ else M.totalTime
  have ha_step : ∀ k < n.1, IntervalIntegrable F volume (a k) (a (k + 1)) := fun k hk ↦ by
    have hkN : k < N := hk.trans n.2
    have hk1 : k < N + 1 := Nat.lt_succ_of_lt hkN; have hk2 : k + 1 < N + 1 := Nat.succ_lt_succ hkN
    simp only [a, hk1, hk2, ↓reduceDIte]; let ν : Fin N := ⟨k, hkN⟩
    exact hF_int_step ν (M.strictMono_node.monotone (by simp [ν, Fin.le_def])) le_rfl
      ((M.strictMono_node.monotone (by simp [Fin.le_def, Nat.succ_le_of_lt hk])).trans
        (le_add_of_nonneg_right (mul_nonneg hc.1 (M.step_pos n).le)))
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n.1 = M.node n.castSucc := by
    have hn1 : n.1 < N + 1 := Nat.lt_succ_of_lt n.2; simp only [a, hn1, ↓reduceDIte]; rfl
  have hsum_adj : ∑ k ∈ Finset.range n.1, ∫ x in a k..a (k + 1), F x =
      ∫ x in (0 : ℝ)..M.node n.castSucc, F x := by
    simpa [ha0, han] using intervalIntegral.sum_integral_adjacent_intervals ha_step
  have h0_cast_int : IntervalIntegrable F volume 0 (M.node n.castSucc) := by
    have htrans : ∀ m ≤ n.1, IntervalIntegrable F volume (a 0) (a m) := fun m hm ↦ by
      induction m with | zero => exact IntervalIntegrable.refl | succ k ih =>
        exact (ih (Nat.le_of_succ_le hm)).trans (ha_step k hm)
    simpa [ha0, han] using htrans n.1 le_rfl
  have hloc_int : IntervalIntegrable F volume (M.node n.castSucc) t := by
    refine hF_int_step n (le_add_of_nonneg_right (mul_nonneg hc.1 (M.step_pos n).le)) ?_ le_rfl
    rw [M.node_succ_eq_add_step n]; nlinarith [hc.2, M.step_pos n]
  have hrl_split : riemannLiouvilleIntegral α 0 g t = (Real.Gamma α)⁻¹ •
      ((∫ x in (0 : ℝ)..M.node n.castSucc, F x) + ∫ x in M.node n.castSucc..t, F x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals h0_cast_int hloc_int,
      riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le ht_ge,
      integral_Ioc_eq_integral_Ioo, ← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
      dsimp only [F]; rw [smul_smul, div_eq_inv_mul]
  have hloc_eq : (Real.Gamma α)⁻¹ • ∫ x in M.node n.castSucc..t, F x =
      (M.step n) ^ α • ∑ j : Fin s, localFracIntegral α j c • γ n j := by
    have hn_pos := M.step_pos n
    have h2 := hrescale n c hc.1 c le_rfl (by dsimp only [t]; ring)
      (by rw [M.node_succ_eq_add_step n]; nlinarith [hc.2, hn_pos])
    rwa [local_integral_sum_fhbvmJacobiPoly hα hc.1] at h2
  rw [hrl_split, ← hsum_adj, smul_add, Finset.smul_sum, add_assoc, hloc_eq]; congr 1; congr 1; symm
  refine Finset.sum_bij' (fun ν _ ↦ ν.1) (fun k hk ↦ ⟨k, (Finset.mem_range.mp hk).trans n.2⟩)
    (fun _ hν ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hν).2))
    (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hk)⟩)
    (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl) fun ν hν ↦ ?_
  have hν_lt : ν.1 < n.1 := Fin.lt_def.mp (Finset.mem_filter.mp hν).2
  have hk1 : ν.1 < N + 1 := Nat.lt_succ_of_lt ν.2
  have hk2 : ν.1 + 1 < N + 1 := Nat.succ_lt_succ ν.2
  simp only [a, hk1, hk2, ↓reduceDIte]; have hsp := M.step_pos ν; have hne := hsp.ne'
  let S := (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n),
      M.step i / M.step ν) + c * (M.step n / M.step ν)
  have hS_ge : 1 ≤ S := by
    have h1_le : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n),
        M.step i / M.step ν := calc
      (1 : ℝ) = M.step ν / M.step ν := (div_self hne).symm
      _ ≤ _ := Finset.single_le_sum (fun i _ ↦ div_nonneg (M.step_pos i).le hsp.le)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, Fin.lt_def.mpr hν_lt⟩)
    linarith [mul_nonneg hc.1 (div_nonneg (M.step_pos n).le hsp.le)]
  have hdiff_sum : t - M.node ν.castSucc = M.step ν * S := by
    have hnd := M.node_sub_node_eq_sum (Fin.le_def.mpr hν_lt.le : ν.castSucc ≤ n.castSucc)
    have hfilt : Finset.univ.filter (fun i : Fin N ↦ ν.castSucc.1 ≤ i.1 ∧ i.1 < n.castSucc.1) =
        Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n) := by ext i; simp [Fin.val_castSucc]
    rw [hfilt] at hnd
    have hmul_sum : M.step ν * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n),
          M.step i / M.step ν =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n), M.step i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hne]
    dsimp only [t, S]; rw [mul_add, hmul_sum, ← hnd]; field_simp [hne]; ring
  have h1 := hrescale ν 1 zero_le_one S hS_ge hdiff_sum (by rw [one_mul, M.node_succ_eq_add_step ν])
  rw [one_mul, ← M.node_succ_eq_add_step ν, history_integral_sum_fhbvmJacobiPoly hα hS_ge] at h1
  exact h1.symm

/-- **Graded-mesh quasi-polynomial Volterra derivation**: for $\alpha > 0$,
$h_1 > 0$, $r > 1$, and $c \in [0, 1]$, when $g : \mathbb{R} \to E$ equals
$\tau \mapsto \sum_{j=0}^{s-1} P_j(\tau) \gamma_{\nu, j}$ on each graded step $\nu$,
$y_0 + I^\alpha g(t_n + c h_n)$ evaluates to `quasiPolyGradedHistory α h₁ r y₀ γ n c` plus the
local `localFracIntegral` combination. -/
theorem volterra_graded_quasiPoly_eq [CompleteSpace E] {α h₁ r c : ℝ} {N s : ℕ}
    (hα : 0 < α) (hh₁ : 0 < h₁) (hr : 1 < r) (hc : c ∈ Icc (0 : ℝ) 1) (y₀ : E)
    (γ : Fin N → Fin s → E) (n : Fin N) {g : ℝ → E}
    (hg : ∀ ν : Fin N, ∀ τ ∈ Ioo (0 : ℝ) 1,
      (gradedMesh h₁ r N hh₁ (zero_lt_one.trans hr)).piecewiseRestrict g ν
        (τ * (gradedMesh h₁ r N hh₁ (zero_lt_one.trans hr)).step ν) =
      ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ ν j) :
    let M := gradedMesh h₁ r N hh₁ (zero_lt_one.trans hr)
    y₀ + riemannLiouvilleIntegral α 0 g (M.node n.castSucc + c * M.step n) =
      quasiPolyGradedHistory α h₁ r y₀ γ n c +
        (h₁ ^ α * r ^ (α * (n : ℝ))) • ∑ j : Fin s, localFracIntegral α j c • γ n j := by
  let hr0 : 0 < r := zero_lt_one.trans hr; let M := gradedMesh h₁ r N hh₁ hr0; dsimp only
  rw [volterra_mesh_quasiPoly_decomp M n hc y₀ γ hα hg, quasiPolyGradedHistory_def]
  have hpow : ∀ k : Fin N, (M.step k) ^ α = h₁ ^ α * r ^ (α * (k : ℝ)) := fun k ↦ by
    simp only [M, gradedMesh_step]; rw [Real.mul_rpow (pow_nonneg hr0.le k.1) hh₁.le,
      ← Real.rpow_natCast r k.1, ← Real.rpow_mul hr0.le, mul_comm (k : ℝ) α, mul_comm]
  rw [hpow n]; congr 1; congr 1; refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_lt : ν.1 < n.1 := Fin.lt_def.mp (Finset.mem_filter.mp hν).2; rw [hpow ν]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n), M.step i / M.step ν =
      ∑ m ∈ Finset.range (n.1 - ν.1), r ^ m := by
    refine Finset.sum_bij' (fun i _ ↦ i.1 - ν.1)
      (fun m hm ↦ ⟨ν.1 + m, lt_trans (by have := Finset.mem_range.mp hm; omega) n.2⟩)
      (fun _ hi ↦ by
        have h := (Finset.mem_filter.mp hi).2; rw [Fin.le_def, Fin.lt_def] at h
        rw [Finset.mem_range]; omega)
      (fun _ hm ↦ by
        rw [Finset.mem_range] at hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]; omega)
      (fun _ hi ↦ Fin.ext (Nat.add_sub_of_le (Fin.le_def.mp (Finset.mem_filter.mp hi).2.1)))
      (fun _ _ ↦ Nat.add_sub_cancel_left ν.1 _)
      (fun i hi ↦ ?_)
    have hi' := Fin.le_def.mp (Finset.mem_filter.mp hi).2.1
    simp only [M, gradedMesh_step]; rw [mul_div_mul_right _ _ hh₁.ne']
    nth_rw 1 [(Nat.add_sub_of_le hi').symm]
    rw [pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hr0.ne')]
  have hlast_ratio : M.step n / M.step ν = r ^ (n.1 - ν.1) := by
    simp only [M, gradedMesh_step]; rw [mul_div_mul_right _ _ hh₁.ne']
    nth_rw 1 [(Nat.add_sub_of_le hν_lt.le).symm]
    rw [pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hr0.ne')]
  rw [hbij, geom_sum_eq hr.ne', hlast_ratio]

/-- Direct rescaled-integral derivation of the graded quasi-polynomial Volterra formula
(`0 < α`, `1 < r`, `c ∈ Set.Icc 0 1`). -/
theorem quasiPoly_graded_integral_eq [CompleteSpace E] {α r c : ℝ} {N s : ℕ}
    (hα : 0 < α) (hr : 1 < r) (hc : c ∈ Icc (0 : ℝ) 1) (h₁ : ℝ) (y₀ : E)
    (γ : Fin N → Fin s → E) (n : Fin N) :
    y₀ + (h₁ ^ α / Real.Gamma α) •
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
          r ^ (α * (ν : ℝ)) • ∫ τ in (0 : ℝ)..1,
            ((r ^ (n.1 - ν.1) - 1) / (r - 1) + c * r ^ (n.1 - ν.1) - τ) ^ (α - 1) •
              ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ ν j) +
      (h₁ ^ α * r ^ (α * (n : ℝ)) / Real.Gamma α) • ∫ τ in (0 : ℝ)..c,
        (c - τ) ^ (α - 1) • ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ n j =
      quasiPolyGradedHistory α h₁ r y₀ γ n c +
        (h₁ ^ α * r ^ (α * (n : ℝ))) • ∑ j : Fin s, localFracIntegral α j c • γ n j := by
  rw [quasiPolyGradedHistory_def]; congr 1
  · congr 1; rw [div_eq_mul_inv, mul_smul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hν_lt : 1 ≤ n.1 - ν.1 := by have := Fin.lt_def.mp (Finset.mem_filter.mp hν).2; omega
    have hx_ge : 1 ≤ (r ^ (n.1 - ν.1) - 1) / (r - 1) + c * r ^ (n.1 - ν.1) := by
      have hr_pow : r ≤ r ^ (n.1 - ν.1) := by simpa using pow_le_pow_right₀ hr.le hν_lt
      have hdiv : 1 ≤ (r ^ (n.1 - ν.1) - 1) / (r - 1) := by
        rw [le_div_iff₀ (sub_pos.mpr hr)]; linarith
      linarith [mul_nonneg hc.1 (pow_nonneg (zero_lt_one.trans hr).le (n.1 - ν.1))]
    rw [smul_comm (Real.Gamma α)⁻¹ (r ^ (α * (ν : ℝ))),
      history_integral_sum_fhbvmJacobiPoly hα hx_ge, smul_smul]
  · rw [div_eq_mul_inv, mul_smul, local_integral_sum_fhbvmJacobiPoly hα hc.1]

/-- **Uniform-mesh quasi-polynomial Volterra derivation**: for $\alpha > 0$,
$h_1 > 0$, and $c \in [0, 1]$, when $g : \mathbb{R} \to E$ equals
$\tau \mapsto \sum_{j=0}^{s-1} P_j(\tau) \gamma_{\nu, j}$ on each uniform step
$[\nu h_1, (\nu + 1) h_1]$, $y_0 + I^\alpha g((n + c) h_1)$ evaluates to
`quasiPolyUniformHistory α h₁ y₀ γ n c` plus
$h_1^\alpha \sum_{j=0}^{s-1} I^\alpha P_j(c) \gamma_{n, j}$. -/
theorem volterra_uniform_quasiPoly_eq [CompleteSpace E] {α h₁ c : ℝ} {N s : ℕ}
    (hα : 0 < α) (hh₁ : 0 < h₁) (hc : c ∈ Icc (0 : ℝ) 1) (y₀ : E)
    (γ : Fin N → Fin s → E) (n : Fin N) {g : ℝ → E}
    (hg : ∀ ν : Fin N, ∀ τ ∈ Ioo (0 : ℝ) 1,
      g ((ν : ℝ) * h₁ + τ * h₁) = ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ ν j) :
    y₀ + riemannLiouvilleIntegral α 0 g ((n : ℝ) * h₁ + c * h₁) =
      quasiPolyUniformHistory α h₁ y₀ γ n c +
        h₁ ^ α • ∑ j : Fin s, localFracIntegral α j c • γ n j := by
  let M : TimeMesh N := ⟨fun _ ↦ h₁, fun _ ↦ hh₁⟩
  have hnode : ∀ k : Fin (N + 1), M.node k = (k : ℝ) * h₁ := fun k ↦ by
    rw [TimeMesh.node_def]; simp only [M, Finset.sum_const, nsmul_eq_mul]; congr 1
    have hcard : (Finset.univ.filter (fun i : Fin N ↦ i.1 < k.1)).card = (Finset.range k.1).card :=
      Finset.card_bij (fun i _ ↦ i.1) (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.le_of_lt_succ k.isLt)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    rw [hcard, Finset.card_range]
  have hg' : ∀ ν : Fin N, ∀ τ ∈ Ioo (0 : ℝ) 1,
      M.piecewiseRestrict g ν (τ * M.step ν) =
        ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ ν j := fun ν τ hτ ↦ by
    rw [TimeMesh.piecewiseRestrict_apply, hnode ν.castSucc, Fin.val_castSucc]; exact hg ν τ hτ
  have hbase := volterra_mesh_quasiPoly_decomp M n hc y₀ γ hα hg'
  rw [hnode n.castSucc, Fin.val_castSucc] at hbase
  change y₀ + riemannLiouvilleIntegral α 0 g ((n : ℝ) * M.step n + c * M.step n) = _ at hbase
  simp only [M] at hbase; rw [hbase, quasiPolyUniformHistory_def]; congr 1; congr 1
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_lt : ν.1 < n.1 := Fin.lt_def.mp (Finset.mem_filter.mp hν).2; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbij : (Finset.univ.filter (fun i : Fin N ↦ ν ≤ i ∧ i < n)).card =
      (Finset.Ico ν.1 n.1).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) (fun _ hi ↦ Finset.mem_Ico.mpr ⟨Fin.le_def.mp
      (Finset.mem_filter.mp hi).2.1, Fin.lt_def.mp (Finset.mem_filter.mp hi).2.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
    have hm' := Finset.mem_Ico.mp hm
    exact ⟨⟨m, hm'.2.trans n.2⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.le_def.mpr hm'.1, Fin.lt_def.mpr hm'.2⟩, rfl⟩
  rw [div_self hh₁.ne', Finset.sum_const, nsmul_eq_mul, mul_one, mul_one, hbij, Nat.card_Ico,
    Nat.cast_sub hν_lt.le]

/-- Direct rescaled-integral derivation of the uniform quasi-polynomial Volterra formula
(`0 < α`, `c ∈ Set.Icc 0 1`). -/
theorem quasiPoly_uniform_integral_eq [CompleteSpace E] {α c : ℝ} {N s : ℕ}
    (hα : 0 < α) (hc : c ∈ Icc (0 : ℝ) 1) (h₁ : ℝ) (y₀ : E)
    (γ : Fin N → Fin s → E) (n : Fin N) :
    y₀ + (h₁ ^ α / Real.Gamma α) •
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
          ∫ τ in (0 : ℝ)..1,
            ((n.1 - ν.1 : ℝ) + c - τ) ^ (α - 1) •
              ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ ν j) +
      (h₁ ^ α / Real.Gamma α) • ∫ τ in (0 : ℝ)..c,
        (c - τ) ^ (α - 1) • ∑ j : Fin s, (fhbvmJacobiPoly α j).eval τ • γ n j =
      quasiPolyUniformHistory α h₁ y₀ γ n c +
        h₁ ^ α • ∑ j : Fin s, localFracIntegral α j c • γ n j := by
  rw [quasiPolyUniformHistory_def]; congr 1
  · congr 1; rw [div_eq_mul_inv, mul_smul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hν_real : (ν.1 : ℝ) + 1 ≤ (n.1 : ℝ) := by
      exact_mod_cast (Fin.lt_def.mp (Finset.mem_filter.mp hν).2 : ν.1 + 1 ≤ n.1)
    rw [history_integral_sum_fhbvmJacobiPoly hα (by linarith [hc.1])]
  · rw [div_eq_mul_inv, mul_smul, local_integral_sum_fhbvmJacobiPoly hα hc.1]

/-- Vector-valued endpoint collapse $\sum_{j=0}^{s-1} I^\alpha P_j(1)\,\gamma_j =
\Gamma(\alpha + 1)^{-1} \gamma_0$ for $\alpha > 0$ and $0 < s$. -/
theorem sum_localFracIntegral_one_smul {F : Type*} [AddCommGroup F] [Module ℝ F]
    {α : ℝ} (hα : 0 < α) {s : ℕ} (hs : 0 < s) (γ : Fin s → F) :
    ∑ j : Fin s, localFracIntegral α j 1 • γ j = (Real.Gamma (α + 1))⁻¹ • γ ⟨0, hs⟩ := by
  rw [Finset.sum_eq_single ⟨0, hs⟩]
  · simp [localFracIntegral_one hα 0]
  · intro j _ hj; rw [localFracIntegral_one hα j,
      ite_eq_right (fun h0 ↦ absurd (Fin.ext h0) hj), zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **Graded-mesh endpoint step update**: at $c = 1$, for $\alpha > 0$ and
$0 < s$, the local sum $\sum_{j=0}^{s-1} I^\alpha P_j(1) \gamma_{n, j}$ collapses via
`localFracIntegral_one` to $\gamma_{n, 0} / \Gamma(\alpha + 1)$. -/
theorem quasiPolyGraded_step_update {α h₁ r : ℝ} {N s : ℕ} (hα : 0 < α) (hs : 0 < s)
    (y₀ : E) (γ : Fin N → Fin s → E) (n : Fin N) :
    quasiPolyGradedHistory α h₁ r y₀ γ n 1 +
        (h₁ ^ α * r ^ (α * (n : ℝ))) • ∑ j : Fin s, localFracIntegral α j 1 • γ n j =
      quasiPolyGradedHistory α h₁ r y₀ γ n 1 +
        (h₁ ^ α * r ^ (α * (n : ℝ)) / Real.Gamma (α + 1)) • γ n ⟨0, hs⟩ := by
  rw [sum_localFracIntegral_one_smul hα hs, smul_smul, div_eq_mul_inv]

/-- **Uniform-mesh endpoint step update**: at $c = 1$, for $\alpha > 0$ and
$0 < s$, the uniform quasi-polynomial update collapses via `localFracIntegral_one` to
$\phi_{n-1}^{\alpha, s}(1; h_1, 1, \sigma) +
  \frac{h_1^\alpha}{\Gamma(\alpha + 1)} \gamma_{n, 0}$. -/
theorem quasiPolyUniform_step_update {α h₁ : ℝ} {N s : ℕ} (hα : 0 < α) (hs : 0 < s)
    (y₀ : E) (γ : Fin N → Fin s → E) (n : Fin N) :
    quasiPolyUniformHistory α h₁ y₀ γ n 1 +
        h₁ ^ α • ∑ j : Fin s, localFracIntegral α j 1 • γ n j =
      quasiPolyUniformHistory α h₁ y₀ γ n 1 +
        (h₁ ^ α / Real.Gamma (α + 1)) • γ n ⟨0, hs⟩ := by
  rw [sum_localFracIntegral_one_smul hα hs, smul_smul, div_eq_mul_inv]

end HistoryAndStepUpdate

end QuasiPolynomial

end Papers.arxiv_2403_04916
