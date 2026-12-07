module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Towards verifications of
   Krylov complexity", arXiv:2403.06391 (v2), https://arxiv.org/abs/2403.06391v2, DOI:
   https://doi.org/10.1093/ptep/ptae073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06391.WightmanMoments
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Exactly Solvable Systems: Gegenbauer and Jacobi

Formalizes Section 6.3 (`\label{sec:GegJac}`, `main.tex:1724-1764`) of Ryu Sasaki, *Towards
verifications of Krylov complexity* (`arXiv:2403.06391v2`), under standard Lean axioms:

1. **Gegenbauer trigonometric system (`1 < g`, `0 < β`)** on `L²((0, π))`
   (`Lp ℂ 2 (volume.restrict (Ioo 0 Real.pi))`):
   orthonormal wavefunctions `gegenbauerWave g n x = (Real.sin x) ^ g * p_n^{(g)}(Real.cos x)`
   and Hilbert basis `gegenbauerWaveHilbertBasis` via change of variables `t = Real.cos x` to
   `Polynomial.gegenbauerHilbertBasis`, Schrödinger ODE
   `-ψₙ'' + (g(g - 1)/sin² x - g²) ψₙ = n(n + 2g) ψₙ`, exact tridiagonal matrix elements of
   `η(x) = cos x` bridged to `orthonormalJacobiRecA (g - 1 / 2) (g - 1 / 2) (n + 1)` and
   `eval_gegenbauerPoly_recurrence`, Boltzmann summability for quadratic spectra, double-
   commutator closure (`R₀ = 4(H + g²) - 1`, `R₁ = 2`, `R₋₁ = 0`), and exact Wightman Krylov
   moments `\eqref{mainthb}` (`krylovMoment_gegenbauer`).
2. **Jacobi trigonometric system (`1 < g`, `1 < h`, `0 < β`)** on `L²((0, π/2))`
   (`Lp ℂ 2 (volume.restrict (Ioo 0 (Real.pi / 2)))`):
   orthonormal wavefunctions
   `jacobiWave g h n x = √(2^(g+h+1)) (sin x)^g (cos x)^h p_n^{(g-1/2, h-1/2)}(cos 2x)` and
   Hilbert basis `jacobiWaveHilbertBasis` via `t = Real.cos (2 * x)` to
   `Polynomial.jacobiHilbertBasis`, Schrödinger ODE
   `-ψₙ'' + (g(g - 1)/sin² x + h(h - 1)/cos² x - (g + h)²) ψₙ = 4n(n + g + h) ψₙ`, exact
   tridiagonal matrix elements of `η(x) = cos 2x` via `orthonormalJacobiRecA_eq` and
   `orthonormalJacobiRecB_eq` / `_zero`, Boltzmann summability, double-commutator closure
   (`R₀ = 16(H + (g + h)² - 1)`, `R₁ = 8`, `R₋₁ = -16(h - g)(g + h - 1)`), and exact Wightman
   Krylov moments `\eqref{mainthb}` (`krylovMoment_jacobi`).

## Source correspondence

- `main.tex` `\label{sec:GegJac}` (`main.tex:1724-1764`) and `\eqref{mainthb}`
  (`arXiv:2403.06391v2`).

## Formalization Notes

None for Section 6.3 (`main.tex:1724-1764`).
-/

noncomputable section

open Complex Finset Matrix MeasureTheory Polynomial Filter Set Topology
open scoped ComplexConjugate InnerProductSpace ENNReal Nat NNReal

namespace Papers.arxiv_2403_06391

public section

section SharedCovAndBoltzmann

private lemma summable_exp_neg_mul_nat_pow {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    Summable fun n : ℕ ↦ Real.exp (-β * (n : ℝ)) * (n : ℝ) ^ k := by
  have hhalf : 1 < Real.exp (β / 2) := Real.one_lt_exp_iff.mpr (by positivity)
  have hq : Real.exp (-β / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htend := tendsto_pow_const_div_const_pow_of_one_lt k hhalf
  refine Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq) ?_
  filter_upwards [Nat.cofinite_eq_atTop ▸ htend.eventually_lt tendsto_const_nhds one_pos]
    with n hn
  have hle : (n : ℝ) ^ k ≤ (Real.exp (β / 2)) ^ n :=
    (div_le_one (pow_pos (Real.exp_pos _) n)).mp hn.le
  have hexp : Real.exp (-β * (n : ℝ)) * (Real.exp (β / 2)) ^ n = (Real.exp (-β / 2)) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq hexp

private lemma summable_exp_neg_quad_bound {β : ℝ} (hβ : 0 < β) {E : ℕ → ℝ}
    (hE_lb : ∀ n : ℕ, (n : ℝ) ≤ E n) :
    Summable fun n : ℕ ↦ Real.exp (-β * E n) := by
  have hg := (summable_exp_neg_mul_nat_pow hβ 0).congr fun n ↦ by rw [pow_zero, mul_one]
  exact Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
    (fun n ↦ Real.exp_le_exp.mpr (by nlinarith [hE_lb n])) hg

private lemma summable_exp_neg_quad_mul_pow {β : ℝ} (hβ : 0 < β) {E A C ap : ℕ → ℝ}
    (hE_lb : ∀ n : ℕ, (n : ℝ) ≤ E n) (hE_mono : ∀ n : ℕ, E n ≤ E (n + 1))
    (hAC_nn : ∀ n : ℕ, 0 ≤ A n * C (n + 1)) (hAC_le : ∀ n : ℕ, A n * C (n + 1) ≤ 1)
    {M : ℝ} (hap_nn : ∀ n : ℕ, 0 ≤ ap n)
    (hap_le : ∀ n : ℕ, ap n ≤ M * ((n : ℝ) + 1)) (k : ℕ) :
    Summable fun n : ℕ ↦
      Real.exp (-β * (E n + E (n + 1)) / 2) * (A n * C (n + 1)) * ap n ^ (2 * k) := by
  have hbase : Summable fun n : ℕ ↦
      M ^ (2 * k) * (Real.exp (-β * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * k)) := by
    have hs := ((summable_exp_neg_mul_nat_pow hβ (2 * k)).comp_injective
      Nat.succ_injective).mul_left (M ^ (2 * k) * Real.exp β)
    refine hs.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_succ]
    have hexp : Real.exp β * Real.exp (-β * ((n : ℝ) + 1)) = Real.exp (-β * (n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, ← mul_assoc (Real.exp β), hexp]
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (hAC_nn n)) (pow_nonneg (hap_nn n) _))
    (fun n ↦ ?_) hbase
  have hexp_le : Real.exp (-β * (E n + E (n + 1)) / 2) ≤ Real.exp (-β * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [hE_lb n, hE_mono n])
  have hap_pow : ap n ^ (2 * k) ≤ M ^ (2 * k) * ((n : ℝ) + 1) ^ (2 * k) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (hap_nn n) (hap_le n) _
  exact (mul_le_mul (mul_le_mul hexp_le (hAC_le n) (hAC_nn n) (Real.exp_pos _).le)
    hap_pow (pow_nonneg (hap_nn n) _) (mul_nonneg (Real.exp_pos _).le zero_le_one)).trans_eq
    (by ring)
private lemma integrableOn_wave_mul_cov {a b α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ)
    {phi phi' w : ℝ → ℝ}
    (hphi_deriv : ∀ x ∈ Ioo a b, HasDerivWithinAt phi (phi' x) (Ioo a b) x)
    (hphi_inj : InjOn phi (Ioo a b)) (hphi_img : phi '' Ioo a b = Ioo (-1 : ℝ) 1)
    (hw_sq : ∀ x ∈ Ioo a b, w x ^ 2 = |phi' x| * jacobiWeight α γ (phi x))
    {wave : ℕ → ℝ → ℝ}
    (hwave : ∀ n x, wave n x = w x * (orthonormalJacobiPoly α γ n).eval (phi x))
    (m n : ℕ) : IntegrableOn (fun x : ℝ ↦ wave m x * wave n x) (Ioo a b) := by
  have hint_Icc := intervalIntegrable_jacobiWeight_mul hα hγ
    (f := fun t : ℝ ↦ (orthonormalJacobiPoly α γ m).eval t *
      (orthonormalJacobiPoly α γ n).eval t)
    (((orthonormalJacobiPoly α γ m).continuous.mul
      (orthonormalJacobiPoly α γ n).continuous).continuousOn)
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ jacobiWeight α γ t *
      ((orthonormalJacobiPoly α γ m).eval t * (orthonormalJacobiPoly α γ n).eval t))
      (Ioc (-1 : ℝ) 1) :=
    hint_Icc.1.congr_fun (fun t _ ↦ by rw [jacobiWeight_def]) measurableSet_Ioc
  have hint_Ioo : IntegrableOn (fun t : ℝ ↦ jacobiWeight α γ t *
      ((orthonormalJacobiPoly α γ m).eval t * (orthonormalJacobiPoly α γ n).eval t))
      (Ioo (-1 : ℝ) 1) := by
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← hphi_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    hphi_deriv hphi_inj] at hint_Ioo
  refine hint_Ioo.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
  simp only [smul_eq_mul, hwave m x, hwave n x]
  linear_combination ((orthonormalJacobiPoly α γ m).eval (phi x) *
    (orthonormalJacobiPoly α γ n).eval (phi x)) * (hw_sq x hx).symm
private lemma memLp_wave_cov {a b α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ)
    {phi phi' w : ℝ → ℝ} (hphi_meas : Measurable phi) (hw_meas : Measurable w)
    (hphi_deriv : ∀ x ∈ Ioo a b, HasDerivWithinAt phi (phi' x) (Ioo a b) x)
    (hphi_inj : InjOn phi (Ioo a b)) (hphi_img : phi '' Ioo a b = Ioo (-1 : ℝ) 1)
    (hw_sq : ∀ x ∈ Ioo a b, w x ^ 2 = |phi' x| * jacobiWeight α γ (phi x))
    {wave : ℕ → ℝ → ℝ}
    (hwave : ∀ n x, wave n x = w x * (orthonormalJacobiPoly α γ n).eval (phi x))
    (n : ℕ) : MemLp (wave n) 2 (volume.restrict (Ioo a b)) := by
  have hae : AEStronglyMeasurable (wave n) (volume.restrict (Ioo a b)) := by
    rw [show wave n = fun x : ℝ ↦ w x * (orthonormalJacobiPoly α γ n).eval (phi x) from
      funext (hwave n)]
    exact (hw_meas.mul
      ((orthonormalJacobiPoly α γ n).continuous.measurable.comp hphi_meas)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hae]
  exact (integrableOn_wave_mul_cov hα hγ hphi_deriv hphi_inj hphi_img hw_sq hwave n n).congr_fun
    (fun _ _ ↦ by ring) measurableSet_Ioo
private lemma integral_wave_mul_wave_cov {a b α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ)
    {phi phi' w : ℝ → ℝ}
    (hphi_deriv : ∀ x ∈ Ioo a b, HasDerivWithinAt phi (phi' x) (Ioo a b) x)
    (hphi_inj : InjOn phi (Ioo a b)) (hphi_img : phi '' Ioo a b = Ioo (-1 : ℝ) 1)
    (hw_sq : ∀ x ∈ Ioo a b, w x ^ 2 = |phi' x| * jacobiWeight α γ (phi x))
    {wave : ℕ → ℝ → ℝ}
    (hwave : ∀ n x, wave n x = w x * (orthonormalJacobiPoly α γ n).eval (phi x))
    (m n : ℕ) : ∫ x in Ioo a b, wave m x * wave n x = if m = n then 1 else 0 := by
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hphi_deriv hphi_inj
    (fun t : ℝ ↦ jacobiWeight α γ t *
      ((orthonormalJacobiPoly α γ m).eval t * (orthonormalJacobiPoly α γ n).eval t))
  rw [hphi_img] at hcov
  have hleft : ∫ x in Ioo a b, wave m x * wave n x =
      ∫ x in Ioo a b, |phi' x| • (jacobiWeight α γ (phi x) *
        ((orthonormalJacobiPoly α γ m).eval (phi x) *
          (orthonormalJacobiPoly α γ n).eval (phi x))) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    simp only [smul_eq_mul, hwave m x, hwave n x]
    linear_combination ((orthonormalJacobiPoly α γ m).eval (phi x) *
      (orthonormalJacobiPoly α γ n).eval (phi x)) * hw_sq x hx
  have hIoo_eq : ∫ t in Ioo (-1 : ℝ) 1, jacobiWeight α γ t *
        ((orthonormalJacobiPoly α γ m).eval t * (orthonormalJacobiPoly α γ n).eval t) =
      ∫ t in (-1 : ℝ)..1, jacobiWeight α γ t *
        (orthonormalJacobiPoly α γ m).eval t * (orthonormalJacobiPoly α γ n).eval t := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hleft, ← hcov, hIoo_eq, integral_orthonormalJacobiPoly_mul_intervalIntegral hα hγ m n]
private lemma orthonormal_waveLp_cov {a b : ℝ} {wave : ℕ → ℝ → ℝ}
    {waveLp : ℕ → Lp ℂ 2 (volume.restrict (Ioo a b))}
    (hcoe : ∀ n, ⇑(waveLp n) =ᵐ[volume.restrict (Ioo a b)]
      fun x : ℝ ↦ ((wave n x : ℝ) : ℂ))
    (horth : ∀ m n : ℕ, ∫ x in Ioo a b, wave m x * wave n x = if m = n then 1 else 0) :
    Orthonormal ℂ waveLp := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  have hae : (fun x ↦ inner ℂ (waveLp m x) (waveLp n x)) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ ((wave m x * wave n x : ℝ) : ℂ) := by
    filter_upwards [hcoe m, hcoe n] with x hm hn
    rw [hm, hn, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [L2.inner_def, integral_congr_ae hae, integral_complex_ofReal, horth m n]
  split_ifs <;> simp
private lemma orthogonal_waveLp_part_eq_zero_cov {a b α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ)
    {phi phi' psiInv w : ℝ → ℝ}
    (hphi_deriv : ∀ x ∈ Ioo a b, HasDerivWithinAt phi (phi' x) (Ioo a b) x)
    (hphi_inj : InjOn phi (Ioo a b)) (hphi_img : phi '' Ioo a b = Ioo (-1 : ℝ) 1)
    (hphi'_ne : ∀ x ∈ Ioo a b, phi' x ≠ 0)
    (hphi_inv : ∀ t ∈ Ioo (-1 : ℝ) 1, psiInv t ∈ Ioo a b ∧ phi (psiInv t) = t)
    (hpsi_meas : Measurable psiInv) (hw_meas : Measurable w)
    (hw_pos : ∀ x ∈ Ioo a b, 0 < w x)
    (hw_sq : ∀ x ∈ Ioo a b, w x ^ 2 = |phi' x| * jacobiWeight α γ (phi x))
    {wave : ℕ → ℝ → ℝ}
    (hwave : ∀ n x, wave n x = w x * (orthonormalJacobiPoly α γ n).eval (phi x))
    {h : ℝ → ℝ} (hm : Measurable h) (hmem : MemLp h 2 (volume.restrict (Ioo a b)))
    (horth : ∀ n : ℕ, ∫ x in Ioo a b, wave n x * h x = 0) :
    ∫ x in Ioo a b, h x ^ 2 = 0 := by
  let u : ℝ → ℝ := fun t ↦ if t ∈ Ioo (-1 : ℝ) 1 then h (psiInv t) / w (psiInv t) else 0
  have hu_meas : Measurable u :=
    Measurable.ite measurableSet_Ioo ((hm.comp hpsi_meas).div (hw_meas.comp hpsi_meas))
      measurable_const
  have hinv_phi : ∀ x ∈ Ioo a b, psiInv (phi x) = x := fun x hx ↦ by
    have hfx : phi x ∈ Ioo (-1 : ℝ) 1 := hphi_img ▸ ⟨x, hx, rfl⟩
    exact hphi_inj (hphi_inv (phi x) hfx).1 hx (hphi_inv (phi x) hfx).2
  have hu_sq_eq : ∀ t ∈ Ioo (-1 : ℝ) 1, jacobiWeight α γ t * u t ^ 2 =
      |phi' (psiInv t)|⁻¹ * h (psiInv t) ^ 2 := fun t ht ↦ by
    have hx_mem := (hphi_inv t ht).1
    have hw_ne : w (psiInv t) ≠ 0 := (hw_pos _ hx_mem).ne'
    have hd_ne : |phi' (psiInv t)| ≠ 0 := abs_ne_zero.mpr (hphi'_ne _ hx_mem)
    have hw2 := hw_sq (psiInv t) hx_mem; rw [(hphi_inv t ht).2] at hw2
    simp only [u, ht, ↓reduceIte, div_pow]
    rw [show jacobiWeight α γ t * (h (psiInv t) ^ 2 / w (psiInv t) ^ 2) =
        (|phi' (psiInv t)| * jacobiWeight α γ t) / w (psiInv t) ^ 2 *
          (|phi' (psiInv t)|⁻¹ * h (psiInv t) ^ 2) by field_simp [hw_ne, hd_ne],
      ← hw2, div_self (pow_ne_zero 2 hw_ne), one_mul]
  have h_sq_int : IntegrableOn (fun x : ℝ ↦ h x ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hmem
  have hu_int_Ioo : IntegrableOn (fun t : ℝ ↦ jacobiWeight α γ t * u t ^ 2) (Ioo (-1 : ℝ) 1) := by
    rw [← hphi_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hphi_deriv hphi_inj]
    refine h_sq_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have hfx : phi x ∈ Ioo (-1 : ℝ) 1 := hphi_img ▸ ⟨x, hx, rfl⟩
    simp only [smul_eq_mul, hu_sq_eq (phi x) hfx, hinv_phi x hx]
    field_simp [abs_ne_zero.mpr (hphi'_ne x hx)]
  have hu_mem : MemLp u 2 (jacobiMeasure α γ) :=
    (memLp_two_jacobiMeasure_iff α γ hu_meas.aestronglyMeasurable).mpr hu_int_Ioo
  let uLp : Lp ℝ 2 (jacobiMeasure α γ) := hu_mem.toLp u
  have hu_inner : ∀ n : ℕ, inner ℝ (Polynomial.jacobiHilbertBasis ℝ hα hγ n) uLp = 0 := fun n ↦ by
    have hae : (fun t ↦ inner ℝ ((Polynomial.jacobiHilbertBasis ℝ hα hγ n) t) (uLp t))
        =ᵐ[jacobiMeasure α γ] fun t ↦ (orthonormalJacobiPoly α γ n).eval t * u t := by
      filter_upwards [Polynomial.coeFn_jacobiHilbertBasis ℝ hα hγ n, hu_mem.coeFn_toLp] with
        t hbt hut
      rw [hbt, hut, Real.inner_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
    rw [L2.inner_def, integral_congr_ae hae, integral_jacobiMeasure_eq_intervalIntegral,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hphi_deriv hphi_inj
      (fun t : ℝ ↦ jacobiWeight α γ t * ((orthonormalJacobiPoly α γ n).eval t * u t))
    rw [hphi_img] at hcov; rw [hcov]
    refine (setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_).trans (horth n)
    have hfx : phi x ∈ Ioo (-1 : ℝ) 1 := hphi_img ▸ ⟨x, hx, rfl⟩
    have hw_ne : w x ≠ 0 := (hw_pos x hx).ne'
    simp only [smul_eq_mul, u, hfx, ↓reduceIte, hinv_phi x hx, hwave n x]
    rw [← mul_assoc (|phi' x|), ← hw_sq x hx]; field_simp [hw_ne]
  have hu0 : uLp = 0 := (Polynomial.jacobiHilbertBasis ℝ hα hγ).repr.injective <| by
    ext n; rw [HilbertBasis.repr_apply_apply, hu_inner n, map_zero]; rfl
  have hu_norm : inner ℝ uLp uLp = 0 := by rw [hu0, inner_zero_left]
  have hae2 : (fun t ↦ inner ℝ (uLp t) (uLp t)) =ᵐ[jacobiMeasure α γ] fun t ↦ u t ^ 2 := by
    filter_upwards [hu_mem.coeFn_toLp] with t hut; rw [hut, Real.inner_apply, sq]
  rw [L2.inner_def, integral_congr_ae hae2, integral_jacobiMeasure_eq_intervalIntegral,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hu_norm
  have hcov2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hphi_deriv hphi_inj
    (fun t : ℝ ↦ jacobiWeight α γ t * u t ^ 2)
  rw [hphi_img] at hcov2
  have htr : ∫ x in Ioo a b, |phi' x| • (jacobiWeight α γ (phi x) * u (phi x) ^ 2) =
      ∫ x in Ioo a b, h x ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hfx : phi x ∈ Ioo (-1 : ℝ) 1 := hphi_img ▸ ⟨x, hx, rfl⟩
    simp only [smul_eq_mul, hu_sq_eq (phi x) hfx, hinv_phi x hx]
    field_simp [abs_ne_zero.mpr (hphi'_ne x hx)]
  rw [← htr, ← hcov2, hu_norm]
private lemma orthogonal_span_range_waveLp_eq_bot_cov {a b α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ)
    {phi phi' psiInv w : ℝ → ℝ}
    (hphi_deriv : ∀ x ∈ Ioo a b, HasDerivWithinAt phi (phi' x) (Ioo a b) x)
    (hphi_inj : InjOn phi (Ioo a b)) (hphi_img : phi '' Ioo a b = Ioo (-1 : ℝ) 1)
    (hphi'_ne : ∀ x ∈ Ioo a b, phi' x ≠ 0)
    (hphi_inv : ∀ t ∈ Ioo (-1 : ℝ) 1, psiInv t ∈ Ioo a b ∧ phi (psiInv t) = t)
    (hpsi_meas : Measurable psiInv) (hw_meas : Measurable w)
    (hw_pos : ∀ x ∈ Ioo a b, 0 < w x)
    (hw_sq : ∀ x ∈ Ioo a b, w x ^ 2 = |phi' x| * jacobiWeight α γ (phi x))
    {wave : ℕ → ℝ → ℝ}
    (hwave : ∀ n x, wave n x = w x * (orthonormalJacobiPoly α γ n).eval (phi x))
    (hwave_mem : ∀ n, MemLp (wave n) 2 (volume.restrict (Ioo a b)))
    {waveLp : ℕ → Lp ℂ 2 (volume.restrict (Ioo a b))}
    (hcoe : ∀ n, ⇑(waveLp n) =ᵐ[volume.restrict (Ioo a b)]
      fun x : ℝ ↦ ((wave n x : ℝ) : ℂ)) :
    (Submodule.span ℂ (Set.range waveLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let h0 : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f
  have h0_meas : Measurable h0 := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf_ae : (f : ℝ → ℂ) =ᵐ[μ] h0 := (Lp.aestronglyMeasurable f).ae_eq_mk
  let h_re : ℝ → ℝ := fun x ↦ (h0 x).re
  let h_im : ℝ → ℝ := fun x ↦ (h0 x).im
  have hre_meas : Measurable h_re := Complex.continuous_re.measurable.comp h0_meas
  have him_meas : Measurable h_im := Complex.continuous_im.measurable.comp h0_meas
  have hh0_mem : MemLp h0 2 μ := (Lp.memLp f).ae_eq hf_ae
  have hre_mem : MemLp h_re 2 μ := hh0_mem.norm.mono' hre_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ Complex.abs_re_le_norm (h0 x))
  have him_mem : MemLp h_im 2 μ := hh0_mem.norm.mono' him_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ Complex.abs_im_le_norm (h0 x))
  have horth_re_im : ∀ n : ℕ,
      (∫ x in Ioo a b, wave n x * h_re x = 0) ∧ (∫ x in Ioo a b, wave n x * h_im x = 0) := by
    intro n
    have h0_in : ⟪waveLp n, f⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self n)) hf
    have hint_f : Integrable (fun x ↦ ((wave n x : ℝ) : ℂ) * h0 x) μ :=
      ((hwave_mem n).ofReal (K := ℂ)).integrable_mul hh0_mem
    have hae_in : (fun x ↦ inner ℂ (waveLp n x) (f x)) =ᵐ[μ]
        fun x ↦ ((wave n x : ℝ) : ℂ) * h0 x := by
      filter_upwards [hcoe n, hf_ae] with x hnx hfx
      rw [hnx, hfx, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [L2.inner_def, integral_congr_ae hae_in] at h0_in
    have hre_int := integral_re hint_f; have him_int := integral_im hint_f
    rw [h0_in, map_zero] at hre_int him_int
    refine ⟨?_, ?_⟩
    · have hpt : ∀ x, RCLike.re (((wave n x : ℝ) : ℂ) * h0 x) = wave n x * h_re x :=
        fun x ↦ by simp [RCLike.re_to_complex, h_re]
      exact (integral_congr_ae (Filter.Eventually.of_forall hpt)).symm.trans hre_int
    · have hpt : ∀ x, RCLike.im (((wave n x : ℝ) : ℂ) * h0 x) = wave n x * h_im x :=
        fun x ↦ by simp [RCLike.im_to_complex, h_im]
      exact (integral_congr_ae (Filter.Eventually.of_forall hpt)).symm.trans him_int
  have hsq_re := orthogonal_waveLp_part_eq_zero_cov hα hγ hphi_deriv hphi_inj hphi_img hphi'_ne
    hphi_inv hpsi_meas hw_meas hw_pos hw_sq hwave hre_meas hre_mem fun n ↦ (horth_re_im n).1
  have hsq_im := orthogonal_waveLp_part_eq_zero_cov hα hγ hphi_deriv hphi_inj hphi_img hphi'_ne
    hphi_inv hpsi_meas hw_meas hw_pos hw_sq hwave him_meas him_mem fun n ↦ (horth_re_im n).2
  have hfn_norm : (⟪f, f⟫_ℂ).re = 0 := by
    have hae_ff : (fun x ↦ inner ℂ (f x) (f x)) =ᵐ[μ]
        fun x ↦ (((h_re x ^ 2 + h_im x ^ 2 : ℝ) : ℂ)) := by
      filter_upwards [hf_ae] with x hfx
      rw [hfx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_apply]
      simp only [h_re, h_im, sq, Complex.ofReal_add, Complex.ofReal_mul]
    rw [L2.inner_def, integral_congr_ae hae_ff, integral_complex_ofReal, Complex.ofReal_re,
      integral_add ((memLp_two_iff_integrable_sq hre_meas.aestronglyMeasurable).mp hre_mem)
        ((memLp_two_iff_integrable_sq him_meas.aestronglyMeasurable).mp him_mem),
      hsq_re, hsq_im, add_zero]
  have h1 : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by simp [← Complex.ofReal_pow]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [hfn_norm, h1]))
private lemma eta_matrix_element_tridiag_cov {a b : ℝ} {wave : ℕ → ℝ → ℝ}
    (eta : ℝ → ℝ) (B off : ℕ → ℝ) (m n : ℕ)
    (hint : ∀ k : ℕ, IntegrableOn (fun x : ℝ ↦ wave m x * wave k x) (Ioo a b))
    (horth : ∀ k : ℕ, ∫ x in Ioo a b, wave m x * wave k x = if m = k then 1 else 0)
    (hmul : ∀ k x, eta x * wave k x = off k * wave (k + 1) x + B k * wave k x +
      if k = 0 then 0 else off (k - 1) * wave (k - 1) x) :
    ∫ x in Ioo a b, wave m x * (eta x * wave n x) =
      if m = n then B n else if m = n + 1 then off n else if n = m + 1 then off m else 0 := by
  rcases n with _ | k
  · have heq : (fun x : ℝ ↦ wave m x * (eta x * wave 0 x)) = fun x : ℝ ↦
        off 0 * (wave m x * wave 1 x) + B 0 * (wave m x * wave 0 x) :=
      funext fun x ↦ by rw [hmul 0 x]; simp only [↓reduceIte, add_zero]; ring
    rw [heq, integral_add ((hint 1).const_mul _) ((hint 0).const_mul _),
      integral_const_mul, integral_const_mul, horth 1, horth 0]
    by_cases hm0 : m = 0 <;> by_cases hm1 : m = 1 <;> simp [hm0, hm1]
  · have heq : (fun x : ℝ ↦ wave m x * (eta x * wave (k + 1) x)) = fun x : ℝ ↦
        off (k + 1) * (wave m x * wave (k + 2) x) +
        (B (k + 1) * (wave m x * wave (k + 1) x) + off k * (wave m x * wave k x)) :=
      funext fun x ↦ by
        rw [hmul (k + 1) x]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring
    have hi1 : IntegrableOn (fun x : ℝ ↦ off (k + 1) * (wave m x * wave (k + 2) x))
        (Ioo a b) := (hint (k + 2)).const_mul _
    have hi2 : IntegrableOn (fun x : ℝ ↦ B (k + 1) * (wave m x * wave (k + 1) x))
        (Ioo a b) := (hint (k + 1)).const_mul _
    have hi3 : IntegrableOn (fun x : ℝ ↦ off k * (wave m x * wave k x)) (Ioo a b) :=
      (hint k).const_mul _
    have h23 : IntegrableOn (fun x : ℝ ↦
        B (k + 1) * (wave m x * wave (k + 1) x) + off k * (wave m x * wave k x)) (Ioo a b) :=
      hi2.add hi3
    rw [heq, integral_add hi1 h23, integral_add hi2 hi3,
      integral_const_mul, integral_const_mul, integral_const_mul,
      horth (k + 2), horth (k + 1), horth k]
    rcases eq_or_ne m (k + 1) with rfl | h0; · simp
    rcases eq_or_ne m (k + 2) with rfl | h1; · simp
    rcases eq_or_ne m k with rfl | h2; · simp [h1]
    simp [h0, h1, h2, h2.symm]
private lemma eta_matrix_element_eq_coreMat_cov {a b : ℝ} {wave : ℕ → ℝ → ℝ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ioo a b))))
    (hcoe : ∀ n, ⇑(e n) =ᵐ[volume.restrict (Ioo a b)] fun x : ℝ ↦ ((wave n x : ℝ) : ℂ))
    (eta : ℝ → ℝ) (B off : ℕ → ℝ) (m n : ℕ)
    (hmat : ∫ x in Ioo a b, wave m x * (eta x * wave n x) =
      if m = n then B n else if m = n + 1 then off n else if n = m + 1 then off m else 0) :
    (∫ x in Ioo a b, starRingEnd ℂ ((e m) x) * (((eta x : ℝ) : ℂ) * (e n) x)) =
      coreMat (tridiagCore B off) m n := by
  have hae : (fun x : ℝ ↦ starRingEnd ℂ ((e m) x) * (((eta x : ℝ) : ℂ) * (e n) x))
      =ᵐ[volume.restrict (Ioo a b)]
      fun x : ℝ ↦ ((wave m x * (eta x * wave n x) : ℝ) : ℂ) := by
    filter_upwards [hcoe m, hcoe n] with x hmx hnx
    rw [hmx, hnx, Complex.conj_ofReal]; push_cast; ring
  rw [integral_congr_ae hae, integral_complex_ofReal, hmat]
  obtain ⟨hd, hsub, hsup, hoff0⟩ :=
    (isTridiagCoreMat_iff (tridiagCore B off) B off).mp (tridiagCore_isTridiagCoreMat _ _)
  by_cases h0 : m = n
  · subst h0; simp [hd m]
  · by_cases h1 : m = n + 1
    · subst h1; simp [hsub n]
    · by_cases h2 : n = m + 1
      · subst h2; simp [h1, hsup m]
      · simp [h0, h1, h2, hoff0 m n h0 h1 h2]
private lemma tridiagVec_Lp_ae_eq {μ : Measure ℝ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) {wave : ℕ → ℝ → ℝ}
    (hcoe : ∀ k, ⇑(e k) =ᵐ[μ] fun x : ℝ ↦ ((wave k x : ℝ) : ℂ))
    (eta : ℝ → ℝ) (B off : ℕ → ℝ)
    (hmul : ∀ k x, eta x * wave k x = off k * wave (k + 1) x + B k * wave k x +
      if k = 0 then 0 else off (k - 1) * wave (k - 1) x) (n : ℕ) :
    ⇑(tridiagVec e B off n) =ᵐ[μ] fun x : ℝ ↦ ((eta x * wave n x : ℝ) : ℂ) := by
  rw [tridiagVec_def]
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte]
    filter_upwards [Lp.coeFn_add ((off n : ℂ) • e (n + 1) + (B n : ℂ) • e n)
        ((off (n - 1) : ℂ) • e (n - 1)),
      Lp.coeFn_add ((off n : ℂ) • e (n + 1)) ((B n : ℂ) • e n),
      Lp.coeFn_smul (off n : ℂ) (e (n + 1)), Lp.coeFn_smul (B n : ℂ) (e n),
      Lp.coeFn_smul (off (n - 1) : ℂ) (e (n - 1)), hcoe (n + 1), hcoe n, hcoe (n - 1)]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    have hmul' := hmul n x; simp only [show n ≠ 0 by omega, ↓reduceIte] at hmul'
    exact_mod_cast hmul'.symm
  · have hn0 : n = 0 := by omega
    subst hn0; simp only [hn, ↓reduceIte, add_zero]
    filter_upwards [Lp.coeFn_add ((off 0 : ℂ) • e 1) ((B 0 : ℂ) • e 0),
      Lp.coeFn_smul (off 0 : ℂ) (e 1), Lp.coeFn_smul (B 0 : ℂ) (e 0), hcoe 1, hcoe 0]
      with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [h1, h2, h3, h4, h5]
    have hmul' := hmul 0 x; simp only [↓reduceIte, add_zero] at hmul'
    exact_mod_cast hmul'.symm

end SharedCovAndBoltzmann

section GegenbauerSystem

/-- Gegenbauer trigonometric potential `U(x) = g(g - 1) / sin² x - g²` on `(0, π)`. -/
def gegenbauerU (g x : ℝ) : ℝ := g * (g - 1) / Real.sin x ^ 2 - g ^ 2
lemma gegenbauerU_def (g x : ℝ) : gegenbauerU g x = g * (g - 1) / Real.sin x ^ 2 - g ^ 2 := by rfl
/-- Gegenbauer sinusoidal coordinate `η(x) = cos x`. -/
def gegenbauerEta (x : ℝ) : ℝ := Real.cos x
lemma gegenbauerEta_def (x : ℝ) : gegenbauerEta x = Real.cos x := by rfl
/-- Gegenbauer energy eigenvalue `E(n) = n(n + 2g)`. -/
def gegenbauerE (g : ℝ) (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) + 2 * g)
lemma gegenbauerE_def (g : ℝ) (n : ℕ) : gegenbauerE g n = (n : ℝ) * ((n : ℝ) + 2 * g) := by rfl
/-- Gegenbauer forward three-term coefficient `A_n = (n + 1) / (2(n + g))`. -/
def gegenbauerA (g : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) / (2 * ((n : ℝ) + g))
lemma gegenbauerA_def (g : ℝ) (n : ℕ) :
    gegenbauerA g n = ((n : ℝ) + 1) / (2 * ((n : ℝ) + g)) := by rfl
/-- Gegenbauer diagonal three-term coefficient `B_n = 0`. -/
def gegenbauerB (_ : ℕ) : ℝ := 0
lemma gegenbauerB_def (n : ℕ) : gegenbauerB n = 0 := by rfl
/-- Gegenbauer backward three-term coefficient `C_n = (n + 2g - 1) / (2(n + g))`. -/
def gegenbauerC (g : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 2 * g - 1) / (2 * ((n : ℝ) + g))
lemma gegenbauerC_def (g : ℝ) (n : ℕ) :
    gegenbauerC g n = ((n : ℝ) + 2 * g - 1) / (2 * ((n : ℝ) + g)) := by rfl
/-- Symmetric off-diagonal matrix element `off_n = √(A_n C_{n+1})` for Gegenbauer. -/
def gegenbauerOff (g : ℝ) (n : ℕ) : ℝ := Real.sqrt (gegenbauerA g n * gegenbauerC g (n + 1))
lemma gegenbauerOff_def (g : ℝ) (n : ℕ) :
    gegenbauerOff g n = Real.sqrt (gegenbauerA g n * gegenbauerC g (n + 1)) := by rfl

/-- Closed rational form inside the square root of `gegenbauerOff g n`. -/
theorem gegenbauerOff_eq (g : ℝ) (n : ℕ) :
    gegenbauerOff g n =
      Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2 * g) /
        (4 * ((n : ℝ) + g) * ((n : ℝ) + g + 1))) := by
  rw [gegenbauerOff_def, gegenbauerA_def, gegenbauerC_def, div_mul_div_comm]
  rw [show (2 * ((n : ℝ) + g)) * (2 * (((n + 1 : ℕ) : ℝ) + g)) =
    4 * ((n : ℝ) + g) * ((n : ℝ) + g + 1) by push_cast; ring]
  congr 2; push_cast; ring

private lemma gegenbauerOff_sq {g : ℝ} (hg : 1 < g) (n : ℕ) :
    gegenbauerOff g n ^ 2 = gegenbauerA g n * gegenbauerC g (n + 1) := by
  rw [gegenbauerOff_def, Real.sq_sqrt]; rw [gegenbauerA_def, gegenbauerC_def]
  have h1 : 0 < ((n + 1 : ℕ) : ℝ) + 2 * g - 1 := by push_cast; linarith
  positivity

/-- Exact bridge from `orthonormalJacobiRecA (g - 1 / 2) (g - 1 / 2) (n + 1)` to
`√(A_n C_{n+1})` for `1 < g`. -/
theorem orthonormalJacobiRecA_gegenbauer_sq {g : ℝ} (hg : 1 < g) (n : ℕ) :
    Polynomial.orthonormalJacobiRecA (g - 1 / 2) (g - 1 / 2) (n + 1) ^ 2 =
      gegenbauerA g n * gegenbauerC g (n + 1) := by
  have hα : -1 < g - 1 / 2 := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Polynomial.orthonormalJacobiRecA_eq hα hα (Nat.succ_pos n) (Or.inr (by linarith)),
    mul_pow, div_pow, Real.sq_sqrt (by
      have h1 : 0 ≤ ((n + 1 : ℕ) : ℝ) + (g - 1 / 2) := by push_cast; linarith
      have h2 : 0 ≤ ((n + 1 : ℕ) : ℝ) + (g - 1 / 2) + (g - 1 / 2) := by push_cast; linarith
      have h3 : 0 < 2 * ((n + 1 : ℕ) : ℝ) + (g - 1 / 2) + (g - 1 / 2) - 1 := by
        push_cast; linarith
      have h4 : 0 < 2 * ((n + 1 : ℕ) : ℝ) + (g - 1 / 2) + (g - 1 / 2) + 1 := by
        push_cast; linarith
      positivity), gegenbauerA_def, gegenbauerC_def]
  push_cast
  have hd1 : 2 * ((n : ℝ) + g) + 1 ≠ 0 := by linarith
  have hd2 : (n : ℝ) + g ≠ 0 := by linarith
  have hd3 : (n : ℝ) + g + 1 ≠ 0 := by linarith
  rw [show 2 * ((n : ℝ) + 1) + (g - 1 / 2) + (g - 1 / 2) - 1 = 2 * ((n : ℝ) + g) by ring,
    show 2 * ((n : ℝ) + 1) + (g - 1 / 2) + (g - 1 / 2) + 1 = 2 * ((n : ℝ) + g + 1) by ring,
    show 2 * ((n : ℝ) + 1) + (g - 1 / 2) + (g - 1 / 2) = 2 * ((n : ℝ) + g) + 1 by ring]
  field_simp [hd1, hd2, hd3]; ring

/-- Identification `orthonormalJacobiRecA (g - 1 / 2) (g - 1 / 2) (n + 1) = gegenbauerOff g n`.
-/
theorem orthonormalJacobiRecA_gegenbauer_eq {g : ℝ} (hg : 1 < g) (n : ℕ) :
    Polynomial.orthonormalJacobiRecA (g - 1 / 2) (g - 1 / 2) (n + 1) = gegenbauerOff g n := by
  have hpos := Polynomial.orthonormalJacobiRecA_pos (α := g - 1 / 2) (β := g - 1 / 2)
    (by linarith) (by linarith) (Nat.succ_pos n)
  rw [gegenbauerOff_def, ← orthonormalJacobiRecA_gegenbauer_sq hg n, Real.sqrt_sq hpos.le]

/-- Diagonal recurrence coefficient `orthonormalJacobiRecB (g - 1 / 2) (g - 1 / 2) n = 0`. -/
theorem orthonormalJacobiRecB_gegenbauer_eq {g : ℝ} (hg : 1 < g) (n : ℕ) :
    Polynomial.orthonormalJacobiRecB (g - 1 / 2) (g - 1 / 2) n = 0 := by
  have hα : -1 < g - 1 / 2 := by linarith
  rcases n with _ | m
  · rw [Polynomial.orthonormalJacobiRecB_zero hα hα, sub_self, zero_div]
  · rw [Polynomial.orthonormalJacobiRecB_eq hα hα (Nat.succ_pos m), sub_self, zero_div]

/-- Unnormalized classical Gegenbauer three-term recurrence in `A_n, C_n` notation
(`main.tex:1743`). -/
theorem eval_gegenbauerPoly_threeTerm {g : ℝ} (hg : 1 < g) (n : ℕ) (t : ℝ) :
    t * (Polynomial.gegenbauerPoly ℝ g n).eval t =
      gegenbauerA g n * (Polynomial.gegenbauerPoly ℝ g (n + 1)).eval t +
        if n = 0 then 0 else
          gegenbauerC g n * (Polynomial.gegenbauerPoly ℝ g (n - 1)).eval t := by
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_add, ↓reduceIte, add_zero, gegenbauerA_def,
      Polynomial.gegenbauerPoly_zero, Polynomial.gegenbauerPoly_one, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one]
    field_simp [(by linarith : g ≠ 0)]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gegenbauerA_def, gegenbauerC_def]
    have hrec := Polynomial.eval_gegenbauerPoly_recurrence ℝ g m t
    have hden : 2 * (((m + 1 : ℕ) : ℝ) + g) ≠ 0 := by push_cast; linarith
    push_cast at hden ⊢; field_simp [hden]; linear_combination hrec

/-- Gegenbauer trigonometric eigenfunction `ψₙ(x) = (sin x)^g p_n^{(g)}(cos x)` on `(0, π)`. -/
def gegenbauerWave (g : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin x ^ g * (Polynomial.orthonormalGegenbauerPoly g n).eval (Real.cos x)
lemma gegenbauerWave_def (g : ℝ) (n : ℕ) (x : ℝ) :
    gegenbauerWave g n x =
      Real.sin x ^ g * (Polynomial.orthonormalGegenbauerPoly g n).eval (Real.cos x) := by rfl

private lemma cos_injOn_Ioo : InjOn Real.cos (Ioo (0 : ℝ) Real.pi) :=
  Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self

private lemma cos_image_Ioo : Real.cos '' Ioo (0 : ℝ) Real.pi = Ioo (-1 : ℝ) 1 := by
  ext t
  refine ⟨?_, fun ht ↦ ⟨Real.arccos t,
    ⟨Real.arccos_pos.mpr ht.2, Real.arccos_lt_pi.mpr ht.1⟩,
    Real.cos_arccos ht.1.le ht.2.le⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨Real.cos_pi ▸ Real.strictAntiOn_cos (Ioo_subset_Icc_self hx) ⟨Real.pi_pos.le, le_rfl⟩
      hx.2,
    Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ (Ioo_subset_Icc_self hx)
      hx.1⟩

private lemma cos_hasDerivWithinAt_Ioo :
    ∀ x ∈ Ioo (0 : ℝ) Real.pi, HasDerivWithinAt Real.cos (-Real.sin x) (Ioo 0 Real.pi) x :=
  fun x _ ↦ (Real.hasDerivAt_cos x).hasDerivWithinAt

private lemma gegenbauerWave_eq_jacobi {g : ℝ} (hg : 1 < g) (n : ℕ) (x : ℝ) :
    gegenbauerWave g n x =
      Real.sin x ^ g *
        (Polynomial.orthonormalJacobiPoly (g - 1 / 2) (g - 1 / 2) n).eval (Real.cos x) := by
  rw [gegenbauerWave_def,
    Polynomial.orthonormalGegenbauerPoly_eq_orthonormalJacobiPoly (by linarith : 0 < g)]

private lemma gegenbauer_weight_sq {g : ℝ} (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) Real.pi) :
    (Real.sin x ^ g) ^ 2 =
      |-Real.sin x| * jacobiWeight (g - 1 / 2) (g - 1 / 2) (Real.cos x) := by
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hcos_mem : Real.cos x ∈ Ioo (-1 : ℝ) 1 := cos_image_Ioo ▸ ⟨x, hx, rfl⟩
  rw [abs_neg, abs_of_pos hsin, jacobiWeight_def,
    ← Real.mul_rpow (sub_nonneg.mpr hcos_mem.2.le) (by linarith [hcos_mem.1]),
    show (1 - Real.cos x) * (1 + Real.cos x) = Real.sin x ^ 2 by
      linarith [Real.sin_sq_add_cos_sq x],
    ← Real.rpow_natCast (Real.sin x) 2, ← Real.rpow_mul hsin.le,
    ← Real.rpow_natCast (Real.sin x ^ g) 2, ← Real.rpow_mul hsin.le]
  conv_rhs => lhs; rw [← Real.rpow_one (Real.sin x)]
  rw [← Real.rpow_add hsin]; congr 1; push_cast; ring

/-- Each Gegenbauer eigenfunction `gegenbauerWave g n` belongs to `L²((0, π))`. -/
theorem memLp_gegenbauerWave {g : ℝ} (hg : 1 < g) (n : ℕ) :
    MemLp (gegenbauerWave g n) 2 (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
  memLp_wave_cov (by linarith : -1 < g - 1 / 2) (by linarith : -1 < g - 1 / 2)
    Real.continuous_cos.measurable (Real.continuous_sin.measurable.pow_const g)
    cos_hasDerivWithinAt_Ioo cos_injOn_Ioo cos_image_Ioo
    (fun x hx ↦ gegenbauer_weight_sq x hx) (gegenbauerWave_eq_jacobi hg) n

/-- **Orthonormality of `gegenbauerWave g` on `(0, π)`** via `t = cos x`. -/
theorem integral_gegenbauerWave_mul_gegenbauerWave {g : ℝ} (hg : 1 < g) (m n : ℕ) :
    ∫ x in Ioo (0 : ℝ) Real.pi, gegenbauerWave g m x * gegenbauerWave g n x =
      if m = n then 1 else 0 :=
  integral_wave_mul_wave_cov (by linarith : -1 < g - 1 / 2) (by linarith : -1 < g - 1 / 2)
    cos_hasDerivWithinAt_Ioo cos_injOn_Ioo cos_image_Ioo
    (fun x hx ↦ gegenbauer_weight_sq x hx) (gegenbauerWave_eq_jacobi hg) m n

/-- The `n`-th Gegenbauer eigenfunction packaged in `L²((0, π); ℂ)`. -/
def gegenbauerWaveLp {g : ℝ} (hg : 1 < g) (n : ℕ) :
    Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
  ((memLp_gegenbauerWave hg n).ofReal (K := ℂ)).toLp _
lemma gegenbauerWaveLp_def {g : ℝ} (hg : 1 < g) (n : ℕ) :
    gegenbauerWaveLp hg n = ((memLp_gegenbauerWave hg n).ofReal (K := ℂ)).toLp _ := by rfl

lemma coeFn_gegenbauerWaveLp {g : ℝ} (hg : 1 < g) (n : ℕ) :
    ⇑(gegenbauerWaveLp hg n) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun x : ℝ ↦ ((gegenbauerWave g n x : ℝ) : ℂ) :=
  ((memLp_gegenbauerWave hg n).ofReal (K := ℂ)).coeFn_toLp

/-- Orthonormality of `gegenbauerWaveLp hg` in `Lp ℂ 2 (volume.restrict (Ioo 0 Real.pi))`. -/
theorem orthonormal_gegenbauerWaveLp {g : ℝ} (hg : 1 < g) :
    Orthonormal ℂ (gegenbauerWaveLp hg) :=
  orthonormal_waveLp_cov (coeFn_gegenbauerWaveLp hg)
    (integral_gegenbauerWave_mul_gegenbauerWave hg)

/-- **Completeness of `gegenbauerWaveLp` in `L²((0, π); ℂ)`**, lifted from
`Polynomial.jacobiHilbertBasis` / `Polynomial.gegenbauerHilbertBasis`. -/
theorem orthogonal_span_range_gegenbauerWaveLp_eq_bot {g : ℝ} (hg : 1 < g) :
    (Submodule.span ℂ (Set.range (gegenbauerWaveLp hg)))ᗮ = ⊥ :=
  orthogonal_span_range_waveLp_eq_bot_cov (by linarith : -1 < g - 1 / 2)
    (by linarith : -1 < g - 1 / 2) cos_hasDerivWithinAt_Ioo cos_injOn_Ioo cos_image_Ioo
    (fun x hx ↦ neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne')
    (fun t ht ↦ ⟨⟨Real.arccos_pos.mpr ht.2, Real.arccos_lt_pi.mpr ht.1⟩,
      Real.cos_arccos ht.1.le ht.2.le⟩)
    Real.continuous_arccos.measurable (Real.continuous_sin.measurable.pow_const g)
    (fun x hx ↦ Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) g)
    (fun x hx ↦ gegenbauer_weight_sq x hx) (gegenbauerWave_eq_jacobi hg)
    (memLp_gegenbauerWave hg) (coeFn_gegenbauerWaveLp hg)

/-- **Orthonormal Hilbert basis of `L²((0, π); ℂ)`** formed by the Gegenbauer eigenfunctions
`gegenbauerWave g n` for `1 < g`. -/
def gegenbauerWaveHilbertBasis {g : ℝ} (hg : 1 < g) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) Real.pi))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_gegenbauerWaveLp hg)
    (orthogonal_span_range_gegenbauerWaveLp_eq_bot hg)
lemma gegenbauerWaveHilbertBasis_def {g : ℝ} (hg : 1 < g) :
    gegenbauerWaveHilbertBasis hg =
      HilbertBasis.mkOfOrthogonalEqBot (orthonormal_gegenbauerWaveLp hg)
        (orthogonal_span_range_gegenbauerWaveLp_eq_bot hg) := by rfl

lemma coeFn_gegenbauerWaveHilbertBasis {g : ℝ} (hg : 1 < g) (n : ℕ) :
    ⇑(gegenbauerWaveHilbertBasis hg n) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun x : ℝ ↦ ((gegenbauerWave g n x : ℝ) : ℂ) := by
  have h : gegenbauerWaveHilbertBasis hg n = gegenbauerWaveLp hg n := by
    rw [gegenbauerWaveHilbertBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [h]; exact coeFn_gegenbauerWaveLp hg n

/-- **Gegenbauer Schrödinger eigenvalue equation** on `(0, π)`:
`-ψₙ''(x) + (g(g - 1)/sin² x - g²) ψₙ(x) = n(n + 2g) ψₙ(x)` for `x ∈ (0, π)`. -/
theorem gegenbauerWave_schrodinger_ode (g : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) Real.pi) :
    -deriv (deriv (gegenbauerWave g n)) x +
        (g * (g - 1) / Real.sin x ^ 2 - g ^ 2) * gegenbauerWave g n x =
      (n : ℝ) * ((n : ℝ) + 2 * g) * gegenbauerWave g n x := by
  let P := Polynomial.orthonormalGegenbauerPoly g n
  let w : ℝ → ℝ := fun y ↦ Real.sin y ^ g
  let L : ℝ → ℝ := fun y ↦ g * Real.cos y / Real.sin y
  let q : ℝ → ℝ := fun y ↦ P.eval (Real.cos y)
  let q₁ : ℝ → ℝ := fun y ↦ -Real.sin y * P.derivative.eval (Real.cos y)
  have hw_deriv : ∀ y ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt w (w y * L y) y := fun y hy ↦ by
    have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
    refine ((Real.hasDerivAt_rpow_const (p := g) (Or.inl hsin.ne')).comp y
      (Real.hasDerivAt_sin y)).congr_deriv ?_
    have hpow : Real.sin y ^ (g - 1) * Real.sin y = Real.sin y ^ g := by
      conv_lhs => rhs; rw [← Real.rpow_one (Real.sin y)]
      rw [← Real.rpow_add hsin (g - 1) 1, sub_add_cancel]
    dsimp only [w, L]; field_simp [hsin.ne']; linear_combination g * Real.cos y * hpow
  have hL_deriv : ∀ y ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt L (-g / Real.sin y ^ 2) y := fun y hy ↦ by
    have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
    refine (((Real.hasDerivAt_cos y).const_mul g).div
      (Real.hasDerivAt_sin y) hsin.ne').congr_deriv ?_
    rw [show g * (-Real.sin y) * Real.sin y - g * Real.cos y * Real.cos y = -g by
      linear_combination -g * Real.sin_sq_add_cos_sq y]
  have hq_deriv : ∀ y : ℝ, HasDerivAt q (q₁ y) y := fun y ↦
    ((P.hasDerivAt (Real.cos y)).comp y (Real.hasDerivAt_cos y)).congr_deriv
      (by dsimp only [q₁]; ring)
  have hq₁_deriv : ∀ y : ℝ, HasDerivAt q₁
      (-Real.cos y * P.derivative.eval (Real.cos y) +
        Real.sin y ^ 2 * P.derivative.derivative.eval (Real.cos y)) y := fun y ↦
    (((Real.hasDerivAt_sin y).neg).mul
      ((P.derivative.hasDerivAt (Real.cos y)).comp y (Real.hasDerivAt_cos y))).congr_deriv
      (by simp only [Function.comp_apply, Pi.neg_apply]; ring)
  have hev : deriv (gegenbauerWave g n) =ᶠ[𝓝 x] fun y ↦ w y * (L y * q y + q₁ y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [show gegenbauerWave g n = fun z ↦ w z * q z from funext (gegenbauerWave_def g n)]
    exact (((hw_deriv y hy).mul (hq_deriv y)).congr_deriv (by ring)).deriv
  have hd_prod : HasDerivAt (fun y ↦ w y * (L y * q y + q₁ y))
      ((w x * L x) * (L x * q x + q₁ x) +
        w x * ((L x * q₁ x + (-g / Real.sin x ^ 2) * q x) +
          (-Real.cos x * P.derivative.eval (Real.cos x) +
            Real.sin x ^ 2 * P.derivative.derivative.eval (Real.cos x)))) x :=
    ((hw_deriv x hx).mul (((hL_deriv x hx).mul (hq_deriv x)).add (hq₁_deriv x))).congr_deriv
      (by simp only [Pi.add_apply, Pi.mul_apply]; ring)
  have hd2 := (hd_prod.congr_of_eventuallyEq hev).deriv
  have hode := congrArg (eval (Real.cos x))
    (congrArg (C (Real.sqrt (Polynomial.gegenbauerNormSq g n))⁻¹ * ·)
      (Polynomial.gegenbauerPoly_ode ℝ g n))
  simp only [mul_zero, eval_mul, eval_C, eval_add, eval_sub, eval_pow, eval_X, eval_one,
    eval_zero] at hode
  have hode_P : (1 - Real.cos x ^ 2) * P.derivative.derivative.eval (Real.cos x) -
      (2 * g + 1) * Real.cos x * P.derivative.eval (Real.cos x) +
      (n : ℝ) * ((n : ℝ) + 2 * g) * P.eval (Real.cos x) = 0 := by
    simp only [P, Polynomial.orthonormalGegenbauerPoly_def, derivative_C_mul, eval_mul, eval_C]
      at hode ⊢; linear_combination hode
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hU_eq : L x ^ 2 + (-g / Real.sin x ^ 2) = g * (g - 1) / Real.sin x ^ 2 - g ^ 2 := by
    dsimp only [L]; field_simp [hsin.ne']; linear_combination g ^ 2 * Real.sin_sq_add_cos_sq x
  have hd2_eq : (w x * L x) * (L x * q x + q₁ x) +
      w x * ((L x * q₁ x + (-g / Real.sin x ^ 2) * q x) +
        (-Real.cos x * P.derivative.eval (Real.cos x) +
          Real.sin x ^ 2 * P.derivative.derivative.eval (Real.cos x))) =
      w x * ((L x ^ 2 + (-g / Real.sin x ^ 2)) * q x +
        ((1 - Real.cos x ^ 2) * P.derivative.derivative.eval (Real.cos x) -
          (2 * g + 1) * Real.cos x * P.derivative.eval (Real.cos x))) := by
    dsimp only [L, q₁]
    rw [show Real.sin x ^ 2 = 1 - Real.cos x ^ 2 by linear_combination Real.sin_sq_add_cos_sq x]
    field_simp [hsin.ne']; ring
  rw [hd2, hd2_eq, hU_eq, gegenbauerWave_def]
  change -(w x * ((g * (g - 1) / Real.sin x ^ 2 - g ^ 2) * q x + _)) + _ = _
  linear_combination -w x * hode_P

/-- Pointwise multiplication by `η(x) = cos x` on `gegenbauerWave g n` (`1 < g`). -/
theorem gegenbauerWave_eta_mul {g : ℝ} (hg : 1 < g) (n : ℕ) (x : ℝ) :
    Real.cos x * gegenbauerWave g n x =
      gegenbauerOff g n * gegenbauerWave g (n + 1) x +
        if n = 0 then 0 else gegenbauerOff g (n - 1) * gegenbauerWave g (n - 1) x := by
  have hα : -1 < g - 1 / 2 := by linarith
  rcases n with _ | m
  · have hrec := congrArg (eval (Real.cos x)) (Polynomial.X_mul_orthonormalJacobiPoly hα hα 0)
    simp only [↓reduceIte, add_zero, eval_add, eval_mul, eval_X, eval_C,
      orthonormalJacobiRecB_gegenbauer_eq hg 0, zero_mul,
      orthonormalJacobiRecA_gegenbauer_eq hg 0] at hrec
    simp only [↓reduceIte, add_zero, gegenbauerWave_eq_jacobi hg]
    linear_combination Real.sin x ^ g * hrec
  · have hrec := congrArg (eval (Real.cos x))
      (Polynomial.X_mul_orthonormalJacobiPoly hα hα (m + 1))
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_add, eval_mul, eval_X,
      eval_C, orthonormalJacobiRecB_gegenbauer_eq hg (m + 1), zero_mul, add_zero,
      orthonormalJacobiRecA_gegenbauer_eq hg (m + 1),
      orthonormalJacobiRecA_gegenbauer_eq hg m] at hrec
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gegenbauerWave_eq_jacobi hg]
    linear_combination Real.sin x ^ g * hrec

/-- Exact tridiagonal matrix elements of `η(x) = cos x` in the Gegenbauer basis on `(0, π)`. -/
theorem gegenbauerWave_eta_matrix_element {g : ℝ} (hg : 1 < g) (m n : ℕ) :
    ∫ x in Ioo (0 : ℝ) Real.pi, gegenbauerWave g m x * (Real.cos x * gegenbauerWave g n x) =
      if m = n + 1 then gegenbauerOff g n
      else if n = m + 1 then gegenbauerOff g m
      else 0 := by
  have h := eta_matrix_element_tridiag_cov Real.cos gegenbauerB (gegenbauerOff g) m n
    (fun k ↦ integrableOn_wave_mul_cov (by linarith : -1 < g - 1 / 2)
      (by linarith : -1 < g - 1 / 2) cos_hasDerivWithinAt_Ioo cos_injOn_Ioo cos_image_Ioo
      (fun x hx ↦ gegenbauer_weight_sq x hx) (gegenbauerWave_eq_jacobi hg) m k)
    (fun k ↦ integral_gegenbauerWave_mul_gegenbauerWave hg m k)
    (fun k x ↦ by rw [gegenbauerWave_eta_mul hg k x, gegenbauerB_def, zero_mul, add_zero])
  rw [h, gegenbauerB_def]; split_ifs <;> first | omega | rfl

/-- Complex `L²((0, π))` matrix-element correspondence between `cos x * ψₙ` in
`gegenbauerWaveHilbertBasis hg` and `coreMat (tridiagCore gegenbauerB (gegenbauerOff g))`. -/
theorem gegenbauer_eta_matrix_element_eq_coreMat {g : ℝ} (hg : 1 < g) (m n : ℕ) :
    (∫ x in Ioo (0 : ℝ) Real.pi,
        starRingEnd ℂ ((gegenbauerWaveHilbertBasis hg m) x) *
          (((Real.cos x : ℝ) : ℂ) * (gegenbauerWaveHilbertBasis hg n) x)) =
      coreMat (tridiagCore gegenbauerB (gegenbauerOff g)) m n :=
  eta_matrix_element_eq_coreMat_cov (gegenbauerWaveHilbertBasis hg)
    (coeFn_gegenbauerWaveHilbertBasis hg) Real.cos gegenbauerB (gegenbauerOff g) m n
    (by rw [gegenbauerWave_eta_matrix_element hg m n, gegenbauerB_def]
        split_ifs <;> first | omega | rfl)

/-- **Exact Gegenbauer Wightman Krylov moments (`main.tex:1732-1744`, `\eqref{mainthb}`)** for
`1 < g` and `0 < β`, wired to `L²((0, π))` (`gegenbauerU`, `gegenbauerEta`). -/
theorem krylovMoment_gegenbauer {g β : ℝ} (hg : 1 < g) (hβ : 0 < β) :
    let e := gegenbauerWaveHilbertBasis hg
    let E := gegenbauerE g
    let η_core := tridiagCore gegenbauerB (gegenbauerOff g)
    let η_phys := tridiagVec e gegenbauerB (gegenbauerOff g)
    let H_core := diagCore fun k ↦ (E k : ℂ)
    let Z := boltzmannZ β E
    let R0 : ℝ[X] := C 4 * (X + C (g ^ 2)) - 1
    let R1 : ℝ[X] := C 2
    0 < Z ∧ 0 < Z * coreWightmanNormSq β E Z η_core ∧
    (∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) Real.pi,
      -deriv (deriv (gegenbauerWave g n)) x + gegenbauerU g x * gegenbauerWave g n x =
        E n * gegenbauerWave g n x) ∧
    (∀ n : ℕ, ⇑(η_phys n) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun x : ℝ ↦ ((gegenbauerEta x * gegenbauerWave g n x : ℝ) : ℂ)) ∧
    (∀ m n : ℕ,
      (∫ x in Ioo (0 : ℝ) Real.pi,
          starRingEnd ℂ ((e m) x) * (((gegenbauerEta x : ℝ) : ℂ) * (e n) x)) =
        ⟪e m, η_phys n⟫_ℂ ∧
      ⟪e m, η_phys n⟫_ℂ = coreMat η_core m n) ∧
    coreLiouvillePow H_core 2 η_core =
      η_core ∘ₗ Polynomial.aeval H_core R0 +
        coreLiouville H_core η_core ∘ₗ Polynomial.aeval H_core R1 ∧
    (Z * coreWightmanNormSq β E Z η_core =
      2 * ∑' n : ℕ, Real.exp (-β * (E n + E (n + 1)) / 2) *
        (gegenbauerA g n * gegenbauerC g (n + 1))) ∧
    (∀ m : ℕ, 1 ≤ m →
      coreWightmanMoment β E Z H_core η_core (2 * m) =
        (2 / (Z * coreWightmanNormSq β E Z η_core)) *
          ∑' n : ℕ, Real.exp (-β * ((n : ℝ) * ((n : ℝ) + 2 * g) +
              ((n : ℝ) + 1) * ((n : ℝ) + 1 + 2 * g)) / 2) *
            (((n : ℝ) + 1) * ((n : ℝ) + 2 * g) / (4 * ((n : ℝ) + g) * ((n : ℝ) + g + 1))) *
            (2 * ((n : ℝ) + g) + 1) ^ (2 * m) ∧
      coreWightmanMoment β E Z H_core η_core (2 * m - 1) = 0) ∧
    (∃ hM_eta : Summable fun p : ℕ × ℕ ↦
        Real.exp (-β * (E p.1 + E p.2) / 2) * ‖coreMat η_core p.1 p.2‖ ^ 2,
      let D_eta := boltzmannMatrixHS e β E (coreMat η_core) hM_eta
      D_eta.IsHilbertSchmidt ∧
      Z * coreWightmanNormSq β E Z η_core =
        (ContinuousLinearMap.adjoint D_eta ∘L D_eta).operatorTrace.re ∧
      ∀ l n : ℕ, ⟪e l, D_eta (e n)⟫_ℂ =
        ((Real.exp (-β * (E l + E n) / 4) : ℝ) : ℂ) * ⟪e l, η_phys n⟫_ℂ) := by
  intro e E η_core η_phys H_core Z R0 R1
  have hE_lb : ∀ n : ℕ, (n : ℝ) ≤ E n := fun n ↦ by
    dsimp only [E]; rw [gegenbauerE_def]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hE_mono : ∀ n : ℕ, E n ≤ E (n + 1) := fun n ↦ by
    dsimp only [E]; rw [gegenbauerE_def, gegenbauerE_def]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hAC_nn : ∀ n : ℕ, 0 ≤ gegenbauerA g n * gegenbauerC g (n + 1) := fun n ↦ by
    rw [gegenbauerA_def, gegenbauerC_def]; push_cast
    have : 0 < (n : ℝ) + 1 + 2 * g - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    positivity
  have hAC_le : ∀ n : ℕ, gegenbauerA g n * gegenbauerC g (n + 1) ≤ 1 := fun n ↦ by
    rw [gegenbauerA_def, gegenbauerC_def]; push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hA : ((n : ℝ) + 1) / (2 * ((n : ℝ) + g)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    have hC : ((n : ℝ) + 1 + 2 * g - 1) / (2 * ((n : ℝ) + 1 + g)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    have : 0 < (n : ℝ) + 1 + 2 * g - 1 := by linarith
    exact (mul_le_mul hA hC (by positivity) zero_le_one).trans_eq (one_mul 1)
  have hE_sum := summable_exp_neg_quad_bound hβ hE_lb
  have hB_sum : Summable fun n : ℕ ↦ Real.exp (-β * E n) * gegenbauerB n ^ 2 := by
    simp [gegenbauerB_def]
  have hAC_sum : ∀ k : ℕ, Summable fun n : ℕ ↦
      Real.exp (-β * (E n + E (n + 1)) / 2) * (gegenbauerA g n * gegenbauerC g (n + 1)) *
        (2 * ((n : ℝ) + g) + 1) ^ (2 * k) := fun k ↦
    summable_exp_neg_quad_mul_pow hβ hE_lb hE_mono hAC_nn hAC_le (M := 2 * g + 1)
      (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun n ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) n]) k
  have hη_phys : ∀ l n : ℕ, ⟪e l, η_phys n⟫_ℂ = coreMat η_core l n :=
    inner_basis_tridiagVec e gegenbauerB (gegenbauerOff g)
  have hex := krylovMoment_wightman_exact e η_phys (E := E) (B := gegenbauerB)
    (off := gegenbauerOff g) (A := gegenbauerA g) (C := gegenbauerC g)
    (ap := fun n ↦ 2 * ((n : ℝ) + g) + 1) (am := fun n ↦ -(2 * (n : ℝ) + 2 * g - 1))
    (R0 := R0) (R1 := R1) (Rm1 := 0) hη_phys
    ⟨0, Or.inr (by
      rw [gegenbauerOff_def, gegenbauerA_def, gegenbauerC_def]; push_cast
      rw [show (1 : ℝ) + 2 * g - 1 = 2 * g by ring]; positivity)⟩
    (gegenbauerOff_sq hg) (fun n ↦ by simp only [R1, eval_C]; ring)
    (fun n ↦ by simp only [R0, E, gegenbauerE_def, eval_sub, eval_mul, eval_add, eval_C, eval_X,
      eval_one]; ring)
    (fun n ↦ by simp only [E, gegenbauerE_def]; push_cast; ring)
    (fun n hn ↦ by simp only [E, gegenbauerE_def]; rw [Nat.cast_sub hn]; push_cast; ring)
    (fun n ↦ by push_cast; ring) (fun n ↦ by simp [gegenbauerB_def]) hE_sum hB_sum hAC_sum
  rcases hex with ⟨hM_eta, _, hZ_pos, _, hD_hs, _, hD_phys, _, hL_all, ⟨hZ_tr, hZ_norm⟩,
    hmom_all⟩
  have htwocom : coreLiouvillePow H_core 2 η_core =
      η_core ∘ₗ Polynomial.aeval H_core R0 +
        coreLiouville H_core η_core ∘ₗ Polynomial.aeval H_core R1 := by
    have h := hL_all 2
    simp only [commPolyA_two, commPolyB_two, commPolyC_two, map_zero, add_zero] at h; exact h
  have hZ_norm_eq : Z * coreWightmanNormSq β E Z η_core =
      2 * ∑' n : ℕ, Real.exp (-β * (E n + E (n + 1)) / 2) *
        (gegenbauerA g n * gegenbauerC g (n + 1)) := by
    have hAC0 := hAC_sum 0; simp only [mul_zero, pow_zero, mul_one] at hAC0
    rw [hZ_norm, ← hAC0.tsum_mul_left]
    exact tsum_congr fun n ↦ by simp only [gegenbauerB_def]; ring
  have hZ_norm_pos : 0 < Z * coreWightmanNormSq β E Z η_core := by
    have hAC0 := hAC_sum 0; simp only [mul_zero, pow_zero, mul_one] at hAC0
    have hA0 : 0 < gegenbauerA g 0 := by rw [gegenbauerA_def]; positivity
    have hC1 : 0 < gegenbauerC g 1 := by
      rw [gegenbauerC_def]; push_cast; rw [show (1 : ℝ) + 2 * g - 1 = 2 * g by ring]; positivity
    rw [hZ_norm_eq]
    exact mul_pos two_pos (lt_of_lt_of_le (mul_pos (Real.exp_pos _) (mul_pos hA0 hC1))
      (hAC0.le_tsum 0 fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (hAC_nn _)))
  refine ⟨hZ_pos, hZ_norm_pos,
    fun n x hx ↦ by
      dsimp only [E]; rw [gegenbauerU_def, gegenbauerE_def]
      exact gegenbauerWave_schrodinger_ode g n hx,
    tridiagVec_Lp_ae_eq e (coeFn_gegenbauerWaveHilbertBasis hg) gegenbauerEta
      gegenbauerB (gegenbauerOff g) fun k x ↦ by
      rw [gegenbauerEta_def, gegenbauerB_def, zero_mul, add_zero, gegenbauerWave_eta_mul hg k x],
    fun m n ↦ ⟨by simp only [gegenbauerEta_def]
                  rw [gegenbauer_eta_matrix_element_eq_coreMat hg m n, hη_phys m n], hη_phys m n⟩,
    htwocom, hZ_norm_eq, fun m hm ↦ ?_, ⟨hM_eta, hD_hs, hZ_tr, hD_phys⟩⟩
  obtain ⟨_, heven, _, hodd⟩ := hmom_all m hm; refine ⟨?_, hodd⟩
  rw [heven]; congr 1; refine tsum_congr fun n ↦ ?_
  dsimp only [E]
  rw [gegenbauerE_def, gegenbauerE_def, gegenbauerA_def, gegenbauerC_def, div_mul_div_comm]
  have hd1 : (n : ℝ) + g ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd2 : (n : ℝ) + g + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [show ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 2 * g - 1) /
      (2 * ((n : ℝ) + g) * (2 * (((n + 1 : ℕ) : ℝ) + g))) =
    ((n : ℝ) + 1) * ((n : ℝ) + 2 * g) / (4 * ((n : ℝ) + g) * ((n : ℝ) + g + 1)) by
      push_cast; field_simp [hd1, hd2]; ring]
  push_cast; ring_nf

end GegenbauerSystem

section JacobiSystem

/-- Jacobi trigonometric potential
`U(x) = g(g - 1) / sin² x + h(h - 1) / cos² x - (g + h)²` on `(0, π/2)`. -/
def jacobiU (g h x : ℝ) : ℝ :=
  g * (g - 1) / Real.sin x ^ 2 + h * (h - 1) / Real.cos x ^ 2 - (g + h) ^ 2
lemma jacobiU_def (g h x : ℝ) :
    jacobiU g h x =
      g * (g - 1) / Real.sin x ^ 2 + h * (h - 1) / Real.cos x ^ 2 - (g + h) ^ 2 := by rfl
/-- Jacobi sinusoidal coordinate `η(x) = cos(2x)`. -/
def jacobiEta (x : ℝ) : ℝ := Real.cos (2 * x)
lemma jacobiEta_def (x : ℝ) : jacobiEta x = Real.cos (2 * x) := by rfl
/-- Jacobi energy eigenvalue `E(n) = 4n(n + g + h)`. -/
def jacobiE (g h : ℝ) (n : ℕ) : ℝ := 4 * (n : ℝ) * ((n : ℝ) + g + h)
lemma jacobiE_def (g h : ℝ) (n : ℕ) : jacobiE g h n = 4 * (n : ℝ) * ((n : ℝ) + g + h) := by rfl
/-- Jacobi forward three-term coefficient
`A_n = 2(n + 1)(n + g + h) / ((2n + g + h)(2n + g + h + 1))`. -/
def jacobiA (g h : ℝ) (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + 1) * ((n : ℝ) + g + h) /
    ((2 * (n : ℝ) + g + h) * (2 * (n : ℝ) + g + h + 1))
lemma jacobiA_def (g h : ℝ) (n : ℕ) :
    jacobiA g h n = 2 * ((n : ℝ) + 1) * ((n : ℝ) + g + h) /
      ((2 * (n : ℝ) + g + h) * (2 * (n : ℝ) + g + h + 1)) := by rfl
/-- Jacobi diagonal three-term coefficient
`B_n = (h - g)(g + h - 1) / ((2n + g + h - 1)(2n + g + h + 1))`. -/
def jacobiB (g h : ℝ) (n : ℕ) : ℝ :=
  (h - g) * (g + h - 1) / ((2 * (n : ℝ) + g + h - 1) * (2 * (n : ℝ) + g + h + 1))
lemma jacobiB_def (g h : ℝ) (n : ℕ) :
    jacobiB g h n =
      (h - g) * (g + h - 1) / ((2 * (n : ℝ) + g + h - 1) * (2 * (n : ℝ) + g + h + 1)) := by rfl
/-- Jacobi backward three-term coefficient
`C_n = 2(n + g - 1/2)(n + h - 1/2) / ((2n + g + h - 1)(2n + g + h))`. -/
def jacobiC (g h : ℝ) (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + g - 1 / 2) * ((n : ℝ) + h - 1 / 2) /
    ((2 * (n : ℝ) + g + h - 1) * (2 * (n : ℝ) + g + h))
lemma jacobiC_def (g h : ℝ) (n : ℕ) :
    jacobiC g h n = 2 * ((n : ℝ) + g - 1 / 2) * ((n : ℝ) + h - 1 / 2) /
      ((2 * (n : ℝ) + g + h - 1) * (2 * (n : ℝ) + g + h)) := by rfl
/-- Symmetric off-diagonal matrix element `off_n = √(A_n C_{n+1})` for Jacobi. -/
def jacobiOff (g h : ℝ) (n : ℕ) : ℝ := Real.sqrt (jacobiA g h n * jacobiC g h (n + 1))
lemma jacobiOff_def (g h : ℝ) (n : ℕ) :
    jacobiOff g h n = Real.sqrt (jacobiA g h n * jacobiC g h (n + 1)) := by rfl
private lemma jacobiOff_sq {g h : ℝ} (hg : 1 < g) (hh : 1 < h) (n : ℕ) :
    jacobiOff g h n ^ 2 = jacobiA g h n * jacobiC g h (n + 1) := by
  rw [jacobiOff_def, Real.sq_sqrt]; rw [jacobiA_def, jacobiC_def]; push_cast
  have h1 : 0 < (n : ℝ) + 1 + g - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : 0 < (n : ℝ) + 1 + h - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h3 : 0 < 2 * ((n : ℝ) + 1) + g + h - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  positivity
/-- Exact bridge from `orthonormalJacobiRecA (g - 1 / 2) (h - 1 / 2) (n + 1)` to
`A_n C_{n+1}` for `1 < g` and `1 < h`. -/
theorem orthonormalJacobiRecA_jacobi_sq {g h : ℝ} (hg : 1 < g) (hh : 1 < h) (n : ℕ) :
    Polynomial.orthonormalJacobiRecA (g - 1 / 2) (h - 1 / 2) (n + 1) ^ 2 =
      jacobiA g h n * jacobiC g h (n + 1) := by
  have hα : -1 < g - 1 / 2 := by linarith
  have hγ : -1 < h - 1 / 2 := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Polynomial.orthonormalJacobiRecA_eq hα hγ (Nat.succ_pos n) (Or.inr (by linarith)),
    mul_pow, div_pow, Real.sq_sqrt (by
      have h1 : 0 < 2 * ((n + 1 : ℕ) : ℝ) + (g - 1 / 2) + (h - 1 / 2) - 1 := by
        push_cast; linarith
      have h2 : 0 < 2 * ((n + 1 : ℕ) : ℝ) + (g - 1 / 2) + (h - 1 / 2) + 1 := by
        push_cast; linarith
      have h3 : 0 ≤ ((n + 1 : ℕ) : ℝ) + (g - 1 / 2) + (h - 1 / 2) := by push_cast; linarith
      have h4 : 0 ≤ ((n + 1 : ℕ) : ℝ) + (g - 1 / 2) := by push_cast; linarith
      have h5 : 0 ≤ ((n + 1 : ℕ) : ℝ) + (h - 1 / 2) := by push_cast; linarith
      positivity), jacobiA_def, jacobiC_def]
  push_cast
  have hd1 : 2 * (n : ℝ) + g + h ≠ 0 := by linarith
  have hd2 : 2 * (n : ℝ) + g + h + 1 ≠ 0 := by linarith
  have hd3 : 2 * (n : ℝ) + g + h + 2 ≠ 0 := by linarith
  rw [show 2 * ((n : ℝ) + 1) + (g - 1 / 2) + (h - 1 / 2) = 2 * (n : ℝ) + g + h + 1 by ring,
    show 2 * (n : ℝ) + g + h + 1 - 1 = 2 * (n : ℝ) + g + h by ring,
    show 2 * (n : ℝ) + g + h + 1 + 1 = 2 * (n : ℝ) + g + h + 2 by ring,
    show 2 * ((n : ℝ) + 1) + g + h - 1 = 2 * (n : ℝ) + g + h + 1 by ring,
    show 2 * ((n : ℝ) + 1) + g + h = 2 * (n : ℝ) + g + h + 2 by ring]
  field_simp [hd1, hd2, hd3]; ring

/-- Identification `orthonormalJacobiRecA (g - 1 / 2) (h - 1 / 2) (n + 1) = jacobiOff g h n`. -/
theorem orthonormalJacobiRecA_jacobi_eq {g h : ℝ} (hg : 1 < g) (hh : 1 < h) (n : ℕ) :
    Polynomial.orthonormalJacobiRecA (g - 1 / 2) (h - 1 / 2) (n + 1) = jacobiOff g h n := by
  have hpos := Polynomial.orthonormalJacobiRecA_pos (α := g - 1 / 2) (β := h - 1 / 2)
    (by linarith) (by linarith) (Nat.succ_pos n)
  rw [jacobiOff_def, ← orthonormalJacobiRecA_jacobi_sq hg hh n, Real.sqrt_sq hpos.le]

/-- Identification `orthonormalJacobiRecB (g - 1 / 2) (h - 1 / 2) n = jacobiB g h n`. -/
theorem orthonormalJacobiRecB_jacobi_eq {g h : ℝ} (hg : 1 < g) (hh : 1 < h) (n : ℕ) :
    Polynomial.orthonormalJacobiRecB (g - 1 / 2) (h - 1 / 2) n = jacobiB g h n := by
  have hα : -1 < g - 1 / 2 := by linarith
  have hγ : -1 < h - 1 / 2 := by linarith
  rw [jacobiB_def]
  rcases n with _ | m
  · rw [Polynomial.orthonormalJacobiRecB_zero hα hγ]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    have hd1 : g + h - 1 ≠ 0 := by linarith
    have hd2 : g + h + 1 ≠ 0 := by linarith
    rw [show (h - 1 / 2) - (g - 1 / 2) = h - g by ring,
      show (g - 1 / 2) + (h - 1 / 2) + 2 = g + h + 1 by ring]
    field_simp [hd1, hd2]
  · rw [Polynomial.orthonormalJacobiRecB_eq hα hγ (Nat.succ_pos m)]; push_cast
    have hd1 : 2 * ((m : ℝ) + 1) + g + h - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd2 : 2 * ((m : ℝ) + 1) + g + h + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show 2 * ((m : ℝ) + 1) + (g - 1 / 2) + (h - 1 / 2) + 2 =
        2 * ((m : ℝ) + 1) + g + h + 1 by ring,
      show 2 * ((m : ℝ) + 1) + (g - 1 / 2) + (h - 1 / 2) =
        2 * ((m : ℝ) + 1) + g + h - 1 by ring]
    field_simp [hd1, hd2]; ring

/-- Jacobi trigonometric eigenfunction
`ψₙ(x) = √(2^(g+h+1)) (sin x)^g (cos x)^h p_n^{(g-1/2, h-1/2)}(cos 2x)` on `(0, π/2)`. -/
def jacobiWave (g h : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 ^ (g + h + 1)) * Real.sin x ^ g * Real.cos x ^ h *
    (Polynomial.orthonormalJacobiPoly (g - 1 / 2) (h - 1 / 2) n).eval (Real.cos (2 * x))
lemma jacobiWave_def (g h : ℝ) (n : ℕ) (x : ℝ) :
    jacobiWave g h n x =
      Real.sqrt (2 ^ (g + h + 1)) * Real.sin x ^ g * Real.cos x ^ h *
        (Polynomial.orthonormalJacobiPoly (g - 1 / 2) (h - 1 / 2) n).eval
          (Real.cos (2 * x)) := by rfl

private lemma cos_two_mul_injOn_Ioo :
    InjOn (fun x : ℝ ↦ Real.cos (2 * x)) (Ioo (0 : ℝ) (Real.pi / 2)) := fun x hx y hy hxy ↦ by
  have hx2 : 2 * x ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy2 : 2 * y ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  linarith [cos_injOn_Ioo hx2 hy2 hxy]

private lemma cos_two_mul_image_Ioo :
    (fun x : ℝ ↦ Real.cos (2 * x)) '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (-1 : ℝ) 1 := by
  ext t
  refine ⟨?_, fun ht ↦ ⟨Real.arccos t / 2,
    ⟨by linarith [Real.arccos_pos.mpr ht.2], by linarith [Real.arccos_lt_pi.mpr ht.1]⟩,
    by dsimp only; rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos ht.1.le ht.2.le]⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact cos_image_Ioo ▸ ⟨2 * x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩

private lemma cos_two_mul_hasDerivWithinAt_Ioo :
    ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt (fun y : ℝ ↦ Real.cos (2 * y)) (-2 * Real.sin (2 * x))
        (Ioo 0 (Real.pi / 2)) x := fun x _ ↦
  (((Real.hasDerivAt_cos (2 * x)).comp x
    ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)).hasDerivWithinAt

private lemma sin_pos_of_mem_Ioo_half_pi {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])

private lemma cos_pos_of_mem_Ioo_half_pi {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩

private lemma jacobi_weight_sq {g h : ℝ} (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    (Real.sqrt (2 ^ (g + h + 1)) * Real.sin x ^ g * Real.cos x ^ h) ^ 2 =
      |-2 * Real.sin (2 * x)| * jacobiWeight (g - 1 / 2) (h - 1 / 2) (Real.cos (2 * x)) := by
  have hsin := sin_pos_of_mem_Ioo_half_pi hx; have hcos := cos_pos_of_mem_Ioo_half_pi hx
  have hsin2 : 0 < Real.sin (2 * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have h1m : 1 - Real.cos (2 * x) = 2 * Real.sin x ^ 2 := by
    rw [Real.cos_two_mul]; linear_combination -2 * Real.sin_sq_add_cos_sq x
  have h1p : 1 + Real.cos (2 * x) = 2 * Real.cos x ^ 2 := by rw [Real.cos_two_mul]; ring
  have hrpow_s : (2 * Real.sin x ^ 2) ^ (g - 1 / 2) =
      2 ^ (g - 1 / 2) * Real.sin x ^ (2 * g - 1) := by
    rw [Real.mul_rpow two_pos.le (sq_nonneg _), ← Real.rpow_natCast (Real.sin x) 2,
      ← Real.rpow_mul hsin.le]; congr 2; push_cast; ring
  have hrpow_c : (2 * Real.cos x ^ 2) ^ (h - 1 / 2) =
      2 ^ (h - 1 / 2) * Real.cos x ^ (2 * h - 1) := by
    rw [Real.mul_rpow two_pos.le (sq_nonneg _), ← Real.rpow_natCast (Real.cos x) 2,
      ← Real.rpow_mul hcos.le]; congr 2; push_cast; ring
  have h2_comb : (4 : ℝ) * (2 ^ (g - 1 / 2) * 2 ^ (h - 1 / 2)) = 2 ^ (g + h + 1) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos,
      ← Real.rpow_add two_pos]; congr 1; ring
  have hs_comb : Real.sin x * Real.sin x ^ (2 * g - 1) = (Real.sin x ^ g) ^ 2 := by
    conv_lhs => lhs; rw [← Real.rpow_one (Real.sin x)]
    rw [← Real.rpow_add hsin 1 (2 * g - 1),
      ← Real.rpow_natCast (Real.sin x ^ g) 2, ← Real.rpow_mul hsin.le]; congr 1; push_cast; ring
  have hc_comb : Real.cos x * Real.cos x ^ (2 * h - 1) = (Real.cos x ^ h) ^ 2 := by
    conv_lhs => lhs; rw [← Real.rpow_one (Real.cos x)]
    rw [← Real.rpow_add hcos 1 (2 * h - 1),
      ← Real.rpow_natCast (Real.cos x ^ h) 2, ← Real.rpow_mul hcos.le]; congr 1; push_cast; ring
  rw [show -2 * Real.sin (2 * x) = -(2 * Real.sin (2 * x)) by ring, abs_neg,
    abs_of_pos (mul_pos two_pos hsin2), Real.sin_two_mul, jacobiWeight_def, h1m, h1p, hrpow_s,
    hrpow_c, mul_pow, mul_pow, Real.sq_sqrt (Real.rpow_pos_of_pos two_pos _).le, ← h2_comb,
    ← hs_comb, ← hc_comb]; ring

/-- Each Jacobi eigenfunction `jacobiWave g h n` belongs to `L²((0, π/2))`. -/
theorem memLp_jacobiWave {g h : ℝ} (hg : 1 < g) (hh : 1 < h) (n : ℕ) :
    MemLp (jacobiWave g h n) 2 (volume.restrict (Ioo (0 : ℝ) (Real.pi / 2))) :=
  memLp_wave_cov (by linarith : -1 < g - 1 / 2) (by linarith : -1 < h - 1 / 2)
    (phi := fun x : ℝ ↦ Real.cos (2 * x))
    (w := fun x : ℝ ↦ Real.sqrt (2 ^ (g + h + 1)) * Real.sin x ^ g * Real.cos x ^ h)
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
    ((measurable_const.mul (Real.continuous_sin.measurable.pow_const g)).mul
      (Real.continuous_cos.measurable.pow_const h))
    cos_two_mul_hasDerivWithinAt_Ioo cos_two_mul_injOn_Ioo cos_two_mul_image_Ioo
    (fun x hx ↦ jacobi_weight_sq x hx) (fun m x ↦ by rw [jacobiWave_def]) n

/-- **Orthonormality of `jacobiWave g h` on `(0, π/2)`** via `t = cos(2x)`. -/
theorem integral_jacobiWave_mul_jacobiWave {g h : ℝ} (hg : 1 < g) (hh : 1 < h) (m n : ℕ) :
    ∫ x in Ioo (0 : ℝ) (Real.pi / 2), jacobiWave g h m x * jacobiWave g h n x =
      if m = n then 1 else 0 :=
  integral_wave_mul_wave_cov (by linarith : -1 < g - 1 / 2) (by linarith : -1 < h - 1 / 2)
    (phi := fun x : ℝ ↦ Real.cos (2 * x))
    (w := fun x : ℝ ↦ Real.sqrt (2 ^ (g + h + 1)) * Real.sin x ^ g * Real.cos x ^ h)
    cos_two_mul_hasDerivWithinAt_Ioo cos_two_mul_injOn_Ioo cos_two_mul_image_Ioo
    (fun x hx ↦ jacobi_weight_sq x hx) (fun k x ↦ by rw [jacobiWave_def]) m n

/-- The `n`-th Jacobi eigenfunction packaged in `L²((0, π/2); ℂ)`. -/
def jacobiWaveLp {g h : ℝ} (hg : 1 < g) (hh : 1 < h) (n : ℕ) :
    Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) (Real.pi / 2))) :=
  ((memLp_jacobiWave hg hh n).ofReal (K := ℂ)).toLp _
lemma jacobiWaveLp_def {g h : ℝ} (hg : 1 < g) (hh : 1 < h) (n : ℕ) :
    jacobiWaveLp hg hh n = ((memLp_jacobiWave hg hh n).ofReal (K := ℂ)).toLp _ := by rfl

lemma coeFn_jacobiWaveLp {g h : ℝ} (hg : 1 < g) (hh : 1 < h) (n : ℕ) :
    ⇑(jacobiWaveLp hg hh n) =ᵐ[volume.restrict (Ioo (0 : ℝ) (Real.pi / 2))]
      fun x : ℝ ↦ ((jacobiWave g h n x : ℝ) : ℂ) :=
  ((memLp_jacobiWave hg hh n).ofReal (K := ℂ)).coeFn_toLp

/-- Orthonormality of `jacobiWaveLp hg hh` in `Lp ℂ 2 (volume.restrict (Ioo 0 (Real.pi / 2)))`.
-/
theorem orthonormal_jacobiWaveLp {g h : ℝ} (hg : 1 < g) (hh : 1 < h) :
    Orthonormal ℂ (jacobiWaveLp hg hh) :=
  orthonormal_waveLp_cov (coeFn_jacobiWaveLp hg hh)
    (integral_jacobiWave_mul_jacobiWave hg hh)

/-- **Completeness of `jacobiWaveLp` in `L²((0, π/2); ℂ)`**, lifted from
`Polynomial.jacobiHilbertBasis`. -/
theorem orthogonal_span_range_jacobiWaveLp_eq_bot {g h : ℝ} (hg : 1 < g) (hh : 1 < h) :
    (Submodule.span ℂ (Set.range (jacobiWaveLp hg hh)))ᗮ = ⊥ :=
  orthogonal_span_range_waveLp_eq_bot_cov (by linarith : -1 < g - 1 / 2)
    (by linarith : -1 < h - 1 / 2)
    (phi := fun x : ℝ ↦ Real.cos (2 * x))
    (w := fun x : ℝ ↦ Real.sqrt (2 ^ (g + h + 1)) * Real.sin x ^ g * Real.cos x ^ h)
    cos_two_mul_hasDerivWithinAt_Ioo cos_two_mul_injOn_Ioo cos_two_mul_image_Ioo
    (fun x hx ↦ mul_ne_zero (by norm_num)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne')
    (fun t ht ↦ ⟨⟨by linarith [Real.arccos_pos.mpr ht.2],
      by linarith [Real.arccos_lt_pi.mpr ht.1]⟩,
      by rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos ht.1.le ht.2.le]⟩)
    (Real.continuous_arccos.div_const 2).measurable
    ((measurable_const.mul (Real.continuous_sin.measurable.pow_const g)).mul
      (Real.continuous_cos.measurable.pow_const h))
    (fun x hx ↦ mul_pos
      (mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos two_pos _))
        (Real.rpow_pos_of_pos (sin_pos_of_mem_Ioo_half_pi hx) g))
      (Real.rpow_pos_of_pos (cos_pos_of_mem_Ioo_half_pi hx) h))
    (fun x hx ↦ jacobi_weight_sq x hx) (fun m x ↦ by rw [jacobiWave_def])
    (memLp_jacobiWave hg hh) (coeFn_jacobiWaveLp hg hh)

/-- **Orthonormal Hilbert basis of `L²((0, π/2); ℂ)`** formed by the Jacobi eigenfunctions
`jacobiWave g h n` for `1 < g` and `1 < h`. -/
def jacobiWaveHilbertBasis {g h : ℝ} (hg : 1 < g) (hh : 1 < h) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) (Real.pi / 2)))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_jacobiWaveLp hg hh)
    (orthogonal_span_range_jacobiWaveLp_eq_bot hg hh)
lemma jacobiWaveHilbertBasis_def {g h : ℝ} (hg : 1 < g) (hh : 1 < h) :
    jacobiWaveHilbertBasis hg hh =
      HilbertBasis.mkOfOrthogonalEqBot (orthonormal_jacobiWaveLp hg hh)
        (orthogonal_span_range_jacobiWaveLp_eq_bot hg hh) := by rfl

lemma coeFn_jacobiWaveHilbertBasis {g h : ℝ} (hg : 1 < g) (hh : 1 < h) (n : ℕ) :
    ⇑(jacobiWaveHilbertBasis hg hh n) =ᵐ[volume.restrict (Ioo (0 : ℝ) (Real.pi / 2))]
      fun x : ℝ ↦ ((jacobiWave g h n x : ℝ) : ℂ) := by
  have h : jacobiWaveHilbertBasis hg hh n = jacobiWaveLp hg hh n := by
    rw [jacobiWaveHilbertBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [h]; exact coeFn_jacobiWaveLp hg hh n

/-- **Jacobi Schrödinger eigenvalue equation** on `(0, π/2)`:
`-ψₙ''(x) + (g(g - 1)/sin² x + h(h - 1)/cos² x - (g + h)²) ψₙ(x) = 4n(n + g + h) ψₙ(x)` for
`x ∈ (0, π/2)`. -/
theorem jacobiWave_schrodinger_ode (g h : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    -deriv (deriv (jacobiWave g h n)) x +
        (g * (g - 1) / Real.sin x ^ 2 + h * (h - 1) / Real.cos x ^ 2 - (g + h) ^ 2) *
          jacobiWave g h n x =
      4 * (n : ℝ) * ((n : ℝ) + g + h) * jacobiWave g h n x := by
  let P := Polynomial.orthonormalJacobiPoly (g - 1 / 2) (h - 1 / 2) n
  let C0 : ℝ := Real.sqrt (2 ^ (g + h + 1))
  let w : ℝ → ℝ := fun y ↦ C0 * Real.sin y ^ g * Real.cos y ^ h
  let L : ℝ → ℝ := fun y ↦ g * Real.cos y / Real.sin y - h * Real.sin y / Real.cos y
  let q : ℝ → ℝ := fun y ↦ P.eval (Real.cos (2 * y))
  let q₁ : ℝ → ℝ := fun y ↦ -2 * Real.sin (2 * y) * P.derivative.eval (Real.cos (2 * y))
  have hw_deriv : ∀ y ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt w (w y * L y) y := fun y hy ↦ by
    have hsin := sin_pos_of_mem_Ioo_half_pi hy; have hcos := cos_pos_of_mem_Ioo_half_pi hy
    have hs := ((Real.hasDerivAt_rpow_const (p := g) (Or.inl hsin.ne')).comp y
      (Real.hasDerivAt_sin y)).const_mul C0
    have hc := (Real.hasDerivAt_rpow_const (p := h) (Or.inl hcos.ne')).comp y
      (Real.hasDerivAt_cos y)
    refine (hs.mul hc).congr_deriv ?_
    have hps : Real.sin y ^ (g - 1) * Real.sin y = Real.sin y ^ g := by
      conv_lhs => rhs; rw [← Real.rpow_one (Real.sin y)]
      rw [← Real.rpow_add hsin (g - 1) 1, sub_add_cancel]
    have hpc : Real.cos y ^ (h - 1) * Real.cos y = Real.cos y ^ h := by
      conv_lhs => rhs; rw [← Real.rpow_one (Real.cos y)]
      rw [← Real.rpow_add hcos (h - 1) 1, sub_add_cancel]
    dsimp only [w, L, Function.comp_apply]; field_simp [hsin.ne', hcos.ne']
    linear_combination C0 * g * Real.cos y ^ h * Real.cos y ^ 2 * hps -
      C0 * h * Real.sin y ^ g * Real.sin y ^ 2 * hpc
  have hL_deriv : ∀ y ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt L (-g / Real.sin y ^ 2 - h / Real.cos y ^ 2) y := fun y hy ↦ by
    have hsin := sin_pos_of_mem_Ioo_half_pi hy; have hcos := cos_pos_of_mem_Ioo_half_pi hy
    have hd1 := ((Real.hasDerivAt_cos y).const_mul g).div (Real.hasDerivAt_sin y) hsin.ne'
    have hd2 := ((Real.hasDerivAt_sin y).const_mul h).div (Real.hasDerivAt_cos y) hcos.ne'
    refine (hd1.sub hd2).congr_deriv ?_
    rw [show g * (-Real.sin y) * Real.sin y - g * Real.cos y * Real.cos y = -g by
        linear_combination -g * Real.sin_sq_add_cos_sq y,
      show h * Real.cos y * Real.cos y - h * Real.sin y * (-Real.sin y) = h by
        linear_combination h * Real.sin_sq_add_cos_sq y]
  have hcos2 : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ Real.cos (2 * z)) (-2 * Real.sin (2 * y)) y :=
    fun y ↦ ((Real.hasDerivAt_cos (2 * y)).comp y
      ((hasDerivAt_id' y).const_mul 2)).congr_deriv (by ring)
  have hsin2 : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ Real.sin (2 * z)) (2 * Real.cos (2 * y)) y :=
    fun y ↦ ((Real.hasDerivAt_sin (2 * y)).comp y
      ((hasDerivAt_id' y).const_mul 2)).congr_deriv (by ring)
  have hq_deriv : ∀ y : ℝ, HasDerivAt q (q₁ y) y := fun y ↦ by
    have hd := (P.hasDerivAt (Real.cos (2 * y))).comp y (hcos2 y)
    refine hd.congr_deriv ?_; dsimp only [q₁]; ring
  have hq₁_deriv : ∀ y : ℝ, HasDerivAt q₁
      (-4 * Real.cos (2 * y) * P.derivative.eval (Real.cos (2 * y)) +
        4 * Real.sin (2 * y) ^ 2 * P.derivative.derivative.eval (Real.cos (2 * y))) y :=
    fun y ↦ by
      have hd := ((hsin2 y).const_mul (-2 : ℝ)).mul
        ((P.derivative.hasDerivAt (Real.cos (2 * y))).comp y (hcos2 y))
      refine hd.congr_deriv ?_; simp only [Function.comp_apply]; ring
  have hev : deriv (jacobiWave g h n) =ᶠ[𝓝 x] fun y ↦ w y * (L y * q y + q₁ y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [show jacobiWave g h n = fun z ↦ w z * q z from funext (jacobiWave_def g h n)]
    exact (((hw_deriv y hy).mul (hq_deriv y)).congr_deriv (by ring)).deriv
  have hd_prod : HasDerivAt (fun y ↦ w y * (L y * q y + q₁ y))
      ((w x * L x) * (L x * q x + q₁ x) +
        w x * ((L x * q₁ x + (-g / Real.sin x ^ 2 - h / Real.cos x ^ 2) * q x) +
          (-4 * Real.cos (2 * x) * P.derivative.eval (Real.cos (2 * x)) +
            4 * Real.sin (2 * x) ^ 2 * P.derivative.derivative.eval (Real.cos (2 * x))))) x :=
    ((hw_deriv x hx).mul (((hL_deriv x hx).mul (hq_deriv x)).add (hq₁_deriv x))).congr_deriv
      (by simp only [Pi.add_apply, Pi.mul_apply]; ring)
  have hd2 := (hd_prod.congr_of_eventuallyEq hev).deriv
  have hode := congrArg (eval (Real.cos (2 * x)))
    (Polynomial.orthonormalJacobiPoly_ode (g - 1 / 2) (h - 1 / 2) n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero] at hode
  have hsin := sin_pos_of_mem_Ioo_half_pi hx; have hcos := cos_pos_of_mem_Ioo_half_pi hx
  have hU_eq : L x ^ 2 + (-g / Real.sin x ^ 2 - h / Real.cos x ^ 2) = jacobiU g h x := by
    dsimp only [L]; rw [jacobiU_def]; field_simp [hsin.ne', hcos.ne']
    linear_combination (g ^ 2 * Real.cos x ^ 2 + h ^ 2 * Real.sin x ^ 2) *
      Real.sin_sq_add_cos_sq x
  have hq_lin : 2 * L x * (-2 * Real.sin (2 * x)) - 4 * Real.cos (2 * x) =
      4 * (((h - 1 / 2) - (g - 1 / 2)) - ((g - 1 / 2) + (h - 1 / 2) + 2) * Real.cos (2 * x)) := by
    have hLHS : 2 * L x * (-2 * Real.sin (2 * x)) =
        -8 * g * Real.cos x ^ 2 + 8 * h * Real.sin x ^ 2 := by
      dsimp only [L]; rw [Real.sin_two_mul]; field_simp [hsin.ne', hcos.ne']; ring
    rw [hLHS, show Real.cos x ^ 2 = (1 + Real.cos (2 * x)) / 2 by rw [Real.cos_two_mul]; ring,
      show Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 by
        rw [Real.cos_two_mul]; linear_combination Real.sin_sq_add_cos_sq x]; ring
  have hd2_eq : (w x * L x) * (L x * q x + q₁ x) +
      w x * ((L x * q₁ x + (-g / Real.sin x ^ 2 - h / Real.cos x ^ 2) * q x) +
        (-4 * Real.cos (2 * x) * P.derivative.eval (Real.cos (2 * x)) +
          4 * Real.sin (2 * x) ^ 2 * P.derivative.derivative.eval (Real.cos (2 * x)))) =
      w x * (jacobiU g h x * q x +
        4 * ((1 - Real.cos (2 * x) ^ 2) * P.derivative.derivative.eval (Real.cos (2 * x)) +
          (((h - 1 / 2) - (g - 1 / 2)) -
            ((g - 1 / 2) + (h - 1 / 2) + 2) * Real.cos (2 * x)) *
            P.derivative.eval (Real.cos (2 * x)))) := by
    dsimp only [q₁]
    linear_combination (w x * q x) * hU_eq +
      (w x * P.derivative.eval (Real.cos (2 * x))) * hq_lin +
      (4 * w x * P.derivative.derivative.eval (Real.cos (2 * x))) * Real.sin_sq_add_cos_sq (2 * x)
  rw [hd2, hd2_eq, ← jacobiU_def, show jacobiWave g h n x = w x * q x from jacobiWave_def g h n x]
  linear_combination -4 * w x * hode

/-- Pointwise multiplication by `η(x) = cos(2x)` on `jacobiWave g h n` (`1 < g`, `1 < h`). -/
theorem jacobiWave_eta_mul {g h : ℝ} (hg : 1 < g) (hh : 1 < h) (n : ℕ) (x : ℝ) :
    Real.cos (2 * x) * jacobiWave g h n x =
      jacobiOff g h n * jacobiWave g h (n + 1) x + jacobiB g h n * jacobiWave g h n x +
        if n = 0 then 0 else jacobiOff g h (n - 1) * jacobiWave g h (n - 1) x := by
  have hα : -1 < g - 1 / 2 := by linarith
  have hγ : -1 < h - 1 / 2 := by linarith
  rcases n with _ | m
  · have hrec := congrArg (eval (Real.cos (2 * x)))
      (Polynomial.X_mul_orthonormalJacobiPoly hα hγ 0)
    simp only [↓reduceIte, add_zero, eval_add, eval_mul, eval_X, eval_C,
      orthonormalJacobiRecB_jacobi_eq hg hh 0, orthonormalJacobiRecA_jacobi_eq hg hh 0] at hrec
    simp only [↓reduceIte, add_zero, jacobiWave_def]
    linear_combination (Real.sqrt (2 ^ (g + h + 1)) * Real.sin x ^ g * Real.cos x ^ h) * hrec
  · have hrec := congrArg (eval (Real.cos (2 * x)))
      (Polynomial.X_mul_orthonormalJacobiPoly hα hγ (m + 1))
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_add, eval_mul, eval_X,
      eval_C, orthonormalJacobiRecB_jacobi_eq hg hh (m + 1),
      orthonormalJacobiRecA_jacobi_eq hg hh (m + 1),
      orthonormalJacobiRecA_jacobi_eq hg hh m] at hrec
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, jacobiWave_def]
    linear_combination (Real.sqrt (2 ^ (g + h + 1)) * Real.sin x ^ g * Real.cos x ^ h) * hrec

/-- Exact tridiagonal matrix elements of `η(x) = cos(2x)` in the Jacobi basis on `(0, π/2)`. -/
theorem jacobiWave_eta_matrix_element {g h : ℝ} (hg : 1 < g) (hh : 1 < h) (m n : ℕ) :
    ∫ x in Ioo (0 : ℝ) (Real.pi / 2),
        jacobiWave g h m x * (Real.cos (2 * x) * jacobiWave g h n x) =
      if m = n then jacobiB g h n
      else if m = n + 1 then jacobiOff g h n
      else if n = m + 1 then jacobiOff g h m
      else 0 :=
  eta_matrix_element_tridiag_cov (fun x : ℝ ↦ Real.cos (2 * x)) (jacobiB g h) (jacobiOff g h)
    m n
    (fun k ↦ integrableOn_wave_mul_cov (by linarith : -1 < g - 1 / 2)
      (by linarith : -1 < h - 1 / 2) cos_two_mul_hasDerivWithinAt_Ioo cos_two_mul_injOn_Ioo
      cos_two_mul_image_Ioo (fun x hx ↦ jacobi_weight_sq x hx)
      (fun j x ↦ by rw [jacobiWave_def]) m k)
    (fun k ↦ integral_jacobiWave_mul_jacobiWave hg hh m k)
    (fun k x ↦ jacobiWave_eta_mul hg hh k x)

/-- Complex `L²((0, π/2))` matrix-element correspondence between `cos(2x) * ψₙ` in
`jacobiWaveHilbertBasis hg hh` and `coreMat (tridiagCore (jacobiB g h) (jacobiOff g h))`. -/
theorem jacobi_eta_matrix_element_eq_coreMat {g h : ℝ} (hg : 1 < g) (hh : 1 < h) (m n : ℕ) :
    (∫ x in Ioo (0 : ℝ) (Real.pi / 2),
        starRingEnd ℂ ((jacobiWaveHilbertBasis hg hh m) x) *
          (((Real.cos (2 * x) : ℝ) : ℂ) * (jacobiWaveHilbertBasis hg hh n) x)) =
      coreMat (tridiagCore (jacobiB g h) (jacobiOff g h)) m n :=
  eta_matrix_element_eq_coreMat_cov (jacobiWaveHilbertBasis hg hh)
    (coeFn_jacobiWaveHilbertBasis hg hh) (fun x : ℝ ↦ Real.cos (2 * x)) (jacobiB g h)
    (jacobiOff g h) m n (jacobiWave_eta_matrix_element hg hh m n)

/-- **Exact Jacobi Wightman Krylov moments (`main.tex:1746-1763`, `\eqref{mainthb}`)** for
`1 < g`, `1 < h`, and `0 < β`, wired to `L²((0, π/2))` (`jacobiU`, `jacobiEta`). -/
theorem krylovMoment_jacobi {g h β : ℝ} (hg : 1 < g) (hh : 1 < h) (hβ : 0 < β) :
    let e := jacobiWaveHilbertBasis hg hh
    let E := jacobiE g h
    let η_core := tridiagCore (jacobiB g h) (jacobiOff g h)
    let η_phys := tridiagVec e (jacobiB g h) (jacobiOff g h)
    let H_core := diagCore fun k ↦ (E k : ℂ)
    let Z := boltzmannZ β E
    let R0 : ℝ[X] := C 16 * (X + C ((g + h) ^ 2 - 1))
    let R1 : ℝ[X] := C 8
    let Rm1 : ℝ[X] := C (-16 * (h - g) * (g + h - 1))
    0 < Z ∧ 0 < Z * coreWightmanNormSq β E Z η_core ∧
    (∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      -deriv (deriv (jacobiWave g h n)) x + jacobiU g h x * jacobiWave g h n x =
        E n * jacobiWave g h n x) ∧
    (∀ n : ℕ, ⇑(η_phys n) =ᵐ[volume.restrict (Ioo (0 : ℝ) (Real.pi / 2))]
      fun x : ℝ ↦ ((jacobiEta x * jacobiWave g h n x : ℝ) : ℂ)) ∧
    (∀ m n : ℕ,
      (∫ x in Ioo (0 : ℝ) (Real.pi / 2),
          starRingEnd ℂ ((e m) x) * (((jacobiEta x : ℝ) : ℂ) * (e n) x)) =
        ⟪e m, η_phys n⟫_ℂ ∧
      ⟪e m, η_phys n⟫_ℂ = coreMat η_core m n) ∧
    coreLiouvillePow H_core 2 η_core =
      η_core ∘ₗ Polynomial.aeval H_core R0 +
        coreLiouville H_core η_core ∘ₗ Polynomial.aeval H_core R1 +
        Polynomial.aeval H_core Rm1 ∧
    (Z * coreWightmanNormSq β E Z η_core =
      ∑' n : ℕ, (Real.exp (-β * E n) * jacobiB g h n ^ 2 +
        2 * Real.exp (-β * (E n + E (n + 1)) / 2) * (jacobiA g h n * jacobiC g h (n + 1)))) ∧
    (∀ m : ℕ, 1 ≤ m →
      coreWightmanMoment β E Z H_core η_core (2 * m) =
        (2 / (Z * coreWightmanNormSq β E Z η_core)) *
          ∑' n : ℕ, Real.exp (-β * (E n + E (n + 1)) / 2) *
            (jacobiA g h n * jacobiC g h (n + 1)) *
            (4 * (2 * (n : ℝ) + g + h + 1)) ^ (2 * m) ∧
      coreWightmanMoment β E Z H_core η_core (2 * m - 1) = 0) ∧
    (∃ hM_eta : Summable fun p : ℕ × ℕ ↦
        Real.exp (-β * (E p.1 + E p.2) / 2) * ‖coreMat η_core p.1 p.2‖ ^ 2,
      let D_eta := boltzmannMatrixHS e β E (coreMat η_core) hM_eta
      D_eta.IsHilbertSchmidt ∧
      Z * coreWightmanNormSq β E Z η_core =
        (ContinuousLinearMap.adjoint D_eta ∘L D_eta).operatorTrace.re ∧
      ∀ l n : ℕ, ⟪e l, D_eta (e n)⟫_ℂ =
        ((Real.exp (-β * (E l + E n) / 4) : ℝ) : ℂ) * ⟪e l, η_phys n⟫_ℂ) := by
  intro e E η_core η_phys H_core Z R0 R1 Rm1
  have hE_lb : ∀ n : ℕ, (n : ℝ) ≤ E n := fun n ↦ by
    dsimp only [E]; rw [jacobiE_def]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hE_mono : ∀ n : ℕ, E n ≤ E (n + 1) := fun n ↦ by
    dsimp only [E]; rw [jacobiE_def, jacobiE_def]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hAC_nn : ∀ n : ℕ, 0 ≤ jacobiA g h n * jacobiC g h (n + 1) := fun n ↦ by
    rw [jacobiA_def, jacobiC_def]; push_cast
    have : 0 < (n : ℝ) + 1 + g - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have : 0 < (n : ℝ) + 1 + h - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have : 0 < 2 * ((n : ℝ) + 1) + g + h - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    positivity
  have hAC_le : ∀ n : ℕ, jacobiA g h n * jacobiC g h (n + 1) ≤ 1 := fun n ↦ by
    rw [jacobiA_def, jacobiC_def]; push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hA : 2 * ((n : ℝ) + 1) * ((n : ℝ) + g + h) /
        ((2 * (n : ℝ) + g + h) * (2 * (n : ℝ) + g + h + 1)) ≤ 1 :=
      div_le_one_of_le₀ (by nlinarith [show 2 * ((n : ℝ) + 1) ≤ 2 * (n : ℝ) + g + h + 1 by linarith,
        show (n : ℝ) + g + h ≤ 2 * (n : ℝ) + g + h by linarith]) (by positivity)
    have : 0 < (n : ℝ) + 1 + g - 1 / 2 := by linarith
    have : 0 < (n : ℝ) + 1 + h - 1 / 2 := by linarith
    have : 0 < 2 * ((n : ℝ) + 1) + g + h - 1 := by linarith
    have hC : 2 * ((n : ℝ) + 1 + g - 1 / 2) * ((n : ℝ) + 1 + h - 1 / 2) /
        ((2 * ((n : ℝ) + 1) + g + h - 1) * (2 * ((n : ℝ) + 1) + g + h)) ≤ 1 :=
      div_le_one_of_le₀
        (by nlinarith [sq_nonneg (((n : ℝ) + 1 + g - 1 / 2) - ((n : ℝ) + 1 + h - 1 / 2))])
        (by positivity)
    exact (mul_le_mul hA hC (by positivity) zero_le_one).trans_eq (one_mul 1)
  have hE_sum := summable_exp_neg_quad_bound hβ hE_lb
  have hB_sum : Summable fun n : ℕ ↦ Real.exp (-β * E n) * jacobiB g h n ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (fun n ↦ ?_) (hE_sum.mul_right ((h - g) ^ 2))
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le; rw [jacobiB_def, sq_le_sq]
    have hgh1 : 0 < g + h - 1 := by linarith
    have hdp : 0 < (2 * (n : ℝ) + g + h - 1) * (2 * (n : ℝ) + g + h + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hdg : g + h - 1 ≤ (2 * (n : ℝ) + g + h - 1) * (2 * (n : ℝ) + g + h + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_div, abs_mul, abs_of_pos hgh1, abs_of_pos hdp, div_le_iff₀ hdp]
    exact mul_le_mul_of_nonneg_left hdg (abs_nonneg (h - g))
  have hAC_sum : ∀ k : ℕ, Summable fun n : ℕ ↦
      Real.exp (-β * (E n + E (n + 1)) / 2) * (jacobiA g h n * jacobiC g h (n + 1)) *
        (4 * (2 * (n : ℝ) + g + h + 1)) ^ (2 * k) := fun k ↦
    summable_exp_neg_quad_mul_pow hβ hE_lb hE_mono hAC_nn hAC_le (M := 4 * (g + h + 2))
      (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun n ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) n]) k
  have hR_diag : ∀ n : ℕ, R0.eval (E n) * jacobiB g h n = -Rm1.eval (E n) := fun n ↦ by
    simp only [R0, Rm1, E, jacobiE_def, jacobiB_def, eval_mul, eval_add, eval_C, eval_X]
    have hd1 : 2 * (n : ℝ) + g + h - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd2 : 2 * (n : ℝ) + g + h + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [← add_sub_assoc, show 4 * (n : ℝ) * ((n : ℝ) + g + h) + (g + h) ^ 2 - 1 =
      (2 * (n : ℝ) + g + h - 1) * (2 * (n : ℝ) + g + h + 1) by ring]; field_simp [hd1, hd2]
  have hη_phys : ∀ l n : ℕ, ⟪e l, η_phys n⟫_ℂ = coreMat η_core l n :=
    inner_basis_tridiagVec e (jacobiB g h) (jacobiOff g h)
  have hex := krylovMoment_wightman_exact e η_phys (E := E) (B := jacobiB g h)
    (off := jacobiOff g h) (A := jacobiA g h) (C := jacobiC g h)
    (ap := fun n ↦ 4 * (2 * (n : ℝ) + g + h + 1)) (am := fun n ↦ -4 * (2 * (n : ℝ) + g + h - 1))
    (R0 := R0) (R1 := R1) (Rm1 := Rm1) hη_phys ⟨0, Or.inr (by
      rw [jacobiOff_def, jacobiA_def, jacobiC_def]; push_cast
      have h1 : 0 < (1 : ℝ) + g - 1 / 2 := by linarith
      have h2 : 0 < (1 : ℝ) + h - 1 / 2 := by linarith
      have h3 : 0 < 2 * (1 : ℝ) + g + h - 1 := by linarith
      positivity)⟩
    (jacobiOff_sq hg hh) (fun n ↦ by simp only [R1, eval_C]; ring)
    (fun n ↦ by simp only [R0, E, jacobiE_def, eval_mul, eval_add, eval_C, eval_X]; ring)
    (fun n ↦ by simp only [E, jacobiE_def]; push_cast; ring)
    (fun n hn ↦ by simp only [E, jacobiE_def]; rw [Nat.cast_sub hn]; push_cast; ring)
    (fun n ↦ by push_cast; ring) hR_diag hE_sum hB_sum hAC_sum
  rcases hex with ⟨hM_eta, _, hZ_pos, _, hD_hs, _, hD_phys, _, hL_all, ⟨hZ_tr, hZ_norm⟩,
    hmom_all⟩
  have htwocom : coreLiouvillePow H_core 2 η_core =
      η_core ∘ₗ Polynomial.aeval H_core R0 +
        coreLiouville H_core η_core ∘ₗ Polynomial.aeval H_core R1 +
        Polynomial.aeval H_core Rm1 := by
    have h := hL_all 2; rw [commPolyA_two, commPolyB_two, commPolyC_two] at h; exact h
  have hZ_norm_pos : 0 < Z * coreWightmanNormSq β E Z η_core := by
    have hAC0 := hAC_sum 0; simp only [mul_zero, pow_zero, mul_one] at hAC0
    have hA0 : 0 < jacobiA g h 0 := by rw [jacobiA_def]; push_cast; positivity
    have hC1 : 0 < jacobiC g h 1 := by
      rw [jacobiC_def]; push_cast
      have h1 : 0 < 1 + g - 1 / 2 := by linarith
      have h2 : 0 < 1 + h - 1 / 2 := by linarith
      have h3 : 0 < 2 * 1 + g + h - 1 := by linarith
      positivity
    rw [hZ_norm]
    exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (by positivity :
        0 ≤ Real.exp (-β * E 0) * jacobiB g h 0 ^ 2)
        (mul_pos (mul_pos two_pos (Real.exp_pos _)) (mul_pos hA0 hC1)))
      ((hB_sum.add ((hAC0.mul_left 2).congr fun n ↦ by ring)).le_tsum 0 fun _ _ ↦
        add_nonneg (by positivity) (mul_nonneg (mul_nonneg two_pos.le (Real.exp_pos _).le)
          (hAC_nn _)))
  refine ⟨hZ_pos, hZ_norm_pos,
    fun n x hx ↦ by
      dsimp only [E]; rw [jacobiU_def, jacobiE_def]; exact jacobiWave_schrodinger_ode g h n hx,
    tridiagVec_Lp_ae_eq e (coeFn_jacobiWaveHilbertBasis hg hh) jacobiEta (jacobiB g h)
      (jacobiOff g h) fun k x ↦ by rw [jacobiEta_def, jacobiWave_eta_mul hg hh k x],
    fun m n ↦ ⟨by simp only [jacobiEta_def]
                  rw [jacobi_eta_matrix_element_eq_coreMat hg hh m n, hη_phys m n], hη_phys m n⟩,
    htwocom, hZ_norm, fun m hm ↦ ⟨(hmom_all m hm).2.1, (hmom_all m hm).2.2.2⟩,
    ⟨hM_eta, hD_hs, hZ_tr, hD_phys⟩⟩

end JacobiSystem

end

end Papers.arxiv_2403_06391
