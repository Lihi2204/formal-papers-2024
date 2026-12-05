module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nenad Teofanov, Filip Tomić, Stefan Tutić,
   "Band-limited wavelets beyond Gevrey regularity", arXiv:2402.16426,
   https://arxiv.org/abs/2402.16426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WaveletMRA.GeneralizedMeyer
public import Papers.arxiv_2402_16426.ExpDecayObstruction
public import Papers.arxiv_2402_16426.PaleyWiener
public import Papers.arxiv_2402_16426.WaveletConstruction
public import Papers.arxiv_2402_16426.WaveletObstructions

import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lambert $W$ Decay and Ultra-Analytic Estimates for Extended-Gevrey Wavelets

This module formalizes Section 3 Theorem 3.7 (`Th:first-estimate`), equation (2)
(`Eq:Lambert-decay`), and the sharp Komatsu `(M.2)'` boundary and non-Gevrey wavelet corollaries
of Teofanov, Tomić, and Tutić (*Band-limited wavelets beyond Gevrey regularity*,
`arXiv:2402.16426`) using only standard Lean axioms:

1. **Lambert comparison identities and shift bound**:
   Identification of `lambertAssocFunc σ |x|` with
   `((Real.log |x|) ^ σ * (Real.lambertW (Real.log |x|))⁻¹) ^ (1 / (σ - 1))`
   (`lambertAssocFunc_eq_rpow_inv`) and `(Real.log |x|) ^ 2 / Real.lambertW (Real.log |x|)` at
   `σ = 2` (`lambertAssocFunc_two`), plus the forward shift estimate
   `lambertAssocFunc_add_le`.
2. **Fourier derivative-moment bridges**:
   Real-coercion derivative commuting (`iteratedDeriv_ofReal_comp`) and the integration-by-parts
   moment bound `norm_pow_mul_iteratedDeriv_angularFourierScaled_le` for `angularFourierScaled h`
   with $h \in C_c^\infty(\mathbb{R}, \mathbb{C})$.
3. **Theorem 3.7 `i)` (`Th:first-estimate` `i)`, eq. (27))**:
   Both the $n = 0$ shift proof via the spectral bell window $b_a$
   (`ExtendedGevreyMeyerWaveletData.psi_decay_zero_via_profile`) and the general derivative proof
   for every $n \in \mathbb{N}_0$ (`ExtendedGevreyMeyerWaveletData.iteratedDeriv_psi_decay`).
4. **Theorem 3.7 `ii)` (`Th:first-estimate` `ii)`, eq. (28))**:
   Uniform-in-$s$ ultra-analytic decay estimate (`iteratedDeriv_psi_decay_uniform`) combining
   `assocFunc_asymptotic_bounds`, uniform Gelfand–Shilov Leibniz bounds
   (`gelfandShilov_remarkWeight_bound_uniform`), and `le_mul_exp_neg_assocFunc`, with `C` and `R`
   independent of $s \in (0, 1]$, $n \in \mathbb{N}_0$, and $x$.
5. **Headline wavelet instantiations and erratum theorem**:
   Existence of extended-Gevrey orthonormal wavelets satisfying both Theorem 3.7 estimates
   (`exists_extendedGevrey_orthonormal_wavelet_decay`), the $\sigma = 2$ specialization eq. (2)
   (`exists_extendedGevrey_orthonormal_wavelet_lambert_decay_sq`), the non-Gevrey cutoff/wavelet
   corollary (`exists_nonGevrey_cutoff_and_extendedGevrey_wavelet`, including $\widehat{\psi}
   \notin \bigcup_{t > 1}\mathcal{G}_t$ and failure of `Eq:subexp-decay` / `Eq:moritoh-decay` via
   `WaveletObstructions`), the band-limited special case of `Eq:exp-decay`
   (`not_orthonormal_of_isBandLimited_of_exp_decay`; see `ExpDecayObstruction` for the full
   `[Daubechies 1992, Cor. 5.5.3]` obstruction), and the sharp Subsection 2.3 `(M.2)'` disproof and
   repair (`not_forall_not_satisfiesM2Prime_extendedGevreyM`,
   `extendedGevreyM_satisfiesM2Prime_iff`).

## Main declarations

* `Papers.arxiv_2402_16426.lambertAssocFunc_eq_rpow_inv`,
  `Papers.arxiv_2402_16426.lambertAssocFunc_two`,
  `Papers.arxiv_2402_16426.lambertAssocFunc_add_le`.
* `Papers.arxiv_2402_16426.iteratedDeriv_ofReal_comp`,
  `Papers.arxiv_2402_16426.norm_pow_mul_iteratedDeriv_angularFourierScaled_le`,
  `Papers.arxiv_2402_16426.CompactExtendedGevreyBeurlingInter.mul_pow_ofReal`.
* `Papers.arxiv_2402_16426.ExtendedGevreyMeyerWaveletData.psi_decay_zero_via_profile`,
  `Papers.arxiv_2402_16426.ExtendedGevreyMeyerWaveletData.iteratedDeriv_psi_decay`,
  `Papers.arxiv_2402_16426.ExtendedGevreyMeyerWaveletData.iteratedDeriv_psi_decay_uniform`.
* `Papers.arxiv_2402_16426.exists_extendedGevrey_orthonormal_wavelet_decay`,
  `Papers.arxiv_2402_16426.exists_extendedGevrey_orthonormal_wavelet_lambert_decay_sq`,
  `Papers.arxiv_2402_16426.exists_nonGevrey_cutoff_and_extendedGevrey_wavelet`,
  `Papers.arxiv_2402_16426.not_orthonormal_of_isBandLimited_of_exp_decay`,
  `Papers.arxiv_2402_16426.not_forall_not_satisfiesM2Prime_extendedGevreyM`,
  `Papers.arxiv_2402_16426.extendedGevreyM_satisfiesM2Prime_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16426

open MeasureTheory Real Set Filter Topology
open scoped ContDiff InnerProductSpace

/-! ### 1. Lambert Comparison Identities and Shift Bound -/

section LambertProfileIdentities

/-- Identification between `lambertAssocFunc σ k` (eq. (6)) and the form written in Theorem 3.7
eqs. (27)–(28):
`((Real.log k) ^ σ * (Real.lambertW (Real.log k))⁻¹) ^ (1 / (σ - 1)) = lambertAssocFunc σ k`
for all `1 < k`. -/
theorem lambertAssocFunc_eq_rpow_inv {σ k : ℝ} (hk : 1 < k) :
    ((Real.log k) ^ σ * (Real.lambertW (Real.log k))⁻¹) ^ (1 / (σ - 1)) =
      lambertAssocFunc σ k := by
  have hL : 0 < Real.log k := Real.log_pos hk
  have hW : 0 < Real.lambertW (Real.log k) := Real.lambertW_pos hL
  rw [lambertAssocFunc_def,
    Real.mul_rpow (Real.rpow_nonneg hL.le σ) (inv_nonneg.mpr hW.le),
    ← Real.rpow_mul hL.le, Real.inv_rpow hW.le, ← div_eq_mul_inv]
  congr 2
  ring

/-- Division form of `lambertAssocFunc_eq_rpow_inv`. -/
theorem lambertAssocFunc_eq_div_rpow {σ k : ℝ} (hk : 1 < k) :
    ((Real.log k) ^ σ / Real.lambertW (Real.log k)) ^ (1 / (σ - 1)) =
      lambertAssocFunc σ k := by
  rw [div_eq_mul_inv, lambertAssocFunc_eq_rpow_inv hk]

/-- Specialization of `lambertAssocFunc` at `σ = 2` (eq. (2), `Eq:Lambert-decay`):
`lambertAssocFunc 2 k = (Real.log k) ^ 2 / Real.lambertW (Real.log k)`. -/
theorem lambertAssocFunc_two (k : ℝ) :
    lambertAssocFunc 2 k = (Real.log k) ^ 2 / Real.lambertW (Real.log k) := by
  rw [lambertAssocFunc_def,
    show (2 : ℝ) / (2 - 1) = 2 by norm_num,
    show (1 : ℝ) / (2 - 1) = 1 by norm_num,
    Real.rpow_two, Real.rpow_one]

/-- Forward shift bound for `lambertAssocFunc σ` (used in `main.tex:945-947` for $x \pm 1/2$):
for every `σ > 1` and `a ≥ 0`, there exist `A > 0` and `k₀ > 1` such that
`lambertAssocFunc σ (k + a) ≤ A * lambertAssocFunc σ k` for all `k ≥ k₀`. -/
theorem lambertAssocFunc_add_le {σ a : ℝ} (hσ : 1 < σ) (ha : 0 ≤ a) :
    ∃ A > (0 : ℝ), ∃ k₀ > (1 : ℝ), ∀ k : ℝ, k₀ ≤ k →
      lambertAssocFunc σ (k + a) ≤ A * lambertAssocFunc σ k := by
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  let k₀ : ℝ := max (Real.exp 1) (max a 2)
  have hk₀_gt1 : 1 < k₀ := lt_of_lt_of_le he1 (le_max_left _ _)
  refine ⟨(2 : ℝ) ^ (σ / (σ - 1)), by positivity, k₀, hk₀_gt1, fun k hk ↦ ?_⟩
  have hke : Real.exp 1 ≤ k := (le_max_left _ _).trans hk
  have hka : a ≤ k := ((le_max_left a 2).trans (le_max_right _ _)).trans hk
  have hk2 : 2 ≤ k := ((le_max_right a 2).trans (le_max_right _ _)).trans hk
  have hk_gt1 : 1 < k := lt_of_lt_of_le he1 hke
  have hk_pos : 0 < k := zero_lt_one.trans hk_gt1
  have hka_pos : 0 < k + a := by linarith
  have hL_pos : 0 < Real.log k := Real.log_pos hk_gt1
  have hW_pos : 0 < Real.lambertW (Real.log k) := Real.lambertW_pos hL_pos
  have hL_le : Real.log k ≤ Real.log (k + a) := Real.log_le_log hk_pos (by linarith)
  have hka_sq : k + a ≤ k ^ 2 := by nlinarith
  have hL_add_le : Real.log (k + a) ≤ 2 * Real.log k := by
    calc Real.log (k + a) ≤ Real.log (k ^ 2) := Real.log_le_log hka_pos hka_sq
      _ = 2 * Real.log k := by rw [Real.log_pow]; ring
  have hW_mono : Real.lambertW (Real.log k) ≤ Real.lambertW (Real.log (k + a)) :=
    Real.lambertW_monoOn
      (le_trans (neg_nonpos.mpr (Real.exp_pos _).le) hL_pos.le)
      (le_trans (neg_nonpos.mpr (Real.exp_pos _).le) (hL_pos.le.trans hL_le))
      hL_le
  have hnum : (Real.log (k + a)) ^ (σ / (σ - 1)) ≤
      (2 : ℝ) ^ (σ / (σ - 1)) * (Real.log k) ^ (σ / (σ - 1)) := by
    calc (Real.log (k + a)) ^ (σ / (σ - 1))
        ≤ (2 * Real.log k) ^ (σ / (σ - 1)) :=
          Real.rpow_le_rpow (hL_pos.le.trans hL_le) hL_add_le (by positivity)
      _ = (2 : ℝ) ^ (σ / (σ - 1)) * (Real.log k) ^ (σ / (σ - 1)) :=
          Real.mul_rpow zero_le_two hL_pos.le
  have hden : (Real.lambertW (Real.log k)) ^ (1 / (σ - 1)) ≤
      (Real.lambertW (Real.log (k + a))) ^ (1 / (σ - 1)) :=
    Real.rpow_le_rpow hW_pos.le hW_mono (one_div_nonneg.mpr hσ1.le)
  have hden_pos : 0 < (Real.lambertW (Real.log k)) ^ (1 / (σ - 1)) :=
    Real.rpow_pos_of_pos hW_pos _
  rw [lambertAssocFunc_def, lambertAssocFunc_def, mul_div_assoc']
  exact div_le_div₀ (by positivity) hnum hden_pos hden

end LambertProfileIdentities

/-! ### 2. Fourier Derivative-Moment Bridges -/

section FourierMomentBridges

private lemma support_iteratedDeriv_subset_tsupport_wd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (f : ℝ → E) :
    Function.support (iteratedDeriv n f) ⊆ tsupport f := by
  intro x hx
  by_contra hnot
  have heq : Set.EqOn f 0 (tsupport f)ᶜ := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hderiv := heq.iteratedDeriv_of_isOpen (isClosed_tsupport f).isOpen_compl n hnot
  have h0 : iteratedDeriv n (0 : ℝ → E) x = 0 := by simp
  rw [h0] at hderiv
  exact hx hderiv

/-- Coercion `ℝ → ℂ` commutes with `iteratedDeriv n` for $C^\infty$ real functions. -/
theorem iteratedDeriv_ofReal_comp {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∀ (n : ℕ) (x : ℝ),
      ((iteratedDeriv n ψ x : ℝ) : ℂ) = iteratedDeriv n (fun t : ℝ ↦ (ψ t : ℂ)) x
  | 0, x => by simp
  | n + 1, x => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd_eq : deriv (fun t : ℝ ↦ (ψ t : ℂ)) = fun t : ℝ ↦ ((deriv ψ t : ℝ) : ℂ) := by
      ext t
      have hd : HasDerivAt (fun r : ℝ ↦ (ψ r : ℂ)) (deriv ψ t • (1 : ℂ)) t :=
        (Complex.ofRealCLM.hasDerivAt (x := ψ t)).scomp t
          ((hψ.differentiable (by simp) t).hasDerivAt)
      simpa [Complex.real_smul] using hd.deriv
    rw [hd_eq]
    exact iteratedDeriv_ofReal_comp ((contDiff_infty_iff_deriv.mp hψ).2) n x

/-- Pointwise relation between `angularFourierScaled h` and `angularInvFourier h` at `-x`:
`angularFourierScaled h x = (2 * π)⁻¹ * angularInvFourier h (-x)`. -/
theorem angularFourierScaled_eq_inv_two_pi_mul_angularInvFourier (h : ℝ → ℂ) (x : ℝ) :
    angularFourierScaled h x = (2 * (Real.pi : ℂ))⁻¹ * angularInvFourier h ((-x : ℝ) : ℂ) := by
  rw [angularFourierScaled_apply, angularInvFourier_apply]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  congr 2
  push_cast
  ring

/-- Pulling `(-Complex.I) ^ n` out of `iteratedDeriv n (angularFourierScaled h)`. -/
theorem iteratedDeriv_angularFourierScaled_eq_mul_pow {h : ℝ → ℂ} (hcs : HasCompactSupport h)
    (hcd : ContDiff ℝ ∞ h) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (angularFourierScaled h) x =
      (-Complex.I) ^ n * angularFourierScaled (fun ξ : ℝ ↦ (ξ : ℂ) ^ n * h ξ) x := by
  rw [iteratedDeriv_angularFourierScaled hcs hcd n x, angularFourierScaled_apply,
    angularFourierScaled_apply, mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [mul_pow]
  ring

/-- Exact Fourier integration-by-parts identity for `(x : ℂ) ^ m * iteratedDeriv n
(angularFourierScaled h) x` when $h \in C_c^\infty(\mathbb{R}, \mathbb{C})$. -/
theorem pow_mul_iteratedDeriv_angularFourierScaled {h : ℝ → ℂ} (hcs : HasCompactSupport h)
    (hcd : ContDiff ℝ ∞ h) (m n : ℕ) (x : ℝ) :
    (x : ℂ) ^ m * iteratedDeriv n (angularFourierScaled h) x =
      (2 * (Real.pi : ℂ))⁻¹ *
        ((-1 : ℂ) ^ m * Complex.I ^ m * (-Complex.I) ^ n *
          angularInvFourier (iteratedDeriv m (fun ξ : ℝ ↦ (ξ : ℂ) ^ n * h ξ)) ((-x : ℝ) : ℂ)) := by
  let g : ℝ → ℂ := fun ξ ↦ (ξ : ℂ) ^ n * h ξ
  have hg_cs : HasCompactSupport g := hcs.mul_left
  have hg_cd : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.pow n).mul hcd
  have hibp := pow_mul_angularInvFourier_of_compact_contDiff hg_cs hg_cd m (-x)
  have hx_eq : (x : ℂ) ^ m = (-1 : ℂ) ^ m * ((-x : ℝ) : ℂ) ^ m := by
    rw [← mul_pow]
    congr 1
    push_cast
    ring
  rw [iteratedDeriv_angularFourierScaled_eq_mul_pow hcs hcd n x,
    angularFourierScaled_eq_inv_two_pi_mul_angularInvFourier]
  calc (x : ℂ) ^ m * ((-Complex.I) ^ n * ((2 * (Real.pi : ℂ))⁻¹ *
          angularInvFourier g ((-x : ℝ) : ℂ)))
      = (2 * (Real.pi : ℂ))⁻¹ *
          ((-1 : ℂ) ^ m * (-Complex.I) ^ n *
            (((-x : ℝ) : ℂ) ^ m * angularInvFourier g ((-x : ℝ) : ℂ))) := by
        rw [hx_eq]
        ring
    _ = (2 * (Real.pi : ℂ))⁻¹ *
          ((-1 : ℂ) ^ m * (-Complex.I) ^ n *
            (Complex.I ^ m * angularInvFourier (iteratedDeriv m g) ((-x : ℝ) : ℂ))) := by
        rw [hibp]
    _ = _ := by ring

/-- Moment bound for derivatives of `angularFourierScaled h`: if
$\mathrm{supp}\,h \subseteq [-R, R]$ ($R \ge 0$) and $h \in C^\infty(\mathbb{R}, \mathbb{C})$,
then for all $m, n \in \mathbb{N}_0$ and $x \in \mathbb{R}$,
$$|x|^m \|(\mathcal{F}_s h)^{(n)}(x)\| \le \frac{1}{2\pi} \int_{-R}^R
  \left\|\bigl(\xi^n h(\xi)\bigr)^{(m)}\right\| d\xi.$$ -/
theorem norm_pow_mul_iteratedDeriv_angularFourierScaled_le {h : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : Function.support h ⊆ Set.Icc (-R) R) (hcd : ContDiff ℝ ∞ h) (m n : ℕ) (x : ℝ) :
    |x| ^ m * ‖iteratedDeriv n (angularFourierScaled h) x‖ ≤
      (2 * Real.pi)⁻¹ * ∫ ξ in (-R)..R, ‖iteratedDeriv m (fun ξ : ℝ ↦ (ξ : ℂ) ^ n * h ξ) ξ‖ := by
  have hcs : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  let g : ℝ → ℂ := fun ξ ↦ (ξ : ℂ) ^ n * h ξ
  have hnorm_eq : |x| ^ m * ‖iteratedDeriv n (angularFourierScaled h) x‖ =
      (2 * Real.pi)⁻¹ * ‖angularInvFourier (iteratedDeriv m g) ((-x : ℝ) : ℂ)‖ := by
    calc |x| ^ m * ‖iteratedDeriv n (angularFourierScaled h) x‖
        = ‖(x : ℂ) ^ m * iteratedDeriv n (angularFourierScaled h) x‖ := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖(2 * (Real.pi : ℂ))⁻¹ *
            ((-1 : ℂ) ^ m * Complex.I ^ m * (-Complex.I) ^ n *
              angularInvFourier (iteratedDeriv m g) ((-x : ℝ) : ℂ))‖ := by
          rw [pow_mul_iteratedDeriv_angularFourierScaled hcs hcd m n x]
      _ = (2 * Real.pi)⁻¹ * ‖angularInvFourier (iteratedDeriv m g) ((-x : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_mul,
            Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
            norm_pow, norm_neg, norm_one, one_pow, norm_pow, Complex.norm_I, one_pow,
            norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, one_mul, one_mul]
  have hsupp_g : Function.support g ⊆ Set.Icc (-R) R := fun ξ hξ ↦
    hsupp (Function.mem_support.mpr fun h0 ↦ hξ (by simp [g, h0]))
  have htsupp_g : tsupport g ⊆ Set.Icc (-R) R := closure_minimal hsupp_g isClosed_Icc
  have hsupp_mg : Function.support (iteratedDeriv m g) ⊆ Set.Icc (-R) R :=
    (support_iteratedDeriv_subset_tsupport_wd m g).trans htsupp_g
  have hint_eq : (∫ ξ : ℝ, ‖iteratedDeriv m g ξ‖) =
      ∫ ξ in (-R)..R, ‖iteratedDeriv m g ξ‖ := by
    have hcompl : ∀ ξ : ℝ, ξ ∉ Set.Icc (-R) R → ‖iteratedDeriv m g ξ‖ = 0 := fun ξ hξ ↦ by
      have h0 : iteratedDeriv m g ξ = 0 :=
        Function.notMem_support.mp fun hmem ↦ hξ (hsupp_mg hmem)
      rw [h0, norm_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith)]
  rw [hnorm_eq, ← hint_eq]
  exact mul_le_mul_of_nonneg_left
    (norm_angularInvFourier_le_integral_norm (iteratedDeriv m g) (-x)) (by positivity)

end FourierMomentBridges

/-! ### 3. Theorem 3.7 `i)` (`Th:first-estimate` `i)`) -/

section Theorem37PartI

private lemma ofReal_mem_extendedGevreyBeurlingInter {σ : ℝ} (hσ : 0 < σ) :
    ExtendedGevreyBeurlingInter σ (fun1D (fun ξ : ℝ ↦ (ξ : ℂ))) := by
  let u : ℝ → ℂ := fun ξ ↦ (ξ : ℂ)
  have hcd : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff
  have hderiv : deriv u = fun _ : ℝ ↦ (1 : ℂ) := funext fun x ↦
    (Complex.ofRealCLM.hasDerivAt (x := x)).deriv
  refine extendedGevreyBeurlingInter_fun1D_iff.mpr ⟨hcd, fun τ hτ K hK h hh ↦ ?_⟩
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let M₀ : ℝ := max M 0
  let C : ℝ := max M₀ (max (1 / h) 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun p x hx ↦ ?_⟩
  have hxM : |x| ≤ M₀ := by
    have hm := Metric.mem_closedBall.mp (hM hx)
    rw [Real.dist_eq, sub_zero] at hm
    exact hm.trans (le_max_left M 0)
  have hM_ge : 1 ≤ extendedGevreyM τ σ p := one_le_extendedGevreyM hτ.le p
  rcases p with _ | _ | k
  · simp only [iteratedDeriv_zero, CharP.cast_eq_zero, Real.zero_rpow hσ.ne', Real.rpow_zero,
      mul_one]
    have hnorm : ‖u x‖ = |x| := by simp [u]
    exact hnorm.trans_le ((hxM.trans (le_max_left _ _)).trans (le_mul_of_one_le_right hC.le hM_ge))
  · rw [iteratedDeriv_one, hderiv]
    simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, Real.rpow_one, norm_one]
    have hle : 1 / h ≤ C := (le_max_left _ 1).trans (le_max_right _ _)
    have hC1 : 1 ≤ C * h := by
      calc (1 : ℝ) = (1 / h) * h := by field_simp [hh.ne']
        _ ≤ C * h := mul_le_mul_of_nonneg_right hle hh.le
    exact hC1.trans (le_mul_of_one_le_right (mul_nonneg hC.le hh.le) hM_ge)
  · rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const,
      ite_eq_right_iff.mpr fun hne ↦ absurd hne k.succ_ne_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hh.le _))
      (extendedGevreyM_pos τ σ (k + 2)).le

/-- Multiplication on the left by an `ExtendedGevreyBeurlingInter` multiplier preserves
`CompactExtendedGevreyBeurlingInter`. -/
theorem CompactExtendedGevreyBeurlingInter.mul_left {d : ℕ} {F : Type*}
    [NormedRing F] [NormedAlgebra ℝ F] {σ : ℝ} (hσ : 1 ≤ σ)
    {f g : (Fin d → ℝ) → F} (hf : ExtendedGevreyBeurlingInter σ f)
    (hg : CompactExtendedGevreyBeurlingInter σ g) :
    CompactExtendedGevreyBeurlingInter σ (f * g) :=
  ⟨hg.1.mul_left, fun τ hτ ↦ (hf τ hτ).mul hτ hσ (hg.2 τ hτ)⟩

/-- For $\sigma \ge 1$, if $g \in \mathcal{D}_{(\sigma)}(\mathbb{R}; \mathbb{C})$, then
$\xi \mapsto \xi^n g(\xi)$ also lies in $\mathcal{D}_{(\sigma)}(\mathbb{R}; \mathbb{C})$ for
every $n \in \mathbb{N}_0$ (`main.tex:951-974`). -/
theorem CompactExtendedGevreyBeurlingInter.mul_pow_ofReal {σ : ℝ} (hσ : 1 ≤ σ)
    {g : ℝ → ℂ} (hg : CompactExtendedGevreyBeurlingInter σ (fun1D g)) :
    ∀ n : ℕ, CompactExtendedGevreyBeurlingInter σ (fun1D (fun ξ : ℝ ↦ (ξ : ℂ) ^ n * g ξ))
  | 0 => by simpa only [pow_zero, one_mul] using hg
  | n + 1 => by
    have hmul := CompactExtendedGevreyBeurlingInter.mul_left hσ
      (ofReal_mem_extendedGevreyBeurlingInter (zero_lt_one.trans_le hσ))
      (hg.mul_pow_ofReal hσ n)
    have hEq : fun1D (fun ξ : ℝ ↦ (ξ : ℂ) ^ (n + 1) * g ξ) =
        fun1D (fun ξ : ℝ ↦ (ξ : ℂ)) * fun1D (fun ξ : ℝ ↦ (ξ : ℂ) ^ n * g ξ) := by
      ext x
      simp only [fun1D_apply, Pi.mul_apply, pow_succ']
      ring
    rwa [hEq]

namespace ExtendedGevreyMeyerWaveletData

variable {σ : ℝ}

/-- Fourier representation of `d.psi` via `angularFourierScaled` applied to its inverse Fourier
transform $\widehat{\psi}$. -/
theorem psi_coe_eq_angularFourierScaled (d : ExtendedGevreyMeyerWaveletData σ) (x : ℝ) :
    (d.psi x : ℂ) =
      angularFourierScaled (fun ξ : ℝ ↦ angularInvFourier (fun t : ℝ ↦ (d.psi t : ℂ)) (ξ : ℂ))
        x := by
  rw [d.psi_coe_eq, generalizedMeyerMotherFun_eq_angularFourierScaled]
  congr 1
  ext ξ
  exact (d.angularInvFourier_psi ξ).symm

/-- Direct bell-window shift formula (`main.tex:941-945`):
$(\psi(x) : \mathbb{C}) = (2\pi)^{-1} \widehat{b_a}(x - 1/2)$ via evenness and modulation. -/
theorem psi_coe_eq_inv_two_pi_mul_angularInvFourier_profile
    (d : ExtendedGevreyMeyerWaveletData σ) (x : ℝ) :
    (d.psi x : ℂ) = (2 * (Real.pi : ℂ))⁻¹ *
      angularInvFourier (fun η : ℝ ↦ (generalizedMeyerWaveletProfile d.a d.theta η : ℂ))
        ((x - 1 / 2 : ℝ) : ℂ) := by
  rw [d.psi_coe_eq, generalizedMeyerMotherFun_apply, angularInvFourier_apply,
    angularInvFourier_apply]
  congr 1
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  calc Complex.exp (-(η : ℂ) * Complex.I / 2) *
          (generalizedMeyerWaveletProfile d.a d.theta η : ℂ) *
          Complex.exp (Complex.I * (η : ℂ) * (x : ℂ))
      = (generalizedMeyerWaveletProfile d.a d.theta η : ℂ) *
          (Complex.exp (-(η : ℂ) * Complex.I / 2) *
            Complex.exp (Complex.I * (η : ℂ) * (x : ℂ))) := by ring
    _ = (generalizedMeyerWaveletProfile d.a d.theta η : ℂ) *
          Complex.exp (-(η : ℂ) * Complex.I / 2 + Complex.I * (η : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]
    _ = _ := by
        congr 2
        push_cast
        ring

/-- **Theorem 3.7 `i)` at order $n = 0$** via the bell-window shift argument (`main.tex:940-950`):
$\psi(x) = (2\pi)^{-1} \widehat{b_a}(x - 1/2)$, Proposition 3.4 for $b_a \in \mathcal{D}_\sigma$,
and `lambertAssocFunc_add_le`. -/
theorem psi_decay_zero_via_profile (hσ : 1 < σ) (d : ExtendedGevreyMeyerWaveletData σ) :
    ∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R > (1 : ℝ), ∀ x : ℝ, R ≤ |x| →
      |d.psi x| ≤ C * Real.exp (-h *
        ((Real.log |x|) ^ σ * (Real.lambertW (Real.log |x|))⁻¹) ^ (1 / (σ - 1))) := by
  intro h hh
  obtain ⟨A, hA, k₀, hk₀, hshift⟩ := lambertAssocFunc_add_le (a := 1 / 2) hσ (by norm_num)
  have hb_c : CompactExtendedGevreyBeurlingInter σ
      (fun1D (fun η : ℝ ↦ (generalizedMeyerWaveletProfile d.a d.theta η : ℂ))) :=
    ⟨(hasCompactSupport_fun1D_iff _).mpr
      ((hasCompactSupport_generalizedMeyerWaveletProfile d.isCutoff).comp_left
        Complex.ofReal_zero),
      d.profile_mem_beurling.2.comp_continuousLinearMap Complex.ofRealCLM⟩
  obtain ⟨C₁, hC₁, R₁, hR₁, hPW⟩ := (paleyWiener_extendedGevrey hσ hb_c).2.2.2 (A * h)
    (mul_pos hA hh)
  let R : ℝ := max (R₁ + 1 / 2) (k₀ + 1 / 2)
  have hR_gt1 : 1 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨(2 * Real.pi)⁻¹ * C₁, by positivity, R, hR_gt1, fun x hx ↦ ?_⟩
  have hR₁_le : R₁ + 1 / 2 ≤ R := le_max_left _ _
  have hk₀_le : k₀ + 1 / 2 ≤ R := le_max_right _ _
  have hxm_ge : max R₁ k₀ ≤ |x - 1 / 2| := by
    have htri : |x| - 1 / 2 ≤ |x - 1 / 2| := by
      have h1 : |x| ≤ |x - 1 / 2| + |1 / 2| := by
        simpa only [sub_add_cancel] using abs_add_le (x - 1 / 2) (1 / 2)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith
    exact max_le (by linarith) (by linarith)
  have hx_gt1 : 1 < |x| := lt_of_lt_of_le hR_gt1 hx
  have hx_le : |x| ≤ |x - 1 / 2| + 1 / 2 := by
    have h1 : |x| ≤ |x - 1 / 2| + |1 / 2| := by
      simpa only [sub_add_cancel] using abs_add_le (x - 1 / 2) (1 / 2)
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  have hxm_gt1 : 1 < |x - 1 / 2| := lt_of_lt_of_le hk₀ ((le_max_right R₁ k₀).trans hxm_ge)
  have hT_le : lambertAssocFunc σ |x| ≤ A * lambertAssocFunc σ |x - 1 / 2| :=
    (lambertAssocFunc_monoOn hσ (Set.mem_Ioi.mpr hx_gt1)
      (Set.mem_Ioi.mpr (by linarith)) hx_le).trans
      (hshift |x - 1 / 2| ((le_max_right R₁ k₀).trans hxm_ge))
  have hexp_le : Real.exp (-(A * h) * lambertAssocFunc σ |x - 1 / 2|) ≤
      Real.exp (-h * lambertAssocFunc σ |x|) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : h * lambertAssocFunc σ |x| ≤ (A * h) * lambertAssocFunc σ |x - 1 / 2| := by
      calc h * lambertAssocFunc σ |x| ≤ h * (A * lambertAssocFunc σ |x - 1 / 2|) :=
            mul_le_mul_of_nonneg_left hT_le hh.le
        _ = (A * h) * lambertAssocFunc σ |x - 1 / 2| := by ring
    linarith
  have hnorm_psi : |d.psi x| = (2 * Real.pi)⁻¹ *
      ‖angularInvFourier (fun η : ℝ ↦ (generalizedMeyerWaveletProfile d.a d.theta η : ℂ))
        ((x - 1 / 2 : ℝ) : ℂ)‖ := by
    calc |d.psi x| = ‖(d.psi x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖(2 * (Real.pi : ℂ))⁻¹ *
            angularInvFourier (fun η : ℝ ↦ (generalizedMeyerWaveletProfile d.a d.theta η : ℂ))
              ((x - 1 / 2 : ℝ) : ℂ)‖ := by
          rw [d.psi_coe_eq_inv_two_pi_mul_angularInvFourier_profile]
      _ = (2 * Real.pi)⁻¹ *
            ‖angularInvFourier (fun η : ℝ ↦ (generalizedMeyerWaveletProfile d.a d.theta η : ℂ))
              ((x - 1 / 2 : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
  rw [hnorm_psi, lambertAssocFunc_eq_rpow_inv hx_gt1]
  calc (2 * Real.pi)⁻¹ *
        ‖angularInvFourier (fun η : ℝ ↦ (generalizedMeyerWaveletProfile d.a d.theta η : ℂ))
          ((x - 1 / 2 : ℝ) : ℂ)‖
      ≤ (2 * Real.pi)⁻¹ * (C₁ * Real.exp (-(A * h) * lambertAssocFunc σ |x - 1 / 2|)) :=
        mul_le_mul_of_nonneg_left (hPW (x - 1 / 2) ((le_max_left R₁ k₀).trans hxm_ge))
          (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (C₁ * Real.exp (-h * lambertAssocFunc σ |x|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hC₁.le) (by positivity)
    _ = (2 * Real.pi)⁻¹ * C₁ * Real.exp (-h * lambertAssocFunc σ |x|) := by ring

/-- **Theorem 3.7 `i)` (`Th:first-estimate` `i)`, eq. (27))**: for every $\sigma > 1$,
$n \in \mathbb{N}_0$, and $h > 0$, there exist $C > 0$ and $R > 1$ such that for all
$|x| \ge R$,
$$|\psi^{(n)}(x)| \le C \exp\Bigl(
  -h \bigl(\ln^\sigma(|x|) W^{-1}(\ln|x|)\bigr)^{1/(\sigma-1)}\Bigr).$$ -/
theorem iteratedDeriv_psi_decay (hσ : 1 < σ) (d : ExtendedGevreyMeyerWaveletData σ) :
    ∀ n : ℕ, ∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R > (1 : ℝ), ∀ x : ℝ, R ≤ |x| →
      |iteratedDeriv n d.psi x| ≤ C * Real.exp (-h *
        ((Real.log |x|) ^ σ * (Real.lambertW (Real.log |x|))⁻¹) ^ (1 / (σ - 1))) := by
  intro n h hh
  let f : ℝ → ℂ := fun ξ ↦ angularInvFourier (fun t : ℝ ↦ (d.psi t : ℂ)) (ξ : ℂ)
  let gn : ℝ → ℂ := fun ξ ↦ (ξ : ℂ) ^ n * f ξ
  have hf_cs : HasCompactSupport f :=
    (hasCompactSupport_fun1D_iff f).mp d.fourier_mem_beurling.hasCompactSupport
  have hf_cd : ContDiff ℝ ∞ f := ((contDiff_fun1D_iff f).mp d.fourier_mem_beurling.contDiff)
  have hgn_eg : CompactExtendedGevreyBeurlingInter σ (fun1D gn) :=
    d.fourier_mem_beurling.mul_pow_ofReal hσ.le n
  obtain ⟨C₁, hC₁, R, hR, hPW⟩ := (paleyWiener_extendedGevrey hσ hgn_eg).2.2.2 h hh
  refine ⟨(2 * Real.pi)⁻¹ * C₁, by positivity, R, hR, fun x hx ↦ ?_⟩
  have hnorm_deriv : |iteratedDeriv n d.psi x| =
      (2 * Real.pi)⁻¹ * ‖angularInvFourier gn ((-x : ℝ) : ℂ)‖ := by
    calc |iteratedDeriv n d.psi x|
        = ‖((iteratedDeriv n d.psi x : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖iteratedDeriv n (fun t : ℝ ↦ (d.psi t : ℂ)) x‖ := by
          rw [iteratedDeriv_ofReal_comp d.psi_contDiff n x]
      _ = ‖iteratedDeriv n (angularFourierScaled f) x‖ := by
          rw [show (fun t : ℝ ↦ (d.psi t : ℂ)) = angularFourierScaled f from
            funext d.psi_coe_eq_angularFourierScaled]
      _ = ‖(-Complex.I) ^ n * ((2 * (Real.pi : ℂ))⁻¹ * angularInvFourier gn ((-x : ℝ) : ℂ))‖ := by
          rw [iteratedDeriv_angularFourierScaled_eq_mul_pow hf_cs hf_cd n x,
            angularFourierScaled_eq_inv_two_pi_mul_angularInvFourier]
      _ = (2 * Real.pi)⁻¹ * ‖angularInvFourier gn ((-x : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
            norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
  have hRx : R ≤ |-x| := by simpa only [abs_neg] using hx
  have hPWx := hPW (-x) hRx
  rw [abs_neg] at hPWx
  rw [hnorm_deriv, lambertAssocFunc_eq_rpow_inv (lt_of_lt_of_le hR hx)]
  calc (2 * Real.pi)⁻¹ * ‖angularInvFourier gn ((-x : ℝ) : ℂ)‖
      ≤ (2 * Real.pi)⁻¹ * (C₁ * Real.exp (-h * lambertAssocFunc σ |x|)) :=
        mul_le_mul_of_nonneg_left hPWx (by positivity)
    _ = (2 * Real.pi)⁻¹ * C₁ * Real.exp (-h * lambertAssocFunc σ |x|) := by ring

end ExtendedGevreyMeyerWaveletData

end Theorem37PartI

/-! ### 4. Theorem 3.7 `ii)` (`Th:first-estimate` `ii)`) -/

section Theorem37PartII

namespace ExtendedGevreyMeyerWaveletData

private theorem iteratedDeriv_psi_decay_uniform_nonneg {σ : ℝ} (hσ : 1 < σ)
    (d : ExtendedGevreyMeyerWaveletData σ) :
    ∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R > (1 : ℝ),
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ n : ℕ, ∀ x : ℝ, R ≤ |x| →
        |iteratedDeriv n d.psi x| ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ s *
          Real.exp (-h * lambertAssocFunc σ |x|) := by
  intro h hh
  let f : ℝ → ℂ := fun ξ ↦ angularInvFourier (fun t : ℝ ↦ (d.psi t : ℂ)) (ξ : ℂ)
  obtain ⟨hf_supp, hf_cd, hf_bd⟩ :=
    compactExtendedGevreyBeurlingInter_fun1D_iff.mp d.fourier_mem_beurling
  obtain ⟨R₀, hR₀⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R_K : ℝ := max R₀ 1
  have hR_K_ge1 : 1 ≤ R_K := le_max_right R₀ 1
  have hR_K_pos : 0 < R_K := zero_lt_one.trans_le hR_K_ge1
  have hsupp_Icc : Function.support f ⊆ Set.Icc (-R_K) R_K := fun ξ hξ ↦ by
    have hmem : ξ ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ (subset_tsupport f hξ)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact abs_le.mp (hmem.trans (le_max_left R₀ 1))
  have htsupp_Icc : tsupport f ⊆ Set.Icc (-R_K) R_K := closure_minimal hsupp_Icc isClosed_Icc
  obtain ⟨_, _, B_σ, hB_σ, hasymp⟩ := assocFunc_asymptotic_bounds hσ
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  let τ : ℝ := (B_σ / h) ^ (σ - 1)
  have hτ : 0 < τ := Real.rpow_pos_of_pos (div_pos hB_σ hh) _
  have hcoef : B_σ * τ ^ (-(1 / (σ - 1))) = h := by
    dsimp only [τ]
    rw [← Real.rpow_mul (div_pos hB_σ hh).le, mul_neg,
      mul_one_div_cancel hσ1.ne', Real.rpow_neg_one, inv_div]
    field_simp [hB_σ.ne']
  obtain ⟨_, _, B_tilde, hB_tilde, k₀, hk₀, hbound⟩ := hasymp hτ
  let τ_half : ℝ := τ / 2
  let τ_qtr : ℝ := τ / 4
  have hτ_half : 0 < τ_half := half_pos hτ
  have hτ_qtr : 0 < τ_qtr := by dsimp only [τ_qtr]; positivity
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := hf_bd τ_qtr hτ_qtr (Set.Icc (-R_K) R_K) isCompact_Icc 1 zero_lt_one
  obtain ⟨A₁, hA₁, B₁, hB₁, C₁, hC₁, hGS⟩ :=
    gelfandShilov_remarkWeight_bound_uniform (E := ℂ) hτ_half hσ hR_K_pos zero_lt_one hC₀
  obtain ⟨K_B, hK_B, hKB_bd⟩ :=
    exists_const_mul_extendedGevreyM_half_le hτ (zero_lt_one.trans hσ)
      (show 0 ≤ max 1 B₁ by positivity)
  let C_pre : ℝ := (2 * Real.pi)⁻¹ * (2 * R_K) * (C₁ * K_B)
  have hC_pre : 0 < C_pre := by positivity
  let C : ℝ := max C_pre A₁
  have hC : 0 < C := lt_of_lt_of_le hC_pre (le_max_left _ _)
  refine ⟨C, hC, k₀, hk₀, fun {s} hs0 hs1 n x hx ↦ ?_⟩
  have hweight_in : ∀ ξ : ℝ, ∀ k q : ℕ,
      ‖ξ ^ k • iteratedDeriv q f ξ‖ ≤ C₀ * R_K ^ k * (1 : ℝ) ^ q * remarkWeight s τ_half σ k q := by
    intro ξ k q
    by_cases hmem : ξ ∈ Set.Icc (-R_K) R_K
    · have hξ_abs : |ξ| ≤ R_K := abs_le.mpr hmem
      have hpow_le : |ξ| ^ k ≤ R_K ^ k := pow_le_pow_left₀ (abs_nonneg ξ) hξ_abs k
      have hderiv_le : ‖iteratedDeriv q f ξ‖ ≤ C₀ * extendedGevreyM τ_half σ q := by
        have h1 : ‖iteratedDeriv q f ξ‖ ≤ C₀ * extendedGevreyM τ_qtr σ q := by
          simpa only [Real.one_rpow, mul_one] using hC₀_bd q ξ hmem
        exact h1.trans (mul_le_mul_of_nonneg_left
          (extendedGevreyM_mono_tau (by dsimp only [τ_qtr, τ_half]; linarith) q) hC₀.le)
      have hfac_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) ^ s :=
        Real.one_le_rpow (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)) hs0
      calc ‖ξ ^ k • iteratedDeriv q f ξ‖
          = |ξ| ^ k * ‖iteratedDeriv q f ξ‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_pow]
        _ ≤ R_K ^ k * (C₀ * extendedGevreyM τ_half σ q) :=
            mul_le_mul hpow_le hderiv_le (norm_nonneg _) (pow_nonneg hR_K_pos.le k)
        _ = C₀ * R_K ^ k * (1 : ℝ) ^ q * (1 * extendedGevreyM τ_half σ q) := by
            rw [one_pow]; ring
        _ ≤ C₀ * R_K ^ k * (1 : ℝ) ^ q * remarkWeight s τ_half σ k q := by
            rw [remarkWeight_apply]
            gcongr
            exact (extendedGevreyM_pos _ _ _).le
    · have hzero : iteratedDeriv q f ξ = 0 := Function.notMem_support.mp fun hsup ↦
        hmem (htsupp_Icc (support_iteratedDeriv_subset_tsupport_wd q f hsup))
      rw [hzero, smul_zero, norm_zero]
      exact mul_nonneg (by positivity) (remarkWeight_pos s τ_half σ k q).le
  have hGS_unif := hGS hs0 hs1 hf_cd hweight_in
  have hmul_fun : ∀ k : ℕ, (fun y : ℝ ↦ (y : ℂ) ^ k * f y) = fun y : ℝ ↦ y ^ k • f y :=
    fun k ↦ funext fun y ↦ by simp [Complex.real_smul, Complex.ofReal_pow]
  have hmoment : ∀ m : ℕ, |x| ^ m * |iteratedDeriv n d.psi x| ≤
      (C ^ (n + 1) * (n.factorial : ℝ) ^ s) * extendedGevreyM τ σ m := fun m ↦ by
    have hpsi_norm : |iteratedDeriv n d.psi x| = ‖iteratedDeriv n (angularFourierScaled f) x‖ := by
      calc |iteratedDeriv n d.psi x|
          = ‖((iteratedDeriv n d.psi x : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖iteratedDeriv n (fun t : ℝ ↦ (d.psi t : ℂ)) x‖ := by
            rw [iteratedDeriv_ofReal_comp d.psi_contDiff n x]
        _ = ‖iteratedDeriv n (angularFourierScaled f) x‖ := by
            rw [show (fun t : ℝ ↦ (d.psi t : ℂ)) = angularFourierScaled f from
              funext d.psi_coe_eq_angularFourierScaled]
    have hm_bound : ∀ ξ ∈ Set.Icc (-R_K) R_K,
        ‖iteratedDeriv m (fun y : ℝ ↦ (y : ℂ) ^ n * f y) ξ‖ ≤
          C₁ * K_B * A₁ ^ n * (n.factorial : ℝ) ^ s * extendedGevreyM τ σ m := fun ξ _ ↦ by
      rw [hmul_fun n]
      have h1 := hGS_unif ξ n m
      rw [remarkWeight_apply] at h1
      have hB1_pow : B₁ ^ m ≤ (max 1 B₁) ^ ((m : ℝ) ^ σ) := by
        have hp1 : B₁ ^ m ≤ (max 1 B₁) ^ m :=
          pow_le_pow_left₀ hB₁.le (le_max_right 1 B₁) m
        have hp2 : (max 1 B₁) ^ m ≤ (max 1 B₁) ^ ((m : ℝ) ^ σ) := by
          rw [← Real.rpow_natCast (max 1 B₁) m]
          refine Real.rpow_le_rpow_of_exponent_le (le_max_left 1 B₁) ?_
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · simp [Real.zero_rpow (zero_lt_one.trans hσ).ne']
          · simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm_pos) hσ.le
        exact hp1.trans hp2
      have hB_abs : B₁ ^ m * extendedGevreyM τ_half σ m ≤ K_B * extendedGevreyM τ σ m :=
        (mul_le_mul_of_nonneg_right hB1_pow (extendedGevreyM_pos τ_half σ m).le).trans
          (hKB_bd m)
      calc ‖iteratedDeriv m (fun y : ℝ ↦ y ^ n • f y) ξ‖
          ≤ C₁ * A₁ ^ n * (n.factorial : ℝ) ^ s * (B₁ ^ m * extendedGevreyM τ_half σ m) := by
            linarith [h1]
        _ ≤ C₁ * A₁ ^ n * (n.factorial : ℝ) ^ s * (K_B * extendedGevreyM τ σ m) :=
            mul_le_mul_of_nonneg_left hB_abs (by positivity)
        _ = C₁ * K_B * A₁ ^ n * (n.factorial : ℝ) ^ s * extendedGevreyM τ σ m := by ring
    have hint_le : ∫ ξ in (-R_K)..R_K, ‖iteratedDeriv m (fun y : ℝ ↦ (y : ℂ) ^ n * f y) ξ‖ ≤
        ∫ _ in (-R_K)..R_K,
          (C₁ * K_B * A₁ ^ n * (n.factorial : ℝ) ^ s * extendedGevreyM τ σ m) := by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const hm_bound
      exact ((Complex.ofRealCLM.contDiff.pow n).mul hf_cd |>.continuous_iteratedDeriv m
        (by simp)).norm.intervalIntegrable (-R_K) R_K
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show R_K - -R_K = 2 * R_K by ring] at hint_le
    have hfour := norm_pow_mul_iteratedDeriv_angularFourierScaled_le hR_K_pos.le hsupp_Icc
      hf_cd m n x
    have hstep := hfour.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
    rw [← hpsi_norm] at hstep
    have hC_n : C_pre * A₁ ^ n ≤ C ^ (n + 1) := by
      calc C_pre * A₁ ^ n ≤ C * C ^ n :=
            mul_le_mul (le_max_left C_pre A₁) (pow_le_pow_left₀ hA₁.le (le_max_right C_pre A₁) n)
              (pow_nonneg hA₁.le n) hC.le
        _ = C ^ (n + 1) := (pow_succ' C n).symm
    calc |x| ^ m * |iteratedDeriv n d.psi x|
        ≤ C_pre * A₁ ^ n * (n.factorial : ℝ) ^ s * extendedGevreyM τ σ m := by
          refine hstep.trans_eq ?_
          dsimp only [C_pre]
          ring
      _ ≤ (C ^ (n + 1) * (n.factorial : ℝ) ^ s) * extendedGevreyM τ σ m := by
          gcongr
          exact (extendedGevreyM_pos _ _ _).le
  have hx_pos : 0 < |x| := zero_lt_one.trans (hk₀.trans_le hx)
  have hassoc := le_mul_exp_neg_assocFunc hτ hσ.le hx_pos hmoment
  have hlo : h * lambertAssocFunc σ |x| + B_tilde ≤ assocFunc τ σ |x| := by
    simpa only [← one_div, hcoef] using (hbound |x| hx).1
  have hexp_le : Real.exp (-assocFunc τ σ |x|) ≤ Real.exp (-h * lambertAssocFunc σ |x|) :=
    Real.exp_le_exp.mpr (by linarith)
  exact hassoc.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))

/-- **Theorem 3.7 `ii)` (`Th:first-estimate` `ii)`, eq. (28))**: for every $\sigma > 1$ and
$h > 0$, there exist $C > 0$ and $R > 1$ (both independent of $s, n, x$) such that for every
$0 < s \le 1$, every $n \in \mathbb{N}_0$, and every $|x| \ge R$,
$$|\psi^{(n)}(x)| \le C^{n+1} n!^s
  \exp\Bigl(-h \bigl(\ln^\sigma(|x|) W^{-1}(\ln|x|)\bigr)^{1/(\sigma-1)}\Bigr).$$ -/
theorem iteratedDeriv_psi_decay_uniform {σ : ℝ} (hσ : 1 < σ)
    (d : ExtendedGevreyMeyerWaveletData σ) :
    ∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R > (1 : ℝ),
      ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ n : ℕ, ∀ x : ℝ, R ≤ |x| →
        |iteratedDeriv n d.psi x| ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ s * Real.exp (-h *
          ((Real.log |x|) ^ σ * (Real.lambertW (Real.log |x|))⁻¹) ^ (1 / (σ - 1))) := by
  intro h hh
  obtain ⟨C, hC, R, hR, hbd⟩ := d.iteratedDeriv_psi_decay_uniform_nonneg hσ h hh
  refine ⟨C, hC, R, hR, fun {s} hs0 hs1 n x hx ↦ ?_⟩
  rw [lambertAssocFunc_eq_rpow_inv (lt_of_lt_of_le hR hx)]
  exact hbd hs0.le hs1 n x hx

end ExtendedGevreyMeyerWaveletData

end Theorem37PartII

/-! ### 5. Headline Wavelet Corollaries, `Eq:Lambert-decay`, Obstruction & Erratum -/

section MainWaveletResults

/-- Combined **Lemma 3.3 + Theorem 3.7 (`Th:first-estimate` `i)` and `ii)`)**: for every
$\sigma > 1$, there exists a smooth, integrable, real-valued band-limited orthonormal mother
wavelet $\psi \in C^\infty(\mathbb{R})$ with $\widehat{\psi} \in \mathcal{D}_{(\sigma)}(\mathbb{R})
\subseteq \mathcal{D}_{\{\sigma\}}(\mathbb{R})$ satisfying both Theorem 3.7 `i)` and `ii)`. -/
theorem exists_extendedGevrey_orthonormal_wavelet_decay {σ : ℝ} (hσ : 1 < σ) :
    ∃ a : ℝ, 0 < a ∧ a < Real.pi / 3 ∧
      ∃ (θ : ℝ → ℝ) (hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ), ∃ ψ : ℝ → ℝ,
        ContDiff ℝ ∞ ψ ∧ Integrable ψ volume ∧
        (∀ x : ℝ, (ψ x : ℂ) = generalizedMeyerMotherFun a θ x) ∧
        Orthonormal ℂ (fun kn : ℤ × ℤ ↦
          dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2) ∧
        (∀ f : Lp ℂ 2 (volume : Measure ℝ), HasSum (fun kn : ℤ × ℤ ↦
          ⟪dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2, f⟫_ℂ •
            dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2) f) ∧
        (∀ ξ : ℝ, angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ) =
          Complex.exp ((ξ : ℂ) * Complex.I / 2) *
            (generalizedMeyerWaveletProfile a θ ξ : ℂ)) ∧
        CompactExtendedGevreyBeurlingInter σ
          (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ))) ∧
        CompactExtendedGevreyRoumieuInter σ
          (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ))) ∧
        (∀ n : ℕ, ∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R > (1 : ℝ), ∀ x : ℝ, R ≤ |x| →
          |iteratedDeriv n ψ x| ≤ C * Real.exp (-h *
            ((Real.log |x|) ^ σ * (Real.lambertW (Real.log |x|))⁻¹) ^ (1 / (σ - 1)))) ∧
        (∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R > (1 : ℝ),
          ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ n : ℕ, ∀ x : ℝ, R ≤ |x| →
            |iteratedDeriv n ψ x| ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ s * Real.exp (-h *
              ((Real.log |x|) ^ σ * (Real.lambertW (Real.log |x|))⁻¹) ^ (1 / (σ - 1)))) :=
  let d := extendedGevreyMeyerWaveletData hσ (a := Real.pi / 6) (by positivity)
    (by linarith [Real.pi_pos])
  ⟨d.a, d.ha0, d.ha1, d.theta, d.isCutoff, d.psi, d.psi_contDiff, d.psi_integrable,
    d.psi_coe_eq, d.orthonormal_dyadicAtomLp, d.hasSum_hilbertBasis, d.angularInvFourier_psi,
    d.fourier_mem_beurling, d.fourier_mem_roumieu, d.iteratedDeriv_psi_decay hσ,
    d.iteratedDeriv_psi_decay_uniform hσ⟩

/-- **Equation (2) (`Eq:Lambert-decay`)**: specialization of Theorem 3.7 at $\sigma = 2$,
yielding an orthonormal mother wavelet $\psi \in C^\infty(\mathbb{R})$ (equal everywhere to
`generalizedMeyerMotherFun a θ` and generating an orthonormal Hilbert basis of $L^2(\mathbb{R})$)
with $\widehat{\psi} \in \mathcal{D}_{(2)}(\mathbb{R})$ such that for every $h > 0$ and large $|x|$,
$$|\psi(x)| \le C \exp\bigl(-h \ln^2(|x|) / W(\ln|x|)\bigr),$$
and uniformly for all $0 < s \le 1$ and $n \in \mathbb{N}_0$,
$$|\psi^{(n)}(x)| \le C^{n+1} n!^s \exp\bigl(-h \ln^2(|x|) / W(\ln|x|)\bigr).$$ -/
theorem exists_extendedGevrey_orthonormal_wavelet_lambert_decay_sq :
    ∃ a : ℝ, 0 < a ∧ a < Real.pi / 3 ∧
      ∃ (θ : ℝ → ℝ) (hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ), ∃ ψ : ℝ → ℝ,
        ContDiff ℝ ∞ ψ ∧ Integrable ψ volume ∧
        (∀ x : ℝ, (ψ x : ℂ) = generalizedMeyerMotherFun a θ x) ∧
        Orthonormal ℂ (fun kn : ℤ × ℤ ↦
          dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2) ∧
        (∀ f : Lp ℂ 2 (volume : Measure ℝ), HasSum (fun kn : ℤ × ℤ ↦
          ⟪dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2, f⟫_ℂ •
            dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2) f) ∧
        (∀ ξ : ℝ, angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ) =
          Complex.exp ((ξ : ℂ) * Complex.I / 2) *
            (generalizedMeyerWaveletProfile a θ ξ : ℂ)) ∧
        CompactExtendedGevreyBeurlingInter 2
          (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ))) ∧
        (∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R > (1 : ℝ), ∀ x : ℝ, R ≤ |x| →
          |ψ x| ≤ C * Real.exp (-h * ((Real.log |x|) ^ 2 / Real.lambertW (Real.log |x|)))) ∧
        (∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R > (1 : ℝ),
          ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ n : ℕ, ∀ x : ℝ, R ≤ |x| →
            |iteratedDeriv n ψ x| ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ s *
              Real.exp (-h * ((Real.log |x|) ^ 2 / Real.lambertW (Real.log |x|)))) := by
  let d := extendedGevreyMeyerWaveletData (by norm_num : (1 : ℝ) < 2) (a := Real.pi / 6)
    (by positivity) (by linarith [Real.pi_pos])
  refine ⟨d.a, d.ha0, d.ha1, d.theta, d.isCutoff, d.psi, d.psi_contDiff, d.psi_integrable,
    d.psi_coe_eq, d.orthonormal_dyadicAtomLp, d.hasSum_hilbertBasis, d.angularInvFourier_psi,
    d.fourier_mem_beurling, fun h hh ↦ ?_, fun h hh ↦ ?_⟩
  · obtain ⟨C, hC, R, hR, hbd⟩ := d.iteratedDeriv_psi_decay (by norm_num : (1 : ℝ) < 2) 0 h hh
    refine ⟨C, hC, R, hR, fun x hx ↦ ?_⟩
    have hx_gt1 : 1 < |x| := lt_of_lt_of_le hR hx
    have heq : ((Real.log |x|) ^ (2 : ℝ) * (Real.lambertW (Real.log |x|))⁻¹) ^
          (1 / ((2 : ℝ) - 1)) =
        (Real.log |x|) ^ 2 / Real.lambertW (Real.log |x|) := by
      simpa only [Real.rpow_two] using
        (lambertAssocFunc_eq_rpow_inv hx_gt1).trans (lambertAssocFunc_two |x|)
    simpa only [iteratedDeriv_zero, heq] using hbd x hx
  · obtain ⟨C, hC, R, hR, hbd⟩ := d.iteratedDeriv_psi_decay_uniform (by norm_num : (1 : ℝ) < 2) h hh
    refine ⟨C, hC, R, hR, fun {s} hs0 hs1 n x hx ↦ ?_⟩
    have hx_gt1 : 1 < |x| := lt_of_lt_of_le hR hx
    have heq : ((Real.log |x|) ^ (2 : ℝ) * (Real.lambertW (Real.log |x|))⁻¹) ^
          (1 / ((2 : ℝ) - 1)) =
        (Real.log |x|) ^ 2 / Real.lambertW (Real.log |x|) := by
      simpa only [Real.rpow_two] using
        (lambertAssocFunc_eq_rpow_inv hx_gt1).trans (lambertAssocFunc_two |x|)
    simpa only [heq] using hbd hs0 hs1 n x hx

private lemma gevreyClass_fun1D_deriv {t : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t)
    (hf : GevreyClass t (fun1D f)) : GevreyClass t (fun1D (deriv f)) := by
  rw [gevreyClass_fun1D_iff] at hf ⊢
  refine ⟨(contDiff_infty_iff_deriv.mp hf.1).2, fun K hK ↦ ?_⟩
  obtain ⟨C, hC, h, hh, hbd⟩ := hf.2 K hK
  let h' : ℝ := max h 1 * (2 : ℝ) ^ t
  refine ⟨C * max h 1, by positivity, h', by positivity, fun p x hx ↦ ?_⟩
  have hbound := hbd (p + 1) x hx
  rw [iteratedDeriv_succ'] at hbound
  have hpow_le : h ^ (p + 1) ≤ (max h 1) ^ (p + 1) :=
    pow_le_pow_left₀ hh.le (le_max_left h 1) (p + 1)
  have hp_le_two : p + 1 ≤ 2 ^ p := Nat.lt_pow_self (by decide : 1 < 2)
  have hfac_le : (((p + 1).factorial : ℝ) ^ t) ≤ ((2 : ℝ) ^ t) ^ p * ((p.factorial : ℝ) ^ t) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ((2 : ℝ) ^ t) p, ← Real.rpow_mul zero_le_two,
      mul_comm t (p : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ ht) (by positivity)
    exact_mod_cast hp_le_two
  refine hbound.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hC.le) hfac_le
    (by positivity) (by positivity) |>.trans_eq ?_)
  rw [pow_succ', mul_pow]
  ring

private lemma gevreyClass_fun1D_smul {t : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : GevreyClass t (fun1D f)) : GevreyClass t (fun1D (c • f)) := by
  rw [gevreyClass_fun1D_iff] at hf ⊢
  refine ⟨hf.1.const_smul c, fun K hK ↦ ?_⟩
  obtain ⟨C, hC, h, hh, hbd⟩ := hf.2 K hK
  refine ⟨max |c| 1 * C, by positivity, h, hh, fun p x hx ↦ ?_⟩
  rw [iteratedDeriv_const_smul_field, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (le_max_left |c| 1) (hbd p x hx) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

/-- **Non-Gevrey cutoff and orthonormal wavelet realization** (combining `main.tex:254`, Remark 3.2
`rem-sharp`, Lemma 3.3, and Theorem 3.7): for every $\sigma > 1$ and $a \in (0, \pi / 3)$, there
exist a non-Gevrey bump $\varphi \in \mathcal{D}_{(\sigma)}(\mathbb{R}) \setminus
\bigcup_{t>1} \mathcal{G}_t(\mathbb{R})$, a generalized Meyer cutoff
$\theta \in \mathcal{E}_{(\sigma)}(\mathbb{R}) \setminus \bigcup_{t>1} \mathcal{G}_t(\mathbb{R})$
with $\theta(x) = \int_{-\infty}^x \frac{\pi}{2}\varphi(t)\,dt$ and
$\theta' = \frac{\pi}{2}\varphi$, and a smooth orthonormal mother wavelet $\psi$ equal everywhere to
`generalizedMeyerMotherFun a θ` whose Fourier transform $\widehat{\psi} \in
\mathcal{D}_{(\sigma)}(\mathbb{R}) \setminus \bigcup_{t>1}\mathcal{G}_t(\mathbb{R})$ fails
subexponential (`Eq:subexp-decay`) and Moritoh–Tomoeda (`Eq:moritoh-decay`) decay while
satisfying Theorem 3.7 `i)` and `ii)`. -/
theorem exists_nonGevrey_cutoff_and_extendedGevrey_wavelet {σ a : ℝ} (hσ : 1 < σ) (ha0 : 0 < a)
    (ha1 : a < Real.pi / 3) :
    ∃ φ : ℝ → ℝ, (∀ x, 0 ≤ φ x) ∧ (∀ x, φ (-x) = φ x) ∧
      Function.support φ ⊆ Set.Icc (-a) a ∧ (∫ x : ℝ, φ x = 1) ∧
      CompactExtendedGevreyBeurlingInter σ (fun1D φ) ∧
      (∀ t : ℝ, 1 < t → ¬ GevreyClass t (fun1D φ)) ∧
      ∃ θ : ℝ → ℝ,
        (∀ x : ℝ, θ x = ∫ t in Set.Iic x, (Real.pi / 2) * φ t) ∧
        deriv θ = (Real.pi / 2) • φ ∧
        (∃ hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ,
          ExtendedGevreyBeurlingInter σ (fun1D θ) ∧
          (∀ t : ℝ, 1 < t → ¬ GevreyClass t (fun1D θ)) ∧
          ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ Integrable ψ volume ∧
            (∀ x : ℝ, (ψ x : ℂ) = generalizedMeyerMotherFun a θ x) ∧
            Orthonormal ℂ (fun kn : ℤ × ℤ ↦
              dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2) ∧
            (∀ f : Lp ℂ 2 (volume : Measure ℝ), HasSum (fun kn : ℤ × ℤ ↦
              ⟪dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2, f⟫_ℂ •
                dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2) f) ∧
            (∀ ξ : ℝ, angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ) =
              Complex.exp ((ξ : ℂ) * Complex.I / 2) *
                (generalizedMeyerWaveletProfile a θ ξ : ℂ)) ∧
            CompactExtendedGevreyBeurlingInter σ
              (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ))) ∧
            CompactExtendedGevreyRoumieuInter σ
              (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ))) ∧
            (∀ t : ℝ, 1 < t → ¬ GevreyClass t
              (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ)))) ∧
            ¬ (∃ t : ℝ, 1 < t ∧ ∃ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R > (0 : ℝ),
              ∀ x : ℝ, R ≤ |x| → |ψ x| ≤ C * Real.exp (-h * |x| ^ (1 / t))) ∧
            ¬ (∃ n : ℕ, 1 ≤ n ∧ ∃ σ' : ℝ, 1 < σ' ∧ ∃ C > (0 : ℝ),
              ∀ᶠ x in Filter.cocompact ℝ,
                |ψ x| ≤ C * Real.exp (-|x| / moritohWeight n σ' |x|)) ∧
            (∀ n : ℕ, ∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R > (1 : ℝ), ∀ x : ℝ, R ≤ |x| →
              |iteratedDeriv n ψ x| ≤ C * Real.exp (-h *
                ((Real.log |x|) ^ σ * (Real.lambertW (Real.log |x|))⁻¹) ^ (1 / (σ - 1)))) ∧
            (∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R > (1 : ℝ),
              ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ n : ℕ, ∀ x : ℝ, R ≤ |x| →
                |iteratedDeriv n ψ x| ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ s * Real.exp (-h *
                  ((Real.log |x|) ^ σ *
                    (Real.lambertW (Real.log |x|))⁻¹) ^ (1 / (σ - 1))))) := by
  obtain ⟨φ, hφ_nn, hφ_even, hφ_supp, hφ_int, hφ_eg, hφ_not0⟩ :=
    exists_cutoff_extendedGevrey_not_gevrey_at_zero hσ ha0
  have hφ_not : ∀ t : ℝ, 1 < t → ¬ GevreyClass t (fun1D φ) := fun t ht hgev ↦ by
    obtain ⟨C, hC, h, hh, hbd⟩ := (gevreyClass_fun1D_iff.mp hgev).2 {0} isCompact_singleton
    obtain ⟨p, hp⟩ := hφ_not0 t ht C h hC hh
    have h0 := hbd p 0 rfl
    rw [Real.norm_eq_abs] at h0
    linarith
  have hφ_cd : ContDiff ℝ ∞ φ := (contDiff_fun1D_iff φ).mp hφ_eg.contDiff
  let θ : ℝ → ℝ := fun x ↦ ∫ t in Set.Iic x, (Real.pi / 2) * φ t
  have hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ :=
    isGeneralizedMeyerCutoff_integral_Iic ha0 ha1 hφ_cd.continuous hφ_even hφ_supp hφ_int
  have hθ_eg : ExtendedGevreyBeurlingInter σ (fun1D θ) := by
    have hscaled : CompactExtendedGevreyBeurlingInter σ (fun1D ((Real.pi / 2) • φ)) :=
      hφ_eg.smul (Real.pi / 2)
    simpa only [θ, Pi.smul_apply, smul_eq_mul] using
      integral_Iic_extendedGevreyBeurlingInter hσ.le hscaled
  have hθ_deriv : deriv θ = (Real.pi / 2) • φ := by
    have hcs : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hφ_supp
    have hint : Integrable (fun t : ℝ ↦ (Real.pi / 2) * φ t) volume :=
      (hφ_cd.continuous.integrable_of_hasCompactSupport hcs).const_mul _
    obtain ⟨R, hR⟩ := (hcs.mul_left :
        HasCompactSupport (fun t : ℝ ↦ (Real.pi / 2) * φ t)).isBounded.subset_closedBall (0 : ℝ)
    let a₀ : ℝ := -(max R 1) - 1
    have hzero_le : ∀ t ≤ a₀, (Real.pi / 2) * φ t = 0 := fun t ht ↦ by_contra fun hne ↦ by
      have hm := Metric.mem_closedBall.mp (hR (subset_tsupport _ hne))
      rw [Real.dist_eq, sub_zero] at hm
      linarith [neg_le_of_abs_le hm, le_max_left R 1]
    have hEq : θ = fun x : ℝ ↦ ∫ t in a₀..x, (Real.pi / 2) * φ t := funext fun y ↦ by
      by_cases hay : a₀ ≤ y
      · rw [show θ y = ∫ t in Set.Iic y, (Real.pi / 2) * φ t from rfl,
          intervalIntegral.integral_of_le hay, ← Set.Iic_union_Ioc_eq_Iic hay,
          setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            hint.integrableOn hint.integrableOn,
          setIntegral_eq_zero_of_forall_eq_zero (t := Set.Iic a₀) hzero_le, zero_add]
      · push Not at hay
        rw [show θ y = ∫ t in Set.Iic y, (Real.pi / 2) * φ t from rfl,
          intervalIntegral.integral_symm, intervalIntegral.integral_of_le hay.le,
          setIntegral_eq_zero_of_forall_eq_zero (t := Set.Iic y)
            (fun t ht ↦ hzero_le t (ht.trans hay.le)),
          setIntegral_eq_zero_of_forall_eq_zero (t := Set.Ioc y a₀)
            (fun t ht ↦ hzero_le t ht.2), neg_zero]
    ext y
    rw [hEq]
    exact (intervalIntegral.integral_hasDerivAt_right
      ((continuous_const.mul hφ_cd.continuous).intervalIntegrable a₀ y)
      ((continuous_const.mul hφ_cd.continuous).stronglyMeasurableAtFilter volume (𝓝 y))
      (continuous_const.mul hφ_cd.continuous).continuousAt).deriv
  have hθ_not : ∀ t : ℝ, 1 < t → ¬ GevreyClass t (fun1D θ) := fun t ht hgev ↦ by
    have hder := gevreyClass_fun1D_deriv (zero_le_one.trans ht.le) hgev
    rw [hθ_deriv] at hder
    have hφ_gev := gevreyClass_fun1D_smul (Real.pi / 2)⁻¹ hder
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at hφ_gev
    exact hφ_not t ht hφ_gev
  have hθ_not0 : ∀ t : ℝ, 1 < t → ∀ C h : ℝ, 0 < C → 0 < h → ∃ p : ℕ,
      C * h ^ p * (p.factorial : ℝ) ^ t < |iteratedDeriv p (deriv θ) 0| := fun t ht C h hC hh ↦ by
    obtain ⟨p, hp⟩ := hφ_not0 t ht ((Real.pi / 2)⁻¹ * C) h (by positivity) hh
    refine ⟨p, ?_⟩
    rw [hθ_deriv, iteratedDeriv_const_smul_field, smul_eq_mul, abs_mul,
      abs_of_pos (by positivity : 0 < Real.pi / 2)]
    have hmul : C * h ^ p * (p.factorial : ℝ) ^ t =
        (Real.pi / 2) * (((Real.pi / 2)⁻¹ * C) * h ^ p * (p.factorial : ℝ) ^ t) := by
      field_simp [Real.pi_ne_zero]
    rw [hmul]
    exact mul_lt_mul_of_pos_left hp (by positivity)
  have hθ_cd : ContDiff ℝ ∞ θ := (contDiff_fun1D_iff θ).mp hθ_eg.contDiff
  let ψ : ℝ → ℝ := fun x ↦ (generalizedMeyerMotherFun a θ x).re
  have hψ_coe : ∀ x : ℝ, (ψ x : ℂ) = generalizedMeyerMotherFun a θ x := fun x ↦
    Complex.ext rfl (generalizedMeyerMotherFun_im_eq_zero a θ x).symm
  have hψ_c_cd : ContDiff ℝ ∞ (generalizedMeyerMotherFun a θ) :=
    contDiff_generalizedMeyerMotherFun hθ hθ_cd
  have hψ_c_int : Integrable (generalizedMeyerMotherFun a θ) volume :=
    integrable_generalizedMeyerMotherFun hθ hθ_cd
  have hψ_cd : ContDiff ℝ ∞ ψ := Complex.reCLM.contDiff.comp hψ_c_cd
  have hψ_int : Integrable ψ volume := hψ_c_int.re
  have hb_eg := waveletProfile_mem_compactExtendedGevreyBeurlingInter hσ hθ hθ_eg
  have hg_eg := freqMotherProfile_mem_compactExtendedGevreyBeurlingInter hσ hθ hθ_eg
  have hF_eq : ∀ ξ : ℝ, angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ) =
      Complex.exp ((ξ : ℂ) * Complex.I / 2) *
        (generalizedMeyerWaveletProfile a θ ξ : ℂ) := fun ξ ↦ by
    rw [show (fun x : ℝ ↦ (ψ x : ℂ)) = generalizedMeyerMotherFun a θ from funext hψ_coe]
    exact angularInvFourier_generalizedMeyerMotherFun hθ hψ_c_int ξ
  have hF_eg : CompactExtendedGevreyBeurlingInter σ
      (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ))) := by
    rwa [show (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ)) =
        fun ξ : ℝ ↦ Complex.exp ((ξ : ℂ) * Complex.I / 2) *
          (generalizedMeyerWaveletProfile a θ ξ : ℂ) from funext hF_eq]
  have hF_not : ∀ t : ℝ, 1 < t → ¬ GevreyClass t
      (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ))) :=
    not_gevreyClass_fourier_wavelet_of_deriv_at_zero ha0 ha1 hθ hθ_cd hθ_not0 hF_eq
  have hψ_no_subexp := not_subexp_decay_of_fourier_not_gevrey hψ_cd.continuous hF_not
  have hψ_no_moritoh := not_moritoh_decay_of_fourier_not_gevrey hψ_cd.continuous hF_not
  let d : ExtendedGevreyMeyerWaveletData σ :=
    { a := a
      ha0 := ha0
      ha1 := ha1
      theta := θ
      isCutoff := hθ
      theta_eg := hθ_eg
      psi := ψ
      psi_contDiff := hψ_cd
      psi_integrable := hψ_int
      psi_coe_eq := hψ_coe
      profile_mem_beurling := hb_eg
      angularInvFourier_psi := hF_eq
      fourier_mem_beurling := hF_eg }
  exact ⟨φ, hφ_nn, hφ_even, hφ_supp, hφ_int, hφ_eg, hφ_not, θ, fun _ ↦ rfl, hθ_deriv, hθ,
    hθ_eg, hθ_not, d.psi, d.psi_contDiff, d.psi_integrable, d.psi_coe_eq,
    d.orthonormal_dyadicAtomLp, d.hasSum_hilbertBasis, d.angularInvFourier_psi,
    d.fourier_mem_beurling, d.fourier_mem_roumieu, hF_not, hψ_no_subexp, hψ_no_moritoh,
    d.iteratedDeriv_psi_decay hσ, d.iteratedDeriv_psi_decay_uniform hσ⟩

/-- **Band-limited special case** of the exponential-decay obstruction (Introduction eq. (1),
[Daubechies 1992, Cor. 5.5.3]; see
`ExpDecayObstruction.not_orthonormal_of_bounded_iteratedDeriv_of_exp_decay` for the full unnarrowed
$C^\infty$ bounded-derivative statement): a continuous $\sigma$-band-limited function satisfying
$|\psi(x)| \le C e^{-h|x|}$ ($h > 0$) vanishes identically, hence cannot have unit $L^2$-norm or
generate an orthonormal wavelet system. -/
theorem not_orthonormal_of_isBandLimited_of_exp_decay {σ C h : ℝ} (hh : 0 < h)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_bl : MeasureTheory.IsBandLimited σ (fun x : ℝ ↦ (ψ x : ℂ)))
    (hdec : ∀ x : ℝ, |ψ x| ≤ C * Real.exp (-h * |x|)) :
    (∀ x : ℝ, ψ x = 0) ∧
      ‖hψ_bl.memLp_two.toLp (fun x : ℝ ↦ (ψ x : ℂ))‖ ≠ 1 := by
  have hzero : (fun x : ℝ ↦ (ψ x : ℂ)) = 0 :=
    MeasureTheory.eq_zero_of_isBandLimited_of_continuous_of_exp_decay hh
      (Complex.continuous_ofReal.comp hψ_cont) hψ_bl fun x ↦ by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hdec x
  have hpsi0 : ∀ x : ℝ, ψ x = 0 := fun x ↦ Complex.ofReal_eq_zero.mp (congrFun hzero x)
  refine ⟨hpsi0, ?_⟩
  have hLp0 : hψ_bl.memLp_two.toLp (fun x : ℝ ↦ (ψ x : ℂ)) = 0 := by
    refine Lp.ext (hψ_bl.memLp_two.coeFn_toLp.trans ?_)
    rw [hzero]
    exact (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm
  rw [hLp0, norm_zero]
  exact zero_ne_one

/-- **Case 1 Erratum Disproof (`main.tex:376-378`, Subsection 2.3 Remark)**: refutes the
paper's claim that $M_p^{\tau,\sigma}$ fails Komatsu's condition `(M.2)'` for every $\tau > 0$
and $\sigma > 1$, witnessed explicitly at $\tau = 1$ and $\sigma = 3 / 2$. -/
theorem not_forall_not_satisfiesM2Prime_extendedGevreyM :
    ¬ (∀ τ σ : ℝ, 0 < τ → 1 < σ → ¬ SatisfiesM2Prime (extendedGevreyM τ σ)) :=
  fun h ↦ h 1 (3 / 2) zero_lt_one (by norm_num)
    (extendedGevreyM_M2prime_of_lt_two zero_lt_one (by norm_num) (by norm_num))

/-- **Sharp `(M.2)'` characterization for $M_p^{\tau,\sigma}$**: for every $\tau > 0$ and
$\sigma \ge 1$, `extendedGevreyM τ σ` satisfies Komatsu's `(M.2)'` if and only if $\sigma < 2$. -/
theorem extendedGevreyM_satisfiesM2Prime_iff {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ) :
    SatisfiesM2Prime (extendedGevreyM τ σ) ↔ σ < 2 :=
  ⟨fun h ↦ by by_contra! hle; exact extendedGevreyM_not_M2prime_of_two_le hτ hle h,
   fun h ↦ extendedGevreyM_M2prime_of_lt_two hτ hσ h⟩

end MainWaveletResults

end Papers.arxiv_2402_16426
