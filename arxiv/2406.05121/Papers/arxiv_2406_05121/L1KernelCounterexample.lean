module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartmut Führ, Max Getter, "Energy
   Propagation in Scattering Convolution Networks Can Be Arbitrarily Slow", arXiv:2406.05121v2,
   https://arxiv.org/abs/2406.05121, DOI: https://doi.org/10.1016/j.acha.2025.101790. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05121.Defs
public import Papers.arxiv_2406_05121.MeyerWavelet
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Papers.arxiv_2406_05121.EnergyDecomposition
import Papers.arxiv_2406_05121.FourierOperators
import Papers.arxiv_2406_05121.IntegralBounds
import Papers.arxiv_2406_05121.SmoothWavelets
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Counterexample to the $L^1$-Only Integral Bound (Theorem 3.5)

Explicit construction of a nonnegative radial integrable kernel
$\vartheta \in L^1(\mathbb{R}) \setminus L^2(\mathbb{R})$ (`varthetaSlow`) whose Fourier
modulus profile `etaSlow` decays polynomially as $s^{-1/4}$ at infinity, refuting the general
$N \ge 2$ integral remainder bound of Theorem 3.5 on the 1D Meyer wavelet scattering filter bank
when $\vartheta \in L^2(\mathbb{R})$ is omitted, and confirming $\vartheta \notin L^2(\mathbb{R})$
for `arXiv:2406.05121v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.varthetaSlow`, `Papers.arxiv_2406_05121.etaSlow`: radial
  Gaussian-mixture kernel in $L^1(\mathbb{R}) \setminus L^2(\mathbb{R})$ and its Fourier profile.
* `Papers.arxiv_2406_05121.varthetaSlow_integrable`,
  `Papers.arxiv_2406_05121.varthetaSlow_nonneg`, `Papers.arxiv_2406_05121.etaSlow_antitoneOn`,
  `Papers.arxiv_2406_05121.etaSlow_mem_Icc`, `Papers.arxiv_2406_05121.etaSlow_zero`,
  `Papers.arxiv_2406_05121.norm_fourier_varthetaSlow`,
  `Papers.arxiv_2406_05121.etaSlow_rpow_le`: $L^1$, positivity, monotonicity, normalization,
  Fourier modulus identity, and $s^{-1/4}$ lower bound.
* `Papers.arxiv_2406_05121.not_energyRemainder_le_integral_L1_only`,
  `Papers.arxiv_2406_05121.not_memLp_two_varthetaSlow`: refutation of the $L^1$-only Theorem 3.5
  inequality at $N = 2$ on the Meyer wavelet bank and proof that
  $\vartheta \notin L^2(\mathbb{R})$.

## Source correspondence

* Section 3 (`ACHA_FuGe25.tex`, lines 1214–1223, 1387): Theorem 3.5 and Remark 3.10.

## Formalization notes

* Theorem 3.5 (`thm: W_N(f) is upper-bounded by integral`, `ACHA_FuGe25.tex`, line 1214): the
  general $N \ge 2$ integral remainder bound does not hold under the sole integrability hypothesis
  $\vartheta \in L^1(\mathbb{R}^d)$ without $\vartheta \in L^2(\mathbb{R}^d)$
  (`MemLp ϑ 2 volume`, as added in `energyRemainder_le_integral` matching Remark 3.10 at
  line 1387). `not_energyRemainder_le_integral_L1_only` refutes the $L^1$-only statement on
  `meyerWaveletBank 2 one_lt_two 0` at $N = 2$ using `varthetaSlow`.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal

/-! ### Nonnegative Radial $L^1 \setminus L^2$ Gaussian-Mixture Kernel -/

private def termSlow (m : ℕ) (x : Eucl 1) : ℝ :=
  (2 : ℝ) ^ (-(m + 1 : ℤ)) * (16 : ℝ) ^ m * Real.exp (-Real.pi * (256 : ℝ) ^ m * ‖x‖ ^ 2)

/-- Nonnegative radial $L^1(\mathbb{R}) \setminus L^2(\mathbb{R})$ Gaussian-mixture kernel
$\vartheta(x) = \sum_{m=0}^{\infty} 2^{-(m+1)} 16^m e^{-\pi 256^m \|x\|_2^2}$ (evaluated as $0$ at
$x = 0$, a Lebesgue-null set). -/
def varthetaSlow (x : Eucl 1) : ℂ :=
  ((∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) * (16 : ℝ) ^ m *
    Real.exp (-Real.pi * (256 : ℝ) ^ m * ‖x‖ ^ 2) : ℝ) : ℂ)

/-- Definitional unfolding of `varthetaSlow`. -/
theorem varthetaSlow_def (x : Eucl 1) :
    varthetaSlow x = ((∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) * (16 : ℝ) ^ m *
      Real.exp (-Real.pi * (256 : ℝ) ^ m * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  rfl

/-- Radial Fourier modulus profile
$\eta(s) = \sum_{m=0}^{\infty} 2^{-(m+1)} e^{-\pi s^2 / 256^m}$ of `varthetaSlow`. -/
def etaSlow (s : ℝ) : ℝ :=
  ∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) * Real.exp (-Real.pi * s ^ 2 / (256 : ℝ) ^ m)

/-- Definitional unfolding of `etaSlow`. -/
theorem etaSlow_def (s : ℝ) :
    etaSlow s =
      ∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) * Real.exp (-Real.pi * s ^ 2 / (256 : ℝ) ^ m) := by
  rfl

private lemma termSlow_nonneg (m : ℕ) (x : Eucl 1) : 0 ≤ termSlow m x := by
  dsimp only [termSlow]
  positivity

private lemma continuous_termSlow (m : ℕ) : Continuous (termSlow m) :=
  continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_norm.pow 2)))

private lemma summable_two_neg_succ : Summable (fun m : ℕ ↦ (2 : ℝ) ^ (-(m + 1 : ℤ))) := by
  have heq : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m + 1 : ℤ))) = fun m ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
    ext m
    rw [neg_add, zpow_add₀ two_ne_zero, mul_comm]
    simp [zpow_neg, zpow_natCast]
  rw [heq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma tsum_two_neg_succ : (∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ))) = 1 := by
  have heq : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m + 1 : ℤ))) = fun m ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
    ext m
    rw [neg_add, zpow_add₀ two_ne_zero, mul_comm]
    simp [zpow_neg, zpow_natCast]
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma summable_termSlow {x : Eucl 1} (hx : x ≠ 0) :
    Summable (fun m : ℕ ↦ termSlow m x) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc : 0 < Real.pi * ‖x‖ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hx_pos)
  have hgeom : Summable (fun m : ℕ ↦ (1 / 2 * (Real.pi * ‖x‖ ^ 2)⁻¹) * (1 / 32 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun m ↦ termSlow_nonneg m x) (fun m ↦ ?_) hgeom
  let u : ℝ := Real.pi * ‖x‖ ^ 2 * (256 : ℝ) ^ m
  have hu_pos : 0 < u := mul_pos hc (by positivity)
  have hu_le : u ≤ Real.exp u := le_trans (by linarith) (Real.add_one_le_exp u)
  have hexp : Real.exp (-Real.pi * (256 : ℝ) ^ m * ‖x‖ ^ 2) ≤
      (Real.pi * ‖x‖ ^ 2)⁻¹ * ((256 : ℝ) ^ m)⁻¹ := by
    rw [show -Real.pi * (256 : ℝ) ^ m * ‖x‖ ^ 2 = -u by dsimp only [u]; ring, Real.exp_neg]
    calc (Real.exp u)⁻¹ ≤ u⁻¹ := inv_anti₀ hu_pos hu_le
      _ = (Real.pi * ‖x‖ ^ 2)⁻¹ * ((256 : ℝ) ^ m)⁻¹ := by
          dsimp only [u]; rw [mul_inv]
  have h2 : (2 : ℝ) ^ (-(m + 1 : ℤ)) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
    rw [neg_add, zpow_add₀ two_ne_zero, mul_comm]; simp [zpow_neg, zpow_natCast]
  have h16 : (16 : ℝ) ^ m * ((256 : ℝ) ^ m)⁻¹ = (1 / 16 : ℝ) ^ m := by
    rw [← inv_pow, ← mul_pow]; norm_num
  calc termSlow m x
      ≤ (2 : ℝ) ^ (-(m + 1 : ℤ)) * (16 : ℝ) ^ m *
          ((Real.pi * ‖x‖ ^ 2)⁻¹ * ((256 : ℝ) ^ m)⁻¹) := by
        dsimp only [termSlow]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (1 / 2 * (Real.pi * ‖x‖ ^ 2)⁻¹) * ((1 / 2 : ℝ) ^ m * (1 / 16 : ℝ) ^ m) := by
        rw [h2, ← h16]; ring
    _ = (1 / 2 * (Real.pi * ‖x‖ ^ 2)⁻¹) * (1 / 32 : ℝ) ^ m := by
        rw [← mul_pow]; norm_num

private lemma not_summable_termSlow_zero : ¬ Summable (fun m : ℕ ↦ termSlow m 0) := by
  intro h
  have hten := h.tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at hten
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hten) (1 / 4 : ℝ) (by norm_num)
  have hval : 1 / 2 ≤ termSlow N 0 := by
    dsimp only [termSlow]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    have h2 : (2 : ℝ) ^ (-(N + 1 : ℤ)) * (16 : ℝ) ^ N = (1 / 2 : ℝ) * (8 : ℝ) ^ N := by
      rw [neg_add, zpow_add₀ two_ne_zero]
      simp only [zpow_neg, zpow_natCast, zpow_one]
      rw [← inv_pow, show ((2 : ℝ)⁻¹ ^ N * 2⁻¹) * (16 : ℝ) ^ N =
        (1 / 2 : ℝ) * ((16 : ℝ) * (2 : ℝ)⁻¹) ^ N by rw [mul_pow]; ring]
      norm_num
    rw [h2]
    have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    linarith
  have hlt : dist (termSlow N 0) 0 < 1 / 4 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (termSlow_nonneg N 0)] at hlt
  linarith

private lemma integrable_termSlow (m : ℕ) : Integrable (termSlow m) volume := by
  have hb : 0 < ((Real.pi * (256 : ℝ) ^ m : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact mul_pos Real.pi_pos (pow_pos (by norm_num) m)
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Eucl 1) hb 0 0
  have hre : Integrable (fun v : Eucl 1 ↦
      Real.exp (-Real.pi * (256 : ℝ) ^ m * ‖v‖ ^ 2)) volume := by
    refine (Complex.reCLM.integrable_comp hc).congr (Eventually.of_forall fun v ↦ ?_)
    have harg : -((Real.pi * (256 : ℝ) ^ m : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 + 0 * ⟪(0 : Eucl 1), v⟫_ℝ =
        ((-Real.pi * (256 : ℝ) ^ m * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    change (Complex.exp _).re = _
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact hre.const_mul ((2 : ℝ) ^ (-(m + 1 : ℤ)) * (16 : ℝ) ^ m)

private lemma integral_termSlow (m : ℕ) :
    ∫ x : Eucl 1, termSlow m x = (2 : ℝ) ^ (-(m + 1 : ℤ)) := by
  have hb : 0 < Real.pi * (256 : ℝ) ^ m := mul_pos Real.pi_pos (pow_pos (by norm_num) m)
  have h0 : (fun x : Eucl 1 ↦ termSlow m x) =
      fun x ↦ ((2 : ℝ) ^ (-(m + 1 : ℤ)) * (16 : ℝ) ^ m) *
        Real.exp (-(Real.pi * (256 : ℝ) ^ m) * ‖x‖ ^ 2) := by
    ext x; dsimp only [termSlow]; ring_nf
  rw [h0, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Eucl 1) hb,
    finrank_euclideanSpace_fin]
  have hpi : Real.pi / (Real.pi * (256 : ℝ) ^ m) = ((256 : ℝ) ^ m)⁻¹ := by
    rw [div_mul_eq_div_div, div_self Real.pi_ne_zero, one_div]
  have hpow : (((256 : ℝ) ^ m)⁻¹) ^ ((1 : ℕ) / 2 : ℝ) = ((16 : ℝ) ^ m)⁻¹ := by
    rw [Real.inv_rpow (by positivity), Nat.cast_one,
      show (256 : ℝ) ^ m = ((16 : ℝ) ^ m) ^ (2 : ℕ) by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      ← Real.rpow_natCast ((16 : ℝ) ^ m) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hpi, hpow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- `varthetaSlow` is integrable on $\mathbb{R}$ (`Integrable varthetaSlow volume`). -/
theorem varthetaSlow_integrable : Integrable varthetaSlow volume := by
  let sReal : Eucl 1 → ℝ := fun x ↦ ∑' m : ℕ, termSlow m x
  have hne : ∀ᵐ x : Eucl 1 ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp
  have hcont_sum : ∀ N : ℕ, Continuous (fun x : Eucl 1 ↦ ∑ m ∈ Finset.range N, termSlow m x) := by
    intro N
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
    | succ N ih => simp_rw [Finset.sum_range_succ]; exact ih.add (continuous_termSlow N)
  have haes : AEStronglyMeasurable sReal volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (hcont_sum N).aestronglyMeasurable) ?_
    filter_upwards [hne] with x hx
    exact (summable_termSlow hx).hasSum.tendsto_sum_nat
  have hfin : HasFiniteIntegral sReal volume := by
    have hle : ∀ x : Eucl 1, ‖sReal x‖ₑ ≤ ∑' m : ℕ, ENNReal.ofReal (termSlow m x) := fun x ↦ by
      by_cases hx : x = 0
      · subst hx
        have hs0 : sReal 0 = 0 := tsum_eq_zero_of_not_summable not_summable_termSlow_zero
        simp [hs0]
      · have hs_nn : 0 ≤ sReal x := tsum_nonneg fun m ↦ termSlow_nonneg m x
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hs_nn,
          ENNReal.ofReal_tsum_of_nonneg (fun m ↦ termSlow_nonneg m x) (summable_termSlow hx)]
    have hlin : (∫⁻ x : Eucl 1, ∑' m : ℕ, ENNReal.ofReal (termSlow m x)) < ⊤ := by
      rw [lintegral_tsum (f := fun m x ↦ ENNReal.ofReal (termSlow m x)) fun m ↦
        (ENNReal.continuous_ofReal.comp (continuous_termSlow m)).measurable.aemeasurable]
      have hterm : ∀ m : ℕ,
          (∫⁻ x : Eucl 1, ENNReal.ofReal (termSlow m x)) =
            ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1 : ℤ))) := fun m ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_termSlow m)
          (Eventually.of_forall (termSlow_nonneg m)), integral_termSlow m]
      simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) summable_two_neg_succ,
        tsum_two_neg_succ]
      simp
    exact (lintegral_mono hle).trans_lt hlin
  exact Complex.ofRealCLM.integrable_comp ⟨haes, hfin⟩

/-- `varthetaSlow` is real and nonnegative everywhere on $\mathbb{R}$. -/
theorem varthetaSlow_nonneg (x : Eucl 1) :
    0 ≤ (varthetaSlow x).re ∧ (varthetaSlow x).im = 0 := by
  rw [varthetaSlow_def, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨tsum_nonneg fun m ↦ termSlow_nonneg m x, rfl⟩

private lemma etaSlow_summable (s : ℝ) :
    Summable (fun m : ℕ ↦ (2 : ℝ) ^ (-(m + 1 : ℤ)) * Real.exp (-Real.pi * s ^ 2 / (256 : ℝ) ^ m)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun m ↦ mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg s))
        (by positivity))))
    summable_two_neg_succ

/-- Monotonicity: `etaSlow` is nonincreasing on $[0, \infty)$. -/
theorem etaSlow_antitoneOn : AntitoneOn etaSlow (Ici 0) := by
  intro s hs t ht hst
  refine Summable.tsum_le_tsum (fun m ↦ ?_) (etaSlow_summable t) (etaSlow_summable s)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsq : s ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [mem_Ici.mp hs]) hst
  nlinarith [Real.pi_pos]

/-- Range bound: `etaSlow t ∈ [0, 1]` for all $t \ge 0$. -/
theorem etaSlow_mem_Icc {t : ℝ} (_ht : 0 ≤ t) : etaSlow t ∈ Icc 0 1 := by
  refine ⟨tsum_nonneg fun _ ↦ by positivity, ?_⟩
  calc etaSlow t ≤ ∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) :=
        Summable.tsum_le_tsum (fun m ↦ mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg t))
            (by positivity)))) (etaSlow_summable t) summable_two_neg_succ
    _ = 1 := tsum_two_neg_succ

/-- Normalization at the origin: `etaSlow 0 = 1`. -/
theorem etaSlow_zero : etaSlow 0 = 1 := by
  rw [etaSlow_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Real.exp_zero, mul_one]
  exact tsum_two_neg_succ

/-- Fourier transform of `varthetaSlow`: $\|\widehat{\vartheta_{\mathrm{slow}}}(\xi)\| =
\eta_{\mathrm{slow}}(\|\xi\|_2)$ for all $\xi \in \mathbb{R}$. -/
theorem norm_fourier_varthetaSlow (ξ : Eucl 1) : ‖𝓕 varthetaSlow ξ‖ = etaSlow ‖ξ‖ := by
  let F : ℕ → Eucl 1 → ℂ := fun m x ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • ((termSlow m x : ℝ) : ℂ)
  have hF_norm : ∀ m x, ‖F m x‖ = termSlow m x := fun m x ↦ by
    simp only [F, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (termSlow_nonneg m x)]
  have hF_int : ∀ m : ℕ, Integrable (F m) volume := fun m ↦ by
    have hF_eq : F m = fun x : Eucl 1 ↦
        Complex.exp (((2 * Real.pi * (-⟪x, ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I) *
          ((termSlow m x : ℝ) : ℂ) :=
      funext fun x ↦ by simp only [F, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    have hcont : Continuous (F m) := by
      rw [hF_eq]
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const).neg)).mul
        continuous_const)).mul (Complex.continuous_ofReal.comp (continuous_termSlow m))
    exact (integrable_termSlow m).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [hF_norm])
  have hF_sum : Summable (fun m : ℕ ↦ ∫ x : Eucl 1, ‖F m x‖) := by
    refine summable_two_neg_succ.congr fun m ↦ ?_
    simp_rw [hF_norm, integral_termSlow]
  have htsum_int := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hae : (fun x : Eucl 1 ↦ ∑' m : ℕ, F m x) =ᵐ[volume]
      fun x : Eucl 1 ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • varthetaSlow x := by
    have hne : ∀ᵐ x : Eucl 1 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hs := Complex.ofRealCLM.summable (summable_termSlow hx)
    simp only [F, Circle.smul_def, smul_eq_mul]
    rw [tsum_mul_left, ← Complex.ofReal_tsum]
    rfl
  have hterm_val : ∀ m : ℕ, (∫ x : Eucl 1, F m x) =
      (((2 : ℝ) ^ (-(m + 1 : ℤ)) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / (256 : ℝ) ^ m) : ℝ) : ℂ) :=
    fun m ↦ by
      have hb : 0 < ((Real.pi * (256 : ℝ) ^ m : ℝ) : ℂ).re := by
        rw [Complex.ofReal_re]
        exact mul_pos Real.pi_pos (pow_pos (by norm_num) m)
      have hrewrite : (fun x : Eucl 1 ↦ F m x) = fun x ↦
          (((2 : ℝ) ^ (-(m + 1 : ℤ)) * (16 : ℝ) ^ m : ℝ) : ℂ) *
            (𝐞 (-⟪x, ξ⟫_ℝ) • cexp (-((Real.pi * (256 : ℝ) ^ m : ℝ) : ℂ) * ‖x‖ ^ 2)) := by
        ext x
        simp only [F, termSlow, Circle.smul_def, smul_eq_mul, Complex.ofReal_mul,
          Complex.ofReal_exp]
        have hexp_eq : cexp (↑(-Real.pi) * ↑((256 : ℝ) ^ m) * ↑(‖x‖ ^ 2)) =
            cexp (-(↑Real.pi * ↑((256 : ℝ) ^ m)) * ↑‖x‖ ^ 2) := by
          congr 1; push_cast; ring
        rw [hexp_eq]; ring
      rw [hrewrite, integral_const_mul, ← Real.fourier_eq,
        fourier_gaussian_innerProductSpace (V := Eucl 1) hb ξ, finrank_euclideanSpace_fin]
      have hc1 : (Real.pi : ℂ) / ((Real.pi * (256 : ℝ) ^ m : ℝ) : ℂ) =
          ((((256 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) := by
        push_cast; rw [div_mul_eq_div_div, div_self (ofReal_ne_zero.mpr Real.pi_ne_zero), one_div]
      have hc2 : ((((256 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) ^ ((1 : ℕ) / 2 : ℂ) =
          ((((16 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) := by
        have hr : ((((256 : ℝ) ^ m)⁻¹ : ℝ) ^ ((1 : ℕ) / 2 : ℝ)) = ((16 : ℝ) ^ m)⁻¹ := by
          rw [Real.inv_rpow (by positivity), Nat.cast_one,
            show (256 : ℝ) ^ m = ((16 : ℝ) ^ m) ^ (2 : ℕ) by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num,
            ← Real.rpow_natCast ((16 : ℝ) ^ m) 2, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [← hr, Complex.ofReal_cpow (by positivity)]
        simp
      have hexp : -(Real.pi : ℂ) ^ 2 * ‖ξ‖ ^ 2 / ((Real.pi * (256 : ℝ) ^ m : ℝ) : ℂ) =
          ((-Real.pi * ‖ξ‖ ^ 2 / (256 : ℝ) ^ m : ℝ) : ℂ) := by
        push_cast
        have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hpi]
      rw [hc1, hc2, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rw [← mul_assoc, mul_assoc ((2 : ℝ) ^ (-(m + 1 : ℤ))), mul_inv_cancel₀ (by positivity),
        mul_one]
  have hf_eq : 𝓕 varthetaSlow ξ = ((etaSlow ‖ξ‖ : ℝ) : ℂ) := by
    rw [Real.fourier_eq, ← integral_congr_ae hae, ← htsum_int]
    simp_rw [hterm_val]
    rw [← Complex.ofReal_tsum]
    rfl
  rw [hf_eq, Complex.norm_real, Real.norm_of_nonneg (etaSlow_mem_Icc (norm_nonneg ξ)).1]

/-- Polynomial decay lower bound: $\frac{e^{-\pi}}{4} s^{-1/4} \le \eta_{\mathrm{slow}}(s)$
for all $s \ge 1$. -/
theorem etaSlow_rpow_le {s : ℝ} (hs : 1 ≤ s) :
    (Real.exp (-Real.pi) / 4) * s ^ (-(1 / 4 : ℝ)) ≤ etaSlow s := by
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_nat_pow_near hs (by norm_num : (1 : ℝ) < 16)
  have hterm := (etaSlow_summable s).le_tsum (k + 1) (fun _ _ ↦ by positivity)
  have h16_pos : (0 : ℝ) < (16 : ℝ) ^ k := by positivity
  have h2_le : s ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    have hr : s ^ (-(1 / 4 : ℝ)) ≤ ((16 : ℝ) ^ k) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h16_pos hk_lo (by norm_num)
    have heq : ((16 : ℝ) ^ k) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [show (16 : ℝ) ^ k = (2 : ℝ) ^ (4 * k) by rw [pow_mul]; norm_num,
        ← Real.rpow_natCast (2 : ℝ) (4 * k), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_intCast (2 : ℝ) (-(k : ℤ))]
      congr 1; push_cast; ring
    exact hr.trans_eq heq
  have hcoeff : (1 / 4 : ℝ) * s ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) + 1 : ℤ)) := by
    have hpow : (2 : ℝ) ^ (-((k + 1 : ℕ) + 1 : ℤ)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [show -((k + 1 : ℕ) + 1 : ℤ) = -(k : ℤ) + (-2 : ℤ) by omega, zpow_add₀ two_ne_zero]
      norm_num; ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_left h2_le (by norm_num)
  have hsq : s ^ 2 ≤ (256 : ℝ) ^ (k + 1) := by
    have hle : s ^ 2 ≤ ((16 : ℝ) ^ (k + 1)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hk_hi.le 2
    refine hle.trans_eq ?_
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hexp : Real.exp (-Real.pi) ≤ Real.exp (-Real.pi * s ^ 2 / (256 : ℝ) ^ (k + 1)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show -Real.pi * s ^ 2 / (256 : ℝ) ^ (k + 1) = -Real.pi * (s ^ 2 / (256 : ℝ) ^ (k + 1)) by
      ring]
    have hdiv : s ^ 2 / (256 : ℝ) ^ (k + 1) ≤ 1 := (div_le_one (by positivity)).mpr hsq
    nlinarith [Real.pi_pos]
  calc (Real.exp (-Real.pi) / 4) * s ^ (-(1 / 4 : ℝ))
      = ((1 / 4 : ℝ) * s ^ (-(1 / 4 : ℝ))) * Real.exp (-Real.pi) := by ring
    _ ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) + 1 : ℤ)) * Real.exp (-Real.pi * s ^ 2 / (256 : ℝ) ^ (k + 1)) :=
        mul_le_mul hcoeff hexp (Real.exp_pos _).le (by positivity)
    _ ≤ etaSlow s := hterm

/-! ### Refutation of Theorem 3.5 Without $\vartheta \in L^2$ -/

private def testBaseProfile : ℝ → ℝ :=
  windowCosSin (3 / 4) (4 / 5) (9 / 10) (19 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private def testBaseFilter : FilterFun 1 :=
  smoothRealFreqFilter1D testBaseProfile
    (contDiff_windowCosSin _ _ _ _ _ _ _ _) (hasCompactSupport_windowCosSin _ _ _ _ _ _ _ _)

private lemma fourier_testBaseFilter (ζ : Eucl 1) :
    𝓕 (⇑testBaseFilter.1) ζ = ((testBaseProfile (ζ 0) : ℝ) : ℂ) :=
  fourier_smoothRealFreqFilter1D _ _ _ ζ

private lemma testBaseFilter_norm_pos : 0 < ‖testBaseFilter.1‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hae : (testBaseFilter.1 : Eucl 1 → ℂ) =ᵐ[volume] 0 := by
    rw [h0]; exact Lp.coeFn_zero ℂ 2 volume
  have h1 := fourier_testBaseFilter (eucl1CLE.symm (17 / 20))
  have h0' : 𝓕 (⇑testBaseFilter.1) (eucl1CLE.symm (17 / 20)) = 0 := by
    rw [fourier_congr_ae hae, Real.fourier_eq]
    simp
  have hprof : testBaseProfile ((eucl1CLE.symm (17 / 20)) 0) = 1 := by
    rw [eucl1CLE_symm_apply]
    exact windowCosSin_eq_one _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)
  rw [h0', hprof, Complex.ofReal_one] at h1
  exact zero_ne_one h1

private lemma testBaseFilter_mul_meyerMother (ζ : Eucl 1) :
    𝓕 (⇑testBaseFilter.1) ζ * 𝓕 (⇑(meyerMother 2 one_lt_two).1) ζ = 𝓕 (⇑testBaseFilter.1) ζ := by
  by_cases hlo : ζ 0 ≤ 3 / 4
  · have hg0 : 𝓕 (⇑testBaseFilter.1) ζ = 0 := by
      rw [fourier_testBaseFilter, testBaseProfile,
        windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _ hlo, Complex.ofReal_zero]
    simp [hg0]
  · by_cases hhi : 19 / 20 ≤ ζ 0
    · have hg0 : 𝓕 (⇑testBaseFilter.1) ζ = 0 := by
        rw [fourier_testBaseFilter, testBaseProfile,
          windowCosSin_eq_zero_of_ge _ _ _ _ _ _ _ _ hhi, Complex.ofReal_zero]
      simp [hg0]
    · push Not at hlo hhi
      have hm_lo : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ζ 0 := by
        have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul zero_le_two]
          norm_num
        have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 3 / 4 :=
          (sq_lt_sq₀ (Real.rpow_pos_of_pos zero_lt_two _).le (by norm_num)).mp hsq
        linarith
      rw [fourier_meyerMother_eq_one 2 one_lt_two hm_lo (by linarith), mul_one]

private lemma scaleMatrix_det (s : ℝ) (hs : 0 < s) :
    |(scaleOrthogonalGL s hs.ne' (1 : Matrix.orthogonalGroup (Fin 1) ℝ) :
      Matrix (Fin 1) (Fin 1) ℝ).det| = s := by
  rw [coe_scaleOrthogonalGL, Matrix.det_smul, Submonoid.coe_one, Matrix.det_one,
    Fintype.card_fin, pow_one, mul_one, abs_of_pos hs]

private lemma scaleMatrix_toEuclideanLin (s : ℝ) (hs : s ≠ 0) (x : Eucl 1) :
    ((scaleOrthogonalGL s hs (1 : Matrix.orthogonalGroup (Fin 1) ℝ) :
      Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x) = s • x := by
  ext i
  fin_cases i
  rw [coe_scaleOrthogonalGL, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  simp

private lemma convL2_dilateTest_eq (k : ℕ) :
    let s : ℝ := (2 : ℝ) ^ ((k : ℤ) + 1)
    let L := scaleOrthogonalGL s (zpow_ne_zero _ two_ne_zero) (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
    let f : L2Signal 1 := dilateL2 L testBaseFilter.1
    let ψ : FilterFun 1 := waveletFilter (meyerMother 2 one_lt_two) L
    Integrable (⇑f) volume ∧
      (∀ ξ : Eucl 1, 𝓕 (⇑f) ξ =
        ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * 𝓕 (⇑testBaseFilter.1) (s⁻¹ • ξ)) ∧
      (∫ x : Eucl 1, ‖f x‖) ^ 2 = s⁻¹ * (∫ x : Eucl 1, ‖testBaseFilter.1 x‖) ^ 2 ∧
      convL2 f ψ = f := by
  intro s L f ψ
  have hs : 0 < s := by positivity
  have hdet : |(L : Matrix (Fin 1) (Fin 1) ℝ).det| = s := scaleMatrix_det s hs
  have hf_eq_smul : f = ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • (dilateFilter1 L testBaseFilter).1 := by
    change dilateL2 L testBaseFilter.1 = _
    rw [val_dilateFilter1, dilateSignal1_def, hdet, smul_smul, ← Complex.ofReal_mul,
      ← Real.rpow_add hs]
    norm_num
  have hf_ae : (f : Eucl 1 → ℂ) =ᵐ[volume]
      fun x ↦ ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (dilateFilter1 L testBaseFilter).1 x := by
    rw [hf_eq_smul]
    exact Lp.coeFn_smul ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) (dilateFilter1 L testBaseFilter).1
  have hf_int : Integrable (⇑f) volume :=
    ((dilateFilter1 L testBaseFilter).2.const_mul _).congr hf_ae.symm
  have hf_fourier : ∀ ξ : Eucl 1, 𝓕 (⇑f) ξ =
      ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * 𝓕 (⇑testBaseFilter.1) (s⁻¹ • ξ) := fun ξ ↦ by
    have hsmul : (fun x ↦ ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (dilateFilter1 L testBaseFilter).1 x) =
        ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • ⇑(dilateFilter1 L testBaseFilter).1 := rfl
    rw [fourier_congr_ae hf_ae ξ, hsmul, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
      fourier_dilateFilter1]
    have htr : (transposeGL L⁻¹ : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ = s⁻¹ • ξ := by
      have hLinv : transposeGL L⁻¹ =
          scaleOrthogonalGL s⁻¹ (inv_ne_zero hs.ne') (1 : Matrix.orthogonalGroup (Fin 1) ℝ) := by
        apply Units.ext
        have hL_inv : (L⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℝ) =
            scaleOrthogonalGL s⁻¹ (inv_ne_zero hs.ne') 1 := by
          apply inv_eq_of_mul_eq_one_right
          apply Units.ext
          rw [Units.val_mul, Units.val_one, coe_scaleOrthogonalGL, coe_scaleOrthogonalGL,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
          simp
        rw [coe_transposeGL, hL_inv, coe_scaleOrthogonalGL,
          Matrix.transpose_smul, Submonoid.coe_one, Matrix.transpose_one]
      rw [hLinv, scaleMatrix_toEuclideanLin]
    rw [htr]
  have hnorm_l1 : (∫ x : Eucl 1, ‖f x‖) ^ 2 = s⁻¹ * (∫ x : Eucl 1, ‖testBaseFilter.1 x‖) ^ 2 := by
    have hae_norm : (fun x : Eucl 1 ↦ ‖f x‖) =ᵐ[volume]
        fun x ↦ s ^ (1 / 2 : ℝ) * ‖testBaseFilter.1 (s • x)‖ := by
      filter_upwards [coeFn_dilateL2 L testBaseFilter.1] with x hx
      rw [show f x = (dilateL2 L testBaseFilter.1) x from rfl, hx, hdet, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), scaleMatrix_toEuclideanLin]
    rw [integral_congr_ae hae_norm, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (volume : Measure (Eucl 1))
        (fun x ↦ ‖testBaseFilter.1 x‖) s (hR := hs.le),
      finrank_euclideanSpace_fin, pow_one, smul_eq_mul,
      show s ^ (1 / 2 : ℝ) * (s⁻¹ * ∫ x : Eucl 1, ‖testBaseFilter.1 x‖) =
        s ^ (-(1 / 2 : ℝ)) * ∫ x : Eucl 1, ‖testBaseFilter.1 x‖ by
        rw [← Real.rpow_neg_one s, ← mul_assoc, ← Real.rpow_add hs]; norm_num,
      mul_pow, ← Real.rpow_natCast (s ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hs.le,
      show (-(1 / 2 : ℝ)) * (2 : ℕ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hconv : convL2 f ψ = f := by
    apply (Lp.fourierTransformₗᵢ (Eucl 1) ℂ).injective
    change 𝓕 (convL2 f ψ) = 𝓕 f
    rw [Lp.ext_iff]
    filter_upwards [fourier_convL2 f ψ, fourier_L2_ae_eq_fourier_L1 f hf_int] with ξ h1 h2
    have hψ_f : 𝓕 (⇑ψ.1) ξ = 𝓕 (⇑(meyerMother 2 one_lt_two).1) (s⁻¹ • ξ) := by
      dsimp only [ψ]
      rw [fourier_waveletFilter_scaleOrthogonal]
      have hLinv : ((((1 : Matrix.orthogonalGroup (Fin 1) ℝ)⁻¹ :
          Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ) = ξ := by
        rw [inv_one, ← Matrix.toEuclideanCLM_apply]
        ext i; fin_cases i; rw [Matrix.toEuclideanCLM_apply_apply]; simp
      rw [hLinv]
    rw [h1, h2, hf_fourier ξ, hψ_f, mul_assoc, testBaseFilter_mul_meyerMother]
  exact ⟨hf_int, hf_fourier, hnorm_l1, hconv⟩

/-- **Refutation of Theorem 3.5 for $\vartheta \in L^1 \setminus L^2$**: `varthetaSlow`
satisfies all integrability, positivity, monotonicity, normalization, and radial Fourier
assumptions of Theorem 3.5 on the Meyer wavelet scattering bank `meyerWaveletBank 2 one_lt_two 0`,
yet for every scaling constant $C > 0$ there exists $f \in L^2(\mathbb{R})$ violating the
depth-$2$ integral upper bound of Theorem 3.5. -/
theorem not_energyRemainder_le_integral_L1_only :
    Integrable varthetaSlow volume ∧
      (∀ x : Eucl 1, 0 ≤ (varthetaSlow x).re ∧ (varthetaSlow x).im = 0) ∧
      AntitoneOn etaSlow (Ici 0) ∧
      (∀ t ≥ 0, etaSlow t ∈ Icc 0 1) ∧
      etaSlow 0 = 1 ∧
      (∀ ξ : Eucl 1, ‖𝓕 varthetaSlow ξ‖ = etaSlow ‖ξ‖) ∧
      ∀ C > 0, ∃ f : L2Signal 1,
        ∫ ξ : Eucl 1, ‖(𝓕 f : L2Signal 1) ξ‖ ^ 2 *
          (1 - ‖𝓕 varthetaSlow ((C * decayFactor (2 ^ (-2 : ℝ)) 0) • ξ)‖ ^ 2) <
          energyRemainder (meyerWaveletBank 2 one_lt_two 0) 2 f := by
  refine ⟨varthetaSlow_integrable, varthetaSlow_nonneg, etaSlow_antitoneOn,
    fun t ht ↦ etaSlow_mem_Icc ht, etaSlow_zero, norm_fourier_varthetaSlow, fun C hC ↦ ?_⟩
  let χ : FilterFun 1 := meyerFather 2 one_lt_two
  let Ψ : Set (FilterFun 1) := meyerWaveletBank 2 one_lt_two 0
  let _ : IsScatteringFilterBank χ Ψ := isScatteringFilterBank_meyer_zero 2 one_lt_two
  let α : ℝ := decayFactor (2 ^ (-2 : ℝ)) 0
  have hα_pos : 0 < α :=
    (decayFactor_mem_Ioo (by positivity) (by norm_num) le_rfl zero_lt_one).1
  have hCα : 0 < C * α := mul_pos hC hα_pos
  let β : ℝ := (Real.exp (-Real.pi) / 4) ^ 2 * (C * α) ^ (-(1 / 2 : ℝ))
  have hβ_pos : 0 < β := mul_pos (sq_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hCα _)
  have hg_sq_pos : 0 < ‖testBaseFilter.1‖ ^ 2 := sq_pos_of_pos testBaseFilter_norm_pos
  let A : ℝ := (∫ x : Eucl 1, ‖testBaseFilter.1 x‖) ^ 2 * ‖χ.1‖ ^ 2
  let B : ℝ := β * ‖testBaseFilter.1‖ ^ 2
  have hB_pos : 0 < B := mul_pos hβ_pos hg_sq_pos
  have hsqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  obtain ⟨k₁, hk₁⟩ := pow_unbounded_of_one_lt ((C * α)⁻¹) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨k₂, hk₂⟩ := pow_unbounded_of_one_lt (A / B) hsqrt2
  let k : ℕ := max k₁ k₂
  let s : ℝ := (2 : ℝ) ^ ((k : ℤ) + 1)
  have hs_pos : 0 < s := by positivity
  have hs_Cα : 1 ≤ C * α * s := by
    have hk_le : (C * α)⁻¹ < (2 : ℝ) ^ k :=
      hk₁.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left k₁ k₂))
    have h2 : (2 : ℝ) ^ k ≤ s := by
      dsimp only [s]
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ one_le_two (by omega)
    have h1 := mul_le_mul_of_nonneg_left (hk_le.le.trans h2) hCα.le
    rwa [mul_inv_cancel₀ hCα.ne'] at h1
  have hAB_lt : A < B * Real.sqrt s := by
    have h1 : A / B < (Real.sqrt 2) ^ k :=
      hk₂.trans_le (pow_le_pow_right₀ hsqrt2.le (le_max_right k₁ k₂))
    have h2 : (Real.sqrt 2) ^ k ≤ Real.sqrt s := by
      have hsq : ((Real.sqrt 2) ^ k) ^ 2 ≤ s := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two]
        dsimp only [s]
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ one_le_two (by omega)
      calc (Real.sqrt 2) ^ k = Real.sqrt (((Real.sqrt 2) ^ k) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt s := Real.sqrt_le_sqrt hsq
    exact ((div_lt_iff₀ hB_pos).mp (h1.trans_le h2)).trans_eq (mul_comm _ _)
  let L := scaleOrthogonalGL s hs_pos.ne' (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
  let f : L2Signal 1 := dilateL2 L testBaseFilter.1
  let ψ : FilterFun 1 := waveletFilter (meyerMother 2 one_lt_two) L
  have hψ_mem : ψ ∈ Ψ := by
    rw [show Ψ = meyerWaveletBank 2 one_lt_two 0 from rfl,
      meyerWaveletBank_def, waveletSet_def, waveletIndexSet_def]
    exact ⟨L, ⟨(k : ℤ) + 1, by omega, 1, Subgroup.mem_top _, rfl⟩, rfl⟩
  obtain ⟨hf_int, hf_fourier, hf_l1_sq, hconv⟩ := convL2_dilateTest_eq k
  have hf_norm_sq : ‖f‖ ^ 2 = ‖testBaseFilter.1‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map]
  have h_lhs :
      ∫ ξ : Eucl 1, ‖(𝓕 f : L2Signal 1) ξ‖ ^ 2 *
        (1 - ‖𝓕 varthetaSlow ((C * α) • ξ)‖ ^ 2) ≤
        ‖testBaseFilter.1‖ ^ 2 - B * (Real.sqrt s)⁻¹ := by
    have h1 : (∫ ξ : Eucl 1, (1 - β * (Real.sqrt s)⁻¹) * ‖(𝓕 f : L2Signal 1) ξ‖ ^ 2) =
        ‖testBaseFilter.1‖ ^ 2 - B * (Real.sqrt s)⁻¹ := by
      rw [integral_const_mul, ← norm_sq_l2Signal, Lp.norm_fourier_eq, hf_norm_sq]
      dsimp only [B]; ring
    rw [← h1]
    refine integral_mono_of_nonneg ?_ ((integrable_norm_sq_l2Signal (𝓕 f)).const_mul _) ?_
    · refine Eventually.of_forall fun ξ ↦ mul_nonneg (sq_nonneg _) ?_
      rw [sub_nonneg, norm_fourier_varthetaSlow]
      have hle1 := (etaSlow_mem_Icc (norm_nonneg ((C * α) • ξ))).2
      simpa using pow_le_pow_left₀ (etaSlow_mem_Icc (norm_nonneg _)).1 hle1 2
    · filter_upwards [fourier_L2_ae_eq_fourier_L1 f hf_int] with ξ hξ
      by_cases hsupp : s⁻¹ * ξ 0 ∈ Ioo (3 / 4 : ℝ) (19 / 20)
      · have hnorm_le : ‖(C * α) • ξ‖ ≤ C * α * s := by
          rw [norm_smul, Real.norm_of_nonneg hCα.le, norm_eucl1_eq]
          have hξ0 : |ξ 0| ≤ s := by
            have hlo : 0 < s⁻¹ * ξ 0 := by linarith [hsupp.1]
            have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs_pos
            have hxi_pos : 0 < ξ 0 := by nlinarith
            rw [abs_of_pos hxi_pos]
            have hhi : s⁻¹ * ξ 0 ≤ 1 := by linarith [hsupp.2]
            calc ξ 0 = s * (s⁻¹ * ξ 0) := by field_simp [hs_pos.ne']
              _ ≤ s * 1 := mul_le_mul_of_nonneg_left hhi hs_pos.le
              _ = s := mul_one s
          exact mul_le_mul_of_nonneg_left hξ0 hCα.le
        have heta_ge : (Real.exp (-Real.pi) / 4) * (C * α * s) ^ (-(1 / 4 : ℝ)) ≤
            etaSlow ‖(C * α) • ξ‖ :=
          (etaSlow_rpow_le hs_Cα).trans
            (etaSlow_antitoneOn (mem_Ici.mpr (norm_nonneg _)) (mem_Ici.mpr (by linarith)) hnorm_le)
        have hsq_ge : β * (Real.sqrt s)⁻¹ ≤ ‖𝓕 varthetaSlow ((C * α) • ξ)‖ ^ 2 := by
          rw [norm_fourier_varthetaSlow]
          have hpow2 := pow_le_pow_left₀ (by positivity) heta_ge 2
          refine le_trans ?_ hpow2
          rw [mul_pow, ← Real.rpow_natCast ((C * α * s) ^ (-(1 / 4 : ℝ))) 2,
            ← Real.rpow_mul (by positivity), show (-(1 / 4 : ℝ)) * (2 : ℕ) = -(1 / 2 : ℝ) by
              norm_num,
            Real.mul_rpow hCα.le hs_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hs_pos.le]
          dsimp only [β]; ring_nf; exact le_rfl
        have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hsq_ge 1)
          (sq_nonneg ‖(𝓕 f : L2Signal 1) ξ‖)
        nlinarith
      · have hg_zero : testBaseProfile (s⁻¹ * ξ 0) = 0 := by
          rcases le_or_gt (s⁻¹ * ξ 0) (3 / 4) with hle | hgt
          · exact windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _ hle
          · have hge : 19 / 20 ≤ s⁻¹ * ξ 0 := by
              by_contra hlt; exact hsupp ⟨hgt, not_le.mp hlt⟩
            exact windowCosSin_eq_zero_of_ge _ _ _ _ _ _ _ _ hge
        have hf_zero : (𝓕 f : L2Signal 1) ξ = 0 := by
          rw [hξ, hf_fourier]
          have h0 : 𝓕 (⇑testBaseFilter.1) (s⁻¹ • ξ) = 0 := by
            rw [fourier_testBaseFilter]
            change ((testBaseProfile (s⁻¹ * ξ 0) : ℝ) : ℂ) = 0
            rw [hg_zero, Complex.ofReal_zero]
          rw [h0, mul_zero]
        simp [hf_zero]
  have h_rhs :
      ‖testBaseFilter.1‖ ^ 2 - A * s⁻¹ ≤ energyRemainder Ψ 2 f := by
    have hrem2 : energyRemainder Ψ 2 f = ∑' φ : Ψ, energyRemainder Ψ 1 (stepPropagator φ.1 f) :=
      energyRemainder_succ_cons χ Ψ (subset_insert χ Ψ) 1 f
    have hsumm : Summable (fun φ : Ψ ↦ energyRemainder Ψ 1 (stepPropagator φ.1 f)) :=
      Summable.of_nonneg_of_le (fun _ ↦ energyRemainder_nonneg Ψ 1 _)
        (fun φ ↦ energyRemainder_le_norm_sq χ Ψ (subset_insert χ Ψ) 1 _)
        (summable_stepPropagator_norm_sq χ Ψ (subset_insert χ Ψ) f).1
    have hle_single : energyRemainder Ψ 1 (modulusL2 f) ≤ energyRemainder Ψ 2 f := by
      have hstep : stepPropagator ψ f = modulusL2 f := by rw [stepPropagator_apply, hconv]
      rw [hrem2, ← hstep]
      exact hsumm.le_tsum ⟨ψ, hψ_mem⟩ (fun _ _ ↦ energyRemainder_nonneg Ψ 1 _)
    have hrem1 : energyRemainder Ψ 1 (modulusL2 f) =
        ‖modulusL2 f‖ ^ 2 - ‖convL2 (modulusL2 f) χ‖ ^ 2 := by
      rw [energyRemainder_succ_cons χ Ψ (subset_insert χ Ψ) 0 (modulusL2 f)]
      have h0 : ∀ φ : Ψ, energyRemainder Ψ 0 (stepPropagator φ.1 (modulusL2 f)) =
          ‖convL2 (modulusL2 f) φ.1‖ ^ 2 := fun φ ↦ by
        rw [energyRemainder_zero, stepPropagator_apply, norm_modulusL2]
      simp_rw [h0]
      exact (IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ) (modulusL2 f)).tsum_eq
    have hmod_int : Integrable (⇑(modulusL2 f)) volume := by
      refine (Complex.ofRealCLM.integrable_comp hf_int.norm).congr ?_
      filter_upwards [coeFn_modulusL2 f] with x hx
      exact hx.symm
    have hmod_l1_eq : (∫ x : Eucl 1, ‖(modulusL2 f) x‖) = ∫ x : Eucl 1, ‖f x‖ := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_modulusL2 f] with x hx
      rw [hx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have hconv_chi : ‖convL2 (modulusL2 f) χ‖ ^ 2 ≤ A * s⁻¹ := by
      rw [norm_convL2_sq]
      have hae_chi :
          (fun ξ : Eucl 1 ↦ ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 * ‖𝓕 (⇑χ.1) ξ‖ ^ 2) =ᵐ[volume]
            fun ξ ↦ ‖𝓕 (⇑(modulusL2 f)) ξ‖ ^ 2 * ‖𝓕 (⇑χ.1) ξ‖ ^ 2 := by
        filter_upwards [fourier_L2_ae_eq_fourier_L1 (modulusL2 f) hmod_int] with ξ hξ
        rw [hξ]
      have hchi_int : Integrable (fun ξ : Eucl 1 ↦ ‖𝓕 (⇑χ.1) ξ‖ ^ 2) volume := by
        refine (integrable_norm_sq_l2Signal (𝓕 χ.1)).congr ?_
        filter_upwards [fourier_L2_ae_eq_fourier_L1 χ.1 χ.2] with ξ hξ
        rw [hξ]
      have hchi_val : (∫ ξ : Eucl 1, ‖𝓕 (⇑χ.1) ξ‖ ^ 2) = ‖χ.1‖ ^ 2 := by
        rw [← Lp.norm_fourier_eq χ.1, norm_sq_l2Signal]
        refine integral_congr_ae ?_
        filter_upwards [fourier_L2_ae_eq_fourier_L1 χ.1 χ.2] with ξ hξ
        rw [hξ]
      rw [integral_congr_ae hae_chi]
      calc (∫ ξ : Eucl 1, ‖𝓕 (⇑(modulusL2 f)) ξ‖ ^ 2 * ‖𝓕 (⇑χ.1) ξ‖ ^ 2)
          ≤ ∫ ξ : Eucl 1, (∫ x : Eucl 1, ‖f x‖) ^ 2 * ‖𝓕 (⇑χ.1) ξ‖ ^ 2 := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
              (hchi_int.const_mul _) (Eventually.of_forall fun ξ ↦ ?_)
            have hle := Real.norm_fourier_le_integral_norm (⇑(modulusL2 f)) ξ
            rw [hmod_l1_eq] at hle
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2) (sq_nonneg _)
        _ = (∫ x : Eucl 1, ‖f x‖) ^ 2 * ‖χ.1‖ ^ 2 := by rw [integral_const_mul, hchi_val]
        _ = A * s⁻¹ := by rw [hf_l1_sq]; dsimp only [A]; ring
    rw [hrem1, norm_modulusL2, hf_norm_sq] at hle_single
    linarith
  have hgap : ‖testBaseFilter.1‖ ^ 2 - B * (Real.sqrt s)⁻¹ < ‖testBaseFilter.1‖ ^ 2 - A * s⁻¹ := by
    have hmul : A * s⁻¹ < B * (Real.sqrt s)⁻¹ := by
      have hinv : 0 < (Real.sqrt s)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hs_pos)
      calc A * s⁻¹ = A * (Real.sqrt s * Real.sqrt s)⁻¹ := by rw [Real.mul_self_sqrt hs_pos.le]
        _ = A * ((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹) := by rw [mul_inv]
        _ < (B * Real.sqrt s) * ((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹) := by gcongr
        _ = B * (Real.sqrt s * (Real.sqrt s)⁻¹) * (Real.sqrt s)⁻¹ := by ring
        _ = B * (Real.sqrt s)⁻¹ := by
            rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hs_pos).ne', mul_one]
    linarith
  exact ⟨f, h_lhs.trans_lt (hgap.trans_le h_rhs)⟩

/-- Failure of square-integrability: `varthetaSlow` does not belong to $L^2(\mathbb{R})$,
confirming why the $L^2$ repair hypothesis in `energyRemainder_le_integral` is indispensable. -/
theorem not_memLp_two_varthetaSlow : ¬ MemLp varthetaSlow 2 volume := by
  intro hl2
  let χ : FilterFun 1 := meyerFather 2 one_lt_two
  let Ψ : Set (FilterFun 1) := meyerWaveletBank 2 one_lt_two 0
  let _ : IsScatteringFilterBank χ Ψ := isScatteringFilterBank_meyer_zero 2 one_lt_two
  obtain ⟨h1, h2, h3, h4, h5, h6, hnot⟩ := not_energyRemainder_le_integral_L1_only
  obtain ⟨C, hC, hbound⟩ := energyRemainder_le_integral χ Ψ
    (isConeAnnulusLocalized_meyerWaveletBank_zero 2 one_lt_two)
    varthetaSlow h1 hl2 h2 etaSlow h3 h4 h5 h6
  obtain ⟨f, hf⟩ := hnot C hC
  have hle := (hbound f 2 le_rfl).2
  simp only [Nat.reduceSub, pow_one] at hle
  exact not_lt_of_ge hle hf

end Papers.arxiv_2406_05121
