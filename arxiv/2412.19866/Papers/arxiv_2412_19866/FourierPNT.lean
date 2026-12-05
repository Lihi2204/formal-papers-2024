module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "Asymptotic expansions for the
   reciprocal Hardy-Littlewood logarithmic integrals", arXiv:2412.19866,
   https://arxiv.org/abs/2412.19866. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.Basic
public import Papers.arxiv_2412_19866.ZetaBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# Fourier Analytic Identity and Integration-by-Parts Tools for the Prime Number Theorem

This auxiliary module adapts the Wiener–Ikehara Fourier identity (cf. Mathlib's
`Mathlib.NumberTheory.LSeries.WienerIkehara`) to an explicit quantitative identity for the
von Mangoldt function, paired with $K$-fold integration by parts and Schwartz-space derivative
formulas needed to establish the super-logarithmic Prime Number Theorem error bound
$\psi(x) - x = O(x / (\log x)^M)$ in `Papers.arxiv_2412_19866.Panaitopol`:

- `vonMangoldt_fourier_identity`: for every compactly supported Schwartz function `Ψ : 𝓢(ℝ, ℂ)`
  and `x ≥ 1`,
  $$\sum_{n=1}^\infty \frac{\Lambda(n)}{n}\widehat{\Psi}\!\left(\frac{\log(n/x)}{2\pi}\right)
    - \int_{-\log x}^\infty \widehat{\Psi}\!\left(\frac{u}{2\pi}\right)\,du
    = \int_{-\infty}^\infty G(1 + it)\,\Psi(t)\,x^{it}\,dt,$$
  where $G$ is `zetaLogDerivReg`.
- `exists_chebyshev_lorentz_const`: uniform Chebyshev–Lorentz bound controlling the difference
  between two test functions whose Fourier transforms satisfy a $(1 + v^2)^{-1}$ bound.
- `norm_integral_mul_cexp_I_le`: $K$-fold integration by parts for compactly supported $C^\infty$
  functions against $e^{i L t}$ (`L ≠ 0`).
- `iteratedDeriv_fourierInv_eq` and `norm_fourier_mul_one_add_sq_le`: exact Schwartz-space
  identities connecting `iteratedDeriv` with multiplication by $(2\pi i w)^k$ under `𝓕⁻` and `𝓕`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries Asymptotics SchwartzMap Function
open scoped Topology ContDiff ComplexConjugate

namespace Papers.arxiv_2412_19866

/-! ### Scaling Constant and Chebyshev–Lorentz Weight -/

/-- Frequency rescaling constant `(2 * π)⁻¹`. -/
noncomputable abbrev fourierScale : ℝ := Real.pi⁻¹ * 2⁻¹

private noncomputable abbrev vmCoerced : ℕ → ℂ :=
  fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)

private noncomputable def vmS₁ (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  ∑' n : ℕ, LSeries.term vmCoerced σ n * φ (fourierScale * Real.log (n / x))

private noncomputable def vmS₂ (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  ((x ^ (1 - σ) : ℝ) : ℂ) *
    ∫ u in Ici (-Real.log x), ((Real.exp (-u * (σ - 1)) : ℝ) : ℂ) * φ (fourierScale * u)

private noncomputable def vmS (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  vmS₁ σ φ x - vmS₂ σ φ x

private lemma vmS₂_one (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    vmS₂ 1 φ x = ∫ u in Ici (-Real.log x), φ (fourierScale * u) := by
  simp [vmS₂]

/-! ### Part 1: Limiting Fourier Identity for the von Mangoldt Function -/

private lemma vm_lSeriesSummable {σ : ℝ} (hσ : 1 < σ) :
    LSeriesSummable vmCoerced (σ : ℂ) := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_
    (fun n ↦ ArithmeticFunction.vonMangoldt_nonneg) zero_le_one (by simpa)
  refine isBigO_of_le' (c := 2 * (Real.log 4 + 4)) _ fun n ↦ ?_
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ ArithmeticFunction.vonMangoldt_nonneg),
    rpow_one, Real.norm_natCast]
  calc ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k
      ≤ ∑ k ∈ Finset.range (2 * n), ArithmeticFunction.vonMangoldt k :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega) fun k _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ (Real.log 4 + 4) * ((2 * n : ℕ) : ℝ) := Chebyshev.sum_range_vonMangoldt_le (2 * n)
    _ = 2 * (Real.log 4 + 4) * (n : ℝ) := by push_cast; ring

private lemma fourierChar_neg_mul_log_div {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    (𝐞 (-(fourierScale * Real.log (n / x) * t)) : ℂ) =
      (x : ℂ) ^ ((t : ℂ) * I) / (n : ℂ) ^ ((t : ℂ) * I) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp [Real.fourierChar_apply, cpow_def_of_ne_zero, hx.ne', hn, ← Complex.exp_sub,
    Real.log_div, Complex.ofReal_log, hx.le, fourierScale]
  congr 1
  field_simp [hpi]
  ring

private lemma vmS₁_fourier_eq (ψ : 𝓢(ℝ, ℂ)) {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ) :
    vmS₁ σ (𝓕 ψ) x = ∫ t : ℝ, LSeries vmCoerced (σ + t * I) * ψ t * (x : ℂ) ^ ((t : ℂ) * I) :=
  calc vmS₁ σ (𝓕 ψ) x
      = ∑' n : ℕ, ∫ t : ℝ, LSeries.term vmCoerced σ n *
          𝐞 (-(fourierScale * Real.log (n / x) * t)) • ψ t := by
        simp [vmS₁, SchwartzMap.fourier_coe, Real.fourier_eq, integral_const_mul]
    _ = ∫ t : ℝ, ∑' n : ℕ, LSeries.term vmCoerced σ n *
          𝐞 (-(fourierScale * Real.log (n / x) * t)) • ψ t := by
        refine integral_tsum_of_summable_integral_norm (fun n ↦ ?_) ?_
        · exact (ψ.integrable.norm.const_mul ‖LSeries.term vmCoerced σ n‖).mono' (by fun_prop)
            (.of_forall fun t ↦ by simp)
        · simpa [integral_const_mul] using
            (vm_lSeriesSummable hσ).norm.mul_right (∫ t : ℝ, ‖ψ t‖)
    _ = _ := by
        congr 1 with t
        rw [LSeries, mul_assoc, ← tsum_mul_right]
        congr 1 with n
        by_cases hn : n = 0
        · simp [hn]
        rw [Circle.smul_def, fourierChar_neg_mul_log_div hx hn]
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hn1 : (n : ℂ) ^ (σ : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hnC)
        have hn2 : (n : ℂ) ^ ((t : ℂ) * I) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hnC)
        simp only [LSeries.term_of_ne_zero hn, smul_eq_mul, cpow_add _ _ hnC]
        field_simp [hn1, hn2]

private lemma mul_integral_exp_mul_fourierChar_eq {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ) (t : ℝ) :
    ((x ^ (1 - σ) : ℝ) : ℂ) *
        ∫ u in Ici (-Real.log x),
          ((Real.exp (-u * (σ - 1)) : ℝ) : ℂ) * 𝐞 (-(t * (fourierScale * u))) =
      (x : ℂ) ^ ((t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I - 1) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hint : ∫ u in Ici (-Real.log x),
        ((Real.exp (-u * (σ - 1)) : ℝ) : ℂ) * 𝐞 (-(t * (fourierScale * u))) =
      ∫ u in Ioi (-Real.log x), Complex.exp (-((σ : ℂ) - 1 + (t : ℂ) * I) * (u : ℂ)) := by
    rw [integral_Ici_eq_integral_Ioi]
    congr 1 with u
    push_cast [Real.fourierChar_apply, ← Complex.exp_add]
    congr 1
    field_simp [hpi]
    ring
  rw [hint, integral_cexp_neg_mul_Ioi_neg_log hx (by simpa using hσ), ofReal_cpow hx.le,
    mul_div_assoc', ← cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
  push_cast
  ring_nf

private lemma vmS₂_fourier_eq (ψ : 𝓢(ℝ, ℂ)) {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ) :
    vmS₂ σ (𝓕 ψ) x =
      ∫ t : ℝ, (1 / ((σ : ℂ) + (t : ℂ) * I - 1)) * ψ t * (x : ℂ) ^ ((t : ℂ) * I) := by
  have hint : IntegrableOn (fun u ↦ Real.exp (-u * (σ - 1))) (Ici (-Real.log x)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    convert exp_neg_integrableOn_Ioi (-Real.log x) (sub_pos.mpr hσ) using 1
    ext u; ring_nf
  calc vmS₂ σ (𝓕 ψ) x
      = ((x ^ (1 - σ) : ℝ) : ℂ) * ∫ u in Ici (-Real.log x),
          ∫ t : ℝ, ((Real.exp (-u * (σ - 1)) : ℝ) : ℂ) •
            𝐞 (-(t * (fourierScale * u))) • ψ t := by
        simp_rw [vmS₂, SchwartzMap.fourier_coe, Real.fourier_real_eq, ← smul_eq_mul,
          ← integral_smul]
    _ = ((x ^ (1 - σ) : ℝ) : ℂ) * ∫ t : ℝ, ∫ u in Ici (-Real.log x),
          ((Real.exp (-u * (σ - 1)) : ℝ) : ℂ) •
            𝐞 (-(t * (fourierScale * u))) • ψ t := by
        congr 1
        refine integral_integral_swap ?_
        refine (Integrable.mul_prod hint ψ.integrable.norm).mono' (by fun_prop) ?_
        exact .of_forall fun ⟨u, t⟩ ↦ by simp [Complex.norm_exp]
    _ = _ := by
        rw [← integral_const_mul]
        congr 1 with t
        simp_rw [Circle.smul_def, smul_smul, smul_eq_mul, integral_mul_const]
        rw [← mul_assoc, mul_integral_exp_mul_fourierChar_eq hx hσ]
        ring

private lemma continuous_cpow_mul_I {x : ℝ} (hx : 0 < x) :
    Continuous fun t : ℝ ↦ (x : ℂ) ^ ((t : ℂ) * I) :=
  continuous_const.cpow (by fun_prop) (by simp [hx])

private lemma vmS_fourier_eq_of_gt_one {ψ : 𝓢(ℝ, ℂ)} (hψ : HasCompactSupport ψ)
    {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ) :
    vmS σ (𝓕 ψ) x =
      ∫ t : ℝ, zetaLogDerivReg ((σ : ℂ) + (t : ℂ) * I) * ψ t * (x : ℂ) ^ ((t : ℂ) * I) := by
  have hσt (t : ℝ) : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
  have hne (t : ℝ) : (σ : ℂ) + (t : ℂ) * I - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hσ)
  have hcpow := continuous_cpow_mul_I hx
  have hG_contOn : ContinuousOn zetaLogDerivReg {s : ℂ | 1 ≤ s.re} :=
    fun s hs ↦ (differentiableAt_zetaLogDerivReg hs).continuousAt.continuousWithinAt
  have hGc : Continuous fun t : ℝ ↦ zetaLogDerivReg ((σ : ℂ) + (t : ℂ) * I) :=
    hG_contOn.comp_continuous (by fun_prop) fun t ↦ (hσt t).le
  have hint₁ : Integrable fun t : ℝ ↦
      zetaLogDerivReg ((σ : ℂ) + (t : ℂ) * I) * ψ t * (x : ℂ) ^ ((t : ℂ) * I) :=
    ((hGc.mul ψ.continuous).mul hcpow).integrable_of_hasCompactSupport hψ.mul_left.mul_right
  have hint₂ : Integrable fun t : ℝ ↦
      (1 / ((σ : ℂ) + (t : ℂ) * I - 1)) * ψ t * (x : ℂ) ^ ((t : ℂ) * I) := by
    have hcont : Continuous fun t : ℝ ↦
        (1 / ((σ : ℂ) + (t : ℂ) * I - 1)) * ψ t * (x : ℂ) ^ ((t : ℂ) * I) := by
      fun_prop (disch := exact hne)
    exact hcont.integrable_of_hasCompactSupport hψ.mul_left.mul_right
  rw [vmS, vmS₁_fourier_eq ψ hx hσ, vmS₂_fourier_eq ψ hx hσ, sub_eq_iff_eq_add,
    ← integral_add hint₁ hint₂]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [zetaLogDerivReg_eq_LSeries_sub (hσt t)]
  simp only [one_div]
  ring

/-! ### Chebyshev–Lorentz Weight and Dominated Convergence to `σ = 1` -/

private noncomputable def lorentzWeight (t : ℝ) : ℝ :=
  (t * (1 + (fourierScale * Real.log t) ^ 2))⁻¹

private lemma lorentzWeight_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ lorentzWeight t := by
  unfold lorentzWeight; positivity

private lemma hasDerivAt_lorentzWeight {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt lorentzWeight
      (-(fourierScale ^ 2 * (Real.log t + 1) ^ 2 +
        (1 - fourierScale) * (1 + fourierScale)) * lorentzWeight t ^ 2) t := by
  have h1 : HasDerivAt (fun u ↦ u * (1 + (fourierScale * Real.log u) ^ 2))
      (1 + 2 * fourierScale ^ 2 * Real.log t + (fourierScale * Real.log t) ^ 2) t := by
    have hlog : HasDerivAt (fun u ↦ (fourierScale * Real.log u) ^ 2)
        (2 * (fourierScale * Real.log t) * (fourierScale * t⁻¹)) t := by
      simpa using (((Real.hasDerivAt_log ht).const_mul fourierScale).fun_pow 2)
    have hadd := hlog.const_add (1 : ℝ)
    have hmul := (hasDerivAt_id' t).mul hadd
    convert hmul using 1
    field_simp [ht]
    ring
  have hne : t * (1 + (fourierScale * Real.log t) ^ 2) ≠ 0 := by
    refine mul_ne_zero ht ?_
    positivity
  unfold lorentzWeight
  convert h1.fun_inv hne using 1
  field_simp [hne]
  ring

private lemma antitoneOn_lorentzWeight : AntitoneOn lorentzWeight (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun t ht ↦ (hasDerivAt_lorentzWeight (ne_of_gt ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_lorentzWeight (ne_of_gt (interior_subset ht))).hasDerivWithinAt)
    fun t _ ↦ ?_
  have hpi : Real.pi⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) Real.two_le_pi
  have hscale_lt : fourierScale < 1 := by
    unfold fourierScale
    nlinarith
  have hpos : 0 < fourierScale ^ 2 * (Real.log t + 1) ^ 2 +
      (1 - fourierScale) * (1 + fourierScale) := by
    have h1 : 0 < 1 - fourierScale := sub_pos.mpr hscale_lt
    have h2 : 0 < 1 + fourierScale := by unfold fourierScale; positivity
    positivity
  simp only [neg_mul, Left.neg_nonpos_iff]
  positivity

private lemma integrableOn_mul_lorentzWeight_div {a c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * lorentzWeight (t / c)) (Ici 0) := by
  have hfun : EqOn (fun t : ℝ ↦ t⁻¹ • (a * c * (1 + (fourierScale *
        (Real.log t - Real.log c)) ^ 2)⁻¹))
      (fun t ↦ a * lorentzWeight (t / c)) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hden : 0 < 1 + (fourierScale * (Real.log t - Real.log c)) ^ 2 := by positivity
    simp only [smul_eq_mul, lorentzWeight, Real.log_div ht0.ne' hc.ne']
    field_simp [ht0.ne', hc.ne', hden.ne']
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hcomp : Integrable (fun u : ℝ ↦
      a * c * (1 + (fourierScale * (u - Real.log c)) ^ 2)⁻¹) := by
    have hbase : Integrable (fun u : ℝ ↦ (1 + (fourierScale * u) ^ 2)⁻¹) := by
      have hscale : fourierScale ≠ 0 := by unfold fourierScale; positivity
      simpa using (integrable_inv_one_add_sq.comp_mul_left' hscale)
    exact (hbase.comp_sub_right (Real.log c)).const_mul (a * c)
  exact ((integrableOn_comp_log_Ioi_zero _).2 hcomp).congr_fun hfun measurableSet_Ioi

private lemma antitoneOn_inv_mul_lorentzWeight_div {x : ℝ} (hx : 0 < x) (n : ℕ) :
    AntitoneOn (fun t ↦ x⁻¹ * lorentzWeight (t / x)) (Ioc 0 n) := by
  intro u hu v hv huv
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hx.le)
  exact antitoneOn_lorentzWeight (div_pos hu.1 hx) (div_pos hv.1 hx) (by gcongr)

private lemma inv_mul_lorentzWeight_div {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    x⁻¹ * lorentzWeight (t / x) = (t * (1 + (fourierScale * Real.log (t / x)) ^ 2))⁻¹ := by
  rw [lorentzWeight, ← mul_inv, ← mul_assoc, mul_div_cancel₀ t hx]

private lemma antitone_ite_lorentzWeight {x : ℝ} (hx : 0 < x) :
    Antitone fun i : ℕ ↦ if i = 0 then (1 : ℝ) else x⁻¹ * lorentzWeight (i / x) := by
  intro i j hij
  rcases eq_or_ne j 0 with rfl | hj
  · simp [Nat.le_zero.mp hij]
  simp only [hj, ↓reduceIte]
  split_ifs with hi
  · rw [inv_mul_lorentzWeight_div hx.ne']
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    exact inv_le_one_of_one_le₀ <| one_le_mul_of_one_le_of_one_le hj1 <|
      le_add_of_nonneg_right (sq_nonneg _)
  · apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hx.le)
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    exact antitoneOn_lorentzWeight (div_pos hi_pos hx) (div_pos hj_pos hx) (by gcongr)

private noncomputable def chebWeightConst : ℝ :=
  1 + ∫ t in Ioi (0 : ℝ), lorentzWeight t

private lemma chebWeightConst_pos : 0 < chebWeightConst := by
  unfold chebWeightConst
  have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), lorentzWeight t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ lorentzWeight_nonneg (le_of_lt ht)
  linarith

private lemma sum_range_ite_lorentzWeight_le {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    ∑ i ∈ Finset.range n, (if i = 0 then (1 : ℝ) else x⁻¹ * lorentzWeight (i / x)) ≤
      chebWeightConst := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rcases n with _ | m
  · simpa using chebWeightConst_pos.le
  simp only [Finset.sum_range_succ', Nat.add_one_ne_zero, ↓reduceIte]
  rw [add_comm _ (1 : ℝ)]
  unfold chebWeightConst
  gcongr
  have hint_m : IntegrableOn (fun t ↦ x⁻¹ * lorentzWeight (t / x)) (Icc 0 m) :=
    (integrableOn_mul_lorentzWeight_div (a := x⁻¹) hx₀).mono_set Icc_subset_Ici_self
  have hint_Ioi : IntegrableOn lorentzWeight (Ioi 0) := by
    have h := (integrableOn_mul_lorentzWeight_div (a := 1) (c := 1) zero_lt_one).mono_set
      Ioi_subset_Ici_self
    simpa using h
  calc ∑ k ∈ Finset.range m, x⁻¹ * lorentzWeight (((k + 1 : ℕ) : ℝ) / x)
      ≤ ∫ t in (0 : ℝ)..(m : ℝ), x⁻¹ * lorentzWeight (t / x) := by
        simpa using @AntitoneOn.sum_le_integral_of_integrableOn 0 m
          (fun t ↦ x⁻¹ * lorentzWeight (t / x))
          (by simpa using antitoneOn_inv_mul_lorentzWeight_div hx₀ m)
          (by simpa using hint_m)
    _ = ∫ t in (0 : ℝ)..((m : ℝ) / x), lorentzWeight t := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div lorentzWeight
          hx₀.ne', zero_div, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hx₀.ne', one_mul]
    _ ≤ ∫ t in Ioi (0 : ℝ), lorentzWeight t := by
        rw [intervalIntegral.integral_of_le (by positivity)]
        exact setIntegral_mono_set hint_Ioi
          (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht ↦
            lorentzWeight_nonneg ht.le)
          Ioc_subset_Ioi_self.eventuallySubset

private lemma bound_sum_vonMangoldt_lorentz {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    ∑ i ∈ Finset.range n,
        (ArithmeticFunction.vonMangoldt i / i) * (1 + (fourierScale * Real.log (i / x)) ^ 2)⁻¹ ≤
      (Real.log 4 + 4) * chebWeightConst := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hC_nn : 0 ≤ Real.log 4 + 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  calc ∑ i ∈ Finset.range n,
          (ArithmeticFunction.vonMangoldt i / i) * (1 + (fourierScale * Real.log (i / x)) ^ 2)⁻¹
      ≤ ∑ i ∈ Finset.range n,
          ArithmeticFunction.vonMangoldt i *
            (if i = 0 then (1 : ℝ) else x⁻¹ * lorentzWeight (i / x)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i = 0
        · simp [hi]
        · simp only [hi, ↓reduceIte, inv_mul_lorentzWeight_div hx₀.ne']
          rw [mul_inv, div_eq_mul_inv, mul_assoc]
    _ ≤ ∑ i ∈ Finset.range n,
          (Real.log 4 + 4) * (if i = 0 then (1 : ℝ) else x⁻¹ * lorentzWeight (i / x)) :=
        Finset.sum_mul_le_sum_mul_of_sum_range_le
          (fun k _ ↦ by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
            exact Chebyshev.sum_range_vonMangoldt_le k)
          (fun i ↦ by
            simp only [Pi.zero_apply]
            split_ifs
            · exact zero_le_one
            · exact mul_nonneg (inv_nonneg.mpr hx₀.le) (lorentzWeight_nonneg (by positivity)))
          ((antitone_ite_lorentzWeight hx₀).antitoneOn _)
    _ ≤ (Real.log 4 + 4) * chebWeightConst := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_range_ite_lorentzWeight_le hx n) hC_nn

private lemma summable_vonMangoldt_lorentz {x : ℝ} (hx : 1 ≤ x) :
    Summable fun n : ℕ ↦
      (ArithmeticFunction.vonMangoldt n / n) * (1 + (fourierScale * Real.log (n / x)) ^ 2)⁻¹ :=
  summable_of_sum_range_le
    (fun n ↦ mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
      (by positivity))
    (fun n ↦ bound_sum_vonMangoldt_lorentz hx n)

private lemma norm_fourier_le_schwartz_lorentz (Ψ : 𝓢(ℝ, ℂ)) (u : ℝ) :
    ‖(𝓕 Ψ) u‖ ≤ ((𝓕 Ψ).seminorm ℝ 0 0 + (𝓕 Ψ).seminorm ℝ 2 0) * (1 + u ^ 2)⁻¹ := by
  have h0 : ‖(𝓕 Ψ) u‖ ≤ (𝓕 Ψ).seminorm ℝ 0 0 := by
    simpa using SchwartzMap.le_seminorm ℝ 0 0 (𝓕 Ψ) u
  have h2 : u ^ 2 * ‖(𝓕 Ψ) u‖ ≤ (𝓕 Ψ).seminorm ℝ 2 0 := by
    simpa [Real.norm_eq_abs, sq_abs] using SchwartzMap.le_seminorm ℝ 2 0 (𝓕 Ψ) u
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2)]
  nlinarith

private lemma tendsto_vmS₁ (Ψ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x) :
    Tendsto (fun σ : ℝ ↦ vmS₁ σ (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (vmS₁ 1 (𝓕 Ψ) x)) := by
  set Q : ℝ := (𝓕 Ψ).seminorm ℝ 0 0 + (𝓕 Ψ).seminorm ℝ 2 0
  simp only [vmS₁]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_vonMangoldt_lorentz hx).mul_left Q) (fun n ↦ ?_) ?_
  · refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [LSeries.term] using continuous_const
    · simp only [LSeries.term, hn, ↓reduceIte]
      fun_prop (disch := simp [hn])
  · refine eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) n ↦ ?_
    rw [norm_mul]
    have hterm : ‖LSeries.term vmCoerced (σ : ℂ) n‖ ≤ ‖LSeries.term vmCoerced 1 n‖ :=
      LSeries.norm_term_le_of_re_le_re _ (by simpa using hσ.le) n
    have hterm1 : ‖LSeries.term vmCoerced 1 n‖ = ArithmeticFunction.vonMangoldt n / n := by
      by_cases hn : n = 0
      · simp [hn, LSeries.term]
      · simp [LSeries.term_of_ne_zero hn, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hf := norm_fourier_le_schwartz_lorentz Ψ (fourierScale * Real.log (n / x))
    calc ‖LSeries.term vmCoerced (σ : ℂ) n‖ * ‖(𝓕 Ψ) (fourierScale * Real.log (n / x))‖
        ≤ (ArithmeticFunction.vonMangoldt n / n) *
            (Q * (1 + (fourierScale * Real.log (n / x)) ^ 2)⁻¹) := by
          rw [← hterm1]
          exact mul_le_mul hterm hf (norm_nonneg _) (norm_nonneg _)
      _ = Q * ((ArithmeticFunction.vonMangoldt n / n) *
            (1 + (fourierScale * Real.log (n / x)) ^ 2)⁻¹) := by ring

private lemma tendsto_vmS₂ (Ψ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x) :
    Tendsto (fun σ : ℝ ↦ vmS₂ σ (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (vmS₂ 1 (𝓕 Ψ) x)) := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hscale : fourierScale ≠ 0 := by unfold fourierScale; positivity
  unfold vmS₂
  apply Tendsto.mul
  · exact (Continuous.tendsto (by fun_prop (disch := simp [hx₀.ne'])) 1).mono_left
      nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ x * ‖(𝓕 Ψ) (fourierScale * u)‖)
    (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (((𝓕 Ψ).integrable.comp_mul_left' hscale).norm.const_mul x).restrict
    (.of_forall fun u ↦ (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ hσ
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u (hu : -Real.log x ≤ u)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  gcongr
  calc Real.exp (-u * (σ - 1))
      ≤ Real.exp (Real.log x) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.log_nonneg hx, hσ.1, hσ.2])
    _ = x := Real.exp_log hx₀

private lemma tendsto_integral_zetaLogDerivReg_mul {Ψ : 𝓢(ℝ, ℂ)} (hΨ : HasCompactSupport Ψ)
    {x : ℝ} (hx : 1 ≤ x) :
    Tendsto (fun σ : ℝ ↦
        ∫ t : ℝ, zetaLogDerivReg ((σ : ℂ) + (t : ℂ) * I) * Ψ t * (x : ℂ) ^ ((t : ℂ) * I))
      (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, zetaLogDerivReg (1 + (t : ℂ) * I) * Ψ t * (x : ℂ) ^ ((t : ℂ) * I))) := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hcpow := continuous_cpow_mul_I hx₀
  have hG_contOn : ContinuousOn zetaLogDerivReg {s : ℂ | 1 ≤ s.re} :=
    fun s hs ↦ (differentiableAt_zetaLogDerivReg hs).continuousAt.continuousWithinAt
  have hGc : Continuous fun p : ℝ × ℝ ↦ zetaLogDerivReg ((max p.1 1 : ℝ) + (p.2 : ℂ) * I) :=
    hG_contOn.comp_continuous (by fun_prop) fun p ↦ by simp
  have hF : Continuous (uncurry fun σ t : ℝ ↦
      zetaLogDerivReg ((max σ 1 : ℝ) + (t : ℂ) * I) * Ψ t * (x : ℂ) ^ ((t : ℂ) * I)) :=
    (hGc.mul (Ψ.continuous.comp continuous_snd)).mul (hcpow.comp continuous_snd)
  have hI (σ : ℝ) : ∫ t in tsupport Ψ,
        zetaLogDerivReg ((max σ 1 : ℝ) + (t : ℂ) * I) * Ψ t * (x : ℂ) ^ ((t : ℂ) * I) =
      ∫ t : ℝ,
        zetaLogDerivReg ((max σ 1 : ℝ) + (t : ℂ) * I) * Ψ t * (x : ℂ) ^ ((t : ℂ) * I) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport ht]
  have hlim := (continuous_parametric_integral_of_continuous (μ := volume) hF hΨ).tendsto 1
  simp_rw [hI] at hlim
  simp only [max_self, Complex.ofReal_one] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  simp only [max_eq_left hσ.le]

/-- **Quantitative limiting Fourier identity** for the von Mangoldt function:
for every compactly supported Schwartz function `Ψ : 𝓢(ℝ, ℂ)` and `x ≥ 1`,
$$\sum_{n=1}^\infty \frac{\Lambda(n)}{n}\widehat{\Psi}\!\left(\frac{\log(n/x)}{2\pi}\right)
  - \int_{-\log x}^\infty \widehat{\Psi}\!\left(\frac{u}{2\pi}\right)\,du
  = \int_{-\infty}^\infty G(1 + it)\,\Psi(t)\,x^{it}\,dt.$$ -/
theorem vonMangoldt_fourier_identity {Ψ : 𝓢(ℝ, ℂ)} (hΨ : HasCompactSupport Ψ)
    {x : ℝ} (hx : 1 ≤ x) :
    (∑' n : ℕ, LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
        (𝓕 Ψ) (fourierScale * Real.log (n / x))) -
      ∫ u in Ici (-Real.log x), (𝓕 Ψ) (fourierScale * u) =
    ∫ t : ℝ, zetaLogDerivReg (1 + (t : ℂ) * I) * Ψ t * (x : ℂ) ^ ((t : ℂ) * I) := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hLHS : Tendsto (fun σ : ℝ ↦ vmS σ (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (vmS 1 (𝓕 Ψ) x)) :=
    (tendsto_vmS₁ Ψ hx).sub (tendsto_vmS₂ Ψ hx)
  have hRHS := tendsto_integral_zetaLogDerivReg_mul hΨ hx
  have heq : (fun σ : ℝ ↦ vmS σ (𝓕 Ψ) x) =ᶠ[𝓝[>] 1]
      fun σ : ℝ ↦
        ∫ t : ℝ, zetaLogDerivReg ((σ : ℂ) + (t : ℂ) * I) * Ψ t * (x : ℂ) ^ ((t : ℂ) * I) :=
    eventuallyEq_nhdsWithin_iff.mpr (.of_forall fun σ hσ ↦
      vmS_fourier_eq_of_gt_one hΨ hx₀ hσ)
  have huniq := tendsto_nhds_unique_of_eventuallyEq hLHS hRHS heq
  simpa only [vmS, vmS₁, vmS₂_one, Complex.ofReal_one] using huniq

/-- Summability of the weighted von Mangoldt series against the Fourier transform of any
Schwartz function `φ : 𝓢(ℝ, ℂ)` for `x ≥ 1`. -/
theorem summable_vonMangoldt_mul_fourier (φ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x) :
    Summable fun n : ℕ ↦
      LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
        (𝓕 φ) (fourierScale * Real.log (n / x)) := by
  set Q : ℝ := (𝓕 φ).seminorm ℝ 0 0 + (𝓕 φ).seminorm ℝ 2 0
  refine Summable.of_norm_bounded ((summable_vonMangoldt_lorentz hx).mul_left Q) fun n ↦ ?_
  rw [norm_mul]
  have hterm1 : ‖LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n‖ =
      ArithmeticFunction.vonMangoldt n / n := by
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · simp [LSeries.term_of_ne_zero hn, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  rw [hterm1]
  have hf := norm_fourier_le_schwartz_lorentz φ (fourierScale * Real.log (n / x))
  calc (ArithmeticFunction.vonMangoldt n / n) * ‖(𝓕 φ) (fourierScale * Real.log (n / x))‖
      ≤ (ArithmeticFunction.vonMangoldt n / n) *
          (Q * (1 + (fourierScale * Real.log (n / x)) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hf
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
    _ = Q * ((ArithmeticFunction.vonMangoldt n / n) *
          (1 + (fourierScale * Real.log (n / x)) ^ 2)⁻¹) := by ring

/-- **Uniform Chebyshev–Lorentz bound**: if `φ : 𝓢(ℝ, ℂ)` has `‖(𝓕 φ) v‖ ≤ M * (1 + v^2)⁻¹` for
all `v : ℝ`, then the von Mangoldt sum minus integral for `𝓕 φ` is bounded by `K * M`, with `K`
independent of `φ`, `M`, and `x ≥ 1`. -/
theorem exists_chebyshev_lorentz_const :
    ∃ K : ℝ, 0 < K ∧ ∀ (φ : 𝓢(ℝ, ℂ)) {M : ℝ}, 0 ≤ M →
      (∀ v : ℝ, ‖(𝓕 φ) v‖ ≤ M * (1 + v ^ 2)⁻¹) →
      ∀ {x : ℝ}, 1 ≤ x →
        ‖(∑' n : ℕ, LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
            (𝓕 φ) (fourierScale * Real.log (n / x))) -
          ∫ u in Ici (-Real.log x), (𝓕 φ) (fourierScale * u)‖ ≤ K * M := by
  have hscale_pos : 0 < fourierScale := by unfold fourierScale; positivity
  set I_lor : ℝ := ∫ u : ℝ, (1 + (fourierScale * u) ^ 2)⁻¹
  have hI_lor_nonneg : 0 ≤ I_lor := integral_nonneg fun _ ↦ by positivity
  have hlog4_pos : 0 < Real.log 4 + 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  set K : ℝ := (Real.log 4 + 4) * chebWeightConst + I_lor
  have hK_pos : 0 < K := by
    have h1 : 0 < (Real.log 4 + 4) * chebWeightConst :=
      mul_pos hlog4_pos chebWeightConst_pos
    linarith
  refine ⟨K, hK_pos, fun φ M hM hbd x hx ↦ ?_⟩
  let f (n : ℕ) : ℂ :=
    LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n *
      (𝓕 φ) (fourierScale * Real.log (n / x))
  let g (n : ℕ) : ℝ :=
    (ArithmeticFunction.vonMangoldt n / n) * (1 + (fourierScale * Real.log (n / x)) ^ 2)⁻¹
  have hg_nonneg (n : ℕ) : 0 ≤ g n :=
    mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
      (by positivity)
  have hterm_bd (n : ℕ) : ‖f n‖ ≤ M * g n := by
    dsimp only [f, g]
    rw [norm_mul]
    have hterm1 : ‖LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) 1 n‖ =
        ArithmeticFunction.vonMangoldt n / n := by
      by_cases hn : n = 0
      · simp [hn, LSeries.term]
      · simp [LSeries.term_of_ne_zero hn, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [hterm1]
    have hf := hbd (fourierScale * Real.log (n / x))
    calc (ArithmeticFunction.vonMangoldt n / n) * ‖(𝓕 φ) (fourierScale * Real.log (n / x))‖
        ≤ (ArithmeticFunction.vonMangoldt n / n) *
            (M * (1 + (fourierScale * Real.log (n / x)) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hf
            (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
      _ = M * ((ArithmeticFunction.vonMangoldt n / n) *
            (1 + (fourierScale * Real.log (n / x)) ^ 2)⁻¹) := by ring
  have hsumm_g : Summable g := summable_vonMangoldt_lorentz hx
  have hsumm_norm : Summable fun n : ℕ ↦ ‖f n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd (hsumm_g.mul_left M)
  have h1 : ‖∑' n : ℕ, f n‖ ≤ (Real.log 4 + 4) * chebWeightConst * M := by
    have htsum_g : ∑' n : ℕ, g n ≤ (Real.log 4 + 4) * chebWeightConst :=
      tsum_le_of_sum_range_le hg_nonneg (bound_sum_vonMangoldt_lorentz hx)
    calc ‖∑' n : ℕ, f n‖
        ≤ ∑' n : ℕ, ‖f n‖ := norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' n : ℕ, M * g n := hsumm_norm.tsum_le_tsum hterm_bd (hsumm_g.mul_left M)
      _ = M * ∑' n : ℕ, g n := tsum_mul_left
      _ ≤ M * ((Real.log 4 + 4) * chebWeightConst) := mul_le_mul_of_nonneg_left htsum_g hM
      _ = (Real.log 4 + 4) * chebWeightConst * M := by ring
  have h2 : ‖∫ u in Ici (-Real.log x), (𝓕 φ) (fourierScale * u)‖ ≤ I_lor * M := by
    have hint : Integrable (fun u : ℝ ↦ M * (1 + (fourierScale * u) ^ 2)⁻¹) :=
      (integrable_inv_one_add_sq.comp_mul_left' hscale_pos.ne').const_mul M
    calc ‖∫ u in Ici (-Real.log x), (𝓕 φ) (fourierScale * u)‖
        ≤ ∫ u in Ici (-Real.log x), M * (1 + (fourierScale * u) ^ 2)⁻¹ :=
          norm_integral_le_of_norm_le (f := fun u ↦ (𝓕 φ) (fourierScale * u)) hint.integrableOn
            (.of_forall fun u ↦ hbd (fourierScale * u))
      _ ≤ ∫ u : ℝ, M * (1 + (fourierScale * u) ^ 2)⁻¹ :=
          setIntegral_le_integral hint (.of_forall fun u ↦ by positivity)
      _ = M * I_lor := integral_const_mul M _
      _ = I_lor * M := mul_comm M I_lor
  calc ‖(∑' n : ℕ, f n) - ∫ u in Ici (-Real.log x), (𝓕 φ) (fourierScale * u)‖
      ≤ ‖∑' n : ℕ, f n‖ + ‖∫ u in Ici (-Real.log x), (𝓕 φ) (fourierScale * u)‖ :=
        norm_sub_le _ _
    _ ≤ (Real.log 4 + 4) * chebWeightConst * M + I_lor * M := add_le_add h1 h2
    _ = K * M := by dsimp only [K]; ring

/-! ### Part 2: `K`-Fold Integration by Parts for Compactly Supported Smooth Functions -/

private lemma integral_mul_cexp_I_step {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hsupp : HasCompactSupport F) {L : ℝ} (hL : L ≠ 0) :
    ∫ t : ℝ, F t * Complex.exp ((L : ℂ) * (t : ℂ) * I) =
      -(I * (L : ℂ))⁻¹ * ∫ t : ℝ, deriv F t * Complex.exp ((L : ℂ) * (t : ℂ) * I) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hsupp.isBounded
  set B : ℝ := max R 0 + 1
  have hB_pos : 0 < B := by positivity
  have hsupp_in : ∀ t : ℝ, B ≤ |t| → F t = 0 ∧ deriv F t = 0 := by
    intro t ht
    have hnot : t ∉ tsupport F := by
      intro hmem
      have hball := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
      have : R < B := by dsimp only [B]; linarith [le_max_left R 0]
      linarith
    have h0 : F =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact ⟨h0.self_of_nhds, by rw [h0.deriv_eq]; simp⟩
  have hzero_F : ∀ t : ℝ, t ∉ Ioc (-B) B → F t * Complex.exp ((L : ℂ) * (t : ℂ) * I) = 0 := by
    intro t ht
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
    have habs : B ≤ |t| := by
      rcases ht with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [(hsupp_in t habs).1, zero_mul]
  have hzero_dF : ∀ t : ℝ, t ∉ Ioc (-B) B →
      deriv F t * Complex.exp ((L : ℂ) * (t : ℂ) * I) = 0 := by
    intro t ht
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
    have habs : B ≤ |t| := by
      rcases ht with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [(hsupp_in t habs).2, zero_mul]
  have hI_F : ∫ t : ℝ, F t * Complex.exp ((L : ℂ) * (t : ℂ) * I) =
      ∫ t in (-B)..B, F t * Complex.exp ((L : ℂ) * (t : ℂ) * I) := by
    rw [intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_F).symm
  have hI_dF : ∫ t : ℝ, deriv F t * Complex.exp ((L : ℂ) * (t : ℂ) * I) =
      ∫ t in (-B)..B, deriv F t * Complex.exp ((L : ℂ) * (t : ℂ) * I) := by
    rw [intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_dF).symm
  rw [hI_F, hI_dF]
  set v : ℝ → ℂ := fun t ↦ (I * (L : ℂ))⁻¹ * Complex.exp ((L : ℂ) * (t : ℂ) * I)
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (Complex.exp ((L : ℂ) * (t : ℂ) * I)) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ ↦ (L : ℂ) * (u : ℂ) * I) (I * (L : ℂ)) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 := (h1.const_mul (L : ℂ)).mul_const I
      convert h2 using 1
      ring
    have hexp := hlin.cexp
    have hmul := hexp.const_mul (I * (L : ℂ))⁻¹
    convert hmul using 1
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hL]
  have hF_deriv : ∀ t ∈ uIcc (-B) B, HasDerivAt F (deriv F t) t :=
    fun t _ ↦ (hF.differentiable (by simp) t).hasDerivAt
  have hF_cont : Continuous (deriv F) := hF.continuous_deriv (by simp)
  have hexp_cont : Continuous (fun t : ℝ ↦ Complex.exp ((L : ℂ) * (t : ℂ) * I)) := by fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF_deriv
    (fun t _ ↦ hv_deriv t) (hF_cont.intervalIntegrable (-B) B)
    (hexp_cont.intervalIntegrable (-B) B)
  have hFB : F B = 0 := (hsupp_in B (by rw [abs_of_pos hB_pos])).1
  have hFmB : F (-B) = 0 := (hsupp_in (-B) (by rw [abs_neg, abs_of_pos hB_pos])).1
  rw [hFB, hFmB, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  rw [hibp]
  have hpull : (∫ t in (-B)..B, deriv F t * v t) =
      (I * (L : ℂ))⁻¹ * ∫ t in (-B)..B, deriv F t * Complex.exp ((L : ℂ) * (t : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [v]
    ring
  rw [hpull]
  ring

private lemma integral_mul_cexp_I_eq (K : ℕ) :
    ∀ {F : ℝ → ℂ}, ContDiff ℝ ∞ F → HasCompactSupport F → ∀ {L : ℝ}, L ≠ 0 →
      ∫ t : ℝ, F t * Complex.exp ((L : ℂ) * (t : ℂ) * I) =
        (-(I * (L : ℂ))⁻¹) ^ K *
          ∫ t : ℝ, iteratedDeriv K F t * Complex.exp ((L : ℂ) * (t : ℂ) * I) := by
  induction K with
  | zero =>
    intro F _ _ L _
    simp
  | succ K ih =>
    intro F hF hsupp L hL
    rw [integral_mul_cexp_I_step hF hsupp hL]
    have hdF : ContDiff ℝ ∞ (deriv F) :=
      ((contDiff_succ_iff_deriv (F := ℂ) (n := ∞)).mp (by simpa using hF)).2.2
    have hsupp_dF : HasCompactSupport (deriv F) := hsupp.deriv
    rw [ih hdF hsupp_dF hL, ← mul_assoc, ← pow_succ']
    congr 1
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [iteratedDeriv_succ']

/-- **`K`-fold integration by parts bound** for a compactly supported smooth function
`F : ℝ → ℂ` integrated against `exp (L * t * I)` (`L ≠ 0`). -/
theorem norm_integral_mul_cexp_I_le (K : ℕ) {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hsupp : HasCompactSupport F) {L : ℝ} (hL : L ≠ 0) :
    ‖∫ t : ℝ, F t * Complex.exp ((L : ℂ) * (t : ℂ) * I)‖ ≤
      |L|⁻¹ ^ K * ∫ t : ℝ, ‖iteratedDeriv K F t‖ := by
  rw [integral_mul_cexp_I_eq K hF hsupp hL, norm_mul, norm_pow, norm_neg, norm_inv, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  calc ‖∫ t : ℝ, iteratedDeriv K F t * Complex.exp ((L : ℂ) * (t : ℂ) * I)‖
      ≤ ∫ t : ℝ, ‖iteratedDeriv K F t * Complex.exp ((L : ℂ) * (t : ℂ) * I)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, ‖iteratedDeriv K F t‖ := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [norm_mul, show (L : ℂ) * (t : ℂ) * I = ((L * t : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ### Part 3: Schwartz-Space Fourier Derivative Identities -/

private lemma lineDerivOp_one_eq_deriv (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    LineDeriv.lineDerivOp (1 : ℝ) f x = deriv f x := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, f.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
  simp

private lemma hasTemperateGrowth_inner_one :
    Function.HasTemperateGrowth (inner ℝ · (1 : ℝ)) := by
  have h : (fun w : ℝ ↦ inner ℝ w (1 : ℝ)) = id := by
    ext w
    rw [RCLike.inner_apply, conj_trivial, one_mul, id]
  exact h ▸ Function.HasTemperateGrowth.id

/-- For a Schwartz function `g : 𝓢(ℝ, ℂ)` on `ℝ`, the `k`-th derivative of `𝓕⁻ g` equals
the inverse Fourier transform of `w ↦ (2 * π * I * w) ^ k * g w`. -/
theorem iteratedDeriv_fourierInv_eq (k : ℕ) :
    ∀ (g : 𝓢(ℝ, ℂ)) (t : ℝ),
      iteratedDeriv k (fun u : ℝ ↦ (𝓕⁻ g) u) t =
        ∫ w : ℝ, ((2 * Real.pi * I * (w : ℂ)) ^ k * g w) *
          Complex.exp ((2 * Real.pi * t : ℝ) * (w : ℂ) * I) := by
  induction k with
  | zero =>
    intro g t
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 2
    rw [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  | succ k ih =>
    intro g t
    have hderiv_eq : deriv (fun u : ℝ ↦ (𝓕⁻ g) u) =
        fun u : ℝ ↦ (𝓕⁻ ((2 * Real.pi * I) •
          SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ)) g)) u := by
      ext u
      rw [← lineDerivOp_one_eq_deriv (𝓕⁻ g) u, SchwartzMap.lineDerivOp_fourierInv_eq]
    rw [iteratedDeriv_succ', hderiv_eq, ih]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have hsmul : ((2 * Real.pi * I) •
        SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ)) g) w =
        (2 * Real.pi * I * (w : ℂ)) * g w := by
      change (2 * Real.pi * I) • (SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ)) g) w = _
      rw [smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_inner_one,
        RCLike.inner_apply, conj_trivial, one_mul, Complex.real_smul]
      ring
    dsimp only
    rw [hsmul, pow_succ']
    ring

/-- For any Schwartz function `E : 𝓢(ℝ, ℂ)` on `ℝ` and any `v : ℝ`,
`(1 + v^2) * ‖(𝓕 E) v‖ ≤ ∫ t, ‖E t‖ + (2 * π)⁻¹ ^ 2 * ∫ t, ‖iteratedDeriv 2 E t‖`. -/
theorem norm_fourier_mul_one_add_sq_le (E : 𝓢(ℝ, ℂ)) (v : ℝ) :
    (1 + v ^ 2) * ‖(𝓕 E) v‖ ≤
      (∫ t : ℝ, ‖E t‖) + (2 * Real.pi)⁻¹ ^ 2 * ∫ t : ℝ, ‖iteratedDeriv 2 E t‖ := by
  have h0 : ‖(𝓕 E) v‖ ≤ ∫ t : ℝ, ‖E t‖ := by
    rw [SchwartzMap.fourier_coe]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hd1 : ∀ f : 𝓢(ℝ, ℂ), ∀ u : ℝ,
      (𝓕 (LineDeriv.lineDerivOp (1 : ℝ) f)) u = (2 * Real.pi * I * (u : ℂ)) * (𝓕 f) u := by
    intro f u
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    change (2 * Real.pi * I) • (SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ)) (𝓕 f)) u = _
    rw [smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_inner_one,
      RCLike.inner_apply, conj_trivial, one_mul, Complex.real_smul]
    ring
  have h2_eq : (𝓕 (LineDeriv.lineDerivOp (1 : ℝ) (LineDeriv.lineDerivOp (1 : ℝ) E))) v =
      (2 * Real.pi * I * (v : ℂ)) ^ 2 * (𝓕 E) v := by
    rw [hd1, hd1, sq]
    ring
  have h2_fun : ∀ t : ℝ,
      (LineDeriv.lineDerivOp (1 : ℝ) (LineDeriv.lineDerivOp (1 : ℝ) E)) t =
        iteratedDeriv 2 E t := by
    intro t
    have h1 : (LineDeriv.lineDerivOp (1 : ℝ) E : ℝ → ℂ) = deriv E := by
      ext u
      exact lineDerivOp_one_eq_deriv E u
    rw [lineDerivOp_one_eq_deriv, h1, iteratedDeriv_succ, iteratedDeriv_one]
  have h2_bd : (2 * Real.pi) ^ 2 * v ^ 2 * ‖(𝓕 E) v‖ ≤ ∫ t : ℝ, ‖iteratedDeriv 2 E t‖ := by
    have hnorm : ‖(𝓕 (LineDeriv.lineDerivOp (1 : ℝ) (LineDeriv.lineDerivOp (1 : ℝ) E))) v‖ =
        (2 * Real.pi) ^ 2 * v ^ 2 * ‖(𝓕 E) v‖ := by
      rw [h2_eq, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← hnorm, SchwartzMap.fourier_coe]
    calc ‖(𝓕 (LineDeriv.lineDerivOp (1 : ℝ) (LineDeriv.lineDerivOp (1 : ℝ) E) : ℝ → ℂ)) v‖
        ≤ ∫ t : ℝ, ‖(LineDeriv.lineDerivOp (1 : ℝ) (LineDeriv.lineDerivOp (1 : ℝ) E)) t‖ :=
          VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
      _ = ∫ t : ℝ, ‖iteratedDeriv 2 E t‖ := by
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only
          rw [h2_fun t]
  have h2_scaled : v ^ 2 * ‖(𝓕 E) v‖ ≤
      (2 * Real.pi)⁻¹ ^ 2 * ∫ t : ℝ, ‖iteratedDeriv 2 E t‖ := by
    have hpos : 0 < (2 * Real.pi) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h2_bd (inv_nonneg.mpr hpos.le)
    have hLHS : ((2 * Real.pi) ^ 2)⁻¹ * ((2 * Real.pi) ^ 2 * v ^ 2 * ‖(𝓕 E) v‖) =
        v ^ 2 * ‖(𝓕 E) v‖ := by
      field_simp [Real.pi_ne_zero]
    rw [hLHS, ← inv_pow] at hmul
    exact hmul
  linarith

end Papers.arxiv_2412_19866
