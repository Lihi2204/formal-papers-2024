module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "Quantified Cramér-Wold Continuity Theorem for the Kantorovich Transport Distance",
   arXiv:2412.10276, https://arxiv.org/abs/2412.10276. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10276.EmpiricalProcess
public import Papers.arxiv_2412_10276.MainTheorem
public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Normed.Module.CoveringNumber

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import PaperLib.MeasureTheory.OptimalTransport.MomentCompactness

/-!
# Metric Entropy, Dudley Chaining, and Empirical Convergence (Sections 2 & 6)

Formalization of the sub-Gaussian increment bound, metric entropy estimates, Dudley chaining
proof of Theorem 2.1, Equation (2.3), and asymptotic exponent optimality in Sections 2 and 6 of
Bobkov and Götze, *Quantified Cramér–Wold Continuity Theorem for the Kantorovich Transport
Distance* (`arXiv:2412.10276`):

- Hoeffding sub-Gaussian increment property and Orlicz $\psi_2$-norm increment bound
  $\|\xi(t) - \xi(s)\|_{\psi_2} \le \sqrt{8/3}\,\rho(t, s)$ (Equation (6.2)).
- Product covering number bound $N(T, \rho, 2\varepsilon) \le N(U_1([-1, 1]), \varepsilon) \,
  N(S^{d-1}, \varepsilon)$ (Equation (6.4)), volumetric covering bound on $S^{d-1}$,
  Kolmogorov–Tikhomirov metric entropy bound $\log N(U_1([-1, 1]), \varepsilon) \le
  (8 \log 21) / \varepsilon$, and Dudley metric entropy integral bound.
- **Theorem 2.1 (Equation (2.4))** (`expect_unitSphereMaxSlicedW1_empiricalMeasure_le`):
  $$\mathbb{E} \sup_{\|\theta\| = 1} W_1(\mu_{n,\theta}, \mu_\theta) \le C \sqrt{\frac{d}{n}}.$$
- **Equation (2.3)** (`expect_wassersteinEDist_empiricalMeasure_le`) and its rate corollary
  (`expect_wassersteinEDist_empiricalMeasure_le_rate`).
- **Asymptotic optimality** (`cramerWold_exponent_le_two_div_dim`): $\alpha \le 2 / d$.

## Main declarations

- `Papers.arxiv_2412_10276.isSubgaussianIncrementProcess_empiricalSlicedProcess`
- `Papers.arxiv_2412_10276.orliczPsiNorm_empiricalSlicedProcess_sub_le`
- `Papers.arxiv_2412_10276.coveringNumber_maxSlicedEmpiricalIndex_two_mul_le`
- `Papers.arxiv_2412_10276.coveringNumber_unitSphere_le`
- `Papers.arxiv_2412_10276.log_coveringNumber_unitIntervalLipBall_le`
- `Papers.arxiv_2412_10276.absDudleyEntropyIntegral_maxSlicedEmpiricalIndex_le`
- `Papers.arxiv_2412_10276.integrable_wassersteinEDist_empiricalMeasure`
- `Papers.arxiv_2412_10276.integrable_unitSphereMaxSlicedW1_empiricalMeasure`
- `Papers.arxiv_2412_10276.expect_unitSphereMaxSlicedW1_empiricalMeasure_le`
- `Papers.arxiv_2412_10276.expect_wassersteinEDist_empiricalMeasure_le`
- `Papers.arxiv_2412_10276.expect_wassersteinEDist_empiricalMeasure_le_rate`
- `Papers.arxiv_2412_10276.cramerWold_exponent_le_two_div_dim`

## Source correspondence

- `Cramer-Wold9-update.tex`:
  - Section 2, Equations (2.3)–(2.4), Theorem 2.1, and asymptotic optimality corollary.
  - Section 6, Equations (6.2)–(6.4) and Proof of Theorem 2.1.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2412_10276

/-! ### 1. Sub-Gaussian Increments and Orlicz $\psi_2$-Norm Bound (Equation (6.2)) -/

section SubgaussianIncrements

variable {Ω : Type*}

/-- **Hoeffding sub-Gaussian increment property** (Section 6): for independent $X_1, \dots, X_n$
with $\|X_k\| \le 1$ a.s., the empirical process $\xi(t)$ has $1$-sub-Gaussian increments with
respect to $\rho(t, s) = \|u - v\|_\infty + \|\theta - \theta'\|$. -/
theorem isSubgaussianIncrementProcess_empiricalSlicedProcess {d n : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ k, Measurable (X k))
    (hIndep : iIndepFun X P)
    (hbound : ∀ k, ∀ᵐ ω ∂P, ‖X k ω‖ ≤ 1) :
    ProbabilityTheory.IsSubgaussianIncrementProcess (empiricalSlicedProcess X P) 1 P := by
  rw [ProbabilityTheory.isSubgaussianIncrementProcess_iff]
  refine ⟨fun t ↦ measurable_empiricalSlicedProcess hX P t, fun t s ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · have hzero : (fun ω ↦ empiricalSlicedProcess X P t ω - empiricalSlicedProcess X P s ω) =
        fun _ ↦ 0 := by ext ω; simp [empiricalSlicedProcess_def]
    rw [hzero]
    have h0 := ProbabilityTheory.HasSubgaussianMGF.fun_zero (Ω := Ω) (μ := P)
    refine ⟨h0.integrable_exp_mul, fun lam ↦ (h0.mgf_le lam).trans ?_⟩
    simp only [NNReal.coe_zero, zero_mul, zero_div, Real.exp_zero, Real.one_le_exp_iff]; positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    let g : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun k x ↦
      (evalMaxSlicedIndex t x - evalMaxSlicedIndex s x) -
        ∫ ω', (evalMaxSlicedIndex t (X k ω') - evalMaxSlicedIndex s (X k ω')) ∂P
    have hg_meas : ∀ k, Measurable (g k) := fun k ↦
      (((lipschitzWith_evalMaxSlicedIndex t).continuous.measurable).sub
        ((lipschitzWith_evalMaxSlicedIndex s).continuous.measurable)).sub measurable_const
    have hη_subG : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ g k (X k ω)) ((nndist t s) ^ 2) P := by
      intro k _
      have hhoeff := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
        (((lipschitzWith_evalMaxSlicedIndex t).continuous.measurable.comp (hX k)).sub
          ((lipschitzWith_evalMaxSlicedIndex s).continuous.measurable.comp
            (hX k))).aemeasurable
        ((hbound k).mono fun ω hω ↦ abs_le.1 (abs_evalMaxSlicedIndex_sub_le_dist t s hω))
      have hparam : (‖dist t s - -dist t s‖₊ / 2) ^ 2 = (nndist t s) ^ 2 := by
        ext; simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, coe_nndist]
        rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by positivity)]; ring
      rwa [hparam] at hhoeff
    have hscaled := (ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun
      (hIndep.comp g hg_meas) hη_subG).const_mul (Real.sqrt n)⁻¹
    have hfun_eq : (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ k : Fin n, (g k ∘ X k) ω) =
        (fun ω ↦ empiricalSlicedProcess X P t ω - empiricalSlicedProcess X P s ω) := by
      ext ω; simp only [empiricalSlicedProcess_def, Function.comp_apply, g]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hint_t : Integrable (fun ω' ↦ evalMaxSlicedIndex t (X k ω')) P :=
        Integrable.of_bound
          ((lipschitzWith_evalMaxSlicedIndex t).continuous.measurable.comp
            (hX k)).aestronglyMeasurable 1
          (ae_of_all _ fun ω' ↦ abs_evalMaxSlicedIndex_le_one t (X k ω'))
      have hint_s : Integrable (fun ω' ↦ evalMaxSlicedIndex s (X k ω')) P :=
        Integrable.of_bound
          ((lipschitzWith_evalMaxSlicedIndex s).continuous.measurable.comp
            (hX k)).aestronglyMeasurable 1
          (ae_of_all _ fun ω' ↦ abs_evalMaxSlicedIndex_le_one s (X k ω'))
      rw [integral_sub hint_t hint_s]; ring
    rw [hfun_eq] at hscaled; convert hscaled using 1; ext
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_pow, one_mul, coe_nndist]
    change dist t s ^ 2 = ((Real.sqrt n)⁻¹) ^ 2 * ((n : ℝ) * dist t s ^ 2)
    rw [inv_pow, Real.sq_sqrt hn_pos.le]; exact (inv_mul_cancel_left₀ hn_pos.ne' _).symm

/-- **Orlicz $\psi_2$-norm increment bound (Equation (6.2))**:
$$\left\|\xi(t) - \xi(s)\right\|_{\psi_2} \le \sqrt{8/3}\, \rho(t, s).$$ -/
theorem orliczPsiNorm_empiricalSlicedProcess_sub_le {d n : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ k, Measurable (X k))
    (hIndep : iIndepFun X P)
    (hbound : ∀ k, ∀ᵐ ω ∂P, ‖X k ω‖ ≤ 1)
    (t s : MaxSlicedEmpiricalIndex d) :
    ProbabilityTheory.orliczPsiNorm 2
      (fun ω ↦ empiricalSlicedProcess X P t ω - empiricalSlicedProcess X P s ω) P ≤
      Real.sqrt (8 / 3) * dist t s := by
  let Y : Ω → ℝ := fun ω ↦ empiricalSlicedProcess X P t ω - empiricalSlicedProcess X P s ω
  have hsub := (isSubgaussianIncrementProcess_empiricalSlicedProcess hX hIndep
    hbound).hasSubgaussianMGF_sub t s
  have hY_meas : Measurable Y :=
    (measurable_empiricalSlicedProcess hX P t).sub (measurable_empiricalSlicedProcess hX P s)
  rcases eq_or_ne (dist t s) 0 with hdist0 | hdist_ne
  · obtain rfl := eq_of_dist_eq_zero hdist0
    have hY0 : Y = 0 := by ext ω; simp [Y]
    change ProbabilityTheory.orliczPsiNorm 2 Y P ≤ Real.sqrt (8 / 3) * dist t t
    rw [hY0, ProbabilityTheory.orliczPsiNorm_zero (by norm_num), dist_self, mul_zero]
  · have hρ_pos : 0 < dist t s := lt_of_le_of_ne dist_nonneg hdist_ne.symm
    set ρ : ℝ := dist t s
    set c : ℝ := Real.sqrt (8 / 3) * ρ
    have hc_pos : 0 < c := by positivity
    have hc_sq : c ^ 2 = (8 / 3) * ρ ^ 2 := by
      dsimp only [c]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    set σ : ℝ := Real.sqrt 2 / c
    have hσ_pos : 0 < σ := by positivity
    have hσ_sq : σ ^ 2 * ρ ^ 2 = 3 / 4 := by
      dsimp only [σ]; rw [div_pow, Real.sq_sqrt (by norm_num), hc_sq]; field_simp [hρ_pos.ne']; ring
    have hsq_comp : ∀ y z : ℝ,
        Real.exp ((σ * z) * y) * Real.exp (-(1 / 2 : ℝ) * z ^ 2) =
          Real.exp ((y / c) ^ 2) * Real.exp (-(1 / 2 : ℝ) * (z - σ * y) ^ 2) := by
      intro y z; rw [← Real.exp_add, ← Real.exp_add]; congr 1
      have hσc : σ ^ 2 / 2 = 1 / c ^ 2 := by
        dsimp only [σ]; rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp [hc_pos.ne']
      calc (σ * z) * y + -(1 / 2 : ℝ) * z ^ 2
          = (σ ^ 2 / 2) * y ^ 2 + -(1 / 2 : ℝ) * (z - σ * y) ^ 2 := by ring
        _ = (1 / c ^ 2) * y ^ 2 + -(1 / 2 : ℝ) * (z - σ * y) ^ 2 := by rw [hσc]
        _ = (y / c) ^ 2 + -(1 / 2 : ℝ) * (z - σ * y) ^ 2 := by ring
    have hgauss_id : ∀ y : ℝ,
        Real.exp ((y / c) ^ 2) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ z : ℝ, Real.exp ((σ * z) * y) * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
      intro y
      simp_rw [hsq_comp y, integral_const_mul,
        integral_sub_right_eq_self (f := fun a : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * a ^ 2)) (σ * y),
        integral_gaussian (1 / 2 : ℝ)]
      have hpi_eq : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
      rw [hpi_eq]; field_simp [(Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne']
    have hprod_int : Integrable (fun p : Ω × ℝ ↦
        Real.exp ((σ * p.2) * Y p.1) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2)) (P.prod volume) := by
      rw [MeasureTheory.integrable_prod_iff]
      · refine ⟨ae_of_all _ fun ω ↦ ?_, ?_⟩
        · simp_rw [hsq_comp (Y ω)]
          exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right
            (σ * Y ω)).const_mul _
        · have hnorm_eq : (fun ω : Ω ↦ ∫ z : ℝ,
              ‖Real.exp ((σ * z) * Y ω) * Real.exp (-(1 / 2 : ℝ) * z ^ 2)‖) =
              fun ω : Ω ↦ Real.sqrt (2 * Real.pi) * Real.exp ((Y ω / c) ^ 2) := by
            ext ω
            simp_rw [Real.norm_of_nonneg (by positivity :
              0 ≤ Real.exp ((σ * _ ) * Y ω) * Real.exp (-(1 / 2 : ℝ) * _ ^ 2))]
            rw [hgauss_id (Y ω), ← mul_assoc,
              mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', one_mul]
          rw [hnorm_eq]
          refine (integrable_const (Real.sqrt (2 * Real.pi) *
              Real.exp (((4 * Real.sqrt n) / c) ^ 2))).mono'
            (measurable_const.mul
              (Real.measurable_exp.comp ((hY_meas.div_const c).pow_const 2))).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _)
          have hY_le : |Y ω| ≤ 4 * Real.sqrt n := by
            linarith [abs_sub (empiricalSlicedProcess X P t ω) (empiricalSlicedProcess X P s ω),
              abs_empiricalSlicedProcess_le (P := P) hX t ω,
              abs_empiricalSlicedProcess_le (P := P) hX s ω]
          have habs_div : |Y ω / c| ≤ (4 * Real.sqrt n) / c := by
            rw [abs_div, abs_of_pos hc_pos]; exact div_le_div_of_nonneg_right hY_le hc_pos.le
          rcases abs_le.1 habs_div with ⟨_, hu⟩
          exact sq_le_sq'
            (by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt n) hc_pos.le]) hu
      · exact ((Real.measurable_exp.comp ((measurable_const.mul measurable_snd).mul
          (hY_meas.comp measurable_fst))).mul
          (Real.measurable_exp.comp
            (measurable_const.mul (measurable_snd.pow_const 2)))).aestronglyMeasurable
    have heq_exp : (fun ω ↦ Real.exp ((Y ω / c) ^ 2)) =
        fun ω ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ z : ℝ, Real.exp ((σ * z) * Y ω) * Real.exp (-(1 / 2 : ℝ) * z ^ 2) :=
      funext fun ω ↦ hgauss_id (Y ω)
    have hexp_int_obj : Integrable (fun ω ↦ Real.exp ((Y ω / c) ^ 2)) P := by
      rw [heq_exp]; exact hprod_int.integral_prod_left.const_mul _
    have hexp_int : ∫ ω, Real.exp ((Y ω / c) ^ 2) ∂P ≤ 2 := by
      rw [heq_exp, integral_const_mul, integral_integral_swap hprod_int]
      have hinner_le : ∀ z : ℝ,
          (∫ ω, Real.exp ((σ * z) * Y ω) * Real.exp (-(1 / 2 : ℝ) * z ^ 2) ∂P) ≤
            Real.exp (-(1 / 8 : ℝ) * z ^ 2) := by
        intro z; rw [integral_mul_const]
        have hmgf := hsub.mgf_le (σ * z); rw [mgf] at hmgf
        have hexp_bound : Real.exp ((((1 * nndist t s) ^ 2 : ℝ≥0) : ℝ) * (σ * z) ^ 2 / 2) =
            Real.exp ((3 / 8 : ℝ) * z ^ 2) := by
          congr 1; simp only [one_mul, NNReal.coe_pow, coe_nndist]
          change ρ ^ 2 * (σ * z) ^ 2 / 2 = (3 / 8 : ℝ) * z ^ 2
          calc ρ ^ 2 * (σ * z) ^ 2 / 2 = (σ ^ 2 * ρ ^ 2) * z ^ 2 / 2 := by ring
            _ = (3 / 4) * z ^ 2 / 2 := by rw [hσ_sq]
            _ = (3 / 8 : ℝ) * z ^ 2 := by ring
        calc (∫ ω, Real.exp ((σ * z) * Y ω) ∂P) * Real.exp (-(1 / 2 : ℝ) * z ^ 2)
            ≤ Real.exp ((3 / 8 : ℝ) * z ^ 2) * Real.exp (-(1 / 2 : ℝ) * z ^ 2) :=
              mul_le_mul_of_nonneg_right (hmgf.trans_eq hexp_bound) (Real.exp_nonneg _)
          _ = Real.exp (-(1 / 8 : ℝ) * z ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      have houter_le := integral_mono hprod_int.integral_prod_right
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)) hinner_le
      calc (Real.sqrt (2 * Real.pi))⁻¹ *
            (∫ z : ℝ, ∫ ω, Real.exp ((σ * z) * Y ω) * Real.exp (-(1 / 2 : ℝ) * z ^ 2) ∂P)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z : ℝ, Real.exp (-(1 / 8 : ℝ) * z ^ 2) :=
            mul_le_mul_of_nonneg_left houter_le (by positivity)
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1 / 8 : ℝ)) := by
            rw [integral_gaussian (1 / 8 : ℝ)]
        _ = 2 := by
            have h1 : Real.pi / (1 / 8 : ℝ) = 4 * (2 * Real.pi) := by ring
            have h4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
            field_simp [(Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne']
    have hsub_int : Integrable (fun ω ↦ Real.exp ((Y ω / c) ^ 2) - 1) P :=
      hexp_int_obj.sub (integrable_const 1)
    change ProbabilityTheory.orliczPsiNorm 2 Y P ≤ c
    rw [ProbabilityTheory.orliczPsiNorm_eq_sInf]
    refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hc_pos, ?_⟩
    simp_rw [Real.rpow_two, Real.norm_eq_abs, div_pow, sq_abs, ← div_pow]
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int
      (ae_of_all _ fun ω ↦ sub_nonneg.2 (Real.one_le_exp (sq_nonneg _))),
      ENNReal.ofReal_le_one, integral_sub hexp_int_obj (integrable_const 1), integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]; linarith

end SubgaussianIncrements

/-! ### 2. Metric Entropy, Theorem 2.1 (Eq. (2.4)), Eq. (2.3), and Optimality ($\alpha \le 2/d$) -/

section CoveringAndChaining

/-- **Product covering number bound (Equation (6.4))**:
$$N(T, \rho, 2\varepsilon) \le N(U_1([-1, 1]), \varepsilon) \, N(S^{d-1}, \varepsilon).$$ -/
theorem coveringNumber_maxSlicedEmpiricalIndex_two_mul_le (d : ℕ) (ε : ℝ≥0) :
    Metric.coveringNumber (2 * ε) (Set.univ : Set (MaxSlicedEmpiricalIndex d)) ≤
      Metric.coveringNumber ε (Set.univ : Set UnitIntervalLipBall) *
        Metric.coveringNumber ε
          (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  by_cases hS_empty : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
  · have hT_empty : IsEmpty (MaxSlicedEmpiricalIndex d) := ⟨fun t ↦ hS_empty.false t.dir⟩
    rw [Set.univ_eq_empty_iff.2 hT_empty, Metric.coveringNumber_empty]; exact bot_le
  · rw [not_isEmpty_iff] at hS_empty
    by_cases hU_top : Metric.coveringNumber ε (Set.univ : Set UnitIntervalLipBall) = ⊤
    · rw [hU_top, ENat.top_mul (Metric.coveringNumber_pos_iff.2 Set.univ_nonempty).ne']
      exact le_top
    · by_cases hS_top : Metric.coveringNumber ε
          (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) = ⊤
      · rw [hS_top, ENat.mul_top (Metric.coveringNumber_pos_iff.2 Set.univ_nonempty).ne']
        exact le_top
      · let CU := Metric.minimalCover ε (Set.univ : Set UnitIntervalLipBall)
        let CS := Metric.minimalCover ε
          (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
        let C : Set (MaxSlicedEmpiricalIndex d) :=
          (fun p : UnitIntervalLipBall × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            (⟨p.1, p.2⟩ : MaxSlicedEmpiricalIndex d)) '' (CU ×ˢ CS)
        have hcov : Metric.IsCover (2 * ε) (Set.univ : Set (MaxSlicedEmpiricalIndex d)) C := by
          intro t _
          obtain ⟨u', hu'C, hu'd⟩ := Metric.isCover_minimalCover hU_top (Set.mem_univ t.func)
          obtain ⟨θ', hθ'C, hθ'd⟩ := Metric.isCover_minimalCover hS_top (Set.mem_univ t.dir)
          refine ⟨⟨u', θ'⟩, ⟨(u', θ'), Set.mk_mem_prod hu'C hθ'C, rfl⟩, ?_⟩
          simp only [Set.mem_ofPred_eq, edist_dist] at hu'd hθ'd ⊢
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)]
            at hu'd hθ'd ⊢
          rw [NNReal.coe_mul, NNReal.coe_ofNat]
          change dist t.func u' + dist t.dir θ' ≤ 2 * (ε : ℝ); linarith
        calc Metric.coveringNumber (2 * ε) (Set.univ : Set (MaxSlicedEmpiricalIndex d))
            ≤ C.encard := iInf_le_of_le C (iInf_le_of_le (Set.subset_univ C) (iInf_le _ hcov))
          _ ≤ (CU ×ˢ CS).encard := Set.encard_image_le _ _
          _ = CU.encard * CS.encard := Set.encard_prod
          _ = Metric.coveringNumber ε (Set.univ : Set UnitIntervalLipBall) *
                Metric.coveringNumber ε
                  (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
              rw [Metric.encard_minimalCover hU_top, Metric.encard_minimalCover hS_top]

/-- Volumetric covering number bound $N(S^{d-1}, \varepsilon) \le (1 + 2 / \varepsilon)^d$
for $\varepsilon > 0$ (Section 6). -/
theorem coveringNumber_unitSphere_le (d : ℕ) {ε : ℝ≥0} (hε : ε ≠ 0) :
    Metric.coveringNumber ε
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) ≠ ⊤ ∧
      ((Metric.coveringNumber ε
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))).toNat : ℝ) ≤
        (1 + 2 / (ε : ℝ)) ^ d := by
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d)) hε
  let Nsph : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    N.attach.image fun y ↦ ⟨y.1, hN_sub y.2⟩
  have hcov : Metric.IsCover ε
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (Nsph : Set _) := by
    intro θ _
    obtain ⟨y, hyN, hyd⟩ := hN_cov θ.2
    exact ⟨⟨y, hN_sub hyN⟩,
      Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨y, hyN⟩, Finset.mem_attach _ _, rfl⟩), hyd⟩
  have hle_encard : Metric.coveringNumber ε
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) ≤ (Nsph.card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact iInf_le_of_le (Nsph : Set _) (iInf_le_of_le (Set.subset_univ _) (iInf_le _ hcov))
  have hne_top : Metric.coveringNumber ε
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_encard
  refine ⟨hne_top, ?_⟩
  have htoNat : (Metric.coveringNumber ε
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))).toNat ≤ N.card :=
    (ENat.toNat_le_of_le_natCast hle_encard).trans
      (Finset.card_image_le.trans_eq Finset.card_attach)
  rw [finrank_euclideanSpace_fin] at hN_card; exact (Nat.cast_le.2 htoNat).trans hN_card

private lemma three_mul_le_three_pow : ∀ {m : ℕ}, 1 ≤ m → 3 * m ≤ 3 ^ m
  | 0, h => by omega
  | 1, _ => by norm_num
  | m + 2, _ => by
    have ih := three_mul_le_three_pow (m := m + 1) (by omega)
    calc 3 * (m + 2) = 3 * (m + 1) + 3 := by ring
      _ ≤ 3 ^ (m + 1) + 3 * (m + 1) := by omega
      _ ≤ 3 ^ (m + 1) + 3 ^ (m + 1) := by omega
      _ ≤ 3 * 3 ^ (m + 1) := by omega
      _ = 3 ^ (m + 2) := by ring

private noncomputable def unitIntervalGrid (m : ℕ) (i : Fin (m + 1)) : Set.Icc (-1 : ℝ) 1 :=
  ⟨-1 + 2 * (i : ℝ) / (m : ℝ), by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · fin_cases i; simp
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
      have hi_le : (i : ℝ) ≤ m := Nat.cast_le.2 (Nat.le_of_lt_succ i.2)
      have hnn : 0 ≤ 2 * (i : ℝ) / (m : ℝ) := by positivity
      have hdiv : 2 * (i : ℝ) / (m : ℝ) ≤ 2 := by rw [div_le_iff₀ hm_pos]; linarith
      exact ⟨by linarith, by linarith⟩⟩

private lemma floor_grid_step_Icc {m : ℕ} (u : UnitIntervalLipBall) (j : Fin m) :
    -3 ≤ ⌊u.toFun (unitIntervalGrid m j.succ) * (m : ℝ)⌋ -
        ⌊u.toFun (unitIntervalGrid m j.castSucc) * (m : ℝ)⌋ ∧
      ⌊u.toFun (unitIntervalGrid m j.succ) * (m : ℝ)⌋ -
        ⌊u.toFun (unitIntervalGrid m j.castSucc) * (m : ℝ)⌋ ≤ 3 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Fin.elim0 j
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hstep : dist (unitIntervalGrid m j.succ) (unitIntervalGrid m j.castSucc) =
        2 / (m : ℝ) := by
      simp only [Subtype.dist_eq, Real.dist_eq, unitIntervalGrid, Fin.val_castSucc, Fin.val_succ,
        Nat.cast_add, Nat.cast_one]
      have heq : (-1 + 2 * ((j : ℝ) + 1) / (m : ℝ)) - (-1 + 2 * (j : ℝ) / (m : ℝ)) =
          2 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
      rw [heq, abs_of_pos (by positivity)]
    have hlip := u.lipschitz'.dist_le_mul
      (unitIntervalGrid m j.succ) (unitIntervalGrid m j.castSucc)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hstep] at hlip
    have hdiff : |u.toFun (unitIntervalGrid m j.succ) * (m : ℝ) -
        u.toFun (unitIntervalGrid m j.castSucc) * (m : ℝ)| ≤ 2 := by
      rw [← sub_mul, abs_mul, abs_of_pos hm_pos]
      exact (mul_le_mul_of_nonneg_right hlip hm_pos.le).trans_eq (div_mul_cancel₀ 2 hm_pos.ne')
    rcases abs_le.1 hdiff with ⟨hdl, hdu⟩
    have hk0_le := Int.floor_le (u.toFun (unitIntervalGrid m j.castSucc) * (m : ℝ))
    have hk0_lt := Int.lt_floor_add_one (u.toFun (unitIntervalGrid m j.castSucc) * (m : ℝ))
    have hk1_le := Int.floor_le (u.toFun (unitIntervalGrid m j.succ) * (m : ℝ))
    have hk1_lt := Int.lt_floor_add_one (u.toFun (unitIntervalGrid m j.succ) * (m : ℝ))
    set k0 := ⌊u.toFun (unitIntervalGrid m j.castSucc) * (m : ℝ)⌋
    set k1 := ⌊u.toFun (unitIntervalGrid m j.succ) * (m : ℝ)⌋
    have hcast : (-3 : ℝ) < ((k1 - k0 : ℤ) : ℝ) ∧ ((k1 - k0 : ℤ) : ℝ) < 3 := by
      push_cast; constructor <;> linarith
    have hlow : (-3 : ℤ) < k1 - k0 := by exact_mod_cast hcast.1
    have hhigh : k1 - k0 < (3 : ℤ) := by exact_mod_cast hcast.2
    exact ⟨by omega, by omega⟩

private noncomputable def unitIntervalLipCode (m : ℕ) (u : UnitIntervalLipBall) :
    ℤ × (Fin m → Fin 7) :=
  (⌊u.toFun (unitIntervalGrid m 0) * (m : ℝ)⌋, fun j ↦
    let k0 := ⌊u.toFun (unitIntervalGrid m j.castSucc) * (m : ℝ)⌋
    let k1 := ⌊u.toFun (unitIntervalGrid m j.succ) * (m : ℝ)⌋
    ⟨(k1 - k0 + 3).toNat, by rcases floor_grid_step_Icc u j with ⟨h1, h2⟩; omega⟩)

private lemma unitIntervalLipCode_fst_mem {m : ℕ} (u : UnitIntervalLipBall) :
    (unitIntervalLipCode m u).1 ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
  rw [Finset.mem_Icc]
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases abs_le.1 (u.abs_apply_le_one (unitIntervalGrid m 0)) with ⟨hl, hu⟩
  have hprod_le : u.toFun (unitIntervalGrid m 0) * (m : ℝ) ≤ (m : ℝ) := by nlinarith
  have hprod_ge : ((-(m : ℤ) : ℤ) : ℝ) ≤ u.toFun (unitIntervalGrid m 0) * (m : ℝ) := by
    push_cast; nlinarith
  refine ⟨Int.le_floor.2 hprod_ge, ?_⟩
  have hle : ((unitIntervalLipCode m u).1 : ℝ) ≤ (m : ℤ) := by
    push_cast; exact (Int.floor_le _).trans hprod_le
  exact_mod_cast hle

private lemma floor_grid_eq_of_unitIntervalLipCode_eq {m : ℕ} {u v : UnitIntervalLipBall}
    (hcode : unitIntervalLipCode m u = unitIntervalLipCode m v) (i : Fin (m + 1)) :
    ⌊u.toFun (unitIntervalGrid m i) * (m : ℝ)⌋ = ⌊v.toFun (unitIntervalGrid m i) * (m : ℝ)⌋ := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact congrArg Prod.fst hcode
  | succ k ih =>
    have hprev := ih (Nat.lt_of_succ_lt hk)
    let j : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hj := congrArg (fun c ↦ ((c.2 j : ℕ) : ℤ)) hcode
    dsimp only [unitIntervalLipCode] at hj
    have hu := (floor_grid_step_Icc u j).1; have hv := (floor_grid_step_Icc v j).1
    change ⌊u.toFun (unitIntervalGrid m j.succ) * (m : ℝ)⌋ =
      ⌊v.toFun (unitIntervalGrid m j.succ) * (m : ℝ)⌋
    change ⌊u.toFun (unitIntervalGrid m j.castSucc) * (m : ℝ)⌋ =
      ⌊v.toFun (unitIntervalGrid m j.castSucc) * (m : ℝ)⌋ at hprev
    omega

private lemma abs_grid_sub_floor_div_le {m : ℕ} (hm : 0 < m) (u : UnitIntervalLipBall)
    (i : Fin (m + 1)) :
    |u.toFun (unitIntervalGrid m i) -
      (⌊u.toFun (unitIntervalGrid m i) * (m : ℝ)⌋ : ℝ) / (m : ℝ)| ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [abs_le]
  have hfl := Int.floor_le (u.toFun (unitIntervalGrid m i) * (m : ℝ))
  have hflt := Int.lt_floor_add_one (u.toFun (unitIntervalGrid m i) * (m : ℝ))
  refine ⟨?_, ?_⟩
  · rw [neg_le_sub_iff_le_add]
    calc (⌊u.toFun (unitIntervalGrid m i) * (m : ℝ)⌋ : ℝ) / (m : ℝ)
        ≤ (1 + u.toFun (unitIntervalGrid m i) * (m : ℝ)) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hm_pos.le
      _ = u.toFun (unitIntervalGrid m i) + 1 / (m : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ hm_pos.ne', add_comm]
  · calc u.toFun (unitIntervalGrid m i) -
        (⌊u.toFun (unitIntervalGrid m i) * (m : ℝ)⌋ : ℝ) / (m : ℝ)
      = (u.toFun (unitIntervalGrid m i) * (m : ℝ) -
          (⌊u.toFun (unitIntervalGrid m i) * (m : ℝ)⌋ : ℝ)) / (m : ℝ) := by
          rw [sub_div, mul_div_cancel_right₀ _ hm_pos.ne']
    _ ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_right (by linarith) hm_pos.le

private lemma dist_le_six_div_of_unitIntervalLipCode_eq {m : ℕ} (hm : 0 < m)
    {u v : UnitIntervalLipBall} (hcode : unitIntervalLipCode m u = unitIntervalLipCode m v) :
    dist u v ≤ 6 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [unitIntervalLipBall_dist_def, BoundedContinuousFunction.dist_le (by positivity)]
  intro t
  let k : ℕ := min m ⌊((t.1 + 1) / 2) * (m : ℝ)⌋₊
  let i : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  have ht1 : 0 ≤ t.1 + 1 := by linarith [t.2.1]
  have hscaled_nn : 0 ≤ ((t.1 + 1) / 2) * (m : ℝ) := by positivity
  have hscaled_le : ((t.1 + 1) / 2) * (m : ℝ) ≤ m := by have := t.2.2; nlinarith
  have hk_eq : k = ⌊((t.1 + 1) / 2) * (m : ℝ)⌋₊ :=
    Nat.min_eq_right (Nat.floor_le_of_le hscaled_le)
  have hk_le_real : (k : ℝ) ≤ ((t.1 + 1) / 2) * (m : ℝ) := hk_eq ▸ Nat.floor_le hscaled_nn
  have hk_lt_real : ((t.1 + 1) / 2) * (m : ℝ) < (k : ℝ) + 1 := hk_eq ▸ Nat.lt_floor_add_one _
  have hdist_grid : dist t (unitIntervalGrid m i) ≤ 2 / (m : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq]; change |t.1 - (-1 + 2 * (k : ℝ) / (m : ℝ))| ≤ 2 / (m : ℝ)
    rw [abs_le]
    have h1 : 2 * (k : ℝ) / (m : ℝ) ≤ t.1 + 1 := by rw [div_le_iff₀ hm_pos]; linarith
    have h2 : t.1 + 1 ≤ 2 * ((k : ℝ) + 1) / (m : ℝ) := by rw [le_div_iff₀ hm_pos]; linarith
    have h3 : 2 * ((k : ℝ) + 1) / (m : ℝ) = 2 * (k : ℝ) / (m : ℝ) + 2 / (m : ℝ) := by ring
    exact ⟨by rw [le_sub_iff_add_le, neg_add_le_iff_le_add]; linarith,
      by rw [sub_le_iff_le_add]; linarith⟩
  have hfloor := floor_grid_eq_of_unitIntervalLipCode_eq hcode i
  have hu_grid := abs_grid_sub_floor_div_le hm u i
  have hv_grid := abs_grid_sub_floor_div_le hm v i
  have hlip_u : |u.toFun t - u.toFun (unitIntervalGrid m i)| ≤ 2 / (m : ℝ) := by
    have h := u.lipschitz'.dist_le_mul t (unitIntervalGrid m i)
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h; exact h.trans hdist_grid
  have hlip_v : |v.toFun t - v.toFun (unitIntervalGrid m i)| ≤ 2 / (m : ℝ) := by
    have h := v.lipschitz'.dist_le_mul t (unitIntervalGrid m i)
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h; exact h.trans hdist_grid
  rw [Real.dist_eq]
  set q : ℝ := (⌊v.toFun (unitIntervalGrid m i) * (m : ℝ)⌋ : ℝ) / (m : ℝ)
  rw [hfloor] at hu_grid; change |u.toFun (unitIntervalGrid m i) - q| ≤ 1 / (m : ℝ) at hu_grid
  have hv_grid' : |q - v.toFun (unitIntervalGrid m i)| ≤ 1 / (m : ℝ) := by rwa [abs_sub_comm]
  have hlip_v' : |v.toFun (unitIntervalGrid m i) - v.toFun t| ≤ 2 / (m : ℝ) := by rwa [abs_sub_comm]
  have htri : |u.toFun t - v.toFun t| ≤
      |u.toFun t - u.toFun (unitIntervalGrid m i)| + |u.toFun (unitIntervalGrid m i) - q| +
        (|q - v.toFun (unitIntervalGrid m i)| + |v.toFun (unitIntervalGrid m i) - v.toFun t|) :=
    (abs_sub_le _ q _).trans (add_le_add (abs_sub_le _ _ _) (abs_sub_le _ _ _))
  have hsum6 : 2 / (m : ℝ) + 1 / (m : ℝ) + (1 / (m : ℝ) + 2 / (m : ℝ)) = 6 / (m : ℝ) := by ring
  linarith

/-- Kolmogorov–Tikhomirov metric entropy bound for $U_1([-1, 1])$:
for $0 < \varepsilon \le 2$,
$$\log N(U_1([-1, 1]), \varepsilon) \le \frac{8 \log 21}{\varepsilon}$$
(Section 6). -/
theorem log_coveringNumber_unitIntervalLipBall_le {ε : ℝ≥0} (hε0 : ε ≠ 0) (hε2 : (ε : ℝ) ≤ 2) :
    Metric.coveringNumber ε (Set.univ : Set UnitIntervalLipBall) ≠ ⊤ ∧
      Real.log ((Metric.coveringNumber ε
        (Set.univ : Set UnitIntervalLipBall)).toNat : ℝ) ≤
        (8 * Real.log 21) / (ε : ℝ) := by
  classical
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε0)
  let m : ℕ := Nat.ceil (6 / (ε : ℝ))
  have hm_ge : 6 / (ε : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 0 < m := Nat.ceil_pos.2 (by positivity)
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
  have hsix_le : 6 / (m : ℝ) ≤ (ε : ℝ) := by
    rw [div_le_iff₀ hm_real_pos]; linarith [(div_le_iff₀ hε_pos).1 hm_ge]
  let codes : Finset (ℤ × (Fin m → Fin 7)) :=
    Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ (Finset.univ : Finset (Fin m → Fin 7))
  let active := codes.filter fun c ↦ ∃ u : UnitIntervalLipBall, unitIntervalLipCode m u = c
  let witness : (ℤ × (Fin m → Fin 7)) → UnitIntervalLipBall := fun c ↦
    if h : ∃ u : UnitIntervalLipBall, unitIntervalLipCode m u = c then h.choose else 0
  let net : Finset UnitIntervalLipBall := active.image witness
  have hcov : Metric.IsCover ε (Set.univ : Set UnitIntervalLipBall) (net : Set _) := by
    intro u _
    have hmem_act : unitIntervalLipCode m u ∈ active :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨unitIntervalLipCode_fst_mem u, Finset.mem_univ _⟩,
        ⟨u, rfl⟩⟩
    refine ⟨witness (unitIntervalLipCode m u),
      Finset.mem_coe.2 (Finset.mem_image_of_mem _ hmem_act), ?_⟩
    simp only [Set.mem_ofPred_eq, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)]
    have hw_spec : unitIntervalLipCode m (witness (unitIntervalLipCode m u)) =
        unitIntervalLipCode m u := by
      have hex : ∃ u' : UnitIntervalLipBall, unitIntervalLipCode m u' = unitIntervalLipCode m u :=
        ⟨u, rfl⟩
      dsimp only [witness]
      rw [dite_eq_left hex]
      exact hex.choose_spec
    exact (dist_le_six_div_of_unitIntervalLipCode_eq hm_pos hw_spec.symm).trans hsix_le
  have hle_encard : Metric.coveringNumber ε (Set.univ : Set UnitIntervalLipBall) ≤
      (net.card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact iInf_le_of_le (net : Set _) (iInf_le_of_le (Set.subset_univ _) (iInf_le _ hcov))
  have hne_top : Metric.coveringNumber ε (Set.univ : Set UnitIntervalLipBall) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_encard
  refine ⟨hne_top, ?_⟩
  have hcodes_card : codes.card = (2 * m + 1) * 7 ^ m := by
    simp [codes, Finset.card_product, Int.card_Icc]; omega
  have hnet_card : net.card ≤ 21 ^ m := by
    calc (active.image witness).card ≤ active.card := Finset.card_image_le
      _ ≤ codes.card := Finset.card_filter_le _ _
      _ = (2 * m + 1) * 7 ^ m := hcodes_card
      _ ≤ (3 * m) * 7 ^ m := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 3 ^ m * 7 ^ m := Nat.mul_le_mul_right _ (three_mul_le_three_pow hm_pos)
      _ = 21 ^ m := by rw [← Nat.mul_pow]
  have htoNat_pos : 1 ≤ (Metric.coveringNumber ε (Set.univ : Set UnitIntervalLipBall)).toNat :=
    ENat.toNat_pos (Metric.coveringNumber_pos_iff.2 Set.univ_nonempty).ne' hne_top
  have htoNat_le : (Metric.coveringNumber ε (Set.univ : Set UnitIntervalLipBall)).toNat ≤ 21 ^ m :=
    (ENat.toNat_le_of_le_natCast hle_encard).trans hnet_card
  have hm_lt : (m : ℝ) < 6 / (ε : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hone_le_two_div : (1 : ℝ) ≤ 2 / (ε : ℝ) := (le_div_iff₀ hε_pos).2 (by linarith)
  have hm_le_eight : (m : ℝ) ≤ 8 / (ε : ℝ) := by
    have h8 : 6 / (ε : ℝ) + 2 / (ε : ℝ) = 8 / (ε : ℝ) := by ring
    linarith
  calc Real.log ((Metric.coveringNumber ε (Set.univ : Set UnitIntervalLipBall)).toNat : ℝ)
      ≤ Real.log ((21 ^ m : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast htoNat_pos) (by exact_mod_cast htoNat_le)
    _ = (m : ℝ) * Real.log 21 := by rw [Nat.cast_pow, Real.log_pow]; norm_num
    _ ≤ (8 / (ε : ℝ)) * Real.log 21 :=
        mul_le_mul_of_nonneg_right hm_le_eight (Real.log_nonneg (by norm_num))
    _ = (8 * Real.log 21) / (ε : ℝ) := by ring

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b)]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Dudley metric entropy integral bound on finite subsets $S \subseteq T = U_1([-1, 1]) \times
S^{d-1}$ of diameter $\le 4$:
$$\int_0^4 \sqrt{\log(2 N(\varepsilon, S, \rho))} \, d\varepsilon \le C_{\mathrm{Dudley}} \sqrt{d}$$
with an explicit universal constant $C_{\mathrm{Dudley}} > 0$ (Section 6). -/
theorem absDudleyEntropyIntegral_maxSlicedEmpiricalIndex_le (d : ℕ)
    (S : Finset (MaxSlicedEmpiricalIndex d)) :
    ProbabilityTheory.absDudleyEntropyIntegral 4 (S : Set (MaxSlicedEmpiricalIndex d)) ≤
      (4 * Real.sqrt (32 * Real.log 21) +
        (4 / 3) * (4 : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (4 * Real.sqrt 16)) * Real.sqrt d := by
  set CD : ℝ := 4 * Real.sqrt (32 * Real.log 21) +
    (4 / 3) * (4 : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (4 * Real.sqrt 16)
  have hCD_pos : 0 < CD := by positivity
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp only [Finset.coe_empty, ProbabilityTheory.absDudleyEntropyIntegral_empty]; positivity
  · have hd_pos : 0 < d := by
      by_contra hd0; simp only [not_lt, Nat.le_zero] at hd0; subst hd0
      obtain ⟨t, _⟩ := hS_ne; have hnorm : ‖t.dir.1‖ = 1 := by simp
      rw [Subsingleton.elim t.dir.1 0, norm_zero] at hnorm; norm_num at hnorm
    have : NeZero d := ⟨hd_pos.ne'⟩
    have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ⟨(Classical.arbitrary (MaxSlicedEmpiricalIndex d)).dir⟩
    have hsqrtd1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hd_pos)
    rw [ProbabilityTheory.absDudleyEntropyIntegral_def]
    let f1 : ℝ → ℝ := fun ε ↦ Real.sqrt (32 * Real.log 21) * ε ^ (-(1 / 2 : ℝ))
    let f2 : ℝ → ℝ := fun ε ↦ Real.sqrt (4 * Real.sqrt 16) * Real.sqrt d * ε ^ (-(1 / 4 : ℝ))
    have hf1_int : IntervalIntegrable f1 volume 0 4 :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
    have hf2_int : IntervalIntegrable f2 volume 0 4 :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -(1 / 4 : ℝ))).const_mul _
    have hpt : ∀ ε ∈ Set.Ioc (0 : ℝ) 4,
        Real.sqrt (Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε)
          (S : Set (MaxSlicedEmpiricalIndex d))).toNat : ℝ))) ≤ f1 ε + f2 ε := by
      intro ε hε
      have hε_pos : 0 < ε := hε.1; have hε_le4 : ε ≤ 4 := hε.2
      let η : ℝ≥0 := Real.toNNReal (ε / 4)
      have hη_coe : (η : ℝ) = ε / 4 := Real.coe_toNNReal _ (by positivity)
      have hη_ne : η ≠ 0 := by rw [← NNReal.coe_ne_zero, hη_coe]; positivity
      obtain ⟨hU_ne_top, hU_log⟩ := log_coveringNumber_unitIntervalLipBall_le hη_ne (by linarith)
      obtain ⟨hS_ne_top, hS_card⟩ := coveringNumber_unitSphere_le d hη_ne
      have hprod_ne_top := WithTop.mul_ne_top hU_ne_top hS_ne_top
      have hcov_sub : Metric.coveringNumber (Real.toNNReal ε)
          (S : Set (MaxSlicedEmpiricalIndex d)) ≤
          Metric.coveringNumber η (Set.univ : Set UnitIntervalLipBall) *
            Metric.coveringNumber η
              (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
        have h1 := Metric.coveringNumber_subset_le (ε := Real.toNNReal ε)
          (Set.subset_univ (S : Set (MaxSlicedEmpiricalIndex d)))
        have hdiv_eq : Real.toNNReal ε / 2 = 2 * η := by
          ext; simp [Real.coe_toNNReal _ hε_pos.le, hη_coe]; ring
        rw [hdiv_eq] at h1; exact h1.trans (coveringNumber_maxSlicedEmpiricalIndex_two_mul_le d η)
      let NU := (Metric.coveringNumber η (Set.univ : Set UnitIntervalLipBall)).toNat
      let NS := (Metric.coveringNumber η
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))).toNat
      let NC := (Metric.coveringNumber (Real.toNNReal ε)
        (S : Set (MaxSlicedEmpiricalIndex d))).toNat
      have hNU_pos : 1 ≤ NU :=
        ENat.toNat_pos (Metric.coveringNumber_pos_iff.2 Set.univ_nonempty).ne' hU_ne_top
      have hNS_pos : 1 ≤ NS :=
        ENat.toNat_pos (Metric.coveringNumber_pos_iff.2 Set.univ_nonempty).ne' hS_ne_top
      have hNC_pos : 1 ≤ NC := ENat.toNat_pos (Metric.coveringNumber_pos_iff.2 hS_ne).ne'
        (ne_top_of_le_ne_top hprod_ne_top hcov_sub)
      have hNC_le : (NC : ℝ) ≤ (NU : ℝ) * (NS : ℝ) := by
        have hnat : NC ≤ NU * NS := by
          rw [← ENat.toNat_mul _ _]; exact ENat.toNat_le_toNat hcov_sub hprod_ne_top
        exact_mod_cast hnat
      have h2NS_le : 2 * (NS : ℝ) ≤ (16 / ε) ^ (2 * d) := by
        have h8_ge1 : (1 : ℝ) ≤ 8 / ε := (le_div_iff₀ hε_pos).2 (by linarith)
        have hbase_ge2 : 2 ≤ 1 + 2 / (η : ℝ) := by
          rw [hη_coe, show 2 / (ε / 4) = 8 / ε by ring]; linarith
        have hbase_le : 1 + 2 / (η : ℝ) ≤ 16 / ε := by
          rw [hη_coe, show 2 / (ε / 4) = 8 / ε by ring]
          have h16 : 16 / ε = 8 / ε + 8 / ε := by ring
          linarith
        calc 2 * (NS : ℝ) ≤ 2 * (1 + 2 / (η : ℝ)) ^ d := by gcongr
          _ ≤ (1 + 2 / (η : ℝ)) * (1 + 2 / (η : ℝ)) ^ d := by gcongr
          _ = (1 + 2 / (η : ℝ)) ^ (d + 1) := (pow_succ' _ d).symm
          _ ≤ (16 / ε) ^ (d + 1) := pow_le_pow_left₀ (by positivity) hbase_le _
          _ ≤ (16 / ε) ^ (2 * d) := pow_le_pow_right₀ (by linarith) (by omega)
      have hlog_16 : Real.log (16 / ε) ≤ 2 * Real.sqrt 16 * ε ^ (-(1 / 2 : ℝ)) := by
        have hx_pos : 0 < 16 / ε := by positivity
        have h1 : Real.log (16 / ε) = 2 * Real.log (Real.sqrt (16 / ε)) := by
          calc Real.log (16 / ε) = Real.log (Real.sqrt (16 / ε) ^ 2) := by
                rw [Real.sq_sqrt hx_pos.le]
            _ = 2 * Real.log (Real.sqrt (16 / ε)) := by rw [Real.log_pow]; norm_num
        have h2 : Real.log (Real.sqrt (16 / ε)) ≤ Real.sqrt (16 / ε) :=
          (Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx_pos)).trans (by linarith)
        have h3 : Real.sqrt (16 / ε) = Real.sqrt 16 * ε ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_eq_rpow ε, Real.rpow_neg hε_pos.le,
            div_eq_mul_inv]
        linarith
      have hlog_prod : Real.log (2 * (NC : ℝ)) ≤
          (32 * Real.log 21) * ε⁻¹ + (4 * Real.sqrt 16 * d) * ε ^ (-(1 / 2 : ℝ)) := by
        have h2 : Real.log (2 * (NC : ℝ)) ≤ Real.log ((NU : ℝ) * (2 * (NS : ℝ))) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_mul (by norm_num) (by positivity),
          Real.log_mul (by positivity) (by positivity)] at h2
        have hU_bound : Real.log (NU : ℝ) ≤ (32 * Real.log 21) * ε⁻¹ := by
          calc Real.log (NU : ℝ) ≤ (8 * Real.log 21) / (η : ℝ) := hU_log
            _ = (32 * Real.log 21) * ε⁻¹ := by rw [hη_coe]; ring
        have hS_bound : Real.log (2 * (NS : ℝ)) ≤ (4 * Real.sqrt 16 * d) * ε ^ (-(1 / 2 : ℝ)) := by
          calc Real.log (2 * (NS : ℝ)) ≤ Real.log ((16 / ε) ^ (2 * d)) :=
                Real.log_le_log (by positivity) h2NS_le
            _ = (2 * (d : ℝ)) * Real.log (16 / ε) := by rw [Real.log_pow]; push_cast; ring
            _ ≤ (2 * (d : ℝ)) * (2 * Real.sqrt 16 * ε ^ (-(1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left hlog_16 (by positivity)
            _ = (4 * Real.sqrt 16 * d) * ε ^ (-(1 / 2 : ℝ)) := by ring
        rw [Real.log_mul (by norm_num) (by positivity)]; linarith
      have hterm1 : Real.sqrt ((32 * Real.log 21) * ε⁻¹) = f1 ε := by
        dsimp only [f1]; rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ε⁻¹,
          ← Real.rpow_neg_one, ← Real.rpow_mul hε_pos.le]; norm_num
      have hterm2 : Real.sqrt ((4 * Real.sqrt 16 * d) * ε ^ (-(1 / 2 : ℝ))) = f2 ε := by
        dsimp only [f2]; rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_eq_rpow (ε ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hε_pos.le]; norm_num
      calc Real.sqrt (Real.log (2 * (NC : ℝ)))
          ≤ Real.sqrt ((32 * Real.log 21) * ε⁻¹ + (4 * Real.sqrt 16 * d) * ε ^ (-(1 / 2 : ℝ))) :=
            Real.sqrt_le_sqrt hlog_prod
        _ ≤ Real.sqrt ((32 * Real.log 21) * ε⁻¹) +
              Real.sqrt ((4 * Real.sqrt 16 * d) * ε ^ (-(1 / 2 : ℝ))) :=
            sqrt_add_le (by positivity) (by positivity)
        _ = f1 ε + f2 ε := by rw [hterm1, hterm2]
    have hint_le : ∫ ε in Set.Ioc (0 : ℝ) 4,
        Real.sqrt (Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε)
          (S : Set (MaxSlicedEmpiricalIndex d))).toNat : ℝ))) ≤
        ∫ ε in Set.Ioc (0 : ℝ) 4, (f1 ε + f2 ε) :=
      setIntegral_mono_on
        (ProbabilityTheory.integrableOn_absDudleyEntropyIntegrand_of_finite S.finite_toSet 4)
        (hf1_int.add hf2_int).1 measurableSet_Ioc hpt
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
      intervalIntegral.integral_add hf1_int hf2_int] at hint_le
    have hint1 : ∫ ε in (0 : ℝ)..4, f1 ε = 4 * Real.sqrt (32 * Real.log 21) := by
      dsimp only [f1]; rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
      have h4_half : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num [h4_half]; ring
    have hint2 : ∫ ε in (0 : ℝ)..4, f2 ε =
        (4 / 3) * (4 : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (4 * Real.sqrt 16) * Real.sqrt d := by
      dsimp only [f2]; rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 4 : ℝ)))]; norm_num; ring
    rw [hint1, hint2] at hint_le
    have h1_le_d : 4 * Real.sqrt (32 * Real.log 21) ≤
        4 * Real.sqrt (32 * Real.log 21) * Real.sqrt d := by
      nlinarith [Real.sqrt_nonneg (32 * Real.log 21)]
    have hdist : (4 * Real.sqrt (32 * Real.log 21) +
        (4 / 3) * (4 : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (4 * Real.sqrt 16)) * Real.sqrt d =
        4 * Real.sqrt (32 * Real.log 21) * Real.sqrt d +
          (4 / 3) * (4 : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (4 * Real.sqrt 16) * Real.sqrt d := by
      ring
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]; dsimp only [CD]; linarith

private lemma measurable_finset_sup' {Ω α : Type*} [MeasurableSpace Ω]
    (s : Finset α) (hs : s.Nonempty) (f : α → Ω → ℝ) (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable (fun ω ↦ s.sup' hs fun a ↦ f a ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have heq : (fun ω ↦ (insert a s).sup' hs fun b ↦ f b ω) =
          fun ω ↦ max (f a ω) (s.sup' hs' fun b ↦ f b ω) := by
        ext ω; exact Finset.sup'_insert hs' _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs' fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_sum_eval {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_iSup_abs_empiricalSlicedProcess {d n : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ k, Measurable (X k)) :
    Measurable (fun ω ↦ ⨆ t : MaxSlicedEmpiricalIndex d, |empiricalSlicedProcess X P t ω|) := by
  classical
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨e0, Metric.mem_sphere.2 (by simp [e0, dist_zero_right])⟩
  have : Nonempty (MaxSlicedEmpiricalIndex d) := ⟨⟨0, θ₀⟩⟩
  obtain ⟨q0, hq0_dense⟩ := TopologicalSpace.exists_dense_seq (MaxSlicedEmpiricalIndex d)
  let q : ℕ → MaxSlicedEmpiricalIndex d
    | 0 => ⟨0, θ₀⟩
    | m + 1 => q0 m
  have hq_dense : DenseRange q :=
    hq0_dense.mono (by rintro _ ⟨m, rfl⟩; exact ⟨m + 1, rfl⟩)
  set S : ℕ → Finset (MaxSlicedEmpiricalIndex d) := fun m ↦ (Finset.range (m + 1)).image q
  have hS_ne : ∀ m, (S m).Nonempty := fun m ↦
    ⟨q 0, Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.zero_lt_succ m))⟩
  set M : ℕ → Ω → ℝ := fun m ω ↦
    (S m).sup' (hS_ne m) fun t ↦ |empiricalSlicedProcess X P t ω|
  set Msup : Ω → ℝ := fun ω ↦ ⨆ t : MaxSlicedEmpiricalIndex d, |empiricalSlicedProcess X P t ω|
  have hM_meas : ∀ m : ℕ, Measurable (M m) := fun m ↦
    measurable_finset_sup' (S m) (hS_ne m) _ fun t _ ↦
      (measurable_empiricalSlicedProcess hX P t).norm
  have hM_tendsto : ∀ ω : Ω, Tendsto (fun m ↦ M m ω) atTop (𝓝 (Msup ω)) := by
    intro ω
    have hcont : Continuous (fun t : MaxSlicedEmpiricalIndex d ↦
        |empiricalSlicedProcess X P t ω|) := by
      refine continuous_abs.comp
        (continuous_const.mul (continuous_finset_sum_eval Finset.univ _ fun k _ ↦ ?_))
      refine Continuous.sub (lipschitzWith_evalMaxSlicedIndex_swap (X k ω)).continuous ?_
      refine continuous_iff_continuousAt.2 fun t₀ ↦
        tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (Filter.Eventually.of_forall fun t ↦
            ((lipschitzWith_evalMaxSlicedIndex t).continuous.measurable.comp
              (hX k)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun t ↦ ae_of_all _ fun ω' ↦ by
            rw [Real.norm_eq_abs]; exact abs_evalMaxSlicedIndex_le_one t (X k ω'))
          (integrable_const 1)
          (ae_of_all _ fun ω' ↦
            ((lipschitzWith_evalMaxSlicedIndex_swap (X k ω')).continuous.tendsto t₀))
    have hbdd_M : BddAbove (Set.range fun m : ℕ ↦ M m ω) := by
      refine ⟨2 * Real.sqrt n, ?_⟩; rintro _ ⟨m, rfl⟩
      exact Finset.sup'_le (hS_ne m) _ fun t _ ↦ abs_empiricalSlicedProcess_le (P := P) hX t ω
    have hbdd_T : BddAbove (Set.range fun t : MaxSlicedEmpiricalIndex d ↦
        |empiricalSlicedProcess X P t ω|) :=
      ⟨2 * Real.sqrt n, by rintro _ ⟨t, rfl⟩; exact abs_empiricalSlicedProcess_le (P := P) hX t ω⟩
    have hM_mono : Monotone (fun m ↦ M m ω) := fun a b hab ↦
      Finset.sup'_mono (f := fun t ↦ |empiricalSlicedProcess X P t ω|)
        (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hab 1))) (hS_ne a)
    have hsup_eq : (⨆ m : ℕ, M m ω) = Msup ω := by
      refine le_antisymm
        (ciSup_le fun m ↦ Finset.sup'_le (hS_ne m) _ fun t _ ↦ le_ciSup hbdd_T t)
        (ciSup_le fun t ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcont t ε hε
      obtain ⟨i, hi⟩ := Metric.denseRange_iff.1 hq_dense t δ hδ
      have hdist_lt := hball (q i) (by rwa [dist_comm])
      rw [Real.dist_eq, abs_lt] at hdist_lt
      have hle_Mi : |empiricalSlicedProcess X P (q i) ω| ≤ M i ω :=
        Finset.le_sup' (fun s ↦ |empiricalSlicedProcess X P s ω|)
          (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_self i)))
      linarith [hle_Mi.trans (le_ciSup hbdd_M i)]
    rw [← hsup_eq]; exact tendsto_atTop_ciSup hM_mono hbdd_M
  exact measurable_of_tendsto_metrizable hM_meas (tendsto_pi_nhds.2 hM_tendsto)

private lemma ae_norm_le_one_of_map_eq {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ k, Measurable (X k))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1)
    (hdist : ∀ k, Measure.map (X k) P = μ) (k : Fin n) :
    ∀ᵐ ω ∂P, ‖X k ω‖ ≤ 1 := by
  have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  exact (ae_map_iff (hX k).aemeasurable hs).1 (by rw [hdist k]; exact hμ)

/-- Integrability of $W_1(\mu_n, \mu)$ for identically distributed observations supported on the
closed unit ball $B_1$. -/
theorem integrable_wassersteinEDist_empiricalMeasure {d n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ k, Measurable (X k))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1)
    (hdist : ∀ k, Measure.map (X k) P = μ) :
    Integrable (fun ω ↦ (TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) μ).toReal) P := by
  let empOf : (Fin n → EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun x ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _)
  let F : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ (TauCeti.wassersteinEDist 1 (empOf x) μ).toReal
  have hdirac_μ : TauCeti.wassersteinEDist 1 (Measure.dirac 0) μ ≤ 1 := by
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist,
      eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable]
    calc ∫⁻ x, ‖edist 0 x‖ₑ ∂μ
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := lintegral_mono_ae (hμ.mono fun x hx ↦ by
          simpa [edist_dist, dist_zero_left] using ENNReal.ofReal_le_ofReal hx)
      _ = 1 := by simp
  have hfin_emp : ∀ x, TauCeti.wassersteinEDist 1 (empOf x) μ ≠ ⊤ := by
    intro x
    have h0 : empOf 0 = Measure.dirac 0 := by
      simp only [empOf, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Pi.zero_apply,
        Finset.sum_const, Finset.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, Fintype.card_fin,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (NeZero.ne n)) (ENNReal.natCast_ne_top n),
        one_smul]
    have hx0 : TauCeti.wassersteinEDist 1 (empOf x) (Measure.dirac 0) ≤
        ENNReal.ofReal ((∑ j, ‖x j - (0 : Fin n → EuclideanSpace ℝ (Fin d)) j‖) / n) := by
      rw [← h0]
      exact MeasureTheory.wassersteinEDist_one_empiricalMeasureOfFintype_fin_le n x 0
    have htri := TauCeti.wassersteinEDist_triangle measurable_edist le_rfl
      (empOf x) (Measure.dirac 0) μ
    exact ((htri.trans (add_le_add hx0 hdirac_μ)).trans_lt
      (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩)).ne
  have hlip : LipschitzWith 1 F := by
    refine LipschitzWith.of_dist_le_mul fun x z ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    have hle : ∀ a b : Fin n → EuclideanSpace ℝ (Fin d), F a - F b ≤ dist a b := by
      intro a b
      have hab : TauCeti.wassersteinEDist 1 (empOf a) (empOf b) ≤ ENNReal.ofReal (dist a b) := by
        refine (MeasureTheory.wassersteinEDist_one_empiricalMeasureOfFintype_fin_le n a b).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos n))]
        calc ∑ j : Fin n, ‖a j - b j‖
            ≤ ∑ _ : Fin n, dist a b := Finset.sum_le_sum fun j _ ↦ by
              rw [← dist_eq_norm]; exact dist_le_pi_dist a b j
          _ = dist a b * n := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
      have htri := (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl
        (empOf a) (empOf b) μ).trans (add_le_add_left hab _)
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfin_emp b⟩) htri
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (hfin_emp b),
        ENNReal.toReal_ofReal dist_nonneg] at htr
      linarith
    exact ⟨by have := hle z x; rw [dist_comm z x] at this; linarith, hle x z⟩
  have hmeas : Measurable (fun ω ↦
      (TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) μ).toReal) := by
    have heq : (fun ω ↦ (TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) μ).toReal) =
        fun ω ↦ F (fun k ↦ X k ω) := by
      ext ω; simp [F, empOf, empiricalMeasureVec_eq_empiricalMeasureOfFintype]
    rw [heq]
    exact hlip.continuous.measurable.comp (measurable_pi_iff.2 hX)
  have hX_bound : ∀ k, ∀ᵐ ω ∂P, ‖X k ω‖ ≤ 1 := ae_norm_le_one_of_map_eq hX hμ hdist
  have hbound : ∀ᵐ ω ∂P,
      ‖(TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) μ).toReal‖ ≤ 2 := by
    filter_upwards [ae_all_iff.2 hX_bound] with ω hω
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hw_le : TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) μ ≤ 2 := by
      have htri := TauCeti.wassersteinEDist_triangle measurable_edist le_rfl
        (empiricalMeasureVec X ω) (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) μ
      have h1 : TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) (Measure.dirac 0) ≤ 1 := by
        rw [TauCeti.wassersteinEDist_dirac_right measurable_edist,
          eLpNorm_one_eq_lintegral_eNorm measurable_edist_left.aestronglyMeasurable]
        calc ∫⁻ x, ‖edist x 0‖ₑ ∂(empiricalMeasureVec X ω)
            ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(empiricalMeasureVec X ω) := by
              refine lintegral_mono_ae
                ((ae_norm_le_one_empiricalMeasureVec X hω).mono fun x hx ↦ ?_)
              simpa [edist_dist, dist_zero_right] using ENNReal.ofReal_le_ofReal hx
          _ = 1 := by simp
      have h2 : TauCeti.wassersteinEDist 1 (Measure.dirac 0) μ ≤ 1 := by
        rw [TauCeti.wassersteinEDist_dirac_left measurable_edist,
          eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable]
        calc ∫⁻ x, ‖edist 0 x‖ₑ ∂μ
            ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by
              refine lintegral_mono_ae (hμ.mono fun x hx ↦ ?_)
              simpa [edist_dist, dist_zero_left] using ENNReal.ofReal_le_ofReal hx
          _ = 1 := by simp
      calc TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) μ
          ≤ TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) (Measure.dirac 0) +
              TauCeti.wassersteinEDist 1 (Measure.dirac 0) μ := htri
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    calc (TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) μ).toReal
        ≤ (2 : ℝ≥0∞).toReal := ENNReal.toReal_mono (by norm_num) hw_le
      _ = 2 := by norm_num
  exact Integrable.of_bound hmeas.aestronglyMeasurable 2 hbound

/-- Integrability of $\sup_{\|\theta\| = 1} W_1(\mu_{n,\theta}, \mu_\theta)$ for i.d. samples
supported on the closed unit ball $B_1$. -/
theorem integrable_unitSphereMaxSlicedW1_empiricalMeasure {d n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ k, Measurable (X k))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1)
    (hdist : ∀ k, Measure.map (X k) P = μ) :
    Integrable (fun ω ↦ unitSphereMaxSlicedW1 (empiricalMeasureVec X ω) μ) P := by
  have hX_bound : ∀ k, ∀ᵐ ω ∂P, ‖X k ω‖ ≤ 1 := ae_norm_le_one_of_map_eq hX hμ hdist
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp [unitSphereMaxSlicedW1_zero_dim]
  · have : NeZero d := ⟨hd_pos.ne'⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
    have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
    have hae_eq : (fun ω ↦ unitSphereMaxSlicedW1 (empiricalMeasureVec X ω) μ) =ᵐ[P]
        fun ω ↦ (Real.sqrt n)⁻¹ * ⨆ t : MaxSlicedEmpiricalIndex d,
          |empiricalSlicedProcess X P t ω| :=
      (ae_all_iff.2 hX_bound).mono fun ω hω ↦
        unitSphereMaxSlicedW1_empiricalMeasure_eq_inv_sqrt_mul_iSup hX hμ hdist hω
    have hint_aux : Integrable
        (fun ω ↦ (Real.sqrt n)⁻¹ * ⨆ t : MaxSlicedEmpiricalIndex d,
          |empiricalSlicedProcess X P t ω|) P := by
      refine Integrable.of_bound
        ((measurable_iSup_abs_empiricalSlicedProcess hd_pos hX).const_mul
          (Real.sqrt n)⁻¹).aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ ?_)
      have hsup_nn : 0 ≤ ⨆ t : MaxSlicedEmpiricalIndex d, |empiricalSlicedProcess X P t ω| :=
        Real.iSup_nonneg fun _ ↦ abs_nonneg _
      have hsup_le : (⨆ t : MaxSlicedEmpiricalIndex d, |empiricalSlicedProcess X P t ω|) ≤
          2 * Real.sqrt n :=
        ciSup_le fun t ↦ abs_empiricalSlicedProcess_le (P := P) hX t ω
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hsqrt_n_pos.le) hsup_nn)]
      calc (Real.sqrt n)⁻¹ * (⨆ t : MaxSlicedEmpiricalIndex d, |empiricalSlicedProcess X P t ω|)
          ≤ (Real.sqrt n)⁻¹ * (2 * Real.sqrt n) :=
            mul_le_mul_of_nonneg_left hsup_le (inv_nonneg.2 hsqrt_n_pos.le)
        _ = 2 := by field_simp [hsqrt_n_pos.ne']
    exact hint_aux.congr hae_eq.symm

/-- **Theorem 2.1 (Equation (2.4))** (Bobkov–Götze, `arXiv:2412.10276`, Sections 2 & 6):
If $X_1, \dots, X_n$ are i.i.d. random vectors in $\mathbb{R}^d$ with law $\mu$ supported on the
closed unit ball $B_1$, then
$$\mathbb{E} \sup_{\|\theta\| = 1} W_1(\mu_{n,\theta}, \mu_\theta) \le C \sqrt{\frac{d}{n}}$$
with an explicit universal constant $C > 0$. -/
theorem expect_unitSphereMaxSlicedW1_empiricalMeasure_le {d n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ k, Measurable (X k))
    (hIndep : iIndepFun X P)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1)
    (hdist : ∀ k, Measure.map (X k) P = μ) :
    ∫ ω, unitSphereMaxSlicedW1 (empiricalMeasureVec X ω) μ ∂P ≤
      (12 * (4 * Real.sqrt (32 * Real.log 21) +
        (4 / 3) * (4 : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (4 * Real.sqrt 16))) *
        Real.sqrt ((d : ℝ) / (n : ℝ)) := by
  classical
  have hX_bound : ∀ k, ∀ᵐ ω ∂P, ‖X k ω‖ ≤ 1 := ae_norm_le_one_of_map_eq hX hμ hdist
  set CD : ℝ := 4 * Real.sqrt (32 * Real.log 21) +
    (4 / 3) * (4 : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (4 * Real.sqrt 16)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp [unitSphereMaxSlicedW1_zero_dim]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
    have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ 1
    let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨e0, Metric.mem_sphere.2 (by simp [e0, dist_zero_right])⟩
    have : Nonempty (MaxSlicedEmpiricalIndex d) := ⟨⟨0, θ₀⟩⟩
    obtain ⟨q0, hq0_dense⟩ := TopologicalSpace.exists_dense_seq (MaxSlicedEmpiricalIndex d)
    let q : ℕ → MaxSlicedEmpiricalIndex d
      | 0 => ⟨0, θ₀⟩
      | m + 1 => q0 m
    have hq_dense : DenseRange q :=
      hq0_dense.mono (by rintro _ ⟨m, rfl⟩; exact ⟨m + 1, rfl⟩)
    set S : ℕ → Finset (MaxSlicedEmpiricalIndex d) := fun m ↦ (Finset.range (m + 1)).image q
    have hS_ne : ∀ m, (S m).Nonempty := fun m ↦
      ⟨q 0, Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.zero_lt_succ m))⟩
    have ht₀_mem : ∀ m, (⟨0, θ₀⟩ : MaxSlicedEmpiricalIndex d) ∈ S m := fun m ↦
      Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ m), rfl⟩
    set M : ℕ → Ω → ℝ := fun m ω ↦
      (S m).sup' (hS_ne m) fun t ↦ |empiricalSlicedProcess X P t ω|
    set Msup : Ω → ℝ := fun ω ↦ ⨆ t : MaxSlicedEmpiricalIndex d, |empiricalSlicedProcess X P t ω|
    have hproc := isSubgaussianIncrementProcess_empiricalSlicedProcess hX hIndep hX_bound
    have hM_int_le : ∀ m : ℕ, ∫ ω, M m ω ∂P ≤ 12 * CD * Real.sqrt d := by
      intro m
      have hch := hproc.integral_sup'_abs_sub_le_absDudleyEntropyIntegral
        (hS_ne m) (ht₀_mem m) (D := 4) (by norm_num)
        (fun s _ t _ ↦ MaxSlicedEmpiricalIndex.dist_le_four s t)
      have hcongr : (fun ω ↦ (S m).sup' (hS_ne m) fun t ↦
          |empiricalSlicedProcess X P t ω - empiricalSlicedProcess X P ⟨0, θ₀⟩ ω|) = M m := by
        ext ω; dsimp only [M]; congr 1 with t; rw [empiricalSlicedProcess_zero_func, sub_zero]
      rw [hcongr, NNReal.coe_one, mul_one] at hch
      have hdud := absDudleyEntropyIntegral_maxSlicedEmpiricalIndex_le d (S m)
      dsimp only [CD] at hdud ⊢
      exact hch.trans ((mul_le_mul_of_nonneg_left hdud (by norm_num)).trans_eq (by ring))
    have hM_meas : ∀ m : ℕ, Measurable (M m) := fun m ↦
      measurable_finset_sup' (S m) (hS_ne m) _ fun t _ ↦
        (measurable_empiricalSlicedProcess hX P t).norm
    have hM_bound : ∀ m : ℕ, ∀ ω : Ω, ‖M m ω‖ ≤ 2 * Real.sqrt n := by
      intro m ω
      rw [Real.norm_of_nonneg (le_trans (abs_nonneg _)
        (Finset.le_sup' (fun t ↦ |empiricalSlicedProcess X P t ω|) (ht₀_mem m)))]
      exact Finset.sup'_le (hS_ne m) _ fun t _ ↦ abs_empiricalSlicedProcess_le (P := P) hX t ω
    have hM_mono : ∀ ω : Ω, Monotone (fun m ↦ M m ω) := fun ω a b hab ↦
      Finset.sup'_mono (f := fun t ↦ |empiricalSlicedProcess X P t ω|)
        (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hab 1))) (hS_ne a)
    have hM_tendsto : ∀ ω : Ω, Tendsto (fun m ↦ M m ω) atTop (𝓝 (Msup ω)) := by
      intro ω
      have hcont : Continuous (fun t : MaxSlicedEmpiricalIndex d ↦
          |empiricalSlicedProcess X P t ω|) := by
        refine continuous_abs.comp
          (continuous_const.mul (continuous_finset_sum_eval Finset.univ _ fun k _ ↦ ?_))
        refine Continuous.sub (lipschitzWith_evalMaxSlicedIndex_swap (X k ω)).continuous ?_
        refine continuous_iff_continuousAt.2 fun t₀ ↦
          tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (Filter.Eventually.of_forall fun t ↦
              ((lipschitzWith_evalMaxSlicedIndex t).continuous.measurable.comp
                (hX k)).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun t ↦ ae_of_all _ fun ω' ↦ by
              rw [Real.norm_eq_abs]; exact abs_evalMaxSlicedIndex_le_one t (X k ω'))
            (integrable_const 1)
            (ae_of_all _ fun ω' ↦
              ((lipschitzWith_evalMaxSlicedIndex_swap (X k ω')).continuous.tendsto t₀))
      have hbdd_M : BddAbove (Set.range fun m : ℕ ↦ M m ω) := by
        refine ⟨2 * Real.sqrt n, ?_⟩; rintro _ ⟨m, rfl⟩
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_bound m ω)
      have hbdd_T : BddAbove (Set.range fun t : MaxSlicedEmpiricalIndex d ↦
          |empiricalSlicedProcess X P t ω|) :=
        ⟨2 * Real.sqrt n, by rintro _ ⟨t, rfl⟩; exact abs_empiricalSlicedProcess_le (P := P) hX t ω⟩
      have hsup_eq : (⨆ m : ℕ, M m ω) = Msup ω := by
        refine le_antisymm
          (ciSup_le fun m ↦ Finset.sup'_le (hS_ne m) _ fun t _ ↦ le_ciSup hbdd_T t)
          (ciSup_le fun t ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
        obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcont t ε hε
        obtain ⟨i, hi⟩ := Metric.denseRange_iff.1 hq_dense t δ hδ
        have hdist_lt := hball (q i) (by rwa [dist_comm])
        rw [Real.dist_eq, abs_lt] at hdist_lt
        have hle_Mi : |empiricalSlicedProcess X P (q i) ω| ≤ M i ω :=
          Finset.le_sup' (fun s ↦ |empiricalSlicedProcess X P s ω|)
            (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_self i)))
        linarith [hle_Mi.trans (le_ciSup hbdd_M i)]
      rw [← hsup_eq]; exact tendsto_atTop_ciSup (hM_mono ω) hbdd_M
    have htend_int : Tendsto (fun m ↦ ∫ ω, M m ω ∂P) atTop (𝓝 (∫ ω, Msup ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * Real.sqrt n)
        (fun m ↦ (hM_meas m).aestronglyMeasurable) (integrable_const _)
        (fun m ↦ ae_of_all _ (hM_bound m)) (ae_of_all _ hM_tendsto)
    have hMsup_int_le : ∫ ω, Msup ω ∂P ≤ 12 * CD * Real.sqrt d :=
      le_of_tendsto htend_int (Filter.Eventually.of_forall hM_int_le)
    have hae_eq : (fun ω ↦ unitSphereMaxSlicedW1 (empiricalMeasureVec X ω) μ) =ᵐ[P]
        fun ω ↦ (Real.sqrt n)⁻¹ * Msup ω :=
      (ae_all_iff.2 hX_bound).mono fun ω hω ↦
        unitSphereMaxSlicedW1_empiricalMeasure_eq_inv_sqrt_mul_iSup hX hμ hdist hω
    rw [integral_congr_ae hae_eq, integral_const_mul]
    calc (Real.sqrt n)⁻¹ * ∫ ω, Msup ω ∂P
        ≤ (Real.sqrt n)⁻¹ * (12 * CD * Real.sqrt d) :=
          mul_le_mul_of_nonneg_left hMsup_int_le (inv_nonneg.2 hsqrt_n_pos.le)
      _ = (12 * CD) * (Real.sqrt d / Real.sqrt n) := by ring
      _ = (12 * CD) * Real.sqrt ((d : ℝ) / (n : ℝ)) := by rw [Real.sqrt_div (Nat.cast_nonneg d)]

/-- **Equation (2.3)** (Bobkov–Götze, `arXiv:2412.10276`, Section 2):
If $X_1, \dots, X_n$ are identically distributed random vectors in $\mathbb{R}^d$ with law $\mu$
supported on the closed unit ball $B_1$, then applying Equation (1.6) and Jensen's inequality to
the concave function $x \mapsto x^{2/(d+2)}$ on $[0, \infty)$ yields
$$\mathbb{E}\, W_1(\mu_n, \mu) \le 18\, \Big[\mathbb{E} \sup_{\|\theta\| = 1}
  W_1(\mu_{n,\theta}, \mu_\theta)\Big]^{\frac{2}{d + 2}}.$$ -/
theorem expect_wassersteinEDist_empiricalMeasure_le {d n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ k, Measurable (X k))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1)
    (hdist : ∀ k, Measure.map (X k) P = μ) :
    ∫ ω, (TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) μ).toReal ∂P ≤
      18 * (∫ ω, unitSphereMaxSlicedW1 (empiricalMeasureVec X ω) μ ∂P) ^
        ((2 : ℝ) / ((d : ℝ) + 2)) := by
  have hX_bound : ∀ k, ∀ᵐ ω ∂P, ‖X k ω‖ ≤ 1 := ae_norm_le_one_of_map_eq hX hμ hdist
  have hint_w : Integrable
      (fun ω ↦ (TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) μ).toReal) P :=
    integrable_wassersteinEDist_empiricalMeasure hX hμ hdist
  set α : ℝ := (2 : ℝ) / ((d : ℝ) + 2)
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    dsimp only [α]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) d]
  let S : Ω → ℝ := fun ω ↦ unitSphereMaxSlicedW1 (empiricalMeasureVec X ω) μ
  have hint_s : Integrable S P :=
    integrable_unitSphereMaxSlicedW1_empiricalMeasure hX hμ hdist
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ unitSphereMaxSlicedW1_nonneg _ _
  have hint_Sα : Integrable (fun ω ↦ (S ω) ^ α) P := by
    refine (integrable_const (1 : ℝ) |>.add hint_s).mono'
      (hint_s.aemeasurable.pow_const α).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hS_nn ω) α)]
    rcases le_total (S ω) 1 with hle1 | hge1
    · calc (S ω) ^ α ≤ (1 : ℝ) ^ α := Real.rpow_le_rpow (hS_nn ω) hle1 hα0
        _ = 1 := Real.one_rpow α
        _ ≤ 1 + S ω := le_add_of_nonneg_right (hS_nn ω)
    · calc (S ω) ^ α ≤ (S ω) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hα1
        _ = S ω := Real.rpow_one _
        _ ≤ 1 + S ω := le_add_of_nonneg_left zero_le_one
  have hae_le : (fun ω ↦ (TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) μ).toReal) ≤ᵐ[P]
      fun ω ↦ 18 * (S ω) ^ α :=
    (ae_all_iff.2 hX_bound).mono fun ω hω ↦
      cramerWold_wassersteinEDist_le_of_supported_unitBall
        (ae_norm_le_one_empiricalMeasureVec X hω) hμ
  have hjensen : ∫ ω, (S ω) ^ α ∂P ≤ (∫ ω, S ω ∂P) ^ α :=
    (Real.concaveOn_rpow hα0 hα1).le_map_integral
      (Real.continuous_rpow_const hα0).continuousOn isClosed_Ici
      (ae_of_all _ fun ω ↦ Set.mem_Ici.2 (hS_nn ω)) hint_s hint_Sα
  calc ∫ ω, (TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) μ).toReal ∂P
      ≤ ∫ ω, 18 * (S ω) ^ α ∂P := integral_mono_ae hint_w (hint_Sα.const_mul 18) hae_le
    _ = 18 * ∫ ω, (S ω) ^ α ∂P := integral_const_mul 18 _
    _ ≤ 18 * (∫ ω, S ω ∂P) ^ α := by gcongr

/-- Combined empirical convergence rate from Equation (2.3) and Theorem 2.1 (Section 2):
for i.d. observations $X_1, \dots, X_n \sim \mu$ supported on the unit ball $B_1$ (independent
for the Theorem 2.1 bound),
$$\mathbb{E}\, W_1(\mu_n, \mu) \le
  18 \left(C \sqrt{\frac{d}{n}}\right)^{\frac{2}{d + 2}}.$$ -/
theorem expect_wassersteinEDist_empiricalMeasure_le_rate {d n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ k, Measurable (X k))
    (hIndep : iIndepFun X P)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1)
    (hdist : ∀ k, Measure.map (X k) P = μ) :
    ∫ ω, (TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) μ).toReal ∂P ≤
      18 * ((12 * (4 * Real.sqrt (32 * Real.log 21) +
        (4 / 3) * (4 : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (4 * Real.sqrt 16))) *
        Real.sqrt ((d : ℝ) / (n : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) + 2)) := by
  have h23 := expect_wassersteinEDist_empiricalMeasure_le hX hμ hdist
  have h24 := expect_unitSphereMaxSlicedW1_empiricalMeasure_le hX hIndep hμ hdist
  have hint_nn : 0 ≤ ∫ ω, unitSphereMaxSlicedW1 (empiricalMeasureVec X ω) μ ∂P :=
    integral_nonneg fun ω ↦ unitSphereMaxSlicedW1_nonneg _ _
  have hexp_nn : 0 ≤ (2 : ℝ) / ((d : ℝ) + 2) := by positivity
  calc ∫ ω, (TauCeti.wassersteinEDist 1 (empiricalMeasureVec X ω) μ).toReal ∂P
      ≤ 18 * (∫ ω, unitSphereMaxSlicedW1 (empiricalMeasureVec X ω) μ ∂P) ^
          ((2 : ℝ) / ((d : ℝ) + 2)) := h23
    _ ≤ 18 * ((12 * (4 * Real.sqrt (32 * Real.log 21) +
          (4 / 3) * (4 : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (4 * Real.sqrt 16))) *
          Real.sqrt ((d : ℝ) / (n : ℝ))) ^ ((2 : ℝ) / ((d : ℝ) + 2)) := by gcongr

/-- **Asymptotic optimality of the exponent $\alpha$ in Section 2**:
Suppose $d \ge 1$ and $W_n$ satisfies both a lower bound $c_1 n^{-1/d} \le W_n$ and an upper bound
$W_n \le C_0 (c_d / \sqrt{n})^\alpha$ for all sufficiently large $n \in \mathbb{N}$, where
$c_1, c_d > 0$ and $C_0, \alpha \in \mathbb{R}$. Then $\alpha \le 2 / d$. -/
theorem cramerWold_exponent_le_two_div_dim {d : ℕ} (hd : 0 < d) {W : ℕ → ℝ}
    {c₁ C₀ cd α : ℝ} (hc₁ : 0 < c₁) (hcd : 0 < cd)
    (hlower : ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ W n)
    (hupper : ∀ᶠ n : ℕ in atTop, W n ≤ C₀ * (cd / Real.sqrt n) ^ α) :
    α ≤ (2 : ℝ) / (d : ℝ) := by
  by_contra hgt; push Not at hgt
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set β : ℝ := (1 : ℝ) / (d : ℝ) - α / 2
  have hβ_neg : β < 0 := by
    dsimp only [β]
    have h1 : 2 < α * (d : ℝ) := (div_lt_iff₀ hd_pos).1 hgt
    have h2 : (1 : ℝ) / (d : ℝ) < α / 2 := by
      rw [div_lt_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    linarith
  have hbound : ∀ᶠ n : ℕ in atTop, c₁ ≤ (C₀ * cd ^ α) * (n : ℝ) ^ β := by
    filter_upwards [hlower, hupper, eventually_ge_atTop 1] with n hlo hup hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_le_iff.1 hn1)
    have hpow_rewrite : C₀ * (cd / Real.sqrt n) ^ α = (C₀ * cd ^ α) * (n : ℝ) ^ (-(α / 2)) := by
      have hdiv : cd / Real.sqrt n = cd * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
      rw [hdiv, Real.mul_rpow hcd.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
        show -(1 / 2 : ℝ) * α = -(α / 2) by ring]; ring
    have hcomb : c₁ * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤
        (C₀ * cd ^ α) * (n : ℝ) ^ (-(α / 2)) := hlo.trans (hup.trans_eq hpow_rewrite)
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hn_pos.le ((1 : ℝ) / (d : ℝ)))
    have hleft : c₁ * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = c₁ := by
      rw [mul_assoc, ← Real.rpow_add hn_pos,
        show -(1 : ℝ) / (d : ℝ) + (1 : ℝ) / (d : ℝ) = 0 by ring, Real.rpow_zero, mul_one]
    have hright : (C₀ * cd ^ α) * (n : ℝ) ^ (-(α / 2)) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) =
        (C₀ * cd ^ α) * (n : ℝ) ^ β := by
      rw [mul_assoc, ← Real.rpow_add hn_pos,
        show -(α / 2) + (1 : ℝ) / (d : ℝ) = β by dsimp [β]; ring]
    linarith
  have htend : Tendsto (fun n : ℕ ↦ (C₀ * cd ^ α) * (n : ℝ) ^ β) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ β) atTop (𝓝 0) := by
      rw [show β = -(-β) by ring]; exact tendsto_rpow_neg_atTop (neg_pos.2 hβ_neg)
    simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul (C₀ * cd ^ α)
  linarith [ge_of_tendsto htend hbound]

end CoveringAndChaining

end Papers.arxiv_2412_10276
