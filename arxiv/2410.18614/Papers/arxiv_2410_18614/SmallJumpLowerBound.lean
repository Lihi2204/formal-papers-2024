module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.HeatKernelBasics

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Papers.arxiv_2410_18614.SmallJumpConstOne

/-!
# Reference Small-Jump Upper Bound (Lemma 2.5) and Unit-Cube Lower Bound (Lemma 2.6)

Super-exponential upper bound and full two-sided estimate for $q_1(z)$ when $\kappa \equiv 1$
(**Lemma 2.5**) and the quantitative unit-cube lower bound
$\inf_{z \in Q_1(0)} q_1(z) \ge C_1 e^{-\hat{c} \kappa_1}$ for general kernels under
$1 \le \kappa_0$ (**Lemma 2.6**) for Haojie
Hou and Xicheng Zhang, *"Heat kernel estimates for nonlocal kinetic operators"*
(`arXiv:2410.18614`), proved in Lean with standard Lean axioms.

## Main declarations

* **Lemma 2.5**:
  `smallJumpDensity_const_one_upperBound`,
  `smallJumpDensity_const_one_bounds`
* **Lemma 2.6**:
  `smallJumpDensity_lowerBound_phaseCube_one`

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 2: **Lemma 2.5** and **Lemma 2.6**.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal FourierTransform Nat NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

open scoped Papers.arxiv_2410_18614

section SmallJumpBounds

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-! ### Lemma 2.5 Upper Bound (`\label{Goal1}` Upper Half) -/

/-- **Lemma 2.5 Upper Bound**: When $\kappa \equiv 1$, there exist constants
$C_1, \delta_1 > 0$ depending only on $d, \alpha$ such that
$q_1(z) \le C_1 \exp(-\delta_1 (\|z\| + 2) \log(\|z\| + 2))$ for all $z \in \mathbb{R}^{2d}$. -/
theorem smallJumpDensity_const_one_upperBound (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C₁ δ₁ : ℝ, 0 < C₁ ∧ 0 < δ₁ ∧ ∀ z : PhaseSpace d,
      smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1 z ≤
        C₁ * Real.exp (-δ₁ * (‖z‖ + 2) * Real.log (‖z‖ + 2)) := by
  have : NeZero d := ⟨by omega⟩
  let h1_ker := isStableLikeKernel_const_one hd
  set ν₀ : Measure Ed := smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ)) with hν₀_def
  have hsh := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2 h1_ker.measurable_κ
    (lt_of_lt_of_le h1_ker.κ₀_pos h1_ker.κ₀_le_κ₁).le h1_ker.upper
  obtain ⟨C_sh, hC_sh_nn, hshell⟩ := hsh.2.2
  have hL0 : IsLevyMeasure ν₀ := by rw [hν₀_def]; exact hsh.1
  have hsupp0 : ν₀ (closedBall (0 : Ed) 1)ᶜ = 0 := by rw [hν₀_def]; exact hsh.2.1
  have := sigmaFinite_of_isLevyMeasure hL0
  let P := smallJumpPrmLaw ν₀
  set I₂ : ℝ := ∫ x : Ed, ‖x‖ ^ 2 ∂ν₀ with hI₂_def
  have hI₂_nn : 0 ≤ I₂ := by rw [hI₂_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  -- Uniform L^∞ bound on q_{1/2} = smallJumpDensity α 1 (1/2)
  set M_half : ℝ := 1 + ((2 * Real.pi) ^ (2 * d))⁻¹ *
      ∫ w : PhaseSpace d, ‖Complex.exp (-kineticFourierExponent ν₀ (1 / 2) w)‖ with hM_half_def
  have hM_half_pos : 0 < M_half := by
    rw [hM_half_def]
    have h1 : 0 ≤ ((2 * Real.pi) ^ (2 * d))⁻¹ *
        ∫ w : PhaseSpace d, ‖Complex.exp (-kineticFourierExponent ν₀ (1 / 2) w)‖ :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
    linarith
  have hq_half_nn : ∀ y : PhaseSpace d, 0 ≤ smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) y :=
    (hasDensity_smallJumpLevyPath hd hα0 hα2 h1_ker hhalf_pos).2.1
  have hq_half_le : ∀ y : PhaseSpace d,
      smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) y ≤ M_half := fun y ↦ by
    have hint_cexp : Integrable
        (fun w : PhaseSpace d ↦ Complex.exp (-kineticFourierExponent ν₀ (1 / 2) w)) volume := by
      rw [hν₀_def]
      exact integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 h1_ker zero_lt_one le_rfl
        hsh.1 Measure.restrict_le_self hhalf_pos
    have hint_osc : Integrable (fun w : PhaseSpace d ↦
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
          Complex.exp (-kineticFourierExponent ν₀ (1 / 2) w)) volume := by
      refine hint_cexp.norm.mono'
        (((Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const)))).mul
          (Complex.continuous_exp.comp (continuous_kineticFourierExponent hL0 (1 / 2)).neg))
          |>.measurable.aestronglyMeasurable)
        (ae_of_all _ fun w ↦ ?_)
      change ‖Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
          Complex.exp (-kineticFourierExponent ν₀ (1 / 2) w)‖ ≤ _
      rw [norm_mul, show -Complex.I * (⟪w, y⟫ : ℂ) =
        ((-⟪w, y⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [smallJumpDensity_def, ← hν₀_def, kineticHeatKernel_eq_fourier_integral, hM_half_def]
    have hre_le : (∫ w : PhaseSpace d,
          Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν₀ (1 / 2) w)).re ≤
        ∫ w : PhaseSpace d, ‖Complex.exp (-kineticFourierExponent ν₀ (1 / 2) w)‖ := by
      calc (∫ w : PhaseSpace d,
              Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
                Complex.exp (-kineticFourierExponent ν₀ (1 / 2) w)).re
          ≤ ‖∫ w : PhaseSpace d,
              Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
                Complex.exp (-kineticFourierExponent ν₀ (1 / 2) w)‖ := Complex.re_le_norm _
        _ ≤ ∫ w : PhaseSpace d, ‖Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν₀ (1 / 2) w)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ w : PhaseSpace d, ‖Complex.exp (-kineticFourierExponent ν₀ (1 / 2) w)‖ := by
            refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
            dsimp only
            rw [norm_mul, show -Complex.I * (⟪w, y⟫ : ℂ) =
              ((-⟪w, y⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
    have hmul_le := mul_le_mul_of_nonneg_left hre_le
      (by positivity : 0 ≤ ((2 * Real.pi) ^ (2 * d))⁻¹)
    linarith
  -- Step 1: Exponential MGF of ‖L_s^{(0)}‖ for any σ > 0 and s ∈ [0, 1]
  have hexp_norm_L : ∀ {σ s : ℝ}, 0 < σ → 0 ≤ s → s ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖)) ∂P ≤
        ENNReal.ofReal (2 * (d : ℝ) *
          Real.exp ((d : ℝ) * σ ^ 2 * Real.exp (Real.sqrt d * σ) * I₂)) := by
    intro σ s hσ hs0 hs1
    let ρ : ℝ := Real.sqrt d * σ
    have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; positivity
    have hshell' : ∀ k : ℕ, ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν₀ ≤
        (h1_ker.κ₁ * C_sh) * ((2 : ℝ)⁻¹ ^ k) ^ (2 - α) := by
      rw [hν₀_def]; exact hshell
    have hcoord_mgf : ∀ i : Fin d,
        Integrable (fun ω ↦ Real.exp ⟪ρ • EuclideanSpace.single i 1,
          smallJumpLevyPath ν₀ s ω⟫) P ∧
        Integrable (fun ω ↦ Real.exp ⟪-(ρ • EuclideanSpace.single i 1),
          smallJumpLevyPath ν₀ s ω⟫) P ∧
        (∫ ω, (Real.exp ⟪ρ • EuclideanSpace.single i 1, smallJumpLevyPath ν₀ s ω⟫ +
            Real.exp ⟪-(ρ • EuclideanSpace.single i 1), smallJumpLevyPath ν₀ s ω⟫) ∂P ≤
          2 * Real.exp ((d : ℝ) * σ ^ 2 * Real.exp (Real.sqrt d * σ) * I₂)) := fun i ↦ by
      let ei : Ed := EuclideanSpace.single i 1
      have hei : ‖ei‖ = 1 := by simp [ei]
      have hwp : ‖ρ • ei‖ = ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ_nn, hei, mul_one]
      have hwm : ‖-(ρ • ei)‖ = ρ := by rw [norm_neg, hwp]
      obtain ⟨hp_int, hp_le⟩ := integral_exp_inner_smallJumpLevyPath_le hL0 hsupp0
        (mul_nonneg (lt_of_lt_of_le h1_ker.κ₀_pos h1_ker.κ₀_le_κ₁).le hC_sh_nn)
        (sub_pos.2 hα2) hshell' hs0 (ρ • ei)
      obtain ⟨hm_int, hm_le⟩ := integral_exp_inner_smallJumpLevyPath_le hL0 hsupp0
        (mul_nonneg (lt_of_lt_of_le h1_ker.κ₀_pos h1_ker.κ₀_le_κ₁).le hC_sh_nn)
        (sub_pos.2 hα2) hshell' hs0 (-(ρ • ei))
      have harg_le : ∀ w : Ed, ‖w‖ = ρ →
          s * ‖w‖ ^ 2 * Real.exp ‖w‖ * ∫ x, ‖x‖ ^ 2 ∂ν₀ ≤
            (d : ℝ) * σ ^ 2 * Real.exp (Real.sqrt d * σ) * I₂ := fun w hw ↦ by
        rw [hw, ← hI₂_def]
        have hρ_sq : ρ ^ 2 = (d : ℝ) * σ ^ 2 := by
          dsimp [ρ]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        rw [hρ_sq]
        have h1 : s * ((d : ℝ) * σ ^ 2) * Real.exp ρ ≤
            1 * ((d : ℝ) * σ ^ 2) * Real.exp ρ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hs1 (by positivity)) (Real.exp_pos _).le
        simpa [one_mul, ρ] using mul_le_mul_of_nonneg_right h1 hI₂_nn
      refine ⟨hp_int, hm_int, ?_⟩
      rw [integral_add hp_int hm_int]
      linarith [hp_le.trans (Real.exp_le_exp.2 (harg_le _ hwp)),
        hm_le.trans (Real.exp_le_exp.2 (harg_le _ hwm))]
    -- Pointwise: exp(σ ‖v‖) ≤ ∑ i, (exp ⟪ρ e_i, v⟫ + exp ⟪-ρ e_i, v⟫)
    have hpt_dom : ∀ v : Ed, Real.exp (σ * ‖v‖) ≤
        ∑ i : Fin d, (Real.exp ⟪ρ • EuclideanSpace.single i 1, v⟫ +
          Real.exp ⟪-(ρ • EuclideanSpace.single i 1), v⟫) := fun v ↦ by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : Fin d ↦ |v i|)
      have hnorm_le : ‖v‖ ≤ Real.sqrt d * |v i₀| := by
        have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt d * |v i₀|) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          calc ∑ i : Fin d, ‖v i‖ ^ 2
              = ∑ i : Fin d, |v i| ^ 2 := by simp [Real.norm_eq_abs]
            _ ≤ ∑ _i : Fin d, |v i₀| ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                have hle : |v i| ≤ |v i₀| := by
                  rw [← hi₀]
                  exact Finset.le_sup' (f := fun j : Fin d ↦ |v j|) (Finset.mem_univ i)
                exact pow_le_pow_left₀ (abs_nonneg _) hle 2
            _ = (d : ℝ) * |v i₀| ^ 2 := by simp
        exact le_of_pow_le_pow_left₀ two_ne_zero
          (mul_nonneg (Real.sqrt_nonneg d) (abs_nonneg (v i₀))) hsq
      have hexp1 : Real.exp (σ * ‖v‖) ≤ Real.exp (ρ * |v i₀|) := by
        refine Real.exp_le_exp.2 ?_
        calc σ * ‖v‖ ≤ σ * (Real.sqrt d * |v i₀|) := mul_le_mul_of_nonneg_left hnorm_le hσ.le
          _ = ρ * |v i₀| := by dsimp [ρ]; ring
      have hexp2 : Real.exp (ρ * |v i₀|) ≤
          Real.exp ⟪ρ • EuclideanSpace.single i₀ 1, v⟫ +
            Real.exp ⟪-(ρ • EuclideanSpace.single i₀ 1), v⟫ := by
        have hin1 : ⟪ρ • EuclideanSpace.single i₀ 1, v⟫ = ρ * v i₀ := by
          simp [real_inner_smul_left, EuclideanSpace.inner_single_left]
        have hin2 : ⟪-(ρ • EuclideanSpace.single i₀ 1), v⟫ = -(ρ * v i₀) := by
          simp [hin1]
        rw [hin1, hin2]
        rcases le_or_gt 0 (v i₀) with hv0 | hv0
        · rw [abs_of_nonneg hv0]; linarith [Real.exp_pos (-(ρ * v i₀))]
        · rw [abs_of_neg hv0, mul_neg]; linarith [Real.exp_pos (ρ * v i₀)]
      exact (hexp1.trans hexp2).trans
        (Finset.single_le_sum
          (f := fun i : Fin d ↦ Real.exp ⟪ρ • EuclideanSpace.single i 1, v⟫ +
            Real.exp ⟪-(ρ • EuclideanSpace.single i 1), v⟫)
          (fun i _ ↦ by positivity) (Finset.mem_univ i₀))
    have hsum_int : Integrable (fun ω ↦ ∑ i : Fin d,
        (Real.exp ⟪ρ • EuclideanSpace.single i 1, smallJumpLevyPath ν₀ s ω⟫ +
          Real.exp ⟪-(ρ • EuclideanSpace.single i 1), smallJumpLevyPath ν₀ s ω⟫)) P :=
      integrable_finsetSum _ fun i _ ↦ (hcoord_mgf i).1.add (hcoord_mgf i).2.1
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖)) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (∑ i : Fin d,
            (Real.exp ⟪ρ • EuclideanSpace.single i 1, smallJumpLevyPath ν₀ s ω⟫ +
              Real.exp ⟪-(ρ • EuclideanSpace.single i 1), smallJumpLevyPath ν₀ s ω⟫)) ∂P :=
          lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpt_dom _)
      _ = ENNReal.ofReal (∫ ω, (∑ i : Fin d,
            (Real.exp ⟪ρ • EuclideanSpace.single i 1, smallJumpLevyPath ν₀ s ω⟫ +
              Real.exp ⟪-(ρ • EuclideanSpace.single i 1), smallJumpLevyPath ν₀ s ω⟫)) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hsum_int
            (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)).symm
      _ ≤ ENNReal.ofReal (2 * (d : ℝ) *
            Real.exp ((d : ℝ) * σ ^ 2 * Real.exp (Real.sqrt d * σ) * I₂)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_finsetSum Finset.univ
            (f := fun (i : Fin d) ω ↦
              Real.exp ⟪ρ • EuclideanSpace.single i 1, smallJumpLevyPath ν₀ s ω⟫ +
                Real.exp ⟪-(ρ • EuclideanSpace.single i 1), smallJumpLevyPath ν₀ s ω⟫)
            (fun i _ ↦ (hcoord_mgf i).1.add (hcoord_mgf i).2.1)]
          calc ∑ i : Fin d, ∫ ω,
                (Real.exp ⟪ρ • EuclideanSpace.single i 1, smallJumpLevyPath ν₀ s ω⟫ +
                  Real.exp ⟪-(ρ • EuclideanSpace.single i 1), smallJumpLevyPath ν₀ s ω⟫) ∂P
              ≤ ∑ _i : Fin d,
                  2 * Real.exp ((d : ℝ) * σ ^ 2 * Real.exp (Real.sqrt d * σ) * I₂) :=
                Finset.sum_le_sum fun i _ ↦ (hcoord_mgf i).2.2
            _ = 2 * (d : ℝ) *
                  Real.exp ((d : ℝ) * σ ^ 2 * Real.exp (Real.sqrt d * σ) * I₂) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
  -- Step 2: Exponential tail bound for Z_{1/2}^{(0)} at any σ > 0 and r ≥ 0
  have htail_σ : ∀ {σ r : ℝ}, 0 < σ → 0 ≤ r →
      (P {ω | r ≤ ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖}).toReal ≤
        4 * (d : ℝ) *
          Real.exp ((d : ℝ) * σ ^ 2 * Real.exp (Real.sqrt d * σ) * I₂ - σ * (r / 2)) := by
    intro σ r hσ hr
    let μ_half : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (1 / 2))
    have hm_real : Measurable fun p : ℝ × Measure (ℝ × Ed) ↦ smallJumpLevyPath ν₀ p.1 p.2 := by
      have heq : (fun p : ℝ × Measure (ℝ × Ed) ↦ smallJumpLevyPath ν₀ p.1 p.2) =
          fun p ↦ if 0 ≤ p.1 then
            (fun q : ℝ≥0 × Measure (ℝ × Ed) ↦ smallJumpLevyPath ν₀ (q.1 : ℝ) q.2)
              (Real.toNNReal p.1, p.2)
          else 0 := by
        ext ⟨s, ω⟩
        by_cases hs : 0 ≤ s
        · simp [hs, Real.coe_toNNReal s hs]
        · simp [hs, smallJumpLevyPath_of_neg ν₀ (not_le.1 hs) ω]
      rw [heq]
      exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
        ((measurable_uncurry_smallJumpLevyPath ν₀).comp
          ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
        measurable_const
    -- Jensen on Ioc 0 (1/2): exp(2 σ ∫_0^{1/2} ‖L_s‖ ds) ≤ 2 ∫_{Ioc 0 (1/2)} exp(σ ‖L_s‖) ds
    have hjensen_pt : ∀ ω,
        ENNReal.ofReal (Real.exp (2 * σ * ‖∫ s in (0 : ℝ)..(1 / 2), smallJumpLevyPath ν₀ s ω‖)) ≤
          ENNReal.ofReal 2 *
            ∫⁻ s, ENNReal.ofReal (Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖)) ∂μ_half := fun ω ↦ by
      have hcad := isCadlag_smallJumpLevyPath ν₀ ω
      have hint_L : IntervalIntegrable (fun s ↦ smallJumpLevyPath ν₀ s ω) volume 0 (1 / 2) := by
        refine (intervalIntegrable_of_isCadlag hcad hhalf_pos.le).congr ?_
        intro s hs
        rw [Set.uIoc_of_le hhalf_pos.le] at hs
        simp [Real.coe_toNNReal s hs.1.le]
      have hint_nL : IntegrableOn (fun s ↦ ‖smallJumpLevyPath ν₀ s ω‖)
          (Ioc (0 : ℝ) (1 / 2)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hhalf_pos.le).1 hint_L.norm
      have hint_expL : IntegrableOn (fun s ↦ Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖))
          (Ioc (0 : ℝ) (1 / 2)) volume := by
        let e0 : Ed := EuclideanSpace.single (0 : Fin d) 1
        have hφ : Continuous (fun v : Ed ↦ Real.exp (σ * ‖v‖) • e0) := by fun_prop
        have hy_cad : IsCadlag
            (fun t : ℝ≥0 ↦ Real.exp (σ * ‖smallJumpLevyPath ν₀ (t : ℝ) ω‖) • e0) :=
          ⟨fun t ↦ (hφ.continuousAt.tendsto).comp (hcad.1 t),
           fun t ↦ let ⟨l, hl⟩ := hcad.2 t; ⟨_, (hφ.continuousAt.tendsto).comp hl⟩⟩
        have hy_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le hhalf_pos.le).1
          (intervalIntegrable_of_isCadlag hy_cad hhalf_pos.le)
        let L0 : Ed →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin d)
        have hy_proj : IntegrableOn
            (fun s ↦ L0 (Real.exp (σ * ‖smallJumpLevyPath ν₀ (Real.toNNReal s : ℝ) ω‖) • e0))
            (Ioc (0 : ℝ) (1 / 2)) volume := L0.integrable_comp hy_int
        refine hy_proj.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
        simp [L0, e0, Real.coe_toNNReal s hs.1.le]
      let a_ω : ℝ := ∫ s in Ioc (0 : ℝ) (1 / 2), ‖smallJumpLevyPath ν₀ s ω‖
      have hnorm_le_a : ‖∫ s in (0 : ℝ)..(1 / 2), smallJumpLevyPath ν₀ s ω‖ ≤ a_ω := by
        dsimp only [a_ω]
        rw [← intervalIntegral.integral_of_le hhalf_pos.le]
        exact intervalIntegral.norm_integral_le_integral_norm hhalf_pos.le
      have h1_int : IntegrableOn (fun _ : ℝ ↦ 1 - 2 * σ * a_ω) (Ioc (0 : ℝ) (1 / 2)) volume :=
        integrableOn_const (by simp [Real.volume_Ioc])
      have hlin_le : ∫ s in Ioc (0 : ℝ) (1 / 2),
            ((1 - 2 * σ * a_ω) + σ * ‖smallJumpLevyPath ν₀ s ω‖) ≤
          ∫ s in Ioc (0 : ℝ) (1 / 2),
            Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖) * Real.exp (-(2 * σ * a_ω)) := by
        refine setIntegral_mono_on (h1_int.add (hint_nL.const_mul σ))
          (hint_expL.mul_const _) measurableSet_Ioc fun s _ ↦ ?_
        have h1 := Real.add_one_le_exp (σ * ‖smallJumpLevyPath ν₀ s ω‖ + -(2 * σ * a_ω))
        rw [Real.exp_add] at h1
        linarith
      rw [integral_add h1_int (hint_nL.const_mul σ), setIntegral_const, smul_eq_mul,
        integral_const_mul, integral_mul_const] at hlin_le
      have hvol_half : volume.real (Ioc (0 : ℝ) (1 / 2)) = 1 / 2 := by
        simp [measureReal_def, Real.volume_Ioc]
      rw [hvol_half] at hlin_le
      change 1 / 2 * (1 - 2 * σ * a_ω) + σ * a_ω ≤
        (∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖)) *
          Real.exp (-(2 * σ * a_ω)) at hlin_le
      have hhalf_le : (1 / 2 : ℝ) ≤
          (∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖)) *
            Real.exp (-(2 * σ * a_ω)) := by linarith
      have hexp_a : Real.exp (2 * σ * a_ω) ≤
          2 * ∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖) := by
        have hm := mul_le_mul_of_nonneg_left hhalf_le
          (mul_nonneg zero_le_two (Real.exp_pos (2 * σ * a_ω)).le)
        have hcancel : 2 * Real.exp (2 * σ * a_ω) * (1 / 2) = Real.exp (2 * σ * a_ω) := by ring
        have hcancel2 : 2 * Real.exp (2 * σ * a_ω) *
            ((∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖)) *
              Real.exp (-(2 * σ * a_ω))) =
            2 * ∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖) := by
          calc 2 * Real.exp (2 * σ * a_ω) *
                ((∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖)) *
                  Real.exp (-(2 * σ * a_ω)))
              = 2 * (∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖)) *
                  (Real.exp (2 * σ * a_ω) * Real.exp (-(2 * σ * a_ω))) := by ring
            _ = 2 * ∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖) := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        linarith
      calc ENNReal.ofReal
            (Real.exp (2 * σ * ‖∫ s in (0 : ℝ)..(1 / 2), smallJumpLevyPath ν₀ s ω‖))
          ≤ ENNReal.ofReal (Real.exp (2 * σ * a_ω)) :=
            ENNReal.ofReal_le_ofReal
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnorm_le_a (by positivity)))
        _ ≤ ENNReal.ofReal
              (2 * ∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖)) :=
            ENNReal.ofReal_le_ofReal hexp_a
        _ = ENNReal.ofReal 2 *
              ∫⁻ s, ENNReal.ofReal (Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖)) ∂μ_half := by
            rw [ENNReal.ofReal_mul zero_le_two,
              ofReal_integral_eq_lintegral_ofReal hint_expL
                (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    let B_σ : ℝ := 2 * (d : ℝ) * Real.exp ((d : ℝ) * σ ^ 2 * Real.exp (Real.sqrt d * σ) * I₂)
    have hB_σ_nn : 0 ≤ B_σ := by dsimp [B_σ]; positivity
    -- Tonelli on the position exponential moment
    have hpos_mgf : ∫⁻ ω, ENNReal.ofReal
          (Real.exp (2 * σ * ‖∫ s in (0 : ℝ)..(1 / 2), smallJumpLevyPath ν₀ s ω‖)) ∂P ≤
        ENNReal.ofReal B_σ := by
      have hm_prod : Measurable (Function.uncurry fun (s : ℝ) ω ↦
          ENNReal.ofReal (Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖))) :=
        ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (continuous_norm.measurable.comp hm_real)))
      calc ∫⁻ ω, ENNReal.ofReal
              (Real.exp (2 * σ * ‖∫ s in (0 : ℝ)..(1 / 2), smallJumpLevyPath ν₀ s ω‖)) ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal 2 *
              (∫⁻ s, ENNReal.ofReal (Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖)) ∂μ_half) ∂P :=
            lintegral_mono hjensen_pt
        _ = ENNReal.ofReal 2 *
              ∫⁻ ω, ∫⁻ s, ENNReal.ofReal
                (Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖)) ∂μ_half ∂P :=
            lintegral_const_mul _ hm_prod.lintegral_prod_left'
        _ = ENNReal.ofReal 2 *
              ∫⁻ s, ∫⁻ ω, ENNReal.ofReal
                (Real.exp (σ * ‖smallJumpLevyPath ν₀ s ω‖)) ∂P ∂μ_half := by
            rw [← lintegral_lintegral_swap hm_prod.aemeasurable]
        _ ≤ ENNReal.ofReal 2 * ∫⁻ _s, ENNReal.ofReal B_σ ∂μ_half := by
            refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
            dsimp [μ_half]
            rw [ae_restrict_iff' measurableSet_Ioc]
            exact ae_of_all _ fun s hs ↦ hexp_norm_L hσ hs.1.le (hs.2.trans (by norm_num))
        _ = ENNReal.ofReal B_σ := by
            rw [lintegral_const]
            have hμ_val : μ_half univ = ENNReal.ofReal (1 / 2) := by
              simp [μ_half, Real.volume_Ioc]
            rw [hμ_val, mul_comm (ENNReal.ofReal B_σ), ← mul_assoc,
              ← ENNReal.ofReal_mul zero_le_two, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
              ENNReal.ofReal_one, one_mul]
    -- Markov bounds on position and velocity events
    let E_pos : Set (Measure (ℝ × Ed)) :=
      {ω | r / 2 ≤ ‖∫ s in (0 : ℝ)..(1 / 2), smallJumpLevyPath ν₀ s ω‖}
    let E_vel : Set (Measure (ℝ × Ed)) :=
      {ω | r / 2 ≤ ‖smallJumpLevyPath ν₀ (1 / 2 : ℝ) ω‖}
    have hsub_ev : {ω | r ≤ ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖} ⊆
        E_pos ∪ E_vel := by
      intro ω hω
      have hsum : ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖ ≤
          ‖∫ s in (0 : ℝ)..(1 / 2), smallJumpLevyPath ν₀ s ω‖ +
            ‖smallJumpLevyPath ν₀ (1 / 2 : ℝ) ω‖ :=
        norm_le_norm_phasePos_add_norm_phaseVel _
      change r ≤ _ at hω
      by_contra hnot
      rw [mem_union, not_or] at hnot
      have h1 : ¬(r / 2 ≤ ‖∫ s in (0 : ℝ)..(1 / 2), smallJumpLevyPath ν₀ s ω‖) := hnot.1
      have h2 : ¬(r / 2 ≤ ‖smallJumpLevyPath ν₀ (1 / 2 : ℝ) ω‖) := hnot.2
      linarith only [hsum, hω, h1, h2]
    have hm_kin := measurable_kineticPath_smallJumpLevyPath ν₀ hhalf_pos.le
    have hm_pos_norm : Measurable fun ω ↦
        ‖∫ s in (0 : ℝ)..(1 / 2), smallJumpLevyPath ν₀ s ω‖ :=
      continuous_norm.measurable.comp (measurable_phasePos.comp hm_kin)
    have hm_vel_norm : Measurable fun ω ↦ ‖smallJumpLevyPath ν₀ (1 / 2 : ℝ) ω‖ :=
      continuous_norm.measurable.comp (measurable_smallJumpLevyPath ν₀ (1 / 2))
    have hmarkov_pos : P E_pos ≤ ENNReal.ofReal (B_σ * Real.exp (-(σ * (r / 2)))) := by
      have hsub_m : E_pos ⊆
          {ω | ENNReal.ofReal (Real.exp (σ * (r / 2))) ≤
            ENNReal.ofReal
              (Real.exp (2 * σ * ‖∫ s in (0 : ℝ)..(1 / 2), smallJumpLevyPath ν₀ s ω‖))} :=
        fun ω (hω : r / 2 ≤ _) ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
          calc σ * (r / 2) ≤ σ * ‖∫ s in (0 : ℝ)..(1 / 2), smallJumpLevyPath ν₀ s ω‖ :=
                mul_le_mul_of_nonneg_left hω hσ.le
            _ ≤ 2 * σ * ‖∫ s in (0 : ℝ)..(1 / 2), smallJumpLevyPath ν₀ s ω‖ := by
                have := mul_nonneg hσ.le (norm_nonneg (∫ s in (0 : ℝ)..(1 / 2),
                  smallJumpLevyPath ν₀ s ω))
                linarith only [this]))
      have hm_f : AEMeasurable (fun ω ↦ ENNReal.ofReal
          (Real.exp (2 * σ * ‖∫ s in (0 : ℝ)..(1 / 2), smallJumpLevyPath ν₀ s ω‖))) P :=
        (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul hm_pos_norm))).aemeasurable
      have hmk := (mul_meas_ge_le_lintegral₀ hm_f
        (ENNReal.ofReal (Real.exp (σ * (r / 2))))).trans hpos_mgf
      have hc_pos : ENNReal.ofReal (Real.exp (σ * (r / 2))) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      calc P E_pos
          ≤ P {ω | ENNReal.ofReal (Real.exp (σ * (r / 2))) ≤
              ENNReal.ofReal
                (Real.exp (2 * σ * ‖∫ s in (0 : ℝ)..(1 / 2), smallJumpLevyPath ν₀ s ω‖))} :=
            measure_mono hsub_m
        _ ≤ ENNReal.ofReal B_σ / ENNReal.ofReal (Real.exp (σ * (r / 2))) :=
            ENNReal.le_div_iff_mul_le (Or.inl hc_pos) (Or.inl ENNReal.ofReal_ne_top) |>.2
              (by rwa [mul_comm])
        _ = ENNReal.ofReal (B_σ * Real.exp (-(σ * (r / 2)))) := by
            rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_neg, div_eq_mul_inv]
    have hmarkov_vel : P E_vel ≤ ENNReal.ofReal (B_σ * Real.exp (-(σ * (r / 2)))) := by
      have hsub_m : E_vel ⊆
          {ω | ENNReal.ofReal (Real.exp (σ * (r / 2))) ≤
            ENNReal.ofReal (Real.exp (σ * ‖smallJumpLevyPath ν₀ (1 / 2 : ℝ) ω‖))} :=
        fun ω (hω : r / 2 ≤ _) ↦ ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hσ.le))
      have hm_f : AEMeasurable (fun ω ↦ ENNReal.ofReal
          (Real.exp (σ * ‖smallJumpLevyPath ν₀ (1 / 2 : ℝ) ω‖))) P :=
        (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul hm_vel_norm))).aemeasurable
      have hmk := (mul_meas_ge_le_lintegral₀ hm_f
        (ENNReal.ofReal (Real.exp (σ * (r / 2))))).trans
        (hexp_norm_L hσ hhalf_pos.le (by norm_num))
      have hc_pos : ENNReal.ofReal (Real.exp (σ * (r / 2))) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      calc P E_vel
          ≤ P {ω | ENNReal.ofReal (Real.exp (σ * (r / 2))) ≤
              ENNReal.ofReal (Real.exp (σ * ‖smallJumpLevyPath ν₀ (1 / 2 : ℝ) ω‖))} :=
            measure_mono hsub_m
        _ ≤ ENNReal.ofReal B_σ / ENNReal.ofReal (Real.exp (σ * (r / 2))) :=
            ENNReal.le_div_iff_mul_le (Or.inl hc_pos) (Or.inl ENNReal.ofReal_ne_top) |>.2
              (by rwa [mul_comm])
        _ = ENNReal.ofReal (B_σ * Real.exp (-(σ * (r / 2)))) := by
            rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_neg, div_eq_mul_inv]
    have hunion_enn : P {ω | r ≤ ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖} ≤
        ENNReal.ofReal (2 * (B_σ * Real.exp (-(σ * (r / 2))))) := by
      calc P {ω | r ≤ ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖}
          ≤ P E_pos + P E_vel := (measure_mono hsub_ev).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (B_σ * Real.exp (-(σ * (r / 2)))) +
              ENNReal.ofReal (B_σ * Real.exp (-(σ * (r / 2)))) :=
            add_le_add hmarkov_pos hmarkov_vel
        _ = ENNReal.ofReal (2 * (B_σ * Real.exp (-(σ * (r / 2))))) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
    have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hunion_enn).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
    refine hreal.trans_eq ?_
    dsimp [B_σ]
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  -- Step 3: Optimize σ = (1/m_d) log(r + 2) for r ≥ 2 (and trivial bound 1 for r < 2)
  let m_d : ℝ := 2 * (d : ℝ) + 4
  have hm_d_pos : 0 < m_d := by dsimp [m_d]; positivity
  set K_bad : ℝ := 64 * (d : ℝ) * I₂ / m_d ^ 2 with hK_bad_def
  have hK_bad_nn : 0 ≤ K_bad := by rw [hK_bad_def]; positivity
  set U_cut : ℝ := max 4 ((8 * m_d * K_bad + 1) ^ 4) with hU_cut_def
  have hU_cut_pos : 0 < U_cut := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let δ_tail : ℝ := 1 / (8 * m_d)
  have hδ_tail_pos : 0 < δ_tail := by dsimp [δ_tail]; positivity
  set C_tail : ℝ := max (Real.exp (δ_tail * 4 * Real.log 4))
      (4 * (d : ℝ) * Real.exp (K_bad * U_cut ^ (3 / 4 : ℝ))) with hC_tail_def
  have hC_tail_pos : 0 < C_tail := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have htail_r : ∀ r : ℝ, 0 ≤ r →
      (P {ω | r ≤ ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖}).toReal ≤
        C_tail * Real.exp (-δ_tail * (r + 2) * Real.log (r + 2)) := by
    intro r hr
    rcases lt_or_ge r 2 with hr2 | hr2
    · -- Small r < 2: probability ≤ 1
      have hp1 : (P {ω | r ≤ ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖}).toReal
          ≤ 1 := by
        have hle1 : P {ω | r ≤ ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖} ≤ 1 :=
          prob_le_one
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1
      have hulog : (r + 2) * Real.log (r + 2) ≤ 4 * Real.log 4 :=
        mul_le_mul (by linarith)
          (Real.log_le_log (by linarith) (by linarith))
          (Real.log_nonneg (by linarith)) (by norm_num)
      calc (P {ω | r ≤ ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖}).toReal
          ≤ 1 := hp1
        _ = Real.exp (δ_tail * 4 * Real.log 4) *
              Real.exp (-(δ_tail * 4 * Real.log 4)) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ C_tail * Real.exp (-δ_tail * (r + 2) * Real.log (r + 2)) := by
            rw [hC_tail_def]
            refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_)
              (Real.exp_pos _).le (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).le
            nlinarith only [hδ_tail_pos, hulog]
    · -- Large r ≥ 2: u := r + 2 ≥ 4
      let u : ℝ := r + 2
      have hu_ge4 : 4 ≤ u := by dsimp [u]; linarith
      have hu_pos : 0 < u := by linarith
      have hlog4_gt1 : 1 < Real.log 4 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        linarith [Real.exp_one_lt_d9]
      have hlog_u_gt1 : 1 < Real.log u :=
        lt_of_lt_of_le hlog4_gt1 (Real.log_le_log (by norm_num) hu_ge4)
      let σ : ℝ := Real.log u / m_d
      have hσ_pos : 0 < σ := div_pos (by linarith) hm_d_pos
      have hsqrt_d_le : Real.sqrt d ≤ m_d / 2 := by
        have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
        have h1 : Real.sqrt d ≤ (d : ℝ) := (Real.sqrt_le_iff).2 ⟨Nat.cast_nonneg d, hd_sq⟩
        dsimp [m_d]; linarith
      have hexp_sqrt : Real.exp (Real.sqrt d * σ) ≤ u ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos hu_pos]
        refine Real.exp_le_exp.2 ?_
        have h1 : Real.sqrt d / m_d ≤ 1 / 2 := by
          rw [div_le_iff₀ hm_d_pos]; linarith
        calc Real.sqrt d * (Real.log u / m_d)
            = (Real.sqrt d / m_d) * Real.log u := by ring
          _ ≤ (1 / 2) * Real.log u := mul_le_mul_of_nonneg_right h1 (by linarith)
          _ = Real.log u * (1 / 2) := mul_comm _ _
      have hlog_le_u18 : Real.log u ≤ 8 * u ^ (1 / 8 : ℝ) := by
        have hy_pos : 0 < u ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hu_pos _
        have h1 := Real.log_le_sub_one_of_pos hy_pos
        rw [Real.log_rpow hu_pos] at h1
        linarith
      have hσ_sq_le : σ ^ 2 ≤ (64 / m_d ^ 2) * u ^ (1 / 4 : ℝ) := by
        dsimp [σ]
        rw [div_pow]
        have hsq : (Real.log u) ^ 2 ≤ 64 * u ^ (1 / 4 : ℝ) := by
          calc (Real.log u) ^ 2
              ≤ (8 * u ^ (1 / 8 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by linarith) hlog_le_u18 2
            _ = 64 * (u ^ (1 / 8 : ℝ)) ^ (2 : ℕ) := by ring
            _ = 64 * u ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu_pos.le]
                norm_num
        calc (Real.log u) ^ 2 / m_d ^ 2
            ≤ (64 * u ^ (1 / 4 : ℝ)) / m_d ^ 2 :=
              div_le_div_of_nonneg_right hsq (sq_nonneg _)
          _ = (64 / m_d ^ 2) * u ^ (1 / 4 : ℝ) := by ring
      have hbad_le : (d : ℝ) * σ ^ 2 * Real.exp (Real.sqrt d * σ) * I₂ ≤
          K_bad * u ^ (3 / 4 : ℝ) := by
        calc (d : ℝ) * σ ^ 2 * Real.exp (Real.sqrt d * σ) * I₂
            ≤ (d : ℝ) * ((64 / m_d ^ 2) * u ^ (1 / 4 : ℝ)) * u ^ (1 / 2 : ℝ) * I₂ := by
              refine mul_le_mul_of_nonneg_right ?_ hI₂_nn
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left hσ_sq_le (Nat.cast_nonneg d))
                hexp_sqrt (Real.exp_pos _).le (by positivity)
          _ = (64 * (d : ℝ) * I₂ / m_d ^ 2) * (u ^ (1 / 4 : ℝ) * u ^ (1 / 2 : ℝ)) := by ring
          _ = K_bad * u ^ (3 / 4 : ℝ) := by
              rw [hK_bad_def, ← Real.rpow_add hu_pos]
              norm_num
      have hgood_ge : 2 * δ_tail * u * Real.log u ≤ σ * (r / 2) := by
        have hr_half : u / 4 ≤ r / 2 := by dsimp [u]; linarith
        dsimp [δ_tail, σ]
        calc 2 * (1 / (8 * m_d)) * u * Real.log u
            = (Real.log u / m_d) * (u / 4) := by field_simp [hm_d_pos.ne']; ring
          _ ≤ (Real.log u / m_d) * (r / 2) :=
              mul_le_mul_of_nonneg_left hr_half hσ_pos.le
      have hexp_diff : K_bad * u ^ (3 / 4 : ℝ) - 2 * δ_tail * u * Real.log u ≤
          K_bad * U_cut ^ (3 / 4 : ℝ) - δ_tail * u * Real.log u := by
        rcases le_or_gt U_cut u with hge | hlt
        · have hu14_ge : 8 * m_d * K_bad + 1 ≤ u ^ (1 / 4 : ℝ) := by
            have h1 : (8 * m_d * K_bad + 1) ^ (4 : ℕ) ≤ u :=
              le_trans (le_max_right _ _) (by rwa [← hU_cut_def])
            calc 8 * m_d * K_bad + 1
                = ((8 * m_d * K_bad + 1) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
                  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
                  norm_num
              _ ≤ u ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          have hsub1 : K_bad * u ^ (3 / 4 : ℝ) ≤ δ_tail * u * Real.log u := by
            have hu_eq : u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = u := by
              rw [← Real.rpow_add hu_pos]; norm_num
            have hmul1 : K_bad * u ≤ (1 / (8 * m_d)) * u * u ^ (1 / 4 : ℝ) := by
              have h2 : 8 * m_d * K_bad ≤ u ^ (1 / 4 : ℝ) := by linarith only [hu14_ge]
              have h3 : K_bad ≤ (1 / (8 * m_d)) * u ^ (1 / 4 : ℝ) := by
                rw [one_div, le_inv_mul_iff₀ (by positivity)]; exact h2
              calc K_bad * u ≤ ((1 / (8 * m_d)) * u ^ (1 / 4 : ℝ)) * u :=
                    mul_le_mul_of_nonneg_right h3 hu_pos.le
                _ = (1 / (8 * m_d)) * u * u ^ (1 / 4 : ℝ) := by ring
            have hdiv1 : K_bad * u ^ (3 / 4 : ℝ) ≤ δ_tail * u := by
              have hu14_pos : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu_pos _
              apply le_of_mul_le_mul_right _ hu14_pos
              calc K_bad * u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ)
                  = K_bad * (u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ)) := by ring
                _ = K_bad * u := by rw [hu_eq]
                _ ≤ (1 / (8 * m_d)) * u * u ^ (1 / 4 : ℝ) := hmul1
                _ = (δ_tail * u) * u ^ (1 / 4 : ℝ) := rfl
            calc K_bad * u ^ (3 / 4 : ℝ)
                ≤ δ_tail * u := hdiv1
              _ ≤ δ_tail * u * Real.log u :=
                  le_mul_of_one_le_right (by positivity) hlog_u_gt1.le
          have hnn_cut : 0 ≤ K_bad * U_cut ^ (3 / 4 : ℝ) :=
            mul_nonneg hK_bad_nn (Real.rpow_nonneg hU_cut_pos.le _)
          linarith
        · have h1 : K_bad * u ^ (3 / 4 : ℝ) ≤ K_bad * U_cut ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hu_pos.le hlt.le (by norm_num)) hK_bad_nn
          have h2 : 0 ≤ δ_tail * u * Real.log u := by positivity
          linarith
      calc (P {ω | r ≤ ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖}).toReal
          ≤ 4 * (d : ℝ) *
              Real.exp ((d : ℝ) * σ ^ 2 * Real.exp (Real.sqrt d * σ) * I₂ - σ * (r / 2)) :=
            htail_σ hσ_pos hr
        _ ≤ 4 * (d : ℝ) *
              Real.exp (K_bad * U_cut ^ (3 / 4 : ℝ) - δ_tail * u * Real.log u) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
        _ = (4 * (d : ℝ) * Real.exp (K_bad * U_cut ^ (3 / 4 : ℝ))) *
              Real.exp (-δ_tail * (r + 2) * Real.log (r + 2)) := by
            dsimp [u]
            rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
            congr 2; ring
        _ ≤ C_tail * Real.exp (-δ_tail * (r + 2) * Real.log (r + 2)) := by
            rw [hC_tail_def]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  -- Step 4: Half-time convolution split (L1009–1034)
  set C₁ : ℝ := 2 * M_half * C_tail with hC₁_def
  set δ₁ : ℝ := δ_tail / 9 with hδ₁_def
  refine ⟨C₁, δ₁, by rw [hC₁_def]; positivity, by rw [hδ₁_def]; positivity, fun z ↦ ?_⟩
  obtain ⟨hint_conv, hconv_eq⟩ := smallJumpDensity_one_eq_half_time_conv hd hα0 hα2 h1_ker z
  obtain ⟨hdens_half, _, hint_qhalf, _⟩ := hasDensity_smallJumpLevyPath hd hα0 hα2 h1_ker hhalf_pos
  change (P.map (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ))) = _
    at hdens_half
  -- Relate Lebesgue tail integral of q_{1/2} to P-probability
  have hint_tail_prob : ∫ y in {y : PhaseSpace d | ‖z‖ / 3 ≤ ‖y‖},
        smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) y =
      (P {ω | ‖z‖ / 3 ≤ ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖}).toReal := by
    let T_set : Set (PhaseSpace d) := {y | ‖z‖ / 3 ≤ ‖y‖}
    have hT_meas : MeasurableSet T_set :=
      measurableSet_le measurable_const continuous_norm.measurable
    have hm_kin := measurable_kineticPath_smallJumpLevyPath ν₀ hhalf_pos.le
    have hmap_eq : P {ω | ‖z‖ / 3 ≤ ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖} =
        volume.withDensity
          (fun y ↦ ENNReal.ofReal (smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) y)) T_set := by
      rw [← hdens_half, Measure.map_apply hm_kin hT_meas]; rfl
    rw [hmap_eq, withDensity_apply _ hT_meas,
      ← ofReal_integral_eq_lintegral_ofReal hint_qhalf.integrableOn
        (ae_of_all _ fun y ↦ hq_half_nn y),
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hq_half_nn y)]
  -- Split domain along S₁ := {z' | ‖z - galileanShift (1/2) z'‖ ≤ ‖z‖ / 2}
  let S₁ : Set (PhaseSpace d) := {z' | ‖z - galileanShift (1 / 2) z'‖ ≤ ‖z‖ / 2}
  have hS₁_meas : MeasurableSet S₁ :=
    measurableSet_le
      (continuous_norm.measurable.comp
        (measurable_const.sub (galileanShiftMeasurableEquiv (1 / 2 : ℝ)).measurable))
      measurable_const
  rw [hconv_eq, ← integral_add_compl hS₁_meas hint_conv]
  -- Bound I₁ on S₁
  have hI₁_le : ∫ z' in S₁,
        smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) z' *
          smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) (z - galileanShift (1 / 2) z') ≤
      M_half *
        (P {ω | ‖z‖ / 3 ≤
          ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖}).toReal := by
    have hS₁_sub : S₁ ⊆ {z' : PhaseSpace d | ‖z‖ / 3 ≤ ‖z'‖} := by
      intro z' (hz' : ‖z - galileanShift (1 / 2) z'‖ ≤ ‖z‖ / 2)
      have htri1 : ‖z‖ ≤ ‖z - galileanShift (1 / 2) z'‖ + ‖galileanShift (1 / 2) z'‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (z - galileanShift (1 / 2) z') (galileanShift (1 / 2) z')
      have hgs_eq : galileanShift (1 / 2 : ℝ) z' =
          z' + phaseVec ((1 / 2 : ℝ) • phaseVel z') 0 := by
        ext <;> simp [galileanShift_def]
      have hgs_le : ‖galileanShift (1 / 2 : ℝ) z'‖ ≤ (3 / 2 : ℝ) * ‖z'‖ := by
        rw [hgs_eq]
        have hpv : ‖phaseVec ((1 / 2 : ℝ) • phaseVel z') 0‖ ≤ (1 / 2 : ℝ) * ‖z'‖ := by
          have hsq : ‖phaseVec ((1 / 2 : ℝ) • phaseVel z') 0‖ ^ 2 =
              ((1 / 2 : ℝ) * ‖phaseVel z'‖) ^ 2 := by
            rw [norm_phaseVec_sq, norm_zero, zero_pow two_ne_zero, add_zero, norm_smul,
              Real.norm_eq_abs, abs_of_pos hhalf_pos]
          have h1 : ‖phaseVec ((1 / 2 : ℝ) • phaseVel z') 0‖ = (1 / 2 : ℝ) * ‖phaseVel z'‖ :=
            (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
          rw [h1]
          exact mul_le_mul_of_nonneg_left (norm_phaseVel_le z') (by norm_num)
        calc ‖z' + phaseVec ((1 / 2 : ℝ) • phaseVel z') 0‖
            ≤ ‖z'‖ + ‖phaseVec ((1 / 2 : ℝ) • phaseVel z') 0‖ := norm_add_le _ _
          _ ≤ ‖z'‖ + (1 / 2 : ℝ) * ‖z'‖ := add_le_add_right hpv _
          _ = (3 / 2 : ℝ) * ‖z'‖ := by ring
      change ‖z‖ / 3 ≤ ‖z'‖
      linarith
    calc ∫ z' in S₁,
            smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) z' *
              smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) (z - galileanShift (1 / 2) z')
        ≤ ∫ z' in S₁, smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) z' * M_half :=
          setIntegral_mono_on hint_conv.integrableOn
            (hint_qhalf.mul_const M_half).integrableOn hS₁_meas
            fun z' _ ↦ mul_le_mul_of_nonneg_left (hq_half_le _) (hq_half_nn _)
      _ ≤ ∫ z' in {z' : PhaseSpace d | ‖z‖ / 3 ≤ ‖z'‖},
            smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) z' * M_half :=
          setIntegral_mono_set (hint_qhalf.mul_const M_half).integrableOn
            (ae_of_all _ fun z' ↦ mul_nonneg (hq_half_nn z') hM_half_pos.le)
            (ae_of_all _ hS₁_sub)
      _ = M_half *
            (P {ω | ‖z‖ / 3 ≤
              ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖}).toReal := by
          rw [integral_mul_const, hint_tail_prob, mul_comm]
  -- Bound I₂ on S₁ᶜ via measure-preserving map T(z') = z - galileanShift (1/2) z'
  have hI₂_conv_le : ∫ z' in S₁ᶜ,
        smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) z' *
          smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) (z - galileanShift (1 / 2) z') ≤
      M_half *
        (P {ω | ‖z‖ / 3 ≤
          ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖}).toReal := by
    let T_equiv : PhaseSpace d ≃ᵐ PhaseSpace d :=
      (galileanShiftMeasurableEquiv (1 / 2 : ℝ)).trans (MeasurableEquiv.subLeft z)
    have hT_apply : ∀ z' : PhaseSpace d, T_equiv z' = z - galileanShift (1 / 2) z' :=
      fun _ ↦ rfl
    have hT_mp : MeasurePreserving T_equiv volume volume := by
      have hsub_mp : MeasurePreserving (MeasurableEquiv.subLeft z) volume volume := by
        have heq : ⇑(MeasurableEquiv.subLeft z) =
            (z + ·) ∘ ⇑(LinearIsometryEquiv.neg ℝ (E := PhaseSpace d)) :=
          funext fun w ↦ sub_eq_add_neg z w
        rw [heq]
        exact (measurePreserving_add_left volume z).comp
          (LinearIsometryEquiv.neg ℝ (E := PhaseSpace d)).measurePreserving
      exact hsub_mp.comp (measurePreserving_galileanShift (1 / 2))
    have hqT_int : Integrable
        (fun z' ↦ smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) (T_equiv z')) volume :=
      (hT_mp.integrable_comp_emb T_equiv.measurableEmbedding).2 hint_qhalf
    have hS₁c_sub : S₁ᶜ ⊆ T_equiv ⁻¹' {y : PhaseSpace d | ‖z‖ / 3 ≤ ‖y‖} := by
      intro z' hz'
      have hgt : ‖z‖ / 2 < ‖z - galileanShift (1 / 2) z'‖ := by
        simpa [S₁, not_le] using hz'
      change ‖z‖ / 3 ≤ ‖z - galileanShift (1 / 2) z'‖
      linarith [norm_nonneg z]
    calc ∫ z' in S₁ᶜ,
            smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) z' *
              smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) (z - galileanShift (1 / 2) z')
        ≤ ∫ z' in S₁ᶜ,
            M_half * smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) (T_equiv z') :=
          setIntegral_mono_on hint_conv.integrableOn
            (hqT_int.const_mul M_half).integrableOn hS₁_meas.compl
            fun z' _ ↦ mul_le_mul_of_nonneg_right (hq_half_le _) (hq_half_nn _)
      _ ≤ ∫ z' in T_equiv ⁻¹' {y : PhaseSpace d | ‖z‖ / 3 ≤ ‖y‖},
            M_half * smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) (T_equiv z') :=
          setIntegral_mono_set (hqT_int.const_mul M_half).integrableOn
            (ae_of_all _ fun z' ↦ mul_nonneg hM_half_pos.le (hq_half_nn _))
            (ae_of_all _ hS₁c_sub)
      _ = M_half * ∫ y in {y : PhaseSpace d | ‖z‖ / 3 ≤ ‖y‖},
            smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) y := by
          rw [integral_const_mul,
            hT_mp.setIntegral_preimage_emb T_equiv.measurableEmbedding _ _]
      _ = M_half *
            (P {ω | ‖z‖ / 3 ≤
              ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖}).toReal := by
          rw [hint_tail_prob]
  -- Combine I₁ + I₂ and convert (‖z‖/3 + 2) log(‖z‖/3 + 2) ≥ (1/9)(‖z‖ + 2) log(‖z‖ + 2)
  have hy_log : (1 / 9 : ℝ) * ((‖z‖ + 2) * Real.log (‖z‖ + 2)) ≤
      (‖z‖ / 3 + 2) * Real.log (‖z‖ / 3 + 2) := by
    let y : ℝ := ‖z‖ / 3 + 2
    have hy_ge2 : 2 ≤ y := by dsimp [y]; linarith [norm_nonneg z]
    have hy_pos : 0 < y := by linarith
    have hz2_pos : 0 < ‖z‖ + 2 := by linarith [norm_nonneg z]
    have hz_le_y3 : ‖z‖ + 2 ≤ y ^ 3 := by
      dsimp only [y]
      have hcube_id : (‖z‖ / 3 + 2) ^ 3 - (‖z‖ + 2) =
          (‖z‖ / 3) ^ 3 + 2 * ‖z‖ ^ 2 / 3 + 3 * ‖z‖ + 6 := by ring
      have hnn : 0 ≤ (‖z‖ / 3) ^ 3 + 2 * ‖z‖ ^ 2 / 3 + 3 * ‖z‖ + 6 := by positivity
      linarith only [hcube_id, hnn]
    have hlog_le : Real.log (‖z‖ + 2) ≤ 3 * Real.log y := by
      calc Real.log (‖z‖ + 2) ≤ Real.log (y ^ 3) := Real.log_le_log hz2_pos hz_le_y3
        _ = 3 * Real.log y := by rw [Real.log_pow]; push_cast; rfl
    have hy_ge_third : (1 / 3 : ℝ) * (‖z‖ + 2) ≤ y := by dsimp [y]; linarith
    have hlog_z_nn : 0 ≤ Real.log (‖z‖ + 2) := Real.log_nonneg (by linarith [norm_nonneg z])
    calc (1 / 9 : ℝ) * ((‖z‖ + 2) * Real.log (‖z‖ + 2))
        = ((1 / 3 : ℝ) * (‖z‖ + 2)) * ((1 / 3 : ℝ) * Real.log (‖z‖ + 2)) := by ring
      _ ≤ y * Real.log y :=
          mul_le_mul hy_ge_third (by linarith) (by linarith) hy_pos.le
  calc (∫ z' in S₁,
          smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) z' *
            smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) (z - galileanShift (1 / 2) z')) +
        ∫ z' in S₁ᶜ,
          smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) z' *
            smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) (1 / 2) (z - galileanShift (1 / 2) z')
      ≤ 2 * M_half *
          (P {ω | ‖z‖ / 3 ≤
            ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ)‖}).toReal := by
        linarith
    _ ≤ 2 * M_half *
          (C_tail * Real.exp (-δ_tail * (‖z‖ / 3 + 2) * Real.log (‖z‖ / 3 + 2))) :=
        mul_le_mul_of_nonneg_left (htail_r (‖z‖ / 3) (by positivity)) (by positivity)
    _ ≤ C₁ * Real.exp (-δ₁ * (‖z‖ + 2) * Real.log (‖z‖ + 2)) := by
        rw [hC₁_def, hδ₁_def, ← mul_assoc]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith only [hδ_tail_pos, hy_log]

/-- **Lemma 2.5**: Full sharp two-sided super-exponential estimate for the
small-jump kinetic density $q_1(z)$ when $\kappa \equiv 1$:
$C_0 e^{-\delta_0 (\|z\| + 2)\log(\|z\| + 2)} \le q_1(z) \le
C_1 e^{-\delta_1 (\|z\| + 2)\log(\|z\| + 2)}$ for all $z \in \mathbb{R}^{2d}$. -/
theorem smallJumpDensity_const_one_bounds (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ δ₀ δ₁ C₀ C₁ : ℝ, 0 < δ₀ ∧ 0 < δ₁ ∧ 0 < C₀ ∧ 0 < C₁ ∧ ∀ z : PhaseSpace d,
      C₀ * Real.exp (-δ₀ * (‖z‖ + 2) * Real.log (‖z‖ + 2)) ≤
        smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1 z ∧
      smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1 z ≤
        C₁ * Real.exp (-δ₁ * (‖z‖ + 2) * Real.log (‖z‖ + 2)) := by
  obtain ⟨C₀, δ₀, hC₀, hδ₀, hlow⟩ := smallJumpDensity_const_one_lowerBound hd hα0 hα2
  obtain ⟨C₁, δ₁, hC₁, hδ₁, hupp⟩ := smallJumpDensity_const_one_upperBound hd hα0 hα2
  exact ⟨δ₀, δ₁, C₀, C₁, hδ₀, hδ₁, hC₀, hC₁, fun z ↦ ⟨hlow z, hupp z⟩⟩

/-! ### Lemma 2.6 -/

/-- **Lemma 2.6**: Under
`IsStableLikeKernel κ` with $1 \le \kappa_0$, there exists $C_1 = C_1(d, \alpha) > 0$ (independent
of $\kappa$) such that for $\hat{c} = \mathrm{cHat}\,d\,\alpha =
\int_{1/3 < \|y\| \le 1} \|y\|^{-(d+\alpha)}\,\mathrm{d}y$,
$C_1 e^{-\hat{c} \kappa_1} \le q_1(z)$ for all $z \in Q_1(0)$. -/
theorem smallJumpDensity_lowerBound_phaseCube_one (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z ∈ phaseCube 1 (0 : PhaseSpace d),
        C₁ * Real.exp (-cHat d α * hκ.κ₁) ≤ smallJumpDensity α κ 1 z := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₀, δ₀, hC₀_pos, hδ₀_pos, hlow_ref⟩ :=
    smallJumpDensity_const_one_lowerBound hd hα0 hα2
  have hcHat_pos : 0 < cHat d α := cHat_pos hd hα0
  set J₂ : ℝ := ∫ x in closedBall (0 : Ed) 1, ‖x‖ ^ (2 - (d + α : ℝ)) with hJ₂_def
  have hJ₂_nn : 0 ≤ J₂ := by
    rw [hJ₂_def]; exact setIntegral_nonneg measurableSet_closedBall fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _
  have hJ₂_int : IntegrableOn (fun x : Ed ↦ ‖x‖ ^ (2 - (d + α : ℝ)))
      (closedBall (0 : Ed) 1) volume := by
    let g : ℝ → ℝ := fun r ↦ if r ≤ 1 then r ^ (2 - (d + α : ℝ)) else 0
    have heq : (closedBall (0 : Ed) 1).indicator
        (fun x : Ed ↦ ‖x‖ ^ (2 - (d + α : ℝ))) = fun x ↦ g ‖x‖ := by
      ext x; simp [Set.indicator, Metric.mem_closedBall, g]
    rw [← integrable_indicator_iff measurableSet_closedBall, heq,
      integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi 1 := by
      ext r; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
      · intro hr; rcases le_or_gt r 1 with h | h <;> [exact Or.inl ⟨hr, h⟩; exact Or.inr h]
      · rintro (⟨hr, _⟩ | hr)
        · exact hr
        · exact lt_trans zero_lt_one hr
    rw [hunion, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have hint1 : IntegrableOn (fun r : ℝ ↦ r ^ (1 - α)) (Ioo (0 : ℝ) 1) := by
        rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]; linarith
      refine (hint1.congr_set_ae Ioo_ae_eq_Ioc.symm).congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
      have hr0 : 0 < r := hr.1
      dsimp only [g]
      rw [smul_eq_mul, ite_eq_left_iff.mpr fun h ↦ absurd hr.2 h,
        ← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr0, Nat.cast_sub hd, Nat.cast_one,
        show ((d : ℝ) - 1) + (2 - ((d : ℝ) + α)) = 1 - α by ring]
    · refine (integrableOn_zero (μ := volume) (s := Ioi 1)).congr_fun (fun r hr ↦ ?_)
        measurableSet_Ioi
      simp [g, not_le.2 hr]
  set A_rad : ℝ := Real.sqrt (8 + 8 * J₂) + 2 with hA_def
  have hA_pos : 0 < A_rad := by rw [hA_def]; positivity
  set B_sub : ℝ := 4 * δ₀ * A_rad * A_rad ^ (1 / 4 : ℝ) with hB_sub_def
  have hB_sub_pos : 0 < B_sub := by rw [hB_sub_def]; positivity
  set K_cut : ℝ := max 1 ((B_sub / cHat d α + 1) ^ (8 / 3 : ℝ)) with hK_cut_def
  have hK_cut_pos : 0 < K_cut := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C₁ : ℝ := (C₀ / 2) * Real.exp (-(B_sub * K_cut ^ (5 / 8 : ℝ))) with hC₁_def
  have hC₁_pos : 0 < C₁ := by rw [hC₁_def]; positivity
  refine ⟨C₁, hC₁_pos, fun {κ} hκ hκ₀ z hz ↦ ?_⟩
  have hκ₁_ge1 : 1 ≤ hκ.κ₁ := hκ₀.trans hκ.κ₀_le_κ₁
  have hκ₁_pos : 0 < hκ.κ₁ := zero_lt_one.trans_le hκ₁_ge1
  let ν₀₁ := smallJumpMeasure0 α (fun x : Ed ↦ κ x - 1)
  have hm_sub : Measurable (fun x : Ed ↦ κ x - 1) := hκ.measurable_κ.sub measurable_const
  have hsh01 := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2
    hm_sub hκ₁_pos.le (fun x ↦ by linarith [hκ.upper x])
  obtain ⟨C₀₁, hC₀₁, hs01⟩ := hsh01.2.2
  have := sigmaFinite_of_isLevyMeasure hsh01.1
  let P := smallJumpPrmLaw ν₀₁
  obtain ⟨hint_split, hsplit_eq⟩ := smallJumpDensity_eq_expect_split_kernel hd hα0 hα2 hκ hκ₀ z
  change Integrable (fun ω ↦ smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1
      (z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1)) P at hint_split
  change smallJumpDensity α κ 1 z =
      ∫ ω, smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1
        (z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1) ∂P at hsplit_eq
  -- Second moment bound E[‖Z_1^{(0,1)}‖^2] ≤ 2 J₂ κ₁
  have hI₂_le : ∫ x : Ed, ‖x‖ ^ 2 ∂ν₀₁ ≤ hκ.κ₁ * J₂ := by
    have hsq := integrable_norm_sq_of_isLevyMeasure_closedBall hsh01.1 hsh01.2.1
    have hdk : Measurable fun x : Ed ↦
        ENNReal.ofReal (if x = 0 then 0 else (κ x - 1) * ‖x‖ ^ (-(d + α : ℝ))) :=
      Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
        (hm_sub.mul (continuous_norm.measurable.pow_const _)))
    have hsq' : Integrable (fun x : Ed ↦ ‖x‖ ^ 2) ν₀₁ := hsq
    rw [show ν₀₁ = smallJumpMeasure0 α (fun x ↦ κ x - 1) from rfl, smallJumpMeasure0_def,
      stableLikeLevyMeasure_def, restrict_withDensity measurableSet_closedBall,
      integrable_withDensity_iff hdk (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq'
    dsimp [ν₀₁]
    rw [hJ₂_def, smallJumpMeasure0_def, stableLikeLevyMeasure_def,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hdk
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_closedBall,
      ← integral_const_mul]
    refine setIntegral_mono_on (hsq'.congr (ae_of_all _ fun x ↦ mul_comm _ _))
      (hJ₂_int.const_mul hκ.κ₁) measurableSet_closedBall fun x _ ↦ ?_
    by_cases hx0 : x = 0
    · simp only [hx0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        smul_zero]
      exact mul_nonneg hκ₁_pos.le (Real.rpow_nonneg le_rfl _)
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      simp only [hx0, ↓reduceIte]
      rw [ENNReal.toReal_ofReal (mul_nonneg
        (sub_nonneg.2 (hκ₀.trans (hκ.lower x))) (Real.rpow_nonneg hx_pos.le _)), smul_eq_mul]
      calc ((κ x - 1) * ‖x‖ ^ (-(d + α : ℝ))) * ‖x‖ ^ 2
          = (κ x - 1) * (‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (-(d + α : ℝ))) := by rw [Real.rpow_two]; ring
        _ = (κ x - 1) * ‖x‖ ^ (2 - (d + α : ℝ)) := by rw [← Real.rpow_add hx_pos]; ring_nf
        _ ≤ hκ.κ₁ * ‖x‖ ^ (2 - (d + α : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith [hκ.upper x]) (Real.rpow_nonneg hx_pos.le _)
  obtain ⟨_, _, hint_Z2, hZ2_le⟩ := integral_norm_sq_kineticPath_smallJumpLevyPath_le
    hsh01.1 hsh01.2.1 (mul_nonneg hκ₁_pos.le hC₀₁) (sub_pos.2 hα2) hs01
  -- Chebyshev at R = √(8 + 8 J₂ κ₁)
  let R : ℝ := Real.sqrt (8 + 8 * J₂ * hκ.κ₁)
  have hR_sq : R ^ 2 = 8 + 8 * J₂ * hκ.κ₁ := Real.sq_sqrt (by positivity)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hz_sq_le2 : ‖z‖ ^ 2 ≤ 2 := by
    have hz_le := norm_le_sqrt_two_mul_of_mem_phaseCube_zero zero_le_one hz
    rw [mul_one] at hz_le
    calc ‖z‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_le 2
      _ = 2 := Real.sq_sqrt zero_le_two
  let Ev : Set (Measure (ℝ × Ed)) :=
    {ω | ‖z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ≤ R}
  have hEv_meas : MeasurableSet Ev :=
    measurableSet_le
      (continuous_norm.measurable.comp
        (measurable_const.sub (measurable_kineticPath_smallJumpLevyPath ν₀₁ zero_le_one)))
      measurable_const
  have hEvc_le_half : P Evᶜ ≤ ENNReal.ofReal (1 / 2) := by
    have hdiff_sq : ∀ ω,
        ‖z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ 2 ≤
          4 + 2 * ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ 2 := fun ω ↦ by
      let Z1 := kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1
      have htri : ‖z - Z1‖ ≤ ‖z‖ + ‖Z1‖ := norm_sub_le z Z1
      have h1 : ‖z - Z1‖ ^ 2 ≤ (‖z‖ + ‖Z1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq_nn := sq_nonneg (‖z‖ - ‖Z1‖)
      nlinarith only [h1, hsq_nn, hz_sq_le2]
    have hint_dom : Integrable
        (fun ω ↦ 4 + 2 * ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ 2) P :=
      (integrable_const 4).add (hint_Z2.const_mul 2)
    have hlint_le : ∫⁻ ω, ENNReal.ofReal
          (‖z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ 2) ∂P ≤
        ENNReal.ofReal (R ^ 2 / 2) := by
      calc ∫⁻ ω, ENNReal.ofReal
              (‖z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ 2) ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal
              (4 + 2 * ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ 2) ∂P :=
            lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hdiff_sq ω)
        _ = ENNReal.ofReal
              (∫ ω, (4 + 2 * ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ 2) ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal hint_dom
              (ae_of_all _ fun _ ↦ by positivity)).symm
        _ ≤ ENNReal.ofReal (R ^ 2 / 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_add (integrable_const 4) (hint_Z2.const_mul 2), integral_const,
              probReal_univ, one_smul, integral_const_mul, hR_sq]
            linarith
    have hsub_evc : Evᶜ ⊆ {ω | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal
        (‖z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ 2)} := by
      intro ω hω
      have hgt : R < ‖z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ := by
        simpa [Ev, not_le] using hω
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR_pos.le hgt.le 2)
    have hm_f : AEMeasurable (fun ω ↦ ENNReal.ofReal
        (‖z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ 2)) P :=
      (ENNReal.measurable_ofReal.comp
        ((continuous_norm.pow 2).measurable.comp
          (measurable_const.sub (measurable_kineticPath_smallJumpLevyPath ν₀₁ zero_le_one))))
        |>.aemeasurable
    have hmk := (mul_meas_ge_le_lintegral₀ hm_f (ENNReal.ofReal (R ^ 2))).trans hlint_le
    have hc_ne0 : ENNReal.ofReal (R ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hR_pos 2)).ne'
    calc P Evᶜ
        ≤ P {ω | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal
            (‖z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ 2)} :=
          measure_mono hsub_evc
      _ ≤ ENNReal.ofReal (R ^ 2 / 2) / ENNReal.ofReal (R ^ 2) :=
          ENNReal.le_div_iff_mul_le (Or.inl hc_ne0) (Or.inl ENNReal.ofReal_ne_top) |>.2
            (by rwa [mul_comm])
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_div_of_pos (pow_pos hR_pos 2)]
          congr 1; field_simp [hR_pos.ne']
  have hEv_ge_half : (1 / 2 : ℝ) ≤ P.real Ev := by
    have hprob1 : P Ev + P Evᶜ = 1 := by rw [measure_add_measure_compl hEv_meas, measure_univ]
    have hreal_c : P.real Evᶜ ≤ 1 / 2 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hEvc_le_half).trans_eq
        (ENNReal.toReal_ofReal (by norm_num))
    have hreal_sum : P.real Ev + P.real Evᶜ = 1 := by
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _)
        (measure_ne_top _ _), hprob1, ENNReal.toReal_one]
    linarith
  -- Step 2: Lower bound q_1(z) ≥ (C₀ / 2) * exp(-δ₀ (R + 2) log(R + 2))
  have hq1_R : (C₀ / 2) * Real.exp (-δ₀ * (R + 2) * Real.log (R + 2)) ≤
      smallJumpDensity α κ 1 z := by
    have hq_nn : ∀ w : PhaseSpace d, 0 ≤ smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1 w :=
      (hasDensity_smallJumpLevyPath hd hα0 hα2 (isStableLikeKernel_const_one hd) zero_lt_one).2.1
    rw [hsplit_eq]
    calc (C₀ / 2) * Real.exp (-δ₀ * (R + 2) * Real.log (R + 2))
        = (C₀ * Real.exp (-δ₀ * (R + 2) * Real.log (R + 2))) * (1 / 2) := by ring
      _ ≤ (C₀ * Real.exp (-δ₀ * (R + 2) * Real.log (R + 2))) * P.real Ev :=
          mul_le_mul_of_nonneg_left hEv_ge_half (by positivity)
      _ = ∫ _ω in Ev, C₀ * Real.exp (-δ₀ * (R + 2) * Real.log (R + 2)) ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in Ev, smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1
            (z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1) ∂P := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            hint_split.integrableOn hEv_meas fun ω (hω : _ ≤ R) ↦ ?_
          let w := z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1
          have hwlog : (‖w‖ + 2) * Real.log (‖w‖ + 2) ≤ (R + 2) * Real.log (R + 2) :=
            mul_le_mul (by linarith only [hω])
              (Real.log_le_log (by linarith only [norm_nonneg w]) (by linarith only [hω]))
              (Real.log_nonneg (by linarith only [norm_nonneg w])) (by positivity)
          exact (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (by nlinarith only [hδ₀_pos, hwlog])) hC₀_pos.le).trans (hlow_ref w)
      _ ≤ ∫ ω, smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1
            (z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1) ∂P :=
          setIntegral_le_integral hint_split (ae_of_all _ fun _ ↦ hq_nn _)
  -- Step 3: Sublinear growth δ₀ (R + 2) log(R + 2) ≤ B_sub κ₁^(5/8) ≤ cHat κ₁ + B_sub K_cut^(5/8)
  have hR_le_A : R + 2 ≤ A_rad * hκ.κ₁ ^ (1 / 2 : ℝ) := by
    have hR_le : R ≤ Real.sqrt (8 + 8 * J₂) * Real.sqrt hκ.κ₁ := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by
        calc 8 + 8 * J₂ * hκ.κ₁ ≤ 8 * hκ.κ₁ + 8 * J₂ * hκ.κ₁ := by linarith only [hκ₁_ge1]
          _ = (8 + 8 * J₂) * hκ.κ₁ := by ring)
    have hsqrt_ge1 : 1 ≤ Real.sqrt hκ.κ₁ := by
      simpa using Real.sqrt_le_sqrt hκ₁_ge1
    rw [hA_def, ← Real.sqrt_eq_rpow]
    linarith only [hR_le, hsqrt_ge1]
  have hlog_R_le : Real.log (R + 2) ≤ 4 * A_rad ^ (1 / 4 : ℝ) * hκ.κ₁ ^ (1 / 8 : ℝ) := by
    have hR2_pos : 0 < R + 2 := by positivity
    have hy_pos : 0 < (R + 2) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hR2_pos _
    have h1 := Real.log_le_sub_one_of_pos hy_pos
    rw [Real.log_rpow hR2_pos] at h1
    have hlog4 : Real.log (R + 2) ≤ 4 * (R + 2) ^ (1 / 4 : ℝ) := by linarith
    have hrpow_le : (R + 2) ^ (1 / 4 : ℝ) ≤ A_rad ^ (1 / 4 : ℝ) * hκ.κ₁ ^ (1 / 8 : ℝ) := by
      calc (R + 2) ^ (1 / 4 : ℝ)
          ≤ (A_rad * hκ.κ₁ ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hR2_pos.le hR_le_A (by norm_num)
        _ = A_rad ^ (1 / 4 : ℝ) * (hκ.κ₁ ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow hA_pos.le (Real.rpow_nonneg hκ₁_pos.le _)
        _ = A_rad ^ (1 / 4 : ℝ) * hκ.κ₁ ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_mul hκ₁_pos.le]; norm_num
    linarith
  have hsub_58 : δ₀ * (R + 2) * Real.log (R + 2) ≤ B_sub * hκ.κ₁ ^ (5 / 8 : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (R + 2) := Real.log_nonneg (by linarith)
    calc δ₀ * (R + 2) * Real.log (R + 2)
        ≤ δ₀ * (A_rad * hκ.κ₁ ^ (1 / 2 : ℝ)) *
            (4 * A_rad ^ (1 / 4 : ℝ) * hκ.κ₁ ^ (1 / 8 : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hR_le_A hδ₀_pos.le)
            hlog_R_le hlog_nn (by positivity)
      _ = (4 * δ₀ * A_rad * A_rad ^ (1 / 4 : ℝ)) *
            (hκ.κ₁ ^ (1 / 2 : ℝ) * hκ.κ₁ ^ (1 / 8 : ℝ)) := by ring
      _ = B_sub * hκ.κ₁ ^ (5 / 8 : ℝ) := by
          rw [hB_sub_def, ← Real.rpow_add hκ₁_pos]; norm_num
  have h58_le_lin : B_sub * hκ.κ₁ ^ (5 / 8 : ℝ) ≤
      cHat d α * hκ.κ₁ + B_sub * K_cut ^ (5 / 8 : ℝ) := by
    rcases le_or_gt K_cut hκ.κ₁ with hge | hlt
    · have hk38_ge : B_sub / cHat d α + 1 ≤ hκ.κ₁ ^ (3 / 8 : ℝ) := by
        have h1 : (B_sub / cHat d α + 1) ^ (8 / 3 : ℝ) ≤ hκ.κ₁ :=
          le_trans (le_max_right _ _) (by rwa [← hK_cut_def])
        calc B_sub / cHat d α + 1
            = ((B_sub / cHat d α + 1) ^ (8 / 3 : ℝ)) ^ (3 / 8 : ℝ) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ hκ.κ₁ ^ (3 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have hmul_k : B_sub * hκ.κ₁ ^ (5 / 8 : ℝ) ≤ cHat d α * hκ.κ₁ := by
        have hk38_pos : 0 < hκ.κ₁ ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hκ₁_pos _
        have hcomb : hκ.κ₁ ^ (5 / 8 : ℝ) * hκ.κ₁ ^ (3 / 8 : ℝ) = hκ.κ₁ := by
          rw [← Real.rpow_add hκ₁_pos]; norm_num
        apply le_of_mul_le_mul_right _ hk38_pos
        calc B_sub * hκ.κ₁ ^ (5 / 8 : ℝ) * hκ.κ₁ ^ (3 / 8 : ℝ)
            = B_sub * hκ.κ₁ := by rw [mul_assoc, hcomb]
          _ = (cHat d α * hκ.κ₁) * (B_sub / cHat d α) := by field_simp [hcHat_pos.ne']
          _ ≤ (cHat d α * hκ.κ₁) * hκ.κ₁ ^ (3 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hnn_cut : 0 ≤ B_sub * K_cut ^ (5 / 8 : ℝ) :=
        mul_nonneg hB_sub_pos.le (Real.rpow_nonneg hK_cut_pos.le _)
      linarith
    · have h1 : B_sub * hκ.κ₁ ^ (5 / 8 : ℝ) ≤ B_sub * K_cut ^ (5 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hκ₁_pos.le hlt.le (by norm_num)) hB_sub_pos.le
      have h2 : 0 ≤ cHat d α * hκ.κ₁ := by positivity
      linarith
  calc C₁ * Real.exp (-cHat d α * hκ.κ₁)
      = (C₀ / 2) * Real.exp (-(cHat d α * hκ.κ₁ + B_sub * K_cut ^ (5 / 8 : ℝ))) := by
        rw [hC₁_def, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (C₀ / 2) * Real.exp (-δ₀ * (R + 2) * Real.log (R + 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    _ ≤ smallJumpDensity α κ 1 z := hq1_R

end SmallJumpBounds

end Papers.arxiv_2410_18614
