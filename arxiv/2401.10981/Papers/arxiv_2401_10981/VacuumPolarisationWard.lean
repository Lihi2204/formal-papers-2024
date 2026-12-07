module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Padilla, Robert G. C. Smith,
   "Smoothed asymptotics: from number theory to QFT", arXiv:2401.10981 (v2),
   https://arxiv.org/abs/2401.10981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10981.VacuumPolarisation

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Converse Generalised Ward Identities and Full-Prefactor Vacuum Polarisation

Formalizes the necessity direction of Appendix A (`QFT1PRDv1revised.tex`, lines 595–613, at
`α = -1`) of Padilla and Smith (`arXiv:2401.10981v2`):

- Under subthreshold kinematics (`m ≠ 0`, `p ≠ 0`, and `0 < m^2 + (1/4) * p^2`), requiring the
  asymptotic left or right generalised Ward identity for `vacPolFermionReg` implies
  `WuCond1 (-1) η₂ θ₂` (`wuCond1_neg_one_of_vacPolFermionReg_ward_left`,
  `wuCond1_neg_one_of_vacPolFermionReg_ward_right`), yielding exact two-way equivalences
  (`vacPolFermionReg_ward_left_iff_wuCond1`, `vacPolFermionReg_ward_right_iff_wuCond1`,
  `vacPolFermionReg_ward_iff_wuCond1`).
- Defines the full color-and-coupling-prefactor regularized vacuum polarisation tensor
  `vacPolFermionFullReg` (`-4 N_f g^2 C_2 \delta^{ab} \Pi^{(f)}_{\mu\nu}`) matching the
  ILI-decomposed vacuum-polarisation formula (line 597) and establishes its bidirectional
  asymptotic Ward equivalence and non-vacuity witness (`vacPolFermionFullReg_ward_iff_wuCond1`,
  `exists_vacPolFermionFullReg_ward`).
-/

public section

namespace Papers.arxiv_2401_10981

open MeasureTheory Filter Set Real
open scoped Topology BigOperators

/-! ### 1. Exact Contraction Identity and Necessity of `WuCond1 (-1)` -/

section ConverseWard

private lemma continuous_feynmanMassSq (m : ℝ) (p : Fin 4 → ℝ) :
    Continuous (feynmanMassSq m p) := by
  rw [show feynmanMassSq m p = fun x ↦
      m ^ 2 + x * (1 - x) * PseudoEuclidean.minkowskiInner p p from
    funext fun x ↦ feynmanMassSq_apply m p x]
  exact continuous_const.add
    ((continuous_id.mul (continuous_const.sub continuous_id)).mul continuous_const)

private lemma intervalIntegrable_quadILI_scalar {η₂ θ₂ : ℝ → ℝ}
    (hη₂ : IsHalfLineSchwartz η₂) (hθ₂ : IsHalfLineSchwartz θ₂)
    {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ}
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) :
    IntervalIntegrable (fun x : ℝ ↦
      scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ (feynmanMassSq m p x) +
        feynmanMassSq m p x * scalarILI 0 θ₂ Λ (feynmanMassSq m p x)) volume 0 1 := by
  let c₀ := min (m ^ 2) (m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p)
  have hc₀ : 0 < c₀ := lt_min (sq_pos_of_ne_zero hm) hp
  have hM_cont := continuous_feynmanMassSq m p
  have htilde : IsHalfLineSchwartz (tildeTheta (-1) η₂ θ₂) := by
    rw [tildeTheta_neg_one]
    exact (hη₂.smul 2).sub hθ₂
  have hc_t : ContinuousOn
      (fun x ↦ scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ (feynmanMassSq m p x)) (Set.Icc 0 1) :=
    (continuousOn_scalarILI_Ioi (by decide) htilde hΛ hc₀ min_le_max).comp hM_cont.continuousOn
      fun _ hx ↦ feynmanMassSq_bounds_of_subthreshold hx
  have hc_0 : ContinuousOn
      (fun x ↦ scalarILI 0 θ₂ Λ (feynmanMassSq m p x)) (Set.Icc 0 1) :=
    (continuousOn_scalarILI_Ioi (by decide) hθ₂ hΛ hc₀ min_le_max).comp hM_cont.continuousOn
      fun _ hx ↦ feynmanMassSq_bounds_of_subthreshold hx
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact hc_t.add (hM_cont.continuousOn.mul hc_0)

private lemma vacPolFermionReg_contract_left_eq {η₂ θ₂ η₀ : ℝ → ℝ}
    (hη₂ : IsHalfLineSchwartz η₂) (hθ₂ : IsHalfLineSchwartz θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ}
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) (ν : Fin 4) :
    (∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν) =
      Complex.I * (((-(1 / 2 : ℝ) * (p ν * PseudoEuclidean.minkowski13Sign ν) *
        ∫ x in (0 : ℝ)..1, (scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ (feynmanMassSq m p x) +
          feynmanMassSq m p x * scalarILI 0 θ₂ Λ (feynmanMassSq m p x)) : ℝ) : ℂ)) := by
  have hint_fn : ∀ μ : Fin 4, IntervalIntegrable
      (fun x ↦ (p μ : ℂ) * vacPolFermionIntegrand η₂ θ₂ η₀ Λ m p μ ν x) volume 0 1 := fun μ ↦
    (intervalIntegrable_vacPolFermionIntegrand hη₂ hθ₂ hη₀ hΛ hm hp μ ν).const_mul _
  have hsum_eq : (∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν) = ∫ x in
      (0 : ℝ)..1, ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionIntegrand η₂ θ₂ η₀ Λ m p μ ν x := by
    simp only [vacPolFermionReg_apply, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_finsetSum fun μ _ ↦ hint_fn μ]
  have hc₀ : 0 < min (m ^ 2) (m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) :=
    lt_min (sq_pos_of_ne_zero hm) hp
  have hcongr : EqOn (fun x ↦ ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionIntegrand η₂ θ₂ η₀ Λ m p μ ν x)
      (fun x ↦ (Complex.I * (((-(1 / 2 : ℝ) *
          (p ν * PseudoEuclidean.minkowski13Sign ν) : ℝ) : ℂ))) *
        (((scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ (feynmanMassSq m p x) +
          feynmanMassSq m p x * scalarILI 0 θ₂ Λ (feynmanMassSq m p x) : ℝ) : ℂ)))
      (Set.uIcc 0 1) := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hM : 0 < feynmanMassSq m p x :=
      lt_of_lt_of_le hc₀ (feynmanMassSq_bounds_of_subthreshold hx).1
    simp only [vacPolFermionIntegrand_apply, mul_left_comm _ Complex.I, ← Complex.ofReal_mul]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, mul_assoc Complex.I, ← Complex.ofReal_mul]
    congr 2
    have htr : (∑ μ : Fin 4, p μ * (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv μ ν -
        minkowskiLower p μ * minkowskiLower p ν)) *
        (2 * x * (1 - x) * scalarILI 0 η₀ Λ (feynmanMassSq m p x)) = 0 := by
      rw [transverse_projector_contract_left, zero_mul]
    have hquad_sum :
        (∑ μ : Fin 4, p μ * (2 * tensorILI2 (-1) θ₂ Λ (feynmanMassSq m p x) μ ν -
          minkowskiMetricInv μ ν * scalarILI (-1) η₂ Λ (feynmanMassSq m p x) +
          2 * x * (1 - x) * (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv μ ν -
            minkowskiLower p μ * minkowskiLower p ν) *
            scalarILI 0 η₀ Λ (feynmanMassSq m p x))) =
        ∑ μ : Fin 4, p μ * (2 * tensorILI2 (-1) θ₂ Λ (feynmanMassSq m p x) μ ν -
          minkowskiMetricInv μ ν * scalarILI (-1) η₂ Λ (feynmanMassSq m p x)) := by
      symm
      rw [← add_zero (∑ μ : Fin 4, _), ← htr, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hg_sum : (∑ μ : Fin 4, p μ * minkowskiMetricInv μ ν) =
        p ν * PseudoEuclidean.minkowski13Sign ν := by
      rw [Finset.sum_eq_single ν]
      · simp [minkowskiMetricInv_apply]
      · intro μ _ hμν
        simp [minkowskiMetricInv_apply, hμν]
      · intro h; exact absurd (Finset.mem_univ ν) h
    rw [hquad_sum]
    simp_rw [quadILI_tensor_eq_scalar hη₂ hθ₂ hΛ hM _ ν]
    calc
      (∑ μ : Fin 4, p μ * (-(1 / 2 : ℝ) * minkowskiMetricInv μ ν *
          (scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ (feynmanMassSq m p x) +
            feynmanMassSq m p x * scalarILI 0 θ₂ Λ (feynmanMassSq m p x))))
          = -(1 / 2 : ℝ) * (∑ μ : Fin 4, p μ * minkowskiMetricInv μ ν) *
              (scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ (feynmanMassSq m p x) +
                feynmanMassSq m p x * scalarILI 0 θ₂ Λ (feynmanMassSq m p x)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = -(1 / 2 : ℝ) * (p ν * PseudoEuclidean.minkowski13Sign ν) *
            (scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ (feynmanMassSq m p x) +
              feynmanMassSq m p x * scalarILI 0 θ₂ Λ (feynmanMassSq m p x)) := by
            rw [hg_sum]
  rw [hsum_eq, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    show (fun x ↦ (((scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ (feynmanMassSq m p x) +
        feynmanMassSq m p x * scalarILI 0 θ₂ Λ (feynmanMassSq m p x) : ℝ) : ℂ))) =
      fun x ↦ Complex.ofRealCLM (scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ (feynmanMassSq m p x) +
        feynmanMassSq m p x * scalarILI 0 θ₂ Λ (feynmanMassSq m p x)) from rfl,
    Complex.ofRealCLM.intervalIntegral_comp_comm
      (intervalIntegrable_quadILI_scalar hη₂ hθ₂ hΛ hm hp),
    Complex.ofRealCLM_apply, mul_assoc, ← Complex.ofReal_mul]

/-- Necessity of `WuCond1 (-1) η₂ θ₂` from the asymptotic left generalised Ward identity
$\sum_\mu p^\mu \Pi^{(f)}_{\mu\nu}(p) \to 0$ (line 605 $\Rightarrow$ `WuCond1 (-1)`). -/
theorem wuCond1_neg_one_of_vacPolFermionReg_ward_left {η₂ θ₂ η₀ : ℝ → ℝ}
    (hη₂ : IsRegulator η₂) (hθ₂ : IsRegulator θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ} (hp0 : p ≠ 0)
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p)
    (hward : ∀ ν : Fin 4, Tendsto
      (fun Λ : ℝ ↦ ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν)
      atTop (𝓝 0)) :
    WuCond1 (-1) η₂ θ₂ := by
  obtain ⟨ν, hν⟩ := Function.ne_iff.mp hp0
  have hsign : (PseudoEuclidean.minkowski13Sign ν : ℝ) ≠ 0 := by
    fin_cases ν <;> simp [PseudoEuclidean.minkowski13Sign_def]
  let k : ℝ := -(1 / 2 : ℝ) * (p ν * PseudoEuclidean.minkowski13Sign ν)
  have hk : k ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hν hsign)
  let F : ℝ → ℝ := fun Λ ↦ ∫ x in (0 : ℝ)..1,
    (scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ (feynmanMassSq m p x) +
      feynmanMassSq m p x * scalarILI 0 θ₂ Λ (feynmanMassSq m p x))
  have hC : Tendsto (fun Λ : ℝ ↦ Complex.I * (((k * F Λ : ℝ) : ℂ))) atTop (𝓝 0) :=
    (hward ν).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun Λ hΛ ↦
      vacPolFermionReg_contract_left_eq hη₂.isHalfLineSchwartz hθ₂.isHalfLineSchwartz hη₀
        hΛ hm hp ν)
  have hIm : Tendsto (fun Λ : ℝ ↦ k * F Λ) atTop (𝓝 0) := by
    have hIm0 : Tendsto (fun Λ : ℝ ↦ (Complex.I * (((k * F Λ : ℝ) : ℂ))).im)
        atTop (𝓝 (0 : ℂ).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hC
    simpa [Complex.mul_im] using hIm0
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa [hk] using hIm.const_mul k⁻¹
  let c₀ := min (m ^ 2) (m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p)
  have hc₀ : 0 < c₀ := lt_min (sq_pos_of_ne_zero hm) hp
  let c₁ := mellinMoment 1 (tildeTheta (-1) η₂ θ₂)
  let d := gammaFinitePart θ₂ - gammaFinitePart η₂ - 1 / 4
  let Meff : ℝ := m ^ 2 + (1 / 6 : ℝ) * PseudoEuclidean.minkowskiInner p p
  have hMeff_pos : 0 < Meff := by
    have hsplit : Meff = (1 / 3 : ℝ) * m ^ 2 +
        (2 / 3 : ℝ) * (m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) := by
      dsimp [Meff]; ring
    rw [hsplit]
    linarith [sq_pos_of_ne_zero hm]
  let A : ℝ → ℝ := fun Λ ↦ (1 / (8 * π ^ 2)) * (Λ ^ 2 * c₁ + 2 * Meff * d)
  have hM_int : ∫ x in (0 : ℝ)..1, feynmanMassSq m p x = Meff := by
    have heq : (fun x : ℝ ↦ feynmanMassSq m p x) =
        fun x ↦ m ^ 2 + (x - x ^ 2) * PseudoEuclidean.minkowskiInner p p :=
      funext fun x ↦ by rw [feynmanMassSq_apply]; ring
    have hsub_int : ∫ x in (0 : ℝ)..1, (x - x ^ 2) = 1 / 6 := by
      rw [intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ x ^ 2)
        (continuous_id.intervalIntegrable 0 1) ((continuous_pow 2).intervalIntegrable 0 1),
        integral_id, integral_pow]
      norm_num
    rw [heq, intervalIntegral.integral_add (f := fun _ : ℝ ↦ m ^ 2)
      (g := fun x : ℝ ↦ (x - x ^ 2) * PseudoEuclidean.minkowskiInner p p)
      intervalIntegrable_const
      (((continuous_id.sub (continuous_pow 2)).intervalIntegrable 0 1).mul_const _),
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const, hsub_int]
    dsimp [Meff]; norm_num
  have hA_int : ∀ Λ : ℝ, ∫ x in (0 : ℝ)..1, (1 / (8 * π ^ 2)) *
      (Λ ^ 2 * c₁ + 2 * feynmanMassSq m p x * d) = A Λ := fun Λ ↦ by
    have hM_cont := continuous_feynmanMassSq m p
    have hM2 : IntervalIntegrable (fun x ↦ 2 * feynmanMassSq m p x * d) volume 0 1 :=
      ((hM_cont.const_mul 2).mul_const d).intervalIntegrable 0 1
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const hM2,
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, hM_int]
    dsimp [A]; ring
  have hF_sub_A : Tendsto (fun Λ : ℝ ↦ F Λ - A Λ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨L, hL⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (quadILI_scalar_uniform_asymptotic hη₂ hθ₂ hc₀ min_le_max (ε / 2)
        (half_pos hε))).exists_forall_of_atTop
    refine ⟨L, fun Λ hΛ_ge ↦ ?_⟩
    obtain ⟨hΛ, hΛ_bd⟩ := hL Λ hΛ_ge
    let g1 : ℝ → ℝ := fun x ↦
      scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ (feynmanMassSq m p x) +
        feynmanMassSq m p x * scalarILI 0 θ₂ Λ (feynmanMassSq m p x)
    let g2 : ℝ → ℝ := fun x ↦
      (1 / (8 * π ^ 2)) * (Λ ^ 2 * c₁ + 2 * feynmanMassSq m p x * d)
    have hg1 : IntervalIntegrable g1 volume 0 1 :=
      intervalIntegrable_quadILI_scalar hη₂.isHalfLineSchwartz hθ₂.isHalfLineSchwartz hΛ hm hp
    have hg2 : IntervalIntegrable g2 volume 0 1 :=
      (continuous_const.mul (continuous_const.add
        (((continuous_feynmanMassSq m p).const_mul 2).mul_const d))).intervalIntegrable 0 1
    have hsub_eq : F Λ - A Λ = ∫ x in (0 : ℝ)..1, (g1 x - g2 x) := by
      dsimp [F]
      rw [← hA_int Λ, ← intervalIntegral.integral_sub hg1 hg2]
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖g1 x - g2 x‖ ≤ ε / 2 := fun x hx ↦ by
      simpa [g1, g2, c₁, d, Real.norm_eq_abs] using
        hΛ_bd _ (feynmanMassSq_bounds_of_subthreshold hx)
    have hmono : (∫ x in (0 : ℝ)..1, ‖g1 x - g2 x‖) ≤ ε / 2 :=
      (intervalIntegral.integral_mono_on zero_le_one (hg1.sub hg2).norm
        (intervalIntegrable_const (c := ε / 2)) hpt).trans_eq (by simp)
    rw [dist_zero_right, hsub_eq]
    exact ((intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans hmono).trans_lt
      (half_lt_self hε)
  have hA_lim : Tendsto A atTop (𝓝 0) := by
    simpa using hF.sub hF_sub_A
  have hlead : Tendsto (fun Λ : ℝ ↦ Λ ^ 2 * c₁ + 2 * Meff * d) atTop (𝓝 0) := by
    have h8pi : (8 * π ^ 2 : ℝ) * (1 / (8 * π ^ 2)) = 1 := by
      field_simp [Real.pi_ne_zero]
    simpa [mul_zero] using (hA_lim.const_mul (8 * π ^ 2)).congr fun Λ ↦ by
      dsimp [A]; rw [← mul_assoc, h8pi, one_mul]
  obtain ⟨hc1, hc0⟩ := eq_zero_of_tendsto_sq_mul_add hlead
  have hd0 : d = 0 := by
    have h2m : 2 * Meff ≠ 0 := mul_ne_zero (by norm_num) hMeff_pos.ne'
    exact (mul_eq_zero.mp (by simpa [mul_assoc] using hc0)).resolve_left h2m
  exact (wuCond1_neg_one_iff hη₂ hθ₂).mpr
    ⟨(isEnhancedOrder_iff 1 _).mpr ⟨isRegulator_tildeTheta (by decide) hη₂ hθ₂, hc1⟩,
      sub_eq_zero.mp hd0⟩

/-- Necessity of `WuCond1 (-1) η₂ θ₂` from the asymptotic right generalised Ward identity
$\sum_\nu \Pi^{(f)}_{\mu\nu}(p) p^\nu \to 0$. -/
theorem wuCond1_neg_one_of_vacPolFermionReg_ward_right {η₂ θ₂ η₀ : ℝ → ℝ}
    (hη₂ : IsRegulator η₂) (hθ₂ : IsRegulator θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ} (hp0 : p ≠ 0)
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p)
    (hward : ∀ μ : Fin 4, Tendsto
      (fun Λ : ℝ ↦ ∑ ν : Fin 4, vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν * (p ν : ℂ))
      atTop (𝓝 0)) :
    WuCond1 (-1) η₂ θ₂ := by
  refine wuCond1_neg_one_of_vacPolFermionReg_ward_left hη₂ hθ₂ hη₀ hm hp0 hp fun ν ↦ ?_
  exact (hward ν).congr' (Eventually.of_forall fun Λ ↦
    Finset.sum_congr rfl fun μ _ ↦ by rw [vacPolFermionReg_symm, mul_comm])

/-- Exact equivalence between the asymptotic left generalised Ward identity for
`vacPolFermionReg` and `WuCond1 (-1) η₂ θ₂` under subthreshold kinematics. -/
theorem vacPolFermionReg_ward_left_iff_wuCond1 {η₂ θ₂ η₀ : ℝ → ℝ}
    (hη₂ : IsRegulator η₂) (hθ₂ : IsRegulator θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ} (hp0 : p ≠ 0)
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) :
    (∀ ν : Fin 4, Tendsto
      (fun Λ : ℝ ↦ ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν)
      atTop (𝓝 0)) ↔ WuCond1 (-1) η₂ θ₂ :=
  ⟨wuCond1_neg_one_of_vacPolFermionReg_ward_left hη₂ hθ₂ hη₀ hm hp0 hp,
    fun hwu ν ↦ vacPolFermionReg_ward_left hη₂ hθ₂ hη₀ hwu hm hp ν⟩

/-- Exact equivalence between the asymptotic right generalised Ward identity for
`vacPolFermionReg` and `WuCond1 (-1) η₂ θ₂` under subthreshold kinematics. -/
theorem vacPolFermionReg_ward_right_iff_wuCond1 {η₂ θ₂ η₀ : ℝ → ℝ}
    (hη₂ : IsRegulator η₂) (hθ₂ : IsRegulator θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ} (hp0 : p ≠ 0)
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) :
    (∀ μ : Fin 4, Tendsto
      (fun Λ : ℝ ↦ ∑ ν : Fin 4, vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν * (p ν : ℂ))
      atTop (𝓝 0)) ↔ WuCond1 (-1) η₂ θ₂ :=
  ⟨wuCond1_neg_one_of_vacPolFermionReg_ward_right hη₂ hθ₂ hη₀ hm hp0 hp,
    fun hwu μ ↦ vacPolFermionReg_ward_right hη₂ hθ₂ hη₀ hwu hm hp μ⟩

/-- Exact equivalence between the asymptotic left and right generalised Ward identities for
`vacPolFermionReg` and `WuCond1 (-1) η₂ θ₂` under subthreshold kinematics. -/
theorem vacPolFermionReg_ward_iff_wuCond1 {η₂ θ₂ η₀ : ℝ → ℝ}
    (hη₂ : IsRegulator η₂) (hθ₂ : IsRegulator θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ} (hp0 : p ≠ 0)
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) :
    ((∀ ν : Fin 4, Tendsto
        (fun Λ : ℝ ↦ ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν)
        atTop (𝓝 0)) ∧
      (∀ μ : Fin 4, Tendsto
        (fun Λ : ℝ ↦ ∑ ν : Fin 4, vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν * (p ν : ℂ))
        atTop (𝓝 0))) ↔ WuCond1 (-1) η₂ θ₂ :=
  ⟨fun h ↦ wuCond1_neg_one_of_vacPolFermionReg_ward_left hη₂ hθ₂ hη₀ hm hp0 hp h.1,
    fun hwu ↦ ⟨fun ν ↦ vacPolFermionReg_ward_left hη₂ hθ₂ hη₀ hwu hm hp ν,
      fun μ ↦ vacPolFermionReg_ward_right hη₂ hθ₂ hη₀ hwu hm hp μ⟩⟩

end ConverseWard

/-! ### 2. Full Color-and-Coupling Prefactor Vacuum Polarisation (line 597) -/

section FullPrefactor

/-- Regularized fermion vacuum polarisation tensor (line 603) with the full color
and gauge-coupling prefactor $-4 N_f g^2 C_2 \delta^{ab}$ from line 597. -/
noncomputable def vacPolFermionFullReg {ι : Type*} [DecidableEq ι]
    (Nf g C2 : ℝ) (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ) (a b : ι)
    (μ ν : Fin 4) : ℂ :=
  if a = b then ((-4 * Nf * g ^ 2 * C2 : ℝ) : ℂ) * vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν else 0

theorem vacPolFermionFullReg_def {ι : Type*} [DecidableEq ι] :
    @vacPolFermionFullReg ι _ = fun (Nf g C2 : ℝ) (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ)
      (a b : ι) (μ ν : Fin 4) ↦
      if a = b then ((-4 * Nf * g ^ 2 * C2 : ℝ) : ℂ) * vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν
      else 0 := by rfl

@[simp] theorem vacPolFermionFullReg_apply {ι : Type*} [DecidableEq ι]
    (Nf g C2 : ℝ) (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ) (a b : ι)
    (μ ν : Fin 4) :
    vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b μ ν =
      if a = b then ((-4 * Nf * g ^ 2 * C2 : ℝ) : ℂ) * vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν
      else 0 := by rfl

theorem vacPolFermionFullReg_symm {ι : Type*} [DecidableEq ι]
    (Nf g C2 : ℝ) (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ) (a b : ι) (μ ν : Fin 4) :
    vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b μ ν =
      vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b ν μ := by
  simp only [vacPolFermionFullReg_apply]
  split_ifs
  · rw [vacPolFermionReg_symm]
  · rfl

/-- Asymptotic left generalised Ward identity for `vacPolFermionFullReg` under `WuCond1 (-1)`. -/
theorem vacPolFermionFullReg_ward_left {ι : Type*} [DecidableEq ι]
    (Nf g C2 : ℝ) {η₂ θ₂ η₀ : ℝ → ℝ}
    (hη₂ : IsRegulator η₂) (hθ₂ : IsRegulator θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    (hwu : WuCond1 (-1) η₂ θ₂) {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ}
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) (a b : ι) (ν : Fin 4) :
    Tendsto (fun Λ : ℝ ↦
      ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b μ ν)
      atTop (𝓝 0) := by
  by_cases hab : a = b
  · subst hab
    have hconst : (fun Λ : ℝ ↦
        ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a a μ ν) =
        fun Λ ↦ ((-4 * Nf * g ^ 2 * C2 : ℝ) : ℂ) *
          ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν := by
      funext Λ
      simp only [vacPolFermionFullReg_apply, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ by ring
    rw [hconst]
    simpa only [mul_zero] using (vacPolFermionReg_ward_left hη₂ hθ₂ hη₀ hwu hm hp ν).const_mul _
  · simp only [vacPolFermionFullReg_apply, hab, ↓reduceIte, mul_zero, Finset.sum_const_zero,
      tendsto_const_nhds]

/-- Asymptotic right generalised Ward identity for `vacPolFermionFullReg` under `WuCond1 (-1)`. -/
theorem vacPolFermionFullReg_ward_right {ι : Type*} [DecidableEq ι]
    (Nf g C2 : ℝ) {η₂ θ₂ η₀ : ℝ → ℝ}
    (hη₂ : IsRegulator η₂) (hθ₂ : IsRegulator θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    (hwu : WuCond1 (-1) η₂ θ₂) {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ}
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) (a b : ι) (μ : Fin 4) :
    Tendsto (fun Λ : ℝ ↦
      ∑ ν : Fin 4, vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b μ ν * (p ν : ℂ))
      atTop (𝓝 0) := by
  have heq : (fun Λ : ℝ ↦
      ∑ ν : Fin 4, vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b μ ν * (p ν : ℂ)) =
      fun Λ ↦ ∑ ν : Fin 4, (p ν : ℂ) * vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b ν μ := by
    funext Λ
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [vacPolFermionFullReg_symm, mul_comm]
  rw [heq]
  exact vacPolFermionFullReg_ward_left Nf g C2 hη₂ hθ₂ hη₀ hwu hm hp a b μ

/-- Necessity of `WuCond1 (-1) η₂ θ₂` from the asymptotic left generalised Ward identity for
the full-prefactor vacuum polarisation `vacPolFermionFullReg`. -/
theorem wuCond1_neg_one_of_vacPolFermionFullReg_ward_left {ι : Type*} [DecidableEq ι] [Nonempty ι]
    {Nf g C2 : ℝ} (hNf : Nf ≠ 0) (hg : g ≠ 0) (hC2 : C2 ≠ 0)
    {η₂ θ₂ η₀ : ℝ → ℝ} (hη₂ : IsRegulator η₂) (hθ₂ : IsRegulator θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ} (hp0 : p ≠ 0)
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p)
    (hward : ∀ (a b : ι) (ν : Fin 4), Tendsto (fun Λ : ℝ ↦
      ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b μ ν)
      atTop (𝓝 0)) :
    WuCond1 (-1) η₂ θ₂ := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  let c : ℂ := ((-4 * Nf * g ^ 2 * C2 : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hNf) (pow_ne_zero 2 hg)) hC2)
  refine wuCond1_neg_one_of_vacPolFermionReg_ward_left hη₂ hθ₂ hη₀ hm hp0 hp fun ν ↦ ?_
  have hdiag : Tendsto (fun Λ : ℝ ↦
      c * ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν) atTop (𝓝 0) := by
    refine (hward a a ν).congr fun Λ ↦ ?_
    simp only [vacPolFermionFullReg_apply, ↓reduceIte, Finset.mul_sum, c]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  simpa [hc] using hdiag.const_mul c⁻¹

/-- Necessity of `WuCond1 (-1) η₂ θ₂` from the asymptotic right generalised Ward identity for
the full-prefactor vacuum polarisation `vacPolFermionFullReg`. -/
theorem wuCond1_neg_one_of_vacPolFermionFullReg_ward_right {ι : Type*} [DecidableEq ι] [Nonempty ι]
    {Nf g C2 : ℝ} (hNf : Nf ≠ 0) (hg : g ≠ 0) (hC2 : C2 ≠ 0)
    {η₂ θ₂ η₀ : ℝ → ℝ} (hη₂ : IsRegulator η₂) (hθ₂ : IsRegulator θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ} (hp0 : p ≠ 0)
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p)
    (hward : ∀ (a b : ι) (μ : Fin 4), Tendsto (fun Λ : ℝ ↦
      ∑ ν : Fin 4, vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b μ ν * (p ν : ℂ))
      atTop (𝓝 0)) :
    WuCond1 (-1) η₂ θ₂ := by
  refine wuCond1_neg_one_of_vacPolFermionFullReg_ward_left (ι := ι)
    hNf hg hC2 hη₂ hθ₂ hη₀ hm hp0 hp fun a b ν ↦ ?_
  exact (hward a b ν).congr' (Eventually.of_forall fun Λ ↦
    Finset.sum_congr rfl fun μ _ ↦ by rw [vacPolFermionFullReg_symm, mul_comm])

/-- Exact equivalence between the asymptotic left generalised Ward identity for
`vacPolFermionFullReg` and `WuCond1 (-1) η₂ θ₂`. -/
theorem vacPolFermionFullReg_ward_left_iff_wuCond1 {ι : Type*} [DecidableEq ι] [Nonempty ι]
    {Nf g C2 : ℝ} (hNf : Nf ≠ 0) (hg : g ≠ 0) (hC2 : C2 ≠ 0)
    {η₂ θ₂ η₀ : ℝ → ℝ} (hη₂ : IsRegulator η₂) (hθ₂ : IsRegulator θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ} (hp0 : p ≠ 0)
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) :
    (∀ (a b : ι) (ν : Fin 4), Tendsto (fun Λ : ℝ ↦
      ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b μ ν)
      atTop (𝓝 0)) ↔ WuCond1 (-1) η₂ θ₂ :=
  ⟨wuCond1_neg_one_of_vacPolFermionFullReg_ward_left hNf hg hC2 hη₂ hθ₂ hη₀ hm hp0 hp,
    fun hwu a b ν ↦ vacPolFermionFullReg_ward_left Nf g C2 hη₂ hθ₂ hη₀ hwu hm hp a b ν⟩

/-- Exact equivalence between the asymptotic right generalised Ward identity for
`vacPolFermionFullReg` and `WuCond1 (-1) η₂ θ₂`. -/
theorem vacPolFermionFullReg_ward_right_iff_wuCond1 {ι : Type*} [DecidableEq ι] [Nonempty ι]
    {Nf g C2 : ℝ} (hNf : Nf ≠ 0) (hg : g ≠ 0) (hC2 : C2 ≠ 0)
    {η₂ θ₂ η₀ : ℝ → ℝ} (hη₂ : IsRegulator η₂) (hθ₂ : IsRegulator θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ} (hp0 : p ≠ 0)
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) :
    (∀ (a b : ι) (μ : Fin 4), Tendsto (fun Λ : ℝ ↦
      ∑ ν : Fin 4, vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b μ ν * (p ν : ℂ))
      atTop (𝓝 0)) ↔ WuCond1 (-1) η₂ θ₂ :=
  ⟨wuCond1_neg_one_of_vacPolFermionFullReg_ward_right hNf hg hC2 hη₂ hθ₂ hη₀ hm hp0 hp,
    fun hwu a b μ ↦ vacPolFermionFullReg_ward_right Nf g C2 hη₂ hθ₂ hη₀ hwu hm hp a b μ⟩

/-- Exact equivalence between the asymptotic left and right generalised Ward identities for the
full-prefactor vacuum polarisation `vacPolFermionFullReg` and `WuCond1 (-1) η₂ θ₂`. -/
theorem vacPolFermionFullReg_ward_iff_wuCond1 {ι : Type*} [DecidableEq ι] [Nonempty ι]
    {Nf g C2 : ℝ} (hNf : Nf ≠ 0) (hg : g ≠ 0) (hC2 : C2 ≠ 0)
    {η₂ θ₂ η₀ : ℝ → ℝ} (hη₂ : IsRegulator η₂) (hθ₂ : IsRegulator θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ} (hp0 : p ≠ 0)
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) :
    ((∀ (a b : ι) (ν : Fin 4), Tendsto (fun Λ : ℝ ↦
        ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b μ ν)
        atTop (𝓝 0)) ∧
      (∀ (a b : ι) (μ : Fin 4), Tendsto (fun Λ : ℝ ↦
        ∑ ν : Fin 4, vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b μ ν * (p ν : ℂ))
        atTop (𝓝 0))) ↔ WuCond1 (-1) η₂ θ₂ :=
  ⟨fun h ↦ wuCond1_neg_one_of_vacPolFermionFullReg_ward_left hNf hg hC2 hη₂ hθ₂ hη₀ hm hp0 hp h.1,
    fun hwu ↦ ⟨fun a b ν ↦ vacPolFermionFullReg_ward_left Nf g C2 hη₂ hθ₂ hη₀ hwu hm hp a b ν,
      fun a b μ ↦ vacPolFermionFullReg_ward_right Nf g C2 hη₂ hθ₂ hη₀ hwu hm hp a b μ⟩⟩

/-- Non-vacuity witness for the full-prefactor generalised Ward identities and equivalence
`vacPolFermionFullReg_ward_iff_wuCond1`. -/
theorem exists_vacPolFermionFullReg_ward :
    ∃ (η₂ θ₂ η₀ : ℝ → ℝ) (Nf g C2 m : ℝ) (p : Fin 4 → ℝ),
      IsRegulator η₂ ∧ IsRegulator θ₂ ∧ IsRegulator η₀ ∧
        Nf ≠ 0 ∧ g ≠ 0 ∧ C2 ≠ 0 ∧ m ≠ 0 ∧ p ≠ 0 ∧ 0 ≤ PseudoEuclidean.minkowskiInner p p ∧
        WuCond1 (-1) η₂ θ₂ ∧
        (∀ (a b : Fin 8) (ν : Fin 4), Tendsto (fun Λ : ℝ ↦
          ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b μ ν)
          atTop (𝓝 0)) ∧
        (∀ (a b : Fin 8) (μ : Fin 4), Tendsto (fun Λ : ℝ ↦
          ∑ ν : Fin 4, vacPolFermionFullReg Nf g C2 η₂ θ₂ η₀ Λ m p a b μ ν * (p ν : ℂ))
          atTop (𝓝 0)) := by
  obtain ⟨η₁, hη₁⟩ := exists_isEnhancedOrder_one
  obtain ⟨hreg, _⟩ := (isEnhancedOrder_iff 1 η₁).mp hη₁
  let θ₂ := rescaledRegulator η₁ (Real.exp (-1 / 4))
  have hθ₂ : IsRegulator θ₂ := isRegulator_rescaledRegulator hreg (Real.exp_pos _)
  have hwu : WuCond1 (-1) η₁ θ₂ := wuCond1_rescaledSolution hη₁ (-1) le_rfl
  let p : Fin 4 → ℝ := ![0, 1, 0, 0]
  have hp0 : 0 < 1 ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p := by
    simp [PseudoEuclidean.minkowskiInner_apply, p]; norm_num
  exact ⟨η₁, θ₂, η₁, 1, 1, 1 / 2, 1, p, hreg, hθ₂, hreg, one_ne_zero, one_ne_zero,
    by norm_num, one_ne_zero, fun h ↦ by simpa [p] using congrFun h 1,
    by simp [PseudoEuclidean.minkowskiInner_apply, p], hwu,
    fun a b ν ↦ vacPolFermionFullReg_ward_left 1 1 (1 / 2) hreg hθ₂ hreg.isHalfLineSchwartz
      hwu one_ne_zero hp0 a b ν,
    fun a b μ ↦ vacPolFermionFullReg_ward_right 1 1 (1 / 2) hreg hθ₂ hreg.isHalfLineSchwartz
      hwu one_ne_zero hp0 a b μ⟩

end FullPrefactor

end Papers.arxiv_2401_10981
