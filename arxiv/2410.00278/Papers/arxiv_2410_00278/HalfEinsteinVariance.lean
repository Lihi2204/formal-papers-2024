module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorios Pavliotis, Renato Spacek, Gabriel
   Stoltz, Urbain Vaes, "Neural network approaches for variance reduction in fluctuation
   formulas", arXiv:2410.00278, https://arxiv.org/abs/2410.00278. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00278.HalfEinsteinMartingaleVar

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Covariance

/-!
# Asymptotic Variance of the Generalized Half-Einstein Estimator (Proposition 2.6)

Remainder $L^2(\mathbf{P})$ bounds ($\mathbf{E}[|R_{T, 1}|^2] = \mathcal{O}(T)$,
$\mathbf{E}[|R_{T, 2}|^2] = \mathcal{O}(T^3)$) and the complete proof of Proposition 2.6
(`\label{prop:var_standard_HE}`) for `heSingle` and $K$-replica `heEstimator` under standard
Lean axioms, both in general-$w(0)$ $C^2([0, 1])$ form and for $w(0) = 1$.

## Source correspondence

* `main.tex` (`arXiv:2410.00278v2`), Section 2, Proposition 2.6 (`\label{prop:var_standard_HE}`,
  `\eqref{eq:HE_var_prop_statement_unif}`, `\eqref{eq:HE_var_prop_statement_asym}`,
  `\eqref{eq:Eterm_eq1}`, lines 800–821 and 1053–1137).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability TauCeti.Semigroups
open scoped NNReal ENNReal Topology

section Remainders

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma integrable_pow_four_of_memLp_four
    {α : Type*} [MeasurableSpace α] {ν : Measure α} {u : α → ℝ} (hu : MemLp u 4 ν) :
    Integrable (fun x ↦ (u x) ^ 4) ν :=
  (integrable_pow_four_iff_memLp_four hu.aestronglyMeasurable).mpr hu

private lemma memLp_two_and_integral_sq_le_three_sum
    {α : Type*} [MeasurableSpace α] {ν : Measure α} {u v r : α → ℝ}
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) (hr : MemLp r 2 ν) :
    MemLp (fun x ↦ u x + v x - r x) 2 ν ∧
      ∫ x, (u x + v x - r x) ^ 2 ∂ν ≤
        3 * ∫ x, (u x) ^ 2 ∂ν + 3 * ∫ x, (v x) ^ 2 ∂ν + 3 * ∫ x, (r x) ^ 2 ∂ν := by
  have hm := (hu.add hv).sub hr
  refine ⟨hm, ?_⟩
  have hle : ∫ x, (u x + v x - r x) ^ 2 ∂ν ≤
      ∫ x, (3 * (u x) ^ 2 + 3 * (v x) ^ 2 + 3 * (r x) ^ 2) ∂ν :=
    integral_mono hm.integrable_sq
      (((hu.integrable_sq.const_mul 3).add (hv.integrable_sq.const_mul 3)).add
        (hr.integrable_sq.const_mul 3))
      fun x ↦ by nlinarith [sq_nonneg (u x - v x), sq_nonneg (v x + r x), sq_nonneg (u x + r x)]
  have ha := integral_add ((hu.integrable_sq.const_mul 3).add (hv.integrable_sq.const_mul 3))
    (hr.integrable_sq.const_mul 3)
  have hb := integral_add (hu.integrable_sq.const_mul 3) (hv.integrable_sq.const_mul 3)
  simp only [Pi.add_apply, integral_const_mul] at ha hb
  linarith

private lemma sq_covariance_le_variance_mul_variance [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (covariance X Y P) ^ 2 ≤ variance X P * variance Y P := by
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * variance X P + 2 * t * covariance X Y P + variance Y P := by
    have hnn : 0 ≤ variance (t • X + Y) P := variance_nonneg _ P
    rw [variance_add (hX.const_smul t) hY, variance_smul, covariance_smul_left] at hnn
    simpa [smul_eq_mul, mul_assoc] using hnn
  by_cases ha : variance X P = 0
  · have hb : covariance X Y P = 0 := by
      by_contra hne
      have hq := hquad (-(variance Y P + 1) / (2 * covariance X Y P))
      rw [ha, mul_zero, zero_add,
        show 2 * (-(variance Y P + 1) / (2 * covariance X Y P)) * covariance X Y P =
          -(variance Y P + 1) by field_simp [hne]] at hq
      linarith
    simp [ha, hb]
  · have hapos : 0 < variance X P := lt_of_le_of_ne (variance_nonneg X P) (Ne.symm ha)
    have hmul := mul_nonneg hapos.le (hquad (-covariance X Y P / variance X P))
    have hident : variance X P *
        ((-covariance X Y P / variance X P) ^ 2 * variance X P +
          2 * (-covariance X Y P / variance X P) * covariance X Y P + variance Y P) =
        variance X P * variance Y P - (covariance X Y P) ^ 2 := by field_simp [ha]; ring
    linarith

private lemma tendsto_variance_add_of_tendsto_zero [IsProbabilityMeasure P]
    {A B : ℝ → Ω → ℝ} {V : ℝ}
    (hmem : ∀ᶠ T : ℝ in atTop, MemLp (A T) 2 P ∧ MemLp (B T) 2 P)
    (hA : Tendsto (fun T ↦ variance (A T) P) atTop (𝓝 0))
    (hB : Tendsto (fun T ↦ variance (B T) P) atTop (𝓝 V)) :
    Tendsto (fun T ↦ variance (A T + B T) P) atTop (𝓝 V) := by
  have hcov : Tendsto (fun T ↦ covariance (A T) (B T) P) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hA.mul hB).sqrt) (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hmem] with T ⟨hmA, hmB⟩
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (sq_covariance_le_variance_mul_variance hmA hmB)).trans_eq
      (Real.sqrt_mul (variance_nonneg _ _) _)
  refine (show Tendsto (fun T ↦ variance (A T) P + 2 * covariance (A T) (B T) P +
      variance (B T) P) atTop (𝓝 V) by simpa using (hA.add (hcov.const_mul 2)).add hB).congr' ?_
  filter_upwards [hmem] with T ⟨hmA, hmB⟩
  exact (variance_add hmA hmB).symm

/-- Uniform $L^2(\mathbf{P})$ membership and $\mathcal{O}(T^{-1})$ decay of the squared
first-order remainder $T^{-1} R_{T, 1}$ (`heRemA`). -/
theorem exists_bound_inv_mul_heRemA
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1)) :
    ∃ C_A1 ≥ 0, ∀ {T : ℝ}, 0 < T →
      MemLp (fun ω ↦ T⁻¹ * heRemA D hdec hf hg w T ω) 2 P ∧
        ∫ ω, (T⁻¹ * heRemA D hdec hf hg w T ω) ^ 2 ∂P ≤ C_A1 * (T⁻¹ + (T ^ 2)⁻¹) := by
  have := D.isProbabilityMeasure
  let F := D.poissonSol hdec hf.to_two
  let G := D.poissonSol hdec hg.to_two
  let Ff : 𝒳 → ℝ := (F : Lp ℝ 2 μ)
  let Gf : 𝒳 → ℝ := (G : Lp ℝ 2 μ)
  have hFf_m : Measurable Ff := (Lp.stronglyMeasurable _).measurable
  have hGf_m : Measurable Gf := (Lp.stronglyMeasurable _).measurable
  obtain ⟨M₀, hM₀, hw_bdd⟩ := exists_nonneg_bound_Icc hw.continuousOn
  have hw_Icc : ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ M₀ := fun x hx ↦ clampUnit_eq_of_mem hx ▸ hw_bdd x
  let C1a : ℝ := 12 * M₀ ^ 2 * Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ)
  let C1b : ℝ := 18 * M₀ ^ 2 * Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) *
    Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ) +
    12 * M₀ ^ 2 * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) * Real.sqrt (∫ x, (D.chi G x) ^ 2 ∂μ)
  let C_A1 : ℝ := max C1a C1b
  refine ⟨C_A1, le_max_of_le_left (by positivity), fun {T} hT ↦ ?_⟩
  let T₀ : ℝ≥0 := T.toNNReal
  have hT₀ : (T₀ : ℝ) = T := Real.coe_toNNReal T hT.le
  have hGT_4 : MemLp (fun ω ↦ Gf (D.traj T₀ ω)) 4 P := (D.hasLaw_traj T₀).memLp_comp hG_L4
  have hFT_4 : MemLp (fun ω ↦ Ff (D.traj T₀ ω)) 4 P := (D.hasLaw_traj T₀).memLp_comp hF_L4
  have hF0_4 : MemLp (fun ω ↦ Ff (D.traj 0 ω)) 4 P := (D.hasLaw_traj 0).memLp_comp hF_L4
  have hG4_eq : ∫ ω, (Gf (D.traj T₀ ω)) ^ 4 ∂P = ∫ x, (Gf x) ^ 4 ∂μ :=
    (D.hasLaw_traj T₀).integral_comp (hGf_m.pow_const 4).aestronglyMeasurable
  have hFT4_eq : ∫ ω, (Ff (D.traj T₀ ω)) ^ 4 ∂P = ∫ x, (Ff x) ^ 4 ∂μ :=
    (D.hasLaw_traj T₀).integral_comp (hFf_m.pow_const 4).aestronglyMeasurable
  have hF04_eq : ∫ ω, (Ff (D.traj 0 ω)) ^ 4 ∂P = ∫ x, (Ff x) ^ 4 ∂μ :=
    (D.hasLaw_traj 0).integral_comp (hFf_m.pow_const 4).aestronglyMeasurable
  let A1 : Ω → ℝ := fun ω ↦
    T⁻¹ * (Gf (D.traj T₀ ω) * (w 0 * Ff (D.traj T₀ ω) - w 1 * Ff (D.traj 0 ω)))
  let A2 : Ω → ℝ := fun ω ↦
    T⁻¹ * (Gf (D.traj T₀ ω) * heMartingaleInner D hdec hf w T T₀ ω)
  let H_A : ℝ≥0 → Ω → ℝ := fun t ω' ↦ if (t : ℝ) ≤ T then
    w 0 * Ff (D.traj t ω') - w ((t : ℝ) / T) * Ff (D.traj 0 ω') else 0
  let A3 : Ω → ℝ := fun ω ↦ T⁻¹ * indepMultiIto D.isFilteredIndepPreBrownian
    (fun k t ω' ↦ H_A t ω' * (D.diffGrad G k) (D.traj t ω')) T₀ ω
  have hA1_mem : MemLp A1 2 P :=
    (memLp_two_mul_of_memLp_four hGT_4 ((hFT_4.const_mul (w 0)).sub
      (hF0_4.const_mul (w 1)))).const_mul T⁻¹
  have hN_mem4 : MemLp (heMartingaleInner D hdec hf w T T₀) 4 P :=
    memLp_four_heMartingaleInner D hdec hf hchiF hw.continuousOn hT hT₀.le
  have hA2_mem : MemLp A2 2 P := (memLp_two_mul_of_memLp_four hGT_4 hN_mem4).const_mul T⁻¹
  have hHA_bi : ∀ k, BrownianIntegrable ℱ P
      (fun t ω' ↦ H_A t ω' * (D.diffGrad G k) (D.traj t ω')) :=
    brownianIntegrable_heRemA D hdec hf hg hF_L4 hchiG hw.continuousOn hT
  have hA3_mem : MemLp A3 2 P :=
    (D.isFilteredIndepPreBrownian.memLp_indepMultiIto D.ae_continuous_W hHA_bi T₀).const_mul T⁻¹
  have hw0_le : |w 0| ≤ M₀ := hw_Icc 0 ⟨le_rfl, zero_le_one⟩
  have hw1_le : |w 1| ≤ M₀ := hw_Icc 1 ⟨zero_le_one, le_rfl⟩
  have hA1_sq : ∫ ω, (A1 ω) ^ 2 ∂P ≤ (C1a / 3) * (T ^ 2)⁻¹ := by
    have hdiff4_le : ∫ ω, (w 0 * Ff (D.traj T₀ ω) - w 1 * Ff (D.traj 0 ω)) ^ 4 ∂P ≤
        16 * M₀ ^ 4 * ∫ x, (Ff x) ^ 4 ∂μ := by
      have hsub := ((hFT_4.const_mul (w 0)).sub (hF0_4.const_mul (w 1)))
      have hdom := ((integrable_pow_four_of_memLp_four hFT_4).const_mul (8 * M₀ ^ 4)).add
        ((integrable_pow_four_of_memLp_four hF0_4).const_mul (8 * M₀ ^ 4))
      refine (integral_mono (integrable_pow_four_of_memLp_four hsub) hdom fun ω ↦ ?_).trans_eq ?_
      · set u := w 0 * Ff (D.traj T₀ ω); set v := w 1 * Ff (D.traj 0 ω)
        have h1 : (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u + v)]
        have h2 : (u - v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
          have hsq := mul_self_le_mul_self (sq_nonneg _) h1
          nlinarith [sq_nonneg (u ^ 2 - v ^ 2),
            show (u - v) ^ 2 * (u - v) ^ 2 = (u - v) ^ 4 by ring]
        have hu4 : u ^ 4 ≤ M₀ ^ 4 * (Ff (D.traj T₀ ω)) ^ 4 := by
          rw [show u ^ 4 = |w 0| ^ 4 * (Ff (D.traj T₀ ω)) ^ 4 by
            dsimp only [u]; rw [mul_pow, show (w 0) ^ 4 = |w 0| ^ 4 by
              rw [show |w 0| ^ 4 = (|w 0| ^ 2) ^ 2 by ring, sq_abs]; ring]]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) hw0_le 4) (by positivity)
        have hv4 : v ^ 4 ≤ M₀ ^ 4 * (Ff (D.traj 0 ω)) ^ 4 := by
          rw [show v ^ 4 = |w 1| ^ 4 * (Ff (D.traj 0 ω)) ^ 4 by
            dsimp only [v]; rw [mul_pow, show (w 1) ^ 4 = |w 1| ^ 4 by
              rw [show |w 1| ^ 4 = (|w 1| ^ 2) ^ 2 by ring, sq_abs]; ring]]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) hw1_le 4) (by positivity)
        dsimp only [Pi.add_apply, Pi.sub_apply]
        change (u - v) ^ 4 ≤ 8 * M₀ ^ 4 * Ff (D.traj T₀ ω) ^ 4 + 8 * M₀ ^ 4 * Ff (D.traj 0 ω) ^ 4
        linarith [h2, hu4, hv4]
      · have hsum := integral_add ((integrable_pow_four_of_memLp_four hFT_4).const_mul (8 * M₀ ^ 4))
          ((integrable_pow_four_of_memLp_four hF0_4).const_mul (8 * M₀ ^ 4))
        simp only [integral_const_mul] at hsum
        simp only [Pi.add_apply]; rw [hsum, hFT4_eq, hF04_eq]; ring
    have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt
      (memLp_sq_of_memLp_four hGT_4)
      (memLp_sq_of_memLp_four ((hFT_4.const_mul (w 0)).sub (hF0_4.const_mul (w 1)))))
    simp only [Pi.sub_apply] at hcs
    simp_rw [A1, mul_pow, integral_const_mul, inv_pow, mul_comm (C1a / 3) ((T ^ 2)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine hcs.trans ?_
    have hsq_eq1 : Real.sqrt (∫ ω, ((Gf (D.traj T₀ ω)) ^ 2) ^ 2 ∂P) =
        Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) := by
      rw [← hG4_eq]; congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    have hsq_eq2 : Real.sqrt (∫ ω, ((w 0 * Ff (D.traj T₀ ω) - w 1 * Ff (D.traj 0 ω)) ^ 2) ^ 2 ∂P) ≤
        4 * M₀ ^ 2 * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) := by
      have hrt : Real.sqrt (16 * M₀ ^ 4 * ∫ x, (Ff x) ^ 4 ∂μ) =
          4 * M₀ ^ 2 * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) := by
        rw [Real.sqrt_mul (by positivity),
          show 16 * M₀ ^ 4 = (4 * M₀ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      exact (Real.sqrt_le_sqrt (le_of_eq_of_le (integral_congr_ae (.of_forall fun _ ↦ by ring))
        hdiff4_le)).trans_eq hrt
    rw [hsq_eq1]
    exact (mul_le_mul_of_nonneg_left hsq_eq2 (Real.sqrt_nonneg (∫ x, (Gf x) ^ 4 ∂μ))).trans_eq
      (by dsimp only [C1a]; ring)
  have hA2_sq : ∫ ω, (A2 ω) ^ 2 ∂P ≤
      (6 * M₀ ^ 2 * Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) * Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ)) *
        T⁻¹ := by
    have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt
      (memLp_sq_of_memLp_four hGT_4) (memLp_sq_of_memLp_four hN_mem4))
    have hN4 := integral_pow_four_heMartingaleInner_le D hdec hf hchiF hw.continuousOn hM₀ hw_Icc
      hT hT₀.le
    rw [hT₀] at hN4
    have hrt : Real.sqrt (∫ ω, ((heMartingaleInner D hdec hf w T T₀ ω) ^ 2) ^ 2 ∂P) ≤
        6 * M₀ ^ 2 * T * Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ) := by
      have h1 : Real.sqrt (36 * M₀ ^ 4 * T ^ 2 * ∫ x, (D.chi F x) ^ 2 ∂μ) =
          6 * M₀ ^ 2 * T * Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ) := by
        rw [Real.sqrt_mul (by positivity),
          show 36 * M₀ ^ 4 * T ^ 2 = (6 * M₀ ^ 2 * T) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      exact (Real.sqrt_le_sqrt (le_of_eq_of_le (integral_congr_ae (.of_forall fun _ ↦ by ring))
        hN4)).trans_eq h1
    have hsq1 : Real.sqrt (∫ ω, ((Gf (D.traj T₀ ω)) ^ 2) ^ 2 ∂P) =
        Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) := by
      rw [← hG4_eq]; congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    simp_rw [A2, mul_pow, integral_const_mul, inv_pow]
    have hinner : ∫ ω, (Gf (D.traj T₀ ω) * heMartingaleInner D hdec hf w T T₀ ω) ^ 2 ∂P ≤
        6 * M₀ ^ 2 * T * Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) * Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ) := by
      rw [integral_congr_ae (.of_forall fun _ ↦ mul_pow _ _ 2)]
      exact hcs.trans (by
        rw [hsq1]
        exact (mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg (∫ x, (Gf x) ^ 4 ∂μ))).trans_eq
          (by ring))
    refine (mul_le_mul_of_nonneg_left (le_of_eq_of_le (integral_congr_ae (.of_forall fun _ ↦
      (mul_pow _ _ 2).symm)) hinner) (inv_nonneg.mpr (sq_nonneg T))).trans_eq ?_
    rw [show (T ^ 2)⁻¹ * (6 * M₀ ^ 2 * T * Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) *
        Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ)) =
      (6 * M₀ ^ 2 * Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) * Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ)) *
        ((T ^ 2)⁻¹ * T) by ring,
      show (T ^ 2)⁻¹ * T = T⁻¹ by field_simp [hT.ne']]
  have hA3_sq : ∫ ω, (A3 ω) ^ 2 ∂P ≤
      (4 * M₀ ^ 2 * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) * Real.sqrt (∫ x, (D.chi G x) ^ 2 ∂μ)) *
        T⁻¹ := by
    let Cslice : ℝ :=
      4 * M₀ ^ 2 * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) * Real.sqrt (∫ x, (D.chi G x) ^ 2 ∂μ)
    have hchi2_eq (s : ℝ≥0) : Real.sqrt (∫ ω, ((D.chi G (D.traj s ω)) ^ 2) ∂P) =
        Real.sqrt (∫ x, (D.chi G x) ^ 2 ∂μ) := by
      congr 1; exact (D.hasLaw_traj s).integral_comp
        ((D.measurable_chi G).pow_const 2).aestronglyMeasurable
    have hito_le := integral_sq_indepMultiIto_mul_diffGrad_le D G hHA_bi T₀ (φ := fun _ ↦ Cslice)
      (integrableOn_const (by simp : nnvolume (Ioc 0 T₀) ≠ ∞)) fun s hs ↦ by
        have hsT : (s : ℝ) ≤ T := hT₀ ▸ NNReal.coe_le_coe.mpr hs.2
        have hws : |w ((s : ℝ) / T)| ≤ M₀ := hw_Icc _ ⟨div_nonneg s.coe_nonneg hT.le,
          (div_le_one hT).mpr hsT⟩
        have hFs_4 : MemLp (fun ω ↦ Ff (D.traj s ω)) 4 P := (D.hasLaw_traj s).memLp_comp hF_L4
        have hchi_s : MemLp (fun ω ↦ D.chi G (D.traj s ω)) 2 P :=
          (D.hasLaw_traj s).memLp_comp hchiG
        have hpt (ω : Ω) : (H_A s ω) ^ 2 * D.chi G (D.traj s ω) ≤
            2 * M₀ ^ 2 * (Ff (D.traj s ω)) ^ 2 * |D.chi G (D.traj s ω)| +
              2 * M₀ ^ 2 * (Ff (D.traj 0 ω)) ^ 2 * |D.chi G (D.traj s ω)| := by
          dsimp only [H_A]; simp only [hsT, ↓reduceIte]
          have h1 : (w 0 * Ff (D.traj s ω) - w ((s : ℝ) / T) * Ff (D.traj 0 ω)) ^ 2 ≤
              2 * M₀ ^ 2 * (Ff (D.traj s ω)) ^ 2 + 2 * M₀ ^ 2 * (Ff (D.traj 0 ω)) ^ 2 := by
            have h2 : (w 0 * Ff (D.traj s ω) - w ((s : ℝ) / T) * Ff (D.traj 0 ω)) ^ 2 ≤
                2 * (w 0 * Ff (D.traj s ω)) ^ 2 + 2 * (w ((s : ℝ) / T) * Ff (D.traj 0 ω)) ^ 2 := by
              nlinarith [sq_nonneg (w 0 * Ff (D.traj s ω) + w ((s : ℝ) / T) * Ff (D.traj 0 ω))]
            have hle1 : (w 0) ^ 2 ≤ M₀ ^ 2 :=
              sq_abs (w 0) ▸ pow_le_pow_left₀ (abs_nonneg _) hw0_le 2
            have hle2 : (w ((s : ℝ) / T)) ^ 2 ≤ M₀ ^ 2 :=
              sq_abs (w ((s : ℝ) / T)) ▸ pow_le_pow_left₀ (abs_nonneg _) hws 2
            rw [mul_pow, mul_pow] at h2
            linarith [mul_le_mul_of_nonneg_right hle1 (sq_nonneg (Ff (D.traj s ω))),
              mul_le_mul_of_nonneg_right hle2 (sq_nonneg (Ff (D.traj 0 ω)))]
          rw [abs_of_nonneg (D.chi_nonneg G _)]
          exact (mul_le_mul_of_nonneg_right h1 (D.chi_nonneg G _)).trans_eq (by ring)
        have hLH_int : Integrable (fun ω ↦ (H_A s ω) ^ 2 * D.chi G (D.traj s ω)) P :=
          ((memLp_sq_of_memLp_four ((hFs_4.const_mul (w 0)).sub
            (hF0_4.const_mul (w ((s : ℝ) / T))))).integrable_mul hchi_s).congr
            (.of_forall fun ω ↦ by
              dsimp only [H_A, Pi.sub_apply, Pi.mul_apply]
              simp only [hsT, ↓reduceIte])
        have hi_s : Integrable (fun ω ↦ 2 * M₀ ^ 2 * (Ff (D.traj s ω)) ^ 2 *
            |D.chi G (D.traj s ω)|) P :=
          ((memLp_sq_of_memLp_four hFs_4).const_mul (2 * M₀ ^ 2)).integrable_mul hchi_s.abs
        have hi_0 : Integrable (fun ω ↦ 2 * M₀ ^ 2 * (Ff (D.traj 0 ω)) ^ 2 *
            |D.chi G (D.traj s ω)|) P :=
          ((memLp_sq_of_memLp_four hF0_4).const_mul (2 * M₀ ^ 2)).integrable_mul hchi_s.abs
        have hsum_int : Integrable (fun ω ↦ 2 * M₀ ^ 2 * (Ff (D.traj s ω)) ^ 2 *
            |D.chi G (D.traj s ω)| + 2 * M₀ ^ 2 * (Ff (D.traj 0 ω)) ^ 2 *
            |D.chi G (D.traj s ω)|) P := hi_s.add hi_0
        have hmono : ∫ ω, (H_A s ω) ^ 2 * D.chi G (D.traj s ω) ∂P ≤
            2 * M₀ ^ 2 * ∫ ω, (Ff (D.traj s ω)) ^ 2 * |D.chi G (D.traj s ω)| ∂P +
              2 * M₀ ^ 2 * ∫ ω, (Ff (D.traj 0 ω)) ^ 2 * |D.chi G (D.traj s ω)| ∂P := by
          have h1 := (integral_mono hLH_int hsum_int hpt).trans_eq (integral_add hi_s hi_0)
          refine h1.trans_eq ?_
          congr 1 <;> rw [← integral_const_mul] <;>
            exact integral_congr_ae (.of_forall fun _ ↦ by ring)
        have hcs_s := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt
          (memLp_sq_of_memLp_four hFs_4) hchi_s.abs)
        have hcs_0 := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt
          (memLp_sq_of_memLp_four hF0_4) hchi_s.abs)
        have hFs4_eq : Real.sqrt (∫ ω, ((Ff (D.traj s ω)) ^ 2) ^ 2 ∂P) =
            Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) := by
          congr 1; simpa only [Function.comp_apply, show ∀ r : ℝ, (r ^ 2) ^ 2 = r ^ 4 from
            fun _ ↦ by ring] using (D.hasLaw_traj s).integral_comp
            (hFf_m.pow_const 4).aestronglyMeasurable
        have hF04_eq' : Real.sqrt (∫ ω, ((Ff (D.traj 0 ω)) ^ 2) ^ 2 ∂P) =
            Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) := by
          congr 1; simpa only [Function.comp_apply, show ∀ r : ℝ, (r ^ 2) ^ 2 = r ^ 4 from
            fun _ ↦ by ring] using (D.hasLaw_traj 0).integral_comp
            (hFf_m.pow_const 4).aestronglyMeasurable
        have hchi_abs_eq : Real.sqrt (∫ ω, (|D.chi G (D.traj s ω)|) ^ 2 ∂P) =
            Real.sqrt (∫ x, (D.chi G x) ^ 2 ∂μ) := by
          simp_rw [sq_abs]; exact hchi2_eq s
        simp only [Pi.abs_apply] at hcs_s hcs_0
        rw [hFs4_eq, hchi_abs_eq] at hcs_s; rw [hF04_eq', hchi_abs_eq] at hcs_0
        refine hmono.trans ((add_le_add (mul_le_mul_of_nonneg_left hcs_s (by positivity))
          (mul_le_mul_of_nonneg_left hcs_0 (by positivity))).trans_eq ?_)
        dsimp only [Cslice]; ring
    have hset_eq : ∫ _ in Ioc 0 T₀, Cslice ∂nnvolume = T * Cslice := by
      simp [smul_eq_mul, Measure.real, nnvolume_Ioc, hT₀]
    rw [hset_eq] at hito_le
    simp_rw [A3, mul_pow, integral_const_mul, inv_pow]
    refine (mul_le_mul_of_nonneg_left hito_le (by positivity)).trans_eq ?_
    rw [show (T ^ 2)⁻¹ * (T * Cslice) = Cslice * (T⁻¹ * T * T⁻¹) by ring,
      inv_mul_cancel₀ hT.ne', one_mul]
  obtain ⟨hsum_mem, hsum_le⟩ := memLp_two_and_integral_sq_le_three_sum hA1_mem hA2_mem.neg hA3_mem
  have heq_fn : (fun ω ↦ T⁻¹ * heRemA D hdec hf hg w T ω) = fun ω ↦ A1 ω + (-A2 ω) - A3 ω := by
    ext ω; dsimp only [A1, A2, A3, H_A]; rw [heRemA_apply]; ring
  simp only [Pi.neg_apply, neg_sq] at hsum_le
  refine ⟨heq_fn ▸ hsum_mem, ?_⟩
  simp_rw [congrFun heq_fn]
  refine hsum_le.trans ?_
  have ha : 3 * ∫ ω, (A1 ω) ^ 2 ∂P ≤ C_A1 * (T ^ 2)⁻¹ :=
    ((mul_le_mul_of_nonneg_left hA1_sq zero_le_three).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C1a C1b) (inv_nonneg.mpr (sq_nonneg T)))
  have hb : 3 * ∫ ω, (A2 ω) ^ 2 ∂P + 3 * ∫ ω, (A3 ω) ^ 2 ∂P ≤ C_A1 * T⁻¹ := by
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hA2_sq hA3_sq) zero_le_three
    have hrhs : 3 * ((6 * M₀ ^ 2 * Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) *
          Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ)) * T⁻¹ +
        (4 * M₀ ^ 2 * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) *
          Real.sqrt (∫ x, (D.chi G x) ^ 2 ∂μ)) * T⁻¹) = C1b * T⁻¹ := by
      dsimp only [C1b]; ring
    rw [hrhs, mul_add] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  linarith [show C_A1 * (T⁻¹ + (T ^ 2)⁻¹) = C_A1 * T⁻¹ + C_A1 * (T ^ 2)⁻¹ by ring]

/-- Uniform $L^2(\mathbf{P})$ membership and $\mathcal{O}(T^{-1})$ decay of the squared
second-order remainder $T^{-2} R_{T, 2}$ (`heRemB`) for $w \in C^2([0, 1])$. -/
theorem exists_bound_inv_sq_mul_heRemB
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc 0 1)) :
    ∃ C_B ≥ 0, ∀ {T : ℝ}, 0 < T →
      MemLp (fun ω ↦ (T ^ 2)⁻¹ * heRemB D hdec hf hg w T ω) 2 P ∧
        ∫ ω, ((T ^ 2)⁻¹ * heRemB D hdec hf hg w T ω) ^ 2 ∂P ≤ C_B * (T⁻¹ + (T ^ 2)⁻¹) := by
  have := D.isProbabilityMeasure
  let F := D.poissonSol hdec hf.to_two; let G := D.poissonSol hdec hg.to_two
  let Ff : 𝒳 → ℝ := (F : Lp ℝ 2 μ); let Gf : 𝒳 → ℝ := (G : Lp ℝ 2 μ)
  let f' : 𝒳 → ℝ := (hf.to_two.memLp.toLp f : 𝒳 → ℝ)
  have hFf_m : Measurable Ff := (Lp.stronglyMeasurable _).measurable
  have hGf_m : Measurable Gf := (Lp.stronglyMeasurable _).measurable
  have hf'_m : Measurable f' := (Lp.stronglyMeasurable _).measurable
  have hf'_L2 : MemLp f' 2 μ := (hf.memLp.ae_eq hf.to_two.memLp.coeFn_toLp.symm).mono_exponent
    (by norm_num)
  let w₁ : ℝ → ℝ := derivWithin w (Icc 0 1)
  have hw₁ : ContDiffOn ℝ 1 w₁ (Icc 0 1) := contDiffOn_one_derivWithin_Icc hw
  let w₂ : ℝ → ℝ := derivWithin w₁ (Icc 0 1)
  have hw₁_cont := continuousOn_derivWithin_Icc hw.of_succ
  have hw₂_cont := continuousOn_derivWithin_Icc hw₁
  obtain ⟨M₁, hM₁, hw₁_bdd⟩ := exists_nonneg_bound_Icc hw₁_cont
  obtain ⟨M₂, hM₂, hw₂_bdd⟩ := exists_nonneg_bound_Icc hw₂_cont
  have hw₁_Icc : ∀ x ∈ Icc (0 : ℝ) 1, |w₁ x| ≤ M₁ := fun x hx ↦ clampUnit_eq_of_mem hx ▸ hw₁_bdd x
  let C_FG : ℝ := Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ)
  let C_Fc : ℝ := Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) * Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ)
  let C_Gc : ℝ := Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) * Real.sqrt (∫ x, (D.chi G x) ^ 2 ∂μ)
  let C2a : ℝ := 3 * M₁ ^ 2 * C_FG + 36 * M₁ ^ 2 * C_FG + 9 * M₂ ^ 2 * C_FG
  let C2b : ℝ := 54 * M₁ ^ 2 * C_Fc + 3 * M₁ ^ 2 * C_Gc
  let C_B : ℝ := max C2a C2b
  refine ⟨C_B, le_max_of_le_left (by positivity), fun {T} hT ↦ ?_⟩
  let T₀ : ℝ≥0 := T.toNNReal
  have hT₀ : (T₀ : ℝ) = T := Real.coe_toNNReal T hT.le
  have hGT_4 : MemLp (fun ω ↦ Gf (D.traj T₀ ω)) 4 P := (D.hasLaw_traj T₀).memLp_comp hG_L4
  let dF : κ → ℝ≥0 → Ω → ℝ := fun k s ω ↦ (D.diffGrad F k) (D.traj s ω)
  have hdF_bi := brownianIntegrable_diffGrad D F
  let M_F : ℝ≥0 → Ω → ℝ := indepMultiIto D.isFilteredIndepPreBrownian dF
  have hMF_pred := D.isFilteredIndepPreBrownian.isStronglyPredictable_indepMultiIto
    D.ae_continuous_W hdF_bi
  have hK₁_cont : Continuous fun q : ℝ≥0 × ℝ ↦ w₁ (clampUnit (((q.1 : ℝ) - q.2) / T)) :=
    (continuous_comp_clampUnit hw₁_cont).comp
      (((NNReal.continuous_coe.comp continuous_fst).sub continuous_snd).div_const T)
  have hK₂_cont : Continuous fun q : ℝ≥0 × ℝ ↦ w₂ (clampUnit (((q.1 : ℝ) - q.2) / T)) :=
    (continuous_comp_clampUnit hw₂_cont).comp
      (((NNReal.continuous_coe.comp continuous_fst).sub continuous_snd).div_const T)
  have hconv_T_sm : StronglyMeasurable fun ω ↦
      ∫ s in (0 : ℝ)..(T₀ : ℝ), w₁ (clampUnit (((T₀ : ℝ) - s) / T)) * Ff (D.traj s.toNNReal ω) :=
    ((isStronglyPredictable_intervalIntegral_kernel hK₁_cont.measurable
      (isStronglyPredictable_traj_comp D hFf_m)).stronglyAdapted T₀).mono (ℱ.le T₀)
  have hconv_T_sm' : StronglyMeasurable fun ω ↦
      ∫ s in (0 : ℝ)..(T₀ : ℝ), w₁ ((T - s) / T) * Ff (D.traj s.toNNReal ω) := by
    have heq : (fun ω ↦ ∫ s in (0 : ℝ)..(T₀ : ℝ),
          w₁ (clampUnit (((T₀ : ℝ) - s) / T)) * Ff (D.traj s.toNNReal ω)) =
        fun ω ↦ ∫ s in (0 : ℝ)..(T₀ : ℝ), w₁ ((T - s) / T) * Ff (D.traj s.toNNReal ω) := by
      ext ω; simp_rw [hT₀]; refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hT.le] at hs; rw [clampUnit_sub_div_eq hT hs.1.le hs.2 le_rfl]
    exact heq ▸ hconv_T_sm
  obtain ⟨hI1_mem4, hI1_4le⟩ := memLp_four_conv_traj_le D hFf_m hF_L4 (t := T₀)
    (ker := fun s ↦ w₁ ((T - s) / T)) hM₁
    (fun s hs ↦ by rw [hT₀] at hs; exact clampUnit_sub_div_eq hT hs.1.le hs.2 le_rfl ▸ hw₁_bdd _)
    hconv_T_sm'.aestronglyMeasurable
  rw [hT₀] at hI1_mem4 hI1_4le
  let B1 : Ω → ℝ := fun ω ↦ (T ^ 2)⁻¹ * (Gf (D.traj T₀ ω) *
    ∫ s in (0 : ℝ)..T, w₁ ((T - s) / T) * Ff (D.traj s.toNNReal ω))
  have hB1_mem : MemLp B1 2 P := (memLp_two_mul_of_memLp_four hGT_4 hI1_mem4).const_mul (T ^ 2)⁻¹
  have hB1_sq : ∫ ω, (B1 ω) ^ 2 ∂P ≤ (M₁ ^ 2 * C_FG) * (T ^ 2)⁻¹ := by
    have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt
      (memLp_sq_of_memLp_four hGT_4) (memLp_sq_of_memLp_four hI1_mem4))
    have hG4_eq : Real.sqrt (∫ ω, ((Gf (D.traj T₀ ω)) ^ 2) ^ 2 ∂P) =
        Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) := by
      congr 1; simpa only [Function.comp_apply, show ∀ r : ℝ, (r ^ 2) ^ 2 = r ^ 4 from
        fun _ ↦ by ring] using (D.hasLaw_traj T₀).integral_comp
        (hGf_m.pow_const 4).aestronglyMeasurable
    have hI4_rt : Real.sqrt (∫ ω, ((∫ s in (0 : ℝ)..T,
          w₁ ((T - s) / T) * Ff (D.traj s.toNNReal ω)) ^ 2) ^ 2 ∂P) ≤
        M₁ ^ 2 * T ^ 2 * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) := by
      have hrt : Real.sqrt (M₁ ^ 4 * T ^ 4 * ∫ x, (Ff x) ^ 4 ∂μ) =
          M₁ ^ 2 * T ^ 2 * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) := by
        rw [Real.sqrt_mul (by positivity), show M₁ ^ 4 * T ^ 4 = (M₁ ^ 2 * T ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      exact (Real.sqrt_le_sqrt (le_of_eq_of_le (integral_congr_ae (.of_forall fun _ ↦ by ring))
        hI1_4le)).trans_eq hrt
    simp_rw [B1, mul_pow, integral_const_mul, inv_pow]
    have hinner : ∫ ω, (Gf (D.traj T₀ ω) * ∫ s in (0 : ℝ)..T,
          w₁ ((T - s) / T) * Ff (D.traj s.toNNReal ω)) ^ 2 ∂P ≤
        M₁ ^ 2 * T ^ 2 * C_FG := by
      rw [integral_congr_ae (.of_forall fun _ ↦ mul_pow _ _ 2)]
      exact hcs.trans (by
        rw [hG4_eq]
        exact (mul_le_mul_of_nonneg_left hI4_rt (Real.sqrt_nonneg (∫ x, (Gf x) ^ 4 ∂μ))).trans_eq
          (by dsimp only [C_FG]; ring))
    refine (mul_le_mul_of_nonneg_left (le_of_eq_of_le (integral_congr_ae (.of_forall fun _ ↦
      (mul_pow _ _ 2).symm)) hinner) (inv_nonneg.mpr (sq_nonneg (T ^ 2)))).trans_eq ?_
    rw [show ((T ^ 2) ^ 2)⁻¹ * (M₁ ^ 2 * T ^ 2 * C_FG) =
        (M₁ ^ 2 * C_FG) * ((T ^ 2)⁻¹ * T ^ 2 * (T ^ 2)⁻¹) by ring,
      inv_mul_cancel₀ (pow_ne_zero 2 hT.ne'), one_mul]
  let HB_cut : ℝ≥0 → Ω → ℝ := fun t ω' ↦ if (t : ℝ) ≤ T then
    ∫ s in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - s) / T) * Ff (D.traj s.toNNReal ω') else 0
  let B3 : Ω → ℝ := fun ω ↦ (T ^ 2)⁻¹ * indepMultiIto D.isFilteredIndepPreBrownian
    (fun k t ω' ↦ HB_cut t ω' * (D.diffGrad G k) (D.traj t ω')) T₀ ω
  have hHB_bi : ∀ k, BrownianIntegrable ℱ P
      (fun t ω' ↦ HB_cut t ω' * (D.diffGrad G k) (D.traj t ω')) :=
    brownianIntegrable_heRemB D hdec hf hg hF_L4 hchiG hw.of_succ hT
  have hB3_mem : MemLp B3 2 P :=
    (D.isFilteredIndepPreBrownian.memLp_indepMultiIto D.ae_continuous_W hHB_bi T₀).const_mul _
  have hB3_sq : ∫ ω, (B3 ω) ^ 2 ∂P ≤ (M₁ ^ 2 * C_Gc) * T⁻¹ := by
    let Csl : ℝ := M₁ ^ 2 * T ^ 2 * C_Gc
    have hito := integral_sq_indepMultiIto_mul_diffGrad_le D G hHB_bi T₀ (φ := fun _ ↦ Csl)
      (integrableOn_const (by simp : nnvolume (Ioc 0 T₀) ≠ ∞)) fun t ht ↦ by
        have htT : (t : ℝ) ≤ T := hT₀ ▸ NNReal.coe_le_coe.mpr ht.2
        have hpred := isStronglyPredictable_ite_le (isStronglyPredictable_intervalIntegral_kernel
          hK₁_cont.measurable (isStronglyPredictable_traj_comp D hFf_m)) T
        have hsm : StronglyMeasurable (fun ω ↦
            ∫ s in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - s) / T) * Ff (D.traj s.toNNReal ω)) := by
          have heq : (fun ω ↦ if (t : ℝ) ≤ T then ∫ s in (0 : ℝ)..(t : ℝ),
                w₁ (clampUnit (((t : ℝ) - s) / T)) * Ff (D.traj s.toNNReal ω) else 0) =
              fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
                w₁ (((t : ℝ) - s) / T) * Ff (D.traj s.toNNReal ω) := by
            ext ω
            simp only [htT, ↓reduceIte]
            refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
            rw [uIoc_of_le t.coe_nonneg] at hs
            rw [clampUnit_sub_div_eq hT hs.1.le hs.2 htT]
          exact heq ▸ (hpred.stronglyAdapted t).mono (ℱ.le t)
        obtain ⟨hm4, h4le⟩ := memLp_four_conv_traj_le D hFf_m hF_L4 (t := t)
          (ker := fun s ↦ w₁ (((t : ℝ) - s) / T)) hM₁
          (fun s hs ↦ clampUnit_sub_div_eq hT hs.1.le hs.2 htT ▸ hw₁_bdd _)
          hsm.aestronglyMeasurable
        have hchi_t : MemLp (fun ω ↦ D.chi G (D.traj t ω)) 2 P := (D.hasLaw_traj t).memLp_comp hchiG
        have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt
          (memLp_sq_of_memLp_four hm4) hchi_t)
        have hrt4 : Real.sqrt (∫ ω, ((∫ s in (0 : ℝ)..(t : ℝ),
              w₁ (((t : ℝ) - s) / T) * Ff (D.traj s.toNNReal ω)) ^ 2) ^ 2 ∂P) ≤
            M₁ ^ 2 * T ^ 2 * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) := by
          have hpow := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ t.coe_nonneg htT 4) (pow_nonneg hM₁ 4))
            (integral_nonneg (μ := μ) fun x ↦ (by positivity : (0 : ℝ) ≤ (Ff x) ^ 4)))
          have hrt : Real.sqrt (M₁ ^ 4 * T ^ 4 * ∫ x, (Ff x) ^ 4 ∂μ) =
              M₁ ^ 2 * T ^ 2 * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) := by
            rw [Real.sqrt_mul (by positivity), show M₁ ^ 4 * T ^ 4 = (M₁ ^ 2 * T ^ 2) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
          exact (Real.sqrt_le_sqrt ((le_of_eq_of_le (integral_congr_ae (.of_forall fun _ ↦ by
            ring)) h4le).trans hpow)).trans_eq hrt
        have hchi_rt : Real.sqrt (∫ ω, (D.chi G (D.traj t ω)) ^ 2 ∂P) =
            Real.sqrt (∫ x, (D.chi G x) ^ 2 ∂μ) := by
          congr 1; exact (D.hasLaw_traj t).integral_comp
            ((D.measurable_chi G).pow_const 2).aestronglyMeasurable
        refine (le_of_eq_of_le (integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only [HB_cut]; simp only [htT, ↓reduceIte])) hcs).trans ?_
        rw [hchi_rt]
        exact (mul_le_mul_of_nonneg_right hrt4
          (Real.sqrt_nonneg (∫ x, (D.chi G x) ^ 2 ∂μ))).trans_eq
          (by dsimp only [Csl, C_Gc]; ring)
    have hset : ∫ _ in Ioc 0 T₀, Csl ∂nnvolume = T * Csl := by
      simp [smul_eq_mul, Measure.real, nnvolume_Ioc, hT₀]
    rw [hset] at hito
    simp_rw [B3, mul_pow, integral_const_mul, inv_pow]
    refine (mul_le_mul_of_nonneg_left hito (by positivity)).trans_eq ?_
    dsimp only [Csl]
    rw [show ((T ^ 2) ^ 2)⁻¹ * (T * (M₁ ^ 2 * T ^ 2 * C_Gc)) =
        (M₁ ^ 2 * C_Gc) * ((T ^ 2)⁻¹ * T ^ 2 * T⁻¹) * (T⁻¹ * T) by ring,
      inv_mul_cancel₀ (pow_ne_zero 2 hT.ne'), one_mul, inv_mul_cancel₀ hT.ne', mul_one]
  let E1_fn : ℝ → Ω → ℝ := fun t ω ↦ Gf (D.traj t.toNNReal ω) *
    (w₁ (clampUnit (t / T)) * Ff (D.traj 0 ω) - w₁ 0 * Ff (D.traj t.toNNReal ω))
  let E2_fn : ℝ → Ω → ℝ := fun t ω ↦ Gf (D.traj t.toNNReal ω) *
    ∫ s in (0 : ℝ)..(t.toNNReal : ℝ),
      w₂ (clampUnit (((t.toNNReal : ℝ) - s) / T)) * Ff (D.traj s.toNNReal ω)
  let E3_fn : ℝ → Ω → ℝ := fun t ω ↦ Gf (D.traj t.toNNReal ω) *
    (if (t.toNNReal : ℝ) ≤ T then heMartingaleInnerCont D hdec hf w₁ T t.toNNReal ω else 0)
  have hE1_int := memLp_two_and_integral_sq_interval_of_bound (P := P) (B := E1_fn) hT.le (C :=
      4 * M₁ ^ 2 * C_FG) (by
    have hm_t : Measurable fun p : ℝ × Ω ↦ p.1.toNNReal :=
      measurable_real_toNNReal.comp measurable_fst
    have hG_m : Measurable fun p : ℝ × Ω ↦ Gf (D.traj p.1.toNNReal p.2) :=
      hGf_m.comp (D.measurable_uncurry_traj.comp (hm_t.prodMk measurable_snd))
    have hFt_m : Measurable fun p : ℝ × Ω ↦ Ff (D.traj p.1.toNNReal p.2) :=
      hFf_m.comp (D.measurable_uncurry_traj.comp (hm_t.prodMk measurable_snd))
    have hF0_m : Measurable fun p : ℝ × Ω ↦ Ff (D.traj 0 p.2) :=
      hFf_m.comp (D.measurable_uncurry_traj.comp (measurable_const.prodMk measurable_snd))
    have hw_m : Measurable fun p : ℝ × Ω ↦ w₁ (clampUnit (p.1 / T)) :=
      ((continuous_comp_clampUnit hw₁_cont).comp (continuous_id.div_const T)).measurable.comp
        measurable_fst
    exact (hG_m.mul ((hw_m.mul hF0_m).sub (measurable_const.mul hFt_m))).aestronglyMeasurable)
    (fun t ht ↦ by
      have hGt : MemLp (fun ω ↦ Gf (D.traj t.toNNReal ω)) 4 P :=
        (D.hasLaw_traj t.toNNReal).memLp_comp hG_L4
      have hFt : MemLp (fun ω ↦ Ff (D.traj t.toNNReal ω)) 4 P :=
        (D.hasLaw_traj t.toNNReal).memLp_comp hF_L4
      have hF0 : MemLp (fun ω ↦ Ff (D.traj 0 ω)) 4 P := (D.hasLaw_traj 0).memLp_comp hF_L4
      have hsub4 : MemLp (fun ω ↦ w₁ (clampUnit (t / T)) * Ff (D.traj 0 ω) -
          w₁ 0 * Ff (D.traj t.toNNReal ω)) 4 P :=
        (hF0.const_mul (w₁ (clampUnit (t / T)))).sub (hFt.const_mul (w₁ 0))
      refine ⟨memLp_two_mul_of_memLp_four hGt hsub4, ?_⟩
      have hw0_le : |w₁ 0| ≤ M₁ := hw₁_Icc 0 ⟨le_rfl, zero_le_one⟩
      have hwt_le : |w₁ (clampUnit (t / T))| ≤ M₁ := hw₁_bdd _
      have h4le : ∫ ω, (w₁ (clampUnit (t / T)) * Ff (D.traj 0 ω) -
          w₁ 0 * Ff (D.traj t.toNNReal ω)) ^ 4 ∂P ≤ 16 * M₁ ^ 4 * ∫ x, (Ff x) ^ 4 ∂μ := by
        have hdom : Integrable (fun ω ↦ 8 * M₁ ^ 4 * Ff (D.traj 0 ω) ^ 4 +
            8 * M₁ ^ 4 * Ff (D.traj t.toNNReal ω) ^ 4) P :=
          ((integrable_pow_four_of_memLp_four hF0).const_mul (8 * M₁ ^ 4)).add
            ((integrable_pow_four_of_memLp_four hFt).const_mul (8 * M₁ ^ 4))
        refine (integral_mono (integrable_pow_four_of_memLp_four hsub4) hdom fun ω ↦ ?_).trans_eq ?_
        · set u := w₁ (clampUnit (t / T)) * Ff (D.traj 0 ω)
          set v := w₁ 0 * Ff (D.traj t.toNNReal ω)
          have h1 : (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u + v)]
          have h2 : (u - v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
            have hsq := mul_self_le_mul_self (sq_nonneg _) h1
            nlinarith [sq_nonneg (u ^ 2 - v ^ 2),
              show (u - v) ^ 2 * (u - v) ^ 2 = (u - v) ^ 4 by ring]
          have hu4 : u ^ 4 ≤ M₁ ^ 4 * (Ff (D.traj 0 ω)) ^ 4 := by
            rw [show u ^ 4 = |w₁ (clampUnit (t / T))| ^ 4 * (Ff (D.traj 0 ω)) ^ 4 by
              dsimp only [u]; rw [mul_pow, show (w₁ _) ^ 4 = |w₁ _| ^ 4 by
                rw [show |w₁ _| ^ 4 = (|w₁ _| ^ 2) ^ 2 by ring, sq_abs]; ring]]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) hwt_le 4) (by positivity)
          have hv4 : v ^ 4 ≤ M₁ ^ 4 * (Ff (D.traj t.toNNReal ω)) ^ 4 := by
            rw [show v ^ 4 = |w₁ 0| ^ 4 * (Ff (D.traj t.toNNReal ω)) ^ 4 by
              dsimp only [v]; rw [mul_pow, show (w₁ 0) ^ 4 = |w₁ 0| ^ 4 by
                rw [show |w₁ 0| ^ 4 = (|w₁ 0| ^ 2) ^ 2 by ring, sq_abs]; ring]]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) hw0_le 4) (by positivity)
          dsimp only [u, v] at h2 hu4 hv4 ⊢
          linarith [h2, hu4, hv4]
        · have hsum := integral_add ((integrable_pow_four_of_memLp_four hF0).const_mul (8 * M₁ ^ 4))
            ((integrable_pow_four_of_memLp_four hFt).const_mul (8 * M₁ ^ 4))
          have h0 :=
            (D.hasLaw_traj 0).integral_comp (hFf_m.pow_const 4).aestronglyMeasurable
          have ht' :=
            (D.hasLaw_traj t.toNNReal).integral_comp (hFf_m.pow_const 4).aestronglyMeasurable
          simp only [integral_const_mul] at hsum
          simp only [Function.comp_apply] at h0 ht'
          rw [hsum, h0, ht']; ring
      have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt
        (memLp_sq_of_memLp_four hGt) (memLp_sq_of_memLp_four hsub4))
      have hG4_rt : Real.sqrt (∫ ω, ((Gf (D.traj t.toNNReal ω)) ^ 2) ^ 2 ∂P) =
          Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) := by
        congr 1; simpa only [Function.comp_apply, show ∀ r : ℝ, (r ^ 2) ^ 2 = r ^ 4 from
          fun _ ↦ by ring] using (D.hasLaw_traj t.toNNReal).integral_comp
          (hGf_m.pow_const 4).aestronglyMeasurable
      have hsub_rt : Real.sqrt (∫ ω, ((w₁ (clampUnit (t / T)) * Ff (D.traj 0 ω) -
            w₁ 0 * Ff (D.traj t.toNNReal ω)) ^ 2) ^ 2 ∂P) ≤
          4 * M₁ ^ 2 * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) := by
        have hrt : Real.sqrt (16 * M₁ ^ 4 * ∫ x, (Ff x) ^ 4 ∂μ) =
            4 * M₁ ^ 2 * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) := by
          rw [Real.sqrt_mul (by positivity), show 16 * M₁ ^ 4 = (4 * M₁ ^ 2) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
        exact (Real.sqrt_le_sqrt (le_of_eq_of_le (integral_congr_ae (.of_forall fun _ ↦ by ring))
          h4le)).trans_eq hrt
      have hE1_sq : ∫ ω, (E1_fn t ω) ^ 2 ∂P = ∫ ω, (Gf (D.traj t.toNNReal ω)) ^ 2 *
          (w₁ (clampUnit (t / T)) * Ff (D.traj 0 ω) - w₁ 0 * Ff (D.traj t.toNNReal ω)) ^ 2 ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ mul_pow _ _ 2)
      rw [hE1_sq]; rw [hG4_rt] at hcs
      exact hcs.trans ((mul_le_mul_of_nonneg_left hsub_rt (Real.sqrt_nonneg _)).trans_eq
        (by dsimp only [C_FG]; ring)))
  have hE2_pred := isStronglyPredictable_intervalIntegral_kernel hK₂_cont.measurable
    (isStronglyPredictable_traj_comp D hFf_m)
  have hE2_int := memLp_two_and_integral_sq_interval_of_bound (P := P) (B := E2_fn) hT.le (C :=
      M₂ ^ 2 * T ^ 2 * C_FG) (by
    have hm_t : Measurable fun p : ℝ × Ω ↦ p.1.toNNReal :=
      measurable_real_toNNReal.comp measurable_fst
    have hG_m : Measurable fun p : ℝ × Ω ↦ Gf (D.traj p.1.toNNReal p.2) :=
      hGf_m.comp (D.measurable_uncurry_traj.comp (hm_t.prodMk measurable_snd))
    have hI_m : Measurable fun p : ℝ × Ω ↦
        ∫ s in (0 : ℝ)..(p.1.toNNReal : ℝ), w₂ (clampUnit (((p.1.toNNReal : ℝ) - s) / T)) *
          Ff (D.traj s.toNNReal p.2) :=
      ((hE2_pred.mono ℱ.predictable_le_prod).measurable).comp (hm_t.prodMk measurable_snd)
    exact (hG_m.mul hI_m).aestronglyMeasurable)
    (fun t ht ↦ by
      have ht_nn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1.le
      have hGt : MemLp (fun ω ↦ Gf (D.traj t.toNNReal ω)) 4 P :=
        (D.hasLaw_traj t.toNNReal).memLp_comp hG_L4
      have hsm : StronglyMeasurable fun ω ↦
          ∫ s in (0 : ℝ)..(t.toNNReal : ℝ),
            w₂ (clampUnit (((t.toNNReal : ℝ) - s) / T)) * Ff (D.traj s.toNNReal ω) :=
        (hE2_pred.stronglyAdapted t.toNNReal).mono (ℱ.le t.toNNReal)
      obtain ⟨hm4, h4le⟩ := memLp_four_conv_traj_le D hFf_m hF_L4 (t := t.toNNReal)
        (ker := fun s ↦ w₂ (clampUnit (((t.toNNReal : ℝ) - s) / T))) hM₂ (fun _ _ ↦ hw₂_bdd _)
        hsm.aestronglyMeasurable
      refine ⟨memLp_two_mul_of_memLp_four hGt hm4, ?_⟩
      have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt
        (memLp_sq_of_memLp_four hGt) (memLp_sq_of_memLp_four hm4))
      have hG4_rt : Real.sqrt (∫ ω, ((Gf (D.traj t.toNNReal ω)) ^ 2) ^ 2 ∂P) =
          Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) := by
        congr 1; simpa only [Function.comp_apply, show ∀ r : ℝ, (r ^ 2) ^ 2 = r ^ 4 from
          fun _ ↦ by ring] using (D.hasLaw_traj t.toNNReal).integral_comp
          (hGf_m.pow_const 4).aestronglyMeasurable
      have hI4_rt : Real.sqrt (∫ ω, ((∫ s in (0 : ℝ)..(t.toNNReal : ℝ),
            w₂ (clampUnit (((t.toNNReal : ℝ) - s) / T)) * Ff (D.traj s.toNNReal ω)) ^ 2) ^ 2 ∂P) ≤
          M₂ ^ 2 * T ^ 2 * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) := by
        have hpow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ t.toNNReal.coe_nonneg (ht_nn ▸ ht.2) 4) (pow_nonneg hM₂ 4))
          (integral_nonneg (μ := μ) fun x ↦ (by positivity : (0 : ℝ) ≤ (Ff x) ^ 4))
        have hrt : Real.sqrt (M₂ ^ 4 * T ^ 4 * ∫ x, (Ff x) ^ 4 ∂μ) =
            M₂ ^ 2 * T ^ 2 * Real.sqrt (∫ x, (Ff x) ^ 4 ∂μ) := by
          rw [Real.sqrt_mul (by positivity), show M₂ ^ 4 * T ^ 4 = (M₂ ^ 2 * T ^ 2) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
        exact (Real.sqrt_le_sqrt ((le_of_eq_of_le (integral_congr_ae (.of_forall fun _ ↦ by
          ring)) h4le).trans hpow)).trans_eq hrt
      have hE2_sq : ∫ ω, (E2_fn t ω) ^ 2 ∂P = ∫ ω, (Gf (D.traj t.toNNReal ω)) ^ 2 *
          (∫ s in (0 : ℝ)..(t.toNNReal : ℝ),
            w₂ (clampUnit (((t.toNNReal : ℝ) - s) / T)) * Ff (D.traj s.toNNReal ω)) ^ 2 ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ mul_pow _ _ 2)
      rw [hE2_sq]; rw [hG4_rt] at hcs
      exact hcs.trans ((mul_le_mul_of_nonneg_left hI4_rt (Real.sqrt_nonneg _)).trans_eq
        (by dsimp only [C_FG]; ring)))
  have hE3_pred := isStronglyPredictable_heMartingaleInnerCont_ite D hdec hf hw₁ hT
  have hE3_int := memLp_two_and_integral_sq_interval_of_bound (P := P) (B := E3_fn) hT.le (C :=
      6 * M₁ ^ 2 * T * C_Fc) (by
    have hm_t : Measurable fun p : ℝ × Ω ↦ p.1.toNNReal :=
      measurable_real_toNNReal.comp measurable_fst
    have hG_m : Measurable fun p : ℝ × Ω ↦ Gf (D.traj p.1.toNNReal p.2) :=
      hGf_m.comp (D.measurable_uncurry_traj.comp (hm_t.prodMk measurable_snd))
    have hN_m : Measurable fun p : ℝ × Ω ↦ if (p.1.toNNReal : ℝ) ≤ T then
        heMartingaleInnerCont D hdec hf w₁ T p.1.toNNReal p.2 else 0 :=
      ((hE3_pred.mono ℱ.predictable_le_prod).measurable).comp (hm_t.prodMk measurable_snd)
    exact (hG_m.mul hN_m).aestronglyMeasurable)
    (fun t ht ↦ by
      have ht_le : (t.toNNReal : ℝ) ≤ T := by rw [Real.coe_toNNReal t ht.1.le]; exact ht.2
      have hGt : MemLp (fun ω ↦ Gf (D.traj t.toNNReal ω)) 4 P :=
        (D.hasLaw_traj t.toNNReal).memLp_comp hG_L4
      have hNt_cont := memLp_four_heMartingaleInnerCont D hdec hf hchiF hw₁ hT ht_le
      have hNt_ite : MemLp (fun ω ↦ if (t.toNNReal : ℝ) ≤ T then
          heMartingaleInnerCont D hdec hf w₁ T t.toNNReal ω else 0) 4 P :=
        hNt_cont.ae_eq (.of_forall fun _ ↦ by simp only [ht_le, ↓reduceIte])
      have hae_N := heMartingaleInnerCont_ae_eq_heMartingaleInner D hdec hf hw₁ hT ht_le
      have hN4 :=
        integral_pow_four_heMartingaleInner_le D hdec hf hchiF hw₁_cont hM₁ hw₁_Icc hT ht_le
      refine ⟨memLp_two_mul_of_memLp_four hGt hNt_ite, ?_⟩
      have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt
        (memLp_sq_of_memLp_four hGt) (memLp_sq_of_memLp_four hNt_cont))
      have hG4_rt : Real.sqrt (∫ ω, ((Gf (D.traj t.toNNReal ω)) ^ 2) ^ 2 ∂P) =
          Real.sqrt (∫ x, (Gf x) ^ 4 ∂μ) := by
        congr 1; simpa only [Function.comp_apply, show ∀ r : ℝ, (r ^ 2) ^ 2 = r ^ 4 from
          fun _ ↦ by ring] using (D.hasLaw_traj t.toNNReal).integral_comp
          (hGf_m.pow_const 4).aestronglyMeasurable
      have hN4_rt :
          Real.sqrt (∫ ω, ((heMartingaleInnerCont D hdec hf w₁ T t.toNNReal ω) ^ 2) ^ 2 ∂P)
          ≤ 6 * M₁ ^ 2 * T * Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ) := by
        have hpow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ t.toNNReal.coe_nonneg ht_le 2)
          (by positivity : (0 : ℝ) ≤ 36 * M₁ ^ 4))
          (integral_nonneg (μ := μ) fun x ↦ (by positivity : (0 : ℝ) ≤ (D.chi F x) ^ 2))
        have hrt : Real.sqrt (36 * M₁ ^ 4 * T ^ 2 * ∫ x, (D.chi F x) ^ 2 ∂μ) =
            6 * M₁ ^ 2 * T * Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ) := by
          rw [Real.sqrt_mul (by positivity),
            show 36 * M₁ ^ 4 * T ^ 2 = (6 * M₁ ^ 2 * T) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
        have hcongr_N : ∫ ω, ((heMartingaleInnerCont D hdec hf w₁ T t.toNNReal ω) ^ 2) ^ 2 ∂P =
            ∫ ω, (heMartingaleInner D hdec hf w₁ T t.toNNReal ω) ^ 4 ∂P :=
          integral_congr_ae (hae_N.mono fun _ h ↦ by dsimp only; rw [h]; ring)
        exact (Real.sqrt_le_sqrt ((le_of_eq_of_le hcongr_N hN4).trans hpow)).trans_eq hrt
      have hE3_sq : ∫ ω, (E3_fn t ω) ^ 2 ∂P = ∫ ω, (Gf (D.traj t.toNNReal ω)) ^ 2 *
          (heMartingaleInnerCont D hdec hf w₁ T t.toNNReal ω) ^ 2 ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only [E3_fn]; simp only [ht_le, ↓reduceIte, mul_pow])
      rw [hE3_sq]; rw [hG4_rt] at hcs
      exact hcs.trans ((mul_le_mul_of_nonneg_left hN4_rt (Real.sqrt_nonneg _)).trans_eq
        (by dsimp only [C_Fc]; ring)))
  obtain ⟨Y_F, hYF_mod, hYF_ito⟩ := D.exists_ito_modification F
  have hYF_prod := ae_eq_prod_of_forall_ae_eq D
    (hYF_ito.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
    (show Measurable (Function.uncurry fun t ω ↦ Ff (D.traj t ω)) from
      hFf_m.comp D.measurable_uncurry_traj) hYF_mod
  have hgenF_neg : (fun x ↦ (D.genApply F) x) =ᵐ[μ] fun x ↦ -f' x := by
    have hneg : D.genApply F = -(hf.to_two.memLp.toLp f) :=
      neg_eq_iff_eq_neg.mp (D.neg_genApply_poissonSol hdec hf.to_two)
    rw [hneg]; exact Lp.coeFn_neg _
  have hae_B2 : (fun ω ↦ (T ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T, Gf (D.traj t.toNNReal ω) *
        ∫ s in (0 : ℝ)..t, w₁ ((t - s) / T) * f' (D.traj s.toNNReal ω)) =ᵐ[P]
      fun ω ↦ (T ^ 2)⁻¹ * (∫ t in (0 : ℝ)..T, E1_fn t ω) +
        (-((T ^ 3)⁻¹ * (∫ t in (0 : ℝ)..T, E2_fn t ω))) +
        (T ^ 2)⁻¹ * (∫ t in (0 : ℝ)..T, E3_fn t ω) := by
    filter_upwards [ae_forall_le_ito_process_eq D hYF_ito T₀,
      D.isFilteredIndepPreBrownian.multiLocalItoIntegral_eq_indepMultiIto_indist
        D.ae_continuous_W hdF_bi,
      D.ae_ae_traj_eq_of_ae_eq hgenF_neg, hYF_mod 0,
      ae_integrableOn_traj_Icc D hf'_m one_le_two hf'_L2 T, hYF_ito.ae_continuous_X,
      D.isFilteredIndepPreBrownian.ae_continuous_indepMultiIto D.ae_continuous_W hdF_bi,
      hYF_prod.2 T, hE1_int.1, hE2_int.1, hE3_int.1]
      with ω hYF_eq hM_eq hgen hYF0 hf_int hYF_cont hMF_cont hYF_ae hi1 hi2 hi3
    have hpt : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        Gf (D.traj t.toNNReal ω) *
          (∫ s in (0 : ℝ)..t, w₁ ((t - s) / T) * f' (D.traj s.toNNReal ω)) =
        E1_fn t ω - T⁻¹ * E2_fn t ω + E3_fn t ω := by
      filter_upwards [hYF_ae, ae_restrict_mem measurableSet_Ioc] with t htY ht
      have htnn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1.le
      have hint_f {u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) :
          ∫ s in (0 : ℝ)..u, f' (D.traj s.toNNReal ω) =
            Ff (D.traj 0 ω) + M_F u.toNNReal ω - Y_F u.toNNReal ω := by
        have hY := hYF_eq u.toNNReal (Real.toNNReal_le_toNNReal huT)
        have hgi : ∫ r in Iic u.toNNReal, (D.genApply F) (D.traj r ω) ∂nnvolume =
            -∫ s in (0 : ℝ)..u, f' (D.traj s.toNNReal ω) := by
          rw [integral_Iic_eq_Ioc, ← intervalIntegral_toNNReal_eq_nnvolume _ hu0,
            ← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr_ae (hgen.mono fun r hr _ ↦ hr)
        rw [← D.genApply_def, hM_eq u.toNNReal, hgi, hYF0] at hY; linarith
      have hw₂_sub : ContinuousOn (fun u ↦ w₂ ((t - u) / T)) (Icc 0 t) :=
        hw₂_cont.comp ((continuous_const.sub continuous_id).div_const T).continuousOn
          fun u hu ↦ ⟨div_nonneg (sub_nonneg.mpr hu.2) hT.le,
            (div_le_one hT).mpr (by linarith [hu.1, ht.2])⟩
      have hiiv {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 t)) :
          IntervalIntegrable (fun u ↦ w₂ ((t - u) / T) * φ u) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr
          (hw₂_sub.mul hφ).integrableOn_Icc
      have hsplit : ∫ u in (0 : ℝ)..t, w₂ ((t - u) / T) *
            (∫ s in (0 : ℝ)..u, f' (D.traj s.toNNReal ω)) =
          (∫ u in (0 : ℝ)..t, w₂ ((t - u) / T) * Ff (D.traj 0 ω)) +
            (∫ u in (0 : ℝ)..t, w₂ ((t - u) / T) * M_F u.toNNReal ω) -
            ∫ u in (0 : ℝ)..t, w₂ ((t - u) / T) * Y_F u.toNNReal ω := by
        have hcongr : ∫ u in (0 : ℝ)..t, w₂ ((t - u) / T) *
              (∫ s in (0 : ℝ)..u, f' (D.traj s.toNNReal ω)) =
            ∫ u in (0 : ℝ)..t, (w₂ ((t - u) / T) * Ff (D.traj 0 ω) +
              w₂ ((t - u) / T) * M_F u.toNNReal ω -
              w₂ ((t - u) / T) * Y_F u.toNNReal ω) :=
          intervalIntegral.integral_congr_ae (.of_forall fun u hu ↦ by
            rw [uIoc_of_le ht.1.le] at hu; rw [hint_f hu.1.le (hu.2.trans ht.2)]; ring)
        have hi_c := hiiv (continuousOn_const (c := Ff (D.traj 0 ω)))
        have hi_m : IntervalIntegrable (fun u ↦ w₂ ((t - u) / T) * M_F u.toNNReal ω)
            volume 0 t :=
          hiiv (hMF_cont.comp continuous_real_toNNReal).continuousOn
        have hi_y : IntervalIntegrable (fun u ↦ w₂ ((t - u) / T) * Y_F u.toNNReal ω)
            volume 0 t :=
          hiiv (hYF_cont.comp continuous_real_toNNReal).continuousOn
        have hi_cm := hi_c.add hi_m
        rw [hcongr, intervalIntegral.integral_sub hi_cm hi_y,
          intervalIntegral.integral_add hi_c hi_m]
      have hc : ∫ u in (0 : ℝ)..t, w₂ ((t - u) / T) * Ff (D.traj 0 ω) =
          T * ((w₁ (t / T) - w₁ 0) * Ff (D.traj 0 ω)) := by
        rw [intervalIntegral.integral_mul_const, show ∫ u in (0 : ℝ)..t, w₂ ((t - u) / T) =
            T * (T⁻¹ * ∫ u in (0 : ℝ)..t, w₂ ((t - u) / T)) by
            rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul],
          integral_derivWithin_sub_left hw₁ hT le_rfl ht.1.le ht.2, sub_zero, mul_assoc]
      have hy : ∫ u in (0 : ℝ)..t, w₂ ((t - u) / T) * Y_F u.toNNReal ω =
          ∫ u in (0 : ℝ)..t, w₂ ((t - u) / T) * Ff (D.traj u.toNNReal ω) := by
        rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
        exact setIntegral_congr_ae measurableSet_Ioc (((ae_restrict_iff' measurableSet_Ioc).mp
          (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hYF_ae)).mono
            fun u hu hmem ↦ by rw [hu hmem])
      have htop := hint_f ht.1.le ht.2; rw [htY] at htop
      have hconv_ibp := (conv_eq_fubini_and_ibp hw₁ hT ht.1.le ht.2 hf_int).2
      have hE2_eq : E2_fn t ω = Gf (D.traj t.toNNReal ω) *
          ∫ s in (0 : ℝ)..t, w₂ ((t - s) / T) * Ff (D.traj s.toNNReal ω) := by
        dsimp only [E2_fn]; rw [htnn]
        congr 1; exact intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ by
          rw [uIoc_of_le ht.1.le] at hs; rw [clampUnit_sub_div_eq hT hs.1.le hs.2 ht.2])
      have hE3_eq : E3_fn t ω = Gf (D.traj t.toNNReal ω) *
          (w₁ 0 * M_F t.toNNReal ω +
            T⁻¹ * ∫ u in (0 : ℝ)..t, w₂ ((t - u) / T) * M_F u.toNNReal ω) := by
        dsimp only [E3_fn]
        split_ifs with h
        · rw [heMartingaleInnerCont_apply, htnn]
        · exact absurd (htnn.symm ▸ ht.2) h
      have hE1_eq : E1_fn t ω = Gf (D.traj t.toNNReal ω) *
          (w₁ (t / T) * Ff (D.traj 0 ω) - w₁ 0 * Ff (D.traj t.toNNReal ω)) := by
        dsimp only [E1_fn]; rw [clampUnit_div_eq hT ht.1.le ht.2]
      rw [hconv_ibp, htop, hsplit, hc, hy, hE1_eq, hE2_eq, hE3_eq]
      field_simp [hT.ne']; ring
    have hcongr : ∫ x in (0 : ℝ)..T, Gf (D.traj x.toNNReal ω) *
          ∫ s in (0 : ℝ)..x, w₁ ((x - s) / T) * f' (D.traj s.toNNReal ω) =
        ∫ x in (0 : ℝ)..T, (E1_fn x ω - T⁻¹ * E2_fn x ω + E3_fn x ω) := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      exact setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hpt)
    rw [hcongr, intervalIntegral.integral_add (hi1.sub (hi2.const_mul T⁻¹)) hi3,
      intervalIntegral.integral_sub hi1 (hi2.const_mul T⁻¹), intervalIntegral.integral_const_mul]
    rw [mul_add, mul_sub, show (T ^ 2)⁻¹ * (T⁻¹ * ∫ t in (0 : ℝ)..T, E2_fn t ω) =
        (T ^ 3)⁻¹ * ∫ t in (0 : ℝ)..T, E2_fn t ω by ring]
    ring
  let E1p : Ω → ℝ := fun ω ↦ (T ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T, E1_fn t ω
  let E2p : Ω → ℝ := fun ω ↦ (T ^ 3)⁻¹ * ∫ t in (0 : ℝ)..T, E2_fn t ω
  let E3p : Ω → ℝ := fun ω ↦ (T ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T, E3_fn t ω
  let B2 : Ω → ℝ := fun ω ↦ (T ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T, Gf (D.traj t.toNNReal ω) *
    ∫ s in (0 : ℝ)..t, w₁ ((t - s) / T) * f' (D.traj s.toNNReal ω)
  have hE1p_mem : MemLp E1p 2 P := hE1_int.2.1.const_mul (T ^ 2)⁻¹
  have hE2p_mem : MemLp E2p 2 P := hE2_int.2.1.const_mul (T ^ 3)⁻¹
  have hE3p_mem : MemLp E3p 2 P := hE3_int.2.1.const_mul (T ^ 2)⁻¹
  have hE1p_sq : ∫ ω, (E1p ω) ^ 2 ∂P ≤ (4 * M₁ ^ 2 * C_FG) * (T ^ 2)⁻¹ := by
    simp_rw [E1p, mul_pow, integral_const_mul, inv_pow]
    refine (mul_le_mul_of_nonneg_left hE1_int.2.2 (by positivity)).trans_eq ?_
    rw [show ((T ^ 2) ^ 2)⁻¹ * (T ^ 2 * (4 * M₁ ^ 2 * C_FG)) =
        (4 * M₁ ^ 2 * C_FG) * ((T ^ 2)⁻¹ * T ^ 2 * (T ^ 2)⁻¹) by ring,
      inv_mul_cancel₀ (pow_ne_zero 2 hT.ne'), one_mul]
  have hE2p_sq : ∫ ω, (E2p ω) ^ 2 ∂P ≤ (M₂ ^ 2 * C_FG) * (T ^ 2)⁻¹ := by
    simp_rw [E2p, mul_pow, integral_const_mul, inv_pow]
    refine (mul_le_mul_of_nonneg_left hE2_int.2.2 (by positivity)).trans_eq ?_
    field_simp [hT.ne']
  have hE3p_sq : ∫ ω, (E3p ω) ^ 2 ∂P ≤ (6 * M₁ ^ 2 * C_Fc) * T⁻¹ := by
    simp_rw [E3p, mul_pow, integral_const_mul, inv_pow]
    refine (mul_le_mul_of_nonneg_left hE3_int.2.2 (by positivity)).trans_eq ?_
    rw [show ((T ^ 2) ^ 2)⁻¹ * (T ^ 2 * (6 * M₁ ^ 2 * T * C_Fc)) =
        (6 * M₁ ^ 2 * C_Fc) * ((T ^ 2)⁻¹ * T ^ 2) * (T⁻¹ * T) * T⁻¹ by ring,
      inv_mul_cancel₀ (pow_ne_zero 2 hT.ne'), inv_mul_cancel₀ hT.ne', mul_one, mul_one]
  obtain ⟨hE123_mem, hE123_sq⟩ := memLp_two_and_integral_sq_le_three_sum hE1p_mem hE2p_mem.neg
    hE3p_mem.neg
  have hB2_ae : B2 =ᵐ[P] fun ω ↦ E1p ω + (-E2p ω) - (-E3p ω) :=
    hae_B2.mono fun ω hω ↦ by dsimp only [E1p, E2p, E3p, B2] at hω ⊢; rw [hω]; ring
  have hB2_mem : MemLp B2 2 P := hE123_mem.ae_eq hB2_ae.symm
  have hB2_sq : ∫ ω, (B2 ω) ^ 2 ∂P ≤
      3 * (4 * M₁ ^ 2 * C_FG + M₂ ^ 2 * C_FG) * (T ^ 2)⁻¹ +
        3 * (6 * M₁ ^ 2 * C_Fc) * T⁻¹ := by
    rw [integral_congr_ae (hB2_ae.mono fun _ h ↦ congrArg (· ^ 2) h)]
    simp only [Pi.neg_apply, neg_sq] at hE123_sq
    linarith [hE123_sq, hE1p_sq, hE2p_sq, hE3p_sq]
  obtain ⟨hB_mem, hB_sq⟩ := memLp_two_and_integral_sq_le_three_sum hB1_mem hB2_mem hB3_mem
  have hheRemB_eq : (fun ω ↦ (T ^ 2)⁻¹ * heRemB D hdec hf hg w T ω) =
      fun ω ↦ B1 ω + B2 ω - B3 ω := by
    ext ω; dsimp only [B1, B2, B3, HB_cut]; rw [heRemB_apply]; ring
  refine ⟨hheRemB_eq ▸ hB_mem, ?_⟩
  simp_rw [show ∀ ω, (T ^ 2)⁻¹ * heRemB D hdec hf hg w T ω = B1 ω + B2 ω - B3 ω from
    fun ω ↦ congrFun hheRemB_eq ω]
  refine hB_sq.trans ?_
  have ha : 3 * ∫ ω, (B1 ω) ^ 2 ∂P + 9 * (4 * M₁ ^ 2 * C_FG + M₂ ^ 2 * C_FG) * (T ^ 2)⁻¹ ≤
      C_B * (T ^ 2)⁻¹ := by
    have hsum : 3 * ∫ ω, (B1 ω) ^ 2 ∂P + 9 * (4 * M₁ ^ 2 * C_FG + M₂ ^ 2 * C_FG) * (T ^ 2)⁻¹ ≤
        C2a * (T ^ 2)⁻¹ := by
      dsimp only [C2a]; linarith [hB1_sq]
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hb : 9 * (6 * M₁ ^ 2 * C_Fc) * T⁻¹ + 3 * ∫ ω, (B3 ω) ^ 2 ∂P ≤ C_B * T⁻¹ := by
    have hsum : 9 * (6 * M₁ ^ 2 * C_Fc) * T⁻¹ + 3 * ∫ ω, (B3 ω) ^ 2 ∂P ≤ C2b * T⁻¹ := by
      dsimp only [C2b]; linarith [hB3_sq]
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  linarith [hB2_sq, show C_B * (T⁻¹ + (T ^ 2)⁻¹) = C_B * T⁻¹ + C_B * (T ^ 2)⁻¹ by ring]

end Remainders

section Proposition2_6

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma heNonMartingale_sub_expect_memLp_and_bound
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc 0 1)) :
    (∀ {T : ℝ}, 0 < T → MemLp (heNonMartingale D hdec hf hg w T) 2 P ∧
      MemLp (heSingle D w f g T) 2 P) ∧
    (∃ C_N ≥ 0, ∀ T ≥ (1 : ℝ),
      variance (heNonMartingale D hdec hf hg w T) P ≤ C_N) ∧
    Tendsto (fun T : ℝ ↦ variance (heNonMartingale D hdec hf hg w T) P) atTop (𝓝 0) := by
  have := D.isProbabilityMeasure
  obtain ⟨C_A, hC_A, hst_bd⟩ :=
    exists_bound_heStaticTerm_div_T D hdec hf hg hG_L4 hw.continuousOn
  obtain ⟨C_A1, hC_A1, hremA_bd⟩ :=
    exists_bound_inv_mul_heRemA D hdec hf hg hF_L4 hG_L4 hchiF hchiG hw.of_succ
  obtain ⟨C_B, hC_B, hremB_bd⟩ :=
    exists_bound_inv_sq_mul_heRemB D hdec hf hg hF_L4 hG_L4 hchiF hchiG hw
  have hmem_fn {T : ℝ} (hT : 0 < T) :
      MemLp (heNonMartingale D hdec hf hg w T) 2 P ∧ MemLp (heSingle D w f g T) 2 P := by
    have hst := memLp_two_heStaticTerm_div_T D hdec hf hg hG_L4 w T
    have hA1 := (hremA_bd hT).1
    have hB1 := (hremB_bd hT).1
    have hM := memLp_two_heMartingaleTerm_div_T D hdec hf hg hchiF hchiG hw.of_succ hT
    have hnon : MemLp (heNonMartingale D hdec hf hg w T) 2 P := by
      have : heNonMartingale D hdec hf hg w T = fun ω ↦
          T⁻¹ * heStaticTerm D hdec hf hg w T ω + T⁻¹ * heRemA D hdec hf hg w T ω -
          (-((T ^ 2)⁻¹ * heRemB D hdec hf hg w T ω)) := by
        ext ω; rw [heNonMartingale_apply]; ring
      exact this ▸ (memLp_two_and_integral_sq_le_three_sum hst hA1 hB1.neg).1
    refine ⟨hnon, (hM.add hnon).ae_eq (heSingle_ae_eq_decomp D hdec hf hg hF_L4 hchiF hchiG
      hw.of_succ hT).symm⟩
  have hvar_bd {T : ℝ} (hT : 0 < T) : variance (heNonMartingale D hdec hf hg w T) P ≤
      3 * ∫ ω, (T⁻¹ * heStaticTerm D hdec hf hg w T ω - ∫ ω', heSingle D w f g T ω' ∂P) ^ 2 ∂P +
        3 * ∫ ω, (T⁻¹ * heRemA D hdec hf hg w T ω) ^ 2 ∂P +
        3 * ∫ ω, ((T ^ 2)⁻¹ * heRemB D hdec hf hg w T ω) ^ 2 ∂P := by
    let c := ∫ ω', heSingle D w f g T ω' ∂P
    have hsh : variance (heNonMartingale D hdec hf hg w T) P =
        variance (fun ω ↦ heNonMartingale D hdec hf hg w T ω - c) P :=
      (variance_sub_const (hmem_fn hT).1.aestronglyMeasurable c).symm
    have hle := hsh ▸
      variance_le_expectation_sq ((hmem_fn hT).1.sub (memLp_const c)).aestronglyMeasurable
    have hst := (memLp_two_heStaticTerm_div_T D hdec hf hg hG_L4 w T).sub (memLp_const c)
    have hsum := (memLp_two_and_integral_sq_le_three_sum hst (hremA_bd hT).1 (hremB_bd hT).1.neg).2
    simp only [Pi.neg_apply, neg_sq] at hsum
    have heq : (fun ω ↦ heNonMartingale D hdec hf hg w T ω - c) = fun ω ↦
        (T⁻¹ * heStaticTerm D hdec hf hg w T ω - c) + T⁻¹ * heRemA D hdec hf hg w T ω -
          (-((T ^ 2)⁻¹ * heRemB D hdec hf hg w T ω)) := by
      ext ω; rw [heNonMartingale_apply]; ring
    have hle' : variance (heNonMartingale D hdec hf hg w T) P ≤
        ∫ ω, (heNonMartingale D hdec hf hg w T ω - c) ^ 2 ∂P := by
      simpa only [Pi.sub_apply, Pi.pow_apply] using hle
    have hsum' : ∫ ω, (heNonMartingale D hdec hf hg w T ω - c) ^ 2 ∂P ≤
        3 * ∫ ω, (T⁻¹ * heStaticTerm D hdec hf hg w T ω - c) ^ 2 ∂P +
          3 * ∫ ω, (T⁻¹ * heRemA D hdec hf hg w T ω) ^ 2 ∂P +
          3 * ∫ ω, ((T ^ 2)⁻¹ * heRemB D hdec hf hg w T ω) ^ 2 ∂P := by
      simp_rw [congrFun heq]; simpa only [Pi.sub_apply] using hsum
    exact hle'.trans hsum'
  have hunif : ∃ C_N ≥ 0, ∀ T ≥ (1 : ℝ), variance (heNonMartingale D hdec hf hg w T) P ≤ C_N := by
    refine ⟨3 * C_A + 6 * C_A1 + 6 * C_B, by positivity, fun T hT ↦ ?_⟩
    have hTp : 0 < T := by linarith
    have hinv1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
    have hinv2 : (T ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hT)
    have h1 := hst_bd T hT
    have h2 := (hremA_bd hTp).2.trans (mul_le_mul_of_nonneg_left (add_le_add hinv1 hinv2) hC_A1)
    have h3 := (hremB_bd hTp).2.trans (mul_le_mul_of_nonneg_left (add_le_add hinv1 hinv2) hC_B)
    linarith [hvar_bd hTp]
  have hrem_lim {C : ℝ} (hC : 0 ≤ C) :
      Tendsto (fun T : ℝ ↦ C * (T⁻¹ + (T ^ 2)⁻¹)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun T : ℝ ↦ (T ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [add_zero, mul_zero] using (tendsto_inv_atTop_zero.add h2).const_mul C
  have htend : Tendsto (fun T : ℝ ↦ variance (heNonMartingale D hdec hf hg w T) P) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun T : ℝ ↦
        3 * ∫ ω, (T⁻¹ * heStaticTerm D hdec hf hg w T ω - ∫ ω', heSingle D w f g T ω' ∂P) ^ 2 ∂P +
          3 * (C_A1 * (T⁻¹ + (T ^ 2)⁻¹)) + 3 * (C_B * (T⁻¹ + (T ^ 2)⁻¹))) atTop (𝓝 0) := by
      simpa using (((tendsto_heStaticTerm_div_T D hdec hf hg hG_L4 hw.continuousOn).const_mul 3).add
        ((hrem_lim hC_A1).const_mul 3)).add ((hrem_lim hC_B).const_mul 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (.of_forall fun _ ↦ variance_nonneg _ P)
      ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    linarith [hvar_bd hT, (hremA_bd hT).2, (hremB_bd hT).2]
  exact ⟨hmem_fn, hunif, htend⟩

/-- Single-path uniform variance bound for general $w \in C^2([0, 1])$, without requiring
$w(0) = 1$. -/
theorem exists_bound_variance_heSingle_of_contDiffOn
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc 0 1)) :
    ∃ C ≥ 0, ∀ T ≥ (1 : ℝ), variance (heSingle D w f g T) P ≤ C := by
  have := D.isProbabilityMeasure
  obtain ⟨hmem_fn, ⟨C_N, hC_N, hN_bd⟩, _⟩ :=
    heNonMartingale_sub_expect_memLp_and_bound D hdec hf hg hF_L4 hG_L4 hchiF hchiG hw
  obtain ⟨C_M, hC_M, hM_bd⟩ := uniform_bound_heMartingaleTerm_div_T D hdec hf hg hchiF hchiG
    hw.of_succ
  refine ⟨2 * C_M + 2 * C_N, by positivity, fun T hT ↦ ?_⟩
  have hTp : 0 < T := by linarith
  have hM := memLp_two_heMartingaleTerm_div_T D hdec hf hg hchiF hchiG hw.of_succ hTp
  have hN := (hmem_fn hTp).1
  rw [variance_congr (heSingle_ae_eq_decomp D hdec hf hg hF_L4 hchiF hchiG hw.of_succ hTp),
    show (fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω +
        heNonMartingale D hdec hf hg w T ω) =
      (fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω) +
        heNonMartingale D hdec hf hg w T from rfl,
    variance_add hM hN]
  have hcov : 2 * covariance (fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω)
      (heNonMartingale D hdec hf hg w T) P ≤
      variance (fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω) P +
        variance (heNonMartingale D hdec hf hg w T) P := by
    have hcs := sq_covariance_le_variance_mul_variance hM hN
    have h1 := two_mul_le_add_sq (Real.sqrt (variance (fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg
      w T ω) P)) (Real.sqrt (variance (heNonMartingale D hdec hf hg w T) P))
    rw [Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)] at h1
    have habs : |covariance (fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω)
        (heNonMartingale D hdec hf hg w T) P| ≤
        Real.sqrt (variance (fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω) P) *
          Real.sqrt (variance (heNonMartingale D hdec hf hg w T) P) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (variance_nonneg _ _)]
      exact Real.sqrt_le_sqrt hcs
    linarith [le_abs_self (covariance (fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω)
      (heNonMartingale D hdec hf hg w T) P)]
  linarith [hM_bd T hTp, hN_bd T hT]

/-- Single-path asymptotic variance limit for general $w \in C^2([0, 1])$, without requiring
$w(0) = 1$. -/
theorem tendsto_variance_heSingle_of_contDiffOn
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc 0 1)) :
    Tendsto (fun T : ℝ ↦ variance (heSingle D w f g T) P) atTop
      (𝓝 (4 * heWeightFactor w * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two)) := by
  have := D.isProbabilityMeasure
  have hchiG2 := hchiG.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  obtain ⟨hmem_fn, _, hN_lim⟩ :=
    heNonMartingale_sub_expect_memLp_and_bound D hdec hf hg hF_L4 hG_L4 hchiF hchiG2 hw
  have hM_lim := tendsto_heMartingaleTerm_div_T D hdec hf hg hchiF hchiG hw.of_succ
  have hsum := tendsto_variance_add_of_tendsto_zero (P := P)
    (A := fun T ↦ heNonMartingale D hdec hf hg w T)
    (B := fun T ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω)
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ⟨(hmem_fn hT).1,
      memLp_two_heMartingaleTerm_div_T D hdec hf hg hchiF hchiG2 hw.of_succ hT⟩) hN_lim hM_lim
  refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  dsimp only
  have heq : (heNonMartingale D hdec hf hg w T +
      fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω) =ᵐ[P] heSingle D w f g T :=
    (heSingle_ae_eq_decomp D hdec hf hg hF_L4 hchiF hchiG2 hw.of_succ hT).symm.mono
      fun ω hω ↦ (add_comm _ _).trans hω
  exact variance_congr heq

/-- Uniform variance bound for the $K$-replica generalized half-Einstein estimator with
$L^2$-regular diffusion gradients. -/
theorem exists_bound_variance_heEstimator_of_contDiffOn
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {K : ℕ} [NeZero K] {Ω_rep : Type*}
    [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X P_rep) {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc 0 1)) :
    ∃ C ≥ 0, ∀ T ≥ (1 : ℝ), variance (heEstimator X w f g T) P_rep ≤ C := by
  obtain ⟨hmem_fn, _, _⟩ :=
    heNonMartingale_sub_expect_memLp_and_bound D hdec hf hg hF_L4 hG_L4 hchiF hchiG hw
  obtain ⟨C, hC, hbd⟩ :=
    exists_bound_variance_heSingle_of_contDiffOn D hdec hf hg hF_L4 hG_L4 hchiF hchiG hw
  refine ⟨(K : ℝ)⁻¹ * C, by positivity, fun T hT ↦ ?_⟩
  rw [variance_heEstimator_eq_heSingle hrep (hmem_fn (by linarith)).2]
  exact mul_le_mul_of_nonneg_left (hbd T hT) (by positivity)

/-- Asymptotic variance limit for the $K$-replica generalized half-Einstein estimator with
$\chi_F \in L^2(\mu)$ and $\chi_G \in L^4(\mu)$. -/
theorem tendsto_variance_heEstimator_of_contDiffOn
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {K : ℕ} [NeZero K] {Ω_rep : Type*}
    [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X P_rep) {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc 0 1)) :
    Tendsto (fun T : ℝ ↦ variance (heEstimator X w f g T) P_rep) atTop
      (𝓝 (4 * heWeightFactor w / (K : ℝ) * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two)) := by
  have hchiG2 := hchiG.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  obtain ⟨hmem_fn, _, _⟩ :=
    heNonMartingale_sub_expect_memLp_and_bound D hdec hf hg hF_L4 hG_L4 hchiF hchiG2 hw
  have hlim := (tendsto_variance_heSingle_of_contDiffOn D hdec hf hg hF_L4 hG_L4 hchiF hchiG
    hw).const_mul (K : ℝ)⁻¹
  refine (show Tendsto _ atTop (𝓝 _) by
    simpa only [div_eq_inv_mul, mul_assoc, mul_left_comm (K : ℝ)⁻¹] using hlim).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
      dsimp only; rw [variance_heEstimator_eq_heSingle hrep (hmem_fn hT).2])

/-- Uniform variance bound for $T \ge 1$ of the $K$-replica generalized half-Einstein estimator
under $w \in C^2([0, 1])$, $f, g \in L^4_0(\mu)$, $F, G \in L^4(\mu)$, and
$\chi_F, \chi_G \in L^4(\mu)$. -/
theorem exists_bound_variance_heEstimator
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {K : ℕ} [NeZero K] {Ω_rep : Type*}
    [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X P_rep) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc 0 1))
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 4 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ) :
    ∃ V ≥ 0, ∀ T ≥ (1 : ℝ), variance (heEstimator X w f g T) P_rep ≤ V :=
  exists_bound_variance_heEstimator_of_contDiffOn hdec hrep hf hg hF_L4 hG_L4
    (hchiF.mono_exponent (by norm_num)) (hchiG.mono_exponent (by norm_num)) hw

/-- Exact asymptotic variance limit
$\lim_{T \to +\infty} \mathrm{Var}(\widehat{\rho}^{\mathrm{HE}}_{K, T}) =
\frac{4}{K} \zeta_w \rho(f, f) \rho(g, g)$ for $w \in C^2([0, 1])$. -/
theorem tendsto_variance_heEstimator
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {K : ℕ} [NeZero K] {Ω_rep : Type*}
    [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X P_rep) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc 0 1))
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 4 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ) :
    Tendsto (fun T : ℝ ↦ variance (heEstimator X w f g T) P_rep) atTop
      (𝓝 (4 * heWeightFactor w / (K : ℝ) * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two)) :=
  tendsto_variance_heEstimator_of_contDiffOn hdec hrep hf hg hF_L4 hG_L4
    (hchiF.mono_exponent (by norm_num)) hchiG hw

end Proposition2_6

end Papers.arxiv_2410_00278
end
end
