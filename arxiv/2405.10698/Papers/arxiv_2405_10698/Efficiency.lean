module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Roberts, Emir Sezik, Eloise Lardet,
   "Ratchet-mediated resetting: Current, efficiency, and exact solution", arXiv:2405.10698 (v2),
   https://arxiv.org/abs/2405.10698, DOI: https://doi.org/10.1088/1751-8121/ad62c9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10698.CurrentIdealAndSpeed

/-!
# Energetic Cost and Efficiency of Resetting: Exact Formulas, Bounds, and Ideal-Ratchet Limits

This module formalizes the core definitions, exact identities, and efficiency bounds of Section V
(`sec:Efficiency`, `main.tex` lines `462`–`521`) of `arXiv:2405.10698v2` (with asymptotic limits
and Figure 10 caption refutations in `EfficiencyLimits`):
1. Cycle-averaged work and cycle time from the MFPT renewal identity, dimensionful energy input
   rate $\dot{E}_i$ (`eq:energeticcostdefn`, Eq. `(28)`), and scaling bridge
   $\dot{E}_i = r D_0 \dot{\tilde{E}}_i$.
2. Exact closed-form dimensionless energy input rate $\dot{\tilde{E}}_i$
   (`eq:energeticcostexpr_exact`, Eq. `(29)`), strict positivity, and $\delta \mapsto 1 - \delta$
   reflection symmetry.
3. Integration-by-parts energy identity decomposing $\dot{\tilde{E}}_i$ into an apex potential
   contribution and quadratic phase-probability terms, yielding the rigorous efficiency bound
   $0 \le \eta < p_R < 1$ (and strict positivity for $\delta \neq 1/2$).
4. Efficiency parameter $\eta$ (`eq:efficiency_definition`, Eq. `(31)`), scale invariance
   $\eta_{\mathrm{dim}} = \eta$, explicit formula `eq:efficiency_explicit` (Eq. `(32)`), and
   ideal-ratchet expressions `eq:energeticcostexpr_limit` (Eq. `(30)`) and `eq:efficiency_limit`
   (Eq. `(33)`).

## Source correspondence

* Section V (`sec:Efficiency`), Eqs. `eq:energeticcostdefn`–`eq:efficiency_limit` and text lines
  `462`–`521` of `main.tex`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Cycle work, cycle time, and energy input rate `(28)`–`(29)` -/

/-- Average work done by the potential over a complete diffusion-resetting cycle (`main.tex:477`):
$\int_0^L V(x_0) P(x_0 | D)\,dx_0$ with $P(x_0 | D) = P_D(x_0) / p_D$. -/
noncomputable def dimfulCycleWork (L a h D₀ r : ℝ) : ℝ :=
  let p_D := normDiffProb (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
  ∫ x₀ in (0 : ℝ)..L, ratchetPotential h a L x₀ * (dimfulDiffDensity p_D L D₀ r x₀ / p_D)

theorem dimfulCycleWork_def (L a h D₀ r : ℝ) :
    dimfulCycleWork L a h D₀ r =
      ∫ x₀ in (0 : ℝ)..L,
        ratchetPotential h a L x₀ *
          (dimfulDiffDensity
            (normDiffProb (rescaledLength L D₀ r)
              (couplingStrength h D₀) (asymmetryParam a L))
            L D₀ r x₀ /
            normDiffProb (rescaledLength L D₀ r)
              (couplingStrength h D₀) (asymmetryParam a L)) := by
  rfl

/-- Average duration of a complete diffusion-resetting cycle (`main.tex:477`):
$\tau + \int_0^L T_R(x_0) P(x_0 | D)\,dx_0$. -/
noncomputable def dimfulMeanCycleTime (L a h D₀ r : ℝ) : ℝ :=
  let p_D := normDiffProb (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
  meanResetWaitTime r +
    ∫ x₀ in (0 : ℝ)..L, dimfulMFPT L a h D₀ x₀ * (dimfulDiffDensity p_D L D₀ r x₀ / p_D)

theorem dimfulMeanCycleTime_def (L a h D₀ r : ℝ) :
    dimfulMeanCycleTime L a h D₀ r =
      meanResetWaitTime r +
        ∫ x₀ in (0 : ℝ)..L,
          dimfulMFPT L a h D₀ x₀ *
            (dimfulDiffDensity
              (normDiffProb (rescaledLength L D₀ r)
                (couplingStrength h D₀) (asymmetryParam a L))
              L D₀ r x₀ /
              normDiffProb (rescaledLength L D₀ r)
                (couplingStrength h D₀) (asymmetryParam a L)) := by
  rfl

/-- Renewal cycle-time identity (`main.tex:477`, via `dimful_normalisation_mfpt_iff`):
the mean cycle time equals $1 / (r p_D)$. -/
theorem dimfulMeanCycleTime_eq {L a h D₀ r : ℝ}
    (ha0 : 0 < a) (haL : a < L) (hh : 0 < h) (hD : 0 < D₀) (hr : 0 < r) :
    dimfulMeanCycleTime L a h D₀ r =
      1 / (r * normDiffProb (rescaledLength L D₀ r)
        (couplingStrength h D₀) (asymmetryParam a L)) := by
  have hL : 0 < L := ha0.trans haL
  have hℓ := rescaledLength_pos hL hD hr
  have hκ := couplingStrength_pos hh hD
  have hδ := asymmetryParam_mem_Ioo ha0 haL
  set ℓ := rescaledLength L D₀ r
  set κ := couplingStrength h D₀
  set δ := asymmetryParam a L
  set p_D := normDiffProb ℓ κ δ
  have hpD_pos : 0 < p_D := (normDiffProb_mem_Ioo hℓ hκ hδ.1 hδ.2).1
  have hnorm : p_D + ((∫ x in (0 : ℝ)..(δ * ℓ), resetDensity1 p_D ℓ κ δ x) +
      (∫ x in (δ * ℓ)..ℓ, resetDensity2 p_D ℓ κ δ x)) = 1 := by
    have hsum := normDiffProb_add_normResetProb hℓ hκ hδ.1 hδ.2
    rwa [normResetProb_def, resetProb_def, resetProb1_def, resetProb2_def] at hsum
  have hmfpt := (dimful_normalisation_mfpt_iff hpD_pos hL hh ha0 haL hD hr).mp hnorm
  change p_D = meanResetWaitTime r / dimfulMeanCycleTime L a h D₀ r at hmfpt
  have hcycle_ne : dimfulMeanCycleTime L a h D₀ r ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hmfpt
    exact hpD_pos.ne' hmfpt
  rw [eq_div_iff hcycle_ne] at hmfpt
  rw [meanResetWaitTime_def] at hmfpt
  rw [eq_div_iff (mul_pos hr hpD_pos).ne']
  calc dimfulMeanCycleTime L a h D₀ r * (r * p_D)
      = (p_D * dimfulMeanCycleTime L a h D₀ r) * r := by ring
    _ = (1 / r) * r := by rw [← hmfpt]
    _ = 1 := one_div_mul_cancel hr.ne'

/-- Dimensionful steady-state rate of energy input `eq:energeticcostdefn` (Eq. `(28)`):
$\dot{E}_i = r \int_0^L V(x_0) P_D(x_0)\,dx_0$. -/
noncomputable def dimfulEnergyInputRate (L a h D₀ r : ℝ) : ℝ :=
  let p_D := normDiffProb (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
  r * ∫ x₀ in (0 : ℝ)..L, ratchetPotential h a L x₀ * dimfulDiffDensity p_D L D₀ r x₀

theorem dimfulEnergyInputRate_def (L a h D₀ r : ℝ) :
    dimfulEnergyInputRate L a h D₀ r =
      r * ∫ x₀ in (0 : ℝ)..L,
        ratchetPotential h a L x₀ *
          dimfulDiffDensity
            (normDiffProb (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L))
            L D₀ r x₀ := by
  rfl

/-- Cycle-work / cycle-time derivation of Eq. `(28)` (`main.tex:477`):
dividing `dimfulCycleWork` by `dimfulMeanCycleTime` yields `dimfulEnergyInputRate`. -/
theorem dimfulCycleWork_div_dimfulMeanCycleTime {L a h D₀ r : ℝ}
    (ha0 : 0 < a) (haL : a < L) (hh : 0 < h) (hD : 0 < D₀) (hr : 0 < r) :
    dimfulCycleWork L a h D₀ r / dimfulMeanCycleTime L a h D₀ r =
      dimfulEnergyInputRate L a h D₀ r := by
  have hL : 0 < L := ha0.trans haL
  have hℓ := rescaledLength_pos hL hD hr
  have hκ := couplingStrength_pos hh hD
  have hδ := asymmetryParam_mem_Ioo ha0 haL
  set p_D := normDiffProb (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
  have hpD_pos : 0 < p_D := (normDiffProb_mem_Ioo hℓ hκ hδ.1 hδ.2).1
  have hwork : dimfulCycleWork L a h D₀ r =
      (1 / p_D) *
        ∫ x₀ in (0 : ℝ)..L, ratchetPotential h a L x₀ * dimfulDiffDensity p_D L D₀ r x₀ := by
    rw [dimfulCycleWork_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x₀ _ ↦ ?_
    change ratchetPotential h a L x₀ * (dimfulDiffDensity p_D L D₀ r x₀ / p_D) =
      (1 / p_D) * (ratchetPotential h a L x₀ * dimfulDiffDensity p_D L D₀ r x₀)
    ring
  rw [hwork, dimfulMeanCycleTime_eq ha0 haL hh hD hr, dimfulEnergyInputRate_def]
  change (1 / p_D) *
      (∫ x₀ in (0 : ℝ)..L, ratchetPotential h a L x₀ * dimfulDiffDensity p_D L D₀ r x₀) /
      (1 / (r * p_D)) =
    r * ∫ x₀ in (0 : ℝ)..L, ratchetPotential h a L x₀ * dimfulDiffDensity p_D L D₀ r x₀
  field_simp [hpD_pos.ne', hr.ne']

/-- Dimensionless steady-state rate of energy input $\dot{\tilde{E}}_i =
\int_0^\ell \tilde{V}(\tilde{x}) \tilde{P}_D(\tilde{x})\,d\tilde{x}$. -/
noncomputable def dimlessEnergyInputRate (ℓ κ δ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..ℓ, dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x

theorem dimlessEnergyInputRate_def (ℓ κ δ : ℝ) :
    dimlessEnergyInputRate ℓ κ δ =
      ∫ x in (0 : ℝ)..ℓ, dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x := by rfl

/-- Scaling relation $\dot{E}_i = r D_0 \dot{\tilde{E}}_i$ between the dimensionful and
dimensionless energy input rates. -/
theorem dimfulEnergyInputRate_scaling {L a h D₀ r : ℝ}
    (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) :
    dimfulEnergyInputRate L a h D₀ r =
      r * D₀ *
        dimlessEnergyInputRate (rescaledLength L D₀ r) (couplingStrength h D₀)
          (asymmetryParam a L) := by
  have hL : 0 < L := ha0.trans haL
  have hσ := diffLengthScale_pos hD hr
  have hℓ := rescaledLength_pos hL hD hr
  have hδ := asymmetryParam_mem_Ioo ha0 haL
  set ℓ := rescaledLength L D₀ r
  set κ := couplingStrength h D₀
  set δ := asymmetryParam a L
  set p_D := normDiffProb ℓ κ δ
  have hcongr :
      (∫ x₀ in (0 : ℝ)..L, ratchetPotential h a L x₀ * dimfulDiffDensity p_D L D₀ r x₀) =
        ∫ x₀ in (0 : ℝ)..L,
          (D₀ / diffLengthScale D₀ r) *
            (dimlessPotential κ ℓ δ (x₀ / diffLengthScale D₀ r) *
              normDiffDensity ℓ κ δ (x₀ / diffLengthScale D₀ r)) := by
    refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
    rw [Set.uIcc_of_le hL.le] at hx₀
    have hV : ratchetPotential h a L x₀ =
        D₀ * dimlessPotential κ ℓ δ (x₀ / diffLengthScale D₀ r) := by
      rcases eq_or_lt_of_le hx₀.2 with hxL_eq | hxL
      · rw [hxL_eq, ratchetPotential_period ha0 haL,
          show L / diffLengthScale D₀ r = ℓ from (rescaledLength_def L D₀ r).symm,
          dimlessPotential_def, ratchetPotential_period (mul_pos hδ.1 hℓ)
            (mul_lt_of_lt_one_left hℓ hδ.2), mul_zero]
      · exact dimlessPotential_scaling hD hr ha0 haL ⟨hx₀.1, hxL⟩
    rw [hV, dimfulDiffDensity_def, normDiffDensity_def]
    ring
  rw [dimfulEnergyInputRate_def]
  change r * ∫ x₀ in (0 : ℝ)..L, ratchetPotential h a L x₀ * dimfulDiffDensity p_D L D₀ r x₀ =
    r * D₀ * dimlessEnergyInputRate ℓ κ δ
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div
      (fun x ↦ dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x) hσ.ne',
    zero_div, ← rescaledLength_def L D₀ r, smul_eq_mul, dimlessEnergyInputRate_def]
  field_simp [hσ.ne']
  dsimp only [ℓ]

/-- Exact closed-form energy input rate `eq:energeticcostexpr_exact` (Eq. `(29)`):
$\dot{\tilde{E}}_i = p_D \frac{\kappa \sinh(\delta\ell/2) \sinh((1-\delta)\ell/2)}
{\delta\ell(1-\delta)\sinh(\ell/2)}$. -/
theorem dimlessEnergyInputRate_eq {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    dimlessEnergyInputRate ℓ κ δ =
      normDiffProb ℓ κ δ *
        (κ * Real.sinh (δ * ℓ / 2) * Real.sinh ((1 - δ) * ℓ / 2) /
          (δ * ℓ * (1 - δ) * Real.sinh (ℓ / 2))) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hm0 : 0 ≤ δ * ℓ := (mul_pos hδ0 hℓ).le
  have hmL : δ * ℓ ≤ ℓ := mul_le_of_le_one_left hℓ.le hδ1.le
  have hS : Real.sinh (ℓ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hℓ)).ne'
  set p_D := normDiffProb ℓ κ δ
  have hcont_V : Continuous (dimlessPotential κ ℓ δ) := by
    rw [dimlessPotential_def]
    exact continuous_ratchetPotential (mul_pos hδ0 hℓ) (mul_lt_of_lt_one_left hℓ hδ1)
  have hcont_int : Continuous (fun x ↦ dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x) :=
    hcont_V.mul (by rw [funext (normDiffDensity_def ℓ κ δ)]; exact continuous_diffDensity p_D ℓ)
  have hsplit : dimlessEnergyInputRate ℓ κ δ =
      (∫ x in (0 : ℝ)..(δ * ℓ), dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x) +
        (∫ x in (δ * ℓ)..ℓ, dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x) := by
    rw [dimlessEnergyInputRate_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_int.intervalIntegrable 0 (δ * ℓ)) (hcont_int.intervalIntegrable (δ * ℓ) ℓ)]
  let G₁ : ℝ → ℝ := fun x ↦ x * Real.sinh (x - ℓ / 2) - Real.cosh (x - ℓ / 2)
  let G₂ : ℝ → ℝ := fun x ↦ (ℓ - x) * Real.sinh (x - ℓ / 2) + Real.cosh (x - ℓ / 2)
  have hG₁ : ∀ x ∈ Set.uIcc (0 : ℝ) (δ * ℓ),
      HasDerivAt G₁ (x * Real.cosh (x - ℓ / 2)) x := fun x _ ↦ by
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sinh (t - ℓ / 2)) (Real.cosh (x - ℓ / 2) * 1) x :=
      ((hasDerivAt_id x).sub_const (ℓ / 2)).sinh
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cosh (t - ℓ / 2)) (Real.sinh (x - ℓ / 2) * 1) x :=
      ((hasDerivAt_id x).sub_const (ℓ / 2)).cosh
    refine ((hasDerivAt_id x).mul hs |>.sub hc).congr_deriv ?_
    simp only [id_eq]; ring
  have hG₂ : ∀ x ∈ Set.uIcc (δ * ℓ) ℓ,
      HasDerivAt G₂ ((ℓ - x) * Real.cosh (x - ℓ / 2)) x := fun x _ ↦ by
    have hlx : HasDerivAt (fun t : ℝ ↦ ℓ - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub ℓ
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sinh (t - ℓ / 2)) (Real.cosh (x - ℓ / 2) * 1) x :=
      ((hasDerivAt_id x).sub_const (ℓ / 2)).sinh
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cosh (t - ℓ / 2)) (Real.sinh (x - ℓ / 2) * 1) x :=
      ((hasDerivAt_id x).sub_const (ℓ / 2)).cosh
    refine ((hlx.mul hs).add hc).congr_deriv ?_
    ring
  have hI1 : ∫ x in (0 : ℝ)..(δ * ℓ), dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x =
      (p_D / (2 * Real.sinh (ℓ / 2))) * dimlessGrad1 κ ℓ δ * (G₁ (δ * ℓ) - G₁ 0) := by
    have hcongr : ∫ x in (0 : ℝ)..(δ * ℓ), dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x =
        ∫ x in (0 : ℝ)..(δ * ℓ),
          (p_D / (2 * Real.sinh (ℓ / 2))) * dimlessGrad1 κ ℓ δ * (x * Real.cosh (x - ℓ / 2)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hm0] at hx
      have hV : dimlessPotential κ ℓ δ x = dimlessGrad1 κ ℓ δ * x := by
        rcases eq_or_lt_of_le hx.2 with rfl | hxlt
        · rw [dimlessPotential_def,
            ratchetPotential_apex (mul_pos hδ0 hℓ) (mul_lt_of_lt_one_left hℓ hδ1),
            dimlessGrad1_def]
          field_simp [hδ0.ne', hℓ.ne']
        · exact dimlessPotential_eq_left hℓ hδ1 hx.1 hxlt
      rw [hV, normDiffDensity_def, diffDensity_def]
      ring
    have hint1 : IntervalIntegrable (fun x ↦ x * Real.cosh (x - ℓ / 2)) volume 0 (δ * ℓ) :=
      (continuous_id.mul (Real.continuous_cosh.comp (continuous_id.sub continuous_const)))
        |>.intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG₁ hint1]
  have hI2 : ∫ x in (δ * ℓ)..ℓ, dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x =
      (p_D / (2 * Real.sinh (ℓ / 2))) * (-dimlessGrad2 κ ℓ δ) * (G₂ ℓ - G₂ (δ * ℓ)) := by
    have hcongr : ∫ x in (δ * ℓ)..ℓ, dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x =
        ∫ x in (δ * ℓ)..ℓ,
          (p_D / (2 * Real.sinh (ℓ / 2))) * (-dimlessGrad2 κ ℓ δ) *
            ((ℓ - x) * Real.cosh (x - ℓ / 2)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hmL] at hx
      rw [dimlessPotential_eq_right hℓ hδ0 hδ1 hx.1 hx.2, normDiffDensity_def, diffDensity_def]
      ring
    have hint2 : IntervalIntegrable (fun x ↦ (ℓ - x) * Real.cosh (x - ℓ / 2)) volume (δ * ℓ) ℓ :=
      ((continuous_const.sub continuous_id).mul
        (Real.continuous_cosh.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG₂ hint2]
  have hcosh_id : Real.cosh (ℓ / 2) - Real.cosh (δ * ℓ - ℓ / 2) =
      2 * Real.sinh (δ * ℓ / 2) * Real.sinh ((1 - δ) * ℓ / 2) := by
    have ha : ℓ / 2 = δ * ℓ / 2 + (1 - δ) * ℓ / 2 := by ring
    have hb : δ * ℓ - ℓ / 2 = δ * ℓ / 2 - (1 - δ) * ℓ / 2 := by ring
    rw [hb, ha, Real.cosh_add, Real.cosh_sub]
    ring
  rw [hsplit, hI1, hI2]
  dsimp only [G₁, G₂]
  rw [zero_sub, zero_mul, zero_sub, sub_self, zero_mul, zero_add,
    show ℓ - ℓ / 2 = ℓ / 2 by ring, Real.cosh_neg, dimlessGrad1_def, dimlessGrad2_def]
  have hcomb :
      (p_D / (2 * Real.sinh (ℓ / 2))) * (κ / (δ * ℓ)) *
          (δ * ℓ * Real.sinh (δ * ℓ - ℓ / 2) - Real.cosh (δ * ℓ - ℓ / 2) -
            (-Real.cosh (ℓ / 2))) +
        (p_D / (2 * Real.sinh (ℓ / 2))) * -(-κ / ((1 - δ) * ℓ)) *
          (Real.cosh (ℓ / 2) - ((ℓ - δ * ℓ) * Real.sinh (δ * ℓ - ℓ / 2) +
            Real.cosh (δ * ℓ - ℓ / 2))) =
        p_D * (κ * (Real.cosh (ℓ / 2) - Real.cosh (δ * ℓ - ℓ / 2)) /
          (2 * δ * ℓ * (1 - δ) * Real.sinh (ℓ / 2))) := by
    field_simp [hℓ.ne', hδ0.ne', h1δ.ne', hS]
    ring
  rw [hcomb, hcosh_id]
  field_simp [hℓ.ne', hδ0.ne', h1δ.ne', hS]

theorem dimlessEnergyInputRate_pos {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < dimlessEnergyInputRate ℓ κ δ := by
  rw [dimlessEnergyInputRate_eq hℓ hδ0 hδ1]
  have hpD := (normDiffProb_mem_Ioo hℓ hκ hδ0 hδ1).1
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hS : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
  have hS1 : 0 < Real.sinh (δ * ℓ / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hS2 : 0 < Real.sinh ((1 - δ) * ℓ / 2) := Real.sinh_pos_iff.mpr (by positivity)
  exact mul_pos hpD (div_pos (mul_pos (mul_pos hκ hS1) hS2) (by positivity))

/-- Reflection symmetry $\dot{\tilde{E}}_i(\ell, \kappa, 1 - \delta) =
\dot{\tilde{E}}_i(\ell, \kappa, \delta)$ (`main.tex:490, 515`). -/
theorem dimlessEnergyInputRate_reflect {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    dimlessEnergyInputRate ℓ κ (1 - δ) = dimlessEnergyInputRate ℓ κ δ := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hcomp :
      ∫ x in (0 : ℝ)..ℓ, dimlessPotential κ ℓ (1 - δ) x * normDiffDensity ℓ κ (1 - δ) x =
        ∫ x in (0 : ℝ)..ℓ,
          dimlessPotential κ ℓ (1 - δ) (ℓ - x) * normDiffDensity ℓ κ (1 - δ) (ℓ - x) := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left
        (fun x ↦ dimlessPotential κ ℓ (1 - δ) x * normDiffDensity ℓ κ (1 - δ) x) ℓ
        (a := 0) (b := ℓ)).symm
  rw [dimlessEnergyInputRate_def, dimlessEnergyInputRate_def, hcomp]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hℓ.le] at hx
  rw [dimlessPotential_reflect hℓ hδ0 hδ1 hx, normDiffDensity_def, normDiffDensity_def,
    diffDensity_symm, normDiffProb_reflect hℓ.ne' hδ0.ne' h1δ]

/-! ### Integration-by-parts energy identity and rigorous efficiency bounds -/

private lemma hasDerivAt_energy_ibp1 {p_D ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) :
    HasDerivAt
      (fun t : ℝ ↦
        dimlessGrad1 κ ℓ δ * (t * resetCurrent1 p_D ℓ κ δ t + resetDensity1 p_D ℓ κ δ t))
      (dimlessGrad1 κ ℓ δ * x * diffDensity p_D ℓ x -
        dimlessGrad1 κ ℓ δ ^ 2 * resetDensity1 p_D ℓ κ δ x) x := by
  have hJC : HasDerivAt (resetCurrent1 p_D ℓ κ δ) (diffDensity p_D ℓ x) x := by
    have hfun : resetCurrent1 p_D ℓ κ δ =
        fun t ↦ -diffCurrent p_D ℓ t - dimlessGrad1 κ ℓ δ * resetConstB1 p_D ℓ κ δ :=
      funext (resetCurrent1_eq p_D ℓ κ δ)
    rw [hfun]
    exact (((hasDerivAt_diffCurrent p_D ℓ x).neg).sub_const _).congr_deriv (by ring)
  have hPR : HasDerivAt (resetDensity1 p_D ℓ κ δ) (resetDensity1Deriv p_D ℓ κ δ x) x :=
    hasDerivAt_resetDensity1 hℓ hκ hδ0
  have hcomb := (((hasDerivAt_id x).mul hJC).add hPR).const_mul (dimlessGrad1 κ ℓ δ)
  refine hcomb.congr_deriv ?_
  have hc := resetCurrent1_def p_D ℓ κ δ x
  simp only [id_eq] at hc ⊢
  linear_combination dimlessGrad1 κ ℓ δ * hc

private lemma hasDerivAt_energy_ibp2 {p_D ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ1 : δ < 1) :
    HasDerivAt
      (fun t : ℝ ↦
        -dimlessGrad2 κ ℓ δ * ((ℓ - t) * resetCurrent2 p_D ℓ κ δ t - resetDensity2 p_D ℓ κ δ t))
      (-dimlessGrad2 κ ℓ δ * (ℓ - x) * diffDensity p_D ℓ x -
        dimlessGrad2 κ ℓ δ ^ 2 * resetDensity2 p_D ℓ κ δ x) x := by
  have hJC : HasDerivAt (resetCurrent2 p_D ℓ κ δ) (diffDensity p_D ℓ x) x := by
    have hfun : resetCurrent2 p_D ℓ κ δ =
        fun t ↦ -diffCurrent p_D ℓ t - dimlessGrad2 κ ℓ δ * resetConstB2 p_D ℓ κ δ :=
      funext (resetCurrent2_eq p_D ℓ κ δ)
    rw [hfun]
    exact (((hasDerivAt_diffCurrent p_D ℓ x).neg).sub_const _).congr_deriv (by ring)
  have hlx : HasDerivAt (fun t : ℝ ↦ ℓ - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub ℓ
  have hPR : HasDerivAt (resetDensity2 p_D ℓ κ δ) (resetDensity2Deriv p_D ℓ κ δ x) x :=
    hasDerivAt_resetDensity2 hℓ hκ hδ1
  have hcomb := (((hlx.mul hJC).sub hPR)).const_mul (-dimlessGrad2 κ ℓ δ)
  refine hcomb.congr_deriv ?_
  have hc := resetCurrent2_def p_D ℓ κ δ x
  linear_combination dimlessGrad2 κ ℓ δ * hc

/-- Exact integration-by-parts energy identity decomposing $\dot{\tilde{E}}_i$ into an apex
potential term and quadratic region resetting-probability terms:
$\dot{\tilde{E}}_i = \frac{\kappa}{\delta(1-\delta)\ell} \tilde{P}_R(\delta\ell) +
\left(\frac{\kappa}{\ell}\right)^2\left(\frac{p_R^{[1]}}{\delta^2} +
\frac{p_R^{[2]}}{(1-\delta)^2}\right)$. -/
theorem dimlessEnergyInputRate_eq_ibp {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    dimlessEnergyInputRate ℓ κ δ =
      (κ / (δ * (1 - δ) * ℓ)) * normResetDensity ℓ κ δ (δ * ℓ) +
        (κ / ℓ) ^ 2 * (normResetProb1 ℓ κ δ / δ ^ 2 + normResetProb2 ℓ κ δ / (1 - δ) ^ 2) := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hm0 : 0 ≤ δ * ℓ := (mul_pos hδ0 hℓ).le
  have hmL : δ * ℓ ≤ ℓ := mul_le_of_le_one_left hℓ.le hδ1.le
  set p_D := normDiffProb ℓ κ δ
  have hcont_V : Continuous (dimlessPotential κ ℓ δ) := by
    rw [dimlessPotential_def]
    exact continuous_ratchetPotential (mul_pos hδ0 hℓ) (mul_lt_of_lt_one_left hℓ hδ1)
  have hcont_int : Continuous (fun x ↦ dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x) :=
    hcont_V.mul (by rw [funext (normDiffDensity_def ℓ κ δ)]; exact continuous_diffDensity p_D ℓ)
  have hsplit : dimlessEnergyInputRate ℓ κ δ =
      (∫ x in (0 : ℝ)..(δ * ℓ), dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x) +
        (∫ x in (δ * ℓ)..ℓ, dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x) := by
    rw [dimlessEnergyInputRate_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_int.intervalIntegrable 0 (δ * ℓ)) (hcont_int.intervalIntegrable (δ * ℓ) ℓ)]
  have hcont1_V : Continuous (fun x : ℝ ↦ dimlessGrad1 κ ℓ δ * x * diffDensity p_D ℓ x) :=
    (continuous_const.mul continuous_id).mul (continuous_diffDensity p_D ℓ)
  have hcont1_P : Continuous (fun x : ℝ ↦ dimlessGrad1 κ ℓ δ ^ 2 * resetDensity1 p_D ℓ κ δ x) :=
    continuous_const.mul (continuous_resetDensity1 p_D ℓ κ δ)
  have hcont2_V : Continuous (fun x : ℝ ↦ -dimlessGrad2 κ ℓ δ * (ℓ - x) * diffDensity p_D ℓ x) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).mul (continuous_diffDensity p_D ℓ)
  have hcont2_P : Continuous (fun x : ℝ ↦ dimlessGrad2 κ ℓ δ ^ 2 * resetDensity2 p_D ℓ κ δ x) :=
    continuous_const.mul (continuous_resetDensity2 p_D ℓ κ δ)
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_energy_ibp1 (p_D := p_D) hℓ hκ hδ0)
    ((hcont1_V.sub hcont1_P).intervalIntegrable 0 (δ * ℓ))
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_energy_ibp2 (p_D := p_D) hℓ hκ hδ1)
    ((hcont2_V.sub hcont2_P).intervalIntegrable (δ * ℓ) ℓ)
  rw [intervalIntegral.integral_sub (hcont1_V.intervalIntegrable _ _)
    (hcont1_P.intervalIntegrable _ _)] at hftc1
  rw [intervalIntegral.integral_sub (hcont2_V.intervalIntegrable _ _)
    (hcont2_P.intervalIntegrable _ _)] at hftc2
  have hcongr1 : ∫ x in (0 : ℝ)..(δ * ℓ), dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x =
      ∫ x in (0 : ℝ)..(δ * ℓ), dimlessGrad1 κ ℓ δ * x * diffDensity p_D ℓ x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hm0] at hx
    have hV : dimlessPotential κ ℓ δ x = dimlessGrad1 κ ℓ δ * x := by
      rcases eq_or_lt_of_le hx.2 with rfl | hxlt
      · rw [dimlessPotential_def,
          ratchetPotential_apex (mul_pos hδ0 hℓ) (mul_lt_of_lt_one_left hℓ hδ1),
          dimlessGrad1_def]
        field_simp [hδ0.ne', hℓ.ne']
      · exact dimlessPotential_eq_left hℓ hδ1 hx.1 hxlt
    rw [hV, normDiffDensity_def]
  have hcongr2 : ∫ x in (δ * ℓ)..ℓ, dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x =
      ∫ x in (δ * ℓ)..ℓ, -dimlessGrad2 κ ℓ δ * (ℓ - x) * diffDensity p_D ℓ x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hmL] at hx
    rw [dimlessPotential_eq_right hℓ hδ0 hδ1 hx.1 hx.2, normDiffDensity_def]
  have hp1 : ∫ x in (0 : ℝ)..(δ * ℓ), dimlessGrad1 κ ℓ δ ^ 2 * resetDensity1 p_D ℓ κ δ x =
      dimlessGrad1 κ ℓ δ ^ 2 * normResetProb1 ℓ κ δ := by
    rw [intervalIntegral.integral_const_mul, normResetProb1_def, resetProb1_def]
  have hp2 : ∫ x in (δ * ℓ)..ℓ, dimlessGrad2 κ ℓ δ ^ 2 * resetDensity2 p_D ℓ κ δ x =
      dimlessGrad2 κ ℓ δ ^ 2 * normResetProb2 ℓ κ δ := by
    rw [intervalIntegral.integral_const_mul, normResetProb2_def, resetProb2_def]
  have hI1 : ∫ x in (0 : ℝ)..(δ * ℓ), dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x =
      dimlessGrad1 κ ℓ δ *
          (δ * ℓ * resetCurrent1 p_D ℓ κ δ (δ * ℓ) + resetDensity1 p_D ℓ κ δ (δ * ℓ)) +
        dimlessGrad1 κ ℓ δ ^ 2 * normResetProb1 ℓ κ δ := by
    rw [hcongr1]
    rw [zero_mul, zero_add, resetDensity1_zero, mul_zero, sub_zero] at hftc1
    linarith [hftc1, hp1]
  have hI2 : ∫ x in (δ * ℓ)..ℓ, dimlessPotential κ ℓ δ x * normDiffDensity ℓ κ δ x =
      dimlessGrad2 κ ℓ δ *
          ((ℓ - δ * ℓ) * resetCurrent2 p_D ℓ κ δ (δ * ℓ) - resetDensity2 p_D ℓ κ δ (δ * ℓ)) +
        dimlessGrad2 κ ℓ δ ^ 2 * normResetProb2 ℓ κ δ := by
    rw [hcongr2]
    rw [sub_self, zero_mul, zero_sub, resetDensity2_length hℓ.ne' h1δ, neg_zero, mul_zero,
      zero_sub] at hftc2
    linarith [hftc2, hp2]
  have hapex_val : normResetDensity ℓ κ δ (δ * ℓ) = resetDensity2 p_D ℓ κ δ (δ * ℓ) := by
    rw [normResetDensity_def, resetDensity_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl _ h))]
  have hapex_eq : resetDensity1 p_D ℓ κ δ (δ * ℓ) = resetDensity2 p_D ℓ κ δ (δ * ℓ) :=
    resetDensity_apex hℓ.ne' hκ.ne' hδ0.ne' h1δ
  have hcurr_eq : resetCurrent1 p_D ℓ κ δ (δ * ℓ) = resetCurrent2 p_D ℓ κ δ (δ * ℓ) :=
    resetCurrent_apex hℓ.ne' hδ0.ne' h1δ
  rw [hsplit, hI1, hI2, hapex_eq, hcurr_eq, hapex_val, dimlessGrad1_def, dimlessGrad2_def]
  field_simp [hℓ.ne', hδ0.ne', h1δ]
  ring

/-- Dimensionless efficiency parameter `eq:efficiency_definition` (Eq. `(31)`):
$\eta = \langle \tilde{v} \rangle^2 / \dot{\tilde{E}}_i$. -/
noncomputable def efficiency (ℓ κ δ : ℝ) : ℝ :=
  dimlessMeanSpeed ℓ κ δ ^ 2 / dimlessEnergyInputRate ℓ κ δ

theorem efficiency_def (ℓ κ δ : ℝ) :
    efficiency ℓ κ δ = dimlessMeanSpeed ℓ κ δ ^ 2 / dimlessEnergyInputRate ℓ κ δ := by rfl

/-- Dimensionful efficiency parameter $\eta_{\mathrm{dim}} = \langle v \rangle^2 / \dot{E}_i$
(`main.tex:511`). -/
noncomputable def dimfulEfficiency (L a h D₀ r : ℝ) : ℝ :=
  dimfulMeanSpeed L a h D₀ r ^ 2 / dimfulEnergyInputRate L a h D₀ r

theorem dimfulEfficiency_def (L a h D₀ r : ℝ) :
    dimfulEfficiency L a h D₀ r =
      dimfulMeanSpeed L a h D₀ r ^ 2 / dimfulEnergyInputRate L a h D₀ r := by rfl

/-- Scale invariance of the efficiency (`main.tex:511`):
$\langle v \rangle^2 / \dot{E}_i = \langle \tilde{v} \rangle^2 / \dot{\tilde{E}}_i$. -/
theorem dimfulEfficiency_eq_efficiency {L a h D₀ r : ℝ}
    (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) :
    dimfulEfficiency L a h D₀ r =
      efficiency (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L) := by
  have hσ2 : diffLengthScale D₀ r ^ 2 = D₀ / r := diffLengthScale_sq hD.le hr
  have hscale_sq : (diffLengthScale D₀ r / meanResetWaitTime r) ^ 2 = r * D₀ := by
    rw [div_pow, hσ2, meanResetWaitTime_def]
    field_simp [hr.ne']
  rw [dimfulEfficiency_def, efficiency_def, dimfulMeanSpeed_scaling hD hr, mul_pow, hscale_sq,
    dimfulEnergyInputRate_scaling ha0 haL hD hr]
  exact mul_div_mul_left _ _ (mul_pos hr hD).ne'

/-- Explicit probability-and-parameter formula `eq:efficiency_explicit` (Eq. `(32)`):
$\eta = \frac{1}{p_D} \left(\frac{p_R^{[2]}}{1-\delta} - \frac{p_R^{[1]}}{\delta}\right)^2
\frac{\kappa \delta (1 - \delta) \sinh(\ell / 2)}
{\ell \sinh(\delta\ell / 2) \sinh((1 - \delta)\ell / 2)}$. -/
theorem efficiency_eq {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    efficiency ℓ κ δ =
      (1 / normDiffProb ℓ κ δ) *
        (normResetProb2 ℓ κ δ / (1 - δ) - normResetProb1 ℓ κ δ / δ) ^ 2 *
        (κ * δ * (1 - δ) * Real.sinh (ℓ / 2) /
          (ℓ * Real.sinh (δ * ℓ / 2) * Real.sinh ((1 - δ) * ℓ / 2))) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hpD : normDiffProb ℓ κ δ ≠ 0 := (normDiffProb_mem_Ioo hℓ hκ hδ0 hδ1).1.ne'
  have hS : Real.sinh (ℓ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hℓ)).ne'
  have hS1 : Real.sinh (δ * ℓ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hS2 : Real.sinh ((1 - δ) * ℓ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  rw [efficiency_def, dimlessMeanSpeed_def, normNetCurrent_eq_prob_diff hℓ hκ hδ0 hδ1,
    dimlessEnergyInputRate_eq hℓ hδ0 hδ1]
  field_simp [hℓ.ne', hκ.ne', hδ0.ne', h1δ.ne', hpD, hS, hS1, hS2]

/-- Reflection symmetry $\eta(\ell, \kappa, 1 - \delta) = \eta(\ell, \kappa, \delta)$
(`main.tex:515`). -/
theorem efficiency_reflect {ℓ κ δ : ℝ} (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    efficiency ℓ κ (1 - δ) = efficiency ℓ κ δ := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  rw [efficiency_def, efficiency_def, dimlessMeanSpeed_def, dimlessMeanSpeed_def,
    normNetCurrent_reflect hℓ.ne' hδ0.ne' h1δ,
    dimlessEnergyInputRate_reflect hℓ hδ0 hδ1]
  ring

/-- Vanishing efficiency at symmetry $\eta(\ell, \kappa, 1/2) = 0$. -/
theorem efficiency_half {ℓ : ℝ} (hℓ : ℓ ≠ 0) (κ : ℝ) : efficiency ℓ κ (1 / 2) = 0 := by
  rw [efficiency_def, dimlessMeanSpeed_def, normNetCurrent_half hℓ, zero_mul,
    sq, zero_mul, zero_div]

theorem efficiency_nonneg {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ efficiency ℓ κ δ := by
  rw [efficiency_def]
  exact div_nonneg (sq_nonneg _) (dimlessEnergyInputRate_pos hℓ hκ hδ0 hδ1).le

theorem efficiency_pos_of_ne_half {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hne : δ ≠ 1 / 2) :
    0 < efficiency ℓ κ δ := by
  have hj : normNetCurrent ℓ κ δ ≠ 0 := mt (normNetCurrent_eq_zero_iff hℓ hκ hδ0 hδ1).mp hne
  have hv : dimlessMeanSpeed ℓ κ δ ≠ 0 := by
    rw [dimlessMeanSpeed_def]; exact mul_ne_zero hj hℓ.ne'
  rw [efficiency_def]
  exact div_pos (sq_pos_of_ne_zero hv) (dimlessEnergyInputRate_pos hℓ hκ hδ0 hδ1)

/-- Rigorous Cauchy-Schwarz upper bound `efficiency ℓ κ δ < normResetProb ℓ κ δ`, sharpening
the `0 ≤ η < 1` bound in `main.tex:511` via `dimlessEnergyInputRate_eq_ibp`. -/
theorem efficiency_lt_normResetProb {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    efficiency ℓ κ δ < normResetProb ℓ κ δ := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hpD := (normDiffProb_mem_Ioo hℓ hκ hδ0 hδ1).1
  have hp1_pos : 0 < normResetProb1 ℓ κ δ := by
    rw [normResetProb1_def]; exact resetProb1_pos hpD hℓ hκ hδ0 hδ1
  have hp2_pos : 0 < normResetProb2 ℓ κ δ := by
    rw [normResetProb2_def]; exact resetProb2_pos hpD hℓ hκ hδ0 hδ1
  have hapex_pos : 0 < normResetDensity ℓ κ δ (δ * ℓ) := by
    rw [normResetDensity_def, resetDensity_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl _ h))]
    exact resetDensity2_pos hpD hℓ hκ hδ0 hδ1 le_rfl (mul_lt_of_lt_one_left hℓ hδ1)
  have hE_pos := dimlessEnergyInputRate_pos hℓ hκ hδ0 hδ1
  have hpR_eq : normResetProb ℓ κ δ = normResetProb1 ℓ κ δ + normResetProb2 ℓ κ δ := by
    rw [normResetProb_def, resetProb_def, ← normResetProb1_def, ← normResetProb2_def]
  have hcs_id :
      normResetProb ℓ κ δ * (normResetProb1 ℓ κ δ / δ ^ 2 + normResetProb2 ℓ κ δ / (1 - δ) ^ 2) -
          (normResetProb2 ℓ κ δ / (1 - δ) - normResetProb1 ℓ κ δ / δ) ^ 2 =
        normResetProb1 ℓ κ δ * normResetProb2 ℓ κ δ * (1 / δ + 1 / (1 - δ)) ^ 2 := by
    rw [hpR_eq]
    field_simp [hδ0.ne', h1δ.ne']
    ring
  have hcs_lt :
      (normResetProb2 ℓ κ δ / (1 - δ) - normResetProb1 ℓ κ δ / δ) ^ 2 <
        normResetProb ℓ κ δ *
          (normResetProb1 ℓ κ δ / δ ^ 2 + normResetProb2 ℓ κ δ / (1 - δ) ^ 2) := by
    have hdiff_pos :
        0 < normResetProb1 ℓ κ δ * normResetProb2 ℓ κ δ * (1 / δ + 1 / (1 - δ)) ^ 2 :=
      mul_pos (mul_pos hp1_pos hp2_pos) (sq_pos_of_pos (by positivity))
    linarith
  have hv_sq : dimlessMeanSpeed ℓ κ δ ^ 2 =
      (κ / ℓ) ^ 2 * (normResetProb2 ℓ κ δ / (1 - δ) - normResetProb1 ℓ κ δ / δ) ^ 2 := by
    rw [dimlessMeanSpeed_def, normNetCurrent_eq_prob_diff hℓ hκ hδ0 hδ1]
    field_simp [hℓ.ne']
  have hapex_term : 0 < (κ / (δ * (1 - δ) * ℓ)) * normResetDensity ℓ κ δ (δ * ℓ) :=
    mul_pos (by positivity) hapex_pos
  have hpR_pos : 0 < normResetProb ℓ κ δ := by rw [hpR_eq]; positivity
  rw [efficiency_def, div_lt_iff₀ hE_pos, dimlessEnergyInputRate_eq_ibp hℓ hκ hδ0 hδ1, hv_sq]
  have h1 : (κ / ℓ) ^ 2 * (normResetProb2 ℓ κ δ / (1 - δ) - normResetProb1 ℓ κ δ / δ) ^ 2 <
      (κ / ℓ) ^ 2 * (normResetProb ℓ κ δ *
        (normResetProb1 ℓ κ δ / δ ^ 2 + normResetProb2 ℓ κ δ / (1 - δ) ^ 2)) :=
    mul_lt_mul_of_pos_left hcs_lt (sq_pos_of_pos (div_pos hκ hℓ))
  have h2 : (κ / ℓ) ^ 2 * (normResetProb ℓ κ δ *
        (normResetProb1 ℓ κ δ / δ ^ 2 + normResetProb2 ℓ κ δ / (1 - δ) ^ 2)) <
      normResetProb ℓ κ δ * ((κ / (δ * (1 - δ) * ℓ)) * normResetDensity ℓ κ δ (δ * ℓ) +
        (κ / ℓ) ^ 2 * (normResetProb1 ℓ κ δ / δ ^ 2 + normResetProb2 ℓ κ δ / (1 - δ) ^ 2)) := by
    have hmul := mul_pos hpR_pos hapex_term
    linarith
  exact h1.trans h2

theorem efficiency_lt_one_sub_normDiffProb {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    efficiency ℓ κ δ < 1 - normDiffProb ℓ κ δ := by
  have h := efficiency_lt_normResetProb hℓ hκ hδ0 hδ1
  linarith [normDiffProb_add_normResetProb hℓ hκ hδ0 hδ1]

theorem efficiency_lt_one {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    efficiency ℓ κ δ < 1 :=
  (efficiency_lt_normResetProb hℓ hκ hδ0 hδ1).trans (normResetProb_mem_Ioo hℓ hκ hδ0 hδ1).2

theorem efficiency_mem_Ioo_of_ne_half {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hne : δ ≠ 1 / 2) :
    efficiency ℓ κ δ ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨efficiency_pos_of_ne_half hℓ hκ hδ0 hδ1 hne, efficiency_lt_one hℓ hκ hδ0 hδ1⟩

/-! ### Ideal-ratchet energy input rate `(30)` and efficiency `(33)` -/

/-- Ideal-ratchet ($\delta \to 0^+$ or $\delta \to 1^-$) dimensionless energy input rate
`eq:energeticcostexpr_limit` (Eq. `(30)`): $p_D^{\mathrm{ideal}} (\kappa / 2)$. -/
noncomputable def idealRatchetEnergyInputRate (ℓ κ : ℝ) : ℝ :=
  idealRatchetNormDiffProb ℓ κ * (κ / 2)

theorem idealRatchetEnergyInputRate_def (ℓ κ : ℝ) :
    idealRatchetEnergyInputRate ℓ κ = idealRatchetNormDiffProb ℓ κ * (κ / 2) := by rfl

/-- Equality of both forms in Eq. `(30)` (`eq:energeticcostexpr_limit`) away from the removable
singularity $\kappa = \ell$. -/
theorem idealRatchetEnergyInputRate_eq {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) (hne : κ ≠ ℓ) :
    idealRatchetEnergyInputRate ℓ κ =
      κ * (κ ^ 2 - ℓ ^ 2) * (Real.exp κ - 1) * (Real.exp ℓ - 1) / idealRatchetDenom ℓ κ := by
  have hden := idealRatchetDenom_ne_zero hℓ hκ hne
  rw [idealRatchetEnergyInputRate_def, idealRatchetNormDiffProb_of_ne hne]
  field_simp [hden]

theorem idealRatchetEnergyInputRate_pos {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    0 < idealRatchetEnergyInputRate ℓ κ :=
  mul_pos (idealRatchetNormDiffProb_pos hℓ hκ) (half_pos hκ)

/-- Ideal-ratchet ($\delta \to 0^+$ or $\delta \to 1^-$) efficiency `eq:efficiency_limit`
(Eq. `(33)`), smoothly extended across the removable singularity $\kappa = \ell$:
$\frac{\kappa \ell^2 (\ell \coth(\ell/2) - \kappa \coth(\kappa/2))^2}
{(\ell^2 - \kappa^2)(2(\ell^2 - \kappa^2) + \ell^3\coth(\ell/2) -
\ell^2\kappa\coth(\kappa/2))}$ for $\kappa \ne \ell$, and
$\frac{\ell^2 w^2}{2(4\ell + \ell^2 w)}$ with
$w = \coth(\ell/2) - \frac{\ell/2}{\sinh^2(\ell/2)}$ at $\kappa = \ell$. -/
noncomputable def idealRatchetEfficiency (ℓ κ : ℝ) : ℝ :=
  if κ = ℓ then
    ℓ ^ 2 * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2) ^ 2 /
      (2 * (4 * ℓ + ℓ ^ 2 * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2)))
  else
    κ * ℓ ^ 2 * (ℓ * Real.coth (ℓ / 2) - κ * Real.coth (κ / 2)) ^ 2 /
      ((ℓ ^ 2 - κ ^ 2) *
        (2 * (ℓ ^ 2 - κ ^ 2) + ℓ ^ 3 * Real.coth (ℓ / 2) - ℓ ^ 2 * κ * Real.coth (κ / 2)))

theorem idealRatchetEfficiency_def (ℓ κ : ℝ) :
    idealRatchetEfficiency ℓ κ =
      if κ = ℓ then
        ℓ ^ 2 * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2) ^ 2 /
          (2 * (4 * ℓ + ℓ ^ 2 * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2)))
      else
        κ * ℓ ^ 2 * (ℓ * Real.coth (ℓ / 2) - κ * Real.coth (κ / 2)) ^ 2 /
          ((ℓ ^ 2 - κ ^ 2) *
            (2 * (ℓ ^ 2 - κ ^ 2) + ℓ ^ 3 * Real.coth (ℓ / 2) -
              ℓ ^ 2 * κ * Real.coth (κ / 2))) := by
  rfl

theorem idealRatchetEfficiency_of_ne {ℓ κ : ℝ} (hne : κ ≠ ℓ) :
    idealRatchetEfficiency ℓ κ =
      κ * ℓ ^ 2 * (ℓ * Real.coth (ℓ / 2) - κ * Real.coth (κ / 2)) ^ 2 /
        ((ℓ ^ 2 - κ ^ 2) *
          (2 * (ℓ ^ 2 - κ ^ 2) + ℓ ^ 3 * Real.coth (ℓ / 2) -
            ℓ ^ 2 * κ * Real.coth (κ / 2))) :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)

theorem idealRatchetEfficiency_diag (ℓ : ℝ) :
    idealRatchetEfficiency ℓ ℓ =
      ℓ ^ 2 * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2) ^ 2 /
        (2 * (4 * ℓ + ℓ ^ 2 * (Real.coth (ℓ / 2) - (ℓ / 2) / Real.sinh (ℓ / 2) ^ 2))) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

private lemma coth_half_eq_exp_quot {u : ℝ} (hu : 0 < u) :
    Real.coth (u / 2) = (Real.exp u + 1) / (Real.exp u - 1) := by
  have heu : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
  have hsu : Real.sinh (u / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hu)).ne'
  have hex_ne : Real.exp (u / 2) ≠ 0 := Real.exp_ne_zero _
  have hsq : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]; congr 1; ring
  have hinv : Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Real.coth_def]
  refine (div_eq_div_iff hsu heu).mpr ?_
  rw [Real.cosh_eq, Real.sinh_eq]
  apply mul_right_cancel₀ hex_ne
  calc ((Real.exp (u / 2) + Real.exp (-(u / 2))) / 2) * (Real.exp u - 1) * Real.exp (u / 2)
      = ((Real.exp u + 1) / 2) * (Real.exp u - 1) := by
        linear_combination ((Real.exp u - 1) / 2) * (hsq + hinv)
    _ = ((Real.exp u - 1) / 2) * (Real.exp u + 1) := by ring
    _ = (Real.exp u + 1) * ((Real.exp (u / 2) - Real.exp (-(u / 2))) / 2) * Real.exp (u / 2) := by
        linear_combination -((Real.exp u + 1) / 2) * (hsq - hinv)

/-- Equivalence between Eq. `(33)` (`idealRatchetEfficiency`) and
$(\tilde{J}_{\mathrm{ideal}} \ell)^2 / \dot{\tilde{E}}_{i,\mathrm{ideal}}$ for all
$\ell, \kappa > 0$. -/
theorem idealRatchetEfficiency_eq {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    idealRatchetEfficiency ℓ κ =
      (idealRatchetCurrent ℓ κ * ℓ) ^ 2 / idealRatchetEnergyInputRate ℓ κ := by
  by_cases hne : κ = ℓ
  · subst hne
    have hw := coth_sub_div_sinh_sq_pos (half_pos hκ)
    have hden : 4 * κ + κ ^ 2 * (Real.coth (κ / 2) - (κ / 2) / Real.sinh (κ / 2) ^ 2) ≠ 0 := by
      positivity
    rw [idealRatchetEfficiency_diag, idealRatchetCurrent_diag, idealRatchetEnergyInputRate_def,
      idealRatchetNormDiffProb_diag]
    field_simp [hκ.ne', hden]
    ring
  · have heκ : Real.exp κ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hκ)).ne'
    have heℓ : Real.exp ℓ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)).ne'
    have hkl : ℓ ^ 2 - κ ^ 2 ≠ 0 := by
      intro h
      rcases mul_eq_zero.mp (by linear_combination h : (ℓ - κ) * (ℓ + κ) = 0) with h1 | h2
      · exact (Ne.symm hne) (sub_eq_zero.mp h1)
      · linarith
    have hlk : κ ^ 2 - ℓ ^ 2 ≠ 0 := fun h ↦ hkl (by linear_combination -h)
    have hden := idealRatchetDenom_ne_zero hℓ hκ hne
    have hden_eq := idealRatchetDenom_eq_coth hℓ hκ
    set d := 2 * (ℓ ^ 2 - κ ^ 2) + ℓ ^ 3 * Real.coth (ℓ / 2) - ℓ ^ 2 * κ * Real.coth (κ / 2)
    have hfac : d ≠ 0 := by
      intro hzero
      rw [show 2 * (κ ^ 2 - ℓ ^ 2) + ℓ ^ 2 * (κ * Real.coth (κ / 2) - ℓ * Real.coth (ℓ / 2)) =
          -d by dsimp only [d]; ring, hzero, neg_zero, mul_zero] at hden_eq
      exact hden hden_eq
    have hnum :
        κ ^ 2 * (Real.exp ℓ - 1) * (Real.exp κ + 1) -
            κ * ℓ * (Real.exp ℓ + 1) * (Real.exp κ - 1) =
          κ * (Real.exp κ - 1) * (Real.exp ℓ - 1) *
            (κ * Real.coth (κ / 2) - ℓ * Real.coth (ℓ / 2)) := by
      rw [coth_half_eq_exp_quot hℓ, coth_half_eq_exp_quot hκ]
      field_simp [heκ, heℓ]
    rw [idealRatchetEfficiency_of_ne hne, idealRatchetCurrent_of_ne hne, hnum,
      idealRatchetEnergyInputRate_eq hℓ hκ hne, hden_eq]
    rw [show 2 * (κ ^ 2 - ℓ ^ 2) + ℓ ^ 2 * (κ * Real.coth (κ / 2) - ℓ * Real.coth (ℓ / 2)) =
        -d by dsimp only [d]; ring]
    change κ * ℓ ^ 2 * (ℓ * Real.coth (ℓ / 2) - κ * Real.coth (κ / 2)) ^ 2 /
        ((ℓ ^ 2 - κ ^ 2) * d) =
      (κ * (Real.exp κ - 1) * (Real.exp ℓ - 1) *
          (κ * Real.coth (κ / 2) - ℓ * Real.coth (ℓ / 2)) /
        ((Real.exp κ - 1) * (Real.exp ℓ - 1) * -d) * ℓ) ^ 2 /
      (κ * (κ ^ 2 - ℓ ^ 2) * (Real.exp κ - 1) * (Real.exp ℓ - 1) /
        ((Real.exp κ - 1) * (Real.exp ℓ - 1) * -d))
    field_simp [hκ.ne', heκ, heℓ, hkl, hlk, hfac]
    ring

theorem idealRatchetEfficiency_pos {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    0 < idealRatchetEfficiency ℓ κ := by
  rw [idealRatchetEfficiency_eq hℓ hκ]
  exact div_pos (sq_pos_of_ne_zero (mul_ne_zero (idealRatchetCurrent_pos hℓ hκ).ne' hℓ.ne'))
    (idealRatchetEnergyInputRate_pos hℓ hκ)

end

end Papers.arxiv_2405_10698
