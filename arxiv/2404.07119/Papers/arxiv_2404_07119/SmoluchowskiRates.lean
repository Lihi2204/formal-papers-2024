module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio J. del Razo, Margarita Kostré,
   "Open reaction-diffusion systems: bridging probabilistic theory and simulations across
   scales", arXiv:2404.07119 (v1), https://arxiv.org/abs/2404.07119, DOI:
   https://doi.org/10.1088/1751-8121/adc520. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2404_07119.SmoluchowskiLimit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-! # Smoluchowski BVP Uniqueness, Effective Rates, and Spherical Jump Generator

Formalizes the Smoluchowski steady-state uniqueness, effective reaction rates (Section 4.3,
`sec:diffinflCDMElimit`), and spherical-boundary discrete jump-rate generator (Section 6.1,
`sec:simulationsA`) of del Razo and Kostré (`arXiv:2404.07119v1`) under standard Lean axioms:
1. Finite-`R` Smoluchowski steady-state ODE, Robin/Dirichlet BCs, BVP uniqueness, joint
   non-vacuity witness (`smoluchowskiSteady_satisfies_bvp`), `R → ∞` flux limit to
   `diffInfluencedRate`, and `κ → ∞` limit to `smoluchowskiRate` (`eqSmolsrates`).
2. Strict positivity and upper bound `0 < k̂_D(κ) < k_S`, plus Doi volume-reactivity effective
   rate `doiDiffRate`, `C¹` steady-state profile `doiSteady`, ODEs, far-field limit, flux
   identity, strict bounds `0 < k_D(λ_0) < k_S`, and `λ_0 → ∞` limit (`eqSmolsrates`).
3. Spherical discrete inward and outward jump rates `sphericalInJumpRate` and
   `sphericalOutJumpRate` (`sec:simulationsA`), nonnegativity, exact surface-area flux balance,
   and exact `Δr → 0⁺` generator limit `D (f''(R) + (2 / R) f'(R))`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_07119

open Filter MeasureTheory Set
open scoped Topology Interval

private theorem hasDerivAt_const_div_id {a r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ a / s) (-a / r ^ 2) r :=
  ((hasDerivAt_const r a).fun_div (hasDerivAt_id r) hr).congr_deriv (by simp only [id_eq]; ring)

private theorem hasDerivAt_ite_le {fL fR dL dR : ℝ → ℝ} {a r : ℝ} (hr : 0 < r)
    (hfL : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt fL (dL t) t)
    (hfR : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt fR (dR t) t) (hval : fL a = fR a) (hder : dL a = dR a) :
    HasDerivAt (fun t ↦ if t ≤ a then fL t else fR t) (if r ≤ a then dL r else dR r) r := by
  rcases lt_trichotomy r a with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]; exact (hfL r hr).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hr hlt) fun _ hs ↦ ite_eq_left hs.2.le)
  · rw [ite_eq_left le_rfl]
    have hL : HasDerivWithinAt (fun t ↦ if t ≤ r then fL t else fR t) (dL r) (Iic r) r :=
      (hfL r hr).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        (Eventually.mono self_mem_nhdsWithin fun _ hs ↦ ite_eq_left hs) le_rfl
    have hR : HasDerivWithinAt (fun t ↦ if t ≤ r then fL t else fR t) (dL r) (Ici r) r :=
      hder ▸ (hfR r hr).hasDerivWithinAt.congr (fun s hs ↦ by
        rcases eq_or_lt_of_le hs with rfl | hlt <;>
          [rw [ite_eq_left le_rfl, hval]; exact ite_eq_right (not_le.mpr hlt)])
        (by rw [ite_eq_left le_rfl, hval])
    exact (hL.union hR).hasDerivAt ((Iic_union_Ici (a := r)) ▸ univ_mem)
  · rw [ite_eq_right (not_le.mpr hgt)]; exact (hfR r hr).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hgt) fun _ hs ↦ ite_eq_right (not_le.mpr hs))

/-! ### 1. Smoluchowski Steady-State BVP and Effective Reaction Rate -/

/-- Outer Dirichlet boundary condition `smoluchowskiSteady ... R = cR`. -/
theorem smoluchowskiSteady_dirichlet {σ R D κ cR : ℝ}
    (hσ : 0 < σ) (hσR : σ ≤ R) (hD : 0 < D) (hκ : 0 ≤ κ) :
    smoluchowskiSteady σ R D κ cR R = cR := by
  rw [smoluchowskiSteady_apply, mul_div_cancel_right₀ _
    (smoluchowskiSteady_denom_pos hσ hσR hD hκ).ne']

/-- Radial derivative of `smoluchowskiSteady` for `r ≠ 0`. -/
theorem smoluchowskiSteady_hasDerivAt {σ R D κ cR r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (smoluchowskiSteady σ R D κ cR)
      (cR * (κ * σ / r ^ 2) / (smoluchowskiRate σ D + κ * (1 - σ / R))) r := by
  simpa [smoluchowskiSteady_def] using
    (((((hasDerivAt_const_div_id hr).const_sub 1).const_mul κ).const_add _).const_mul _
      |>.congr_deriv (by ring)).div_const _

/-- Harmonic steady-state ODE `(r^2 c')' = 0` for `smoluchowskiSteady` away from `0`. -/
theorem smoluchowskiSteady_ode {σ R D κ cR r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t ↦ t ^ 2 * deriv (smoluchowskiSteady σ R D κ cR) t) 0 r := by
  refine (hasDerivAt_const r (cR * (κ * σ) /
    (smoluchowskiRate σ D + κ * (1 - σ / R)))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hr] with t ht
  rw [(smoluchowskiSteady_hasDerivAt (σ := σ) (R := R) (D := D) (κ := κ) (cR := cR) ht).deriv]
  field_simp [ht]

/-- Exact finite-`R` reactive boundary flux of `smoluchowskiSteady` at `r = σ`. -/
theorem smoluchowskiSteady_flux {σ R D κ cR : ℝ} (hσ : 0 < σ) :
    4 * Real.pi * σ ^ 2 * D * deriv (smoluchowskiSteady σ R D κ cR) σ =
      κ * smoluchowskiRate σ D * cR / (smoluchowskiRate σ D + κ * (1 - σ / R)) := by
  rw [(smoluchowskiSteady_hasDerivAt hσ.ne').deriv, smoluchowskiRate_def]; field_simp [hσ.ne']

/-- Robin reactive boundary condition at `r = σ` for `smoluchowskiSteady`. -/
theorem smoluchowskiSteady_robin {σ R D κ cR : ℝ} (hσ : 0 < σ) :
    4 * Real.pi * σ ^ 2 * D * deriv (smoluchowskiSteady σ R D κ cR) σ =
      κ * smoluchowskiSteady σ R D κ cR σ := by
  rw [smoluchowskiSteady_flux hσ, smoluchowskiSteady_apply, div_self hσ.ne', sub_self, mul_zero,
    add_zero]; ring

/-- Uniqueness of the steady-state Smoluchowski Robin-Dirichlet BVP on `[σ, R]`. -/
theorem smoluchowskiSteady_unique {σ R D κ cR : ℝ} {f f' : ℝ → ℝ}
    (hσ : 0 < σ) (hσR : σ < R) (hD : 0 < D) (hκ : 0 ≤ κ)
    (hf_cont : ContinuousOn f (Icc σ R))
    (hf_deriv : ∀ r ∈ Icc σ R, HasDerivWithinAt f (f' r) (Icc σ R) r)
    (hf'_cont : ContinuousOn f' (Icc σ R))
    (hf_ode : ∀ r ∈ Ioo σ R, HasDerivAt (fun t ↦ t ^ 2 * f' t) 0 r)
    (hf_robin : 4 * Real.pi * σ ^ 2 * D * f' σ = κ * f σ) (hf_dir : f R = cR) :
    ∀ r ∈ Icc σ R, f r = smoluchowskiSteady σ R D κ cR r := by
  let C : ℝ := σ ^ 2 * f' σ
  have hflux : ∀ r ∈ Icc σ R, r ^ 2 * f' r = C := fun r hr ↦ by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      ((continuousOn_id.pow 2).mul hf'_cont |>.mono (Icc_subset_Icc le_rfl hr.2))
      (fun t ht ↦ hf_ode t ⟨ht.1, ht.2.trans_le hr.2⟩) (intervalIntegrable_const (c := (0 : ℝ)))
    simp only [intervalIntegral.integral_zero, Pi.mul_apply, Pi.pow_apply, id_eq] at hint; linarith
  let g : ℝ → ℝ := fun t ↦ f t + C / t
  have hg_eq : ∀ r ∈ Icc σ R, g r = g R := fun r hr ↦ by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ ↦ (0 : ℝ)) hr.2
      ((hf_cont.add (continuousOn_const.div continuousOn_id fun t ht ↦
        (hσ.trans_le ht.1).ne')).mono (Icc_subset_Icc hr.1 le_rfl))
      (fun t ht ↦ by
        have ht_in : t ∈ Ioo σ R := ⟨hr.1.trans_lt ht.1, ht.2⟩
        have hC := hflux t (Ioo_subset_Icc_self ht_in)
        exact (((hf_deriv t (Ioo_subset_Icc_self ht_in)).hasDerivAt
          (Icc_mem_nhds ht_in.1 ht_in.2)).add
          (hasDerivAt_const_div_id (a := C) (hσ.trans ht_in.1).ne')).congr_deriv
          (by field_simp [(hσ.trans ht_in.1).ne']; linarith))
      (intervalIntegrable_const (c := (0 : ℝ)))
    simp only [intervalIntegral.integral_zero, Pi.add_apply, Pi.div_apply, id_eq] at hint
    dsimp only [g]; linarith
  have hd : smoluchowskiRate σ D + κ * (1 - σ / R) ≠ 0 :=
    (smoluchowskiSteady_denom_pos hσ hσR.le hD hκ).ne'
  have hCd : C * (smoluchowskiRate σ D + κ * (1 - σ / R)) = κ * σ * cR := by
    have hgσ : f σ + C / σ = cR + C / R := by simpa [g, hf_dir] using hg_eq σ ⟨le_rfl, hσR.le⟩
    have hrob : smoluchowskiRate σ D * (C / σ) = κ * f σ := by
      rw [smoluchowskiRate_def]; dsimp only [C]; field_simp [hσ.ne']; linarith
    have hmul := congrArg (· * σ) (by linear_combination κ * hgσ + hrob :
      smoluchowskiRate σ D * (C / σ) + κ * (C / σ) = κ * (cR + C / R))
    field_simp [hσ.ne', (hσ.trans hσR).ne'] at hmul ⊢; linarith
  intro r hr
  have hgr : f r + C / r = cR + C / R := by simpa [g, hf_dir] using hg_eq r hr
  rw [smoluchowskiSteady_apply, eq_div_iff hd, show f r = cR + C / R - C / r by linarith]
  calc (cR + C / R - C / r) * (smoluchowskiRate σ D + κ * (1 - σ / R))
      = cR * (smoluchowskiRate σ D + κ * (1 - σ / R)) +
          (C * (smoluchowskiRate σ D + κ * (1 - σ / R))) * (1 / R - 1 / r) := by ring
    _ = cR * (smoluchowskiRate σ D + κ * (1 - σ / R)) + (κ * σ * cR) * (1 / R - 1 / r) := by
        rw [hCd]
    _ = cR * (smoluchowskiRate σ D + κ * (1 - σ / r)) := by
        field_simp [(hσ.trans_le hr.1).ne', (hσ.trans hσR).ne']; ring

/-- Joint non-vacuity witness showing `smoluchowskiSteady σ R D κ cR` satisfies all hypotheses of
`smoluchowskiSteady_unique` on `[σ, R]` for `0 < σ < R`, `0 < D`, and `0 ≤ κ`. -/
theorem smoluchowskiSteady_satisfies_bvp {σ R D κ cR : ℝ}
    (hσ : 0 < σ) (hσR : σ < R) (hD : 0 < D) (hκ : 0 ≤ κ) :
    ContinuousOn (smoluchowskiSteady σ R D κ cR) (Icc σ R) ∧
      (∀ r ∈ Icc σ R, HasDerivWithinAt (smoluchowskiSteady σ R D κ cR)
        (cR * (κ * σ / r ^ 2) / (smoluchowskiRate σ D + κ * (1 - σ / R))) (Icc σ R) r) ∧
      ContinuousOn
        (fun r : ℝ ↦ cR * (κ * σ / r ^ 2) / (smoluchowskiRate σ D + κ * (1 - σ / R)))
        (Icc σ R) ∧
      (∀ r ∈ Ioo σ R, HasDerivAt (fun t : ℝ ↦ t ^ 2 *
        (cR * (κ * σ / t ^ 2) / (smoluchowskiRate σ D + κ * (1 - σ / R)))) 0 r) ∧
      4 * Real.pi * σ ^ 2 * D *
        (cR * (κ * σ / σ ^ 2) / (smoluchowskiRate σ D + κ * (1 - σ / R))) =
        κ * smoluchowskiSteady σ R D κ cR σ ∧
      smoluchowskiSteady σ R D κ cR R = cR := by
  refine ⟨?_, ?_, ?_, ?_, ?_, smoluchowskiSteady_dirichlet hσ hσR.le hD hκ⟩
  · exact fun r hr ↦
      (smoluchowskiSteady_hasDerivAt (hσ.trans_le hr.1).ne').continuousAt.continuousWithinAt
  · exact fun r hr ↦ (smoluchowskiSteady_hasDerivAt (hσ.trans_le hr.1).ne').hasDerivWithinAt
  · exact ((continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2)
      (fun r hr ↦ pow_ne_zero 2 (hσ.trans_le hr.1).ne') :
      ContinuousOn (fun r : ℝ ↦ κ * σ / r ^ 2) (Icc σ R))).div_const _)
  · intro r hr
    refine (hasDerivAt_const r
      (cR * (κ * σ) / (smoluchowskiRate σ D + κ * (1 - σ / R)))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (hσ.trans hr.1)] with t ht
    field_simp [ht.ne']
  · rw [← (smoluchowskiSteady_hasDerivAt (σ := σ) (R := R) (D := D) (κ := κ) (cR := cR)
      hσ.ne').deriv]
    exact smoluchowskiSteady_robin hσ

/-- As `R → ∞`, finite-`R` reactive flux normalized by `c_R` converges to `diffInfluencedRate`
(`eqSmolsrates`). -/
theorem tendsto_smoluchowskiFlux_atTop {σ D κ cR : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hκ : 0 ≤ κ) (hcR : cR ≠ 0) :
    Tendsto (fun R ↦ (4 * Real.pi * σ ^ 2 * D * deriv (smoluchowskiSteady σ R D κ cR) σ) / cR)
      atTop (𝓝 (diffInfluencedRate σ D κ)) := by
  have hkS : 0 < smoluchowskiRate σ D := by rw [smoluchowskiRate_def]; positivity
  have hden : Tendsto (fun R ↦ smoluchowskiRate σ D + κ * (1 - σ / R))
      atTop (𝓝 (smoluchowskiRate σ D + κ)) := by
    simpa only [sub_zero, id_eq, mul_one] using
      (tendsto_const_nhds (x := smoluchowskiRate σ D)).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := σ)).div_atTop tendsto_id)).const_mul κ)
  refine (by simpa only [diffInfluencedRate_def, div_eq_mul_inv, add_comm] using
    (tendsto_const_nhds (x := κ * smoluchowskiRate σ D)).mul (hden.inv₀ (by positivity)) :
    Tendsto (fun R ↦ κ * smoluchowskiRate σ D / (smoluchowskiRate σ D + κ * (1 - σ / R)))
      atTop _).congr fun R ↦ by rw [smoluchowskiSteady_flux hσ]; field_simp [hcR]

/-- Diffusion-controlled limit: `diffInfluencedRate σ D κ → smoluchowskiRate σ D` as `κ → ∞`. -/
theorem tendsto_diffInfluencedRate_atTop {σ D : ℝ} (hσ : 0 < σ) (hD : 0 < D) :
    Tendsto (diffInfluencedRate σ D) atTop (𝓝 (smoluchowskiRate σ D)) := by
  have hden : Tendsto (fun κ : ℝ ↦ 1 + smoluchowskiRate σ D / κ) atTop (𝓝 1) := by
    simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := smoluchowskiRate σ D)).div_atTop tendsto_id)
  refine (by simpa only [div_eq_mul_inv, inv_one, mul_one] using
    (tendsto_const_nhds (x := smoluchowskiRate σ D)).mul (hden.inv₀ one_ne_zero) :
    Tendsto (fun κ : ℝ ↦ smoluchowskiRate σ D / (1 + smoluchowskiRate σ D / κ))
      atTop _).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
  have hkS : 0 < smoluchowskiRate σ D := by rw [smoluchowskiRate_def]; positivity
  rw [diffInfluencedRate_def]; field_simp [hκ.ne', (add_pos hκ hkS).ne']

/-- Strict positivity and upper bound `0 < k̂_D(κ) < k_S` for `0 < σ, D, κ`
(`eqSmolsrates`). -/
theorem diffInfluencedRate_pos_and_lt {σ D κ : ℝ} (hσ : 0 < σ) (hD : 0 < D) (hκ : 0 < κ) :
    0 < diffInfluencedRate σ D κ ∧ diffInfluencedRate σ D κ < smoluchowskiRate σ D := by
  have hkS : 0 < smoluchowskiRate σ D := by rw [smoluchowskiRate_def]; positivity
  have hden : 0 < κ + smoluchowskiRate σ D := add_pos hκ hkS
  rw [diffInfluencedRate_def]
  refine ⟨div_pos (mul_pos hκ hkS) hden, (div_lt_iff₀ hden).mpr ?_⟩
  rw [mul_add]; linarith [mul_pos hkS hkS]

/-! ### 2. Doi Volume-Reactivity Effective Rate and Steady-State Profile -/

/-- Doi volume-reactivity effective reaction rate
`k_D(λ_0) = k_S (1 - √(D / (λ_0 σ^2)) tanh √(λ_0 σ^2 / D))`. -/
noncomputable def doiDiffRate (σ D lam₀ : ℝ) : ℝ := smoluchowskiRate σ D *
  (1 - Real.sqrt (D / (lam₀ * σ ^ 2)) * Real.tanh (Real.sqrt (lam₀ * σ ^ 2 / D)))

/-- Definitional equality for `doiDiffRate`. -/
theorem doiDiffRate_def (σ D lam₀ : ℝ) : doiDiffRate σ D lam₀ = smoluchowskiRate σ D *
    (1 - Real.sqrt (D / (lam₀ * σ ^ 2)) * Real.tanh (Real.sqrt (lam₀ * σ ^ 2 / D))) := by
  unfold doiDiffRate; rfl

/-- Exact `C¹` Doi volume-reactivity steady-state profile solving `(r^2 c')' = (λ_0 / D) r^2 c`
on `(0, σ)` and `(r^2 c')' = 0` on `(σ, ∞)` with far-field limit `c(r) → c_R`. -/
noncomputable def doiSteady (σ D lam₀ cR r : ℝ) : ℝ :=
  let α := Real.sqrt (lam₀ / D)
  if r ≤ σ then (cR / (α * Real.cosh (α * σ))) * Real.sinh (α * r) / r
  else cR - (cR * σ * (1 - Real.tanh (α * σ) / (α * σ))) / r

/-- Unapplied definitional equality for `doiSteady`. -/
theorem doiSteady_def (σ D lam₀ cR : ℝ) : doiSteady σ D lam₀ cR = fun r ↦
    let α := Real.sqrt (lam₀ / D)
    if r ≤ σ then (cR / (α * Real.cosh (α * σ))) * Real.sinh (α * r) / r
    else cR - (cR * σ * (1 - Real.tanh (α * σ) / (α * σ))) / r := by unfold doiSteady; rfl

/-- Applied definitional equality for `doiSteady`. -/
@[simp] theorem doiSteady_apply (σ D lam₀ cR r : ℝ) : doiSteady σ D lam₀ cR r =
    let α := Real.sqrt (lam₀ / D)
    if r ≤ σ then (cR / (α * Real.cosh (α * σ))) * Real.sinh (α * r) / r
    else cR - (cR * σ * (1 - Real.tanh (α * σ) / (α * σ))) / r := by unfold doiSteady; rfl

/-- First radial derivative of `doiSteady` on `(0, ∞)`. -/
noncomputable def doiSteadyDeriv (σ D lam₀ cR r : ℝ) : ℝ :=
  let α := Real.sqrt (lam₀ / D)
  if r ≤ σ then
    (cR / (α * Real.cosh (α * σ))) * (α * r * Real.cosh (α * r) - Real.sinh (α * r)) / r ^ 2
  else (cR * σ * (1 - Real.tanh (α * σ) / (α * σ))) / r ^ 2

/-- Unapplied definitional equality for `doiSteadyDeriv`. -/
theorem doiSteadyDeriv_def (σ D lam₀ cR : ℝ) : doiSteadyDeriv σ D lam₀ cR = fun r ↦
    let α := Real.sqrt (lam₀ / D)
    if r ≤ σ then
      (cR / (α * Real.cosh (α * σ))) * (α * r * Real.cosh (α * r) - Real.sinh (α * r)) / r ^ 2
    else (cR * σ * (1 - Real.tanh (α * σ) / (α * σ))) / r ^ 2 := by unfold doiSteadyDeriv; rfl

/-- Applied definitional equality for `doiSteadyDeriv`. -/
@[simp] theorem doiSteadyDeriv_apply (σ D lam₀ cR r : ℝ) : doiSteadyDeriv σ D lam₀ cR r =
    let α := Real.sqrt (lam₀ / D)
    if r ≤ σ then
      (cR / (α * Real.cosh (α * σ))) * (α * r * Real.cosh (α * r) - Real.sinh (α * r)) / r ^ 2
    else (cR * σ * (1 - Real.tanh (α * σ) / (α * σ))) / r ^ 2 := by unfold doiSteadyDeriv; rfl

private theorem doiSteady_eq_at_sigma {σ D lam₀ cR : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hlam : 0 < lam₀) :
    (cR / (Real.sqrt (lam₀ / D) * Real.cosh (Real.sqrt (lam₀ / D) * σ))) *
        Real.sinh (Real.sqrt (lam₀ / D) * σ) / σ =
      cR - (cR * σ * (1 - Real.tanh (Real.sqrt (lam₀ / D) * σ) /
        (Real.sqrt (lam₀ / D) * σ))) / σ := by
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr (div_pos hlam hD)).ne', (Real.cosh_pos _).ne']; ring

private theorem doiSteadyDeriv_at_junction {σ D lam₀ cR : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hlam : 0 < lam₀) :
    (cR / (Real.sqrt (lam₀ / D) * Real.cosh (Real.sqrt (lam₀ / D) * σ))) *
        (Real.sqrt (lam₀ / D) * σ * Real.cosh (Real.sqrt (lam₀ / D) * σ) -
          Real.sinh (Real.sqrt (lam₀ / D) * σ)) / σ ^ 2 =
      (cR * σ * (1 - Real.tanh (Real.sqrt (lam₀ / D) * σ) /
        (Real.sqrt (lam₀ / D) * σ))) / σ ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr (div_pos hlam hD)).ne', (Real.cosh_pos _).ne']

/-- Global differentiability and `C¹` interface matching of `doiSteady` on `(0, ∞)`. -/
theorem doiSteady_hasDerivAt {σ D lam₀ cR r : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hlam : 0 < lam₀) (hr : 0 < r) :
    HasDerivAt (doiSteady σ D lam₀ cR) (doiSteadyDeriv σ D lam₀ cR r) r := by
  let α := Real.sqrt (lam₀ / D); let A := cR / (α * Real.cosh (α * σ))
  let B := cR * σ * (1 - Real.tanh (α * σ) / (α * σ))
  have hdL : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ A * Real.sinh (α * s) / s)
      (A * (α * t * Real.cosh (α * t) - Real.sinh (α * t)) / t ^ 2) t := fun t ht ↦ by
    have hs : HasDerivAt (fun s ↦ A * Real.sinh (α * s)) (A * (Real.cosh (α * t) * α)) t := by
      simpa only [Function.comp_def] using ((Real.hasDerivAt_sinh _).comp t
        (by simpa using (hasDerivAt_id t).const_mul α)).const_mul A
    exact (hs.fun_div (hasDerivAt_id t) ht.ne').congr_deriv (by simp only [id_eq]; ring)
  have hdR : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ cR - B / s) (B / t ^ 2) t := fun t ht ↦
    ((hasDerivAt_const_div_id (a := B) ht.ne').const_sub cR).congr_deriv (by ring)
  simpa only [doiSteady_def, doiSteadyDeriv_def] using hasDerivAt_ite_le hr hdL hdR
    (doiSteady_eq_at_sigma hσ hD hlam) (doiSteadyDeriv_at_junction hσ hD hlam)

/-- Interior Doi reaction-diffusion ODE `(r^2 c')' = (λ_0 / D) r^2 c` on `(0, σ)`. -/
theorem doiSteady_ode_inner {σ D lam₀ cR r : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hlam : 0 < lam₀) (hr : r ∈ Ioo 0 σ) :
    HasDerivAt (fun t ↦ t ^ 2 * deriv (doiSteady σ D lam₀ cR) t)
      ((lam₀ / D) * r ^ 2 * doiSteady σ D lam₀ cR r) r := by
  let α := Real.sqrt (lam₀ / D); let A := cR / (α * Real.cosh (α * σ))
  have hev : (fun t ↦ t ^ 2 * deriv (doiSteady σ D lam₀ cR) t) =ᶠ[𝓝 r]
      fun t ↦ A * (α * t * Real.cosh (α * t) - Real.sinh (α * t)) :=
    Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun t ht ↦ by
      dsimp only; rw [(doiSteady_hasDerivAt hσ hD hlam ht.1).deriv, doiSteadyDeriv_apply,
        ite_eq_left ht.2.le]; dsimp only [A, α]; field_simp [ht.1.ne']
  have harg : HasDerivAt (fun s : ℝ ↦ α * s) α r := by simpa using (hasDerivAt_id r).const_mul α
  have hd : HasDerivAt (fun t ↦ A * (α * t * Real.cosh (α * t) - Real.sinh (α * t)))
      (A * (α ^ 2 * r * Real.sinh (α * r))) r :=
    (((harg.fun_mul ((Real.hasDerivAt_cosh _).comp r harg)).sub
      ((Real.hasDerivAt_sinh _).comp r harg)).const_mul A).congr_deriv
      (by simp only [Function.comp_apply]; ring)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [doiSteady_apply, ite_eq_left hr.2.le]
  change A * (α ^ 2 * r * Real.sinh (α * r)) = (lam₀ / D) * r ^ 2 * (A * Real.sinh (α * r) / r)
  rw [Real.sq_sqrt (div_nonneg hlam.le hD.le)]; field_simp [hr.1.ne']

/-- Exterior diffusion ODE `(r^2 c')' = 0` on `(σ, ∞)` for `doiSteady`. -/
theorem doiSteady_ode_outer {σ D lam₀ cR r : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hlam : 0 < lam₀) (hr : r ∈ Ioi σ) :
    HasDerivAt (fun t ↦ t ^ 2 * deriv (doiSteady σ D lam₀ cR) t) 0 r := by
  refine (hasDerivAt_const r (cR * σ * (1 - Real.tanh (Real.sqrt (lam₀ / D) * σ) /
    (Real.sqrt (lam₀ / D) * σ)))).congr_of_eventuallyEq
    (Eventually.mono (Ioi_mem_nhds hr) fun t ht ↦ by
      have ht0 : 0 < t := hσ.trans (mem_Ioi.mp ht)
      dsimp only; rw [(doiSteady_hasDerivAt hσ hD hlam ht0).deriv, doiSteadyDeriv_apply,
        ite_eq_right (not_le.mpr (mem_Ioi.mp ht))]; field_simp [ht0.ne'])

/-- Far-field reservoir boundary value `doiSteady ... r → c_R` as `r → ∞`. -/
theorem doiSteady_farField {σ D lam₀ cR : ℝ} : Tendsto (doiSteady σ D lam₀ cR) atTop (𝓝 cR) := by
  let B := cR * σ * (1 - Real.tanh (Real.sqrt (lam₀ / D) * σ) / (Real.sqrt (lam₀ / D) * σ))
  have hlim : Tendsto (fun r : ℝ ↦ cR - B / r) atTop (𝓝 cR) := by
    simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := cR)).sub
      ((tendsto_const_nhds (x := B)).div_atTop tendsto_id)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop σ] with r hr
  rw [doiSteady_apply, ite_eq_right (not_le.mpr hr)]

/-- Far-field radial flux of `doiSteady` normalized by `c_R` equals `doiDiffRate`. -/
theorem doiSteady_flux_eq {σ D lam₀ cR r : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hlam : 0 < lam₀) (hcR : cR ≠ 0) (hr : σ ≤ r) :
    4 * Real.pi * D * (r ^ 2 * deriv (doiSteady σ D lam₀ cR) r) / cR = doiDiffRate σ D lam₀ := by
  have hr_pos : 0 < r := hσ.trans_le hr
  have hval : r ^ 2 * deriv (doiSteady σ D lam₀ cR) r =
      cR * σ * (1 - Real.tanh (Real.sqrt (lam₀ / D) * σ) / (Real.sqrt (lam₀ / D) * σ)) := by
    rw [(doiSteady_hasDerivAt (cR := cR) hσ hD hlam hr_pos).deriv, doiSteadyDeriv_apply]
    rcases eq_or_lt_of_le hr with rfl | hlt
    · rw [ite_eq_left le_rfl, doiSteadyDeriv_at_junction hσ hD hlam]; field_simp [hσ.ne']
    · rw [ite_eq_right (not_le.mpr hlt)]; field_simp [hr_pos.ne']
  have hsq1 : Real.sqrt (lam₀ / D) * σ = Real.sqrt (lam₀ * σ ^ 2 / D) := by
    conv_lhs => rw [(Real.sqrt_sq hσ.le).symm, ← Real.sqrt_mul (div_nonneg hlam.le hD.le),
      div_mul_eq_mul_div]
  rw [hval, doiDiffRate_def, smoluchowskiRate_def, div_eq_mul_inv (Real.tanh _),
    show (Real.sqrt (lam₀ / D) * σ)⁻¹ = Real.sqrt (D / (lam₀ * σ ^ 2)) by
      rw [hsq1, ← Real.sqrt_inv, inv_div], hsq1]
  field_simp [hcR]

/-- Strict positivity and upper bound `0 < k_D(λ_0) < k_S` for `0 < σ, D, λ_0`
(Eqs. (39)–(40), `eqSmolsrates`). -/
theorem doiDiffRate_pos_and_lt {σ D lam₀ : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hlam : 0 < lam₀) :
    0 < doiDiffRate σ D lam₀ ∧ doiDiffRate σ D lam₀ < smoluchowskiRate σ D := by
  let x : ℝ := Real.sqrt (lam₀ * σ ^ 2 / D)
  have hx : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have htanh_pos : 0 < Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)
  have hslope := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t - Real.tanh t)
    (fun t : ℝ ↦ 1 - 1 / Real.cosh t ^ 2) hx
    (continuous_id.sub Real.continuous_tanh).continuousOn
    fun t _ ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_tanh t)
  rcases hslope with ⟨c, hc, hce⟩
  have hφc_pos : 0 < 1 - 1 / Real.cosh c ^ 2 := by
    rw [← Real.one_sub_tanh_sq c, sub_sub_cancel]
    have htc : 0 < Real.tanh c := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hc.1) (Real.cosh_pos c)
    exact sq_pos_of_pos htc
  have hsub0 : (0 : ℝ) - Real.tanh 0 = 0 := by
    simp [Real.tanh_eq_sinh_div_cosh]
  rw [hsub0, sub_zero, sub_zero] at hce
  have htanh_lt : Real.tanh x < x := by
    have hdx : 0 < (x - Real.tanh x) / x := hce ▸ hφc_pos
    linarith [(div_pos_iff_of_pos_right hx).mp hdx]
  have hfrac_pos : 0 < Real.tanh x / x := div_pos htanh_pos hx
  have hfrac_lt : Real.tanh x / x < 1 := (div_lt_one hx).mpr htanh_lt
  have hkS : 0 < smoluchowskiRate σ D := by rw [smoluchowskiRate_def]; positivity
  have hinv : Real.sqrt (D / (lam₀ * σ ^ 2)) = x⁻¹ := by
    dsimp only [x]; rw [← Real.sqrt_inv, inv_div]
  rw [doiDiffRate_def, hinv, show x⁻¹ * Real.tanh x = Real.tanh x / x by ring]
  exact ⟨mul_pos hkS (sub_pos.mpr hfrac_lt), by nlinarith⟩

/-- Large-reactivity limit: `doiDiffRate σ D λ_0 → smoluchowskiRate σ D` as `λ_0 → ∞`. -/
theorem tendsto_doiDiffRate_atTop {σ D : ℝ} (hσ : 0 < σ) (hD : 0 < D) :
    Tendsto (doiDiffRate σ D) atTop (𝓝 (smoluchowskiRate σ D)) := by
  have harg : Tendsto (fun lam₀ : ℝ ↦ Real.sqrt (lam₀ * σ ^ 2 / D)) atTop atTop :=
    tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨(max M 0) ^ 2 * D / σ ^ 2, fun lam₀ hlam₀ ↦ by
      have h1 := mul_le_mul_of_nonneg_right hlam₀ (sq_nonneg σ)
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hσ).ne'] at h1
      exact (le_max_left M 0).trans (Real.le_sqrt_of_sq_le ((le_div_iff₀ hD).mpr h1))⟩
  have hsqrt : Tendsto (fun lam₀ : ℝ ↦ Real.sqrt (D / (lam₀ * σ ^ 2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_const_nhds (x := D)).div_atTop
        (tendsto_id.atTop_mul_const (sq_pos_of_pos hσ)))
  simpa only [← doiDiffRate_def, Function.comp_def, mul_one, mul_zero, sub_zero] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hsqrt.mul (Real.tendsto_tanh_atTop.comp harg))).const_mul (smoluchowskiRate σ D)

/-! ### 3. Spherical Discrete Jump Rates and Radial Generator Limit -/

/-- Spherical-boundary inward discrete diffusive jump rate
`γ_in = D / Δr^2 - D / (Δr R)` (`sec:simulationsA`). -/
noncomputable def sphericalInJumpRate (D Δr R : ℝ) : ℝ := D / Δr ^ 2 - D / (Δr * R)

/-- Unapplied definitional equality for `sphericalInJumpRate`. -/
theorem sphericalInJumpRate_def (D Δr R : ℝ) :
    sphericalInJumpRate D Δr R = D / Δr ^ 2 - D / (Δr * R) := by
  unfold sphericalInJumpRate; rfl

/-- Applied definitional equality for `sphericalInJumpRate`. -/
@[simp, grind =] theorem sphericalInJumpRate_apply (D Δr R : ℝ) :
    sphericalInJumpRate D Δr R = D / Δr ^ 2 - D / (Δr * R) := by
  unfold sphericalInJumpRate; rfl

/-- Spherical-boundary outward discrete diffusive jump rate
`γ_out = D / Δr^2 + D / (Δr R)` (`sec:simulationsA`). -/
noncomputable def sphericalOutJumpRate (D Δr R : ℝ) : ℝ := D / Δr ^ 2 + D / (Δr * R)

/-- Unapplied definitional equality for `sphericalOutJumpRate`. -/
theorem sphericalOutJumpRate_def (D Δr R : ℝ) :
    sphericalOutJumpRate D Δr R = D / Δr ^ 2 + D / (Δr * R) := by
  unfold sphericalOutJumpRate; rfl

/-- Applied definitional equality for `sphericalOutJumpRate`. -/
@[simp, grind =] theorem sphericalOutJumpRate_apply (D Δr R : ℝ) :
    sphericalOutJumpRate D Δr R = D / Δr ^ 2 + D / (Δr * R) := by
  unfold sphericalOutJumpRate; rfl

/-- Nonnegativity of `sphericalInJumpRate` for `0 ≤ D`, `0 < Δr`, and `Δr ≤ R`. -/
theorem sphericalInJumpRate_nonneg {D Δr R : ℝ} (hD : 0 ≤ D) (hΔr : 0 < Δr) (hΔrR : Δr ≤ R) :
    0 ≤ sphericalInJumpRate D Δr R := by
  have hR : 0 < R := hΔr.trans_le hΔrR
  rw [sphericalInJumpRate_apply, sub_nonneg, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hΔr) (by nlinarith)) hD

/-- Nonnegativity of `sphericalOutJumpRate` for `0 ≤ D`, `0 ≤ Δr`, and `0 ≤ R`. -/
theorem sphericalOutJumpRate_nonneg {D Δr R : ℝ} (hD : 0 ≤ D) (hΔr : 0 ≤ Δr) (hR : 0 ≤ R) :
    0 ≤ sphericalOutJumpRate D Δr R := by
  rw [sphericalOutJumpRate_apply]; positivity

/-- Exact discrete detailed-balance / surface-area flux relation between `sphericalOutJumpRate`
and `sphericalInJumpRate` (`sec:simulationsA`). -/
theorem sphericalJumpRate_flux_balance {D Δr R : ℝ} (hR : R ≠ 0) :
    (R - Δr) * sphericalOutJumpRate D Δr R = (R + Δr) * sphericalInJumpRate D Δr R ∧
      4 * Real.pi * R * (R - Δr) * sphericalOutJumpRate D Δr R =
        4 * Real.pi * R * (R + Δr) * sphericalInJumpRate D Δr R := by
  have h1 : (R - Δr) * sphericalOutJumpRate D Δr R =
      (R + Δr) * sphericalInJumpRate D Δr R := by
    rw [sphericalOutJumpRate_apply, sphericalInJumpRate_apply]
    by_cases hΔr : Δr = 0
    · simp [hΔr]
    · field_simp [hΔr, hR]
  exact ⟨h1, by linear_combination 4 * Real.pi * R * h1⟩

private theorem tendsto_symmetric_diff_div {φ : ℝ → ℝ} {R φ' : ℝ}
    (hφ : HasDerivAt φ φ' R) :
    Tendsto (fun h : ℝ ↦ (φ (R + h) - φ (R - h)) / h) (𝓝[>] 0) (𝓝 (2 * φ')) := by
  have ha : HasDerivAt (fun h : ℝ ↦ R + h) 1 0 := by
    simpa only [id_eq] using (hasDerivAt_id 0).const_add R
  have hs : HasDerivAt (fun h : ℝ ↦ R - h) (-1) 0 := by
    simpa only [id_eq] using (hasDerivAt_id 0).const_sub R
  have hp : HasDerivAt (fun h : ℝ ↦ φ (R + h)) φ' 0 := by
    simpa only [Function.comp_def, mul_one] using
      (by simpa only [add_zero] using hφ : HasDerivAt φ φ' (R + 0)).comp 0 ha
  have hm : HasDerivAt (fun h : ℝ ↦ φ (R - h)) (-φ') 0 := by
    simpa only [Function.comp_def, mul_neg_one] using
      (by simpa only [sub_zero] using hφ : HasDerivAt φ φ' (R - 0)).comp 0 hs
  have hsub := hp.tendsto_slope_zero_right.sub hm.tendsto_slope_zero_right
  simp only [smul_eq_mul, add_zero, sub_zero, sub_neg_eq_add, ← two_mul] at hsub
  exact hsub.congr fun h ↦ by ring

/-- Exact `Δr → 0⁺` generator limit of the spherical jump rates at radius `R ≠ 0`:
`γ_out (f(R + Δr) - f(R)) + γ_in (f(R - Δr) - f(R)) → D (f''(R) + (2 / R) f'(R))`
(`sec:simulationsA`, `eq:difinfCDMElim_sph`). -/
theorem tendsto_sphericalJump_generator {D R : ℝ} {f f' f'' : ℝ → ℝ} (hR : R ≠ 0)
    (hf : ∀ᶠ t in 𝓝 R, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' (f'' R) R) :
    Tendsto (fun Δr ↦
        sphericalOutJumpRate D Δr R * (f (R + Δr) - f R) +
          sphericalInJumpRate D Δr R * (f (R - Δr) - f R))
      (𝓝[>] 0) (𝓝 (D * (f'' R + (2 / R) * f' R))) := by
  have hfR : HasDerivAt f (f' R) R := hf.self_of_nhds
  have hterm2 : Tendsto (fun Δr ↦ (1 / R) * ((f (R + Δr) - f (R - Δr)) / Δr))
      (𝓝[>] 0) (𝓝 ((2 / R) * f' R)) := by
    simpa only [show (1 / R) * (2 * f' R) = (2 / R) * f' R by ring] using
      (tendsto_symmetric_diff_div hfR).const_mul (1 / R)
  have hsym2 : Tendsto (fun c : ℝ ↦ (f' (R + c) - f' (R - c)) / (2 * c))
      (𝓝[>] 0) (𝓝 (f'' R)) := by
    have h := (tendsto_symmetric_diff_div hf').div_const (2 : ℝ)
    rw [mul_div_cancel_left₀ _ two_ne_zero] at h
    exact h.congr fun c ↦ by ring
  rcases Metric.mem_nhds_iff.mp hf with ⟨δ, hδ_pos, hδ⟩
  have hterm1 : Tendsto (fun Δr ↦ (f (R + Δr) - 2 * f R + f (R - Δr)) / Δr ^ 2)
      (𝓝[>] 0) (𝓝 (f'' R)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases (nhdsGT_basis (0 : ℝ)).mem_iff.mp (Metric.tendsto_nhds.mp hsym2 ε hε) with
      ⟨η, hη_pos, hη⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos hη_pos)] with Δr hΔr
    have hΔrδ : Δr < δ := hΔr.2.trans_le (min_le_left _ _)
    have hΔrη : Δr < η := hΔr.2.trans_le (min_le_right _ _)
    let g : ℝ → ℝ := fun t ↦ f (R + t) + f (R - t) - 2 * f R
    let g' : ℝ → ℝ := fun t ↦ f' (R + t) - f' (R - t)
    have hg_deriv : ∀ t ∈ Icc 0 Δr, HasDerivAt g (g' t) t := fun t ht ↦ by
      have habs : |t| < δ := by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hΔrδ
      have hp : HasDerivAt f (f' (R + t)) (R + t) :=
        hδ (by simpa [Metric.mem_ball, Real.dist_eq] using habs)
      have hm : HasDerivAt f (f' (R - t)) (R - t) :=
        hδ (by simpa [Metric.mem_ball, Real.dist_eq, abs_neg] using habs)
      have ha : HasDerivAt (fun s : ℝ ↦ R + s) 1 t := by simpa using (hasDerivAt_id t).const_add R
      have hs : HasDerivAt (fun s : ℝ ↦ R - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub R
      have h1 : HasDerivAt (fun s ↦ f (R + s)) (f' (R + t)) t := by
        simpa only [Function.comp_def, mul_one] using hp.comp t ha
      have h2 : HasDerivAt (fun s ↦ f (R - s)) (-f' (R - t)) t := by
        simpa only [Function.comp_def, mul_neg_one] using hm.comp t hs
      exact ((h1.add h2).sub_const (2 * f R)).congr_deriv (by dsimp only [g']; ring)
    have hg_cont : ContinuousOn g (Icc 0 Δr) :=
      fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
    rcases exists_ratio_hasDerivAt_eq_ratio_slope g g' hΔr.1 hg_cont
      (fun t ht ↦ hg_deriv t (Ioo_subset_Icc_self ht)) (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ 2 * t)
      (continuousOn_id.pow 2) (fun t _ ↦ by simpa using hasDerivAt_pow 2 t) with ⟨c, hc, hce⟩
    have hg0 : g 0 = 0 := by simp only [g, add_zero, sub_zero]; ring
    have heq : (f (R + Δr) - 2 * f R + f (R - Δr)) / Δr ^ 2 =
        (f' (R + c) - f' (R - c)) / (2 * c) := by
      rw [hg0, sub_zero, zero_pow two_ne_zero, sub_zero] at hce
      dsimp only [g, g'] at hce
      field_simp [hΔr.1.ne', hc.1.ne']; linarith
    have hdist : dist ((f' (R + c) - f' (R - c)) / (2 * c)) (f'' R) < ε :=
      hη ⟨hc.1, hc.2.trans hΔrη⟩
    rwa [heq]
  refine ((hterm1.add hterm2).const_mul D).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δr (hΔr : 0 < Δr)
  rw [sphericalOutJumpRate_apply, sphericalInJumpRate_apply]
  field_simp [hΔr.ne', hR]; ring

end Papers.arxiv_2404_07119
