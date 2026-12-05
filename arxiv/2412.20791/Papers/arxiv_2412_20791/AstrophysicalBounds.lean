module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Stańczy, Dorota Bors, "Dynamical
   system describing cloud of particles in relativistic and non-relativistic framework",
   arXiv:2412.20791 (v1), https://arxiv.org/abs/2412.20791. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_20791.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2412_20791.HeteroclinicBound
import Papers.arxiv_2412_20791.LyapunovAndStability

/-!
# Explicit Heteroclinic Upper Bounds and Astrophysical Mass-Radius Limits

Formalization of the Smoluchowski--Poisson pressure identity (Section 3), integral-mass TOV
reduction (Section 4), explicit heteroclinic upper bounds via square roots and the principal
Lambert $W$ branch (Section 7, Corollaries 1--3 and Remark 1), smooth extended antitone
nullcline curves (Section 7, Remark 2), and relativistic TOV mass-radius ratio bounds
(Section 10), all proved under standard Lean axioms.

## Main declarations

* **Sections 3--4**: `smoluchowski_poisson_pressure_id`,
  `tov_change_of_variables_of_integral`.
* **Section 7, Corollary 2 (non-relativistic)**: `nonrel_heteroclinicPotential_eq`,
  `nonrel_heteroclinicUpperBound_eq`, `nonrel_heteroclinic_x_le`.
* **Section 7, Corollary 3 (linear-EOS `κ > 0`)**: `kappa_potential_eq`, `constDKappa_eq`,
  `constEKappa_eq`, `exists_kappa_upperBound`, `kappa_heteroclinicUpperBound_eq`,
  `kappa_heteroclinic_x_le`, `kappa_one_agreement`, `kappa_one_upperBound_eq_rel`,
  `kappa_one_third_lt`, `kappa_one_third_upperBound_eq`.
* **Section 7, Corollary 1 & Remark 1 (stiff relativistic)**: `rel_heteroclinicPotential_eq`,
  `rel_heteroclinicUpperBound_eq`, `rel_heteroclinicUpperBound_lt`, `rel_heteroclinic_x_le`,
  `rescaledRel_heteroclinicUpperBound_eq`, `rescaledRel_heteroclinic_x_le`.
* **Section 7, Remark 2 (smooth extended nullclines)**: `rel_extended_nullcline_curve`,
  `nonrel_degenerate_nullcline_curve`, `kappa_extended_nullcline_curve`.
* **Section 10 (mass-radius bounds)**: `section10_mass_radius_comparisons`,
  `tov_mass_radius_bound_stiff`, `tov_mass_radius_bound_radiation`.

## Source correspondence

* `pde04-arxiv.tex` (`arXiv:2412.20791v1`), Sections 3--4
  (lines 60--71), Section 7 (lines 166--248), and Section 10 (lines 286--298).
-/

public section

namespace Papers.arxiv_2412_20791

open Filter MeasureTheory Set Topology

/-! ## 1. Sections 3--4 Bridges: Smoluchowski--Poisson Pressure and Integral TOV Mass -/

/-- Section 3 (lines 62--64): for `θ > 0` and linear pressure functional `P = id`, the state
relation `p = θ ^ (d / 2 + 1) * P(ϱ * θ ^ (-d / 2))` reduces to `p = θ * ϱ`. -/
theorem smoluchowski_poisson_pressure_id (θ ϱ d : ℝ) (hθ : 0 < θ) :
    θ ^ (d / 2 + 1) * ((fun u ↦ u) (ϱ * θ ^ (-d / 2))) = θ * ϱ := by
  calc
    θ ^ (d / 2 + 1) * (ϱ * θ ^ (-d / 2))
      = ϱ * (θ ^ (d / 2 + 1) * θ ^ (-d / 2)) := by ring
    _ = ϱ * θ ^ (d / 2 + 1 + -d / 2) := by rw [← Real.rpow_add hθ]
    _ = ϱ * θ ^ (1 : ℝ) := by ring_nf
    _ = θ * ϱ := by rw [Real.rpow_one, mul_comm]

/-- Section 4 (line 69): radial TOV logarithmic-radius reduction when the accumulated mass is
given explicitly by `m(r) = 4 * π * ∫ s in 0..r, s ^ 2 * ϱ(s)` for `r ≥ 0`. -/
theorem tov_change_of_variables_of_integral {G c κ : ℝ} {m ϱ p : ℝ → ℝ} {t ϱ' p' : ℝ}
    (hc : c ≠ 0) (hκ : κ ≠ 0)
    (hsub : Real.exp t * c ^ 2 - 2 * G * m (Real.exp t) ≠ 0)
    (hϱ_cont : ContinuousOn ϱ (Ici 0))
    (hm_eq : ∀ r ≥ 0, m r = 4 * Real.pi * ∫ s in (0 : ℝ)..r, s ^ 2 * ϱ s)
    (hϱ : HasDerivAt ϱ ϱ' (Real.exp t))
    (hp_eos : ∀ r : ℝ, p r = κ * c ^ 2 * ϱ r)
    (hp_deriv : HasDerivAt p p' (Real.exp t))
    (htov : p' =
      -(G * (ϱ (Real.exp t) * c ^ 2 + p (Real.exp t)) *
          (m (Real.exp t) * c ^ 2 + 4 * Real.pi * (Real.exp t) ^ 3 * p (Real.exp t))) /
        (Real.exp t * c ^ 2 * (Real.exp t * c ^ 2 - 2 * G * m (Real.exp t)))) :
    let x : ℝ → ℝ := fun s ↦ 2 * G * m (Real.exp s) / (Real.exp s * c ^ 2)
    let y : ℝ → ℝ := fun s ↦ 8 * G * Real.pi * (Real.exp s) ^ 2 * ϱ (Real.exp s) / c ^ 2
    HasDerivAt (fun s ↦ (x s, y s)) (cloudField (kappaA κ) (kappaB κ) (x t, y t)) t := by
  set r : ℝ := Real.exp t
  have hr : 0 < r := Real.exp_pos t
  let f : ℝ → ℝ := fun s ↦ s ^ 2 * ϱ s
  have hf_int : IntervalIntegrable f volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.le
      ((continuousOn_pow 2).mul (hϱ_cont.mono fun _ hs ↦ hs.1))
  have hf_meas : StronglyMeasurableAtFilter f (𝓝 r) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      ((continuousOn_pow 2).mul (hϱ_cont.mono fun _ hs ↦ le_of_lt hs)) r hr
  have hf_cont : ContinuousAt f r := (continuous_pow 2).continuousAt.mul hϱ.continuousAt
  have hm_int : HasDerivAt (fun u ↦ 4 * Real.pi * ∫ s in (0 : ℝ)..u, f s)
      (4 * Real.pi * r ^ 2 * ϱ r) r := by
    simpa only [f, mul_assoc] using
      ((intervalIntegral.integral_hasDerivAt_right hf_int hf_meas hf_cont).const_mul
        (4 * Real.pi))
  have hm : HasDerivAt m (4 * Real.pi * r ^ 2 * ϱ r) r :=
    hm_int.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hr) fun u hu ↦ hm_eq u hu.le)
  exact tov_change_of_variables hc hκ hsub hm hϱ hp_eos hp_deriv htov

/-! ## 2. Section 7, Corollary 2: Non-Relativistic Smoluchowski--Poisson Bound -/

/-- Section 7, Corollary 2 (lines 192--194): explicit quadratic potential
`2 * H(x) = (x - 2) ^ 2` and critical Lyapunov level `E = 4 - 2 * log 3`. -/
theorem nonrel_heteroclinicPotential_eq :
    (∀ x : ℝ, 2 * lyapunovPotential nonrelPrimA nonrelPrimB 2 x = (x - 2) ^ 2) ∧
      heteroclinicEnergy (nonrelA 0) 2 2 = 4 - 2 * Real.log 3 := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · simp only [lyapunovPotential_apply, nonrelPrimA_apply, nonrelPrimB_apply]; ring
  · simp only [heteroclinicEnergy_apply, nonrelA_apply]; norm_num

private lemma nonrel_upperBound_mem_and_eq :
    2 + 2 * Real.sqrt (2 - Real.log 3) ∈ (univ : Set ℝ) ∩ Ici 2 ∧
      lyapunovPotential nonrelPrimA nonrelPrimB 2 (2 + 2 * Real.sqrt (2 - Real.log 3)) =
        heteroclinicEnergy (nonrelA 0) 2 2 := by
  have hlog3 : 0 ≤ 2 - Real.log 3 := by linarith [Real.log_three_lt_d9]
  refine ⟨⟨trivial, mem_Ici.mpr (by linarith [Real.sqrt_nonneg (2 - Real.log 3)])⟩, ?_⟩
  obtain ⟨hH, hE⟩ := nonrel_heteroclinicPotential_eq
  have h2H := hH (2 + 2 * Real.sqrt (2 - Real.log 3))
  rw [show (2 + 2 * Real.sqrt (2 - Real.log 3) - 2) ^ 2 =
      4 * (Real.sqrt (2 - Real.log 3)) ^ 2 by ring, Real.sq_sqrt hlog3] at h2H
  rw [hE]
  linarith

private lemma nonrel_heteroclinic_upperBound_spec :
    heteroclinicUpperBound nonrelPrimA nonrelPrimB univ (nonrelA 0) 2 2 ∈
        (univ : Set ℝ) ∩ Ici 2 ∧
      lyapunovPotential nonrelPrimA nonrelPrimB 2
        (heteroclinicUpperBound nonrelPrimA nonrelPrimB univ (nonrelA 0) 2 2) =
        heteroclinicEnergy (nonrelA 0) 2 2 ∧
      ∀ {γ : ℝ → ℝ × ℝ}, IsHeteroclinicTrajectory nonrelA nonrelB univ 2 γ →
        ∀ t : ℝ, (γ t).1 ≤
          heteroclinicUpperBound nonrelPrimA nonrelPrimB univ (nonrelA 0) 2 2 := by
  obtain ⟨hA2, hB2, hAB, hstruct⟩ := nonrel_primitives_and_structural
  have ha_cd : ContDiffOn ℝ 1 nonrelA univ := by
    rw [nonrelA_def]; exact (contDiff_const.sub contDiff_id).contDiffOn
  have hb_cd : ContDiffOn ℝ 1 nonrelB univ := by
    rw [nonrelB_def]; exact contDiff_const.contDiffOn
  have hd_a : ∀ x : ℝ, HasDerivAt nonrelA (-1) x := fun x ↦ by
    rw [nonrelA_def]
    exact ((hasDerivAt_const x (2 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have hd_b : ∀ x : ℝ, HasDerivAt nonrelB 0 x := fun x ↦ by
    rw [nonrelB_def]; exact hasDerivAt_const x 0
  exact heteroclinic_x_le_upperBound isOpen_univ convex_univ trivial trivial ha_cd hb_cd
    (fun _ _ ↦ by simp [nonrelB_apply]) (fun _ _ ↦ zero_le_one) (fun _ _ _ ↦ zero_lt_one)
    (by norm_num) le_rfl (by norm_num [nonrelA_apply]) (by norm_num [nonrelA_apply])
    (fun x _ ↦ hstruct x) (by norm_num [nonrelA_apply, nonrelB_apply])
    (fun x hx ↦ by simp only [nonrelA_apply, nonrelB_apply]; linarith [hx.1])
    (fun x _ y _ ↦ by rw [(hd_a x).deriv, (hd_b x).deriv]; norm_num)
    hA2 hB2 (fun x _ ↦ hAB x) ⟨_, nonrel_upperBound_mem_and_eq⟩

/-- Section 7, Corollary 2 (line 196): exact closed-form value
`heteroclinicUpperBound = 2 + 2 * √(2 - log 3)`. -/
theorem nonrel_heteroclinicUpperBound_eq :
    heteroclinicUpperBound nonrelPrimA nonrelPrimB univ (nonrelA 0) 2 2 =
      2 + 2 * Real.sqrt (2 - Real.log 3) := by
  obtain ⟨_, _, hAB, hstruct⟩ := nonrel_primitives_and_structural
  have hstrict : StrictMonoOn (lyapunovPotential nonrelPrimA nonrelPrimB 2)
      ((univ : Set ℝ) ∩ Ici 2) :=
    strictMonoOn_lyapunovPotential_Ici convex_univ (fun x _ ↦ hAB x) (fun x _ ↦ hstruct x)
      (fun _ _ _ ↦ zero_lt_one)
  obtain ⟨hU_mem, hU_eq, _⟩ := nonrel_heteroclinic_upperBound_spec
  obtain ⟨hX_mem, hX_eq⟩ := nonrel_upperBound_mem_and_eq
  exact hstrict.injOn hU_mem hX_mem (hU_eq.trans hX_eq.symm)

/-- Section 7, Corollary 2 (lines 190--196): every heteroclinic trajectory `γ` of the
non-relativistic system satisfies `(γ t).1 ≤ 2 + 2 * √(2 - log 3)` for all `t : ℝ`. -/
theorem nonrel_heteroclinic_x_le {γ : ℝ → ℝ × ℝ}
    (hγ : IsHeteroclinicTrajectory nonrelA nonrelB univ 2 γ) (t : ℝ) :
    (γ t).1 ≤ 2 + 2 * Real.sqrt (2 - Real.log 3) := by
  rw [← nonrel_heteroclinicUpperBound_eq]
  exact nonrel_heteroclinic_upperBound_spec.2.2 hγ t

/-! ## 3. Section 7, Corollary 3: General Linear-EOS Relativistic TOV Bound (`κ > 0`) -/

/-- Section 7, Corollary 3 (line 205, repaired): for `0 < κ` and `x < 1`, the Lyapunov
potential is `H_κ(x) = -((1 + 5 * κ) / (2 * κ)) * x - c_κ * log(1 - x) + D_κ`. -/
theorem kappa_potential_eq {κ : ℝ} (hκ : 0 < κ) {x : ℝ} (hx : x < 1) :
    lyapunovPotential (kappaPrimA κ) (kappaPrimB κ) (kappaZ κ) x =
      -((1 + 5 * κ) / (2 * κ)) * x - cKappa κ * Real.log (1 - x) + constDKappa κ := by
  have hden : 4 * κ + (1 + κ) ^ 2 ≠ 0 := by positivity
  have hcoeff : kappaZ κ * ((1 + κ) / 2) + (1 + κ) / (2 * κ) = cKappa κ := by
    simp only [kappaZ_apply, cKappa_apply]; field_simp [hκ.ne', hden]; ring
  simp only [lyapunovPotential_apply, kappaPrimA_apply, kappaPrimB_apply, constDKappa_apply]
  have hlog : Real.log (1 - x) - Real.log (1 - kappaZ κ) =
      Real.log ((1 - x) / (1 - kappaZ κ)) :=
    (Real.log_div (sub_pos.mpr hx).ne' (sub_pos.mpr (kappaZ_mem_Ioo hκ).2).ne').symm
  rw [hlog]
  linear_combination -(Real.log ((1 - x) / (1 - kappaZ κ))) * hcoeff + cKappa κ * hlog

/-- Section 7, Corollary 3 (line 212, repaired): expanded logarithmic formula for `constDKappa κ`
when `0 < κ`. -/
theorem constDKappa_eq {κ : ℝ} (hκ : 0 < κ) :
    constDKappa κ = 2 * (1 + 5 * κ) / (4 * κ + (1 + κ) ^ 2) +
      cKappa κ * Real.log ((1 + κ) ^ 2 / (4 * κ + (1 + κ) ^ 2)) := by
  have hden : 4 * κ + (1 + κ) ^ 2 ≠ 0 := by positivity
  have h1mz : 1 - kappaZ κ = (1 + κ) ^ 2 / (4 * κ + (1 + κ) ^ 2) := by
    simp only [kappaZ_apply]; field_simp [hden]; ring
  have hlin : ((1 + 5 * κ) / (2 * κ)) * kappaZ κ = 2 * (1 + 5 * κ) / (4 * κ + (1 + κ) ^ 2) := by
    simp only [kappaZ_apply]; field_simp [hκ.ne', hden]; ring
  rw [constDKappa_apply, h1mz, hlin]

/-- Section 7, Corollary 3 (line 236): expanded logarithmic formula for `constEKappa κ` when
`0 < κ`. -/
theorem constEKappa_eq {κ : ℝ} (hκ : 0 < κ) :
    constEKappa κ = 12 * κ / (3 * κ ^ 2 + 8 * κ + 1) - 4 * κ / (4 * κ + (1 + κ) ^ 2) -
      (4 * κ / (4 * κ + (1 + κ) ^ 2)) *
        Real.log ((3 * κ ^ 2 + 18 * κ + 3) / (3 * κ ^ 2 + 8 * κ + 1)) := by
  have hden1 : 3 * κ ^ 2 + 8 * κ + 1 ≠ 0 := by positivity
  have hden2 : 4 * κ + (1 + κ) ^ 2 ≠ 0 := by positivity
  have hw : (2 + 1) * kappaW κ = 12 * κ / (3 * κ ^ 2 + 8 * κ + 1) := by
    simp only [kappaW_apply]; ring
  have hz : kappaZ κ = 4 * κ / (4 * κ + (1 + κ) ^ 2) := by
    simp only [kappaZ_apply]; ring_nf
  have hratio : (2 + 1) * kappaW κ / kappaZ κ =
      (3 * κ ^ 2 + 18 * κ + 3) / (3 * κ ^ 2 + 8 * κ + 1) := by
    simp only [kappaW_apply, kappaZ_apply]; field_simp [hκ.ne', hden1, hden2]; ring
  simp only [constEKappa_apply, heteroclinicEnergy_apply]
  rw [hratio, hw, hz]

private lemma kappa_basic_ineqs {κ : ℝ} (hκ : 0 < κ) :
    0 < cKappa κ ∧ 0 < alphaKappa κ ∧ 0 < kappaW κ ∧ kappaW κ < kappaZ κ ∧
      kappaZ κ < 3 * kappaW κ ∧ alphaKappa κ * (1 - kappaZ κ) = 1 ∧
      (1 + 5 * κ) / (2 * κ) = alphaKappa κ * cKappa κ := by
  have hden1 : 0 < 3 * κ ^ 2 + 8 * κ + 1 := by positivity
  have hden2 : 0 < 4 * κ + (1 + κ) ^ 2 := by positivity
  refine ⟨by rw [cKappa_apply]; positivity, by rw [alphaKappa_apply]; positivity,
    by rw [kappaW_apply]; positivity, ?_, ?_, ?_, ?_⟩
  · simp only [kappaW_apply, kappaZ_apply]
    rw [div_lt_div_iff₀ hden1 (by positivity)]
    nlinarith [sq_pos_of_pos hκ]
  · simp only [kappaW_apply, kappaZ_apply]
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) hden1]
    nlinarith [sq_pos_of_pos hκ]
  · simp only [alphaKappa_apply, kappaZ_apply]
    field_simp [hden2.ne']; ring
  · simp only [alphaKappa_apply, cKappa_apply]
    field_simp [hκ.ne', hden2.ne']; ring

private lemma kappa_upperBound_arg_bounds {κ : ℝ} (hκ : 0 < κ) :
    let arg : ℝ := -alphaKappa κ *
      Real.exp (-alphaKappa κ - (constEKappa κ - constDKappa κ) / cKappa κ);
    -Real.exp (-1) < arg ∧ arg < 0 ∧
      Real.exp (-1 - constEKappa κ / cKappa κ) = -arg := by
  intro arg
  obtain ⟨hc_pos, hα_pos, _, _, hzw, hαz, hαc⟩ := kappa_basic_ineqs hκ
  have hz_pos : 0 < kappaZ κ := (kappaZ_mem_Ioo hκ).1
  have hE_pos : 0 < constEKappa κ := by
    rw [constEKappa_apply]
    exact heteroclinicEnergy_pos hz_pos (by linarith)
  have h1mz_pos : 0 < 1 - kappaZ κ := sub_pos.mpr (kappaZ_mem_Ioo hκ).2
  have hD_rel : constDKappa κ / cKappa κ = alphaKappa κ - 1 - Real.log (alphaKappa κ) := by
    have h0 := kappa_primitives_and_structural hκ
    have hpot0 : lyapunovPotential (kappaPrimA κ) (kappaPrimB κ) (kappaZ κ) (kappaZ κ) = 0 :=
      lyapunovPotential_at_stationary h0.1 h0.2.1
    rw [kappa_potential_eq hκ (kappaZ_mem_Ioo hκ).2, hαc] at hpot0
    have hlog_inv : Real.log (1 - kappaZ κ) = -Real.log (alphaKappa κ) := by
      rw [show 1 - kappaZ κ = (alphaKappa κ)⁻¹ from eq_inv_of_mul_eq_one_right hαz, Real.log_inv]
    have hdiv : (-alphaKappa κ * cKappa κ * kappaZ κ - cKappa κ * Real.log (1 - kappaZ κ) +
        constDKappa κ) / cKappa κ = 0 := by
      have : -alphaKappa κ * cKappa κ * kappaZ κ - cKappa κ * Real.log (1 - kappaZ κ) +
          constDKappa κ = 0 := by linarith
      rw [this, zero_div]
    have hD_div : constDKappa κ / cKappa κ =
        alphaKappa κ * kappaZ κ + Real.log (1 - kappaZ κ) := by
      field_simp [hc_pos.ne'] at hdiv ⊢; linarith
    rw [hD_div, hlog_inv]
    linear_combination -hαz
  have hneg_arg : -arg = Real.exp (-1 - constEKappa κ / cKappa κ) := by
    have hexp_eq : -alphaKappa κ - (constEKappa κ - constDKappa κ) / cKappa κ =
        -1 - Real.log (alphaKappa κ) - constEKappa κ / cKappa κ := by
      have : (constEKappa κ - constDKappa κ) / cKappa κ =
          constEKappa κ / cKappa κ - constDKappa κ / cKappa κ := sub_div _ _ _
      linarith
    dsimp only [arg]
    rw [neg_mul, neg_neg, hexp_eq, show -1 - Real.log (alphaKappa κ) - constEKappa κ / cKappa κ =
        (-Real.log (alphaKappa κ)) + (-1 - constEKappa κ / cKappa κ) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hα_pos, mul_inv_cancel_left₀ hα_pos.ne']
  have hexp_lt : Real.exp (-1 - constEKappa κ / cKappa κ) < Real.exp (-1) :=
    Real.exp_lt_exp.mpr (by linarith [div_pos hE_pos hc_pos])
  refine ⟨?_, ?_, hneg_arg.symm⟩
  · linarith
  · have : 0 < Real.exp (-1 - constEKappa κ / cKappa κ) := Real.exp_pos _
    linarith

private lemma kappa_upperBound_witness_spec {κ : ℝ} (hκ : 0 < κ) :
    let X : ℝ := 1 + Real.lambertW (-alphaKappa κ *
      Real.exp (-alphaKappa κ - (constEKappa κ - constDKappa κ) / cKappa κ)) / alphaKappa κ
    X ∈ Iio 1 ∩ Ici (kappaZ κ) ∧
      lyapunovPotential (kappaPrimA κ) (kappaPrimB κ) (kappaZ κ) X = constEKappa κ := by
  intro X
  set arg : ℝ := -alphaKappa κ *
    Real.exp (-alphaKappa κ - (constEKappa κ - constDKappa κ) / cKappa κ)
  obtain ⟨harg_gt, harg_lt, _⟩ := kappa_upperBound_arg_bounds hκ
  obtain ⟨hc_pos, hα_pos, _, _, _, hαz, hαc⟩ := kappa_basic_ineqs hκ
  have hW_gt : -1 < Real.lambertW arg := Real.lambertW_neg_one_lt harg_gt
  have hW_lt : Real.lambertW arg < 0 := by
    rw [← Real.lambertW_zero]
    exact Real.lambertW_strictMonoOn (mem_Ici.mpr harg_gt.le)
      (mem_Ici.mpr (by linarith [Real.exp_pos (-1)])) harg_lt
  have hX_lt : X < 1 := by
    have : Real.lambertW arg / alphaKappa κ < 0 := div_neg_of_neg_of_pos hW_lt hα_pos
    dsimp only [X]; linarith
  have hX_ge : kappaZ κ ≤ X := by
    have h1 : -(1 / alphaKappa κ) < Real.lambertW arg / alphaKappa κ := by
      simpa only [neg_div] using div_lt_div_of_pos_right hW_gt hα_pos
    have h2 : kappaZ κ = 1 - 1 / alphaKappa κ := by
      have h' : (1 - kappaZ κ) * alphaKappa κ = 1 := by linarith
      have := eq_div_of_mul_eq hα_pos.ne' h'; linarith
    dsimp only [X]; dsimp only [arg] at h1; linarith
  have hW_mul : Real.lambertW arg * Real.exp (Real.lambertW arg) = arg :=
    Real.lambertW_mul_exp harg_gt.le
  have hnegW_pos : 0 < -Real.lambertW arg := neg_pos.mpr hW_lt
  have hlogW : Real.log (-Real.lambertW arg) + Real.lambertW arg =
      Real.log (alphaKappa κ) - alphaKappa κ - (constEKappa κ - constDKappa κ) / cKappa κ := by
    have heq : -Real.lambertW arg * Real.exp (Real.lambertW arg) = alphaKappa κ *
        Real.exp (-alphaKappa κ - (constEKappa κ - constDKappa κ) / cKappa κ) := by
      linear_combination -hW_mul
    have hlog_both := congrArg Real.log heq
    rw [Real.log_mul hnegW_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hα_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_both
    linarith
  have h1mX : 1 - X = -Real.lambertW arg / alphaKappa κ := by dsimp only [X]; ring
  have hlog1mX : Real.log (1 - X) = Real.log (-Real.lambertW arg) - Real.log (alphaKappa κ) := by
    rw [h1mX, Real.log_div hnegW_pos.ne' hα_pos.ne']
  refine ⟨⟨hX_lt, hX_ge⟩, ?_⟩
  have hlogW' : cKappa κ * (Real.log (-Real.lambertW arg) + Real.lambertW arg) =
      cKappa κ * (Real.log (alphaKappa κ) - alphaKappa κ) -
        (constEKappa κ - constDKappa κ) := by
    rw [hlogW]; field_simp [hc_pos.ne']
  have hterm : (alphaKappa κ * cKappa κ) * (1 + Real.lambertW arg / alphaKappa κ) =
      alphaKappa κ * cKappa κ + cKappa κ * Real.lambertW arg := by
    field_simp [hα_pos.ne']
  have hX_eq : X = 1 + Real.lambertW arg / alphaKappa κ := rfl
  rw [kappa_potential_eq hκ hX_lt, hαc, hlog1mX, hX_eq, neg_mul, hterm]
  linear_combination -hlogW'

/-- Section 7, Corollary 3 (lines 219--227, repaired): existence of the upper-bound root
`X ∈ [kappaZ κ, 1)` solving `lyapunovPotential (kappaPrimA κ) (kappaPrimB κ) (kappaZ κ) X =
constEKappa κ` for every `0 < κ`. -/
theorem exists_kappa_upperBound {κ : ℝ} (hκ : 0 < κ) :
    ∃ X ∈ Iio 1 ∩ Ici (kappaZ κ),
      lyapunovPotential (kappaPrimA κ) (kappaPrimB κ) (kappaZ κ) X = constEKappa κ :=
  ⟨_, kappa_upperBound_witness_spec hκ⟩

private lemma kappa_contDiff_and_deriv {n : WithTop ℕ∞} {κ : ℝ} (hκ : 0 < κ) :
    ContDiffOn ℝ n (kappaA κ) (Iio 1) ∧ ContDiffOn ℝ n (kappaB κ) (Iio 1) ∧
      ∀ x < (1 : ℝ),
        HasDerivAt (kappaA κ) (-((1 + κ) / (2 * κ * (1 - x) ^ 2))) x ∧
        HasDerivAt (kappaB κ) (((1 + κ) / 2) / (1 - x) ^ 2) x := by
  have ha_cd : ContDiffOn ℝ n (kappaA κ) (Iio 1) := by
    rw [funext (kappaA_apply κ)]
    exact (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).div
      (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id))
      fun x hx ↦ mul_ne_zero (by positivity) (sub_pos.mpr hx).ne'
  have hb_cd : ContDiffOn ℝ n (kappaB κ) (Iio 1) := by
    rw [funext (kappaB_apply κ)]
    exact contDiffOn_const.mul (contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id)
      fun x hx ↦ (sub_pos.mpr hx).ne')
  refine ⟨ha_cd, hb_cd, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have h1mx : 0 < 1 - x := sub_pos.mpr hx
    have hnum : HasDerivAt (fun u : ℝ ↦ 4 * κ - (1 + 5 * κ) * u) (-(1 + 5 * κ)) x :=
      ((hasDerivAt_const x (4 * κ)).fun_sub
        ((hasDerivAt_id' x).const_mul (1 + 5 * κ))).congr_deriv (by ring)
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * κ * (1 - u)) (-(2 * κ)) x :=
      (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).const_mul
        (2 * κ)).congr_deriv (by ring)
    rw [funext (kappaA_apply κ)]
    exact (hnum.fun_div hden (mul_ne_zero (by positivity) h1mx.ne')).congr_deriv
      (by field_simp [hκ.ne', h1mx.ne']; ring)
  · have h1mx : 0 < 1 - x := sub_pos.mpr hx
    have hden : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
    rw [funext (kappaB_apply κ)]
    refine (((hasDerivAt_const x (1 : ℝ)).fun_div hden h1mx.ne').const_mul
      ((1 + κ) / 2)).congr_deriv ?_
    ring

private lemma kappa_heteroclinic_upperBound_spec {κ : ℝ} (hκ : 0 < κ) :
    heteroclinicUpperBound (kappaPrimA κ) (kappaPrimB κ) (Iio 1)
        (kappaA κ 0) (kappaW κ) (kappaZ κ) ∈ Iio 1 ∩ Ici (kappaZ κ) ∧
      lyapunovPotential (kappaPrimA κ) (kappaPrimB κ) (kappaZ κ)
        (heteroclinicUpperBound (kappaPrimA κ) (kappaPrimB κ) (Iio 1)
          (kappaA κ 0) (kappaW κ) (kappaZ κ)) = constEKappa κ ∧
      ∀ {γ : ℝ → ℝ × ℝ}, IsHeteroclinicTrajectory (kappaA κ) (kappaB κ) (Iio 1) (kappaZ κ) γ →
        ∀ t : ℝ, (γ t).1 ≤
          heteroclinicUpperBound (kappaPrimA κ) (kappaPrimB κ) (Iio 1)
            (kappaA κ 0) (kappaW κ) (kappaZ κ) := by
  obtain ⟨hAz, hBz, hAB, hstruct⟩ := kappa_primitives_and_structural hκ
  obtain ⟨_, _, hw_pos, hwz, hzw, _, _⟩ := kappa_basic_ineqs hκ
  obtain ⟨hz_pos, hz_lt⟩ := kappaZ_mem_Ioo hκ
  obtain ⟨ha_cd, hb_cd, hderiv_ab⟩ := kappa_contDiff_and_deriv (n := 1) hκ
  have ha0_eq : kappaA κ 0 = 2 := by rw [kappaA_apply]; field_simp [hκ.ne']; ring
  have hw_eq : (kappaA κ 0 + 1) * kappaW κ * kappaB κ (kappaW κ) = kappaA κ (kappaW κ) := by
    have hw_lt : kappaW κ < 1 := hwz.trans hz_lt
    have h1mw : 1 - kappaW κ ≠ 0 := (sub_pos.mpr hw_lt).ne'
    have hden1 : 3 * κ ^ 2 + 8 * κ + 1 ≠ 0 := by positivity
    rw [ha0_eq]; simp only [kappaA_apply, kappaB_apply, kappaW_apply]
    field_simp [hκ.ne', hden1, h1mw]; ring
  have hbx : ∀ x ∈ Icc 0 (kappaW κ), kappaA κ x - kappaA κ 0 ≤
      (kappaA κ 0 + 1) * x * kappaB κ x := fun x hx ↦ by
    have hx_lt : x < 1 := hx.2.trans_lt (hwz.trans hz_lt)
    have h1mx : 0 < 1 - x := sub_pos.mpr hx_lt
    rw [ha0_eq, (kappa_algebraic_identities hκ.ne' hx_lt).1]
    have hle0 : 2 - (1 + κ) / (2 * κ) * (x / (1 - x)) - 2 ≤ 0 := by
      have : 0 ≤ (1 + κ) / (2 * κ) * (x / (1 - x)) :=
        mul_nonneg (by positivity) (div_nonneg hx.1 h1mx.le)
      linarith
    have hrhs : 0 ≤ (2 + 1) * x * kappaB κ x := by
      rw [kappaB_apply]; exact mul_nonneg (by linarith [hx.1]) (by positivity)
    linarith
  have hderiv : ∀ x ∈ Icc (kappaW κ) (kappaZ κ),
      ∀ y ∈ Icc (kappaZ κ) ((kappaA κ 0 + 1) * kappaW κ),
        deriv (kappaA κ) x - deriv (kappaB κ) x * y < 0 := fun x hx y hy ↦ by
    have hx_lt : x < 1 := hx.2.trans_lt hz_lt
    have h1mx : 0 < 1 - x := sub_pos.mpr hx_lt
    obtain ⟨hda, hdb⟩ := hderiv_ab x hx_lt
    rw [hda.deriv, hdb.deriv]
    have hneg_a : -((1 + κ) / (2 * κ * (1 - x) ^ 2)) < 0 :=
      neg_neg_of_pos (by positivity)
    have hpos_b : 0 ≤ (1 + κ) / 2 / (1 - x) ^ 2 * y :=
      mul_nonneg (by positivity) (hz_pos.le.trans hy.1)
    linarith
  have hX_ex : ∃ X ∈ Iio (1 : ℝ) ∩ Ici (kappaZ κ),
      lyapunovPotential (kappaPrimA κ) (kappaPrimB κ) (kappaZ κ) X =
        heteroclinicEnergy (kappaA κ 0) (kappaW κ) (kappaZ κ) := by
    simpa only [ha0_eq, ← constEKappa_apply] using exists_kappa_upperBound hκ
  have hmain := heteroclinic_x_le_upperBound isOpen_Iio (convex_Iio 1)
    (mem_Iio.mpr zero_lt_one) hz_lt ha_cd hb_cd
    (fun x hx ↦ by rw [kappaB_apply]; have := sub_pos.mpr hx; positivity)
    (fun x hx ↦ by have := sub_pos.mpr hx; positivity)
    (fun x hx _ ↦ by have := sub_pos.mpr hx; positivity)
    hw_pos hwz.le (by rw [ha0_eq]; linarith [hzw]) (by rw [ha0_eq]; norm_num)
    (fun x hx ↦ (kappa_primitives_and_structural hκ).2.2.2 x hx) hw_eq hbx hderiv
    hAz hBz hAB hX_ex
  simpa only [ha0_eq, ← constEKappa_apply] using hmain

/-- Section 7, Corollary 3 (lines 221--227, repaired): exact Lambert $W$ formula for
`heteroclinicUpperBound` in the linear-EOS relativistic TOV model for every `0 < κ`. -/
theorem kappa_heteroclinicUpperBound_eq {κ : ℝ} (hκ : 0 < κ) :
    heteroclinicUpperBound (kappaPrimA κ) (kappaPrimB κ) (Iio 1)
        (kappaA κ 0) (kappaW κ) (kappaZ κ) =
      1 + Real.lambertW (-alphaKappa κ *
        Real.exp (-alphaKappa κ - (constEKappa κ - constDKappa κ) / cKappa κ)) /
          alphaKappa κ := by
  obtain ⟨_, _, hAB, hstruct⟩ := kappa_primitives_and_structural hκ
  have hstrict : StrictMonoOn (lyapunovPotential (kappaPrimA κ) (kappaPrimB κ) (kappaZ κ))
      (Iio (1 : ℝ) ∩ Ici (kappaZ κ)) :=
    strictMonoOn_lyapunovPotential_Ici (convex_Iio 1) hAB hstruct
      (fun x hx _ ↦ by have := sub_pos.mpr hx; positivity)
  obtain ⟨hU_mem, hU_eq, _⟩ := kappa_heteroclinic_upperBound_spec hκ
  obtain ⟨hX_mem, hX_eq⟩ := kappa_upperBound_witness_spec hκ
  exact hstrict.injOn hU_mem hX_mem (hU_eq.trans hX_eq.symm)

/-- Section 7, Corollary 3 (lines 219--227, repaired): every heteroclinic trajectory `γ` of the
linear-EOS TOV system (`0 < κ`) in `(-∞, 1)` satisfies `(γ t).1 ≤ heteroclinicUpperBound ...`
and the closed-form Lambert $W$ bound for all `t : ℝ`. -/
theorem kappa_heteroclinic_x_le {κ : ℝ} (hκ : 0 < κ) {γ : ℝ → ℝ × ℝ}
    (hγ : IsHeteroclinicTrajectory (kappaA κ) (kappaB κ) (Iio 1) (kappaZ κ) γ) (t : ℝ) :
    (γ t).1 ≤ heteroclinicUpperBound (kappaPrimA κ) (kappaPrimB κ) (Iio 1)
        (kappaA κ 0) (kappaW κ) (kappaZ κ) ∧
      (γ t).1 ≤ 1 + Real.lambertW (-alphaKappa κ *
        Real.exp (-alphaKappa κ - (constEKappa κ - constDKappa κ) / cKappa κ)) /
          alphaKappa κ := by
  have hle := (kappa_heteroclinic_upperBound_spec hκ).2.2 hγ t
  exact ⟨hle, le_of_le_of_eq hle (kappa_heteroclinicUpperBound_eq hκ)⟩

/-- Section 7, Corollary 3 (line 238): parameter agreement at `κ = 1` with the stiff
relativistic TOV system (`Corollary 1`). -/
theorem kappa_one_agreement :
    alphaKappa 1 = 2 ∧ cKappa 1 = 3 / 2 ∧
      constEKappa 1 = 1 / 2 - (1 / 2) * Real.log 2 ∧
      constDKappa 1 = 3 / 2 - (3 / 2) * Real.log 2 := by
  refine ⟨by norm_num [alphaKappa_apply], by norm_num [cKappa_apply], ?_, ?_⟩
  · simp only [constEKappa_apply, heteroclinicEnergy_apply, kappaW_apply, kappaZ_apply]
    rw [show ((2 : ℝ) + 1) * (4 * 1 / (3 * 1 ^ 2 + 8 * 1 + 1)) /
        (4 * 1 / ((1 + 1) ^ 2 + 4 * 1)) = 2 by norm_num]
    norm_num
  · simp only [constDKappa_apply, cKappa_apply, kappaZ_apply]
    rw [show (1 : ℝ) - 4 * 1 / ((1 + 1) ^ 2 + 4 * 1) = 2⁻¹ by norm_num, Real.log_inv]
    norm_num; ring

private lemma relA_eq_kappaA_one : relA = kappaA 1 := funext fun x ↦ by
  simp only [relA_apply, kappaA_apply]
  rw [show 4 * (1 : ℝ) - (1 + 5 * 1) * x = 2 * (2 - 3 * x) by ring,
    show 2 * (1 : ℝ) * (1 - x) = 2 * (1 - x) by ring, mul_div_mul_left _ _ two_ne_zero]

private lemma relB_eq_kappaB_one : relB = kappaB 1 := funext fun x ↦ by
  simp only [relB_apply, kappaB_apply]; norm_num

private lemma kappaPrimA_one_eq_relPrimA : kappaPrimA 1 = relPrimA := funext fun x ↦ by
  have hlog2 : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  simp only [kappaPrimA_apply, relPrimA_apply, show kappaZ 1 = 1 / 2 by norm_num [kappaZ_apply]]
  rw [hlog2]; norm_num; ring

private lemma kappaPrimB_one_eq_relPrimB : kappaPrimB 1 = relPrimB := funext fun x ↦ by
  have hlog2 : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  simp only [kappaPrimB_apply, relPrimB_apply, show kappaZ 1 = 1 / 2 by norm_num [kappaZ_apply]]
  rw [hlog2]; norm_num; ring

/-- Section 7, Corollary 3 (line 238): equality of `heteroclinicUpperBound` at `κ = 1` with
the stiff relativistic TOV bound (`Corollary 1`). -/
theorem kappa_one_upperBound_eq_rel :
    heteroclinicUpperBound (kappaPrimA 1) (kappaPrimB 1) (Iio 1)
        (kappaA 1 0) (kappaW 1) (kappaZ 1) =
      heteroclinicUpperBound relPrimA relPrimB (Iio 1) (relA 0) (1 / 3) (1 / 2) := by
  rw [kappaPrimA_one_eq_relPrimA, kappaPrimB_one_eq_relPrimB,
    show kappaA 1 0 = relA 0 by norm_num [kappaA_apply, relA_apply],
    show kappaW 1 = 1 / 3 by norm_num [kappaW_apply],
    show kappaZ 1 = 1 / 2 by norm_num [kappaZ_apply]]

/-- Section 7, Corollary 3 & Section 10 (lines 238, 296): in the radiation model `κ = 1 / 3`
(`p = c² ϱ / 3`), the true heteroclinic upper bound is strictly smaller than Bondi's `16 / 25`
(`0.64`) limit. -/
theorem kappa_one_third_lt :
    heteroclinicUpperBound (kappaPrimA (1 / 3)) (kappaPrimB (1 / 3)) (Iio 1)
        (kappaA (1 / 3) 0) (kappaW (1 / 3)) (kappaZ (1 / 3)) < 16 / 25 := by
  have hκ : (0 : ℝ) < 1 / 3 := by norm_num
  have hz : kappaZ (1 / 3) = 3 / 7 := by norm_num [kappaZ_apply]
  have hw : kappaW (1 / 3) = 1 / 3 := by norm_num [kappaW_apply]
  have h50_49 : Real.log (50 / 49 : ℝ) = Real.log 2 + 2 * Real.log 5 - 2 * Real.log 7 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (50 : ℝ) = 2 * 5 ^ 2 by norm_num,
      show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; norm_num
  have hlog7_ub : Real.log 7 ≤ (Real.log 2 + 2 * Real.log 5 - 1 / 50) / 2 := by
    have h49 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 49 / 50)
    rw [show (49 / 50 : ℝ) = (50 / 49 : ℝ)⁻¹ by norm_num, Real.log_inv, h50_49] at h49
    norm_num at h49; linarith
  have hE_eq : constEKappa (1 / 3) = 4 / 7 - (3 / 7 : ℝ) * (Real.log 7 - Real.log 3) := by
    simp only [constEKappa_apply, heteroclinicEnergy_apply, hw, hz]
    rw [show (2 + 1) * (1 / 3 : ℝ) / (3 / 7) = 7 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]; ring
  have hH_val : lyapunovPotential (kappaPrimA (1 / 3)) (kappaPrimB (1 / 3)) (kappaZ (1 / 3))
      (16 / 25) =
      -148 / 175 - (16 / 7 : ℝ) * (2 * Real.log 3 + Real.log 7 - 2 * Real.log 2 -
        2 * Real.log 5) := by
    have hlog_c : Real.log (1 - (16 / 25 : ℝ)) - Real.log (4 / 7) =
        2 * Real.log 3 + Real.log 7 - 2 * Real.log 2 - 2 * Real.log 5 := by
      rw [show (1 : ℝ) - 16 / 25 = 3 ^ 2 / 5 ^ 2 by norm_num,
        show (4 / 7 : ℝ) = 2 ^ 2 / 7 by norm_num,
        Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]; norm_num; ring
    simp only [lyapunovPotential_apply, kappaPrimA_apply, kappaPrimB_apply, hz]
    rw [show (1 : ℝ) - 3 / 7 = 4 / 7 by norm_num]
    linear_combination -(16 / 7 : ℝ) * hlog_c
  have hE_lt : constEKappa (1 / 3) <
      lyapunovPotential (kappaPrimA (1 / 3)) (kappaPrimB (1 / 3)) (kappaZ (1 / 3)) (16 / 25) := by
    rw [hE_eq, hH_val]
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, hlog7_ub]
  obtain ⟨_, _, hAB, hstruct⟩ := kappa_primitives_and_structural hκ
  have hstrict : StrictMonoOn
      (lyapunovPotential (kappaPrimA (1 / 3)) (kappaPrimB (1 / 3)) (kappaZ (1 / 3)))
      (Iio (1 : ℝ) ∩ Ici (kappaZ (1 / 3))) :=
    strictMonoOn_lyapunovPotential_Ici (convex_Iio 1) hAB hstruct
      (fun x hx _ ↦ by have := sub_pos.mpr hx; positivity)
  obtain ⟨hU_mem, hU_eq, _⟩ := kappa_heteroclinic_upperBound_spec hκ
  have h64_mem : (16 / 25 : ℝ) ∈ Iio (1 : ℝ) ∩ Ici (kappaZ (1 / 3)) := by
    rw [hz]; exact ⟨by norm_num, by norm_num⟩
  by_contra hle; push Not at hle
  have hmono := hstrict.monotoneOn h64_mem hU_mem hle
  rw [hU_eq] at hmono
  linarith

/-- Section 7, Corollary 3 (line 238, repaired): exact closed-form Lambert $W$ value of the
radiation (`κ = 1 / 3`) upper bound `X = 1 + (4 / 7) * W(-(7 / 3) ^ (3 / 16) * exp (-5 / 4))`. -/
theorem kappa_one_third_upperBound_eq :
    heteroclinicUpperBound (kappaPrimA (1 / 3)) (kappaPrimB (1 / 3)) (Iio 1)
        (kappaA (1 / 3) 0) (kappaW (1 / 3)) (kappaZ (1 / 3)) =
      1 + (4 / 7) * Real.lambertW (-(7 / 3 : ℝ) ^ (3 / 16 : ℝ) * Real.exp (-5 / 4)) := by
  have hκ : (0 : ℝ) < 1 / 3 := by norm_num
  rw [kappa_heteroclinicUpperBound_eq hκ]
  have hα : alphaKappa (1 / 3) = 7 / 4 := by norm_num [alphaKappa_apply]
  have hc : cKappa (1 / 3) = 16 / 7 := by norm_num [cKappa_apply]
  have hz : kappaZ (1 / 3) = 3 / 7 := by norm_num [kappaZ_apply]
  have hw : kappaW (1 / 3) = 1 / 3 := by norm_num [kappaW_apply]
  have hE : constEKappa (1 / 3) = 4 / 7 - (3 / 7 : ℝ) * Real.log (7 / 3) := by
    simp only [constEKappa_apply, heteroclinicEnergy_apply, hw, hz]
    rw [show (2 + 1) * (1 / 3 : ℝ) / (3 / 7) = 7 / 3 by norm_num]
    ring
  have hD : constDKappa (1 / 3) = 12 / 7 + (16 / 7 : ℝ) * Real.log (4 / 7) := by
    simp only [constDKappa_apply, cKappa_apply, kappaZ_apply]
    norm_num
  have hexp_arg :
      -alphaKappa (1 / 3) - (constEKappa (1 / 3) - constDKappa (1 / 3)) / cKappa (1 / 3) =
        -5 / 4 + Real.log (4 / 7) + (3 / 16 : ℝ) * Real.log (7 / 3) := by
    rw [hα, hc, hE, hD]; ring
  have hexp_eq :
      Real.exp (-alphaKappa (1 / 3) -
          (constEKappa (1 / 3) - constDKappa (1 / 3)) / cKappa (1 / 3)) =
        (4 / 7 : ℝ) * (7 / 3 : ℝ) ^ (3 / 16 : ℝ) * Real.exp (-5 / 4) := by
    rw [hexp_arg, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
      Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log (7 / 3)) (3 / 16 : ℝ)]
    ring
  rw [hexp_eq, hα]
  have harg : -(7 / 4 : ℝ) * ((4 / 7 : ℝ) * (7 / 3 : ℝ) ^ (3 / 16 : ℝ) * Real.exp (-5 / 4)) =
      -(7 / 3 : ℝ) ^ (3 / 16 : ℝ) * Real.exp (-5 / 4) := by ring
  rw [harg]; ring

/-! ## 4. Section 7, Corollary 1 & Remark 1: Stiff Relativistic Bound -/

/-- Section 7, Corollary 1 (lines 169--171): for `x < 1`, explicit potential `2 * H(x)` and
critical Lyapunov level `2 * heteroclinicEnergy (relA 0) (1 / 3) (1 / 2)`. -/
theorem rel_heteroclinicPotential_eq :
    (∀ x < (1 : ℝ), 2 * lyapunovPotential relPrimA relPrimB (1 / 2) x =
      -6 * x - 3 * Real.log (1 - x) + 6 * (1 / 2 : ℝ) + 3 * Real.log (1 - 1 / 2 : ℝ)) ∧
      2 * heteroclinicEnergy (relA 0) (1 / 3) (1 / 2) =
        Real.log (1 / 2) - 2 * (1 / 2) + 2 * ((relA 0 + 1) * (1 / 3)) -
          Real.log ((relA 0 + 1) * (1 / 3)) := by
  refine ⟨fun x _ ↦ ?_, ?_⟩
  · have hlog2 : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
      rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
    simp only [lyapunovPotential_apply, relPrimA_apply, relPrimB_apply]
    rw [hlog2]; ring
  · simp only [heteroclinicEnergy_apply, relA_apply]
    rw [show ((2 - 3 * (0 : ℝ)) / (1 - 0) + 1) * (1 / 3) = 1 by norm_num,
      show (1 : ℝ) / (1 / 2) = 2 by norm_num,
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv, Real.log_one]; norm_num; ring

/-- Section 7, Corollary 1 (line 173): closed-form Lambert $W$ expressions for
`2 * heteroclinicUpperBound` in the stiff relativistic TOV model. -/
theorem rel_heteroclinicUpperBound_eq :
    2 * heteroclinicUpperBound relPrimA relPrimB (Iio 1) (relA 0) (1 / 3) (1 / 2) =
        2 + Real.lambertW (-2 * Real.exp (-4 / 3 - 2 / 3 * Real.log 2)) ∧
      2 * heteroclinicUpperBound relPrimA relPrimB (Iio 1) (relA 0) (1 / 3) (1 / 2) =
        2 + Real.lambertW (-(2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-4 / 3)) := by
  rw [← kappa_one_upperBound_eq_rel, kappa_heteroclinicUpperBound_eq one_pos]
  obtain ⟨hα, hc, hE, hD⟩ := kappa_one_agreement
  have hmain : 2 * (1 + Real.lambertW (-alphaKappa 1 *
      Real.exp (-alphaKappa 1 - (constEKappa 1 - constDKappa 1) / cKappa 1)) / alphaKappa 1) =
      2 + Real.lambertW (-2 * Real.exp (-4 / 3 - 2 / 3 * Real.log 2)) := by
    rw [hα, hc, hE, hD]; ring_nf
  have hrpow : -2 * Real.exp (-4 / 3 - 2 / 3 * Real.log 2) =
      -(2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-4 / 3) := by
    have hcoeff : (2 : ℝ) * Real.exp (-(2 / 3 : ℝ) * Real.log 2) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Real.rpow_def_of_pos two_pos]
      nth_rw 1 [← Real.exp_log two_pos]
      rw [← Real.exp_add]
      congr 1; ring
    rw [show (-4 / 3 : ℝ) - 2 / 3 * Real.log 2 = -4 / 3 + -(2 / 3) * Real.log 2 by ring,
      Real.exp_add]
    linear_combination -Real.exp (-4 / 3) * hcoeff
  exact ⟨hmain, hmain.trans (by rw [hrpow])⟩

/-- Section 7, Corollary 1 (line 175) & Section 10 (line 295): strict bound
`heteroclinicUpperBound < 7 / 10` (`0.7`) for the stiff relativistic TOV model. -/
theorem rel_heteroclinicUpperBound_lt :
    heteroclinicUpperBound relPrimA relPrimB (Iio 1) (relA 0) (1 / 3) (1 / 2) < 7 / 10 := by
  have h2X := rel_heteroclinicUpperBound_eq.2
  have hexp_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow2 : (2 : ℝ) ^ (1 / 3 : ℝ) < Real.exp (1 / 3) := by
    calc
      (2 : ℝ) ^ (1 / 3 : ℝ) < (Real.exp 1) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow zero_le_two hexp_gt2 (by norm_num)
      _ = Real.exp (1 / 3) := by rw [← Real.exp_mul, one_mul]
  have harg_gt : -Real.exp (-1) < -(2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-4 / 3) := by
    have hmul := mul_lt_mul_of_pos_right hpow2 (Real.exp_pos (-4 / 3))
    rw [← Real.exp_add, show (1 / 3 : ℝ) + -4 / 3 = -1 by ring] at hmul
    linarith
  have hpow15 : (3 / 5 : ℝ) ^ 15 * Real.exp 11 < 32 := by
    have hexp1 : Real.exp 1 < 11 / 4 := by linarith [Real.exp_one_lt_d9]
    have hexp11 : Real.exp 11 < (11 / 4 : ℝ) ^ 11 := by
      calc
        Real.exp 11 = Real.exp (((11 : ℕ) : ℝ) * 1) := by norm_num
        _ = (Real.exp 1) ^ 11 := Real.exp_nat_mul 1 11
        _ < (11 / 4 : ℝ) ^ 11 :=
          pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num : (11 : ℕ) ≠ 0)
    have hnum : (3 / 5 : ℝ) ^ 15 * (11 / 4 : ℝ) ^ 11 < 32 := by norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3 / 5) 15]
  have hcmp : (3 / 5 : ℝ) * Real.exp (11 / 15) < (2 : ℝ) ^ (1 / 3 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 15 (Real.rpow_nonneg zero_le_two _) ?_
    rw [mul_pow, ← Real.exp_nat_mul, show (15 : ℕ) * (11 / 15 : ℝ) = 11 by norm_num,
      ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)) 15, ← Real.rpow_mul zero_le_two,
      show (1 / 3 : ℝ) * (15 : ℕ) = 5 by norm_num]
    norm_num at hpow15 ⊢; exact hpow15
  have harg_lt : -(2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-4 / 3) <
      (-3 / 5 : ℝ) * Real.exp (-3 / 5) := by
    have hmul := mul_lt_mul_of_pos_right hcmp (Real.exp_pos (-4 / 3))
    rw [mul_assoc, ← Real.exp_add, show (11 / 15 : ℝ) + -4 / 3 = -3 / 5 by ring] at hmul
    linarith
  have hW_lt : Real.lambertW (-(2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-4 / 3)) < -3 / 5 := by
    have hmono := Real.lambertW_strictMonoOn harg_gt.le (harg_gt.le.trans harg_lt.le) harg_lt
    rwa [Real.lambertW_mul_exp_self (by norm_num : (-1 : ℝ) ≤ -3 / 5)] at hmono
  linarith

/-- Section 7, Corollary 1 (lines 167--175): every heteroclinic trajectory `γ` of the stiff
relativistic TOV system in `(-∞, 1)` satisfies `(γ t).1 ≤ heteroclinicUpperBound ...` and
`(γ t).1 < 7 / 10` for all `t : ℝ`. -/
theorem rel_heteroclinic_x_le {γ : ℝ → ℝ × ℝ}
    (hγ : IsHeteroclinicTrajectory relA relB (Iio 1) (1 / 2) γ) (t : ℝ) :
    (γ t).1 ≤ heteroclinicUpperBound relPrimA relPrimB (Iio 1) (relA 0) (1 / 3) (1 / 2) ∧
      (γ t).1 < 7 / 10 := by
  have hγ1 : IsHeteroclinicTrajectory (kappaA 1) (kappaB 1) (Iio 1) (kappaZ 1) γ := by
    rwa [← relA_eq_kappaA_one, ← relB_eq_kappaB_one,
      show kappaZ 1 = 1 / 2 by norm_num [kappaZ_apply]]
  have hle := (kappa_heteroclinic_x_le one_pos hγ1 t).1
  rw [kappa_one_upperBound_eq_rel] at hle
  exact ⟨hle, hle.trans_lt rel_heteroclinicUpperBound_lt⟩

/-- Section 7, Remark 1 (line 179): `8 * π`-rescaling relation between the `rescaledRel`
upper bound on `(-∞, 1 / (8 * π))` and the unscaled `rel` upper bound on `(-∞, 1)`. -/
theorem rescaledRel_heteroclinicUpperBound_eq :
    8 * Real.pi * heteroclinicUpperBound rescaledRelPrimA rescaledRelPrimB
        (Iio (1 / (8 * Real.pi))) (rescaledRelA 0) (1 / (24 * Real.pi)) (1 / (16 * Real.pi)) =
      heteroclinicUpperBound relPrimA relPrimB (Iio 1) (relA 0) (1 / 3) (1 / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : 0 < 8 * Real.pi := by positivity
  set c : ℝ := 8 * Real.pi
  let U : ℝ := heteroclinicUpperBound relPrimA relPrimB (Iio 1) (relA 0) (1 / 3) (1 / 2)
  have hU_spec : U ∈ Iio (1 : ℝ) ∩ Ici (1 / 2) ∧
      lyapunovPotential relPrimA relPrimB (1 / 2) U =
        heteroclinicEnergy (relA 0) (1 / 3) (1 / 2) := by
    have ha0 : kappaA 1 0 = relA 0 := by norm_num [kappaA_apply, relA_apply]
    have hw : kappaW 1 = 1 / 3 := by norm_num [kappaW_apply]
    have hz : kappaZ 1 = 1 / 2 := by norm_num [kappaZ_apply]
    have hE_eq : constEKappa 1 = heteroclinicEnergy (relA 0) (1 / 3) (1 / 2) := by
      rw [constEKappa_apply, hw, hz, show (2 : ℝ) = relA 0 by norm_num [relA_apply]]
    have hk := kappa_heteroclinic_upperBound_spec one_pos
    rw [kappaPrimA_one_eq_relPrimA, kappaPrimB_one_eq_relPrimB, ha0, hw, hz, hE_eq] at hk
    exact ⟨hk.1, hk.2.1⟩
  have hpot_scale : ∀ x : ℝ,
      lyapunovPotential rescaledRelPrimA rescaledRelPrimB (1 / (16 * Real.pi)) x =
        (1 / c) * lyapunovPotential relPrimA relPrimB (1 / 2) (c * x) := fun x ↦ by
    simp only [lyapunovPotential_apply, rescaledRelPrimA_apply, rescaledRelPrimB_apply,
      relPrimA_apply, relPrimB_apply, c]
    field_simp [hpi.ne']; ring
  have hE_scale : heteroclinicEnergy (rescaledRelA 0) (1 / (24 * Real.pi)) (1 / (16 * Real.pi)) =
      (1 / c) * heteroclinicEnergy (relA 0) (1 / 3) (1 / 2) := by
    simp only [heteroclinicEnergy_apply, rescaledRelA_apply, relA_apply, c]
    rw [show ((2 - 24 * Real.pi * 0) / (1 - 8 * Real.pi * 0) + 1) * (1 / (24 * Real.pi)) /
        (1 / (16 * Real.pi)) = 2 by field_simp [hpi.ne']; norm_num,
      show ((2 - 3 * (0 : ℝ)) / (1 - 0) + 1) * (1 / 3) / (1 / 2) = 2 by norm_num]
    field_simp [hpi.ne']; ring
  have hUc_mem : U / c ∈ Iio (1 / c) ∩ Ici (1 / (16 * Real.pi)) := by
    refine ⟨div_lt_div_of_pos_right hU_spec.1.1 hc, ?_⟩
    rw [show 1 / (16 * Real.pi) = (1 / 2 : ℝ) / c by dsimp [c]; ring]
    exact div_le_div_of_nonneg_right hU_spec.1.2 hc.le
  have hUc_eq : lyapunovPotential rescaledRelPrimA rescaledRelPrimB (1 / (16 * Real.pi)) (U / c) =
      heteroclinicEnergy (rescaledRelA 0) (1 / (24 * Real.pi)) (1 / (16 * Real.pi)) := by
    rw [hpot_scale, mul_div_cancel₀ U hc.ne', hU_spec.2, hE_scale]
  have hsurj : heteroclinicEnergy (rescaledRelA 0) (1 / (24 * Real.pi)) (1 / (16 * Real.pi)) ∈
      lyapunovPotential rescaledRelPrimA rescaledRelPrimB (1 / (16 * Real.pi)) ''
        (Iio (1 / (8 * Real.pi)) ∩ Ici (1 / (16 * Real.pi))) :=
    ⟨U / c, hUc_mem, hUc_eq⟩
  obtain ⟨_, _, hAB, hstruct⟩ := rescaledRel_primitives_and_structural
  have hstrict : StrictMonoOn
      (lyapunovPotential rescaledRelPrimA rescaledRelPrimB (1 / (16 * Real.pi)))
      (Iio (1 / (8 * Real.pi)) ∩ Ici (1 / (16 * Real.pi))) :=
    strictMonoOn_lyapunovPotential_Ici (convex_Iio (1 / (8 * Real.pi))) hAB
      (fun x hx ↦ (hstruct x hx).2) fun x hx _ ↦ by
        rw [mem_Iio] at hx
        have h1m : 0 < 1 - 8 * Real.pi * x := sub_pos.mpr (by
          rwa [lt_div_iff₀ hc, mul_comm] at hx)
        positivity
  have hinv_eq : heteroclinicUpperBound rescaledRelPrimA rescaledRelPrimB
      (Iio (1 / (8 * Real.pi))) (rescaledRelA 0) (1 / (24 * Real.pi)) (1 / (16 * Real.pi)) =
      U / c := by
    rw [heteroclinicUpperBound_def]
    exact hstrict.injOn (Function.invFunOn_mem hsurj) hUc_mem
      ((Function.invFunOn_eq hsurj).trans hUc_eq.symm)
  rw [hinv_eq]
  exact mul_div_cancel₀ U hc.ne'

/-- Section 7, Remark 1 (line 179): every heteroclinic trajectory `γ` of the `8 * π`-rescaled
relativistic TOV system in `(-∞, 1 / (8 * π))` satisfies `(γ t).1 ≤ heteroclinicUpperBound ...`
and `8 * π * (γ t).1 < 7 / 10` for all `t : ℝ`. -/
theorem rescaledRel_heteroclinic_x_le {γ : ℝ → ℝ × ℝ}
    (hγ : IsHeteroclinicTrajectory rescaledRelA rescaledRelB
      (Iio (1 / (8 * Real.pi))) (1 / (16 * Real.pi)) γ) (t : ℝ) :
    (γ t).1 ≤ heteroclinicUpperBound rescaledRelPrimA rescaledRelPrimB
        (Iio (1 / (8 * Real.pi))) (rescaledRelA 0) (1 / (24 * Real.pi)) (1 / (16 * Real.pi)) ∧
      8 * Real.pi * (γ t).1 < 7 / 10 := by
  obtain ⟨hode, hmem, hbot, htop⟩ := isHeteroclinicTrajectory_iff.mp hγ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : 0 < 8 * Real.pi := by positivity
  set c : ℝ := 8 * Real.pi
  let γ_rel : ℝ → ℝ × ℝ := fun s ↦ (c * (γ s).1, c * (γ s).2)
  have hmem_rel : ∀ s : ℝ, (γ_rel s).1 < 1 := fun s ↦ by
    change c * (γ s).1 < 1
    exact (lt_div_iff₀' hc).mp (hmem s)
  have hode_rel : IsIntegralCurve γ_rel (fun _ ↦ cloudField relA relB) := fun s ↦ by
    have h1 : HasDerivAt (fun u ↦ c * (γ u).1) (c * ((γ s).2 - (γ s).1)) s := by
      simpa only [ContinuousLinearMap.coe_fst', Function.comp_def, cloudField_fst] using
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hode s)).const_mul c
    have h2 : HasDerivAt (fun u ↦ c * (γ u).2)
        (c * (rescaledRelA (γ s).1 * (γ s).2 - rescaledRelB (γ s).1 * (γ s).2 ^ 2)) s := by
      simpa only [ContinuousLinearMap.coe_snd', Function.comp_def, cloudField_snd] using
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hode s)).const_mul c
    have hprod : HasDerivAt γ_rel
        (c * ((γ s).2 - (γ s).1),
          c * (rescaledRelA (γ s).1 * (γ s).2 - rescaledRelB (γ s).1 * (γ s).2 ^ 2)) s :=
      h1.prodMk h2
    refine hprod.congr_deriv ?_
    have hden1 : 1 - c * (γ s).1 ≠ 0 := (sub_pos.mpr (hmem_rel s)).ne'
    have hden2 : 1 - 8 * Real.pi * (γ s).1 ≠ 0 := by simpa [c] using hden1
    simp only [γ_rel, cloudField_apply, relA_apply, relB_apply,
      rescaledRelA_apply, rescaledRelB_apply]
    ext
    · ring
    · dsimp [c]; field_simp [hpi.ne', hden1, hden2]; ring
  have hbot_rel : Tendsto γ_rel atBot (𝓝 (0, 0)) := by
    have h1 := ((continuous_fst.tendsto (0, 0)).comp hbot).const_mul c
    have h2 := ((continuous_snd.tendsto (0, 0)).comp hbot).const_mul c
    simpa [γ_rel, mul_zero] using h1.prodMk_nhds h2
  have htop_rel : Tendsto γ_rel atTop (𝓝 (1 / 2, 1 / 2)) := by
    have h1 := ((continuous_fst.tendsto (1 / (16 * Real.pi), 1 / (16 * Real.pi))).comp
      htop).const_mul c
    have h2 := ((continuous_snd.tendsto (1 / (16 * Real.pi), 1 / (16 * Real.pi))).comp
      htop).const_mul c
    have heq : c * (1 / (16 * Real.pi)) = 1 / 2 := by
      dsimp [c]; field_simp [hpi.ne']; ring
    rw [heq] at h1 h2
    exact h1.prodMk_nhds h2
  have hγ_rel : IsHeteroclinicTrajectory relA relB (Iio 1) (1 / 2) γ_rel :=
    isHeteroclinicTrajectory_iff.mpr ⟨hode_rel, hmem_rel, hbot_rel, htop_rel⟩
  obtain ⟨hle, hlt⟩ := rel_heteroclinic_x_le hγ_rel t
  dsimp only [γ_rel, c] at hle hlt
  rw [← rescaledRel_heteroclinicUpperBound_eq] at hle
  exact ⟨(mul_le_mul_iff_right₀ hc).mp hle, hlt⟩

/-! ## 5. Section 7, Remark 2: Extended Antitone Nullcline Curves -/

/-- Section 7, Remark 2 (lines 241--247): smooth extended antitone nullcline parameterization on
`[0, 1]` onto `[1 / 3, 2 / 3]` for the stiff relativistic TOV model (`Corollary 1`). -/
theorem rel_extended_nullcline_curve :
    (∀ y ∈ Icc 0 ((relA 0 + 1) * (1 / 3)),
        ∃! x, x ∈ Icc (1 / 3) (2 / 3) ∧ relA x = y * relB x) ∧
      ∃ x_curve : ℝ → ℝ,
        (∀ y ∈ Icc 0 ((relA 0 + 1) * (1 / 3)),
          x_curve y ∈ Icc (1 / 3) (2 / 3) ∧ relA (x_curve y) = y * relB (x_curve y)) ∧
        x_curve 0 = 2 / 3 ∧ x_curve (1 / 2) = 1 / 2 ∧
        x_curve ((relA 0 + 1) * (1 / 3)) = 1 / 3 ∧
        AntitoneOn x_curve (Icc 0 ((relA 0 + 1) * (1 / 3))) ∧
        ContinuousOn x_curve (Icc 0 ((relA 0 + 1) * (1 / 3))) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) x_curve (Icc 0 ((relA 0 + 1) * (1 / 3))) ∧
        x_curve '' Icc 0 ((relA 0 + 1) * (1 / 3)) = Icc (1 / 3) (2 / 3) := by
  obtain ⟨ha_cd, hb_cd, _⟩ := kappa_contDiff_and_deriv (n := (⊤ : ℕ∞)) one_pos
  rw [← relA_eq_kappaA_one] at ha_cd
  rw [← relB_eq_kappaB_one] at hb_cd
  refine existsUnique_extended_nullcline_curve (WithTop.coe_le_coe.mpr le_top)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [relA_apply]) isOpen_Iio
    (fun x hx ↦ mem_Iio.mpr (by linarith [(mem_Icc.mp hx).2])) ha_cd hb_cd
    (fun x hx ↦ by
      rw [relB_apply]; exact div_nonneg zero_le_one (by linarith [(mem_Icc.mp hx).2]))
    (by norm_num [relA_apply]) (by norm_num [relA_apply, relB_apply])
    (by norm_num [relA_apply, relB_apply]) fun x hx y hy ↦ ?_
  obtain ⟨hda, hdb, _, _⟩ := hasDerivAt_relA_and_relB (x := x) (by linarith [(mem_Icc.mp hx).2])
  rw [hda.deriv, hdb.deriv, neg_div]
  have hpos : 0 < 1 / (1 - x) ^ 2 := by
    have : 0 < 1 - x := by linarith [(mem_Icc.mp hx).2]
    positivity
  nlinarith [(mem_Icc.mp hy).1]

/-- Section 7, Remark 2 (lines 241--247): smooth degenerate extended nullcline parameterization on
`[0, 6]` onto `{2}` for the non-relativistic Smoluchowski--Poisson model (`Corollary 2`). -/
theorem nonrel_degenerate_nullcline_curve :
    (∀ y ∈ Icc 0 ((nonrelA 0 + 1) * 2), ∃! x, x ∈ Icc 2 2 ∧ nonrelA x = y * nonrelB x) ∧
      ∃ x_curve : ℝ → ℝ,
        (∀ y ∈ Icc 0 ((nonrelA 0 + 1) * 2),
          x_curve y ∈ Icc 2 2 ∧ nonrelA (x_curve y) = y * nonrelB (x_curve y)) ∧
        x_curve 0 = 2 ∧ x_curve 2 = 2 ∧ x_curve ((nonrelA 0 + 1) * 2) = 2 ∧
        AntitoneOn x_curve (Icc 0 ((nonrelA 0 + 1) * 2)) ∧
        ContinuousOn x_curve (Icc 0 ((nonrelA 0 + 1) * 2)) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) x_curve (Icc 0 ((nonrelA 0 + 1) * 2)) ∧
        x_curve '' Icc 0 ((nonrelA 0 + 1) * 2) = Icc 2 2 := by
  have ha_cd : ContDiffOn ℝ (⊤ : ℕ∞) nonrelA univ := by
    rw [nonrelA_def]; exact (contDiff_const.sub contDiff_id).contDiffOn
  have hb_cd : ContDiffOn ℝ (⊤ : ℕ∞) nonrelB univ := by
    rw [nonrelB_def]; exact contDiff_const.contDiffOn
  refine existsUnique_extended_nullcline_curve (WithTop.coe_le_coe.mpr le_top)
    (by norm_num) le_rfl le_rfl (by norm_num [nonrelA_apply]) isOpen_univ (subset_univ _)
    ha_cd hb_cd (fun _ _ ↦ by simp [nonrelB_apply]) (by norm_num [nonrelA_apply])
    (by norm_num [nonrelA_apply, nonrelB_apply])
    (by norm_num [nonrelA_apply, nonrelB_apply]) fun x _ y _ ↦ ?_
  have hda : HasDerivAt nonrelA (-1) x := by
    rw [nonrelA_def]
    exact ((hasDerivAt_const x (2 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have hdb : HasDerivAt nonrelB 0 x := by rw [nonrelB_def]; exact hasDerivAt_const x 0
  rw [hda.deriv, hdb.deriv]; norm_num

/-- Section 7, Remark 2 (lines 241--247): smooth extended antitone nullcline parameterization on
`[0, 3 * kappaW κ]` onto `[kappaW κ, 4 * κ / (1 + 5 * κ)]` for the linear-EOS TOV model
(`Corollary 3`, `0 < κ`). -/
theorem kappa_extended_nullcline_curve {κ : ℝ} (hκ : 0 < κ) :
    let x₀ : ℝ := 4 * κ / (1 + 5 * κ)
    (∀ y ∈ Icc 0 ((kappaA κ 0 + 1) * kappaW κ),
        ∃! x, x ∈ Icc (kappaW κ) x₀ ∧ kappaA κ x = y * kappaB κ x) ∧
      ∃ x_curve : ℝ → ℝ,
        (∀ y ∈ Icc 0 ((kappaA κ 0 + 1) * kappaW κ),
          x_curve y ∈ Icc (kappaW κ) x₀ ∧ kappaA κ (x_curve y) = y * kappaB κ (x_curve y)) ∧
        x_curve 0 = x₀ ∧ x_curve (kappaZ κ) = kappaZ κ ∧
        x_curve ((kappaA κ 0 + 1) * kappaW κ) = kappaW κ ∧
        AntitoneOn x_curve (Icc 0 ((kappaA κ 0 + 1) * kappaW κ)) ∧
        ContinuousOn x_curve (Icc 0 ((kappaA κ 0 + 1) * kappaW κ)) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) x_curve (Icc 0 ((kappaA κ 0 + 1) * kappaW κ)) ∧
        x_curve '' Icc 0 ((kappaA κ 0 + 1) * kappaW κ) = Icc (kappaW κ) x₀ := by
  intro x₀
  obtain ⟨_, _, hw_pos, hwz, hzw, _, _⟩ := kappa_basic_ineqs hκ
  obtain ⟨ha_cd, hb_cd, hderiv_ab⟩ := kappa_contDiff_and_deriv (n := (⊤ : ℕ∞)) hκ
  have ha0_eq : kappaA κ 0 = 2 := by rw [kappaA_apply]; field_simp [hκ.ne']; ring
  have hx₀_lt : x₀ < 1 := by
    dsimp only [x₀]; rw [div_lt_one (by positivity)]; linarith
  have hzx₀ : kappaZ κ ≤ x₀ := by
    dsimp only [x₀]; simp only [kappaZ_apply]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hκ]
  have hx₀_eq : kappaA κ x₀ = 0 := by
    have h1mx₀ : 1 - x₀ ≠ 0 := (sub_pos.mpr hx₀_lt).ne'
    have hden : 1 + 5 * κ ≠ 0 := by positivity
    simp only [kappaA_apply, x₀]; field_simp [hκ.ne', hden, h1mx₀]; ring
  have hz_eq : kappaZ κ * kappaB κ (kappaZ κ) = kappaA κ (kappaZ κ) := by
    have hrel := (kappa_primitives_and_structural hκ).2.2.2 (kappaZ κ) (kappaZ_mem_Ioo hκ).2
    linarith
  have hw_eq : (kappaA κ 0 + 1) * kappaW κ * kappaB κ (kappaW κ) = kappaA κ (kappaW κ) := by
    have hw_lt : kappaW κ < 1 := hwz.trans (hzx₀.trans_lt hx₀_lt)
    have h1mw : 1 - kappaW κ ≠ 0 := (sub_pos.mpr hw_lt).ne'
    have hden1 : 3 * κ ^ 2 + 8 * κ + 1 ≠ 0 := by positivity
    rw [ha0_eq]; simp only [kappaA_apply, kappaB_apply, kappaW_apply]
    field_simp [hκ.ne', hden1, h1mw]; ring
  refine existsUnique_extended_nullcline_curve (WithTop.coe_le_coe.mpr le_top) hw_pos hwz.le hzx₀
    (by rw [ha0_eq]; linarith [hzw]) isOpen_Iio
    (fun x hx ↦ hx.2.trans_lt hx₀_lt) ha_cd hb_cd
    (fun x hx ↦ by
      have : 0 < 1 - x := sub_pos.mpr (hx.2.trans_lt hx₀_lt)
      rw [kappaB_apply]; positivity)
    hx₀_eq hz_eq hw_eq fun x hx y hy ↦ ?_
  have hx_lt : x < 1 := hx.2.trans_lt hx₀_lt
  have h1mx : 0 < 1 - x := sub_pos.mpr hx_lt
  obtain ⟨hda, hdb⟩ := hderiv_ab x hx_lt
  rw [hda.deriv, hdb.deriv]
  have hneg_a : -((1 + κ) / (2 * κ * (1 - x) ^ 2)) < 0 := neg_neg_of_pos (by positivity)
  have hpos_b : 0 ≤ (1 + κ) / 2 / (1 - x) ^ 2 * y := mul_nonneg (by positivity) hy.1
  linarith

/-! ## 6. Section 10: Mass-Radius Ratio Limits in Astrophysical Models -/

/-- Section 10 (lines 293--296): ordering of the relativistic mass-radius ratio bounds
`16 / 25 < 7 / 10 < 3 / 4 < 8 / 9 < 12 * √2 - 16 < 1`. -/
theorem section10_mass_radius_comparisons :
    (16 / 25 : ℝ) < 3 / 4 ∧ (7 / 10 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 8 / 9 ∧
      (8 / 9 : ℝ) < 12 * Real.sqrt 2 - 16 ∧ 12 * Real.sqrt 2 - 16 < 1 := by
  have hlo : (38 / 27 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num : (38 / 27 : ℝ) ^ 2 < 2)
  have hhi : Real.sqrt 2 < 17 / 12 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (17 / 12 : ℝ) ^ 2)
  exact ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩

/-- Section 10 (line 295): for any radial TOV profile `(m, ϱ, p)` obeying the stiff equation
of state `p = c ^ 2 * ϱ` whose logarithmic-radius variables form a heteroclinic trajectory of
`relA, relB` in `(-∞, 1)`, the mass-radius ratio satisfies `2 * G * m r / (r * c ^ 2) < 7 / 10`
(improving `3 / 4`) for all `r > 0`. -/
theorem tov_mass_radius_bound_stiff {G c : ℝ} {m ϱ p : ℝ → ℝ}
    (hc : c ≠ 0)
    (hϱ_cont : ContinuousOn ϱ (Ici 0))
    (hϱ_diff : ∀ r > 0, DifferentiableAt ℝ ϱ r)
    (hm_eq : ∀ r ≥ 0, m r = 4 * Real.pi * ∫ s in (0 : ℝ)..r, s ^ 2 * ϱ s)
    (hp_eos : ∀ r : ℝ, p r = c ^ 2 * ϱ r)
    (htov : ∀ r > 0, deriv p r =
      -(G * (ϱ r * c ^ 2 + p r) * (m r * c ^ 2 + 4 * Real.pi * r ^ 3 * p r)) /
        (r * c ^ 2 * (r * c ^ 2 - 2 * G * m r)))
    (hsub : ∀ r > 0, 2 * G * m r < r * c ^ 2)
    (hbot : Tendsto (fun t ↦ (2 * G * m (Real.exp t) / (Real.exp t * c ^ 2),
      8 * G * Real.pi * (Real.exp t) ^ 2 * ϱ (Real.exp t) / c ^ 2)) atBot (𝓝 (0, 0)))
    (htop : Tendsto (fun t ↦ (2 * G * m (Real.exp t) / (Real.exp t * c ^ 2),
      8 * G * Real.pi * (Real.exp t) ^ 2 * ϱ (Real.exp t) / c ^ 2)) atTop (𝓝 (1 / 2, 1 / 2))) :
    ∀ r > 0, 2 * G * m r / (r * c ^ 2) < 7 / 10 ∧ 2 * G * m r / (r * c ^ 2) < 3 / 4 := by
  let γ : ℝ → ℝ × ℝ := fun s ↦ (2 * G * m (Real.exp s) / (Real.exp s * c ^ 2),
    8 * G * Real.pi * (Real.exp s) ^ 2 * ϱ (Real.exp s) / c ^ 2)
  have hode : IsIntegralCurve γ (fun _ ↦ cloudField relA relB) := by
    intro t
    have hr : 0 < Real.exp t := Real.exp_pos t
    have hϱ_t : HasDerivAt ϱ (deriv ϱ (Real.exp t)) (Real.exp t) := (hϱ_diff _ hr).hasDerivAt
    have hp_t : HasDerivAt p (deriv p (Real.exp t)) (Real.exp t) := by
      have hp_eq : p = fun u ↦ c ^ 2 * ϱ u := funext hp_eos
      rw [hp_eq]
      have hd := hϱ_t.const_mul (c ^ 2)
      exact hd.deriv ▸ hd
    have hraw := tov_change_of_variables_of_integral hc one_ne_zero
      (sub_ne_zero.mpr (hsub (Real.exp t) hr).ne') hϱ_cont hm_eq hϱ_t
      (fun u ↦ by simpa using hp_eos u) hp_t (htov (Real.exp t) hr)
    rwa [← relA_eq_kappaA_one, ← relB_eq_kappaB_one] at hraw
  have hmem : ∀ s : ℝ, (γ s).1 ∈ Iio (1 : ℝ) := fun s ↦ by
    have hr : 0 < Real.exp s := Real.exp_pos s
    have hden : 0 < Real.exp s * c ^ 2 := mul_pos hr (sq_pos_of_ne_zero hc)
    exact (div_lt_one hden).mpr (hsub (Real.exp s) hr)
  have hγ : IsHeteroclinicTrajectory relA relB (Iio 1) (1 / 2) γ :=
    isHeteroclinicTrajectory_iff.mpr ⟨hode, hmem, hbot, htop⟩
  intro r hr
  have hlt := (rel_heteroclinic_x_le hγ (Real.log r)).2
  dsimp only [γ] at hlt
  rw [Real.exp_log hr] at hlt
  exact ⟨hlt, hlt.trans section10_mass_radius_comparisons.2.1⟩

/-- Section 10 (line 296): for any radial TOV profile `(m, ϱ, p)` obeying the radiation equation
of state `p = c ^ 2 * ϱ / 3` (`κ = 1 / 3`) whose logarithmic-radius variables form a heteroclinic
trajectory of `kappaA (1 / 3), kappaB (1 / 3)` in `(-∞, 1)`, the mass-radius ratio satisfies
`2 * G * m r / (r * c ^ 2) < 16 / 25` (`0.64`) for all `r > 0`. -/
theorem tov_mass_radius_bound_radiation {G c : ℝ} {m ϱ p : ℝ → ℝ}
    (hc : c ≠ 0)
    (hϱ_cont : ContinuousOn ϱ (Ici 0))
    (hϱ_diff : ∀ r > 0, DifferentiableAt ℝ ϱ r)
    (hm_eq : ∀ r ≥ 0, m r = 4 * Real.pi * ∫ s in (0 : ℝ)..r, s ^ 2 * ϱ s)
    (hp_eos : ∀ r : ℝ, p r = (1 / 3) * c ^ 2 * ϱ r)
    (htov : ∀ r > 0, deriv p r =
      -(G * (ϱ r * c ^ 2 + p r) * (m r * c ^ 2 + 4 * Real.pi * r ^ 3 * p r)) /
        (r * c ^ 2 * (r * c ^ 2 - 2 * G * m r)))
    (hsub : ∀ r > 0, 2 * G * m r < r * c ^ 2)
    (hbot : Tendsto (fun t ↦ (2 * G * m (Real.exp t) / (Real.exp t * c ^ 2),
      8 * G * Real.pi * (Real.exp t) ^ 2 * ϱ (Real.exp t) / c ^ 2)) atBot (𝓝 (0, 0)))
    (htop : Tendsto (fun t ↦ (2 * G * m (Real.exp t) / (Real.exp t * c ^ 2),
      8 * G * Real.pi * (Real.exp t) ^ 2 * ϱ (Real.exp t) / c ^ 2))
        atTop (𝓝 (kappaZ (1 / 3), kappaZ (1 / 3)))) :
    ∀ r > 0, 2 * G * m r / (r * c ^ 2) < 16 / 25 ∧ 2 * G * m r / (r * c ^ 2) < 3 / 4 := by
  let γ : ℝ → ℝ × ℝ := fun s ↦ (2 * G * m (Real.exp s) / (Real.exp s * c ^ 2),
    8 * G * Real.pi * (Real.exp s) ^ 2 * ϱ (Real.exp s) / c ^ 2)
  have hκ : (0 : ℝ) < 1 / 3 := by norm_num
  have hode : IsIntegralCurve γ (fun _ ↦ cloudField (kappaA (1 / 3)) (kappaB (1 / 3))) := by
    intro t
    have hr : 0 < Real.exp t := Real.exp_pos t
    have hϱ_t : HasDerivAt ϱ (deriv ϱ (Real.exp t)) (Real.exp t) := (hϱ_diff _ hr).hasDerivAt
    have hp_t : HasDerivAt p (deriv p (Real.exp t)) (Real.exp t) := by
      have hp_eq : p = fun u ↦ (1 / 3) * c ^ 2 * ϱ u := funext hp_eos
      rw [hp_eq]
      have hd := hϱ_t.const_mul ((1 / 3) * c ^ 2)
      exact hd.deriv ▸ hd
    exact tov_change_of_variables_of_integral hc hκ.ne'
      (sub_ne_zero.mpr (hsub (Real.exp t) hr).ne') hϱ_cont hm_eq hϱ_t
      hp_eos hp_t (htov (Real.exp t) hr)
  have hmem : ∀ s : ℝ, (γ s).1 ∈ Iio (1 : ℝ) := fun s ↦ by
    have hr : 0 < Real.exp s := Real.exp_pos s
    have hden : 0 < Real.exp s * c ^ 2 := mul_pos hr (sq_pos_of_ne_zero hc)
    exact (div_lt_one hden).mpr (hsub (Real.exp s) hr)
  have hγ : IsHeteroclinicTrajectory (kappaA (1 / 3)) (kappaB (1 / 3)) (Iio 1)
      (kappaZ (1 / 3)) γ :=
    isHeteroclinicTrajectory_iff.mpr ⟨hode, hmem, hbot, htop⟩
  intro r hr
  have hle := (kappa_heteroclinic_x_le hκ hγ (Real.log r)).1
  have hlt := hle.trans_lt kappa_one_third_lt
  dsimp only [γ] at hlt
  rw [Real.exp_log hr] at hlt
  exact ⟨hlt, hlt.trans section10_mass_radius_comparisons.1⟩

end Papers.arxiv_2412_20791
