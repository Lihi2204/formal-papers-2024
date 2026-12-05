module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saee A. Joshi, Vinayak M. Sholapurkar,
   "Completely hyperexpansive operators with finite rank defect operator and de Branges-Rovnyak
   spaces", arXiv:2405.14694v1, https://arxiv.org/abs/2405.14694v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14694.DeBrangesRovnyakShift

/-!
# Completely Hyperexpansive Shifts on de Branges–Rovnyak Spaces

Formalizes rational multipliers $(c + \gamma z) / (1 - \beta z)$ in $H^\infty(\mathbb{T})$, their
explicit outer Pythagorean mates, Theorem 1.1 (`\label{t1.1}`), and Proposition 3.1 (`\label{T1}`),
characterizing when $T = S|_{\mathcal{H}(b)}$ is $2$-hyperexpansive (concave), a $2$-isometry, or
completely hyperexpansive, following Sections 1 and 3 of Joshi and Sholapurkar
(`arXiv:2405.14694`).

## Main declarations

* `Papers.«arxiv-2405.14694».rationalDiskFun`,
  `Papers.«arxiv-2405.14694».rationalMultiplier`: rational multipliers
  $z \mapsto (c + \gamma z) / (1 - \beta z)$ in `TauCeti.hardyMultiplierAlgebra` for
  $\|\beta\| < 1$.
* `Papers.«arxiv-2405.14694».isOuterHardy_rationalMultiplier`: outerness of
  $(\rho - \sigma z) / (1 - \beta z)$ when $\rho > 0$ and $\|\sigma\| \le \rho$.
* `Papers.«arxiv-2405.14694».exists_rational_pythagoreanMate_params`: explicit Pythagorean mate
  parameters $(\rho, \sigma)$ for a non-extreme contractive rational symbol.
* `Papers.«arxiv-2405.14694».isKHyperexpansive_two_deBrangesRovnyakShift_iff`,
  `Papers.«arxiv-2405.14694».isTwoIsometry_deBrangesRovnyakShift_iff`: Theorem 1.1 (`\label{t1.1}`),
  characterizing concavity ($2$-hyperexpansivity) and the $2$-isometry property of
  $S|_{\mathcal{H}(b)}$.
* `Papers.«arxiv-2405.14694».re_inner_hyperexpansiveForm_deBrangesRovnyakShift_eq_geometric`,
  `Papers.«arxiv-2405.14694».isCompletelyHyperexpansive_deBrangesRovnyakShift_iff`: Proposition 3.1
  (`\label{T1}`), proving the geometric-ratio identity for higher hyperexpansivity forms and
  characterizing complete hyperexpansivity of $S|_{\mathcal{H}(b)}$.

## Source correspondence

* `CH_operators_and_deBR_spaces.tex` (Section 1, Theorem 1.1,
  `\label{t1.1}`, lines 186–188):
  - Concavity ($2$-hyperexpansivity) characterization:
    `isKHyperexpansive_two_deBrangesRovnyakShift_iff`.
  - $2$-isometry characterization: `isTwoIsometry_deBrangesRovnyakShift_iff`.
* `CH_operators_and_deBR_spaces.tex` (Section 3, Proposition 3.1,
  `\label{T1}`, lines 379–411):
  - Pythagorean mate parameterization for rational symbols:
    `exists_rational_pythagoreanMate_params`.
  - Geometric-ratio identity and complete hyperexpansivity characterization:
    `re_inner_hyperexpansiveForm_deBrangesRovnyakShift_eq_geometric`,
    `isCompletelyHyperexpansive_deBrangesRovnyakShift_iff`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Submodule Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2405_14694

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

section RationalMultipliers

/-- The rational function `z ↦ (c + γ * z) / (1 - β * z)` on `ℂ`. -/
@[expose] def rationalDiskFun (c γ β z : ℂ) : ℂ :=
  (c + γ * z) / (1 - β * z)

/-- Definitional unfolding of `rationalDiskFun`. -/
theorem rationalDiskFun_def (c γ β z : ℂ) :
    rationalDiskFun c γ β z = (c + γ * z) / (1 - β * z) := rfl

private lemma one_sub_mul_ne_zero_of_norm_lt_one {β z : ℂ} (hβ : ‖β‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - β * z ≠ 0 := by
  intro h0
  have h1 : ‖β * z‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
  rw [norm_mul] at h1
  nlinarith [norm_nonneg β, norm_nonneg z]

private lemma norm_one_sub_mul_ge {β z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - ‖β‖ ≤ ‖1 - β * z‖ := by
  have htri := norm_sub_norm_le (1 : ℂ) (β * z)
  rw [norm_one, norm_mul] at htri
  nlinarith [norm_nonneg β, norm_nonneg z]

private lemma differentiableOn_rationalDiskFun (c γ β : ℂ) :
    DifferentiableOn ℂ (rationalDiskFun c γ β) {z : ℂ | 1 - β * z ≠ 0} :=
  ((differentiableOn_const c).add ((differentiableOn_const γ).mul differentiableOn_id)).div
    ((differentiableOn_const 1).sub ((differentiableOn_const β).mul differentiableOn_id))
    fun _ hz ↦ hz

private lemma continuousOn_rationalDiskFun_closedBall (c γ β : ℂ) (hβ : ‖β‖ < 1) :
    ContinuousOn (rationalDiskFun c γ β) (Metric.closedBall (0 : ℂ) 1) :=
  (differentiableOn_rationalDiskFun c γ β).continuousOn.mono fun _ hz ↦
    one_sub_mul_ne_zero_of_norm_lt_one hβ (mem_closedBall_zero_iff.mp hz)

private lemma memLp_rationalDiskFun (c γ β : ℂ) (hβ : ‖β‖ < 1) :
    MemLp (fun t : UnitAddCircle ↦ rationalDiskFun c γ β (toC t)) ∞ μT := by
  have hcont : Continuous fun t : UnitAddCircle ↦ rationalDiskFun c γ β (toC t) :=
    (continuousOn_rationalDiskFun_closedBall c γ β hβ).comp_continuous
      (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun t ↦
        mem_closedBall_zero_iff.mpr (by simp [toC])
  exact memLp_top_of_bound hcont.aestronglyMeasurable ((‖c‖ + ‖γ‖) / (1 - ‖β‖))
    (Eventually.of_forall fun t ↦ by
      rw [rationalDiskFun_def, norm_div]
      have hnum : ‖c + γ * toC t‖ ≤ ‖c‖ + ‖γ‖ := by
        calc ‖c + γ * toC t‖ ≤ ‖c‖ + ‖γ * toC t‖ := norm_add_le _ _
          _ = ‖c‖ + ‖γ‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
      have hden : 1 - ‖β‖ ≤ ‖1 - β * toC t‖ :=
        norm_one_sub_mul_ge (by simp [toC])
      exact div_le_div₀ (by positivity) hnum (sub_pos.mpr hβ) hden)

private lemma rationalMultiplier_aux_spec (c γ β : ℂ) (hβ : ‖β‖ < 1) :
    let a₀ : LinfT := (memLp_rationalDiskFun c γ β hβ).toLp
      (fun t : UnitAddCircle ↦ rationalDiskFun c γ β (toC t))
    a₀ ∈ HInfty ∧ ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (TauCeti.toeplitz a₀ (TauCeti.hardyBasis 0)).diskFunction w = rationalDiskFun c γ β w := by
  intro a₀
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr0 (n : ℕ) : 0 < r n := by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [r]; linarith
  have hr1 (n : ℕ) : r n < 1 := sub_lt_self 1 (by positivity)
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  refine TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (M := (‖c‖ + ‖γ‖) / (1 - ‖β‖))
    ((differentiableOn_rationalDiskFun c γ β).mono fun w hw ↦
      one_sub_mul_ne_zero_of_norm_lt_one hβ (mem_ball_zero_iff.mp hw).le)
    (fun w hw ↦ by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      rw [rationalDiskFun_def, norm_div]
      have hnum : ‖c + γ * w‖ ≤ ‖c‖ + ‖γ‖ := by
        calc ‖c + γ * w‖ ≤ ‖c‖ + ‖γ * w‖ := norm_add_le _ _
          _ = ‖c‖ + ‖γ‖ * ‖w‖ := by rw [norm_mul]
          _ ≤ ‖c‖ + ‖γ‖ := by nlinarith [norm_nonneg γ]
      exact div_le_div₀ (by positivity) hnum (sub_pos.mpr hβ) (norm_one_sub_mul_ge hw1.le))
    hr0 hr1 hr_lim ?_
  filter_upwards [(memLp_rationalDiskFun c γ β hβ).coeFn_toLp] with t ht
  rw [ht]
  have hcont : ContinuousAt (rationalDiskFun c γ β) (toC t) :=
    (differentiableOn_rationalDiskFun c γ β).continuousOn.continuousAt
      ((isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))).mem_nhds
        (one_sub_mul_ne_zero_of_norm_lt_one hβ (by simp [toC])))
  exact hcont.tendsto.comp
    (by simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hr_lim).mul_const (toC t))

/-- The rational analytic multiplier `z ↦ (c + γ * z) / (1 - β * z)` in
`TauCeti.hardyMultiplierAlgebra` for `‖β‖ < 1`. -/
def rationalMultiplier (c γ β : ℂ) (hβ : ‖β‖ < 1) :
    TauCeti.hardyMultiplierAlgebra :=
  ⟨(memLp_rationalDiskFun c γ β hβ).toLp
    (fun t : UnitAddCircle ↦ rationalDiskFun c γ β (toC t)),
    (rationalMultiplier_aux_spec c γ β hβ).1⟩

/-- The disk function of `rationalMultiplier c γ β hβ` on `Metric.ball (0 : ℂ) 1` is
`z ↦ (c + γ * z) / (1 - β * z)`. -/
@[simp]
theorem symbolDiskFun_rationalMultiplier (c γ β : ℂ) (hβ : ‖β‖ < 1)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    symbolDiskFun (rationalMultiplier c γ β hβ) w = rationalDiskFun c γ β w := by
  rw [symbolDiskFun_def]
  exact (rationalMultiplier_aux_spec c γ β hβ).2 w hw

/-- Almost-everywhere boundary value of `rationalMultiplier c γ β hβ` on `UnitAddCircle`. -/
theorem ae_rationalMultiplier (c γ β : ℂ) (hβ : ‖β‖ < 1) :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle (T := 1),
      (rationalMultiplier c γ β hβ : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t =
        rationalDiskFun c γ β (AddCircle.toCircle t : ℂ) :=
  (memLp_rationalDiskFun c γ β hβ).coeFn_toLp

/-- If `‖rationalDiskFun c γ β z‖ ≤ M` on the unit circle (`M ≥ 0`), then
`‖rationalMultiplier c γ β hβ‖_∞ ≤ M`. -/
theorem norm_rationalMultiplier_le_of_sphere (c γ β : ℂ) (hβ : ‖β‖ < 1)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖rationalDiskFun c γ β z‖ ≤ M) :
    ‖(rationalMultiplier c γ β hβ :
      MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ M := by
  have hle := Lp.norm_le_of_ae_bound hM0
    ((ae_rationalMultiplier c γ β hβ).mono fun t ht ↦ by
      rw [ht]
      exact hM (toC t) (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)))
  rw [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul] at hle
  exact hle

private lemma tendsto_pow_mul_exp_neg_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t ^ (2 : ℕ) * Real.exp (-c * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ u ^ (2 : ℕ) * Real.exp (-u)) atTop (𝓝 0) := by
    simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h2 : Tendsto (fun t : ℝ ↦ (c * t) ^ (2 : ℕ) * Real.exp (-(c * t))) atTop (𝓝 0) :=
    h1.comp (tendsto_id.const_mul_atTop hc)
  have heq : (fun t : ℝ ↦ t ^ (2 : ℕ) * Real.exp (-c * t)) =
      fun t : ℝ ↦ (c ^ (2 : ℕ))⁻¹ * ((c * t) ^ (2 : ℕ) * Real.exp (-(c * t))) := by
    ext t
    calc t ^ (2 : ℕ) * Real.exp (-c * t)
        = ((c ^ (2 : ℕ))⁻¹ * c ^ (2 : ℕ)) * t ^ (2 : ℕ) * Real.exp (-(c * t)) := by
          rw [inv_mul_cancel₀ (pow_ne_zero 2 hc.ne'), one_mul, neg_mul]
      _ = (c ^ (2 : ℕ))⁻¹ * ((c * t) ^ (2 : ℕ) * Real.exp (-(c * t))) := by
          rw [mul_pow]; ring
  rw [heq]
  simpa using h2.const_mul (c ^ (2 : ℕ))⁻¹

/-- A rational multiplier `z ↦ (ρ - σ * z) / (1 - β * z)` with `0 < ρ`, `‖σ‖ ≤ ρ`, and
`‖β‖ < 1` is outer (`TauCeti.IsOuterHardy`). -/
theorem isOuterHardy_rationalMultiplier {ρ : ℝ} (hρ : 0 < ρ) {σ β : ℂ}
    (hσ : ‖σ‖ ≤ ρ) (hβ : ‖β‖ < 1) :
    TauCeti.IsOuterHardy
      (TauCeti.toeplitz ((rationalMultiplier (ρ : ℂ) (-σ) β hβ :
        TauCeti.hardyMultiplierAlgebra) : _) (TauCeti.hardyBasis 0)) := by
  let a := rationalMultiplier (ρ : ℂ) (-σ) β hβ
  let f : H2 := TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)
  have hf_eq {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      f.diskFunction w = rationalDiskFun (ρ : ℂ) (-σ) β w :=
    symbolDiskFun_rationalMultiplier (ρ : ℂ) (-σ) β hβ hw
  have hf_ne : f ≠ 0 := by
    intro h0
    have hval := congrArg (fun g : H2 ↦ g.diskFunction 0) h0
    rw [hf_eq (Metric.mem_ball_self zero_lt_one), rationalDiskFun_def,
      TauCeti.HardySpace.diskFunction_zero] at hval
    simp [hρ.ne'] at hval
  have hf_nz : ∀ w ∈ Metric.ball (0 : ℂ) 1, f.diskFunction w ≠ 0 := by
    intro w hw h0
    rw [hf_eq hw, rationalDiskFun_def, div_eq_zero_iff] at h0
    rcases h0 with hnum | hden
    · have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hsw : ‖-σ * w‖ < ρ := by
        rw [norm_mul, norm_neg]
        nlinarith [norm_nonneg σ, norm_nonneg w]
      have h1 : ‖(ρ : ℂ)‖ = ‖-σ * w‖ := by
        rw [eq_neg_of_add_eq_zero_left hnum, norm_neg]
      rw [Complex.norm_of_nonneg hρ.le] at h1
      linarith
    · exact one_sub_mul_ne_zero_of_norm_lt_one hβ (mem_ball_zero_iff.mp hw).le hden
  let Ω : Set ℂ := {z : ℂ | 1 - β * z ≠ 0}
  have hΩ_open : IsOpen Ω :=
    isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
  have hΩ_sub : Metric.closedBall (0 : ℂ) 1 \ {1} ⊆ Ω := fun z hz ↦
    one_sub_mul_ne_zero_of_norm_lt_one hβ (mem_closedBall_zero_iff.mp hz.1)
  obtain ⟨c, g, hc0, hg_outer, hfac⟩ :=
    TauCeti.exists_atomicSingularInner_mul_outer_of_analytic_punctured_closedBall_of_ne_zero
      hf_ne hf_nz hΩ_open hΩ_sub (differentiableOn_rationalDiskFun (ρ : ℂ) (-σ) β)
      fun w hw ↦ hf_eq hw
  have hc_zero : c = 0 := by
    by_contra hc_ne
    have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_ne)
    have hlow : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ρ / (1 + ‖β‖) ≤
          ‖g‖ * ((1 - r) ^ (-2 : ℤ) * Real.exp (-c * (1 - r)⁻¹)) := by
      intro r ⟨hr0, hr1⟩
      have hrb : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]; exact hr1
      have hfeq := congrArg (fun u : H2 ↦ u.diskFunction (r : ℂ)) hfac
      rw [hf_eq hrb, rationalDiskFun_def,
        TauCeti.diskFunction_toeplitz_atomicSingularInner c hc0 g
          (mem_ball_zero_iff.mp hrb)] at hfeq
      have hnorm_eq := congrArg norm hfeq
      rw [norm_div, norm_mul, Complex.norm_exp] at hnorm_eq
      have hre : (-(c : ℂ) * (1 + (r : ℂ)) / (1 - (r : ℂ))).re = -c * ((1 + r) / (1 - r)) := by
        have hcast : -(c : ℂ) * (1 + (r : ℂ)) / (1 - (r : ℂ)) =
            ((-c * ((1 + r) / (1 - r)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.ofReal_re]
      rw [hre] at hnorm_eq
      have h1mr : 0 < 1 - r := sub_pos.mpr hr1
      have hnum_ge : ρ * (1 - r) ≤ ‖(ρ : ℂ) + -σ * (r : ℂ)‖ := by
        have htri := norm_sub_norm_le (ρ : ℂ) (σ * (r : ℂ))
        rw [Complex.norm_of_nonneg hρ.le, norm_mul, Complex.norm_of_nonneg hr0.le] at htri
        have hrew : (ρ : ℂ) + -σ * (r : ℂ) = (ρ : ℂ) - σ * (r : ℂ) := by ring
        rw [hrew]
        nlinarith [norm_nonneg σ]
      have hden_le : ‖1 - β * (r : ℂ)‖ ≤ 1 + ‖β‖ := by
        calc ‖1 - β * (r : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖β * (r : ℂ)‖ := norm_sub_le _ _
          _ = 1 + ‖β‖ * r := by rw [norm_one, norm_mul, Complex.norm_of_nonneg hr0.le]
          _ ≤ 1 + ‖β‖ := by nlinarith [norm_nonneg β]
      have hden_pos : 0 < ‖1 - β * (r : ℂ)‖ :=
        norm_pos_iff.mpr (one_sub_mul_ne_zero_of_norm_lt_one hβ (mem_ball_zero_iff.mp hrb).le)
      have hLHS : ρ * (1 - r) / (1 + ‖β‖) ≤
          ‖(ρ : ℂ) + -σ * (r : ℂ)‖ / ‖1 - β * (r : ℂ)‖ :=
        div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
      have hg_le : ‖g.diskFunction (r : ℂ)‖ ≤ ‖g‖ / Real.sqrt (1 - r ^ 2) := by
        simpa [Complex.norm_of_nonneg hr0.le] using
          g.norm_diskFunction_le (mem_ball_zero_iff.mp hrb)
      have hsqrt_ge : 1 - r ≤ Real.sqrt (1 - r ^ 2) := by
        have h1pr : 1 - r ≤ 1 + r := by linarith
        have hsq : (1 - r) ^ 2 ≤ 1 - r ^ 2 := by nlinarith
        calc 1 - r = Real.sqrt ((1 - r) ^ 2) := (Real.sqrt_sq h1mr.le).symm
          _ ≤ Real.sqrt (1 - r ^ 2) := Real.sqrt_le_sqrt hsq
      have hg_le2 : ‖g.diskFunction (r : ℂ)‖ ≤ ‖g‖ * (1 - r)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact hg_le.trans (div_le_div_of_nonneg_left (norm_nonneg g) h1mr hsqrt_ge)
      have hexp_le : Real.exp (-c * ((1 + r) / (1 - r))) ≤ Real.exp (-c * (1 - r)⁻¹) := by
        refine Real.exp_le_exp.mpr ?_
        have hge1 : (1 - r)⁻¹ ≤ (1 + r) / (1 - r) := by
          rw [inv_eq_one_div]
          exact div_le_div_of_nonneg_right (by linarith) h1mr.le
        nlinarith
      have hRHS : Real.exp (-c * ((1 + r) / (1 - r))) * ‖g.diskFunction (r : ℂ)‖ ≤
          ‖g‖ * ((1 - r)⁻¹ * Real.exp (-c * (1 - r)⁻¹)) := by
        calc Real.exp (-c * ((1 + r) / (1 - r))) * ‖g.diskFunction (r : ℂ)‖
            ≤ Real.exp (-c * (1 - r)⁻¹) * (‖g‖ * (1 - r)⁻¹) :=
              mul_le_mul hexp_le hg_le2 (norm_nonneg _) (Real.exp_pos _).le
          _ = ‖g‖ * ((1 - r)⁻¹ * Real.exp (-c * (1 - r)⁻¹)) := by ring
      have hcomb : ρ * (1 - r) / (1 + ‖β‖) ≤
          ‖g‖ * ((1 - r)⁻¹ * Real.exp (-c * (1 - r)⁻¹)) := by
        linarith [hLHS, hnorm_eq, hRHS]
      have hdiv := div_le_div_of_nonneg_right hcomb h1mr.le
      have hL_eq : ρ * (1 - r) / (1 + ‖β‖) / (1 - r) = ρ / (1 + ‖β‖) := by
        field_simp [h1mr.ne']
      have hR_eq : ‖g‖ * ((1 - r)⁻¹ * Real.exp (-c * (1 - r)⁻¹)) / (1 - r) =
          ‖g‖ * ((1 - r) ^ (-2 : ℤ) * Real.exp (-c * (1 - r)⁻¹)) := by
        rw [div_eq_mul_inv, show (-2 : ℤ) = -1 + (-1 : ℤ) by norm_num, zpow_add₀ h1mr.ne',
          zpow_neg_one]
        ring
      rwa [hL_eq, hR_eq] at hdiv
    have hlim : Tendsto
        (fun r : ℝ ↦ ‖g‖ * ((1 - r) ^ (-2 : ℤ) * Real.exp (-c * (1 - r)⁻¹)))
        (𝓝[<] 1) (𝓝 0) := by
      have hinv : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp ?_
        have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝 (1 - 1)) :=
          ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).mono_left nhdsWithin_le_nhds
        rw [sub_self] at h1
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
          (eventually_of_mem (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))) fun _ hr ↦ sub_pos.mpr hr.2)
      have hcomp := (tendsto_pow_mul_exp_neg_atTop hc_pos).comp hinv
      have heq : (fun r : ℝ ↦ ‖g‖ * ((1 - r) ^ (-2 : ℤ) * Real.exp (-c * (1 - r)⁻¹))) =
          fun r : ℝ ↦ ‖g‖ * (((1 - r)⁻¹) ^ (2 : ℕ) * Real.exp (-c * (1 - r)⁻¹)) := by
        ext r
        rw [inv_pow, ← zpow_natCast, ← zpow_neg]
        rfl
      rw [heq]
      simpa using hcomp.const_mul ‖g‖
    have hev : ∀ᶠ r : ℝ in 𝓝[<] 1,
        ρ / (1 + ‖β‖) ≤ ‖g‖ * ((1 - r) ^ (-2 : ℤ) * Real.exp (-c * (1 - r)⁻¹)) :=
      eventually_of_mem (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))) fun r hr ↦ hlow r hr
    have hle0 : ρ / (1 + ‖β‖) ≤ 0 := ge_of_tendsto hlim hev
    have hpos : 0 < ρ / (1 + ‖β‖) := by positivity
    linarith
  subst hc_zero
  have hfac0 :
      (TauCeti.toeplitz ((rationalMultiplier (ρ : ℂ) (-σ) β hβ :
        TauCeti.hardyMultiplierAlgebra) : _) (TauCeti.hardyBasis 0)) =
      TauCeti.toeplitz (TauCeti.atomicSingularInner 0) g := hfac
  rw [hfac0, TauCeti.atomicSingularInner_zero,
    show (1 : LinfT) = algebraMap ℂ _ 1 from (map_one _).symm,
    TauCeti.toeplitz_algebraMap, one_smul]
  exact hg_outer

end RationalMultipliers

section RationalPythagoreanMate

/-- Explicit Pythagorean mate parameters `(ρ, σ)` for a non-extreme contractive rational symbol
`b(z) = (c + γ z) / (1 - β z)` with `‖β‖ < 1`: `ρ > 0`, `‖σ‖ ≤ ρ`,
`ρ^2 + ‖σ‖^2 = 1 + ‖β‖^2 - ‖c‖^2 - ‖γ‖^2`, and `(ρ : ℂ) * σ = β + star c * γ`
(repairing the `arg(ρ) = arg(β + \overline{c}\gamma)` typo in Proposition 3.1(iii)). -/
theorem exists_rational_pythagoreanMate_params {b : TauCeti.hardyMultiplierAlgebra}
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) {c γ β : ℂ} (hβ : ‖β‖ < 1)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1, symbolDiskFun b w = rationalDiskFun c γ β w) :
    ∃ (ρ : ℝ) (σ : ℂ),
      0 < ρ ∧
      ‖σ‖ ≤ ρ ∧
      ρ ^ 2 + ‖σ‖ ^ 2 = 1 + ‖β‖ ^ 2 - ‖c‖ ^ 2 - ‖γ‖ ^ 2 ∧
      (ρ : ℂ) * σ = β + star c * γ ∧
      IsPythagoreanMate b (rationalMultiplier (ρ : ℂ) (-σ) β hβ) := by
  let P : ℝ := 1 + ‖β‖ ^ 2 - ‖c‖ ^ 2 - ‖γ‖ ^ 2
  let Q : ℂ := β + star c * γ
  have hcircle_id (z : ℂ) (hz : ‖z‖ = 1) :
      ‖1 - β * z‖ ^ 2 - ‖c + γ * z‖ ^ 2 = P - 2 * (Q * z).re := by
    have hz_mul : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj', hz]; norm_num
    have hz_mul' : starRingEnd ℂ z * z = 1 := (mul_comm _ _).trans hz_mul
    have hexp1 : ((‖1 - β * z‖ ^ 2 : ℝ) : ℂ) =
        ((1 + ‖β‖ ^ 2 : ℝ) : ℂ) - (β * z + star (β * z)) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_add, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_conj_mul_self]
      simp only [Complex.star_def, map_sub, map_one, map_mul]
      linear_combination (starRingEnd ℂ β * β) * hz_mul'
    have hexp2 : ((‖c + γ * z‖ ^ 2 : ℝ) : ℂ) =
        ((‖c‖ ^ 2 + ‖γ‖ ^ 2 : ℝ) : ℂ) + (star c * γ * z + star (star c * γ * z)) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      simp only [Complex.star_def, map_add, map_mul, starRingEnd_self_apply]
      linear_combination (starRingEnd ℂ γ * γ) * hz_mul'
    have hre1 : ‖1 - β * z‖ ^ 2 = 1 + ‖β‖ ^ 2 - 2 * (β * z).re := by
      have h := congrArg Complex.re hexp1
      simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.star_def,
        Complex.conj_re] at h
      linarith
    have hre2 : ‖c + γ * z‖ ^ 2 = ‖c‖ ^ 2 + ‖γ‖ ^ 2 + 2 * (star c * γ * z).re := by
      have h := congrArg Complex.re hexp2
      simp only [Complex.ofReal_re, Complex.add_re, Complex.star_def, Complex.conj_re] at h
      rw [Complex.star_def]; linarith
    have hQ : (Q * z).re = (β * z).re + (star c * γ * z).re := by
      dsimp only [Q]; rw [add_mul, Complex.add_re]
    dsimp only [P]; linarith
  have hcircle_nonneg (z : ℂ) (hz : ‖z‖ = 1) : 0 ≤ P - 2 * (Q * z).re := by
    rw [← hcircle_id z hz]
    have h1 : ‖c + γ * z‖ ≤ ‖1 - β * z‖ := by
      have hb_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖rationalDiskFun c γ β w‖ ≤ 1 := by
        intro w hw
        rw [← heq w hw]
        exact (TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le b.property hw).trans hb
      have hlim : Tendsto (fun r : ℝ ↦ ‖rationalDiskFun c γ β ((r : ℂ) * z)‖) (𝓝[<] 1)
          (𝓝 ‖rationalDiskFun c γ β z‖) := by
        have hcont : ContinuousAt (rationalDiskFun c γ β) z :=
          (differentiableOn_rationalDiskFun c γ β).continuousOn.continuousAt
            ((isOpen_ne.preimage
              (continuous_const.sub (continuous_const.mul continuous_id))).mem_nhds
              (one_sub_mul_ne_zero_of_norm_lt_one hβ hz.le))
        have hlim0 : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝 1) (𝓝 z) := by
          simpa only [Complex.ofReal_one, one_mul] using
            (Complex.continuous_ofReal.tendsto 1).mul_const z
        exact (hcont.norm.tendsto.comp hlim0).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖rationalDiskFun c γ β ((r : ℂ) * z)‖ ≤ 1 := by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with r ⟨hr0, hr1⟩
        refine hb_le _ (mem_ball_zero_iff.mpr ?_)
        rw [norm_mul, Complex.norm_of_nonneg hr0.le, hz, mul_one]; exact hr1
      have hle1 : ‖rationalDiskFun c γ β z‖ ≤ 1 := le_of_tendsto hlim hev
      rw [rationalDiskFun_def, norm_div] at hle1
      have hden_pos : 0 < ‖1 - β * z‖ :=
        norm_pos_iff.mpr (one_sub_mul_ne_zero_of_norm_lt_one hβ hz.le)
      exact (div_le_one hden_pos).mp hle1
    nlinarith [norm_nonneg (c + γ * z), norm_nonneg (1 - β * z)]
  have hP_ge : 2 * ‖Q‖ ≤ P := by
    by_cases hQ0 : Q = 0
    · rw [hQ0, norm_zero, mul_zero]
      have h1 := hcircle_nonneg 1 norm_one
      rw [hQ0, zero_mul, Complex.zero_re] at h1
      linarith
    · let z₀ : ℂ := star Q / (‖Q‖ : ℂ)
      have hz₀ : ‖z₀‖ = 1 := by
        dsimp only [z₀]
        rw [norm_div, norm_star, Complex.norm_of_nonneg (norm_nonneg Q),
          div_self (norm_pos_iff.mpr hQ0).ne']
      have hQz₀ : (Q * z₀).re = ‖Q‖ := by
        dsimp only [z₀]
        rw [← mul_div_assoc, Complex.star_def, Complex.mul_conj',
          ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re,
          sq, mul_div_cancel_right₀ _ (norm_pos_iff.mpr hQ0).ne']
      have h1 := hcircle_nonneg z₀ hz₀
      rw [hQz₀] at h1; linarith
  have hP_pos : 0 < P := by
    by_contra hP_le
    push Not at hP_le
    have hP0 : P = 0 := le_antisymm hP_le (le_trans (by positivity) hP_ge)
    have hQ0 : ‖Q‖ = 0 := by linarith [norm_nonneg Q]
    have hQ_eq0 : Q = 0 := norm_eq_zero.mp hQ0
    have hb_eq : b = rationalMultiplier c γ β hβ :=
      Subtype.ext (TauCeti.eq_of_eqOn_diskFunction_toeplitz b.property
        (rationalMultiplier c γ β hβ).property fun w hw ↦ by
          rw [← symbolDiskFun_def, heq w hw, ← symbolDiskFun_rationalMultiplier c γ β hβ hw]; rfl)
    obtain ⟨a₀, ha₀⟩ := hne
    have hae_b : ∀ᵐ t ∂μT, ‖(b : LinfT) t‖ = 1 := by
      rw [hb_eq]
      filter_upwards [ae_rationalMultiplier c γ β hβ] with t ht
      rw [ht, rationalDiskFun_def, norm_div]
      have h1 : ‖1 - β * toC t‖ ^ 2 = ‖c + γ * toC t‖ ^ 2 := by
        have h := hcircle_id (toC t) (Circle.norm_coe _)
        rw [hP0, hQ_eq0, zero_mul, Complex.zero_re] at h
        linarith
      have h2 : ‖c + γ * toC t‖ = ‖1 - β * toC t‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1.symm
      rw [h2, div_self
        (norm_pos_iff.mpr (one_sub_mul_ne_zero_of_norm_lt_one hβ (by simp [toC]))).ne']
    have hae_a0 : (a₀ : LinfT) = 0 := by
      apply Lp.ext
      filter_upwards [ha₀.2.2.2, hae_b, Lp.coeFn_zero ℂ ∞ μT] with t hsum hbt hz0
      rw [hbt, one_pow] at hsum
      have ha_sq : ‖(a₀ : LinfT) t‖ ^ 2 = 0 := by linarith
      rw [hz0, Pi.zero_apply]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha_sq)
    have ha_zero : a₀ = 0 := Subtype.ext hae_a0
    have ha0_re := ha₀.2.1
    rw [ha_zero, symbolDiskFun_def, Subalgebra.coe_zero, map_zero, zero_apply,
      TauCeti.HardySpace.diskFunction_zero, Complex.zero_re] at ha0_re
    linarith
  let Δ : ℝ := P ^ 2 - 4 * ‖Q‖ ^ 2
  have hΔ_nonneg : 0 ≤ Δ := by dsimp [Δ]; nlinarith [norm_nonneg Q]
  let ρ : ℝ := Real.sqrt ((P + Real.sqrt Δ) / 2)
  let σ : ℂ := Q / (ρ : ℂ)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity [Real.sqrt_nonneg Δ])
  have hρ_sq : ρ ^ 2 = (P + Real.sqrt Δ) / 2 := Real.sq_sqrt (by positivity [Real.sqrt_nonneg Δ])
  have hσ_sq : ‖σ‖ ^ 2 = (P - Real.sqrt Δ) / 2 := by
    dsimp only [σ]
    rw [norm_div, Complex.norm_of_nonneg hρ_pos.le, div_pow, hρ_sq]
    have hden_pos : 0 < (P + Real.sqrt Δ) / 2 := by positivity [Real.sqrt_nonneg Δ]
    field_simp [hden_pos.ne']
    have hsqΔ : Real.sqrt Δ ^ 2 = P ^ 2 - 4 * ‖Q‖ ^ 2 := Real.sq_sqrt hΔ_nonneg
    nlinarith
  have hσ_le_ρ : ‖σ‖ ≤ ρ := by
    refine (sq_le_sq₀ (norm_nonneg σ) hρ_pos.le).mp ?_
    rw [hσ_sq, hρ_sq]
    linarith [Real.sqrt_nonneg Δ]
  have hsum_sq : ρ ^ 2 + ‖σ‖ ^ 2 = 1 + ‖β‖ ^ 2 - ‖c‖ ^ 2 - ‖γ‖ ^ 2 := by
    rw [hρ_sq, hσ_sq]; dsimp [P]; ring
  have hprod : (ρ : ℂ) * σ = β + star c * γ := by
    dsimp only [σ]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')]
  refine ⟨ρ, σ, hρ_pos, hσ_le_ρ, hsum_sq, hprod, ?_⟩
  let a := rationalMultiplier (ρ : ℂ) (-σ) β hβ
  refine ⟨isOuterHardy_rationalMultiplier hρ_pos hσ_le_ρ hβ, ?_, ?_, ?_⟩
  · rw [symbolDiskFun_rationalMultiplier (ρ : ℂ) (-σ) β hβ (Metric.mem_ball_self zero_lt_one),
      rationalDiskFun_def]
    simp [hρ_pos]
  · rw [symbolDiskFun_rationalMultiplier (ρ : ℂ) (-σ) β hβ (Metric.mem_ball_self zero_lt_one),
      rationalDiskFun_def]
    simp
  · have hb_eq : b = rationalMultiplier c γ β hβ :=
      Subtype.ext (TauCeti.eq_of_eqOn_diskFunction_toeplitz b.property
        (rationalMultiplier c γ β hβ).property fun w hw ↦ by
          rw [← symbolDiskFun_def, heq w hw, ← symbolDiskFun_rationalMultiplier c γ β hβ hw]; rfl)
    rw [hb_eq]
    filter_upwards [ae_rationalMultiplier (ρ : ℂ) (-σ) β hβ,
      ae_rationalMultiplier c γ β hβ] with t hat hbt
    rw [hat, hbt, rationalDiskFun_def, rationalDiskFun_def, norm_div, norm_div]
    have hden_ne : ‖1 - β * toC t‖ ≠ 0 :=
      (norm_pos_iff.mpr (one_sub_mul_ne_zero_of_norm_lt_one hβ (Circle.norm_coe _).le)).ne'
    have hnum_a : ‖(ρ : ℂ) + -σ * toC t‖ ^ 2 = ρ ^ 2 + ‖σ‖ ^ 2 - 2 * (Q * toC t).re := by
      have hz_mul : toC t * starRingEnd ℂ (toC t) = 1 := by
        rw [Complex.mul_conj', Circle.norm_coe]; norm_num
      have hz_mul' : starRingEnd ℂ (toC t) * toC t = 1 := (mul_comm _ _).trans hz_mul
      have hexp : ((‖(ρ : ℂ) + -σ * toC t‖ ^ 2 : ℝ) : ℂ) =
          ((ρ ^ 2 + ‖σ‖ ^ 2 : ℝ) : ℂ) - ((ρ : ℂ) * σ * toC t +
            star ((ρ : ℂ) * σ * toC t)) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          Complex.ofReal_add, Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_conj_mul_self]
        simp only [Complex.star_def, map_add, map_mul, map_neg, Complex.conj_ofReal]
        calc ((ρ : ℂ) + -starRingEnd ℂ σ * starRingEnd ℂ (toC t)) * ((ρ : ℂ) + -σ * toC t)
            = ((ρ : ℂ) ^ 2 + starRingEnd ℂ σ * σ -
                ((ρ : ℂ) * σ * toC t + (ρ : ℂ) * starRingEnd ℂ σ * starRingEnd ℂ (toC t))) +
              starRingEnd ℂ σ * σ * (starRingEnd ℂ (toC t) * toC t - 1) := by ring
          _ = (ρ : ℂ) ^ 2 + starRingEnd ℂ σ * σ -
                ((ρ : ℂ) * σ * toC t + (ρ : ℂ) * starRingEnd ℂ σ * starRingEnd ℂ (toC t)) := by
              rw [hz_mul', sub_self, mul_zero, add_zero]
      have hre := congrArg Complex.re hexp
      simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.star_def,
        Complex.conj_re] at hre
      rw [hprod] at hre
      dsimp only [Q]
      linarith
    have hsum_num : ‖(ρ : ℂ) + -σ * toC t‖ ^ 2 + ‖c + γ * toC t‖ ^ 2 = ‖1 - β * toC t‖ ^ 2 := by
      have hid := hcircle_id (toC t) (Circle.norm_coe _)
      rw [hnum_a, hsum_sq]
      dsimp only [P] at hid
      linarith
    rw [div_pow, div_pow, ← add_div, hsum_num, div_self (pow_ne_zero 2 hden_ne)]

end RationalPythagoreanMate

section Theorem1_1_And_Proposition3_1

private lemma diskFunction_zero_eq_repr_zero (x : H2) :
    x.diskFunction 0 = TauCeti.hardyBasis.repr x 0 := by
  rw [TauCeti.HardySpace.diskFunction_apply_zero, TauCeti.hardyBasis_repr, Nat.cast_zero]

private noncomputable def sStarBVec (b : HInfty) (hb : ‖(b : LinfT)‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) : DeBrangesRovnyakSpace b hb :=
  ⟨TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)),
    hardyBackwardShift_symbol_mem_deBrangesRovnyakSpace hb (pythagoreanMate_spec b hne)⟩

private lemma norm_sq_sStarBVec_eq_zero_iff (b : HInfty) (hb : ‖(b : LinfT)‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) :
    sStarBVec b hb hne = 0 ↔
      ∀ n : ℕ, 1 ≤ n →
        TauCeti.hardyBasis.repr (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)) n = 0 := by
  constructor
  · intro h0 n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hsb0 : TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)) = 0 :=
      congrArg (fun x : DeBrangesRovnyakSpace b hb ↦ (x : H2)) h0
    have hrep := congrArg (fun x : H2 ↦ TauCeti.hardyBasis.repr x k) hsb0
    rwa [TauCeti.hardyBasis_repr_hardyBackwardShift, map_zero TauCeti.hardyBasis.repr,
      lp.coeFn_zero, Pi.zero_apply] at hrep
  · intro hall
    apply DeBrangesRovnyakSpace.ext
    apply TauCeti.hardyBasis.repr.injective
    change TauCeti.hardyBasis.repr (sStarBVec b hb hne).val = TauCeti.hardyBasis.repr 0
    rw [map_zero]
    ext k
    change TauCeti.hardyBasis.repr
      (TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0))) k = 0
    rw [TauCeti.hardyBasis_repr_hardyBackwardShift]
    exact hall (k + 1) (by omega)

private lemma re_inner_hyperexpansiveForm_two_deBrangesRovnyakShift
    (b : HInfty) (hb : ‖(b : LinfT)‖ ≤ 1) (hne : IsNonExtremeSymbol b)
    (h : DeBrangesRovnyakSpace b hb) :
    RCLike.re ⟪h, hyperexpansiveForm 2 (deBrangesRovnyakShift b hb hne) h⟫_ℂ =
      ‖symbolDiskFun (pythagoreanMate b hne) 0‖ ^ (-2 : ℤ) *
        (‖⟪ContinuousLinearMap.adjoint (deBrangesRovnyakShift b hb hne)
              (sStarBVec b hb hne), h⟫_ℂ‖ ^ 2 -
          ‖⟪sStarBVec b hb hne, h⟫_ℂ‖ ^ 2) := by
  let T := deBrangesRovnyakShift b hb hne
  let a := pythagoreanMate b hne
  let sb := sStarBVec b hb hne
  let c0 : ℝ := ‖symbolDiskFun a 0‖ ^ (-2 : ℤ)
  rw [hyperexpansiveForm_succ 1 (deBrangesRovnyakShift b hb hne), hyperexpansiveForm_one,
    sub_apply, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    neg_apply, inner_sub_right, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right, inner_neg_right,
    defectOperator_deBrangesRovnyakShift_apply b hb hne (deBrangesRovnyakShift b hb hne h),
    defectOperator_deBrangesRovnyakShift_apply b hb hne h]
  change RCLike.re (-⟪h, ((c0 : ℂ) * ⟪sb, h⟫_ℂ) • sb⟫_ℂ -
    -⟪T h, ((c0 : ℂ) * ⟪sb, T h⟫_ℂ) • sb⟫_ℂ) = _
  rw [inner_smul_right, inner_smul_right, map_sub, map_neg, map_neg,
    RCLike.re_to_complex, RCLike.re_to_complex,
    mul_assoc (c0 : ℂ), Complex.re_ofReal_mul, mul_assoc (c0 : ℂ), Complex.re_ofReal_mul]
  have h1 : (⟪sb, h⟫_ℂ * ⟪h, sb⟫_ℂ).re = ‖⟪sb, h⟫_ℂ‖ ^ 2 := by
    rw [← inner_conj_symm h sb, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h2 : (⟪sb, T h⟫_ℂ * ⟪T h, sb⟫_ℂ).re = ‖⟪ContinuousLinearMap.adjoint T sb, h⟫_ℂ‖ ^ 2 := by
    rw [← inner_conj_symm (T h) sb, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
      ContinuousLinearMap.adjoint_inner_left]
  rw [h1, h2]
  dsimp only [c0]
  ring

private lemma exists_eigenvector_of_rankOne_diff_nonpos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (u v : H)
    (hle : ∀ h : H, ‖⟪u, h⟫_ℂ‖ ^ 2 ≤ ‖⟪v, h⟫_ℂ‖ ^ 2) :
    ∃ lam : ℂ, ‖lam‖ ≤ 1 ∧ u = lam • v := by
  by_cases hv : v = 0
  · refine ⟨0, by simp, ?_⟩
    rw [hv, smul_zero]
    have hu0 : ‖⟪u, u⟫_ℂ‖ ^ 2 ≤ 0 := by simpa [hv] using hle u
    have h0 : ⟪u, u⟫_ℂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hu0 (sq_nonneg _)))
    exact inner_self_eq_zero.mp h0
  · let K : Submodule ℂ H := Submodule.span ℂ {v}
    have hK_fd : FiniteDimensional ℂ K :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v)
    have hK_orth (w : H) (hw : ⟪v, w⟫_ℂ = 0) : ⟪u, w⟫_ℂ = 0 := by
      have h0 : ‖⟪u, w⟫_ℂ‖ ^ 2 ≤ 0 := by simpa [hw] using hle w
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
    have hu_mem : u ∈ K := by
      rw [← (Submodule.isClosed_of_finiteDimensional K).submodule_topologicalClosure_eq,
        ← K.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
      intro w hw
      have hvw : ⟪v, w⟫_ℂ = 0 := (Submodule.mem_orthogonal K w).mp hw v (Submodule.subset_span rfl)
      exact inner_eq_zero_symm.mp (hK_orth w hvw)
    obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hu_mem
    refine ⟨lam, ?_, hlam.symm⟩
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have h_at_v := hle v
    rw [← hlam, inner_smul_left, norm_mul, Complex.norm_conj, mul_pow,
      inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at h_at_v
    have hlam_sq : ‖lam‖ ^ 2 ≤ 1 := by
      nlinarith [sq_pos_of_pos hv_pos, sq_nonneg ‖lam‖]
    nlinarith [norm_nonneg lam]

private lemma exists_rational_of_adjoint_sStarB_eq_smul
    (b : HInfty) (hb : ‖(b : LinfT)‖ ≤ 1) (hne : IsNonExtremeSymbol b)
    {lam : ℂ} (hlam : ContinuousLinearMap.adjoint (deBrangesRovnyakShift b hb hne)
      (sStarBVec b hb hne) = lam • sStarBVec b hb hne) :
    ∃ c γ β : ℂ, ‖β‖ < 1 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, symbolDiskFun b w = rationalDiskFun c γ β w := by
  let a := pythagoreanMate b hne
  let f : H2 := TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)
  let fa : H2 := TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)
  let β₀ : ℂ := lam + TauCeti.hardyBasis.repr fa 1 / symbolDiskFun a 0
  have hS2 : TauCeti.hardyBackwardShift (TauCeti.hardyBackwardShift f) =
      β₀ • TauCeti.hardyBackwardShift f := by
    have hcoe := congrArg (fun x : DeBrangesRovnyakSpace b hb ↦ (x : H2)) hlam
    rw [adjoint_deBrangesRovnyakShift_apply b hb hne (sStarBVec b hb hne)
        (mate_hardyBackwardShift_symbol (pythagoreanMate_spec b hne)),
      coe_deBrangesRovnyakSpace_smul] at hcoe
    change TauCeti.hardyBackwardShift (TauCeti.hardyBackwardShift f) +
        ((-TauCeti.hardyBackwardShift fa).diskFunction 0 / symbolDiskFun a 0) •
          TauCeti.hardyBackwardShift f =
      lam • TauCeti.hardyBackwardShift f at hcoe
    have hfa1 : (-TauCeti.hardyBackwardShift fa).diskFunction 0 =
        -TauCeti.hardyBasis.repr fa 1 := by
      rw [TauCeti.HardySpace.diskFunction_neg, diskFunction_zero_eq_repr_zero,
        TauCeti.hardyBasis_repr_hardyBackwardShift]
    rw [hfa1] at hcoe
    have hsub := eq_sub_of_add_eq hcoe
    rw [hsub, ← sub_smul]
    congr 1
    dsimp only [β₀]; ring
  have hcoeff (n : ℕ) :
      TauCeti.hardyBasis.repr f (n + 1) = β₀ ^ n * TauCeti.hardyBasis.repr f 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hk := congrArg (fun x : H2 ↦ TauCeti.hardyBasis.repr x k) hS2
      rw [TauCeti.hardyBasis_repr_hardyBackwardShift, TauCeti.hardyBasis_repr_hardyBackwardShift,
        map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        TauCeti.hardyBasis_repr_hardyBackwardShift] at hk
      rw [hk, ih, pow_succ']; ring
  by_cases hf1 : TauCeti.hardyBasis.repr f 1 = 0
  · refine ⟨TauCeti.hardyBasis.repr f 0, 0, 0, by norm_num, fun w hw ↦ ?_⟩
    rw [symbolDiskFun_def, rationalDiskFun_def]
    simp only [zero_mul, add_zero, sub_zero, div_one]
    rw [TauCeti.HardySpace.diskFunction_def, tsum_eq_single 0 fun n hn ↦ ?_]
    · rw [← TauCeti.hardyBasis_repr, pow_zero, mul_one]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [← TauCeti.hardyBasis_repr, hcoeff k, hf1, mul_zero, zero_mul]
  · have hβ₀_lt : ‖β₀‖ < 1 := by
      by_contra hge
      push Not at hge
      have hsum : Summable fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr f n‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp (TauCeti.hardyBasis.repr f)).summable (by norm_num)
      have htend := (hsum.tendsto_atTop_zero).comp (tendsto_add_atTop_nat 1)
      have hge_term (n : ℕ) : ‖TauCeti.hardyBasis.repr f 1‖ ^ 2 ≤
          ‖TauCeti.hardyBasis.repr f (n + 1)‖ ^ 2 := by
        rw [hcoeff n, norm_mul, norm_pow, mul_pow]
        have h1 : 1 ≤ ‖β₀‖ ^ (2 * n) := one_le_pow₀ hge
        rw [mul_comm 2 n, pow_mul] at h1
        nlinarith [sq_nonneg ‖TauCeti.hardyBasis.repr f 1‖]
      have hle0 : ‖TauCeti.hardyBasis.repr f 1‖ ^ 2 ≤ 0 :=
        ge_of_tendsto htend (Eventually.of_forall hge_term)
      exact hf1 (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))))
    let c : ℂ := TauCeti.hardyBasis.repr f 0
    let γ : ℂ := TauCeti.hardyBasis.repr f 1 - c * β₀
    refine ⟨c, γ, β₀, hβ₀_lt, fun w hw ↦ ?_⟩
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hβw : ‖β₀ * w‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg β₀, norm_nonneg w]
    have h1βw : 1 - β₀ * w ≠ 0 := one_sub_mul_ne_zero_of_norm_lt_one hβ₀_lt hw1.le
    rw [symbolDiskFun_def, rationalDiskFun_def, TauCeti.HardySpace.diskFunction_def,
      (f.summable_norm_fourierCoeff_mul_pow hw1).of_norm.tsum_eq_zero_add]
    have htail : (∑' n : ℕ,
        fourierCoeff (f : L2T) ((n + 1 : ℕ) : ℤ) * w ^ (n + 1)) =
        TauCeti.hardyBasis.repr f 1 * w * (1 - β₀ * w)⁻¹ := by
      have heq : (fun n : ℕ ↦ fourierCoeff (f : L2T) ((n + 1 : ℕ) : ℤ) * w ^ (n + 1)) =
          fun n : ℕ ↦ (TauCeti.hardyBasis.repr f 1 * w) * (β₀ * w) ^ n := by
        ext n
        rw [← TauCeti.hardyBasis_repr, hcoeff n, pow_succ', mul_pow]
        ring
      rw [heq, tsum_mul_left, tsum_geometric_of_norm_lt_one hβw]
    rw [htail, ← TauCeti.hardyBasis_repr, pow_zero, mul_one]
    change c + TauCeti.hardyBasis.repr f 1 * w * (1 - β₀ * w)⁻¹ = (c + γ * w) / (1 - β₀ * w)
    dsimp only [γ]
    have h1wb : 1 - w * β₀ ≠ 0 := by rwa [mul_comm]
    rw [← div_eq_mul_inv]
    field_simp [h1βw, h1wb]
    ring

private lemma adjoint_sStarB_of_rational_aux
    (b : HInfty) (hb : ‖(b : LinfT)‖ ≤ 1) (hne : IsNonExtremeSymbol b)
    {c γ β : ℂ} (hβ : ‖β‖ < 1)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1, symbolDiskFun b w = rationalDiskFun c γ β w) :
    let a := pythagoreanMate b hne
    let a1 : ℂ := TauCeti.hardyBasis.repr (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)) 1
    ContinuousLinearMap.adjoint (deBrangesRovnyakShift b hb hne) (sStarBVec b hb hne) =
      (β - a1 / symbolDiskFun a 0) • sStarBVec b hb hne := by
  dsimp only
  let a := pythagoreanMate b hne
  let f : H2 := TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)
  let fa : H2 := TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)
  have hS2 : TauCeti.hardyBackwardShift (TauCeti.hardyBackwardShift f) =
      β • TauCeti.hardyBackwardShift f := by
    have hcoeff (n : ℕ) : TauCeti.hardyBasis.repr f (n + 1) =
        β ^ n * (γ + c * β) := by
      have hgeom : ∀ w ∈ Metric.ball (0 : ℂ) 1,
          f.diskFunction w = c + ∑' n : ℕ, ((γ + c * β) * β ^ n) * w ^ (n + 1) := by
        intro w hw
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        have hβw : ‖β * w‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg β, norm_nonneg w]
        have h1βw : 1 - β * w ≠ 0 := one_sub_mul_ne_zero_of_norm_lt_one hβ hw1.le
        have h1wb : 1 - w * β ≠ 0 := by rwa [mul_comm] at h1βw
        change symbolDiskFun b w = _
        rw [heq w hw, rationalDiskFun_def]
        have heq_t : (fun n : ℕ ↦ ((γ + c * β) * β ^ n) * w ^ (n + 1)) =
            fun n : ℕ ↦ ((γ + c * β) * w) * (β * w) ^ n := by
          ext n; rw [pow_succ', mul_pow]; ring
        rw [heq_t, tsum_mul_left, tsum_geometric_of_norm_lt_one hβw]
        field_simp [h1βw, h1wb]; ring
      let g : H2 := c • TauCeti.hardyBasis 0 +
        ∑' n : ℕ, ((γ + c * β) * β ^ n) • TauCeti.hardyBasis (n + 1)
      have hsum_g : Summable fun n : ℕ ↦ ((γ + c * β) * β ^ n) • TauCeti.hardyBasis (n + 1) := by
        refine Summable.of_norm_bounded
          ((summable_geometric_of_lt_one (norm_nonneg β) hβ).mul_left ‖γ + c * β‖) fun n ↦ ?_
        rw [norm_smul, TauCeti.hardyBasis.orthonormal.1 (n + 1), mul_one, norm_mul, norm_pow]
      have hfg : f = g := by
        refine sub_eq_zero.mp ((TauCeti.HardySpace.eqOn_diskFunction_zero_iff (f - g)).mp
          fun w hw ↦ ?_)
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        rw [Pi.zero_apply, sub_eq_add_neg, ← neg_one_smul ℂ g,
          TauCeti.HardySpace.diskFunction_add _ _ hw1,
          TauCeti.HardySpace.diskFunction_smul, hgeom w hw]
        have hg_w : g.diskFunction w =
            c + ∑' n : ℕ, ((γ + c * β) * β ^ n) * w ^ (n + 1) := by
          dsimp only [g]
          rw [TauCeti.HardySpace.diskFunction_add _ _ hw1, TauCeti.HardySpace.diskFunction_smul,
            TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one,
            TauCeti.HardySpace.diskFunction_def]
          congr 1
          have hshift_sum :
              (∑' m : ℕ, fourierCoeff
                ((∑' n : ℕ, ((γ + c * β) * β ^ n) • TauCeti.hardyBasis (n + 1) : H2) : L2T) m *
                w ^ m) =
              ∑' n : ℕ, ((γ + c * β) * β ^ n) * w ^ (n + 1) := by
            rw [(∑' n : ℕ, ((γ + c * β) * β ^ n) • TauCeti.hardyBasis (n + 1) :
                H2).summable_norm_fourierCoeff_mul_pow hw1 |>.of_norm.tsum_eq_zero_add]
            have h0 : fourierCoeff
                ((∑' n : ℕ, ((γ + c * β) * β ^ n) • TauCeti.hardyBasis (n + 1) : H2) : L2T)
                (0 : ℕ) = 0 := by
              rw [← TauCeti.hardyBasis_repr, HilbertBasis.repr_apply_apply,
                ← innerSL_apply_apply ℂ, ContinuousLinearMap.map_tsum _ hsum_g]
              have hzero : (fun n : ℕ ↦ innerSL ℂ (TauCeti.hardyBasis 0)
                  (((γ + c * β) * β ^ n) • TauCeti.hardyBasis (n + 1))) = fun _ ↦ 0 :=
                funext fun n ↦ by
                  rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (E := H2),
                    (orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal 0 (n + 1)).trans
                      (ite_eq_right (Nat.succ_ne_zero n).symm), mul_zero]
              rw [hzero, tsum_zero]
            rw [h0, zero_mul, zero_add]
            refine tsum_congr fun k ↦ ?_
            rw [← TauCeti.hardyBasis_repr, HilbertBasis.repr_apply_apply,
              ← innerSL_apply_apply ℂ, ContinuousLinearMap.map_tsum _ hsum_g,
              tsum_eq_single k fun n hnk ↦ by
                rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (E := H2),
                  (orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal (k + 1) (n + 1)).trans
                    (ite_eq_right (by omega)), mul_zero]]
            rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (E := H2),
              inner_self_eq_one_of_norm_eq_one (TauCeti.hardyBasis.orthonormal.1 (k + 1)), mul_one]
          exact hshift_sum
        rw [hg_w]; ring
      rw [hfg]
      dsimp only [g]
      rw [map_add, lp.coeFn_add, Pi.add_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
        HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero n),
        smul_zero, zero_add, HilbertBasis.repr_apply_apply, ← innerSL_apply_apply ℂ,
        ContinuousLinearMap.map_tsum _ hsum_g,
        tsum_eq_single n fun m hmn ↦ by
          rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (E := H2),
            (orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal (n + 1) (m + 1)).trans
              (ite_eq_right (by omega)), mul_zero]]
      rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (E := H2),
        inner_self_eq_one_of_norm_eq_one (TauCeti.hardyBasis.orthonormal.1 (n + 1)), mul_one,
        mul_comm]
    apply TauCeti.hardyBasis.repr.injective
    ext k
    rw [TauCeti.hardyBasis_repr_hardyBackwardShift, TauCeti.hardyBasis_repr_hardyBackwardShift,
      map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      TauCeti.hardyBasis_repr_hardyBackwardShift, hcoeff (k + 1), hcoeff k, pow_succ']
    ring
  apply DeBrangesRovnyakSpace.ext
  rw [adjoint_deBrangesRovnyakShift_apply b hb hne (sStarBVec b hb hne)
      (mate_hardyBackwardShift_symbol (pythagoreanMate_spec b hne)),
    coe_deBrangesRovnyakSpace_smul]
  change TauCeti.hardyBackwardShift (TauCeti.hardyBackwardShift f) +
      ((-TauCeti.hardyBackwardShift fa).diskFunction 0 / symbolDiskFun a 0) •
        TauCeti.hardyBackwardShift f =
    (β - TauCeti.hardyBasis.repr fa 1 / symbolDiskFun a 0) • TauCeti.hardyBackwardShift f
  have hfa1 : (-TauCeti.hardyBackwardShift fa).diskFunction 0 = -TauCeti.hardyBasis.repr fa 1 := by
    rw [TauCeti.HardySpace.diskFunction_neg, diskFunction_zero_eq_repr_zero,
      TauCeti.hardyBasis_repr_hardyBackwardShift]
  rw [hS2, hfa1, ← add_smul]
  congr 1
  ring

private lemma rational_mate_ratio_eq (b : HInfty) (hb : ‖(b : LinfT)‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) {c γ β : ℂ} (hβ : ‖β‖ < 1)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1, symbolDiskFun b w = rationalDiskFun c γ β w) :
    ∃ (ρ : ℝ) (σ : ℂ),
      0 < ρ ∧
      ‖σ‖ ≤ ρ ∧
      ρ ^ 2 + ‖σ‖ ^ 2 = 1 + ‖β‖ ^ 2 - ‖c‖ ^ 2 - ‖γ‖ ^ 2 ∧
      (ρ : ℂ) * σ = β + star c * γ ∧
      let a := pythagoreanMate b hne
      let a1 : ℂ := TauCeti.hardyBasis.repr (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)) 1
      β - a1 / symbolDiskFun a 0 = σ / (ρ : ℂ) := by
  obtain ⟨ρ, σ, hρ, hσ, hsum, hprod, hmate⟩ :=
    exists_rational_pythagoreanMate_params hb hne hβ heq
  refine ⟨ρ, σ, hρ, hσ, hsum, hprod, ?_⟩
  dsimp only
  let a := pythagoreanMate b hne
  have ha_eq : a = rationalMultiplier (ρ : ℂ) (-σ) β hβ := (eq_pythagoreanMate hmate).symm
  have ha0 : symbolDiskFun a 0 = (ρ : ℂ) := by
    rw [ha_eq,
      symbolDiskFun_rationalMultiplier (ρ : ℂ) (-σ) β hβ (Metric.mem_ball_self zero_lt_one),
      rationalDiskFun_def]
    simp
  have ha1 : TauCeti.hardyBasis.repr (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)) 1 =
      (ρ : ℂ) * β - σ := by
    let fa := TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)
    have h0 : fa.diskFunction 0 = (ρ : ℂ) := ha0
    have hshift : (TauCeti.hardyBackwardShift fa).diskFunction 0 =
        TauCeti.hardyBasis.repr fa 1 := by
      rw [diskFunction_zero_eq_repr_zero, TauCeti.hardyBasis_repr_hardyBackwardShift]
    have hdecomp := hardyShift_comp_hardyBackwardShift_add fa
    have h1 := congrArg (fun x : H2 ↦ x.diskFunction (1 / 2 : ℂ)) hdecomp
    have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    rw [TauCeti.HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hhalf),
      TauCeti.diskFunction_hardyShift _ (mem_ball_zero_iff.mp hhalf),
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
      pow_zero, mul_one, h0] at h1
    have hfa_half : fa.diskFunction (1 / 2 : ℂ) =
        ((ρ : ℂ) - σ * (1 / 2 : ℂ)) / (1 - β * (1 / 2 : ℂ)) := by
      change symbolDiskFun a (1 / 2 : ℂ) = _
      rw [ha_eq, symbolDiskFun_rationalMultiplier (ρ : ℂ) (-σ) β hβ hhalf, rationalDiskFun_def]
      ring
    rw [hfa_half] at h1
    have h2 : (TauCeti.hardyBackwardShift fa).diskFunction (1 / 2 : ℂ) =
        ((ρ : ℂ) * β - σ) / (1 - β * (1 / 2 : ℂ)) := by
      have hden : 1 - β * (1 / 2 : ℂ) ≠ 0 :=
        one_sub_mul_ne_zero_of_norm_lt_one hβ (mem_ball_zero_iff.mp hhalf).le
      have hhalf_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
      have h1' : ((1 / 2 : ℂ) * (TauCeti.hardyBackwardShift fa).diskFunction (1 / 2 : ℂ) +
          (ρ : ℂ)) * (1 - β * (1 / 2 : ℂ)) = (ρ : ℂ) - σ * (1 / 2 : ℂ) :=
        (eq_div_iff hden).mp h1
      have hmul : (1 / 2 : ℂ) * (TauCeti.hardyBackwardShift fa).diskFunction (1 / 2 : ℂ) =
          (1 / 2 : ℂ) * (((ρ : ℂ) * β - σ) / (1 - β * (1 / 2 : ℂ))) := by
        rw [← mul_div_assoc, eq_div_iff hden]
        linear_combination h1'
      exact mul_left_cancel₀ hhalf_ne hmul
    have h2_eq : TauCeti.hardyBackwardShift fa =
        TauCeti.toeplitz
          (rationalMultiplier ((ρ : ℂ) * β - σ) 0 β hβ : _) (TauCeti.hardyBasis 0) := by
      let rhs : H2 := TauCeti.toeplitz
        (rationalMultiplier ((ρ : ℂ) * β - σ) 0 β hβ : _) (TauCeti.hardyBasis 0)
      have hne_zero : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
          (TauCeti.hardyBackwardShift fa).diskFunction w = rhs.diskFunction w := by
        intro w hw hw0
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        have hden : 1 - β * w ≠ 0 := one_sub_mul_ne_zero_of_norm_lt_one hβ hw1.le
        have h1 := congrArg (fun x : H2 ↦ x.diskFunction w) hdecomp
        rw [TauCeti.HardySpace.diskFunction_add _ _ hw1,
          TauCeti.diskFunction_hardyShift _ hw1,
          TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
          pow_zero, mul_one, h0] at h1
        have hfa_w : fa.diskFunction w = ((ρ : ℂ) - σ * w) / (1 - β * w) := by
          change symbolDiskFun a w = _
          rw [ha_eq, symbolDiskFun_rationalMultiplier (ρ : ℂ) (-σ) β hβ hw, rationalDiskFun_def]
          ring
        rw [hfa_w] at h1
        have hrhs_w : rhs.diskFunction w = ((ρ : ℂ) * β - σ) / (1 - β * w) := by
          change symbolDiskFun (rationalMultiplier ((ρ : ℂ) * β - σ) 0 β hβ) w = _
          rw [symbolDiskFun_rationalMultiplier _ _ _ hβ hw, rationalDiskFun_def]
          ring
        rw [hrhs_w]
        have h1' : (w * (TauCeti.hardyBackwardShift fa).diskFunction w + (ρ : ℂ)) * (1 - β * w) =
            (ρ : ℂ) - σ * w := (eq_div_iff hden).mp h1
        have hmul : w * (TauCeti.hardyBackwardShift fa).diskFunction w =
            w * (((ρ : ℂ) * β - σ) / (1 - β * w)) := by
          rw [← mul_div_assoc, eq_div_iff hden]
          linear_combination h1'
        exact mul_left_cancel₀ hw0 hmul
      refine sub_eq_zero.mp ((TauCeti.HardySpace.eqOn_diskFunction_zero_iff _).mp fun w hw ↦ ?_)
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      rw [Pi.zero_apply, sub_eq_add_neg, ← neg_one_smul ℂ rhs,
        TauCeti.HardySpace.diskFunction_add _ _ hw1,
        TauCeti.HardySpace.diskFunction_smul, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero]
      by_cases hw0 : w = 0
      · subst hw0
        let seq : ℕ → ℂ := fun n ↦ Complex.ofReal (1 / ((n : ℝ) + 2))
        have hseq_tend : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
          have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)).congr fun n ↦ by
              simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
          have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
          rw [Complex.ofReal_zero] at h2
          exact h2
        have hseq_eq : ∀ n : ℕ,
            (TauCeti.hardyBackwardShift fa).diskFunction (seq n) = rhs.diskFunction (seq n) := by
          intro n
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          have hlt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
            have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
          have hmem : seq n ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff]; dsimp only [seq]
            rw [Complex.norm_of_nonneg hpos.le]; exact hlt1
          have hne : seq n ≠ 0 := by
            dsimp only [seq]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
          exact hne_zero (seq n) hmem hne
        have hcL : Tendsto (fun n ↦ (TauCeti.hardyBackwardShift fa).diskFunction (seq n)) atTop
            (𝓝 ((TauCeti.hardyBackwardShift fa).diskFunction 0)) :=
          ((TauCeti.hardyBackwardShift fa).analyticOnNhd_diskFunction 0
            (Metric.mem_ball_self zero_lt_one)).continuousAt.tendsto.comp hseq_tend
        have hcR : Tendsto (fun n ↦ rhs.diskFunction (seq n)) atTop (𝓝 (rhs.diskFunction 0)) :=
          (rhs.analyticOnNhd_diskFunction 0
            (Metric.mem_ball_self zero_lt_one)).continuousAt.tendsto.comp hseq_tend
        simp_rw [hseq_eq] at hcL
        exact tendsto_nhds_unique hcL hcR
      · exact hne_zero w hw hw0
    have hval0 := congrArg (fun x : H2 ↦ x.diskFunction 0) h2_eq
    rw [hshift] at hval0
    change TauCeti.hardyBasis.repr fa 1 =
      symbolDiskFun (rationalMultiplier ((ρ : ℂ) * β - σ) 0 β hβ) 0 at hval0
    rw [symbolDiskFun_rationalMultiplier _ _ _ hβ (Metric.mem_ball_self zero_lt_one),
      rationalDiskFun_def] at hval0
    simpa [fa] using hval0
  rw [ha0, ha1]
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  field_simp [hρ_ne]
  ring

private lemma adjoint_sStarB_of_rational
    (b : HInfty) (hb : ‖(b : LinfT)‖ ≤ 1) (hne : IsNonExtremeSymbol b)
    {c γ β : ℂ} (hβ : ‖β‖ < 1)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1, symbolDiskFun b w = rationalDiskFun c γ β w) :
    ∃ (ρ : ℝ) (σ : ℂ),
      0 < ρ ∧
      ‖σ‖ ≤ ρ ∧
      ρ ^ 2 + ‖σ‖ ^ 2 = 1 + ‖β‖ ^ 2 - ‖c‖ ^ 2 - ‖γ‖ ^ 2 ∧
      (ρ : ℂ) * σ = β + star c * γ ∧
      ContinuousLinearMap.adjoint (deBrangesRovnyakShift b hb hne) (sStarBVec b hb hne) =
        (σ / (ρ : ℂ)) • sStarBVec b hb hne := by
  obtain ⟨ρ, σ, hρ, hσ, hsum, hprod, hratio⟩ :=
    rational_mate_ratio_eq b hb hne hβ heq
  refine ⟨ρ, σ, hρ, hσ, hsum, hprod, ?_⟩
  rw [adjoint_sStarB_of_rational_aux b hb hne hβ heq, hratio]

/-- **Theorem 1.1 (`\label{t1.1}`, concavity part)**: For a non-extreme symbol `b` in the unit
ball of `H^∞(𝕋)`, the shift `T = S|_{ℋ(b)}` is concave (`2`-hyperexpansive) if and only if
`b(z) = (c + γ z) / (1 - β z)` on `Metric.ball (0 : ℂ) 1` for some `c, γ, β ∈ ℂ` with
`‖β‖ < 1`. -/
theorem isKHyperexpansive_two_deBrangesRovnyakShift_iff
    (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) :
    IsKHyperexpansive 2 (deBrangesRovnyakShift b hb hne) ↔
      ∃ c γ β : ℂ, ‖β‖ < 1 ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1, symbolDiskFun b w = rationalDiskFun c γ β w := by
  let T := deBrangesRovnyakShift b hb hne
  let sb := sStarBVec b hb hne
  let a := pythagoreanMate b hne
  have ha := pythagoreanMate_spec b hne
  have ha0_pos : 0 < ‖symbolDiskFun a 0‖ ^ (-2 : ℤ) := by
    have h1 : 0 < ‖symbolDiskFun a 0‖ :=
      lt_of_lt_of_le (abs_pos.mpr ha.2.1.ne') (Complex.abs_re_le_norm _)
    positivity
  constructor
  · intro h2
    have hle (h : DeBrangesRovnyakSpace b hb) :
        ‖⟪ContinuousLinearMap.adjoint T sb, h⟫_ℂ‖ ^ 2 ≤ ‖⟪sb, h⟫_ℂ‖ ^ 2 := by
      have hB2 := h2 2 (by norm_num) le_rfl h
      rw [re_inner_hyperexpansiveForm_two_deBrangesRovnyakShift b hb hne h] at hB2
      have hdiff : ‖⟪ContinuousLinearMap.adjoint T sb, h⟫_ℂ‖ ^ 2 - ‖⟪sb, h⟫_ℂ‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hB2 ha0_pos
      linarith
    obtain ⟨lam, _, hlam⟩ := exists_eigenvector_of_rankOne_diff_nonpos
      (ContinuousLinearMap.adjoint T sb) sb hle
    exact exists_rational_of_adjoint_sStarB_eq_smul b hb hne hlam
  · rintro ⟨c, γ, β, hβ, heq⟩
    obtain ⟨ρ, σ, hρ, hσ, _, _, hlam⟩ := adjoint_sStarB_of_rational b hb hne hβ heq
    have hlam_norm : ‖σ / (ρ : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_of_nonneg hρ.le]
      exact (div_le_one hρ).mpr hσ
    intro n hn1 hn2 h
    interval_cases n
    · rw [hyperexpansiveForm_one, neg_apply, inner_neg_right, map_neg,
        re_inner_defectOperator_self,
        show ‖T h‖ ^ 2 - ‖h‖ ^ 2 = RCLike.re ⟪h, defectOperator T h⟫_ℂ from
          (re_inner_defectOperator_self T h).symm,
        defectOperator_deBrangesRovnyakShift_apply b hb hne h]
      change -(RCLike.re ⟪h, (((‖symbolDiskFun a 0‖ ^ (-2 : ℤ) : ℝ) : ℂ) * ⟪sb, h⟫_ℂ) • sb⟫_ℂ) ≤ 0
      rw [inner_smul_right, RCLike.re_to_complex,
        mul_assoc (((‖symbolDiskFun a 0‖ ^ (-2 : ℤ) : ℝ) : ℂ)), Complex.re_ofReal_mul]
      have h1 : (⟪sb, h⟫_ℂ * ⟪h, sb⟫_ℂ).re = ‖⟪sb, h⟫_ℂ‖ ^ 2 := by
        rw [← inner_conj_symm h sb, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h1]
      have hnonneg : 0 ≤ ‖symbolDiskFun a 0‖ ^ (-2 : ℤ) * ‖⟪sb, h⟫_ℂ‖ ^ 2 :=
        mul_nonneg ha0_pos.le (sq_nonneg _)
      linarith
    · rw [re_inner_hyperexpansiveForm_two_deBrangesRovnyakShift b hb hne h]
      change ‖symbolDiskFun a 0‖ ^ (-2 : ℤ) *
        (‖⟪ContinuousLinearMap.adjoint T sb, h⟫_ℂ‖ ^ 2 - ‖⟪sb, h⟫_ℂ‖ ^ 2) ≤ 0
      rw [hlam, inner_smul_left, norm_mul, Complex.norm_conj, mul_pow]
      have hsq_le : ‖σ / (ρ : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (σ / (ρ : ℂ))]
      have hdiff : ‖σ / (ρ : ℂ)‖ ^ 2 * ‖⟪sb, h⟫_ℂ‖ ^ 2 - ‖⟪sb, h⟫_ℂ‖ ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ‖⟪sb, h⟫_ℂ‖]
      exact mul_nonpos_of_nonneg_of_nonpos ha0_pos.le hdiff

/-- **Theorem 1.1 (`\label{t1.1}`, `2`-isometry part, repaired factor of `2` and constant-symbol
case)**: For a non-extreme symbol `b` in the unit ball of `H^∞(𝕋)`, `T = S|_{ℋ(b)}` is a
`2`-isometry if and only if either `b` is constant on `Metric.ball (0 : ℂ) 1` (in which case
`S^* b = 0` and `T` is an isometry) or `b(z) = (c + γ z) / (1 - β z)` on `Metric.ball (0 : ℂ) 1`
for some `c, γ, β ∈ ℂ` with `‖β‖ < 1` and
`1 + ‖β‖^2 - ‖c‖^2 - ‖γ‖^2 = 2 * ‖β + star c * γ‖`. -/
theorem isTwoIsometry_deBrangesRovnyakShift_iff
    (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) :
    IsTwoIsometry (deBrangesRovnyakShift b hb hne) ↔
      (∃ c₀ : ℂ, ∀ w ∈ Metric.ball (0 : ℂ) 1, symbolDiskFun b w = c₀) ∨
      (∃ c γ β : ℂ, ‖β‖ < 1 ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1, symbolDiskFun b w = rationalDiskFun c γ β w) ∧
        1 + ‖β‖ ^ 2 - ‖c‖ ^ 2 - ‖γ‖ ^ 2 = 2 * ‖β + star c * γ‖) := by
  let T := deBrangesRovnyakShift b hb hne
  let sb := sStarBVec b hb hne
  let a := pythagoreanMate b hne
  have ha := pythagoreanMate_spec b hne
  have ha0_pos : 0 < ‖symbolDiskFun a 0‖ ^ (-2 : ℤ) := by
    have h1 : 0 < ‖symbolDiskFun a 0‖ :=
      lt_of_lt_of_le (abs_pos.mpr ha.2.1.ne') (Complex.abs_re_le_norm _)
    positivity
  constructor
  · intro h2iso
    by_cases hsb0 : sb = 0
    · left
      have hall := (norm_sq_sStarBVec_eq_zero_iff b hb hne).mp hsb0
      let c₀ : ℂ := TauCeti.hardyBasis.repr (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)) 0
      refine ⟨c₀, fun w hw ↦ ?_⟩
      rw [symbolDiskFun_def, TauCeti.HardySpace.diskFunction_def, tsum_eq_single 0 fun n hn ↦ ?_]
      · rw [← TauCeti.hardyBasis_repr, pow_zero, mul_one]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [← TauCeti.hardyBasis_repr, hall (k + 1) (by omega), zero_mul]
    · right
      obtain ⟨c, γ, β, hβ, heq⟩ :=
        (isKHyperexpansive_two_deBrangesRovnyakShift_iff b hb hne).mp h2iso.isTwoHyperexpansive
      obtain ⟨ρ, σ, hρ, hσ, hsum, hprod, hlam⟩ := adjoint_sStarB_of_rational b hb hne hβ heq
      refine ⟨c, γ, β, hβ, heq, ?_⟩
      have hB2_sb : RCLike.re ⟪sb, hyperexpansiveForm 2 T sb⟫_ℂ = 0 := by
        rw [hyperexpansiveForm_two, show (ContinuousLinearMap.id ℂ _ -
          (2 : ℂ) • (ContinuousLinearMap.adjoint T ∘L T) +
          (ContinuousLinearMap.adjoint (T ^ 2) ∘L (T ^ 2))) = 0 from h2iso,
          zero_apply, inner_zero_right, map_zero]
      rw [re_inner_hyperexpansiveForm_two_deBrangesRovnyakShift b hb hne sb, hlam,
        inner_smul_left, norm_mul, Complex.norm_conj, mul_pow] at hB2_sb
      have hdiff0 : ‖σ / (ρ : ℂ)‖ ^ 2 * ‖⟪sb, sb⟫_ℂ‖ ^ 2 - ‖⟪sb, sb⟫_ℂ‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hB2_sb).resolve_left ha0_pos.ne'
      have hsb_pos : 0 < ‖⟪sb, sb⟫_ℂ‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _)]
        exact sq_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hsb0))
      have hrat1 : ‖σ / (ρ : ℂ)‖ ^ 2 = 1 := by nlinarith
      rw [norm_div, Complex.norm_of_nonneg hρ.le, div_pow] at hrat1
      have hσ_eq_ρ : ‖σ‖ ^ 2 = ρ ^ 2 := (div_eq_one_iff_eq (pow_ne_zero 2 hρ.ne')).mp hrat1
      have hQ_norm : ‖β + star c * γ‖ = ρ * ‖σ‖ := by
        rw [← hprod, norm_mul, Complex.norm_of_nonneg hρ.le]
      rw [← hsum, hQ_norm, hσ_eq_ρ]
      have hσ_nonneg : 0 ≤ ‖σ‖ := norm_nonneg σ
      have hσ_eq : ‖σ‖ = ρ := (sq_eq_sq₀ hσ_nonneg hρ.le).mp hσ_eq_ρ
      rw [hσ_eq]; ring
  · rintro (⟨c₀, hconst⟩ | ⟨c, γ, β, hβ, heq, h2iso_cond⟩)
    · have hb_eq : (b : LinfT) = algebraMap ℂ LinfT c₀ :=
        TauCeti.eq_of_eqOn_diskFunction_toeplitz b.property
          (Subalgebra.algebraMap_mem _ c₀) fun w hw ↦ by
            rw [← symbolDiskFun_def, hconst w hw, TauCeti.toeplitz_algebraMap,
              smul_apply, ContinuousLinearMap.id_apply,
              TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
              pow_zero, mul_one]
      have hsb0 : sb = 0 := by
        apply DeBrangesRovnyakSpace.ext
        change TauCeti.hardyBackwardShift (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)) = 0
        rw [hb_eq, TauCeti.toeplitz_algebraMap, smul_apply,
          ContinuousLinearMap.id_apply, map_smul,
          TauCeti.hardyBackwardShift_hardyBasis_zero, smul_zero]
      have hiso : ∀ y : DeBrangesRovnyakSpace b hb, ‖T y‖ ^ 2 = ‖y‖ ^ 2 := by
        intro y
        have hd := congrArg (fun z : DeBrangesRovnyakSpace b hb ↦ RCLike.re ⟪y, z⟫_ℂ)
          (defectOperator_deBrangesRovnyakShift_apply b hb hne y)
        rw [re_inner_defectOperator_self] at hd
        change ‖T y‖ ^ 2 - ‖y‖ ^ 2 =
          RCLike.re ⟪y, (((‖symbolDiskFun a 0‖ ^ (-2 : ℤ) : ℝ) : ℂ) * ⟪sb, y⟫_ℂ) • sb⟫_ℂ at hd
        rw [hsb0, smul_zero, inner_zero_right, map_zero] at hd
        linarith
      refine (isTwoIsometry_iff_norm_sq T).mpr fun x ↦ ?_
      have h2 : ‖(T ^ 2) x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [pow_two T, mul_apply_eq_comp, hiso (T x), hiso x]
      linarith [hiso x]
    · obtain ⟨ρ, σ, hρ, hσ, hsum, hprod, hlam⟩ := adjoint_sStarB_of_rational b hb hne hβ heq
      have hQ_norm : ρ * ‖σ‖ = ‖β + star c * γ‖ := by
        rw [← hprod, norm_mul, Complex.norm_of_nonneg hρ.le]
      have hdiff_sq : (ρ - ‖σ‖) ^ 2 = 0 := by nlinarith
      have hσ_eq_ρ : ‖σ‖ = ρ := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq) |>.symm
      have hrat1 : ‖σ / (ρ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_of_nonneg hρ.le, hσ_eq_ρ, div_self hρ.ne']
      refine (isTwoIsometry_iff_norm_sq T).mpr fun x ↦ ?_
      have h0 : RCLike.re ⟪x, hyperexpansiveForm 2 T x⟫_ℂ = 0 := by
        rw [re_inner_hyperexpansiveForm_two_deBrangesRovnyakShift b hb hne x, hlam,
          inner_smul_left, norm_mul, Complex.norm_conj, hrat1, one_mul, sub_self, mul_zero]
      rw [re_inner_hyperexpansiveForm_self, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at h0
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        pow_one, Nat.choose_one_right, Nat.choose_self] at h0
      norm_num at h0
      linarith

/-- **Proposition 3.1 (geometric-ratio formula, lines 397–398)**: When
`b(z) = (c + γ z) / (1 - β z)` on `Metric.ball (0 : ℂ) 1` with `‖β‖ < 1`, for every `n ≥ 2` and
`h ∈ ℋ(b)`,
`Re ⟪h, B_n(T) h⟫_b = (1 - ‖β - a'(0) / a(0)‖^2)^(n - 2) * Re ⟪h, B_2(T) h⟫_b`,
where `a'(0) = \hat{a}(1)`. -/
theorem re_inner_hyperexpansiveForm_deBrangesRovnyakShift_eq_geometric
    (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) {c γ β : ℂ} (hβ : ‖β‖ < 1)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1, symbolDiskFun b w = rationalDiskFun c γ β w)
    (n : ℕ) (hn : 2 ≤ n) (h : DeBrangesRovnyakSpace b hb) :
    let a := pythagoreanMate b hne
    let a1 : ℂ := TauCeti.hardyBasis.repr (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)) 1
    RCLike.re ⟪h, hyperexpansiveForm n (deBrangesRovnyakShift b hb hne) h⟫_ℂ =
      (1 - ‖β - a1 / symbolDiskFun a 0‖ ^ 2) ^ (n - 2) *
        RCLike.re ⟪h, hyperexpansiveForm 2 (deBrangesRovnyakShift b hb hne) h⟫_ℂ := by
  dsimp only
  let T := deBrangesRovnyakShift b hb hne
  let sb := sStarBVec b hb hne
  let a := pythagoreanMate b hne
  let a1 : ℂ := TauCeti.hardyBasis.repr (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)) 1
  let lam : ℂ := β - a1 / symbolDiskFun a 0
  have hlam : ContinuousLinearMap.adjoint T sb = lam • sb :=
    adjoint_sStarB_of_rational_aux b hb hne hβ heq
  let c0 : ℝ := ‖symbolDiskFun a 0‖ ^ (-2 : ℤ)
  have hB2_gen (x : DeBrangesRovnyakSpace b hb) :
      RCLike.re ⟪x, hyperexpansiveForm 2 T x⟫_ℂ =
        c0 * (‖lam‖ ^ 2 - 1) * ‖⟪sb, x⟫_ℂ‖ ^ 2 := by
    rw [re_inner_hyperexpansiveForm_two_deBrangesRovnyakShift b hb hne x, hlam,
      inner_smul_left, norm_mul, Complex.norm_conj, mul_pow]
    dsimp only [c0]
    ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  induction k generalizing h with
  | zero => simp
  | succ m ih =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, inner_hyperexpansiveForm_succ,
      map_sub, ih h (by omega), ih (T h) (by omega), hB2_gen h, hB2_gen (T h),
      ← ContinuousLinearMap.adjoint_inner_left, hlam, inner_smul_left,
      norm_mul, Complex.norm_conj, mul_pow, pow_succ']
    ring

/-- **Proposition 3.1 (`\label{T1}`)**: For a non-extreme symbol `b` in the unit ball of
`H^∞(𝕋)`, the restriction `T = S|_{ℋ(b)}` is completely hyperexpansive if and only if
`b(z) = (c + γ z) / (1 - β z)` on `Metric.ball (0 : ℂ) 1` for some `c, γ, β ∈ ℂ` with
`‖β‖ < 1`. -/
theorem isCompletelyHyperexpansive_deBrangesRovnyakShift_iff
    (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol b) :
    IsCompletelyHyperexpansive (deBrangesRovnyakShift b hb hne) ↔
      ∃ c γ β : ℂ, ‖β‖ < 1 ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1, symbolDiskFun b w = rationalDiskFun c γ β w := by
  constructor
  · intro hche
    exact (isKHyperexpansive_two_deBrangesRovnyakShift_iff b hb hne).mp (hche.isKHyperexpansive 2)
  · rintro ⟨c, γ, β, hβ, heq⟩
    have h2 := (isKHyperexpansive_two_deBrangesRovnyakShift_iff b hb hne).mpr ⟨c, γ, β, hβ, heq⟩
    obtain ⟨ρ, σ, hρ, hσ, _, _, hratio⟩ := rational_mate_ratio_eq b hb hne hβ heq
    let a := pythagoreanMate b hne
    let a1 : ℂ := TauCeti.hardyBasis.repr (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)) 1
    have hlam_le : ‖β - a1 / symbolDiskFun a 0‖ ≤ 1 := by
      rw [hratio, norm_div, Complex.norm_of_nonneg hρ.le]
      exact (div_le_one hρ).mpr hσ
    have hr_nonneg : 0 ≤ 1 - ‖β - a1 / symbolDiskFun a 0‖ ^ 2 := by
      nlinarith [norm_nonneg (β - a1 / symbolDiskFun a 0)]
    exact isCompletelyHyperexpansive_of_hyperexpansiveForm_two_and_ratio h2 hr_nonneg
      fun n hn h ↦ re_inner_hyperexpansiveForm_deBrangesRovnyakShift_eq_geometric
        b hb hne hβ heq n hn h

end Theorem1_1_And_Proposition3_1

end Papers.arxiv_2405_14694

