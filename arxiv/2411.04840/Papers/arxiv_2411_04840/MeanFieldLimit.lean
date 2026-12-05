module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federica Ferrarese, Claudia Totzeck,
   "Localized KBO with genetic dynamics for multi-modal optimization", arXiv:2411.04840,
   https://arxiv.org/abs/2411.04840. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2411_04840.DiffusionAndInteractions

import Mathlib.Analysis.Calculus.Taylor

/-!
# Topological Radius, Grazing Collision Limit, and Mean-Field Fokker-Planck Operators

Lean 4 formalization of Section 3 (`\label{sec:mean field}`,
`\eqref{eq:radius}`--`\eqref{eq:mean_leaders}`, lines 215--279) of Federica Ferrarese and
Claudia Totzeck, *Localized KBO with genetic dynamics for multi-modal optimization*
(`arXiv:2411.04840v1`), inside `namespace Papers.arxiv_2411_04840` on
`EuclideanSpace ℝ (Fin d)`:
1. **Topological ball & variational radius (`\eqref{eq:radius}`)**: `topologicalLeaderMass`,
   `topologicalRadius`, nonnegativity, monotonicity in radius and target mass $\rho^*$, strict
   sub-threshold mass below $r^*(x, t)$, and closed-ball mass attainment at $r^*(x, t)$.
2. **Local leader mass & center of mass (`\eqref{eq:mean_leaders}`)**: `localLeaderMass`,
   `localLeaderMean`, and the centered drift moment identity
   `localLeaderMean_sub_smul_localLeaderMass`.
3. **Grazing collision scaling & displacement (`\eqref{eq:scaling}`, `\eqref{eq:bin_scaled}`)**:
   `grazingDisplacement`, follower/leader regime formulas, and the $O(\sqrt{\varepsilon})$ norm
   bound for $\varepsilon \in [0, 1]$.
4. **Second-order Taylor expansion, remainder decay, and second-moment diffusion identity
   (`\eqref{eq:remainder}`, `\eqref{eq:weak_formulation_foll}`)**: `taylorSecondOrder`,
   `taylorRemainder`, the $C^3$ cubic remainder bound `abs_taylorRemainder_le`, the grazing
   collision remainder limit $\varepsilon^{-1}\mathcal{R}(\varepsilon) \to 0$ as
   $\varepsilon \to 0^+$, basis second-moment diffusion trace identities for `isotropicDiffusion`
   and `anisotropicDiffusion`, and `weakGrazingIntegrand`.
5. **Strong-form Fokker-Planck / transport operators (`\eqref{eq:boltz_strong_lead_foll}`)**:
   `spatialDiv`, `followerFokkerPlanckRhs`, `leaderTransportRhs`, linearity, and equilibrium /
   zero-flux identities.

## Main declarations

- `Papers.arxiv_2411_04840.topologicalLeaderMass`, `topologicalRadius`,
  `topologicalLeaderMass_mono`, `topologicalRadius_nonneg`, `topologicalRadius_mono_rho`,
  `topologicalLeaderMass_lt_of_lt_topologicalRadius`,
  `le_closedBall_integral_topologicalRadius`.
- `Papers.arxiv_2411_04840.localLeaderMass`, `localLeaderMean`,
  `localLeaderMean_sub_smul_localLeaderMass`.
- `Papers.arxiv_2411_04840.grazingDisplacement`, `grazingDisplacement_eq_linear_comb`,
  `grazingDisplacement_false_true`, `grazingDisplacement_false_false`, `grazingDisplacement_true`,
  `norm_grazingDisplacement_le`.
- `Papers.arxiv_2411_04840.taylorSecondOrder`, `taylorRemainder`, `abs_taylorRemainder_le`,
  `tendsto_inv_mul_taylorRemainder_grazingDisplacement`, `onesVec`,
  `sum_basis_bilinear_isotropicDiffusion`, `sum_basis_bilinear_anisotropicDiffusion`,
  `sum_basis_inner_isotropicDiffusion_eq`, `sum_basis_inner_anisotropicDiffusion_eq`,
  `weakGrazingIntegrand`.
- `Papers.arxiv_2411_04840.spatialDiv`, `followerFokkerPlanckRhs`, `leaderTransportRhs`,
  `followerFokkerPlanckRhs_add`, `followerFokkerPlanckRhs_smul`,
  `leaderTransportRhs_add`, `leaderTransportRhs_smul`,
  `leaderTransportRhs_eq_zero_of_xHat_eq_and_density_eq_zero`.

## Source correspondence

Anchored to `arxiv_FF_CT.tex`:
- Section 3 (`\eqref{eq:radius}`, lines 216--220): `topologicalLeaderMass`, `topologicalRadius`,
  `le_closedBall_integral_topologicalRadius`.
- Section 3 (`\eqref{eq:scaling}`, `\eqref{eq:bin_scaled}`, lines 233--241):
  `grazingDisplacement`, `grazingDisplacement_eq_linear_comb`, `norm_grazingDisplacement_le`.
- Section 3 (`\eqref{eq:remainder}`, `\eqref{eq:weak_formulation_foll}`, lines 242--265):
  `taylorSecondOrder`, `taylorRemainder`, `abs_taylorRemainder_le`,
  `tendsto_inv_mul_taylorRemainder_grazingDisplacement`,
  `sum_basis_inner_isotropicDiffusion_eq`, `sum_basis_inner_anisotropicDiffusion_eq`,
  `weakGrazingIntegrand`.
- Section 3 (`\eqref{eq:boltz_strong_lead_foll}`, `\eqref{eq:mean_leaders}`, lines 267--278):
  `spatialDiv`, `followerFokkerPlanckRhs`, `leaderTransportRhs`, `localLeaderMass`,
  `localLeaderMean`, `localLeaderMean_sub_smul_localLeaderMass`.
-/

@[expose] public section

namespace Papers.arxiv_2411_04840

open Filter Function MeasureTheory Set WithLp
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Topological Ball & Variational Radius (`\eqref{eq:radius}`) -/
section TopologicalRadius
variable {d : ℕ}

/-- Leader mass $\int_{B_r(x)} f_1(\tilde{x})\,d\tilde{x}$ inside the open ball of radius `r`
centered at `x`. -/
noncomputable def topologicalLeaderMass (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  ∫ y in Metric.ball x r, f₁ y

lemma topologicalLeaderMass_def (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    topologicalLeaderMass f₁ x r = ∫ y in Metric.ball x r, f₁ y := rfl

/-- Variational topological interaction radius
$r^*(x) = \inf \{r > 0 : \int_{B_r(x)} f_1(\tilde{x})\,d\tilde{x} \ge \rho^*\}$
from `\eqref{eq:radius}`. -/
noncomputable def topologicalRadius (f₁ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ_star : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ρ_star ≤ topologicalLeaderMass f₁ x r}

lemma topologicalRadius_def (f₁ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ_star : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    topologicalRadius f₁ ρ_star x =
      sInf {r : ℝ | 0 < r ∧ ρ_star ≤ topologicalLeaderMass f₁ x r} := rfl

/-- Nonnegativity of `topologicalLeaderMass` when `f₁` is pointwise nonnegative. -/
theorem topologicalLeaderMass_nonneg {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : ∀ y, 0 ≤ f₁ y)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : 0 ≤ topologicalLeaderMass f₁ x r :=
  setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ ↦ hf₁ y

/-- For `r ≤ 0`, `Metric.ball x r = ∅`, so `topologicalLeaderMass f₁ x r = 0`. -/
theorem topologicalLeaderMass_of_nonpos (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : r ≤ 0) :
    topologicalLeaderMass f₁ x r = 0 := by
  rw [topologicalLeaderMass_def, Metric.ball_eq_empty.mpr hr, setIntegral_empty]

/-- Monotonicity of `topologicalLeaderMass` in the radius `r` for nonnegative integrable `f₁`. -/
theorem topologicalLeaderMass_mono {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : ∀ y, 0 ≤ f₁ y)
    (hf₁_int : Integrable f₁) (x : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    topologicalLeaderMass f₁ x r₁ ≤ topologicalLeaderMass f₁ x r₂ :=
  setIntegral_mono_set hf₁_int.integrableOn (Eventually.of_forall hf₁)
    (Eventually.of_forall fun _ h ↦ Metric.ball_subset_ball hr h)

/-- `topologicalRadius` is always nonnegative (`0 ≤ r*(x)`). -/
theorem topologicalRadius_nonneg (f₁ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ_star : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ topologicalRadius f₁ ρ_star x :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Monotonicity of `topologicalRadius` in the target topological mass `ρ_star`. -/
theorem topologicalRadius_mono_rho {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (hne : {r : ℝ | 0 < r ∧ ρ₂ ≤ topologicalLeaderMass f₁ x r}.Nonempty) :
    topologicalRadius f₁ ρ₁ x ≤ topologicalRadius f₁ ρ₂ x :=
  csInf_le_csInf ⟨0, fun _ hr ↦ hr.1.le⟩ hne fun _ ⟨hr, hmass⟩ ↦ ⟨hr, hρ.trans hmass⟩

/-- Minimality of `topologicalRadius`: any positive radius `r < topologicalRadius f₁ ρ_star x` has
strictly sub-threshold leader mass `< ρ_star`. -/
theorem topologicalLeaderMass_lt_of_lt_topologicalRadius {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ_star : ℝ} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hlt : r < topologicalRadius f₁ ρ_star x) :
    topologicalLeaderMass f₁ x r < ρ_star := by
  by_contra! hle
  set S : Set ℝ := {s : ℝ | 0 < s ∧ ρ_star ≤ topologicalLeaderMass f₁ x s}
  have hbdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.le⟩
  exact (csInf_le hbdd (⟨hr, hle⟩ : r ∈ S)).not_gt hlt

private lemma densityMeasure_real_eq_setIntegral {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : ∀ y, 0 ≤ f₁ y) (hf₁_int : Integrable f₁) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) :
    (densityMeasure f₁).real S = ∫ y in S, f₁ y := by
  rw [Measure.real, densityMeasure_def, withDensity_apply _ hS,
    integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem hS fun y _ ↦ hf₁ y)
      hf₁_int.aestronglyMeasurable.restrict]

/-- **Closed-ball threshold attainment at `topologicalRadius`**: when the admissible radius set
`{r > 0 | ρ_star ≤ topologicalLeaderMass f₁ x r}` is nonempty and `f₁ ≥ 0` is integrable, the
closed ball of radius `r_star = topologicalRadius f₁ ρ_star x` captures mass at least `ρ_star`. -/
theorem le_closedBall_integral_topologicalRadius {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ_star : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hne : {r : ℝ | 0 < r ∧ ρ_star ≤ topologicalLeaderMass f₁ x r}.Nonempty)
    (hf₁ : ∀ y, 0 ≤ f₁ y) (hf₁_int : Integrable f₁) :
    ρ_star ≤ ∫ y in Metric.closedBall x (topologicalRadius f₁ ρ_star x), f₁ y := by
  set r_star := topologicalRadius f₁ ρ_star x
  set S := {r : ℝ | 0 < r ∧ ρ_star ≤ topologicalLeaderMass f₁ x r}
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ Metric.ball x (r_star + 1 / ((n : ℝ) + 1))
  have hB_anti : Antitone B := fun m n hmn ↦ Metric.ball_subset_ball <| by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    gcongr
  have hB_iInter : (⋂ n : ℕ, B n) = Metric.closedBall x r_star := by
    ext y
    simp only [mem_iInter, B, Metric.mem_ball, Metric.mem_closedBall]
    refine ⟨fun h ↦ ?_, fun h n ↦ lt_of_le_of_lt h (lt_add_of_pos_right r_star (by positivity))⟩
    have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun n : ℕ ↦ r_star + 1 / ((n : ℝ) + 1)) atTop (nhds r_star) := by
      have h1 : Tendsto (fun n : ℕ ↦ r_star + 1 / ((n : ℝ) + 1)) atTop (nhds (r_star + 0)) :=
        tendsto_const_nhds.add hzero
      rwa [add_zero] at h1
    exact ge_of_tendsto' hlim fun n ↦ (h n).le
  have hfin : densityMeasure f₁ Set.univ ≠ ⊤ :=
    densityMeasure_ne_top_of_integrableOn hf₁_int.integrableOn
  have hmeas_tendsto :
      Tendsto (fun n : ℕ ↦ densityMeasure f₁ (B n)) atTop
        (nhds (densityMeasure f₁ (Metric.closedBall x r_star))) := by
    rw [← hB_iInter]
    exact tendsto_measure_iInter_atTop
      (fun n ↦ Metric.isOpen_ball.nullMeasurableSet) hB_anti
      ⟨0, ((measure_mono (subset_univ _)).trans_lt hfin.lt_top).ne⟩
  have hreal_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ y in B n, f₁ y) atTop
        (nhds (∫ y in Metric.closedBall x r_star, f₁ y)) := by
    have hBn : ∀ n : ℕ, ∫ y in B n, f₁ y = (densityMeasure f₁).real (B n) := fun n ↦
      (densityMeasure_real_eq_setIntegral hf₁ hf₁_int Metric.isOpen_ball.measurableSet).symm
    simp_rw [hBn]
    rw [← densityMeasure_real_eq_setIntegral hf₁ hf₁_int Metric.isClosed_closedBall.measurableSet]
    exact (ENNReal.tendsto_toReal
      ((measure_mono (subset_univ _)).trans_lt hfin.lt_top).ne).comp hmeas_tendsto
  refine ge_of_tendsto' hreal_tendsto fun n ↦ ?_
  have hlt : sInf S < r_star + 1 / ((n : ℝ) + 1) :=
    lt_add_of_pos_right r_star (by positivity)
  obtain ⟨r, hrS, hr_lt⟩ := exists_lt_of_csInf_lt hne hlt
  exact hrS.2.trans (topologicalLeaderMass_mono hf₁ hf₁_int x hr_lt.le)
end TopologicalRadius

/-! ### 2. Local Leader Mass & Center of Mass (`\eqref{eq:mean_leaders}`) -/
section LocalLeaderMoments
variable {d : ℕ}

/-- Local leader density $\rho_1^*(x) = \int_{B_{r^*(x)}(x)} f_1(\tilde{x})\,d\tilde{x}$ inside
the topological ball (`\eqref{eq:mean_leaders}`). -/
noncomputable def localLeaderMass (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (r_star : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in Metric.ball x (r_star x), f₁ y

lemma localLeaderMass_def (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (r_star : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localLeaderMass f₁ r_star x = ∫ y in Metric.ball x (r_star x), f₁ y := rfl

/-- `localLeaderMass` equals `topologicalLeaderMass` evaluated at `r_star x`. -/
theorem localLeaderMass_eq_topologicalLeaderMass (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (r_star : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localLeaderMass f₁ r_star x = topologicalLeaderMass f₁ x (r_star x) := rfl

/-- Local leader first moment / unnormalized center of mass
$m_1^*(x) = \int_{B_{r^*(x)}(x)} f_1(\tilde{x})\,\tilde{x}\,d\tilde{x}$
(`\eqref{eq:mean_leaders}`). -/
noncomputable def localLeaderMean (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (r_star : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ y in Metric.ball x (r_star x), f₁ y • y

lemma localLeaderMean_def (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (r_star : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localLeaderMean f₁ r_star x = ∫ y in Metric.ball x (r_star x), f₁ y • y := rfl

/-- Centered leader drift vector identity:
$m_1^*(x) - \rho_1^*(x) x = \int_{B_{r^*(x)}(x)} f_1(\tilde{x})(\tilde{x} - x)\,d\tilde{x}$. -/
theorem localLeaderMean_sub_smul_localLeaderMass {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {r_star : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf_mass : IntegrableOn f₁ (Metric.ball x (r_star x)))
    (hf_mean : IntegrableOn (fun y ↦ f₁ y • y) (Metric.ball x (r_star x))) :
    localLeaderMean f₁ r_star x - localLeaderMass f₁ r_star x • x =
      ∫ y in Metric.ball x (r_star x), f₁ y • (y - x) := by
  simp_rw [smul_sub]
  rw [integral_sub hf_mean (hf_mass.smul_const x), ← localLeaderMean_def,
    integral_smul_const, localLeaderMass_def]

/-- When `r_star x ≤ 0`, the topological ball is empty and
$m_1^*(x) - \rho_1^*(x) x = 0$. -/
theorem localLeaderMean_sub_smul_localLeaderMass_of_nonpos (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    {r_star : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hr : r_star x ≤ 0) :
    localLeaderMean f₁ r_star x - localLeaderMass f₁ r_star x • x = 0 := by
  rw [localLeaderMean_def, localLeaderMass_def, Metric.ball_eq_empty.mpr hr,
    setIntegral_empty, setIntegral_empty, zero_smul, sub_zero]
end LocalLeaderMoments

/-! ### 3. Grazing Collision Scaling and Displacement (`\eqref{eq:scaling}`) -/
section GrazingScaling
variable {d : ℕ} (ε ν_F ν_L σ_F : ℝ)
  (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (x x_star ξ : EuclideanSpace ℝ (Fin d))

/-- Grazing-collision scaled binary displacement $x' - x$ under
$(\nu_F, \nu_L, \sigma_F) \mapsto (\varepsilon \nu_F, \varepsilon \nu_L,
\sqrt{\varepsilon}\sigma_F)$ from `\eqref{eq:scaling}`--`\eqref{eq:bin_scaled}`. -/
noncomputable def grazingDisplacement (b b_star : Bool) : EuclideanSpace ℝ (Fin d) :=
  (localizedBinaryUpdate (ε * ν_F) (ε * ν_L) (Real.sqrt ε * σ_F) D xHat (fun _ ↦ Set.univ)
    x x_star ξ b b_star).1 - x

lemma grazingDisplacement_def (b b_star : Bool) :
    grazingDisplacement ε ν_F ν_L σ_F D xHat x x_star ξ b b_star =
      (localizedBinaryUpdate (ε * ν_F) (ε * ν_L) (Real.sqrt ε * σ_F) D xHat (fun _ ↦ Set.univ)
        x x_star ξ b b_star).1 - x := rfl

/-- Explicit label-weighted expansion `\eqref{eq:bin_scaled}` of `grazingDisplacement`. -/
theorem grazingDisplacement_eq_linear_comb (b b_star : Bool) :
    grazingDisplacement ε ν_F ν_L σ_F D xHat x x_star ξ b b_star =
      (labelVal b_star * (1 - labelVal b)) •
          ((ε * ν_F) • (x_star - x) + (Real.sqrt ε * σ_F) • D x ξ) +
        labelVal b • ((ε * ν_L) • (xHat x - x)) := by
  rw [grazingDisplacement_def, localizedBinaryUpdate_def, indicator_univ]
  dsimp only
  rw [add_assoc]
  exact add_sub_cancel_left x _

/-- Follower-leader regime (`b = false`, `b_star = true`) for `grazingDisplacement`. -/
@[simp, grind =] theorem grazingDisplacement_false_true :
    grazingDisplacement ε ν_F ν_L σ_F D xHat x x_star ξ false true =
      ε • ν_F • (x_star - x) + Real.sqrt ε • σ_F • D x ξ := by
  simp [grazingDisplacement_def, mul_smul]

/-- Follower-follower regime (`b = false`, `b_star = false`) has zero grazing displacement. -/
@[simp, grind =] theorem grazingDisplacement_false_false :
    grazingDisplacement ε ν_F ν_L σ_F D xHat x x_star ξ false false = 0 := by
  simp [grazingDisplacement_def]

/-- Leader regime (`b = true`) for `grazingDisplacement`. -/
@[simp, grind =] theorem grazingDisplacement_true (b_star : Bool) :
    grazingDisplacement ε ν_F ν_L σ_F D xHat x x_star ξ true b_star =
      ε • ν_L • (xHat x - x) := by
  simp [grazingDisplacement_def, mul_smul]

/-- Uniform $O(\sqrt{\varepsilon})$ norm bound on `grazingDisplacement` for `0 ≤ ε ≤ 1`. -/
theorem norm_grazingDisplacement_le {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (b b_star : Bool) :
    ‖grazingDisplacement ε ν_F ν_L σ_F D xHat x x_star ξ b b_star‖ ≤
      (|ν_F| * ‖x_star - x‖ + |σ_F| * ‖D x ξ‖ + |ν_L| * ‖xHat x - x‖) * Real.sqrt ε := by
  have hsq_le : ε ≤ Real.sqrt ε := by
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε₀).symm
      _ ≤ 1 * Real.sqrt ε :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hε₁) (Real.sqrt_nonneg ε)
      _ = Real.sqrt ε := one_mul _
  have h_nonneg : 0 ≤ |ν_F| * ‖x_star - x‖ + |σ_F| * ‖D x ξ‖ + |ν_L| * ‖xHat x - x‖ := by
    positivity
  cases b <;> cases b_star
  · rw [grazingDisplacement_false_false, norm_zero]
    exact mul_nonneg h_nonneg (Real.sqrt_nonneg ε)
  · rw [grazingDisplacement_false_true]
    calc ‖ε • ν_F • (x_star - x) + Real.sqrt ε • σ_F • D x ξ‖
        ≤ ‖ε • ν_F • (x_star - x)‖ + ‖Real.sqrt ε • σ_F • D x ξ‖ := norm_add_le _ _
      _ = ε * (|ν_F| * ‖x_star - x‖) + Real.sqrt ε * (|σ_F| * ‖D x ξ‖) := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε₀,
          abs_of_nonneg (Real.sqrt_nonneg ε)]
      _ ≤ Real.sqrt ε * (|ν_F| * ‖x_star - x‖) + Real.sqrt ε * (|σ_F| * ‖D x ξ‖) +
            Real.sqrt ε * (|ν_L| * ‖xHat x - x‖) := by
        nlinarith [mul_nonneg (abs_nonneg ν_F) (norm_nonneg (x_star - x)),
          mul_nonneg (Real.sqrt_nonneg ε) (mul_nonneg (abs_nonneg ν_L) (norm_nonneg (xHat x - x)))]
      _ = (|ν_F| * ‖x_star - x‖ + |σ_F| * ‖D x ξ‖ + |ν_L| * ‖xHat x - x‖) * Real.sqrt ε := by ring
  · rw [grazingDisplacement_true]
    calc ‖ε • ν_L • (xHat x - x)‖
        = ε * (|ν_L| * ‖xHat x - x‖) := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε₀]
      _ ≤ Real.sqrt ε * (|ν_L| * ‖xHat x - x‖) :=
        mul_le_mul_of_nonneg_right hsq_le (by positivity)
      _ ≤ (|ν_F| * ‖x_star - x‖ + |σ_F| * ‖D x ξ‖ + |ν_L| * ‖xHat x - x‖) * Real.sqrt ε := by
        nlinarith [Real.sqrt_nonneg ε, mul_nonneg (abs_nonneg ν_F) (norm_nonneg (x_star - x)),
          mul_nonneg (abs_nonneg σ_F) (norm_nonneg (D x ξ))]
  · rw [grazingDisplacement_true]
    calc ‖ε • ν_L • (xHat x - x)‖
        = ε * (|ν_L| * ‖xHat x - x‖) := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε₀]
      _ ≤ Real.sqrt ε * (|ν_L| * ‖xHat x - x‖) :=
        mul_le_mul_of_nonneg_right hsq_le (by positivity)
      _ ≤ (|ν_F| * ‖x_star - x‖ + |σ_F| * ‖D x ξ‖ + |ν_L| * ‖xHat x - x‖) * Real.sqrt ε := by
        nlinarith [Real.sqrt_nonneg ε, mul_nonneg (abs_nonneg ν_F) (norm_nonneg (x_star - x)),
          mul_nonneg (abs_nonneg σ_F) (norm_nonneg (D x ξ))]
end GrazingScaling

/-! ### 4. Second-Order Taylor Expansion, Remainder Decay, and Second-Moment Identity -/
section TaylorAndMoments
variable {d : ℕ}

/-- First-plus-second-order Taylor polynomial increment
$\nabla_x \phi(x) \cdot \delta + \frac{1}{2} \delta^T \mathcal{H}_x \phi(x) \delta$. -/
noncomputable def taylorSecondOrder (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x δ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ φ x δ + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) x δ δ

lemma taylorSecondOrder_def (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x δ : EuclideanSpace ℝ (Fin d)) :
    taylorSecondOrder φ x δ = fderiv ℝ φ x δ + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) x δ δ := rfl

/-- Second-order Taylor remainder
$\phi(x + \delta) - \phi(x) - \nabla_x \phi(x) \cdot \delta
 - \frac{1}{2} \delta^T \mathcal{H}_x \phi(x) \delta$. -/
noncomputable def taylorRemainder (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x δ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ (x + δ) - φ x - taylorSecondOrder φ x δ

lemma taylorRemainder_def (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x δ : EuclideanSpace ℝ (Fin d)) :
    taylorRemainder φ x δ = φ (x + δ) - φ x - taylorSecondOrder φ x δ := rfl

private lemma iteratedDeriv_comp_add_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 3 φ)
    (x δ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (hn : n ≤ 3) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ φ (x + s • δ)) t =
      iteratedFDeriv ℝ n φ (x + t • δ) (fun _ ↦ δ) := by
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ φ (x + z)
  let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := (ContinuousLinearMap.id ℝ ℝ).smulRight δ
  have hh : ContDiff ℝ n h :=
    (hφ.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hn))).comp
      (contDiff_const.add contDiff_id)
  have hcomp := A.iteratedFDeriv_comp_right hh t (i := n) le_rfl
  have hfg : (fun s : ℝ ↦ φ (x + s • δ)) = h ∘ A := by ext s; simp [h, A]
  rw [iteratedDeriv_eq_iteratedFDeriv, hfg, hcomp]
  simp [h, A, iteratedFDeriv_comp_add_left]

/-- **Cubic remainder bound for `C^3` test functions**: if `φ` is `C^3` and `‖D^3 φ(z)‖ ≤ M₃` on
`Metric.closedBall x ‖δ‖`, then `|taylorRemainder φ x δ| ≤ (M₃ / 6) * ‖δ‖ ^ 3`. -/
theorem abs_taylorRemainder_le {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 3 φ)
    (x δ : EuclideanSpace ℝ (Fin d)) {M₃ : ℝ}
    (hM : ∀ z ∈ Metric.closedBall x ‖δ‖, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ M₃) :
    |taylorRemainder φ x δ| ≤ (M₃ / 6) * ‖δ‖ ^ 3 := by
  let g : ℝ → ℝ := fun t ↦ φ (x + t • δ)
  have hg : ContDiff ℝ (2 + 1) g :=
    hφ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hg_on : ContDiffOn ℝ (2 + 1) g (uIcc (0 : ℝ) 1) := hg.contDiffOn
  obtain ⟨t, ht, hlag⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := (0 : ℝ)) (x := 1) (n := 2)
      zero_ne_one hg_on
  rw [uIcc_of_le zero_le_one] at hlag
  rw [uIoo_of_lt zero_lt_one] at ht
  have heval : g 1 - taylorWithinEval g 2 (Icc 0 1) 0 1 = taylorRemainder φ x δ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    have hd0 : iteratedDerivWithin 0 g (Icc 0 1) 0 = φ x := by
      simp [iteratedDerivWithin_zero, g]
    have hd1 : iteratedDerivWithin 1 g (Icc 0 1) 0 = fderiv ℝ φ x δ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hg.of_le (by decide)).contDiffAt (left_mem_Icc.mpr zero_le_one),
        iteratedDeriv_comp_add_smul hφ x δ 1 (by decide) 0]
      simp [iteratedFDeriv_one_apply]
    have hd2 : iteratedDerivWithin 2 g (Icc 0 1) 0 = fderiv ℝ (fderiv ℝ φ) x δ δ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hg.of_le (by decide)).contDiffAt (left_mem_Icc.mpr zero_le_one),
        iteratedDeriv_comp_add_smul hφ x δ 2 (by decide) 0]
      simp [iteratedFDeriv_two_apply]
    rw [hd0, hd1, hd2]
    have hg1 : g 1 = φ (x + δ) := by simp [g]
    rw [hg1, taylorRemainder_def, taylorSecondOrder_def]
    norm_num
    ring
  have hd3 : ‖iteratedDeriv (2 + 1) g t‖ ≤ M₃ * ‖δ‖ ^ 3 := by
    change ‖iteratedDeriv 3 g t‖ ≤ M₃ * ‖δ‖ ^ 3
    rw [iteratedDeriv_comp_add_smul hφ x δ 3 le_rfl t]
    have hz : x + t • δ ∈ Metric.closedBall x ‖δ‖ := by
      rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg δ) ht.2.le
    calc ‖iteratedFDeriv ℝ 3 φ (x + t • δ) (fun _ : Fin 3 ↦ δ)‖
        ≤ ‖iteratedFDeriv ℝ 3 φ (x + t • δ)‖ * ∏ _ : Fin 3, ‖δ‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 3 φ (x + t • δ)‖ * ‖δ‖ ^ 3 := by simp
      _ ≤ M₃ * ‖δ‖ ^ 3 := mul_le_mul_of_nonneg_right (hM _ hz) (by positivity)
  rw [heval] at hlag
  rw [Real.norm_eq_abs] at hd3
  rw [hlag, abs_div, abs_mul]
  have hfact : |((2 + 1).factorial : ℝ)| = 6 := by norm_num [Nat.factorial]
  rw [hfact]
  have hpow : |(1 - (0 : ℝ)) ^ (2 + 1)| = 1 := by norm_num
  rw [hpow, mul_one]
  linarith

/-- **Grazing collision remainder decay**: for any `C^3` test function `φ`, the rescaled remainder
`(1 / ε) * taylorRemainder φ x (grazingDisplacement ε ...)` converges to `0` as `ε → 0^+`
(`\eqref{eq:remainder}`). -/
theorem tendsto_inv_mul_taylorRemainder_grazingDisplacement
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 3 φ) (ν_F ν_L σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x x_star ξ : EuclideanSpace ℝ (Fin d)) (b b_star : Bool) :
    Tendsto (fun ε : ℝ ↦
      (1 / ε) * taylorRemainder φ x (grazingDisplacement ε ν_F ν_L σ_F D xHat x x_star ξ b b_star))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let R : ℝ := |ν_F| * ‖x_star - x‖ + |σ_F| * ‖D x ξ‖ + |ν_L| * ‖xHat x - x‖
  have hR_nonneg : 0 ≤ R := by positivity
  obtain ⟨M, hM⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
    (hφ.continuous_iteratedFDeriv le_rfl).norm.continuousOn
  set M₃ : ℝ := max M 0
  have hM₃_nonneg : 0 ≤ M₃ := le_max_right M 0
  have hcont_rhs : Continuous (fun ε : ℝ ↦ ((M₃ / 6) * R ^ 3) * Real.sqrt ε) :=
    continuous_const.mul Real.continuous_sqrt
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ ((M₃ / 6) * R ^ 3) * Real.sqrt ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ((M₃ / 6) * R ^ 3) * Real.sqrt ε) (nhds 0) (nhds 0) := by
      simpa using hcont_rhs.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim_rhs
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  set δ := grazingDisplacement ε ν_F ν_L σ_F D xHat x x_star ξ b b_star
  have hδ_le : ‖δ‖ ≤ R * Real.sqrt ε :=
    norm_grazingDisplacement_le ν_F ν_L σ_F D xHat x x_star ξ hε.1.le hε.2.le b b_star
  have hδ_le_R : ‖δ‖ ≤ R := by
    calc ‖δ‖ ≤ R * Real.sqrt ε := hδ_le
      _ ≤ R * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hε.2.le) hR_nonneg
      _ = R := mul_one R
  have hrem := abs_taylorRemainder_le hφ x δ (M₃ := M₃) fun z hz ↦ by
    have hzR : z ∈ Metric.closedBall x R :=
      Metric.closedBall_subset_closedBall hδ_le_R hz
    have hnorm := hM z hzR
    rw [Real.norm_eq_abs] at hnorm
    exact (le_abs_self _).trans (hnorm.trans (le_max_left M 0))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hε.1)]
  calc (1 / ε) * |taylorRemainder φ x δ|
      ≤ (1 / ε) * ((M₃ / 6) * ‖δ‖ ^ 3) :=
        mul_le_mul_of_nonneg_left hrem (one_div_nonneg.mpr hε.1.le)
    _ ≤ (1 / ε) * ((M₃ / 6) * (R * Real.sqrt ε) ^ 3) := by
        have hpos1 : 0 ≤ 1 / ε := one_div_nonneg.mpr hε.1.le
        gcongr
    _ = ((M₃ / 6) * R ^ 3) * Real.sqrt ε := by
        have hsq : Real.sqrt ε ^ 3 = ε * Real.sqrt ε := by
          calc Real.sqrt ε ^ 3 = Real.sqrt ε ^ 2 * Real.sqrt ε := by ring
            _ = ε * Real.sqrt ε := by rw [Real.sq_sqrt hε.1.le]
        rw [mul_pow, hsq]
        field_simp [hε.1.ne']

/-- The $d$-dimensional all-ones vector $\mathbf{1} = [1, \ldots, 1]^T$ in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 fun _ : Fin d ↦ (1 : ℝ)

lemma onesVec_def (d : ℕ) : onesVec d = toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := rfl

@[simp, grind =] theorem onesVec_ofLp (d : ℕ) (i : Fin d) : (onesVec d).ofLp i = 1 := rfl

/-- Decomposition of `onesVec d` into the standard basis `EuclideanSpace.single i 1`. -/
theorem onesVec_eq_sum_single (d : ℕ) :
    onesVec d = ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [onesVec_def, EuclideanSpace.single, Pi.single_apply]

/-- **Basis second-moment identity for `isotropicDiffusion`**: summing a bilinear form `B` over
`isotropicDiffusion (xHat x) x e_i` factors out `‖xHat x - x‖ ^ 2`. -/
theorem sum_basis_bilinear_isotropicDiffusion
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ∑ i : Fin d,
        B (isotropicDiffusion (xHat x) x (EuclideanSpace.single i 1))
          (isotropicDiffusion (xHat x) x (EuclideanSpace.single i 1)) =
      ‖xHat x - x‖ ^ 2 *
        ∑ i : Fin d, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  simp_rw [isotropicDiffusion_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, ← mul_assoc, ← sq, ← Finset.mul_sum]

/-- **Isotropic Hessian second-moment identity**: for `isotropicDiffusion`, the basis
second-moment sum against `fderiv ℝ (fderiv ℝ φ) x` equals
`‖xHat x - x‖ ^ 2 * Laplacian.laplacian φ x`. -/
theorem sum_basis_hessian_isotropicDiffusion
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d,
        fderiv ℝ (fderiv ℝ φ) x
          (isotropicDiffusion (xHat x) x (EuclideanSpace.single i 1))
          (isotropicDiffusion (xHat x) x (EuclideanSpace.single i 1)) =
      ‖xHat x - x‖ ^ 2 * Laplacian.laplacian φ x := by
  rw [sum_basis_bilinear_isotropicDiffusion,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
      (EuclideanSpace.basisFun (Fin d) ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]

/-- **Basis second-moment identity for `anisotropicDiffusion`**: summing a bilinear form `B` over
`anisotropicDiffusion (xHat x) x e_i` yields the coordinate-weighted diagonal sum. -/
theorem sum_basis_bilinear_anisotropicDiffusion
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ∑ i : Fin d,
        B (anisotropicDiffusion (xHat x) x (EuclideanSpace.single i 1))
          (anisotropicDiffusion (xHat x) x (EuclideanSpace.single i 1)) =
      ∑ i : Fin d,
        ((xHat x).ofLp i - x.ofLp i) ^ 2 *
          B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvec : anisotropicDiffusion (xHat x) x (EuclideanSpace.single i 1) =
      ((xHat x).ofLp i - x.ofLp i) • EuclideanSpace.single i 1 := by
    ext j
    simp only [anisotropicDiffusion_ofLp, ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; ring
    · simp [EuclideanSpace.single, hji]
  simp only [hvec, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma innerSL_single_self (c : ℝ) (i : Fin d) :
    (c • innerSL ℝ) (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i 1) = c := by
  simp [innerSL_apply_apply]

/-- **Trace second-moment identity (`B = c • innerSL ℝ`) for `isotropicDiffusion`**:
relates the basis sum of `B (D x e_i) (D x e_i)` directly to `‖D x (onesVec d)‖ ^ 2`. -/
theorem sum_basis_inner_isotropicDiffusion_eq (c : ℝ)
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d,
        (c • innerSL ℝ)
          (isotropicDiffusion (xHat x) x (EuclideanSpace.single i 1))
          (isotropicDiffusion (xHat x) x (EuclideanSpace.single i 1)) =
      c * ‖isotropicDiffusion (xHat x) x (onesVec d)‖ ^ 2 := by
  rw [sum_basis_bilinear_isotropicDiffusion, norm_isotropicDiffusion_apply, mul_pow]
  have hones_sq : ‖onesVec d‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [onesVec_ofLp]
  simp_rw [innerSL_single_self c]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hones_sq]
  ring

/-- **Trace second-moment identity (`B = c • innerSL ℝ`) for `anisotropicDiffusion`**:
relates the basis sum of `B (D x e_i) (D x e_i)` directly to `‖D x (onesVec d)‖ ^ 2`. -/
theorem sum_basis_inner_anisotropicDiffusion_eq (c : ℝ)
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d,
        (c • innerSL ℝ)
          (anisotropicDiffusion (xHat x) x (EuclideanSpace.single i 1))
          (anisotropicDiffusion (xHat x) x (EuclideanSpace.single i 1)) =
      c * ‖anisotropicDiffusion (xHat x) x (onesVec d)‖ ^ 2 := by
  rw [sum_basis_bilinear_anisotropicDiffusion, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [innerSL_single_self, anisotropicDiffusion_ofLp, onesVec_ofLp, mul_one, Real.norm_eq_abs,
    sq_abs]
  ring

/-- In dimension `d = 1`, `anisotropicDiffusion` satisfies the exact `[D(x) 1]^T H_x φ(x) [D(x) 1]`
quadratic identity for every bilinear form `B`. -/
theorem sum_basis_bilinear_anisotropicDiffusion_fin_one
    (xHat : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1))
    (B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :
    ∑ i : Fin 1,
        B (anisotropicDiffusion (xHat x) x (EuclideanSpace.single i 1))
          (anisotropicDiffusion (xHat x) x (EuclideanSpace.single i 1)) =
      B (anisotropicDiffusion (xHat x) x (onesVec 1))
        (anisotropicDiffusion (xHat x) x (onesVec 1)) := by
  rw [Fin.sum_univ_one]
  have h1 : onesVec 1 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    rw [onesVec_eq_sum_single, Fin.sum_univ_one]
  rw [h1]

/-- Weak-form grazing-collision drift-diffusion integrand from `\eqref{eq:weak_formulation_foll}`
(lines 261--262). -/
noncomputable def weakGrazingIntegrand (ν_F ν_L σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x_star : EuclideanSpace ℝ (Fin d)) (b b_star : Bool) : ℝ :=
  fderiv ℝ φ x
      ((labelVal b_star * (1 - labelVal b)) • (ν_F • (x_star - x)) +
        labelVal b • (ν_L • (xHat x - x))) +
    (σ_F ^ 2 / 2) * ((1 - labelVal b) ^ 2 * labelVal b_star ^ 2) *
      fderiv ℝ (fderiv ℝ φ) x (D x (onesVec d)) (D x (onesVec d))

lemma weakGrazingIntegrand_def (ν_F ν_L σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x_star : EuclideanSpace ℝ (Fin d)) (b b_star : Bool) :
    weakGrazingIntegrand ν_F ν_L σ_F D xHat φ x x_star b b_star =
      fderiv ℝ φ x
          ((labelVal b_star * (1 - labelVal b)) • (ν_F • (x_star - x)) +
            labelVal b • (ν_L • (xHat x - x))) +
        (σ_F ^ 2 / 2) * ((1 - labelVal b) ^ 2 * labelVal b_star ^ 2) *
          fderiv ℝ (fderiv ℝ φ) x (D x (onesVec d)) (D x (onesVec d)) := rfl

/-- Follower-leader evaluation (`b = false`, `b_star = true`) of `weakGrazingIntegrand`. -/
@[simp, grind =] theorem weakGrazingIntegrand_false_true (ν_F ν_L σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x_star : EuclideanSpace ℝ (Fin d)) :
    weakGrazingIntegrand ν_F ν_L σ_F D xHat φ x x_star false true =
      ν_F * fderiv ℝ φ x (x_star - x) +
        (σ_F ^ 2 / 2) * fderiv ℝ (fderiv ℝ φ) x (D x (onesVec d)) (D x (onesVec d)) := by
  simp [weakGrazingIntegrand_def]

/-- Follower-follower evaluation (`b = false`, `b_star = false`) of `weakGrazingIntegrand`. -/
@[simp, grind =] theorem weakGrazingIntegrand_false_false (ν_F ν_L σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x_star : EuclideanSpace ℝ (Fin d)) :
    weakGrazingIntegrand ν_F ν_L σ_F D xHat φ x x_star false false = 0 := by
  simp [weakGrazingIntegrand_def]

/-- Leader evaluation (`b = true`) of `weakGrazingIntegrand`. -/
@[simp, grind =] theorem weakGrazingIntegrand_true (ν_F ν_L σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x_star : EuclideanSpace ℝ (Fin d)) (b_star : Bool) :
    weakGrazingIntegrand ν_F ν_L σ_F D xHat φ x x_star true b_star =
      ν_L * fderiv ℝ φ x (xHat x - x) := by
  simp [weakGrazingIntegrand_def]
end TaylorAndMoments

/-! ### 5. Strong-Form Fokker-Planck / Transport Operators (`\eqref{eq:boltz_strong_lead_foll}`) -/
section StrongFormOperators
variable {d : ℕ}

/-- Spatial divergence $\nabla_x \cdot v(x) = \sum_{i=1}^d \partial_{x_i} v_i(x)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spatialDiv (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ (v y).ofLp i) x (EuclideanSpace.single i 1)

lemma spatialDiv_def (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv v x =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ (v y).ofLp i) x (EuclideanSpace.single i 1) := rfl

/-- Divergence of the zero vector field vanishes identically. -/
@[simp, grind =] theorem spatialDiv_zero (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) x = 0 := by
  simp [spatialDiv_def]

/-- Linearity of `spatialDiv` under pointwise addition of differentiable vector fields. -/
theorem spatialDiv_add {v₁ v₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv₁ : DifferentiableAt ℝ v₁ x)
    (hv₂ : DifferentiableAt ℝ v₂ x) :
    spatialDiv (fun y ↦ v₁ y + v₂ y) x = spatialDiv v₁ x + spatialDiv v₂ x := by
  rw [spatialDiv_def, spatialDiv_def, spatialDiv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hproj : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) :=
    (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).differentiable
  have hd₁ : DifferentiableAt ℝ (fun y ↦ (v₁ y).ofLp i) x := hproj.differentiableAt.comp x hv₁
  have hd₂ : DifferentiableAt ℝ (fun y ↦ (v₂ y).ofLp i) x := hproj.differentiableAt.comp x hv₂
  have hfun : (fun y ↦ (v₁ y + v₂ y).ofLp i) =
      (fun y ↦ (v₁ y).ofLp i) + (fun y ↦ (v₂ y).ofLp i) := by
    ext y; simp
  rw [hfun, fderiv_add hd₁ hd₂, add_apply]

/-- Scalar homogeneity of `spatialDiv` under constant scalar multiplication. -/
theorem spatialDiv_smul_const (c : ℝ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun y ↦ c • v y) x = c * spatialDiv v x := by
  rw [spatialDiv_def, spatialDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ (c • v y).ofLp i) = c • (fun y ↦ (v y).ofLp i) := by
    ext y; simp
  simp only [hfun, fderiv_const_smul_field c, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Local congruence of `spatialDiv`: vector fields agreeing near `x` have equal divergence
at `x`. -/
theorem spatialDiv_congr_nhds {v₁ v₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h : v₁ =ᶠ[𝓝 x] v₂) :
    spatialDiv v₁ x = spatialDiv v₂ x := by
  rw [spatialDiv_def, spatialDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ (v₁ y).ofLp i) =ᶠ[𝓝 x] (fun y ↦ (v₂ y).ofLp i) :=
    h.mono fun y hy ↦ by dsimp only; rw [hy]
  rw [hi.fderiv_eq]

/-- Strong-form follower Fokker-Planck collision right-hand side
$\frac{\sigma_F^2}{2} \Delta_x \bigl[\|D(x)\mathbf{1}\|^2 \rho_1^*(x) f_0(x)\bigr]
 - \nu_F \nabla_x \cdot \bigl[(m_1^*(x) - \rho_1^*(x) x) f_0(x)\bigr]$
from `\eqref{eq:boltz_strong_lead_foll}` (line 269). -/
noncomputable def followerFokkerPlanckRhs (ν_F σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (ρ₁_star : EuclideanSpace ℝ (Fin d) → ℝ)
    (m₁_star : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (σ_F ^ 2 / 2) *
      Laplacian.laplacian (fun y ↦ ‖D y (onesVec d)‖ ^ 2 * ρ₁_star y * f₀ y) x -
    ν_F * spatialDiv (fun y ↦ f₀ y • (m₁_star y - ρ₁_star y • y)) x

lemma followerFokkerPlanckRhs_def (ν_F σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (ρ₁_star : EuclideanSpace ℝ (Fin d) → ℝ)
    (m₁_star : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    followerFokkerPlanckRhs ν_F σ_F D ρ₁_star m₁_star f₀ x =
      (σ_F ^ 2 / 2) *
          Laplacian.laplacian (fun y ↦ ‖D y (onesVec d)‖ ^ 2 * ρ₁_star y * f₀ y) x -
        ν_F * spatialDiv (fun y ↦ f₀ y • (m₁_star y - ρ₁_star y • y)) x := rfl

/-- Strong-form leader transport right-hand side
$-\nu_L \nabla_x \cdot \bigl[(\hat{x}(x) - x) \rho_1^*(x) f_1(x)\bigr]$
from `\eqref{eq:boltz_strong_lead_foll}` (line 270). -/
noncomputable def leaderTransportRhs (ν_L : ℝ)
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₁_star f₁ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -ν_L * spatialDiv (fun y ↦ (ρ₁_star y * f₁ y) • (xHat y - y)) x

lemma leaderTransportRhs_def (ν_L : ℝ)
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₁_star f₁ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    leaderTransportRhs ν_L xHat ρ₁_star f₁ x =
      -ν_L * spatialDiv (fun y ↦ (ρ₁_star y * f₁ y) • (xHat y - y)) x := rfl

/-- Zero follower density gives zero follower Fokker-Planck collision term. -/
@[simp, grind =] theorem followerFokkerPlanckRhs_zero (ν_F σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (ρ₁_star : EuclideanSpace ℝ (Fin d) → ℝ)
    (m₁_star : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    followerFokkerPlanckRhs ν_F σ_F D ρ₁_star m₁_star (fun _ ↦ 0) x = 0 := by
  simp [followerFokkerPlanckRhs_def, InnerProductSpace.laplacian_const]

/-- Additivity of `followerFokkerPlanckRhs` in `f₀` under `C^2` regularity of the diffusion
coefficients. -/
theorem followerFokkerPlanckRhs_add (ν_F σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (ρ₁_star : EuclideanSpace ℝ (Fin d) → ℝ)
    (m₁_star : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f₀₁ f₀₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hc₁ : ContDiffAt ℝ 2 (fun y ↦ ‖D y (onesVec d)‖ ^ 2 * ρ₁_star y * f₀₁ y) x)
    (hc₂ : ContDiffAt ℝ 2 (fun y ↦ ‖D y (onesVec d)‖ ^ 2 * ρ₁_star y * f₀₂ y) x)
    (hd₁ : DifferentiableAt ℝ (fun y ↦ f₀₁ y • (m₁_star y - ρ₁_star y • y)) x)
    (hd₂ : DifferentiableAt ℝ (fun y ↦ f₀₂ y • (m₁_star y - ρ₁_star y • y)) x) :
    followerFokkerPlanckRhs ν_F σ_F D ρ₁_star m₁_star (fun y ↦ f₀₁ y + f₀₂ y) x =
      followerFokkerPlanckRhs ν_F σ_F D ρ₁_star m₁_star f₀₁ x +
        followerFokkerPlanckRhs ν_F σ_F D ρ₁_star m₁_star f₀₂ x := by
  have hfun_lap :
      (fun y ↦ ‖D y (onesVec d)‖ ^ 2 * ρ₁_star y * (f₀₁ y + f₀₂ y)) =
        (fun y ↦ ‖D y (onesVec d)‖ ^ 2 * ρ₁_star y * f₀₁ y) +
          (fun y ↦ ‖D y (onesVec d)‖ ^ 2 * ρ₁_star y * f₀₂ y) := by
    ext y; simp [mul_add]
  have hfun_div :
      (fun y ↦ (f₀₁ y + f₀₂ y) • (m₁_star y - ρ₁_star y • y)) =
        fun y ↦ f₀₁ y • (m₁_star y - ρ₁_star y • y) + f₀₂ y • (m₁_star y - ρ₁_star y • y) := by
    ext y; simp [add_smul]
  rw [followerFokkerPlanckRhs_def, followerFokkerPlanckRhs_def, followerFokkerPlanckRhs_def,
    hfun_lap, hc₁.laplacian_add hc₂, hfun_div, spatialDiv_add hd₁ hd₂]
  ring

/-- Scalar homogeneity of `followerFokkerPlanckRhs` in `f₀`. -/
theorem followerFokkerPlanckRhs_smul (ν_F σ_F c : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (ρ₁_star : EuclideanSpace ℝ (Fin d) → ℝ)
    (m₁_star : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hc : ContDiffAt ℝ 2 (fun y ↦ ‖D y (onesVec d)‖ ^ 2 * ρ₁_star y * f₀ y) x) :
    followerFokkerPlanckRhs ν_F σ_F D ρ₁_star m₁_star (fun y ↦ c * f₀ y) x =
      c * followerFokkerPlanckRhs ν_F σ_F D ρ₁_star m₁_star f₀ x := by
  have hfun_lap :
      (fun y ↦ ‖D y (onesVec d)‖ ^ 2 * ρ₁_star y * (c * f₀ y)) =
        c • (fun y ↦ ‖D y (onesVec d)‖ ^ 2 * ρ₁_star y * f₀ y) := by
    ext y; simp [smul_eq_mul]; ring
  have hfun_div :
      (fun y ↦ (c * f₀ y) • (m₁_star y - ρ₁_star y • y)) =
        fun y ↦ c • (f₀ y • (m₁_star y - ρ₁_star y • y)) := by
    ext y; rw [mul_smul]
  rw [followerFokkerPlanckRhs_def, followerFokkerPlanckRhs_def, hfun_lap,
    InnerProductSpace.laplacian_smul c hc, smul_eq_mul, hfun_div, spatialDiv_smul_const]
  ring

/-- Zero leader density gives zero leader transport term. -/
@[simp, grind =] theorem leaderTransportRhs_zero (ν_L : ℝ)
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₁_star : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    leaderTransportRhs ν_L xHat ρ₁_star (fun _ ↦ 0) x = 0 := by
  simp [leaderTransportRhs_def]

/-- Additivity of `leaderTransportRhs` in `f₁`. -/
theorem leaderTransportRhs_add (ν_L : ℝ)
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₁_star : EuclideanSpace ℝ (Fin d) → ℝ)
    {f₁₁ f₁₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hd₁ : DifferentiableAt ℝ (fun y ↦ (ρ₁_star y * f₁₁ y) • (xHat y - y)) x)
    (hd₂ : DifferentiableAt ℝ (fun y ↦ (ρ₁_star y * f₁₂ y) • (xHat y - y)) x) :
    leaderTransportRhs ν_L xHat ρ₁_star (fun y ↦ f₁₁ y + f₁₂ y) x =
      leaderTransportRhs ν_L xHat ρ₁_star f₁₁ x + leaderTransportRhs ν_L xHat ρ₁_star f₁₂ x := by
  have hfun :
      (fun y ↦ (ρ₁_star y * (f₁₁ y + f₁₂ y)) • (xHat y - y)) =
        fun y ↦ (ρ₁_star y * f₁₁ y) • (xHat y - y) + (ρ₁_star y * f₁₂ y) • (xHat y - y) := by
    ext y; rw [mul_add, add_smul]
  rw [leaderTransportRhs_def, leaderTransportRhs_def, leaderTransportRhs_def, hfun,
    spatialDiv_add hd₁ hd₂]
  ring

/-- Scalar homogeneity of `leaderTransportRhs` in `f₁`. -/
theorem leaderTransportRhs_smul (ν_L c : ℝ)
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₁_star f₁ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    leaderTransportRhs ν_L xHat ρ₁_star (fun y ↦ c * f₁ y) x =
      c * leaderTransportRhs ν_L xHat ρ₁_star f₁ x := by
  have hfun :
      (fun y ↦ (ρ₁_star y * (c * f₁ y)) • (xHat y - y)) =
        fun y ↦ c • ((ρ₁_star y * f₁ y) • (xHat y - y)) := by
    ext y
    have hmul : ρ₁_star y * (c * f₁ y) = c * (ρ₁_star y * f₁ y) := by ring
    rw [hmul, mul_smul]
  rw [leaderTransportRhs_def, leaderTransportRhs_def, hfun, spatialDiv_smul_const]
  ring

/-- **Pointwise equilibrium / zero-flux property for `leaderTransportRhs`**: if at `x` the
consensus target satisfies `xHat x = x` and the local leader weight vanishes
(`ρ₁_star x * f₁ x = 0`, e.g., `f₁ x = 0` or `ρ₁_star x = 0`), then
`leaderTransportRhs ν_L xHat ρ₁_star f₁ x = 0`. -/
theorem leaderTransportRhs_eq_zero_of_xHat_eq_and_density_eq_zero (ν_L : ℝ)
    {xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₁_star f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hxHat : DifferentiableAt ℝ xHat x) (hρ : DifferentiableAt ℝ ρ₁_star x)
    (hf₁ : DifferentiableAt ℝ f₁ x) (heq : xHat x = x) (hzero : ρ₁_star x * f₁ x = 0) :
    leaderTransportRhs ν_L xHat ρ₁_star f₁ x = 0 := by
  rw [leaderTransportRhs_def, spatialDiv_def]
  have hsum :
      ∑ i : Fin d,
          fderiv ℝ (fun y ↦ ((ρ₁_star y * f₁ y) • (xHat y - y)).ofLp i) x
            (EuclideanSpace.single i 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hproj : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) :=
      (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).differentiable
    have hg : DifferentiableAt ℝ (fun y ↦ ρ₁_star y * f₁ y) x := hρ.mul hf₁
    have hh : DifferentiableAt ℝ (fun y ↦ (xHat y - y).ofLp i) x :=
      hproj.differentiableAt.comp x (hxHat.sub differentiableAt_id)
    have hfun :
        (fun y ↦ ((ρ₁_star y * f₁ y) • (xHat y - y)).ofLp i) =
          fun y ↦ (ρ₁_star y * f₁ y) * (xHat y - y).ofLp i := by
      ext y; simp
    have hmul_eq :
        (fun y ↦ (ρ₁_star y * f₁ y) * (xHat y - y).ofLp i) =
          (fun y ↦ ρ₁_star y * f₁ y) * (fun y ↦ (xHat y - y).ofLp i) := rfl
    have hh0 : (xHat x - x).ofLp i = 0 := by simp [heq]
    rw [hfun, hmul_eq, fderiv_mul hg hh, add_apply, smul_apply, smul_apply,
      hzero, zero_smul, zero_add, hh0, zero_smul]
  rw [hsum, mul_zero]
end StrongFormOperators

end Papers.arxiv_2411_04840
