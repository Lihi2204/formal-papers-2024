module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The hanging chain problem
   with respect to a circle", arXiv:2405.12947, https://arxiv.org/abs/2405.12947. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12947.Basic
public import Papers.arxiv_2405_12947.PhasePlaneAndFirstIntegral
public import Papers.arxiv_2405_12947.MaximalSolutions
public import Papers.arxiv_2405_12947.VariationalEquations
public import Papers.arxiv_2405_12947.CurvatureAndBenchmark
public import Papers.arxiv_2405_12947.PolarClassification


/-!
# Joint Intended-Domain Non-Vacuity Witnesses and Source Discrepancies Verification

This module establishes two classes of results for Rafael López,
*"The hanging chain problem with respect to a circle"* (`arXiv:2405.12947v1`):

1. **Joint intended-domain non-vacuity (`nonvacuity_*`)**: explicit, non-degenerate inhabitants
   demonstrating that all main hypotheses across polar curves, Euler–Lagrange ODEs,
   initial-value problems, power-distance functionals, and curvature characterizations are
   simultaneously satisfied on genuine objects from the paper's domain.
2. **Formal source discrepancy counterexamples (`erratum_1_*` through `erratum_6_*`)**:
compiling Lean
   counterexamples on genuine solutions and canonical carriers for the six mathematical
   discrepancies in compiled `arXiv:2405.12947v1`, paired with references to the sharp
   repaired theorems.
-/

namespace Papers.arxiv_2405_12947

open Set Filter Topology MeasureTheory

public section

/-! ### Part I: Joint Intended-Domain Non-Vacuity Witnesses -/

/-- **Non-vacuity witness (interior constant circle catenary)**: the circle of radius `1 / 2`
parametrized by `r(s) = 1 / 2`, `θ(s) = s` on `ℝ` lies in the interior component `(0, 1)` of
`ℝ² \ 𝕊¹` and simultaneously satisfies `IsCircleCatenaryPolar`, `IsCatenaryODE`,
`IsCatenaryIVP`, `IsCircleCatenary`, and `polarCurvature = 2`. -/
theorem nonvacuity_const_half_circleCatenary :
    IsCircleCatenaryPolar univ (fun _ ↦ (1 / 2 : ℝ)) id ∧
      IsCatenaryODE univ (fun _ ↦ (1 / 2 : ℝ)) ∧
      IsCatenaryIVP (1 / 2 : ℝ) univ (fun _ ↦ (1 / 2 : ℝ)) ∧
      IsCircleCatenary univ (fun _ ↦ (1 / 2 : ℝ)) ∧
      (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      polarCurvature (fun _ ↦ (1 / 2 : ℝ)) 0 = 2 := by
  have hode : IsCatenaryODE univ (fun _ ↦ (1 / 2 : ℝ)) :=
    (isCatenaryODE_const_iff ⟨0, mem_univ 0⟩ (by norm_num)).mpr rfl
  have hpol : IsCircleCatenaryPolar univ (fun _ ↦ (1 / 2 : ℝ)) id := by
    rw [isCircleCatenaryPolar_iff_of_isPreconnected isOpen_univ isPreconnected_univ
      contDiffOn_const contDiff_id.contDiffOn
      (fun s _ ↦ ⟨by norm_num, by simp⟩)]
    right
    refine ⟨fun s _ ↦ ⟨by simp, by norm_num⟩, fun _ ↦ 1 / 2, by simpa using hode, fun _ _ ↦ rfl⟩
  have hivp : IsCatenaryIVP (1 / 2 : ℝ) univ (fun _ ↦ (1 / 2 : ℝ)) := by
    rw [isCatenaryIVP_iff]
    refine ⟨mem_univ 0, hode, rfl, ?_, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
    rw [deriv_const]
  have hcat : IsCircleCatenary univ (fun _ ↦ (1 / 2 : ℝ)) :=
    (isCircleCatenary_iff_isCatenaryODE isOpen_univ (fun _ _ ↦ by norm_num)).mpr hode
  have hcurv : polarCurvature (fun _ ↦ (1 / 2 : ℝ)) 0 = 2 := by
    have hd1 : deriv (fun _ : ℝ ↦ (1 / 2 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    rw [polarCurvature_def, hd1, deriv_const]
    norm_num
  exact ⟨hpol, hode, hivp, hcat, ⟨by norm_num, by norm_num⟩, hcurv⟩

/-- **Non-vacuity witness (radial ray extremal)**: the ray `γ(s) = s (cos 0, sin 0)` for `s > 1`
is a genuine polar extremal of the circle-distance energy (`Proposition 2.1`, first branch). -/
theorem nonvacuity_ray_circleCatenaryPolar :
    IsCircleCatenaryPolar (Ioi (1 : ℝ)) id (fun _ ↦ (0 : ℝ)) := by
  rw [isCircleCatenaryPolar_iff_of_isPreconnected isOpen_Ioi isPreconnected_Ioi
    contDiff_id.contDiffOn contDiffOn_const
    (fun s hs ↦ ⟨zero_lt_one.trans hs, by simp⟩)]
  left
  exact ⟨0, fun _ _ ↦ rfl⟩

/-- **Non-vacuity witness (power-energy equilibrium circles)**: for every `α > -1` with `α ≠ 0`,
the circle of radius `1 / (α + 1)` is a simultaneous solution of `IsPowerCatenaryODE α` and
`IsPowerExtremal α` on `ℝ`, lying in `(0, 1)` when `α > 0` and in `(1, ∞)` when `α ∈ (-1, 0)`. -/
theorem nonvacuity_powerEquilibrium_circle {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) :
    IsPowerCatenaryODE α univ (fun _ ↦ 1 / (α + 1)) ∧
      IsPowerExtremal α univ (fun _ ↦ 1 / (α + 1)) ∧
      (0 < α → 1 / (α + 1) ∈ Ioo (0 : ℝ) 1) ∧
      (α < 0 → 1 < 1 / (α + 1)) := by
  have h1α : 0 < α + 1 := by linarith
  have hc_pos : 0 < 1 / (α + 1) := one_div_pos.mpr h1α
  have hne1 : (1 / (α + 1) : ℝ) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq h1α.ne']
    exact fun h ↦ hα0 (by linarith)
  have hode : IsPowerCatenaryODE α univ (fun _ ↦ 1 / (α + 1)) :=
    (isPowerCatenaryODE_const_iff ⟨0, mem_univ 0⟩ hc_pos).mpr ⟨hα, by ring⟩
  have hext : IsPowerExtremal α univ (fun _ ↦ 1 / (α + 1)) :=
    (isPowerExtremal_iff_isPowerCatenaryODE isOpen_univ
      (fun _ _ ↦ ⟨hc_pos, hne1⟩)).mpr hode
  refine ⟨hode, hext, fun _ ↦ ⟨hc_pos, (div_lt_one h1α).mpr (by linarith)⟩,
    fun hn ↦ (one_lt_div h1α).mpr (by linarith)⟩

/-- **Non-vacuity witness (non-constant exterior catenary IVP solution)**: for `α = 1` and
`r₀ = 2 > 1`, `maxPowerSol 1 2` is a non-constant solution of `IsCatenaryIVP` on the open
preconnected domain `maxPowerDomain 1 2` with `r(0) = 2`, `r'(0) = 0`, and `r''(0) = 6 > 0`. -/
theorem nonvacuity_maxPowerSol_exterior :
    IsOpen (maxPowerDomain 1 2) ∧
      IsPreconnected (maxPowerDomain 1 2) ∧
      IsCatenaryIVP 2 (maxPowerDomain 1 2) (maxPowerSol 1 2) ∧
      maxPowerSol 1 2 0 = 2 ∧
      deriv (maxPowerSol 1 2) 0 = 0 ∧
      deriv (deriv (maxPowerSol 1 2)) 0 = 6 := by
  have hivp_p := isPowerCatenaryIVP_maxPowerSol (α := 1) (r₀ := 2) (by norm_num) (by norm_num)
  have hivp : IsCatenaryIVP 2 (maxPowerDomain 1 2) (maxPowerSol 1 2) :=
    isPowerCatenaryIVP_one_iff.mp hivp_p
  have hivp' := hivp_p
  rw [isPowerCatenaryIVP_iff] at hivp'
  obtain ⟨h0D, hode, hr0, hdr0, _⟩ := hivp'
  rw [isPowerCatenaryODE_iff] at hode
  have heq0 := hode.2 0 h0D
  rw [hr0, hdr0] at heq0
  have hddr0 : deriv (deriv (maxPowerSol 1 2)) 0 = 6 := by norm_num at heq0; linarith
  exact ⟨isOpen_maxPowerDomain 1 2, isPreconnected_maxPowerDomain 1 2, hivp, hr0, hdr0, hddr0⟩

/-- **Non-vacuity witness (non-constant interior catenary IVP solution)**: for `α = 1` and
`r₀ = 1 / 4 ∈ (0, 1) \ {1 / 2}`, `maxPowerSol 1 (1 / 4)` is a non-constant solution of
`IsCatenaryIVP` on `maxPowerDomain 1 (1 / 4)` with `r''(0) = 1 / 6 > 0`. -/
theorem nonvacuity_maxPowerSol_interior :
    IsCatenaryIVP (1 / 4) (maxPowerDomain 1 (1 / 4)) (maxPowerSol 1 (1 / 4)) ∧
      maxPowerSol 1 (1 / 4) 0 = 1 / 4 ∧
      deriv (maxPowerSol 1 (1 / 4)) 0 = 0 ∧
      deriv (deriv (maxPowerSol 1 (1 / 4))) 0 = 1 / 6 := by
  have hivp_p := isPowerCatenaryIVP_maxPowerSol (α := 1) (r₀ := 1 / 4)
    (by norm_num) (by norm_num)
  have hivp : IsCatenaryIVP (1 / 4) (maxPowerDomain 1 (1 / 4)) (maxPowerSol 1 (1 / 4)) :=
    isPowerCatenaryIVP_one_iff.mp hivp_p
  have hivp' := hivp_p
  rw [isPowerCatenaryIVP_iff] at hivp'
  obtain ⟨h0D, hode, hr0, hdr0, _⟩ := hivp'
  rw [isPowerCatenaryODE_iff] at hode
  have heq0 := hode.2 0 h0D
  rw [hr0, hdr0] at heq0
  have hddr0 : deriv (deriv (maxPowerSol 1 (1 / 4))) 0 = 1 / 6 := by norm_num at heq0; linarith
  exact ⟨hivp, hr0, hdr0, hddr0⟩

/-- **Non-vacuity witness (negative-exponent power catenaries)**: for `α = -1 / 2 ∈ (-1, 0)` with
`r₀ = 3 / 2` and for `α = -2 ≤ -1` with `r₀ = 2`, `maxPowerSol α r₀` gives genuine non-constant
solutions of `IsPowerCatenaryIVP` with `r''(0) = -3 / 4 < 0` and `r''(0) = -6 < 0`. -/
theorem nonvacuity_maxPowerSol_negative_alpha :
    IsPowerCatenaryIVP (-1 / 2) (3 / 2) (maxPowerDomain (-1 / 2) (3 / 2))
        (maxPowerSol (-1 / 2) (3 / 2)) ∧
      deriv (deriv (maxPowerSol (-1 / 2) (3 / 2))) 0 = -3 / 4 ∧
      IsPowerCatenaryIVP (-2) 2 (maxPowerDomain (-2) 2) (maxPowerSol (-2) 2) ∧
      deriv (deriv (maxPowerSol (-2) 2)) 0 = -6 := by
  have hivp1 := isPowerCatenaryIVP_maxPowerSol (α := -1 / 2) (r₀ := 3 / 2)
    (by norm_num) (by norm_num)
  have hivp2 := isPowerCatenaryIVP_maxPowerSol (α := -2) (r₀ := 2) (by norm_num) (by norm_num)
  have h1 := hivp1; rw [isPowerCatenaryIVP_iff] at h1
  obtain ⟨h0D1, hode1, hr01, hdr01, _⟩ := h1
  rw [isPowerCatenaryODE_iff] at hode1
  have heq1 := hode1.2 0 h0D1
  rw [hr01, hdr01] at heq1
  have hddr1 : deriv (deriv (maxPowerSol (-1 / 2) (3 / 2))) 0 = -3 / 4 := by
    norm_num at heq1; linarith
  have h2 := hivp2; rw [isPowerCatenaryIVP_iff] at h2
  obtain ⟨h0D2, hode2, hr02, hdr02, _⟩ := h2
  rw [isPowerCatenaryODE_iff] at hode2
  have heq2 := hode2.2 0 h0D2
  rw [hr02, hdr02] at heq2
  have hddr2 : deriv (deriv (maxPowerSol (-2) 2)) 0 = -6 := by
    norm_num at heq2; linarith
  exact ⟨hivp1, hddr1, hivp2, hddr2⟩

/-! ### Part II: Compiling Counterexamples for Source Discrepancies -/

/-- **Erratum 1 counterexample (`arXiv:2405.12947v1`, Section 2, Prop. `pr21`, eqs. `(an)`–`(k2)`,
lines 127–149; Section 3, Prop. 3.1, line 350)**:
For the constant circle catenary `r(s) = 1 / 2` (`α = 1`), `IsCatenaryODE univ (fun _ ↦ 1 / 2)`
holds and `polarCurvature (fun _ ↦ 1 / 2) 0 = 2`, whereas the source's unsigned formula
`α * cos φ / (r - 1)` evaluates to `-2 ≠ 2`. The true equivalence is
`κ = -α * cos φ / (r - 1)` (`isPowerCatenaryODE_iff_polarCurvature`). -/
theorem erratum_1_counterexample :
    let r : ℝ → ℝ := fun _ ↦ 1 / 2
    IsCatenaryODE univ r ∧
      polarCurvature r 0 = 2 ∧
      (1 : ℝ) * Real.cos (polarNormalNegAngle r 0) / (r 0 - 1) = -2 ∧
      polarCurvature r 0 ≠ (1 : ℝ) * Real.cos (polarNormalNegAngle r 0) / (r 0 - 1) := by
  dsimp only
  have hode : IsCatenaryODE univ (fun _ ↦ (1 / 2 : ℝ)) :=
    (isCatenaryODE_const_iff ⟨0, mem_univ 0⟩ (by norm_num)).mpr rfl
  have hd1 : deriv (fun _ : ℝ ↦ (1 / 2 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  have hcurv : polarCurvature (fun _ ↦ (1 / 2 : ℝ)) 0 = 2 := by
    rw [polarCurvature_def, hd1, deriv_const]
    norm_num
  have hcos : Real.cos (polarNormalNegAngle (fun _ ↦ (1 / 2 : ℝ)) 0) = 1 := by
    rw [cos_polarNormalNegAngle (differentiableAt_const _) (by norm_num), deriv_const]
    have h4 : √((1 / 2 : ℝ) ^ 2 + 0 ^ 2) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) ^ 2 + 0 ^ 2 = (1 / 2 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num
  have hval :
      (1 : ℝ) * Real.cos (polarNormalNegAngle (fun _ ↦ (1 / 2 : ℝ)) 0) / ((1 / 2 : ℝ) - 1) =
        -2 := by
    rw [hcos]
    norm_num
  exact ⟨hode, hcurv, hval, by linarith⟩

/-- **Erratum 2 counterexample (`arXiv:2405.12947v1`, Section 2, Prop. `pra`, eq. `(fi)`,
line 214)**:
On the genuine exterior catenary IVP solution `r = maxPowerSol 1 (3 / 2)` (`r₀ = 3 / 2`), for any
`s₁ > 0` in `maxPowerDomain 1 (3 / 2)` we have `r(s₁) > 3 / 2`, and the quadrature integral
omitting the denominator factor `u` strictly exceeds `s₁ / (r₀ * (r₀ - 1))` (whereas the true
quadrature `catenary_quadrature_of_deriv_pos` with `u` in the denominator equals
`s₁ / (r₀ * (r₀ - 1))`). -/
theorem erratum_2_counterexample :
    ∃ s₁ ∈ maxPowerDomain 1 (3 / 2),
      0 < s₁ ∧
      3 / 2 < maxPowerSol 1 (3 / 2) s₁ ∧
      (∫ u in (3 / 2 : ℝ)..(maxPowerSol 1 (3 / 2) s₁),
        1 / √(u ^ 2 * (u - 1) ^ 2 - (3 / 2 : ℝ) ^ 2 * (3 / 2 - 1) ^ 2)) ≠
        s₁ / ((3 / 2 : ℝ) * (3 / 2 - 1)) := by
  let r₀ : ℝ := 3 / 2
  let r := maxPowerSol 1 r₀
  have hr0_pos : 0 < r₀ := by dsimp [r₀]; norm_num
  have hr0_gt1 : 1 < r₀ := by dsimp [r₀]; norm_num
  have hivp_p := isPowerCatenaryIVP_maxPowerSol (α := 1) hr0_pos hr0_gt1.ne'
  have hivp : IsCatenaryIVP r₀ (maxPowerDomain 1 r₀) r :=
    isPowerCatenaryIVP_one_iff.mp hivp_p
  have h0D : (0 : ℝ) ∈ maxPowerDomain 1 r₀ := zero_mem_maxPowerDomain hr0_pos hr0_gt1.ne'
  have hopen := isOpen_maxPowerDomain 1 r₀
  have hconn := isPreconnected_maxPowerDomain 1 r₀
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0D
  let s₁ : ℝ := δ / 2
  have hs₁_pos : 0 < s₁ := half_pos hδ_pos
  have hs₁_mem : s₁ ∈ maxPowerDomain 1 r₀ := by
    refine hball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, sub_zero, abs_of_pos hs₁_pos]
    exact half_lt_self hδ_pos
  have hseg : Icc 0 s₁ ⊆ maxPowerDomain 1 r₀ := hconn.ordConnected.out h0D hs₁_mem
  have hivp' := hivp_p
  rw [isPowerCatenaryIVP_iff] at hivp'
  obtain ⟨_, hode_p, hr0_eq, hdr0_eq, _⟩ := hivp'
  rw [isPowerCatenaryODE_iff] at hode_p
  have hdr_c : ContinuousOn (deriv r) (Icc 0 s₁) := fun x hx ↦
    (differentiableAt_deriv_of_contDiffAt_two
      (hode_p.1.contDiffAt (hopen.mem_nhds (hseg hx)))).continuousAt.continuousWithinAt
  have hdd_pos : ∀ t ∈ Icc 0 s₁, 0 < deriv (deriv r) t := by
    intro t ht
    have htD := hseg ht
    have hgt1 : 1 < r t := one_lt_maxPowerSol hr0_gt1 htD
    have heq := hode_p.2 t htD
    have hnum : 0 < ((1 + 2) * r t - 2) * deriv r t ^ 2 + ((1 + 1) * r t - 1) * r t ^ 2 := by
      have h1 : 0 < (1 + 2) * r t - 2 := by linarith
      have h2 : 0 < (1 + 1) * r t - 1 := by linarith
      have h3 : 0 ≤ ((1 + 2) * r t - 2) * deriv r t ^ 2 := mul_nonneg h1.le (sq_nonneg _)
      have h4 : 0 < ((1 + 1) * r t - 1) * r t ^ 2 :=
        mul_pos h2 (sq_pos_of_pos (zero_lt_one.trans hgt1))
      linarith
    have hden : 0 < r t * (r t - 1) := mul_pos (zero_lt_one.trans hgt1) (sub_pos.mpr hgt1)
    by_contra hle
    push Not at hle
    have hmul_le : r t * (r t - 1) * deriv (deriv r) t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hden.le hle
    linarith
  have hd_pos : ∀ t ∈ Ioc 0 s₁, 0 < deriv r t := by
    intro t ht
    have hlt := (strictMonoOn_of_deriv_pos (convex_Icc 0 s₁) hdr_c
      (by rw [interior_Icc]; intro x hx; exact hdd_pos x (Ioo_subset_Icc_self hx)))
      ⟨le_rfl, hs₁_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    change deriv (maxPowerSol 1 r₀) 0 < deriv r t at hlt
    rw [hdr0_eq] at hlt
    exact hlt
  have hr_gt : r₀ < r s₁ := by
    have hsm : StrictMonoOn r (Icc 0 s₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 s₁) (hode_p.1.continuousOn.mono hseg) ?_
      rw [interior_Icc]
      intro x hx
      exact hd_pos x ⟨hx.1, hx.2.le⟩
    have hlt := hsm ⟨le_rfl, hs₁_pos.le⟩ ⟨hs₁_pos.le, le_rfl⟩ hs₁_pos
    change maxPowerSol 1 r₀ 0 < r s₁ at hlt
    rwa [hr0_eq] at hlt
  have htrue := catenary_quadrature_of_deriv_pos hopen hconn hivp hs₁_pos.le hseg
    fun t ht ↦ hd_pos t ⟨ht.1, ht.2.le⟩
  rw [abs_of_pos (sub_pos.mpr hr0_gt1)] at htrue
  refine ⟨s₁, hs₁_mem, hs₁_pos, hr_gt, fun hfalse ↦ ?_⟩
  have heq_int :
      (∫ u in r₀..(r s₁), 1 / √(u ^ 2 * (u - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2)) =
        ∫ u in r₀..(r s₁), 1 / (u * √(u ^ 2 * (u - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2)) :=
    hfalse.trans htrue.symm
  let f₁ : ℝ → ℝ := fun u ↦ 1 / (u * √(u ^ 2 * (u - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2))
  let f₂ : ℝ → ℝ := fun u ↦ 1 / √(u ^ 2 * (u - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2)
  have hpoly_pos : ∀ u ∈ Ioc r₀ (r s₁),
      0 < u ^ 2 * (u - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2 := by
    intro u hu
    have hu1 : 0 < u - 1 := by linarith [hu.1, hr0_gt1]
    have hr01 : 0 < r₀ - 1 := sub_pos.mpr hr0_gt1
    have hmul : r₀ * (r₀ - 1) < u * (u - 1) :=
      mul_lt_mul'' hu.1 (sub_lt_sub_right hu.1 1) hr0_pos.le hr01.le
    have hsq : (r₀ * (r₀ - 1)) ^ 2 < (u * (u - 1)) ^ 2 :=
      pow_lt_pow_left₀ hmul (mul_nonneg hr0_pos.le hr01.le) two_ne_zero
    linarith [show (u * (u - 1)) ^ 2 = u ^ 2 * (u - 1) ^ 2 by ring,
      show (r₀ * (r₀ - 1)) ^ 2 = r₀ ^ 2 * (r₀ - 1) ^ 2 by ring]
  have hsub_pos : ∀ u ∈ Ioc r₀ (r s₁), 0 < f₂ u - f₁ u := by
    intro u hu
    have hp := hpoly_pos u hu
    have hs := Real.sqrt_pos.mpr hp
    have hu_gt1 : 1 < u := hr0_gt1.trans hu.1
    have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
    dsimp [f₁, f₂]
    rw [sub_pos, div_lt_div_iff₀ (mul_pos hu_pos hs) hs, one_mul, one_mul]
    nlinarith
  have hint1 : IntervalIntegrable f₁ volume r₀ (r s₁) := by
    have h_int_pos : 0 < ∫ u in r₀..(r s₁), f₁ u := by
      rw [htrue]
      exact div_pos hs₁_pos (mul_pos hr0_pos (sub_pos.mpr hr0_gt1))
    by_contra hnot1
    have h0 := intervalIntegral.integral_undef hnot1
    linarith
  have hint2 : IntervalIntegrable f₂ volume r₀ (r s₁) := by
    refine (hint1.continuousOn_mul continuousOn_id).congr fun u hu ↦ ?_
    rw [uIoc_of_le hr_gt.le] at hu
    have hu_ne : u ≠ 0 := (hr0_pos.trans hu.1).ne'
    simp only [id_eq, f₁, f₂]
    field_simp [hu_ne]
  let m : ℝ := (r₀ + r s₁) / 2
  have hm_gt : r₀ < m := by dsimp [m, r₀, r] at *; linarith [hr_gt]
  have hm_lt : m < r s₁ := by dsimp [m, r₀, r] at *; linarith [hr_gt]
  have hdiff_cont : ContinuousOn (fun u ↦ f₂ u - f₁ u) (Icc m (r s₁)) := by
    intro u hu
    have hu_ioc : u ∈ Ioc r₀ (r s₁) := ⟨hm_gt.trans_le hu.1, hu.2⟩
    have hp := hpoly_pos u hu_ioc
    have hs_ne : √(u ^ 2 * (u - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hp).ne'
    have hu_ne : u ≠ 0 := (hr0_pos.trans hu_ioc.1).ne'
    have hpoly_c : ContinuousAt (fun w : ℝ ↦ w ^ 2 * (w - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2) u := by
      fun_prop
    have hsqrt_c : ContinuousAt (fun w : ℝ ↦ √(w ^ 2 * (w - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2)) u :=
      Real.continuous_sqrt.continuousAt.comp hpoly_c
    have hf2_c : ContinuousAt f₂ u := continuousAt_const.div hsqrt_c hs_ne
    have hf1_c : ContinuousAt f₁ u :=
      continuousAt_const.div (continuousAt_id.mul hsqrt_c) (mul_ne_zero hu_ne hs_ne)
    exact (hf2_c.sub hf1_c).continuousWithinAt
  have hpos_right : 0 < ∫ u in m..(r s₁), (f₂ u - f₁ u) :=
    intervalIntegral.integral_pos hm_lt hdiff_cont
      (fun u hu ↦ (hsub_pos u ⟨hm_gt.trans hu.1, hu.2⟩).le)
      ⟨m, ⟨le_rfl, hm_lt.le⟩, hsub_pos m ⟨hm_gt, hm_lt.le⟩⟩
  have hnonneg_left : 0 ≤ ∫ u in r₀..m, (f₂ u - f₁ u) := by
    refine intervalIntegral.integral_nonneg hm_gt.le fun u hu ↦ ?_
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · dsimp [f₁, f₂]
      simp
    · exact (hsub_pos u ⟨hgt, hu.2.trans hm_lt.le⟩).le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hint2.sub hint1).mono_set
      (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hm_gt.le, hm_lt.le⟩))))
    ((hint2.sub hint1).mono_set
      (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hm_gt.le, hm_lt.le⟩))))
  have hdiff_int : (∫ u in r₀..(r s₁), (f₂ u - f₁ u)) = 0 := by
    rw [intervalIntegral.integral_sub hint2 hint1]
    dsimp [r₀, r, f₁, f₂] at *
    linarith [heq_int]
  linarith

/-- **Erratum 3 counterexample (`arXiv:2405.12947v1`, Section 2, Thm. `t1`(2), lines 246 & 261)**:
If `T > 0` is the period of `r(·; 1 / 4) = maxPowerSol 1 (1 / 4)`, then
`r(0 + T; 1 / 4) = r(0; 1 / 4) = 1 / 4 ≠ 3 / 4 = r(0; 1 - 1 / 4)`. The true symmetry holds
at the half-period `T / 2`: `r(s + T / 2; r₀) = r(s; 1 - r₀)`. -/
theorem erratum_3_counterexample {T : ℝ}
    (hper : ∀ s : ℝ, maxPowerSol 1 (1 / 4) (s + T) = maxPowerSol 1 (1 / 4) s) :
    maxPowerSol 1 (1 / 4) (0 + T) ≠ maxPowerSol 1 (1 - (1 / 4 : ℝ)) 0 := by
  rw [hper 0, maxPowerSol_zero, maxPowerSol_zero]
  norm_num

/-- **Erratum 4 counterexample (`arXiv:2405.12947v1`, Section 3, Thm. `t4`, lines 429, 433, 442)**:
For any even differentiable function `r` on `(-s₁, s₁)` with `0 < s₁`, `deriv r (-s) = -deriv r s`,
so `deriv r` cannot tend to `+∞` (`atTop`) simultaneously as `s → (-s₁)⁺` and as `s → s₁⁻`. -/
theorem erratum_4_counterexample {s₁ : ℝ} (hs₁ : 0 < s₁) {r : ℝ → ℝ}
    (heven : Function.Even r) (hdiff : DifferentiableOn ℝ r (Ioo (-s₁) s₁)) :
    ¬ (Tendsto (deriv r) (𝓝[>] (-s₁)) atTop ∧ Tendsto (deriv r) (𝓝[<] s₁) atTop) := by
  rintro ⟨hleft, hright⟩
  have hodd : ∀ s ∈ Ioo (-s₁) s₁, deriv r (-s) = -deriv r s := by
    intro s hs
    have hs_neg : -s ∈ Ioo (-s₁) s₁ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hd1 : HasDerivAt r (deriv r (-s)) (-s) :=
      (hdiff.differentiableAt (Ioo_mem_nhds hs_neg.1 hs_neg.2)).hasDerivAt
    have hd2 : HasDerivAt (r ∘ Neg.neg) (-deriv r (-s)) s := by
      simpa using hd1.comp s (hasDerivAt_neg s)
    have hcongr : (r ∘ Neg.neg) = r := funext fun t ↦ heven t
    rw [hcongr] at hd2
    have hd3 : HasDerivAt r (deriv r s) s :=
      (hdiff.differentiableAt (Ioo_mem_nhds hs.1 hs.2)).hasDerivAt
    linarith [hd2.unique hd3]
  have hmap : Tendsto (fun s : ℝ ↦ -s) (𝓝[>] (-s₁)) (𝓝[<] s₁) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun s : ℝ ↦ -s) (𝓝 (-s₁)) (𝓝 (- -s₁)) :=
        continuous_neg.continuousAt.tendsto
      rw [neg_neg] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [mem_Iio]
      linarith [mem_Ioi.mp hs]
  have hcomp : Tendsto (fun s ↦ deriv r (-s)) (𝓝[>] (-s₁)) atTop := hright.comp hmap
  have hev_eq : (fun s ↦ deriv r (-s)) =ᶠ[𝓝[>] (-s₁)] (fun s ↦ -deriv r s) := by
    filter_upwards [Ioo_mem_nhdsGT (neg_lt_self hs₁)] with s hs
    exact hodd s hs
  have hneg_top : Tendsto (fun s ↦ -deriv r s) (𝓝[>] (-s₁)) atTop := hcomp.congr' hev_eq
  have hbot : Tendsto (deriv r) (𝓝[>] (-s₁)) atBot := by
    have h0 := tendsto_neg_atTop_atBot.comp hneg_top
    refine h0.congr fun s ↦ ?_
    simp
  have hne_bot : (𝓝[>] (-s₁)).NeBot := nhdsGT_neBot (-s₁)
  have hboth := (hleft.eventually_gt_atTop 0).and (hbot.eventually_lt_atBot 0)
  obtain ⟨x, hx1, hx2⟩ := hboth.exists
  linarith

/-- **Erratum 5 counterexample (`arXiv:2405.12947v1`, Section 3, Thm. `t4`(1) line 431 and
Thm. `t6` line 471)**:
For `α = -1 ≤ -1` and `r₀ = 100 > 1`, the genuine maximal solution `r = maxPowerSol (-1) 100`
is **not** globally concave on `maxPowerDomain (-1) 100`: using the exact rational first integral
`((r - 1)² / r⁴) r'² - (2 r - 1) / r² = const`, at the interior point `s_* > 0` where
`r(s_*) = 3`, we have `r'(s_*)² = 433881 / 40000` and `r''(s_*) = 24627 / 80000 > 0`.
Likewise, for `α = -99 / 100 ∈ (-1, 0)` and `r₀ = 99 ∈ (1, 1 / (α + 1)) = (1, 100)`, the vertical
acceleration of `(eqs2)` at `(u, v) = (3, 10)` is `9427 / 600 > 0` rather than `< 0`. -/
theorem erratum_5_counterexample :
    ¬ ConcaveOn ℝ (maxPowerDomain (-1) 100) (maxPowerSol (-1) 100) ∧
      0 < (((-99 / 100 + 2) * (3 : ℝ) - 2) * (10 : ℝ) ^ 2 +
        ((-99 / 100 + 1) * (3 : ℝ) - 1) * (3 : ℝ) ^ 2) / ((3 : ℝ) * ((3 : ℝ) - 1)) := by
  refine ⟨?_, by norm_num⟩
  intro hconc
  let r := maxPowerSol (-1) 100
  have hivp := isPowerCatenaryIVP_maxPowerSol (α := -1) (r₀ := 100) (by norm_num) (by norm_num)
  have hivp' := hivp
  rw [isPowerCatenaryIVP_iff] at hivp'
  obtain ⟨h0D, hode, hr0, hdr0, _⟩ := hivp'
  rw [isPowerCatenaryODE_iff] at hode
  have hopen := isOpen_maxPowerDomain (-1) 100
  have hconn := isPreconnected_maxPowerDomain (-1) 100
  have hfi : ∀ s ∈ maxPowerDomain (-1) 100,
      ((r s - 1) ^ 2 / r s ^ 4) * deriv r s ^ 2 - (2 * r s - 1) / r s ^ 2 =
        -(199 : ℝ) / 10000 := by
    let Φ : ℝ → ℝ := fun s ↦
      ((r s - 1) ^ 2 / r s ^ 4) * deriv r s ^ 2 - (2 * r s - 1) / r s ^ 2
    have hΦ_deriv : ∀ s ∈ maxPowerDomain (-1) 100, HasDerivAt Φ 0 s := by
      intro s hs
      have hgt1 : 1 < r s := one_lt_maxPowerSol (by norm_num) hs
      have hr_ne : r s ≠ 0 := (zero_lt_one.trans hgt1).ne'
      have hsub_ne : r s - 1 ≠ 0 := (sub_pos.mpr hgt1).ne'
      have hrs_cd : ContDiffAt ℝ 2 r s := hode.1.contDiffAt (hopen.mem_nhds hs)
      have hdr : HasDerivAt r (deriv r s) s := (hrs_cd.differentiableAt two_ne_zero).hasDerivAt
      have hddr : HasDerivAt (deriv r) (deriv (deriv r) s) s :=
        (differentiableAt_deriv_of_contDiffAt_two hrs_cd).hasDerivAt
      have heq := hode.2 s hs
      have h1 : HasDerivAt (fun t : ℝ ↦ (r t - 1) ^ 2 / r t ^ 4)
          ((2 * (r s - 1) * deriv r s * r s ^ 4 -
            (r s - 1) ^ 2 * (4 * r s ^ 3 * deriv r s)) / (r s ^ 4) ^ 2) s := by
        have hp1 : HasDerivAt (fun t : ℝ ↦ (r t - 1) ^ 2) (2 * (r s - 1) * deriv r s) s := by
          simpa [sq] using ((hdr.sub_const 1).fun_mul (hdr.sub_const 1)).congr_deriv (by ring)
        have hp2 : HasDerivAt (fun t : ℝ ↦ r t ^ 4) (4 * r s ^ 3 * deriv r s) s := by
          have h2' : HasDerivAt (fun t : ℝ ↦ r t ^ 2) (2 * r s * deriv r s) s := by
            simpa [sq] using (hdr.fun_mul hdr).congr_deriv (by ring)
          simpa [show ∀ u : ℝ, u ^ 4 = u ^ 2 * u ^ 2 by intro u; ring] using
            (h2'.fun_mul h2').congr_deriv (by ring)
        exact hp1.div hp2 (pow_ne_zero 4 hr_ne)
      have h2 : HasDerivAt (fun t : ℝ ↦ (2 * r t - 1) / r t ^ 2)
          (((2 * deriv r s) * r s ^ 2 - (2 * r s - 1) * (2 * r s * deriv r s)) /
            (r s ^ 2) ^ 2) s := by
        have hp2 : HasDerivAt (fun t : ℝ ↦ r t ^ 2) (2 * r s * deriv r s) s := by
          simpa [sq] using (hdr.fun_mul hdr).congr_deriv (by ring)
        exact ((hdr.const_mul 2).sub_const 1).div hp2 (pow_ne_zero 2 hr_ne)
      have hdsq : HasDerivAt (fun t : ℝ ↦ deriv r t ^ 2)
          (2 * deriv r s * deriv (deriv r) s) s := by
        simpa [sq] using (hddr.fun_mul hddr).congr_deriv (by ring)
      have htot := (h1.fun_mul hdsq).sub h2
      refine htot.congr_deriv ?_
      have hdd_eq : deriv (deriv r) s =
          (((-1 + 2) * r s - 2) * deriv r s ^ 2 + ((-1 + 1) * r s - 1) * r s ^ 2) /
            (r s * (r s - 1)) := by
        rw [eq_div_iff (mul_ne_zero hr_ne hsub_ne)]
        linarith
      rw [hdd_eq]
      field_simp [hr_ne, hsub_ne]
      ring
    intro s hs
    have hconst := hopen.is_const_of_deriv_eq_zero hconn
      (fun t ht ↦ (hΦ_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hΦ_deriv t ht).deriv) hs h0D
    dsimp [Φ] at hconst
    change ((r s - 1) ^ 2 / r s ^ 4) * deriv r s ^ 2 - (2 * r s - 1) / r s ^ 2 =
      ((maxPowerSol (-1) 100 0 - 1) ^ 2 / maxPowerSol (-1) 100 0 ^ 4) *
        deriv (maxPowerSol (-1) 100) 0 ^ 2 -
        (2 * maxPowerSol (-1) 100 0 - 1) / maxPowerSol (-1) 100 0 ^ 2 at hconst
    rw [hr0, hdr0] at hconst
    linarith [show ((100 - 1) ^ 2 / (100 : ℝ) ^ 4) * 0 ^ 2 - (2 * 100 - 1) / (100 : ℝ) ^ 2 =
      -(199 : ℝ) / 10000 by norm_num]
  have hanti_dom : AntitoneOn (deriv r) (maxPowerDomain (-1) 100) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hmid : (x + y) / 2 ∈ maxPowerDomain (-1) 100 := by
        convert hconc.1 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) using 1
        rw [smul_eq_mul, smul_eq_mul]
        ring
      have hsec1 : (r ((x + y) / 2) - r x) / ((x + y) / 2 - x) ≤ deriv r x := by
        have hlim : Tendsto (slope r x) (𝓝[>] x) (𝓝 (deriv r x)) :=
          (((hode.1.contDiffAt (hopen.mem_nhds hx)).differentiableAt
            two_ne_zero).hasDerivAt.tendsto_slope).mono_left (nhdsGT_le_nhdsNE x)
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT (show x < (x + y) / 2 by linarith)] with t ht
        rw [slope_def_field]
        have ht_mem : t ∈ maxPowerDomain (-1) 100 :=
          hconn.ordConnected.out hx hmid ⟨ht.1.le, ht.2.le⟩
        let a : ℝ := ((x + y) / 2 - t) / ((x + y) / 2 - x)
        let b : ℝ := (t - x) / ((x + y) / 2 - x)
        have hden_pos : 0 < (x + y) / 2 - x := by linarith
        have ha : 0 ≤ a := div_nonneg (by linarith [ht.2]) hden_pos.le
        have hb : 0 ≤ b := div_nonneg (by linarith [ht.1]) hden_pos.le
        have hab : a + b = 1 := by
          dsimp [a, b]; rw [← add_div, sub_add_sub_cancel, div_self hden_pos.ne']
        have hcomb : a • x + b • ((x + y) / 2) = t := by
          rw [smul_eq_mul, smul_eq_mul]
          dsimp [a, b]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden_pos.ne']
          ring
        have hc := hconc.2 hx hmid ha hb hab
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
        dsimp [a, b] at hc
        rw [div_le_div_iff₀ hden_pos (sub_pos.mpr ht.1)]
        have hmul_c : ((x + y) / 2 - t) * r x + (t - x) * r ((x + y) / 2) ≤
            r t * ((x + y) / 2 - x) := by
          have := mul_le_mul_of_nonneg_right hc hden_pos.le
          have hsimp : (((x + y) / 2 - t) / ((x + y) / 2 - x) * r x +
              (t - x) / ((x + y) / 2 - x) * r ((x + y) / 2)) * ((x + y) / 2 - x) =
              ((x + y) / 2 - t) * r x + (t - x) * r ((x + y) / 2) := by
            rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hden_pos.ne',
              div_mul_eq_mul_div, div_mul_cancel₀ _ hden_pos.ne']
          linarith
        nlinarith
      have hsec2 : deriv r y ≤ (r y - r ((x + y) / 2)) / (y - (x + y) / 2) := by
        have hlim : Tendsto (slope r y) (𝓝[<] y) (𝓝 (deriv r y)) :=
          (((hode.1.contDiffAt (hopen.mem_nhds hy)).differentiableAt
            two_ne_zero).hasDerivAt.tendsto_slope).mono_left (nhdsLT_le_nhdsNE y)
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT (show (x + y) / 2 < y by linarith)] with t ht
        rw [slope_def_field]
        have ht_mem : t ∈ maxPowerDomain (-1) 100 :=
          hconn.ordConnected.out hmid hy ⟨ht.1.le, ht.2.le⟩
        have hden_pos : 0 < y - (x + y) / 2 := by linarith
        let a : ℝ := (y - t) / (y - (x + y) / 2)
        let b : ℝ := (t - (x + y) / 2) / (y - (x + y) / 2)
        have ha : 0 ≤ a := div_nonneg (by linarith [ht.2]) hden_pos.le
        have hb : 0 ≤ b := div_nonneg (by linarith [ht.1]) hden_pos.le
        have hab : a + b = 1 := by
          dsimp [a, b]; rw [← add_div, sub_add_sub_cancel, div_self hden_pos.ne']
        have hcomb : a • ((x + y) / 2) + b • y = t := by
          rw [smul_eq_mul, smul_eq_mul]
          dsimp [a, b]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden_pos.ne']
          ring
        have hc := hconc.2 hmid hy ha hb hab
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
        dsimp [a, b] at hc
        have hmul_c : (y - t) * r ((x + y) / 2) + (t - (x + y) / 2) * r y ≤
            r t * (y - (x + y) / 2) := by
          have := mul_le_mul_of_nonneg_right hc hden_pos.le
          have hsimp : ((y - t) / (y - (x + y) / 2) * r ((x + y) / 2) +
              (t - (x + y) / 2) / (y - (x + y) / 2) * r y) * (y - (x + y) / 2) =
              (y - t) * r ((x + y) / 2) + (t - (x + y) / 2) * r y := by
            rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hden_pos.ne',
              div_mul_eq_mul_div, div_mul_cancel₀ _ hden_pos.ne']
          linarith
        have hneg_pos : 0 < y - t := sub_pos.mpr ht.2
        have hneg_slope : (r t - r y) / (t - y) = (r y - r t) / (y - t) := by
          rw [div_eq_div_iff (sub_ne_zero.mpr ht.2.ne) hneg_pos.ne']
          ring
        rw [hneg_slope, div_le_div_iff₀ hneg_pos hden_pos]
        nlinarith
      have hmid_ineq : (r y - r ((x + y) / 2)) / (y - (x + y) / 2) ≤
          (r ((x + y) / 2) - r x) / ((x + y) / 2 - x) := by
        have h1 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (x + y) / 2 := by
          rw [smul_eq_mul, smul_eq_mul]; ring
        have hc := hconc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
        rw [h1, smul_eq_mul, smul_eq_mul] at hc
        have hd1 : 0 < y - (x + y) / 2 := by linarith
        have hd2 : 0 < (x + y) / 2 - x := by linarith
        rw [div_le_div_iff₀ hd1 hd2]
        nlinarith
      linarith
  have hex_lt : ∃ s₁ ∈ maxPowerDomain (-1) 100, r s₁ < 3 := by
    by_contra hall
    push Not at hall
    have hg_pair := isGlobalPowerIVP_of_compact_bounds (α := -1) (r₀ := 100)
      (a := 3) (b := 100) (M := 20000) (by norm_num) (by norm_num) (by norm_num)
      (by intro hmem; norm_num at hmem) ?_
    · have huniv : maxPowerDomain (-1) 100 = univ := hg_pair.2
      have hheq0 := hode.2 0 h0D
      rw [hr0, hdr0] at hheq0
      have hddr0 : deriv (deriv r) 0 = -100 / 99 := by norm_num at hheq0; linarith
      have hdr1_lt : deriv r 1 < 0 := by
        by_contra hge
        push Not at hge
        have hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ deriv r t := fun t ht ↦ by
          have := hanti_dom (huniv ▸ mem_univ t) (huniv ▸ mem_univ 1) ht.2
          linarith
        have h0_ge : 0 ≤ deriv (deriv r) 0 := by
          have hlim : Tendsto (slope (deriv r) 0) (𝓝[>] 0) (𝓝 (deriv (deriv r) 0)) :=
            ((differentiableAt_deriv_of_contDiffAt_two
              (hode.1.contDiffAt (hopen.mem_nhds h0D))).hasDerivAt.tendsto_slope).mono_left
              (nhdsGT_le_nhdsNE 0)
          refine ge_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          rw [slope_def_field, sub_zero]
          change 0 ≤ (deriv r t - deriv (maxPowerSol (-1) 100) 0) / t
          rw [hdr0, sub_zero]
          exact div_nonneg (hnonneg t ⟨ht.1.le, ht.2.le⟩) ht.1.le
        linarith
      have hr_upper : ∀ t : ℝ, 1 ≤ t → r t ≤ r 1 + deriv r 1 * (t - 1) := by
        intro t ht
        rcases eq_or_lt_of_le ht with rfl | hlt
        · simp
        · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope r (deriv r) hlt
            (hode.1.continuousOn.mono (huniv ▸ subset_univ _))
            (fun x _ ↦ ((hode.1.contDiffAt
              (hopen.mem_nhds (huniv ▸ mem_univ x))).differentiableAt two_ne_zero).hasDerivAt)
          have hle_c : deriv r c ≤ deriv r 1 :=
            hanti_dom (huniv ▸ mem_univ 1) (huniv ▸ mem_univ c) hc.1.le
          have hpos : 0 < t - 1 := sub_pos.mpr hlt
          rw [eq_div_iff hpos.ne'] at hslope
          nlinarith
      have hle100_1 : r 1 ≤ 100 := by
        have hmono_nonpos : ∀ x ∈ Icc (0 : ℝ) 1, deriv r x ≤ 0 := fun x hx ↦ by
          have := hanti_dom h0D (huniv ▸ mem_univ x) hx.1
          change deriv r x ≤ deriv (maxPowerSol (-1) 100) 0 at this
          rwa [hdr0] at this
        have hant_r : AntitoneOn r (Icc (0 : ℝ) 1) :=
          antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
            (hode.1.continuousOn.mono (huniv ▸ subset_univ _))
            (by rw [interior_Icc]; intro x hx
                exact (hode.1.differentiableOn two_ne_zero).mono
                  (Ioo_subset_Icc_self.trans (huniv ▸ subset_univ _)) x hx)
            (by rw [interior_Icc]; intro x hx; exact hmono_nonpos x (Ioo_subset_Icc_self hx))
        have := hant_r ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
        change r 1 ≤ maxPowerSol (-1) 100 0 at this
        rwa [hr0] at this
      have hpos_div : 0 < (100 : ℝ) / (-deriv r 1) :=
        div_pos (by norm_num) (neg_pos.mpr hdr1_lt)
      have hbad := hr_upper (1 + (100 : ℝ) / (-deriv r 1)) (by linarith)
      have hge_3 := hall (1 + (100 : ℝ) / (-deriv r 1)) (huniv ▸ mem_univ _)
      have hneg_dr : -deriv r 1 ≠ 0 := (neg_pos.mpr hdr1_lt).ne'
      have hcancel : deriv r 1 * ((100 : ℝ) / (-deriv r 1)) = -100 := by
        calc deriv r 1 * ((100 : ℝ) / (-deriv r 1))
            = -((-deriv r 1) * ((100 : ℝ) / (-deriv r 1))) := by ring
          _ = -100 := by rw [mul_div_cancel₀ _ hneg_dr]
      linarith
    · intro I r' hI_open hI_conn hivp_I s hs
      have hsub := subset_and_eqOn_maxPowerSol_of_isPowerCatenaryIVP (by norm_num) (by norm_num)
        hI_open hI_conn hivp_I
      have hsD : s ∈ maxPowerDomain (-1) 100 := hsub.1 hs
      have hrr : r' s = r s := hsub.2 hs
      have hdd : deriv r' s = deriv r s := Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (hI_open.mem_nhds hs) fun t ht ↦ hsub.2 ht)
      rw [hrr, hdd]
      have hge := hall s hsD
      have hle100 : r s ≤ 100 := by
        rcases le_total 0 s with hnonneg | hnonpos
        · have hseg0 : Icc 0 s ⊆ maxPowerDomain (-1) 100 := hconn.ordConnected.out h0D hsD
          have hant_r : AntitoneOn r (Icc 0 s) :=
            antitoneOn_of_deriv_nonpos (convex_Icc 0 s) (hode.1.continuousOn.mono hseg0)
              (by rw [interior_Icc]; intro x hx
                  exact (hode.1.differentiableOn two_ne_zero).mono
                    (Ioo_subset_Icc_self.trans hseg0) x hx)
              (by rw [interior_Icc]; intro x hx
                  have := hanti_dom h0D (hseg0 (Ioo_subset_Icc_self hx)) hx.1.le
                  change deriv r x ≤ deriv (maxPowerSol (-1) 100) 0 at this
                  rwa [hdr0] at this)
          have := hant_r ⟨le_rfl, hnonneg⟩ ⟨hnonneg, le_rfl⟩ hnonneg
          change r s ≤ maxPowerSol (-1) 100 0 at this
          rwa [hr0] at this
        · have hseg0 : Icc s 0 ⊆ maxPowerDomain (-1) 100 := hconn.ordConnected.out hsD h0D
          have hmono_r : MonotoneOn r (Icc s 0) :=
            monotoneOn_of_deriv_nonneg (convex_Icc s 0) (hode.1.continuousOn.mono hseg0)
              (by rw [interior_Icc]; intro x hx
                  exact (hode.1.differentiableOn two_ne_zero).mono
                    (Ioo_subset_Icc_self.trans hseg0) x hx)
              (by rw [interior_Icc]; intro x hx
                  have := hanti_dom (hseg0 (Ioo_subset_Icc_self hx)) h0D hx.2.le
                  change deriv (maxPowerSol (-1) 100) 0 ≤ deriv r x at this
                  rwa [hdr0] at this)
          have := hmono_r ⟨le_rfl, hnonpos⟩ ⟨hnonpos, le_rfl⟩ hnonpos
          change r s ≤ maxPowerSol (-1) 100 0 at this
          rwa [hr0] at this
      have hfi_s := hfi s hsD
      have hpos_r : 0 < r s := by linarith
      have hsub1 : 2 ≤ r s - 1 := by linarith
      have hsq_pos : 0 < (r s - 1) ^ 2 / r s ^ 4 := div_pos (by positivity) (by positivity)
      have hbound_sq : deriv r s ^ 2 ≤ 20000 ^ 2 := by
        have h1 : ((r s - 1) ^ 2 / r s ^ 4) * deriv r s ^ 2 ≤ 2 := by
          have : (2 * r s - 1) / r s ^ 2 ≤ 2 := by
            rw [div_le_iff₀ (sq_pos_of_pos hpos_r)]
            nlinarith
          linarith
        have hcoef : 1 / 100 ^ 4 ≤ (r s - 1) ^ 2 / r s ^ 4 := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          set u : ℝ := r s ^ 2
          have hu_le : u ≤ 100 ^ 2 := by dsimp [u]; nlinarith
          have hu_nonneg : 0 ≤ u := sq_nonneg (r s)
          have hpow4 : r s ^ 4 ≤ 100 ^ 4 := by
            calc r s ^ 4 = u ^ 2 := by dsimp [u]; ring
              _ ≤ (100 ^ 2) ^ 2 := by nlinarith
              _ = 100 ^ 4 := by norm_num
          nlinarith [sq_nonneg (r s - 1)]
        have hmul_le := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (deriv r s))
        norm_num at hmul_le h1
        have hsq_big : deriv r s ^ 2 ≤ 2 * 100000000 := by linarith
        nlinarith
      refine ⟨⟨hge, hle100⟩, ?_⟩
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (deriv r s + 20000), sq_nonneg (deriv r s - 20000)]
  obtain ⟨s₁, hs₁D, hrs₁_lt⟩ := hex_lt
  have hseg : uIcc 0 s₁ ⊆ maxPowerDomain (-1) 100 := hconn.ordConnected.uIcc_subset h0D hs₁D
  have hivt := intermediate_value_uIcc (hode.1.continuousOn.mono hseg)
  have h3_mem : (3 : ℝ) ∈ uIcc (r 0) (r s₁) := by
    change (3 : ℝ) ∈ uIcc (maxPowerSol (-1) 100 0) (r s₁)
    rw [hr0, uIcc_of_ge (hrs₁_lt.le.trans (by norm_num))]
    exact ⟨hrs₁_lt.le, by norm_num⟩
  obtain ⟨sStar, hsStar_uIcc, hrsStar⟩ := hivt h3_mem
  have hsStar_D : sStar ∈ maxPowerDomain (-1) 100 := hseg hsStar_uIcc
  have hfi_sStar := hfi sStar hsStar_D
  dsimp [r] at hfi_sStar
  rw [hrsStar] at hfi_sStar
  ring_nf at hfi_sStar
  have hdr_sq : deriv r sStar ^ 2 = 433881 / 40000 := by
    change -5 / 9 + deriv r sStar ^ 2 * (4 / 81) = -199 / 10000 at hfi_sStar
    rw [mul_comm _ (4 / 81 : ℝ)] at hfi_sStar
    linarith
  have heq_sStar := hode.2 sStar hsStar_D
  rw [hrsStar, hdr_sq] at heq_sStar
  norm_num at heq_sStar
  have hddr_pos : 0 < deriv (deriv r) sStar := by
    change (6 : ℝ) * deriv (deriv r) sStar = 73881 / 40000 at heq_sStar
    linarith
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen sStar hsStar_D
  have hlim : Tendsto (slope (deriv r) sStar) (𝓝[>] sStar) (𝓝 (deriv (deriv r) sStar)) :=
    ((differentiableAt_deriv_of_contDiffAt_two
      (hode.1.contDiffAt (hopen.mem_nhds hsStar_D))).hasDerivAt.tendsto_slope).mono_left
      (nhdsGT_le_nhdsNE sStar)
  have hnonpos : deriv (deriv r) sStar ≤ 0 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right sStar hδ_pos)] with t ht
    have htD : t ∈ maxPowerDomain (-1) 100 := by
      refine hball (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2]
    have hle := hanti_dom hsStar_D htD ht.1.le
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_pos.mpr ht.1).le
  linarith

/-- **Erratum 6 counterexample (`arXiv:2405.12947v1`, Section 1, line 58; Section 2, Remark 2.2,
line 151)**:
The classical Euclidean catenary `y(x) = a cosh((x - b) / a)` satisfies `y y'' = 1 + y'^2`
(`classicalCatenary_mul_deriv_deriv`), not `y y'' = √(1 + y'^2)`
(`classicalCatenary_mul_deriv_deriv_ne_sqrt`). -/
theorem erratum_6_counterexample {a b x : ℝ} (ha : 0 < a) (hxb : x ≠ b) :
    classicalCatenary a b x * deriv (deriv (classicalCatenary a b)) x =
        1 + deriv (classicalCatenary a b) x ^ 2 ∧
      classicalCatenary a b x * deriv (deriv (classicalCatenary a b)) x ≠
        √(1 + deriv (classicalCatenary a b) x ^ 2) :=
  ⟨classicalCatenary_mul_deriv_deriv ha.ne', classicalCatenary_mul_deriv_deriv_ne_sqrt ha.ne' hxb⟩

end

end Papers.arxiv_2405_12947
