module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Raghurama Rao, K. S. Shrinath, Ankit
   Ruhi, Veeredhi Vasudeva Rao, "A Flexible Velocity Boltzmann Scheme for Convection-Diffusion
   Equations", arXiv:2409.20101, https://arxiv.org/abs/2409.20101. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20101.BentonPlatzmanHeatPotential

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Benton--Platzman Sinusoidal Viscous Burgers Solution

Formalizes the exact Cole--Hopf solution `bentonExactSol` for Section 9, Test Case 7 (Sinusoidal
wave problem) of `arXiv:2409.20101v1` (`TV-KFDS_V1.1.tex`, lines 1949--1956) under standard Lean
axioms on `BentonPlatzmanHeatPotential` and `TauCeti.PDE` Cole--Hopf carriers:

1. **Initial and boundary properties**: closed-form Fourier--Bessel ratio formula
   `bentonExactSol_eq`, exact initial profile $u_{\mathrm{exact}}(x, 0) = -\sin(\pi x)$, spatial
   oddness, and homogeneous Dirichlet vanishing
   $u_{\mathrm{exact}}(-1, t) = u_{\mathrm{exact}}(0, t) = u_{\mathrm{exact}}(1, t) = 0$ for all
   $t \ge 0$.
2. **Regularity and classical PDE verification**: joint continuity on
   $\mathbb{R} \times [0, \infty)$, `IsClassicalViscousBurgersOn` on $\Omega \times I$ for any
   open $\Omega \subseteq \mathbb{R}$ and $I \subseteq (0, \infty)$ (in particular on $(-1, 1)
   \times I$ with spatial continuity on $[-1, 1]$ and Dirichlet boundary conditions
   $u(-1, t) = u(1, t) = 0$ via `bentonExactSol_tc7_dirichlet_problem`), and
   `IsDirichletViscousBurgersOn` on $[0, 1] \times I$ for $I \subseteq (0, \infty)$.
3. **One-sided evolution at $t = 0$ and divergence for $t < 0$**: right-hand
   `HasDerivWithinAt` on $[0, \infty)$ satisfies both the heat equation for `bentonHeatPotential`
   and the viscous Burgers equation for `bentonExactSol` at every $t \ge 0$ including $t = 0$,
   whereas `not_summable_bentonCosTerm_neg_time` proves that the defining Fourier--Bessel cosine
   series diverges everywhere for $t < 0$, restricting the domain of definition to $t \ge 0$.

## Main declarations

* `Papers.arxiv_2409_20101.bentonExactSol`
* `Papers.arxiv_2409_20101.bentonExactSol_eq`, `bentonExactSol_zero_time`,
  `bentonExactSol_neg_space`, `bentonExactSol_zero_left`, `bentonExactSol_one_left`,
  `bentonExactSol_neg_one_left`
* `Papers.arxiv_2409_20101.continuousOn_bentonExactSol`, `continuous_bentonExactSol_space`,
  `continuousOn_bentonExactSol_Icc`
* `Papers.arxiv_2409_20101.isClassicalViscousBurgersOn_bentonExactSol`,
  `isClassicalViscousBurgersOn_bentonExactSol_tc7_domain`,
  `isDirichletViscousBurgersOn_bentonExactSol`, `bentonExactSol_tc7_dirichlet_problem`
* `Papers.arxiv_2409_20101.hasDerivWithinAt_bentonHeatPotential_time_Ici`,
  `hasDerivWithinAt_bentonExactSol_time_Ici`, `not_summable_bentonCosTerm_neg_time`

## Source correspondence

* `TV-KFDS_V1.1.tex` (`arXiv:2409.20101v1`):
  Section 9, Test Case 7 (lines 1949--1956, `\label{TC_7_VISC_KFDS}`).

## Source discrepancies

* Section 9, Test Case 7 (`arXiv:2409.20101v1`): the Fourier--Bessel series defining
  `bentonHeatPotential` and `bentonExactSol` converges only for $t \ge 0$ and diverges everywhere
  for $t < 0$ (`not_summable_bentonCosTerm_neg_time`), so classical and Dirichlet
  `IsDirichletViscousBurgersOn` hold on $(0, \infty)$ (`Set.Ioi 0`), while the right-hand time
  derivative within $[0, \infty)$ satisfies the Burgers PDE at every $t \ge 0$ including $t = 0$
  (`hasDerivWithinAt_bentonExactSol_time_Ici`). For the printed denominator discrepancy, see
  `Papers/arxiv_2409_20101/BentonPlatzmanCounterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_20101

open Filter Set Topology TauCeti.PDE
open scoped Real

/-! ### 1. Exact Cole--Hopf solution and boundary/initial properties -/

/-- Exact Benton--Platzman sinusoidal viscous Burgers solution defined via the Cole--Hopf
transformation of `bentonHeatPotential`. -/
def bentonExactSol (ν x t : ℝ) : ℝ :=
  coleHopfTransform ν (bentonHeatPotential ν) x t

/-- Definitional expansion of `bentonExactSol`. -/
theorem bentonExactSol_def (ν : ℝ) :
    bentonExactSol ν = fun x t ↦ coleHopfTransform ν (bentonHeatPotential ν) x t := by rfl

/-- Pointwise evaluation of `bentonExactSol`. -/
@[simp, grind =]
theorem bentonExactSol_apply (ν x t : ℝ) :
    bentonExactSol ν x t = coleHopfTransform ν (bentonHeatPotential ν) x t := by rfl

/-- Closed-form Fourier--Bessel series representation of `bentonExactSol` for $\nu \ge 0$ and
$t \ge 0$. -/
theorem bentonExactSol_eq {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bentonExactSol ν x t =
      4 * Real.pi * ν *
        (∑' n : ℕ, ((n : ℝ) + 1) * bentonCoeff ν (n + 1) *
          Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
          Real.sin (((n : ℝ) + 1) * Real.pi * x)) /
        bentonHeatPotential ν x t := by
  rw [bentonExactSol_apply, coleHopfTransform_apply,
    (hasDerivAt_bentonHeatPotential_space hν ht x).deriv]
  ring

/-- Initial condition $u_{\mathrm{exact}}(x, 0) = -\sin(\pi x)$ for all $\nu > 0$ and
$x \in \mathbb{R}$. -/
theorem bentonExactSol_zero_time {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    bentonExactSol ν x 0 = -Real.sin (Real.pi * x) := by
  have heq : (fun y ↦ bentonHeatPotential ν y 0) =
      fun y ↦ Real.exp (-Real.cos (Real.pi * y) / (2 * Real.pi * ν)) :=
    funext fun y ↦ bentonHeatPotential_zero_time ν y
  have hcos : HasDerivAt (fun y ↦ -Real.cos (Real.pi * y) / (2 * Real.pi * ν))
      (Real.pi * Real.sin (Real.pi * x) / (2 * Real.pi * ν)) x := by
    have hd := (Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    exact ((hd.neg).div_const (2 * Real.pi * ν)).congr_deriv (by ring)
  have hderiv : deriv (fun y ↦ bentonHeatPotential ν y 0) x =
      Real.exp (-Real.cos (Real.pi * x) / (2 * Real.pi * ν)) *
        (Real.pi * Real.sin (Real.pi * x) / (2 * Real.pi * ν)) := by
    rw [heq]; exact hcos.exp.deriv
  rw [bentonExactSol_apply, coleHopfTransform_apply, hderiv, bentonHeatPotential_zero_time]
  have hne : Real.exp (-Real.cos (Real.pi * x) / (2 * Real.pi * ν)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hν.ne', Real.pi_ne_zero, hne]

/-- Spatial oddness $u_{\mathrm{exact}}(-x, t) = -u_{\mathrm{exact}}(x, t)$ for $\nu \ge 0$ and
$t \ge 0$. -/
theorem bentonExactSol_neg_space {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bentonExactSol ν (-x) t = -bentonExactSol ν x t := by
  have hcos : bentonHeatPotential ν (-x) t = bentonHeatPotential ν x t := by
    simp only [bentonHeatPotential_apply, mul_neg, Real.cos_neg]
  rw [bentonExactSol_eq hν (-x) ht, bentonExactSol_eq hν x ht, hcos]
  have hsin :
      (∑' n : ℕ, ((n : ℝ) + 1) * bentonCoeff ν (n + 1) *
        Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
        Real.sin (((n : ℝ) + 1) * Real.pi * -x)) =
      -(∑' n : ℕ, ((n : ℝ) + 1) * bentonCoeff ν (n + 1) *
        Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
        Real.sin (((n : ℝ) + 1) * Real.pi * x)) := by
    rw [← tsum_neg]; refine tsum_congr fun n ↦ ?_; rw [mul_neg, Real.sin_neg]; ring
  rw [hsin]; ring

/-- Homogeneous Dirichlet vanishing $u_{\mathrm{exact}}(0, t) = 0$ for $\nu \ge 0$ and
$t \ge 0$. -/
theorem bentonExactSol_zero_left {ν : ℝ} (hν : 0 ≤ ν) {t : ℝ} (ht : 0 ≤ t) :
    bentonExactSol ν 0 t = 0 := by
  rw [bentonExactSol_eq hν 0 ht]; simp

/-- Homogeneous Dirichlet vanishing $u_{\mathrm{exact}}(1, t) = 0$ for $\nu \ge 0$ and
$t \ge 0$. -/
theorem bentonExactSol_one_left {ν : ℝ} (hν : 0 ≤ ν) {t : ℝ} (ht : 0 ≤ t) :
    bentonExactSol ν 1 t = 0 := by
  rw [bentonExactSol_eq hν 1 ht]
  have hterm : ∀ n : ℕ, ((n : ℝ) + 1) * bentonCoeff ν (n + 1) *
      Real.exp (-ν * (((n : ℝ) + 1) * Real.pi) ^ 2 * t) *
      Real.sin (((n : ℝ) + 1) * Real.pi * 1) = 0 := fun n ↦ by
    rw [show ((n : ℝ) + 1) * Real.pi * 1 = ((n + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi, mul_zero]
  simp_rw [hterm, tsum_zero, mul_zero, zero_div]

/-- Homogeneous Dirichlet vanishing $u_{\mathrm{exact}}(-1, t) = 0$ on the left endpoint of
$[-1, 1]$ for $\nu \ge 0$ and $t \ge 0$. -/
theorem bentonExactSol_neg_one_left {ν : ℝ} (hν : 0 ≤ ν) {t : ℝ} (ht : 0 ≤ t) :
    bentonExactSol ν (-1) t = 0 := by
  rw [bentonExactSol_neg_space hν 1 ht, bentonExactSol_one_left hν ht, neg_zero]

/-! ### 2. Joint continuity and classical/Dirichlet Burgers PDE verification -/

/-- Joint continuity of `bentonExactSol` on $\mathbb{R} \times [0, \infty)$ for $\nu > 0$. -/
theorem continuousOn_bentonExactSol {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ bentonExactSol ν p.1 p.2) (univ ×ˢ Ici 0) := by
  refine ContinuousOn.congr
    ((((continuousOn_deriv_space_bentonHeatPotential hν.le).const_mul (-2 * ν))).div
      (continuousOn_bentonHeatPotential hν.le)
      (fun p hp ↦ bentonHeatPotential_ne_zero hν p.1 hp.2)) ?_
  intro p _
  dsimp only
  rw [bentonExactSol_apply, coleHopfTransform_apply]
  rfl

/-- Global spatial continuity of `bentonExactSol ν · t` for every $\nu > 0$ and $t \ge 0$. -/
theorem continuous_bentonExactSol_space {ν : ℝ} (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x ↦ bentonExactSol ν x t) := by
  have hcomp : (fun x ↦ bentonExactSol ν x t) =
      (fun p : ℝ × ℝ ↦ bentonExactSol ν p.1 p.2) ∘ fun x ↦ (x, t) := rfl
  rw [hcomp]
  exact (continuousOn_bentonExactSol hν).comp_continuous (continuous_id.prodMk continuous_const)
    fun x ↦ ⟨mem_univ x, ht⟩

/-- **Classical viscous Burgers theorem**: for every $\nu > 0$, open spatial domain $\Omega$, and
time domain $I \subseteq (0, \infty)$, `bentonExactSol ν` is a classical solution of the
one-dimensional viscous Burgers equation on $\Omega \times I$ via Cole--Hopf. -/
theorem isClassicalViscousBurgersOn_bentonExactSol {ν : ℝ} (hν : 0 < ν) {Ω I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : I ⊆ Ioi 0) :
    IsClassicalViscousBurgersOn ν (bentonExactSol ν) Ω I := by
  rw [bentonExactSol_def]
  exact isClassicalViscousBurgersOn_coleHopfTransform hν hΩ
    (fun x _ t ht ↦ bentonHeatPotential_ne_zero hν x (hI ht).le)
    (fun x _ t ht ↦ differentiableAt_bentonHeatPotential_space hν.le (hI ht).le x)
    (fun x _ t ht ↦ differentiableAt_deriv_bentonHeatPotential_space hν.le (hI ht).le x)
    (fun x _ t ht ↦ differentiableAt_deriv_deriv_bentonHeatPotential_space hν.le (hI ht).le x)
    (fun x _ t ht ↦ differentiableAt_bentonHeatPotential_time hν.le x (hI ht))
    (fun x _ t ht ↦ differentiableAt_deriv_space_bentonHeatPotential_time hν.le x (hI ht))
    (fun x _ t ht ↦ bentonHeatPotential_heat_eq hν.le x (hI ht))
    (fun x _ t ht ↦ bentonHeatPotential_mixed_deriv_eq hν.le x (hI ht))

/-- **Dirichlet viscous Burgers theorem**: for every $\nu > 0$ and time domain
$I \subseteq (0, \infty)$, `bentonExactSol ν` satisfies `IsDirichletViscousBurgersOn ν · I`. -/
theorem isDirichletViscousBurgersOn_bentonExactSol {ν : ℝ} (hν : 0 < ν) {I : Set ℝ}
    (hI : I ⊆ Ioi 0) :
    IsDirichletViscousBurgersOn ν (bentonExactSol ν) I :=
  ⟨isClassicalViscousBurgersOn_bentonExactSol hν isOpen_Ioo hI,
    fun _ ht ↦ (continuous_bentonExactSol_space hν (hI ht).le).continuousOn,
    fun _ ht ↦ ⟨bentonExactSol_zero_left hν.le (hI ht).le,
      bentonExactSol_one_left hν.le (hI ht).le⟩⟩

/-- **Classical viscous Burgers theorem on $(-1, 1)$**: for every $\nu > 0$ and time domain
$I \subseteq (0, \infty)$, `bentonExactSol ν` is a classical solution of the one-dimensional
viscous Burgers equation on $(-1, 1) \times I$. -/
theorem isClassicalViscousBurgersOn_bentonExactSol_tc7_domain {ν : ℝ} (hν : 0 < ν) {I : Set ℝ}
    (hI : I ⊆ Ioi 0) :
    IsClassicalViscousBurgersOn ν (bentonExactSol ν) (Ioo (-1) 1) I :=
  isClassicalViscousBurgersOn_bentonExactSol hν isOpen_Ioo hI

/-- Spatial continuity of `bentonExactSol ν · t` on $[-1, 1]$ for every $\nu > 0$ and
$t \ge 0$. -/
theorem continuousOn_bentonExactSol_Icc {ν : ℝ} (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun y ↦ bentonExactSol ν y t) (Icc (-1) 1) :=
  (continuous_bentonExactSol_space hν ht).continuousOn

/-- **Dirichlet viscous Burgers problem on $[-1, 1]$**: for every $\nu > 0$ and time domain
$I \subseteq (0, \infty)$, `bentonExactSol ν` is a classical solution on $(-1, 1) \times I$,
spatially continuous on $[-1, 1]$ for every $t \in I$, satisfies the homogeneous Dirichlet boundary
conditions $u(-1, t) = u(1, t) = 0$ for all $t \in I$, and satisfies the initial condition
$u(x, 0) = -\sin(\pi x)$ for all $x \in \mathbb{R}$. -/
theorem bentonExactSol_tc7_dirichlet_problem {ν : ℝ} (hν : 0 < ν) {I : Set ℝ} (hI : I ⊆ Ioi 0) :
    IsClassicalViscousBurgersOn ν (bentonExactSol ν) (Ioo (-1) 1) I ∧
      (∀ t ∈ I, ContinuousOn (fun y ↦ bentonExactSol ν y t) (Icc (-1) 1)) ∧
      (∀ t ∈ I, bentonExactSol ν (-1) t = 0 ∧ bentonExactSol ν 1 t = 0) ∧
      ∀ x, bentonExactSol ν x 0 = -Real.sin (Real.pi * x) :=
  ⟨isClassicalViscousBurgersOn_bentonExactSol_tc7_domain hν hI,
    fun _ ht ↦ continuousOn_bentonExactSol_Icc hν (hI ht).le,
    fun _ ht ↦ ⟨bentonExactSol_neg_one_left hν.le (hI ht).le,
      bentonExactSol_one_left hν.le (hI ht).le⟩,
    bentonExactSol_zero_time hν⟩

/-! ### 3. Right-hand temporal evolution at $t = 0$ and divergence for $t < 0$ -/

private lemma hasDerivWithinAt_Ici_zero_of_tendsto_deriv {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt f (f' t) t)
    (hcont' : ContinuousWithinAt f' (Ici 0) 0) :
    HasDerivWithinAt f (f' 0) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ici (0 : ℝ) \ {0} = Ioi 0 by ext t; simp [lt_iff_le_and_ne, ne_comm],
    Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont'.tendsto ε hε
  refine ⟨δ, hδ0, fun s hs_pos hs_dist ↦ ?_⟩
  have hs : 0 < s := hs_pos
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hs
    (hcont.mono Icc_subset_Ici_self) (fun t ht ↦ hderiv t ht.1)
  have hsl : slope f 0 s = f' c := by rw [slope_def_field, sub_zero, hc_eq, sub_zero]
  change dist (slope f 0 s) (f' 0) < ε
  rw [hsl]
  refine hδ hc.1.le ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
  rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hs_dist
  exact hc.2.trans hs_dist

/-- Right-hand time derivative of `bentonHeatPotential` within $[0, \infty)$ satisfies the heat
equation at every $t \ge 0$, including $t = 0$. -/
theorem hasDerivWithinAt_bentonHeatPotential_time_Ici {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) {t : ℝ}
    (ht : t ∈ Ici 0) :
    HasDerivWithinAt (fun s ↦ bentonHeatPotential ν x s)
      (ν * deriv (deriv (fun y ↦ bentonHeatPotential ν y t)) x) (Ici 0) t := by
  have hderiv_val : ∀ s ≥ 0,
      ν * deriv (deriv (fun y ↦ bentonHeatPotential ν y s)) x =
        -2 * ν * Real.pi ^ 2 * bentonCosSeries 2 ν x s := fun s hs ↦ by
    rw [(hasDerivAt_deriv_bentonHeatPotential_space hν hs x).deriv]; ring
  rw [hderiv_val t ht]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hcont : ContinuousOn (fun s ↦ bentonHeatPotential ν x s) (Ici 0) :=
      (continuousOn_bentonHeatPotential hν).comp
        (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨mem_univ x, hs⟩
    have hcont' : ContinuousOn (fun s ↦ -2 * ν * Real.pi ^ 2 * bentonCosSeries 2 ν x s)
        (Ici 0) :=
      ((continuousOn_bentonCosSeries 2 hν).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨mem_univ x, hs⟩).const_mul _
    refine hasDerivWithinAt_Ici_zero_of_tendsto_deriv hcont (fun s hs ↦ ?_)
      (hcont' 0 (mem_Ici.mpr le_rfl))
    have hd := ((hasDerivAt_bentonCosSeries_time 0 hν x hs).const_mul 2).const_add
      (bentonCoeff ν 0)
    simp_rw [← bentonHeatPotential_eq_cosSeries] at hd
    exact hd.congr_deriv (by ring)
  · have hd := ((hasDerivAt_bentonCosSeries_time 0 hν x ht_pos).const_mul 2).const_add
      (bentonCoeff ν 0)
    simp_rw [← bentonHeatPotential_eq_cosSeries] at hd
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt

private lemma hasDerivWithinAt_deriv_space_bentonHeatPotential_time_Ici {ν : ℝ} (hν : 0 ≤ ν)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (fun s ↦ deriv (fun y ↦ bentonHeatPotential ν y s) x)
      (2 * ν * Real.pi ^ 3 * bentonSinSeries 3 ν x t) (Ici 0) t := by
  have heq : EqOn (fun s ↦ deriv (fun y ↦ bentonHeatPotential ν y s) x)
      (fun s ↦ -2 * Real.pi * bentonSinSeries 1 ν x s) (Ici 0) := fun s hs ↦ by
    have hd := ((hasDerivAt_bentonCosSeries_space 0 hν hs x).const_mul 2).const_add
      (bentonCoeff ν 0)
    simp_rw [← bentonHeatPotential_eq_cosSeries] at hd
    dsimp only; rw [hd.deriv]; ring
  have hd_sin : HasDerivWithinAt (fun s ↦ -2 * Real.pi * bentonSinSeries 1 ν x s)
      (2 * ν * Real.pi ^ 3 * bentonSinSeries 3 ν x t) (Ici 0) t := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hcont : ContinuousOn (fun s ↦ -2 * Real.pi * bentonSinSeries 1 ν x s) (Ici 0) :=
        ((continuousOn_bentonSinSeries 1 hν).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨mem_univ x, hs⟩).const_mul _
      have hcont' : ContinuousOn (fun s ↦ 2 * ν * Real.pi ^ 3 * bentonSinSeries 3 ν x s)
          (Ici 0) :=
        ((continuousOn_bentonSinSeries 3 hν).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨mem_univ x, hs⟩).const_mul _
      exact hasDerivWithinAt_Ici_zero_of_tendsto_deriv hcont
        (fun s hs ↦ ((hasDerivAt_bentonSinSeries_time 1 hν x hs).const_mul
          (-2 * Real.pi)).congr_deriv (by ring))
        (hcont' 0 (mem_Ici.mpr le_rfl))
    · exact (((hasDerivAt_bentonSinSeries_time 1 hν x ht_pos).const_mul
        (-2 * Real.pi)).congr_deriv (by ring)).hasDerivWithinAt
  exact hd_sin.congr heq (heq ht)

/-- Right-hand time derivative of `bentonExactSol` within $[0, \infty)$ satisfies the viscous
Burgers evolution equation $\partial_t^+ u = \nu \partial_{xx} u - u \partial_x u$ at every
$t \ge 0$, including $t = 0$. -/
theorem hasDerivWithinAt_bentonExactSol_time_Ici {ν : ℝ} (hν : 0 < ν) (x : ℝ) {t : ℝ}
    (ht : t ∈ Ici 0) :
    HasDerivWithinAt (fun s ↦ bentonExactSol ν x s)
      (viscousBurgersSpatialOp ν (fun y ↦ bentonExactSol ν y t) x) (Ici 0) t := by
  have hφ_ne := bentonHeatPotential_ne_zero hν x ht
  have hφ_t := hasDerivWithinAt_bentonHeatPotential_time_Ici hν.le x ht
  have hφ_xt := hasDerivWithinAt_deriv_space_bentonHeatPotential_time_Ici hν.le x ht
  have hdiv0 := (hφ_xt.const_mul (-2 * ν)).fun_div hφ_t hφ_ne
  have hux := (hasDerivAt_coleHopfTransform_space (ν := ν) hφ_ne
    (differentiableAt_bentonHeatPotential_space hν.le ht x)
    (differentiableAt_deriv_bentonHeatPotential_space hν.le ht x)).deriv
  have huxx := (hasDerivAt_deriv_coleHopfTransform_space (ν := ν)
    (Eventually.of_forall fun y ↦ bentonHeatPotential_ne_zero hν y ht)
    (Eventually.of_forall fun y ↦ differentiableAt_bentonHeatPotential_space hν.le ht y)
    (Eventually.of_forall fun y ↦ differentiableAt_deriv_bentonHeatPotential_space hν.le ht y)
    (differentiableAt_deriv_deriv_bentonHeatPotential_space hν.le ht x)).deriv
  refine (hdiv0.congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
  · rw [bentonExactSol_apply, coleHopfTransform_apply]
  · rw [bentonExactSol_apply, coleHopfTransform_apply]
  rw [viscousBurgersSpatialOp_apply]
  have hux' : deriv (fun y ↦ bentonExactSol ν y t) x =
      deriv (fun y ↦ coleHopfTransform ν (bentonHeatPotential ν) y t) x := by
    simp_rw [bentonExactSol_def]
  have huxx' : deriv (deriv (fun y ↦ bentonExactSol ν y t)) x =
      deriv (deriv (fun y ↦ coleHopfTransform ν (bentonHeatPotential ν) y t)) x := by
    simp_rw [bentonExactSol_def]
  rw [hux', huxx', hux, huxx, bentonExactSol_apply, coleHopfTransform_apply,
    (hasDerivAt_deriv_deriv_bentonHeatPotential_space hν.le ht x).deriv]
  field_simp [hφ_ne]; ring

/-- Divergence of the Fourier--Bessel series for negative time: for every $\nu > 0$,
$y \in \mathbb{R}$, and $s < 0$, the cosine series term `bentonCosTerm 0 ν y s` is not summable,
restricting the domain of definition of `bentonHeatPotential` and `bentonExactSol` to
$t \ge 0$. -/
theorem not_summable_bentonCosTerm_neg_time {ν : ℝ} (hν : 0 < ν) (y : ℝ) {s : ℝ}
    (hs : s < 0) :
    ¬ Summable (bentonCosTerm 0 ν y s) := by
  intro hsum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero (1 / 2) (by norm_num)
  let κ : ℝ := 1 / (2 * Real.pi * ν)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  let a : ℝ := -ν * Real.pi ^ 2 * s
  have ha : 0 < a := by
    dsimp only [a]; have hs_neg : 0 < -s := neg_pos.mpr hs
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    nlinarith [mul_pos (mul_pos hν hpi) hs_neg]
  let C : ℝ := max (2 / κ) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * C / (a ^ 2 / 2))
  let k0 : ℕ := max (max K (N + 1)) 1
  have hm_exists : ∃ m : ℕ, k0 ≤ m ∧ (1 / 2 : ℝ) ≤ |Real.cos ((m : ℝ) * Real.pi * y)| := by
    by_cases hcos : 1 / 2 ≤ |Real.cos ((k0 : ℝ) * Real.pi * y)|
    · exact ⟨k0, le_rfl, hcos⟩
    · push Not at hcos
      refine ⟨2 * k0, by omega, ?_⟩
      rw [show ((2 * k0 : ℕ) : ℝ) * Real.pi * y = 2 * ((k0 : ℝ) * Real.pi * y) by
        push_cast; ring, Real.cos_two_mul]
      have hsq : Real.cos ((k0 : ℝ) * Real.pi * y) ^ 2 < 1 / 4 := by
        nlinarith [abs_nonneg (Real.cos ((k0 : ℝ) * Real.pi * y)), abs_lt.mp hcos]
      rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨m, hm_ge, hm_cos⟩ := hm_exists
  have hm_pos : 1 ≤ m := (le_max_right _ _).trans hm_ge
  let n : ℕ := m - 1
  have hn_succ : n + 1 = m := Nat.sub_add_cancel hm_pos
  have hn_ge : N ≤ n := by have : N + 1 ≤ k0 := (le_max_right K _).trans (le_max_left _ 1); omega
  have hexp_base : 2 * C * (m : ℝ) ≤ Real.exp (a * (m : ℝ)) := by
    have hsq_le : (a * (m : ℝ)) ^ 2 / 2 ≤ Real.exp (a * (m : ℝ)) := by
      simpa using Real.pow_div_factorial_le_exp (a * (m : ℝ)) (by positivity) 2
    have hm_real : (K : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast ((le_max_left K (N + 1)).trans (le_max_left _ 1)).trans hm_ge
    have hK_ineq : 2 * C ≤ (a ^ 2 / 2) * (m : ℝ) := by
      have h1 := (div_le_iff₀ (by positivity : 0 < a ^ 2 / 2)).mp hK
      nlinarith [mul_comm (a ^ 2 / 2) (K : ℝ)]
    have hlin : 2 * C * (m : ℝ) ≤ (a * (m : ℝ)) ^ 2 / 2 := by
      calc 2 * C * (m : ℝ) ≤ ((a ^ 2 / 2) * (m : ℝ)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hK_ineq (by positivity)
        _ = (a * (m : ℝ)) ^ 2 / 2 := by ring
    exact hlin.trans hsq_le
  have hfac_le_pow : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
    have hnat : ∀ r : ℕ, r.factorial ≤ r ^ r := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.factorial_succ, pow_succ']
        exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ r) r))
    exact_mod_cast hnat m
  have hexp_sq : (2 : ℝ) ^ m * (2 / κ) ^ m * (m.factorial : ℝ) ≤
      Real.exp (a * (m : ℝ) ^ 2) := by
    have hpow := pow_le_pow_left₀ (by positivity) hexp_base m
    rw [← Real.exp_nat_mul, show (m : ℝ) * (a * (m : ℝ)) = a * (m : ℝ) ^ 2 by ring] at hpow
    calc (2 : ℝ) ^ m * (2 / κ) ^ m * (m.factorial : ℝ)
        ≤ (2 : ℝ) ^ m * C ^ m * (m : ℝ) ^ m := by gcongr; exact le_max_left _ _
      _ = (2 * C * (m : ℝ)) ^ m := by rw [mul_pow, mul_pow]
      _ ≤ Real.exp (a * (m : ℝ) ^ 2) := hpow
  have hbes := besselI_nat_ge_leading hκ m
  have hmn : (n : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hn_succ
  have hterm_ge : 1 ≤ |bentonCosTerm 0 ν y s n| := by
    rw [bentonCosTerm_apply, pow_zero, one_mul, bentonCoeff_apply, abs_mul, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _),
      hn_succ, hmn]
    have hbes_pos : 0 ≤ Real.besselI (m : ℝ) κ :=
      (by positivity : (0 : ℝ) ≤ (κ / 2) ^ m / (m.factorial : ℝ)).trans hbes
    rw [show -ν * ((m : ℝ) * Real.pi) ^ 2 * s = a * (m : ℝ) ^ 2 by dsimp only [a]; ring,
      abs_of_nonneg hbes_pos]
    have hprod : 2 ≤ Real.besselI (m : ℝ) κ * Real.exp (a * (m : ℝ) ^ 2) := by
      have h1 : (2 : ℝ) ^ m ≤ ((κ / 2) ^ m / (m.factorial : ℝ)) * Real.exp (a * (m : ℝ) ^ 2) := by
        have hfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
        have hκ_id : ((κ / 2) ^ m / (m.factorial : ℝ)) *
            ((2 : ℝ) ^ m * (2 / κ) ^ m * (m.factorial : ℝ)) = (2 : ℝ) ^ m := by
          rw [show ((κ / 2) ^ m / (m.factorial : ℝ)) *
                ((2 : ℝ) ^ m * (2 / κ) ^ m * (m.factorial : ℝ)) =
              ((κ / 2) ^ m * (2 : ℝ) ^ m * (2 / κ) ^ m) *
                ((m.factorial : ℝ) / (m.factorial : ℝ)) by ring,
            div_self hfac_ne, mul_one, ← mul_pow, ← mul_pow]
          have hcancel : (κ / 2) * 2 * (2 / κ) = 2 := by field_simp [hκ.ne']
          rw [hcancel]
        calc (2 : ℝ) ^ m = ((κ / 2) ^ m / (m.factorial : ℝ)) *
              ((2 : ℝ) ^ m * (2 / κ) ^ m * (m.factorial : ℝ)) := hκ_id.symm
          _ ≤ ((κ / 2) ^ m / (m.factorial : ℝ)) * Real.exp (a * (m : ℝ) ^ 2) := by gcongr
      have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
        have hnat2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
        exact_mod_cast hnat2
      exact h2m.trans (h1.trans (mul_le_mul_of_nonneg_right hbes (Real.exp_pos _).le))
    nlinarith
  have hlt := hN n hn_ge
  rw [Real.dist_eq, sub_zero] at hlt
  linarith

end Papers.arxiv_2409_20101
