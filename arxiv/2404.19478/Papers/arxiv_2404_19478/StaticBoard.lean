module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Shah, R. K. Shishir, Manjaree, Shreya
   Pithva, T. Y. Booritth Balaji, Rahul Agarwal Singh, "Non Gaussian statistics in static and
   dynamic Galton boards", arXiv:2404.19478 (v2), https://arxiv.org/abs/2404.19478. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Probability.Density

/-!
# Static Galton Board: Discrete Master Equation and Non-Gaussian Stationary Solutions

This module formalizes Sections 2 and 3 (`\label{Theo}` and `\label{stationary}`) of
`arXiv:2404.19478v2` (*Non-Gaussian statistics in static and dynamic Galton Boards*).

## Main declarations

- `Papers.«arxiv-2404.19478».empiricalBinCount`,
  `Papers.«arxiv-2404.19478».integral_empiricalBinCount_pi`,
  `Papers.«arxiv-2404.19478».masterStep`,
  `Papers.«arxiv-2404.19478».tsum_masterStep_eq_tsum_add_mul`,
  `Papers.«arxiv-2404.19478».tsum_masterStep_le`, and
  `Papers.«arxiv-2404.19478».tsum_masterStep_eq`: $N$-ball expected bin occupancy $N p_j$,
  one-step lattice master operator $p_n(t + \tau) = b_{n-1} p_{n-1}(t) + a_{n+1} p_{n+1}(t)$,
  general mass balance with holes ($a_n + b_n \ne 1$), and probability conservation when
  $a_n + b_n = 1$.
- `Papers.«arxiv-2404.19478».stationaryFokkerPlanckRes`,
  `Papers.«arxiv-2404.19478».stationaryDensity`,
  `Papers.«arxiv-2404.19478».stationaryFokkerPlanckRes_stationaryDensity`, and
  `Papers.«arxiv-2404.19478».eq_stationaryDensity_of_stationaryFokkerPlanckRes_eq_zero`:
  zero-current stationary Fokker–Planck ODE $c(x) p(x) + (D(x) p(x))' = 0$, general solution
  $p(x) = \frac{C}{D(x)} \exp(-\int_0^x \frac{c(u)}{D(u)}\,\mathrm{d}u)$, and uniqueness.
- `Papers.«arxiv-2404.19478».expScattererDensity`, `Papers.«arxiv-2404.19478».expScattererMeasure`,
  `Papers.«arxiv-2404.19478».expScattererCGF`,
  `Papers.«arxiv-2404.19478».mgf_id_expScattererMeasure`,
  `Papers.«arxiv-2404.19478».cgf_id_expScattererMeasure`,
  `Papers.«arxiv-2404.19478».cumulant_id_expScattererMeasure_one`,
  `Papers.«arxiv-2404.19478».cumulant_id_expScattererMeasure_two`, and
  `Papers.«arxiv-2404.19478».cumulant_id_expScattererMeasure_of_two_le`: reversed-Gumbel stationary
  density and probability measure for $c(x) = c_0 > 0, D(x) = D_0 e^{-x}$, with measure-theoretic
  MGF, CGF, and cumulants $\kappa_1 = -(\gamma + \ln \rho_0)$, $\kappa_2 = \pi^2 / 6$, and
  $\kappa_n = (-1)^n \zeta(n) \Gamma(n)$ for $n \ge 2$.
- `Papers.«arxiv-2404.19478».landauDensity`, `Papers.«arxiv-2404.19478».landauMeasure`,
  `Papers.«arxiv-2404.19478».integral_landauDensity_eq_one`,
  `Papers.«arxiv-2404.19478».not_integrable_pow_mul_landauDensity`,
  `Papers.«arxiv-2404.19478».not_integrable_pow_landauMeasure`,
  `Papers.«arxiv-2404.19478».tendsto_sq_mul_landauDensity_atTop`,
  `Papers.«arxiv-2404.19478».tendsto_sq_mul_landauDensity_atBot`,
  `Papers.«arxiv-2404.19478».stationaryFokkerPlanckRes_landau_corrected`, and
  `Papers.«arxiv-2404.19478».not_forall_stationaryFokkerPlanckRes_landau_literal`: skewed-Cauchy
  (Landau-class) stationary density and probability measure, divergence of all integer moments
  $n \ge 1$, $x^{-2}$ ($\alpha = 1$) power-law tail asymptotics, stationary ODE verification for
  $D(x) = D_0 (l^2 + x^2)$, and universal disproof for the misprinted $D(x) = D_0 / (l^2 + x^2)$.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{Theo}`), Eq. (2) (`\label{Master}`): `masterStep`, `tsum_masterStep_eq`.
  - Section 3 (`\label{stationary}`), Eqs. (4)–(5): `stationaryFokkerPlanckRes`,
    `stationaryDensity`, `stationaryFokkerPlanckRes_stationaryDensity`.
  - Section 3.1, Eq. (6) and unnumbered cumulants: `expScattererDensity`, `expScattererCGF`,
    `integral_expScattererDensity_eq_one`, `mgf_expScatterer`, `cgf_expScatterer_eq`,
    `deriv_expScattererCGF_zero`, `iteratedDeriv_two_expScattererCGF_zero`,
    `iteratedDeriv_expScattererCGF_zero`.
  - Section 3.2, Eq. (7): `landauDensity`, `integral_landauDensity_eq_one`,
    `stationaryFokkerPlanckRes_landau_corrected`, `not_integrable_mul_landauDensity`,
    `not_integrable_sq_mul_landauDensity`, `stationaryFokkerPlanckRes_landau_literal_ne_zero`,
    `not_forall_stationaryFokkerPlanckRes_landau_literal`. In `main.tex:68, 136`, the diffusion
    coefficient preceding Eq. (7) is written as $D(x) = D_0 / (l^2 + x^2)$ instead of
    $D(x) = D_0 (l^2 + x^2)$; for $D(x) = D_0 / (l^2 + x^2)$, Eq. (7) does not solve
    $c_0 p(x) + (D(x)p(x))' = 0$ (`stationaryFokkerPlanckRes_landau_literal_ne_zero`,
    `not_forall_stationaryFokkerPlanckRes_landau_literal`), whereas for $D(x) = D_0 (l^2 + x^2)$
    and $\rho_0 = c_0 / D_0$, Eq. (5) produces Eq. (7) identically
    (`stationaryFokkerPlanckRes_landau_corrected`; see also `README.md`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2404_19478

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-! ### Single-Ball Reduction and Discrete Master Equation on the Static Lattice -/

/-- Empirical count $\sum_{i=1}^N \mathbf{1}_{\{\omega_i = j\}}$ of balls landing in bin
$j \in \mathbb{Z}$ among $N$ independent trajectories (Eq. (1)). -/
noncomputable def empiricalBinCount (N : ℕ) (j : ℤ) (ω : Fin N → ℤ) : ℝ :=
  ∑ i : Fin N, ({j} : Set ℤ).indicator 1 (ω i)

theorem empiricalBinCount_def (N : ℕ) (j : ℤ) (ω : Fin N → ℤ) :
    empiricalBinCount N j ω = ∑ i : Fin N, ({j} : Set ℤ).indicator 1 (ω i) := rfl

/-- Expected $N$-ball occupancy in bin $j$ under $\mu_{\mathrm{bin}}^{\otimes N}$ equals
$N \, p_j$, establishing $P_N(j) \propto p_j$ (Eq. (1), `main.tex:78`). -/
theorem integral_empiricalBinCount_pi (μBin : Measure ℤ) [IsProbabilityMeasure μBin]
    (N : ℕ) (j : ℤ) :
    (∫ ω : Fin N → ℤ, empiricalBinCount N j ω ∂Measure.pi (fun _ : Fin N ↦ μBin)) =
      (N : ℝ) * μBin.real {j} := by
  let μN : Measure (Fin N → ℤ) := Measure.pi (fun _ : Fin N ↦ μBin)
  let f : Fin N → (Fin N → ℤ) → ℝ := fun i ω ↦ ({j} : Set ℤ).indicator (1 : ℤ → ℝ) (ω i)
  have hint (i : Fin N) : Integrable (f i) μN := by
    have hm : Measurable (f i) :=
      (measurable_const.indicator (MeasurableSet.singleton j)).comp (measurable_pi_apply i)
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [f]
    by_cases h : ω i = j
    · simp [h]
    · simp [h]
  have hsum_s : ∀ s : Finset (Fin N),
      (∫ ω : Fin N → ℤ, (∑ i ∈ s, f i ω) ∂μN) = ∑ i ∈ s, ∫ ω : Fin N → ℤ, f i ω ∂μN := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      have hints : Integrable (fun ω : Fin N → ℤ ↦ ∑ i ∈ s, f i ω) μN := by
        clear ih ha
        induction s using Finset.cons_induction with
        | empty => simp
        | cons b t _ iht =>
          simp_rw [Finset.sum_cons]
          exact (hint b).add iht
      rw [integral_add (hint a) hints, ih]
  simp_rw [empiricalBinCount_def]
  rw [hsum_s Finset.univ]
  have hterm (i : Fin N) : (∫ ω : Fin N → ℤ, f i ω ∂μN) = μBin.real {j} := by
    have hmap : μN.map (fun ω : Fin N → ℤ ↦ ω i) = μBin :=
      (measurePreserving_eval (fun _ : Fin N ↦ μBin) i).map_eq
    have h1 : (∫ ω : Fin N → ℤ, ({j} : Set ℤ).indicator (1 : ℤ → ℝ) (ω i) ∂μN) =
        ∫ z : ℤ, ({j} : Set ℤ).indicator (1 : ℤ → ℝ) z ∂(μN.map (fun ω : Fin N → ℤ ↦ ω i)) :=
      (integral_map (measurable_pi_apply i).aemeasurable
        ((measurable_const.indicator (MeasurableSet.singleton j)).aestronglyMeasurable)).symm
    dsimp only [f]
    rw [h1, hmap, integral_indicator_one (MeasurableSet.singleton j)]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- One discrete vertical time-step update $p_n(t + \tau) = b_{n-1} p_{n-1}(t) + a_{n+1} p_{n+1}(t)$
for a static Galton board with site-dependent left/right scattering probabilities $a_n, b_n$. -/
def masterStep (a b p : ℤ → ℝ) (n : ℤ) : ℝ :=
  b (n - 1) * p (n - 1) + a (n + 1) * p (n + 1)

theorem masterStep_def (a b p : ℤ → ℝ) (n : ℤ) :
    masterStep a b p n = b (n - 1) * p (n - 1) + a (n + 1) * p (n + 1) := by
  unfold masterStep
  rfl

/-- Non-negativity of `masterStep` when scattering weights and occupancy probabilities are
non-negative. -/
theorem masterStep_nonneg {a b p : ℤ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hp : ∀ n, 0 ≤ p n) (n : ℤ) : 0 ≤ masterStep a b p n := by
  unfold masterStep
  exact add_nonneg (mul_nonneg (hb _) (hp _)) (mul_nonneg (ha _) (hp _))

/-- General total-mass identity $\sum_{n \in \mathbb{Z}} p_n(t + \tau) =
\sum_{n \in \mathbb{Z}} (a_n + b_n) p_n(t)$ under Eq. (2), allowing $a_n + b_n \ne 1$ and lattice
holes $a_k = b_k = 0$ (`main.tex:82,88`). -/
theorem tsum_masterStep_eq_tsum_add_mul {a b p : ℤ → ℝ}
    (hsa : Summable fun n ↦ a n * p n) (hsb : Summable fun n ↦ b n * p n) :
    (∑' n : ℤ, masterStep a b p n) = ∑' n : ℤ, (a n + b n) * p n := by
  have hsb_shift : Summable fun n : ℤ ↦ b (n - 1) * p (n - 1) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hsb
  have hsa_shift : Summable fun n : ℤ ↦ a (n + 1) * p (n + 1) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hsa
  have hsum :
      (∑' n : ℤ, masterStep a b p n) =
        (∑' n : ℤ, b (n - 1) * p (n - 1)) + ∑' n : ℤ, a (n + 1) * p (n + 1) :=
    hsb_shift.tsum_add hsa_shift
  have h1 : (∑' n : ℤ, b (n - 1) * p (n - 1)) = ∑' n : ℤ, b n * p n :=
    Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) (fun n ↦ b n * p n)
  have h2 : (∑' n : ℤ, a (n + 1) * p (n + 1)) = ∑' n : ℤ, a n * p n :=
    Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun n ↦ a n * p n)
  rw [hsum, h1, h2, ← hsb.tsum_add hsa]
  exact tsum_congr fun n ↦ by ring

/-- Sub-Markovian mass bound
$\sum_{n \in \mathbb{Z}} p_n(t + \tau) \le \sum_{n \in \mathbb{Z}} p_n(t)$ when $a_n + b_n \le 1$
and $p_n \ge 0$ (including lattice holes $a_k = b_k = 0$). -/
theorem tsum_masterStep_le {a b p : ℤ → ℝ} (hab : ∀ n, a n + b n ≤ 1) (hp : ∀ n, 0 ≤ p n)
    (hsa : Summable fun n ↦ a n * p n) (hsb : Summable fun n ↦ b n * p n) (hsp : Summable p) :
    (∑' n : ℤ, masterStep a b p n) ≤ ∑' n : ℤ, p n := by
  rw [tsum_masterStep_eq_tsum_add_mul hsa hsb]
  have hsab : Summable fun n ↦ (a n + b n) * p n := by
    refine (hsa.add hsb).congr fun n ↦ ?_
    ring
  exact hsab.tsum_le_tsum (fun n ↦ by simpa using mul_le_mul_of_nonneg_right (hab n) (hp n)) hsp

/-- Conservation of total probability
$\sum_{n \in \mathbb{Z}} p_n(t+\tau) = \sum_{n \in \mathbb{Z}} p_n(t)$ under the discrete master
equation when $a_n + b_n = 1$ at every lattice site. -/
theorem tsum_masterStep_eq {a b p : ℤ → ℝ} (hab : ∀ n, a n + b n = 1)
    (hsa : Summable fun n ↦ a n * p n) (hsb : Summable fun n ↦ b n * p n) :
    (∑' n : ℤ, masterStep a b p n) = ∑' n : ℤ, p n := by
  rw [tsum_masterStep_eq_tsum_add_mul hsa hsb]
  exact tsum_congr fun n ↦ by rw [hab n, one_mul]

/-! ### Stationary Zero-Current Fokker–Planck Equation -/

/-- Stationary Fokker–Planck probability-current equation residual
$c(x) p(x) + \frac{\mathrm{d}}{\mathrm{d}x}(D(x) p(x))$. -/
noncomputable def stationaryFokkerPlanckRes (c D p : ℝ → ℝ) (x : ℝ) : ℝ :=
  c x * p x + deriv (fun u ↦ D u * p u) x

/-- General zero-current stationary Fokker–Planck solution
$p(x) = \frac{C}{D(x)} \exp\left(-\int_0^x \frac{c(u)}{D(u)}\,\mathrm{d}u\right)$. -/
noncomputable def stationaryDensity (c D : ℝ → ℝ) (C x : ℝ) : ℝ :=
  (C / D x) * Real.exp (-∫ u in (0 : ℝ)..x, c u / D u)

/-- Any continuous drift $c$ and nonvanishing continuous diffusion coefficient $D$ satisfy the
zero-current stationary Fokker–Planck equation with `stationaryDensity c D C`. -/
theorem stationaryFokkerPlanckRes_stationaryDensity {c D : ℝ → ℝ} (hc : Continuous c)
    (hD_cont : Continuous D) (hD_ne : ∀ x, D x ≠ 0) (C x : ℝ) :
    stationaryFokkerPlanckRes c D (stationaryDensity c D C) x = 0 := by
  have hq_cont : Continuous fun u ↦ c u / D u := hc.div hD_cont hD_ne
  have hF : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, c u / D u) (c x / D x) x :=
    intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable 0 x)
      (hq_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hq_cont.continuousAt
  have hExp : HasDerivAt (fun t ↦ C * Real.exp (-∫ u in (0 : ℝ)..t, c u / D u))
      (C * (Real.exp (-∫ u in (0 : ℝ)..x, c u / D u) * -(c x / D x))) x :=
    (hF.neg.exp).const_mul C
  have hprod_eq : (fun t ↦ D t * stationaryDensity c D C t) =
      fun t ↦ C * Real.exp (-∫ u in (0 : ℝ)..t, c u / D u) := by
    ext t
    unfold stationaryDensity
    field_simp [hD_ne t]
  unfold stationaryFokkerPlanckRes
  rw [hprod_eq, hExp.deriv]
  unfold stationaryDensity
  field_simp [hD_ne x]
  ring

/-- Uniqueness of the zero-current stationary Fokker–Planck solution (Eqs. (4)–(5)): any profile $p$
for which $x \mapsto D(x) p(x)$ is differentiable and $c(x) p(x) + (D(x) p(x))' = 0$ on $\mathbb{R}$
equals `stationaryDensity c D (D 0 * p 0)`. -/
theorem eq_stationaryDensity_of_stationaryFokkerPlanckRes_eq_zero {c D p : ℝ → ℝ}
    (hc : Continuous c) (hD_cont : Continuous D) (hD_ne : ∀ x, D x ≠ 0)
    (hDp : Differentiable ℝ fun x ↦ D x * p x)
    (hres : ∀ x, stationaryFokkerPlanckRes c D p x = 0) (x : ℝ) :
    p x = stationaryDensity c D (D 0 * p 0) x := by
  have hq_cont : Continuous fun u ↦ c u / D u := hc.div hD_cont hD_ne
  let G : ℝ → ℝ := fun t ↦ (D t * p t) * Real.exp (∫ u in (0 : ℝ)..t, c u / D u)
  have hG_deriv : ∀ t : ℝ, HasDerivAt G 0 t := by
    intro t
    have hF : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, c u / D u) (c t / D t) t :=
      intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable 0 t)
        (hq_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hq_cont.continuousAt
    have hd := (hDp t).hasDerivAt.mul hF.exp
    convert hd using 1
    have hr := hres t
    unfold stationaryFokkerPlanckRes at hr
    have hcD : (D t * p t) * (Real.exp (∫ u in (0 : ℝ)..t, c u / D u) * (c t / D t)) =
        c t * p t * Real.exp (∫ u in (0 : ℝ)..t, c u / D u) := by
      field_simp [hD_ne t]
    have hlin : deriv (fun u ↦ D u * p u) t * Real.exp (∫ u in (0 : ℝ)..t, c u / D u) +
        (D t * p t) * (Real.exp (∫ u in (0 : ℝ)..t, c u / D u) * (c t / D t)) =
        (c t * p t + deriv (fun u ↦ D u * p u) t) *
          Real.exp (∫ u in (0 : ℝ)..t, c u / D u) := by
      rw [hcD]; ring
    rw [hlin, hr, zero_mul]
  have hG_const : G x = G 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hG_deriv t).differentiableAt)
      (fun t ↦ (hG_deriv t).deriv) x 0
  have hG0 : G 0 = D 0 * p 0 := by simp [G]
  rw [hG0] at hG_const
  dsimp only [G] at hG_const
  unfold stationaryDensity
  have hexp_inv : Real.exp (-∫ u in (0 : ℝ)..x, c u / D u) =
      (Real.exp (∫ u in (0 : ℝ)..x, c u / D u))⁻¹ := Real.exp_neg _
  rw [hexp_inv, ← hG_const]
  have hexp_ne : Real.exp (∫ u in (0 : ℝ)..x, c u / D u) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hD_ne x, hexp_ne]

/-! ### Subsection 3.1: Exponentially Distributed Scatterers (Reversed Gumbel Law) -/

/-- Stationary probability density $p(x) = \rho_0 e^x \exp(-\rho_0 e^x)$ for constant drift
$c(x) = c_0 > 0$ and exponentially decaying diffusion $D(x) = D_0 e^{-x}$ with $\rho_0 = c_0 / D_0$.
-/
noncomputable def expScattererDensity (ρ₀ x : ℝ) : ℝ :=
  ρ₀ * Real.exp x * Real.exp (-ρ₀ * Real.exp x)

theorem expScattererDensity_nonneg {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) (x : ℝ) :
    0 ≤ expScattererDensity ρ₀ x := by
  unfold expScattererDensity
  positivity

/-- Cumulant-generating function $C(k) = \ln(\Gamma(k + 1)) - k \ln \rho_0$ of the
exponential-scatterer stationary distribution. -/
noncomputable def expScattererCGF (ρ₀ k : ℝ) : ℝ :=
  Real.log (Real.Gamma (k + 1)) - k * Real.log ρ₀

/-- Direct verification that `expScattererDensity (c₀ / D₀)` solves the zero-current stationary
Fokker–Planck equation $c_0 p(x) + \frac{\mathrm{d}}{\mathrm{d}x}(D_0 e^{-x} p(x)) = 0$. -/
theorem stationaryFokkerPlanckRes_expScatterer {c₀ D₀ : ℝ} (hD₀ : D₀ ≠ 0) (x : ℝ) :
    stationaryFokkerPlanckRes (fun _ ↦ c₀) (fun u ↦ D₀ * Real.exp (-u))
      (expScattererDensity (c₀ / D₀)) x = 0 := by
  let ρ₀ := c₀ / D₀
  have hprod : (fun u ↦ D₀ * Real.exp (-u) * expScattererDensity ρ₀ u) =
      fun u ↦ c₀ * Real.exp (-ρ₀ * Real.exp u) := by
    ext u
    unfold expScattererDensity
    dsimp only [ρ₀]
    calc
      D₀ * Real.exp (-u) * (c₀ / D₀ * Real.exp u * Real.exp (-(c₀ / D₀) * Real.exp u))
          = c₀ * (Real.exp (-u) * Real.exp u) * Real.exp (-(c₀ / D₀) * Real.exp u) := by
              field_simp [hD₀]
      _ = c₀ * Real.exp (-(c₀ / D₀) * Real.exp u) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hd : HasDerivAt (fun u ↦ c₀ * Real.exp (-ρ₀ * Real.exp u))
      (c₀ * (Real.exp (-ρ₀ * Real.exp x) * (-ρ₀ * Real.exp x))) x :=
    (((Real.hasDerivAt_exp x).const_mul (-ρ₀)).exp).const_mul c₀
  unfold stationaryFokkerPlanckRes
  rw [hprod, hd.deriv]
  unfold expScattererDensity
  dsimp only [ρ₀]
  ring

private lemma integral_expScatterer_power {ρ₀ k : ℝ} (hρ : 0 < ρ₀) (hk : -1 < k) :
    (∫ x : ℝ, Real.exp (k * x) * expScattererDensity ρ₀ x) = ρ₀ ^ (-k) * Real.Gamma (k + 1) := by
  have hk1 : 0 < k + 1 := by linarith
  have h_eq : (fun x : ℝ ↦ Real.exp (k * x) * expScattererDensity ρ₀ x) =
      fun x : ℝ ↦ ρ₀ ^ (-k) * (Real.exp (-ρ₀ * Real.exp x) * (ρ₀ * Real.exp x) ^ k *
        (ρ₀ * Real.exp x)) := by
    ext x
    unfold expScattererDensity
    rw [Real.mul_rpow hρ.le (Real.exp_pos x).le, mul_comm k x, Real.exp_mul,
      Real.rpow_neg hρ.le]
    have hinv : (ρ₀ ^ k)⁻¹ * ρ₀ ^ k = 1 :=
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hρ k).ne'
    calc
      (Real.exp x) ^ k * (ρ₀ * Real.exp x * Real.exp (-ρ₀ * Real.exp x))
          = ((ρ₀ ^ k)⁻¹ * ρ₀ ^ k) * ((Real.exp x) ^ k *
              (ρ₀ * Real.exp x * Real.exp (-ρ₀ * Real.exp x))) := by rw [hinv, one_mul]
      _ = (ρ₀ ^ k)⁻¹ * (Real.exp (-ρ₀ * Real.exp x) * (ρ₀ ^ k * (Real.exp x) ^ k) *
            (ρ₀ * Real.exp x)) := by ring
  rw [h_eq, MeasureTheory.integral_const_mul]
  have h_Gamma : Real.Gamma (k + 1) = ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ k := by
    rw [Real.Gamma_eq_integral hk1]
    simp only [add_sub_cancel_right]
  have h_bij : BijOn (fun x : ℝ ↦ ρ₀ * Real.exp x) univ (Ioi (0 : ℝ)) := by
    refine ⟨fun x _ ↦ mul_pos hρ (Real.exp_pos x), ?_, ?_⟩
    · intro x _ y _ hxy
      exact Real.exp_injective (mul_left_cancel₀ hρ.ne' hxy)
    · intro u hu
      refine ⟨Real.log (u / ρ₀), trivial, ?_⟩
      dsimp only
      rw [Real.exp_log (div_pos hu hρ), mul_div_cancel₀ _ hρ.ne']
  have h_deriv : ∀ x ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ ρ₀ * Real.exp x) (ρ₀ * Real.exp x) univ x :=
    fun x _ ↦ ((Real.hasDerivAt_exp x).const_mul ρ₀).hasDerivWithinAt
  have h_sub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ h_deriv h_bij.injOn
    (fun u : ℝ ↦ Real.exp (-u) * u ^ k)
  rw [h_bij.image_eq, Measure.restrict_univ] at h_sub
  have h_simp : (∫ x : ℝ, |ρ₀ * Real.exp x| • (Real.exp (-(ρ₀ * Real.exp x)) *
      (ρ₀ * Real.exp x) ^ k)) =
      ∫ x : ℝ, Real.exp (-ρ₀ * Real.exp x) * (ρ₀ * Real.exp x) ^ k * (ρ₀ * Real.exp x) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [abs_of_pos (mul_pos hρ (Real.exp_pos x)), smul_eq_mul,
      show -(ρ₀ * Real.exp x) = -ρ₀ * Real.exp x by ring]
    ring
  rw [← h_simp, ← h_sub, ← h_Gamma]

/-- Normalization of the exponential-scatterer stationary density on $\mathbb{R}$. -/
theorem integral_expScattererDensity_eq_one {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    (∫ x : ℝ, expScattererDensity ρ₀ x) = 1 := by
  have h := integral_expScatterer_power hρ (k := 0) (by norm_num)
  simpa using h

/-- Moment-generating function $\mathbb{E}[e^{kx}] = \rho_0^{-k} \Gamma(k + 1)$ for $k > -1$. -/
theorem mgf_expScatterer {ρ₀ k : ℝ} (hρ : 0 < ρ₀) (hk : -1 < k) :
    (∫ x : ℝ, Real.exp (k * x) * expScattererDensity ρ₀ x) = ρ₀ ^ (-k) * Real.Gamma (k + 1) :=
  integral_expScatterer_power hρ hk

/-- Cumulant-generating function $C(k) = \ln \mathbb{E}[e^{kx}] = \ln(\Gamma(k + 1)) - k \ln \rho_0$
for $k > -1$. -/
theorem cgf_expScatterer_eq {ρ₀ k : ℝ} (hρ : 0 < ρ₀) (hk : -1 < k) :
    Real.log (∫ x : ℝ, Real.exp (k * x) * expScattererDensity ρ₀ x) = expScattererCGF ρ₀ k := by
  rw [mgf_expScatterer hρ hk,
    Real.log_mul (Real.rpow_pos_of_pos hρ (-k)).ne' (Real.Gamma_pos_of_pos (by linarith)).ne',
    Real.log_rpow hρ]
  unfold expScattererCGF
  ring

private lemma hasDerivAt_log_Gamma_add_one {k : ℝ} (hk : -1 < k) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (t + 1))) (Real.polygamma 0 (k + 1)) k := by
  have hne : ∀ m : ℕ, k + 1 ≠ -(m : ℝ) := by
    intro m h0
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd := (Real.hasDerivAt_log_Gamma hne).comp k ((hasDerivAt_id k).add_const 1)
  have hval : Real.digamma (k + 1) * 1 = Real.polygamma 0 (k + 1) := by
    rw [Real.polygamma_zero, mul_one]
  exact hval ▸ hd

private lemma deriv_log_Gamma_add_one_eq_polygamma :
    deriv (fun t : ℝ ↦ Real.log (Real.Gamma (t + 1))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ Real.polygamma 0 (t + 1) := by
  filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioi (-1 : ℝ))] with k hk
  exact (hasDerivAt_log_Gamma_add_one hk).deriv

/-- First cumulant $\langle x \rangle_c = C'(0) = -(\gamma + \ln \rho_0)$ of the exponential
scatterer density. -/
theorem deriv_expScattererCGF_zero (ρ₀ : ℝ) :
    deriv (expScattererCGF ρ₀) 0 = -(Real.eulerMascheroniConstant + Real.log ρ₀) := by
  have h_sub : expScattererCGF ρ₀ =
      (fun k : ℝ ↦ Real.log (Real.Gamma (k + 1))) - fun k : ℝ ↦ k * Real.log ρ₀ := rfl
  have hd1 := (hasDerivAt_log_Gamma_add_one (by norm_num : (-1 : ℝ) < 0)).differentiableAt
  have hd2 : HasDerivAt (fun k : ℝ ↦ k * Real.log ρ₀) (Real.log ρ₀) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.log ρ₀)
  rw [h_sub, deriv_sub hd1 hd2.differentiableAt,
    (hasDerivAt_log_Gamma_add_one (by norm_num : (-1 : ℝ) < 0)).deriv, hd2.deriv]
  have hp0 : (Real.polygamma 0 1 : ℂ) = -Real.eulerMascheroniConstant := by
    rw [Real.ofReal_polygamma_of_pos 0 zero_lt_one, Complex.polygamma_zero]
    exact Complex.digamma_one
  have hp0_real : Real.polygamma 0 1 = -Real.eulerMascheroniConstant := by
    exact_mod_cast hp0
  simp only [zero_add, hp0_real]
  ring

private lemma iteratedDeriv_log_Gamma_add_one_zero (m : ℕ) :
    iteratedDeriv (m + 1) (fun k : ℝ ↦ Real.log (Real.Gamma (k + 1))) 0 = Real.polygamma m 1 := by
  have h0 : Real.polygamma 0 = Real.digamma := funext Real.polygamma_zero
  rw [iteratedDeriv_succ', deriv_log_Gamma_add_one_eq_polygamma.iteratedDeriv_eq m,
    iteratedDeriv_comp_add_const]
  dsimp only
  rw [zero_add, Real.polygamma_def, ← h0]

/-- Higher cumulants $\langle x^n \rangle_c = C^{(n)}(0) = (-1)^n \zeta(n) \Gamma(n)$ for all
$n \ge 2$. -/
theorem iteratedDeriv_expScattererCGF_zero (ρ₀ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    iteratedDeriv n (expScattererCGF ρ₀) 0 =
      (-1 : ℝ) ^ n * (riemannZeta (n : ℂ)).re * Real.Gamma n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 1 ≤ m := by omega
  have h_sub : expScattererCGF ρ₀ =
      (fun k : ℝ ↦ Real.log (Real.Gamma (k + 1))) - fun k : ℝ ↦ k * Real.log ρ₀ := rfl
  have hd1 : ContDiffAt ℝ (m + 1) (fun k : ℝ ↦ Real.log (Real.Gamma (k + 1))) 0 := by
    have h_reg : ∀ j : ℕ, (0 : ℝ) + 1 + j ≠ 0 := fun j ↦ by positivity
    have h_poly_cd : ContDiffAt ℝ m (fun k : ℝ ↦ Real.polygamma 0 (k + 1)) 0 :=
      ((Real.contDiffAt_polygamma 0 h_reg).of_le (WithTop.coe_le_coe.mpr le_top)).comp (0 : ℝ)
        (contDiffAt_id.add contDiffAt_const)
    have h_fderiv : ContDiffAt ℝ m
        (fun k : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.polygamma 0 (k + 1))) 0 :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt.comp 0 h_poly_cd
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨_, ⟨Ioi (-1 : ℝ), isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioi (-1 : ℝ)),
      fun k hk ↦ (hasDerivAt_log_Gamma_add_one hk).hasFDerivAt⟩, h_fderiv⟩
  have hd2 : ContDiffAt ℝ (m + 1) (fun k : ℝ ↦ k * Real.log ρ₀) 0 :=
    contDiffAt_id.mul contDiffAt_const
  have h_lin_zero : iteratedDeriv (m + 1) (fun k : ℝ ↦ k * Real.log ρ₀) 0 = 0 := by
    rw [iteratedDeriv_succ']
    have hderiv_const : deriv (fun k : ℝ ↦ k * Real.log ρ₀) = fun _ : ℝ ↦ Real.log ρ₀ := by
      ext k
      simp
    rw [hderiv_const, iteratedDeriv_const, ite_eq_right]
    omega
  rw [h_sub, iteratedDeriv_sub hd1 hd2, h_lin_zero, sub_zero,
    iteratedDeriv_log_Gamma_add_one_zero]
  have h_poly_sum := (Real.hasSum_polygamma_of_pos hm zero_lt_one).tsum_eq
  have h_zeta_re : (riemannZeta ((m + 1 : ℕ) : ℂ)).re =
      ∑' k : ℕ, (1 : ℝ) / ((1 : ℝ) + k) ^ (m + 1) := by
    rw [zeta_nat_eq_tsum_of_gt_one (by omega)]
    have h_shift : (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (m + 1)) =
        ∑' k : ℕ, (1 : ℝ) / ((1 : ℝ) + k) ^ (m + 1) := by
      rw [(Real.summable_one_div_nat_pow.mpr (by omega)).tsum_eq_zero_add]
      have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ (m + 1) = 0 := by simp [Nat.add_eq_zero_iff]
      rw [h0, zero_add]
      exact tsum_congr fun k ↦ by push_cast; ring
    have h_ofReal : (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (m + 1)) =
        ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (m + 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ (m + 1))]
      exact tsum_congr fun k ↦ by push_cast; rfl
    rw [h_ofReal, Complex.ofReal_re, h_shift]
  rw [← h_poly_sum, h_zeta_re, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial,
    mul_assoc, mul_comm (∑' k : ℕ, (1 : ℝ) / ((1 : ℝ) + k) ^ (m + 1)), ← mul_assoc,
    ← tsum_mul_left]
  exact tsum_congr fun k ↦ by ring

/-- Second cumulant $\langle x^2 \rangle_c = C''(0) = \pi^2 / 6$ of the exponential-scatterer
distribution. -/
theorem iteratedDeriv_two_expScattererCGF_zero (ρ₀ : ℝ) :
    iteratedDeriv 2 (expScattererCGF ρ₀) 0 = Real.pi ^ 2 / 6 := by
  have h_sub : expScattererCGF ρ₀ =
      (fun k : ℝ ↦ Real.log (Real.Gamma (k + 1))) - fun k : ℝ ↦ k * Real.log ρ₀ := rfl
  have hd1 : ContDiffAt ℝ 2 (fun k : ℝ ↦ Real.log (Real.Gamma (k + 1))) 0 := by
    have h_reg : ∀ j : ℕ, (0 : ℝ) + 1 + j ≠ 0 := fun j ↦ by positivity
    have h_poly_cd : ContDiffAt ℝ 1 (fun k : ℝ ↦ Real.polygamma 0 (k + 1)) 0 :=
      ((Real.contDiffAt_polygamma 0 h_reg).of_le (WithTop.coe_le_coe.mpr le_top)).comp (0 : ℝ)
        (contDiffAt_id.add contDiffAt_const)
    have h_fderiv : ContDiffAt ℝ 1
        (fun k : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.polygamma 0 (k + 1))) 0 :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt.comp 0 h_poly_cd
    have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := rfl
    rw [h2, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨_, ⟨Ioi (-1 : ℝ), isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioi (-1 : ℝ)),
      fun k hk ↦ (hasDerivAt_log_Gamma_add_one hk).hasFDerivAt⟩, h_fderiv⟩
  have hd2 : ContDiffAt ℝ 2 (fun k : ℝ ↦ k * Real.log ρ₀) 0 :=
    contDiffAt_id.mul contDiffAt_const
  have h_lin_zero : iteratedDeriv 2 (fun k : ℝ ↦ k * Real.log ρ₀) 0 = 0 := by
    rw [iteratedDeriv_succ']
    have hderiv_const : deriv (fun k : ℝ ↦ k * Real.log ρ₀) = fun _ : ℝ ↦ Real.log ρ₀ := by
      ext k
      simp
    rw [hderiv_const, iteratedDeriv_const, ite_eq_right]
    decide
  rw [h_sub, iteratedDeriv_sub hd1 hd2, h_lin_zero, sub_zero,
    iteratedDeriv_log_Gamma_add_one_zero 1, Real.polygamma_one_one]

/-- Expresses `expScattererDensity (c₀ / D₀)` directly as an instance of the general zero-current
stationary formula `stationaryDensity` (Eq. (5), `main.tex:111`). -/
theorem expScattererDensity_eq_stationaryDensity {c₀ D₀ : ℝ} (hD₀ : D₀ ≠ 0) (x : ℝ) :
    expScattererDensity (c₀ / D₀) x =
      stationaryDensity (fun _ ↦ c₀) (fun u ↦ D₀ * Real.exp (-u))
        (c₀ * Real.exp (-(c₀ / D₀))) x := by
  have hint_eq : (∫ u in (0 : ℝ)..x, c₀ / (D₀ * Real.exp (-u))) =
      (c₀ / D₀) * (Real.exp x - 1) := by
    have hcongr : ∀ u : ℝ, c₀ / (D₀ * Real.exp (-u)) = (c₀ / D₀) * Real.exp u := by
      intro u
      rw [Real.exp_neg]
      field_simp [hD₀, (Real.exp_pos u).ne']
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
  have hexp_split : Real.exp (-(c₀ / D₀)) * Real.exp (-(c₀ / D₀ * (Real.exp x - 1))) =
      Real.exp (-(c₀ / D₀) * Real.exp x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold stationaryDensity expScattererDensity
  dsimp only
  rw [hint_eq, Real.exp_neg x, ← hexp_split]
  have hne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  field_simp [hD₀, hne]

/-- Stationary reversed-Gumbel probability measure on $\mathbb{R}$ with Lebesgue density
`expScattererDensity ρ₀` (Section 3.1). -/
noncomputable def expScattererMeasure (ρ₀ : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (expScattererDensity ρ₀ x)

theorem expScattererMeasure_def (ρ₀ : ℝ) :
    expScattererMeasure ρ₀ =
      volume.withDensity fun x ↦ ENNReal.ofReal (expScattererDensity ρ₀ x) := rfl

private lemma measurable_expScattererDensity (ρ₀ : ℝ) :
    Measurable (expScattererDensity ρ₀) := by
  unfold expScattererDensity
  fun_prop

private lemma integrable_expScattererDensity {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    Integrable (expScattererDensity ρ₀) := by
  by_contra hni
  have h0 := MeasureTheory.integral_undef hni
  rw [integral_expScattererDensity_eq_one hρ] at h0
  exact one_ne_zero h0

/-- For $\rho_0 > 0$, `expScattererMeasure ρ₀` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_expScattererMeasure {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    IsProbabilityMeasure (expScattererMeasure ρ₀) where
  measure_univ := by
    rw [expScattererMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_expScattererDensity hρ)
        (Filter.Eventually.of_forall fun x ↦ expScattererDensity_nonneg hρ.le x),
      integral_expScattererDensity_eq_one hρ, ENNReal.ofReal_one]

/-- Measure-theoretic moment-generating function `ProbabilityTheory.mgf` of `expScattererMeasure ρ₀`
for $k > -1$. -/
theorem mgf_id_expScattererMeasure {ρ₀ k : ℝ} (hρ : 0 < ρ₀) (hk : -1 < k) :
    mgf id (expScattererMeasure ρ₀) k = ρ₀ ^ (-k) * Real.Gamma (k + 1) := by
  rw [mgf, expScattererMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_expScattererDensity ρ₀).aemeasurable
      (Filter.Eventually.of_forall fun x ↦ expScattererDensity_nonneg hρ.le x)]
  have heq : (fun x : ℝ ↦ expScattererDensity ρ₀ x • Real.exp (k * id x)) =
      fun x : ℝ ↦ Real.exp (k * x) * expScattererDensity ρ₀ x := by
    ext x; simp [smul_eq_mul, mul_comm]
  rw [heq, mgf_expScatterer hρ hk]

/-- Measure-theoretic cumulant-generating function `ProbabilityTheory.cgf` of
`expScattererMeasure ρ₀` for $k > -1$ (Eq. (6), `main.tex:122`). -/
theorem cgf_id_expScattererMeasure {ρ₀ k : ℝ} (hρ : 0 < ρ₀) (hk : -1 < k) :
    cgf id (expScattererMeasure ρ₀) k = expScattererCGF ρ₀ k := by
  rw [cgf, mgf_id_expScattererMeasure hρ hk,
    Real.log_mul (Real.rpow_pos_of_pos hρ (-k)).ne' (Real.Gamma_pos_of_pos (by linarith)).ne',
    Real.log_rpow hρ]
  unfold expScattererCGF
  ring

private lemma cgf_id_expScattererMeasure_eventuallyEq {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    cgf id (expScattererMeasure ρ₀) =ᶠ[𝓝 (0 : ℝ)] expScattererCGF ρ₀ := by
  filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioi (-1 : ℝ))] with k hk
  exact cgf_id_expScattererMeasure hρ hk

/-- First cumulant `ProbabilityTheory.cumulant` of `expScattererMeasure ρ₀`:
$\kappa_1 = -(\gamma + \ln \rho_0)$ (`main.tex:126`). -/
theorem cumulant_id_expScattererMeasure_one {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    cumulant id 1 (expScattererMeasure ρ₀) =
      -(Real.eulerMascheroniConstant + Real.log ρ₀) := by
  rw [cumulant_def, (cgf_id_expScattererMeasure_eventuallyEq hρ).iteratedDeriv_eq 1,
    iteratedDeriv_one, deriv_expScattererCGF_zero]

/-- Second cumulant `ProbabilityTheory.cumulant` of `expScattererMeasure ρ₀`:
$\kappa_2 = \pi^2 / 6$ (`main.tex:127`). -/
theorem cumulant_id_expScattererMeasure_two {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    cumulant id 2 (expScattererMeasure ρ₀) = Real.pi ^ 2 / 6 := by
  rw [cumulant_def, (cgf_id_expScattererMeasure_eventuallyEq hρ).iteratedDeriv_eq 2,
    iteratedDeriv_two_expScattererCGF_zero]

/-- General $n$-th cumulant `ProbabilityTheory.cumulant` of `expScattererMeasure ρ₀` for $n \ge 2$:
$\kappa_n = (-1)^n \zeta(n) \Gamma(n)$ (`main.tex:130`). -/
theorem cumulant_id_expScattererMeasure_of_two_le {ρ₀ : ℝ} (hρ : 0 < ρ₀) {n : ℕ} (hn : 2 ≤ n) :
    cumulant id n (expScattererMeasure ρ₀) =
      (-1 : ℝ) ^ n * (riemannZeta (n : ℂ)).re * Real.Gamma n := by
  rw [cumulant_def, (cgf_id_expScattererMeasure_eventuallyEq hρ).iteratedDeriv_eq n,
    iteratedDeriv_expScattererCGF_zero ρ₀ hn]

/-! ### Subsection 3.2: Skewed-Cauchy (Landau-Class) Stationary Distribution -/

/-- Stationary skewed-Cauchy (Landau-class) probability density
$p(x) = \frac{\rho_0}{2\sinh(\rho_0\pi/(2l))} \frac{\exp(-(\rho_0/l)\arctan(x/l))}{x^2 + l^2}$. -/
noncomputable def landauDensity (ρ₀ l x : ℝ) : ℝ :=
  (ρ₀ / (2 * Real.sinh (ρ₀ * Real.pi / (2 * l)))) *
    (Real.exp (-(ρ₀ / l) * Real.arctan (x / l)) / (x ^ 2 + l ^ 2))

theorem landauDensity_nonneg {ρ₀ l : ℝ} (hρ : 0 < ρ₀) (hl : 0 < l) (x : ℝ) :
    0 ≤ landauDensity ρ₀ l x := by
  unfold landauDensity
  have hsinh : 0 < Real.sinh (ρ₀ * Real.pi / (2 * l)) :=
    sinh_pos_of_pos (by positivity)
  positivity

/-- Normalization $\int_{-\infty}^\infty p(x)\,\mathrm{d}x = 1$ of `landauDensity` for $\rho_0 > 0$
and $l > 0$. -/
theorem integral_landauDensity_eq_one {ρ₀ l : ℝ} (hρ : 0 < ρ₀) (hl : 0 < l) :
    (∫ x : ℝ, landauDensity ρ₀ l x) = 1 := by
  unfold landauDensity
  rw [MeasureTheory.integral_const_mul]
  let α := ρ₀ / l
  have hα : α ≠ 0 := (div_pos hρ hl).ne'
  have h_deriv : ∀ x ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ Real.arctan (x / l)) (l / (x ^ 2 + l ^ 2)) univ x := by
    intro x _
    have hd := ((hasDerivAt_id x).div_const l).arctan
    dsimp only [id_eq] at hd
    have heq : 1 / (1 + (x / l) ^ 2) * (1 / l) = l / (x ^ 2 + l ^ 2) := by
      field_simp [hl.ne']
      ring
    rw [heq] at hd
    exact hd.hasDerivWithinAt
  have h_bij : BijOn (fun x : ℝ ↦ Real.arctan (x / l)) univ
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    refine ⟨fun x _ ↦ ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩, ?_, ?_⟩
    · intro x _ y _ hxy
      exact (div_left_inj₀ hl.ne').mp (Real.arctan_injective hxy)
    · intro u hu
      refine ⟨l * Real.tan u, trivial, ?_⟩
      dsimp only
      rw [mul_div_cancel_left₀ _ hl.ne', Real.arctan_tan hu.1 hu.2]
  have h_sub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ h_deriv h_bij.injOn (fun u : ℝ ↦ (1 / l) * Real.exp (-α * u))
  rw [h_bij.image_eq, Measure.restrict_univ] at h_sub
  have h_lhs : (∫ x : ℝ, |l / (x ^ 2 + l ^ 2)| • ((1 / l) * Real.exp (-α * Real.arctan (x / l)))) =
      ∫ x : ℝ, Real.exp (-(ρ₀ / l) * Real.arctan (x / l)) / (x ^ 2 + l ^ 2) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [abs_of_pos (by positivity), smul_eq_mul]
    dsimp only [α]
    field_simp [hl.ne']
  rw [← h_lhs, ← h_sub, MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have h_prim : ∀ u ∈ uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ -(1 / (l * α)) * Real.exp (-α * t))
        ((1 / l) * Real.exp (-α * u)) u := by
    intro u _
    have hd := (((hasDerivAt_id u).const_mul (-α)).exp).const_mul (-(1 / (l * α)))
    dsimp only [id_eq] at hd
    have heq : -(1 / (l * α)) * (Real.exp (-α * u) * (-α * 1)) = (1 / l) * Real.exp (-α * u) := by
      field_simp [hl.ne', hα]
    rw [heq] at hd
    exact hd
  have h_int : IntervalIntegrable (fun u : ℝ ↦ (1 / l) * Real.exp (-α * u)) volume
      (-(Real.pi / 2)) (Real.pi / 2) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
      (1 / l)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_prim h_int]
  have hsinh : 0 < Real.sinh (ρ₀ * Real.pi / (2 * l)) :=
    sinh_pos_of_pos (by positivity)
  rw [Real.sinh_eq]
  dsimp only [α]
  have h_arg1 : -(ρ₀ / l) * (Real.pi / 2) = -(ρ₀ * Real.pi / (2 * l)) := by ring
  have h_arg2 : -(ρ₀ / l) * -(Real.pi / 2) = ρ₀ * Real.pi / (2 * l) := by ring
  rw [h_arg1, h_arg2]
  have hdiff : Real.exp (ρ₀ * Real.pi / (2 * l)) - Real.exp (-(ρ₀ * Real.pi / (2 * l))) ≠ 0 := by
    have : Real.exp (-(ρ₀ * Real.pi / (2 * l))) < Real.exp (ρ₀ * Real.pi / (2 * l)) :=
      Real.exp_lt_exp.mpr (by linarith [show 0 < ρ₀ * Real.pi / (2 * l) by positivity])
    linarith
  field_simp [hl.ne', hρ.ne', hdiff]
  ring

private lemma not_integrableOn_inv_Ioi {l : ℝ} (hl : 0 < l) :
    ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioi l) := by
  intro hint
  have h_tendsto : Tendsto (fun R : ℝ ↦ ∫ x in l..R, x⁻¹) atTop atTop := by
    have h_eq : ∀ᶠ R : ℝ in atTop, (∫ x in l..R, x⁻¹) = Real.log R - Real.log l := by
      filter_upwards [eventually_gt_atTop l] with R hR
      rw [integral_inv_of_pos hl (lt_trans hl hR), Real.log_div (lt_trans hl hR).ne' hl.ne']
    exact (Real.tendsto_log_atTop.atTop_add tendsto_const_nhds).congr'
      (h_eq.mono fun R hR ↦ by simpa [sub_eq_add_neg] using hR.symm)
  have h_bdd : ∀ᶠ R : ℝ in atTop, (∫ x in l..R, x⁻¹) ≤ ∫ x in Ioi l, x⁻¹ := by
    filter_upwards [eventually_gt_atTop l] with R hR
    rw [intervalIntegral.integral_of_le hR.le]
    refine setIntegral_mono_set hint ?_ Ioc_subset_Ioi_self.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : l < x)
    exact inv_nonneg.mpr (lt_trans hl hx).le
  obtain ⟨R, hgt, hle⟩ := ((h_tendsto.eventually_gt_atTop (∫ x in Ioi l, x⁻¹)).and h_bdd).exists
  linarith

/-- Divergence of all integer moments of order $n \ge 1$ for `landauDensity ρ₀ l`
($\rho_0 > 0, l > 0$): $x \mapsto x^n p(x)$ is not Bochner integrable on $\mathbb{R}$
(`main.tex:140`). -/
theorem not_integrable_pow_mul_landauDensity {ρ₀ l : ℝ} (hρ : 0 < ρ₀) (hl : 0 < l)
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ Integrable (fun x : ℝ ↦ x ^ n * landauDensity ρ₀ l x) := by
  intro hint
  let M : ℝ := max l 1
  have hM_pos : 0 < M := lt_of_lt_of_le hl (le_max_left l 1)
  have hsinh : 0 < Real.sinh (ρ₀ * Real.pi / (2 * l)) :=
    sinh_pos_of_pos (by positivity)
  let c₀ := (ρ₀ / (2 * Real.sinh (ρ₀ * Real.pi / (2 * l)))) *
    Real.exp (-(ρ₀ / l) * (Real.pi / 2)) / 2
  have hc₀ : 0 < c₀ := by positivity
  have h_inv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioi M) := by
    have h1 : IntegrableOn (fun x : ℝ ↦ c₀ * x⁻¹) (Ioi M) := by
      refine hint.integrableOn.mono'
        (aestronglyMeasurable_const.mul measurable_inv.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hxM : M < x)
      have hxl : l < x := lt_of_le_of_lt (le_max_left l 1) hxM
      have hx1 : 1 ≤ x := (lt_of_le_of_lt (le_max_right l 1) hxM).le
      have hx_pos : 0 < x := lt_trans hl hxl
      have hpow_ge : x ≤ x ^ n := le_self_pow₀ hx1 (by omega)
      have hlandau_nn : 0 ≤ landauDensity ρ₀ l x := landauDensity_nonneg hρ hl x
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hatan : Real.arctan (x / l) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
      have hexp : Real.exp (-(ρ₀ / l) * (Real.pi / 2)) ≤
          Real.exp (-(ρ₀ / l) * Real.arctan (x / l)) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hatan (neg_nonpos.mpr (div_nonneg hρ.le hl.le)))
      have hfrac : (1 / 2) * x⁻¹ ≤ x / (x ^ 2 + l ^ 2) := by
        rw [one_div, ← mul_inv, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hmul : Real.exp (-(ρ₀ / l) * (Real.pi / 2)) * ((1 / 2) * x⁻¹) ≤
          Real.exp (-(ρ₀ / l) * Real.arctan (x / l)) * (x / (x ^ 2 + l ^ 2)) :=
        mul_le_mul hexp hfrac (by positivity) (Real.exp_nonneg _)
      have hpre : 0 < ρ₀ / (2 * Real.sinh (ρ₀ * Real.pi / (2 * l))) := by positivity
      have hx_bound : c₀ * x⁻¹ ≤ x * landauDensity ρ₀ l x := by
        unfold landauDensity
        dsimp only [c₀]
        calc
          (ρ₀ / (2 * Real.sinh (ρ₀ * Real.pi / (2 * l)))) *
              Real.exp (-(ρ₀ / l) * (Real.pi / 2)) / 2 * x⁻¹
            ≤ (ρ₀ / (2 * Real.sinh (ρ₀ * Real.pi / (2 * l)))) *
                (Real.exp (-(ρ₀ / l) * Real.arctan (x / l)) * (x / (x ^ 2 + l ^ 2))) := by
              linarith [mul_le_mul_of_nonneg_left hmul hpre.le]
          _ = x * ((ρ₀ / (2 * Real.sinh (ρ₀ * Real.pi / (2 * l)))) *
                (Real.exp (-(ρ₀ / l) * Real.arctan (x / l)) / (x ^ 2 + l ^ 2))) := by ring
      exact hx_bound.trans (mul_le_mul_of_nonneg_right hpow_ge hlandau_nn)
    have h2 : IntegrableOn (fun x : ℝ ↦ c₀⁻¹ * (c₀ * x⁻¹)) (Ioi M) := h1.const_mul c₀⁻¹
    refine h2.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]
  exact not_integrableOn_inv_Ioi hM_pos h_inv

/-- Divergence of the first absolute moment of `landauDensity ρ₀ l` ($\rho_0 > 0, l > 0$):
$x \mapsto x \, p(x)$ is not Bochner integrable on $\mathbb{R}$. -/
theorem not_integrable_mul_landauDensity {ρ₀ l : ℝ} (hρ : 0 < ρ₀) (hl : 0 < l) :
    ¬ Integrable (fun x : ℝ ↦ x * landauDensity ρ₀ l x) := by
  simpa using not_integrable_pow_mul_landauDensity hρ hl (n := 1) le_rfl

/-- Divergence of the second moment of `landauDensity ρ₀ l` ($\rho_0 > 0, l > 0$):
$x \mapsto x^2 p(x)$ is not Bochner integrable on $\mathbb{R}$. -/
theorem not_integrable_sq_mul_landauDensity {ρ₀ l : ℝ} (hρ : 0 < ρ₀) (hl : 0 < l) :
    ¬ Integrable (fun x : ℝ ↦ x ^ 2 * landauDensity ρ₀ l x) :=
  not_integrable_pow_mul_landauDensity hρ hl (by decide)

/-- Stationary skewed-Cauchy (Landau-class) probability measure on $\mathbb{R}$ with Lebesgue
density `landauDensity ρ₀ l` (Section 3.2). -/
noncomputable def landauMeasure (ρ₀ l : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (landauDensity ρ₀ l x)

theorem landauMeasure_def (ρ₀ l : ℝ) :
    landauMeasure ρ₀ l =
      volume.withDensity fun x ↦ ENNReal.ofReal (landauDensity ρ₀ l x) := rfl

private lemma measurable_landauDensity (ρ₀ l : ℝ) :
    Measurable (landauDensity ρ₀ l) := by
  unfold landauDensity
  fun_prop

private lemma integrable_landauDensity {ρ₀ l : ℝ} (hρ : 0 < ρ₀) (hl : 0 < l) :
    Integrable (landauDensity ρ₀ l) := by
  by_contra hni
  have h0 := MeasureTheory.integral_undef hni
  rw [integral_landauDensity_eq_one hρ hl] at h0
  exact one_ne_zero h0

/-- For $\rho_0 > 0$ and $l > 0$, `landauMeasure ρ₀ l` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_landauMeasure {ρ₀ l : ℝ} (hρ : 0 < ρ₀) (hl : 0 < l) :
    IsProbabilityMeasure (landauMeasure ρ₀ l) where
  measure_univ := by
    rw [landauMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_landauDensity hρ hl)
        (Filter.Eventually.of_forall fun x ↦ landauDensity_nonneg hρ hl x),
      integral_landauDensity_eq_one hρ hl, ENNReal.ofReal_one]

/-- Every integer moment $\int x^n\,\mathrm{d}(\mathrm{landauMeasure}\,\rho_0\,l)$ ($n \ge 1$)
fails to be Bochner integrable (`main.tex:140`). -/
theorem not_integrable_pow_landauMeasure {ρ₀ l : ℝ} (hρ : 0 < ρ₀) (hl : 0 < l)
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ Integrable (fun x : ℝ ↦ x ^ n) (landauMeasure ρ₀ l) := by
  rw [landauMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_landauDensity ρ₀ l).aemeasurable
      (Filter.Eventually.of_forall fun x ↦ landauDensity_nonneg hρ hl x)]
  intro hint
  refine not_integrable_pow_mul_landauDensity hρ hl hn ?_
  refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- Right power-law tail asymptotic ($\alpha = 1$ Pareto/Cauchy exponent, `main.tex:140`):
$\lim_{x \to +\infty} x^2 p(x) = \frac{\rho_0 \exp(-\rho_0\pi / (2l))}{2\sinh(\rho_0\pi/(2l))}$. -/
theorem tendsto_sq_mul_landauDensity_atTop {ρ₀ l : ℝ} (hl : 0 < l) :
    Tendsto (fun x : ℝ ↦ x ^ 2 * landauDensity ρ₀ l x) atTop
      (𝓝 ((ρ₀ / (2 * Real.sinh (ρ₀ * Real.pi / (2 * l)))) *
        Real.exp (-(ρ₀ * Real.pi / (2 * l))))) := by
  have h_atan : Tendsto (fun x : ℝ ↦ Real.arctan (x / l)) atTop (𝓝 (Real.pi / 2)) :=
    (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp (tendsto_id.atTop_div_const hl)
  have h_exp : Tendsto (fun x : ℝ ↦ Real.exp (-(ρ₀ / l) * Real.arctan (x / l))) atTop
      (𝓝 (Real.exp (-(ρ₀ * Real.pi / (2 * l))))) := by
    have harg : -(ρ₀ / l) * (Real.pi / 2) = -(ρ₀ * Real.pi / (2 * l)) := by ring
    rw [← harg]
    exact Real.continuous_exp.continuousAt.tendsto.comp (h_atan.const_mul (-(ρ₀ / l)))
  have h_rat : Tendsto (fun x : ℝ ↦ x ^ 2 / (x ^ 2 + l ^ 2)) atTop (𝓝 1) := by
    have h_inv_sq : Tendsto (fun x : ℝ ↦ l ^ 2 * (x⁻¹ ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.pow 2).const_mul (l ^ 2)
    have h_denom : Tendsto (fun x : ℝ ↦ (1 : ℝ) + l ^ 2 * (x⁻¹ ^ 2)) atTop (𝓝 1) := by
      simpa using h_inv_sq.const_add (1 : ℝ)
    have h_inv_denom : Tendsto (fun x : ℝ ↦ ((1 : ℝ) + l ^ 2 * (x⁻¹ ^ 2))⁻¹) atTop (𝓝 1) := by
      simpa using h_denom.inv₀ one_ne_zero
    refine h_inv_denom.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx_ne : x ≠ 0 := hx.ne'
    have hsq_pos : x ^ 2 + l ^ 2 ≠ 0 := by positivity
    field_simp [hx_ne, hsq_pos]
  have h_prod := (h_exp.mul h_rat).const_mul (ρ₀ / (2 * Real.sinh (ρ₀ * Real.pi / (2 * l))))
  rw [mul_one] at h_prod
  refine h_prod.congr fun x ↦ ?_
  unfold landauDensity
  ring

/-- Left power-law tail asymptotic ($\alpha = 1$ Pareto/Cauchy exponent, `main.tex:140`):
$\lim_{x \to -\infty} x^2 p(x) = \frac{\rho_0 \exp(\rho_0\pi / (2l))}{2\sinh(\rho_0\pi/(2l))}$. -/
theorem tendsto_sq_mul_landauDensity_atBot {ρ₀ l : ℝ} (hl : 0 < l) :
    Tendsto (fun x : ℝ ↦ x ^ 2 * landauDensity ρ₀ l x) atBot
      (𝓝 ((ρ₀ / (2 * Real.sinh (ρ₀ * Real.pi / (2 * l)))) *
        Real.exp (ρ₀ * Real.pi / (2 * l)))) := by
  have h_div : Tendsto (fun x : ℝ ↦ x / l) atBot atBot := by
    have h1 : Tendsto (fun x : ℝ ↦ -((-x) / l)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_neg_atBot_atTop.atTop_div_const hl)
    exact h1.congr fun x ↦ by ring
  have h_atan : Tendsto (fun x : ℝ ↦ Real.arctan (x / l)) atBot (𝓝 (-(Real.pi / 2))) :=
    (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atBot).1.comp h_div
  have h_exp : Tendsto (fun x : ℝ ↦ Real.exp (-(ρ₀ / l) * Real.arctan (x / l))) atBot
      (𝓝 (Real.exp (ρ₀ * Real.pi / (2 * l)))) := by
    have harg : -(ρ₀ / l) * -(Real.pi / 2) = ρ₀ * Real.pi / (2 * l) := by ring
    rw [← harg]
    exact Real.continuous_exp.continuousAt.tendsto.comp (h_atan.const_mul (-(ρ₀ / l)))
  have h_rat : Tendsto (fun x : ℝ ↦ x ^ 2 / (x ^ 2 + l ^ 2)) atBot (𝓝 1) := by
    have h_inv_sq : Tendsto (fun x : ℝ ↦ l ^ 2 * ((-x)⁻¹ ^ 2)) atBot (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop).pow 2).const_mul (l ^ 2)
    have h_denom : Tendsto (fun x : ℝ ↦ (1 : ℝ) + l ^ 2 * ((-x)⁻¹ ^ 2)) atBot (𝓝 1) := by
      simpa using h_inv_sq.const_add (1 : ℝ)
    have h_inv_denom : Tendsto (fun x : ℝ ↦ ((1 : ℝ) + l ^ 2 * ((-x)⁻¹ ^ 2))⁻¹) atBot (𝓝 1) := by
      simpa using h_denom.inv₀ one_ne_zero
    refine h_inv_denom.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    have hx_ne : x ≠ 0 := hx.ne
    have hsq_pos : x ^ 2 + l ^ 2 ≠ 0 := by positivity
    field_simp [hx_ne, hsq_pos]
  have h_prod := (h_exp.mul h_rat).const_mul (ρ₀ / (2 * Real.sinh (ρ₀ * Real.pi / (2 * l))))
  rw [mul_one] at h_prod
  refine h_prod.congr fun x ↦ ?_
  unfold landauDensity
  ring

/-- Expresses `landauDensity (c₀ / D₀) l` directly as an instance of the general zero-current
stationary formula `stationaryDensity` for $D(x) = D_0 (l^2 + x^2)$ (Eqs. (5) & (7)). -/
theorem landauDensity_eq_stationaryDensity {c₀ D₀ l : ℝ} (hD₀ : D₀ ≠ 0) (hl : l ≠ 0) (x : ℝ) :
    landauDensity (c₀ / D₀) l x =
      stationaryDensity (fun _ ↦ c₀) (fun u ↦ D₀ * (l ^ 2 + u ^ 2))
        (c₀ / (2 * Real.sinh ((c₀ / D₀) * Real.pi / (2 * l)))) x := by
  have hint_eq : (∫ u in (0 : ℝ)..x, c₀ / (D₀ * (l ^ 2 + u ^ 2))) =
      ((c₀ / D₀) / l) * Real.arctan (x / l) := by
    have hprim : ∀ u ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ ↦ ((c₀ / D₀) / l) * Real.arctan (t / l))
          (c₀ / (D₀ * (l ^ 2 + u ^ 2))) u := by
      intro u _
      have hd := (((hasDerivAt_id u).div_const l).arctan).const_mul ((c₀ / D₀) / l)
      dsimp only [id_eq] at hd
      convert hd using 1
      have hsq : l ^ 2 + u ^ 2 ≠ 0 := by positivity
      field_simp [hD₀, hl, hsq]
    have hint : IntervalIntegrable (fun u : ℝ ↦ c₀ / (D₀ * (l ^ 2 + u ^ 2))) volume 0 x := by
      refine (continuous_const.div ?_ ?_).intervalIntegrable 0 x
      · fun_prop
      · intro u; exact mul_ne_zero hD₀ (by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint, zero_div, Real.arctan_zero,
      mul_zero, sub_zero]
  unfold stationaryDensity landauDensity
  rw [hint_eq]
  have hsq : x ^ 2 + l ^ 2 ≠ 0 := by positivity
  have hsq' : l ^ 2 + x ^ 2 ≠ 0 := by positivity
  have hexp_eq : Real.exp (-((c₀ / D₀) / l * Real.arctan (x / l))) =
      Real.exp (-(c₀ / D₀ / l) * Real.arctan (x / l)) := by
    congr 1; ring
  rw [hexp_eq]
  field_simp [hD₀, hsq, hsq']
  ring

/-- Corrected stationary Fokker–Planck verification: with $D(x) = D_0 (l^2 + x^2)$, $c(x) = c_0$,
and $\rho_0 = c_0 / D_0$, `landauDensity ρ₀ l` satisfies $c_0 p(x) + (D(x) p(x))' = 0$. -/
theorem stationaryFokkerPlanckRes_landau_corrected {c₀ D₀ l : ℝ} (hD₀ : D₀ ≠ 0) (hl : l ≠ 0)
    (x : ℝ) :
    stationaryFokkerPlanckRes (fun _ ↦ c₀) (fun u ↦ D₀ * (l ^ 2 + u ^ 2))
      (landauDensity (c₀ / D₀) l) x = 0 := by
  let ρ₀ := c₀ / D₀
  let C := D₀ * (ρ₀ / (2 * Real.sinh (ρ₀ * Real.pi / (2 * l))))
  have hprod : (fun u ↦ D₀ * (l ^ 2 + u ^ 2) * landauDensity ρ₀ l u) =
      fun u ↦ C * Real.exp (-(ρ₀ / l) * Real.arctan (u / l)) := by
    ext u
    unfold landauDensity
    dsimp only [C]
    have hsq : u ^ 2 + l ^ 2 ≠ 0 := by positivity
    field_simp [hsq]
    ring
  have hd : HasDerivAt (fun u ↦ C * Real.exp (-(ρ₀ / l) * Real.arctan (u / l)))
      (C * (Real.exp (-(ρ₀ / l) * Real.arctan (x / l)) *
        (-(ρ₀ / l) * (1 / (1 + (x / l) ^ 2) * (1 / l))))) x :=
    ((((((hasDerivAt_id x).div_const l).arctan).const_mul (-(ρ₀ / l))).exp).const_mul C)
  unfold stationaryFokkerPlanckRes
  rw [hprod, hd.deriv]
  unfold landauDensity
  dsimp only [C, ρ₀]
  have hsq : x ^ 2 + l ^ 2 ≠ 0 := by positivity
  field_simp [hD₀, hl, hsq]
  ring

/-- Counterexample demonstrating the Section 3.2 diffusion-coefficient misprint (`main.tex:136`):
for the literal $D(x) = D_0 / (l^2 + x^2)$ with $c_0 = D_0 = l = 1$, `landauDensity 1 1` does not
satisfy the stationary Fokker–Planck equation $c_0 p(x) + (D(x) p(x))' = 0$ at $x = 1$. -/
theorem stationaryFokkerPlanckRes_landau_literal_ne_zero :
    stationaryFokkerPlanckRes (fun _ ↦ (1 : ℝ)) (fun u ↦ (1 : ℝ) / ((1 : ℝ) ^ 2 + u ^ 2))
      (landauDensity 1 1) 1 ≠ 0 := by
  let p := landauDensity 1 1
  have hp_pos : 0 < p 1 := by
    unfold p landauDensity
    have hsinh : 0 < Real.sinh (1 * Real.pi / (2 * 1)) := sinh_pos_of_pos (by positivity)
    positivity
  have h1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) / ((1 : ℝ) ^ 2 + u ^ 2)) (-1 / 2) 1 := by
    have hd := (((hasDerivAt_id (1 : ℝ)).pow 2).const_add ((1 : ℝ) ^ 2)).inv
      (by norm_num : (1 : ℝ) ^ 2 + 1 ^ 2 ≠ 0)
    dsimp only [id_eq, Pi.pow_apply] at hd
    have heq : (fun u : ℝ ↦ (1 : ℝ) / ((1 : ℝ) ^ 2 + u ^ 2)) =
        ((fun u : ℝ ↦ (1 : ℝ) ^ 2 + u ^ 2))⁻¹ := by
      ext u
      simp [one_div]
    rw [heq]
    convert hd using 1
    norm_num
  have h2 : HasDerivAt p (-3 / 2 * p 1) 1 := by
    have hnum : HasDerivAt (fun u : ℝ ↦ Real.exp (-(1 / 1) * Real.arctan (u / 1)))
        (-1 / 2 * Real.exp (-(1 / 1) * Real.arctan (1 / 1))) 1 := by
      have hd := ((((hasDerivAt_id (1 : ℝ)).div_const 1).arctan).const_mul (-(1 / 1))).exp
      dsimp only [id_eq] at hd
      convert hd using 1
      norm_num [Real.arctan_one]
      ring
    have hden : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 1 ^ 2) 2 1 := by
      have hd := ((hasDerivAt_id (1 : ℝ)).pow 2).add_const ((1 : ℝ) ^ 2)
      dsimp only [id_eq, Pi.pow_apply] at hd
      convert hd using 1
      norm_num
    have hquot := (hnum.div hden (by norm_num)).const_mul
      (1 / (2 * Real.sinh (1 * Real.pi / (2 * 1))))
    have hpeq : p = fun u : ℝ ↦ (1 / (2 * Real.sinh (1 * Real.pi / (2 * 1)))) *
        (Real.exp (-(1 / 1) * Real.arctan (u / 1)) / (u ^ 2 + 1 ^ 2)) := rfl
    rw [hpeq]
    convert hquot using 1
    dsimp only [p]
    ring
  have hprod_deriv := h1.mul h2
  unfold stationaryFokkerPlanckRes
  change (1 : ℝ) * p 1 + deriv ((fun u : ℝ ↦ (1 : ℝ) / ((1 : ℝ) ^ 2 + u ^ 2)) * p) 1 ≠ 0
  rw [hprod_deriv.deriv]
  linarith

/-- Universal disproof of the Section 3.2 diffusion misprint (`main.tex:136`) under all standing
hypotheses $c_0 > 0$, $D_0 > 0$, $l > 0$: `landauDensity (c₀ / D₀) l` never satisfies the
stationary Fokker–Planck equation $c_0 p(x) + (D(x) p(x))' = 0$ on $\mathbb{R}$ for the literal
$D(x) = D_0 / (l^2 + x^2)$. -/
theorem not_forall_stationaryFokkerPlanckRes_landau_literal {c₀ D₀ l : ℝ}
    (hc₀ : 0 < c₀) (hD₀ : 0 < D₀) (hl : 0 < l) :
    ¬ ∀ x : ℝ,
      stationaryFokkerPlanckRes (fun _ ↦ c₀) (fun u ↦ D₀ / (l ^ 2 + u ^ 2))
        (landauDensity (c₀ / D₀) l) x = 0 := by
  intro hall
  let ρ₀ := c₀ / D₀
  let p := landauDensity ρ₀ l
  let C := D₀ * (ρ₀ / (2 * Real.sinh (ρ₀ * Real.pi / (2 * l))))
  have heval (x : ℝ) :
      stationaryFokkerPlanckRes (fun _ ↦ c₀) (fun u ↦ D₀ / (l ^ 2 + u ^ 2)) p x =
        (c₀ - (c₀ + 4 * D₀ * x) / (l ^ 2 + x ^ 2) ^ 2) * p x := by
    have hf : HasDerivAt (fun u : ℝ ↦ ((l ^ 2 + u ^ 2) ^ 2)⁻¹)
        (-((2 : ℕ) * (l ^ 2 + x ^ 2) ^ (2 - 1) * (2 * x)) / ((l ^ 2 + x ^ 2) ^ 2) ^ 2) x := by
      have hquad : HasDerivAt (fun u : ℝ ↦ l ^ 2 + u ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_id x).pow 2).const_add (l ^ 2)
      have hpow2 : HasDerivAt (fun u : ℝ ↦ (l ^ 2 + u ^ 2) ^ 2)
          ((2 : ℕ) * (l ^ 2 + x ^ 2) ^ (2 - 1) * (2 * x)) x := hquad.pow 2
      exact hpow2.inv (by positivity)
    have hg : HasDerivAt (fun u : ℝ ↦ C * Real.exp (-(ρ₀ / l) * Real.arctan (u / l)))
        (C * (Real.exp (-(ρ₀ / l) * Real.arctan (x / l)) *
          (-(ρ₀ / l) * (1 / (1 + (x / l) ^ 2) * (1 / l))))) x :=
      ((((((hasDerivAt_id x).div_const l).arctan).const_mul (-(ρ₀ / l))).exp).const_mul C)
    have hprod_eq : (fun u : ℝ ↦ D₀ / (l ^ 2 + u ^ 2) * p u) =
        ((fun u : ℝ ↦ ((l ^ 2 + u ^ 2) ^ 2)⁻¹) *
          fun u : ℝ ↦ C * Real.exp (-(ρ₀ / l) * Real.arctan (u / l))) := by
      ext u
      dsimp only [Pi.mul_apply, p, C]
      unfold landauDensity
      have hsq1 : l ^ 2 + u ^ 2 ≠ 0 := by positivity
      have hsq2 : u ^ 2 + l ^ 2 ≠ 0 := by positivity
      field_simp [hsq1, hsq2]
      ring
    unfold stationaryFokkerPlanckRes
    rw [hprod_eq, (hf.mul hg).deriv]
    dsimp only [p, C, ρ₀]
    unfold landauDensity
    have hsq1 : l ^ 2 + x ^ 2 ≠ 0 := by positivity
    have hsq2 : x ^ 2 + l ^ 2 ≠ 0 := by positivity
    push_cast
    field_simp [hc₀.ne', hD₀.ne', hl.ne', hsq1, hsq2]
    ring
  have hp_pos (x : ℝ) : 0 < p x := by
    dsimp only [p]
    unfold landauDensity
    have hρ : 0 < ρ₀ := div_pos hc₀ hD₀
    have hsinh : 0 < Real.sinh (ρ₀ * Real.pi / (2 * l)) := sinh_pos_of_pos (by positivity)
    positivity
  have h_pos_l := hall l
  rw [heval l, mul_eq_zero] at h_pos_l
  have h1 : c₀ - (c₀ + 4 * D₀ * l) / (l ^ 2 + l ^ 2) ^ 2 = 0 :=
    h_pos_l.resolve_right (hp_pos l).ne'
  have h_neg_l := hall (-l)
  rw [heval (-l), mul_eq_zero] at h_neg_l
  have h2 : c₀ - (c₀ + 4 * D₀ * (-l)) / (l ^ 2 + (-l) ^ 2) ^ 2 = 0 :=
    h_neg_l.resolve_right (hp_pos (-l)).ne'
  have hdiff : ((c₀ - (c₀ + 4 * D₀ * (-l)) / (l ^ 2 + (-l) ^ 2) ^ 2) -
      (c₀ - (c₀ + 4 * D₀ * l) / (l ^ 2 + l ^ 2) ^ 2)) * (2 * l ^ 2) ^ 2 = 8 * D₀ * l := by
    have hden : (l ^ 2 + l ^ 2) ^ 2 ≠ 0 := by positivity
    have hden2 : l ^ 2 + (-l) ^ 2 = l ^ 2 + l ^ 2 := by ring
    rw [hden2]
    field_simp [hden]
    ring
  rw [h1, h2, sub_zero, zero_mul] at hdiff
  have hpos_rhs : 0 < 8 * D₀ * l := by positivity
  linarith

end Papers.arxiv_2404_19478
