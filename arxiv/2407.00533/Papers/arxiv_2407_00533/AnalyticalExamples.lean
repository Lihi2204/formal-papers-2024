module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwei Hu, Samuel Q. Van Fleet, Andy T. S.
   Wan, "Fully Discrete Energy-Dissipative and Conservative Discrete Gradient Particle Methods
   for a Class of Continuity Equations", arXiv:2407.00533, https://arxiv.org/abs/2407.00533,
   DOI: https://doi.org/10.1137/24m1674054. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.HeatFlow
public import PaperLib.InformationTheory.Renyi.Barenblatt
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2407_00533.ContinuumBilinear

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Analytical Benchmark Solutions and Discrete Error Diagnostics

Analytical benchmark solutions, PDE verifications, conservation laws, and diagnostic functionals
under standard Lean axioms:
1. Discrete $L^p$ / $L^\infty$ grid errors and regularization scaling `regEpsOfH`.
2. 1D heat equation (`heatSolution`), bridged to `InformationTheory.isotropicGaussianPDF` and
   `InformationTheory.IsHeatEquationSolution`, with PDE verification and unit mass.
3. 1D porous medium Barenblatt solution (`barenblattSolution1D`, `barenblattMassConst`), bridged
   to `InformationTheory.barenblattSolution`, with interior PDE verification, Beta/Gamma total
   mass, and aggregation-diffusion equivalence.
4. 1D linear and nonlocal Fokker-Planck solution (`linearFPSolution`), PDE verification, moments,
   and equivalence of quadratic `W(y) = y^2 / 2` and `V(x) = x^2 / 2`.
5. 2D Maxwell Landau BKW solution (`bkwSolution`), mass/momentum/kinetic energy, and full PDE.
6. 2D Coulomb kernel, bimodal initial data, discrete Fisher information, and dissipation rate.

## Main declarations

* `discreteLpErrorPow`, `discreteLinfError`, `regEpsOfH`
* `heatSolution`, `heatSolution_solves_PDE`, `integral_heatSolution_eq_one`
* `barenblattSolution1D`, `barenblattMassConst`, `barenblattSolution1D_solves_PME`,
  `integral_barenblattSolution1D`, `porousMedium_eq_aggDiff`
* `linearFPSolution`, `linearFPSolution_solves_PDE`, `linearFPSolution_integral_eq_one`,
  `linearFPSolution_firstMoment_eq_zero`, `nonlocalFP_equiv_linearFPSolution`
* `maxwellKernelMatrix`, `bkwSolution`, `bkwSolution_integral_eq_one`,
  `bkwSolution_momentum_eq_zero`, `bkwSolution_kineticEnergy_eq_one`, `bkwSolution_solves_landau`
* `coulombKernelMatrix`, `coulombInitialData`, `discreteFisherInfo`, `discreteDissipationRate`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.00533`), Section 4
(`\label{sec:Examples}`, lines 535–940): `\eqref{eq:blob solution}`–`\eqref{eq:AVF DG}`,
`\label{example:heat eq}` (`\eqref{eq:heat equation solution}`),
`\label{example:porous medium eq}` (`\eqref{eq:Porous Medium eq solution}`),
`\label{example: linear fokker-planck eq}` (`\eqref{eq:1D Linear Fokker Planck solution}`), and
`\label{example: Landau eq Coulomb}`.

## Formalization Notes

None (Section 4.6 uses Coulomb exponent `γ = -3` in 2D whereas Section 1 writes `-d ≤ γ ≤ 1`;
all kernel and discrete diagnostic theorems hold for every `γ : ℝ`, as noted in
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2407_00533

open MeasureTheory Filter Topology Set Matrix Real Laplacian InformationTheory ProbabilityTheory
open scoped InnerProductSpace Nat Real Convolution

local notation "ℝ^(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Discrete Grid Error Norms and Empirical Regularization Parameter -/

/-- Discrete `L^p` error raised to the `p`-th power on cell centers `pts`:
`∑ i, h ^ d * |f (pts i) - g (pts i)| ^ p`. -/
noncomputable def discreteLpErrorPow {ι : Type*} [Fintype ι] {d : ℕ} (h p : ℝ)
    (pts : ι → ℝ^(d)) (f g : ℝ^(d) → ℝ) : ℝ :=
  ∑ i : ι, h ^ d * |f (pts i) - g (pts i)| ^ p

/-- Discrete `L^∞` error on a nonempty finite set of cell centers:
`max_i |f (pts i) - g (pts i)|`. -/
noncomputable def discreteLinfError {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (pts : ι → ℝ^(d)) (f g : ℝ^(d) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ |f (pts i) - g (pts i)|

/-- Empirical mollifier regularization parameter `ε(h) = 0.64 * h ^ 1.98`. -/
noncomputable def regEpsOfH (h : ℝ) : ℝ := (0.64 : ℝ) * h ^ (1.98 : ℝ)

/-- Nonnegativity of `discreteLpErrorPow` for nonnegative mesh size `h ≥ 0`. -/
theorem discreteLpErrorPow_nonneg {ι : Type*} [Fintype ι] {d : ℕ} {h : ℝ} (hh : 0 ≤ h) (p : ℝ)
    (pts : ι → ℝ^(d)) (f g : ℝ^(d) → ℝ) : 0 ≤ discreteLpErrorPow h p pts f g :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hh d) (rpow_nonneg (abs_nonneg _) p)

/-- Pointwise domination of grid errors by `discreteLinfError`. -/
theorem abs_sub_le_discreteLinfError {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (pts : ι → ℝ^(d)) (f g : ℝ^(d) → ℝ) (i : ι) :
    |f (pts i) - g (pts i)| ≤ discreteLinfError pts f g :=
  Finset.le_sup' (fun j : ι ↦ |f (pts j) - g (pts j)|) (Finset.mem_univ i)

/-- Nonnegativity of `discreteLinfError`. -/
theorem discreteLinfError_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (pts : ι → ℝ^(d)) (f g : ℝ^(d) → ℝ) : 0 ≤ discreteLinfError pts f g :=
  let ⟨i⟩ := ‹Nonempty ι›; (abs_nonneg _).trans (abs_sub_le_discreteLinfError pts f g i)

/-- Comparison between discrete `L^p` and `L^∞` grid errors for `h ≥ 0` and `p ≥ 0`. -/
theorem discreteLpErrorPow_le_card_mul_discreteLinfError {ι : Type*} [Fintype ι] [Nonempty ι]
    {d : ℕ} {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (pts : ι → ℝ^(d)) (f g : ℝ^(d) → ℝ) :
    discreteLpErrorPow h p pts f g ≤
      (Fintype.card ι : ℝ) * (h ^ d * discreteLinfError pts f g ^ p) :=
  (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (rpow_le_rpow (abs_nonneg _) (abs_sub_le_discreteLinfError pts f g i) hp)
    (pow_nonneg hh d)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])

/-- Strict positivity of `regEpsOfH h` for `h > 0`. -/
theorem regEpsOfH_pos {h : ℝ} (hh : 0 < h) : 0 < regEpsOfH h :=
  mul_pos (by norm_num) (rpow_pos_of_pos hh _)

/-! ### 2. One-Dimensional Heat Equation -/

/-- Fundamental solution `Φ(t, x) = (4 π t)^(-1/2) exp(-x^2 / (4 t))` of the 1D heat equation. -/
noncomputable def heatSolution (t x : ℝ) : ℝ :=
  (4 * π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * t))

/-- Strict positivity of `heatSolution t x` for `t > 0`. -/
theorem heatSolution_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < heatSolution t x :=
  mul_pos (rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- Identification of `heatSolution t` on `ℝ` with `isotropicGaussianPDF (2 * t)`. -/
theorem heatSolution_eq_isotropicGaussianPDF_real {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatSolution t x = isotropicGaussianPDF (2 * t) x := by
  rw [heatSolution, isotropicGaussianPDF_apply (by positivity : 0 < 2 * t)]
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]; congr 2 <;> ring

/-- Identification of `heatSolution t (x 0)` on `ℝ^(1)` with `isotropicGaussianPDF (2 * t) x`. -/
theorem heatSolution_eq_isotropicGaussianPDF_fin1 {t : ℝ} (ht : 0 < t) (x : ℝ^(1)) :
    heatSolution t (x 0) = isotropicGaussianPDF (2 * t) x := by
  rw [heatSolution, isotropicGaussianPDF_apply (by positivity : 0 < 2 * t),
    finrank_euclideanSpace_fin,
    show ‖x‖ ^ 2 = (x 0) ^ 2 by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]]
  simp only [Nat.cast_one]; congr 2 <;> ring

/-- `heatSolution` satisfies the coordinate-free heat equation predicate on `ℝ`. -/
theorem heatSolution_isHeatEquationSolution : IsHeatEquationSolution heatSolution := fun t ht x ↦ by
  rw [show heatSolution t = _ from funext (heatSolution_eq_isotropicGaussianPDF_real ht)]
  exact (isHeatEquationSolution_isotropicGaussianPDF_two_mul (E := ℝ) t ht x).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      heatSolution_eq_isotropicGaussianPDF_real hs x)

/-- `heatSolution` lifted to `ℝ^(1)` satisfies `IsHeatEquationSolution`. -/
theorem heatSolution_fin1_isHeatEquationSolution :
    IsHeatEquationSolution (fun t (x : ℝ^(1)) ↦ heatSolution t (x 0)) := fun t ht x ↦ by
  dsimp only
  rw [show (fun y : ℝ^(1) ↦ heatSolution t (y 0)) = _ from
    funext (heatSolution_eq_isotropicGaussianPDF_fin1 ht)]
  exact (isHeatEquationSolution_isotropicGaussianPDF_two_mul (E := ℝ^(1)) t ht x)
    |>.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      heatSolution_eq_isotropicGaussianPDF_fin1 hs x)

/-- Classical 1D heat PDE verification `∂_t Φ = ∂_{xx} Φ` for `t > 0`. -/
theorem heatSolution_solves_PDE {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ heatSolution s x) (deriv (deriv (heatSolution t)) x) t := by
  simpa [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
    iteratedDeriv_zero] using heatSolution_isHeatEquationSolution t ht x

/-- Unit total mass `∫ x, heatSolution t x = 1` for `t > 0`. -/
theorem integral_heatSolution_eq_one {t : ℝ} (ht : 0 < t) : ∫ x : ℝ, heatSolution t x = 1 := by
  rw [show heatSolution t = _ from funext (heatSolution_eq_isotropicGaussianPDF_real ht)]
  exact integral_isotropicGaussianPDF (by positivity : 0 < 2 * t)

/-! ### 3. One-Dimensional Porous Medium Equation and Barenblatt Solution -/

/-- Barenblatt time-scaling exponent `α(m) = 1 / (m + 1)`. -/
noncomputable def barenblattAlpha (m : ℝ) : ℝ := 1 / (m + 1)

/-- Barenblatt mass-scaling exponent `γ(m) = 1 / (m - 1) + 1 / 2`. -/
noncomputable def barenblattGamma (m : ℝ) : ℝ := 1 / (m - 1) + 1 / 2

/-- Barenblatt profile curvature coefficient `κ(m) = α(m) (m - 1) / (2 m)`. -/
noncomputable def barenblattKappa (m : ℝ) : ℝ := barenblattAlpha m * (m - 1) / (2 * m)

/-- 1D stationary Barenblatt profile `ψ(ξ) = max (K - κ ξ^2) 0 ^ (1 / (m - 1))`. -/
noncomputable def barenblattProfile1D (m K ξ : ℝ) : ℝ :=
  (max (K - barenblattKappa m * ξ ^ 2) 0) ^ (1 / (m - 1))

/-- 1D self-similar Barenblatt solution `Ψ(t, x) = t^(-α) ψ(|x| / t^α)`. -/
noncomputable def barenblattSolution1D (m K t x : ℝ) : ℝ :=
  (1 / t ^ barenblattAlpha m) * barenblattProfile1D m K (|x| / t ^ barenblattAlpha m)

/-- Exact Barenblatt total-mass prefactor
`a(m) = (2 π m / (α (m - 1)))^(1/2) * Γ(m / (m - 1)) / Γ(m / (m - 1) + 1 / 2)`. -/
noncomputable def barenblattMassConst (m : ℝ) : ℝ :=
  (2 * π * m / (barenblattAlpha m * (m - 1))) ^ (1 / 2 : ℝ) *
    (Real.Gamma (m / (m - 1)) / Real.Gamma (m / (m - 1) + 1 / 2))

/-- Bridge between `barenblattKappa m` and `barenblattLambda 1 m` for `m > 1`. -/
theorem barenblattKappa_eq_barenblattLambda {m : ℝ} (hm : 1 < m) :
    barenblattKappa m = barenblattLambda 1 m := by
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm).ne'
  have hmu : barenblattMu 1 m = m + 1 := by rw [barenblattMu_def]; simp; ring
  rw [barenblattKappa, barenblattAlpha, barenblattLambda_of_ne (by rw [hmu]; linarith) hm0, hmu]
  field_simp [hm0, show m + 1 ≠ 0 by linarith]

/-- Bridge between `barenblattSolution1D` and `barenblattSolution` on `ℝ^(1)` for
`m > 1` and `t > 0`. -/
theorem barenblattSolution1D_eq_barenblattSolution {m K t : ℝ} (hm : 1 < m) (ht : 0 < t)
    (x : ℝ^(1)) : barenblattSolution1D m K t (x 0) = barenblattSolution m K t x := by
  have hdim : Module.finrank ℝ ℝ^(1) = 1 := by simp
  have hmu : barenblattMu 1 m = m + 1 := by rw [barenblattMu_def]; simp; ring
  rw [barenblattSolution_apply ht (by rw [hdim, hmu]; linarith),
    barenblattProfile_of_ne_one hm.ne', hdim, hmu, ← barenblattKappa_eq_barenblattLambda hm]
  simp only [Nat.cast_one, barenblattSolution1D, barenblattProfile1D, barenblattAlpha]
  rw [show ‖t ^ (-(1 / (m + 1))) • x‖ ^ 2 = (|x 0| / t ^ (1 / (m + 1))) ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg (rpow_nonneg ht.le _), EuclideanSpace.norm_eq,
        Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _), mul_pow, div_pow,
        rpow_neg ht.le, inv_pow, ← div_eq_inv_mul], rpow_neg ht.le, one_div]

/-- Classical PDE verification `∂_t Ψ = ∂_{xx}(Ψ^m)` on the interior of the Barenblatt support
`|x| < t^α √(K / κ)` for `m > 1`, `K > 0`, and `t > 0`. -/
theorem barenblattSolution1D_solves_PME {m K t x : ℝ} (hm : 1 < m) (hK : 0 < K) (ht : 0 < t)
    (hx : |x| < t ^ barenblattAlpha m * Real.sqrt (K / barenblattKappa m)) :
    HasDerivAt (fun s ↦ barenblattSolution1D m K s x)
      (deriv (deriv (fun y ↦ barenblattSolution1D m K t y ^ m)) x) t := by
  set α := barenblattAlpha m with hα_def; set κ := barenblattKappa m with hκ_def
  have hm0 : 0 < m := zero_lt_one.trans hm; have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hα : 0 < α := div_pos one_pos (by linarith); have htα : 0 < t ^ α := rpow_pos_of_pos ht α
  have hκ : 0 < κ := div_pos (mul_pos hα hm1) (by positivity)
  have hαm : α * (m + 1) = 1 := by
    rw [hα_def, barenblattAlpha]; field_simp [show m + 1 ≠ 0 by linarith]
  have hκα : 2 * κ * m / (m - 1) = α := by
    rw [hκ_def, barenblattKappa, ← hα_def]; field_simp [hm0.ne', hm1.ne']
  let g (s y : ℝ) : ℝ := K - κ * (y / s ^ α) ^ 2
  have hg_pos : 0 < g t x := by
    have hsq := pow_lt_pow_left₀ ((div_lt_iff₀' htα).mpr hx) (div_nonneg (abs_nonneg x) htα.le)
      two_ne_zero
    rw [div_pow, sq_abs, ← div_pow, Real.sq_sqrt (div_nonneg hK.le hκ.le)] at hsq
    dsimp only [g]; linarith [(lt_div_iff₀' hκ).mp hsq]
  have hopen (s y : ℝ) (hs : 0 < s) (hgs : 0 < g s y) :
      barenblattSolution1D m K s y = s ^ (-α) * g s y ^ (1 / (m - 1)) := by
    dsimp only [barenblattSolution1D, barenblattProfile1D, g] at hgs ⊢
    rw [← hα_def, ← hκ_def, div_pow, sq_abs, ← div_pow, max_eq_left hgs.le, rpow_neg hs.le, one_div]
  have hgs : g t x ^ (1 / (m - 1)) = g t x ^ (1 / (m - 1) - 1) * g t x := by
    rw [← rpow_add_one hg_pos.ne', sub_add_cancel]
  have hts : t ^ (-α) = t ^ (-α - 1) * t := by rw [← rpow_add_one ht.ne', sub_add_cancel]
  have hd_gt : HasDerivAt (fun s ↦ g s x) (2 * α * κ * (x / t ^ α) ^ 2 / t) t := by
    have heq : (fun s ↦ g s x) =ᶠ[𝓝 t] fun s ↦ K - κ * (x * s ^ (-α)) ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; simp only [g, rpow_neg hs.le, div_eq_mul_inv]
    refine ((((((hasDerivAt_rpow_const (p := -α) (Or.inl ht.ne')).const_mul x).fun_pow 2).const_mul
      κ).const_sub K).congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [show t ^ (-α - 1) = (t ^ α)⁻¹ / t by rw [eq_div_iff ht.ne', ← hts, rpow_neg ht.le],
      rpow_neg ht.le]; field_simp [ht.ne', htα.ne']
  have hd_gx (y : ℝ) : HasDerivAt (fun z ↦ g t z) (-2 * κ * y / (t ^ α) ^ 2) y := by
    refine (((((hasDerivAt_id y).div_const (t ^ α)).fun_pow 2).const_mul κ).const_sub
      K).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [htα.ne']
  have hfirst_ev : deriv (fun y ↦ barenblattSolution1D m K t y ^ m) =ᶠ[𝓝 x]
      fun y ↦ (-α / t) * (y * (t ^ (-α) * g t y ^ (1 / (m - 1)))) := by
    filter_upwards [(hd_gx x).continuousAt.eventually (Ioi_mem_nhds hg_pos)] with y hgy
    have hloc : (fun z ↦ barenblattSolution1D m K t z ^ m) =ᶠ[𝓝 y]
        fun z ↦ t ^ (-(α * m)) * g t z ^ (m / (m - 1)) := by
      filter_upwards [(hd_gx y).continuousAt.eventually (Ioi_mem_nhds hgy)] with z hgz
      rw [hopen t z ht hgz, mul_rpow (rpow_nonneg ht.le _) (rpow_nonneg hgz.le _),
        ← rpow_mul ht.le, ← rpow_mul hgz.le, neg_mul, one_div_mul_eq_div]
    rw [((((hd_gx y).rpow_const (p := m / (m - 1)) (Or.inl hgy.ne')).const_mul
      (t ^ (-(α * m)))).congr_of_eventuallyEq hloc).deriv,
      show m / (m - 1) - 1 = 1 / (m - 1) by field_simp [hm1.ne']; ring,
      show t ^ (-(α * m)) * (-2 * κ * y / (t ^ α) ^ 2 * (m / (m - 1)) * g t y ^ (1 / (m - 1))) =
        -(2 * κ * m / (m - 1)) * (t ^ (-(α * m)) / (t ^ α) ^ 2) *
          (y * g t y ^ (1 / (m - 1))) by ring, hκα,
      show t ^ (-(α * m)) / (t ^ α) ^ 2 = t ^ (-α) / t by
        rw [← rpow_two (t ^ α), ← rpow_mul ht.le, div_eq_mul_inv, ← rpow_neg ht.le,
          ← rpow_add ht, div_eq_mul_inv, ← rpow_neg_one t, ← rpow_add ht]; congr 1; linarith [hαm]]
    ring
  have hd2 : HasDerivAt (fun y ↦ (-α / t) * (y * (t ^ (-α) * g t y ^ (1 / (m - 1)))))
      (t ^ (-α - 1) * g t x ^ (1 / (m - 1) - 1) *
        (-α * g t x + 2 * α * κ / (m - 1) * (x / t ^ α) ^ 2)) x := by
    refine (((hasDerivAt_id x).fun_mul (((hd_gx x).rpow_const (p := 1 / (m - 1))
      (Or.inl hg_pos.ne')).const_mul (t ^ (-α)))).const_mul (-α / t)).congr_deriv ?_
    simp only [id_eq]; rw [hgs, hts]; field_simp [ht.ne', htα.ne', hm1.ne']; ring
  rw [(hd2.congr_of_eventuallyEq hfirst_ev).deriv]
  refine ((((hasDerivAt_rpow_const (p := -α) (Or.inl ht.ne')).fun_mul
    (hd_gt.rpow_const (p := 1 / (m - 1)) (Or.inl hg_pos.ne'))).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds ht, hd_gt.continuousAt.eventually (Ioi_mem_nhds hg_pos)]
          with s hs hgs; exact hopen s x hs hgs))).congr_deriv ?_
  rw [hgs, hts]; field_simp [ht.ne', hm1.ne']

/-- Exact total mass of the 1D Barenblatt solution via Euler's Beta/Gamma integral:
`∫ x, Ψ(t, x) dx = a(m) K^γ` for `m > 1`, `K > 0`, and `t > 0`. -/
theorem integral_barenblattSolution1D {m K t : ℝ} (hm : 1 < m) (hK : 0 < K) (ht : 0 < t) :
    ∫ x : ℝ, barenblattSolution1D m K t x = barenblattMassConst m * K ^ barenblattGamma m := by
  set α := barenblattAlpha m with hα_def; set κ := barenblattKappa m with hκ_def
  have hm0 : 0 < m := zero_lt_one.trans hm; have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hα : 0 < α := div_pos one_pos (by linarith); have htα : 0 < t ^ α := rpow_pos_of_pos ht α
  have hκ : 0 < κ := div_pos (mul_pos hα hm1) (by positivity)
  set R : ℝ := Real.sqrt (K / κ); have hR : 0 < R := Real.sqrt_pos.mpr (div_pos hK hκ)
  have hscale : ∫ x : ℝ, barenblattSolution1D m K t x = ∫ ξ : ℝ, barenblattProfile1D m K ξ := by
    rw [show (fun x ↦ barenblattSolution1D m K t x) =
        fun x ↦ (t ^ α)⁻¹ * barenblattProfile1D m K ((t ^ α)⁻¹ * x) from funext fun x ↦ by
      simp only [barenblattSolution1D, barenblattProfile1D, ← hα_def, div_eq_inv_mul,
        mul_pow, sq_abs, mul_one],
      integral_const_mul, Measure.integral_comp_mul_left (barenblattProfile1D m K) (t ^ α)⁻¹,
      inv_inv, abs_of_pos htα, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ htα.ne', one_mul]
  have hprof : ∫ ξ : ℝ, barenblattProfile1D m K ξ =
      R * K ^ (1 / (m - 1)) * ∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ (m / (m - 1) - 1) := by
    have hsub := Measure.integral_comp_mul_left (barenblattProfile1D m K) R
    rw [abs_of_pos (inv_pos.mpr hR), smul_eq_mul] at hsub
    have hκR : κ * R ^ 2 = K := by
      dsimp only [R]; rw [Real.sq_sqrt (div_nonneg hK.le hκ.le)]; field_simp [hκ.ne']
    rw [show ∫ ξ, barenblattProfile1D m K ξ = R * ∫ u, barenblattProfile1D m K (R * u) by
        rw [hsub, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul],
      show (fun u ↦ barenblattProfile1D m K (R * u)) =
        fun u ↦ K ^ (1 / (m - 1)) * (max (1 - u ^ 2) 0) ^ (1 / (m - 1)) from funext fun u ↦ by
          rw [barenblattProfile1D, ← hκ_def, mul_pow, ← mul_assoc, hκR,
            show max (K - K * u ^ 2) 0 = K * max (1 - u ^ 2) 0 by
              rw [mul_max_of_nonneg _ _ hK.le, mul_zero]; congr 1; ring,
            mul_rpow hK.le (le_max_right _ _)], integral_const_mul, ← mul_assoc]
    congr 1; rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-1 : ℝ) 1)]
    · exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [max_eq_left (by nlinarith [hu.1, hu.2]),
          show m / (m - 1) - 1 = 1 / (m - 1) by field_simp [hm1.ne']; ring]
    · intro u hu
      have hu2 : 1 - u ^ 2 ≤ 0 := by
        rcases (show u ≤ -1 ∨ 1 ≤ u by by_contra h; push Not at h; exact hu ⟨h.1, h.2⟩) with
          h | h <;> nlinarith
      rw [max_eq_right hu2, zero_rpow (one_div_ne_zero hm1.ne')]
  rw [hscale, hprof, TauCeti.integral_Ioo_one_sub_sq_rpow (div_pos hm0 hm1),
    ProbabilityTheory.beta, Real.Gamma_one_half_eq, barenblattMassConst, barenblattGamma,
    rpow_add hK, ← hα_def,
    show R = K ^ (1 / 2 : ℝ) * (2 * m / (α * (m - 1))) ^ (1 / 2 : ℝ) by
      dsimp only [R]; rw [hκ_def, barenblattKappa, ← hα_def, Real.sqrt_eq_rpow, div_div_eq_mul_div,
        show K * (2 * m) / (α * (m - 1)) = K * (2 * m / (α * (m - 1))) by ring,
        mul_rpow hK.le (by positivity)],
    show (2 * π * m / (α * (m - 1))) ^ (1 / 2 : ℝ) =
        √π * (2 * m / (α * (m - 1))) ^ (1 / 2 : ℝ) by
      rw [Real.sqrt_eq_rpow, show 2 * π * m / (α * (m - 1)) = π * (2 * m / (α * (m - 1))) by ring,
        mul_rpow pi_pos.le (by positivity)], add_comm (1 / 2 : ℝ) (m / (m - 1))]
  ring

private lemma spatialDiv_gradient_eq_laplacian {d : ℕ} {g : ℝ^(d) → ℝ} {x : ℝ^(d)}
    (hg : ContDiff ℝ 2 g) : spatialDiv (gradient g) x = Δ g x := by
  have h2 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hgd := (hg.gradient_right h2).differentiable one_ne_zero x
  have hfd := (hg.iteratedFDeriv_right (m := 1) h2).differentiable one_ne_zero x
  rw [spatialDiv_eq_sum_fderiv hgd,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
      (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y : ℝ^(d) ↦ gradient g y i) =
      fun y ↦ iteratedFDeriv ℝ 1 g y ![EuclideanSpace.single i 1] from funext fun y ↦ by
        rw [iteratedFDeriv_one_apply]; simp only [Matrix.cons_val_zero]
        rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply,
          EuclideanSpace.inner_single_right]; simp,
    hfd.iteratedFDeriv_succ_apply_left']; simp [EuclideanSpace.basisFun_apply]

/-- Aggregation-diffusion equivalence for the porous medium equation: for `H(f) = f^m / (m - 1)`,
`V = 0`, `W = 0`, and smooth positive `f` on `ℝ^d`, `-div(f U_A[f]) = Δ(f^m)`. -/
theorem porousMedium_eq_aggDiff {d : ℕ} {m : ℝ} (hm : m ≠ 1) {f : ℝ^(d) → ℝ} {x : ℝ^(d)}
    (hf_pos : ∀ y, 0 < f y) (hf_diff : ContDiff ℝ 2 f) :
    -spatialDiv (fun y ↦ f y • aggDiffVelocity (fun u ↦ m / (m - 1) * u ^ (m - 1)) 0 0
      (fun _ ↦ f) 0 y) x = Δ (fun y ↦ (f y) ^ m) x := by
  have hflux : (fun y ↦ f y • aggDiffVelocity (fun u ↦ m / (m - 1) * u ^ (m - 1)) 0 0
      (fun _ ↦ f) 0 y) = fun y ↦ -gradient (fun z ↦ (f z) ^ m) y := funext fun y ↦ by
    have hvar : aggDiffVarDeriv (fun u ↦ m / (m - 1) * u ^ (m - 1)) 0 0 f =
        fun z ↦ (m / (m - 1)) * (f z) ^ (m - 1) := funext fun z ↦ by
      change (m / (m - 1)) * (f z) ^ (m - 1) + (0 : ℝ^(d) → ℝ) z +
        ((0 : ℝ^(d) → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) z = _
      simp [convolution_def]
    have hdf := (hf_diff.differentiable two_ne_zero y).hasGradientAt
    have hd : HasDerivAt (fun u : ℝ ↦ (m / (m - 1)) * u ^ (m - 1)) (m * (f y) ^ (m - 2)) (f y) := by
      refine ((hasDerivAt_rpow_const (Or.inl (hf_pos y).ne')).const_mul
        (m / (m - 1))).congr_deriv ?_
      rw [show m - 1 - 1 = m - 2 by ring]; field_simp [sub_ne_zero.mpr hm]
    have hg1 : gradient (fun z ↦ (m / (m - 1)) * (f z) ^ (m - 1)) y = _ :=
      (hd.comp_hasGradientAt hdf).gradient
    have hg2 : gradient (fun z ↦ (f z) ^ m) y = _ :=
      ((hasDerivAt_rpow_const (p := m) (Or.inl (hf_pos y).ne')).comp_hasGradientAt hdf).gradient
    change f y • (-gradient (aggDiffVarDeriv (fun u ↦ m / (m - 1) * u ^ (m - 1)) 0 0 f) y) = _
    rw [hvar, hg1, hg2, smul_neg, smul_smul, neg_inj]
    congr 1; rw [mul_left_comm, mul_comm (f y), ← rpow_add_one (hf_pos y).ne',
      show m - 2 + 1 = m - 1 by ring]
  rw [hflux, show spatialDiv (fun y ↦ -gradient (fun z ↦ (f z) ^ m) y) x =
      -spatialDiv (gradient (fun z ↦ (f z) ^ m)) x by simp [spatialDiv_def],
    neg_neg, spatialDiv_gradient_eq_laplacian (hf_diff.rpow_const_of_ne fun y ↦ (hf_pos y).ne')]

/-! ### 4. Linear and Nonlocal 1D Fokker-Planck Equations -/

/-- Analytical solution of the 1D linear Fokker-Planck equation `∂_t f = ∂_{xx} f + ∂_x (x f)`:
`Υ(t, x) = (2 π (1 - exp(-2 t)))^(-1/2) exp(-x^2 / (2 (1 - exp(-2 t))))`. -/
noncomputable def linearFPSolution (t x : ℝ) : ℝ :=
  (2 * π * (1 - Real.exp (-2 * t))) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-x ^ 2 / (2 * (1 - Real.exp (-2 * t))))

private lemma one_sub_exp_neg_two_mul_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-2 * t) := by
  linarith [Real.exp_lt_one_iff.mpr (show -2 * t < 0 by linarith)]

/-- Identification of `linearFPSolution t` with `isotropicGaussianPDF` of variance
`1 - exp(-2 t)`. -/
theorem linearFPSolution_eq_isotropicGaussianPDF {t : ℝ} (ht : 0 < t) (x : ℝ) :
    linearFPSolution t x = isotropicGaussianPDF (1 - Real.exp (-2 * t)) x := by
  rw [linearFPSolution, isotropicGaussianPDF_apply (one_sub_exp_neg_two_mul_pos ht)]
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]; congr 2; ring

/-- Classical PDE verification `∂_t Υ = ∂_{xx} Υ + ∂_x (x Υ)` for `t > 0`. -/
theorem linearFPSolution_solves_PDE {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ linearFPSolution s x)
      (deriv (deriv (linearFPSolution t)) x + deriv (fun y ↦ y * linearFPSolution t y) x) t := by
  set v : ℝ → ℝ := fun s ↦ 1 - Real.exp (-2 * s)
  have hv : 0 < v t := one_sub_exp_neg_two_mul_pos ht
  have hdv : HasDerivAt v (2 * (1 - v t)) t := by
    refine ((((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).const_sub 1).congr_deriv ?_
    simp only [id_eq]; dsimp only [v]; ring
  have hd_x (y : ℝ) : HasDerivAt (linearFPSolution t) (-(y / v t) * linearFPSolution t y) y := by
    refine ((((((hasDerivAt_pow 2 y).neg).div_const (2 * v t)).exp)).const_mul
      ((2 * π * v t) ^ (-(1 / 2 : ℝ)))).congr_deriv ?_
    simp only [Pi.neg_apply, linearFPSolution, v]; field_simp [hv.ne']; ring
  have hd_xx : HasDerivAt (deriv (linearFPSolution t))
      ((x ^ 2 / v t ^ 2 - 1 / v t) * linearFPSolution t x) x := by
    rw [show deriv (linearFPSolution t) = fun y ↦ -(y / v t) * linearFPSolution t y from
      funext fun y ↦ (hd_x y).deriv]
    refine ((((hasDerivAt_id x).div_const (v t)).neg).fun_mul (hd_x x)).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]; field_simp [hv.ne']; ring
  have hd_drift : HasDerivAt (fun y ↦ y * linearFPSolution t y)
      ((1 - x ^ 2 / v t) * linearFPSolution t x) x := by
    refine ((hasDerivAt_id x).fun_mul (hd_x x)).congr_deriv ?_
    simp only [id_eq]; field_simp [hv.ne']; ring
  rw [hd_xx.deriv, hd_drift.deriv]
  refine (((hdv.const_mul (2 * π)).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by positivity))).fun_mul
    (((hasDerivAt_const t (-x ^ 2)).div (hdv.const_mul 2) (by positivity)).exp)).congr_deriv ?_
  simp only [Pi.div_apply]; rw [rpow_sub_one (by positivity), linearFPSolution]
  change _ = _ * ((2 * π * v t) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (2 * v t))) +
    _ * ((2 * π * v t) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (2 * v t)))
  field_simp [hv.ne', pi_ne_zero]; ring

/-- Unit total mass `∫ x, linearFPSolution t x = 1` for `t > 0`. -/
theorem linearFPSolution_integral_eq_one {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, linearFPSolution t x = 1 := by
  rw [show linearFPSolution t = _ from funext (linearFPSolution_eq_isotropicGaussianPDF ht)]
  exact integral_isotropicGaussianPDF (one_sub_exp_neg_two_mul_pos ht)

/-- Vanishing first moment `∫ x, x * linearFPSolution t x = 0` for `t > 0`. -/
theorem linearFPSolution_firstMoment_eq_zero {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, x * linearFPSolution t x = 0 := by
  have h0 := densityFirstMoment_isotropicGaussianPDF (E := ℝ) (1 - Real.exp (-2 * t))
  rw [densityFirstMoment_def] at h0
  simpa [smul_eq_mul, mul_comm, linearFPSolution_eq_isotropicGaussianPDF ht] using h0

/-- For any unit-mass zero-mean density `f` with finite second moment, convolution with the
quadratic interaction kernel `W(y) = y^2 / 2` shifts `x^2 / 2` by a constant. -/
theorem nonlocalFP_conv_eq_quadratic {f : ℝ → ℝ} (hf : Integrable f)
    (hf1 : Integrable (fun y ↦ y * f y)) (hf2 : Integrable (fun y ↦ y ^ 2 * f y))
    (hmass : ∫ y, f y = 1) (hmom : ∫ y, y * f y = 0) (x : ℝ) :
    ∫ y, (x - y) ^ 2 / 2 * f y = x ^ 2 / 2 + (1 / 2 : ℝ) * ∫ y, y ^ 2 * f y := by
  have h12 : Integrable (fun y ↦ (x ^ 2 / 2) * f y + (-x) * (y * f y)) :=
    (hf.const_mul _).add (hf1.const_mul _)
  rw [show (fun y ↦ (x - y) ^ 2 / 2 * f y) =
      fun y ↦ ((x ^ 2 / 2) * f y + (-x) * (y * f y)) + (1 / 2 : ℝ) * (y ^ 2 * f y) from
      funext fun y ↦ by ring,
    integral_add h12 (hf2.const_mul _), integral_add (hf.const_mul _) (hf1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hmass, hmom]; ring

/-- Equivalence of nonlocal quadratic interaction `W(y) = y^2 / 2` and linear confining potential
`V(x) = x^2 / 2`: for any unit-mass zero-mean finite-second-moment density `f`,
`∂_x (W ⋆ f)(x) = x = ∂_x V(x)`. -/
theorem nonlocalFP_deriv_conv_eq_linearFP_deriv {f : ℝ → ℝ} (hf : Integrable f)
    (hf1 : Integrable (fun y ↦ y * f y)) (hf2 : Integrable (fun y ↦ y ^ 2 * f y))
    (hmass : ∫ y, f y = 1) (hmom : ∫ y, y * f y = 0) (x : ℝ) :
    deriv (fun z ↦ ∫ y, (z - y) ^ 2 / 2 * f y) x = x ∧
      deriv (fun z ↦ ∫ y, (z - y) ^ 2 / 2 * f y) x = deriv (fun z ↦ z ^ 2 / 2) x := by
  have hdV : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) x x := by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  rw [show (fun z ↦ ∫ y, (z - y) ^ 2 / 2 * f y) = fun z ↦ z ^ 2 / 2 + (1 / 2 : ℝ) * ∫ y, y ^ 2 * f y
    from funext (nonlocalFP_conv_eq_quadratic hf hf1 hf2 hmass hmom),
    (hdV.add_const _).deriv, hdV.deriv]; exact ⟨rfl, rfl⟩

/-- Specialization of the linear/nonlocal Fokker-Planck equivalence to `linearFPSolution t`
for `t > 0`. -/
theorem nonlocalFP_equiv_linearFPSolution {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun z ↦ ∫ y, (z - y) ^ 2 / 2 * linearFPSolution t y) x = x ∧
      deriv (fun z ↦ ∫ y, (z - y) ^ 2 / 2 * linearFPSolution t y) x =
        deriv (fun z ↦ z ^ 2 / 2) x := by
  have hfm := hasFiniteSecondMoment_isotropicGaussianPDF (E := ℝ) (one_sub_exp_neg_two_mul_pos ht)
  have heq : linearFPSolution t = _ := funext (linearFPSolution_eq_isotropicGaussianPDF ht)
  have hf : Integrable (linearFPSolution t) := heq ▸ hfm.1.integrable
  have hf2 : Integrable (fun y ↦ y ^ 2 * linearFPSolution t y) := by
    simpa [heq, Real.norm_eq_abs, sq_abs] using hfm.2
  have hf1 : Integrable (fun y ↦ y * linearFPSolution t y) := by
    refine (hf.add hf2).mono' (continuous_id.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    have hpos : 0 ≤ linearFPSolution t y := by rw [heq]; exact isotropicGaussianPDF_nonneg _ y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|y| - 1), sq_abs y, hpos]
  exact nonlocalFP_deriv_conv_eq_linearFP_deriv hf hf1 hf2
    (linearFPSolution_integral_eq_one ht) (linearFPSolution_firstMoment_eq_zero ht) x

/-! ### 5. Two-Dimensional Landau Equation with Maxwell Kernel and BKW Solution -/

/-- 2D Maxwell collision kernel matrix `a_{ij}(x) = (1/16) (‖x‖^2 δ_{ij} - x_i x_j)`. -/
noncomputable def maxwellKernelMatrix (x : ℝ^(2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  landauKernelMatrix (d := 2) (1 / 16) 0 x

/-- BKW relaxation parameter `R(t) = 1 - exp(-t / 8) / 2`. -/
noncomputable def bkwR (t : ℝ) : ℝ := 1 - Real.exp (-t / 8) / 2

/-- 2D BKW analytical solution of the Maxwell Landau equation:
`Φ(t, x) = (2 π R)^(-1) exp(-‖x‖^2 / (2 R)) ((2 R - 1) / R + (1 - R) / (2 R^2) ‖x‖^2)`. -/
noncomputable def bkwSolution (t : ℝ) (x : ℝ^(2)) : ℝ :=
  (2 * π * bkwR t)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * bkwR t)) *
    ((2 * bkwR t - 1) / bkwR t + (1 - bkwR t) / (2 * bkwR t ^ 2) * ‖x‖ ^ 2)

/-- Bounds `1 / 2 ≤ bkwR t < 1` for `t ≥ 0`. -/
theorem bkwR_bounds {t : ℝ} (ht : 0 ≤ t) : 1 / 2 ≤ bkwR t ∧ bkwR t < 1 := by
  have := Real.exp_le_one_iff.mpr (show -t / 8 ≤ 0 by linarith)
  simp only [bkwR]; constructor <;> linarith [Real.exp_pos (-t / 8)]

/-- Strict bounds `1 / 2 < bkwR t < 1` for `t > 0`. -/
theorem bkwR_bounds_pos {t : ℝ} (ht : 0 < t) : 1 / 2 < bkwR t ∧ bkwR t < 1 := by
  have := Real.exp_lt_one_iff.mpr (show -t / 8 < 0 by linarith)
  simp only [bkwR]; constructor <;> linarith [Real.exp_pos (-t / 8)]

/-- Nonnegativity of `bkwSolution t x` for `t ≥ 0`. -/
theorem bkwSolution_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ^(2)) : 0 ≤ bkwSolution t x := by
  obtain ⟨hR1, hR2⟩ := bkwR_bounds ht; have hR0 : 0 < bkwR t := by linarith
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg (div_nonneg (by linarith) hR0.le)
      (mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _)))

/-- Strict positivity of `bkwSolution t x` for `t > 0` and all `x : ℝ^(2)`. -/
theorem bkwSolution_pos {t : ℝ} (ht : 0 < t) (x : ℝ^(2)) : 0 < bkwSolution t x := by
  obtain ⟨hR1, hR2⟩ := bkwR_bounds_pos ht; have hR0 : 0 < bkwR t := by linarith
  exact mul_pos (mul_pos (by positivity) (Real.exp_pos _))
    (add_pos_of_pos_of_nonneg (div_pos (by linarith) hR0)
      (mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _)))

private lemma bkwSolution_eq_mul_gaussian {t : ℝ} (ht : 0 ≤ t) (x : ℝ^(2)) :
    bkwSolution t x =
      ((2 * bkwR t - 1) / bkwR t + (1 - bkwR t) / (2 * bkwR t ^ 2) * ‖x‖ ^ 2) *
        isotropicGaussianPDF (bkwR t) x := by
  have hR0 : 0 < bkwR t := by linarith [(bkwR_bounds ht).1]
  rw [bkwSolution, isotropicGaussianPDF_apply hR0, finrank_euclideanSpace_fin,
    show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, rpow_neg_one]; ring

private lemma norm_sq_fin2 (x : ℝ^(2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma integrable_fin2 {F : ℝ^(2) → ℝ^(2)}
    (h0 : Integrable (fun x ↦ F x 0)) (h1 : Integrable (fun x ↦ F x 1)) : Integrable F := by
  rw [show F = fun x ↦ F x 0 • EuclideanSpace.single 0 1 + F x 1 • EuclideanSpace.single 1 1 from
    funext fun x ↦ by ext i; fin_cases i <;> simp [EuclideanSpace.single]]
  exact (h0.smul_const _).add (h1.smul_const _)

private noncomputable def gaussMom (R : ℝ) (k : ℕ) : ℝ :=
  ∫ s : ℝ, s ^ k * gaussianPDFReal 0 R.toNNReal s

private lemma integrable_pow_mul_gaussianPDFReal {R : ℝ} (hR : 0 < R) (k : ℕ) :
    Integrable (fun s : ℝ ↦ s ^ k * gaussianPDFReal 0 R.toNNReal s) volume := by
  cases k with
  | zero => simpa using integrable_gaussianPDFReal 0 R.toNNReal
  | succ n =>
    have h2 : Integrable (fun s : ℝ ↦ |s| ^ (n + 1))
        (volume.withDensity (gaussianPDF 0 R.toNNReal)) := by
      rw [← gaussianReal_of_var_ne_zero 0 (Real.toNNReal_pos.mpr hR).ne']
      simpa only [Real.norm_eq_abs, ENNReal.toReal_natCast, rpow_natCast, id_eq] using
        (memLp_id_gaussianReal' (μ := 0) (v := R.toNNReal) (n.succ : ENNReal)
          (ENNReal.natCast_ne_top _)).integrable_norm_rpow (by positivity) (by simp)
    refine ((integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 R.toNNReal)
      (ae_of_all _ fun s ↦ by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top)).mp h2).mono'
      ((continuous_pow (n + 1)).aestronglyMeasurable.mul
        (integrable_gaussianPDFReal 0 R.toNNReal).aestronglyMeasurable) (ae_of_all _ fun s ↦ by
        rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
          mul_comm])

private lemma monomial_mul_gaussian2D {R : ℝ} (hR : 0 < R) (k l : ℕ) :
    Integrable (fun x : ℝ^(2) ↦ x 0 ^ k * x 1 ^ l * isotropicGaussianPDF R x) volume ∧
      ∫ x : ℝ^(2), x 0 ^ k * x 1 ^ l * isotropicGaussianPDF R x = gaussMom R k * gaussMom R l := by
  let e : ℝ × ℝ ≃ᵐ ℝ^(2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hcomp : (fun p : ℝ × ℝ ↦ (e p) 0 ^ k * (e p) 1 ^ l * isotropicGaussianPDF R (e p)) =
      fun p : ℝ × ℝ ↦ (p.1 ^ k * gaussianPDFReal 0 R.toNNReal p.1) *
        (p.2 ^ l * gaussianPDFReal 0 R.toNNReal p.2) := funext fun p ↦ by
    rw [isotropicGaussianPDF_apply hR, finrank_euclideanSpace_fin, gaussianPDFReal_def,
      show ‖e p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 by rw [norm_sq_fin2]; simp [e],
      Real.coe_toNNReal R hR.le, show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, rpow_neg_one,
      show (e p) 0 = p.1 by simp [e], show (e p) 1 = p.2 by simp [e]]; simp only [sub_zero]
    rw [show (p.1 ^ k * ((√(2 * π * R))⁻¹ * Real.exp (-p.1 ^ 2 / (2 * R)))) *
          (p.2 ^ l * ((√(2 * π * R))⁻¹ * Real.exp (-p.2 ^ 2 / (2 * R)))) =
        p.1 ^ k * p.2 ^ l * (((√(2 * π * R))⁻¹ * (√(2 * π * R))⁻¹) *
          (Real.exp (-p.1 ^ 2 / (2 * R)) * Real.exp (-p.2 ^ 2 / (2 * R)))) by ring,
      ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.exp_add]; congr 3; ring
  refine ⟨(hmp.integrable_comp_emb e.measurableEmbedding).mp (by
      simpa [Function.comp_def, hcomp] using (show Integrable _ volume by
        rw [Measure.volume_eq_prod]
        exact (integrable_pow_mul_gaussianPDFReal hR k).mul_prod
          (integrable_pow_mul_gaussianPDFReal hR l))), ?_⟩
  rw [← hmp.integral_comp e.measurableEmbedding, hcomp, Measure.volume_eq_prod]
  exact integral_prod_mul (fun s ↦ s ^ k * gaussianPDFReal 0 R.toNNReal s)
    (fun s ↦ s ^ l * gaussianPDFReal 0 R.toNNReal s)

private lemma radialQuadGauss_moments {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    let q : ℝ^(2) → ℝ := fun y ↦ (a + b * ‖y‖ ^ 2) * isotropicGaussianPDF R y
    Integrable q ∧ (∫ y, q y = a + 2 * b * R) ∧
      (∀ i : Fin 2, Integrable (fun y ↦ y i * q y) ∧ ∫ y, y i * q y = 0) ∧
      (∀ i j : Fin 2, Integrable (fun y ↦ y i * y j * q y) ∧
        ∫ y, y i * y j * q y = if i = j then a * R + 4 * b * R ^ 2 else 0) := by
  intro q; set G : ℝ^(2) → ℝ := isotropicGaussianPDF R
  have hI (m n : ℕ) := monomial_mul_gaussian2D hR m n
  have hM (k l : ℕ) : Integrable (fun y : ℝ^(2) ↦ y 0 ^ k * y 1 ^ l * q y) ∧
      ∫ y : ℝ^(2), y 0 ^ k * y 1 ^ l * q y = a * (gaussMom R k * gaussMom R l) +
        b * (gaussMom R (k + 2) * gaussMom R l + gaussMom R k * gaussMom R (l + 2)) := by
    have htail : Integrable (fun y : ℝ^(2) ↦
        b * (y 0 ^ (k + 2) * y 1 ^ l * G y) + b * (y 0 ^ k * y 1 ^ (l + 2) * G y)) :=
      ((hI (k + 2) l).1.const_mul b).add ((hI k (l + 2)).1.const_mul b)
    rw [show (fun y : ℝ^(2) ↦ y 0 ^ k * y 1 ^ l * q y) = fun y ↦ a * (y 0 ^ k * y 1 ^ l * G y) +
        (b * (y 0 ^ (k + 2) * y 1 ^ l * G y) + b * (y 0 ^ k * y 1 ^ (l + 2) * G y)) from
        funext fun y ↦ by dsimp only [q, G]; rw [norm_sq_fin2, pow_add, pow_add]; ring]
    refine ⟨((hI k l).1.const_mul a).add htail, ?_⟩
    rw [integral_add ((hI k l).1.const_mul a) htail,
      integral_add ((hI (k + 2) l).1.const_mul b) ((hI k (l + 2)).1.const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul,
      (hI k l).2, (hI (k + 2) l).2, (hI k (l + 2)).2]; ring
  have hR_ne := (Real.toNNReal_pos.mpr hR).ne'
  have heven (n : ℕ) : gaussMom R (2 * n) = R ^ n * (2 * n - 1 : ℕ)‼ := by
    have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 R.toNNReal n
    rw [integral_gaussianReal_eq_integral_smul hR_ne] at h
    simpa [gaussMom, sub_zero, smul_eq_mul, mul_comm, Real.coe_toNNReal R hR.le] using h
  have hodd (n : ℕ) : gaussMom R (2 * n + 1) = 0 := by
    have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 R.toNNReal n
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
      sub_zero] at h
    rw [integral_gaussianReal_eq_integral_smul hR_ne] at h
    simpa [gaussMom, smul_eq_mul, mul_comm] using h
  have hm0 : gaussMom R 0 = 1 := by simpa [Nat.doubleFactorial] using heven 0
  have hm1 : gaussMom R 1 = 0 := hodd 0; have hm3 : gaussMom R 3 = 0 := hodd 1
  have hm2 : gaussMom R 2 = R := by simpa [Nat.doubleFactorial] using heven 1
  have hm4 : gaussMom R 4 = 3 * R ^ 2 := by
    simpa [show (2 * 2 - 1 : ℕ)‼ = 3 by decide, mul_comm] using heven 2
  have hrew (k l : ℕ) (f : ℝ^(2) → ℝ) (hf : ∀ y, f y = y 0 ^ k * y 1 ^ l * q y) :=
    (show f = _ from funext hf).symm ▸ hM k l
  refine ⟨by simpa using (hM 0 0).1, by
    rw [show (∫ y, q y) = ∫ y, y 0 ^ 0 * y 1 ^ 0 * q y by simp, (hM 0 0).2, hm0, hm2]; ring,
    fun i ↦ by fin_cases i <;> dsimp only <;> [simpa [hm0, hm1, hm2, hm3] using hM 1 0;
      simpa [hm0, hm1, hm2, hm3] using hM 0 1], fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h := hrew 2 0 (fun y ↦ y 0 * y 0 * q y) fun y ↦ by ring
    exact ⟨h.1, by rw [h.2, hm0, hm2, hm4]; simp; ring⟩
  · simpa [hm1, hm3] using hM 1 1
  · have h := hrew 1 1 (fun y ↦ y 1 * y 0 * q y) fun y ↦ by ring
    exact ⟨h.1, by rw [h.2, hm1, hm3]; simp⟩
  · have h := hrew 0 2 (fun y ↦ y 1 * y 1 * q y) fun y ↦ by ring
    exact ⟨h.1, by rw [h.2, hm0, hm2, hm4]; simp; ring⟩

/-- Unit total mass of the 2D BKW solution: `∫ x, Φ(t, x) dx = 1` for `t ≥ 0`. -/
theorem bkwSolution_integral_eq_one {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ^(2), bkwSolution t x = 1 := by
  have hR0 : 0 < bkwR t := by linarith [(bkwR_bounds ht).1]
  rw [show bkwSolution t = _ from funext (bkwSolution_eq_mul_gaussian ht),
    (radialQuadGauss_moments hR0 _ _).2.1]
  field_simp [hR0.ne']; ring

/-- Vanishing total momentum of the 2D BKW solution: `∫ x, Φ(t, x) • x dx = 0` for `t ≥ 0`. -/
theorem bkwSolution_momentum_eq_zero {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ^(2), bkwSolution t x • x = 0 := by
  have hR0 : 0 < bkwR t := by linarith [(bkwR_bounds ht).1]
  have hm := (radialQuadGauss_moments hR0 ((2 * bkwR t - 1) / bkwR t)
    ((1 - bkwR t) / (2 * bkwR t ^ 2))).2.2.1
  have hint : Integrable (fun x : ℝ^(2) ↦ bkwSolution t x • x) volume :=
    integrable_fin2 (by simpa [bkwSolution_eq_mul_gaussian ht, mul_comm] using (hm 0).1)
      (by simpa [bkwSolution_eq_mul_gaussian ht, mul_comm] using (hm 1).1)
  ext i
  have hproj := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i : ℝ^(2) →L[ℝ] ℝ) hint
  simp only [PiLp.proj_apply, PiLp.zero_apply] at hproj ⊢
  rw [← hproj]; simpa [bkwSolution_eq_mul_gaussian ht, mul_comm] using (hm i).2

/-- Conserved kinetic energy of the 2D BKW solution: `(1 / 2) ∫ x, Φ(t, x) ‖x‖^2 dx = 1` for
`t ≥ 0`. -/
theorem bkwSolution_kineticEnergy_eq_one {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ∫ x : ℝ^(2), bkwSolution t x * ‖x‖ ^ 2 = 1 := by
  have hR0 : 0 < bkwR t := by linarith [(bkwR_bounds ht).1]
  have hm := (radialQuadGauss_moments hR0 ((2 * bkwR t - 1) / bkwR t)
    ((1 - bkwR t) / (2 * bkwR t ^ 2))).2.2.2
  let q (x : ℝ^(2)) : ℝ := ((2 * bkwR t - 1) / bkwR t +
    (1 - bkwR t) / (2 * bkwR t ^ 2) * ‖x‖ ^ 2) * isotropicGaussianPDF (bkwR t) x
  rw [show (fun x : ℝ^(2) ↦ bkwSolution t x * ‖x‖ ^ 2) = fun x ↦ x 0 * x 0 * q x + x 1 * x 1 * q x
      from funext fun x ↦ by
        rw [bkwSolution_eq_mul_gaussian ht]; change q x * ‖x‖ ^ 2 = _; rw [norm_sq_fin2]; ring,
    integral_add (hm 0 0).1 (hm 1 1).1, (hm 0 0).2, (hm 1 1).2]
  simp only [↓reduceIte]; field_simp [hR0.ne']; ring

private lemma hasFDerivAt_radialQuadGauss {R : ℝ} (hR : 0 < R) (a b : ℝ) (x : ℝ^(2)) :
    HasFDerivAt (fun y : ℝ^(2) ↦ (a + b * ‖y‖ ^ 2) * isotropicGaussianPDF R y)
      ((((2 * b - a / R) - (b / R) * ‖x‖ ^ 2) * isotropicGaussianPDF R x) • innerSL ℝ x) x := by
  have hdiff := (contDiff_isotropicGaussianPDF (E := ℝ^(2)) R (k := 1)).differentiable
    one_ne_zero x
  have hG : HasFDerivAt (isotropicGaussianPDF R)
      ((-(1 / R) * isotropicGaussianPDF R x) • innerSL ℝ x) x := by
    have hf := fderiv_eq_mul_fderiv_log (isotropicGaussianPDF_pos (E := ℝ^(2)) hR x) hdiff
    rw [fderiv_log_isotropicGaussianPDF hR x, smul_smul] at hf
    exact hdiff.hasFDerivAt.congr_fderiv (by rw [hf]; congr 1; ring)
  have hpoly : HasFDerivAt (fun y : ℝ^(2) ↦ a + b * ‖y‖ ^ 2) ((2 * b) • innerSL ℝ x) x :=
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul b).const_add a).congr_fderiv <| by
      ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  refine (hpoly.mul hG).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hR.ne']; ring

private lemma hasGradientAt_bkwSolution {t : ℝ} (ht : 0 < t) (x : ℝ^(2)) :
    HasGradientAt (bkwSolution t)
      ((((2 - 3 * bkwR t) / bkwR t ^ 2 + -(1 - bkwR t) / (2 * bkwR t ^ 3) * ‖x‖ ^ 2) *
        isotropicGaussianPDF (bkwR t) x) • x) x := by
  have hR0 : 0 < bkwR t := by linarith [(bkwR_bounds_pos ht).1]
  rw [show bkwSolution t = _ from funext (bkwSolution_eq_mul_gaussian ht.le),
    hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_radialQuadGauss hR0 _ _ x).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, map_smul,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]; field_simp [hR0.ne']; ring

private lemma maxwellKernel_mul_self_coord (x y : ℝ^(2)) (i : Fin 2) :
    (maxwellKernelMatrix (x - y)).toEuclideanLin x i =
      (maxwellKernelMatrix (x - y)).toEuclideanLin y i ∧
    (maxwellKernelMatrix (x - y)).toEuclideanLin x i =
      (1 / 16 : ℝ) * (x i * (y (i + 1) * y (i + 1)) - x (i + 1) * (y i * y (i + 1)) +
        x (i + 1) ^ 2 * y i - x i * x (i + 1) * y (i + 1)) := by
  refine ⟨congrFun (congrArg WithLp.ofLp (sub_eq_zero.mp (by
      rw [← map_sub]; exact landauKernelMatrix_toEuclideanLin_self (1 / 16) 0 (x - y)))) i, ?_⟩
  rw [maxwellKernelMatrix, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct,
    Fin.sum_univ_two]
  simp only [landauKernelMatrix_apply, rpow_zero, mul_one, norm_sq_fin2, PiLp.sub_apply]
  fin_cases i <;> simp <;> ring

private lemma integral_maxwell_radialQuad {R : ℝ} (hR : 0 < R) (a b : ℝ) (x : ℝ^(2)) :
    let q : ℝ^(2) → ℝ := fun y ↦ (a + b * ‖y‖ ^ 2) * isotropicGaussianPDF R y
    Integrable (fun y : ℝ^(2) ↦ q y • (maxwellKernelMatrix (x - y)).toEuclideanLin x) ∧
      ∫ y : ℝ^(2), q y • (maxwellKernelMatrix (x - y)).toEuclideanLin x =
        ((1 / 16 : ℝ) * (a * R + 4 * b * R ^ 2)) • x := by
  intro q; have hm := radialQuadGauss_moments hR a b
  have hcomp (i : Fin 2) :
      Integrable (fun y : ℝ^(2) ↦ q y * (maxwellKernelMatrix (x - y)).toEuclideanLin x i) ∧
      ∫ y : ℝ^(2), q y * (maxwellKernelMatrix (x - y)).toEuclideanLin x i =
        ((1 / 16 : ℝ) * (a * R + 4 * b * R ^ 2)) * x i := by
    let j : Fin 2 := i + 1; have hij : i ≠ j := by fin_cases i <;> decide
    have h12 : Integrable (fun y : ℝ^(2) ↦ ((1 / 16 : ℝ) * x i) * (y j * y j * q y) +
        (-(1 / 16 : ℝ) * x j) * (y i * y j * q y)) :=
      ((hm.2.2.2 j j).1.const_mul _).add ((hm.2.2.2 i j).1.const_mul _)
    have h34 : Integrable (fun y : ℝ^(2) ↦ ((1 / 16 : ℝ) * x j ^ 2) * (y i * q y) +
        (-(1 / 16 : ℝ) * x i * x j) * (y j * q y)) :=
      ((hm.2.2.1 i).1.const_mul _).add ((hm.2.2.1 j).1.const_mul _)
    rw [show (fun y : ℝ^(2) ↦ q y * (maxwellKernelMatrix (x - y)).toEuclideanLin x i) = fun y ↦
        (((1 / 16 : ℝ) * x i) * (y j * y j * q y) + (-(1 / 16 : ℝ) * x j) * (y i * y j * q y)) +
        (((1 / 16 : ℝ) * x j ^ 2) * (y i * q y) + (-(1 / 16 : ℝ) * x i * x j) * (y j * q y)) from
        funext fun y ↦ by rw [(maxwellKernel_mul_self_coord x y i).2]; ring]
    refine ⟨h12.add h34, ?_⟩
    rw [integral_add h12 h34,
      integral_add ((hm.2.2.2 j j).1.const_mul _) ((hm.2.2.2 i j).1.const_mul _),
      integral_add ((hm.2.2.1 i).1.const_mul _) ((hm.2.2.1 j).1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      (hm.2.2.2 j j).2, (hm.2.2.2 i j).2, (hm.2.2.1 i).2, (hm.2.2.1 j).2]
    simp only [↓reduceIte, hij]; ring
  have hint : Integrable (fun y : ℝ^(2) ↦ q y • (maxwellKernelMatrix (x - y)).toEuclideanLin x) :=
    integrable_fin2 (by simpa [PiLp.smul_apply] using (hcomp 0).1)
      (by simpa [PiLp.smul_apply] using (hcomp 1).1)
  refine ⟨hint, ?_⟩; ext i
  have hproj := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i : ℝ^(2) →L[ℝ] ℝ) hint
  simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] at hproj ⊢; rw [← hproj, (hcomp i).2]

private lemma bkwSolution_flux_eq {t : ℝ} (ht : 0 < t) (x : ℝ^(2)) :
    bkwSolution t x • landauVelocity (1 / 16) 0 bkwSolution t x =
      (-((1 / 16 : ℝ) * ((1 - bkwR t) ^ 2 / bkwR t ^ 2) * (2 - ‖x‖ ^ 2 / (2 * bkwR t)) *
        isotropicGaussianPDF (bkwR t) x)) • x := by
  set R := bkwR t with hR_def; have hR0 : 0 < R := by linarith [(bkwR_bounds_pos ht).1]
  set A₀ := (2 * R - 1) / R; set B₀ := (1 - R) / (2 * R ^ 2)
  set c₁ := (2 - 3 * R) / R ^ 2; set c₂ := -(1 - R) / (2 * R ^ 3)
  let radGrad (z : ℝ^(2)) : ℝ := (c₁ + c₂ * ‖z‖ ^ 2) * isotropicGaussianPDF R z
  let M (y : ℝ^(2)) : ℝ^(2) := (maxwellKernelMatrix (x - y)).toEuclideanLin x
  have hlog (z : ℝ^(2)) : gradient (landauVarDeriv (bkwSolution t)) z =
      ((bkwSolution t z)⁻¹ * radGrad z) • z := by
    rw [gradient_landauVarDeriv]
    simpa only [Function.comp_def, smul_smul] using ((hasDerivAt_log
      (bkwSolution_pos ht z).ne').comp_hasGradientAt (hasGradientAt_bkwSolution ht z)).gradient
  have hpt (y : ℝ^(2)) :
      bkwSolution t x • (bkwSolution t y • (landauKernelMatrix (1 / 16) 0 (x - y)).toEuclideanLin
        (gradient (landauVarDeriv (bkwSolution t)) x -
          gradient (landauVarDeriv (bkwSolution t)) y)) =
      radGrad x • (bkwSolution t y • M y) - bkwSolution t x • (radGrad y • M y) := by
    change bkwSolution t x • (bkwSolution t y • (maxwellKernelMatrix (x - y)).toEuclideanLin _) = _
    rw [hlog x, hlog y, map_sub, map_smul, map_smul,
      show (maxwellKernelMatrix (x - y)).toEuclideanLin y = M y by
        ext i; exact (maxwellKernel_mul_self_coord x y i).1.symm]; simp only [smul_sub, smul_smul]
    congr 1 <;> (congr 1; field_simp [(bkwSolution_pos ht x).ne', (bkwSolution_pos ht y).ne'])
  have h1' : Integrable (fun y ↦ bkwSolution t y • M y) ∧
      ∫ y, bkwSolution t y • M y = ((1 / 16 : ℝ) * (A₀ * R + 4 * B₀ * R ^ 2)) • x := by
    simpa [bkwSolution_eq_mul_gaussian ht.le, A₀, B₀] using integral_maxwell_radialQuad hR0 A₀ B₀ x
  have h2 := integral_maxwell_radialQuad hR0 c₁ c₂ x
  have hs1 : Integrable (fun y ↦ radGrad x • (bkwSolution t y • M y)) := h1'.1.smul (radGrad x)
  have hs2 : Integrable (fun y ↦ bkwSolution t x • (radGrad y • M y)) := h2.1.smul (bkwSolution t x)
  change bkwSolution t x • (-∫ y, _) = _
  rw [smul_neg, ← integral_smul]; simp_rw [hpt]
  rw [integral_sub hs1 hs2, integral_smul, integral_smul, h1'.2, h2.2, smul_smul, smul_smul,
    ← sub_smul, ← neg_smul,
    show A₀ * R + 4 * B₀ * R ^ 2 = 1 by simp only [A₀, B₀]; field_simp [hR0.ne']; ring,
    show c₁ * R + 4 * c₂ * R ^ 2 = -1 by simp only [c₁, c₂]; field_simp [hR0.ne']; ring,
    bkwSolution_eq_mul_gaussian ht.le, ← hR_def]
  congr 1; dsimp only [radGrad, c₁, c₂]; field_simp [hR0.ne']; ring

private lemma spatialDiv_radial_fin2 {u : ℝ^(2) → ℝ} {c : ℝ} {x : ℝ^(2)}
    (hdu : HasFDerivAt u (c • innerSL ℝ x) x) :
    spatialDiv (fun y : ℝ^(2) ↦ u y • y) x = 2 * u x + c * ‖x‖ ^ 2 := by
  have hdF : HasFDerivAt (fun y : ℝ^(2) ↦ u y • y) _ x := hdu.smul (hasFDerivAt_id x)
  rw [spatialDiv_eq_sum_fderiv hdF.differentiableAt, Fin.sum_univ_two, norm_sq_fin2]
  have hcoord (i : Fin 2) :
      fderiv ℝ (fun y : ℝ^(2) ↦ (u y • y) i) x (EuclideanSpace.single i 1) =
        u x + c * (x i) ^ 2 := by
    let p : ℝ^(2) →L[ℝ] ℝ := EuclideanSpace.proj i
    rw [show (fun y : ℝ^(2) ↦ (u y • y) i) = p ∘ fun y : ℝ^(2) ↦ u y • y from rfl,
      (p.hasFDerivAt.comp x hdF).fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.id_apply, p, PiLp.proj_apply, PiLp.add_apply,
      PiLp.smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_eq_mul,
      conj_trivial, show (EuclideanSpace.single i (1 : ℝ)) i = 1 by simp [EuclideanSpace.single]]
    ring
  rw [hcoord 0, hcoord 1]; ring

/-- Full classical PDE verification of the 2D Maxwell Landau equation for the BKW solution:
`IsContinuityPDE bkwSolution (landauVelocity (1 / 16) 0)`. -/
theorem bkwSolution_solves_landau :
    IsContinuityPDE bkwSolution (landauVelocity (1 / 16) 0) := fun t ht x ↦ by
  set R := bkwR t with hR_def; have hR0 : 0 < R := by linarith [(bkwR_bounds_pos ht).1]
  have hdR : HasDerivAt bkwR ((1 - R) / 8) t :=
    (((((hasDerivAt_id t).neg).div_const 8).exp).div_const 2).const_sub 1 |>.congr_deriv <| by
      simp only [Pi.neg_apply, id_eq]; rw [hR_def, bkwR]; ring
  set s : ℝ := ‖x‖ ^ 2 / 2; set coeff : ℝ := -((1 / 16 : ℝ) * ((1 - R) ^ 2 / R ^ 2))
  let g (z : ℝ) : ℝ := (2 * π)⁻¹ * ((2 * z - z ^ 2 + s * (z ^ 3 - z ^ 2)) * Real.exp (-s * z))
  have h_ev : (fun τ ↦ bkwSolution τ x) =ᶠ[𝓝 t] fun τ ↦ g (bkwR τ)⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    have hRτ : 0 < bkwR τ := by linarith [(bkwR_bounds_pos hτ).1]
    dsimp only [bkwSolution, g, s]
    rw [show -(‖x‖ ^ 2 / 2) * (bkwR τ)⁻¹ = -‖x‖ ^ 2 / (2 * bkwR τ) by ring]
    field_simp [hRτ.ne', pi_ne_zero]
  have hdp : HasDerivAt (fun z ↦ 2 * z - z ^ 2 + s * (z ^ 3 - z ^ 2))
      (2 - 2 * R⁻¹ + s * (3 * R⁻¹ ^ 2 - 2 * R⁻¹)) R⁻¹ :=
    ((((hasDerivAt_id R⁻¹).const_mul 2).sub (hasDerivAt_pow 2 R⁻¹)).fun_add
      (((hasDerivAt_pow 3 R⁻¹).sub (hasDerivAt_pow 2 R⁻¹)).const_mul s)).congr_deriv (by ring)
  have hde : HasDerivAt (fun z ↦ Real.exp (-s * z)) (Real.exp (-s * R⁻¹) * (-s)) R⁻¹ :=
    (((hasDerivAt_id R⁻¹).const_mul (-s)).exp).congr_deriv (by simp only [id_eq]; ring)
  have hdg := ((hdp.fun_mul hde).const_mul (2 * π)⁻¹).comp t (hdR.inv hR0.ne')
  have hflux : (fun y : ℝ^(2) ↦ bkwSolution t y • landauVelocity (1 / 16) 0 bkwSolution t y) =
      fun y ↦ ((2 * coeff + -(coeff / (2 * R)) * ‖y‖ ^ 2) * isotropicGaussianPDF R y) • y :=
    funext fun y ↦ by rw [bkwSolution_flux_eq ht y]; dsimp only [coeff]; congr 1; ring
  refine (hdg.congr_of_eventuallyEq h_ev).congr_deriv ?_
  rw [hflux, spatialDiv_radial_fin2 (hasFDerivAt_radialQuadGauss hR0 (2 * coeff)
    (-(coeff / (2 * R))) x), isotropicGaussianPDF_apply hR0, finrank_euclideanSpace_fin,
    show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, rpow_neg_one, ← hR_def]
  dsimp only [coeff, s]; rw [show -(‖x‖ ^ 2 / 2) * R⁻¹ = -‖x‖ ^ 2 / (2 * R) by ring]
  field_simp [hR0.ne', pi_ne_zero]; ring

/-! ### 6. Two-Dimensional Landau Equation with Coulomb Kernel and Discrete Diagnostics -/

/-- 2D Coulomb collision kernel matrix `a_{ij}(x) = (1/16) ‖x‖^(-3) (‖x‖^2 δ_{ij} - x_i x_j)`. -/
noncomputable def coulombKernelMatrix (x : ℝ^(2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  landauKernelMatrix (d := 2) (1 / 16) (-3) x

/-- Symmetry of the 2D Coulomb collision kernel matrix. -/
theorem coulombKernelMatrix_isSymm (x : ℝ^(2)) : (coulombKernelMatrix x).IsSymm :=
  landauKernelMatrix_isSymm (1 / 16) (-3) x

/-- Positive semidefiniteness of the 2D Coulomb collision kernel matrix. -/
theorem coulombKernelMatrix_posSemidef (x : ℝ^(2)) : (coulombKernelMatrix x).PosSemidef :=
  landauKernelMatrix_posSemidef (by norm_num) (-3) x

/-- Radial annihilation `A(x) *ᵥ x = 0` for the 2D Coulomb collision kernel. -/
theorem coulombKernelMatrix_mulVec_self (x : ℝ^(2)) :
    coulombKernelMatrix x *ᵥ WithLp.ofLp x = 0 :=
  landauKernelMatrix_mulVec_self (1 / 16) (-3) x

/-- First Gaussian peak center `u_1 = (-2, 1)` for the 2D Coulomb initial condition. -/
noncomputable def coulombCenter1 : ℝ^(2) := !₂[-2, 1]

/-- Second Gaussian peak center `u_2 = (0, -1)` for the 2D Coulomb initial condition. -/
noncomputable def coulombCenter2 : ℝ^(2) := !₂[0, -1]

/-- Bimodal Gaussian initial density for the 2D Coulomb Landau test:
`f(0, x) = (π / 4) (exp(-‖x - u_1‖^2 / 2) + exp(-‖x - u_2‖^2 / 2))`. -/
noncomputable def coulombInitialData (x : ℝ^(2)) : ℝ :=
  (π / 4) * (Real.exp (-‖x - coulombCenter1‖ ^ 2 / 2) +
    Real.exp (-‖x - coulombCenter2‖ ^ 2 / 2))

/-- Strict positivity of the bimodal Coulomb initial data everywhere on `ℝ^2`. -/
theorem coulombInitialData_pos (x : ℝ^(2)) : 0 < coulombInitialData x :=
  mul_pos (div_pos pi_pos (by norm_num)) (add_pos (Real.exp_pos _) (Real.exp_pos _))

/-- Discrete Fisher information diagnostic `F^ε = ∑_p (w_p)⁻¹ ‖g_p‖^2`. -/
noncomputable def discreteFisherInfo {N d : ℕ} (w : Fin N → ℝ) (g : Fin N → ℝ^(d)) : ℝ :=
  ∑ p : Fin N, (w p)⁻¹ * ‖g p‖ ^ 2

/-- Nonnegativity of `discreteFisherInfo` for nonnegative particle weights `w_p ≥ 0`. -/
theorem discreteFisherInfo_nonneg {N d : ℕ} {w : Fin N → ℝ} (hw : ∀ p, 0 ≤ w p)
    (g : Fin N → ℝ^(d)) : 0 ≤ discreteFisherInfo w g :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (inv_nonneg.mpr (hw p)) (sq_nonneg _)

/-- Discrete entropy dissipation rate diagnostic for the Landau particle scheme:
`D^ε = -(1/2) ∑_{p,q} w_p w_q ⟪w_p⁻¹ g_p - w_q⁻¹ g_q, A(X̄_p - X̄_q) (w_p⁻¹ g_p - w_q⁻¹ g_q)⟫`. -/
noncomputable def discreteDissipationRate {N d : ℕ} (C γ : ℝ) (w : Fin N → ℝ)
    (Xbar g : Fin N → ℝ^(d)) : ℝ :=
  -(1 / 2 : ℝ) * ∑ p : Fin N, ∑ q : Fin N,
    (w p * w q) * ⟪(w p)⁻¹ • g p - (w q)⁻¹ • g q,
      (landauKernelMatrix C γ (Xbar p - Xbar q)).toEuclideanLin
        ((w p)⁻¹ • g p - (w q)⁻¹ • g q)⟫_ℝ

/-- Nonpositivity of `discreteDissipationRate` for `C ≥ 0` and nonnegative weights `w_p ≥ 0`. -/
theorem discreteDissipationRate_nonpos {N d : ℕ} {C : ℝ} (hC : 0 ≤ C) (γ : ℝ)
    {w : Fin N → ℝ} (hw : ∀ p, 0 ≤ w p) (Xbar g : Fin N → ℝ^(d)) :
    discreteDissipationRate C γ w Xbar g ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by norm_num) <|
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (hw p) (hw q))
        (inner_toEuclideanLin_landauKernelMatrix_self_nonneg hC γ _ _)

end Papers.arxiv_2407_00533
