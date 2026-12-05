module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Tobias Röspel, Maximilian Philipp Herzog, Björn Malte Schäfer, "Partition function approach
   to non-Gaussian likelihoods: information theory and state variables for Bayesian inference",
   arXiv:2411.13625 (v1), https://arxiv.org/abs/2411.13625, DOI:
   https://doi.org/10.33232/001c.131858. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13625.Defs
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Reversible Processes in Statistical Inference and the Grand Gibbs Ensemble

Formalization of Section 4 (reversible inference processes analogous to thermodynamic adiabatic,
isothermal, isobaric, and isochoric transitions) and Section 5 (grand Gibbs ensemble with
variable sampler number `N` controlled by a chemical potential `μ`) of `arXiv:2411.13625v1`.

## Main declarations

* `stateEnthalpy`, `stateEntropy`, `reversibleHeatRate`, `reversibleWorkRate`,
  `firstLaw_reversible_splitting`: Gaussian state functions and first-law decomposition
  `dH/dt = δQ/dt + δW/dt` along differentiable process trajectories.
* `reversibleAdiabatic_deriv_temp`, `reversibleAdiabatic_workRate`,
  `reversibleIsothermal_heat_and_work`, `reversibleIsobaric_heat_and_work`,
  `reversibleIsochoric_heat_and_work`: heat and work rates for the four reversible processes
  (Eqs. (48)–(57)).
* `grandPartitionSeries`, `grandPartition`, `grandPartitionSeries_eq_grandPartition`,
  `grandPotential`, `expectedSamplerNumber`, `expectedSamplerNumber_eq_mul_deriv_log`: grand
  partition series `Ξ[T, J, μ]`, exponential closed form, grand potential `Ω`, and expected
  sampler number `⟨N⟩ = T ∂_μ ln Ξ` (Eqs. (58)–(59)).
* `grandEnthalpy`, `grandInternalEnergy`, `grandEntropy`, `grandEnthalpy_eq`,
  `grandInternalEnergy_eq`, `grandEntropy_eq`, `grandPotential_euler_homogeneity`,
  `grandEnthalpy_gaussian`, `grandEntropy_gaussian`: grand state relations, Euler homogeneity
  identity, and explicit Gaussian formulas (Eqs. (60)–(65)).

## Source correspondence

* Section 4 (`partition_info_new.tex`, lines 474–554, Eqs. (55)–(71)): reversible adiabatic,
  isothermal, isobaric, and isochoric processes in Bayesian inference.
* Section 5 (`partition_info_new.tex`, lines 556–584, Eqs. (72)–(79)): grand Gibbs ensemble for
  variable sampler number `N` and chemical potential `μ`.
-/

namespace Papers.arxiv_2411_13625

public section

/-! ### Section 4: Reversible Processes in Statistical Inference -/

/-- Gaussian state enthalpy `H(T, J, Σ) = n T / 2 - (1 / 2) Jᵀ Σ J` in terms of temperature `T`,
source vector `J : Fin n → ℝ`, and inverse Fisher covariance matrix
`Σ : Matrix (Fin n) (Fin n) ℝ` (Eq. (42)). -/
noncomputable def stateEnthalpy (n : ℕ) (T : ℝ) (J : Fin n → ℝ)
    («Σ» : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (n : ℝ) * T / 2 - (1 / 2) * (J ⬝ᵥ «Σ».mulVec J)

theorem stateEnthalpy_def (n : ℕ) (T : ℝ) (J : Fin n → ℝ) («Σ» : Matrix (Fin n) (Fin n) ℝ) :
    stateEnthalpy n T J «Σ» = (n : ℝ) * T / 2 - (1 / 2) * (J ⬝ᵥ «Σ».mulVec J) := by rfl

@[simp]
theorem stateEnthalpy_apply (n : ℕ) (T : ℝ) (J : Fin n → ℝ) («Σ» : Matrix (Fin n) (Fin n) ℝ) :
    stateEnthalpy n T J «Σ» = (n : ℝ) * T / 2 - (1 / 2) * (J ⬝ᵥ «Σ».mulVec J) := by rfl

/-- Gaussian state information entropy `S(T) = (n / 2) (ln(2 π T) + 1)` (Eq. (44)). -/
noncomputable def stateEntropy (n : ℕ) (T : ℝ) : ℝ :=
  ((n : ℝ) / 2) * (Real.log (2 * Real.pi * T) + 1)

theorem stateEntropy_def (n : ℕ) (T : ℝ) :
    stateEntropy n T = ((n : ℝ) / 2) * (Real.log (2 * Real.pi * T) + 1) := by rfl

@[simp]
theorem stateEntropy_apply (n : ℕ) (T : ℝ) :
    stateEntropy n T = ((n : ℝ) / 2) * (Real.log (2 * Real.pi * T) + 1) := by rfl

/-- Reversible heat transfer rate `δQ/dt = T dS/dt` along a temperature trajectory `T`. -/
noncomputable def reversibleHeatRate (n : ℕ) (T : ℝ → ℝ) (t : ℝ) : ℝ :=
  T t * deriv (fun s ↦ stateEntropy n (T s)) t

theorem reversibleHeatRate_def (n : ℕ) (T : ℝ → ℝ) (t : ℝ) :
    reversibleHeatRate n T t = T t * deriv (fun s ↦ stateEntropy n (T s)) t := by rfl

@[simp]
theorem reversibleHeatRate_apply (n : ℕ) (T : ℝ → ℝ) (t : ℝ) :
    reversibleHeatRate n T t = T t * deriv (fun s ↦ stateEntropy n (T s)) t := by rfl

/-- Reversible work rate `δW/dt = dH/dt - δQ/dt` along a state trajectory
`t ↦ (T t, J t, Σ t)` (Eq. (48)). -/
noncomputable def reversibleWorkRate (n : ℕ) (T : ℝ → ℝ) (J : ℝ → Fin n → ℝ)
    («Σ» : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ stateEnthalpy n (T s) (J s) («Σ» s)) t - reversibleHeatRate n T t

theorem reversibleWorkRate_def (n : ℕ) (T : ℝ → ℝ) (J : ℝ → Fin n → ℝ)
    («Σ» : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    reversibleWorkRate n T J «Σ» t =
      deriv (fun s ↦ stateEnthalpy n (T s) (J s) («Σ» s)) t - reversibleHeatRate n T t := by rfl

@[simp]
theorem reversibleWorkRate_apply (n : ℕ) (T : ℝ → ℝ) (J : ℝ → Fin n → ℝ)
    («Σ» : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    reversibleWorkRate n T J «Σ» t =
      deriv (fun s ↦ stateEnthalpy n (T s) (J s) («Σ» s)) t - reversibleHeatRate n T t := by rfl

/-- First-law splitting `dH/dt = δQ/dt + δW/dt` along any process trajectory (Eq. (48)). -/
theorem firstLaw_reversible_splitting (n : ℕ) (T : ℝ → ℝ) (J : ℝ → Fin n → ℝ)
    («Σ» : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    deriv (fun s ↦ stateEnthalpy n (T s) (J s) («Σ» s)) t =
      reversibleHeatRate n T t + reversibleWorkRate n T J «Σ» t := by
  rw [reversibleWorkRate_apply]
  ring

private lemma hasDerivAt_stateEntropy_comp {n : ℕ} {T : ℝ → ℝ} {t : ℝ}
    (hT : DifferentiableAt ℝ T t) (hTpos : 0 < T t) :
    HasDerivAt (fun s ↦ stateEntropy n (T s)) (((n : ℝ) / 2) * (deriv T t / T t)) t := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hmul : HasDerivAt (fun s ↦ 2 * Real.pi * T s) (2 * Real.pi * deriv T t) t :=
    hT.hasDerivAt.const_mul (2 * Real.pi)
  have hlog : HasDerivAt (fun s ↦ Real.log (2 * Real.pi * T s))
      ((2 * Real.pi * deriv T t) / (2 * Real.pi * T t)) t :=
    hmul.log (mul_ne_zero hpi hTpos.ne')
  have hdiv : (2 * Real.pi * deriv T t) / (2 * Real.pi * T t) = deriv T t / T t := by field_simp
  rw [hdiv] at hlog
  simpa [stateEntropy_apply] using (hlog.add_const (1 : ℝ)).const_mul ((n : ℝ) / 2)

/-- Derivative of Gaussian state entropy along a positive differentiable temperature path. -/
theorem deriv_stateEntropy_comp {n : ℕ} {T : ℝ → ℝ} {t : ℝ}
    (hT : DifferentiableAt ℝ T t) (hTpos : 0 < T t) :
    deriv (fun s ↦ stateEntropy n (T s)) t = ((n : ℝ) / 2) * (deriv T t / T t) :=
  (hasDerivAt_stateEntropy_comp hT hTpos).deriv

/-- Reversible heat rate along a positive differentiable temperature trajectory satisfies
`δQ/dt = (n / 2) dT/dt`. -/
theorem reversibleHeatRate_eq {n : ℕ} {T : ℝ → ℝ} {t : ℝ}
    (hT : DifferentiableAt ℝ T t) (hTpos : 0 < T t) :
    reversibleHeatRate n T t = ((n : ℝ) / 2) * deriv T t := by
  rw [reversibleHeatRate_apply, deriv_stateEntropy_comp hT hTpos]
  have hTne : T t ≠ 0 := hTpos.ne'
  field_simp

private lemma hasDerivAt_quadForm_comp {n : ℕ} {J : ℝ → Fin n → ℝ}
    {«Σ» : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hJ : DifferentiableAt ℝ J t) («hΣ» : DifferentiableAt ℝ «Σ» t) :
    HasDerivAt (fun s ↦ J s ⬝ᵥ («Σ» s).mulVec (J s))
      (∑ i : Fin n, ∑ j : Fin n,
        ((deriv J t i * «Σ» t i j) * J t j + (J t i * deriv «Σ» t i j) * J t j +
          (J t i * «Σ» t i j) * deriv J t j)) t := by
  have hJi : ∀ i : Fin n, HasDerivAt (fun s ↦ J s i) (deriv J t i) t := fun i ↦ by
    rw [deriv_pi (differentiableAt_pi.mp hJ)]
    exact (differentiableAt_pi.mp hJ i).hasDerivAt
  have «hΣij» : ∀ i j : Fin n, HasDerivAt (fun s ↦ «Σ» s i j) (deriv «Σ» t i j) t := fun i j ↦ by
    have «hΣ'» : deriv «Σ» t i j = deriv (fun s ↦ «Σ» s i j) t := by
      have h1 := congr_fun (deriv_pi (differentiableAt_pi.mp «hΣ»)) i
      have h2 := congr_fun (deriv_pi (differentiableAt_pi.mp (differentiableAt_pi.mp «hΣ» i))) j
      exact (congr_fun h1 j).trans h2
    rw [«hΣ'»]
    exact (differentiableAt_pi.mp (differentiableAt_pi.mp «hΣ» i) j).hasDerivAt
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : Fin n, ∑ j : Fin n, J s i * «Σ» s i j * J s j)
      (∑ i : Fin n, ∑ j : Fin n,
        ((deriv J t i * «Σ» t i j) * J t j + (J t i * deriv «Σ» t i j) * J t j +
          (J t i * «Σ» t i j) * deriv J t j)) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    simpa [add_mul] using HasDerivAt.fun_sum fun j _ ↦ ((hJi i).mul («hΣij» i j)).mul (hJi j)
  convert hsum using 1
  ext s
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- Derivative of the quadratic form `s ↦ J(s)ᵀ Σ(s) J(s)` at `t` when `Σ(t)` is symmetric. -/
theorem deriv_quadForm_comp {n : ℕ} {J : ℝ → Fin n → ℝ}
    {«Σ» : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hJ : DifferentiableAt ℝ J t) («hΣ» : DifferentiableAt ℝ «Σ» t) («hΣsymm» : («Σ» t).IsSymm) :
    deriv (fun s ↦ J s ⬝ᵥ («Σ» s).mulVec (J s)) t =
      2 * ((J t) ⬝ᵥ («Σ» t).mulVec (deriv J t)) + (J t) ⬝ᵥ (deriv «Σ» t).mulVec (J t) := by
  rw [(hasDerivAt_quadForm_comp hJ «hΣ»).deriv]
  have hsym : ∀ i j : Fin n, «Σ» t i j = «Σ» t j i := fun i j ↦ «hΣsymm».apply j i
  have h1 : (∑ i : Fin n, ∑ j : Fin n, (deriv J t i * «Σ» t i j) * J t j) =
      (J t) ⬝ᵥ («Σ» t).mulVec (deriv J t) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsym i j]; ring
  have h2 : (∑ i : Fin n, ∑ j : Fin n, (J t i * deriv «Σ» t i j) * J t j) =
      (J t) ⬝ᵥ (deriv «Σ» t).mulVec (J t) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : (∑ i : Fin n, ∑ j : Fin n, (J t i * «Σ» t i j) * deriv J t j) =
      (J t) ⬝ᵥ («Σ» t).mulVec (deriv J t) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [Finset.sum_add_distrib, h1, h2, h3]
  ring

private lemma deriv_stateEnthalpy_raw {n : ℕ} {T : ℝ → ℝ} {J : ℝ → Fin n → ℝ}
    {«Σ» : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hT : DifferentiableAt ℝ T t) (hJ : DifferentiableAt ℝ J t) («hΣ» : DifferentiableAt ℝ «Σ» t) :
    deriv (fun s ↦ stateEnthalpy n (T s) (J s) («Σ» s)) t =
      ((n : ℝ) / 2) * deriv T t - (1 / 2) * deriv (fun s ↦ J s ⬝ᵥ («Σ» s).mulVec (J s)) t := by
  have h1 : HasDerivAt (fun s ↦ (n : ℝ) * T s / 2) (((n : ℝ) / 2) * deriv T t) t := by
    convert hT.hasDerivAt.const_mul ((n : ℝ) / 2) using 1
    ext s; ring
  have hq := (hasDerivAt_quadForm_comp hJ «hΣ»).differentiableAt
  have h2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (J s ⬝ᵥ («Σ» s).mulVec (J s)))
      ((1 / 2 : ℝ) * deriv (fun s ↦ J s ⬝ᵥ («Σ» s).mulVec (J s)) t) t :=
    hq.hasDerivAt.const_mul (1 / 2 : ℝ)
  have hsub : HasDerivAt
      (fun s ↦ (n : ℝ) * T s / 2 - (1 / 2) * (J s ⬝ᵥ («Σ» s).mulVec (J s)))
      (((n : ℝ) / 2) * deriv T t - (1 / 2) * deriv (fun s ↦ J s ⬝ᵥ («Σ» s).mulVec (J s)) t) t :=
    h1.sub h2
  simpa only [stateEnthalpy_apply] using hsub.deriv

/-- Reversible adiabatic (isentropic) process (`dS/dt = 0`, `1 ≤ n`): temperature is stationary,
`dT/dt = 0` (Eq. (49)). -/
theorem reversibleAdiabatic_deriv_temp {n : ℕ} (hn : 1 ≤ n) {T : ℝ → ℝ} {t : ℝ}
    (hT : DifferentiableAt ℝ T t) (hTpos : 0 < T t)
    (hS : deriv (fun s ↦ stateEntropy n (T s)) t = 0) :
    deriv T t = 0 := by
  rw [deriv_stateEntropy_comp hT hTpos] at hS
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : deriv T t / T t = 0 :=
    (mul_eq_zero.mp hS).resolve_left (div_ne_zero hn0 two_ne_zero)
  exact (div_eq_zero_iff.mp hdiv).resolve_right hTpos.ne'

/-- Reversible adiabatic (isentropic) process (`dS/dt = 0`, `1 ≤ n`): heat transfer vanishes and
enthalpy change equals reversible work,
`dH/dt = δW/dt = -(1 / 2) d(Jᵀ Σ J)/dt` (Eqs. (48), (50)–(51)). -/
theorem reversibleAdiabatic_workRate {n : ℕ} (hn : 1 ≤ n) {T : ℝ → ℝ} {J : ℝ → Fin n → ℝ}
    {«Σ» : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hT : DifferentiableAt ℝ T t) (hTpos : 0 < T t)
    (hJ : DifferentiableAt ℝ J t) («hΣ» : DifferentiableAt ℝ «Σ» t)
    (hS : deriv (fun s ↦ stateEntropy n (T s)) t = 0) :
    reversibleHeatRate n T t = 0 ∧
      deriv (fun s ↦ stateEnthalpy n (T s) (J s) («Σ» s)) t = reversibleWorkRate n T J «Σ» t ∧
      reversibleWorkRate n T J «Σ» t =
        -(1 / 2) * deriv (fun s ↦ J s ⬝ᵥ («Σ» s).mulVec (J s)) t := by
  have hdT : deriv T t = 0 := reversibleAdiabatic_deriv_temp hn hT hTpos hS
  have hQ : reversibleHeatRate n T t = 0 := by rw [reversibleHeatRate_apply, hS, mul_zero]
  have hdH : deriv (fun s ↦ stateEnthalpy n (T s) (J s) («Σ» s)) t =
      -(1 / 2) * deriv (fun s ↦ J s ⬝ᵥ («Σ» s).mulVec (J s)) t := by
    rw [deriv_stateEnthalpy_raw hT hJ «hΣ», hdT]
    ring
  have hW : reversibleWorkRate n T J «Σ» t =
      -(1 / 2) * deriv (fun s ↦ J s ⬝ᵥ («Σ» s).mulVec (J s)) t := by
    rw [reversibleWorkRate_apply, hQ, sub_zero, hdH]
  exact ⟨hQ, hdH.trans hW.symm, hW⟩

/-- Specialization of the reversible adiabatic process to constant source (`dJ/dt = 0`, Eq. (50)):
`dH/dt = δW/dt = -(1 / 2) Jᵀ (dΣ/dt) J`. -/
theorem reversibleAdiabatic_workRate_of_deriv_source_zero {n : ℕ} (hn : 1 ≤ n) {T : ℝ → ℝ}
    {J : ℝ → Fin n → ℝ} {«Σ» : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hT : DifferentiableAt ℝ T t) (hTpos : 0 < T t)
    (hJ : DifferentiableAt ℝ J t) («hΣ» : DifferentiableAt ℝ «Σ» t)
    («hΣsymm» : («Σ» t).IsSymm) (hS : deriv (fun s ↦ stateEntropy n (T s)) t = 0)
    (hJconst : deriv J t = 0) :
    reversibleWorkRate n T J «Σ» t =
      -(1 / 2) * ((J t) ⬝ᵥ (deriv «Σ» t).mulVec (J t)) := by
  have hW := (reversibleAdiabatic_workRate hn hT hTpos hJ «hΣ» hS).2.2
  rw [hW, deriv_quadForm_comp hJ «hΣ» «hΣsymm», hJconst]
  simp

/-- Specialization of the reversible adiabatic process to constant covariance
(`dΣ/dt = 0`, Eq. (51)): `dH/dt = δW/dt = -(Jᵀ Σ (dJ/dt)) = -(1 / 2) F⁻¹ d(JJ)`. -/
theorem reversibleAdiabatic_workRate_of_deriv_cov_zero {n : ℕ} (hn : 1 ≤ n) {T : ℝ → ℝ}
    {J : ℝ → Fin n → ℝ} {«Σ» : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hT : DifferentiableAt ℝ T t) (hTpos : 0 < T t)
    (hJ : DifferentiableAt ℝ J t) («hΣ» : DifferentiableAt ℝ «Σ» t)
    («hΣsymm» : («Σ» t).IsSymm) (hS : deriv (fun s ↦ stateEntropy n (T s)) t = 0)
    («hΣconst» : deriv «Σ» t = 0) :
    reversibleWorkRate n T J «Σ» t = -((J t) ⬝ᵥ («Σ» t).mulVec (deriv J t)) := by
  have hW := (reversibleAdiabatic_workRate hn hT hTpos hJ «hΣ» hS).2.2
  rw [hW, deriv_quadForm_comp hJ «hΣ» «hΣsymm», «hΣconst»]
  simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero]
  ring

/-- Reversible isothermal process (`dT/dt = 0`) in an open system with varying `J` and symmetric
`Σ`: heat rate vanishes and work rate is
`δW/dt = -(Jᵀ Σ (dJ/dt) + (1 / 2) Jᵀ (dΣ/dt) J)` (Eqs. (52)–(53)). -/
theorem reversibleIsothermal_heat_and_work {n : ℕ} {T : ℝ → ℝ} {J : ℝ → Fin n → ℝ}
    {«Σ» : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hT : DifferentiableAt ℝ T t) (hTpos : 0 < T t)
    (hJ : DifferentiableAt ℝ J t) («hΣ» : DifferentiableAt ℝ «Σ» t)
    («hΣsymm» : («Σ» t).IsSymm) (hisoT : deriv T t = 0) :
    reversibleHeatRate n T t = 0 ∧
      reversibleWorkRate n T J «Σ» t =
        -((J t) ⬝ᵥ («Σ» t).mulVec (deriv J t) +
          (1 / 2) * ((J t) ⬝ᵥ (deriv «Σ» t).mulVec (J t))) := by
  have hQ : reversibleHeatRate n T t = 0 := by
    rw [reversibleHeatRate_eq hT hTpos, hisoT, mul_zero]
  have hW : reversibleWorkRate n T J «Σ» t =
      -((J t) ⬝ᵥ («Σ» t).mulVec (deriv J t) +
        (1 / 2) * ((J t) ⬝ᵥ (deriv «Σ» t).mulVec (J t))) := by
    rw [reversibleWorkRate_apply, hQ, sub_zero, deriv_stateEnthalpy_raw hT hJ «hΣ»,
      deriv_quadForm_comp hJ «hΣ» «hΣsymm», hisoT]
    ring
  exact ⟨hQ, hW⟩

/-- Reversible isobaric process (`dJ/dt = 0` and `dΣ/dt = 0`): heat rate is
`δQ/dt = (n / 2) dT/dt` and work rate vanishes, `δW/dt = 0` (Eqs. (54)–(55)). -/
theorem reversibleIsobaric_heat_and_work {n : ℕ} {T : ℝ → ℝ} {J : ℝ → Fin n → ℝ}
    {«Σ» : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hT : DifferentiableAt ℝ T t) (hTpos : 0 < T t)
    (hJ : DifferentiableAt ℝ J t) («hΣ» : DifferentiableAt ℝ «Σ» t)
    (hJconst : deriv J t = 0) («hΣconst» : deriv «Σ» t = 0) :
    reversibleHeatRate n T t = ((n : ℝ) / 2) * deriv T t ∧
      reversibleWorkRate n T J «Σ» t = 0 := by
  have hQ : reversibleHeatRate n T t = ((n : ℝ) / 2) * deriv T t :=
    reversibleHeatRate_eq hT hTpos
  have hq0 : deriv (fun s ↦ J s ⬝ᵥ («Σ» s).mulVec (J s)) t = 0 := by
    rw [(hasDerivAt_quadForm_comp hJ «hΣ»).deriv]
    simp [hJconst, «hΣconst»]
  have hW : reversibleWorkRate n T J «Σ» t = 0 := by
    rw [reversibleWorkRate_apply, hQ, deriv_stateEnthalpy_raw hT hJ «hΣ», hq0]
    ring
  exact ⟨hQ, hW⟩

/-- Reversible isochoric process (`dΣ/dt = 0`) with symmetric `Σ(t)`: heat rate is
`δQ/dt = (n / 2) dT/dt` and work rate is `δW/dt = -(Jᵀ Σ (dJ/dt))` (Eqs. (56)–(57)). -/
theorem reversibleIsochoric_heat_and_work {n : ℕ} {T : ℝ → ℝ} {J : ℝ → Fin n → ℝ}
    {«Σ» : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hT : DifferentiableAt ℝ T t) (hTpos : 0 < T t)
    (hJ : DifferentiableAt ℝ J t) («hΣ» : DifferentiableAt ℝ «Σ» t)
    («hΣsymm» : («Σ» t).IsSymm) («hΣconst» : deriv «Σ» t = 0) :
    reversibleHeatRate n T t = ((n : ℝ) / 2) * deriv T t ∧
      reversibleWorkRate n T J «Σ» t = -((J t) ⬝ᵥ («Σ» t).mulVec (deriv J t)) := by
  have hQ : reversibleHeatRate n T t = ((n : ℝ) / 2) * deriv T t :=
    reversibleHeatRate_eq hT hTpos
  have hW : reversibleWorkRate n T J «Σ» t = -((J t) ⬝ᵥ («Σ» t).mulVec (deriv J t)) := by
    rw [reversibleWorkRate_apply, hQ, deriv_stateEnthalpy_raw hT hJ «hΣ»,
      deriv_quadForm_comp hJ «hΣ» «hΣsymm», «hΣconst»]
    simp only [Matrix.zero_mulVec, dotProduct_zero]
    ring
  exact ⟨hQ, hW⟩

/-! ### Section 5: Grand Gibbs Ensemble -/

/-- Grand canonical partition function series
`Ξ[T, J, μ] = ∑_{N=0}^∞ (1 / N!) Z₁^N exp(μ N / T)` (Eq. (58)). -/
noncomputable def grandPartitionSeries (Z₁ T μ : ℝ) : ℝ :=
  ∑' N : ℕ, ((N.factorial : ℝ)⁻¹) * (Z₁ ^ N * Real.exp (μ * (N : ℝ) / T))

theorem grandPartitionSeries_def (Z₁ T μ : ℝ) :
    grandPartitionSeries Z₁ T μ =
      ∑' N : ℕ, ((N.factorial : ℝ)⁻¹) * (Z₁ ^ N * Real.exp (μ * (N : ℝ) / T)) := by rfl

@[simp]
theorem grandPartitionSeries_apply (Z₁ T μ : ℝ) :
    grandPartitionSeries Z₁ T μ =
      ∑' N : ℕ, ((N.factorial : ℝ)⁻¹) * (Z₁ ^ N * Real.exp (μ * (N : ℝ) / T)) := by rfl

/-- Closed-form grand partition function `Ξ[T, J, μ] = exp(exp(μ / T) Z₁)` (Eq. (58)). -/
noncomputable def grandPartition (Z₁ T μ : ℝ) : ℝ :=
  Real.exp (Real.exp (μ / T) * Z₁)

theorem grandPartition_def (Z₁ T μ : ℝ) :
    grandPartition Z₁ T μ = Real.exp (Real.exp (μ / T) * Z₁) := by rfl

@[simp]
theorem grandPartition_apply (Z₁ T μ : ℝ) :
    grandPartition Z₁ T μ = Real.exp (Real.exp (μ / T) * Z₁) := by rfl

/-- The grand partition function `Ξ[T, J, μ]` is strictly positive. -/
theorem grandPartition_pos (Z₁ T μ : ℝ) : 0 < grandPartition Z₁ T μ := by
  rw [grandPartition_apply]
  exact Real.exp_pos _

/-- Logarithm of the grand partition function: `ln Ξ[T, J, μ] = exp(μ / T) Z₁`. -/
theorem log_grandPartition (Z₁ T μ : ℝ) :
    Real.log (grandPartition Z₁ T μ) = Real.exp (μ / T) * Z₁ := by
  rw [grandPartition_apply, Real.log_exp]

/-- Summability of the grand canonical series to `Ξ[T, J, μ] = exp(exp(μ / T) Z₁)` (Eq. (58)). -/
theorem hasSum_grandPartitionSeries (Z₁ T μ : ℝ) :
    HasSum (fun N : ℕ ↦ ((N.factorial : ℝ)⁻¹) * (Z₁ ^ N * Real.exp (μ * (N : ℝ) / T)))
      (grandPartition Z₁ T μ) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Real.exp (μ / T) * Z₁)
  rw [← Real.exp_eq_exp_ℝ, ← grandPartition_apply] at h
  convert h using 1
  ext N
  rw [smul_eq_mul, mul_pow, ← Real.exp_nat_mul]
  congr 1
  have hexp : (N : ℝ) * (μ / T) = μ * (N : ℝ) / T := by ring
  rw [hexp, mul_comm]

/-- Exponential resummation of the grand canonical partition function (Eq. (58)):
`∑_{N=0}^∞ (1 / N!) Z₁^N exp(μ N / T) = exp(exp(μ / T) Z₁)`. -/
theorem grandPartitionSeries_eq_grandPartition (Z₁ T μ : ℝ) :
    grandPartitionSeries Z₁ T μ = grandPartition Z₁ T μ :=
  (hasSum_grandPartitionSeries Z₁ T μ).tsum_eq

/-- Grand canonical potential `Ω(T, J, μ) = -T ln Ξ[T, J, μ]`. -/
noncomputable def grandPotential (Z₁ T μ : ℝ) : ℝ :=
  -T * Real.log (grandPartition Z₁ T μ)

theorem grandPotential_def (Z₁ T μ : ℝ) :
    grandPotential Z₁ T μ = -T * Real.log (grandPartition Z₁ T μ) := by rfl

@[simp]
theorem grandPotential_apply (Z₁ T μ : ℝ) :
    grandPotential Z₁ T μ = -T * Real.log (grandPartition Z₁ T μ) := by rfl

/-- Expected sampler number `⟨N⟩ = exp(μ / T) Z₁` in the grand Gibbs ensemble (Eq. (59)). -/
noncomputable def expectedSamplerNumber (Z₁ T μ : ℝ) : ℝ :=
  Real.exp (μ / T) * Z₁

theorem expectedSamplerNumber_def (Z₁ T μ : ℝ) :
    expectedSamplerNumber Z₁ T μ = Real.exp (μ / T) * Z₁ := by rfl

@[simp]
theorem expectedSamplerNumber_apply (Z₁ T μ : ℝ) :
    expectedSamplerNumber Z₁ T μ = Real.exp (μ / T) * Z₁ := by rfl

/-- The grand potential satisfies `Ω(T, J, μ) = -T ⟨N⟩`. -/
theorem grandPotential_eq_neg_mul_expectedSamplerNumber (Z₁ T μ : ℝ) :
    grandPotential Z₁ T μ = -T * expectedSamplerNumber Z₁ T μ := by
  rw [grandPotential_apply, log_grandPartition, expectedSamplerNumber_apply]

/-- Chemical-potential derivative relation `⟨N⟩ = T ∂_μ ln Ξ[T, J, μ]` (Eq. (59)). -/
theorem expectedSamplerNumber_eq_mul_deriv_log {Z₁ T μ : ℝ} (hT : T ≠ 0) :
    expectedSamplerNumber Z₁ T μ = T * deriv (fun m ↦ Real.log (grandPartition Z₁ T m)) μ := by
  have hm : HasDerivAt (fun m ↦ m / T) (1 / T) μ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id μ).mul_const T⁻¹
  have hlog : HasDerivAt (fun m ↦ Real.log (grandPartition Z₁ T m))
      (Real.exp (μ / T) * (1 / T) * Z₁) μ := by
    simpa [log_grandPartition] using (hm.exp).mul_const Z₁
  rw [hlog.deriv, expectedSamplerNumber_apply]
  field_simp

/-- Grand ensemble enthalpy analogue `H_G[T, J, μ] = T^2 ∂_T ln Ξ[T, J, μ]` (Eq. (60)). -/
noncomputable def grandEnthalpy (Z₁ : ℝ → ℝ) (T μ : ℝ) : ℝ :=
  T ^ 2 * deriv (fun t ↦ Real.log (grandPartition (Z₁ t) t μ)) T

theorem grandEnthalpy_def (Z₁ : ℝ → ℝ) (T μ : ℝ) :
    grandEnthalpy Z₁ T μ = T ^ 2 * deriv (fun t ↦ Real.log (grandPartition (Z₁ t) t μ)) T := by
  rfl

@[simp]
theorem grandEnthalpy_apply (Z₁ : ℝ → ℝ) (T μ : ℝ) :
    grandEnthalpy Z₁ T μ = T ^ 2 * deriv (fun t ↦ Real.log (grandPartition (Z₁ t) t μ)) T := by
  rfl

/-- Grand ensemble internal energy analogue
`U_G[T, J, μ] = H_G[T, J, μ] + μ ⟨N⟩` (Eq. (61)). -/
noncomputable def grandInternalEnergy (Z₁ : ℝ → ℝ) (T μ : ℝ) : ℝ :=
  grandEnthalpy Z₁ T μ + μ * expectedSamplerNumber (Z₁ T) T μ

theorem grandInternalEnergy_def (Z₁ : ℝ → ℝ) (T μ : ℝ) :
    grandInternalEnergy Z₁ T μ =
      grandEnthalpy Z₁ T μ + μ * expectedSamplerNumber (Z₁ T) T μ := by rfl

@[simp]
theorem grandInternalEnergy_apply (Z₁ : ℝ → ℝ) (T μ : ℝ) :
    grandInternalEnergy Z₁ T μ =
      grandEnthalpy Z₁ T μ + μ * expectedSamplerNumber (Z₁ T) T μ := by rfl

/-- Grand ensemble entropy analogue `S_G[T, J, μ] = ∂_T (T ln Ξ[T, J, μ])` (Eq. (62)). -/
noncomputable def grandEntropy (Z₁ : ℝ → ℝ) (T μ : ℝ) : ℝ :=
  deriv (fun t ↦ t * Real.log (grandPartition (Z₁ t) t μ)) T

theorem grandEntropy_def (Z₁ : ℝ → ℝ) (T μ : ℝ) :
    grandEntropy Z₁ T μ = deriv (fun t ↦ t * Real.log (grandPartition (Z₁ t) t μ)) T := by rfl

@[simp]
theorem grandEntropy_apply (Z₁ : ℝ → ℝ) (T μ : ℝ) :
    grandEntropy Z₁ T μ = deriv (fun t ↦ t * Real.log (grandPartition (Z₁ t) t μ)) T := by rfl

private lemma hasDerivAt_log_grandPartition {Z₁ : ℝ → ℝ} (T μ : ℝ)
    (hZ₁ : DifferentiableAt ℝ Z₁ T) (hZ₁pos : Z₁ T ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (grandPartition (Z₁ t) t μ))
      ((expectedSamplerNumber (Z₁ T) T μ / T ^ 2) * (thermoEnthalpy Z₁ T - μ)) T := by
  have hinv : HasDerivAt (fun t ↦ μ / t) (μ * -(T ^ 2)⁻¹) T := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hT).const_mul μ
  have hprod : HasDerivAt (fun t ↦ Real.exp (μ / t) * Z₁ t)
      ((Real.exp (μ / T) * (μ * -(T ^ 2)⁻¹)) * Z₁ T + Real.exp (μ / T) * deriv Z₁ T) T :=
    hinv.exp.mul hZ₁.hasDerivAt
  have hdZ₁ : deriv Z₁ T = (thermoEnthalpy Z₁ T / T ^ 2) * Z₁ T := by
    rw [thermoEnthalpy_eq_sq_mul_deriv_div hZ₁ hZ₁pos]
    field_simp
  have hval : (Real.exp (μ / T) * (μ * -(T ^ 2)⁻¹)) * Z₁ T + Real.exp (μ / T) * deriv Z₁ T =
      (expectedSamplerNumber (Z₁ T) T μ / T ^ 2) * (thermoEnthalpy Z₁ T - μ) := by
    rw [hdZ₁, expectedSamplerNumber_apply]
    field_simp
    ring
  rw [hval] at hprod
  simpa [log_grandPartition] using hprod

/-- Grand ensemble enthalpy relation `H_G[T, J, μ] = ⟨N⟩ (H - μ)` (Eq. (60)). -/
theorem grandEnthalpy_eq {Z₁ : ℝ → ℝ} (T μ : ℝ)
    (hZ₁ : DifferentiableAt ℝ Z₁ T) (hZ₁pos : Z₁ T ≠ 0) (hT : T ≠ 0) :
    grandEnthalpy Z₁ T μ = expectedSamplerNumber (Z₁ T) T μ * (thermoEnthalpy Z₁ T - μ) := by
  rw [grandEnthalpy_apply, (hasDerivAt_log_grandPartition T μ hZ₁ hZ₁pos hT).deriv]
  field_simp

/-- Grand ensemble internal energy relation `U_G[T, J, μ] = ⟨N⟩ H` (Eq. (61)). -/
theorem grandInternalEnergy_eq {Z₁ : ℝ → ℝ} (T μ : ℝ)
    (hZ₁ : DifferentiableAt ℝ Z₁ T) (hZ₁pos : Z₁ T ≠ 0) (hT : T ≠ 0) :
    grandInternalEnergy Z₁ T μ = expectedSamplerNumber (Z₁ T) T μ * thermoEnthalpy Z₁ T := by
  rw [grandInternalEnergy_apply, grandEnthalpy_eq T μ hZ₁ hZ₁pos hT]
  ring

/-- Grand ensemble entropy relation `S_G[T, J, μ] = (⟨N⟩ / T) (T + H - μ)` (Eq. (62)). -/
theorem grandEntropy_eq {Z₁ : ℝ → ℝ} (T μ : ℝ)
    (hZ₁ : DifferentiableAt ℝ Z₁ T) (hZ₁pos : Z₁ T ≠ 0) (hT : T ≠ 0) :
    grandEntropy Z₁ T μ =
      (expectedSamplerNumber (Z₁ T) T μ / T) * (T + thermoEnthalpy Z₁ T - μ) := by
  have hprod : HasDerivAt (fun t ↦ t * Real.log (grandPartition (Z₁ t) t μ))
      (1 * Real.log (grandPartition (Z₁ T) T μ) +
        T * ((expectedSamplerNumber (Z₁ T) T μ / T ^ 2) * (thermoEnthalpy Z₁ T - μ))) T :=
    (hasDerivAt_id T).mul (hasDerivAt_log_grandPartition T μ hZ₁ hZ₁pos hT)
  rw [grandEntropy_apply, hprod.deriv, one_mul, log_grandPartition, ← expectedSamplerNumber_apply]
  field_simp
  ring

/-- Euler homogeneity identity for the grand canonical potential (Eq. (63)):
`Ω(T, J, μ) = H_G[T, J, μ] - T S_G[T, J, μ] = U_G[T, J, μ] - T S_G[T, J, μ] - μ ⟨N⟩`. -/
theorem grandPotential_euler_homogeneity {Z₁ : ℝ → ℝ} (T μ : ℝ)
    (hZ₁ : DifferentiableAt ℝ Z₁ T) (hZ₁pos : Z₁ T ≠ 0) (hT : T ≠ 0) :
    grandPotential (Z₁ T) T μ = grandEnthalpy Z₁ T μ - T * grandEntropy Z₁ T μ ∧
      grandPotential (Z₁ T) T μ =
        grandInternalEnergy Z₁ T μ - T * grandEntropy Z₁ T μ -
          μ * expectedSamplerNumber (Z₁ T) T μ := by
  have hH := grandEnthalpy_eq T μ hZ₁ hZ₁pos hT
  have hU := grandInternalEnergy_eq T μ hZ₁ hZ₁pos hT
  have hS := grandEntropy_eq T μ hZ₁ hZ₁pos hT
  have hΩ := grandPotential_eq_neg_mul_expectedSamplerNumber (Z₁ T) T μ
  have h1 : grandPotential (Z₁ T) T μ = grandEnthalpy Z₁ T μ - T * grandEntropy Z₁ T μ := by
    rw [hΩ, hH, hS]; field_simp; ring
  have h2 : grandPotential (Z₁ T) T μ =
      grandInternalEnergy Z₁ T μ - T * grandEntropy Z₁ T μ -
        μ * expectedSamplerNumber (Z₁ T) T μ := by
    rw [h1, hH, hU]; ring
  exact ⟨h1, h2⟩

/-- Explicit Gaussian grand enthalpy (Eq. (64)):
`H_G[T, J, μ] = ⟨N⟩ (n T / 2 - (1 / 2) Jᵀ Σ J - μ)`. -/
theorem grandEnthalpy_gaussian {n : ℕ} {Z₁ : ℝ → ℝ} {T μ : ℝ}
    {J : Fin n → ℝ} {«Σ» : Matrix (Fin n) (Fin n) ℝ}
    (hZ₁ : DifferentiableAt ℝ Z₁ T) (hZ₁pos : Z₁ T ≠ 0) (hT : T ≠ 0)
    (hgauss : thermoEnthalpy Z₁ T = stateEnthalpy n T J «Σ») :
    grandEnthalpy Z₁ T μ =
      expectedSamplerNumber (Z₁ T) T μ *
        ((n : ℝ) * T / 2 - (1 / 2) * (J ⬝ᵥ «Σ».mulVec J) - μ) := by
  rw [grandEnthalpy_eq T μ hZ₁ hZ₁pos hT, hgauss, stateEnthalpy_apply]

/-- Explicit Gaussian grand entropy (Eq. (65)):
`S_G[T, J, μ] = ⟨N⟩ (1 + n / 2 - (1 / (2 T)) Jᵀ Σ J - μ / T)`. -/
theorem grandEntropy_gaussian {n : ℕ} {Z₁ : ℝ → ℝ} {T μ : ℝ}
    {J : Fin n → ℝ} {«Σ» : Matrix (Fin n) (Fin n) ℝ}
    (hZ₁ : DifferentiableAt ℝ Z₁ T) (hZ₁pos : Z₁ T ≠ 0) (hT : T ≠ 0)
    (hgauss : thermoEnthalpy Z₁ T = stateEnthalpy n T J «Σ») :
    grandEntropy Z₁ T μ =
      expectedSamplerNumber (Z₁ T) T μ *
        (1 + (n : ℝ) / 2 - (1 / (2 * T)) * (J ⬝ᵥ «Σ».mulVec J) - μ / T) := by
  rw [grandEntropy_eq T μ hZ₁ hZ₁pos hT, hgauss, stateEnthalpy_apply]
  field_simp
  ring

private lemma gaussian_oneSampler_hasDerivAt {n : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Fin n → ℝ) («Σ» : Matrix (Fin n) (Fin n) ℝ) :
    let Z₁ : ℝ → ℝ := fun t ↦
      (2 * Real.pi * t) ^ ((n : ℝ) / 2) * Real.exp ((1 / (2 * t)) * (J ⬝ᵥ «Σ».mulVec J))
    HasDerivAt Z₁
      (Z₁ T * ((n : ℝ) / (2 * T) - (1 / (2 * T ^ 2)) * (J ⬝ᵥ «Σ».mulVec J))) T := by
  intro Z₁
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hTne : T ≠ 0 := hT.ne'
  have hpow_eq : (fun t ↦ (2 * Real.pi * t) ^ ((n : ℝ) / 2)) =ᶠ[nhds T]
      (fun t ↦ Real.exp (((n : ℝ) / 2) * Real.log (2 * Real.pi * t))) := by
    filter_upwards [Ioi_mem_nhds hT] with t ht
    have hpos : 0 < 2 * Real.pi * t := mul_pos (by positivity) ht
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  have hlog : HasDerivAt (fun t ↦ Real.log (2 * Real.pi * t)) (1 / T) T := by
    have hm : HasDerivAt (fun t ↦ 2 * Real.pi * t) (2 * Real.pi) T := by
      simpa using (hasDerivAt_id T).const_mul (2 * Real.pi)
    convert hm.log (mul_ne_zero hpi hTne) using 1
    field_simp
  have hpow : HasDerivAt (fun t ↦ (2 * Real.pi * t) ^ ((n : ℝ) / 2))
      ((2 * Real.pi * T) ^ ((n : ℝ) / 2) * (((n : ℝ) / 2) * (1 / T))) T := by
    convert ((hlog.const_mul ((n : ℝ) / 2)).exp).congr_of_eventuallyEq hpow_eq using 1
    have hpos : 0 < 2 * Real.pi * T := by positivity
    rw [Real.rpow_def_of_pos hpos, mul_comm (Real.log _)]
  have hinv : HasDerivAt (fun t ↦ (1 / (2 * t)) * (J ⬝ᵥ «Σ».mulVec J))
      ((1 / 2) * -(T ^ 2)⁻¹ * (J ⬝ᵥ «Σ».mulVec J)) T := by
    have h1 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * t⁻¹) ((1 / 2 : ℝ) * -(T ^ 2)⁻¹) T :=
      (hasDerivAt_inv hTne).const_mul (1 / 2 : ℝ)
    convert h1.mul_const (J ⬝ᵥ «Σ».mulVec J) using 1
    ext t; ring
  convert hpow.mul hinv.exp using 1
  dsimp only [Z₁]
  field_simp
  ring

/-- Explicit Gaussian grand enthalpy and entropy evaluated directly on the one-sampler
Gaussian partition function `Z₁(T) = (2 π T)^(n/2) exp((1 / (2 T)) Jᵀ Σ J)` for `0 < T`
(Eqs. (64)–(65)). -/
theorem grandEnthalpy_and_entropy_gaussianPartition {n : ℕ} {T μ : ℝ} (hT : 0 < T)
    (J : Fin n → ℝ) («Σ» : Matrix (Fin n) (Fin n) ℝ) :
    let Z₁ : ℝ → ℝ := fun t ↦
      (2 * Real.pi * t) ^ ((n : ℝ) / 2) * Real.exp ((1 / (2 * t)) * (J ⬝ᵥ «Σ».mulVec J))
    grandEnthalpy Z₁ T μ =
        expectedSamplerNumber (Z₁ T) T μ *
          ((n : ℝ) * T / 2 - (1 / 2) * (J ⬝ᵥ «Σ».mulVec J) - μ) ∧
      grandEntropy Z₁ T μ =
        expectedSamplerNumber (Z₁ T) T μ *
          (1 + (n : ℝ) / 2 - (1 / (2 * T)) * (J ⬝ᵥ «Σ».mulVec J) - μ / T) := by
  intro Z₁
  have hd := gaussian_oneSampler_hasDerivAt hT J «Σ»
  have hZ₁pos : Z₁ T ≠ 0 := by
    dsimp only [Z₁]
    exact mul_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.exp_pos _).ne'
  have hgauss : thermoEnthalpy Z₁ T = stateEnthalpy n T J «Σ» := by
    rw [thermoEnthalpy_eq_sq_mul_deriv_div hd.differentiableAt hZ₁pos, hd.deriv,
      stateEnthalpy_apply]
    have hTne : T ≠ 0 := hT.ne'
    field_simp
  exact ⟨grandEnthalpy_gaussian hd.differentiableAt hZ₁pos hT.ne' hgauss,
    grandEntropy_gaussian hd.differentiableAt hZ₁pos hT.ne' hgauss⟩

end

end Papers.arxiv_2411_13625
