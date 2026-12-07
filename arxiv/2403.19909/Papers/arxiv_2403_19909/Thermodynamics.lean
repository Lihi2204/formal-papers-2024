module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Wiegmann, "Multivalued
   Wess-Zumino-Novikov Functional and Chiral Anomaly in Hydrodynamics", arXiv:2403.19909 (v4),
   https://arxiv.org/abs/2403.19909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19909.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relativistic Fluid Thermodynamics and Canonical Euler Equations (`arXiv:2403.19909v4`)

Relativistic kinematics, isotropic equation of state, pressure differential, and canonical Euler
/ stress-energy divergence equivalences from Sections 4, 6, and 10 (`\label{17}`, `\la{18}`,
`\la{19}`, `-P = p · n + ε`, `\la{21}`, `\la{31}`, `\la{46}`, `\la{47}`, `FootnoteE`, `F5`).

## Formalization Notes

- **Erratum 5 (`main.tex:483`, `\la{18}`)**: With signature `(-, +, +, +)` (`n^μ n_μ = -n^2`),
  `(dε)_S = -p_μ dn^μ` rather than `+p_μ dn^μ` (`hasFDerivAt_energy_fixed_S`,
  `erratum_energy_differential_sign`).
- **Erratum 6 (`main.tex:573`, `\la{31}`)**: The source prints
  `π_ν (∂_ν n^ν)` (no sum on `ν`) in place of `π_ν (∂_μ n^μ)`
  (`erratum_lichnerowicz_index_typo`, `erratum_lichnerowicz_equation_witness`,
  `perfect_fluid_euler_equiv_stress`).
-/

public section

namespace Papers.arxiv_2403_19909

open PaperLib
open scoped Topology

/-! ### Relativistic kinematics and isotropic equation of state -/

section KinematicsAndEOS

/-- Relativistic particle number density `n = √(-η_{μν} n^μ n^ν)` (`main.tex:480`). -/
noncomputable def particleDensity (n : Fin 4 → ℝ) : ℝ := Real.sqrt (-minkowskiDot n n)
theorem particleDensity_def :
    particleDensity = fun n ↦ Real.sqrt (-minkowskiDot n n) := by rfl
@[simp] theorem particleDensity_apply (n : Fin 4 → ℝ) :
    particleDensity n = Real.sqrt (-minkowskiDot n n) := by rfl

theorem particleDensity_nonneg (n : Fin 4 → ℝ) : 0 ≤ particleDensity n := by
  rw [particleDensity_apply]; exact Real.sqrt_nonneg _

/-- Predicate asserting that the 4-current `n` is strictly timelike: `-η_{μν} n^μ n^ν > 0`. -/
def IsTimelikeCurrent (n : Fin 4 → ℝ) : Prop := 0 < -minkowskiDot n n
theorem isTimelikeCurrent_def (n : Fin 4 → ℝ) :
    IsTimelikeCurrent n = (0 < -minkowskiDot n n) := by rfl
@[simp] theorem isTimelikeCurrent_iff (n : Fin 4 → ℝ) :
    IsTimelikeCurrent n ↔ 0 < -minkowskiDot n n := by rfl

theorem particleDensity_pos {n : Fin 4 → ℝ} (hn : IsTimelikeCurrent n) :
    0 < particleDensity n := by
  rw [particleDensity_apply]; exact Real.sqrt_pos.mpr ((isTimelikeCurrent_iff n).mp hn)

theorem particleDensity_ne_zero {n : Fin 4 → ℝ} (hn : IsTimelikeCurrent n) :
    particleDensity n ≠ 0 := (particleDensity_pos hn).ne'

/-- Fluid 4-velocity `u^μ = n^μ / n` (`main.tex:489`, `\la{19}`). -/
noncomputable def fourVelocity (n : Fin 4 → ℝ) (μ : Fin 4) : ℝ := n μ / particleDensity n
theorem fourVelocity_def (n : Fin 4 → ℝ) :
    fourVelocity n = fun μ ↦ n μ / particleDensity n := by rfl
@[simp] theorem fourVelocity_apply (n : Fin 4 → ℝ) (μ : Fin 4) :
    fourVelocity n μ = n μ / particleDensity n := by rfl

/-- Specific enthalpy `w = ∂_n ε(n, S)` at fixed density ratio `S` (`main.tex:489`). -/
noncomputable def isoEnthalpy (eps : ℝ → ℝ → ℝ) (n S : ℝ) : ℝ := deriv (fun r ↦ eps r S) n
theorem isoEnthalpy_def (eps : ℝ → ℝ → ℝ) :
    isoEnthalpy eps = fun n S ↦ deriv (fun r ↦ eps r S) n := by rfl
@[simp] theorem isoEnthalpy_apply (eps : ℝ → ℝ → ℝ) (n S : ℝ) :
    isoEnthalpy eps n S = deriv (fun r ↦ eps r S) n := by rfl

/-- Partial derivative `∂_S ε(n, S)` at fixed `n` (`n * T` in `FootnoteE`, `main.tex:1129`). -/
noncomputable def isoTemperature (eps : ℝ → ℝ → ℝ) (n S : ℝ) : ℝ := deriv (fun s ↦ eps n s) S
theorem isoTemperature_def (eps : ℝ → ℝ → ℝ) :
    isoTemperature eps = fun n S ↦ deriv (fun s ↦ eps n s) S := by rfl
@[simp] theorem isoTemperature_apply (eps : ℝ → ℝ → ℝ) (n S : ℝ) :
    isoTemperature eps n S = deriv (fun s ↦ eps n s) S := by rfl

/-- `FootnoteE` (`main.tex:1129`): with reservoir density `n̄ = n * S`,
`T = ∂_{n̄} ε` satisfies `n * T = ∂_S ε`. -/
theorem isoTemperature_eq_mul_reservoirDeriv (eps : ℝ → ℝ → ℝ) {n S : ℝ} (hn : n ≠ 0)
    (hS : DifferentiableAt ℝ (fun s ↦ eps n s) S) :
    n * deriv (fun nBar ↦ eps n (nBar / n)) (n * S) = isoTemperature eps n S := by
  have hlin : HasDerivAt (fun nBar : ℝ ↦ nBar / n) (1 / n) (n * S) := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (n * S)).div_const n
  have hS' : HasDerivAt (fun s ↦ eps n s)
      (deriv (fun s ↦ eps n s) (n * S / n)) (n * S / n) := by
    simpa only [mul_div_cancel_left₀ _ hn] using hS.hasDerivAt
  change n * deriv ((fun s ↦ eps n s) ∘ fun nBar ↦ nBar / n) (n * S) = _
  rw [(hS'.comp (n * S) hlin).deriv, mul_div_cancel_left₀ _ hn, isoTemperature_apply]
  field_simp [hn]

/-- Isotropic fluid pressure `P = n ∂_n ε - ε` (`main.tex:564`). -/
noncomputable def isoPressure (eps : ℝ → ℝ → ℝ) (n S : ℝ) : ℝ :=
  n * isoEnthalpy eps n S - eps n S
theorem isoPressure_def (eps : ℝ → ℝ → ℝ) :
    isoPressure eps = fun n S ↦ n * isoEnthalpy eps n S - eps n S := by rfl
@[simp] theorem isoPressure_apply (eps : ℝ → ℝ → ℝ) (n S : ℝ) :
    isoPressure eps n S = n * isoEnthalpy eps n S - eps n S := by rfl

/-- Isotropic fluid 4-momentum covector `p_μ = w u_μ` (`main.tex:491`, `\la{19}`). -/
noncomputable def isoMomentum (eps : ℝ → ℝ → ℝ) (S : ℝ) (n : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  isoEnthalpy eps (particleDensity n) S * lowerIndex (fourVelocity n) μ
theorem isoMomentum_def (eps : ℝ → ℝ → ℝ) (S : ℝ) (n : Fin 4 → ℝ) :
    isoMomentum eps S n =
      fun μ ↦ isoEnthalpy eps (particleDensity n) S * lowerIndex (fourVelocity n) μ := by rfl
@[simp] theorem isoMomentum_apply (eps : ℝ → ℝ → ℝ) (S : ℝ) (n : Fin 4 → ℝ) (μ : Fin 4) :
    isoMomentum eps S n μ =
      isoEnthalpy eps (particleDensity n) S * lowerIndex (fourVelocity n) μ := by rfl

/-- Footnote `[F5]` (`main.tex:1146`): in signature `(-, +, +, +)`, `u_0 = -u^0`, so
`-p_0 = w u^0` (rather than `w (-u^0)`). -/
theorem neg_isoMomentum_zero (eps : ℝ → ℝ → ℝ) (S : ℝ) (n : Fin 4 → ℝ) :
    -isoMomentum eps S n 0 = isoEnthalpy eps (particleDensity n) S * fourVelocity n 0 := by
  simp only [isoMomentum_apply, lowerIndex_apply, minkowskiSign_zero]; ring

/-- Normalization `n^μ n_μ = -n^2` (`main.tex:480`) for timelike `n`. -/
theorem minkowskiDot_self_eq_neg_sq {n : Fin 4 → ℝ} (hn : IsTimelikeCurrent n) :
    minkowskiDot n n = -(particleDensity n) ^ 2 := by
  rw [particleDensity_apply, Real.sq_sqrt (le_of_lt ((isTimelikeCurrent_iff n).mp hn))]; ring

/-- Unit timelike normalization `u^μ u_μ = -1` (`main.tex:491`, `\la{19}`). -/
theorem fourVelocity_minkowskiDot_self {n : Fin 4 → ℝ} (hn : IsTimelikeCurrent n) :
    minkowskiDot (fourVelocity n) (fourVelocity n) = -1 := by
  have hden := particleDensity_ne_zero hn
  have hdot := minkowskiDot_self_eq_neg_sq hn
  simp only [minkowskiDot_apply, fourVelocity_apply] at hdot ⊢
  field_simp [hden]; linarith [hdot]

/-- Collinearity `n^μ = n u^μ` (`main.tex:491`, `\la{19}`). -/
theorem current_eq_density_smul_fourVelocity {n : Fin 4 → ℝ} (hn : IsTimelikeCurrent n) :
    n = particleDensity n • fourVelocity n := by
  ext μ; simp only [Pi.smul_apply, smul_eq_mul, fourVelocity_apply]
  exact (mul_div_cancel₀ (n μ) (particleDensity_ne_zero hn)).symm

private lemma pair4_lowerVelocity_self {n : Fin 4 → ℝ} (hn : IsTimelikeCurrent n) :
    pair4 (lowerIndex (fourVelocity n)) n = -particleDensity n := by
  rw [pair4_lowerIndex_left]
  have hcur := current_eq_density_smul_fourVelocity hn
  have hexp : minkowskiDot (fourVelocity n) n =
      particleDensity n * minkowskiDot (fourVelocity n) (fourVelocity n) := by
    conv_lhs => enter [2]; rw [hcur]
    simp only [minkowskiDot_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hexp, fourVelocity_minkowskiDot_self hn]; ring

/-- Euler thermodynamic relation `-P = p_μ n^μ + ε` (`main.tex:566`). -/
theorem neg_pressure_eq_pair4_add_energy (eps : ℝ → ℝ → ℝ) (S : ℝ) {n : Fin 4 → ℝ}
    (hn : IsTimelikeCurrent n) :
    -isoPressure eps (particleDensity n) S =
      pair4 (isoMomentum eps S n) n + eps (particleDensity n) S := by
  have hpair : pair4 (isoMomentum eps S n) n =
      isoEnthalpy eps (particleDensity n) S * pair4 (lowerIndex (fourVelocity n)) n := by
    simp only [pair4_apply, isoMomentum_apply]; ring
  rw [hpair, pair4_lowerVelocity_self hn, isoPressure_apply]; ring

end KinematicsAndEOS

/-! ### Energy differential `(dε)_S = -p_μ dn^μ` and Erratum 5 -/

section EnergyDifferential

/-- Continuous linear functional `dn ↦ pair4 u dn` on `Fin 4 → ℝ`. -/
def pair4CLM (u : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ μ : Fin 4, u μ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ
theorem pair4CLM_def (u : Fin 4 → ℝ) :
    pair4CLM u =
      ∑ μ : Fin 4, u μ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ := by rfl
@[simp] theorem pair4CLM_apply (u dn : Fin 4 → ℝ) : pair4CLM u dn = pair4 u dn := by
  simp only [pair4CLM_def, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    pair4_def]

private lemma hasFDerivAt_neg_minkowskiDot_self (n : Fin 4 → ℝ) :
    HasFDerivAt (fun n' ↦ -minkowskiDot n' n') ((-2 : ℝ) • pair4CLM (lowerIndex n)) n := by
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
  have hterm : ∀ μ : Fin 4, HasFDerivAt
      (fun n' : Fin 4 → ℝ ↦ -(minkowskiSign μ * (n' μ * n' μ)))
      ((-2 * lowerIndex n μ) • P μ) n := fun μ ↦ by
    have hp := hasFDerivAt_apply (𝕜 := ℝ) μ n
    refine ((hp.mul hp).const_mul (minkowskiSign μ)).neg.congr_fderiv ?_
    ext dn; simp only [neg_apply, smul_apply, add_apply, ContinuousLinearMap.proj_apply,
      lowerIndex_apply, smul_eq_mul, P]; ring
  have hfun : (fun n' : Fin 4 → ℝ ↦ -minkowskiDot n' n') =
      fun n' ↦ ∑ μ : Fin 4, -(minkowskiSign μ * (n' μ * n' μ)) := by
    ext n'; rw [minkowskiDot_def, Finset.sum_neg_distrib]
  rw [hfun]
  refine (HasFDerivAt.fun_sum fun μ _ ↦ hterm μ).congr_fderiv ?_
  ext dn; simp only [smul_apply, sum_apply, pair4CLM_apply, pair4_def,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum, P]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- Differential of particle density `dn = -u_μ dn^μ` for a timelike 4-current `n`. -/
theorem hasFDerivAt_particleDensity {n : Fin 4 → ℝ} (hn : IsTimelikeCurrent n) :
    HasFDerivAt particleDensity (-pair4CLM (lowerIndex (fourVelocity n))) n := by
  have hpos : -minkowskiDot n n ≠ 0 := ((isTimelikeCurrent_iff n).mp hn).ne'
  have hden := particleDensity_ne_zero hn
  have hcomp := (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt n (hasFDerivAt_neg_minkowskiDot_self n)
  rw [particleDensity_def]
  refine hcomp.congr_fderiv ?_
  ext dn; simp only [neg_apply, smul_apply, pair4CLM_apply, pair4_def, lowerIndex_apply,
    fourVelocity_apply, smul_eq_mul, ← particleDensity_apply, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ ↦ by field_simp [hden]

theorem fderiv_particleDensity_apply {n : Fin 4 → ℝ} (hn : IsTimelikeCurrent n) (dn : Fin 4 → ℝ) :
    fderiv ℝ particleDensity n dn = -pair4 (lowerIndex (fourVelocity n)) dn := by
  rw [(hasFDerivAt_particleDensity hn).fderiv, neg_apply, pair4CLM_apply]

/-- Sharp repair of Eq. `\la{18}` (`main.tex:483`): at fixed `S`, `(dε)_S = -p_μ dn^μ`. -/
theorem hasFDerivAt_energy_fixed_S {eps : ℝ → ℝ → ℝ} {S : ℝ} {n : Fin 4 → ℝ}
    (hn : IsTimelikeCurrent n)
    (heps : HasDerivAt (fun r ↦ eps r S) (isoEnthalpy eps (particleDensity n) S)
      (particleDensity n)) :
    HasFDerivAt (fun n' ↦ eps (particleDensity n') S) (-pair4CLM (isoMomentum eps S n)) n := by
  refine (heps.comp_hasFDerivAt n (hasFDerivAt_particleDensity hn)).congr_fderiv ?_
  ext dn; simp only [neg_apply, smul_apply, pair4CLM_apply, pair4_def, isoMomentum_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

theorem fderiv_energy_fixed_S_apply {eps : ℝ → ℝ → ℝ} {S : ℝ} {n : Fin 4 → ℝ}
    (hn : IsTimelikeCurrent n)
    (heps : HasDerivAt (fun r ↦ eps r S) (isoEnthalpy eps (particleDensity n) S)
      (particleDensity n))
    (dn : Fin 4 → ℝ) :
    fderiv ℝ (fun n' ↦ eps (particleDensity n') S) n dn = -pair4 (isoMomentum eps S n) dn := by
  rw [(hasFDerivAt_energy_fixed_S hn heps).fderiv, neg_apply, pair4CLM_apply]

/-- **Erratum 5 (`main.tex:483`, `\la{18}`)**: Under metric signature `(-, +, +, +)`, the literal
source identity `(dε)_S = +p_μ dn^μ` fails; e.g. for `ε(n, S) = n`, `n = (2, 0, 0, 0)`, and
`dn = (1, 0, 0, 0)`, `(dε)_S(dn) = 1` whereas `p_μ dn^μ = -1`. -/
theorem erratum_energy_differential_sign :
    ∃ (eps : ℝ → ℝ → ℝ) (S : ℝ) (n dn : Fin 4 → ℝ),
      IsTimelikeCurrent n ∧
      fderiv ℝ (fun n' ↦ eps (particleDensity n') S) n dn = 1 ∧
      pair4 (isoMomentum eps S n) dn = -1 ∧
      fderiv ℝ (fun n' ↦ eps (particleDensity n') S) n dn ≠ pair4 (isoMomentum eps S n) dn := by
  let eps : ℝ → ℝ → ℝ := fun r _ ↦ r
  let n : Fin 4 → ℝ := ![2, 0, 0, 0]; let dn : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hn0 : n 0 = 2 := rfl; have hn1 : n 1 = 0 := rfl
  have hn2 : n 2 = 0 := rfl; have hn3 : n 3 = 0 := rfl
  have hd0 : dn 0 = 1 := rfl; have hd1 : dn 1 = 0 := rfl
  have hd2 : dn 2 = 0 := rfl; have hd3 : dn 3 = 0 := rfl
  have htime : IsTimelikeCurrent n := by
    rw [isTimelikeCurrent_iff, minkowskiDot_apply, hn0, hn1, hn2, hn3]; norm_num
  have hdens : particleDensity n = 2 := by
    rw [particleDensity_apply, minkowskiDot_apply, hn0, hn1, hn2, hn3,
      show -(-(2 * 2) + 0 * 0 + 0 * 0 + 0 * 0 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw : isoEnthalpy eps 2 0 = 1 := by
    rw [isoEnthalpy_apply]; exact (hasDerivAt_id (2 : ℝ)).deriv
  have heps : HasDerivAt (fun r ↦ eps r 0) (isoEnthalpy eps (particleDensity n) 0)
      (particleDensity n) := by rw [hdens, hw]; exact hasDerivAt_id (2 : ℝ)
  have hpair : pair4 (isoMomentum eps 0 n) dn = -1 := by
    simp only [pair4_apply, isoMomentum_apply, lowerIndex_apply, fourVelocity_apply,
      hdens, hw, minkowskiSign_zero, minkowskiSign_one, minkowskiSign_two, minkowskiSign_three,
      hn0, hn1, hn2, hn3, hd0, hd1, hd2, hd3]; norm_num
  have hfderiv : fderiv ℝ (fun n' ↦ eps (particleDensity n') 0) n dn = 1 := by
    rw [fderiv_energy_fixed_S_apply htime heps dn, hpair]; norm_num
  exact ⟨eps, 0, n, dn, htime, hfderiv, hpair, by rw [hfderiv, hpair]; norm_num⟩

end EnergyDifferential

/-! ### Differential of pressure (`\la{21}`, `main.tex:569-570`) -/

section PressureDifferential

private lemma hasFDerivAt_uncurry_of_diff {f : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (a, b)) :
    HasFDerivAt (Function.uncurry f)
      (deriv (fun r ↦ f r b) a • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (fun s ↦ f a s) b • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
  have h1 : deriv (fun r ↦ f r b) a = fderiv ℝ (Function.uncurry f) (a, b) (1, 0) := by
    change deriv (Function.uncurry f ∘ fun r : ℝ ↦ (r, b)) a = _
    exact (hf.hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b))).deriv
  have h2 : deriv (fun s ↦ f a s) b = fderiv ℝ (Function.uncurry f) (a, b) (0, 1) := by
    change deriv (Function.uncurry f ∘ fun s : ℝ ↦ (a, s)) b = _
    exact (hf.hasFDerivAt.comp_hasDerivAt b
      ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))).deriv
  refine hf.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
  have huv : (u, v) = u • (1, 0) + v • (0, 1) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add]
  conv_lhs => rw [huv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← h1, ← h2]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]; ring

private lemma differentiableAt_uncurry_isoEnthalpy {eps : ℝ → ℝ → ℝ} {r₀ s₀ : ℝ}
    (heps : ContDiffAt ℝ 2 (Function.uncurry eps) (r₀, s₀)) :
    DifferentiableAt ℝ (Function.uncurry (isoEnthalpy eps)) (r₀, s₀) := by
  have hcongr : Function.uncurry (isoEnthalpy eps) =ᶠ[𝓝 (r₀, s₀)]
      fun q ↦ fderiv ℝ (Function.uncurry eps) q (1, 0) :=
    (heps.eventually (by norm_num)).mono fun q hq ↦ by
      have hl : HasDerivAt (fun r : ℝ ↦ (r, q.2)) (1, 0) q.1 :=
        (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
      rw [Function.uncurry_apply_pair, isoEnthalpy_apply]
      exact ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.1 hl).deriv
  exact (((heps.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (c := (1, 0)))).congr_of_eventuallyEq hcongr

private lemma partialDeriv_comp_two {f : ℝ → ℝ → ℝ} {r s : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (r x, s x))
    (hr : DifferentiableAt ℝ r x) (hs : DifferentiableAt ℝ s x) (ν : Fin 4) :
    Dynamics.partialDeriv ν (fun y ↦ f (r y) (s y)) x =
      deriv (fun a ↦ f a (s x)) (r x) * Dynamics.partialDeriv ν r x +
        deriv (fun b ↦ f (r x) b) (s x) * Dynamics.partialDeriv ν s x := by
  have hcomp := (hasFDerivAt_uncurry_of_diff hf).comp x (hr.hasFDerivAt.prodMk hs.hasFDerivAt)
  change Dynamics.partialDeriv ν (Function.uncurry f ∘ fun y ↦ (r y, s y)) x = _
  rw [Dynamics.partialDeriv_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    ← Dynamics.partialDeriv_apply]

private lemma differentiableAt_particleDensity_comp {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (hn : DifferentiableAt ℝ nVec x) (htime : IsTimelikeCurrent (nVec x)) :
    DifferentiableAt ℝ (fun y ↦ particleDensity (nVec y)) x :=
  (hasFDerivAt_particleDensity htime).differentiableAt.comp x hn

private lemma differentiableAt_isoEnthalpy_comp {eps : ℝ → ℝ → ℝ}
    {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ} {S : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (heps : ContDiffAt ℝ 2 (Function.uncurry eps) (particleDensity (nVec x), S x))
    (hn : DifferentiableAt ℝ nVec x) (hS : DifferentiableAt ℝ S x)
    (htime : IsTimelikeCurrent (nVec x)) :
    DifferentiableAt ℝ (fun y ↦ isoEnthalpy eps (particleDensity (nVec y)) (S y)) x := by
  change DifferentiableAt ℝ
    (Function.uncurry (isoEnthalpy eps) ∘ fun y ↦ (particleDensity (nVec y), S y)) x
  exact (differentiableAt_uncurry_isoEnthalpy heps).comp x
    ((differentiableAt_particleDensity_comp hn htime).prodMk hS)

private lemma differentiableAt_fourVelocity_comp {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (hn : DifferentiableAt ℝ nVec x) (htime : IsTimelikeCurrent (nVec x))
    (μ : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ fourVelocity (nVec y) μ) x := by
  have hinv := (differentiableAt_particleDensity_comp hn htime).fun_inv
    (particleDensity_ne_zero htime)
  simpa only [fourVelocity_def, div_eq_mul_inv] using (differentiableAt_pi.mp hn μ).fun_mul hinv

private lemma differentiableAt_lowerVelocity_comp {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (hn : DifferentiableAt ℝ nVec x) (htime : IsTimelikeCurrent (nVec x))
    (μ : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ lowerIndex (fourVelocity (nVec y)) μ) x := by
  simpa only [lowerIndex_def] using
    (differentiableAt_fourVelocity_comp hn htime μ).const_mul (minkowskiSign μ)

/-- Differentiability of `y ↦ isoMomentum eps (S y) (nVec y) μ` at `x`. -/
theorem differentiableAt_isoMomentum {eps : ℝ → ℝ → ℝ}
    {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ} {S : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (heps : ContDiffAt ℝ 2 (Function.uncurry eps) (particleDensity (nVec x), S x))
    (hn : DifferentiableAt ℝ nVec x) (hS : DifferentiableAt ℝ S x)
    (htime : IsTimelikeCurrent (nVec x)) (μ : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ isoMomentum eps (S y) (nVec y) μ) x := by
  simpa only [isoMomentum_def] using
    (differentiableAt_isoEnthalpy_comp heps hn hS htime).fun_mul
      (differentiableAt_lowerVelocity_comp hn htime μ)

/-- Differentiability of `y ↦ isoPressure eps (particleDensity (nVec y)) (S y)` at `x`. -/
theorem differentiableAt_isoPressure {eps : ℝ → ℝ → ℝ}
    {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ} {S : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (heps : ContDiffAt ℝ 2 (Function.uncurry eps) (particleDensity (nVec x), S x))
    (hn : DifferentiableAt ℝ nVec x) (hS : DifferentiableAt ℝ S x)
    (htime : IsTimelikeCurrent (nVec x)) :
    DifferentiableAt ℝ (fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)) x := by
  have hr := differentiableAt_particleDensity_comp hn htime
  have hw := differentiableAt_isoEnthalpy_comp heps hn hS htime
  have he : DifferentiableAt ℝ (fun y ↦ eps (particleDensity (nVec y)) (S y)) x := by
    change DifferentiableAt ℝ (Function.uncurry eps ∘ fun y ↦ (particleDensity (nVec y), S y)) x
    exact (heps.differentiableAt (by norm_num)).comp x (hr.prodMk hS)
  have hfn : (fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)) =
      fun y ↦ particleDensity (nVec y) * isoEnthalpy eps (particleDensity (nVec y)) (S y) -
        eps (particleDensity (nVec y)) (S y) := funext fun y ↦ isoPressure_apply ..
  rw [hfn]; exact (hr.fun_mul hw).fun_sub he

private lemma fourVelocity_dot_deriv_eq_zero {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hn : DifferentiableAt ℝ nVec x) (htime : IsTimelikeCurrent (nVec x)) (ν : Fin 4) :
    ∑ μ : Fin 4, fourVelocity (nVec x) μ *
      Dynamics.partialDeriv ν (fun y ↦ lowerIndex (fourVelocity (nVec y)) μ) x = 0 := by
  have hcont : ContinuousAt (fun y ↦ -minkowskiDot (nVec y) (nVec y)) x :=
    (hasFDerivAt_neg_minkowskiDot_self (nVec x)).continuousAt.comp hn.continuousAt
  have hunit_ev : (fun y ↦ minkowskiDot (fourVelocity (nVec y)) (fourVelocity (nVec y))) =ᶠ[𝓝 x]
      fun _ ↦ (-1 : ℝ) :=
    (hcont.eventually (isOpen_Ioi.mem_nhds ((isTimelikeCurrent_iff (nVec x)).mp htime))).mono
      fun _ hy ↦ fourVelocity_minkowskiDot_self hy
  have hpd_zero : Dynamics.partialDeriv ν
      (fun y ↦ minkowskiDot (fourVelocity (nVec y)) (fourVelocity (nVec y))) x = 0 := by
    rw [Dynamics.partialDeriv_congr_eventuallyEq ν hunit_ev, Dynamics.partialDeriv_const]
  have hu := fun μ : Fin 4 ↦ differentiableAt_fourVelocity_comp hn htime μ
  have hfun : (fun y ↦ minkowskiDot (fourVelocity (nVec y)) (fourVelocity (nVec y))) =
      fun y ↦ ∑ μ : Fin 4, minkowskiSign μ * (fourVelocity (nVec y) μ * fourVelocity (nVec y) μ) :=
    funext fun y ↦ minkowskiDot_def _ _
  have hsum : Dynamics.partialDeriv ν
      (fun y ↦ minkowskiDot (fourVelocity (nVec y)) (fourVelocity (nVec y))) x =
      ∑ μ : Fin 4, 2 * (fourVelocity (nVec x) μ *
        Dynamics.partialDeriv ν (fun y ↦ lowerIndex (fourVelocity (nVec y)) μ) x) := by
    rw [hfun, Dynamics.partialDeriv_finset_sum Finset.univ ν
      (f := fun μ y ↦ minkowskiSign μ * (fourVelocity (nVec y) μ * fourVelocity (nVec y) μ))
      (fun μ _ ↦ ((hu μ).fun_mul (hu μ)).const_mul _)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hfn : (fun y ↦ lowerIndex (fourVelocity (nVec y)) μ) =
        fun y ↦ minkowskiSign μ * fourVelocity (nVec y) μ := funext fun y ↦ lowerIndex_apply _ _
    rw [hfn, Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_const_mul,
      Dynamics.partialDeriv_mul ν (hu μ) (hu μ)]; ring
  rw [← Finset.mul_sum] at hsum
  linarith [hsum.symm.trans hpd_zero]

/-- Coordinate pressure differential identity `\la{21}` (`main.tex:569`):
`-∂_ν P - (∂_S ε) ∂_ν S = ∑ μ, n^μ ∂_ν p_μ`. -/
theorem hasFDerivAt_pressure_neg {eps : ℝ → ℝ → ℝ}
    {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ} {S : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (heps : ContDiffAt ℝ 2 (Function.uncurry eps) (particleDensity (nVec x), S x))
    (hn : DifferentiableAt ℝ nVec x) (hS : DifferentiableAt ℝ S x)
    (htime : IsTimelikeCurrent (nVec x)) (ν : Fin 4) :
    -Dynamics.partialDeriv ν (fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)) x -
        deriv (fun s ↦ eps (particleDensity (nVec x)) s) (S x) * Dynamics.partialDeriv ν S x =
      ∑ μ : Fin 4,
        nVec x μ * Dynamics.partialDeriv ν (fun y ↦ isoMomentum eps (S y) (nVec y) μ) x := by
  let r := fun y ↦ particleDensity (nVec y); let w := fun y ↦ isoEnthalpy eps (r y) (S y)
  have hr := differentiableAt_particleDensity_comp hn htime
  have hw := differentiableAt_isoEnthalpy_comp heps hn hS htime
  have he : DifferentiableAt ℝ (fun y ↦ eps (r y) (S y)) x := by
    change DifferentiableAt ℝ (Function.uncurry eps ∘ fun y ↦ (r y, S y)) x
    exact (heps.differentiableAt (by norm_num)).comp x (hr.prodMk hS)
  have hP_pd : Dynamics.partialDeriv ν (fun y ↦ isoPressure eps (r y) (S y)) x =
      r x * Dynamics.partialDeriv ν w x -
        deriv (fun s ↦ eps (r x) s) (S x) * Dynamics.partialDeriv ν S x := by
    have hPfn : (fun y ↦ isoPressure eps (r y) (S y)) = fun y ↦ r y * w y - eps (r y) (S y) :=
      funext fun y ↦ isoPressure_apply _ _ _
    rw [hPfn, Dynamics.partialDeriv_sub ν (hr.fun_mul hw) he, Dynamics.partialDeriv_mul ν hr hw,
      partialDeriv_comp_two (heps.differentiableAt (by norm_num)) hr hS ν, ← isoEnthalpy_apply]
    change Dynamics.partialDeriv ν r x * w x + r x * Dynamics.partialDeriv ν w x -
      (w x * Dynamics.partialDeriv ν r x +
        deriv (fun s ↦ eps (r x) s) (S x) * Dynamics.partialDeriv ν S x) = _
    ring
  have hcur : ∀ μ : Fin 4, nVec x μ = r x * fourVelocity (nVec x) μ := fun μ ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      congrFun (current_eq_density_smul_fourVelocity htime) μ
  have hdot_u : ∑ μ : Fin 4, nVec x μ * lowerIndex (fourVelocity (nVec x)) μ = -r x := by
    rw [← pair4_lowerVelocity_self htime, pair4_def]
    exact Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _
  have hp_sum : ∑ μ : Fin 4, nVec x μ *
      Dynamics.partialDeriv ν (fun y ↦ isoMomentum eps (S y) (nVec y) μ) x =
      -r x * Dynamics.partialDeriv ν w x := by
    calc ∑ μ : Fin 4, nVec x μ *
          Dynamics.partialDeriv ν (fun y ↦ isoMomentum eps (S y) (nVec y) μ) x
        = ∑ μ : Fin 4, ((nVec x μ * lowerIndex (fourVelocity (nVec x)) μ) *
            Dynamics.partialDeriv ν w x + (r x * w x) * (fourVelocity (nVec x) μ *
              Dynamics.partialDeriv ν (fun y ↦ lowerIndex (fourVelocity (nVec y)) μ) x)) := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          have hpm : (fun y ↦ isoMomentum eps (S y) (nVec y) μ) =
              fun y ↦ w y * lowerIndex (fourVelocity (nVec y)) μ :=
            funext fun y ↦ isoMomentum_apply ..
          rw [hpm, Dynamics.partialDeriv_mul ν hw (differentiableAt_lowerVelocity_comp hn htime μ),
            hcur μ]; ring
      _ = -r x * Dynamics.partialDeriv ν w x := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hdot_u, ← Finset.mul_sum,
            fourVelocity_dot_deriv_eq_zero hn htime ν, mul_zero, add_zero]
  rw [hP_pd, hp_sum]; ring

/-- Full directional Fréchet-derivative form of `\la{21}`: `-dP - (∂_S ε) dS = n^μ dp_μ`. -/
theorem fderiv_pressure_neg {eps : ℝ → ℝ → ℝ}
    {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ} {S : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (heps : ContDiffAt ℝ 2 (Function.uncurry eps) (particleDensity (nVec x), S x))
    (hn : DifferentiableAt ℝ nVec x) (hS : DifferentiableAt ℝ S x)
    (htime : IsTimelikeCurrent (nVec x)) (dn : Fin 4 → ℝ) :
    -fderiv ℝ (fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)) x dn -
        isoTemperature eps (particleDensity (nVec x)) (S x) * fderiv ℝ S x dn =
      ∑ μ : Fin 4, nVec x μ * fderiv ℝ (fun y ↦ isoMomentum eps (S y) (nVec y) μ) x dn := by
  have hdn : dn = ∑ ν : Fin 4, dn ν • Pi.single ν (1 : ℝ) := by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hdn]
  conv_rhs => enter [2, μ, 2]; rw [hdn]
  simp only [map_sum, map_smul, smul_eq_mul, ← Dynamics.partialDeriv_apply, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have h21 := congrArg (dn ν * ·) (hasFDerivAt_pressure_neg heps hn hS htime ν)
  rw [← isoTemperature_apply] at h21
  simpa only [mul_sub, mul_neg, Finset.mul_sum, mul_left_comm] using h21

/-- Canonical-momentum splitting (`main.tex:570`, `\la{21}`): when `π = p + ∂Θ` with `Θ ∈ C^2`,
`n^μ ∂_ν p_μ = n^μ ∂_ν π_μ - n^μ ∂_μ (∂_ν Θ)`. -/
theorem canonical_momentum_splitting
    {nVec p π : (Fin 4 → ℝ) → Fin 4 → ℝ} {Θ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hπ : ∀ y μ, π y μ = p y μ + Dynamics.partialDeriv μ Θ y)
    (hp : ∀ μ, DifferentiableAt ℝ (fun y ↦ p y μ) x)
    (hΘ : ContDiffAt ℝ 2 Θ x) (ν : Fin 4) :
    ∑ μ : Fin 4, nVec x μ * Dynamics.partialDeriv ν (fun y ↦ p y μ) x =
      ∑ μ : Fin 4, nVec x μ * Dynamics.partialDeriv ν (fun y ↦ π y μ) x -
        ∑ μ : Fin 4, nVec x μ *
          Dynamics.partialDeriv μ (fun y ↦ Dynamics.partialDeriv ν Θ y) x := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hfn : (fun y ↦ π y μ) = fun y ↦ p y μ + Dynamics.partialDeriv μ Θ y := funext (hπ · μ)
  rw [hfn, Dynamics.partialDeriv_add ν (hp μ) (Dynamics.differentiableAt_partialDeriv hΘ μ),
    Dynamics.partialDeriv_comm hΘ ν μ]; ring

end PressureDifferential

/-! ### Canonical Euler / Lichnerowicz equation and stress-energy divergence -/

section EulerAndStressTensor

/-- **Erratum 6 (`main.tex:573`, `\la{31}`)**: the literal printed term
`∂_ν n^ν` (no sum on `ν`) differs from `div4 n = ∑ μ, ∂_μ n^μ`; e.g. for
`n(x) = ![x 0, -x 1, 0, 0]`, `div4 n x = 0` while `∂_0 n^0 = 1`. -/
theorem erratum_lichnerowicz_index_typo :
    ∃ (n : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (ν : Fin 4),
      div4 n x = 0 ∧ Dynamics.partialDeriv ν (fun y ↦ n y ν) x ≠ div4 n x := by
  let n : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ ![y 0, -y 1, 0, 0]
  have h0 : Dynamics.partialDeriv 0 (fun y ↦ n y 0) 0 = 1 :=
    Dynamics.partialDeriv_coord_self 0 0
  have h1 : Dynamics.partialDeriv 1 (fun y ↦ n y 1) 0 = -1 := by
    change Dynamics.partialDeriv 1 (fun y ↦ -(y 1)) 0 = -1
    rw [Dynamics.partialDeriv_neg, Dynamics.partialDeriv_coord_self]
  have h2 : Dynamics.partialDeriv 2 (fun y ↦ n y 2) 0 = 0 := Dynamics.partialDeriv_const 2 0 0
  have h3 : Dynamics.partialDeriv 3 (fun y ↦ n y 3) 0 = 0 := Dynamics.partialDeriv_const 3 0 0
  have hdiv : div4 n 0 = 0 := by rw [div4_apply, Fin.sum_univ_four, h0, h1, h2, h3]; ring
  exact ⟨n, 0, 0, hdiv, by rw [h0, hdiv]; norm_num⟩

/-- Timelike fluid counterexample to literal `\la{31}` (`main.tex:573`): with `ε(n, S) = n`,
`S = 0`, `n(y) = ![2 + y 0, -y 1, 0, 0]`, `F = 0`, `π = p` at `x = 0, ν = 0`, `div4 n 0 = 0` and
the corrected Euler equation holds (`0 = 0`), while `p_0 ∂_0 n^0 = -1 ≠ 0`. -/
theorem erratum_lichnerowicz_equation_witness :
    ∃ (nVec p : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (ν : Fin 4),
      IsTimelikeCurrent (nVec x) ∧ div4 nVec x = 0 ∧
      (∑ μ : Fin 4, nVec x μ * curl4 p x μ ν + p x ν * div4 nVec x = 0) ∧
      (∑ μ : Fin 4, nVec x μ * curl4 p x μ ν +
        p x ν * Dynamics.partialDeriv ν (fun y ↦ nVec y ν) x ≠ 0) := by
  let eps : ℝ → ℝ → ℝ := fun r _ ↦ r
  let nVec : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ ![2 + y 0, -y 1, 0, 0]
  let p : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ isoMomentum eps 0 (nVec y)
  have h0 : nVec 0 0 = 2 := by
    simp only [nVec, Matrix.cons_val_zero, Pi.zero_apply, add_zero]
  have h1 : nVec 0 1 = 0 := by
    simp only [nVec, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, neg_zero]
  have h2 : nVec 0 2 = 0 := rfl; have h3 : nVec 0 3 = 0 := rfl
  have htime : IsTimelikeCurrent (nVec 0) := by
    rw [isTimelikeCurrent_iff, minkowskiDot_apply, h0, h1, h2, h3]; norm_num
  have hpd0 : Dynamics.partialDeriv 0 (fun y ↦ nVec y 0) 0 = 1 := by
    change Dynamics.partialDeriv 0 (fun y ↦ (2 : ℝ) + y 0) 0 = 1
    rw [Dynamics.partialDeriv_add 0 (differentiableAt_const 2) (differentiableAt_apply 0 0),
      Dynamics.partialDeriv_const, Dynamics.partialDeriv_coord_self, zero_add]
  have hpd1 : Dynamics.partialDeriv 1 (fun y ↦ nVec y 1) 0 = -1 := by
    change Dynamics.partialDeriv 1 (fun y ↦ -(y 1)) 0 = -1
    rw [Dynamics.partialDeriv_neg, Dynamics.partialDeriv_coord_self]
  have hpd2 : Dynamics.partialDeriv 2 (fun y ↦ nVec y 2) 0 = 0 := Dynamics.partialDeriv_const 2 0 0
  have hpd3 : Dynamics.partialDeriv 3 (fun y ↦ nVec y 3) 0 = 0 := Dynamics.partialDeriv_const 3 0 0
  have hdiv : div4 nVec 0 = 0 := by rw [div4_apply, Fin.sum_univ_four, hpd0, hpd1, hpd2, hpd3]; ring
  have hcurl : ∑ μ : Fin 4, nVec 0 μ * curl4 p 0 μ 0 = 0 := by
    rw [Fin.sum_univ_four, curl4_diag, h1, h2, h3]; ring
  have hp0 : p 0 0 = -1 := by
    have hdens : particleDensity (nVec 0) = 2 := by
      rw [particleDensity_apply, minkowskiDot_apply, h0, h1, h2, h3]
      rw [show -(-(2 * 2) + 0 * 0 + 0 * 0 + 0 * 0 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hw : isoEnthalpy eps 2 0 = 1 := by
      rw [isoEnthalpy_apply]; exact (hasDerivAt_id (2 : ℝ)).deriv
    rw [show p 0 0 = isoMomentum eps 0 (nVec 0) 0 from rfl, isoMomentum_apply, hdens, hw,
      lowerIndex_apply, fourVelocity_apply, hdens, h0, minkowskiSign_zero]; norm_num
  exact ⟨nVec, p, 0, 0, htime, hdiv,
    by rw [hcurl, hdiv, mul_zero, add_zero], by rw [hcurl, hp0, hpd0]; norm_num⟩

/-- Adding a `C^2` gradient `∂Θ` leaves `curl4` invariant. -/
theorem curl4_add_grad {p π : (Fin 4 → ℝ) → Fin 4 → ℝ} {Θ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hπ : ∀ y μ, π y μ = p y μ + Dynamics.partialDeriv μ Θ y)
    (hp : ∀ μ, DifferentiableAt ℝ (fun y ↦ p y μ) x) (hΘ : ContDiffAt ℝ 2 Θ x) (μ ν : Fin 4) :
    curl4 π x μ ν = curl4 p x μ ν := by
  have h1 : (fun y ↦ π y ν) = fun y ↦ p y ν + Dynamics.partialDeriv ν Θ y := funext fun y ↦ hπ y ν
  have h2 : (fun y ↦ π y μ) = fun y ↦ p y μ + Dynamics.partialDeriv μ Θ y := funext fun y ↦ hπ y μ
  rw [curl4_apply, h1, h2,
    Dynamics.partialDeriv_add μ (hp ν) (Dynamics.differentiableAt_partialDeriv hΘ ν),
    Dynamics.partialDeriv_add ν (hp μ) (Dynamics.differentiableAt_partialDeriv hΘ μ),
    Dynamics.partialDeriv_comm hΘ μ ν, curl4_apply]; ring

/-- Adding a `C^2` gradient `∂Θ` leaves `vorticityTensor` invariant. -/
theorem vorticityTensor_add_grad {p π : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {Θ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hπ : ∀ y μ, π y μ = p y μ + Dynamics.partialDeriv μ Θ y)
    (hp : ∀ μ, DifferentiableAt ℝ (fun y ↦ p y μ) x) (hΘ : ContDiffAt ℝ 2 Θ x) (μ ν : Fin 4) :
    vorticityTensor π F x μ ν = vorticityTensor p F x μ ν := by
  rw [vorticityTensor_apply, vorticityTensor_apply, curl4_add_grad hπ hp hΘ μ ν]

/-- **Canonical Euler / stress-energy divergence identity (`\la{46}` ↔ `\la{47}`,
`main.tex:703-709`)**: given `-∂_ν P - dEps_n = n^μ ∂_ν p_μ` (`\la{21}`),
`∂_μ T^μ_ν - F_{νλ} n^λ = n^μ Ω_{μν} + p_ν (∂_μ n^μ) - dEps_n`. -/
theorem canonical_euler_equiv_stress_divergence
    {n p : (Fin 4 → ℝ) → Fin 4 → ℝ} {P : (Fin 4 → ℝ) → ℝ}
    {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ} {ν : Fin 4} {dEps_n : ℝ}
    (hn : ∀ μ, DifferentiableAt ℝ (fun y ↦ n y μ) x)
    (hp : ∀ μ, DifferentiableAt ℝ (fun y ↦ p y μ) x) (hP : DifferentiableAt ℝ P x)
    (hF : ∀ μ lam, F x μ lam = -F x lam μ)
    (h21 : -Dynamics.partialDeriv ν P x - dEps_n =
      ∑ μ : Fin 4, n x μ * Dynamics.partialDeriv ν (fun y ↦ p y μ) x) :
    tensorDiv4 (stressTensor n p P) x ν - ∑ lam : Fin 4, F x ν lam * n x lam =
      ∑ μ : Fin 4, n x μ * vorticityTensor p F x μ ν + p x ν * div4 n x - dEps_n := by
  have hT : tensorDiv4 (stressTensor n p P) x ν = p x ν * div4 n x +
      (∑ μ : Fin 4, n x μ * Dynamics.partialDeriv μ (fun y ↦ p y ν) x) +
      Dynamics.partialDeriv ν P x := by
    rw [tensorDiv4_apply]
    have hterm : ∀ μ : Fin 4, Dynamics.partialDeriv μ (fun y ↦ stressTensor n p P y μ ν) x =
        Dynamics.partialDeriv μ (fun y ↦ n y μ) x * p x ν +
          n x μ * Dynamics.partialDeriv μ (fun y ↦ p y ν) x +
          (if μ = ν then Dynamics.partialDeriv ν P x else 0) := fun μ ↦ by
      have hfn : (fun y ↦ stressTensor n p P y μ ν) =
          fun y ↦ n y μ * p y ν + (if μ = ν then P y else 0) := funext fun y ↦ stressTensor_apply ..
      rw [hfn]
      by_cases hμν : μ = ν
      · subst hμν; simp only [↓reduceIte]
        rw [Dynamics.partialDeriv_add μ ((hn μ).fun_mul (hp μ)) hP,
          Dynamics.partialDeriv_mul μ (hn μ) (hp μ)]
      · simp only [hμν, ↓reduceIte]
        rw [Dynamics.partialDeriv_add μ ((hn μ).fun_mul (hp ν)) (differentiableAt_const 0),
          Dynamics.partialDeriv_mul μ (hn μ) (hp ν), Dynamics.partialDeriv_const, add_zero]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [div4_apply, Finset.mul_sum]; simp_rw [mul_comm (p x ν)]
  have hvort : ∑ μ : Fin 4, n x μ * vorticityTensor p F x μ ν =
      (∑ μ : Fin 4, n x μ * Dynamics.partialDeriv μ (fun y ↦ p y ν) x) -
        (∑ μ : Fin 4, n x μ * Dynamics.partialDeriv ν (fun y ↦ p y μ) x) -
        ∑ lam : Fin 4, F x ν lam * n x lam := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [vorticityTensor_apply, curl4_apply, hF μ ν]; ring
  linarith [hT, hvort, h21]

/-- Equivalence between canonical Euler equation `\la{46}` and stress-energy divergence law
`\la{47}` (`main.tex:703-709`). -/
theorem canonical_euler_iff_stress_divergence
    {n p : (Fin 4 → ℝ) → Fin 4 → ℝ} {P : (Fin 4 → ℝ) → ℝ}
    {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ} {ν : Fin 4} {dEps_n : ℝ}
    (hn : ∀ μ, DifferentiableAt ℝ (fun y ↦ n y μ) x)
    (hp : ∀ μ, DifferentiableAt ℝ (fun y ↦ p y μ) x) (hP : DifferentiableAt ℝ P x)
    (hF : ∀ μ lam, F x μ lam = -F x lam μ)
    (h21 : -Dynamics.partialDeriv ν P x - dEps_n =
      ∑ μ : Fin 4, n x μ * Dynamics.partialDeriv ν (fun y ↦ p y μ) x) :
    (∑ μ : Fin 4, n x μ * vorticityTensor p F x μ ν + p x ν * div4 n x = dEps_n) ↔
      tensorDiv4 (stressTensor n p P) x ν = ∑ lam : Fin 4, F x ν lam * n x lam := by
  have hid := canonical_euler_equiv_stress_divergence hn hp hP hF h21
  constructor <;> intro h <;> linarith

/-- Thermodynamic specialization of `canonical_euler_iff_stress_divergence`
(`\la{46} ↔ \la{47}`). -/
theorem thermo_euler_equiv_stress_divergence {eps : ℝ → ℝ → ℝ}
    {nVec : (Fin 4 → ℝ) → Fin 4 → ℝ} {S : (Fin 4 → ℝ) → ℝ}
    {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ} {ν : Fin 4}
    (heps : ContDiffAt ℝ 2 (Function.uncurry eps) (particleDensity (nVec x), S x))
    (hn : DifferentiableAt ℝ nVec x) (hS : DifferentiableAt ℝ S x)
    (htime : IsTimelikeCurrent (nVec x)) (hF : ∀ μ lam, F x μ lam = -F x lam μ) :
    (∑ μ : Fin 4, nVec x μ *
        vorticityTensor (fun y ↦ isoMomentum eps (S y) (nVec y)) F x μ ν +
        isoMomentum eps (S x) (nVec x) ν * div4 nVec x =
          isoTemperature eps (particleDensity (nVec x)) (S x) * Dynamics.partialDeriv ν S x) ↔
      tensorDiv4
        (stressTensor nVec (fun y ↦ isoMomentum eps (S y) (nVec y))
          (fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y))) x ν =
        ∑ lam : Fin 4, F x ν lam * nVec x lam := by
  have h21 := hasFDerivAt_pressure_neg heps hn hS htime ν
  rw [← isoTemperature_apply] at h21
  exact canonical_euler_iff_stress_divergence
    (fun μ ↦ differentiableAt_pi.mp hn μ)
    (fun μ ↦ differentiableAt_isoMomentum heps hn hS htime μ)
    (differentiableAt_isoPressure heps hn hS htime) hF h21

/-- Perfect-fluid canonical Euler / stress-energy equivalence (`\la{31}` ↔ `\la{47}`,
`main.tex:573-576`) when `div4 n = 0` and `π = p + ∂Θ` with `Θ ∈ C^2`. -/
theorem perfect_fluid_euler_equiv_stress
    {n p π : (Fin 4 → ℝ) → Fin 4 → ℝ} {P Θ : (Fin 4 → ℝ) → ℝ}
    {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ} {ν : Fin 4} {dEps_n : ℝ}
    (hn : ∀ μ, DifferentiableAt ℝ (fun y ↦ n y μ) x)
    (hp : ∀ μ, DifferentiableAt ℝ (fun y ↦ p y μ) x) (hP : DifferentiableAt ℝ P x)
    (hF : ∀ μ lam, F x μ lam = -F x lam μ)
    (h21 : -Dynamics.partialDeriv ν P x - dEps_n =
      ∑ μ : Fin 4, n x μ * Dynamics.partialDeriv ν (fun y ↦ p y μ) x)
    (hdiv : div4 n x = 0) (hπ : ∀ y μ, π y μ = p y μ + Dynamics.partialDeriv μ Θ y)
    (hΘ : ContDiffAt ℝ 2 Θ x) :
    (∑ μ : Fin 4, n x μ * vorticityTensor π F x μ ν + π x ν * div4 n x = dEps_n) ↔
      tensorDiv4 (stressTensor n p P) x ν = ∑ lam : Fin 4, F x ν lam * n x lam := by
  have hv : ∑ μ : Fin 4, n x μ * vorticityTensor π F x μ ν =
      ∑ μ : Fin 4, n x μ * vorticityTensor p F x μ ν :=
    Finset.sum_congr rfl fun μ _ ↦ by rw [vorticityTensor_add_grad hπ hp hΘ μ ν]
  rw [← canonical_euler_iff_stress_divergence hn hp hP hF h21, hv, hdiv, mul_zero, mul_zero]

/-- Zero-field specialization of `perfect_fluid_euler_equiv_stress` matching Eq. `\la{T}`
(`main.tex:199`): `∂_μ T^μ_ν = 0`. -/
theorem perfect_fluid_euler_equiv_stress_zeroF
    {n p π : (Fin 4 → ℝ) → Fin 4 → ℝ} {P Θ : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} {ν : Fin 4} {dEps_n : ℝ}
    (hn : ∀ μ, DifferentiableAt ℝ (fun y ↦ n y μ) x)
    (hp : ∀ μ, DifferentiableAt ℝ (fun y ↦ p y μ) x) (hP : DifferentiableAt ℝ P x)
    (h21 : -Dynamics.partialDeriv ν P x - dEps_n =
      ∑ μ : Fin 4, n x μ * Dynamics.partialDeriv ν (fun y ↦ p y μ) x)
    (hdiv : div4 n x = 0) (hπ : ∀ y μ, π y μ = p y μ + Dynamics.partialDeriv μ Θ y)
    (hΘ : ContDiffAt ℝ 2 Θ x) :
    (∑ μ : Fin 4, n x μ * curl4 π x μ ν + π x ν * div4 n x = dEps_n) ↔
      tensorDiv4 (stressTensor n p P) x ν = 0 := by
  have hzeroF : ∀ μ lam : Fin 4, (0 : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) x μ lam = -0 :=
    fun _ _ ↦ neg_zero.symm
  simpa only [vorticityTensor_apply, Pi.zero_apply, add_zero, zero_mul, Finset.sum_const_zero]
    using perfect_fluid_euler_equiv_stress (F := 0) hn hp hP hzeroF h21 hdiv hπ hΘ

/-- Non-vacuity witness: a non-degenerate baroclinic, rotational, timelike fluid satisfying all
thermodynamic hypotheses jointly (`eps r s = r^2 + s`, `nVec y = ![2 + y 1, y 0, 0, 0]`,
`S y = y 2` at `x = 0`), with `∂_2 S ≠ 0`, `curl4 p 0 0 1 = 4 ≠ 0`, and `\la{21}` holding. -/
theorem thermo_fluid_nonvacuous :
    ∃ (eps : ℝ → ℝ → ℝ) (nVec : (Fin 4 → ℝ) → Fin 4 → ℝ) (S : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ),
      IsTimelikeCurrent (nVec x) ∧
      ContDiffAt ℝ 2 (Function.uncurry eps) (particleDensity (nVec x), S x) ∧
      Dynamics.partialDeriv 2 S x ≠ 0 ∧
      curl4 (fun y ↦ isoMomentum eps (S y) (nVec y)) x 0 1 ≠ 0 ∧
      (∀ ν, -Dynamics.partialDeriv ν
          (fun y ↦ isoPressure eps (particleDensity (nVec y)) (S y)) x -
            isoTemperature eps (particleDensity (nVec x)) (S x) * Dynamics.partialDeriv ν S x =
          ∑ μ : Fin 4, nVec x μ *
            Dynamics.partialDeriv ν (fun y ↦ isoMomentum eps (S y) (nVec y) μ) x) := by
  let eps : ℝ → ℝ → ℝ := fun r s ↦ r ^ 2 + s
  let nVec : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ ![2 + y 1, y 0, 0, 0]
  let S : (Fin 4 → ℝ) → ℝ := fun y ↦ y 2; let x : Fin 4 → ℝ := 0
  have h0 : nVec x 0 = 2 := by simp only [nVec, x, Matrix.cons_val_zero, Pi.zero_apply, add_zero]
  have h1 : nVec x 1 = 0 := rfl; have h2 : nVec x 2 = 0 := rfl; have h3 : nVec x 3 = 0 := rfl
  have htime : IsTimelikeCurrent (nVec x) := by
    rw [isTimelikeCurrent_iff, minkowskiDot_apply, h0, h1, h2, h3]; norm_num
  have heps : ContDiffAt ℝ 2 (Function.uncurry eps) (particleDensity (nVec x), S x) := by
    change ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2) _
    exact ((contDiff_fst.pow 2).add contDiff_snd).contDiffAt
  have hn : DifferentiableAt ℝ nVec x := differentiableAt_pi.mpr fun μ ↦ by
    fin_cases μ <;> first
      | exact (differentiableAt_const 2).add (differentiableAt_apply 1 x)
      | exact differentiableAt_apply 0 x | exact differentiableAt_const 0
  have hS : DifferentiableAt ℝ S x := differentiableAt_apply 2 x
  have hp_form : ∀ᶠ y in 𝓝 x, ∀ μ : Fin 4,
      isoMomentum eps (S y) (nVec y) μ = 2 * lowerIndex (nVec y) μ := by
    have hcont : ContinuousAt (fun y ↦ -minkowskiDot (nVec y) (nVec y)) x :=
      (hasFDerivAt_neg_minkowskiDot_self (nVec x)).continuousAt.comp hn.continuousAt
    refine (hcont.eventually (isOpen_Ioi.mem_nhds ((isTimelikeCurrent_iff (nVec x)).mp htime))).mono
      fun y hy μ ↦ ?_
    have hw : isoEnthalpy eps (particleDensity (nVec y)) (S y) = 2 * particleDensity (nVec y) := by
      rw [isoEnthalpy_apply]
      change deriv (fun r : ℝ ↦ r ^ 2 + S y) (particleDensity (nVec y)) = _
      have hd := (hasDerivAt_pow 2 (particleDensity (nVec y))).add_const (S y)
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hd.deriv
    have hden := particleDensity_ne_zero hy
    rw [isoMomentum_apply, hw, lowerIndex_apply, lowerIndex_apply, fourVelocity_apply]
    field_simp [hden]
  have hcurl : curl4 (fun y ↦ isoMomentum eps (S y) (nVec y)) x 0 1 ≠ 0 := by
    have hp0 : (fun y ↦ isoMomentum eps (S y) (nVec y) 0) =ᶠ[𝓝 x] fun y ↦ -(2 * (2 + y 1)) :=
      hp_form.mono fun y hy ↦ by
        dsimp only; rw [hy 0, lowerIndex_apply, minkowskiSign_zero]
        change (2 : ℝ) * (-1 * (2 + y 1)) = _; ring
    have hp1 : (fun y ↦ isoMomentum eps (S y) (nVec y) 1) =ᶠ[𝓝 x] fun y ↦ 2 * y 0 :=
      hp_form.mono fun y hy ↦ by
        dsimp only; rw [hy 1, lowerIndex_apply, minkowskiSign_one]
        change (2 : ℝ) * (1 * y 0) = _; ring
    have hd01 : Dynamics.partialDeriv 0 (fun y ↦ isoMomentum eps (S y) (nVec y) 1) x = 2 := by
      rw [Dynamics.partialDeriv_congr_eventuallyEq 0 hp1, Dynamics.partialDeriv_const_mul,
        Dynamics.partialDeriv_coord_self, mul_one]
    have hd10 : Dynamics.partialDeriv 1 (fun y ↦ isoMomentum eps (S y) (nVec y) 0) x = -2 := by
      rw [Dynamics.partialDeriv_congr_eventuallyEq 1 hp0, Dynamics.partialDeriv_neg,
        Dynamics.partialDeriv_const_mul,
        Dynamics.partialDeriv_add 1 (differentiableAt_const 2) (differentiableAt_apply 1 x),
        Dynamics.partialDeriv_const, Dynamics.partialDeriv_coord_self, zero_add, mul_one]
    rw [curl4_apply, hd01, hd10]; norm_num
  refine ⟨eps, nVec, S, x, htime, heps, ?_, hcurl, fun ν ↦ ?_⟩
  · rw [Dynamics.partialDeriv_coord_self 2 x]; norm_num
  · rw [isoTemperature_apply]; exact hasFDerivAt_pressure_neg heps hn hS htime ν

end EulerAndStressTensor

end Papers.arxiv_2403_19909
