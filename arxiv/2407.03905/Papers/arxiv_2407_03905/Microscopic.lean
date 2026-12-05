module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia S. Brennan, Alain Goriely, "A
   network aggregation model for the dynamics and treatment of neurodegenerative diseases at the
   brain scale", arXiv:2407.03905 (v1), https://arxiv.org/abs/2407.03905v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03905.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Microscopic Aggregation Model, Moment Closure, and Halftime Linearization

Formalization of Section 2.1 of Georgia S. Brennan and Alain Goriely, *A network aggregation
model for the dynamics and treatment of neurodegenerative diseases at the brain scale*
(`arXiv:2407.03905v1`), under standard Lean axioms.

## Main declarations

- **Moment closure and mass conservation**: `vitro_moment_closure`, `vitro_mass_conservation`,
  `vitro_mass_conservation_unseeded`.
- **Linearized two-moment ODE**: `vitroMoment_hasFDerivAt_zero`, `vitroLinearP`, `vitroLinearM`,
  `vitroLinearDomM`, `vitroLinear_explicit_sol`, `vitroLinear_sol_unique`,
  `vitroLinear_eq_explicit`, `vitroLinear_dom_asymptotic`, `vitroLinear_dom_diff_tendsto_zero`.
- **Analytical halftime and approximation**: `tauLin_eq_half_m0`, `vitroLinearDomM_tauLin`,
  `tauLin_strictAnti_kN`, `tauLin_rate_scaling`, `tauLinApprox_rate_scaling`,
  `tauLinApprox_eq_product`, `tauLinApprox_strictAnti_kN`, `tauLinApprox_strictAnti_kPlus`,
  `tauLinApprox_strictAnti_k2`, `tauLin_lt_mul_tauLinApprox`, `tauLinApprox_comparison`.

## Source correspondence

Corresponds to `drug_model_paper.tex` (`arXiv:2407.03905v1`),
Section 2.1 (`\eqref{eq:vitro1}`, `\eqref{PP1}`–`\eqref{m}`, `\eqref{M1}`, `\eqref{taulin}`,
`\eqref{taulin2}`).
-/

public section

namespace Papers.arxiv_2407_03905

/-! ### Moment Closure and Mass Conservation -/

private theorem summable_shifted_of_weighted {f : ℕ → ℝ}
    (hf : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * f (k + 2))) :
    Summable (fun k : ℕ ↦ f (k + 2)) := by
  refine Summable.of_norm_bounded hf.norm fun k ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    show |((k + 2 : ℕ) : ℝ)| = ((k + 2 : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (by omega : 1 ≤ k + 2))

/-- Moment closure deriving the repaired closed `(P, M, m)` moment ODE system
`\eqref{PP1}`–`\eqref{m}` from the infinite microscopic master system `\eqref{eq:vitro1}`
under weighted summability and local uniform domination of size-weighted derivatives. -/
theorem vitro_moment_closure {kN k2 Km kPlus : ℝ} {m : ℝ → ℝ} {p : ℝ → ℕ → ℝ}
    (hsol : IsVitroMicroSol kN k2 Km kPlus m p)
    (hm_sum : ∀ t : ℝ, Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t (k + 2)))
    (hbound : ∀ t₀ : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ t ∈ Set.Ioo (t₀ - r) (t₀ + r), ∀ k : ℕ,
        |((k + 2 : ℕ) : ℝ) * deriv (fun s ↦ p s (k + 2)) t| ≤ u k) :
    IsVitroMomentSol kN k2 Km kPlus m (fun t ↦ aggNumber (p t)) (fun t ↦ aggMass (p t)) := by
  classical
  rw [isVitroMicroSol_def] at hsol; rw [isVitroMomentSol_def]
  let dp : ℕ → ℝ → ℝ := fun k t ↦
    if k = 0 then
      kN - 2 * kPlus * m t * p t 2 + k2 * satFactor Km (m t) * m t ^ 2 * aggMass (p t)
    else 2 * kPlus * m t * (p t (k + 1) - p t (k + 2))
  have hdp_hasDeriv : ∀ k t, HasDerivAt (fun s ↦ p s (k + 2)) (dp k t) t := fun k t ↦ by
    rcases k with _ | k
    · simpa [dp] using (hsol t).2.1
    · simpa [dp] using (hsol t).2.2 (k + 3) (by omega)
  have hdp_eq : ∀ k t, dp k t = deriv (fun s ↦ p s (k + 2)) t :=
    fun k t ↦ ((hdp_hasDeriv k t).deriv).symm
  intro t₀
  rcases hbound t₀ with ⟨r, hr, u, hu, hle⟩
  have ht0 : t₀ ∈ Set.Ioo (t₀ - r) (t₀ + r) := ⟨by linarith, by linarith⟩
  have hp_sum : ∀ t, Summable (fun k : ℕ ↦ p t (k + 2)) :=
    fun t ↦ summable_shifted_of_weighted (hm_sum t)
  have hdp_bound : ∀ k t, t ∈ Set.Ioo (t₀ - r) (t₀ + r) → ‖dp k t‖ ≤ u k := fun k t ht ↦ by
    rw [Real.norm_eq_abs, hdp_eq]
    have hpos : |((k + 2 : ℕ) : ℝ)| = ((k + 2 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    calc |deriv (fun s ↦ p s (k + 2)) t|
        ≤ ((k + 2 : ℕ) : ℝ) * |deriv (fun s ↦ p s (k + 2)) t| :=
          le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (by omega : 1 ≤ k + 2))
      _ = |((k + 2 : ℕ) : ℝ) * deriv (fun s ↦ p s (k + 2)) t| := by rw [abs_mul, hpos]
      _ ≤ u k := hle t ht k
  have hmdp_bound : ∀ k t, t ∈ Set.Ioo (t₀ - r) (t₀ + r) →
      ‖((k + 2 : ℕ) : ℝ) * dp k t‖ ≤ u k := fun k t ht ↦ by
    rw [Real.norm_eq_abs, hdp_eq]; exact hle t ht k
  have hP_deriv : HasDerivAt (fun t ↦ aggNumber (p t)) (∑' k : ℕ, dp k t₀) t₀ := by
    simp_rw [aggNumber_def]
    exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun k t _ ↦ hdp_hasDeriv k t) hdp_bound ht0 (hp_sum t₀) ht0
  have hM_deriv :
      HasDerivAt (fun t ↦ aggMass (p t)) (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * dp k t₀) t₀ := by
    simp_rw [aggMass_def]
    exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun k t _ ↦ (hdp_hasDeriv k t).const_mul _) hmdp_bound ht0 (hm_sum t₀) ht0
  have hdp_sum := Summable.of_norm_bounded hu fun k ↦ hdp_bound k t₀ ht0
  have hmdp_sum := Summable.of_norm_bounded hu fun k ↦ hmdp_bound k t₀ ht0
  have hp_shift := (summable_nat_add_iff 1).2 (hp_sum t₀)
  have hm_shift := (summable_nat_add_iff 1).2 (hm_sum t₀)
  have hP_rhs : ∑' k : ℕ, dp k t₀ =
      kN + k2 * satFactor Km (m t₀) * m t₀ ^ 2 * aggMass (p t₀) := by
    rw [hdp_sum.tsum_eq_zero_add,
      show (fun j : ℕ ↦ dp (j + 1) t₀) =
        fun j : ℕ ↦ 2 * kPlus * m t₀ * (p t₀ (j + 2) - p t₀ (j + 3)) by ext j; simp [dp],
      tsum_mul_left, (hp_sum t₀).tsum_sub hp_shift,
      show (∑' j : ℕ, p t₀ (j + 2)) - ∑' j : ℕ, p t₀ (j + 3) = p t₀ 2 by
        rw [(hp_sum t₀).tsum_eq_zero_add]; ring]
    simp only [dp, ↓reduceIte]; ring
  have hM_rhs : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * dp k t₀ =
      2 * kN + 2 * kPlus * m t₀ * aggNumber (p t₀) +
        2 * k2 * satFactor Km (m t₀) * m t₀ ^ 2 * aggMass (p t₀) := by
    rw [hmdp_sum.tsum_eq_zero_add,
      show (fun j : ℕ ↦ ((j + 1 + 2 : ℕ) : ℝ) * dp (j + 1) t₀) = fun j : ℕ ↦ 2 * kPlus * m t₀ *
        ((((j + 2 : ℕ) : ℝ) * p t₀ (j + 2) - ((j + 3 : ℕ) : ℝ) * p t₀ (j + 3)) +
          p t₀ (j + 2)) by
        ext j; simp only [dp, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        push_cast; ring,
      tsum_mul_left, ((hm_sum t₀).sub hm_shift).tsum_add (hp_sum t₀),
      (hm_sum t₀).tsum_sub hm_shift, (hm_sum t₀).tsum_eq_zero_add, aggNumber_def]
    simp only [dp, ↓reduceIte]; push_cast; ring
  exact ⟨hP_rhs ▸ hP_deriv, hM_rhs ▸ hM_deriv, (hsol t₀).1⟩

/-- Total mass conservation `m(t) + M(t) = m(0) + M(0)` for any solution of the closed
microscopic moment system `\eqref{PP1}`–`\eqref{m}`. -/
theorem vitro_mass_conservation {kN k2 Km kPlus : ℝ} {m P M : ℝ → ℝ}
    (hsol : IsVitroMomentSol kN k2 Km kPlus m P M) (t : ℝ) : m t + M t = m 0 + M 0 := by
  rw [isVitroMomentSol_def] at hsol
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ ↦ m τ + M τ) 0 s := fun s ↦ by
    convert (hsol s).2.2.add (hsol s).2.1 using 1; ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Unseeded mass conservation `m(t) + M(t) = m_0` when `m(0) = m_0` and `M(0) = 0`. -/
theorem vitro_mass_conservation_unseeded {kN k2 Km kPlus m0 : ℝ} {m P M : ℝ → ℝ}
    (hsol : IsVitroMomentSol kN k2 Km kPlus m P M) (hm0 : m 0 = m0) (hM0 : M 0 = 0)
    (t : ℝ) : m t + M t = m0 := by
  rw [vitro_mass_conservation hsol t, hm0, hM0, add_zero]

/-! ### Linearized Two-Moment ODE System -/

/-- Exact Jacobian derivation of `\eqref{M1}` from the repaired closed moment system
`IsVitroMomentSol` under mass conservation `m = m₀ - M`: the Fréchet derivative at `(P, M) = (0, 0)`
equals `(dP, dM) ↦ (a * dM, (b - a) * dP + 2 * a * dM)` with
`a = k2 * m0^2 * Km / (Km + m0^2)` and `b = 2 * m0 * kPlus + a`. -/
theorem vitroMoment_hasFDerivAt_zero {kN k2 Km kPlus m0 : ℝ} (hKm : 0 < Km) :
    let a := k2 * m0 ^ 2 * Km / (Km + m0 ^ 2)
    let b := 2 * m0 * kPlus + a
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    HasFDerivAt
      (fun v : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
        if i = 0 then
          kN + k2 * satFactor Km (m0 - v 1) * (m0 - v 1) ^ 2 * v 1
        else
          2 * kN + 2 * kPlus * (m0 - v 1) * v 0 +
            2 * k2 * satFactor Km (m0 - v 1) * (m0 - v 1) ^ 2 * v 1)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then a • p1 else (b - a) • p0 + (2 * a) • p1) 0 := by
  intro a b p0 p1
  have hden : Km + (m0 - 0) ^ 2 ≠ 0 := by positivity
  have hg : HasDerivAt (fun x : ℝ ↦ satFactor Km (m0 - x) * (m0 - x) ^ 2)
      (deriv (fun x : ℝ ↦ satFactor Km (m0 - x) * (m0 - x) ^ 2) 0) 0 := by
    have hd_sub : HasDerivAt (fun x : ℝ ↦ m0 - x) (-1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_sub m0
    have hd_sq : HasDerivAt (fun x : ℝ ↦ (m0 - x) ^ 2) ((2 : ℝ) * (m0 - 0) ^ (2 - 1) * (-1)) 0 :=
      hd_sub.pow 2
    have hd_den : HasDerivAt (fun x : ℝ ↦ Km + (m0 - x) ^ 2)
        ((2 : ℝ) * (m0 - 0) ^ (2 - 1) * (-1)) 0 :=
      hd_sq.const_add Km
    have hd_sat := (hasDerivAt_const (0 : ℝ) Km).div hd_den hden
    have hd_prod := hd_sat.fun_mul hd_sq
    have hfun : (fun x : ℝ ↦ (Km / (Km + (m0 - x) ^ 2)) * ((m0 - x) ^ 2)) =
        fun x ↦ satFactor Km (m0 - x) * (m0 - x) ^ 2 := by
      ext x; simp [satFactor_def]
    exact (hfun ▸ hd_prod).differentiableAt.hasDerivAt
  have hsat_val : HasDerivAt (fun x : ℝ ↦ satFactor Km (m0 - x) * (m0 - x) ^ 2 * x)
      (satFactor Km m0 * m0 ^ 2) 0 := by
    refine (hg.fun_mul (hasDerivAt_id (0 : ℝ))).congr_deriv ?_
    simp
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ (satFactor Km m0 * m0 ^ 2) ∘SL p1 =
      (satFactor Km m0 * m0 ^ 2) • p1 := by
    ext v; simp [p1, mul_comm]
  have hsat1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ satFactor Km (m0 - v 1) * (m0 - v 1) ^ 2 * v 1)
      ((satFactor Km m0 * m0 ^ 2) • p1) 0 := by
    rw [← hclm]
    exact hsat_val.hasFDerivAt.comp 0 p1.hasFDerivAt
  have ha_eq : k2 * (satFactor Km m0 * m0 ^ 2) = a := by
    rw [satFactor_def]; dsimp [a]; ring
  have h0_deriv : HasFDerivAt
      (fun v : Fin 2 → ℝ ↦ kN + k2 * satFactor Km (m0 - v 1) * (m0 - v 1) ^ 2 * v 1)
      (a • p1) 0 := by
    have hf : (fun v : Fin 2 → ℝ ↦ kN + k2 * satFactor Km (m0 - v 1) * (m0 - v 1) ^ 2 * v 1) =
        fun v ↦ kN + k2 * (satFactor Km (m0 - v 1) * (m0 - v 1) ^ 2 * v 1) := by
      ext v; ring
    have hd := ((hsat1.const_smul k2).const_add kN)
    rw [smul_smul, ha_eq] at hd
    exact hf ▸ hd
  have hlin_mul : HasFDerivAt (fun v : Fin 2 → ℝ ↦ 2 * kPlus * (m0 - v 1) * v 0)
      ((2 * m0 * kPlus) • p0) 0 := by
    have hA : HasFDerivAt (fun v : Fin 2 → ℝ ↦ 2 * kPlus * (m0 - v 1))
        ((-2 * kPlus) • p1) 0 := by
      have hf : (fun v : Fin 2 → ℝ ↦ 2 * kPlus * (m0 - v 1)) =
          fun v ↦ 2 * kPlus * m0 + (-2 * kPlus) * p1 v := by
        ext v; simp [p1]; ring
      exact hf ▸ ((p1.hasFDerivAt.const_smul (-2 * kPlus)).const_add (2 * kPlus * m0))
    have hprod := hA.mul p0.hasFDerivAt
    have hd_eq : (2 * kPlus * (m0 - (0 : Fin 2 → ℝ) 1)) • p0 +
        p0 0 • (-2 * kPlus) • p1 = (2 * m0 * kPlus) • p0 := by
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, p0, p1, ContinuousLinearMap.proj_apply,
        Pi.zero_apply, sub_zero, zero_mul, add_zero]
      ring
    exact hd_eq ▸ hprod
  have h1_deriv : HasFDerivAt
      (fun v : Fin 2 → ℝ ↦ 2 * kN + 2 * kPlus * (m0 - v 1) * v 0 +
        2 * k2 * satFactor Km (m0 - v 1) * (m0 - v 1) ^ 2 * v 1)
      ((b - a) • p0 + (2 * a) • p1) 0 := by
    have hf : (fun v : Fin 2 → ℝ ↦ 2 * kN + 2 * kPlus * (m0 - v 1) * v 0 +
        2 * k2 * satFactor Km (m0 - v 1) * (m0 - v 1) ^ 2 * v 1) =
        fun v ↦ (2 * kN + 2 * kPlus * (m0 - v 1) * v 0) +
          (2 * k2) * (satFactor Km (m0 - v 1) * (m0 - v 1) ^ 2 * v 1) := by
      ext v; ring
    have hd := (hlin_mul.const_add (2 * kN)).add (hsat1.const_smul (2 * k2))
    have hc1 : b - a = 2 * m0 * kPlus := by dsimp [b]; ring
    have hc2 : 2 * k2 * (satFactor Km m0 * m0 ^ 2) = 2 * a := by
      rw [mul_assoc, ha_eq]
    rw [smul_smul, hc2, ← hc1] at hd
    exact hf ▸ hd
  rw [hasFDerivAt_pi]; intro i; fin_cases i
  · simpa using h0_deriv
  · simpa using h1_deriv

/-- Exact explicit aggregate number solution `P(t)` to the unseeded linearized system
`\eqref{M1}`. -/
noncomputable def vitroLinearP (kN a b t : ℝ) : ℝ :=
  (kN / (2 * Real.sqrt (a * b))) *
    (Real.exp ((a + Real.sqrt (a * b)) * t) - Real.exp ((a - Real.sqrt (a * b)) * t))

theorem vitroLinearP_def (kN a b t : ℝ) :
    vitroLinearP kN a b t = (kN / (2 * Real.sqrt (a * b))) *
      (Real.exp ((a + Real.sqrt (a * b)) * t) - Real.exp ((a - Real.sqrt (a * b)) * t)) := by rfl

@[simp]
theorem vitroLinearP_zero (kN a b : ℝ) : vitroLinearP kN a b 0 = 0 := by simp [vitroLinearP_def]

/-- Exact explicit aggregate mass solution `M(t)` to the unseeded linearized system
`\eqref{M1}`. -/
noncomputable def vitroLinearM (kN a b t : ℝ) : ℝ :=
  (kN / (2 * a)) *
    ((1 + Real.sqrt (a / b)) * Real.exp ((a + Real.sqrt (a * b)) * t) +
      (1 - Real.sqrt (a / b)) * Real.exp ((a - Real.sqrt (a * b)) * t) - 2)

theorem vitroLinearM_def (kN a b t : ℝ) :
    vitroLinearM kN a b t = (kN / (2 * a)) *
      ((1 + Real.sqrt (a / b)) * Real.exp ((a + Real.sqrt (a * b)) * t) +
        (1 - Real.sqrt (a / b)) * Real.exp ((a - Real.sqrt (a * b)) * t) - 2) := by rfl

@[simp]
theorem vitroLinearM_zero (kN a b : ℝ) : vitroLinearM kN a b 0 = 0 := by
  simp only [vitroLinearM_def, mul_zero, Real.exp_zero, mul_one]; ring

/-- Dominant growing exponential approximation `M_dom(t)` obtained by dropping the slower/decaying
mode `exp((a - √(ab)) t)` from `vitroLinearM`. -/
noncomputable def vitroLinearDomM (kN a b t : ℝ) : ℝ :=
  (kN / (2 * a)) * ((1 + Real.sqrt (a / b)) * Real.exp ((a + Real.sqrt (a * b)) * t) - 2)

theorem vitroLinearDomM_def (kN a b t : ℝ) :
    vitroLinearDomM kN a b t = (kN / (2 * a)) *
      ((1 + Real.sqrt (a / b)) * Real.exp ((a + Real.sqrt (a * b)) * t) - 2) := by rfl

/-- Verification that `(vitroLinearP kN a b, vitroLinearM kN a b)` solves `\eqref{M1}` with
unseeded initial conditions `P(0) = M(0) = 0`. -/
theorem vitroLinear_explicit_sol {kN a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsVitroLinearSol kN a b (vitroLinearP kN a b) (vitroLinearM kN a b) ∧
      vitroLinearP kN a b 0 = 0 ∧ vitroLinearM kN a b 0 = 0 := by
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hrt_ne : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.2 hab_pos).ne'
  have hdiv_rt : a / Real.sqrt (a * b) = Real.sqrt (a / b) := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_div ha.le]
    nth_rw 1 [← Real.mul_self_sqrt ha.le]
    field_simp [(Real.sqrt_pos.2 ha).ne', (Real.sqrt_pos.2 hb).ne']
  have hmul_rt : Real.sqrt (a / b) * Real.sqrt (a * b) = a := by
    rw [← hdiv_rt, div_mul_cancel₀ _ hrt_ne]
  refine ⟨?_, vitroLinearP_zero kN a b, vitroLinearM_zero kN a b⟩
  rw [isVitroLinearSol_def]
  intro t
  let r₁ := a + Real.sqrt (a * b)
  let r₂ := a - Real.sqrt (a * b)
  have he1 : HasDerivAt (fun s ↦ Real.exp (r₁ * s)) (r₁ * Real.exp (r₁ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul r₁).exp
  have he2 : HasDerivAt (fun s ↦ Real.exp (r₂ * s)) (r₂ * Real.exp (r₂ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul r₂).exp
  refine ⟨?_, ?_⟩
  · have hP := (he1.sub he2).const_mul (kN / (2 * Real.sqrt (a * b)))
    change HasDerivAt (vitroLinearP kN a b) _ t at hP
    convert hP using 1
    rw [vitroLinearM_def, ← hdiv_rt]; dsimp [r₁, r₂]; field_simp [ha.ne', hrt_ne]; ring
  · have hM := (((he1.const_mul (1 + Real.sqrt (a / b))).add
        (he2.const_mul (1 - Real.sqrt (a / b)))).sub_const 2).const_mul (kN / (2 * a))
    change HasDerivAt (vitroLinearM kN a b) _ t at hM
    convert hM using 1
    rw [vitroLinearP_def, vitroLinearM_def]; dsimp [r₁, r₂]
    have h1 : (1 + Real.sqrt (a / b)) * (a + Real.sqrt (a * b)) =
        2 * a + Real.sqrt (a * b) + a * Real.sqrt (a / b) := by
      linarith [hmul_rt, show (1 + Real.sqrt (a / b)) * (a + Real.sqrt (a * b)) = a +
        Real.sqrt (a * b) + a * Real.sqrt (a / b) + Real.sqrt (a / b) * Real.sqrt (a * b) by ring]
    have h2 : (1 - Real.sqrt (a / b)) * (a - Real.sqrt (a * b)) =
        2 * a - Real.sqrt (a * b) - a * Real.sqrt (a / b) := by
      linarith [hmul_rt, show (1 - Real.sqrt (a / b)) * (a - Real.sqrt (a * b)) = a -
        Real.sqrt (a * b) - a * Real.sqrt (a / b) + Real.sqrt (a / b) * Real.sqrt (a * b) by ring]
    have hba : a * (b - a) / Real.sqrt (a * b) = Real.sqrt (a * b) - a * Real.sqrt (a / b) := by
      rw [← hdiv_rt, div_eq_iff hrt_ne]
      calc a * (b - a) = Real.sqrt (a * b) ^ 2 - a ^ 2 := by rw [Real.sq_sqrt hab_pos.le]; ring
        _ = (Real.sqrt (a * b) - a * (a / Real.sqrt (a * b))) * Real.sqrt (a * b) := by
            field_simp [hrt_ne]
    calc 2 * kN + (b - a) * ((kN / (2 * Real.sqrt (a * b))) *
          (Real.exp ((a + Real.sqrt (a * b)) * t) - Real.exp ((a - Real.sqrt (a * b)) * t))) +
          2 * a * ((kN / (2 * a)) * ((1 + Real.sqrt (a / b)) *
            Real.exp ((a + Real.sqrt (a * b)) * t) +
            (1 - Real.sqrt (a / b)) * Real.exp ((a - Real.sqrt (a * b)) * t) - 2))
        = (kN / (2 * a)) *
            ((2 * a * (1 + Real.sqrt (a / b)) + a * (b - a) / Real.sqrt (a * b)) *
                Real.exp ((a + Real.sqrt (a * b)) * t) +
              (2 * a * (1 - Real.sqrt (a / b)) - a * (b - a) / Real.sqrt (a * b)) *
                Real.exp ((a - Real.sqrt (a * b)) * t)) := by field_simp [ha.ne', hrt_ne]; ring
      _ = (kN / (2 * a)) * ((1 + Real.sqrt (a / b)) *
              ((a + Real.sqrt (a * b)) * Real.exp ((a + Real.sqrt (a * b)) * t)) +
            (1 - Real.sqrt (a / b)) *
              ((a - Real.sqrt (a * b)) * Real.exp ((a - Real.sqrt (a * b)) * t))) := by
          rw [hba, ← mul_assoc _ (a + Real.sqrt (a * b)),
            ← mul_assoc _ (a - Real.sqrt (a * b)), h1, h2]; ring

/-- Uniqueness of solutions to the linearized system `\eqref{M1}` from any initial time `t₀`. -/
theorem vitroLinear_sol_unique {kN a b t₀ : ℝ} {P₁ M₁ P₂ M₂ : ℝ → ℝ}
    (h₁ : IsVitroLinearSol kN a b P₁ M₁) (h₂ : IsVitroLinearSol kN a b P₂ M₂)
    (hP0 : P₁ t₀ = P₂ t₀) (hM0 : M₁ t₀ = M₂ t₀) : P₁ = P₂ ∧ M₁ = M₂ := by
  rw [isVitroLinearSol_def] at h₁ h₂
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ x ↦ (kN + a * x.2, 2 * kN + (b - a) * x.1 + 2 * a * x.2)
  let K : NNReal := ‖b - a‖₊ + 2 * ‖a‖₊
  have hv : ∀ t, LipschitzOnWith K (v t) Set.univ := fun _ ↦ by
    rw [lipschitzOnWith_univ]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · calc dist (kN + a * x.2) (kN + a * y.2) = (‖a‖₊ : ℝ) * dist x.2 y.2 := by
            rw [dist_eq_norm, show kN + a * x.2 - (kN + a * y.2) = a * (x.2 - y.2) by ring,
              norm_mul, coe_nnNorm, dist_eq_norm]
        _ ≤ (K : ℝ) * dist x y := mul_le_mul (by
              change (‖a‖₊ : ℝ) ≤ (‖b - a‖₊ : ℝ) + 2 * (‖a‖₊ : ℝ)
              linarith [NNReal.coe_nonneg ‖b - a‖₊, NNReal.coe_nonneg ‖a‖₊])
            (le_max_right _ _) dist_nonneg (by positivity)
    · calc dist (2 * kN + (b - a) * x.1 + 2 * a * x.2) (2 * kN + (b - a) * y.1 + 2 * a * y.2)
          = ‖(b - a) * (x.1 - y.1) + 2 * a * (x.2 - y.2)‖ := by rw [dist_eq_norm]; congr 1; ring
        _ ≤ ‖(b - a) * (x.1 - y.1)‖ + ‖2 * a * (x.2 - y.2)‖ := norm_add_le _ _
        _ = (‖b - a‖₊ : ℝ) * dist x.1 y.1 + 2 * (‖a‖₊ : ℝ) * dist x.2 y.2 := by
            simp [norm_mul, dist_eq_norm, mul_assoc]
        _ ≤ (‖b - a‖₊ : ℝ) * dist x y + 2 * (‖a‖₊ : ℝ) * dist x y := by
            gcongr; exacts [le_max_left _ _, le_max_right _ _]
        _ = (K : ℝ) * dist x y := by
            change _ = ((‖b - a‖₊ : ℝ) + 2 * (‖a‖₊ : ℝ)) * dist x y; ring
  have hpair : (fun t ↦ (P₁ t, M₁ t)) = (fun t ↦ (P₂ t, M₂ t)) :=
    ODE_solution_unique_univ hv (fun t ↦ ⟨(h₁ t).1.prodMk (h₁ t).2, Set.mem_univ _⟩)
      (fun t ↦ ⟨(h₂ t).1.prodMk (h₂ t).2, Set.mem_univ _⟩) (Prod.ext hP0 hM0)
  exact ⟨funext fun t ↦ congrArg Prod.fst (congrFun hpair t),
    funext fun t ↦ congrArg Prod.snd (congrFun hpair t)⟩

/-- Any unseeded solution to `\eqref{M1}` equals `(vitroLinearP kN a b, vitroLinearM kN a b)`. -/
theorem vitroLinear_eq_explicit {kN a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P M : ℝ → ℝ}
    (hsol : IsVitroLinearSol kN a b P M) (hP0 : P 0 = 0) (hM0 : M 0 = 0) :
    P = vitroLinearP kN a b ∧ M = vitroLinearM kN a b := by
  obtain ⟨hexp, hPexp, hMexp⟩ := vitroLinear_explicit_sol (kN := kN) ha hb
  exact vitroLinear_sol_unique hsol hexp (hP0.trans hPexp.symm) (hM0.trans hMexp.symm)

/-- Asymptotic dominance of `vitroLinearDomM`: the relative error compared to the growing mode
`exp((a + √(ab)) t)` decays to `0` as `t → ∞`. -/
theorem vitroLinear_dom_asymptotic {kN a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto
      (fun t ↦ (vitroLinearM kN a b t - vitroLinearDomM kN a b t) /
        Real.exp ((a + Real.sqrt (a * b)) * t))
      Filter.atTop (nhds 0) := by
  rw [show (fun t ↦ (vitroLinearM kN a b t - vitroLinearDomM kN a b t) /
      Real.exp ((a + Real.sqrt (a * b)) * t)) = fun t ↦ ((kN / (2 * a)) * (1 - Real.sqrt (a / b))) *
      Real.exp (-(2 * Real.sqrt (a * b)) * t) by
    ext t; rw [vitroLinearM_def, vitroLinearDomM_def,
      show Real.exp ((a - Real.sqrt (a * b)) * t) =
        Real.exp (-(2 * Real.sqrt (a * b)) * t) * Real.exp ((a + Real.sqrt (a * b)) * t) by
        rw [← Real.exp_add]; congr 1; ring]
    field_simp [(Real.exp_pos ((a + Real.sqrt (a * b)) * t)).ne']; ring]
  simpa using (Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg
    (neg_lt_zero.2 (mul_pos two_pos (Real.sqrt_pos.2 (mul_pos ha hb)))))).const_mul
    ((kN / (2 * a)) * (1 - Real.sqrt (a / b)))

/-- When `0 < a < b`, the neglected mode `vitroLinearM - vitroLinearDomM` itself decays to `0`
as `t → ∞`. -/
theorem vitroLinear_dom_diff_tendsto_zero {kN a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Filter.Tendsto (fun t ↦ vitroLinearM kN a b t - vitroLinearDomM kN a b t)
      Filter.atTop (nhds 0) := by
  rw [show (fun t ↦ vitroLinearM kN a b t - vitroLinearDomM kN a b t) =
      fun t ↦ ((kN / (2 * a)) * (1 - Real.sqrt (a / b))) *
        Real.exp ((a - Real.sqrt (a * b)) * t) by
    ext t; rw [vitroLinearM_def, vitroLinearDomM_def]; ring]
  simpa using (Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg
    (sub_neg.2 (Real.lt_sqrt_of_sq_lt (by nlinarith))))).const_mul
    ((kN / (2 * a)) * (1 - Real.sqrt (a / b)))

/-! ### Analytical Halftime and Parameter Scaling -/

/-- Exact halftime identity: evaluating `vitroLinearDomM` at `tauLin kN a b m0` yields `m0 / 2`. -/
theorem vitroLinearDomM_tauLin {kN a b m0 : ℝ} (hkN : 0 < kN) (ha : 0 < a) (hb : 0 < b)
    (hm0 : 0 < m0) : vitroLinearDomM kN a b (tauLin kN a b m0) = m0 / 2 := by
  have hden : 0 < a + Real.sqrt (a * b) := add_pos ha (Real.sqrt_pos.2 (mul_pos ha hb))
  have hexp : Real.exp ((a + Real.sqrt (a * b)) * tauLin kN a b m0) =
      Real.sqrt b * (a * m0 + 2 * kN) / (kN * (Real.sqrt a + Real.sqrt b)) := by
    rw [tauLin_def, show (a + Real.sqrt (a * b)) * ((1 / (a + Real.sqrt (a * b))) *
      Real.log (Real.sqrt b * (a * m0 + 2 * kN) / (kN * (Real.sqrt a + Real.sqrt b)))) =
      Real.log (Real.sqrt b * (a * m0 + 2 * kN) / (kN * (Real.sqrt a + Real.sqrt b))) by
        field_simp [hden.ne'], Real.exp_log (by positivity)]
  rw [vitroLinearDomM_def, hexp, show 1 + Real.sqrt (a / b) =
    (Real.sqrt a + Real.sqrt b) / Real.sqrt b by
      rw [Real.sqrt_div ha.le]; field_simp [(Real.sqrt_pos.2 hb).ne']; ring]
  field_simp [ha.ne', hkN.ne', (Real.sqrt_pos.2 hb).ne',
    (add_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)).ne']; ring

/-- Expanded halftime equation `\eqref{taulin}` showing the dominant linear mass reaches
`m0 / 2` at `t = tauLin kN a b m0`. -/
theorem tauLin_eq_half_m0 {kN a b m0 : ℝ} (hkN : 0 < kN) (ha : 0 < a) (hb : 0 < b)
    (hm0 : 0 < m0) :
    (kN / (2 * a)) * ((1 + Real.sqrt (a / b)) *
      Real.exp ((a + Real.sqrt (a * b)) * tauLin kN a b m0) - 2) = m0 / 2 := by
  simpa [vitroLinearDomM_def] using vitroLinearDomM_tauLin hkN ha hb hm0

/-- For fixed `a, b, m0 > 0`, the linearized halftime `tauLin kN a b m0` is strictly decreasing
in the primary nucleation rate `kN > 0`. -/
theorem tauLin_strictAnti_kN {a b m0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hm0 : 0 < m0) :
    StrictAntiOn (fun kN ↦ tauLin kN a b m0) (Set.Ioi 0) := by
  intro k₁ hk₁ k₂ hk₂ hlt; dsimp only
  have hsum : 0 < Real.sqrt a + Real.sqrt b := add_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)
  have hk₁_pos : 0 < k₁ := hk₁; have hk₂_pos : 0 < k₂ := hk₂
  have hsplit : ∀ k : ℝ, 0 < k →
      Real.sqrt b * (a * m0 + 2 * k) / (k * (Real.sqrt a + Real.sqrt b)) =
        (Real.sqrt b / (Real.sqrt a + Real.sqrt b)) * (a * m0 / k + 2) := fun k hk ↦ by
    field_simp [hk.ne', hsum.ne']
  rw [tauLin_def, tauLin_def]
  refine mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) ?_)
    (one_div_pos.2 (add_pos ha (Real.sqrt_pos.2 (mul_pos ha hb))))
  rw [hsplit k₂ hk₂_pos, hsplit k₁ hk₁_pos]; gcongr

/-- Scaling all kinetic rate constants `(kN, a, b)` by `1 / T` scales `tauLin` by `T`. -/
theorem tauLin_rate_scaling {T kN a b m0 : ℝ} (hT : 0 < T) (hkN : 0 < kN) (ha : 0 < a)
    (hb : 0 < b) : tauLin (kN / T) (a / T) (b / T) m0 = T * tauLin kN a b m0 := by
  rw [tauLin_def, tauLin_def,
    show Real.sqrt ((a / T) * (b / T)) = Real.sqrt (a * b) / T by
      rw [show (a / T) * (b / T) = (a * b) / T ^ 2 by ring, Real.sqrt_div (mul_pos ha hb).le,
        Real.sqrt_sq hT.le],
    show Real.sqrt (b / T) * ((a / T) * m0 + 2 * (kN / T)) /
        ((kN / T) * (Real.sqrt (a / T) + Real.sqrt (b / T))) =
        Real.sqrt b * (a * m0 + 2 * kN) / (kN * (Real.sqrt a + Real.sqrt b)) by
      rw [Real.sqrt_div hb.le, Real.sqrt_div ha.le]
      field_simp [hT.ne', hkN.ne', (Real.sqrt_pos.2 hT).ne',
        (add_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)).ne']]
  field_simp [hT.ne', (add_pos ha (Real.sqrt_pos.2 (mul_pos ha hb))).ne']

/-- Scaling all kinetic rate constants `(kN, kPlus, k2)` by `1 / T` scales `tauLinApprox` by
`T`. -/
theorem tauLinApprox_rate_scaling {T kN kPlus k2 Km m0 : ℝ} (hT : 0 < T) (hkN : 0 < kN)
    (hkP : 0 < kPlus) (hk2 : 0 < k2) (hKm : 0 ≤ Km) (hm0 : 0 ≤ m0) :
    tauLinApprox (kN / T) (kPlus / T) (k2 / T) Km m0 = T * tauLinApprox kN kPlus k2 Km m0 := by
  rw [tauLinApprox_def, tauLinApprox_def,
    show Real.sqrt (2 * (kPlus / T) * (k2 / T) * Km * m0) =
        Real.sqrt (2 * kPlus * k2 * Km * m0) / T by
      rw [show 2 * (kPlus / T) * (k2 / T) * Km * m0 = (2 * kPlus * k2 * Km * m0) / T ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq hT.le],
    show (k2 / T) * Km * m0 / (kN / T) + 2 = k2 * Km * m0 / kN + 2 by field_simp [hT.ne', hkN.ne'],
    one_div, inv_div]; ring

/-- In `tauLinApprox`, the parameters `k2`, `Km`, and `m0` enter exclusively through their
product `k2 * Km * m0`. -/
theorem tauLinApprox_eq_product (kN kPlus k2 Km m0 : ℝ) :
    tauLinApprox kN kPlus k2 Km m0 = tauLinApprox kN kPlus 1 1 (k2 * Km * m0) := by
  rw [tauLinApprox_def, tauLinApprox_def]; congr 2 <;> ring_nf

/-- `tauLinApprox` is strictly decreasing in `kN > 0` (when `kPlus, k2, Km, m0 > 0`). -/
theorem tauLinApprox_strictAnti_kN {kPlus k2 Km m0 : ℝ} (hkP : 0 < kPlus) (hk2 : 0 < k2)
    (hKm : 0 < Km) (hm0 : 0 < m0) :
    StrictAntiOn (fun kN ↦ tauLinApprox kN kPlus k2 Km m0) (Set.Ioi 0) := by
  intro k₁ hk₁ k₂ hk₂ hlt; dsimp only
  have hk₁_pos : 0 < k₁ := hk₁; have hk₂_pos : 0 < k₂ := hk₂
  rw [tauLinApprox_def, tauLinApprox_def]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) (by gcongr))
    (one_div_pos.2 (Real.sqrt_pos.2 (by positivity)))

/-- `tauLinApprox` is strictly decreasing in `kPlus > 0` (when `kN, k2, Km, m0 > 0`). -/
theorem tauLinApprox_strictAnti_kPlus {kN k2 Km m0 : ℝ} (hkN : 0 < kN) (hk2 : 0 < k2)
    (hKm : 0 < Km) (hm0 : 0 < m0) :
    StrictAntiOn (fun kPlus ↦ tauLinApprox kN kPlus k2 Km m0) (Set.Ioi 0) := by
  intro p₁ hp₁ p₂ hp₂ hlt; dsimp only
  have hp₁_pos : 0 < p₁ := hp₁; have hp₂_pos : 0 < p₂ := hp₂
  rw [tauLinApprox_def, tauLinApprox_def]
  exact mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_lt_sqrt (by positivity) (by nlinarith [mul_pos hk2 (mul_pos hKm hm0)])))
    (Real.log_pos (by linarith [show (0 : ℝ) < k2 * Km * m0 / kN by positivity]))

private theorem two_mul_div_add_two_lt_log {u : ℝ} (hu : 0 < u) :
    2 * u / (u + 2) < Real.log (u + 2) := by
  let h : ℝ → ℝ := fun x ↦ Real.log (x + 2) - (2 - 4 / (x + 2))
  have hderiv : ∀ x : ℝ, 0 ≤ x → HasDerivAt h ((x - 2) / (x + 2) ^ 2) x := fun x hx ↦ by
    have hx2 : x + 2 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (t + 2)) (1 / (x + 2)) x := by
      simpa using ((hasDerivAt_id x).add_const (2 : ℝ)).log hx2
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 - 4 / (t + 2)) (4 / (x + 2) ^ 2) x := by
      convert (hasDerivAt_const x (2 : ℝ)).sub
        ((((hasDerivAt_id x).add_const (2 : ℝ)).inv hx2).const_mul (4 : ℝ)) using 1
      · ext t; simp [div_eq_mul_inv]
      · dsimp only [id]; field_simp [hx2]; ring
    convert hd1.sub hd2 using 1; field_simp [hx2]; ring
  have hanti : AntitoneOn h (Set.Icc 0 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 2)
      (fun x hx ↦ (hderiv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hmem : x ∈ Set.Ioo 0 2 := by rwa [interior_Icc] at hx
    rw [(hderiv x hmem.1.le).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hmem.2]) (sq_nonneg _)
  have hmono : MonotoneOn h (Set.Ici 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 2)
      (fun x hx ↦ (hderiv x (by linarith [Set.mem_Ici.1 hx])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (by
        linarith [Set.mem_Ici.1 (interior_subset hx)])).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hmem : 2 < x := by rwa [interior_Ici] at hx
    rw [(hderiv x (by linarith)).deriv]; exact div_nonneg (by linarith) (sq_nonneg _)
  have h2_pos : 0 < h 2 := by
    have hlog4 : 1 < Real.log 4 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).2 (lt_trans Real.exp_one_lt_d9 (by norm_num))
    dsimp [h]; norm_num; linarith
  have hu_pos : 0 < h u := by
    rcases le_total u 2 with hu2 | hu2
    · exact lt_of_lt_of_le h2_pos (hanti ⟨hu.le, hu2⟩ ⟨by norm_num, le_rfl⟩ hu2)
    · exact lt_of_lt_of_le h2_pos (hmono le_rfl hu2 hu2)
  dsimp [h] at hu_pos
  linarith [show 2 * u / (u + 2) = 2 - 4 / (u + 2) by
    field_simp [show u + 2 ≠ 0 by linarith]; ring]

/-- `tauLinApprox` is strictly decreasing in the product `x = k2 * Km * m0 > 0` (hence in
`k2`, `Km`, and `m0` individually). -/
theorem tauLinApprox_strictAnti_k2 {kN kPlus Km m0 : ℝ} (hkN : 0 < kN) (hkP : 0 < kPlus)
    (hKm : 0 < Km) (hm0 : 0 < m0) :
    StrictAntiOn (fun k2 ↦ tauLinApprox kN kPlus k2 Km m0) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun x ↦ (1 / Real.sqrt (2 * kPlus * x)) * Real.log (x / kN + 2)
  have hf_deriv : ∀ x ∈ Set.Ioi 0,
      HasDerivAt f ((1 / (2 * x * Real.sqrt (2 * kPlus * x))) *
        (2 * x / (x + 2 * kN) - Real.log (x / kN + 2))) x := fun x hx ↦ by
    have hx_pos : 0 < x := hx; have hkPx_pos : 0 < 2 * kPlus * x := by positivity
    have hrt_ne : Real.sqrt (2 * kPlus * x) ≠ 0 := (Real.sqrt_pos.2 hkPx_pos).ne'
    have harg_ne : x / kN + 2 ≠ 0 := by positivity
    have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 * kPlus * t) (2 * kPlus) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * kPlus)
    have hd_rt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * kPlus * t))
        ((2 * kPlus) / (2 * Real.sqrt (2 * kPlus * x))) x := by
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
        (Real.hasDerivAt_sqrt hkPx_pos.ne').comp x hd_lin
    have hd_inv : HasDerivAt (fun t : ℝ ↦ 1 / Real.sqrt (2 * kPlus * t))
        (-((2 * kPlus) / (2 * Real.sqrt (2 * kPlus * x))) / (Real.sqrt (2 * kPlus * x)) ^ 2) x :=
      (HasDerivAt.div (hasDerivAt_const x (1 : ℝ)) hd_rt hrt_ne).congr_deriv (by ring)
    have hd_arg : HasDerivAt (fun t : ℝ ↦ t / kN + 2) (1 / kN) x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const kN).add_const (2 : ℝ)
    convert hd_inv.mul (hd_arg.log harg_ne) using 1
    rw [Real.sq_sqrt hkPx_pos.le]
    field_simp [hx_pos.ne', hkN.ne', hkP.ne', hrt_ne, harg_ne, show x + 2 * kN ≠ 0 by positivity]
    ring
  have hf_anti : StrictAntiOn f (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
      (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    have hx_pos : 0 < x := by rwa [interior_Ioi] at hx
    rw [(hf_deriv x hx_pos).deriv]
    have hlt := two_mul_div_add_two_lt_log (div_pos hx_pos hkN)
    have h1 : 2 * (x / kN) / (x / kN + 2) = 2 * x / (x + 2 * kN) := by field_simp [hkN.ne']
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  intro k₁ hk₁ k₂ hk₂ hlt; dsimp only
  have hk₁_pos : 0 < k₁ := hk₁; have hk₂_pos : 0 < k₂ := hk₂
  rw [← show f (k₁ * Km * m0) = tauLinApprox kN kPlus k₁ Km m0 by
        simp [f, tauLinApprox_def, mul_assoc],
      ← show f (k₂ * Km * m0) = tauLinApprox kN kPlus k₂ Km m0 by
        simp [f, tauLinApprox_def, mul_assoc]]
  exact hf_anti (mul_pos (mul_pos hk₁_pos hKm) hm0) (mul_pos (mul_pos hk₂_pos hKm) hm0)
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hKm) hm0)

/-- Non-asymptotic upper comparison bound between `tauLin` and `tauLinApprox` for the
physical parameter values `a = k2 * m0^2 * Km / (Km + m0^2)` and `b = 2 * m0 * kPlus + a`. -/
theorem tauLin_lt_mul_tauLinApprox {kN kPlus k2 Km m0 : ℝ} (hkN : 0 < kN) (hkP : 0 < kPlus)
    (hk2 : 0 < k2) (hKm : 0 < Km) (hm0 : 0 < m0) :
    let a := k2 * m0 ^ 2 * Km / (Km + m0 ^ 2)
    let b := 2 * m0 * kPlus + a
    tauLin kN a b m0 < Real.sqrt (1 + Km / m0 ^ 2) * tauLinApprox kN kPlus k2 Km m0 := by
  intro a b
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : a < b := by dsimp [b]; linarith [mul_pos hm0 hkP]
  have hb_pos : 0 < b := ha.trans hb
  have ha_lt : a < k2 * Km := by
    dsimp [a]; rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hk2 hKm]
  have hlog_pos : 0 < Real.log (Real.sqrt b * (a * m0 + 2 * kN) /
      (kN * (Real.sqrt a + Real.sqrt b))) := by
    refine Real.log_pos ((one_lt_div (by positivity)).2 ?_)
    have hrt_lt : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.le hb
    nlinarith [mul_pos ha hm0, Real.sqrt_pos.2 hb_pos]
  have hlog_lt : Real.log (Real.sqrt b * (a * m0 + 2 * kN) /
      (kN * (Real.sqrt a + Real.sqrt b))) < Real.log (k2 * Km * m0 / kN + 2) := by
    refine Real.log_lt_log (by positivity) ?_
    rw [show Real.sqrt b * (a * m0 + 2 * kN) / (kN * (Real.sqrt a + Real.sqrt b)) =
        (Real.sqrt b / (Real.sqrt a + Real.sqrt b)) * ((a * m0 + 2 * kN) / kN) by
      field_simp [hkN.ne', (add_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb_pos)).ne']]
    refine lt_trans (mul_lt_of_lt_one_left (by positivity)
      ((div_lt_one (by positivity)).2 (by linarith [Real.sqrt_pos.2 ha]))) ?_
    rw [show (a * m0 + 2 * kN) / kN = a * m0 / kN + 2 by field_simp [hkN.ne']]; gcongr
  have hden_gt : Real.sqrt (m0 ^ 2 / (Km + m0 ^ 2)) * Real.sqrt (2 * kPlus * k2 * Km * m0) <
      a + Real.sqrt (a * b) := by
    rw [← Real.sqrt_mul (by positivity), show m0 ^ 2 / (Km + m0 ^ 2) * (2 * kPlus * k2 * Km * m0) =
      a * (2 * m0 * kPlus) by dsimp [a]; ring]
    linarith [Real.sqrt_lt_sqrt (by positivity)
      (show a * (2 * m0 * kPlus) < a * b by dsimp [b]; nlinarith)]
  have hpre_lt : 1 / (a + Real.sqrt (a * b)) <
      Real.sqrt (1 + Km / m0 ^ 2) * (1 / Real.sqrt (2 * kPlus * k2 * Km * m0)) := by
    rw [show Real.sqrt (1 + Km / m0 ^ 2) = (Real.sqrt (m0 ^ 2 / (Km + m0 ^ 2)))⁻¹ by
        rw [← Real.sqrt_inv]; congr 1; field_simp [hm0.ne']; ring,
      show (Real.sqrt (m0 ^ 2 / (Km + m0 ^ 2)))⁻¹ * (1 / Real.sqrt (2 * kPlus * k2 * Km * m0)) =
        1 / (Real.sqrt (m0 ^ 2 / (Km + m0 ^ 2)) * Real.sqrt (2 * kPlus * k2 * Km * m0)) by ring]
    exact one_div_lt_one_div_of_lt (by positivity) hden_gt
  rw [tauLin_def, tauLinApprox_def]
  simpa [mul_assoc] using mul_lt_mul hpre_lt hlog_lt.le hlog_pos (by positivity)

/-- Asymptotic justification of `\eqref{taulin2}`: for fixed `kN, kPlus, k2, m0 > 0`, the ratio
`tauLin / tauLinApprox` converges to `1` as the saturation parameter `Km → 0^+`. -/
theorem tauLinApprox_comparison {kN kPlus k2 m0 : ℝ} (hkN : 0 < kN) (hkP : 0 < kPlus)
    (hk2 : 0 < k2) (hm0 : 0 < m0) :
    Filter.Tendsto
      (fun Km ↦
        let a := k2 * m0 ^ 2 * Km / (Km + m0 ^ 2)
        let b := 2 * m0 * kPlus + a
        tauLin kN a b m0 / tauLinApprox kN kPlus k2 Km m0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let aFn : ℝ → ℝ := fun Km ↦ k2 * m0 ^ 2 * Km / (Km + m0 ^ 2)
  let cFn : ℝ → ℝ := fun Km ↦ k2 * m0 ^ 2 / (Km + m0 ^ 2)
  let bFn : ℝ → ℝ := fun Km ↦ 2 * m0 * kPlus + aFn Km
  have ha_tendsto : Filter.Tendsto aFn (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [aFn] using (by fun_prop (disch := positivity) :
      ContinuousAt aFn 0).tendsto.mono_left nhdsWithin_le_nhds
  have hc_tendsto : Filter.Tendsto cFn (nhdsWithin 0 (Set.Ioi 0)) (nhds k2) := by
    have ht : Filter.Tendsto cFn (nhdsWithin 0 (Set.Ioi 0)) (nhds (cFn 0)) :=
      (by fun_prop (disch := positivity) : ContinuousAt cFn 0).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [show cFn 0 = k2 by simp [cFn, hm0.ne']] at ht
  have hb_tendsto : Filter.Tendsto bFn (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * m0 * kPlus)) := by
    simpa [bFn] using ha_tendsto.const_add (2 * m0 * kPlus)
  have hpre_tendsto : Filter.Tendsto
      (fun Km ↦ Real.sqrt (2 * kPlus * k2 * Km * m0) / (aFn Km + Real.sqrt (aFn Km * bFn Km)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hrewrite : ∀ᶠ Km in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Real.sqrt (2 * kPlus * k2 * Km * m0) / (aFn Km + Real.sqrt (aFn Km * bFn Km)) =
          Real.sqrt (2 * kPlus * k2 * m0) /
            (Real.sqrt Km * cFn Km + Real.sqrt (cFn Km * bFn Km)) := by
      filter_upwards [self_mem_nhdsWithin] with Km (hKm : 0 < Km)
      rw [show 2 * kPlus * k2 * Km * m0 = Km * (2 * kPlus * k2 * m0) by ring, Real.sqrt_mul hKm.le,
        show aFn Km * bFn Km = Km * (cFn Km * bFn Km) by dsimp [aFn, cFn]; ring,
        Real.sqrt_mul hKm.le, show aFn Km = Real.sqrt Km * (Real.sqrt Km * cFn Km) by
          dsimp [aFn, cFn]; rw [← mul_assoc, Real.mul_self_sqrt hKm.le]; ring,
        ← mul_add, mul_div_mul_left _ _ (Real.sqrt_pos.2 hKm).ne']
    have hrt0 : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have hden : Filter.Tendsto (fun Km ↦ Real.sqrt Km * cFn Km + Real.sqrt (cFn Km * bFn Km))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt (2 * kPlus * k2 * m0))) := by
      convert (hrt0.mul hc_tendsto).add (hc_tendsto.mul hb_tendsto).sqrt using 2
      rw [zero_mul, zero_add]
      congr 1
      ring
    have hdiv : Filter.Tendsto
        (fun Km ↦ Real.sqrt (2 * kPlus * k2 * m0) /
          (Real.sqrt Km * cFn Km + Real.sqrt (cFn Km * bFn Km)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.sqrt (2 * kPlus * k2 * m0) / Real.sqrt (2 * kPlus * k2 * m0))) :=
      tendsto_const_nhds.div hden (Real.sqrt_pos.2 (by positivity)).ne'
    rw [div_self (Real.sqrt_pos.2 (by positivity)).ne'] at hdiv
    exact (Filter.tendsto_congr' hrewrite).2 hdiv
  have hlog_tendsto : Filter.Tendsto
      (fun Km ↦ Real.log (Real.sqrt (bFn Km) * (aFn Km * m0 + 2 * kN) /
          (kN * (Real.sqrt (aFn Km) + Real.sqrt (bFn Km)))) /
        Real.log (k2 * Km * m0 / kN + 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hnum_arg : Filter.Tendsto
        (fun Km ↦ Real.sqrt (bFn Km) * (aFn Km * m0 + 2 * kN) /
          (kN * (Real.sqrt (aFn Km) + Real.sqrt (bFn Km))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      have hbot : Filter.Tendsto (fun Km ↦ kN * (Real.sqrt (aFn Km) + Real.sqrt (bFn Km)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (kN * Real.sqrt (2 * m0 * kPlus))) := by
        simpa only [Real.sqrt_zero, zero_add] using
          ((ha_tendsto.sqrt).add (hb_tendsto.sqrt)).const_mul kN
      convert ((hb_tendsto.sqrt).mul ((ha_tendsto.mul_const m0).add_const (2 * kN))).div hbot
        (mul_pos hkN (Real.sqrt_pos.2 (by positivity))).ne' using 1
      simp only [zero_mul, zero_add]; field_simp [hkN.ne', (Real.sqrt_pos.2 (by positivity)).ne']
    have hden_arg : Filter.Tendsto (fun Km ↦ k2 * Km * m0 / kN + 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      simpa using (by fun_prop : ContinuousAt (fun Km ↦ k2 * Km * m0 / kN + 2) 0).tendsto.mono_left
        nhdsWithin_le_nhds
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hdiv : Filter.Tendsto
        (fun Km ↦ Real.log (Real.sqrt (bFn Km) * (aFn Km * m0 + 2 * kN) /
            (kN * (Real.sqrt (aFn Km) + Real.sqrt (bFn Km)))) /
          Real.log (k2 * Km * m0 / kN + 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 2 / Real.log 2)) :=
      ((Real.continuousAt_log (by norm_num)).tendsto.comp hnum_arg).div
        ((Real.continuousAt_log (by norm_num)).tendsto.comp hden_arg) hlog2
    rwa [div_self hlog2] at hdiv
  refine (by simpa using hpre_tendsto.mul hlog_tendsto : Filter.Tendsto
      (fun Km ↦ (Real.sqrt (2 * kPlus * k2 * Km * m0) / (aFn Km + Real.sqrt (aFn Km * bFn Km))) *
        (Real.log (Real.sqrt (bFn Km) * (aFn Km * m0 + 2 * kN) /
          (kN * (Real.sqrt (aFn Km) + Real.sqrt (bFn Km)))) /
        Real.log (k2 * Km * m0 / kN + 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Km (hKm : 0 < Km)
  have hden_pos : 0 < aFn Km + Real.sqrt (aFn Km * bFn Km) := by dsimp [aFn, bFn]; positivity
  have hlog_pos : 0 < Real.log (k2 * Km * m0 / kN + 2) :=
    Real.log_pos (by linarith [show 0 < k2 * Km * m0 / kN by positivity])
  dsimp only [aFn, bFn] at hden_pos ⊢; rw [tauLin_def, tauLinApprox_def]
  field_simp [hden_pos.ne', (Real.sqrt_pos.2 (by positivity : 0 < 2 * kPlus * k2 * Km * m0)).ne',
    hlog_pos.ne']

end Papers.arxiv_2407_03905
