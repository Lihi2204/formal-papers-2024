module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios E. Tzavaras, "Sustained
   Oscillations in Hyperbolic–Parabolic Systems", arXiv:2404.18457,
   https://arxiv.org/abs/2404.18457, DOI: https://doi.org/10.1007/s00205-024-01999-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_18457.PeriodicOscillation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Compressible Navier–Stokes System in One Space Dimension

Formalization of Section 5 of Athanasios E. Tzavaras, *Sustained Oscillations in
Hyperbolic–Parabolic Systems* (`arXiv:2404.18457`):
- one-dimensional compressible Navier–Stokes system `(compNS)` in Eulerian coordinates
  (classical and distributional weak formulations with initial data at `t = 1`),
  Rankine–Hugoniot jump conditions `(RHgd)` and `(RHmom)`;
- smooth Lagrangian-to-Eulerian correspondence `(transf)`, exact periodic Eulerian solution
  `(eqnu)`–`(eqnrho)`, Remark 5.1, and interface properties (i)–(v);
- Proposition 5.2 (weak solution on `[1, 2] × ℝ` under hypothesis `(AP)` via the change of
  variables `y = t * z`);
- rescaled oscillatory solutions `(oscisol)` and scaling lemma `(weak1)` → `(newweak1)`,
  repaired weak-$\star$ convergence to `1 / (t * (θ a + (1 - θ) b))` and non-strong `L²`
  convergence, Erratum 2 counterexample refuting the stated limit `θ / (t a) + (1 - θ) / (t b)`,
  Theorem 5.3 with an explicit smooth nonmonotone pressure witness satisfying `(AP)`, and
  Remark 5.4 (pressureless Euler solution and space-independent total stress).

All results use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_18457

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### 1. Compressible Navier–Stokes System & Rankine–Hugoniot Conditions -/

/-- Classical solution predicate for the 1D compressible Navier–Stokes system `(compNS)` on a
spacetime domain `D ⊆ ℝ × ℝ`. -/
def IsCompNSClassicalSol (mu : ℝ) (p : ℝ → ℝ) (ρ u : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ q ∈ D,
    (deriv (fun t ↦ ρ (t, q.2)) q.1 + deriv (fun y ↦ ρ (q.1, y) * u (q.1, y)) q.2 = 0) ∧
    (deriv (fun t ↦ ρ (t, q.2) * u (t, q.2)) q.1 +
        deriv (fun y ↦ ρ (q.1, y) * (u (q.1, y)) ^ 2 + p (ρ (q.1, y))) q.2 =
      mu * deriv (fun y ↦ deriv (fun y' ↦ u (q.1, y')) y) q.2)

/-- Definitional characterization of `IsCompNSClassicalSol`. -/
theorem isCompNSClassicalSol_iff (mu : ℝ) (p : ℝ → ℝ) (ρ u : ℝ × ℝ → ℝ)
    (D : Set (ℝ × ℝ)) :
    IsCompNSClassicalSol mu p ρ u D ↔
      ∀ q ∈ D,
        (deriv (fun t ↦ ρ (t, q.2)) q.1 + deriv (fun y ↦ ρ (q.1, y) * u (q.1, y)) q.2 = 0) ∧
        (deriv (fun t ↦ ρ (t, q.2) * u (t, q.2)) q.1 +
            deriv (fun y ↦ ρ (q.1, y) * (u (q.1, y)) ^ 2 + p (ρ (q.1, y))) q.2 =
          mu * deriv (fun y ↦ deriv (fun y' ↦ u (q.1, y')) y) q.2) := by
  rfl

/-- Genuine distributional weak-solution predicate with initial data at `t = 1` for the 1D
compressible Navier–Stokes system `(compNS)` on `[1, 2) × Ω`, matching `(weak1)`–`(newweak1)`. -/
def IsCompNSWeakSol (mu : ℝ) (p : ℝ → ℝ) (ρ u uy : ℝ × ℝ → ℝ) (Ω : Set ℝ) : Prop :=
  ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Iio (2 : ℝ) ×ˢ Ω →
    ((∫ q in Ioo (1 : ℝ) 2 ×ˢ Ω,
        (ρ q * deriv (fun t ↦ φ (t, q.2)) q.1 +
          ρ q * u q * deriv (fun y ↦ φ (q.1, y)) q.2)) +
      ∫ y in Ω, ρ (1, y) * φ (1, y) = 0) ∧
    ((∫ q in Ioo (1 : ℝ) 2 ×ˢ Ω,
        (ρ q * u q * deriv (fun t ↦ φ (t, q.2)) q.1 +
          (ρ q * (u q) ^ 2 + p (ρ q) - mu * uy q) * deriv (fun y ↦ φ (q.1, y)) q.2)) +
      ∫ y in Ω, ρ (1, y) * u (1, y) * φ (1, y) = 0) ∧
    (∫ q in Ioo (1 : ℝ) 2 ×ˢ Ω,
      (u q * deriv (fun y ↦ φ (q.1, y)) q.2 + uy q * φ q) = 0)

/-- Definitional characterization of `IsCompNSWeakSol`. -/
theorem isCompNSWeakSol_iff (mu : ℝ) (p : ℝ → ℝ) (ρ u uy : ℝ × ℝ → ℝ) (Ω : Set ℝ) :
    IsCompNSWeakSol mu p ρ u uy Ω ↔
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Iio (2 : ℝ) ×ˢ Ω →
        ((∫ q in Ioo (1 : ℝ) 2 ×ˢ Ω,
            (ρ q * deriv (fun t ↦ φ (t, q.2)) q.1 +
              ρ q * u q * deriv (fun y ↦ φ (q.1, y)) q.2)) +
          ∫ y in Ω, ρ (1, y) * φ (1, y) = 0) ∧
        ((∫ q in Ioo (1 : ℝ) 2 ×ˢ Ω,
            (ρ q * u q * deriv (fun t ↦ φ (t, q.2)) q.1 +
              (ρ q * (u q) ^ 2 + p (ρ q) - mu * uy q) * deriv (fun y ↦ φ (q.1, y)) q.2)) +
          ∫ y in Ω, ρ (1, y) * u (1, y) * φ (1, y) = 0) ∧
        (∫ q in Ioo (1 : ℝ) 2 ×ˢ Ω,
          (u q * deriv (fun y ↦ φ (q.1, y)) q.2 + uy q * φ q) = 0) := by
  rfl

/-- Rankine–Hugoniot reduction `(RHgd)` → `(RHmom)` across a contact discontinuity moving with
speed `s = u` and continuous velocity `[u] = 0`. -/
theorem compNS_rankineHugoniot_contact (mu : ℝ) (p : ℝ → ℝ)
    (ρL ρR uL uR uyL uyR s : ℝ) (hu : uR - uL = 0) (hs : uL = s) :
    (ρR * (uR - s) - ρL * (uL - s) = 0) ∧
    ((ρR * uR * (uR - s) - ρL * uL * (uL - s) =
        (-p ρR + mu * uyR) - (-p ρL + mu * uyL)) ↔
      (-p ρR + mu * uyR) - (-p ρL + mu * uyL) = 0) := by
  have huR : uR = s := by linarith
  rw [hs, huR]
  exact ⟨by ring, by simp [eq_comm]⟩

/-! ### 2. Lagrangian-to-Eulerian Correspondence, Remark 5.1 & Interface Properties -/

/-- Smooth Lagrangian-to-Eulerian correspondence `(transf)`: if `(w, v) = (y_x, y_t)` solves
`(longonev1)` smoothly at `(t, x)` with `w(t, x) ≠ 0`, and `(ρ, u)` satisfies
`u(t', y(t', x')) = y_t(t', x')`, `ρ(t', y(t', x')) = 1 / y_x(t', x')`, and `p(r) = -σ(1 / r)`,
then `(ρ, u)` solves `(compNS)` at `(t, y(t, x))`. -/
theorem lagrangian_to_eulerian_classical {mu t x : ℝ}
    {y ρ u : ℝ × ℝ → ℝ} {σ p : ℝ → ℝ}
    {w v wt vt vx σx visc_x ρt ρy ut uy uyy pρy : ℝ}
    (hw_ne : w ≠ 0)
    (hpσ : ∀ r, r ≠ 0 → p r = -σ (1 / r))
    (hy_t : HasDerivAt (fun t' ↦ y (t', x)) v t)
    (hy_x : HasDerivAt (fun x' ↦ y (t, x')) w x)
    (hw_eq : ∀ᶠ q in 𝓝 (t, x), deriv (fun x' ↦ y (q.1, x')) q.2 ≠ 0)
    (hv_eq_t : HasDerivAt (fun t' ↦ deriv (fun t'' ↦ y (t'', x)) t') vt t)
    (hw_t : HasDerivAt (fun t' ↦ deriv (fun x' ↦ y (t', x')) x) wt t)
    (hv_x : HasDerivAt (fun x' ↦ deriv (fun t' ↦ y (t', x')) t) vx x)
    (hρ_diff : DifferentiableAt ℝ ρ (t, y (t, x)))
    (hu_diff : DifferentiableAt ℝ u (t, y (t, x)))
    (hρ_t : HasDerivAt (fun t' ↦ ρ (t', y (t, x))) ρt t)
    (hρ_y : HasDerivAt (fun y' ↦ ρ (t, y')) ρy (y (t, x)))
    (hu_t : HasDerivAt (fun t' ↦ u (t', y (t, x))) ut t)
    (hu_y : HasDerivAt (fun y' ↦ u (t, y')) uy (y (t, x)))
    (hu_yy : HasDerivAt (fun y' ↦ deriv (fun y'' ↦ u (t, y'')) y') uyy (y (t, x)))
    (hpρ_y : HasDerivAt (fun y' ↦ p (ρ (t, y'))) pρy (y (t, x)))
    (hσ_x : HasDerivAt (fun x' ↦ σ (deriv (fun x'' ↦ y (t, x'')) x')) σx x)
    (hvisc_x : HasDerivAt
      (fun x' ↦ (mu / deriv (fun x'' ↦ y (t, x'')) x') *
        deriv (fun x'' ↦ deriv (fun t' ↦ y (t', x'')) t) x')
      visc_x x)
    (htransf_u : ∀ᶠ q in 𝓝 (t, x), u (q.1, y q) = deriv (fun t' ↦ y (t', q.2)) q.1)
    (htransf_ρ : ∀ᶠ q in 𝓝 (t, x), ρ (q.1, y q) = (deriv (fun x' ↦ y (q.1, x')) q.2)⁻¹)
    (htransf_uy : ∀ᶠ x' in 𝓝 x,
      deriv (fun y' ↦ u (t, y')) (y (t, x')) =
        (deriv (fun x'' ↦ y (t, x'')) x')⁻¹ *
          deriv (fun x'' ↦ deriv (fun t' ↦ y (t', x'')) t) x')
    (hlag_mass : wt = vx)
    (hlag_mom : vt = σx + visc_x) :
    (deriv (fun t' ↦ ρ (t', y (t, x))) t +
      deriv (fun y' ↦ ρ (t, y') * u (t, y')) (y (t, x)) = 0) ∧
    (deriv (fun t' ↦ ρ (t', y (t, x)) * u (t', y (t, x))) t +
      deriv (fun y' ↦ ρ (t, y') * (u (t, y')) ^ 2 + p (ρ (t, y'))) (y (t, x)) =
      mu * deriv (fun y' ↦ deriv (fun y'' ↦ u (t, y'')) y') (y (t, x))) := by
  have hcomp_t : ∀ {f : ℝ × ℝ → ℝ} {ft fy : ℝ}, DifferentiableAt ℝ f (t, y (t, x)) →
      HasDerivAt (fun t' ↦ f (t', y (t, x))) ft t →
      HasDerivAt (fun y' ↦ f (t, y')) fy (y (t, x)) →
      HasDerivAt (fun t' ↦ f (t', y (t', x))) (ft + fy * v) t := by
    intro f ft fy hfd hft hfy
    have hp0 : HasDerivAt (fun t' ↦ (t', y (t', x))) (1, v) t := (hasDerivAt_id' t).prodMk hy_t
    have hc := hfd.hasFDerivAt.comp_hasDerivAt t hp0
    have hp1 : HasDerivAt (fun t' ↦ (t', y (t, x))) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t (y (t, x)))
    have hp2 : HasDerivAt (fun y' ↦ (t, y')) (0, 1) (y (t, x)) :=
      (hasDerivAt_const (y (t, x)) t).prodMk (hasDerivAt_id' (y (t, x)))
    have h1 : fderiv ℝ f (t, y (t, x)) (1, 0) = ft :=
      (hfd.hasFDerivAt.comp_hasDerivAt t hp1).unique hft
    have h2 : fderiv ℝ f (t, y (t, x)) (0, 1) = fy :=
      (hfd.hasFDerivAt.comp_hasDerivAt (y (t, x)) hp2).unique hfy
    have hdecomp : ((1 : ℝ), v) = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hlin : fderiv ℝ f (t, y (t, x)) (1, v) = ft + fy * v := by
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2]; ring
    rwa [hlin] at hc
  have hu_at : u (t, y (t, x)) = v := by
    have h := htransf_u.self_of_nhds; rwa [hy_t.deriv] at h
  have hρ_at : ρ (t, y (t, x)) = w⁻¹ := by
    have h := htransf_ρ.self_of_nhds; rwa [hy_x.deriv] at h
  have hρ_t_ev : (fun t' ↦ ρ (t', y (t', x))) =ᶠ[𝓝 t]
      fun t' ↦ (deriv (fun x' ↦ y (t', x')) x)⁻¹ :=
    ((continuous_id.prodMk (continuous_const (y := x))).continuousAt).eventually htransf_ρ
  have hρ_chain : ρt + ρy * v = -(wt / w ^ 2) := by
    have h1 := hcomp_t hρ_diff hρ_t hρ_y
    have h2 : HasDerivAt (fun t' ↦ (deriv (fun x' ↦ y (t', x')) x)⁻¹) (-(wt / w ^ 2)) t := by
      convert hw_t.fun_inv (by rwa [hy_x.deriv]) using 1; rw [hy_x.deriv]; ring
    exact (h1.congr_of_eventuallyEq hρ_t_ev.symm).unique h2
  have hu_x_ev : (fun x' ↦ u (t, y (t, x'))) =ᶠ[𝓝 x]
      fun x' ↦ deriv (fun t' ↦ y (t', x')) t :=
    ((continuous_const (y := t)).prodMk continuous_id).continuousAt.eventually htransf_u
  have huy_eq : uy * w = vx :=
    ((hu_y.comp x hy_x).congr_of_eventuallyEq hu_x_ev.symm).unique hv_x
  have hu_t_ev : (fun t' ↦ u (t', y (t', x))) =ᶠ[𝓝 t]
      fun t' ↦ deriv (fun t'' ↦ y (t'', x)) t' :=
    ((continuous_id.prodMk (continuous_const (y := x))).continuousAt).eventually htransf_u
  have hut_chain : ut + uy * v = vt :=
    ((hcomp_t hu_diff hu_t hu_y).congr_of_eventuallyEq hu_t_ev.symm).unique hv_eq_t
  have hp_x_ev : (fun x' ↦ p (ρ (t, y (t, x')))) =ᶠ[𝓝 x]
      fun x' ↦ -σ (deriv (fun x'' ↦ y (t, x'')) x') := by
    have h1 := ((continuous_const (y := t)).prodMk continuous_id).continuousAt.eventually htransf_ρ
    have h2 := ((continuous_const (y := t)).prodMk continuous_id).continuousAt.eventually hw_eq
    filter_upwards [h1, h2] with x' hx1 hx2
    simp only [id_eq] at hx1 hx2
    rw [hx1, hpσ _ (inv_ne_zero hx2), one_div, inv_inv]
  have hp_chain : pρy * w = -σx :=
    ((hpρ_y.comp x hy_x).congr_of_eventuallyEq hp_x_ev.symm).unique hσ_x.fun_neg
  have huy_x_ev : (fun x' ↦ mu * deriv (fun y' ↦ u (t, y')) (y (t, x'))) =ᶠ[𝓝 x]
      fun x' ↦ (mu / deriv (fun x'' ↦ y (t, x'')) x') *
        deriv (fun x'' ↦ deriv (fun t' ↦ y (t', x'')) t) x' := by
    filter_upwards [htransf_uy] with x' hx'
    rw [hx', div_eq_mul_inv]; ring
  have huyy_chain : mu * (uyy * w) = visc_x :=
    (((hu_yy.comp x hy_x).const_mul mu).congr_of_eventuallyEq huy_x_ev.symm).unique hvisc_x
  have hmass_d := hρ_y.fun_mul hu_y
  have hmom_t_d := hρ_t.fun_mul hu_t
  have hmom_y_d : HasDerivAt (fun y' ↦ ρ (t, y') * (u (t, y')) ^ 2 + p (ρ (t, y')))
      (ρy * (u (t, y (t, x))) ^ 2 + ρ (t, y (t, x)) * (2 * u (t, y (t, x)) * uy) + pρy)
      (y (t, x)) := by
    have hsq : HasDerivAt (fun y' ↦ (u (t, y')) ^ 2) (2 * u (t, y (t, x)) * uy) (y (t, x)) := by
      convert hu_y.fun_pow 2 using 1; ring
    exact (hρ_y.fun_mul hsq).fun_add hpρ_y
  rw [hρ_t.deriv, hmass_d.deriv, hmom_t_d.deriv, hmom_y_d.deriv, hu_yy.deriv, hu_at, hρ_at]
  have hmass_eq : ρt + (ρy * v + w⁻¹ * uy) = 0 := by
    have h1 : wt = uy * w := by linarith
    rw [h1] at hρ_chain; field_simp [hw_ne] at hρ_chain ⊢; nlinarith
  refine ⟨hmass_eq, ?_⟩
  have hmom_eq : w⁻¹ * (ut + uy * v) + pρy = mu * uyy := by
    have h1 : vt = -pρy * w + mu * (uyy * w) := by linarith
    rw [← hut_chain] at h1; field_simp [hw_ne] at h1 ⊢; nlinarith
  have hcomb : ρt * v + w⁻¹ * ut + (ρy * v ^ 2 + w⁻¹ * (2 * v * uy) + pρy) =
      v * (ρt + (ρy * v + w⁻¹ * uy)) + (w⁻¹ * (ut + uy * v) + pρy) := by ring
  rw [hcomb, hmass_eq, mul_zero, zero_add, hmom_eq]

/-- Mean specific volume `v_0(θ) = θ * a + (1 - θ) * b`. -/
def eulerianV0 (θ a b : ℝ) : ℝ := θ * a + (1 - θ) * b

/-- Definitional formula for `eulerianV0`. -/
@[simp] theorem eulerianV0_apply (θ a b : ℝ) : eulerianV0 θ a b = θ * a + (1 - θ) * b := by rfl

/-- Exact Eulerian velocity `u(t, y) = y / t` (`eqnu`). -/
noncomputable def eulerianU (q : ℝ × ℝ) : ℝ := q.2 / q.1

/-- Definitional formula for `eulerianU`. -/
@[simp] theorem eulerianU_apply (t y : ℝ) : eulerianU (t, y) = y / t := by rfl

/-- Exact Eulerian periodic density `ρ(t, y)` (`eqnrho`). -/
noncomputable def eulerianRho (θ a b : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 / q.1) *
    periodicStep (a * θ / eulerianV0 θ a b) (1 / a) (1 / b) (q.2 / (q.1 * eulerianV0 θ a b))

/-- Definitional formula for `eulerianRho`. -/
theorem eulerianRho_apply (θ a b t y : ℝ) :
    eulerianRho θ a b (t, y) =
      (1 / t) *
        periodicStep (a * θ / eulerianV0 θ a b) (1 / a) (1 / b) (y / (t * eulerianV0 θ a b)) := by
  rfl

/-- Strict positivity of `eulerianV0 θ a b` when `0 < a, 0 < b, 0 < θ < 1`. -/
theorem eulerianV0_pos {θ a b : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha : 0 < a) (hb : 0 < b) :
    0 < eulerianV0 θ a b := by
  rw [eulerianV0_apply]; nlinarith

/-- The Eulerian phase fraction `θ_eul = a * θ / v_0(θ)` lies strictly in `(0, 1)`. -/
theorem eulerianTheta_mem_Ioo {θ a b : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha : 0 < a) (hb : 0 < b) :
    0 < a * θ / eulerianV0 θ a b ∧ a * θ / eulerianV0 θ a b < 1 := by
  have hv0 := eulerianV0_pos hθ0 hθ1 ha hb
  exact ⟨div_pos (mul_pos ha hθ0) hv0, (div_lt_one hv0).mpr (by rw [eulerianV0_apply]; nlinarith)⟩

/-- On every left subcell `0 < y / t - k v_0(θ) < a θ`, `eulerianRho θ a b (t, y) = 1 / (t * a)`,
matching `(eqnrho)` verbatim. -/
theorem eulerianRho_eq_left {θ a b t y : ℝ} {k : ℤ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (h1 : 0 < y / t - k * eulerianV0 θ a b) (h2 : y / t - k * eulerianV0 θ a b < a * θ) :
    eulerianRho θ a b (t, y) = 1 / (t * a) := by
  have hv0 := eulerianV0_pos hθ0 hθ1 ha hb
  have hte := eulerianTheta_mem_Ioo hθ0 hθ1 ha hb
  have hz1 : (k : ℝ) < y / (t * eulerianV0 θ a b) := by
    rw [← div_div, lt_div_iff₀ hv0]; linarith
  have hz2 : y / (t * eulerianV0 θ a b) < (k : ℝ) + a * θ / eulerianV0 θ a b := by
    rw [← div_div, div_lt_iff₀ hv0]
    have hr : ((k : ℝ) + a * θ / eulerianV0 θ a b) * eulerianV0 θ a b =
        k * eulerianV0 θ a b + a * θ := by field_simp [ne_of_gt hv0]
    linarith
  rw [eulerianRho_apply, periodicStep_eq_left (le_of_lt hte.2) hz1 hz2]
  field_simp [ne_of_gt ht, ne_of_gt ha]

/-- On every right subcell `a θ < y / t - k v_0(θ) < v_0(θ)`,
`eulerianRho θ a b (t, y) = 1 / (t * b)`, matching `(eqnrho)` verbatim. -/
theorem eulerianRho_eq_right {θ a b t y : ℝ} {k : ℤ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (h1 : a * θ < y / t - k * eulerianV0 θ a b)
    (h2 : y / t - k * eulerianV0 θ a b < eulerianV0 θ a b) :
    eulerianRho θ a b (t, y) = 1 / (t * b) := by
  have hv0 := eulerianV0_pos hθ0 hθ1 ha hb
  have hte := eulerianTheta_mem_Ioo hθ0 hθ1 ha hb
  have hz1 : (k : ℝ) + a * θ / eulerianV0 θ a b < y / (t * eulerianV0 θ a b) := by
    rw [← div_div, lt_div_iff₀ hv0]
    have hr : ((k : ℝ) + a * θ / eulerianV0 θ a b) * eulerianV0 θ a b =
        k * eulerianV0 θ a b + a * θ := by field_simp [ne_of_gt hv0]
    linarith
  have hz2 : y / (t * eulerianV0 θ a b) < (k : ℝ) + 1 := by
    rw [← div_div, div_lt_iff₀ hv0]; linarith
  rw [eulerianRho_apply, periodicStep_eq_right (le_of_lt hte.1) hz1 hz2]
  field_simp [ne_of_gt ht, ne_of_gt hb]

/-- The Eulerian fields `(eulerianU, eulerianRho)` match the Lagrangian-to-Eulerian transform
`(transf)` of `(eqny)`–`(eqnw)` on every interior cell. -/
theorem eulerian_matches_lagrangian_transform {θ a b t x : ℝ} {k : ℤ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hx : ((k : ℝ) < x ∧ x < k + θ) ∨ ((k : ℝ) + θ < x ∧ x < k + 1)) :
    let y : ℝ := t * periodicPrimitive θ a b x
    let v : ℝ := periodicPrimitive θ a b x
    let w : ℝ := t * periodicStep θ a b x
    eulerianU (t, y) = v ∧ eulerianRho θ a b (t, y) = 1 / w := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  refine ⟨by simp [eulerianU_apply, mul_div_cancel_left₀ _ ht_ne], ?_⟩
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hy : t * periodicPrimitive θ a b x / t =
        (k : ℝ) * eulerianV0 θ a b + (x - k) * a := by
      rw [mul_div_cancel_left₀ _ ht_ne, periodicPrimitive_eq_left (le_of_lt hθ1) (le_of_lt h1) h2]
      rfl
    rw [eulerianRho_eq_left hθ0 hθ1 ha hb ht (by rw [hy]; nlinarith) (by rw [hy]; nlinarith),
      periodicStep_eq_left (le_of_lt hθ1) h1 h2]
  · have hy : t * periodicPrimitive θ a b x / t =
        (k : ℝ) * eulerianV0 θ a b + θ * a + (x - k - θ) * b := by
      rw [mul_div_cancel_left₀ _ ht_ne, periodicPrimitive_eq_right (le_of_lt hθ0) (le_of_lt h1) h2]
      rfl
    rw [eulerianRho_eq_right hθ0 hθ1 ha hb ht (by rw [hy]; nlinarith)
        (by rw [hy, eulerianV0_apply]; nlinarith),
      periodicStep_eq_right (le_of_lt hθ0) h1 h2]

/-- **Remark 5.1**: for any `a > 0`, `ρ̄(t, y) = 1 / (t * a)` and `ū(t, y) = y / t` form an exact
classical solution of `(compNS)` on `{ (t, y) | t > 0 }`. -/
theorem remark_5_1_uniform_compNS (mu : ℝ) (p : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    IsCompNSClassicalSol mu p (fun q ↦ 1 / (q.1 * a)) eulerianU {q : ℝ × ℝ | 0 < q.1} := by
  intro ⟨t, y⟩ ht
  have ht_ne : t ≠ 0 := ne_of_gt ht; have ha_ne : a ≠ 0 := ne_of_gt ha
  have hd_ρt : HasDerivAt (fun t' : ℝ ↦ 1 / (t' * a)) (-1 / (t ^ 2 * a)) t := by
    have hmul : HasDerivAt (fun t' : ℝ ↦ t' * a) a t := by
      simpa using (hasDerivAt_id' t).mul_const a
    convert hmul.fun_inv (mul_ne_zero ht_ne ha_ne) using 1
    · ext t'; simp [one_div]
    · field_simp [ht_ne, ha_ne]
  have hd_ρuy : HasDerivAt (fun y' : ℝ ↦ 1 / (t * a) * (y' / t)) (1 / (t ^ 2 * a)) y := by
    convert (hasDerivAt_id' y).const_mul (1 / (t ^ 2 * a)) using 1
    · ext y'; field_simp [ht_ne, ha_ne]
    · ring
  have hd_ρut : HasDerivAt (fun t' : ℝ ↦ 1 / (t' * a) * (y / t')) (-2 * y / (t ^ 3 * a)) t := by
    convert (((hasDerivAt_id' t).fun_pow 2).fun_inv (pow_ne_zero 2 ht_ne)).const_mul (y / a) using 1
    · ext t'; by_cases h0 : t' = 0
      · simp [h0]
      · field_simp [h0, ha_ne]
    · field_simp [ht_ne, ha_ne]; ring
  have hd_ρu2y : HasDerivAt
      (fun y' : ℝ ↦ 1 / (t * a) * (y' / t) ^ 2 + p (1 / (t * a))) (2 * y / (t ^ 3 * a)) y := by
    have hsq : HasDerivAt (fun y' : ℝ ↦ y' ^ 2) (2 * y) y := by
      convert (hasDerivAt_id' y).fun_pow 2 using 1; ring
    convert (hsq.const_mul (1 / (t ^ 3 * a))).add_const (p (1 / (t * a))) using 1
    · ext y'; field_simp [ht_ne, ha_ne]
    · field_simp [ht_ne, ha_ne]
  have hd_uy : ∀ y' : ℝ, deriv (fun y'' : ℝ ↦ y'' / t) y' = 1 / t := fun y' ↦
    ((hasDerivAt_id' y').div_const t).deriv
  simp only [eulerianU_apply]
  rw [hd_ρt.deriv, hd_ρuy.deriv, hd_ρut.deriv, hd_ρu2y.deriv]
  simp only [hd_uy, deriv_const, mul_zero]
  constructor <;> ring

/-- Interface trajectory `ξ_k(t) = k * t * v_0(θ)`. -/
def eulerianXi (θ a b : ℝ) (k : ℤ) (t : ℝ) : ℝ :=
  (k : ℝ) * t * eulerianV0 θ a b

/-- Interface trajectory `ξ_{k, θ}(t) = k * t * v_0(θ) + t * a * θ`. -/
def eulerianXiTheta (θ a b : ℝ) (k : ℤ) (t : ℝ) : ℝ :=
  (k : ℝ) * t * eulerianV0 θ a b + t * a * θ

/-- Interface properties (ii)–(iii): `dξ_k/dt = u(t, ξ_k(t))` and
`dξ_{k, θ}/dt = u(t, ξ_{k, θ}(t))` for all `t ≠ 0`. -/
theorem eulerian_interface_speeds (θ a b : ℝ) (k : ℤ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (eulerianXi θ a b k) (eulerianU (t, eulerianXi θ a b k t)) t ∧
    HasDerivAt (eulerianXiTheta θ a b k) (eulerianU (t, eulerianXiTheta θ a b k t)) t := by
  constructor
  · have h : HasDerivAt (eulerianXi θ a b k) ((k : ℝ) * 1 * eulerianV0 θ a b) t :=
      ((hasDerivAt_id' t).const_mul (k : ℝ)).mul_const (eulerianV0 θ a b)
    convert h using 1
    simp only [eulerianU_apply, eulerianXi]; field_simp [ht]
  · have h : HasDerivAt (eulerianXiTheta θ a b k)
        ((k : ℝ) * 1 * eulerianV0 θ a b + 1 * a * θ) t :=
      (((hasDerivAt_id' t).const_mul (k : ℝ)).mul_const (eulerianV0 θ a b)).fun_add
        (((hasDerivAt_id' t).mul_const a).mul_const θ)
    convert h using 1
    simp only [eulerianU_apply, eulerianXiTheta]; field_simp [ht]

/-- Interface property (iv): `(eulerianRho θ a b, eulerianU)` satisfies `(compNS)` classically on
each open cell `I_k` and `J_k` (with `t > 0`). -/
theorem eulerian_classical_on_cells (mu : ℝ) (p : ℝ → ℝ) {θ a b : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha : 0 < a) (hb : 0 < b) (k : ℤ) :
    IsCompNSClassicalSol mu p (eulerianRho θ a b) eulerianU
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 - k * q.1 * eulerianV0 θ a b ∧
        q.2 - k * q.1 * eulerianV0 θ a b < q.1 * a * θ} ∧
    IsCompNSClassicalSol mu p (eulerianRho θ a b) eulerianU
      {q : ℝ × ℝ | 0 < q.1 ∧ q.1 * a * θ < q.2 - k * q.1 * eulerianV0 θ a b ∧
        q.2 - k * q.1 * eulerianV0 θ a b < q.1 * eulerianV0 θ a b} := by
  have hlocal : ∀ {c : ℝ} {q : ℝ × ℝ} {U : Set (ℝ × ℝ)}, IsOpen U → q ∈ U → 0 < q.1 → 0 < c →
      (∀ q' ∈ U, eulerianRho θ a b q' = 1 / (q'.1 * c)) →
      (deriv (fun t ↦ eulerianRho θ a b (t, q.2)) q.1 +
        deriv (fun y ↦ eulerianRho θ a b (q.1, y) * eulerianU (q.1, y)) q.2 = 0) ∧
      (deriv (fun t ↦ eulerianRho θ a b (t, q.2) * eulerianU (t, q.2)) q.1 +
        deriv (fun y ↦ eulerianRho θ a b (q.1, y) * (eulerianU (q.1, y)) ^ 2 +
          p (eulerianRho θ a b (q.1, y))) q.2 =
        mu * deriv (fun y ↦ deriv (fun y' ↦ eulerianU (q.1, y')) y) q.2) := by
    intro c ⟨t, y⟩ U hU hqU ht hc hEq
    have ht_ev : ∀ᶠ t' in 𝓝 t, (t', y) ∈ U :=
      ((continuous_id.prodMk continuous_const).continuousAt).eventually (hU.mem_nhds hqU)
    have hy_ev : ∀ᶠ y' in 𝓝 y, (t, y') ∈ U :=
      ((continuous_const.prodMk continuous_id).continuousAt).eventually (hU.mem_nhds hqU)
    have h1 : (fun t' ↦ eulerianRho θ a b (t', y)) =ᶠ[𝓝 t] fun t' ↦ 1 / (t' * c) := by
      filter_upwards [ht_ev] with t' ht'; exact hEq (t', y) ht'
    have h2 : (fun y' ↦ eulerianRho θ a b (t, y') * eulerianU (t, y')) =ᶠ[𝓝 y]
        fun y' ↦ 1 / (t * c) * eulerianU (t, y') := by
      filter_upwards [hy_ev] with y' hy'; rw [hEq (t, y') hy']
    have h3 : (fun t' ↦ eulerianRho θ a b (t', y) * eulerianU (t', y)) =ᶠ[𝓝 t]
        fun t' ↦ 1 / (t' * c) * eulerianU (t', y) := by
      filter_upwards [ht_ev] with t' ht'; rw [hEq (t', y) ht']
    have h4 : (fun y' ↦ eulerianRho θ a b (t, y') * (eulerianU (t, y')) ^ 2 +
          p (eulerianRho θ a b (t, y'))) =ᶠ[𝓝 y]
        fun y' ↦ 1 / (t * c) * (eulerianU (t, y')) ^ 2 + p (1 / (t * c)) := by
      filter_upwards [hy_ev] with y' hy'; rw [hEq (t, y') hy']
    rw [h1.deriv_eq, h2.deriv_eq, h3.deriv_eq, h4.deriv_eq]
    exact remark_5_1_uniform_compNS mu p hc (t, y) ht
  constructor
  · intro q hq
    set U : Set (ℝ × ℝ) := {q' | 0 < q'.1 ∧ 0 < q'.2 - k * q'.1 * eulerianV0 θ a b ∧
      q'.2 - k * q'.1 * eulerianV0 θ a b < q'.1 * a * θ}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const
            (continuous_snd.sub ((continuous_const.mul continuous_fst).mul continuous_const))).inter
          (isOpen_lt
            (continuous_snd.sub ((continuous_const.mul continuous_fst).mul continuous_const))
            ((continuous_fst.mul continuous_const).mul continuous_const)))
    refine hlocal hU hq hq.1 ha fun q' hq' ↦ eulerianRho_eq_left (k := k) hθ0 hθ1 ha hb hq'.1 ?_ ?_
    · rw [show q'.2 / q'.1 - k * eulerianV0 θ a b = (q'.2 - k * q'.1 * eulerianV0 θ a b) / q'.1
        from by field_simp [ne_of_gt hq'.1]]
      exact div_pos hq'.2.1 hq'.1
    · rw [show q'.2 / q'.1 - k * eulerianV0 θ a b = (q'.2 - k * q'.1 * eulerianV0 θ a b) / q'.1
        from by field_simp [ne_of_gt hq'.1], div_lt_iff₀ hq'.1]
      linarith [hq'.2.2]
  · intro q hq
    set U : Set (ℝ × ℝ) := {q' | 0 < q'.1 ∧ q'.1 * a * θ < q'.2 - k * q'.1 * eulerianV0 θ a b ∧
      q'.2 - k * q'.1 * eulerianV0 θ a b < q'.1 * eulerianV0 θ a b}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt ((continuous_fst.mul continuous_const).mul continuous_const)
            (continuous_snd.sub ((continuous_const.mul continuous_fst).mul continuous_const))).inter
          (isOpen_lt
            (continuous_snd.sub ((continuous_const.mul continuous_fst).mul continuous_const))
            (continuous_fst.mul continuous_const)))
    refine hlocal hU hq hq.1 hb fun q' hq' ↦ eulerianRho_eq_right (k := k) hθ0 hθ1 ha hb hq'.1 ?_ ?_
    · rw [show q'.2 / q'.1 - k * eulerianV0 θ a b = (q'.2 - k * q'.1 * eulerianV0 θ a b) / q'.1
        from by field_simp [ne_of_gt hq'.1], lt_div_iff₀ hq'.1]
      linarith [hq'.2.1]
    · rw [show q'.2 / q'.1 - k * eulerianV0 θ a b = (q'.2 - k * q'.1 * eulerianV0 θ a b) / q'.1
        from by field_simp [ne_of_gt hq'.1], div_lt_iff₀ hq'.1]
      linarith [hq'.2.2]

/-- Interface property (v): under hypothesis `(AP)`, the momentum Rankine–Hugoniot jump
condition `(RHmom)` holds across both `ξ_k` and `ξ_{k, θ}` for every `t ∈ [1, 2]`. -/
theorem eulerian_interface_rankineHugoniot (mu : ℝ) {p : ℝ → ℝ} {a b : ℝ}
    (hAP : ∀ t ∈ Icc (1 : ℝ) 2, p (1 / (a * t)) = p (1 / (b * t))) :
    ∀ t ∈ Icc (1 : ℝ) 2,
      ((-p (1 / (t * a)) + mu * (1 / t)) - (-p (1 / (t * b)) + mu * (1 / t)) = 0) ∧
      ((-p (1 / (t * b)) + mu * (1 / t)) - (-p (1 / (t * a)) + mu * (1 / t)) = 0) := by
  intro t ht
  have hp : p (1 / (t * a)) = p (1 / (t * b)) := by simpa [mul_comm] using hAP t ht
  rw [hp]
  exact ⟨by ring, by ring⟩

/-! ### 3. Proposition 5.2, Scaling Lemma & Restriction -/

private theorem isCompNSWeakSol_eulerian_core (mu : ℝ) {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Ioi (0 : ℝ))) {θ a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hAP : ∀ t ∈ Icc (1 : ℝ) 2, p (1 / (a * t)) = p (1 / (b * t))) :
    IsCompNSWeakSol mu p
      (fun q ↦ eulerianRho θ a b (q.1, s * q.2))
      eulerianU
      (fun q ↦ 1 / q.1)
      Set.univ := by
  set v0 := eulerianV0 θ a b
  set θe := a * θ / v0
  set R : ℝ → ℝ := fun z ↦ periodicStep θe (1 / a) (1 / b) (s * z / v0)
  have hR_meas : Measurable R :=
    (measurable_periodicStep θe (1 / a) (1 / b)).comp
      ((measurable_const.mul measurable_id).div_const v0)
  have hR_bound : ∀ z : ℝ, |R z| ≤ max |1 / a| |1 / b| := fun z ↦ abs_periodicStep_le _ _ _ _
  have hρ_eq : ∀ {t y : ℝ}, 0 < t →
      eulerianRho θ a b (t, s * y) = (1 / t) * R (y / t) := fun {t y} ht ↦ by
    simp only [eulerianRho_apply, R, v0, θe]; congr 2; field_simp [ne_of_gt ht]
  have hρ_one : ∀ y : ℝ, eulerianRho θ a b (1, s * y) = R y := fun y ↦ by
    simpa using hρ_eq zero_lt_one (y := y)
  have hp_eq : ∀ {t y : ℝ}, t ∈ Ioo (1 : ℝ) 2 →
      p (eulerianRho θ a b (t, s * y)) = p (1 / (a * t)) := fun {t y} ht ↦ by
    rw [eulerianRho_apply, periodicStep_apply]
    split_ifs
    · congr 1; field_simp [ne_of_gt (lt_trans zero_lt_one ht.1), ne_of_gt ha]
    · rw [hAP t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
      congr 1; field_simp [ne_of_gt (lt_trans zero_lt_one ht.1), ne_of_gt hb]
  set stress : ℝ → ℝ := fun t ↦ p (1 / (a * max t (1 / 2 : ℝ))) - mu / max t (1 / 2 : ℝ)
  have hstress_cont : Continuous stress := by
    have hpos : ∀ t : ℝ, 0 < max t (1 / 2 : ℝ) := fun t ↦
      lt_of_lt_of_le (by norm_num) (le_max_right t (1 / 2))
    exact (hp_cont.comp_continuous
      (continuous_const.div (continuous_const.mul (continuous_id.max continuous_const))
        fun t ↦ ne_of_gt (mul_pos ha (hpos t)))
      fun t ↦ div_pos zero_lt_one (mul_pos ha (hpos t))).sub
      (continuous_const.div (continuous_id.max continuous_const) fun t ↦ ne_of_gt (hpos t))
  obtain ⟨Mstr, hMstr⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hstress_cont.continuousOn
  intro φ hφ hsupp htsupp
  have hφ_t_cont : Continuous (fun q : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, q.2)) q.1) := by
    have heq : (fun q : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, q.2)) q.1) =
        fun q ↦ fderiv ℝ φ q (1, 0) :=
      funext fun ⟨t, y⟩ ↦ by
        have hp : HasDerivAt (fun t' ↦ (t', y)) (1, 0) t :=
          (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
        exact (((hφ.differentiable (by simp)) (t, y)).hasFDerivAt.comp_hasDerivAt t hp).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
      (hφ.continuous_fderiv (by simp))
  have hφ_y_cont : Continuous (fun q : ℝ × ℝ ↦ deriv (fun y ↦ φ (q.1, y)) q.2) := by
    have heq : (fun q : ℝ × ℝ ↦ deriv (fun y ↦ φ (q.1, y)) q.2) =
        fun q ↦ fderiv ℝ φ q (0, 1) :=
      funext fun ⟨t, y⟩ ↦ by
        have hp : HasDerivAt (fun y' ↦ (t, y')) (0, 1) y :=
          (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
        exact (((hφ.differentiable (by simp)) (t, y)).hasFDerivAt.comp_hasDerivAt y hp).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
      (hφ.continuous_fderiv (by simp))
  have hφ_at_two : ∀ y : ℝ, φ (2, y) = 0 := fun y ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [mem_Iio.mp (htsupp h).1]
  have hzero_out : ∀ q : ℝ × ℝ, q ∉ tsupport φ →
      deriv (fun t ↦ φ (t, q.2)) q.1 = 0 ∧ deriv (fun y ↦ φ (q.1, y)) q.2 = 0 := fun q hnot ↦ by
    have hev : φ =ᶠ[𝓝 q] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with r hr
      exact image_eq_zero_of_notMem_tsupport hr
    have h1 : (fun t ↦ φ (t, q.2)) =ᶠ[𝓝 q.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hev
    have h2 : (fun y ↦ φ (q.1, y)) =ᶠ[𝓝 q.2] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hev
    exact ⟨by simpa using h1.deriv_eq, by simpa using h2.deriv_eq⟩
  have hφ_t_supp : HasCompactSupport (fun q : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, q.2)) q.1) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun q hq ↦ by
      by_contra hnot; exact hq (hzero_out q hnot).1
  have hφ_y_supp : HasCompactSupport (fun q : ℝ × ℝ ↦ deriv (fun y ↦ φ (q.1, y)) q.2) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun q hq ↦ by
      by_contra hnot; exact hq (hzero_out q hnot).2
  have hslice_y : ∀ t : ℝ, ContDiff ℝ 1 (fun y ↦ φ (t, y)) ∧
      HasCompactSupport (fun y ↦ φ (t, y)) := fun t ↦
    ⟨(hφ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id),
      HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
        fun y hy ↦ ⟨(t, y), subset_tsupport φ hy, rfl⟩⟩
  obtain ⟨M, hM⟩ := hsupp.isBounded.subset_closedBall ((0 : ℝ), (0 : ℝ))
  set M' := max M 0
  have hsupp_bound : ∀ q : ℝ × ℝ, q ∈ tsupport φ → |q.2| ≤ M' := fun q hq ↦ by
    have hd : dist q (0, 0) ≤ M := Metric.mem_closedBall.mp (hM hq)
    rw [Prod.dist_eq] at hd
    have h2 : |q.2| ≤ dist q.2 0 := by rw [Real.dist_eq, sub_zero]
    exact le_trans h2 (le_trans (le_max_right _ _) (le_trans hd (le_max_left _ _)))
  -- Core transport identity via `y = t * z` change of variables
  have htransport : ∀ {g : ℝ → ℝ} {C : ℝ}, Measurable g → (∀ z : ℝ, |g z| ≤ C * (1 + |z|)) →
      IntegrableOn
        (fun q : ℝ × ℝ ↦ (1 / q.1) * g (q.2 / q.1) * deriv (fun t ↦ φ (t, q.2)) q.1 +
          (1 / q.1) * g (q.2 / q.1) * (q.2 / q.1) * deriv (fun y ↦ φ (q.1, y)) q.2)
        (Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ)) volume ∧
      ((∫ q in Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ),
          ((1 / q.1) * g (q.2 / q.1) * deriv (fun t ↦ φ (t, q.2)) q.1 +
            (1 / q.1) * g (q.2 / q.1) * (q.2 / q.1) * deriv (fun y ↦ φ (q.1, y)) q.2)) +
        ∫ y : ℝ, g y * φ (1, y) = 0) := by
    intro g C hg hC
    set C' := max C 0
    have hC' : ∀ z : ℝ, |g z| ≤ C' * (1 + |z|) := fun z ↦
      le_trans (hC z) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hint_orig : IntegrableOn
        (fun q : ℝ × ℝ ↦ (1 / q.1) * g (q.2 / q.1) * deriv (fun t ↦ φ (t, q.2)) q.1 +
          (1 / q.1) * g (q.2 / q.1) * (q.2 / q.1) * deriv (fun y ↦ φ (q.1, y)) q.2)
        (Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ)) volume := by
      have hm1 : Measurable (fun q : ℝ × ℝ ↦ (1 / q.1) * g (q.2 / q.1)) :=
        (measurable_const.div measurable_fst).mul (hg.comp (measurable_snd.div measurable_fst))
      have hm2 : Measurable (fun q : ℝ × ℝ ↦ q.2 / q.1) := measurable_snd.div measurable_fst
      have hi1 : IntegrableOn
          (fun q : ℝ × ℝ ↦ (1 / q.1) * g (q.2 / q.1) * deriv (fun t ↦ φ (t, q.2)) q.1)
          (Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ)) volume := by
        refine (((hφ_t_cont.integrable_of_hasCompactSupport hφ_t_supp).norm.const_mul
          (C' * (1 + M'))).integrableOn).mono'
          (hm1.aestronglyMeasurable.mul hφ_t_cont.aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq ↦ ?_
        by_cases hq_mem : q ∈ tsupport φ
        · have ht0 : 0 < q.1 := lt_trans zero_lt_one hq.1.1
          have hqdiv : |q.2 / q.1| ≤ M' := by
            rw [abs_div, abs_of_pos ht0]
            exact le_trans (div_le_self (abs_nonneg _) (le_of_lt hq.1.1)) (hsupp_bound q hq_mem)
          rw [norm_mul, Real.norm_eq_abs ((1 / q.1) * g (q.2 / q.1)), abs_mul,
            abs_of_pos (div_pos zero_lt_one ht0)]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1t : 1 / q.1 ≤ 1 := (div_le_one ht0).mpr (le_of_lt hq.1.1)
          calc (1 / q.1) * |g (q.2 / q.1)|
              ≤ 1 * (C' * (1 + |q.2 / q.1|)) :=
                mul_le_mul h1t (hC' _) (abs_nonneg _) zero_le_one
            _ ≤ C' * (1 + M') := by nlinarith [le_max_right C 0]
        · simp [(hzero_out q hq_mem).1]
      have hi2 : IntegrableOn
          (fun q : ℝ × ℝ ↦ (1 / q.1) * g (q.2 / q.1) * (q.2 / q.1) *
            deriv (fun y ↦ φ (q.1, y)) q.2)
          (Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ)) volume := by
        refine (((hφ_y_cont.integrable_of_hasCompactSupport hφ_y_supp).norm.const_mul
          (C' * (1 + M') * M')).integrableOn).mono'
          ((hm1.mul hm2).aestronglyMeasurable.mul hφ_y_cont.aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq ↦ ?_
        by_cases hq_mem : q ∈ tsupport φ
        · have ht0 : 0 < q.1 := lt_trans zero_lt_one hq.1.1
          have hqdiv : |q.2 / q.1| ≤ M' := by
            rw [abs_div, abs_of_pos ht0]
            exact le_trans (div_le_self (abs_nonneg _) (le_of_lt hq.1.1)) (hsupp_bound q hq_mem)
          rw [norm_mul, Real.norm_eq_abs ((1 / q.1) * g (q.2 / q.1) * (q.2 / q.1)),
            abs_mul, abs_mul, abs_of_pos (div_pos zero_lt_one ht0)]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1t : 1 / q.1 ≤ 1 := (div_le_one ht0).mpr (le_of_lt hq.1.1)
          have hC0 : 0 ≤ C' := le_max_right C 0
          have hM0 : 0 ≤ M' := le_max_right M 0
          have hpart : (1 / q.1) * |g (q.2 / q.1)| ≤ C' * (1 + M') := by
            calc (1 / q.1) * |g (q.2 / q.1)|
                ≤ 1 * (C' * (1 + |q.2 / q.1|)) :=
                  mul_le_mul h1t (hC' _) (abs_nonneg _) zero_le_one
              _ ≤ C' * (1 + M') := by nlinarith
          exact mul_le_mul hpart hqdiv (abs_nonneg _) (by positivity)
        · simp [(hzero_out q hq_mem).2]
      exact hi1.add hi2
    refine ⟨hint_orig, ?_⟩
    set H : ℝ × ℝ → ℝ := fun q ↦
      g q.2 * (deriv (fun t' ↦ φ (t', q.1 * q.2)) q.1 +
        q.2 * deriv (fun y' ↦ φ (q.1, y')) (q.1 * q.2))
    have hstep1 : ∫ q in Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ),
        ((1 / q.1) * g (q.2 / q.1) * deriv (fun t ↦ φ (t, q.2)) q.1 +
          (1 / q.1) * g (q.2 / q.1) * (q.2 / q.1) * deriv (fun y ↦ φ (q.1, y)) q.2) =
        ∫ t in Ioo (1 : ℝ) 2, ∫ z : ℝ, H (t, z) := by
      rw [Measure.volume_eq_prod, setIntegral_prod _ hint_orig]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only
      have ht0 : 0 < t := lt_trans zero_lt_one ht.1
      have hsub := Measure.integral_comp_mul_left
        (fun y : ℝ ↦ (1 / t) * g (y / t) * deriv (fun t' ↦ φ (t', y)) t +
          (1 / t) * g (y / t) * (y / t) * deriv (fun y' ↦ φ (t, y')) y) t
      simp only [abs_inv, abs_of_pos ht0, smul_eq_mul, Measure.restrict_univ] at hsub ⊢
      have hinv : ∫ y : ℝ, ((1 / t) * g (y / t) * deriv (fun t' ↦ φ (t', y)) t +
          (1 / t) * g (y / t) * (y / t) * deriv (fun y' ↦ φ (t, y')) y) =
          t * ∫ z : ℝ, ((1 / t) * g (t * z / t) * deriv (fun t' ↦ φ (t', t * z)) t +
            (1 / t) * g (t * z / t) * (t * z / t) * deriv (fun y' ↦ φ (t, y')) (t * z)) := by
        rw [hsub, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht0), one_mul]
      rw [hinv, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only; rw [mul_div_cancel_left₀ z (ne_of_gt ht0)]
      dsimp [H]; field_simp [ne_of_gt ht0]
    have hH_int : IntegrableOn H (Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
      have hcont_d : Continuous (fun q : ℝ × ℝ ↦
          deriv (fun t' ↦ φ (t', q.1 * q.2)) q.1 +
            q.2 * deriv (fun y' ↦ φ (q.1, y')) (q.1 * q.2)) :=
        (hφ_t_cont.comp (continuous_fst.prodMk (continuous_fst.mul continuous_snd))).add
          (continuous_snd.mul
            (hφ_y_cont.comp (continuous_fst.prodMk (continuous_fst.mul continuous_snd))))
      obtain ⟨D, hD⟩ := ((isCompact_Icc (a := (1 : ℝ)) (b := 2)).prod
        (isCompact_Icc (a := -M') (b := M'))).exists_bound_of_continuousOn hcont_d.continuousOn
      have hS_fin : (volume.prod volume) (Ioo (1 : ℝ) 2 ×ˢ Icc (-M') M') < ⊤ := by
        rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Icc_lt_top
      have hdom : IntegrableOn
          (Set.indicator (Ioo (1 : ℝ) 2 ×ˢ Icc (-M') M')
            (fun _ ↦ C' * (1 + M') * max D 0))
          (Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ)) (volume.prod volume) :=
        ((integrableOn_const hS_fin.ne).integrable_indicator
          (measurableSet_Ioo.prod measurableSet_Icc)).integrableOn
      refine hdom.mono' ((hg.comp measurable_snd).aestronglyMeasurable.mul
        hcont_d.aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq ↦ ?_
      by_cases hmem : q ∈ Ioo (1 : ℝ) 2 ×ˢ Icc (-M') M'
      · simp only [Set.indicator_of_mem hmem, H, norm_mul, Real.norm_eq_abs (g q.2)]
        have hzM : |q.2| ≤ M' := abs_le.mpr hmem.2
        have h1 : |g q.2| ≤ C' * (1 + M') := by
          have := hC' q.2; have hC0 : 0 ≤ C' := le_max_right C 0; nlinarith
        have h2 : ‖deriv (fun t' ↦ φ (t', q.1 * q.2)) q.1 +
            q.2 * deriv (fun y' ↦ φ (q.1, y')) (q.1 * q.2)‖ ≤ max D 0 :=
          le_trans (hD q ⟨⟨le_of_lt hq.1.1, le_of_lt hq.1.2⟩, hmem.2⟩) (le_max_left _ _)
        have hC0 : 0 ≤ C' := le_max_right C 0
        have hM0 : 0 ≤ M' := le_max_right M 0
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      · simp only [Set.indicator_of_notMem hmem, H]
        have hnot_tsupp : (q.1, q.1 * q.2) ∉ tsupport φ := fun hts ↦ by
          have hyM := hsupp_bound (q.1, q.1 * q.2) hts
          rw [abs_mul, abs_of_pos (lt_trans zero_lt_one hq.1.1)] at hyM
          exact hmem ⟨hq.1, abs_le.mp (by nlinarith [hq.1.1, abs_nonneg q.2])⟩
        obtain ⟨hd1, hd2⟩ := hzero_out (q.1, q.1 * q.2) hnot_tsupp
        simp [hd1, hd2]
    rw [hstep1]
    have hswap : (∫ t in Ioo (1 : ℝ) 2, ∫ z : ℝ, H (t, z)) =
        ∫ z : ℝ, ∫ t in Ioo (1 : ℝ) 2, H (t, z) := by
      have h1 := setIntegral_prod H hH_int
      have h2 : ∫ q in Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ), H q ∂(volume.prod volume) =
          ∫ z in (univ : Set ℝ), ∫ t in Ioo (1 : ℝ) 2, H (t, z) := by
        rw [← Measure.prod_restrict]
        exact integral_prod_symm H (by rwa [Measure.prod_restrict])
      simpa [Measure.restrict_univ] using h1.symm.trans h2
    rw [hswap]
    have hftc : ∀ z : ℝ, ∫ t in Ioo (1 : ℝ) 2, H (t, z) = -(g z * φ (1, z)) := by
      intro z
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      have hchain : ∀ t ∈ uIcc (1 : ℝ) 2,
          HasDerivAt (fun r ↦ φ (r, r * z))
            (deriv (fun t' ↦ φ (t', t * z)) t + z * deriv (fun y' ↦ φ (t, y')) (t * z)) t := by
        intro t _
        have hz : HasDerivAt (fun r : ℝ ↦ r * z) z t := by
          simpa using (hasDerivAt_id' t).mul_const z
        have hpair : HasDerivAt (fun r : ℝ ↦ (r, r * z)) (1, z) t := (hasDerivAt_id' t).prodMk hz
        have hp1 : HasDerivAt (fun t' ↦ (t', t * z)) (1, 0) t :=
          (hasDerivAt_id' t).prodMk (hasDerivAt_const t (t * z))
        have hp2 : HasDerivAt (fun y' ↦ (t, y')) (0, 1) (t * z) :=
          (hasDerivAt_const (t * z) t).prodMk (hasDerivAt_id' (t * z))
        have hf := ((hφ.differentiable (by simp)) (t, t * z)).hasFDerivAt
        have h1 : fderiv ℝ φ (t, t * z) (1, 0) = deriv (fun t' ↦ φ (t', t * z)) t :=
          (hf.comp_hasDerivAt t hp1).deriv.symm
        have h2 : fderiv ℝ φ (t, t * z) (0, 1) = deriv (fun y' ↦ φ (t, y')) (t * z) :=
          (hf.comp_hasDerivAt (t * z) hp2).deriv.symm
        have hdecomp : ((1 : ℝ), z) = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + z • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        have hlin : fderiv ℝ φ (t, t * z) (1, z) =
            deriv (fun t' ↦ φ (t', t * z)) t + z * deriv (fun y' ↦ φ (t, y')) (t * z) := by
          rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2]; ring
        have hc := hf.comp_hasDerivAt t hpair; rwa [hlin] at hc
      have hcont_z : Continuous (fun t ↦
          deriv (fun t' ↦ φ (t', t * z)) t + z * deriv (fun y' ↦ φ (t, y')) (t * z)) :=
        (hφ_t_cont.comp (continuous_id.prodMk (continuous_id.mul continuous_const))).add
          (continuous_const.mul
            (hφ_y_cont.comp (continuous_id.prodMk (continuous_id.mul continuous_const))))
      have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hchain
        (hcont_z.intervalIntegrable 1 2)
      rw [hφ_at_two (2 * z), one_mul, zero_sub] at h0
      dsimp [H]; rw [intervalIntegral.integral_const_mul, h0]; ring
    simp_rw [hftc]
    rw [integral_neg, neg_add_cancel]
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Mass conservation
    have hcongr1 : ∫ q in Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ),
        (eulerianRho θ a b (q.1, s * q.2) * deriv (fun t ↦ φ (t, q.2)) q.1 +
          eulerianRho θ a b (q.1, s * q.2) * eulerianU q * deriv (fun y ↦ φ (q.1, y)) q.2) =
        ∫ q in Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ),
          ((1 / q.1) * R (q.2 / q.1) * deriv (fun t ↦ φ (t, q.2)) q.1 +
            (1 / q.1) * R (q.2 / q.1) * (q.2 / q.1) * deriv (fun y ↦ φ (q.1, y)) q.2) :=
      setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq ↦ by
        rw [hρ_eq (lt_trans zero_lt_one hq.1.1), eulerianU_apply]
    have hcongr2 : ∫ y in (univ : Set ℝ), eulerianRho θ a b (1, s * y) * φ (1, y) =
        ∫ y : ℝ, R y * φ (1, y) := by simp [Measure.restrict_univ, hρ_one]
    rw [hcongr1, hcongr2]
    exact (htransport hR_meas (C := max |1 / a| |1 / b|) fun z ↦
      le_trans (hR_bound z) (by
        have hM0 : 0 ≤ max |1 / a| |1 / b| := le_trans (abs_nonneg _) (le_max_left _ _)
        nlinarith [abs_nonneg z])).2
  · -- 2. Momentum conservation
    set g2 : ℝ → ℝ := fun z ↦ R z * z
    have hg2_meas : Measurable g2 := hR_meas.mul measurable_id
    have hg2_bound : ∀ z : ℝ, |g2 z| ≤ max |1 / a| |1 / b| * (1 + |z|) := fun z ↦ by
      rw [abs_mul]
      have hM0 : 0 ≤ max |1 / a| |1 / b| := le_trans (abs_nonneg _) (le_max_left _ _)
      nlinarith [hR_bound z, abs_nonneg z]
    obtain ⟨hint_adv, hadv_eq⟩ := htransport hg2_meas hg2_bound
    have hint_str : IntegrableOn
        (fun q : ℝ × ℝ ↦ stress q.1 * deriv (fun y ↦ φ (q.1, y)) q.2)
        (Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ)) volume := by
      refine (((hφ_y_cont.integrable_of_hasCompactSupport hφ_y_supp).norm.const_mul
        (max Mstr 0)).integrableOn).mono'
        ((hstress_cont.measurable.comp measurable_fst).aestronglyMeasurable.mul
          hφ_y_cont.aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq ↦ ?_
      rw [norm_mul, Real.norm_eq_abs (stress q.1)]
      exact mul_le_mul_of_nonneg_right
        (le_trans (by simpa [Real.norm_eq_abs] using hMstr q.1 ⟨le_of_lt hq.1.1, le_of_lt hq.1.2⟩)
          (le_max_left _ _))
        (norm_nonneg _)
    have hcongr1 : ∫ q in Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ),
        (eulerianRho θ a b (q.1, s * q.2) * eulerianU q * deriv (fun t ↦ φ (t, q.2)) q.1 +
          (eulerianRho θ a b (q.1, s * q.2) * (eulerianU q) ^ 2 +
            p (eulerianRho θ a b (q.1, s * q.2)) - mu * (1 / q.1)) *
            deriv (fun y ↦ φ (q.1, y)) q.2) =
        ∫ q in Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ),
          (((1 / q.1) * g2 (q.2 / q.1) * deriv (fun t ↦ φ (t, q.2)) q.1 +
            (1 / q.1) * g2 (q.2 / q.1) * (q.2 / q.1) * deriv (fun y ↦ φ (q.1, y)) q.2) +
            stress q.1 * deriv (fun y ↦ φ (q.1, y)) q.2) :=
      setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq ↦ by
        have hmax : max q.1 (1 / 2 : ℝ) = q.1 := max_eq_left (by linarith [hq.1.1])
        rw [hp_eq hq.1, hρ_eq (lt_trans zero_lt_one hq.1.1), eulerianU_apply]
        simp only [g2, stress, hmax]; ring
    have hstr_zero : ∫ q in Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ),
        stress q.1 * deriv (fun y ↦ φ (q.1, y)) q.2 = 0 := by
      rw [Measure.volume_eq_prod, setIntegral_prod _ hint_str]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
      dsimp only; obtain ⟨hcd, hcs⟩ := hslice_y t
      simp only [Measure.restrict_univ]
      rw [integral_const_mul, integral_deriv_eq_zero_of_hasCompactSupport hcd hcs, mul_zero]
    have hcongr2 : ∫ y in (univ : Set ℝ),
        eulerianRho θ a b (1, s * y) * eulerianU (1, y) * φ (1, y) =
        ∫ y : ℝ, g2 y * φ (1, y) := by
      simp [Measure.restrict_univ, hρ_one, eulerianU_apply, g2]
    rw [hcongr1, integral_add hint_adv hint_str, hstr_zero, add_zero, hcongr2]
    exact hadv_eq
  · -- 3. Weak velocity gradient
    have hint_grad : IntegrableOn
        (fun q : ℝ × ℝ ↦ eulerianU q * deriv (fun y ↦ φ (q.1, y)) q.2 + (1 / q.1) * φ q)
        (Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ)) volume := by
      have hi1 : IntegrableOn (fun q : ℝ × ℝ ↦ (q.2 / q.1) * deriv (fun y ↦ φ (q.1, y)) q.2)
          (Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ)) volume := by
        refine (((hφ_y_cont.integrable_of_hasCompactSupport hφ_y_supp).norm.const_mul
          M').integrableOn).mono'
          ((measurable_snd.div measurable_fst).aestronglyMeasurable.mul
            hφ_y_cont.aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq ↦ ?_
        by_cases hq_mem : q ∈ tsupport φ
        · have ht0 : 0 < q.1 := lt_trans zero_lt_one hq.1.1
          rw [norm_mul, Real.norm_eq_abs (q.2 / q.1), abs_div, abs_of_pos ht0]
          exact mul_le_mul_of_nonneg_right
            (le_trans (div_le_self (abs_nonneg _) (le_of_lt hq.1.1)) (hsupp_bound q hq_mem))
            (norm_nonneg _)
        · simp [(hzero_out q hq_mem).2]
      have hi2 : IntegrableOn (fun q : ℝ × ℝ ↦ (1 / q.1) * φ q)
          (Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ)) volume := by
        refine ((hφ.continuous.integrable_of_hasCompactSupport hsupp).norm.integrableOn).mono'
          ((measurable_const.div measurable_fst).aestronglyMeasurable.mul
            hφ.continuous.aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq ↦ ?_
        have ht0 : 0 < q.1 := lt_trans zero_lt_one hq.1.1
        rw [norm_mul, Real.norm_eq_abs (1 / q.1), abs_of_pos (div_pos zero_lt_one ht0)]
        calc (1 / q.1) * ‖φ q‖ ≤ 1 * ‖φ q‖ :=
              mul_le_mul_of_nonneg_right ((div_le_one ht0).mpr (le_of_lt hq.1.1)) (norm_nonneg _)
          _ = ‖φ q‖ := one_mul _
      exact hi1.add hi2
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint_grad]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    dsimp only; obtain ⟨hcd, hcs⟩ := hslice_y t
    have hg_cd : ContDiff ℝ 1 (fun y : ℝ ↦ (y / t) * φ (t, y)) :=
      (contDiff_id.div_const t).mul hcd
    have hderiv_eq : ∀ y : ℝ, deriv (fun y' : ℝ ↦ (y' / t) * φ (t, y')) y =
        (y / t) * deriv (fun y' ↦ φ (t, y')) y + (1 / t) * φ (t, y) := fun y ↦ by
      have h1 : HasDerivAt (fun y' : ℝ ↦ y' / t) (1 / t) y := (hasDerivAt_id' y).div_const t
      have h2 := (hcd.differentiable one_ne_zero y).hasDerivAt
      rw [(h1.fun_mul h2).deriv]; ring
    simp only [Measure.restrict_univ, eulerianU_apply]
    have h0 := integral_deriv_eq_zero_of_hasCompactSupport hg_cd hcs.mul_left
    simp_rw [hderiv_eq] at h0
    exact h0

/-- **Proposition 5.2**: under hypothesis `(AP)` (and continuity of `p` on `(0, ∞)`), for
`0 < a < 2a < b` and `0 < θ < 1`, `(eulerianRho θ a b, eulerianU)` is a weak solution of the
compressible Navier–Stokes system `(compNS)` on `[1, 2] × ℝ`. -/
theorem proposition_5_2_eulerian_weakSol (mu : ℝ) {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Ioi (0 : ℝ))) {θ a b : ℝ}
    (ha : 0 < a) (hab : 2 * a < b)
    (hAP : ∀ t ∈ Icc (1 : ℝ) 2, p (1 / (a * t)) = p (1 / (b * t))) :
    IsCompNSWeakSol mu p (eulerianRho θ a b) eulerianU (fun q ↦ 1 / q.1) Set.univ := by
  have hb : 0 < b := by linarith
  simpa using isCompNSWeakSol_eulerian_core (θ := θ) (s := 1) mu hp_cont ha hb hAP

/-- Restricting a weak solution of `(compNS)` from `ℝ` to any open spatial domain `Ω ⊆ ℝ`. -/
theorem isCompNSWeakSol_restrict {mu : ℝ} {p : ℝ → ℝ} {ρ u uy : ℝ × ℝ → ℝ}
    (hw : IsCompNSWeakSol mu p ρ u uy Set.univ) {Ω : Set ℝ} (hΩ : IsOpen Ω) :
    IsCompNSWeakSol mu p ρ u uy Ω := by
  intro φ hφ hsupp htsupp
  obtain ⟨h1, h2, h3⟩ := hw φ hφ hsupp fun q hq ↦ ⟨(htsupp hq).1, mem_univ _⟩
  have hzero_out : ∀ q : ℝ × ℝ, q.2 ∉ Ω →
      φ q = 0 ∧ deriv (fun t ↦ φ (t, q.2)) q.1 = 0 ∧ deriv (fun y ↦ φ (q.1, y)) q.2 = 0 := by
    intro q hq
    have hnot : q ∉ tsupport φ := fun h ↦ hq (htsupp h).2
    have hev : φ =ᶠ[𝓝 q] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with r hr
      exact image_eq_zero_of_notMem_tsupport hr
    have ht0 : (fun t ↦ φ (t, q.2)) =ᶠ[𝓝 q.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hev
    have hy0 : (fun y ↦ φ (q.1, y)) =ᶠ[𝓝 q.2] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hev
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      by simpa using ht0.deriv_eq, by simpa using hy0.deriv_eq⟩
  have hred2D : ∀ F : ℝ × ℝ → ℝ, (∀ q : ℝ × ℝ, q.2 ∉ Ω → F q = 0) →
      ∫ q in Ioo (1 : ℝ) 2 ×ˢ Ω, F q = ∫ q in Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ), F q := by
    intro F hF
    rw [← integral_indicator (measurableSet_Ioo.prod hΩ.measurableSet),
      ← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    by_cases h1' : q.1 ∈ Ioo (1 : ℝ) 2 <;> by_cases h2' : q.2 ∈ Ω <;> simp [h1', h2', hF q]
  have hred1D : ∀ G : ℝ → ℝ, (∀ y : ℝ, y ∉ Ω → G y = 0) →
      ∫ y in Ω, G y = ∫ y in (univ : Set ℝ), G y := by
    intro G hG
    rw [← integral_indicator hΩ.measurableSet, Measure.restrict_univ]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ω <;> simp [hy, hG]
  refine ⟨?_, ?_, ?_⟩
  · rw [hred2D _ fun q hq ↦ by simp [(hzero_out q hq).2.1, (hzero_out q hq).2.2],
      hred1D _ fun y hy ↦ by simp [(hzero_out (1, y) hy).1]]
    exact h1
  · rw [hred2D _ fun q hq ↦ by simp [(hzero_out q hq).2.1, (hzero_out q hq).2.2],
      hred1D _ fun y hy ↦ by simp [(hzero_out (1, y) hy).1]]
    exact h2
  · rw [hred2D _ fun q hq ↦ by simp [(hzero_out q hq).1, (hzero_out q hq).2.2]]
    exact h3

/-- **Scaling Lemma `(weak1)` → `(newweak1)`** for the weak continuity (mass) equation:
introducing `ϕ(t, y) = s⁻¹ φ(t, s⁻¹ y)` (`s > 0`) and changing variables `y = s * y'` proves
that `(ρ(t, s y), s⁻¹ u(t, s y))` satisfies the weak mass equation whenever `(ρ, u)` does. -/
theorem isCompNSWeakSol_mass_rescale {ρ u : ℝ × ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hmass : ∀ ϕ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ϕ → HasCompactSupport ϕ →
      tsupport ϕ ⊆ Iio (2 : ℝ) ×ˢ (univ : Set ℝ) →
      (∫ q in Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ),
        (ρ q * deriv (fun t ↦ ϕ (t, q.2)) q.1 +
          ρ q * u q * deriv (fun y ↦ ϕ (q.1, y)) q.2)) +
      ∫ y in (univ : Set ℝ), ρ (1, y) * ϕ (1, y) = 0) :
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Iio (2 : ℝ) ×ˢ (univ : Set ℝ) →
      (∫ q in Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ),
        (ρ (q.1, s * q.2) * deriv (fun t ↦ φ (t, q.2)) q.1 +
          ρ (q.1, s * q.2) * (s⁻¹ * u (q.1, s * q.2)) * deriv (fun y ↦ φ (q.1, y)) q.2)) +
      ∫ y in (univ : Set ℝ), ρ (1, s * y) * φ (1, y) = 0 := by
  intro φ hφ hsupp htsupp
  have hs_ne : s ≠ 0 := ne_of_gt hs
  set ϕ : ℝ × ℝ → ℝ := fun q ↦ s⁻¹ * φ (q.1, s⁻¹ * q.2)
  have hϕ_cd : ContDiff ℝ (⊤ : ℕ∞) ϕ :=
    contDiff_const.mul (hφ.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
  have hϕ_cs : HasCompactSupport ϕ := by
    have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.1, s * q.2)) :=
      continuous_fst.prodMk (continuous_const.mul continuous_snd)
    refine HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image hmap)
      fun q hq ↦ ⟨(q.1, s⁻¹ * q.2), subset_tsupport φ (right_ne_zero_of_mul hq), ?_⟩
    ext
    · rfl
    · simp [mul_inv_cancel_left₀ hs_ne]
  have hϕ_ts : tsupport ϕ ⊆ Iio (2 : ℝ) ×ˢ (univ : Set ℝ) := by
    have hpre : tsupport ϕ ⊆ (fun q : ℝ × ℝ ↦ (q.1, s⁻¹ * q.2)) ⁻¹' tsupport φ :=
      closure_minimal (fun q hq ↦ subset_tsupport φ (right_ne_zero_of_mul hq))
        ((isClosed_tsupport φ).preimage
          (continuous_fst.prodMk (continuous_const.mul continuous_snd)))
    exact fun q hq ↦ ⟨(htsupp (hpre hq)).1, mem_univ _⟩
  have h0 := hmass ϕ hϕ_cd hϕ_cs hϕ_ts
  have hd_t : ∀ t y : ℝ, deriv (fun t' ↦ ϕ (t', y)) t = s⁻¹ * deriv (fun t' ↦ φ (t', s⁻¹ * y)) t :=
    fun t y ↦ by
      have hp : HasDerivAt (fun t' ↦ (t', s⁻¹ * y)) (1, 0) t :=
        (hasDerivAt_id' t).prodMk (hasDerivAt_const t (s⁻¹ * y))
      have hφt := ((hφ.differentiable (by simp)) (t, s⁻¹ * y)).hasFDerivAt.comp_hasDerivAt t hp
      exact deriv_const_mul _ hφt.differentiableAt
  have hd_y : ∀ t y : ℝ,
      deriv (fun y' ↦ ϕ (t, y')) y =
        s⁻¹ * (s⁻¹ * deriv (fun y' ↦ φ (t, y')) (s⁻¹ * y)) := fun t y ↦ by
    have hp : HasDerivAt (fun z ↦ (t, z)) (0, 1) (s⁻¹ * y) :=
      (hasDerivAt_const (s⁻¹ * y) t).prodMk (hasDerivAt_id' (s⁻¹ * y))
    have hφy : HasDerivAt (fun z ↦ φ (t, z)) (deriv (fun z ↦ φ (t, z)) (s⁻¹ * y)) (s⁻¹ * y) :=
      (((hφ.differentiable (by simp)) (t, s⁻¹ * y)).hasFDerivAt.comp_hasDerivAt (s⁻¹ * y)
        hp).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun y' ↦ ϕ (t, y'))
        (s⁻¹ * (deriv (fun z ↦ φ (t, z)) (s⁻¹ * y) * (s⁻¹ * 1))) y :=
      (hφy.comp y ((hasDerivAt_id' y).const_mul s⁻¹)).const_mul s⁻¹
    rw [hcomp.deriv]; ring
  have hmp1 : MeasurePreserving (fun y : ℝ ↦ s * y) volume (ENNReal.ofReal s⁻¹ • volume) :=
    ⟨measurable_const.mul measurable_id, by
      simpa [abs_inv, abs_of_pos hs] using Real.map_volume_mul_left hs_ne⟩
  have hmp_sw : MeasurePreserving (Prod.map (fun y : ℝ ↦ s * y) (id : ℝ → ℝ))
      (volume.prod volume) (ENNReal.ofReal s⁻¹ • (volume.prod volume)) := by
    rw [← Measure.prod_smul_left]; exact hmp1.prod (MeasurePreserving.id volume)
  have hmp2 : MeasurePreserving (fun q : ℝ × ℝ ↦ (q.1, s * q.2)) volume
      (ENNReal.ofReal s⁻¹ • volume) := by
    rw [Measure.volume_eq_prod]
    have hsw : MeasurePreserving Prod.swap ((volume : Measure ℝ).prod volume)
        ((volume : Measure ℝ).prod volume) := Measure.measurePreserving_swap
    simpa [Function.comp_def, Prod.swap] using
      (hsw.smul_measure (ENNReal.ofReal s⁻¹)).comp (hmp_sw.comp hsw)
  set e : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.mulLeft₀ s hs_ne)
  have hpre_eq : (fun q : ℝ × ℝ ↦ (q.1, s * q.2)) ⁻¹' (Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ)) =
      Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ) := by ext ⟨t, y⟩; simp
  have hcov2D := hmp2.setIntegral_preimage_emb e.measurableEmbedding
    (fun q : ℝ × ℝ ↦ ρ q * deriv (fun t ↦ ϕ (t, q.2)) q.1 +
      ρ q * u q * deriv (fun y ↦ ϕ (q.1, y)) q.2)
    (Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ))
  rw [hpre_eq, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt hs))] at hcov2D
  have hL2D : ∫ q in Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ),
      (ρ q * deriv (fun t ↦ ϕ (t, q.2)) q.1 + ρ q * u q * deriv (fun y ↦ ϕ (q.1, y)) q.2) =
      ∫ q in Ioo (1 : ℝ) 2 ×ˢ (univ : Set ℝ),
        (ρ (q.1, s * q.2) * deriv (fun t ↦ φ (t, q.2)) q.1 +
          ρ (q.1, s * q.2) * (s⁻¹ * u (q.1, s * q.2)) * deriv (fun y ↦ φ (q.1, y)) q.2) := by
    have hmul := congrArg (s * ·) hcov2D
    rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul, ← integral_const_mul] at hmul
    rw [← hmul]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q _ ↦ ?_
    simp only [hd_t, hd_y, inv_mul_cancel_left₀ hs_ne]; field_simp [hs_ne]
  have hL1D : ∫ y in (univ : Set ℝ), ρ (1, y) * ϕ (1, y) =
      ∫ y in (univ : Set ℝ), ρ (1, s * y) * φ (1, y) := by
    simp only [Measure.restrict_univ, ϕ]
    have hsub := Measure.integral_comp_mul_left (fun y : ℝ ↦ ρ (1, y) * (s⁻¹ * φ (1, s⁻¹ * y))) s
    simp only [abs_inv, abs_of_pos hs, smul_eq_mul] at hsub
    have h1 := congrArg (s * ·) hsub
    rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul, ← integral_const_mul] at h1
    rw [← h1]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [inv_mul_cancel_left₀ hs_ne]; field_simp [hs_ne]
  rw [← hL2D, ← hL1D]; exact h0

/-! ### 4. Rescaled Oscillatory Solutions, Erratum 2, Theorem 5.3 & Remark 5.4 -/

/-- Rescaled Eulerian density sequence `ρ_n(t, y) = ρ(t, (n + 1) y)` (`oscisol`). -/
noncomputable def eulerianRhoSeq (θ a b : ℝ) (n : ℕ) (q : ℝ × ℝ) : ℝ :=
  eulerianRho θ a b (q.1, ((n : ℝ) + 1) * q.2)

/-- Rescaled Eulerian velocity sequence `u_n(t, y) = (n + 1)⁻¹ u(t, (n + 1) y)` (`oscisol`). -/
noncomputable def eulerianUSeq (n : ℕ) (q : ℝ × ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * eulerianU (q.1, ((n : ℝ) + 1) * q.2)

/-- Definitional formula for `eulerianRhoSeq`. -/
theorem eulerianRhoSeq_apply (θ a b : ℝ) (n : ℕ) (t y : ℝ) :
    eulerianRhoSeq θ a b n (t, y) = eulerianRho θ a b (t, ((n : ℝ) + 1) * y) := by rfl

/-- `eulerianUSeq n (t, y)` simplifies identically to `y / t` for every `n : ℕ`. -/
@[simp] theorem eulerianUSeq_eq (n : ℕ) (t y : ℝ) : eulerianUSeq n (t, y) = y / t := by
  have hs : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [eulerianUSeq, eulerianU_apply]; field_simp [hs]

/-- Each rescaled pair `(ρ_n, u_n)` is a weak solution of `(compNS)` on any open spatial domain
`Ω ⊆ ℝ` (in particular `Ω = Set.univ` and `Ω = Ioo (-1) 1`). -/
theorem isCompNSWeakSol_eulerianSeq (mu : ℝ) {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Ioi (0 : ℝ))) {θ a b : ℝ}
    (ha : 0 < a) (hab : 2 * a < b)
    (hAP : ∀ t ∈ Icc (1 : ℝ) 2, p (1 / (a * t)) = p (1 / (b * t)))
    (n : ℕ) {Ω : Set ℝ} (hΩ : IsOpen Ω) :
    IsCompNSWeakSol mu p (eulerianRhoSeq θ a b n) (eulerianUSeq n) (fun q ↦ 1 / q.1) Ω := by
  have hb : 0 < b := by linarith
  have h1 := isCompNSWeakSol_restrict
    (isCompNSWeakSol_eulerian_core (θ := θ) (s := (n : ℝ) + 1) mu hp_cont ha hb hAP) hΩ
  have hu_eq : eulerianU = eulerianUSeq n := funext fun ⟨t, y⟩ ↦ by simp
  rwa [hu_eq] at h1

/-- **Repaired Weak-$\star$ Convergence (Section 5.2)**: on `Q = (1, 2) × (-1, 1)`, the rescaled
Eulerian density sequence `ρ_n` converges weakly-$\star$ in `L^∞(Q)` to
`1 / (t * (θ a + (1 - θ) b)) = 1 / (t * v_0(θ))`. -/
theorem tendsto_eulerianRhoSeq_weakStar {θ a b : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha : 0 < a) (hb : 0 < b)
    {ψ : ℝ × ℝ → ℝ}
    (hψ : IntegrableOn ψ (Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1) (volume.prod volume)) :
    Tendsto (fun n : ℕ ↦
      ∫ q in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1, ψ q * eulerianRhoSeq θ a b n q)
      atTop
      (𝓝 (∫ q in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1, ψ q * (1 / (q.1 * eulerianV0 θ a b)))) := by
  have hv0 := eulerianV0_pos hθ0 hθ1 ha hb
  have hte := eulerianTheta_mem_Ioo hθ0 hθ1 ha hb
  set θe := a * θ / eulerianV0 θ a b
  have h := tendsto_setIntegral_prod_mul_periodicStep hte.1 hte.2
    measurableSet_Ioo measurableSet_Ioo
    (a := fun t ↦ 1 / (t * a)) (b := fun t ↦ 1 / (t * b))
    (c := fun t ↦ 1 / (t * eulerianV0 θ a b))
    (measurable_const.div (measurable_id.mul measurable_const))
    (measurable_const.div (measurable_id.mul measurable_const))
    (measurable_const.div (measurable_id.mul measurable_const))
    (fun t ht ↦ div_pos zero_lt_one (mul_pos (lt_trans zero_lt_one ht.1) hv0))
    (M := max (1 / a) (1 / b))
    (fun t ht ↦ by
      have ht1 : 1 ≤ t := le_of_lt ht.1
      rw [abs_of_pos (div_pos zero_lt_one (mul_pos (lt_trans zero_lt_one ht.1) ha))]
      exact le_trans ((one_div_le_one_div (mul_pos (lt_trans zero_lt_one ht.1) ha) ha).mpr
        (by nlinarith)) (le_max_left _ _))
    (fun t ht ↦ by
      have ht1 : 1 ≤ t := le_of_lt ht.1
      rw [abs_of_pos (div_pos zero_lt_one (mul_pos (lt_trans zero_lt_one ht.1) hb))]
      exact le_trans ((one_div_le_one_div (mul_pos (lt_trans zero_lt_one ht.1) hb) hb).mpr
        (by nlinarith)) (le_max_right _ _))
    hψ
  have hmean : ∀ t : ℝ, t ≠ 0 →
      θe * (1 / (t * a)) + (1 - θe) * (1 / (t * b)) = 1 / (t * eulerianV0 θ a b) := by
    intro t ht
    simp only [θe, eulerianV0_apply]
    field_simp [ht, ne_of_gt ha, ne_of_gt hb, ne_of_gt hv0]
    ring
  have hlim : ∫ q in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1,
      ψ q * (θe * (1 / (q.1 * a)) + (1 - θe) * (1 / (q.1 * b))) =
      ∫ q in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1, ψ q * (1 / (q.1 * eulerianV0 θ a b)) :=
    setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun q hq ↦ by
      rw [hmean q.1 (ne_of_gt (lt_trans zero_lt_one hq.1.1))]
  rw [hlim] at h
  refine h.congr fun n ↦ setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) ?_
  rintro ⟨t, y⟩ hq
  dsimp only
  have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one hq.1.1)
  have hv0_ne : eulerianV0 θ a b ≠ 0 := ne_of_gt hv0
  have harg : ((n : ℝ) + 1) * (1 / (t * eulerianV0 θ a b)) * y =
      ((n : ℝ) + 1) * y / (t * eulerianV0 θ a b) := by field_simp [ht0, hv0_ne]
  rw [eulerianRhoSeq_apply, eulerianRho_apply, harg, periodicStep_apply, periodicStep_apply]
  split_ifs <;> field_simp [ht0, ne_of_gt ha, ne_of_gt hb]

/-- Weak-$\star$ convergence of the initial density data `ρ_n(1, ·) ⇀* 1 / v_0(θ)` on `(-1, 1)`. -/
theorem tendsto_eulerianRhoSeq_init_weakStar {θ a b : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha : 0 < a) (hb : 0 < b)
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Ioo (-1 : ℝ) 1) volume) :
    Tendsto (fun n : ℕ ↦ ∫ y in Ioo (-1 : ℝ) 1, ψ y * eulerianRhoSeq θ a b n (1, y))
      atTop (𝓝 (∫ y in Ioo (-1 : ℝ) 1, ψ y * (1 / eulerianV0 θ a b))) := by
  have hv0 := eulerianV0_pos hθ0 hθ1 ha hb
  have hte := eulerianTheta_mem_Ioo hθ0 hθ1 ha hb
  set θe := a * θ / eulerianV0 θ a b
  have h := tendsto_setIntegral_mul_periodicStep hte.1 hte.2 (div_pos zero_lt_one hv0)
    (1 / a) (1 / b) measurableSet_Ioo hψ
  have hmean : θe * (1 / a) + (1 - θe) * (1 / b) = 1 / eulerianV0 θ a b := by
    simp only [θe, eulerianV0_apply]
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hv0]; ring
  rw [hmean] at h
  refine h.congr fun n ↦ setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
  have harg : ((n : ℝ) + 1) * (1 / eulerianV0 θ a b) * y =
      ((n : ℝ) + 1) * y / (1 * eulerianV0 θ a b) := by field_simp [ne_of_gt hv0]
  rw [eulerianRhoSeq_apply, eulerianRho_apply, harg]; ring

/-- Persistent oscillations: when `a ≠ b`, `ρ_n` does NOT converge strongly in `L²(Q)` to its
weak-$\star$ limit `1 / (t * v_0(θ))`. -/
theorem not_tendsto_eulerianRhoSeq_L2 {θ a b : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ¬ Tendsto (fun n : ℕ ↦
      ∫ q in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1,
        (eulerianRhoSeq θ a b n q - 1 / (q.1 * eulerianV0 θ a b)) ^ 2)
      atTop (𝓝 0) := by
  have hv0 := eulerianV0_pos hθ0 hθ1 ha hb
  have hte := eulerianTheta_mem_Ioo hθ0 hθ1 ha hb
  set θe := a * θ / eulerianV0 θ a b
  set Q := Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1
  have hfinQ : (volume.prod volume) Q < ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
  have h1_int : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) Q (volume.prod volume) :=
    integrableOn_const hfinQ.ne
  set fa : ℝ → ℝ := fun t ↦ (1 / (t * a) - 1 / (t * eulerianV0 θ a b)) ^ 2
  set fb : ℝ → ℝ := fun t ↦ (1 / (t * b) - 1 / (t * eulerianV0 θ a b)) ^ 2
  have hf_le : ∀ {c : ℝ}, 0 < c → ∀ t ∈ Ioo (1 : ℝ) 2,
      |(1 / (t * c) - 1 / (t * eulerianV0 θ a b)) ^ 2| ≤ (1 / c + 1 / eulerianV0 θ a b) ^ 2 := by
    intro c hc t ht
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (1 / (t * c) - _)]
    have ht0 : 0 < t := lt_trans zero_lt_one ht.1
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hc1 : 1 / (t * c) ≤ 1 / c :=
      (one_div_le_one_div (mul_pos ht0 hc) hc).mpr (by nlinarith [ht.1])
    have hv1 : 1 / (t * eulerianV0 θ a b) ≤ 1 / eulerianV0 θ a b :=
      (one_div_le_one_div (mul_pos ht0 hv0) hv0).mpr (by nlinarith [ht.1])
    calc |1 / (t * c) - 1 / (t * eulerianV0 θ a b)|
        ≤ |1 / (t * c)| + |1 / (t * eulerianV0 θ a b)| := abs_sub _ _
      _ = 1 / (t * c) + 1 / (t * eulerianV0 θ a b) := by
          rw [abs_of_pos (div_pos zero_lt_one (mul_pos ht0 hc)),
            abs_of_pos (div_pos zero_lt_one (mul_pos ht0 hv0))]
      _ ≤ 1 / c + 1 / eulerianV0 θ a b := by linarith
  have hfa_le : ∀ t ∈ Ioo (1 : ℝ) 2, |fa t| ≤ (1 / a + 1 / eulerianV0 θ a b) ^ 2 := hf_le ha
  have hfb_le : ∀ t ∈ Ioo (1 : ℝ) 2, |fb t| ≤ (1 / b + 1 / eulerianV0 θ a b) ^ 2 := hf_le hb
  have hlim := tendsto_setIntegral_prod_mul_periodicStep hte.1 hte.2
    measurableSet_Ioo measurableSet_Ioo (a := fa) (b := fb)
    (c := fun t ↦ 1 / (t * eulerianV0 θ a b))
    (((measurable_const.div (measurable_id.mul measurable_const)).sub
      (measurable_const.div (measurable_id.mul measurable_const))).pow_const 2)
    (((measurable_const.div (measurable_id.mul measurable_const)).sub
      (measurable_const.div (measurable_id.mul measurable_const))).pow_const 2)
    (measurable_const.div (measurable_id.mul measurable_const))
    (fun t ht ↦ div_pos zero_lt_one (mul_pos (lt_trans zero_lt_one ht.1) hv0))
    (M := max ((1 / a + 1 / eulerianV0 θ a b) ^ 2) ((1 / b + 1 / eulerianV0 θ a b) ^ 2))
    (fun t ht ↦ le_trans (hfa_le t ht) (le_max_left _ _))
    (fun t ht ↦ le_trans (hfb_le t ht) (le_max_right _ _))
    h1_int
  have hlim' : Tendsto (fun n : ℕ ↦
      ∫ q in Q, (eulerianRhoSeq θ a b n q - 1 / (q.1 * eulerianV0 θ a b)) ^ 2)
      atTop (𝓝 (∫ q in Q, (θe * fa q.1 + (1 - θe) * fb q.1))) := by
    rw [show ∫ q in Q, 1 * (θe * fa q.1 + (1 - θe) * fb q.1) =
        ∫ q in Q, (θe * fa q.1 + (1 - θe) * fb q.1) by simp] at hlim
    refine hlim.congr fun n ↦ setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) ?_
    rintro ⟨t, y⟩ hq; dsimp only
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one hq.1.1)
    have harg : ((n : ℝ) + 1) * (1 / (t * eulerianV0 θ a b)) * y =
        ((n : ℝ) + 1) * y / (t * eulerianV0 θ a b) := by field_simp [ht0, ne_of_gt hv0]
    rw [one_mul, eulerianRhoSeq_apply, eulerianRho_apply, harg, periodicStep_apply,
      periodicStep_apply]
    split_ifs <;> simp only [fa, fb] <;> field_simp [ht0, ne_of_gt ha, ne_of_gt hb]
  set c0 : ℝ := θe * (1 / (2 * a) - 1 / (2 * eulerianV0 θ a b)) ^ 2
  have hc0_pos : 0 < c0 := by
    have hne : 1 / (2 * a) - 1 / (2 * eulerianV0 θ a b) ≠ 0 := by
      intro h0
      have h1 : 1 / (2 * a) = 1 / (2 * eulerianV0 θ a b) := sub_eq_zero.mp h0
      have heq : 2 * a = 2 * eulerianV0 θ a b := by
        field_simp [ne_of_gt ha, ne_of_gt hv0] at h1; linarith
      rw [eulerianV0_apply] at heq
      rcases mul_eq_zero.mp (show (1 - θ) * (a - b) = 0 by linarith) with h1' | h2'
      · linarith
      · exact hab (sub_eq_zero.mp h2')
    exact mul_pos hte.1 (sq_pos_of_ne_zero hne)
  have hpos_int : 0 < ∫ q in Q, (θe * fa q.1 + (1 - θe) * fb q.1) := by
    have hvolQ : volume.real Q = 2 := by
      rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      norm_num
    have hmeas_f : ∀ c : ℝ, Measurable (fun q : ℝ × ℝ ↦
        (1 / (q.1 * c) - 1 / (q.1 * eulerianV0 θ a b)) ^ 2) := fun c ↦
      ((measurable_const.div (measurable_fst.mul measurable_const)).sub
        (measurable_const.div (measurable_fst.mul measurable_const))).pow_const 2
    have hfinQ' : volume Q ≠ ⊤ := by simpa [Measure.volume_eq_prod] using hfinQ.ne
    have hint_lim : IntegrableOn (fun q : ℝ × ℝ ↦ θe * fa q.1 + (1 - θe) * fb q.1) Q volume := by
      refine (integrableOn_const (C := θe * (1 / a + 1 / eulerianV0 θ a b) ^ 2 +
        (1 - θe) * (1 / b + 1 / eulerianV0 θ a b) ^ 2) hfinQ').mono'
        ((measurable_const.mul (hmeas_f a)).add
          (measurable_const.mul (hmeas_f b))).aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) fun q hq ↦ ?_
      have h1 := hfa_le q.1 hq.1; have h2 := hfb_le q.1 hq.1
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (mul_nonneg (le_of_lt hte.1) (sq_nonneg _))
        (mul_nonneg (by linarith [hte.2]) (sq_nonneg _)))]
      rw [abs_of_nonneg (sq_nonneg _)] at h1 h2; nlinarith [hte.1, hte.2]
    have hle : 2 * c0 ≤ ∫ q in Q, (θe * fa q.1 + (1 - θe) * fb q.1) := by
      rw [show (2 * c0 : ℝ) = ∫ _ in Q, c0 from by rw [setIntegral_const, smul_eq_mul, hvolQ]]
      refine setIntegral_mono_on (integrableOn_const hfinQ') hint_lim
        (measurableSet_Ioo.prod measurableSet_Ioo) fun q hq ↦ ?_
      have hfb_nn : 0 ≤ (1 - θe) * fb q.1 := mul_nonneg (by linarith [hte.2]) (sq_nonneg _)
      have hfa_ge : (1 / (2 * a) - 1 / (2 * eulerianV0 θ a b)) ^ 2 ≤ fa q.1 := by
        have ht0 : 0 < q.1 := lt_trans zero_lt_one hq.1.1
        have hrew1 : 1 / (2 * a) - 1 / (2 * eulerianV0 θ a b) =
            (1 / 2) * (1 / a - 1 / eulerianV0 θ a b) := by field_simp [ne_of_gt ha, ne_of_gt hv0]
        have hrew2 : 1 / (q.1 * a) - 1 / (q.1 * eulerianV0 θ a b) =
            (1 / q.1) * (1 / a - 1 / eulerianV0 θ a b) := by
          field_simp [ne_of_gt ht0, ne_of_gt ha, ne_of_gt hv0]
        dsimp [fa]; rw [hrew1, hrew2, mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) (one_div_le_one_div_of_le ht0 (le_of_lt hq.1.2)) 2)
          (sq_nonneg _)
      dsimp [c0]; nlinarith [hte.1]
    linarith
  intro hzero; linarith [tendsto_nhds_unique hlim' hzero]

/-- Persistent oscillations of the initial data `ρ_n(1, ·)` on `(-1, 1)`. -/
theorem not_tendsto_eulerianRhoSeq_init_L2 {θ a b : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ¬ Tendsto (fun n : ℕ ↦
      ∫ y in Ioo (-1 : ℝ) 1, (eulerianRhoSeq θ a b n (1, y) - 1 / eulerianV0 θ a b) ^ 2)
      atTop (𝓝 0) := by
  have hv0 := eulerianV0_pos hθ0 hθ1 ha hb
  have hte := eulerianTheta_mem_Ioo hθ0 hθ1 ha hb
  set θe := a * θ / eulerianV0 θ a b
  have h := tendsto_setIntegral_mul_periodicStep hte.1 hte.2 (div_pos zero_lt_one hv0)
    ((1 / a - 1 / eulerianV0 θ a b) ^ 2) ((1 / b - 1 / eulerianV0 θ a b) ^ 2)
    (s := Ioo (-1 : ℝ) 1) measurableSet_Ioo
    (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne)
  have hlim' : Tendsto (fun n : ℕ ↦
      ∫ y in Ioo (-1 : ℝ) 1, (eulerianRhoSeq θ a b n (1, y) - 1 / eulerianV0 θ a b) ^ 2)
      atTop (𝓝 (2 * (θe * (1 / a - 1 / eulerianV0 θ a b) ^ 2 +
        (1 - θe) * (1 / b - 1 / eulerianV0 θ a b) ^ 2))) := by
    have hR : ∫ _ in Ioo (-1 : ℝ) 1, (1 : ℝ) * (θe * (1 / a - 1 / eulerianV0 θ a b) ^ 2 +
        (1 - θe) * (1 / b - 1 / eulerianV0 θ a b) ^ 2) =
        2 * (θe * (1 / a - 1 / eulerianV0 θ a b) ^ 2 +
          (1 - θe) * (1 / b - 1 / eulerianV0 θ a b) ^ 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]; norm_num
    rw [hR] at h
    refine h.congr fun n ↦ setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    have harg : ((n : ℝ) + 1) * (1 / eulerianV0 θ a b) * y =
        ((n : ℝ) + 1) * y / (1 * eulerianV0 θ a b) := by field_simp [ne_of_gt hv0]
    rw [one_mul, eulerianRhoSeq_apply, eulerianRho_apply, harg, periodicStep_apply,
      periodicStep_apply]
    split_ifs <;> ring
  have hne : 1 / a - 1 / eulerianV0 θ a b ≠ 0 := by
    intro h0
    have h1 : 1 / a = 1 / eulerianV0 θ a b := sub_eq_zero.mp h0
    have heq : a = eulerianV0 θ a b := by field_simp [ne_of_gt ha, ne_of_gt hv0] at h1; linarith
    rw [eulerianV0_apply] at heq
    rcases mul_eq_zero.mp (show (1 - θ) * (a - b) = 0 by linarith) with h1' | h2'
    · linarith
    · exact hab (sub_eq_zero.mp h2')
  have hpos : 0 < 2 * (θe * (1 / a - 1 / eulerianV0 θ a b) ^ 2 +
      (1 - θe) * (1 / b - 1 / eulerianV0 θ a b) ^ 2) := by
    nlinarith [mul_pos hte.1 (sq_pos_of_ne_zero hne),
      mul_nonneg (show 0 ≤ 1 - θe by linarith [hte.2]) (sq_nonneg (1 / b - 1 / eulerianV0 θ a b))]
  intro hzero; linarith [tendsto_nhds_unique hlim' hzero]

/-- **Erratum 2 Counterexample**: for every `0 < a < b` and `0 < θ < 1`, the harmonic-mean
weak-$\star$ limit `1 / (t * (θ a + (1 - θ) b))` is strictly smaller than the paper's stated
limit `θ / (t a) + (1 - θ) / (t b)` (`main.tex:1740`), and testing against `ψ ≡ 1` on `Q`
refutes weak-$\star$ convergence to `θ / (t a) + (1 - θ) / (t b)`. -/
theorem erratum_eulerian_weakStar_limit_counterexample {θ a b : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha : 0 < a) (hab : a < b) :
    (∀ t : ℝ, 0 < t →
      1 / (t * eulerianV0 θ a b) < θ / (t * a) + (1 - θ) / (t * b)) ∧
    ¬ Tendsto (fun n : ℕ ↦
      ∫ q in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1, (1 : ℝ) * eulerianRhoSeq θ a b n q)
      atTop
      (𝓝 (∫ q in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1,
        (1 : ℝ) * (θ / (q.1 * a) + (1 - θ) / (q.1 * b)))) := by
  have hb : 0 < b := lt_trans ha hab
  have hv0 := eulerianV0_pos hθ0 hθ1 ha hb
  have hdiff_id : ∀ t : ℝ, 0 < t →
      (θ / (t * a) + (1 - θ) / (t * b)) - 1 / (t * eulerianV0 θ a b) =
        θ * (1 - θ) * (a - b) ^ 2 / (t * a * b * eulerianV0 θ a b) := fun t ht ↦ by
    rw [eulerianV0_apply]; field_simp [ne_of_gt ht, ne_of_gt ha, ne_of_gt hb, ne_of_gt hv0]; ring
  have hstrict : ∀ t : ℝ, 0 < t →
      1 / (t * eulerianV0 θ a b) < θ / (t * a) + (1 - θ) / (t * b) := fun t ht ↦ by
    have hpos : 0 < θ * (1 - θ) * (a - b) ^ 2 / (t * a * b * eulerianV0 θ a b) :=
      div_pos (mul_pos (mul_pos hθ0 (by linarith)) (sq_pos_of_ne_zero (by linarith)))
        (mul_pos (mul_pos (mul_pos ht ha) hb) hv0)
    linarith [hdiff_id t ht]
  refine ⟨hstrict, ?_⟩
  set Q := Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1
  have hfinQ : (volume.prod volume) Q < ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
  have hfinQ' : volume Q ≠ ⊤ := by simpa [Measure.volume_eq_prod] using hfinQ.ne
  have htrue := tendsto_eulerianRhoSeq_weakStar hθ0 hθ1 ha hb
    (integrableOn_const (C := (1 : ℝ)) hfinQ.ne)
  intro hfalse; have heq := tendsto_nhds_unique htrue hfalse
  have hvolQ : volume.real Q = 2 := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    norm_num
  set δ : ℝ := θ * (1 - θ) * (a - b) ^ 2 / (2 * a * b * eulerianV0 θ a b)
  have hδ_pos : 0 < δ :=
    div_pos (mul_pos (mul_pos hθ0 (by linarith)) (sq_pos_of_ne_zero (by linarith)))
      (mul_pos (mul_pos (mul_pos two_pos ha) hb) hv0)
  have hint_true : IntegrableOn (fun q : ℝ × ℝ ↦ (1 : ℝ) * (1 / (q.1 * eulerianV0 θ a b)))
      Q volume := by
    refine (integrableOn_const (C := 1 / eulerianV0 θ a b) hfinQ').mono'
      (measurable_const.mul (measurable_const.div (measurable_fst.mul
        measurable_const))).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) fun q hq ↦ ?_
    have ht0 : 0 < q.1 := lt_trans zero_lt_one hq.1.1
    rw [one_mul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (mul_pos ht0 hv0)),
      one_div_le_one_div (mul_pos ht0 hv0) hv0]
    nlinarith [hq.1.1]
  have hint_false : IntegrableOn
      (fun q : ℝ × ℝ ↦ (1 : ℝ) * (θ / (q.1 * a) + (1 - θ) / (q.1 * b))) Q volume := by
    refine (integrableOn_const (C := θ / a + (1 - θ) / b) hfinQ').mono'
      (measurable_const.mul ((measurable_const.div (measurable_fst.mul measurable_const)).add
        (measurable_const.div (measurable_fst.mul measurable_const)))).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) fun q hq ↦ ?_
    have ht0 : 0 < q.1 := lt_trans zero_lt_one hq.1.1
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg
      (div_nonneg (le_of_lt hθ0) (le_of_lt (mul_pos ht0 ha)))
      (div_nonneg (by linarith) (le_of_lt (mul_pos ht0 hb))))]
    have h1 : θ / (q.1 * a) ≤ θ / a := by
      rw [div_le_div_iff₀ (mul_pos ht0 ha) ha]; nlinarith [hq.1.1, mul_pos hθ0 ha]
    have h2 : (1 - θ) / (q.1 * b) ≤ (1 - θ) / b := by
      rw [div_le_div_iff₀ (mul_pos ht0 hb) hb]; nlinarith [hq.1.1, mul_pos (sub_pos.mpr hθ1) hb]
    linarith
  have hsub_ge : 2 * δ ≤ ∫ q in Q,
      ((1 : ℝ) * (θ / (q.1 * a) + (1 - θ) / (q.1 * b)) -
        (1 : ℝ) * (1 / (q.1 * eulerianV0 θ a b))) := by
    rw [show (2 * δ : ℝ) = ∫ _ in Q, δ from by rw [setIntegral_const, smul_eq_mul, hvolQ]]
    refine setIntegral_mono_on (integrableOn_const hfinQ') (hint_false.sub hint_true)
      (measurableSet_Ioo.prod measurableSet_Ioo) fun q hq ↦ ?_
    have ht0 : 0 < q.1 := lt_trans zero_lt_one hq.1.1
    rw [one_mul, one_mul, hdiff_id q.1 ht0]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (le_of_lt hθ0) (by linarith)) (sq_nonneg _))
      (mul_pos (mul_pos (mul_pos ht0 ha) hb) hv0)
      (by nlinarith [hq.1.2, mul_pos (mul_pos ha hb) hv0])
  rw [integral_sub hint_false hint_true, ← heq, sub_self] at hsub_ge; linarith

/-- Explicit smooth nonmonotone pressure law `p(r) = sin(2π log(b r) / log(b / a))` on `(0, ∞)`
satisfying `(AP)` for all `t > 0`, certifying non-vacuity of Proposition 5.2 and Theorem 5.3. -/
theorem exists_smooth_nonmonotone_pressure_AP {a b : ℝ} (ha : 0 < a) (hab : 2 * a < b) :
    ∃ p : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) p (Ioi (0 : ℝ)) ∧
      (∀ t : ℝ, 0 < t → p (1 / (a * t)) = p (1 / (b * t))) ∧
      ¬ MonotoneOn p (Icc (1 / b) (1 / a)) ∧ ¬ AntitoneOn p (Icc (1 / b) (1 / a)) := by
  have hb : 0 < b := by linarith
  have hba_gt : (1 : ℝ) < b / a := by rw [one_lt_div ha]; linarith
  have hlog_ne : Real.log (b / a) ≠ 0 := ne_of_gt (Real.log_pos hba_gt)
  set p : ℝ → ℝ := fun r ↦ Real.sin (2 * Real.pi * Real.log (b * r) / Real.log (b / a))
  set r1 : ℝ := 1 / b
  set r2 : ℝ := (1 / b) * (b / a) ^ (1 / 4 : ℝ)
  set r3 : ℝ := (1 / b) * (b / a) ^ (3 / 4 : ℝ)
  have hr2_gt : r1 < r2 := by
    have hpow : (1 : ℝ) < (b / a) ^ (1 / 4 : ℝ) := Real.one_lt_rpow hba_gt (by norm_num)
    dsimp [r1, r2]; nlinarith [div_pos zero_lt_one hb]
  have hr3_gt : r2 < r3 := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_lt hba_gt (by norm_num)) (div_pos zero_lt_one hb)
  have hr3_lt : r3 < 1 / a := by
    have hpow : (b / a) ^ (3 / 4 : ℝ) < b / a := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hba_gt (by norm_num : (3 / 4 : ℝ) < 1)
    have hmul := mul_lt_mul_of_pos_left hpow (div_pos zero_lt_one hb)
    have heq : (1 / b) * (b / a) = 1 / a := by field_simp [ne_of_gt ha, ne_of_gt hb]
    dsimp [r3]; linarith
  have hp1 : p r1 = 0 := by
    dsimp [p, r1]; rw [mul_one_div_cancel (ne_of_gt hb), Real.log_one]; simp
  have hp2 : p r2 = 1 := by
    dsimp [p, r2]
    rw [show b * (1 / b * (b / a) ^ (1 / 4 : ℝ)) = (b / a) ^ (1 / 4 : ℝ) by
        field_simp [ne_of_gt hb], Real.log_rpow (div_pos hb ha),
      show 2 * Real.pi * ((1 / 4 : ℝ) * Real.log (b / a)) / Real.log (b / a) = Real.pi / 2 by
        field_simp [hlog_ne]; ring, Real.sin_pi_div_two]
  have hp3 : p r3 = -1 := by
    dsimp [p, r3]
    rw [show b * (1 / b * (b / a) ^ (3 / 4 : ℝ)) = (b / a) ^ (3 / 4 : ℝ) by
        field_simp [ne_of_gt hb], Real.log_rpow (div_pos hb ha),
      show 2 * Real.pi * ((3 / 4 : ℝ) * Real.log (b / a)) / Real.log (b / a) =
        Real.pi / 2 + Real.pi by field_simp [hlog_ne]; ring, Real.sin_add_pi, Real.sin_pi_div_two]
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · exact ((contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_id).log
      fun r hr ↦ ne_of_gt (mul_pos hb hr))).div_const _).sin
  · intro t ht
    have h1 : b * (1 / (a * t)) = (b / a) * (b * (1 / (b * t))) := by
      field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt ht]
    have h2 : Real.log (b * (1 / (a * t))) =
        Real.log (b / a) + Real.log (b * (1 / (b * t))) := by
      rw [h1, Real.log_mul (ne_of_gt (div_pos hb ha))
        (ne_of_gt (mul_pos hb (div_pos zero_lt_one (mul_pos hb ht))))]
    dsimp [p]; rw [h2,
      show 2 * Real.pi * (Real.log (b / a) + Real.log (b * (1 / (b * t)))) / Real.log (b / a) =
        2 * Real.pi * Real.log (b * (1 / (b * t))) / Real.log (b / a) + 2 * Real.pi by
          field_simp [hlog_ne]; ring, Real.sin_add_two_pi]
  · intro hmono
    have hle := hmono ⟨le_of_lt hr2_gt, le_of_lt (lt_trans hr3_gt hr3_lt)⟩
      ⟨le_of_lt (lt_trans hr2_gt hr3_gt), le_of_lt hr3_lt⟩ (le_of_lt hr3_gt)
    linarith
  · intro hanti
    have hle := hanti ⟨le_rfl, le_of_lt (lt_trans hr2_gt (lt_trans hr3_gt hr3_lt))⟩
      ⟨le_of_lt hr2_gt, le_of_lt (lt_trans hr3_gt hr3_lt)⟩ (le_of_lt hr2_gt)
    linarith

/-- **Theorem 5.3**: under `(AP)` with `0 < a < 2a < b` (and `p` continuous on `(0, ∞)`), there
exists a sequence `(ρ_n, u_n)` of exact weak solutions of `(compNS)` on `[1, 2] × (-1, 1)` whose
initial densities `ρ_n(1, ·)` converge weakly-$\star$ (and not strongly in `L²`), such that
`ρ_n ⇀* 1 / (t * v_0(θ))` weakly-$\star$ in `L^∞(Q)` (and not strongly in `L²(Q)`) while
`u_n = y / t` converges strongly. -/
theorem theorem_5_3_sustained_oscillations_compNS (mu : ℝ) {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Ioi (0 : ℝ))) {a b θ : ℝ}
    (ha : 0 < a) (hab : 2 * a < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hAP : ∀ t ∈ Icc (1 : ℝ) 2, p (1 / (a * t)) = p (1 / (b * t))) :
    ∃ (ρSeq uSeq : ℕ → ℝ × ℝ → ℝ),
      (∀ n : ℕ, IsCompNSWeakSol mu p (ρSeq n) (uSeq n) (fun q ↦ 1 / q.1) (Ioo (-1 : ℝ) 1)) ∧
      (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Ioo (-1 : ℝ) 1) volume →
        Tendsto (fun n : ℕ ↦ ∫ y in Ioo (-1 : ℝ) 1, ψ y * ρSeq n (1, y))
          atTop (𝓝 (∫ y in Ioo (-1 : ℝ) 1, ψ y * (1 / eulerianV0 θ a b)))) ∧
      (¬ Tendsto (fun n : ℕ ↦
          ∫ y in Ioo (-1 : ℝ) 1, (ρSeq n (1, y) - 1 / eulerianV0 θ a b) ^ 2)
        atTop (𝓝 0)) ∧
      (∀ ψ : ℝ × ℝ → ℝ, IntegrableOn ψ (Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1) (volume.prod volume) →
        Tendsto (fun n : ℕ ↦
          ∫ q in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1, ψ q * ρSeq n q)
          atTop (𝓝 (∫ q in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1,
            ψ q * (1 / (q.1 * eulerianV0 θ a b))))) ∧
      (¬ Tendsto (fun n : ℕ ↦
          ∫ q in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1,
            (ρSeq n q - 1 / (q.1 * eulerianV0 θ a b)) ^ 2)
        atTop (𝓝 0)) ∧
      (∀ n : ℕ, ∀ q : ℝ × ℝ, uSeq n q = eulerianU q) := by
  have hb : 0 < b := by linarith
  have hne : a ≠ b := by linarith
  refine ⟨eulerianRhoSeq θ a b, eulerianUSeq,
    fun n ↦ isCompNSWeakSol_eulerianSeq mu hp_cont ha hab hAP n isOpen_Ioo,
    fun _ hψ ↦ tendsto_eulerianRhoSeq_init_weakStar hθ0 hθ1 ha hb hψ,
    not_tendsto_eulerianRhoSeq_init_L2 hθ0 hθ1 ha hb hne,
    fun _ hψ ↦ tendsto_eulerianRhoSeq_weakStar hθ0 hθ1 ha hb hψ,
    not_tendsto_eulerianRhoSeq_L2 hθ0 hθ1 ha hb hne,
    fun n ⟨t, y⟩ ↦ eulerianUSeq_eq n t y⟩

/-- **Remark 5.4**: each `(ρ_n, u_n)` is also a weak solution of the pressureless Euler equations
(`μ = 0, p ≡ 0`), and under `(AP)` the total stress `-p(ρ_n(t, y)) + μ * ∂_y u_n(t, y)` depends
only on time `t` (equaling `-p(1 / (a * t)) + μ / t` everywhere on `[1, 2] × ℝ`). -/
theorem remark_5_4_pressureless_euler_and_stress (mu : ℝ) {p : ℝ → ℝ} {θ a b : ℝ}
    (ha : 0 < a) (hab : 2 * a < b)
    (hAP : ∀ t ∈ Icc (1 : ℝ) 2, p (1 / (a * t)) = p (1 / (b * t)))
    (n : ℕ) {Ω : Set ℝ} (hΩ : IsOpen Ω) :
    IsCompNSWeakSol 0 (fun _ ↦ 0) (eulerianRhoSeq θ a b n) (eulerianUSeq n) (fun q ↦ 1 / q.1) Ω ∧
    (∀ t ∈ Icc (1 : ℝ) 2, ∀ y : ℝ,
      -p (eulerianRhoSeq θ a b n (t, y)) + mu * (1 / t) = -p (1 / (a * t)) + mu / t) := by
  have hb : 0 < b := by linarith
  refine ⟨isCompNSWeakSol_eulerianSeq 0 continuousOn_const ha hab (fun _ _ ↦ rfl) n hΩ, ?_⟩
  intro t ht y
  have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
  rw [eulerianRhoSeq_apply, eulerianRho_apply, periodicStep_apply]
  split_ifs
  · congr 1
    · congr 2; field_simp [ht_ne, ne_of_gt ha]
    · ring
  · rw [show 1 / t * (1 / b) = 1 / (b * t) from by field_simp [ht_ne, ne_of_gt hb],
      ← hAP t ht]; ring

end Papers.arxiv_2404_18457

end
