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
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_18457.PeriodicOscillation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quasilinear Gas Dynamics for a Viscous Adiabatic Gas

Formalization of Section 4 of Athanasios E. Tzavaras, *Sustained Oscillations in
Hyperbolic–Parabolic Systems* (`arXiv:2404.18457`):
- thermodynamic constitutive theory, Maxwell relations, entropy conservation for ideal gas
  dynamics, hyperbolicity equivalence and characteristic polynomial / wave speeds
  (`gasDynamics_charPoly_det`, `gasDynamics_waveSpeeds`), and the entropy production identity for
  viscous heat-conducting gases;
- uniform extension solutions under the constitutive ansatz `(CF)` and explicit formula, IVP
  satisfaction, uniqueness, and positivity of `thetaBar`;
- Rankine–Hugoniot interface reduction for adiabatic viscous gases (`κ = 0`), Lemma 4.1 (both
  the weak-solution proof and the explicit existence construction of `τ`), periodic oscillating
  weak solutions, and rescaled weakly-$\star$ / strongly `L²` convergent sequences on
  `Q = (1, 2) × (-1, 1)`.

All results use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_18457

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix

/-! ### 1. Thermodynamic Constitutive Theory, Maxwell Relations & Hyperbolicity -/

/-- Thermodynamic stress `σ(u, θ) = ∂_u ψ(u, θ)` determined by a free energy `ψ : ℝ × ℝ → ℝ`. -/
noncomputable def thermoStress (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun u ↦ ψ (u, p.2)) p.1

/-- Thermodynamic entropy `η(u, θ) = -∂_θ ψ(u, θ)` determined by a free energy `ψ : ℝ × ℝ → ℝ`. -/
noncomputable def thermoEntropy (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -deriv (fun θ ↦ ψ (p.1, θ)) p.2

/-- Internal energy `e(u, θ) = ψ(u, θ) + θ * η(u, θ)` determined by a free energy
`ψ : ℝ × ℝ → ℝ`. -/
noncomputable def thermoEnergy (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ψ p + p.2 * thermoEntropy ψ p

/-- Definitional evaluation formula for `thermoStress`. -/
@[simp] theorem thermoStress_apply (ψ : ℝ × ℝ → ℝ) (u θ : ℝ) :
    thermoStress ψ (u, θ) = deriv (fun u' ↦ ψ (u', θ)) u := by rfl

/-- Definitional evaluation formula for `thermoEntropy`. -/
@[simp] theorem thermoEntropy_apply (ψ : ℝ × ℝ → ℝ) (u θ : ℝ) :
    thermoEntropy ψ (u, θ) = -deriv (fun θ' ↦ ψ (u, θ')) θ := by rfl

/-- Definitional evaluation formula for `thermoEnergy`. -/
@[simp] theorem thermoEnergy_apply (ψ : ℝ × ℝ → ℝ) (u θ : ℝ) :
    thermoEnergy ψ (u, θ) = ψ (u, θ) + θ * thermoEntropy ψ (u, θ) := by rfl

private theorem hasDerivAt_fst_slice {f : ℝ × ℝ → ℝ} {u θ : ℝ}
    (hf : DifferentiableAt ℝ f (u, θ)) :
    HasDerivAt (fun u' ↦ f (u', θ)) (fderiv ℝ f (u, θ) (1, 0)) u :=
  hf.hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_id' u).prodMk (hasDerivAt_const u θ) : HasDerivAt (fun u' ↦ (u', θ)) (1, 0) u)

private theorem hasDerivAt_snd_slice {f : ℝ × ℝ → ℝ} {u θ : ℝ}
    (hf : DifferentiableAt ℝ f (u, θ)) :
    HasDerivAt (fun θ' ↦ f (u, θ')) (fderiv ℝ f (u, θ) (0, 1)) θ :=
  hf.hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ u).prodMk (hasDerivAt_id' θ) : HasDerivAt (fun θ' ↦ (u, θ')) (0, 1) θ)

private theorem hasDerivAt_fderiv_eval {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u θ : ℝ) :
    HasDerivAt (fun θ' ↦ deriv (fun u' ↦ f (u', θ')) u)
      (fderiv ℝ (fderiv ℝ f) (u, θ) (0, 1) (1, 0)) θ ∧
    HasDerivAt (fun u' ↦ deriv (fun θ' ↦ f (u', θ')) θ)
      (fderiv ℝ (fderiv ℝ f) (u, θ) (1, 0) (0, 1)) u := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  refine ⟨?_, ?_⟩
  · rw [show (fun θ' ↦ deriv (fun u' ↦ f (u', θ')) u) = fun θ' ↦ fderiv ℝ f (u, θ') (1, 0) from
      funext fun θ' ↦ (hasDerivAt_fst_slice (hf1 (u, θ'))).deriv]
    have hp : HasDerivAt (fun θ' ↦ (u, θ')) (0, 1) θ :=
      (hasDerivAt_const θ u).prodMk (hasDerivAt_id' θ)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt θ
      ((hdf (u, θ)).hasFDerivAt.comp_hasDerivAt θ hp)
  · rw [show (fun u' ↦ deriv (fun θ' ↦ f (u', θ')) θ) = fun u' ↦ fderiv ℝ f (u', θ) (0, 1) from
      funext fun u' ↦ (hasDerivAt_snd_slice (hf1 (u', θ))).deriv]
    have hp : HasDerivAt (fun u' ↦ (u', θ)) (1, 0) u :=
      (hasDerivAt_id' u).prodMk (hasDerivAt_const u θ)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt u
      ((hdf (u, θ)).hasFDerivAt.comp_hasDerivAt u hp)

private theorem hasDerivAt_thermoEntropy_snd {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (u θ : ℝ) :
    HasDerivAt (fun θ' ↦ thermoEntropy ψ (u, θ'))
      (-(fderiv ℝ (fderiv ℝ ψ) (u, θ) (0, 1) (0, 1))) θ := by
  have hf1 : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hdf : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  rw [show (fun θ' ↦ thermoEntropy ψ (u, θ')) = fun θ' ↦ -(fderiv ℝ ψ (u, θ') (0, 1)) from
    funext fun θ' ↦ by
      simp only [thermoEntropy_apply]; rw [(hasDerivAt_snd_slice (hf1 (u, θ'))).deriv]]
  have hp : HasDerivAt (fun θ' ↦ (u, θ')) (0, 1) θ :=
    (hasDerivAt_const θ u).prodMk (hasDerivAt_id' θ)
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt θ
    ((hdf (u, θ)).hasFDerivAt.comp_hasDerivAt θ hp)).fun_neg

/-- First Maxwell relation: `∂_θ σ = -∂_u η`. -/
theorem maxwell_stress_entropy {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (u θ : ℝ) :
    deriv (fun θ' ↦ thermoStress ψ (u, θ')) θ =
      -deriv (fun u' ↦ thermoEntropy ψ (u', θ)) u := by
  obtain ⟨h1, h2⟩ := hasDerivAt_fderiv_eval hψ u θ
  have hsymm := (hψ.contDiffAt (x := (u, θ))).isSymmSndFDerivAt (by simp)
    ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))
  have he : deriv (fun u' ↦ thermoEntropy ψ (u', θ)) u =
      -(fderiv ℝ (fderiv ℝ ψ) (u, θ) (1, 0) (0, 1)) := h2.fun_neg.deriv
  rw [show (fun θ' ↦ thermoStress ψ (u, θ')) = fun θ' ↦ deriv (fun u' ↦ ψ (u', θ')) u from rfl,
    h1.deriv, he, neg_neg, hsymm]

/-- Second Maxwell relation: `∂_θ e = θ * ∂_θ η`. -/
theorem maxwell_energy_temp {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (u θ : ℝ) :
    deriv (fun θ' ↦ thermoEnergy ψ (u, θ')) θ =
      θ * deriv (fun θ' ↦ thermoEntropy ψ (u, θ')) θ := by
  have hψd : HasDerivAt (fun θ' ↦ ψ (u, θ')) (-thermoEntropy ψ (u, θ)) θ := by
    have h := hasDerivAt_snd_slice (hψ.differentiable (by decide) (u, θ))
    simpa [thermoEntropy_apply, h.deriv] using h
  have hηd := hasDerivAt_thermoEntropy_snd hψ u θ
  have he : (fun θ' ↦ thermoEnergy ψ (u, θ')) = fun θ' ↦ ψ (u, θ') + θ' * thermoEntropy ψ (u, θ') :=
    rfl
  rw [he, (hψd.fun_add ((hasDerivAt_id' θ).fun_mul hηd)).deriv, hηd.deriv]; ring

/-- Third Maxwell relation: `∂_u e = σ - θ * ∂_θ σ`. -/
theorem maxwell_energy_vol {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (u θ : ℝ) :
    deriv (fun u' ↦ thermoEnergy ψ (u', θ)) u =
      thermoStress ψ (u, θ) - θ * deriv (fun θ' ↦ thermoStress ψ (u, θ')) θ := by
  have hψd : HasDerivAt (fun u' ↦ ψ (u', θ)) (thermoStress ψ (u, θ)) u := by
    have h := hasDerivAt_fst_slice (hψ.differentiable (by decide) (u, θ))
    simpa [thermoStress_apply, h.deriv] using h
  have hηd : HasDerivAt (fun u' ↦ thermoEntropy ψ (u', θ))
      (-(fderiv ℝ (fderiv ℝ ψ) (u, θ) (1, 0) (0, 1))) u :=
    (hasDerivAt_fderiv_eval hψ u θ).2.fun_neg
  have he : (fun u' ↦ thermoEnergy ψ (u', θ)) = fun u' ↦ ψ (u', θ) + θ * thermoEntropy ψ (u', θ) :=
    rfl
  rw [he, (hψd.fun_add (hηd.const_mul θ)).deriv, maxwell_stress_entropy hψ u θ, hηd.deriv]; ring

/-- Hyperbolicity condition `(H)` is equivalent to convexity of `ψ` in `u` and concavity in `θ`
(`ψ_{uu} > 0` and `ψ_{θθ} < 0`) whenever `θ > 0`. -/
theorem hyperbolicity_iff_freeEnergy_convex_concave {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {u θ : ℝ} (hθ : 0 < θ) :
    (0 < deriv (fun θ' ↦ thermoEnergy ψ (u, θ')) θ ∧
      0 < deriv (fun u' ↦ thermoStress ψ (u', θ)) u ∧
      0 < deriv (fun θ' ↦ thermoEntropy ψ (u, θ')) θ) ↔
    (0 < deriv (fun u' ↦ deriv (fun u'' ↦ ψ (u'', θ)) u') u ∧
      deriv (fun θ' ↦ deriv (fun θ'' ↦ ψ (u, θ'')) θ') θ < 0) := by
  have hη : deriv (fun θ' ↦ thermoEntropy ψ (u, θ')) θ =
      -deriv (fun θ' ↦ deriv (fun θ'' ↦ ψ (u, θ'')) θ') θ :=
    deriv.neg (f := fun θ' ↦ deriv (fun θ'' ↦ ψ (u, θ'')) θ') (x := θ)
  rw [maxwell_energy_temp hψ u θ]
  constructor
  · rintro ⟨_, hσu, hηθ⟩; exact ⟨hσu, by rw [hη] at hηθ; linarith⟩
  · rintro ⟨hψuu, hψθθ⟩
    have hηpos : 0 < deriv (fun θ' ↦ thermoEntropy ψ (u, θ')) θ := by rw [hη]; linarith
    exact ⟨mul_pos hθ hηpos, hψuu, hηpos⟩

/-- Generalized characteristic polynomial `det (DF - λ DA)` of the ideal gas dynamics system
under Maxwell relations `e_u = σ - θ * σ_θ` and `e_θ = θ * η_θ`. -/
theorem gasDynamics_charPoly_det (v σ σu σθ ηθ eu eθ θ lam : ℝ)
    (heu : eu = σ - θ * σθ) (heθ : eθ = θ * ηθ) (hηθ : ηθ ≠ 0) :
    Matrix.det
      !![-lam, -1, 0;
         -σu, -lam, -σθ;
         -v * σu - lam * eu, -σ - lam * v, -v * σθ - lam * eθ] =
      -lam * eθ * (lam ^ 2 - (σu + σθ ^ 2 / ηθ)) := by
  simp [Matrix.det_fin_three, heu, heθ]; field_simp; ring

/-- Characteristic wave speeds of ideal gas dynamics under `(H)`:
`det (DF - λ DA) = 0 ↔ λ = 0 ∨ λ = ± √(σ_u + σ_θ^2 / η_θ)`. -/
theorem gasDynamics_waveSpeeds (v σ σu σθ ηθ eu eθ θ lam : ℝ)
    (heu : eu = σ - θ * σθ) (heθ : eθ = θ * ηθ)
    (heθ_pos : 0 < eθ) (hσu_pos : 0 < σu) (hηθ_pos : 0 < ηθ) :
    Matrix.det
      !![-lam, -1, 0;
         -σu, -lam, -σθ;
         -v * σu - lam * eu, -σ - lam * v, -v * σθ - lam * eθ] = 0 ↔
      lam = 0 ∨ lam = Real.sqrt (σu + σθ ^ 2 / ηθ) ∨
        lam = -Real.sqrt (σu + σθ ^ 2 / ηθ) := by
  rw [gasDynamics_charPoly_det v σ σu σθ ηθ eu eθ θ lam heu heθ (ne_of_gt hηθ_pos)]
  have hnonneg : 0 ≤ σu + σθ ^ 2 / ηθ := by positivity
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with hlam | he0
      · exact Or.inl (neg_eq_zero.mp hlam)
      · exact absurd he0 (ne_of_gt heθ_pos)
    · have hsq : lam ^ 2 = (Real.sqrt (σu + σθ ^ 2 / ηθ)) ^ 2 := by
        rw [Real.sq_sqrt hnonneg]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · exact Or.inr (Or.inl hpos)
      · exact Or.inr (Or.inr hneg)
  · rintro (rfl | rfl | rfl)
    · simp
    · rw [Real.sq_sqrt hnonneg]; ring
    · rw [neg_sq, Real.sq_sqrt hnonneg]; ring

private theorem chain_rule_prod {F : ℝ × ℝ → ℝ} {u θ : ℝ → ℝ} {t ut θt : ℝ}
    (hF : DifferentiableAt ℝ F (u t, θ t))
    (hu : HasDerivAt u ut t) (hθ : HasDerivAt θ θt t) :
    HasDerivAt (fun s ↦ F (u s, θ s))
      (deriv (fun u' ↦ F (u', θ t)) (u t) * ut +
        deriv (fun θ' ↦ F (u t, θ')) (θ t) * θt) t := by
  have hp : HasDerivAt (fun s ↦ (u s, θ s)) (ut, θt) t := hu.prodMk hθ
  have hc := hF.hasFDerivAt.comp_hasDerivAt t hp
  have hdecomp : (ut, θt) = ut • ((1 : ℝ), (0 : ℝ)) + θt • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hlin : fderiv ℝ F (u t, θ t) (ut, θt) =
      deriv (fun u' ↦ F (u', θ t)) (u t) * ut + deriv (fun θ' ↦ F (u t, θ')) (θ t) * θt := by
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      (hasDerivAt_fst_slice hF).deriv, (hasDerivAt_snd_slice hF).deriv]; ring
  rwa [hlin] at hc

/-- Entropy production identity for smooth solutions of the viscous heat-conducting gas system
(`vhcg`). Under `u > 0`, `θ > 0`, `μ ≥ 0`, `κ ≥ 0`, the production rate is nonnegative. -/
theorem entropy_production_vhcg {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {u v θ : ℝ × ℝ → ℝ} {mu kappa : ℝ} {t x : ℝ}
    {ut vx vt σx τx Qx θt θx : ℝ}
    (hu_pos : 0 < u (t, x)) (hθ_pos : 0 < θ (t, x))
    (hmu : 0 ≤ mu) (hkappa : 0 ≤ kappa)
    (hut : HasDerivAt (fun t' ↦ u (t', x)) ut t)
    (hvt : HasDerivAt (fun t' ↦ v (t', x)) vt t)
    (hvx : HasDerivAt (fun x' ↦ v (t, x')) vx x)
    (hθt : HasDerivAt (fun t' ↦ θ (t', x)) θt t)
    (hθx : HasDerivAt (fun x' ↦ θ (t, x')) θx x)
    (hσx : HasDerivAt (fun x' ↦ thermoStress ψ (u (t, x'), θ (t, x'))) σx x)
    (hτx : HasDerivAt (fun x' ↦ (mu / u (t, x')) * deriv (fun x'' ↦ v (t, x'')) x') τx x)
    (hQx : HasDerivAt (fun x' ↦ (kappa / u (t, x')) * deriv (fun x'' ↦ θ (t, x'')) x') Qx x)
    (hmass : ut - vx = 0)
    (hmom : vt - σx = τx)
    (henergy : deriv (fun t' ↦ (1 / 2 : ℝ) * (v (t', x)) ^ 2 +
          thermoEnergy ψ (u (t', x), θ (t', x))) t -
        deriv (fun x' ↦ thermoStress ψ (u (t, x'), θ (t, x')) * v (t, x')) x =
      deriv (fun x' ↦ ((mu / u (t, x')) * deriv (fun x'' ↦ v (t, x'')) x') * v (t, x')) x + Qx) :
    deriv (fun t' ↦ thermoEntropy ψ (u (t', x), θ (t', x))) t -
      deriv (fun x' ↦ ((kappa / u (t, x')) * deriv (fun x'' ↦ θ (t, x'')) x') / θ (t, x')) x =
      (mu / u (t, x)) * (vx ^ 2 / θ (t, x)) + (kappa / u (t, x)) * (θx / θ (t, x)) ^ 2 ∧
    0 ≤ (mu / u (t, x)) * (vx ^ 2 / θ (t, x)) + (kappa / u (t, x)) * (θx / θ (t, x)) ^ 2 := by
  have hdiff_ψ : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hdiff_η : Differentiable ℝ (thermoEntropy ψ) := by
    have hfun : thermoEntropy ψ = fun p ↦ -(fderiv ℝ ψ p (0, 1)) :=
      funext fun ⟨u', θ'⟩ ↦ by
        simp only [thermoEntropy_apply]; rw [(hasDerivAt_snd_slice (hdiff_ψ (u', θ'))).deriv]
    rw [hfun]
    exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).differentiable).comp
      ((hψ.fderiv_right (m := 1) (by decide)).differentiable (by decide))).neg
  have hdiff_e : Differentiable ℝ (thermoEnergy ψ) :=
    hdiff_ψ.add (differentiable_snd.mul hdiff_η)
  have hη_chain := chain_rule_prod (hdiff_η (u (t, x), θ (t, x))) hut hθt
  have he_chain := chain_rule_prod (hdiff_e (u (t, x), θ (t, x))) hut hθt
  have hkin : HasDerivAt (fun t' ↦ (1 / 2 : ℝ) * (v (t', x)) ^ 2) (v (t, x) * vt) t := by
    convert (hvt.pow 2).const_mul (1 / 2 : ℝ) using 1; ring
  have hflux1 := hσx.fun_mul hvx
  have hflux2 : HasDerivAt
      (fun x' ↦ ((mu / u (t, x')) * deriv (fun x'' ↦ v (t, x'')) x') * v (t, x'))
      (τx * v (t, x) + ((mu / u (t, x)) * vx) * vx) x := by
    simpa [hvx.deriv] using hτx.fun_mul hvx
  have hQdiv : HasDerivAt
      (fun x' ↦ ((kappa / u (t, x')) * deriv (fun x'' ↦ θ (t, x'')) x') / θ (t, x'))
      ((Qx * θ (t, x) - ((kappa / u (t, x)) * θx) * θx) / (θ (t, x)) ^ 2) x := by
    simpa [hθx.deriv] using hQx.fun_div hθx (ne_of_gt hθ_pos)
  rw [(hkin.fun_add he_chain).deriv, hflux1.deriv, hflux2.deriv] at henergy
  rw [hη_chain.deriv, hQdiv.deriv]
  have hme_u := maxwell_energy_vol hψ (u (t, x)) (θ (t, x))
  have hme_θ := maxwell_energy_temp hψ (u (t, x)) (θ (t, x))
  have hm_s := maxwell_stress_entropy hψ (u (t, x)) (θ (t, x))
  have hθ_ne : θ (t, x) ≠ 0 := ne_of_gt hθ_pos
  have hu_ne : u (t, x) ≠ 0 := ne_of_gt hu_pos
  refine ⟨?_, by positivity⟩
  have hkey : θ (t, x) * (deriv (fun u' ↦ thermoEntropy ψ (u', θ (t, x))) (u (t, x)) * ut +
      deriv (fun θ' ↦ thermoEntropy ψ (u (t, x), θ')) (θ (t, x)) * θt) =
      (mu / u (t, x)) * vx ^ 2 + Qx := by
    rw [hme_u, hme_θ, hm_s] at henergy
    have hvx_eq : vx = ut := by linarith
    have hvt_eq : vt = σx + τx := by linarith
    rw [hvx_eq, hvt_eq] at henergy; rw [hvx_eq]; linarith
  field_simp [hθ_ne, hu_ne] at hkey ⊢; nlinarith

/-- Entropy conservation `∂_t (η(u, θ)) = 0` for smooth solutions of ideal gas dynamics
(`gasdyn`, corresponding to `μ = κ = 0` in `vhcg`). -/
theorem entropy_conservation_ideal_gas {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {u v θ : ℝ × ℝ → ℝ} {t x : ℝ} {ut vx vt σx θt θx : ℝ}
    (hu_pos : 0 < u (t, x)) (hθ_pos : 0 < θ (t, x))
    (hut : HasDerivAt (fun t' ↦ u (t', x)) ut t)
    (hvt : HasDerivAt (fun t' ↦ v (t', x)) vt t)
    (hvx : HasDerivAt (fun x' ↦ v (t, x')) vx x)
    (hθt : HasDerivAt (fun t' ↦ θ (t', x)) θt t)
    (hθx : HasDerivAt (fun x' ↦ θ (t, x')) θx x)
    (hσx : HasDerivAt (fun x' ↦ thermoStress ψ (u (t, x'), θ (t, x'))) σx x)
    (hmass : ut - vx = 0)
    (hmom : vt - σx = 0)
    (henergy : deriv (fun t' ↦ (1 / 2 : ℝ) * (v (t', x)) ^ 2 +
          thermoEnergy ψ (u (t', x), θ (t', x))) t -
        deriv (fun x' ↦ thermoStress ψ (u (t, x'), θ (t, x')) * v (t, x')) x = 0) :
    deriv (fun t' ↦ thermoEntropy ψ (u (t', x), θ (t', x))) t = 0 := by
  have hτ0 : HasDerivAt (fun x' ↦ ((0 : ℝ) / u (t, x')) * deriv (fun x'' ↦ v (t, x'')) x') 0 x :=
    by simpa using hasDerivAt_const x (0 : ℝ)
  have hQ0 : HasDerivAt (fun x' ↦ ((0 : ℝ) / u (t, x')) * deriv (fun x'' ↦ θ (t, x'')) x') 0 x :=
    by simpa using hasDerivAt_const x (0 : ℝ)
  simpa using (entropy_production_vhcg hψ hu_pos hθ_pos le_rfl le_rfl
    hut hvt hvx hθt hθx hσx hτ0 hQ0 hmass hmom (by simpa using henergy)).1

/-! ### 2. Subsection 4.1: Constitutive Ansatz `(CF)` and Uniform Extension Solutions -/

/-- Potential `W(u) = ∫_1^u τ(s) ds` for the constitutive ansatz `(CF)`. -/
noncomputable def cfPotential (τ : ℝ → ℝ) (u : ℝ) : ℝ := ∫ s in (1 : ℝ)..u, τ s

/-- Free energy `ψ_CF(u, θ) = θ * W(u) - (θ * log θ - θ)` for `(CF)`. -/
noncomputable def cfFreeEnergy (τ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 * cfPotential τ p.1 - (p.2 * Real.log p.2 - p.2)

/-- Definitional formula for `cfPotential`. -/
@[simp] theorem cfPotential_apply (τ : ℝ → ℝ) (u : ℝ) :
    cfPotential τ u = ∫ s in (1 : ℝ)..u, τ s := by rfl

/-- Definitional formula for `cfFreeEnergy`. -/
@[simp] theorem cfFreeEnergy_apply (τ : ℝ → ℝ) (u θ : ℝ) :
    cfFreeEnergy τ (u, θ) = θ * cfPotential τ u - (θ * Real.log θ - θ) := by rfl

/-- Derivative of `cfPotential τ` for continuous `τ`. -/
theorem hasDerivAt_cfPotential {τ : ℝ → ℝ} (hτ : Continuous τ) (u : ℝ) :
    HasDerivAt (cfPotential τ) (τ u) u :=
  intervalIntegral.integral_hasDerivAt_right (hτ.intervalIntegrable 1 u)
    (hτ.stronglyMeasurableAtFilter volume (𝓝 u)) hτ.continuousAt

/-- Stress under `(CF)`: `σ_CF(u, θ) = θ * τ(u)`. -/
theorem thermoStress_cfFreeEnergy {τ : ℝ → ℝ} (hτ : Continuous τ) (u θ : ℝ) :
    thermoStress (cfFreeEnergy τ) (u, θ) = θ * τ u := by
  have hd : HasDerivAt (fun u' ↦ cfFreeEnergy τ (u', θ)) (θ * τ u) u := by
    simpa [cfFreeEnergy_apply] using
      ((hasDerivAt_cfPotential hτ u).const_mul θ).sub_const (θ * Real.log θ - θ)
  exact hd.deriv

/-- Entropy under `(CF)`: `η_CF(u, θ) = log θ - W(u)` for `θ > 0`. -/
theorem thermoEntropy_cfFreeEnergy (τ : ℝ → ℝ) (u : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    thermoEntropy (cfFreeEnergy τ) (u, θ) = Real.log θ - cfPotential τ u := by
  have hlog : HasDerivAt (fun θ' ↦ θ' * Real.log θ' - θ') (Real.log θ) θ := by
    have h1 := ((hasDerivAt_id' θ).fun_mul (Real.hasDerivAt_log (ne_of_gt hθ))).fun_sub
      (hasDerivAt_id' θ)
    convert h1 using 1; field_simp [ne_of_gt hθ]; ring
  have hd : HasDerivAt (fun θ' ↦ cfFreeEnergy τ (u, θ')) (cfPotential τ u - Real.log θ) θ := by
    have hlin : HasDerivAt (fun θ' ↦ θ' * cfPotential τ u) (1 * cfPotential τ u) θ :=
      (hasDerivAt_id' θ).mul_const (cfPotential τ u)
    simpa [cfFreeEnergy_apply] using hlin.fun_sub hlog
  rw [thermoEntropy_apply, hd.deriv]; ring

/-- Internal energy under `(CF)`: `e_CF(u, θ) = θ` for `θ > 0`. -/
theorem thermoEnergy_cfFreeEnergy (τ : ℝ → ℝ) (u : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    thermoEnergy (cfFreeEnergy τ) (u, θ) = θ := by
  rw [thermoEnergy_apply, cfFreeEnergy_apply, thermoEntropy_cfFreeEnergy τ u hθ]; ring

/-- Explicit uniform extension temperature `θ̄(t; a, φ)` solving the IVP `(ivp-uss)`. -/
noncomputable def thetaBar (mu : ℝ) (τ : ℝ → ℝ) (a φ t : ℝ) : ℝ :=
  φ * Real.exp (cfPotential τ (a * t) - cfPotential τ a) +
    Real.exp (cfPotential τ (a * t)) *
      ∫ s in (1 : ℝ)..t, (mu * a / s) * Real.exp (-cfPotential τ (a * s))

/-- Definitional formula for `thetaBar`. -/
theorem thetaBar_apply (mu : ℝ) (τ : ℝ → ℝ) (a φ t : ℝ) :
    thetaBar mu τ a φ t =
      φ * Real.exp (cfPotential τ (a * t) - cfPotential τ a) +
        Real.exp (cfPotential τ (a * t)) *
          ∫ s in (1 : ℝ)..t, (mu * a / s) * Real.exp (-cfPotential τ (a * s)) := by
  rfl

/-- Initial value `thetaBar mu τ a φ 1 = φ`. -/
@[simp] theorem thetaBar_one (mu : ℝ) (τ : ℝ → ℝ) (a φ : ℝ) :
    thetaBar mu τ a φ 1 = φ := by
  simp [thetaBar_apply]

private theorem hasDerivAt_cfPotential_mul {τ : ℝ → ℝ} (hτ : Continuous τ) (a s : ℝ) :
    HasDerivAt (fun s' ↦ cfPotential τ (a * s')) (a * τ (a * s)) s := by
  have h := (hasDerivAt_cfPotential hτ (a * s)).comp s ((hasDerivAt_id' s).const_mul a)
  simpa [Function.comp_def, mul_comm] using h

/-- `thetaBar mu τ a φ` solves the ODE `(ivp-uss)`:
`θ̄'(t) = a * τ(a * t) * θ̄(t) + μ * a / t` for all `t > 0`. -/
theorem hasDerivAt_thetaBar {mu : ℝ} {τ : ℝ → ℝ} (hτ : Continuous τ) (a φ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (thetaBar mu τ a φ) (a * τ (a * t) * thetaBar mu τ a φ t + mu * a / t) t := by
  have hW_at : ∀ s : ℝ, HasDerivAt (fun s' ↦ cfPotential τ (a * s')) (a * τ (a * s)) s :=
    hasDerivAt_cfPotential_mul hτ a
  have hW_cont : Continuous (fun s ↦ cfPotential τ (a * s)) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hW_at s).continuousAt
  have hterm1 : HasDerivAt (fun s ↦ φ * Real.exp (cfPotential τ (a * s) - cfPotential τ a))
      (φ * (Real.exp (cfPotential τ (a * t) - cfPotential τ a) * (a * τ (a * t)))) t :=
    (((hW_at t).sub_const (cfPotential τ a)).exp).const_mul φ
  have hfun_cont : ContinuousOn (fun s ↦ (mu * a / s) * Real.exp (-cfPotential τ (a * s)))
      (Ioi (0 : ℝ)) :=
    (continuousOn_const.div continuousOn_id (fun s hs ↦ ne_of_gt hs)).mul
      (Real.continuous_exp.comp hW_cont.neg).continuousOn
  have hfun_meas : Measurable (fun s ↦ (mu * a / s) * Real.exp (-cfPotential τ (a * s))) :=
    (measurable_const.div measurable_id).mul (Real.continuous_exp.comp hW_cont.neg).measurable
  have hsub_Ioi : uIcc (1 : ℝ) t ⊆ Ioi (0 : ℝ) := fun s hs ↦ by
    rw [mem_uIcc] at hs; change 0 < s; rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hint : IntervalIntegrable (fun s ↦ (mu * a / s) * Real.exp (-cfPotential τ (a * s)))
      volume 1 t := (hfun_cont.mono hsub_Ioi).intervalIntegrable
  have hI_deriv : HasDerivAt
      (fun s ↦ ∫ r in (1 : ℝ)..s, (mu * a / r) * Real.exp (-cfPotential τ (a * r)))
      ((mu * a / t) * Real.exp (-cfPotential τ (a * t))) t :=
    intervalIntegral.integral_hasDerivAt_right hint
      hfun_meas.stronglyMeasurable.stronglyMeasurableAtFilter
      (hfun_cont.continuousAt (Ioi_mem_nhds ht))
  have hsum : HasDerivAt (thetaBar mu τ a φ)
      (φ * (Real.exp (cfPotential τ (a * t) - cfPotential τ a) * (a * τ (a * t))) +
        ((Real.exp (cfPotential τ (a * t)) * (a * τ (a * t))) *
            (∫ r in (1 : ℝ)..t, (mu * a / r) * Real.exp (-cfPotential τ (a * r))) +
          Real.exp (cfPotential τ (a * t)) *
            ((mu * a / t) * Real.exp (-cfPotential τ (a * t))))) t :=
    hterm1.fun_add (((hW_at t).exp).fun_mul hI_deriv)
  convert hsum using 1
  rw [thetaBar_apply]
  have hexp : Real.exp (cfPotential τ (a * t)) * Real.exp (-cfPotential τ (a * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -(mu * a / t) * hexp

/-- Continuity of `thetaBar mu τ a φ` on `Ioi 0`. -/
theorem continuousOn_thetaBar {mu : ℝ} {τ : ℝ → ℝ} (hτ : Continuous τ) (a φ : ℝ) :
    ContinuousOn (thetaBar mu τ a φ) (Ioi (0 : ℝ)) :=
  fun _ ht ↦ (hasDerivAt_thetaBar hτ a φ ht).continuousAt.continuousWithinAt

/-- Strict positivity of `thetaBar mu τ a φ t` for `μ > 0, a > 0, φ > 0, t ≥ 1`. -/
theorem thetaBar_pos {mu : ℝ} {τ : ℝ → ℝ} {a φ t : ℝ}
    (hmu : 0 < mu) (ha : 0 < a) (hφ : 0 < φ) (ht : 1 ≤ t) :
    0 < thetaBar mu τ a φ t := by
  rw [thetaBar_apply]
  have h1 : 0 < φ * Real.exp (cfPotential τ (a * t) - cfPotential τ a) :=
    mul_pos hφ (Real.exp_pos _)
  have hint_nn : 0 ≤ ∫ s in (1 : ℝ)..t, (mu * a / s) * Real.exp (-cfPotential τ (a * s)) :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (div_nonneg (mul_nonneg (le_of_lt hmu) (le_of_lt ha))
        (le_of_lt (lt_of_lt_of_le zero_lt_one hs.1))) (le_of_lt (Real.exp_pos _))
  have h2 : 0 ≤ Real.exp (cfPotential τ (a * t)) *
      ∫ s in (1 : ℝ)..t, (mu * a / s) * Real.exp (-cfPotential τ (a * s)) :=
    mul_nonneg (le_of_lt (Real.exp_pos _)) hint_nn
  linarith

/-- Uniqueness of solutions to the IVP `(ivp-uss)` on `[1, 2]`. -/
theorem thetaBar_unique {mu : ℝ} {τ : ℝ → ℝ} (hτ : Continuous τ) (a φ : ℝ)
    {θ : ℝ → ℝ} (hθ1 : θ 1 = φ)
    (hθd : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt θ (a * τ (a * t) * θ t + mu * a / t) t) :
    ∀ t ∈ Icc (1 : ℝ) 2, θ t = thetaBar mu τ a φ t := by
  set h : ℝ → ℝ := fun t ↦ (θ t - thetaBar mu τ a φ t) * Real.exp (-cfPotential τ (a * t))
  have hderiv : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt h 0 t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hd1 : HasDerivAt (fun s ↦ θ s - thetaBar mu τ a φ s)
        (a * τ (a * t) * (θ t - thetaBar mu τ a φ t)) t := by
      convert (hθd t ht).fun_sub (hasDerivAt_thetaBar (mu := mu) hτ a φ ht_pos) using 1; ring
    have hdW : HasDerivAt (fun s ↦ -cfPotential τ (a * s)) (-(a * τ (a * t))) t :=
      (hasDerivAt_cfPotential_mul hτ a t).fun_neg
    convert hd1.fun_mul hdW.exp using 1; ring
  intro t ht
  have hftc : ∫ _ in (1 : ℝ)..t, (0 : ℝ) = h t - h 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ by rw [uIcc_of_le ht.1] at hs; exact hderiv s ⟨hs.1, le_trans hs.2 ht.2⟩)
      intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have h1 : h 1 = 0 := by simp [h, hθ1]
  have ht0 : h t = 0 := by linarith
  have hsub0 : θ t - thetaBar mu τ a φ t = 0 :=
    (mul_eq_zero.mp ht0).resolve_right (ne_of_gt (Real.exp_pos _))
  linarith

/-- Uniform extension `(a * t, a * x, thetaBar mu τ a φ t)` satisfies `(ivp-us)` and the
classical viscous heat-conducting gas equations `(vhcg)` under `(CF)` for all `t > 0, x ∈ ℝ`. -/
theorem uniformExtension_classical_vhcg {mu kappa : ℝ} {τ : ℝ → ℝ} (hτ : Continuous τ)
    {a φ t x : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hθ_pos : 0 < thetaBar mu τ a φ t) :
    let u : ℝ × ℝ → ℝ := fun p ↦ a * p.1
    let v : ℝ × ℝ → ℝ := fun p ↦ a * p.2
    let θ : ℝ × ℝ → ℝ := fun p ↦ thetaBar mu τ a φ p.1
    (θ (t, x) * deriv (fun t' ↦ thermoEntropy (cfFreeEnergy τ) (u (t', x), θ (t', x))) t =
      (mu / u (t, x)) * (deriv (fun t' ↦ u (t', x)) t) ^ 2) ∧
    (deriv (fun t' ↦ u (t', x)) t - deriv (fun x' ↦ v (t, x')) x = 0) ∧
    (deriv (fun t' ↦ v (t', x)) t -
        deriv (fun x' ↦ thermoStress (cfFreeEnergy τ) (u (t, x'), θ (t, x'))) x =
      deriv (fun x' ↦ (mu / u (t, x')) * deriv (fun x'' ↦ v (t, x'')) x') x) ∧
    (deriv (fun t' ↦ (1 / 2 : ℝ) * (v (t', x)) ^ 2 +
          thermoEnergy (cfFreeEnergy τ) (u (t', x), θ (t', x))) t -
        deriv (fun x' ↦ thermoStress (cfFreeEnergy τ) (u (t, x'), θ (t, x')) * v (t, x')) x =
      deriv (fun x' ↦ (mu / u (t, x')) * v (t, x') * deriv (fun x'' ↦ v (t, x'')) x') x +
        deriv (fun x' ↦ (kappa / u (t, x')) * deriv (fun x'' ↦ θ (t, x'')) x') x) := by
  have hdθ := hasDerivAt_thetaBar (mu := mu) hτ a φ ht
  have hdW := hasDerivAt_cfPotential_mul hτ a t
  have hθ_ev : ∀ᶠ t' in 𝓝 t, 0 < thetaBar mu τ a φ t' :=
    hdθ.continuousAt.eventually (lt_mem_nhds hθ_pos)
  have hη_d : HasDerivAt (fun t' ↦ thermoEntropy (cfFreeEnergy τ) (a * t', thetaBar mu τ a φ t'))
      ((a * τ (a * t) * thetaBar mu τ a φ t + mu * a / t) / thetaBar mu τ a φ t -
        a * τ (a * t)) t :=
    ((hdθ.log (ne_of_gt hθ_pos)).fun_sub hdW).congr_of_eventuallyEq
      (hθ_ev.mono fun t' ht' ↦ thermoEntropy_cfFreeEnergy τ (a * t') ht')
  have he_d : HasDerivAt
      (fun t' ↦ (1 / 2 : ℝ) * (a * x) ^ 2 +
        thermoEnergy (cfFreeEnergy τ) (a * t', thetaBar mu τ a φ t'))
      (a * τ (a * t) * thetaBar mu τ a φ t + mu * a / t) t :=
    (hdθ.const_add ((1 / 2 : ℝ) * (a * x) ^ 2)).congr_of_eventuallyEq
      (hθ_ev.mono fun t' ht' ↦ by dsimp only; rw [thermoEnergy_cfFreeEnergy τ (a * t') ht'])
  have hdu : HasDerivAt (fun t' ↦ a * t') a t := by simpa using (hasDerivAt_id' t).const_mul a
  have hdvx : ∀ x', HasDerivAt (fun x'' ↦ a * x'') a x' := fun x' ↦ by
    simpa using (hasDerivAt_id' x').const_mul a
  have hσ_eq : (fun _ : ℝ ↦ thermoStress (cfFreeEnergy τ) (a * t, thetaBar mu τ a φ t)) =
      fun _ ↦ thetaBar mu τ a φ t * τ (a * t) :=
    funext fun _ ↦ thermoStress_cfFreeEnergy hτ (a * t) (thetaBar mu τ a φ t)
  have hσv_eq : (fun x' ↦ thermoStress (cfFreeEnergy τ) (a * t, thetaBar mu τ a φ t) * (a * x')) =
      fun x' ↦ (thetaBar mu τ a φ t * τ (a * t) * a) * x' :=
    funext fun x' ↦ by rw [thermoStress_cfFreeEnergy hτ]; ring
  have hvisc_eq : (fun x' ↦ (mu / (a * t)) * (a * x') * deriv (fun x'' ↦ a * x'') x') =
      fun x' ↦ (mu * a / t) * x' :=
    funext fun x' ↦ by rw [(hdvx x').deriv]; field_simp [ne_of_gt ha, ne_of_gt ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hη_d.deriv, hdu.deriv]; field_simp [ne_of_gt ha, ne_of_gt ht, ne_of_gt hθ_pos]; ring
  · rw [hdu.deriv, (hdvx x).deriv, sub_self]
  · simp only [hσ_eq, (hdvx _).deriv, deriv_const, sub_zero]
  · rw [he_d.deriv, hσv_eq, hvisc_eq]
    have h1 : HasDerivAt (fun x' ↦ (thetaBar mu τ a φ t * τ (a * t) * a) * x')
        (thetaBar mu τ a φ t * τ (a * t) * a) x := by
      simpa using (hasDerivAt_id' x).const_mul (thetaBar mu τ a φ t * τ (a * t) * a)
    have h2 : HasDerivAt (fun x' ↦ (mu * a / t) * x') (mu * a / t) x := by
      simpa using (hasDerivAt_id' x).const_mul (mu * a / t)
    have h3' : (fun x' : ℝ ↦ (kappa / (a * t)) * deriv (fun _ ↦ thetaBar mu τ a φ t) x') =
        fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp
    rw [h1.deriv, h2.deriv, h3', deriv_const]; ring

/-! ### 3. Subsection 4.2 & 4.3: Weak Solutions, Rankine–Hugoniot & Lemma 4.1 -/

/-- Genuine distributional weak-solution predicate for the adiabatic (`κ = 0`) viscous gas
system `(vhcg)` under `(CF)` (`σ = θ τ(u)`, `e = θ`) on `(1, 2) × Ω`. -/
def IsAdiabaticGasWeakSol (mu : ℝ) (τ : ℝ → ℝ)
    (u v vx theta : ℝ × ℝ → ℝ) (Ω : Set ℝ) : Prop :=
  ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Ω →
    (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
      (u p * deriv (fun t ↦ φ (t, p.2)) p.1 - v p * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
    (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
      (v p * deriv (fun t ↦ φ (t, p.2)) p.1 -
        (theta p * τ (u p) + (mu / u p) * vx p) * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
    (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
      (((1 / 2 : ℝ) * (v p) ^ 2 + theta p) * deriv (fun t ↦ φ (t, p.2)) p.1 -
        (theta p * τ (u p) + (mu / u p) * vx p) * v p *
          deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
    (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
      (v p * deriv (fun x ↦ φ (p.1, x)) p.2 + vx p * φ p) = 0)

/-- Definitional characterization of `IsAdiabaticGasWeakSol`. -/
theorem isAdiabaticGasWeakSol_iff (mu : ℝ) (τ : ℝ → ℝ)
    (u v vx theta : ℝ × ℝ → ℝ) (Ω : Set ℝ) :
    IsAdiabaticGasWeakSol mu τ u v vx theta Ω ↔
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Ω →
        (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
          (u p * deriv (fun t ↦ φ (t, p.2)) p.1 - v p * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
        (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
          (v p * deriv (fun t ↦ φ (t, p.2)) p.1 -
            (theta p * τ (u p) + (mu / u p) * vx p) * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
        (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
          (((1 / 2 : ℝ) * (v p) ^ 2 + theta p) * deriv (fun t ↦ φ (t, p.2)) p.1 -
            (theta p * τ (u p) + (mu / u p) * vx p) * v p *
              deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
        (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
          (v p * deriv (fun x ↦ φ (p.1, x)) p.2 + vx p * φ p) = 0) := by
  rfl

/-- Rankine–Hugoniot reduction `(interfcond)` for adiabatic viscous gas dynamics (`κ = 0`). -/
theorem adiabaticGas_rankineHugoniot_reduction
    (uL uR vL vR vxL vxR σL σR eL eR mu : ℝ) (hv : vR - vL = 0) :
    (-(0 : ℝ) * (uR - uL) = vR - vL ∧
      -(0 : ℝ) * (vR - vL) = (σR + (mu / uR) * vxR) - (σL + (mu / uL) * vxL) ∧
      -(0 : ℝ) * (((1 / 2 : ℝ) * vR ^ 2 + eR) - ((1 / 2 : ℝ) * vL ^ 2 + eL)) =
        (σR + (mu / uR) * vxR) * vR - (σL + (mu / uL) * vxL) * vL) ↔
      (σR + (mu / uR) * vxR) - (σL + (mu / uL) * vxL) = 0 := by
  have hv_eq : vR = vL := sub_eq_zero.mp hv
  subst hv_eq
  exact ⟨fun ⟨_, h2, _⟩ ↦ by linarith, fun h ↦ ⟨by ring, by linarith, by
    rw [show σR + mu / uR * vxR = σL + mu / uL * vxL by linarith]; ring⟩⟩

private theorem continuous_thetaBar_clamp {mu : ℝ} {τ : ℝ → ℝ} (hτ : Continuous τ) (a φ : ℝ) :
    Continuous (fun t : ℝ ↦ thetaBar mu τ a φ (max t (1 / 2 : ℝ))) :=
  (continuousOn_thetaBar hτ a φ).comp_continuous (continuous_id.max continuous_const)
    fun t ↦ lt_of_lt_of_le (by norm_num) (le_max_right t (1 / 2))

private theorem continuous_piecewise_linear (A B : ℝ) :
    Continuous (fun x : ℝ ↦ if x < 0 then A * x else B * x) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ if x < 0 then A * x else B * x) (Iic 0) :=
    (continuous_const.mul continuous_id).continuousOn.congr fun x hx ↦ by
      split_ifs with h
      · rfl
      · simp [le_antisymm (mem_Iic.mp hx) (le_of_not_gt h)]
  have h2 : ContinuousOn (fun x : ℝ ↦ if x < 0 then A * x else B * x) (Ici 0) :=
    (continuous_const.mul continuous_id).continuousOn.congr fun x hx ↦ by
      split_ifs with h
      · linarith [mem_Ici.mp hx]
      · rfl
  have hall : ContinuousOn (fun x : ℝ ↦ if x < 0 then A * x else B * x) univ := by
    rw [show (univ : Set ℝ) = Iic 0 ∪ Ici 0 from by ext x; simp]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici
  exact continuousOn_univ.mp hall

/-- Unified weak-solution criterion for piecewise two-state uniform-extension solutions of
`(vhcg)` (`κ = 0`) under `(CF)` and `(interfcond2)`. -/
private theorem isAdiabaticGasWeakSol_twoState {mu A B φA φB : ℝ} {τ : ℝ → ℝ}
    (hτ : Continuous τ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hinterf : ∀ t ∈ Icc (1 : ℝ) 2,
      τ (A * t) * thetaBar mu τ A φA t = τ (B * t) * thetaBar mu τ B φB t)
    {Ω S : Set ℝ} [DecidablePred (· ∈ S)] (hΩ : IsOpen Ω) (hS : MeasurableSet S)
    {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_ibp : ∀ g : ℝ → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ Ω →
      ∫ x in Ω, V x * deriv g x = -∫ x in Ω, (if x ∈ S then A else B) * g x) :
    IsAdiabaticGasWeakSol mu τ
      (fun p ↦ p.1 * (if p.2 ∈ S then A else B))
      (fun p ↦ V p.2)
      (fun p ↦ if p.2 ∈ S then A else B)
      (fun p ↦ if p.2 ∈ S then thetaBar mu τ A φA p.1 else thetaBar mu τ B φB p.1)
      Ω := by
  set θA := thetaBar mu τ A φA
  set θB := thetaBar mu τ B φB
  set θAc : ℝ → ℝ := fun t ↦ θA (max t (1 / 2 : ℝ))
  set θBc : ℝ → ℝ := fun t ↦ θB (max t (1 / 2 : ℝ))
  set a : ℝ → ℝ := fun x ↦ if x ∈ S then A else B
  set stress : ℝ → ℝ := fun t ↦ τ (A * max t (1 / 2 : ℝ)) * θAc t + mu / max t (1 / 2 : ℝ)
  have ha_meas : Measurable a := Measurable.ite hS measurable_const measurable_const
  have ha_bound : ∀ x, |a x| ≤ max |A| |B| := fun x ↦ by
    dsimp [a]; split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hθAc_cont : Continuous θAc := continuous_thetaBar_clamp hτ A φA
  have hθBc_cont : Continuous θBc := continuous_thetaBar_clamp hτ B φB
  have hstress_cont : Continuous stress :=
    ((hτ.comp (continuous_const.mul (continuous_id.max continuous_const))).mul hθAc_cont).add
      (continuous_const.div (continuous_id.max continuous_const) fun t ↦
        ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right t (1 / 2))))
  have hmax_eq : ∀ {t : ℝ}, 1 ≤ t → max t (1 / 2 : ℝ) = t := fun ht ↦ max_eq_left (by linarith)
  have hstress_eq : ∀ t ∈ Icc (1 : ℝ) 2, ∀ x : ℝ,
      (if x ∈ S then θA t else θB t) * τ (t * a x) + (mu / (t * a x)) * a x = stress t := by
    intro t ht x
    have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    simp only [a, stress, θAc, hmax_eq ht.1]
    split_ifs
    · rw [mul_comm t A]; field_simp [ht_ne, hA]
    · rw [mul_comm t B, mul_comm (θB t), ← hinterf t ht]; field_simp [ht_ne, hB]
  obtain ⟨MθA, hMθA⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hθAc_cont.continuousOn
  obtain ⟨MθB, hMθB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hθBc_cont.continuousOn
  obtain ⟨Mstr, hMstr⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hstress_cont.continuousOn
  intro φ hφ hsupp htsupp
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ_t_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) =
        fun p ↦ fderiv ℝ φ p (1, 0) :=
      funext fun ⟨t, x⟩ ↦ (hasDerivAt_fst_slice ((hφ.differentiable (by simp)) (t, x))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
      (hφ.continuous_fderiv (by simp))
  have hφ_x_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) =
        fun p ↦ fderiv ℝ φ p (0, 1) :=
      funext fun ⟨t, x⟩ ↦ (hasDerivAt_snd_slice ((hφ.differentiable (by simp)) (t, x))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
      (hφ.continuous_fderiv (by simp))
  have hzero_out : ∀ p : ℝ × ℝ, p ∉ tsupport φ →
      deriv (fun t ↦ φ (t, p.2)) p.1 = 0 ∧ deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := fun p hnot ↦ by
    have hev : φ =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    have h1 : (fun t ↦ φ (t, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hev
    have h2 : (fun x ↦ φ (p.1, x)) =ᶠ[𝓝 p.2] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hev
    exact ⟨by simpa using h1.deriv_eq, by simpa using h2.deriv_eq⟩
  have hφ_t_supp : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp ↦ by
      by_contra hnot; exact hp (hzero_out p hnot).1
  have hφ_x_supp : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp ↦ by
      by_contra hnot; exact hp (hzero_out p hnot).2
  have hslice_x : ∀ t : ℝ, ContDiff ℝ 1 (fun x ↦ φ (t, x)) ∧
      HasCompactSupport (fun x ↦ φ (t, x)) ∧ tsupport (fun x ↦ φ (t, x)) ⊆ Ω := fun t ↦
    ⟨(hφ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id),
      HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
        fun x hx ↦ ⟨(t, x), subset_tsupport φ hx, rfl⟩,
      fun x hx ↦ (htsupp ((closure_minimal (fun y hy ↦ subset_tsupport φ hy)
        ((isClosed_tsupport φ).preimage (continuous_const.prodMk continuous_id)) :
        tsupport (fun y ↦ φ (t, y)) ⊆ (fun y ↦ (t, y)) ⁻¹' tsupport φ) hx)).2⟩
  have hφ_bdry : ∀ x : ℝ, φ (1, x) = 0 ∧ φ (2, x) = 0 := fun x ↦
    ⟨image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(htsupp h).1.1],
      image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(htsupp h).1.2]⟩
  have hslice_t_d : ∀ t x : ℝ, HasDerivAt (fun t' ↦ φ (t', x))
      (deriv (fun t' ↦ φ (t', x)) t) t := fun t x ↦
    (hasDerivAt_fst_slice ((hφ.differentiable (by simp)) (t, x))).differentiableAt.hasDerivAt
  have hslice_t_cont : ∀ x : ℝ, Continuous (fun t ↦ deriv (fun t' ↦ φ (t', x)) t) := fun x ↦
    hφ_t_cont.comp (continuous_id.prodMk continuous_const)
  have h_ibp_t_const : ∀ x : ℝ, ∫ t in Ioo (1 : ℝ) 2, deriv (fun t' ↦ φ (t', x)) t = 0 :=
    fun x ↦ by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
        intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ (hslice_t_d t x).differentiableAt)
          ((hslice_t_cont x).intervalIntegrable 1 2),
        (hφ_bdry x).2, (hφ_bdry x).1, sub_self]
  have h_ibp_t_lin : ∀ x : ℝ,
      ∫ t in Ioo (1 : ℝ) 2, t * deriv (fun t' ↦ φ (t', x)) t = -∫ t in Ioo (1 : ℝ) 2, φ (t, x) := by
    intro x
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hasDerivAt_id' t).fun_mul (hslice_t_d t x))
      (((continuous_const.mul (hφ_cont.comp (continuous_id.prodMk continuous_const))).add
        (continuous_id.mul (hslice_t_cont x))).intervalIntegrable 1 2)
    rw [(hφ_bdry x).2, (hφ_bdry x).1, mul_zero, mul_zero, sub_self] at h0
    have hadd := intervalIntegral.integral_add
      ((hφ_cont.comp (continuous_id.prodMk (continuous_const (y := x)))).intervalIntegrable
        (μ := volume) 1 2)
      ((continuous_id.mul (hslice_t_cont x)).intervalIntegrable (μ := volume) 1 2)
    simp only [Function.comp_apply, id_eq, Pi.mul_apply] at hadd
    simp only [one_mul] at h0; linarith
  have h_ibp_t_θ : ∀ x : ℝ,
      ∫ t in Ioo (1 : ℝ) 2, (if x ∈ S then θAc t else θBc t) * deriv (fun t' ↦ φ (t', x)) t =
        -∫ t in Ioo (1 : ℝ) 2, a x * stress t * φ (t, x) := by
    intro x
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hcongr_L : ∫ t in (1 : ℝ)..2,
        (if x ∈ S then θAc t else θBc t) * deriv (fun t' ↦ φ (t', x)) t =
        ∫ t in (1 : ℝ)..2, (if x ∈ S then θA t else θB t) * deriv (fun t' ↦ φ (t', x)) t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
        simp only [θAc, θBc, hmax_eq ht.1]
    rw [hcongr_L]
    have hd_θ : ∀ t ∈ uIcc (1 : ℝ) 2, HasDerivAt (fun s ↦ if x ∈ S then θA s else θB s)
        (a x * stress t) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      simp only [a, stress, θAc, hmax_eq ht.1]
      split_ifs
      · convert hasDerivAt_thetaBar (mu := mu) hτ A φA ht_pos using 1; ring
      · convert hasDerivAt_thetaBar (mu := mu) hτ B φB ht_pos using 1
        rw [hinterf t ht]; ring
    have hint1 : IntervalIntegrable (fun t ↦ a x * stress t * φ (t, x)) volume 1 2 :=
      ((continuous_const.mul hstress_cont).mul
        (hφ_cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 1 2
    have hθ_c : Continuous
        (fun s ↦ (if x ∈ S then θAc s else θBc s) * deriv (fun t' ↦ φ (t', x)) s) :=
      (by by_cases h : x ∈ S <;> simp [h, hθAc_cont, hθBc_cont] :
        Continuous (fun s ↦ if x ∈ S then θAc s else θBc s)).mul (hslice_t_cont x)
    have hint2 : IntervalIntegrable
        (fun t ↦ (if x ∈ S then θA t else θB t) * deriv (fun s ↦ φ (s, x)) t) volume 1 2 :=
      (hθ_c.intervalIntegrable (μ := volume) 1 2).congr fun t ht ↦ by
        rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
        simp only [θAc, θBc, hmax_eq (le_of_lt ht.1)]
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (hd_θ t ht).fun_mul (hslice_t_d t x)) (hint1.add hint2)
    rw [(hφ_bdry x).2, (hφ_bdry x).1, mul_zero, mul_zero, sub_self] at h0
    have hadd := intervalIntegral.integral_add hint1 hint2
    linarith
  have h_ibp_x_zero : ∀ t : ℝ, ∫ x in Ω, deriv (fun x' ↦ φ (t, x')) x = 0 := by
    intro t
    obtain ⟨hcd, hcs, hts⟩ := hslice_x t
    rw [show ∫ x in Ω, deriv (fun x' ↦ φ (t, x')) x = ∫ x : ℝ, deriv (fun x' ↦ φ (t, x')) x from by
      rw [← integral_indicator hΩ.measurableSet]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Ω
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx]
        have hev : (fun x' ↦ φ (t, x')) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport (fun x' ↦ φ (t, x'))).isOpen_compl.mem_nhds
            fun h ↦ hx (hts h)] with y hy
          exact image_eq_zero_of_notMem_tsupport (f := fun x' ↦ φ (t, x')) hy
        exact (by simpa using hev.deriv_eq : deriv (fun x' ↦ φ (t, x')) x = 0).symm]
    exact integral_deriv_eq_zero_of_hasCompactSupport hcd hcs
  have hsymm : ∀ {f : ℝ × ℝ → ℝ}, IntegrableOn f (Ioo (1 : ℝ) 2 ×ˢ Ω) volume →
      ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, f p = ∫ x in Ω, ∫ t in Ioo (1 : ℝ) 2, f (t, x) := by
    intro f hf
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod_symm f (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])
  have hint_prod : ∀ {f g : ℝ × ℝ → ℝ} {M : ℝ},
      Measurable f → (∀ p ∈ Ioo (1 : ℝ) 2 ×ˢ Ω, |f p| ≤ M) →
      Continuous g → HasCompactSupport g →
      IntegrableOn (fun p ↦ f p * g p) (Ioo (1 : ℝ) 2 ×ˢ Ω) volume := by
    intro f g M hf hM hg hgs
    refine ((hg.integrable_of_hasCompactSupport hgs).integrableOn.norm.const_mul (max M 0)).mono'
      (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod hΩ.measurableSet) fun p hp ↦ ?_
    rw [norm_mul, Real.norm_eq_abs (f p)]
    exact mul_le_mul_of_nonneg_right (le_trans (hM p hp) (le_max_left _ _)) (norm_nonneg _)
  have hint_cont : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → HasCompactSupport f →
      IntegrableOn f (Ioo (1 : ℝ) 2 ×ˢ Ω) volume := fun hf hs ↦
    (hf.integrable_of_hasCompactSupport hs).integrableOn
  have hint_aφ : IntegrableOn (fun p : ℝ × ℝ ↦ a p.2 * φ p) (Ioo (1 : ℝ) 2 ×ˢ Ω) volume :=
    hint_prod (ha_meas.comp measurable_snd) (fun p _ ↦ ha_bound p.2) hφ_cont hsupp
  have hint_Vφx : IntegrableOn (fun p : ℝ × ℝ ↦ V p.2 * deriv (fun x ↦ φ (p.1, x)) p.2)
      (Ioo (1 : ℝ) 2 ×ˢ Ω) volume :=
    hint_cont ((hV_cont.comp continuous_snd).mul hφ_x_cont) hφ_x_supp.mul_left
  have hint_Vφt : IntegrableOn (fun p : ℝ × ℝ ↦ V p.2 * deriv (fun t ↦ φ (t, p.2)) p.1)
      (Ioo (1 : ℝ) 2 ×ˢ Ω) volume :=
    hint_cont ((hV_cont.comp continuous_snd).mul hφ_t_cont) hφ_t_supp.mul_left
  have hint_uφt : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * a p.2 * deriv (fun t ↦ φ (t, p.2)) p.1)
      (Ioo (1 : ℝ) 2 ×ˢ Ω) volume :=
    hint_prod (f := fun p : ℝ × ℝ ↦ p.1 * a p.2) (M := 2 * max |A| |B|)
      (measurable_fst.mul (ha_meas.comp measurable_snd))
      (fun p hp ↦ by
        rw [abs_mul, abs_of_pos (lt_trans zero_lt_one hp.1.1)]
        exact mul_le_mul (le_of_lt hp.1.2) (ha_bound p.2) (abs_nonneg _) (by norm_num))
      hφ_t_cont hφ_t_supp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Mass
    dsimp only; rw [integral_sub hint_uφt hint_Vφx]
    have h1 : ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, p.1 * a p.2 * deriv (fun t ↦ φ (t, p.2)) p.1 =
        -∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, a p.2 * φ p := by
      rw [hsymm hint_uφt, hsymm hint_aφ, ← integral_neg]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      dsimp only
      rw [show (fun t ↦ t * a x * deriv (fun t' ↦ φ (t', x)) t) =
          fun t ↦ a x * (t * deriv (fun t' ↦ φ (t', x)) t) from funext fun _ ↦ by ring,
        integral_const_mul, h_ibp_t_lin x, integral_const_mul]; ring
    have h2 : ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, V p.2 * deriv (fun x ↦ φ (p.1, x)) p.2 =
        -∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, a p.2 * φ p := by
      rw [Measure.volume_eq_prod, setIntegral_prod _ hint_Vφx,
        setIntegral_prod _ hint_aφ, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      dsimp only; obtain ⟨hcd, hcs, hts⟩ := hslice_x t
      exact hV_ibp (fun x ↦ φ (t, x)) hcd hcs hts
    rw [h1, h2, sub_self]
  · -- Momentum
    dsimp only
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod hΩ.measurableSet) fun p hp ↦ by
      rw [hstress_eq p.1 ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩ p.2]]
    have hint_str_φx : IntegrableOn (fun p : ℝ × ℝ ↦ stress p.1 * deriv (fun x ↦ φ (p.1, x)) p.2)
        (Ioo (1 : ℝ) 2 ×ˢ Ω) volume :=
      hint_prod (f := fun p : ℝ × ℝ ↦ stress p.1) (M := Mstr)
        (hstress_cont.measurable.comp measurable_fst)
        (fun p hp ↦ by simpa [Real.norm_eq_abs] using hMstr p.1 ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩)
        hφ_x_cont hφ_x_supp
    rw [integral_sub hint_Vφt hint_str_φx]
    have h1 : ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, V p.2 * deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := by
      rw [hsymm hint_Vφt]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
        dsimp only; rw [integral_const_mul, h_ibp_t_const x, mul_zero]
    have h2 : ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, stress p.1 * deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := by
      rw [Measure.volume_eq_prod, setIntegral_prod _ hint_str_φx]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ by
        dsimp only; rw [integral_const_mul, h_ibp_x_zero t, mul_zero]
    rw [h1, h2, sub_self]
  · -- Energy
    dsimp only
    have hcongr : ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
        (((1 / 2 : ℝ) * (V p.2) ^ 2 + (if p.2 ∈ S then θA p.1 else θB p.1)) *
            deriv (fun t ↦ φ (t, p.2)) p.1 -
          ((if p.2 ∈ S then θA p.1 else θB p.1) * τ (p.1 * a p.2) +
            (mu / (p.1 * a p.2)) * a p.2) * V p.2 * deriv (fun x ↦ φ (p.1, x)) p.2) =
        ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
          (((1 / 2 : ℝ) * (V p.2) ^ 2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
            (if p.2 ∈ S then θAc p.1 else θBc p.1) * deriv (fun t ↦ φ (t, p.2)) p.1) -
            stress p.1 * (V p.2 * deriv (fun x ↦ φ (p.1, x)) p.2)) :=
      setIntegral_congr_fun (measurableSet_Ioo.prod hΩ.measurableSet) fun p hp ↦ by
        rw [hstress_eq p.1 ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩ p.2]
        simp only [θAc, θBc, hmax_eq (le_of_lt hp.1.1)]; ring
    rw [hcongr]
    have hint_kin : IntegrableOn
        (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (V p.2) ^ 2 * deriv (fun t ↦ φ (t, p.2)) p.1)
        (Ioo (1 : ℝ) 2 ×ˢ Ω) volume :=
      hint_cont ((continuous_const.mul ((hV_cont.comp continuous_snd).pow 2)).mul hφ_t_cont)
        hφ_t_supp.mul_left
    have hint_θφt : IntegrableOn
        (fun p : ℝ × ℝ ↦ (if p.2 ∈ S then θAc p.1 else θBc p.1) * deriv (fun t ↦ φ (t, p.2)) p.1)
        (Ioo (1 : ℝ) 2 ×ˢ Ω) volume :=
      hint_prod (f := fun p : ℝ × ℝ ↦ if p.2 ∈ S then θAc p.1 else θBc p.1) (M := max MθA MθB)
        (Measurable.ite (measurable_snd hS) (hθAc_cont.measurable.comp measurable_fst)
          (hθBc_cont.measurable.comp measurable_fst))
        (fun p hp ↦ by
          have hp1 : p.1 ∈ Icc (1 : ℝ) 2 := ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩
          split_ifs
          · exact le_trans (by simpa [Real.norm_eq_abs] using hMθA p.1 hp1) (le_max_left _ _)
          · exact le_trans (by simpa [Real.norm_eq_abs] using hMθB p.1 hp1) (le_max_right _ _))
        hφ_t_cont hφ_t_supp
    have hint_flux : IntegrableOn
        (fun p : ℝ × ℝ ↦ stress p.1 * (V p.2 * deriv (fun x ↦ φ (p.1, x)) p.2))
        (Ioo (1 : ℝ) 2 ×ˢ Ω) volume :=
      hint_prod (f := fun p : ℝ × ℝ ↦ stress p.1) (M := Mstr)
        (hstress_cont.measurable.comp measurable_fst)
        (fun p hp ↦ by simpa [Real.norm_eq_abs] using hMstr p.1 ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩)
        ((hV_cont.comp continuous_snd).mul hφ_x_cont) hφ_x_supp.mul_left
    have hint_astr : IntegrableOn (fun p : ℝ × ℝ ↦ a p.2 * stress p.1 * φ p)
        (Ioo (1 : ℝ) 2 ×ˢ Ω) volume :=
      hint_prod (f := fun p : ℝ × ℝ ↦ a p.2 * stress p.1) (M := max |A| |B| * max Mstr 0)
        ((ha_meas.comp measurable_snd).mul (hstress_cont.measurable.comp measurable_fst))
        (fun p hp ↦ by
          rw [abs_mul]
          have h1 : |stress p.1| ≤ max Mstr 0 := le_trans
            (by simpa [Real.norm_eq_abs] using hMstr p.1 ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩)
            (le_max_left _ _)
          exact mul_le_mul (ha_bound p.2) h1 (abs_nonneg _)
            (le_trans (abs_nonneg A) (le_max_left _ _)))
        hφ_cont hsupp
    have hint_lhs : IntegrableOn (fun p : ℝ × ℝ ↦
        (1 / 2 : ℝ) * (V p.2) ^ 2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
          (if p.2 ∈ S then θAc p.1 else θBc p.1) * deriv (fun t ↦ φ (t, p.2)) p.1)
        (Ioo (1 : ℝ) 2 ×ˢ Ω) volume := hint_kin.add hint_θφt
    rw [integral_sub hint_lhs hint_flux, integral_add hint_kin hint_θφt]
    have h1 : ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
        (1 / 2 : ℝ) * (V p.2) ^ 2 * deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := by
      rw [hsymm hint_kin]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
        dsimp only; rw [integral_const_mul, h_ibp_t_const x, mul_zero]
    have h2 : ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
        (if p.2 ∈ S then θAc p.1 else θBc p.1) * deriv (fun t ↦ φ (t, p.2)) p.1 =
        -∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, a p.2 * stress p.1 * φ p := by
      rw [hsymm hint_θφt, hsymm hint_astr, ← integral_neg]
      exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by dsimp only; exact h_ibp_t_θ x
    have h3 : ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω,
        stress p.1 * (V p.2 * deriv (fun x ↦ φ (p.1, x)) p.2) =
        -∫ p in Ioo (1 : ℝ) 2 ×ˢ Ω, a p.2 * stress p.1 * φ p := by
      rw [Measure.volume_eq_prod, setIntegral_prod _ hint_flux,
        setIntegral_prod _ hint_astr, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      dsimp only; obtain ⟨hcd, hcs, hts⟩ := hslice_x t
      rw [integral_const_mul, hV_ibp (fun x ↦ φ (t, x)) hcd hcs hts, mul_neg, ← integral_const_mul]
      congr 1; exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by ring
    rw [h1, zero_add, h2, h3, sub_self]
  · -- Weak velocity gradient
    dsimp only
    rw [integral_add hint_Vφx hint_aφ, Measure.volume_eq_prod,
      setIntegral_prod _ hint_Vφx, setIntegral_prod _ hint_aφ]
    have h2 : ∫ t in Ioo (1 : ℝ) 2, ∫ x in Ω, V x * deriv (fun x' ↦ φ (t, x')) x =
        -∫ t in Ioo (1 : ℝ) 2, ∫ x in Ω, a x * φ (t, x) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      obtain ⟨hcd, hcs, hts⟩ := hslice_x t
      exact hV_ibp (fun x ↦ φ (t, x)) hcd hcs hts
    simp only [h2, neg_add_cancel]

private theorem piecewise_linear_ibp (A B : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    ∫ x : ℝ, (if x < 0 then A * x else B * x) * deriv g x =
      -∫ x : ℝ, (if x < 0 then A else B) * g x := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  set M := max R 0 + 1
  have hM0 : 0 < M := by dsimp [M]; linarith [le_max_right R 0]
  have hM : R < M := lt_of_le_of_lt (le_max_left R 0) (by dsimp [M]; linarith)
  have hg_zero : ∀ x : ℝ, R < |x| → g x = 0 := fun x hx ↦ by
    by_contra hne
    have hmem := hR (subset_tsupport g hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem; linarith
  have hbig : ∀ x : ℝ, x ∉ Ioc (-M) M → R < |x| := fun x hx ↦ by
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h | h <;> [rw [abs_of_nonpos (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
      linarith
  have hdg_out : ∀ x : ℝ, x ∉ Ioc (-M) M → deriv g x = 0 := fun x hx ↦ by
    have hev : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (hbig x hx)] with y hy
      exact hg_zero y hy
    simpa using hev.deriv_eq
  have htrunc : ∀ (F : ℝ → ℝ), (∀ x, x ∉ Ioc (-M) M → F x = 0) →
      ∫ x : ℝ, F x = ∫ x in (-M)..M, F x := fun F hF ↦ by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioc (-M) M <;> simp [hx, hF]
  rw [htrunc _ fun x hx ↦ by simp [hdg_out x hx],
    htrunc _ fun x hx ↦ by simp [hg_zero x (hbig x hx)]]
  have hV_cont := continuous_piecewise_linear A B
  have hint_ab : ∀ u v : ℝ,
      IntervalIntegrable (fun x ↦ (if x < 0 then A else B) * g x) volume u v :=
    fun u v ↦ IntervalIntegrable.mono_fun'
      ((hg.continuous.norm.const_mul (max |A| |B|)).intervalIntegrable (μ := volume) u v)
      ((Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable.mul
        hg.continuous.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        dsimp only; rw [norm_mul, Real.norm_eq_abs (if x < 0 then A else B)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _])
  have hVg : Continuous (fun x ↦ (if x < 0 then A * x else B * x) * deriv g x) :=
    hV_cont.mul (hg.continuous_deriv le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hVg.intervalIntegrable (μ := volume) (-M) 0) (hVg.intervalIntegrable (μ := volume) 0 M),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_ab (-M) 0) (hint_ab 0 M)]
  have hseg : ∀ (f1 f2 : ℝ → ℝ),
      (∀ x ∈ Ioo (-M) 0, f1 x = f2 x) → ∫ x in (-M)..0, f1 x = ∫ x in (-M)..0, f2 x := by
    intro f1 f2 hf
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hf
  have hsegR : ∀ (f1 f2 : ℝ → ℝ),
      (∀ x ∈ Ioc (0 : ℝ) M, f1 x = f2 x) → ∫ x in (0 : ℝ)..M, f1 x = ∫ x in (0 : ℝ)..M, f2 x := by
    intro f1 f2 hf
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_congr_fun measurableSet_Ioc hf
  rw [hseg (fun x ↦ (if x < 0 then A * x else B * x) * deriv g x) (fun x ↦ A * x * deriv g x)
      fun x hx ↦ by simp [hx.2],
    hsegR (fun x ↦ (if x < 0 then A * x else B * x) * deriv g x) (fun x ↦ B * x * deriv g x)
      fun x hx ↦ by simp [not_lt.mpr (le_of_lt hx.1)],
    hseg (fun x ↦ (if x < 0 then A else B) * g x) (fun x ↦ A * g x)
      fun x hx ↦ by simp [hx.2],
    hsegR (fun x ↦ (if x < 0 then A else B) * g x) (fun x ↦ B * g x)
      fun x hx ↦ by simp [not_lt.mpr (le_of_lt hx.1)]]
  have hibp_seg : ∀ (c u v : ℝ),
      (∫ x in u..v, c * g x) + (∫ x in u..v, c * x * deriv g x) = c * v * g v - c * u * g u := by
    intro c u v
    have h1 : Continuous (fun x ↦ c * g x) := continuous_const.mul hg.continuous
    have h2 : Continuous (fun x ↦ c * x * deriv g x) :=
      (continuous_const.mul continuous_id).mul (hg.continuous_deriv le_rfl)
    have h12 : Continuous (fun x ↦ c * g x + c * x * deriv g x) := h1.add h2
    rw [← intervalIntegral.integral_add (h1.intervalIntegrable u v) (h2.intervalIntegrable u v)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ by
        convert ((hasDerivAt_id' x).const_mul c).fun_mul
          (hg.differentiable one_ne_zero x).hasDerivAt using 1; ring)
      (h12.intervalIntegrable u v)
  have h1 := hibp_seg A (-M) 0
  have h2 := hibp_seg B 0 M
  rw [hg_zero (-M) (by rw [abs_neg, abs_of_pos hM0]; exact hM), mul_zero, mul_zero, sub_zero] at h1
  rw [hg_zero M (by rw [abs_of_pos hM0]; exact hM), mul_zero, mul_zero, zero_mul, sub_zero] at h2
  linarith

/-- **Lemma 4.1 (Part A)**: under `(interfcond2)`, the interface condition `(interfcond)` holds
across `x = 0` and the single-interface state `(spsoln1)` is an exact weak solution of `(vhcg)`
with `κ = 0` on `(1, 2) × ℝ`. -/
theorem lemma_4_1_single_interface_weakSol {mu A B φA φB : ℝ} {τ : ℝ → ℝ}
    (hτ : Continuous τ) (hA : 0 < A) (hAB : 2 * A < B)
    (hinterf : ∀ t ∈ Icc (1 : ℝ) 2,
      τ (A * t) * thetaBar mu τ A φA t = τ (B * t) * thetaBar mu τ B φB t) :
    (∀ t ∈ Icc (1 : ℝ) 2,
      (thermoStress (cfFreeEnergy τ) (B * t, thetaBar mu τ B φB t) + (mu / (B * t)) * B) -
        (thermoStress (cfFreeEnergy τ) (A * t, thetaBar mu τ A φA t) + (mu / (A * t)) * A) = 0) ∧
    IsAdiabaticGasWeakSol mu τ
      (fun p ↦ if p.2 < 0 then A * p.1 else B * p.1)
      (fun p ↦ if p.2 < 0 then A * p.2 else B * p.2)
      (fun p ↦ if p.2 < 0 then A else B)
      (fun p ↦ if p.2 < 0 then thetaBar mu τ A φA p.1 else thetaBar mu τ B φB p.1)
      Set.univ := by
  have hB : 0 < B := by linarith
  constructor
  · intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    rw [thermoStress_cfFreeEnergy hτ, thermoStress_cfFreeEnergy hτ]
    have h1 : thetaBar mu τ B φB t * τ (B * t) = thetaBar mu τ A φA t * τ (A * t) := by
      linarith [hinterf t ht]
    rw [h1]; field_simp [ht_ne, ne_of_gt hA, ne_of_gt hB]; ring
  · classical
    have hw := isAdiabaticGasWeakSol_twoState hτ (ne_of_gt hA) (ne_of_gt hB) hinterf
      isOpen_univ measurableSet_Iio (continuous_piecewise_linear A B)
      (fun g hg hcs _ ↦ by simpa [Measure.restrict_univ] using piecewise_linear_ibp A B hg hcs)
    convert hw using 1
    · funext p; simp only [mem_Iio]; split_ifs <;> ring
    · funext p; simp only [mem_Iio]
    · funext p; simp only [mem_Iio]

/-- Symmetric interface weak solution `(spsoln2)` with state `B` for `x < 0` and state `A` for
`x > 0`. -/
theorem single_interface_symmetric_weakSol {mu A B φA φB : ℝ} {τ : ℝ → ℝ}
    (hτ : Continuous τ) (hA : 0 < A) (hAB : 2 * A < B)
    (hinterf : ∀ t ∈ Icc (1 : ℝ) 2,
      τ (A * t) * thetaBar mu τ A φA t = τ (B * t) * thetaBar mu τ B φB t) :
    IsAdiabaticGasWeakSol mu τ
      (fun p ↦ if p.2 < 0 then B * p.1 else A * p.1)
      (fun p ↦ if p.2 < 0 then B * p.2 else A * p.2)
      (fun p ↦ if p.2 < 0 then B else A)
      (fun p ↦ if p.2 < 0 then thetaBar mu τ B φB p.1 else thetaBar mu τ A φA p.1)
      Set.univ := by
  have hB : 0 < B := by linarith
  classical
  have hw := isAdiabaticGasWeakSol_twoState hτ (ne_of_gt hB) (ne_of_gt hA)
    (fun t ht ↦ (hinterf t ht).symm)
    isOpen_univ measurableSet_Iio (continuous_piecewise_linear B A)
    (fun g hg hcs _ ↦ by simpa [Measure.restrict_univ] using piecewise_linear_ibp B A hg hcs)
  convert hw using 1
  · funext p; simp only [mem_Iio]; split_ifs <;> ring
  · funext p; simp only [mem_Iio]
  · funext p; simp only [mem_Iio]

/-- **Lemma 4.1 (Part B — Existence Construction)**: given `0 < A < 2A < B`, `μ, φ_A, φ_B > 0`,
and continuous `τ₀ : ℝ → ℝ` positive on `[A, 2A]`, there exists a continuous constitutive
function `τ : ℝ → ℝ` agreeing with `τ₀` on `[A, 2A]` such that `(interfcond2)` holds on `[1, 2]`
and `θ_A, θ_B > 0` on `[1, 2]`. -/
theorem lemma_4_1_exists_constitutive_tau {mu A B φA φB : ℝ} {τ₀ : ℝ → ℝ}
    (hτ₀ : Continuous τ₀) (hA : 0 < A) (hAB : 2 * A < B)
    (hmu : 0 < mu) (hφA : 0 < φA) (hφB : 0 < φB)
    (hτ₀_pos : ∀ u ∈ Icc A (2 * A), 0 < τ₀ u) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ (∀ u ∈ Icc A (2 * A), τ u = τ₀ u) ∧
      (∀ t ∈ Icc (1 : ℝ) 2, 0 < thetaBar mu τ A φA t ∧ 0 < thetaBar mu τ B φB t) ∧
      (∀ t ∈ Icc (1 : ℝ) 2,
        τ (A * t) * thetaBar mu τ A φA t = τ (B * t) * thetaBar mu τ B φB t) := by
  have hB : 0 < B := by linarith
  set θA := thetaBar mu τ₀ A φA
  set θAc : ℝ → ℝ := fun s ↦ θA (max s (1 / 2 : ℝ))
  set g : ℝ → ℝ := fun s ↦ mu * B / s + B * τ₀ (A * s) * θAc s
  set θHat : ℝ → ℝ := fun t ↦ φB + ∫ s in (1 : ℝ)..t, g s
  have hθAc_cont : Continuous θAc := continuous_thetaBar_clamp hτ₀ A φA
  have hθA_cont : ContinuousOn θA (Ioi (0 : ℝ)) := continuousOn_thetaBar hτ₀ A φA
  have hg_cont : ContinuousOn g (Ioi (0 : ℝ)) :=
    (continuousOn_const.div continuousOn_id (fun s hs ↦ ne_of_gt hs)).add
      ((continuousOn_const.mul (hτ₀.comp (continuous_const.mul continuous_id)).continuousOn).mul
        hθAc_cont.continuousOn)
  have hg_meas : Measurable g :=
    (measurable_const.div measurable_id).add
      ((measurable_const.mul (hτ₀.measurable.comp (measurable_const.mul measurable_id))).mul
        hθAc_cont.measurable)
  have hθHat_deriv : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt θHat (g t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hsub : uIcc (1 : ℝ) t ⊆ Ioi (0 : ℝ) := fun s hs ↦ by
      rw [mem_uIcc] at hs; change 0 < s; rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact (intervalIntegral.integral_hasDerivAt_right (hg_cont.mono hsub).intervalIntegrable
      hg_meas.stronglyMeasurable.stronglyMeasurableAtFilter
      (hg_cont.continuousAt (Ioi_mem_nhds ht_pos))).const_add φB
  have hθHat_cont : ContinuousOn θHat (Icc 1 2) :=
    fun t ht ↦ (hθHat_deriv t ht).continuousAt.continuousWithinAt
  have hθHat_pos : ∀ t ∈ Icc (1 : ℝ) 2, 0 < θHat t := by
    intro t ht
    have hint_nn : 0 ≤ ∫ s in (1 : ℝ)..t, g s := by
      refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_
      have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
      have hAs : A * s ∈ Icc A (2 * A) := ⟨by nlinarith [hs.1], by nlinarith [hs.2, ht.2]⟩
      have h1 : 0 < mu * B / s := div_pos (mul_pos hmu hB) hs_pos
      have hmax : max s (1 / 2 : ℝ) = s := max_eq_left (by linarith [hs.1])
      have h2 : 0 < B * τ₀ (A * s) * θAc s := by
        rw [show θAc s = θA s from by simp only [θAc, hmax]]
        exact mul_pos (mul_pos hB (hτ₀_pos _ hAs)) (thetaBar_pos hmu hA hφA hs.1)
      dsimp [g]; linarith
    dsimp [θHat]; linarith
  set fB : ℝ → ℝ := fun u ↦ τ₀ (A * (u / B)) * θA (u / B) / θHat (u / B)
  have hfB_cont : ContinuousOn fB (Icc B (2 * B)) := by
    have hdiv : MapsTo (fun u : ℝ ↦ u / B) (Icc B (2 * B)) (Icc 1 2) := fun u hu ↦
      ⟨(one_le_div hB).mpr hu.1, (div_le_iff₀ hB).mpr (by linarith [hu.2])⟩
    exact (((hτ₀.comp (continuous_const.mul (continuous_id.div_const B))).continuousOn).mul
      (hθA_cont.comp (continuous_id.div_const B).continuousOn fun u hu ↦
        lt_of_lt_of_le zero_lt_one (hdiv hu).1)).div
      (hθHat_cont.comp (continuous_id.div_const B).continuousOn hdiv)
      fun u hu ↦ ne_of_gt (hθHat_pos _ (hdiv hu))
  set lin : ℝ → ℝ := fun u ↦
    ((B - u) / (B - 2 * A)) * τ₀ (2 * A) + ((u - 2 * A) / (B - 2 * A)) * fB B
  set τ : ℝ → ℝ := fun u ↦
    if u ≤ 2 * A then τ₀ u else if u ≤ B then lin u else if u ≤ 2 * B then fB u else fB (2 * B)
  have hlin_L : lin (2 * A) = τ₀ (2 * A) := by
    dsimp [lin]; field_simp [show B - 2 * A ≠ 0 by linarith]; ring
  have hlin_R : lin B = fB B := by
    dsimp [lin]; field_simp [show B - 2 * A ≠ 0 by linarith]; ring
  have hτ_cont : Continuous τ := by
    have h1 : ContinuousOn τ (Iic (2 * A)) :=
      hτ₀.continuousOn.congr fun u hu ↦ by simp [τ, mem_Iic.mp hu]
    have h2 : ContinuousOn τ (Icc (2 * A) B) := by
      have hlin_c : Continuous lin :=
        (((continuous_const.sub continuous_id).div_const _).mul continuous_const).add
          (((continuous_id.sub continuous_const).div_const _).mul continuous_const)
      refine hlin_c.continuousOn.congr fun u hu ↦ ?_
      dsimp [τ]; split_ifs with h1' h2'
      · rw [le_antisymm h1' hu.1, hlin_L]
      · rfl
      · exact absurd hu.2 h2'
      · exact absurd hu.2 h2'
    have h3 : ContinuousOn τ (Icc B (2 * B)) := by
      refine hfB_cont.congr fun u hu ↦ ?_
      dsimp [τ]; split_ifs with h1' h2' h3'
      · linarith [hu.1]
      · rw [le_antisymm h2' hu.1, hlin_R]
      · rfl
      · exact absurd hu.2 h3'
    have h4 : ContinuousOn τ (Ici (2 * B)) := by
      refine (continuousOn_const (c := fB (2 * B))).congr fun u hu ↦ ?_
      dsimp [τ]; split_ifs with h1' h2' h3'
      · linarith [mem_Ici.mp hu]
      · linarith [mem_Ici.mp hu]
      · rw [le_antisymm h3' hu]
      · rfl
    have hglue : ∀ {x y : ℝ}, x ≤ y → Iic x ∪ Icc x y = Iic y := fun {x y} hxy ↦ by
      ext u; simp only [mem_Iic, mem_union, mem_Icc]
      exact ⟨fun h ↦ h.elim (fun h' ↦ le_trans h' hxy) fun h' ↦ h'.2,
        fun h ↦ (le_total u x).imp id fun h' ↦ ⟨h', h⟩⟩
    have h12 : ContinuousOn τ (Iic B) :=
      hglue (le_of_lt hAB) ▸ h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
    have h123 : ContinuousOn τ (Iic (2 * B)) :=
      hglue (show B ≤ 2 * B by linarith) ▸ h12.union_of_isClosed h3 isClosed_Iic isClosed_Icc
    exact continuousOn_univ.mp ((by ext u; simp : (univ : Set ℝ) = Iic (2 * B) ∪ Ici (2 * B)) ▸
      h123.union_of_isClosed h4 isClosed_Iic isClosed_Ici)
  have hτ_on_A : ∀ u ∈ Icc A (2 * A), τ u = τ₀ u := fun u hu ↦ by simp [τ, hu.2]
  have hτ_on_B : ∀ t ∈ Icc (1 : ℝ) 2, τ (B * t) = τ₀ (A * t) * θA t / θHat t := by
    intro t ht
    have h2 : B * t / B = t := mul_div_cancel_left₀ t (ne_of_gt hB)
    dsimp [τ]; split_ifs with h1' h2' h3'
    · nlinarith [ht.1]
    · have ht1 : t = 1 := by nlinarith [ht.1]
      rw [ht1, mul_one, hlin_R]; simp [fB, div_self (ne_of_gt hB)]
    · simp [fB, h2]
    · exact absurd (by nlinarith [ht.2]) h3'
  have hθA_eq : ∀ t ∈ Icc (1 : ℝ) 2, θA t = thetaBar mu τ A φA t := by
    refine thetaBar_unique hτ_cont A φA (thetaBar_one mu τ₀ A φA) fun t ht ↦ ?_
    rw [hτ_on_A _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩]
    exact hasDerivAt_thetaBar hτ₀ A φA (lt_of_lt_of_le zero_lt_one ht.1)
  have hθB_eq : ∀ t ∈ Icc (1 : ℝ) 2, θHat t = thetaBar mu τ B φB t := by
    refine thetaBar_unique hτ_cont B φB (by simp [θHat]) fun t ht ↦ ?_
    convert hθHat_deriv t ht using 1
    rw [hτ_on_B t ht]
    have hmax : max t (1 / 2 : ℝ) = t := max_eq_left (by linarith [ht.1])
    have hne : θHat t ≠ 0 := ne_of_gt (hθHat_pos t ht)
    simp only [g, θAc, hmax]; field_simp [hne]; ring
  refine ⟨τ, hτ_cont, hτ_on_A, ?_, ?_⟩
  · intro t ht
    exact ⟨thetaBar_pos hmu hA hφA ht.1, thetaBar_pos hmu hB hφB ht.1⟩
  · intro t ht
    rw [hτ_on_A _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, hτ_on_B t ht,
      ← hθA_eq t ht, ← hθB_eq t ht]
    field_simp [ne_of_gt (hθHat_pos t ht)]

/-! ### 4. Periodic Oscillating Solutions & Rescaled Limits on `Q = (1, 2) × (-1, 1)` -/

/-- Periodic specific volume `u(t, x) = t * periodicStep λ A B x` (`perU2`). -/
noncomputable def adiabaticPeriodicU (lam A B : ℝ) (p : ℝ × ℝ) : ℝ := p.1 * periodicStep lam A B p.2

/-- Periodic deformation `y(t, x) = t * periodicPrimitive λ A B x` (`perY2`). -/
noncomputable def adiabaticPeriodicY (lam A B : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * periodicPrimitive lam A B p.2

/-- Periodic velocity `v(t, x) = periodicPrimitive λ A B x` (`perY2`). -/
noncomputable def adiabaticPeriodicV (lam A B : ℝ) (p : ℝ × ℝ) : ℝ := periodicPrimitive lam A B p.2

/-- Periodic strain-rate / velocity gradient `v_x(t, x) = periodicStep λ A B x`. -/
noncomputable def adiabaticPeriodicVx (lam A B : ℝ) (p : ℝ × ℝ) : ℝ := periodicStep lam A B p.2

/-- Periodic temperature `θ(t, x)` alternating between `θ_A(t)` and `θ_B(t)` (`perU2`). -/
noncomputable def adiabaticPeriodicTheta (mu : ℝ) (τ : ℝ → ℝ) (lam A B φA φB : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  periodicStep lam (thetaBar mu τ A φA p.1) (thetaBar mu τ B φB p.1) p.2

/-- Definitional evaluation for `adiabaticPeriodicU`. -/
@[simp] theorem adiabaticPeriodicU_apply (lam A B t x : ℝ) :
    adiabaticPeriodicU lam A B (t, x) = t * periodicStep lam A B x := by rfl

/-- Definitional evaluation for `adiabaticPeriodicY`. -/
@[simp] theorem adiabaticPeriodicY_apply (lam A B t x : ℝ) :
    adiabaticPeriodicY lam A B (t, x) = t * periodicPrimitive lam A B x := by rfl

/-- Definitional evaluation for `adiabaticPeriodicV`. -/
@[simp] theorem adiabaticPeriodicV_apply (lam A B t x : ℝ) :
    adiabaticPeriodicV lam A B (t, x) = periodicPrimitive lam A B x := by rfl

/-- Definitional evaluation for `adiabaticPeriodicVx`. -/
@[simp] theorem adiabaticPeriodicVx_apply (lam A B t x : ℝ) :
    adiabaticPeriodicVx lam A B (t, x) = periodicStep lam A B x := by rfl

/-- Definitional evaluation for `adiabaticPeriodicTheta`. -/
@[simp] theorem adiabaticPeriodicTheta_apply (mu : ℝ) (τ : ℝ → ℝ) (lam A B φA φB t x : ℝ) :
    adiabaticPeriodicTheta mu τ lam A B φA φB (t, x) =
      periodicStep lam (thetaBar mu τ A φA t) (thetaBar mu τ B φB t) x := by rfl

/-- Rescaled sequence `(y_n, u_n, v_n, vx_n, θ_n)` (`exsoln4`, using `n + 1 : ℕ`). -/
noncomputable def adiabaticRescaledY (lam A B : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * adiabaticPeriodicY lam A B (p.1, ((n : ℝ) + 1) * p.2)

/-- Rescaled specific volume `u_n(t, x) = u(t, (n + 1) x)`. -/
noncomputable def adiabaticRescaledU (lam A B : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  adiabaticPeriodicU lam A B (p.1, ((n : ℝ) + 1) * p.2)

/-- Rescaled velocity `v_n(t, x) = (n + 1)⁻¹ * v(t, (n + 1) x)`. -/
noncomputable def adiabaticRescaledV (lam A B : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * adiabaticPeriodicV lam A B (p.1, ((n : ℝ) + 1) * p.2)

/-- Rescaled velocity gradient `∂_x v_n(t, x) = periodicStep λ A B ((n + 1) x)`. -/
noncomputable def adiabaticRescaledVx (lam A B : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  adiabaticPeriodicVx lam A B (p.1, ((n : ℝ) + 1) * p.2)

/-- Rescaled temperature `θ_n(t, x) = θ(t, (n + 1) x)`. -/
noncomputable def adiabaticRescaledTheta (mu : ℝ) (τ : ℝ → ℝ) (lam A B φA φB : ℝ)
    (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  adiabaticPeriodicTheta mu τ lam A B φA φB (p.1, ((n : ℝ) + 1) * p.2)

/-- Definitional evaluation for `adiabaticRescaledU`. -/
@[simp] theorem adiabaticRescaledU_apply (lam A B : ℝ) (n : ℕ) (t x : ℝ) :
    adiabaticRescaledU lam A B n (t, x) = t * periodicStep lam A B (((n : ℝ) + 1) * x) := by rfl

/-- Definitional evaluation for `adiabaticRescaledV`. -/
@[simp] theorem adiabaticRescaledV_apply (lam A B : ℝ) (n : ℕ) (t x : ℝ) :
    adiabaticRescaledV lam A B n (t, x) =
      ((n : ℝ) + 1)⁻¹ * periodicPrimitive lam A B (((n : ℝ) + 1) * x) := by rfl

/-- Definitional evaluation for `adiabaticRescaledVx`. -/
@[simp] theorem adiabaticRescaledVx_apply (lam A B : ℝ) (n : ℕ) (t x : ℝ) :
    adiabaticRescaledVx lam A B n (t, x) = periodicStep lam A B (((n : ℝ) + 1) * x) := by rfl

/-- Definitional evaluation for `adiabaticRescaledTheta`. -/
@[simp] theorem adiabaticRescaledTheta_apply (mu : ℝ) (τ : ℝ → ℝ) (lam A B φA φB : ℝ)
    (n : ℕ) (t x : ℝ) :
    adiabaticRescaledTheta mu τ lam A B φA φB n (t, x) =
      periodicStep lam (thetaBar mu τ A φA t) (thetaBar mu τ B φB t) (((n : ℝ) + 1) * x) := by rfl

/-- The periodic oscillating state `(perU2, perY2)` is an exact weak solution of `(vhcg)`
with `κ = 0` on `(1, 2) × ℝ`. -/
theorem adiabaticPeriodic_isWeakSol {mu A B φA φB lam : ℝ} {τ : ℝ → ℝ}
    (hτ : Continuous τ) (hA : 0 < A) (hB : 0 < B) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hinterf : ∀ t ∈ Icc (1 : ℝ) 2,
      τ (A * t) * thetaBar mu τ A φA t = τ (B * t) * thetaBar mu τ B φB t) :
    IsAdiabaticGasWeakSol mu τ
      (adiabaticPeriodicU lam A B) (adiabaticPeriodicV lam A B)
      (adiabaticPeriodicVx lam A B) (adiabaticPeriodicTheta mu τ lam A B φA φB) Set.univ := by
  classical
  have hw := isAdiabaticGasWeakSol_twoState hτ (ne_of_gt hA) (ne_of_gt hB) hinterf
    (S := {x : ℝ | Int.fract x < lam}) isOpen_univ (measurable_id.fract measurableSet_Iio)
    (continuous_periodicPrimitive (le_of_lt hlam0) (le_of_lt hlam1) A B)
    (fun g hg hcs _ ↦ by
      simpa [Measure.restrict_univ, periodicStep_apply] using
        integral_periodicPrimitive_mul_deriv hlam0 hlam1 zero_lt_one A B hg hcs)
  convert hw using 1 <;> funext ⟨t, x⟩ <;> simp [periodicStep_apply]

/-- Each rescaled state `(u_n, v_n, ∂_x v_n, θ_n)` (`exsoln4`) is an exact weak solution of
`(vhcg)` with `κ = 0` on any open spatial domain `Ω` (in particular `Ω = (-1, 1)`). -/
theorem adiabaticRescaled_isWeakSol {mu A B φA φB lam : ℝ} {τ : ℝ → ℝ}
    (hτ : Continuous τ) (hA : 0 < A) (hB : 0 < B) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hinterf : ∀ t ∈ Icc (1 : ℝ) 2,
      τ (A * t) * thetaBar mu τ A φA t = τ (B * t) * thetaBar mu τ B φB t)
    (n : ℕ) {Ω : Set ℝ} (hΩ : IsOpen Ω) :
    IsAdiabaticGasWeakSol mu τ
      (adiabaticRescaledU lam A B n) (adiabaticRescaledV lam A B n)
      (adiabaticRescaledVx lam A B n) (adiabaticRescaledTheta mu τ lam A B φA φB n) Ω := by
  classical
  set s : ℝ := (n : ℝ) + 1
  have hs : 0 < s := by positivity
  have hV_cont : Continuous (fun x : ℝ ↦ s⁻¹ * periodicPrimitive lam A B (s * x)) :=
    continuous_const.mul ((continuous_periodicPrimitive (le_of_lt hlam0) (le_of_lt hlam1) A B).comp
      (continuous_const.mul continuous_id))
  have hw := isAdiabaticGasWeakSol_twoState hτ (ne_of_gt hA) (ne_of_gt hB) hinterf
    (S := {x : ℝ | Int.fract (s * x) < lam}) hΩ
    ((measurable_const.mul measurable_id).fract measurableSet_Iio) hV_cont (fun g hg hcs hts ↦ by
      have h1 : ∫ x in Ω, (s⁻¹ * periodicPrimitive lam A B (s * x)) * deriv g x =
          ∫ x : ℝ, (s⁻¹ * periodicPrimitive lam A B (s * x)) * deriv g x := by
        rw [← integral_indicator hΩ.measurableSet]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Ω
        · simp [hx]
        · have hev : g =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds fun h ↦ hx (hts h)]
              with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          simp [Set.indicator_of_notMem hx, show deriv g x = 0 by simpa using hev.deriv_eq]
      have h2 : ∫ x in Ω, (if x ∈ {x : ℝ | Int.fract (s * x) < lam} then A else B) * g x =
          ∫ x : ℝ, periodicStep lam A B (s * x) * g x := by
        rw [← integral_indicator hΩ.measurableSet]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Ω
        · simp [hx, periodicStep_apply]
        · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts h)]
      rw [h1, h2]
      exact integral_periodicPrimitive_mul_deriv hlam0 hlam1 hs A B hg hcs)
  convert hw using 1 <;> funext ⟨t, x⟩ <;> simp [periodicStep_apply, s]

/-- Limit 1 (Section 4.3): `u_n ⇀* (λ A + (1 - λ) B) * t` weakly-$\star$ in `L^∞(Q)`. -/
theorem tendsto_adiabaticRescaledU_weakStar {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (A B : ℝ) {ψ : ℝ × ℝ → ℝ}
    (hψ : IntegrableOn ψ (Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1) (volume.prod volume)) :
    Tendsto (fun n : ℕ ↦
      ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1, ψ p * adiabaticRescaledU lam A B n p)
      atTop
      (𝓝 (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1, ψ p * ((lam * A + (1 - lam) * B) * p.1))) := by
  have h := tendsto_setIntegral_prod_mul_periodicStep hlam0 hlam1
    measurableSet_Ioo measurableSet_Ioo (a := fun t ↦ t * A) (b := fun t ↦ t * B)
    (c := fun _ ↦ (1 : ℝ)) (measurable_id.mul measurable_const) (measurable_id.mul measurable_const)
    measurable_const (fun _ _ ↦ zero_lt_one) (M := 2 * max |A| |B|)
    (fun t ht ↦ by
      rw [abs_mul, abs_of_pos (lt_trans zero_lt_one ht.1)]
      exact mul_le_mul (le_of_lt ht.2) (le_max_left _ _) (abs_nonneg _) (by norm_num))
    (fun t ht ↦ by
      rw [abs_mul, abs_of_pos (lt_trans zero_lt_one ht.1)]
      exact mul_le_mul (le_of_lt ht.2) (le_max_right _ _) (abs_nonneg _) (by norm_num))
    hψ
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) (g := fun p ↦
    ψ p * ((lam * A + (1 - lam) * B) * p.1)) fun p _ ↦ by ring] at h
  refine h.congr fun n ↦ setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) ?_
  rintro ⟨t, x⟩ _
  simp only [adiabaticRescaledU_apply, mul_one, periodicStep_apply]; split_ifs <;> ring

/-- Limit 2 (Section 4.3): `∂_x v_n ⇀* λ A + (1 - λ) B` weakly-$\star$ in `L^∞(Q)`. -/
theorem tendsto_adiabaticRescaledVx_weakStar {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (A B : ℝ) {ψ : ℝ × ℝ → ℝ}
    (hψ : IntegrableOn ψ (Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1) (volume.prod volume)) :
    Tendsto (fun n : ℕ ↦
      ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1, ψ p * adiabaticRescaledVx lam A B n p)
      atTop
      (𝓝 (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1, ψ p * (lam * A + (1 - lam) * B))) := by
  have h := tendsto_setIntegral_prod_mul_periodicStep hlam0 hlam1
    measurableSet_Ioo measurableSet_Ioo (a := fun _ ↦ A) (b := fun _ ↦ B) (c := fun _ ↦ (1 : ℝ))
    measurable_const measurable_const measurable_const (fun _ _ ↦ zero_lt_one) (M := max |A| |B|)
    (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ le_max_right _ _) hψ
  refine h.congr fun n ↦ setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) ?_
  rintro ⟨t, x⟩ _; simp [adiabaticRescaledVx_apply]

/-- Limit 3 (Section 4.3): `v_n → (λ A + (1 - λ) B) * x` strongly in `L²(Q)`. -/
theorem tendsto_adiabaticRescaledV_L2 {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (A B : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1,
        (adiabaticRescaledV lam A B n p - (lam * A + (1 - lam) * B) * p.2) ^ 2)
      atTop (𝓝 0) := by
  set Q := Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1
  have hvolQ : volume.real Q = 2 := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    norm_num
  have hbound : ∀ n : ℕ,
      ‖∫ p in Q, (adiabaticRescaledV lam A B n p - (lam * A + (1 - lam) * B) * p.2) ^ 2‖ ≤
        2 * ((A - B) ^ 2 / ((n : ℝ) + 1) ^ 2) := fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have : IsFiniteMeasure (volume.restrict Q) := ⟨by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top⟩
    calc ∫ p in Q, (adiabaticRescaledV lam A B n p - (lam * A + (1 - lam) * B) * p.2) ^ 2
        ≤ ∫ _ in Q, (A - B) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
            (integrable_const _) (.of_forall fun ⟨t, x⟩ ↦ ?_)
          have habs := abs_rescaled_periodicPrimitive_sub_le (le_of_lt hlam0) (le_of_lt hlam1)
            (by positivity : (0 : ℝ) < (n : ℝ) + 1) A B x
          have hsq : (adiabaticRescaledV lam A B n (t, x) - (lam * A + (1 - lam) * B) * x) ^ 2 ≤
              (|A - B| / ((n : ℝ) + 1)) ^ 2 := by
            rw [← sq_abs (adiabaticRescaledV lam A B n (t, x) - _)]
            exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [adiabaticRescaledV_apply] using habs) 2
          simpa [div_pow, sq_abs] using hsq
      _ = 2 * ((A - B) ^ 2 / ((n : ℝ) + 1) ^ 2) := by rw [setIntegral_const, smul_eq_mul, hvolQ]
  refine squeeze_zero_norm hbound ?_
  have h2 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul (2 * (A - B) ^ 2)
  rw [mul_zero, mul_zero] at h2; exact h2.congr fun n ↦ by field_simp

/-- Limit 4 (Section 4.3): `θ_n ⇀* λ θ_A(t) + (1 - λ) θ_B(t)` weakly-$\star$ in `L^∞(Q)`. -/
theorem tendsto_adiabaticRescaledTheta_weakStar {mu A B φA φB lam : ℝ} {τ : ℝ → ℝ}
    (hτ : Continuous τ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {ψ : ℝ × ℝ → ℝ}
    (hψ : IntegrableOn ψ (Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1) (volume.prod volume)) :
    Tendsto (fun n : ℕ ↦
      ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1,
        ψ p * adiabaticRescaledTheta mu τ lam A B φA φB n p)
      atTop
      (𝓝 (∫ p in Ioo (1 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1,
        ψ p * (lam * thetaBar mu τ A φA p.1 + (1 - lam) * thetaBar mu τ B φB p.1))) := by
  set θAc : ℝ → ℝ := fun t ↦ thetaBar mu τ A φA (max t (1 / 2 : ℝ))
  set θBc : ℝ → ℝ := fun t ↦ thetaBar mu τ B φB (max t (1 / 2 : ℝ))
  have hθAc_cont : Continuous θAc := continuous_thetaBar_clamp hτ A φA
  have hθBc_cont : Continuous θBc := continuous_thetaBar_clamp hτ B φB
  obtain ⟨MA, hMA⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hθAc_cont.continuousOn
  obtain ⟨MB, hMB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hθBc_cont.continuousOn
  have h := tendsto_setIntegral_prod_mul_periodicStep hlam0 hlam1
    measurableSet_Ioo measurableSet_Ioo (a := θAc) (b := θBc) (c := fun _ ↦ (1 : ℝ))
    hθAc_cont.measurable hθBc_cont.measurable measurable_const (fun _ _ ↦ zero_lt_one)
    (M := max MA MB)
    (fun t ht ↦ le_trans (by simpa [Real.norm_eq_abs] using hMA t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      (le_max_left _ _))
    (fun t ht ↦ le_trans (by simpa [Real.norm_eq_abs] using hMB t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      (le_max_right _ _))
    hψ
  have hmax : ∀ {t : ℝ}, t ∈ Ioo (1 : ℝ) 2 → max t (1 / 2 : ℝ) = t := fun ht ↦
    max_eq_left (by linarith [ht.1])
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) (g := fun p ↦
    ψ p * (lam * thetaBar mu τ A φA p.1 + (1 - lam) * thetaBar mu τ B φB p.1)) fun p hp ↦ by
      simp only [θAc, θBc, hmax hp.1]] at h
  refine h.congr fun n ↦ setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) ?_
  rintro ⟨t, x⟩ hp; simp only [adiabaticRescaledTheta_apply, θAc, θBc, hmax hp.1, mul_one]

end Papers.arxiv_2404_18457

end
