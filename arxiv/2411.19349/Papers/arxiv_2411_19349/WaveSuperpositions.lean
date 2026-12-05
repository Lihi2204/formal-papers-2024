module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, Nikolay A. Kudryashov,
   "Exact solutions and reductions of nonlinear Schr\"odinger equations with delay",
   arXiv:2411.19349 (v1), https://arxiv.org/abs/2411.19349v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19349.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nonlinear Superposition of Traveling Waves for Delay NLS

This module formalizes the traveling-wave superposition reductions and periodic wave solutions
for the one-dimensional nonlinear Schrödinger equation with constant delay.

## Main declarations

- `Papers.arxiv_2411_19349.travelingWaveAmp`, `travelingWavePhase`: traveling-wave superposition
  ansatz `r(x, t) = R(x + λ t)` and `φ(x, t) = C₁ t + C₂ x + θ(x + λ t)`.
- `Papers.arxiv_2411_19349.waveSuperposSysRes1`, `waveSuperposSysRes2`: coupled ODE/DDE system
  governing `(R, θ)` under the traveling-wave superposition ansatz.
- `Papers.arxiv_2411_19349.waveSuperposDelayOdeRes`, `waveSuperposDelay_pos`, `waveSuperposFreq`:
  single second-order delay ODE residual for constant phase `θ(z) = C₃` and wave speed
  `λ = -2 k C₂`, positivity of `τ₁ = -2 k C₂ τ` for `C₂ < 0`, and discrete wavenumbers
  `σ_n = π (1 + 2 n) / (2 τ₁)`.
- `Papers.arxiv_2411_19349.isPolarSystemSolOn_of_waveSuperposSys`,
  `isDelayNlsSolOn_waveSuperpos_abs_sin`, `isDelayNlsSol_waveSuperpos_sin`: polar system
  reduction, non-nodal `|sin|` periodic wave solutions, and global smooth `sin` solutions for
  `F(|u|, |ū|) = f(|u|² + |ū|²)`.
- `Papers.arxiv_2411_19349.isDelayNlsSolOn_waveSuperpos_cubic_abs_sin`,
  `isDelayNlsSol_waveSuperpos_cubic_sin`: explicit cubic specialization
  `F(|u|, |ū|) = b (|u|² + |ū|²)`.

## Source correspondence

- `main.tex` (`arXiv:2411.19349v1`), Section 3.4, items `1°`–`3°`
  (`\label{eq05*}`–`\label{eq09b**}`, lines 505–570).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_19349

/-- Traveling-wave amplitude profile `r(x, t) = R(x + λ t)`. -/
noncomputable def travelingWaveAmp (R : ℝ → ℝ) (lam x t : ℝ) : ℝ := R (x + lam * t)
@[simp] theorem travelingWaveAmp_apply (R : ℝ → ℝ) (lam x t : ℝ) :
    travelingWaveAmp R lam x t = R (x + lam * t) := rfl

/-- Traveling-wave superposition phase `φ(x, t) = C₁ t + C₂ x + θ(x + λ t)`. -/
noncomputable def travelingWavePhase (θ : ℝ → ℝ) (C₁ C₂ lam x t : ℝ) : ℝ :=
  C₁ * t + C₂ * x + θ (x + lam * t)
@[simp] theorem travelingWavePhase_apply (θ : ℝ → ℝ) (C₁ C₂ lam x t : ℝ) :
    travelingWavePhase θ C₁ C₂ lam x t = C₁ * t + C₂ * x + θ (x + lam * t) := rfl

/-- First residual `-R (C₁ + λ θ') + k R'' - k R (C₂ + θ')² + F(R, R̄) R` of the traveling-wave
superposition ODE/DDE system, where `R̄ = R(z - λ τ)`. -/
noncomputable def waveSuperposSysRes1 (k τ C₁ C₂ lam : ℝ) (F : ℝ → ℝ → ℝ) (R θ : ℝ → ℝ)
    (z : ℝ) : ℝ :=
  -R z * (C₁ + lam * deriv θ z) + k * deriv (deriv R) z -
    k * R z * (C₂ + deriv θ z) ^ 2 + F (R z) (R (z - lam * τ)) * R z
@[simp] theorem waveSuperposSysRes1_apply (k τ C₁ C₂ lam : ℝ) (F : ℝ → ℝ → ℝ) (R θ : ℝ → ℝ)
    (z : ℝ) : waveSuperposSysRes1 k τ C₁ C₂ lam F R θ z =
      -R z * (C₁ + lam * deriv θ z) + k * deriv (deriv R) z -
        k * R z * (C₂ + deriv θ z) ^ 2 + F (R z) (R (z - lam * τ)) * R z := rfl

/-- Second residual `λ R' + 2 k R' (C₂ + θ') + k R θ''` of the traveling-wave superposition
ODE/DDE system. -/
noncomputable def waveSuperposSysRes2 (k C₂ lam : ℝ) (R θ : ℝ → ℝ) (z : ℝ) : ℝ :=
  lam * deriv R z + 2 * k * deriv R z * (C₂ + deriv θ z) + k * R z * deriv (deriv θ) z
@[simp] theorem waveSuperposSysRes2_apply (k C₂ lam : ℝ) (R θ : ℝ → ℝ) (z : ℝ) :
    waveSuperposSysRes2 k C₂ lam R θ z =
      lam * deriv R z + 2 * k * deriv R z * (C₂ + deriv θ z) + k * R z * deriv (deriv θ) z := rfl

/-- Single second-order delay ODE residual `k R'' - (C₁ + C₂² k) R + F(R, R(z - τ₁)) R`
obtained for constant phase `θ(z) = C₃` and wave speed `λ = -2 k C₂`. -/
noncomputable def waveSuperposDelayOdeRes (k τ₁ C₁ C₂ : ℝ) (F : ℝ → ℝ → ℝ) (R : ℝ → ℝ)
    (z : ℝ) : ℝ :=
  k * deriv (deriv R) z - (C₁ + C₂ ^ 2 * k) * R z + F (R z) (R (z - τ₁)) * R z
@[simp] theorem waveSuperposDelayOdeRes_apply (k τ₁ C₁ C₂ : ℝ) (F : ℝ → ℝ → ℝ) (R : ℝ → ℝ)
    (z : ℝ) : waveSuperposDelayOdeRes k τ₁ C₁ C₂ F R z =
      k * deriv (deriv R) z - (C₁ + C₂ ^ 2 * k) * R z + F (R z) (R (z - τ₁)) * R z := rfl

/-- Discrete wavenumber sequence `σ_n = π / (2 τ₁) * (1 + 2 n)` for periodic traveling-wave
superpositions. -/
noncomputable def waveSuperposFreq (τ₁ : ℝ) (n : ℕ) : ℝ :=
  Real.pi / (2 * τ₁) * (1 + 2 * (n : ℝ))
@[simp] theorem waveSuperposFreq_apply (τ₁ : ℝ) (n : ℕ) :
    waveSuperposFreq τ₁ n = Real.pi / (2 * τ₁) * (1 + 2 * (n : ℝ)) := rfl

/-! ### Helper derivatives for traveling-wave profiles and polar ansatz -/

private lemma hasDerivAt_shift_left (f : ℝ → ℝ) {z df : ℝ} (hf : HasDerivAt f df z)
    (x lam t : ℝ) (hz : x + lam * t = z) : HasDerivAt (fun y ↦ f (y + lam * t)) df x := by
  subst hz; convert hf.comp x ((hasDerivAt_id x).add_const (lam * t)) using 1
  · ext y; simp
  · ring
private lemma hasDerivAt_shift_right (f : ℝ → ℝ) {z df : ℝ} (hf : HasDerivAt f df z)
    (x lam t : ℝ) (hz : x + lam * t = z) :
    HasDerivAt (fun s ↦ f (x + lam * s)) (lam * df) t := by
  subst hz
  have h1 : HasDerivAt (fun s : ℝ ↦ x + lam * s) lam t := by
    simpa using ((hasDerivAt_id t).const_mul lam).const_add x
  convert hf.comp t h1 using 1
  · rfl
  · ring
private lemma rdxx_shift_left (g : ℝ → ℝ) (lam x t : ℝ)
    (hg1 : ∀ᶠ w in nhds (x + lam * t), DifferentiableAt ℝ g w)
    (hg2 : DifferentiableAt ℝ (deriv g) (x + lam * t)) :
    DifferentiableAt ℝ (fun y ↦ deriv g (y + lam * t)) x ∧
      deriv (fun y ↦ deriv g (y + lam * t)) x = deriv (deriv g) (x + lam * t) := by
  have _ := hg1; have hd := hasDerivAt_shift_left (deriv g) hg2.hasDerivAt x lam t rfl
  exact ⟨hd.differentiableAt, hd.deriv⟩
private lemma rdt_travelingWaveAmp (R : ℝ → ℝ) (lam x t : ℝ)
    (hR : DifferentiableAt ℝ R (x + lam * t)) :
    rdt (travelingWaveAmp R lam) x t = lam * deriv R (x + lam * t) := by
  rw [rdt_apply]; exact (hasDerivAt_shift_right R hR.hasDerivAt x lam t rfl).deriv
private lemma rdx_travelingWaveAmp (R : ℝ → ℝ) (lam x t : ℝ)
    (hR : DifferentiableAt ℝ R (x + lam * t)) :
    rdx (travelingWaveAmp R lam) x t = deriv R (x + lam * t) := by
  rw [rdx_apply]; exact (hasDerivAt_shift_left R hR.hasDerivAt x lam t rfl).deriv
private lemma rdxx_travelingWaveAmp (R : ℝ → ℝ) (lam x t : ℝ)
    (hR1 : ∀ᶠ w in nhds (x + lam * t), DifferentiableAt ℝ R w)
    (hR2 : DifferentiableAt ℝ (deriv R) (x + lam * t)) :
    DifferentiableAt ℝ (fun y ↦ rdx (travelingWaveAmp R lam) y t) x ∧
      rdxx (travelingWaveAmp R lam) x t = deriv (deriv R) (x + lam * t) := by
  have hev : (fun y ↦ rdx (travelingWaveAmp R lam) y t) =ᶠ[nhds x]
      (fun y ↦ deriv R (y + lam * t)) := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.preimage_mem_nhds hR1]
      with y hy; exact rdx_travelingWaveAmp R lam y t hy
  obtain ⟨hd1, hd2⟩ := rdxx_shift_left R lam x t hR1 hR2
  exact ⟨hd1.congr_of_eventuallyEq hev, by rw [rdxx_apply, hev.deriv_eq, hd2]⟩
private lemma rdt_travelingWavePhase (θ : ℝ → ℝ) (C₁ C₂ lam x t : ℝ)
    (hθ : DifferentiableAt ℝ θ (x + lam * t)) :
    rdt (travelingWavePhase θ C₁ C₂ lam) x t = C₁ + lam * deriv θ (x + lam * t) := by
  rw [rdt_apply]
  have h1 : HasDerivAt (fun s : ℝ ↦ C₁ * s + C₂ * x) C₁ t := by
    simpa using ((hasDerivAt_id t).const_mul C₁).add_const (C₂ * x)
  exact (h1.add (hasDerivAt_shift_right θ hθ.hasDerivAt x lam t rfl)).deriv
private lemma rdx_travelingWavePhase (θ : ℝ → ℝ) (C₁ C₂ lam x t : ℝ)
    (hθ : DifferentiableAt ℝ θ (x + lam * t)) :
    rdx (travelingWavePhase θ C₁ C₂ lam) x t = C₂ + deriv θ (x + lam * t) := by
  rw [rdx_apply]
  have h1 : HasDerivAt (fun y : ℝ ↦ C₁ * t + C₂ * y) C₂ x := by
    simpa using ((hasDerivAt_id x).const_mul C₂).const_add (C₁ * t)
  exact (h1.add (hasDerivAt_shift_left θ hθ.hasDerivAt x lam t rfl)).deriv
private lemma rdxx_travelingWavePhase (θ : ℝ → ℝ) (C₁ C₂ lam x t : ℝ)
    (hθ1 : ∀ᶠ w in nhds (x + lam * t), DifferentiableAt ℝ θ w)
    (hθ2 : DifferentiableAt ℝ (deriv θ) (x + lam * t)) :
    DifferentiableAt ℝ (fun y ↦ rdx (travelingWavePhase θ C₁ C₂ lam) y t) x ∧
      rdxx (travelingWavePhase θ C₁ C₂ lam) x t = deriv (deriv θ) (x + lam * t) := by
  have hev : (fun y ↦ rdx (travelingWavePhase θ C₁ C₂ lam) y t) =ᶠ[nhds x]
      (fun y ↦ C₂ + deriv θ (y + lam * t)) := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.preimage_mem_nhds hθ1]
      with y hy; exact rdx_travelingWavePhase θ C₁ C₂ lam y t hy
  obtain ⟨hd1, hd2⟩ := rdxx_shift_left θ lam x t hθ1 hθ2
  refine ⟨(hd1.const_add C₂).congr_of_eventuallyEq hev, ?_⟩
  rw [rdxx_apply, hev.deriv_eq, deriv_const_add, hd2]
private lemma polarAnsatz_deriv_line (f g : ℝ → ℝ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y : ℝ ↦ (f y : ℂ) * Complex.exp ((g y : ℂ) * Complex.I)) x ∧
      deriv (fun y : ℝ ↦ (f y : ℂ) * Complex.exp ((g y : ℂ) * Complex.I)) x =
        ((((deriv f x : ℝ) : ℂ) + Complex.I * (f x : ℂ) * ((deriv g x : ℝ) : ℂ)) *
          Complex.exp ((g x : ℂ) * Complex.I)) := by
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp ((g y : ℂ) * Complex.I))
      (Complex.exp ((g x : ℂ) * Complex.I) * (((deriv g x : ℝ) : ℂ) * Complex.I)) x :=
    (Complex.hasDerivAt_exp _).comp x (hg.hasDerivAt.ofReal_comp.mul_const Complex.I)
  have h : HasDerivAt (fun y : ℝ ↦ (f y : ℂ) * Complex.exp ((g y : ℂ) * Complex.I))
      ((((deriv f x : ℝ) : ℂ) + Complex.I * (f x : ℂ) * ((deriv g x : ℝ) : ℂ)) *
        Complex.exp ((g x : ℂ) * Complex.I)) x := by
    convert hf.hasDerivAt.ofReal_comp.mul hexp using 1; ring
  exact ⟨h.differentiableAt, h.deriv⟩
private lemma polarAnsatz_dxx_eq (r φ : ℝ → ℝ → ℝ) (x t : ℝ)
    (hr_nhds : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ r z t) y)
    (hφ_nhds : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ φ z t) y)
    (hr2 : DifferentiableAt ℝ (fun y ↦ rdx r y t) x)
    (hφ2 : DifferentiableAt ℝ (fun y ↦ rdx φ y t) x) :
    DifferentiableAt ℝ (fun y ↦ dx (polarAnsatz r φ) y t) x ∧
      dxx (polarAnsatz r φ) x t =
        (((rdxx r x t : ℂ) - (r x t : ℂ) * (rdx φ x t : ℂ) ^ 2 +
          Complex.I * (2 * (rdx r x t : ℂ) * (rdx φ x t : ℂ) +
            (r x t : ℂ) * (rdxx φ x t : ℂ))) *
          Complex.exp ((φ x t : ℂ) * Complex.I)) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (rdx r y t : ℂ)) (rdxx r x t : ℂ) x := by
    rw [rdxx_apply]; exact hr2.hasDerivAt.ofReal_comp
  have h2 : HasDerivAt (fun y : ℝ ↦ (r y t : ℂ)) (rdx r x t : ℂ) x := by
    rw [rdx_apply]; exact hr_nhds.self_of_nhds.hasDerivAt.ofReal_comp
  have h3 : HasDerivAt (fun y : ℝ ↦ (rdx φ y t : ℂ)) (rdxx φ x t : ℂ) x := by
    rw [rdxx_apply]; exact hφ2.hasDerivAt.ofReal_comp
  have hφc : HasDerivAt (fun y : ℝ ↦ (φ y t : ℂ) * Complex.I)
      ((rdx φ x t : ℂ) * Complex.I) x := by
    rw [rdx_apply]; exact hφ_nhds.self_of_nhds.hasDerivAt.ofReal_comp.mul_const Complex.I
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp ((φ y t : ℂ) * Complex.I))
      (Complex.exp ((φ x t : ℂ) * Complex.I) * ((rdx φ x t : ℂ) * Complex.I)) x :=
    (Complex.hasDerivAt_exp _).comp x hφc
  have hprod := (h1.add ((h2.mul h3).const_mul Complex.I)).mul hexp
  have hev : (fun y ↦ dx (polarAnsatz r φ) y t) =ᶠ[nhds x]
      (((fun y ↦ (rdx r y t : ℂ)) +
        fun y ↦ Complex.I * ((fun y ↦ (r y t : ℂ)) * fun y ↦ (rdx φ y t : ℂ)) y) *
        fun y ↦ Complex.exp ((φ y t : ℂ) * Complex.I)) := by
    filter_upwards [hr_nhds, hφ_nhds] with y hry hφy
    rw [dx_apply]
    simpa only [polarAnsatz_apply, rdx_apply, Pi.add_apply, Pi.mul_apply, mul_assoc] using
      (polarAnsatz_deriv_line (fun z ↦ r z t) (fun z ↦ φ z t) y hry hφy).2
  refine ⟨hprod.differentiableAt.congr_of_eventuallyEq hev, ?_⟩
  rw [dxx_apply, hev.deriv_eq]; refine hprod.deriv.trans ?_
  dsimp only [Pi.add_apply, Pi.mul_apply]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination (r x t : ℂ) * (rdx φ x t : ℂ) ^ 2 * Complex.exp ((φ x t : ℂ) * Complex.I) * hI2
private lemma isDelayNlsSolOn_polar_sq_sum (k τ : ℝ) (f : ℝ → ℝ) (D : Set (ℝ × ℝ))
    (hD : IsOpen D) (r φ : ℝ → ℝ → ℝ)
    (hpolar : IsPolarSystemSolOn k τ (fun z₁ z₂ ↦ f (z₁ ^ 2 + z₂ ^ 2)) D r φ) :
    IsDelayNlsSolOn k τ (fun z₁ z₂ ↦ f (z₁ ^ 2 + z₂ ^ 2)) D (polarAnsatz r φ) := by
  rw [isPolarSystemSolOn_def] at hpolar; rw [isDelayNlsSolOn_def]
  intro x t hxt
  obtain ⟨hrt, hφt, _, hr2, _, hφ2, hres1, hres2⟩ := hpolar x t hxt
  have hopen : ∀ᶠ y in nhds x, (y, t) ∈ D :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hD.mem_nhds hxt)
  have hr_nhds : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ r z t) y := by
    filter_upwards [hopen] with y hy; exact (hpolar y t hy).2.2.1
  have hφ_nhds : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ φ z t) y := by
    filter_upwards [hopen] with y hy; exact (hpolar y t hy).2.2.2.2.1
  have hF : f (‖polarAnsatz r φ x t‖ ^ 2 + ‖polarAnsatz r φ x (t - τ)‖ ^ 2) =
      f ((r x t) ^ 2 + (r x (t - τ)) ^ 2) := by
    simp only [polarAnsatz_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
  obtain ⟨hdt_diff, hdt_val⟩ := polarAnsatz_deriv_line (fun s ↦ r x s) (fun s ↦ φ x s) t hrt hφt
  obtain ⟨hdx_diff, _⟩ := polarAnsatz_deriv_line (fun z ↦ r z t) (fun z ↦ φ z t) x
    hr_nhds.self_of_nhds hφ_nhds.self_of_nhds
  obtain ⟨hdxx_diff, hdxx_val⟩ := polarAnsatz_dxx_eq r φ x t hr_nhds hφ_nhds hr2 hφ2
  simp only [← polarAnsatz_apply] at hdt_diff hdx_diff hdt_val
  refine ⟨hdt_diff, hdx_diff, hdxx_diff, ?_⟩
  rw [delayNlsResidual_apply, hF, dt_apply, hdt_val, ← rdt_apply, ← rdt_apply, hdxx_val,
    polarAnsatz_apply]
  have hres : (((polarRealSystemRes1 k τ (fun z₁ z₂ ↦ f (z₁ ^ 2 + z₂ ^ 2)) r φ x t : ℂ) +
      Complex.I * (polarRealSystemRes2 k r φ x t : ℂ)) *
      Complex.exp ((φ x t : ℂ) * Complex.I)) = 0 := by rw [hres1, hres2]; simp
  rw [← hres, polarRealSystemRes1_apply, polarRealSystemRes2_apply]
  push_cast
  have hI2 : (Complex.I : ℂ) ^ 2 + 1 = 0 := by linear_combination Complex.I_sq
  linear_combination ((r x t : ℂ) * (rdt φ x t : ℂ)) * Complex.exp ((φ x t : ℂ) * Complex.I) * hI2

/-! ### Section 3.4, `1°`: Traveling-wave superposition reductions
(`\label{eq05*}`–`\label{eq09**}`) -/

/-- First polar PDE residual evaluated on the traveling-wave superposition ansatz
`r(x, t) = R(x + λ t)`, `φ(x, t) = C₁ t + C₂ x + θ(x + λ t)` reduces to the first residual of
the mixed ODE/DDE system. -/
theorem polarRealSystemRes1_travelingWave (k τ C₁ C₂ lam : ℝ) (F : ℝ → ℝ → ℝ) (R θ : ℝ → ℝ)
    (x t : ℝ) (hR1 : ∀ᶠ w in nhds (x + lam * t), DifferentiableAt ℝ R w)
    (hR2 : DifferentiableAt ℝ (deriv R) (x + lam * t))
    (hθ1 : DifferentiableAt ℝ θ (x + lam * t)) :
    polarRealSystemRes1 k τ F (travelingWaveAmp R lam) (travelingWavePhase θ C₁ C₂ lam) x t =
      waveSuperposSysRes1 k τ C₁ C₂ lam F R θ (x + lam * t) := by
  rw [polarRealSystemRes1_apply, waveSuperposSysRes1_apply,
    rdt_travelingWavePhase θ C₁ C₂ lam x t hθ1, rdx_travelingWavePhase θ C₁ C₂ lam x t hθ1,
    (rdxx_travelingWaveAmp R lam x t hR1 hR2).2, travelingWaveAmp_apply, travelingWaveAmp_apply,
    show x + lam * (t - τ) = x + lam * t - lam * τ by ring]
/-- Second polar PDE residual evaluated on the traveling-wave superposition ansatz
`r(x, t) = R(x + λ t)`, `φ(x, t) = C₁ t + C₂ x + θ(x + λ t)` reduces to the second residual of
the mixed ODE/DDE system. -/
theorem polarRealSystemRes2_travelingWave (k C₁ C₂ lam : ℝ) (R θ : ℝ → ℝ) (x t : ℝ)
    (hR1 : DifferentiableAt ℝ R (x + lam * t))
    (hθ1 : ∀ᶠ w in nhds (x + lam * t), DifferentiableAt ℝ θ w)
    (hθ2 : DifferentiableAt ℝ (deriv θ) (x + lam * t)) :
    polarRealSystemRes2 k (travelingWaveAmp R lam) (travelingWavePhase θ C₁ C₂ lam) x t =
      waveSuperposSysRes2 k C₂ lam R θ (x + lam * t) := by
  rw [polarRealSystemRes2_apply, waveSuperposSysRes2_apply,
    rdt_travelingWaveAmp R lam x t hR1, rdx_travelingWaveAmp R lam x t hR1,
    rdx_travelingWavePhase θ C₁ C₂ lam x t hθ1.self_of_nhds,
    (rdxx_travelingWavePhase θ C₁ C₂ lam x t hθ1 hθ2).2, travelingWaveAmp_apply]
/-- Any twice-differentiable solution `(R, θ)` of the mixed ODE/DDE system yields a classical
solution `(r, φ)` of the coupled real polar PDE system on `D`. -/
theorem isPolarSystemSolOn_of_waveSuperposSys (k τ C₁ C₂ lam : ℝ) (F : ℝ → ℝ → ℝ)
    (D : Set (ℝ × ℝ)) (R θ : ℝ → ℝ)
    (hreg : ∀ x t : ℝ, (x, t) ∈ D →
      (∀ᶠ w in nhds (x + lam * t), DifferentiableAt ℝ R w) ∧
      DifferentiableAt ℝ (deriv R) (x + lam * t) ∧
      (∀ᶠ w in nhds (x + lam * t), DifferentiableAt ℝ θ w) ∧
      DifferentiableAt ℝ (deriv θ) (x + lam * t))
    (hsol : ∀ x t : ℝ, (x, t) ∈ D →
      waveSuperposSysRes1 k τ C₁ C₂ lam F R θ (x + lam * t) = 0 ∧
      waveSuperposSysRes2 k C₂ lam R θ (x + lam * t) = 0) :
    IsPolarSystemSolOn k τ F D (travelingWaveAmp R lam) (travelingWavePhase θ C₁ C₂ lam) := by
  rw [isPolarSystemSolOn_def]; intro x t hxt
  obtain ⟨hR1, hR2, hθ1, hθ2⟩ := hreg x t hxt; obtain ⟨hs1, hs2⟩ := hsol x t hxt
  have hφt : HasDerivAt (fun s : ℝ ↦ C₁ * s + C₂ * x) C₁ t := by
    simpa using ((hasDerivAt_id t).const_mul C₁).add_const (C₂ * x)
  have hφx : HasDerivAt (fun y : ℝ ↦ C₁ * t + C₂ * y) C₂ x := by
    simpa using ((hasDerivAt_id x).const_mul C₂).const_add (C₁ * t)
  refine ⟨(hasDerivAt_shift_right R hR1.self_of_nhds.hasDerivAt x lam t rfl).differentiableAt,
    (hφt.add (hasDerivAt_shift_right θ hθ1.self_of_nhds.hasDerivAt x lam t rfl)).differentiableAt,
    (hasDerivAt_shift_left R hR1.self_of_nhds.hasDerivAt x lam t rfl).differentiableAt,
    (rdxx_travelingWaveAmp R lam x t hR1 hR2).1,
    (hφx.add (hasDerivAt_shift_left θ hθ1.self_of_nhds.hasDerivAt x lam t rfl)).differentiableAt,
    (rdxx_travelingWavePhase θ C₁ C₂ lam x t hθ1 hθ2).1, ?_, ?_⟩
  · rw [polarRealSystemRes1_travelingWave k τ C₁ C₂ lam F R θ x t hR1 hR2 hθ1.self_of_nhds, hs1]
  · rw [polarRealSystemRes2_travelingWave k C₁ C₂ lam R θ x t hR1.self_of_nhds hθ1 hθ2, hs2]
/-- Order-reduction substitution `ξ = deriv θ` in the mixed traveling-wave superposition
system. -/
theorem waveSuperposSys_order_reduction (k τ C₁ C₂ lam : ℝ) (F : ℝ → ℝ → ℝ) (R θ : ℝ → ℝ)
    (z : ℝ) : let ξ := deriv θ
    waveSuperposSysRes1 k τ C₁ C₂ lam F R θ z =
        -R z * (C₁ + lam * ξ z) + k * deriv (deriv R) z -
          k * R z * (C₂ + ξ z) ^ 2 + F (R z) (R (z - lam * τ)) * R z ∧
      waveSuperposSysRes2 k C₂ lam R θ z =
        lam * deriv R z + 2 * k * deriv R z * (C₂ + ξ z) + k * R z * deriv ξ z :=
  ⟨rfl, rfl⟩
/-- Special case `θ(z) = C₃`, `λ = -2 k C₂`, `τ₁ = -2 k C₂ τ` reducing the coupled system to
the single second-order delay ODE. -/
theorem waveSuperposSys_special_const_phase (k τ C₁ C₂ C₃ : ℝ) (F : ℝ → ℝ → ℝ) (R : ℝ → ℝ)
    (z : ℝ) :
    waveSuperposSysRes1 k τ C₁ C₂ (-2 * k * C₂) F R (fun _ ↦ C₃) z =
        waveSuperposDelayOdeRes k (-2 * k * C₂ * τ) C₁ C₂ F R z ∧
      waveSuperposSysRes2 k C₂ (-2 * k * C₂) R (fun _ ↦ C₃) z = 0 := by
  have hd1 : deriv (fun _ : ℝ ↦ C₃) z = 0 := deriv_const z C₃
  have hfun : deriv (fun _ : ℝ ↦ C₃) = fun _ : ℝ ↦ (0 : ℝ) := funext fun w ↦ deriv_const w C₃
  refine ⟨?_, ?_⟩
  · rw [waveSuperposSysRes1_apply, waveSuperposDelayOdeRes_apply, hd1,
      show z - -2 * k * C₂ * τ = z - (-2 * k * C₂ * τ) by ring]; ring
  · rw [waveSuperposSysRes2_apply, hd1, hfun, deriv_const]; ring
/-- Positivity of the effective delay `τ₁ = -2 k C₂ τ` when `0 < k`, `C₂ < 0`, and `0 < τ`. -/
theorem waveSuperposDelay_pos {k C₂ τ : ℝ} (hk : 0 < k) (hC₂ : C₂ < 0) (hτ : 0 < τ) :
    0 < -2 * k * C₂ * τ :=
  mul_pos (by nlinarith) hτ

/-! ### Section 3.4, `2°`: Periodic wave solutions for `F(|u|, |ū|) = f(|u|² + |ū|²)` -/

/-- Multiplying the discrete wavenumber `σ_n = π (1 + 2 n) / (2 τ₁)` by `τ₁ ≠ 0` gives
`π / 2 + n π`. -/
theorem waveSuperposFreq_mul_delay {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) (n : ℕ) :
    waveSuperposFreq τ₁ n * τ₁ = Real.pi / 2 + (n : ℝ) * Real.pi := by
  rw [waveSuperposFreq_apply]; field_simp [hτ₁]
private lemma cos_sub_nat_mul_pi_sq (m : ℕ) (θ : ℝ) :
    Real.cos (θ - (m : ℝ) * Real.pi) ^ 2 = Real.cos θ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show θ - ((m + 1 : ℕ) : ℝ) * Real.pi = (θ - (m : ℝ) * Real.pi) - Real.pi by
      push_cast; ring, Real.cos_sub_pi, neg_sq, ih]
/-- Fundamental trigonometric phase-shift identity for `σ_n = π (1 + 2 n) / (2 τ₁)`:
`sin²(σ_n z + C₄) + sin²(σ_n (z - τ₁) + C₄) = 1`. -/
theorem sin_sq_add_sin_sq_waveSuperposFreq {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) (n : ℕ) (z C₄ : ℝ) :
    Real.sin (waveSuperposFreq τ₁ n * z + C₄) ^ 2 +
      Real.sin (waveSuperposFreq τ₁ n * (z - τ₁) + C₄) ^ 2 = 1 := by
  have hshift : waveSuperposFreq τ₁ n * (z - τ₁) + C₄ =
      (waveSuperposFreq τ₁ n * z + C₄ - (n : ℝ) * Real.pi) - Real.pi / 2 := by
    have hm := waveSuperposFreq_mul_delay hτ₁ n
    linarith [show waveSuperposFreq τ₁ n * (z - τ₁) =
      waveSuperposFreq τ₁ n * z - waveSuperposFreq τ₁ n * τ₁ by ring]
  rw [hshift, Real.sin_sub_pi_div_two, neg_sq, cos_sub_nat_mul_pi_sq]
  exact Real.sin_sq_add_cos_sq (waveSuperposFreq τ₁ n * z + C₄)

private lemma smooth_sin_deriv_data (β σ C₄ z : ℝ) :
    (∀ᶠ w in nhds z, DifferentiableAt ℝ (fun u ↦ β * Real.sin (σ * u + C₄)) w) ∧
      DifferentiableAt ℝ (deriv (fun u ↦ β * Real.sin (σ * u + C₄))) z ∧
      deriv (deriv (fun u ↦ β * Real.sin (σ * u + C₄))) z =
        -σ ^ 2 * (β * Real.sin (σ * z + C₄)) := by
  have hlin (w : ℝ) : HasDerivAt (fun u : ℝ ↦ σ * u + C₄) σ w := by
    simpa using ((hasDerivAt_id w).const_mul σ).add_const C₄
  have hsin (w : ℝ) : HasDerivAt (fun u ↦ β * Real.sin (σ * u + C₄))
      (β * σ * Real.cos (σ * w + C₄)) w := by
    convert ((Real.hasDerivAt_sin (σ * w + C₄)).comp w (hlin w)).const_mul β using 1
    · rfl
    · ring
  have hcos : HasDerivAt (fun u ↦ β * σ * Real.cos (σ * u + C₄))
      (-σ ^ 2 * (β * Real.sin (σ * z + C₄))) z := by
    convert ((Real.hasDerivAt_cos (σ * z + C₄)).comp z (hlin z)).const_mul (β * σ) using 1
    · rfl
    · ring
  have hfun : deriv (fun u ↦ β * Real.sin (σ * u + C₄)) =
      fun u ↦ β * σ * Real.cos (σ * u + C₄) := funext fun w ↦ (hsin w).deriv
  exact ⟨Filter.Eventually.of_forall fun w ↦ (hsin w).differentiableAt,
    hfun ▸ hcos.differentiableAt, hfun ▸ hcos.deriv⟩

private lemma abs_sin_deriv_data (β σ C₄ z : ℝ) (hsin : Real.sin (σ * z + C₄) ≠ 0) :
    (∀ᶠ w in nhds z, DifferentiableAt ℝ (fun u ↦ β * |Real.sin (σ * u + C₄)|) w) ∧
      DifferentiableAt ℝ (deriv (fun u ↦ β * |Real.sin (σ * u + C₄)|)) z ∧
      deriv (deriv (fun u ↦ β * |Real.sin (σ * u + C₄)|)) z =
        -σ ^ 2 * (β * |Real.sin (σ * z + C₄)|) := by
  have hcont : Continuous (fun u : ℝ ↦ Real.sin (σ * u + C₄)) :=
    Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)
  have hcongr (γ : ℝ) (hev : (fun u ↦ β * |Real.sin (σ * u + C₄)|) =ᶠ[nhds z]
      (fun u ↦ γ * Real.sin (σ * u + C₄))) :
      (∀ᶠ w in nhds z, DifferentiableAt ℝ (fun u ↦ β * |Real.sin (σ * u + C₄)|) w) ∧
        DifferentiableAt ℝ (deriv (fun u ↦ β * |Real.sin (σ * u + C₄)|)) z ∧
        deriv (deriv (fun u ↦ β * |Real.sin (σ * u + C₄)|)) z =
          -σ ^ 2 * (γ * Real.sin (σ * z + C₄)) := by
    obtain ⟨hd1, hd2, hdval⟩ := smooth_sin_deriv_data γ σ C₄ z
    refine ⟨?_, hd2.congr_of_eventuallyEq hev.deriv, by rw [hev.deriv.deriv_eq, hdval]⟩
    filter_upwards [hd1, hev.eventuallyEq_nhds] with w hdw hw; exact hdw.congr_of_eventuallyEq hw
  rcases lt_or_gt_of_ne hsin with hneg | hpos
  · obtain ⟨a, b, c⟩ := hcongr (-β) (by
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hneg] with u hu
      rw [abs_of_neg hu]; ring)
    exact ⟨a, b, by rw [c, abs_of_neg hneg]; ring⟩
  · obtain ⟨a, b, c⟩ := hcongr β (by
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hpos] with u hu
      rw [abs_of_pos hu])
    exact ⟨a, b, by rw [c, abs_of_pos hpos]⟩

/-- Non-nodal periodic solution `r(z) = β |sin(σ_n z + C₄)|` of the reduced second-order delay
ODE for potentials `F(|u|, |ū|) = f(|u|² + |ū|²)`. -/
theorem waveSuperposDelayOdeRes_abs_sin_eq_zero (k τ₁ C₁ C₂ β C₄ : ℝ) (f : ℝ → ℝ) (n : ℕ)
    (hτ₁ : τ₁ ≠ 0) (hf : f (β ^ 2) = k * (waveSuperposFreq τ₁ n) ^ 2 + C₁ + C₂ ^ 2 * k)
    (z : ℝ) (hsin : Real.sin (waveSuperposFreq τ₁ n * z + C₄) ≠ 0) :
    waveSuperposDelayOdeRes k τ₁ C₁ C₂ (fun z₁ z₂ ↦ f (z₁ ^ 2 + z₂ ^ 2))
      (fun w ↦ β * |Real.sin (waveSuperposFreq τ₁ n * w + C₄)|) z = 0 := by
  rw [waveSuperposDelayOdeRes_apply,
    (abs_sin_deriv_data β (waveSuperposFreq τ₁ n) C₄ z hsin).2.2]
  have hsq : (β * |Real.sin (waveSuperposFreq τ₁ n * z + C₄)|) ^ 2 +
      (β * |Real.sin (waveSuperposFreq τ₁ n * (z - τ₁) + C₄)|) ^ 2 = β ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, sq_abs, ← mul_add,
      sin_sq_add_sin_sq_waveSuperposFreq hτ₁ n z C₄, mul_one]
  rw [hsq, hf]; ring

/-- Global smooth periodic solution `r(z) = β sin(σ_n z + C₄)` of the reduced second-order delay
ODE for potentials `F(|u|, |ū|) = f(|u|² + |ū|²)`, valid across nodal points. -/
theorem waveSuperposDelayOdeRes_sin_eq_zero (k τ₁ C₁ C₂ β C₄ : ℝ) (f : ℝ → ℝ) (n : ℕ)
    (hτ₁ : τ₁ ≠ 0) (hf : f (β ^ 2) = k * (waveSuperposFreq τ₁ n) ^ 2 + C₁ + C₂ ^ 2 * k)
    (z : ℝ) :
    waveSuperposDelayOdeRes k τ₁ C₁ C₂ (fun z₁ z₂ ↦ f (z₁ ^ 2 + z₂ ^ 2))
      (fun w ↦ β * Real.sin (waveSuperposFreq τ₁ n * w + C₄)) z = 0 := by
  rw [waveSuperposDelayOdeRes_apply,
    (smooth_sin_deriv_data β (waveSuperposFreq τ₁ n) C₄ z).2.2]
  have hsq : (β * Real.sin (waveSuperposFreq τ₁ n * z + C₄)) ^ 2 +
      (β * Real.sin (waveSuperposFreq τ₁ n * (z - τ₁) + C₄)) ^ 2 = β ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, sin_sq_add_sin_sq_waveSuperposFreq hτ₁ n z C₄, mul_one]
  rw [hsq, hf]; ring

private lemma isDelayNlsSolOn_waveSuperpos_const_phase_sq_sum (k τ τ₁ C₁ C₂ C₃ : ℝ) (f : ℝ → ℝ)
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (R : ℝ → ℝ) (hτ₁_eq : τ₁ = -2 * k * C₂ * τ)
    (hreg : ∀ x t : ℝ, (x, t) ∈ D →
      (∀ᶠ w in nhds (x + (-2 * k * C₂) * t), DifferentiableAt ℝ R w) ∧
      DifferentiableAt ℝ (deriv R) (x + (-2 * k * C₂) * t))
    (hode : ∀ x t : ℝ, (x, t) ∈ D → waveSuperposDelayOdeRes k τ₁ C₁ C₂
      (fun z₁ z₂ ↦ f (z₁ ^ 2 + z₂ ^ 2)) R (x + (-2 * k * C₂) * t) = 0) :
    IsDelayNlsSolOn k τ (fun z₁ z₂ ↦ f (z₁ ^ 2 + z₂ ^ 2)) D
      (polarAnsatz (fun x t ↦ R (x + (-2 * k * C₂) * t)) (fun x t ↦ C₁ * t + C₂ * x + C₃)) := by
  have hd_const : deriv (fun _ : ℝ ↦ C₃) = fun _ : ℝ ↦ (0 : ℝ) := funext fun w ↦ deriv_const w C₃
  refine isDelayNlsSolOn_polar_sq_sum k τ f D hD (travelingWaveAmp R (-2 * k * C₂))
    (travelingWavePhase (fun _ ↦ C₃) C₁ C₂ (-2 * k * C₂))
    (isPolarSystemSolOn_of_waveSuperposSys k τ C₁ C₂ (-2 * k * C₂)
      (fun z₁ z₂ ↦ f (z₁ ^ 2 + z₂ ^ 2)) D R (fun _ ↦ C₃) ?_ ?_)
  · intro x t hxt; obtain ⟨hR1, hR2⟩ := hreg x t hxt
    exact ⟨hR1, hR2, Filter.Eventually.of_forall fun _ ↦ differentiableAt_const C₃,
      hd_const ▸ differentiableAt_const (0 : ℝ)⟩
  · intro x t hxt
    obtain ⟨hs1, hs2⟩ := waveSuperposSys_special_const_phase k τ C₁ C₂ C₃
      (fun z₁ z₂ ↦ f (z₁ ^ 2 + z₂ ^ 2)) R (x + (-2 * k * C₂) * t)
    rw [← hτ₁_eq] at hs1; exact ⟨hs1.trans (hode x t hxt), hs2⟩

/-- Literal non-nodal periodic wave solution `u(x, t) = β |sin(σ_n (x - 2 k C₂ t) + C₄)|
exp(i (C₁ t + C₂ x + C₃))` of the constant-delay nonlinear Schrödinger equation with potential
`F(|u|, |ū|) = f(|u|² + |ū|²)` on the open non-nodal locus where `sin(...) ≠ 0`. -/
theorem isDelayNlsSolOn_waveSuperpos_abs_sin (k τ τ₁ C₁ C₂ C₃ β C₄ : ℝ) (f : ℝ → ℝ) (n : ℕ)
    (hβ : 0 ≤ β) (hτ₁_eq : τ₁ = -2 * k * C₂ * τ) (hτ₁ : τ₁ ≠ 0)
    (hf : f (β ^ 2) = k * (waveSuperposFreq τ₁ n) ^ 2 + C₁ + C₂ ^ 2 * k) :
    IsDelayNlsSolOn k τ (fun z₁ z₂ ↦ f (z₁ ^ 2 + z₂ ^ 2))
      { p : ℝ × ℝ | Real.sin (waveSuperposFreq τ₁ n * (p.1 + (-2 * k * C₂) * p.2) + C₄) ≠ 0 }
      (polarAnsatz (fun x t ↦ β * |Real.sin (waveSuperposFreq τ₁ n * (x + (-2 * k * C₂) * t) + C₄)|)
        (fun x t ↦ C₁ * t + C₂ * x + C₃)) := by
  have _ := hβ
  have hopen : IsOpen { p : ℝ × ℝ |
      Real.sin (waveSuperposFreq τ₁ n * (p.1 + (-2 * k * C₂) * p.2) + C₄) ≠ 0 } :=
    isOpen_ne.preimage (Real.continuous_sin.comp ((continuous_const.mul
      (continuous_fst.add (continuous_const.mul continuous_snd))).add continuous_const))
  exact isDelayNlsSolOn_waveSuperpos_const_phase_sq_sum k τ τ₁ C₁ C₂ C₃ f _ hopen
    (fun w ↦ β * |Real.sin (waveSuperposFreq τ₁ n * w + C₄)|) hτ₁_eq
    (fun x t hsin ↦ ⟨(abs_sin_deriv_data β (waveSuperposFreq τ₁ n) C₄ _ hsin).1,
      (abs_sin_deriv_data β (waveSuperposFreq τ₁ n) C₄ _ hsin).2.1⟩)
    (fun x t hsin ↦ waveSuperposDelayOdeRes_abs_sin_eq_zero k τ₁ C₁ C₂ β C₄ f n hτ₁ hf _ hsin)

/-- Global smooth periodic wave solution `u(x, t) = β sin(σ_n (x - 2 k C₂ t) + C₄)
exp(i (C₁ t + C₂ x + C₃))` of the constant-delay nonlinear Schrödinger equation with potential
`F(|u|, |ū|) = f(|u|² + |ū|²)`, valid on all of `ℝ × ℝ` including across nodal lines. -/
theorem isDelayNlsSol_waveSuperpos_sin (k τ τ₁ C₁ C₂ C₃ β C₄ : ℝ) (f : ℝ → ℝ) (n : ℕ)
    (hτ₁_eq : τ₁ = -2 * k * C₂ * τ) (hτ₁ : τ₁ ≠ 0)
    (hf : f (β ^ 2) = k * (waveSuperposFreq τ₁ n) ^ 2 + C₁ + C₂ ^ 2 * k) :
    IsDelayNlsSol k τ (fun z₁ z₂ ↦ f (z₁ ^ 2 + z₂ ^ 2))
      (polarAnsatz (fun x t ↦ β * Real.sin (waveSuperposFreq τ₁ n * (x + (-2 * k * C₂) * t) + C₄))
        (fun x t ↦ C₁ * t + C₂ * x + C₃)) := by
  rw [isDelayNlsSol_def]
  exact isDelayNlsSolOn_waveSuperpos_const_phase_sq_sum k τ τ₁ C₁ C₂ C₃ f Set.univ isOpen_univ
    (fun w ↦ β * Real.sin (waveSuperposFreq τ₁ n * w + C₄)) hτ₁_eq
    (fun x t _ ↦ ⟨(smooth_sin_deriv_data β (waveSuperposFreq τ₁ n) C₄ _).1,
      (smooth_sin_deriv_data β (waveSuperposFreq τ₁ n) C₄ _).2.1⟩)
    (fun x t _ ↦ waveSuperposDelayOdeRes_sin_eq_zero k τ₁ C₁ C₂ β C₄ f n hτ₁ hf _)

/-! ### Section 3.4, `3°`: Cubic specialization `F(|u|, |ū|) = b (|u|² + |ū|²)` -/

private lemma cubic_waveSuperpos_amp_sq {k τ₁ C₁ C₂ b : ℝ} {n : ℕ} (hb : b ≠ 0)
    (hnonneg : 0 ≤ (k * (waveSuperposFreq τ₁ n) ^ 2 + C₁ + C₂ ^ 2 * k) / b) :
    b * Real.sqrt ((k * (waveSuperposFreq τ₁ n) ^ 2 + C₁ + C₂ ^ 2 * k) / b) ^ 2 =
      k * (waveSuperposFreq τ₁ n) ^ 2 + C₁ + C₂ ^ 2 * k := by
  rw [Real.sq_sqrt hnonneg, mul_div_cancel₀ _ hb]

/-- Non-nodal periodic wave solution for the cubic nonlinearity `F(|u|, |ū|) = b (|u|² + |ū|²)`
with amplitude `β_n = √((k σ_n² + C₁ + C₂² k) / b)`. -/
theorem isDelayNlsSolOn_waveSuperpos_cubic_abs_sin (k τ τ₁ C₁ C₂ C₃ C₄ b : ℝ) (n : ℕ)
    (hb : b ≠ 0) (hτ₁_eq : τ₁ = -2 * k * C₂ * τ) (hτ₁ : τ₁ ≠ 0)
    (hnonneg : 0 ≤ (k * (waveSuperposFreq τ₁ n) ^ 2 + C₁ + C₂ ^ 2 * k) / b) :
    let β := Real.sqrt ((k * (waveSuperposFreq τ₁ n) ^ 2 + C₁ + C₂ ^ 2 * k) / b)
    IsDelayNlsSolOn k τ (fun z₁ z₂ ↦ b * (z₁ ^ 2 + z₂ ^ 2))
      { p : ℝ × ℝ | Real.sin (waveSuperposFreq τ₁ n * (p.1 + (-2 * k * C₂) * p.2) + C₄) ≠ 0 }
      (polarAnsatz (fun x t ↦ β * |Real.sin (waveSuperposFreq τ₁ n * (x + (-2 * k * C₂) * t) + C₄)|)
        (fun x t ↦ C₁ * t + C₂ * x + C₃)) :=
  isDelayNlsSolOn_waveSuperpos_abs_sin k τ τ₁ C₁ C₂ C₃ _ C₄ (fun w ↦ b * w) n
    (Real.sqrt_nonneg _) hτ₁_eq hτ₁ (cubic_waveSuperpos_amp_sq hb hnonneg)

/-- Global smooth periodic wave solution for the cubic nonlinearity `F(|u|, |ū|) = b (|u|² + |ū|²)`
with amplitude `β_n = √((k σ_n² + C₁ + C₂² k) / b)`, valid on all of `ℝ × ℝ`. -/
theorem isDelayNlsSol_waveSuperpos_cubic_sin (k τ τ₁ C₁ C₂ C₃ C₄ b : ℝ) (n : ℕ)
    (hb : b ≠ 0) (hτ₁_eq : τ₁ = -2 * k * C₂ * τ) (hτ₁ : τ₁ ≠ 0)
    (hnonneg : 0 ≤ (k * (waveSuperposFreq τ₁ n) ^ 2 + C₁ + C₂ ^ 2 * k) / b) :
    let β := Real.sqrt ((k * (waveSuperposFreq τ₁ n) ^ 2 + C₁ + C₂ ^ 2 * k) / b)
    IsDelayNlsSol k τ (fun z₁ z₂ ↦ b * (z₁ ^ 2 + z₂ ^ 2))
      (polarAnsatz (fun x t ↦ β * Real.sin (waveSuperposFreq τ₁ n * (x + (-2 * k * C₂) * t) + C₄))
        (fun x t ↦ C₁ * t + C₂ * x + C₃)) :=
  isDelayNlsSol_waveSuperpos_sin k τ τ₁ C₁ C₂ C₃ _ C₄ (fun w ↦ b * w) n
    hτ₁_eq hτ₁ (cubic_waveSuperpos_amp_sq hb hnonneg)

/-- Equivalent formulation of the global smooth cubic periodic wave solution using the symmetric
third cubic delay potential `cubicDelayPot3 b b`. -/
theorem isDelayNlsSol_waveSuperpos_cubicDelayPot3_sin (k τ τ₁ C₁ C₂ C₃ C₄ b : ℝ) (n : ℕ)
    (hb : b ≠ 0) (hτ₁_eq : τ₁ = -2 * k * C₂ * τ) (hτ₁ : τ₁ ≠ 0)
    (hnonneg : 0 ≤ (k * (waveSuperposFreq τ₁ n) ^ 2 + C₁ + C₂ ^ 2 * k) / b) :
    let β := Real.sqrt ((k * (waveSuperposFreq τ₁ n) ^ 2 + C₁ + C₂ ^ 2 * k) / b)
    IsDelayNlsSol k τ (cubicDelayPot3 b b)
      (polarAnsatz (fun x t ↦ β * Real.sin (waveSuperposFreq τ₁ n * (x + (-2 * k * C₂) * t) + C₄))
        (fun x t ↦ C₁ * t + C₂ * x + C₃)) := by
  have hpot : cubicDelayPot3 b b = fun z₁ z₂ ↦ b * (z₁ ^ 2 + z₂ ^ 2) := by
    ext z₁ z₂; rw [cubicDelayPot3_apply]; ring
  rw [hpot]
  exact isDelayNlsSol_waveSuperpos_cubic_sin k τ τ₁ C₁ C₂ C₃ C₄ b n hb hτ₁_eq hτ₁ hnonneg

end Papers.arxiv_2411_19349
