module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Qiyao Peng, Cordula
   Reisch, "Studying wildfire fronts using advection-diffusion-reaction models",
   arXiv:2401.17468, https://arxiv.org/abs/2401.17468, DOI:
   https://doi.org/10.1007/978-3-031-86169-7_19. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17468.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 2 Proofs: Advection-Diffusion-Reaction Wildfire Models and Non-Dimensionalization

Formalizes Section 2 of *Studying wildfire fronts using advection-diffusion-reaction models*
(`arXiv:2401.17468`) using standard Lean axioms:

1. Thermal diffusivity $K(T) = k + \varepsilon \sigma T^3$ (`draft.tex:151–153`), Arrhenius factor
   $\exp(-T_{\mathrm{ac}}/T)$, extinguishing-fire $\Psi_0$ (Equation (2)) and persistent-fire
   $\Psi_2$ (Equation (3)) comparison properties, fuel monotonicity
   (`biomass_antitone_of_nonneg_psi`) and exponential decay, and linearized Arrhenius
   $\Lambda(T - T_\infty)$ (Equation (4)).
2. Multi-dimensional and 1D scaling scales and indicator invariance (Equations (5)–(6)).
3. Multi-dimensional divergence specialization to `deriv` on $\mathbb{R}$, equivalence of the
   1D and $E = \mathbb{R}$ PDE predicates, multi-dimensional and 1D chain-rule
   non-dimensionalization theorems with arbitrary $Y_{\mathrm{ref}} > 0$ and normalized
   $Y_{\mathrm{ref}} = 1$ (Equation (7)), the $Y_{\mathrm{ref}} \ne 1$ counterexample, and
   benchmark parameter evaluations.
-/

public section

namespace Papers.arxiv_2401_17468

open Set

/-! ### Section 2.1: Radiative thermal diffusivity and extinguishing-fire (EF) model -/

@[simp]
theorem thermalDiffusivity_zero_rad (k σ T : ℝ) : thermalDiffusivity k 0 σ T = k := by
  simp [thermalDiffusivity_def]

@[simp]
theorem thermalDiffusivity_at_zero (k ε σ : ℝ) : thermalDiffusivity k ε σ 0 = k := by
  simp [thermalDiffusivity_def]

/-- For $\varepsilon, \sigma \ge 0$ and $T \ge 0$, $K(T) \ge k$. -/
theorem thermalDiffusivity_ge (k ε σ T : ℝ) (hε : 0 ≤ ε) (hσ : 0 ≤ σ) (hT : 0 ≤ T) :
    k ≤ thermalDiffusivity k ε σ T := by
  rw [thermalDiffusivity_def]; linarith [show 0 ≤ ε * σ * T ^ 3 by positivity]

/-- Positivity of $K(T) > 0$ for $k > 0$, $\varepsilon, \sigma \ge 0$, and $T \ge 0$. -/
theorem thermalDiffusivity_pos (k ε σ T : ℝ) (hk : 0 < k) (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (hT : 0 ≤ T) : 0 < thermalDiffusivity k ε σ T :=
  lt_of_lt_of_le hk (thermalDiffusivity_ge k ε σ T hε hσ hT)

/-- Monotonicity of $T \mapsto K(T)$ for $\varepsilon, \sigma \ge 0$. -/
theorem thermalDiffusivity_mono (k ε σ : ℝ) (hε : 0 ≤ ε) (hσ : 0 ≤ σ) :
    Monotone (thermalDiffusivity k ε σ) := by
  intro T₁ T₂ h12; rw [thermalDiffusivity_def, thermalDiffusivity_def]
  have hpow : T₁ ^ 3 ≤ T₂ ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone h12
  linarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hε hσ)]

/-- Derivative of radiative thermal diffusivity: $K'(T) = 3 \varepsilon \sigma T^2$. -/
theorem hasDerivAt_thermalDiffusivity (k ε σ T : ℝ) :
    HasDerivAt (thermalDiffusivity k ε σ) (3 * ε * σ * T ^ 2) T := by
  rw [show thermalDiffusivity k ε σ = fun x ↦ k + ε * σ * x ^ 3 from
    funext fun x ↦ thermalDiffusivity_def k ε σ x]
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * T ^ 2) T := by simpa using hasDerivAt_pow 3 T
  convert (hasDerivAt_const T k).add (hpow.const_mul (ε * σ)) using 1; ring

/-! ### Section 2.1–2.2: Arrhenius factor, EF ($\Psi_0$) vs PF ($\Psi_2$), and fuel decay -/

theorem arrheniusFactor_pos (Tac T : ℝ) : 0 < arrheniusFactor Tac T := by
  rw [arrheniusFactor_def]; exact Real.exp_pos _

/-- For $T_{\mathrm{ac}} \ge 0$ and $T > 0$, $0 < \exp(-T_{\mathrm{ac}}/T) \le 1$. -/
theorem arrheniusFactor_le_one (Tac T : ℝ) (hTac : 0 ≤ Tac) (hT : 0 < T) :
    arrheniusFactor Tac T ≤ 1 := by
  rw [arrheniusFactor_def, Real.exp_le_one_iff, neg_div]; linarith [div_nonneg hTac hT.le]

theorem psi0_eq_zero_of_lt {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ)
    (h : T x t < Tbar) : psi0 A Tbar Tac T x t = 0 := by
  rw [psi0_def]
  have hx : x ∉ activeBurningSet Tbar T t := by rw [mem_activeBurningSet_iff]; exact not_le.mpr h
  simp [Set.indicator_of_notMem hx]

theorem psi0_eq_of_le {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ)
    (h : Tbar ≤ T x t) : psi0 A Tbar Tac T x t = A * Real.exp (-Tac / T x t) := by
  rw [psi0_def, arrheniusFactor_def]
  simp [Set.indicator_of_mem ((mem_activeBurningSet_iff Tbar T t x).mpr h)]

theorem psi0_nonneg {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ)
    (hA : 0 ≤ A) : 0 ≤ psi0 A Tbar Tac T x t := by
  by_cases h : Tbar ≤ T x t
  · rw [psi0_eq_of_le A Tbar Tac T x t h]; positivity
  · rw [psi0_eq_zero_of_lt A Tbar Tac T x t (lt_of_not_ge h)]

theorem psi0_pos_of_le {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ)
    (hA : 0 < A) (h : Tbar ≤ T x t) : 0 < psi0 A Tbar Tac T x t := by
  rw [psi0_eq_of_le A Tbar Tac T x t h]; positivity

/-- Along any differentiable biomass trajectory satisfying $\partial_t Y = -\Psi Y$ with
$\Psi \ge 0$ and $Y \ge 0$, $t \mapsto Y(x,t)$ is non-increasing. -/
theorem biomass_antitone_of_nonneg_psi {X : Type*} (Ψ Y : X → ℝ → ℝ) (x : X)
    (hdiff : Differentiable ℝ (fun t ↦ Y x t))
    (heq : ∀ t, deriv (fun s ↦ Y x s) t = -Ψ x t * Y x t)
    (hΨ : ∀ t, 0 ≤ Ψ x t) (hY : ∀ t, 0 ≤ Y x t) : Antitone (fun t ↦ Y x t) := by
  apply antitone_of_deriv_nonpos hdiff; intro t; rw [heq t]; linarith [mul_nonneg (hΨ t) (hY t)]

/-- If $\partial_t Y = -\Psi Y$ and $\Phi$ is an antiderivative of $t \mapsto \Psi(x,t)$ with
$\Phi(0) = 0$, then $Y(x,t) = Y(x,0) \exp(-\Phi(t))$. -/
theorem biomass_exp_decay_of_antideriv {X : Type*} (Ψ Y : X → ℝ → ℝ) (Φ : ℝ → ℝ) (x : X)
    (hY : Differentiable ℝ (fun t ↦ Y x t))
    (hΦ : ∀ t, HasDerivAt Φ (Ψ x t) t) (hΦ0 : Φ 0 = 0)
    (heq : ∀ t, deriv (fun s ↦ Y x s) t = -Ψ x t * Y x t) (t : ℝ) :
    Y x t = Y x 0 * Real.exp (-Φ t) := by
  have hconst : ∀ s, HasDerivAt (fun τ ↦ Y x τ * Real.exp (Φ τ)) 0 s := fun s ↦ by
    convert (hY s).hasDerivAt.mul (hΦ s).exp using 1; rw [heq s]; ring
  have heval := is_const_of_deriv_eq_zero (fun s ↦ (hconst s).differentiableAt)
    (fun s ↦ (hconst s).deriv) t 0
  rw [hΦ0, Real.exp_zero, mul_one] at heval
  calc Y x t = (Y x t * Real.exp (Φ t)) * Real.exp (-Φ t) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = Y x 0 * Real.exp (-Φ t) := by rw [heval]

theorem activeBurningSet_subset_ignitedSet {X : Type*} (Tbar : ℝ) (T : X → ℝ → ℝ) {t : ℝ}
    (ht : 0 ≤ t) : activeBurningSet Tbar T t ⊆ ignitedSet Tbar T t := fun x hx ↦
  (mem_ignitedSet_iff Tbar T t x).mpr ⟨t, ⟨ht, le_rfl⟩, (mem_activeBurningSet_iff Tbar T t x).mp hx⟩

theorem ignitedSet_mono {X : Type*} (Tbar : ℝ) (T : X → ℝ → ℝ) {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) :
    ignitedSet Tbar T t₁ ⊆ ignitedSet Tbar T t₂ := by
  intro x hx; rw [mem_ignitedSet_iff] at hx ⊢
  rcases hx with ⟨τ, ⟨h0, hτ⟩, hT⟩; exact ⟨τ, ⟨h0, hτ.trans h12⟩, hT⟩

theorem psi2_eq_of_ignited {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ)
    (h : ∃ τ ∈ Icc 0 t, Tbar ≤ T x τ) : psi2 A Tbar Tac T x t = A * Real.exp (-Tac / T x t) := by
  rw [psi2_def, arrheniusFactor_def]
  simp [Set.indicator_of_mem ((mem_ignitedSet_iff Tbar T t x).mpr h)]

theorem psi2_eq_zero_of_never_ignited {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ)
    (h : ∀ τ ∈ Icc 0 t, T x τ < Tbar) : psi2 A Tbar Tac T x t = 0 := by
  rw [psi2_def]; have hx : x ∉ ignitedSet Tbar T t := by rw [mem_ignitedSet_iff]; push Not; exact h
  simp [Set.indicator_of_notMem hx]

theorem psi2_nonneg {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ)
    (hA : 0 ≤ A) : 0 ≤ psi2 A Tbar Tac T x t := by
  by_cases h : ∃ τ ∈ Icc 0 t, Tbar ≤ T x τ
  · rw [psi2_eq_of_ignited A Tbar Tac T x t h]; positivity
  · push Not at h; rw [psi2_eq_zero_of_never_ignited A Tbar Tac T x t h]

/-- For $t \ge 0$ and $A \ge 0$, $\Psi_0 \le \Psi_2$ (`draft.tex:173–177, 481`). -/
theorem psi0_le_psi2 {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ)
    (hA : 0 ≤ A) (ht : 0 ≤ t) : psi0 A Tbar Tac T x t ≤ psi2 A Tbar Tac T x t := by
  by_cases h : Tbar ≤ T x t
  · rw [psi0_eq_of_le A Tbar Tac T x t h, psi2_eq_of_ignited A Tbar Tac T x t ⟨t, ⟨ht, le_rfl⟩, h⟩]
  · rw [psi0_eq_zero_of_lt A Tbar Tac T x t (lt_of_not_ge h)]; exact psi2_nonneg A Tbar Tac T x t hA

/-- Whenever $T(x,t) \ge \bar{T}$ at $t \ge 0$, $\Psi_2 = \Psi_0$ (`draft.tex:481`). -/
theorem psi2_eq_psi0_of_ge_ignition {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X)
    (t : ℝ) (ht : 0 ≤ t) (h : Tbar ≤ T x t) : psi2 A Tbar Tac T x t = psi0 A Tbar Tac T x t := by
  rw [psi0_eq_of_le A Tbar Tac T x t h, psi2_eq_of_ignited A Tbar Tac T x t ⟨t, ⟨ht, le_rfl⟩, h⟩]

/-- Before ignition has ever occurred, both $\Psi_0$ and $\Psi_2$ vanish (`draft.tex:481`). -/
theorem psi2_eq_psi0_of_never_ignited {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X)
    (t : ℝ) (ht : 0 ≤ t) (h : ∀ τ ∈ Icc 0 t, T x τ < Tbar) :
    psi2 A Tbar Tac T x t = psi0 A Tbar Tac T x t := by
  rw [psi2_eq_zero_of_never_ignited A Tbar Tac T x t h,
    psi0_eq_zero_of_lt A Tbar Tac T x t (h t ⟨ht, le_rfl⟩)]

/-- In the cooling tail region ($T(x,t) < \bar{T}$ after prior ignition), $\Psi_0 < \Psi_2$
(`draft.tex:176, 481`). -/
theorem psi0_lt_psi2_in_cooling_tail {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X)
    (t : ℝ) (hA : 0 < A) (hign : ∃ τ ∈ Icc 0 t, Tbar ≤ T x τ) (hcool : T x t < Tbar) :
    psi0 A Tbar Tac T x t < psi2 A Tbar Tac T x t := by
  rw [psi0_eq_zero_of_lt A Tbar Tac T x t hcool,
    psi2_eq_of_ignited A Tbar Tac T x t hign]; positivity

@[simp]
theorem linearArrhenius_at_ambient (Λ Tinf : ℝ) : linearArrhenius Λ Tinf Tinf = 0 := by
  simp [linearArrhenius_def]

/-! ### Section 2.3: Non-dimensionalization scales and indicator scaling -/

theorem refTime_pos {C A Λ H : ℝ} (hC : 0 < C) (hA : 0 < A) (hΛ : 0 < Λ) (hH : 0 < H) :
    0 < refTime C A Λ H := by rw [refTime_def]; positivity

theorem refLength_pos {k ρ₀ A Λ H : ℝ} (hk : 0 < k) (hρ : 0 < ρ₀) (hA : 0 < A)
    (hΛ : 0 < Λ) (hH : 0 < H) : 0 < refLength k ρ₀ A Λ H := by
  rw [refLength_def]; exact Real.sqrt_pos.mpr (by positivity)

theorem refLength_sq {k ρ₀ A Λ H : ℝ} (hk : 0 ≤ k) (hρ : 0 ≤ ρ₀) (hA : 0 ≤ A)
    (hΛ : 0 ≤ Λ) (hH : 0 ≤ H) : (refLength k ρ₀ A Λ H) ^ 2 = k / (ρ₀ * A * Λ * H) := by
  rw [refLength_def]; exact Real.sq_sqrt (by positivity)

@[simp]
theorem one_le_scaledTemp_iff {Tinf Tbar T : ℝ} (hT : Tinf < Tbar) :
    1 ≤ scaledTemp Tinf Tbar T ↔ Tbar ≤ T := by
  rw [scaledTemp_def, le_div_iff₀ (sub_pos.mpr hT), one_mul, sub_le_sub_iff_right]

@[simp]
theorem scaledTemp_at_ignition {Tinf Tbar : ℝ} (hT : Tbar ≠ Tinf) :
    scaledTemp Tinf Tbar Tbar = 1 := by rw [scaledTemp_def]; exact div_self (sub_ne_zero.mpr hT)

@[simp]
theorem scaledTemp_at_ambient (Tinf Tbar : ℝ) : scaledTemp Tinf Tbar Tinf = 0 := by
  simp [scaledTemp_def]

/-- Under spatial and temporal scaling on an arbitrary action `E`, the cumulative
ignition indicator transforms to the dimensionless ignition indicator at `(Lref⁻¹ • x, t / tref)`.
-/
theorem ignitedSet_indicator_under_scaling {E : Type*} [SMul ℝ E]
    {Tinf Tbar tref Lref : ℝ} (hT : Tinf < Tbar) (htref : 0 < tref)
    (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    let T := fun y s ↦ Tinf + (Tbar - Tinf) * u (Lref⁻¹ • y) (s / tref)
    (ignitedSet Tbar T t).indicator (fun _ ↦ (1 : ℝ)) x =
      (dimensionlessIgnitedSet u (t / tref)).indicator (fun _ ↦ (1 : ℝ)) (Lref⁻¹ • x) := by
  intro T
  have hmem : x ∈ ignitedSet Tbar T t ↔ Lref⁻¹ • x ∈ dimensionlessIgnitedSet u (t / tref) := by
    rw [mem_ignitedSet_iff, mem_dimensionlessIgnitedSet_iff]
    have hpos : 0 < Tbar - Tinf := sub_pos.mpr hT
    constructor
    · rintro ⟨τ, ⟨h0, hτ⟩, Nineq⟩
      refine ⟨τ / tref, ⟨div_nonneg h0 htref.le, div_le_div_of_nonneg_right hτ htref.le⟩, ?_⟩
      dsimp [T] at Nineq; exact (le_mul_iff_one_le_right hpos).mp (by linarith)
    · rintro ⟨τtilde, ⟨h0, hτ⟩, hu⟩
      refine ⟨τtilde * tref, ⟨mul_nonneg h0 htref.le, (le_div_iff₀ htref).mp hτ⟩, ?_⟩
      dsimp [T]; rw [mul_div_cancel_right₀ τtilde htref.ne']
      linarith [(le_mul_iff_one_le_right hpos).mpr hu]
  by_cases hx : x ∈ ignitedSet Tbar T t
  · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
  · have hx' : Lref⁻¹ • x ∉ dimensionlessIgnitedSet u (t / tref) := fun h ↦ hx (hmem.mpr h)
    simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

/-! ### Section 2.3: Multi-dimensional divergence, 1D specialization, and chain rule -/

/-- On $\mathbb{R}$, the trace divergence `divergence F x` equals `deriv F x`. -/
theorem divergence_eq_deriv_real (F : ℝ → ℝ) (x : ℝ) : divergence F x = deriv F x := by
  rw [divergence_def]
  have htr : LinearMap.trace ℝ ℝ (fderiv ℝ F x : ℝ →ₗ[ℝ] ℝ) = fderiv ℝ F x 1 := by
    let b := Module.Basis.singleton Unit ℝ
    rw [LinearMap.trace_eq_matrix_trace ℝ b]; simp [Matrix.trace, LinearMap.toMatrix_apply, b]
  rw [htr]
  by_cases hF : DifferentiableAt ℝ F x
  · rw [(hasDerivAt_iff_hasFDerivAt.mp hF.hasDerivAt).fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  · rw [fderiv_zero_of_not_differentiableAt hF, deriv_zero_of_not_differentiableAt hF]; rfl

private theorem gradient_real_eq_deriv (f : ℝ → ℝ) (x : ℝ) : gradient f x = deriv f x :=
  gradient_eq_deriv'

private theorem inner_real_eq_mul (a b : ℝ) : @inner ℝ ℝ _ a b = a * b := by simp [mul_comm]

/-- For $E = \mathbb{R}$, the multi-dimensional dimensional ADR predicate coincides with the 1D
predicate. -/
theorem dimensionalADREquationND_eq_oneD (ρ₀ C w h Tinf H : ℝ) (K : ℝ → ℝ)
    (Ψ T Y : ℝ → ℝ → ℝ) (x t : ℝ) :
    DimensionalADREquationND ρ₀ C w h Tinf H K Ψ T Y x t ↔
      DimensionalADREquation ρ₀ C w h Tinf H K Ψ T Y x t := by
  rw [dimensionalADREquationND_iff, dimensionalADREquation_iff]
  have hdiv : divergence (fun y ↦ K (T y t) • gradient (fun z ↦ T z t) y) x =
      deriv (fun y ↦ K (T y t) * deriv (fun z ↦ T z t) y) x := by
    rw [divergence_eq_deriv_real]; congr 1; ext y; simp [gradient_real_eq_deriv, smul_eq_mul]
  rw [hdiv, inner_real_eq_mul, gradient_real_eq_deriv]

/-- For $E = \mathbb{R}$, the multi-dimensional dimensionless ADR-PF predicate with
$Y_{\mathrm{ref}}$ coincides with the 1D predicate. -/
theorem dimensionlessADRPFPDE_ND_withYref_eq_oneD (w h γ Yref : ℝ) (K : ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    DimensionlessADRPFPDE_ND_withYref w h γ Yref K u v x t ↔
      DimensionlessADRPFPDE_withYref w h γ Yref K u v x t := by
  rw [dimensionlessADRPFPDE_ND_withYref_iff, dimensionlessADRPFPDE_withYref_iff]
  have hdiv : divergence (fun y ↦ K (u y t) • gradient (fun z ↦ u z t) y) x =
      deriv (fun y ↦ K (u y t) * deriv (fun z ↦ u z t) y) x := by
    rw [divergence_eq_deriv_real]; congr 1; ext y; simp [gradient_real_eq_deriv, smul_eq_mul]
  rw [hdiv, inner_real_eq_mul, gradient_real_eq_deriv]

/-- For $E = \mathbb{R}$, the multi-dimensional dimensionless ADR-PF predicate (Equation (7))
coincides with the 1D predicate. -/
theorem dimensionlessADRPFPDE_ND_eq_oneD (w h γ : ℝ) (K : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    DimensionlessADRPFPDE_ND w h γ K u v x t ↔ DimensionlessADRPFPDE w h γ K u v x t := by
  have h1 := dimensionlessADRPFPDE_ND_withYref_eq_oneD w h γ 1 K u v x t
  rw [dimensionlessADRPFPDE_ND_withYref_iff, dimensionlessADRPFPDE_withYref_iff] at h1
  rw [dimensionlessADRPFPDE_ND_iff, dimensionlessADRPFPDE_iff]; simpa using h1

private lemma gradient_comp_inv_smul_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : E → ℝ) {c₀ c₁ Lref : ℝ}
    {y : E} (hf : DifferentiableAt ℝ f (Lref⁻¹ • y)) :
    gradient (fun z ↦ c₀ + c₁ * f (Lref⁻¹ • z)) y = (c₁ / Lref) • gradient f (Lref⁻¹ • y) := by
  have hS : HasFDerivAt (fun z : E ↦ Lref⁻¹ • z) (Lref⁻¹ • ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_smul Lref⁻¹
  have hg : HasFDerivAt (fun z ↦ f (Lref⁻¹ • z))
      ((InnerProductSpace.toDual ℝ E (gradient f (Lref⁻¹ • y))) ∘SL
        (Lref⁻¹ • ContinuousLinearMap.id ℝ E)) y :=
    (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).comp y hS
  have hsc := (hg.const_mul c₁).const_add c₀
  have hdual : (c₁ • ((InnerProductSpace.toDual ℝ E (gradient f (Lref⁻¹ • y))) ∘SL
      (Lref⁻¹ • ContinuousLinearMap.id ℝ E))) =
      InnerProductSpace.toDual ℝ E ((c₁ / Lref) • gradient f (Lref⁻¹ • y)) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_id', id_eq, InnerProductSpace.toDual_apply_apply, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, smul_eq_mul]
    rw [div_eq_mul_inv]; ring
  rw [hdual, ← hasGradientAt_iff_hasFDerivAt] at hsc; exact hsc.gradient

private lemma fderiv_scaled_flux_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Φ : E → E) {α Lref : ℝ} {x : E}
    (hΦ : DifferentiableAt ℝ Φ (Lref⁻¹ • x)) :
    fderiv ℝ (fun y ↦ α • Φ (Lref⁻¹ • y)) x = (α / Lref) • fderiv ℝ Φ (Lref⁻¹ • x) := by
  have hS : HasFDerivAt (fun y : E ↦ Lref⁻¹ • y) (Lref⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul Lref⁻¹
  have hcomp : HasFDerivAt (fun y ↦ Φ (Lref⁻¹ • y))
      ((fderiv ℝ Φ (Lref⁻¹ • x)) ∘SL (Lref⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
    hΦ.hasFDerivAt.comp x hS
  have hsm : HasFDerivAt (fun y ↦ α • Φ (Lref⁻¹ • y))
      (α • ((fderiv ℝ Φ (Lref⁻¹ • x)) ∘SL (Lref⁻¹ • ContinuousLinearMap.id ℝ E))) x :=
    hcomp.const_smul α
  rw [hsm.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
    smul_smul, div_eq_mul_inv, mul_comm α Lref⁻¹]

private lemma deriv_div_const_comp {f : ℝ → ℝ} {a c₀ c₁ t : ℝ} (hf : DifferentiableAt ℝ f (t / a)) :
    deriv (fun s ↦ c₀ + c₁ * f (s / a)) t = (c₁ / a) * deriv f (t / a) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s / a) (1 / a) t := by simpa using (hasDerivAt_id t).div_const a
  have h2 : HasDerivAt (fun s ↦ f (s / a)) (deriv f (t / a) * (1 / a)) t := by
    simpa [Function.comp_def] using hf.hasDerivAt.comp t h1
  have h3 : HasDerivAt (fun s ↦ c₀ + c₁ * f (s / a)) (0 + c₁ * (deriv f (t / a) * (1 / a))) t :=
    (hasDerivAt_const t c₀).add (h2.const_mul c₁)
  rw [h3.deriv]; ring

/-- Multi-dimensional chain-rule non-dimensionalization theorem (Section 2.3, Equations (1),
(3)–(7), `draft.tex:200–213`) on an arbitrary finite-dimensional real inner product space $E$ with
arbitrary positive biomass reference scale $Y_{\mathrm{ref}} > 0$. -/
theorem dimensionalADREquationND_iff_dimensionlessADRPFPDE_ND_withYref
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ₀ C k h Tinf Tbar A Λ H Yref : ℝ} (w : E)
    (hρ : 0 < ρ₀) (hC : 0 < C) (hk : 0 < k) (hA : 0 < A) (hΛ : 0 < Λ) (hH : 0 < H)
    (hYref : 0 < Yref) (hT : Tinf < Tbar) (K : ℝ → ℝ) (u v : E → ℝ → ℝ) (x : E) (t : ℝ)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u ((refLength k ρ₀ A Λ H)⁻¹ • x) s)
      (t / refTime C A Λ H))
    (hu_x : ∀ y, DifferentiableAt ℝ (fun z ↦ u z (t / refTime C A Λ H)) y)
    (hflux : DifferentiableAt ℝ
      (fun z ↦ scaledDiffusivity k Tinf Tbar K (u z (t / refTime C A Λ H)) •
        gradient (fun ξ ↦ u ξ (t / refTime C A Λ H)) z)
      ((refLength k ρ₀ A Λ H)⁻¹ • x))
    (hv_t : DifferentiableAt ℝ (fun s ↦ v ((refLength k ρ₀ A Λ H)⁻¹ • x) s)
      (t / refTime C A Λ H)) :
    let tref := refTime C A Λ H; let Lref := refLength k ρ₀ A Λ H
    let T := fun y s ↦ Tinf + (Tbar - Tinf) * u (Lref⁻¹ • y) (s / tref)
    let Y := fun y s ↦ Yref * v (Lref⁻¹ • y) (s / tref)
    DimensionalADREquationND ρ₀ C w h Tinf H K (psi2Linear A Λ Tbar Tinf T) T Y x t ↔
      DimensionlessADRPFPDE_ND_withYref (scaledWind tref Lref w)
        (scaledConvection h ρ₀ A Λ H) (scaledGamma C Tbar Tinf H) Yref
        (scaledDiffusivity k Tinf Tbar K) u v (Lref⁻¹ • x) (t / tref) := by
  intro tref Lref T Y
  have htref : 0 < tref := refTime_pos hC hA hΛ hH
  have hLref : 0 < Lref := refLength_pos hk hρ hA hΛ hH
  have hscale : 0 < ρ₀ * A * Λ * H := by positivity
  have htref_ne : tref ≠ 0 := htref.ne'; have hLref_ne : Lref ≠ 0 := hLref.ne'
  have hk0 : k ≠ 0 := hk.ne'; have hC0 : C ≠ 0 := hC.ne'
  have hA0 : A ≠ 0 := hA.ne'; have hΛ0 : Λ ≠ 0 := hΛ.ne'
  have hH0 : H ≠ 0 := hH.ne'; have hYref0 : Yref ≠ 0 := hYref.ne'
  have hscale_ne : ρ₀ * A * Λ * H ≠ 0 := hscale.ne'
  have hTt := deriv_div_const_comp (c₀ := Tinf) (c₁ := Tbar - Tinf) hu_t
  have hTx_all : ∀ y, gradient (fun z ↦ T z t) y =
      ((Tbar - Tinf) / Lref) • gradient (fun z ↦ u z (t / tref)) (Lref⁻¹ • y) := fun y ↦
    gradient_comp_inv_smul_add (fun z ↦ u z (t / tref)) (hu_x (Lref⁻¹ • y))
  have hDiff : divergence (fun y ↦ K (T y t) • gradient (fun z ↦ T z t) y) x =
      k * (Tbar - Tinf) / Lref ^ 2 *
        divergence (fun z ↦ scaledDiffusivity k Tinf Tbar K (u z (t / tref)) •
          gradient (fun ξ ↦ u ξ (t / tref)) z) (Lref⁻¹ • x) := by
    have hfun : (fun y ↦ K (T y t) • gradient (fun z ↦ T z t) y) =
        fun y ↦ (k * (Tbar - Tinf) / Lref) •
          (scaledDiffusivity k Tinf Tbar K (u (Lref⁻¹ • y) (t / tref)) •
            gradient (fun ξ ↦ u ξ (t / tref)) (Lref⁻¹ • y)) := by
      ext y
      have hcoeff : K (T y t) * ((Tbar - Tinf) / Lref) = (k * (Tbar - Tinf) / Lref) *
          scaledDiffusivity k Tinf Tbar K (u (Lref⁻¹ • y) (t / tref)) := by
        dsimp [T]; rw [scaledDiffusivity_def]; field_simp [hk0]
      rw [hTx_all y, smul_smul, hcoeff, ← smul_smul]
    rw [hfun, divergence_def, divergence_def,
      fderiv_scaled_flux_comp (fun z ↦ scaledDiffusivity k Tinf Tbar K (u z (t / tref)) •
        gradient (fun ξ ↦ u ξ (t / tref)) z) hflux,
      ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, smul_eq_mul]; ring
  have hYt : deriv (fun s ↦ Y x s) t =
      (Yref / tref) * deriv (fun s ↦ v (Lref⁻¹ • x) s) (t / tref) := by
    simpa [Y] using deriv_div_const_comp (c₀ := 0) (c₁ := Yref) hv_t
  have hind := ignitedSet_indicator_under_scaling (Lref := Lref) hT htref u x t
  have hLsq : Lref ^ 2 = k / (ρ₀ * A * Λ * H) := refLength_sq hk.le hρ.le hA.le hΛ.le hH.le
  have hcoeff1 : ρ₀ * C / tref = ρ₀ * A * Λ * H := by dsimp [tref]; rw [refTime_def]; field_simp
  have hcoeff2 : k / Lref ^ 2 = ρ₀ * A * Λ * H := by rw [hLsq]; field_simp
  have hfac_ne : ρ₀ * A * Λ * H * (Tbar - Tinf) ≠ 0 := (mul_pos hscale (sub_pos.mpr hT)).ne'
  rw [dimensionalADREquationND_iff, dimensionlessADRPFPDE_ND_withYref_iff, psi2Linear_def,
    linearArrhenius_def, scaledWind_def, scaledConvection_def, scaledGamma_def, hTt, hTx_all x,
    hDiff, hYt, hind, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
  set ut := deriv (fun s ↦ u (Lref⁻¹ • x) s) (t / tref)
  set vt := deriv (fun s ↦ v (Lref⁻¹ • x) s) (t / tref)
  set wgrad := @inner ℝ E _ w (gradient (fun z ↦ u z (t / tref)) (Lref⁻¹ • x))
  set divFlux := divergence (fun z ↦ scaledDiffusivity k Tinf Tbar K (u z (t / tref)) •
    gradient (fun ξ ↦ u ξ (t / tref)) z) (Lref⁻¹ • x)
  set ind := (dimensionlessIgnitedSet u (t / tref)).indicator (fun _ ↦ (1 : ℝ)) (Lref⁻¹ • x)
  have hlhs : ρ₀ * C * ((Tbar - Tinf) / tref * ut + (Tbar - Tinf) / Lref * wgrad) =
      (ρ₀ * A * Λ * H * (Tbar - Tinf)) * (ut + (tref / Lref) * wgrad) := by
    calc ρ₀ * C * ((Tbar - Tinf) / tref * ut + (Tbar - Tinf) / Lref * wgrad)
        = (ρ₀ * C / tref) * (Tbar - Tinf) * (ut + (tref / Lref) * wgrad) := by
          field_simp [htref_ne, hLref_ne]
      _ = (ρ₀ * A * Λ * H * (Tbar - Tinf)) * (ut + (tref / Lref) * wgrad) := by rw [hcoeff1]
  have hrhs : k * (Tbar - Tinf) / Lref ^ 2 * divFlux - h * (T x t - Tinf) +
      A * ind * (Λ * (T x t - Tinf)) * ρ₀ * H * Y x t =
      (ρ₀ * A * Λ * H * (Tbar - Tinf)) *
        (divFlux - h / (ρ₀ * A * Λ * H) * u (Lref⁻¹ • x) (t / tref) +
          Yref * u (Lref⁻¹ • x) (t / tref) * v (Lref⁻¹ • x) (t / tref) * ind) := by
    dsimp [T, Y]
    have hdiff_term : k * (Tbar - Tinf) / Lref ^ 2 = ρ₀ * A * Λ * H * (Tbar - Tinf) := by
      calc k * (Tbar - Tinf) / Lref ^ 2 = (k / Lref ^ 2) * (Tbar - Tinf) := by ring
        _ = ρ₀ * A * Λ * H * (Tbar - Tinf) := by rw [hcoeff2]
    rw [hdiff_term]; field_simp [hscale_ne]; ring
  have heqY : Yref / tref * vt = -(A * ind * (Λ * (T x t - Tinf))) * Y x t ↔
      vt = -(C * (Tbar - Tinf) / H) * u (Lref⁻¹ • x) (t / tref) *
        v (Lref⁻¹ • x) (t / tref) * ind := by
    dsimp [T, Y]; have htref_eq : tref = C / (A * Λ * H) := refTime_def C A Λ H
    constructor
    · intro hYeq
      have hscaled := congrArg (fun z ↦ tref / Yref * z) hYeq
      have hLHS : tref / Yref * (Yref / tref * vt) = vt := by field_simp [htref_ne, hYref0]
      have hRHS : tref / Yref *
          (-(A * ind * (Λ * (Tinf + (Tbar - Tinf) * u (Lref⁻¹ • x) (t / tref) - Tinf))) *
            (Yref * v (Lref⁻¹ • x) (t / tref))) =
          -(C * (Tbar - Tinf) / H) * u (Lref⁻¹ • x) (t / tref) *
            v (Lref⁻¹ • x) (t / tref) * ind := by
        rw [htref_eq]; field_simp [hA0, hΛ0, hH0, hYref0]; ring
      rw [hLHS, hRHS] at hscaled; exact hscaled
    · intro hveq; rw [hveq, htref_eq]; field_simp [hC0, hA0, hΛ0, hH0]; ring
  constructor
  · rintro ⟨heq1, heq2⟩; rw [hlhs, hrhs] at heq1
    exact ⟨mul_left_cancel₀ hfac_ne heq1, heqY.mp heq2⟩
  · rintro ⟨heq1, heq2⟩; exact ⟨by rw [hlhs, hrhs, heq1], heqY.mpr heq2⟩

/-- Multi-dimensional chain-rule non-dimensionalization theorem (Equation (7)) with normalized
reference biomass $Y_{\mathrm{ref}} = 1$. -/
theorem dimensionalADREquationND_iff_dimensionlessADRPFPDE_ND
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ₀ C k h Tinf Tbar A Λ H : ℝ} (w : E)
    (hρ : 0 < ρ₀) (hC : 0 < C) (hk : 0 < k) (hA : 0 < A) (hΛ : 0 < Λ) (hH : 0 < H)
    (hT : Tinf < Tbar) (K : ℝ → ℝ) (u v : E → ℝ → ℝ) (x : E) (t : ℝ)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u ((refLength k ρ₀ A Λ H)⁻¹ • x) s)
      (t / refTime C A Λ H))
    (hu_x : ∀ y, DifferentiableAt ℝ (fun z ↦ u z (t / refTime C A Λ H)) y)
    (hflux : DifferentiableAt ℝ
      (fun z ↦ scaledDiffusivity k Tinf Tbar K (u z (t / refTime C A Λ H)) •
        gradient (fun ξ ↦ u ξ (t / refTime C A Λ H)) z)
      ((refLength k ρ₀ A Λ H)⁻¹ • x))
    (hv_t : DifferentiableAt ℝ (fun s ↦ v ((refLength k ρ₀ A Λ H)⁻¹ • x) s)
      (t / refTime C A Λ H)) :
    let tref := refTime C A Λ H; let Lref := refLength k ρ₀ A Λ H
    let T := fun y s ↦ Tinf + (Tbar - Tinf) * u (Lref⁻¹ • y) (s / tref)
    let Y := fun y s ↦ v (Lref⁻¹ • y) (s / tref)
    DimensionalADREquationND ρ₀ C w h Tinf H K (psi2Linear A Λ Tbar Tinf T) T Y x t ↔
      DimensionlessADRPFPDE_ND (scaledWind tref Lref w) (scaledConvection h ρ₀ A Λ H)
        (scaledGamma C Tbar Tinf H) (scaledDiffusivity k Tinf Tbar K) u v
        (Lref⁻¹ • x) (t / tref) := by
  intro tref Lref T Y
  have hmain := dimensionalADREquationND_iff_dimensionlessADRPFPDE_ND_withYref
    (h := h) w hρ hC hk hA hΛ hH one_pos hT K u v x t hu_t hu_x hflux hv_t
  have hYeq : (fun y s ↦ (1 : ℝ) * v (Lref⁻¹ • y) (s / tref)) = Y := by ext y s; simp [Y]
  have h1 : DimensionalADREquationND ρ₀ C w h Tinf H K (psi2Linear A Λ Tbar Tinf T) T Y x t ↔
      DimensionlessADRPFPDE_ND_withYref (scaledWind tref Lref w)
        (scaledConvection h ρ₀ A Λ H) (scaledGamma C Tbar Tinf H) 1
        (scaledDiffusivity k Tinf Tbar K) u v (Lref⁻¹ • x) (t / tref) := by rw [← hYeq]; exact hmain
  refine h1.trans ?_; rw [dimensionlessADRPFPDE_ND_withYref_iff, dimensionlessADRPFPDE_ND_iff]; simp

/-- One-dimensional chain-rule non-dimensionalization theorem with arbitrary positive biomass
reference scale $Y_{\mathrm{ref}} > 0$. -/
theorem dimensionalADREquation_iff_dimensionlessADRPFPDE_withYref
    {ρ₀ C k w h Tinf Tbar A Λ H Yref : ℝ}
    (hρ : 0 < ρ₀) (hC : 0 < C) (hk : 0 < k) (hA : 0 < A) (hΛ : 0 < Λ) (hH : 0 < H)
    (hYref : 0 < Yref) (hT : Tinf < Tbar) (K : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u (x / refLength k ρ₀ A Λ H) s) (t / refTime C A Λ H))
    (hu_x : ∀ y, DifferentiableAt ℝ (fun z ↦ u z (t / refTime C A Λ H)) y)
    (hflux : DifferentiableAt ℝ
      (fun z ↦ scaledDiffusivity k Tinf Tbar K (u z (t / refTime C A Λ H)) *
        deriv (fun ξ ↦ u ξ (t / refTime C A Λ H)) z) (x / refLength k ρ₀ A Λ H))
    (hv_t : DifferentiableAt ℝ (fun s ↦ v (x / refLength k ρ₀ A Λ H) s) (t / refTime C A Λ H)) :
    let tref := refTime C A Λ H; let Lref := refLength k ρ₀ A Λ H
    let T := fun y s ↦ Tinf + (Tbar - Tinf) * u (y / Lref) (s / tref)
    let Y := fun y s ↦ Yref * v (y / Lref) (s / tref)
    DimensionalADREquation ρ₀ C w h Tinf H K (psi2Linear A Λ Tbar Tinf T) T Y x t ↔
      DimensionlessADRPFPDE_withYref (scaledWind tref Lref w) (scaledConvection h ρ₀ A Λ H)
        (scaledGamma C Tbar Tinf H) Yref (scaledDiffusivity k Tinf Tbar K) u v
        (x / Lref) (t / tref) := by
  intro tref Lref T Y
  have hflux_nd : DifferentiableAt ℝ
      (fun z ↦ scaledDiffusivity k Tinf Tbar K (u z (t / refTime C A Λ H)) •
        gradient (fun ξ ↦ u ξ (t / refTime C A Λ H)) z) ((refLength k ρ₀ A Λ H)⁻¹ • x) := by
    have hfun : (fun z ↦ scaledDiffusivity k Tinf Tbar K (u z (t / refTime C A Λ H)) •
        gradient (fun ξ ↦ u ξ (t / refTime C A Λ H)) z) =
        fun z ↦ scaledDiffusivity k Tinf Tbar K (u z (t / refTime C A Λ H)) *
          deriv (fun ξ ↦ u ξ (t / refTime C A Λ H)) z := by
      ext z; simp [gradient_real_eq_deriv, smul_eq_mul]
    rw [hfun, smul_eq_mul, inv_mul_eq_div]; exact hflux
  have hnd := dimensionalADREquationND_iff_dimensionlessADRPFPDE_ND_withYref
    (E := ℝ) (h := h) w hρ hC hk hA hΛ hH hYref hT K u v x t
    (by simpa [smul_eq_mul, inv_mul_eq_div] using hu_t) hu_x hflux_nd
    (by simpa [smul_eq_mul, inv_mul_eq_div] using hv_t)
  have hTeq : (fun y s ↦ Tinf + (Tbar - Tinf) * u (Lref⁻¹ • y) (s / tref)) = T := by
    ext y s; simp [T, smul_eq_mul, inv_mul_eq_div]
  have hYeq : (fun y s ↦ Yref * v (Lref⁻¹ • y) (s / tref)) = Y := by
    ext y s; simp [Y, smul_eq_mul, inv_mul_eq_div]
  have hxdiv : Lref⁻¹ • x = x / Lref := by rw [smul_eq_mul, inv_mul_eq_div]
  have hnd' : DimensionalADREquationND ρ₀ C w h Tinf H K (psi2Linear A Λ Tbar Tinf T) T Y x t ↔
      DimensionlessADRPFPDE_ND_withYref (scaledWind tref Lref w)
        (scaledConvection h ρ₀ A Λ H) (scaledGamma C Tbar Tinf H) Yref
        (scaledDiffusivity k Tinf Tbar K) u v (x / Lref) (t / tref) := by
    rw [← hTeq, ← hYeq, ← hxdiv]; exact hnd
  rwa [dimensionalADREquationND_eq_oneD, dimensionlessADRPFPDE_ND_withYref_eq_oneD] at hnd'

/-- One-dimensional chain-rule non-dimensionalization theorem (Equation (7)) with normalized
reference biomass $Y_{\mathrm{ref}} = 1$. -/
theorem dimensionalADREquation_iff_dimensionlessADRPFPDE
    {ρ₀ C k w h Tinf Tbar A Λ H : ℝ}
    (hρ : 0 < ρ₀) (hC : 0 < C) (hk : 0 < k) (hA : 0 < A) (hΛ : 0 < Λ) (hH : 0 < H)
    (hT : Tinf < Tbar) (K : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u (x / refLength k ρ₀ A Λ H) s) (t / refTime C A Λ H))
    (hu_x : ∀ y, DifferentiableAt ℝ (fun z ↦ u z (t / refTime C A Λ H)) y)
    (hflux : DifferentiableAt ℝ
      (fun z ↦ scaledDiffusivity k Tinf Tbar K (u z (t / refTime C A Λ H)) *
        deriv (fun ξ ↦ u ξ (t / refTime C A Λ H)) z) (x / refLength k ρ₀ A Λ H))
    (hv_t : DifferentiableAt ℝ (fun s ↦ v (x / refLength k ρ₀ A Λ H) s) (t / refTime C A Λ H)) :
    let tref := refTime C A Λ H; let Lref := refLength k ρ₀ A Λ H
    let T := fun y s ↦ Tinf + (Tbar - Tinf) * u (y / Lref) (s / tref)
    let Y := fun y s ↦ v (y / Lref) (s / tref)
    DimensionalADREquation ρ₀ C w h Tinf H K (psi2Linear A Λ Tbar Tinf T) T Y x t ↔
      DimensionlessADRPFPDE (scaledWind tref Lref w) (scaledConvection h ρ₀ A Λ H)
        (scaledGamma C Tbar Tinf H) (scaledDiffusivity k Tinf Tbar K) u v
        (x / Lref) (t / tref) := by
  intro tref Lref T Y
  have hmain := dimensionalADREquation_iff_dimensionlessADRPFPDE_withYref
    (w := w) (h := h) hρ hC hk hA hΛ hH one_pos hT K u v x t hu_t hu_x hflux hv_t
  have hYeq : (fun y s ↦ (1 : ℝ) * v (y / Lref) (s / tref)) = Y := by ext y s; simp [Y]
  have h1 : DimensionalADREquation ρ₀ C w h Tinf H K (psi2Linear A Λ Tbar Tinf T) T Y x t ↔
      DimensionlessADRPFPDE_withYref (scaledWind tref Lref w)
        (scaledConvection h ρ₀ A Λ H) (scaledGamma C Tbar Tinf H) 1
        (scaledDiffusivity k Tinf Tbar K) u v (x / Lref) (t / tref) := by rw [← hYeq]; exact hmain
  refine h1.trans ?_; rw [dimensionlessADRPFPDE_withYref_iff, dimensionlessADRPFPDE_iff]; simp

/-- Counterexample demonstrating that when $Y_{\mathrm{ref}} \ne 1$ (here $Y_{\mathrm{ref}} = 2$),
Equation (1) holds under the scaling of Equations (5)–(6) with all standing positivity hypotheses
($\rho_0, C, k, h, A, \Lambda, H, Y_{\mathrm{ref}}, T, Y > 0$, $T_\infty < \bar{T}$, $w \ge 0$),
while Equation (7) with reaction coefficient $1$ fails. -/
theorem yref_ne_one_counterexample :
    let ρ₀ : ℝ := 1; let C : ℝ := 1; let k : ℝ := 1; let w : ℝ := 0; let h : ℝ := 1
    let Tinf : ℝ := 1; let Tbar : ℝ := 2; let A : ℝ := 1; let Λ : ℝ := 1; let H : ℝ := 1
    let Yref : ℝ := 2; let tref := refTime C A Λ H; let Lref := refLength k ρ₀ A Λ H
    let u : ℝ → ℝ → ℝ := fun _ s ↦ 1 + s; let v : ℝ → ℝ → ℝ := fun _ s ↦ 1 - s
    let T := fun y s ↦ Tinf + (Tbar - Tinf) * u (y / Lref) (s / tref)
    let Y := fun y s ↦ Yref * v (y / Lref) (s / tref)
    0 < h ∧ Tinf < Tbar ∧ 0 < T 0 0 ∧ 0 < Y 0 0 ∧ Yref ≠ 1 ∧
      DimensionalADREquation ρ₀ C w h Tinf H (fun _ ↦ 1) (psi2Linear A Λ Tbar Tinf T) T Y 0 0 ∧
      ¬ DimensionlessADRPFPDE (scaledWind tref Lref w) (scaledConvection h ρ₀ A Λ H)
          (scaledGamma C Tbar Tinf H) (scaledDiffusivity k Tinf Tbar (fun _ ↦ 1)) u v
          (0 / Lref) (0 / tref) := by
  intro ρ₀ C k w h Tinf Tbar A Λ H Yref tref Lref u v T Y
  have htref1 : tref = 1 := by dsimp [tref]; rw [refTime_def]; norm_num
  have hTeq : T = fun _ s ↦ 2 + s := by ext y s; dsimp [T, u, Tinf, Tbar]; rw [htref1]; ring
  have hYeq : Y = fun _ s ↦ 2 * (1 - s) := by ext y s; dsimp [Y, v, Yref]; rw [htref1]; ring
  have hmemT : (0 : ℝ) ∈ ignitedSet 2 T 0 :=
    (mem_ignitedSet_iff 2 T 0 0).mpr ⟨0, ⟨le_rfl, le_rfl⟩, by rw [hTeq]; norm_num⟩
  have hmemU : (0 : ℝ) ∈ dimensionlessIgnitedSet u 0 :=
    (mem_dimensionlessIgnitedSet_iff u 0 0).mpr ⟨0, ⟨le_rfl, le_rfl⟩, by dsimp [u]; norm_num⟩
  refine ⟨by norm_num, by norm_num, by rw [hTeq]; norm_num, by rw [hYeq]; norm_num,
    by norm_num, ?_, ?_⟩
  · rw [dimensionalADREquation_iff, hTeq, hYeq, psi2Linear_def, linearArrhenius_def]
    have hpsi : (ignitedSet (2 : ℝ) (fun (_ : ℝ) (s : ℝ) ↦ (2 : ℝ) + s) 0).indicator
        (fun _ ↦ (1 : ℝ)) (0 : ℝ) = 1 :=
      Set.indicator_of_mem (by rw [← hTeq]; exact hmemT) _
    have hderivT_t : deriv (fun s : ℝ ↦ (2 : ℝ) + s) 0 = 1 := by
      have hd : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) + s) (0 + 1) 0 :=
        (hasDerivAt_const 0 (2 : ℝ)).add (hasDerivAt_id 0)
      rw [hd.deriv]; ring
    have hderivY_t : deriv (fun s : ℝ ↦ (2 : ℝ) * (1 - s)) 0 = -2 := by
      have hd : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) * (1 - s)) (2 * (0 - 1)) 0 :=
        ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).const_mul 2
      rw [hd.deriv]; ring
    simp only [ρ₀, C, w, h, Tinf, Tbar, A, Λ, H]
    rw [hderivT_t, hderivY_t,
      show (fun (_ : ℝ) ↦ (2 : ℝ) + 0) = fun (_ : ℝ) ↦ (2 : ℝ) from by ext; ring]
    simp only [deriv_const, mul_zero]; rw [hpsi]; norm_num
  · rw [dimensionlessADRPFPDE_iff, scaledWind_def, scaledConvection_def, scaledGamma_def]
    intro ⟨h1, _⟩; rw [zero_div, zero_div] at h1
    have hind : (dimensionlessIgnitedSet u 0).indicator (fun _ ↦ (1 : ℝ)) (0 : ℝ) = 1 :=
      Set.indicator_of_mem hmemU _
    have hdu_t : deriv (fun s ↦ u 0 s) 0 = 1 := by
      have hd : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + s) (0 + 1) 0 :=
        (hasDerivAt_const 0 (1 : ℝ)).add (hasDerivAt_id 0)
      rw [show (fun s ↦ u 0 s) = fun s : ℝ ↦ 1 + s from rfl, hd.deriv]; ring
    simp only [ρ₀, k, w, h, Tinf, Tbar, A, Λ, H] at h1
    rw [hind, hdu_t, show (fun y ↦ u y 0) = fun _ ↦ 1 from by ext y; simp [u]] at h1
    simp [deriv_const, u, v] at h1

/-! ### Benchmark parameter evaluations -/

/-- Benchmark dimensionless heat-capacity ratio $\gamma = 1/40 = 0.025$ (`draft.tex:450`). -/
theorem benchmark_scaledGamma_val : scaledGamma 1 400 300 4000 = (1 : ℝ) / 40 := by
  rw [scaledGamma_def]; norm_num

end Papers.arxiv_2401_17468
