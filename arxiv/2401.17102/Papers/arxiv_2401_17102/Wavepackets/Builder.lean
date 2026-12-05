module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueke Pu, Wenli Zhou, Dongfen Bian, "Linear
   stability analysis of the Couette flow for the 2D Euler-Poisson system", arXiv:2401.17102,
   https://arxiv.org/abs/2401.17102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.17102/README.md.
-/

public import Papers.arxiv_2401_17102.Wavepackets.Synth
public import Papers.arxiv_2401_17102.SobolevBridge.Algebra

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Mode-1 Wavepacket Builder Core and Standard Frequency Bump

This module constructs the canonical $C^\infty$ compactly supported frequency bump `stdFreqBump` on
`ℝ` and the shared mode-`±1` wavepacket profile builder `buildMode1WavepacketProfiles` mapping $C^2$
compactly supported initial Fourier profiles `(η₀, ψ₀, ω₀)` to full linearized space-time fields on
`PeriodicStrip` solving the linearized Euler–Poisson continuity, momentum, and Poisson equations.

## Main declarations

* `Papers.«arxiv-2401.17102».stdFreqBumpStruct`,
  `Papers.«arxiv-2401.17102».stdFreqBump`,
  `Papers.«arxiv-2401.17102».contDiff_stdFreqBump`,
  `Papers.«arxiv-2401.17102».stdFreqBump_nonneg`,
  `Papers.«arxiv-2401.17102».stdFreqBump_zero`,
  `Papers.«arxiv-2401.17102».stdFreqBump_eq_zero_of_one_le`,
  `Papers.«arxiv-2401.17102».stdFreqBump_eq_zero_of_two_le`:
  smooth compactly supported frequency bump on `ℝ`.
* `Papers.«arxiv-2401.17102».buildMode1WavepacketProfiles`,
  `Papers.«arxiv-2401.17102».wp_eq_eta`,
  `Papers.«arxiv-2401.17102».wp_eq_ux_uy`,
  `Papers.«arxiv-2401.17102».wp_stripDiv_eq`,
  `Papers.«arxiv-2401.17102».wp_stripCurl_eq`,
  `Papers.«arxiv-2401.17102».wp_eq_phi_linear`:
  shared mode-`±1` wavepacket profile constructor and PDE verification lemmas.

## Source correspondence

* Section 1 (`\label{se:1}`), eqs. `\eqref{fl:ndu}`–`\eqref{fl:phi}`,
  `\eqref{eepfl:ndu}`–`\eqref{eepfl:phi}`, and Sections 3–4 (`\label{se:3}`, `\label{se:4}`)
  ↔ `buildMode1WavepacketProfiles`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology ContDiff Interval InnerProductSpace

/-! ### Standard Smooth Frequency Bump -/

section StdFreqBump

/-- Underlying `ContDiffBump 0` structure with inner radius `1 / 2` and outer radius `1`. -/
def stdFreqBumpStruct : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Canonical smooth compactly-supported bump function on `ℝ` equal to `1` on `[-1/2, 1/2]`
and vanishing for `1 ≤ |ξ|`. -/
def stdFreqBump (ξ : ℝ) : ℝ :=
  stdFreqBumpStruct ξ

/-- Definitional unfolding of `stdFreqBump`. -/
theorem stdFreqBump_def : stdFreqBump = fun ξ ↦ stdFreqBumpStruct ξ := by rfl

/-- Pointwise evaluation of `stdFreqBump`. -/
@[simp, grind =]
theorem stdFreqBump_apply (ξ : ℝ) : stdFreqBump ξ = stdFreqBumpStruct ξ := by rfl

/-- Smoothness (`C^∞`) of `stdFreqBump`. -/
theorem contDiff_stdFreqBump : ContDiff ℝ (⊤ : ℕ∞) stdFreqBump :=
  stdFreqBumpStruct.contDiff

/-- Nonnegativity of `stdFreqBump`. -/
theorem stdFreqBump_nonneg (ξ : ℝ) : 0 ≤ stdFreqBump ξ :=
  stdFreqBumpStruct.nonneg

/-- Value `stdFreqBump 0 = 1`. -/
theorem stdFreqBump_zero : stdFreqBump 0 = 1 :=
  stdFreqBumpStruct.one_of_mem_closedBall (Metric.mem_closedBall_self stdFreqBumpStruct.rIn_pos.le)

/-- Compact support cutoff: `stdFreqBump ξ = 0` whenever `1 ≤ |ξ|`. -/
theorem stdFreqBump_eq_zero_of_one_le {ξ : ℝ} (hξ : 1 ≤ |ξ|) : stdFreqBump ξ = 0 := by
  by_contra hne
  have hmem : ξ ∈ Function.support stdFreqBumpStruct := hne
  rw [stdFreqBumpStruct.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  change |ξ| < 1 at hmem
  linarith

/-- Compact support cutoff for `2 ≤ |ξ|`. -/
theorem stdFreqBump_eq_zero_of_two_le {ξ : ℝ} (hξ : 2 ≤ |ξ|) : stdFreqBump ξ = 0 :=
  stdFreqBump_eq_zero_of_one_le (by linarith)

end StdFreqBump

/-! ### Shared Mode-1 Wavepacket Algebra, Calculus, and Space-Time Builder -/

section WavepacketBuilder

private lemma contDiff_ofReal_wp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ (f x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

private lemma hasDerivAt_fst_line_wp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : ContDiff ℝ 1 F) (a b : ℝ) :
    HasDerivAt (fun s ↦ F (s, b)) (fderiv ℝ F (a, b) (1, 0)) a := by
  have hγ : HasDerivAt (fun s : ℝ ↦ (s, b)) (1, 0) a :=
    ((hasDerivAt_id a).hasFDerivAt.prodMk
      (hasDerivAt_const a b).hasFDerivAt).hasDerivAt.congr_deriv (by ext <;> simp)
  exact (hF.differentiable_one (a, b)).hasFDerivAt.comp_hasDerivAt a hγ

private lemma contDiff_two_stripAlpha_rpow (r : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ stripAlpha q.1 1 q.2 ^ r) :=
  (contDiff_stripAlpha_prod 1).rpow contDiff_const
    (fun q ↦ (stripAlpha_pos q.1 (by decide : (1 : ℤ) ≠ 0) q.2).ne')

private lemma hasDerivAt_stripAlpha_rpow_one (r t ξ : ℝ) :
    HasDerivAt (fun τ ↦ stripAlpha τ 1 ξ ^ r)
      (r * stripAlpha t 1 ξ ^ (r - 1) * (-2 * (ξ - t))) t := by
  have hα := hasDerivAt_stripAlpha t 1 ξ
  have hpos := stripAlpha_pos t (by decide : (1 : ℤ) ≠ 0) ξ
  refine (hα.rpow_const (Or.inl hpos.ne')).congr_deriv ?_
  simp only [Int.cast_one, one_mul]
  ring

private lemma synthMode1_eq_of_pt {G₁ G₂ : ℝ × ℝ → ℂ} (hpt : ∀ r : ℝ × ℝ, G₁ r = G₂ r)
    (t : ℝ) (q : PeriodicStrip) :
    synthMode1 G₁ t q = synthMode1 G₂ t q := by
  rw [show G₁ = G₂ from funext hpt]

private lemma synthMode1_add_eq {G₁ G₂ G₃ : ℝ × ℝ → ℂ}
    (h₁ : Continuous G₁) (h₂ : Continuous G₂) (hpt : ∀ r : ℝ × ℝ, G₁ r + G₂ r = G₃ r)
    (t : ℝ) (q : PeriodicStrip) :
    synthMode1 G₁ t q + synthMode1 G₂ t q = synthMode1 G₃ t q := by
  rw [← synthMode1_add h₁ h₂ t q, synthMode1_eq_of_pt hpt t q]

private lemma synthMode1_sub_eq {G₁ G₂ G₃ : ℝ × ℝ → ℂ}
    (h₁ : Continuous G₁) (h₂ : Continuous G₂) (hpt : ∀ r : ℝ × ℝ, G₁ r - G₂ r = G₃ r)
    (t : ℝ) (q : PeriodicStrip) :
    synthMode1 G₁ t q - synthMode1 G₂ t q = synthMode1 G₃ t q := by
  rw [← synthMode1_sub h₁ h₂ t q, synthMode1_eq_of_pt hpt t q]

private lemma synthMode1_add_add_eq {G₁ G₂ G₃ G₄ : ℝ × ℝ → ℂ}
    (h₁ : Continuous G₁) (h₂ : Continuous G₂) (h₃ : Continuous G₃)
    (hpt : ∀ r : ℝ × ℝ, G₁ r + G₂ r + G₃ r = G₄ r) (t : ℝ) (q : PeriodicStrip) :
    synthMode1 G₁ t q + synthMode1 G₂ t q + synthMode1 G₃ t q = synthMode1 G₄ t q := by
  rw [← synthMode1_add h₁ h₂ t q,
    ← synthMode1_add (G₁ := fun r ↦ G₁ r + G₂ r) (h₁.add h₂) h₃ t q,
    synthMode1_eq_of_pt hpt t q]

private lemma solve_shear_vel_eqs {α β : ℝ} (hα : 1 ≤ α) (hα_eq : α = 1 + β ^ 2)
    {f g x y : ℂ} (h1 : Complex.I * x + Complex.I * (β : ℂ) * y = f)
    (h2 : Complex.I * y - Complex.I * (β : ℂ) * x = g) :
    x = (-Complex.I * f + Complex.I * (β : ℂ) * g) / (α : ℂ) ∧
      y = (-Complex.I * (β : ℂ) * f - Complex.I * g) / (α : ℂ) := by
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hαC : (α : ℂ) = 1 + (β : ℂ) ^ 2 := by exact_mod_cast hα_eq
  have h1' : -Complex.I * f = x + (β : ℂ) * y := by
    rw [← h1]
    calc -Complex.I * (Complex.I * x + Complex.I * (β : ℂ) * y)
        = -(Complex.I * Complex.I) * (x + (β : ℂ) * y) := by ring
      _ = x + (β : ℂ) * y := by rw [hI2]; ring
  have h2' : -Complex.I * g = y - (β : ℂ) * x := by
    rw [← h2]
    calc -Complex.I * (Complex.I * y - Complex.I * (β : ℂ) * x)
        = -(Complex.I * Complex.I) * (y - (β : ℂ) * x) := by ring
      _ = y - (β : ℂ) * x := by rw [hI2]; ring
  constructor
  · apply (eq_div_iff hα_ne).2
    rw [hαC]
    calc x * (1 + (β : ℂ) ^ 2)
        = (x + (β : ℂ) * y) - (β : ℂ) * (y - (β : ℂ) * x) := by ring
      _ = -Complex.I * f - (β : ℂ) * (-Complex.I * g) := by rw [h1', h2']
      _ = -Complex.I * f + Complex.I * (β : ℂ) * g := by ring
  · apply (eq_div_iff hα_ne).2
    rw [hαC]
    calc y * (1 + (β : ℂ) ^ 2)
        = (β : ℂ) * (x + (β : ℂ) * y) + (y - (β : ℂ) * x) := by ring
      _ = (β : ℂ) * (-Complex.I * f) + (-Complex.I * g) := by rw [h1', h2']
      _ = -Complex.I * (β : ℂ) * f - Complex.I * g := by ring

private lemma shear_vel_profile_eqs {t ξ : ℝ} {gψ gω : ℂ} :
    let α := stripAlpha t 1 ξ
    let β := ξ - t
    let ux := (-Complex.I * gψ + Complex.I * (β : ℂ) * gω) / (α : ℂ)
    let uy := (-Complex.I * (β : ℂ) * gψ - Complex.I * gω) / (α : ℂ)
    Complex.I * ux + Complex.I * (β : ℂ) * uy = gψ ∧
      Complex.I * uy - Complex.I * (β : ℂ) * ux = gω := by
  intro α β ux uy
  have hα_pos : 0 < α := stripAlpha_pos t (by decide : (1 : ℤ) ≠ 0) ξ
  have hα_ne : (α : ℂ) ≠ 0 := by exact_mod_cast hα_pos.ne'
  have hα_eq : (α : ℂ) = 1 + (β : ℂ) ^ 2 := by
    simp only [α, β, stripAlpha_apply, Int.cast_one, one_pow, one_mul]
    push_cast; ring
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  dsimp only [ux, uy]
  constructor
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hα_ne, hα_eq]
    calc Complex.I * (-Complex.I * gψ + Complex.I * (β : ℂ) * gω) +
          Complex.I * (β : ℂ) * (-Complex.I * (β : ℂ) * gψ - Complex.I * gω)
        = -(Complex.I * Complex.I) * (1 + (β : ℂ) ^ 2) * gψ := by ring
      _ = gψ * (1 + (β : ℂ) ^ 2) := by rw [hI2]; ring
  · rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff hα_ne, hα_eq]
    calc Complex.I * (-Complex.I * (β : ℂ) * gψ - Complex.I * gω) -
          Complex.I * (β : ℂ) * (-Complex.I * gψ + Complex.I * (β : ℂ) * gω)
        = -(Complex.I * Complex.I) * (1 + (β : ℂ) ^ 2) * gω := by ring
      _ = gω * (1 + (β : ℂ) ^ 2) := by rw [hI2]; ring

private lemma shear_vel_deriv_from_div_curl {Gux Guy Gux_t Guy_t Gψ Gω Gψ_t Gω_t : ℝ × ℝ → ℂ}
    (hGψ_t : ∀ t ξ, HasDerivAt (fun τ ↦ Gψ (τ, ξ)) (Gψ_t (t, ξ)) t)
    (hGω_t : ∀ t ξ, HasDerivAt (fun τ ↦ Gω (τ, ξ)) (Gω_t (t, ξ)) t)
    (hGux_t : ∀ t ξ, HasDerivAt (fun τ ↦ Gux (τ, ξ)) (Gux_t (t, ξ)) t)
    (hGuy_t : ∀ t ξ, HasDerivAt (fun τ ↦ Guy (τ, ξ)) (Guy_t (t, ξ)) t)
    (hrel_ψ : ∀ t ξ,
      Complex.I * Gux (t, ξ) + Complex.I * ((ξ - t : ℝ) : ℂ) * Guy (t, ξ) = Gψ (t, ξ))
    (hrel_ω : ∀ t ξ,
      Complex.I * Guy (t, ξ) - Complex.I * ((ξ - t : ℝ) : ℂ) * Gux (t, ξ) = Gω (t, ξ))
    (cEta cPhi : ℝ) (Gη Gφ : ℝ × ℝ → ℂ)
    (hψ_eq : ∀ t ξ, Gψ_t (t, ξ) = -2 * Complex.I * Guy (t, ξ) +
      ((cEta : ℂ) * Gη (t, ξ) + (cPhi : ℂ) * Gφ (t, ξ)) * (stripAlpha t 1 ξ : ℂ))
    (hω_eq : ∀ t ξ, Gω_t (t, ξ) = Gψ (t, ξ))
    (t ξ : ℝ) :
    (Gux_t (t, ξ) + Guy (t, ξ) + (cEta : ℂ) * Complex.I * Gη (t, ξ) +
        (cPhi : ℂ) * Complex.I * Gφ (t, ξ) = 0) ∧
      (Guy_t (t, ξ) + (cEta : ℂ) * Complex.I * ((ξ - t : ℝ) : ℂ) * Gη (t, ξ) +
        (cPhi : ℂ) * Complex.I * ((ξ - t : ℝ) : ℂ) * Gφ (t, ξ) = 0) := by
  have hβ_d : HasDerivAt (fun τ : ℝ ↦ ((ξ - τ : ℝ) : ℂ)) (-1 : ℂ) t :=
    ((hasDerivAt_id t).const_sub ξ).ofReal_comp.congr_deriv (by norm_cast)
  have hd_ψ : HasDerivAt
      (fun τ ↦ Complex.I * Gux (τ, ξ) + Complex.I * ((ξ - τ : ℝ) : ℂ) * Guy (τ, ξ))
      (Complex.I * Gux_t (t, ξ) + (-Complex.I * Guy (t, ξ) +
        Complex.I * ((ξ - t : ℝ) : ℂ) * Guy_t (t, ξ))) t := by
    have h1 : HasDerivAt (fun τ ↦ Complex.I * Gux (τ, ξ)) (Complex.I * Gux_t (t, ξ)) t :=
      (hGux_t t ξ).const_mul Complex.I
    have h2 : HasDerivAt (fun τ ↦ Complex.I * ((ξ - τ : ℝ) : ℂ) * Guy (τ, ξ))
        (-Complex.I * Guy (t, ξ) + Complex.I * ((ξ - t : ℝ) : ℂ) * Guy_t (t, ξ)) t :=
      ((hβ_d.const_mul Complex.I).mul (hGuy_t t ξ)).congr_deriv (by ring)
    exact h1.add h2
  have hd_ω : HasDerivAt
      (fun τ ↦ Complex.I * Guy (τ, ξ) - Complex.I * ((ξ - τ : ℝ) : ℂ) * Gux (τ, ξ))
      (Complex.I * Guy_t (t, ξ) - (-Complex.I * Gux (t, ξ) +
        Complex.I * ((ξ - t : ℝ) : ℂ) * Gux_t (t, ξ))) t := by
    have h1 : HasDerivAt (fun τ ↦ Complex.I * Guy (τ, ξ)) (Complex.I * Guy_t (t, ξ)) t :=
      (hGuy_t t ξ).const_mul Complex.I
    have h2 : HasDerivAt (fun τ ↦ Complex.I * ((ξ - τ : ℝ) : ℂ) * Gux (τ, ξ))
        (-Complex.I * Gux (t, ξ) + Complex.I * ((ξ - t : ℝ) : ℂ) * Gux_t (t, ξ)) t :=
      ((hβ_d.const_mul Complex.I).mul (hGux_t t ξ)).congr_deriv (by ring)
    exact h1.sub h2
  have heq_ψ : (fun τ ↦ Complex.I * Gux (τ, ξ) + Complex.I * ((ξ - τ : ℝ) : ℂ) * Guy (τ, ξ)) =
      fun τ ↦ Gψ (τ, ξ) := funext fun τ ↦ hrel_ψ τ ξ
  have heq_ω : (fun τ ↦ Complex.I * Guy (τ, ξ) - Complex.I * ((ξ - τ : ℝ) : ℂ) * Gux (τ, ξ)) =
      fun τ ↦ Gω (τ, ξ) := funext fun τ ↦ hrel_ω τ ξ
  rw [heq_ψ] at hd_ψ
  rw [heq_ω] at hd_ω
  have h1 := (hd_ψ.unique (hGψ_t t ξ)).trans (hψ_eq t ξ)
  have h2 := (hd_ω.unique (hGω_t t ξ)).trans (hω_eq t ξ)
  set β : ℝ := ξ - t
  set α : ℝ := stripAlpha t 1 ξ
  have hα_ge : 1 ≤ α := stripAlpha_ge_one t (by decide : (1 : ℤ) ≠ 0) ξ
  have hα_eq : α = 1 + β ^ 2 := by
    simp only [α, β, stripAlpha_apply, Int.cast_one, one_pow, one_mul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hαC : (α : ℂ) = 1 + (β : ℂ) ^ 2 := by exact_mod_cast hα_eq
  set R1 := Gux_t (t, ξ) + Guy (t, ξ) + (cEta : ℂ) * Complex.I * Gη (t, ξ) +
    (cPhi : ℂ) * Complex.I * Gφ (t, ξ)
  set R2 := Guy_t (t, ξ) + (cEta : ℂ) * Complex.I * (β : ℂ) * Gη (t, ξ) +
    (cPhi : ℂ) * Complex.I * (β : ℂ) * Gφ (t, ξ)
  have hs1 : Complex.I * R1 + Complex.I * (β : ℂ) * R2 = 0 := by
    dsimp only [R1, R2]
    calc Complex.I * (Gux_t (t, ξ) + Guy (t, ξ) + (cEta : ℂ) * Complex.I * Gη (t, ξ) +
            (cPhi : ℂ) * Complex.I * Gφ (t, ξ)) +
          Complex.I * (β : ℂ) * (Guy_t (t, ξ) + (cEta : ℂ) * Complex.I * (β : ℂ) * Gη (t, ξ) +
            (cPhi : ℂ) * Complex.I * (β : ℂ) * Gφ (t, ξ))
        = (Complex.I * Gux_t (t, ξ) + (-Complex.I * Guy (t, ξ) +
              Complex.I * (β : ℂ) * Guy_t (t, ξ)) + 2 * Complex.I * Guy (t, ξ)) +
            (Complex.I * Complex.I) * ((cEta : ℂ) * Gη (t, ξ) + (cPhi : ℂ) * Gφ (t, ξ)) *
              (1 + (β : ℂ) ^ 2) := by ring
      _ = ((cEta : ℂ) * Gη (t, ξ) + (cPhi : ℂ) * Gφ (t, ξ)) * (α : ℂ) +
            (-1) * ((cEta : ℂ) * Gη (t, ξ) + (cPhi : ℂ) * Gφ (t, ξ)) * (α : ℂ) := by
          rw [h1, hI2, ← hαC]; ring
      _ = 0 := by ring
  have hs2 : Complex.I * R2 - Complex.I * (β : ℂ) * R1 = 0 := by
    dsimp only [R1, R2]
    have hrel_ψ_t := hrel_ψ t ξ
    change Complex.I * Gux (t, ξ) + Complex.I * (β : ℂ) * Guy (t, ξ) = Gψ (t, ξ) at hrel_ψ_t
    calc Complex.I * (Guy_t (t, ξ) + (cEta : ℂ) * Complex.I * (β : ℂ) * Gη (t, ξ) +
            (cPhi : ℂ) * Complex.I * (β : ℂ) * Gφ (t, ξ)) -
          Complex.I * (β : ℂ) * (Gux_t (t, ξ) + Guy (t, ξ) +
            (cEta : ℂ) * Complex.I * Gη (t, ξ) + (cPhi : ℂ) * Complex.I * Gφ (t, ξ))
        = (Complex.I * Guy_t (t, ξ) - (-Complex.I * Gux (t, ξ) +
              Complex.I * (β : ℂ) * Gux_t (t, ξ))) -
            (Complex.I * Gux (t, ξ) + Complex.I * (β : ℂ) * Guy (t, ξ)) := by ring
      _ = Gψ (t, ξ) - Gψ (t, ξ) := by rw [h2, hrel_ψ_t]
      _ = 0 := sub_self _
  have hsol := solve_shear_vel_eqs hα_ge hα_eq hs1 hs2
  rcases hsol with ⟨hx0, hy0⟩
  simp only [mul_zero, add_zero, sub_zero, zero_div] at hx0 hy0
  exact ⟨hx0, hy0⟩

private lemma hasDerivAt_duhamel_symm {h m p : ℝ → ℝ}
    (hh_c : Continuous h) (hm_c : Continuous m) (hp_c : Continuous p)
    (a₀ : ℂ × ℂ) (f₀ : ℂ) (F : ℝ → ℂ × ℂ) (hF_c : Continuous F) :
    let A : ℝ → ℂ × ℂ := fun τ ↦
      symmPropagator h m p τ 0 a₀ + f₀ • ∫ s in (0 : ℝ)..τ, symmPropagator h m p τ s (F s)
    ∀ t : ℝ, HasDerivAt A (symmGeneratorCLM h m p t (A t) + f₀ • F t) t := by
  intro A t
  have hgen := continuous_symmGeneratorCLM hh_c hm_c hp_c
  have hF_smul_c : Continuous (fun s ↦ f₀ • F s) :=
    (continuous_const : Continuous fun _ : ℝ ↦ f₀).smul hF_c
  have hraw := TauCeti.hasDerivAt_linearPropagator_apply_add_integral hgen hF_smul_c 0 a₀ t
  have hA_eq : A = fun τ ↦
      TauCeti.linearPropagator (symmGeneratorCLM h m p) τ 0 a₀ +
        ∫ s in (0 : ℝ)..τ, TauCeti.linearPropagator (symmGeneratorCLM h m p) τ s (f₀ • F s) := by
    funext τ
    have hint_i : IntervalIntegrable
        (fun s ↦ symmPropagator h m p τ s (F s)) volume 0 τ :=
      (((continuous_symmPropagator hh_c hm_c hp_c).comp
        (continuous_const.prodMk continuous_id)).clm_apply hF_c).intervalIntegrable 0 τ
    dsimp only [A]
    rw [symmPropagator_def, ← intervalIntegral_symmPropagator_smul_complex h m p hh_c hm_c hp_c
      τ 0 τ f₀ hint_i]
    simp_rw [symmPropagator_def]
  rw [hA_eq]
  exact hraw

private lemma symm_to_eta_psi_deriv {c cEta cPhi : ℝ} (hc : 0 < c)
    {h m pfn : ℝ → ℝ} {A A_t : ℝ → ℂ × ℂ} {f₀ : ℂ} {φ : ℝ → ℂ} (ξ : ℝ)
    (hA_d : ∀ t, HasDerivAt A (A_t t) t)
    (hA_ode : ∀ t, A_t t = symmGeneratorCLM h m pfn t (A t) + f₀ • ionForcingVec 1 ξ t)
    (hh_eq : ∀ t, h t = ionH 1 ξ t)
    (hm_eq : ∀ t, m t = Real.sqrt c * Real.sqrt (stripAlpha t 1 ξ))
    (hp_eq : ∀ t, (pfn t : ℂ) * (A t).1 =
      ((stripAlpha t 1 ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
        ((2 / stripAlpha t 1 ξ + cEta * stripAlpha t 1 ξ : ℝ) *
            ((Real.sqrt c⁻¹ : ℂ) * ((stripAlpha t 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (A t).1) +
          (cPhi * stripAlpha t 1 ξ : ℝ) * φ t)) :
    let Gη : ℝ → ℂ := fun t ↦
      (Real.sqrt c⁻¹ : ℂ) * ((stripAlpha t 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (A t).1
    let Gψ : ℝ → ℂ := fun t ↦ ((stripAlpha t 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) * (A t).2
    let Gω : ℝ → ℂ := fun t ↦ f₀ - Gη t
    ∀ t, HasDerivAt Gη (-Gψ t) t ∧ HasDerivAt Gω (Gψ t) t ∧
      HasDerivAt Gψ ((-2 / stripAlpha t 1 ξ : ℝ) * Gω t +
        ((-2 * (ξ - t) / stripAlpha t 1 ξ : ℝ) : ℂ) * Gψ t +
        ((cEta * stripAlpha t 1 ξ : ℝ) : ℂ) * Gη t +
        ((cPhi * stripAlpha t 1 ξ : ℝ) : ℂ) * φ t) t := by
  intro Gη Gψ Gω t
  have hα_pos : 0 < stripAlpha t 1 ξ := stripAlpha_pos t (by decide : (1 : ℤ) ≠ 0) ξ
  have hA1_d : HasDerivAt (fun τ ↦ (A τ).1) (A_t t).1 t :=
    ((hasDerivAt_const t (ContinuousLinearMap.fst ℝ ℂ ℂ)).clm_apply (hA_d t)).congr_deriv
      (by simp)
  have hA2_d : HasDerivAt (fun τ ↦ (A τ).2) (A_t t).2 t :=
    ((hasDerivAt_const t (ContinuousLinearMap.snd ℝ ℂ ℂ)).clm_apply (hA_d t)).congr_deriv
      (by simp)
  have h14_d : HasDerivAt (fun τ ↦ ((stripAlpha τ 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ))
      ((ionH 1 ξ t : ℂ) * ((stripAlpha t 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ)) t := by
    have hr := hasDerivAt_stripAlpha_rpow_one (1 / 4 : ℝ) t ξ
    refine hr.ofReal_comp.congr_deriv ?_
    have hsub : stripAlpha t 1 ξ ^ ((1 / 4 : ℝ) - 1) =
        stripAlpha t 1 ξ ^ (1 / 4 : ℝ) / stripAlpha t 1 ξ := by
      rw [Real.rpow_sub hα_pos, Real.rpow_one]
    rw [hsub, ionH_apply, Int.cast_one, one_mul]
    push_cast; ring
  have h34_d : HasDerivAt (fun τ ↦ ((stripAlpha τ 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ))
      ((3 * ionH 1 ξ t : ℂ) * ((stripAlpha t 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ)) t := by
    have hr := hasDerivAt_stripAlpha_rpow_one (3 / 4 : ℝ) t ξ
    refine hr.ofReal_comp.congr_deriv ?_
    have hsub : stripAlpha t 1 ξ ^ ((3 / 4 : ℝ) - 1) =
        stripAlpha t 1 ξ ^ (3 / 4 : ℝ) / stripAlpha t 1 ξ := by
      rw [Real.rpow_sub hα_pos, Real.rpow_one]
    rw [hsub, ionH_apply, Int.cast_one, one_mul]
    push_cast; ring
  have hsq_inv : Real.sqrt c⁻¹ * Real.sqrt c = 1 := by
    rw [← Real.sqrt_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne', Real.sqrt_one]
  have hr_eta : stripAlpha t 1 ξ ^ (1 / 4 : ℝ) * Real.sqrt (stripAlpha t 1 ξ) =
      stripAlpha t 1 ξ ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hα_pos]; norm_num
  have hη_d : HasDerivAt Gη (-Gψ t) t := by
    refine ((h14_d.const_mul (Real.sqrt c⁻¹ : ℂ)).mul hA1_d).congr_deriv ?_
    rw [hA_ode t, symmGeneratorCLM_apply, ionForcingVec_apply]
    simp only [Prod.fst_add, Prod.smul_mk, smul_eq_mul, mul_zero, add_zero, hh_eq t, hm_eq t]
    have hsqC : (Real.sqrt c⁻¹ : ℂ) * (Real.sqrt c : ℂ) = 1 := by exact_mod_cast hsq_inv
    have hrC : ((stripAlpha t 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        (Real.sqrt (stripAlpha t 1 ξ) : ℂ) =
        ((stripAlpha t 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) := by exact_mod_cast hr_eta
    dsimp only [Gψ]
    calc (Real.sqrt c⁻¹ : ℂ) * ((ionH 1 ξ t : ℂ) * ((stripAlpha t 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
            (A t).1 +
          (Real.sqrt c⁻¹ : ℂ) * ((stripAlpha t 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            (-(ionH 1 ξ t : ℂ) * (A t).1 -
              ((Real.sqrt c * Real.sqrt (stripAlpha t 1 ξ) : ℝ) : ℂ) * (A t).2)
        = -(((Real.sqrt c⁻¹ : ℂ) * (Real.sqrt c : ℂ)) *
            (((stripAlpha t 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
              (Real.sqrt (stripAlpha t 1 ξ) : ℂ)) * (A t).2) := by push_cast; ring
      _ = -(((stripAlpha t 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) * (A t).2) := by
          rw [hsqC, hrC, one_mul]
  have hω_d : HasDerivAt Gω (Gψ t) t :=
    ((hasDerivAt_const t f₀).sub hη_d).congr_deriv (by simp)
  have hr_zero : stripAlpha t 1 ξ ^ (3 / 4 : ℝ) * stripAlpha t 1 ξ ^ (-(3 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hα_pos]; norm_num
  have hr_74 : stripAlpha t 1 ξ ^ (3 / 4 : ℝ) / stripAlpha t 1 ξ ^ (7 / 4 : ℝ) =
      (stripAlpha t 1 ξ)⁻¹ := by
    rw [← Real.rpow_sub hα_pos, show (3 / 4 : ℝ) - 7 / 4 = -1 by norm_num, Real.rpow_neg_one]
  have hh4 : 4 * ionH 1 ξ t = -2 * (ξ - t) / stripAlpha t 1 ξ := by
    rw [ionH_apply, Int.cast_one, one_mul]; ring
  have hψ_d : HasDerivAt Gψ ((-2 / stripAlpha t 1 ξ : ℝ) * Gω t +
      ((-2 * (ξ - t) / stripAlpha t 1 ξ : ℝ) : ℂ) * Gψ t +
      ((cEta * stripAlpha t 1 ξ : ℝ) : ℂ) * Gη t +
      ((cPhi * stripAlpha t 1 ξ : ℝ) : ℂ) * φ t) t := by
    refine (h34_d.mul hA2_d).congr_deriv ?_
    rw [hA_ode t, symmGeneratorCLM_apply, ionForcingVec_apply]
    simp only [Prod.snd_add, Prod.smul_mk, smul_eq_mul, hh_eq t, Int.cast_one, one_pow, mul_one]
    have hrC0 : ((stripAlpha t 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
        ((stripAlpha t 1 ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) = 1 := by exact_mod_cast hr_zero
    have hmul_p : ((stripAlpha t 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) * ((pfn t : ℂ) * (A t).1) =
        ((2 / stripAlpha t 1 ξ + cEta * stripAlpha t 1 ξ : ℝ) : ℂ) * Gη t +
          ((cPhi * stripAlpha t 1 ξ : ℝ) : ℂ) * φ t := by
      rw [hp_eq t, ← mul_assoc, hrC0, one_mul]
    have hrC74 : ((stripAlpha t 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
        ((2 / stripAlpha t 1 ξ ^ (7 / 4 : ℝ) : ℝ) : ℂ) =
        ((2 / stripAlpha t 1 ξ : ℝ) : ℂ) := by
      have hsub_r : stripAlpha t 1 ξ ^ (3 / 4 : ℝ) * (2 / stripAlpha t 1 ξ ^ (7 / 4 : ℝ)) =
          2 / stripAlpha t 1 ξ := by
        calc stripAlpha t 1 ξ ^ (3 / 4 : ℝ) * (2 / stripAlpha t 1 ξ ^ (7 / 4 : ℝ))
            = 2 * (stripAlpha t 1 ξ ^ (3 / 4 : ℝ) / stripAlpha t 1 ξ ^ (7 / 4 : ℝ)) := by ring
          _ = 2 * (stripAlpha t 1 ξ)⁻¹ := by rw [hr_74]
          _ = 2 / stripAlpha t 1 ξ := by rw [div_eq_mul_inv]
      exact_mod_cast hsub_r
    have hhh4C : 4 * (ionH 1 ξ t : ℂ) = ((-2 * (ξ - t) / stripAlpha t 1 ξ : ℝ) : ℂ) := by
      exact_mod_cast hh4
    calc (3 * ionH 1 ξ t : ℂ) * ((stripAlpha t 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) * (A t).2 +
          ((stripAlpha t 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
            ((pfn t : ℂ) * (A t).1 + (ionH 1 ξ t : ℂ) * (A t).2 +
              f₀ * -(((2 / stripAlpha t 1 ξ ^ (7 / 4 : ℝ) : ℝ) : ℂ)))
        = ((stripAlpha t 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) * ((pfn t : ℂ) * (A t).1) +
            4 * (ionH 1 ξ t : ℂ) * (((stripAlpha t 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) * (A t).2) -
            f₀ * (((stripAlpha t 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
              ((2 / stripAlpha t 1 ξ ^ (7 / 4 : ℝ) : ℝ) : ℂ)) := by push_cast; ring
      _ = ((2 / stripAlpha t 1 ξ + cEta * stripAlpha t 1 ξ : ℝ) : ℂ) * Gη t +
            ((cPhi * stripAlpha t 1 ξ : ℝ) : ℂ) * φ t +
            ((-2 * (ξ - t) / stripAlpha t 1 ξ : ℝ) : ℂ) * Gψ t -
            f₀ * ((2 / stripAlpha t 1 ξ : ℝ) : ℂ) := by rw [hmul_p, hhh4C, hrC74]
      _ = _ := by dsimp only [Gω]; push_cast; ring
  exact ⟨hη_d, hω_d, hψ_d⟩

private lemma contDiff_congr_wp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {f g : E → F}
    (hf : ContDiff ℝ n f) (h : ∀ x, g x = f x) : ContDiff ℝ n g :=
  contDiffOn_univ.1 ((contDiffOn_univ.2 hf).congr fun x _ ↦ h x)

private lemma continuous_ionH_wp (k : ℤ) (hk : k ≠ 0) (ξ : ℝ) :
    Continuous (ionH k ξ) := by
  have heq : ionH k ξ = fun t ↦ (-2 * (k : ℝ) * (ξ - (k : ℝ) * t)) / (4 * stripAlpha t k ξ) :=
    funext fun t ↦ ionH_apply k ξ t
  rw [heq]
  exact ((by fun_prop : Continuous fun t : ℝ ↦ -2 * (k : ℝ) * (ξ - (k : ℝ) * t)).div
    (continuous_const.mul (continuous_stripAlpha k ξ))
    fun t ↦ mul_ne_zero (by norm_num) (stripAlpha_pos t hk ξ).ne')

private lemma continuous_ionForcingVec_wp (k : ℤ) (hk : k ≠ 0) (ξ : ℝ) :
    Continuous (ionForcingVec k ξ) := by
  have heq : ionForcingVec k ξ = fun t ↦
      ((0 : ℂ), -(((2 * (k : ℝ) ^ 2) / (stripAlpha t k ξ) ^ (7 / 4 : ℝ) : ℝ) : ℂ)) :=
    funext fun t ↦ ionForcingVec_apply k ξ t
  rw [heq]
  refine continuous_const.prodMk (Complex.continuous_ofReal.comp ?_).neg
  exact continuous_const.div ((continuous_stripAlpha k ξ).rpow continuous_const
    (fun s ↦ Or.inl (stripAlpha_pos s hk ξ).ne'))
    (fun s ↦ (Real.rpow_pos_of_pos (stripAlpha_pos s hk ξ) _).ne')

/-- Generic builder constructing smooth mode-`±1` sheared Fourier profiles from arbitrary $C^2$
compactly-supported initial profiles `(η₀, ψ₀, ω₀)` (`2 ≤ |ξ| → · = 0`). -/
theorem buildMode1WavepacketProfiles
    (c cEta cPhi : ℝ) (hc : 0 < c)
    (mfn pfn : ℝ → ℝ → ℝ)
    (hm_c : ∀ ξ, Continuous (mfn ξ)) (hp_c : ∀ ξ, Continuous (pfn ξ))
    (hm_eq : ∀ ξ t, mfn ξ t = Real.sqrt c * Real.sqrt (stripAlpha t 1 ξ))
    (φCoeff : ℝ × ℝ → ℝ) (hφ_cd : ContDiff ℝ 2 φCoeff)
    (hp_eq : ∀ ξ τ (v : ℂ × ℂ), (pfn ξ τ : ℂ) * v.1 =
      ((stripAlpha τ 1 ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
        ((2 / stripAlpha τ 1 ξ + cEta * stripAlpha τ 1 ξ : ℝ) *
            ((Real.sqrt c⁻¹ : ℂ) * ((stripAlpha τ 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * v.1) +
          (cPhi * stripAlpha τ 1 ξ : ℝ) *
            ((φCoeff (τ, ξ) : ℂ) *
              ((Real.sqrt c⁻¹ : ℂ) * ((stripAlpha τ 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * v.1))))
    (propFn : ℝ → ℝ → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))
    (hprop_def : ∀ ξ t s, propFn ξ t s = symmPropagator (ionH 1 ξ) (mfn ξ) (pfn ξ) t s)
    (η₀ ψ₀ ω₀ : ℝ → ℂ)
    (hη : ContDiff ℝ 2 η₀) (hψ : ContDiff ℝ 2 ψ₀) (hω : ContDiff ℝ 2 ω₀)
    (hsupp_η : ∀ ξ, 2 ≤ |ξ| → η₀ ξ = 0) (hsupp_ψ : ∀ ξ, 2 ≤ |ξ| → ψ₀ ξ = 0)
    (hsupp_ω : ∀ ξ, 2 ≤ |ξ| → ω₀ ξ = 0)
    (hA_cd : ∀ {a₀ : ℝ → ℂ × ℂ} {f₀ : ℝ → ℂ}, ContDiff ℝ 2 a₀ → ContDiff ℝ 2 f₀ →
      ContDiff ℝ 2 (fun r : ℝ × ℝ ↦
        propFn r.2 r.1 0 (a₀ r.2) +
          ∫ s in (0 : ℝ)..r.1, propFn r.2 r.1 s (f₀ r.2 • ionForcingVec 1 r.2 s))) :
    let f₀ : ℝ → ℂ := fun ξ ↦ η₀ ξ + ω₀ ξ
    let a₀ : ℝ → ℂ × ℂ := fun ξ ↦
      ((Real.sqrt c : ℂ) * ((stripAlpha 0 1 ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * η₀ ξ,
        ((stripAlpha 0 1 ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) * ψ₀ ξ)
    let A : ℝ × ℝ → ℂ × ℂ := fun r ↦
      propFn r.2 r.1 0 (a₀ r.2) +
        ∫ s in (0 : ℝ)..r.1, propFn r.2 r.1 s (f₀ r.2 • ionForcingVec 1 r.2 s)
    let Gη : ℝ × ℝ → ℂ := fun r ↦
      (Real.sqrt c⁻¹ : ℂ) * ((stripAlpha r.1 1 r.2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (A r).1
    let Gψ : ℝ × ℝ → ℂ := fun r ↦ ((stripAlpha r.1 1 r.2 ^ (3 / 4 : ℝ) : ℝ) : ℂ) * (A r).2
    let Gω : ℝ × ℝ → ℂ := fun r ↦ f₀ r.2 - Gη r
    let Gux : ℝ × ℝ → ℂ := fun r ↦
      (-Complex.I * Gψ r + Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * Gω r) /
        (stripAlpha r.1 1 r.2 : ℂ)
    let Guy : ℝ × ℝ → ℂ := fun r ↦
      (-Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * Gψ r - Complex.I * Gω r) /
        (stripAlpha r.1 1 r.2 : ℂ)
    let Gφ : ℝ × ℝ → ℂ := fun r ↦ (φCoeff r : ℂ) * Gη r
    (ContDiff ℝ 2 Gη ∧ ContDiff ℝ 2 Gux ∧ ContDiff ℝ 2 Guy ∧ ContDiff ℝ 2 Gφ ∧
      ContDiff ℝ 2 Gψ ∧ ContDiff ℝ 2 Gω) ∧
    (∀ t ξ, 2 ≤ |ξ| →
      Gη (t, ξ) = 0 ∧ Gux (t, ξ) = 0 ∧ Guy (t, ξ) = 0 ∧ Gφ (t, ξ) = 0 ∧
        Gψ (t, ξ) = 0 ∧ Gω (t, ξ) = 0) ∧
    (∀ ξ : ℝ, Gη (0, ξ) = η₀ ξ ∧ Gψ (0, ξ) = ψ₀ ξ ∧ Gω (0, ξ) = ω₀ ξ) ∧
    (∀ t ξ,
      HasDerivAt (fun τ ↦ Gη (τ, ξ)) (-Gψ (t, ξ)) t ∧
      HasDerivAt (fun τ ↦ Gψ (τ, ξ)) ((-2 / stripAlpha t 1 ξ : ℝ) * Gω (t, ξ) +
        ((-2 * (ξ - t) / stripAlpha t 1 ξ : ℝ) : ℂ) * Gψ (t, ξ) +
        ((cEta * stripAlpha t 1 ξ : ℝ) : ℂ) * Gη (t, ξ) +
        ((cPhi * stripAlpha t 1 ξ : ℝ) : ℂ) * Gφ (t, ξ)) t ∧
      HasDerivAt (fun τ ↦ Gω (τ, ξ)) (Gψ (t, ξ)) t ∧
      Complex.I * Gux (t, ξ) + Complex.I * ((ξ - t : ℝ) : ℂ) * Guy (t, ξ) = Gψ (t, ξ) ∧
      Complex.I * Guy (t, ξ) - Complex.I * ((ξ - t : ℝ) : ℂ) * Gux (t, ξ) = Gω (t, ξ)) := by
  intro f₀ a₀ A Gη Gψ Gω Gux Guy Gφ
  have hk1 : (1 : ℤ) ≠ 0 := by decide
  have hf₀_cd : ContDiff ℝ 2 f₀ := hη.add hω
  have hα0_14 : ContDiff ℝ 2 (fun ξ : ℝ ↦ ((stripAlpha 0 1 ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) :=
    contDiff_ofReal_wp ((contDiff_two_stripAlpha_rpow _).comp (contDiff_const.prodMk contDiff_id))
  have hα0_34 : ContDiff ℝ 2 (fun ξ : ℝ ↦ ((stripAlpha 0 1 ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ)) :=
    contDiff_ofReal_wp ((contDiff_two_stripAlpha_rpow _).comp (contDiff_const.prodMk contDiff_id))
  have ha₀_cd : ContDiff ℝ 2 a₀ :=
    (((contDiff_const (c := (Real.sqrt c : ℂ))).mul hα0_14).mul hη).prodMk (hα0_34.mul hψ)
  have hA_cd' : ContDiff ℝ 2 A := hA_cd ha₀_cd hf₀_cd
  have hA1_cd : ContDiff ℝ 2 (fun r ↦ (A r).1) :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.comp hA_cd'
  have hA2_cd : ContDiff ℝ 2 (fun r ↦ (A r).2) :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.comp hA_cd'
  have hα_inv_cd : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦ (((stripAlpha r.1 1 r.2)⁻¹ : ℝ) : ℂ)) :=
    contDiff_ofReal_wp ((contDiff_stripAlpha_prod 1).inv
      (fun r ↦ (stripAlpha_pos r.1 hk1 r.2).ne'))
  have h14_cd : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦ ((stripAlpha r.1 1 r.2 ^ (1 / 4 : ℝ) : ℝ) : ℂ)) :=
    contDiff_ofReal_wp (contDiff_two_stripAlpha_rpow _)
  have h34_cd : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦ ((stripAlpha r.1 1 r.2 ^ (3 / 4 : ℝ) : ℝ) : ℂ)) :=
    contDiff_ofReal_wp (contDiff_two_stripAlpha_rpow _)
  have hGη_cd : ContDiff ℝ 2 Gη :=
    ((contDiff_const (c := (Real.sqrt c⁻¹ : ℂ))).mul h14_cd).mul hA1_cd
  have hGψ_cd : ContDiff ℝ 2 Gψ := h34_cd.mul hA2_cd
  have hGω_cd : ContDiff ℝ 2 Gω := (hf₀_cd.comp contDiff_snd).sub hGη_cd
  have hβ_cd : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦ ((r.2 - r.1 : ℝ) : ℂ)) :=
    contDiff_ofReal_wp (contDiff_snd.sub contDiff_fst)
  have hGux_cd : ContDiff ℝ 2 Gux := by
    have hmul := (((contDiff_const (c := -Complex.I)).mul hGψ_cd).add
      (((contDiff_const (c := Complex.I)).mul hβ_cd).mul hGω_cd)).mul hα_inv_cd
    refine contDiff_congr_wp hmul fun r ↦ ?_
    simp only [Gux, div_eq_mul_inv, Complex.ofReal_inv]
  have hGuy_cd : ContDiff ℝ 2 Guy := by
    have hmul := ((((contDiff_const (c := -Complex.I)).mul hβ_cd).mul hGψ_cd).sub
      ((contDiff_const (c := Complex.I)).mul hGω_cd)).mul hα_inv_cd
    refine contDiff_congr_wp hmul fun r ↦ ?_
    simp only [Guy, div_eq_mul_inv, Complex.ofReal_inv]
  have hGφ_cd : ContDiff ℝ 2 Gφ := (contDiff_ofReal_wp hφ_cd).mul hGη_cd
  have hsupp_all : ∀ t ξ, 2 ≤ |ξ| →
      Gη (t, ξ) = 0 ∧ Gux (t, ξ) = 0 ∧ Guy (t, ξ) = 0 ∧ Gφ (t, ξ) = 0 ∧
        Gψ (t, ξ) = 0 ∧ Gω (t, ξ) = 0 := by
    intro t ξ hξ
    have hf0 : f₀ ξ = 0 := by simp [f₀, hsupp_η ξ hξ, hsupp_ω ξ hξ]
    have ha0 : a₀ ξ = 0 := by ext <;> simp [a₀, hsupp_η ξ hξ, hsupp_ψ ξ hξ]
    have hint0 : (∫ s in (0 : ℝ)..t, propFn ξ t s (f₀ ξ • ionForcingVec 1 ξ s)) = 0 := by
      have hfun0 : (fun s : ℝ ↦ propFn ξ t s (f₀ ξ • ionForcingVec 1 ξ s)) = fun _ ↦ 0 := by
        ext1 s; simp [hf0]
      rw [hfun0, intervalIntegral.integral_zero]
    have hA0 : A (t, ξ) = 0 := by dsimp only [A]; rw [ha0, map_zero, hint0, add_zero]
    have h1 : Gη (t, ξ) = 0 := by simp [Gη, hA0]
    have h2 : Gψ (t, ξ) = 0 := by simp [Gψ, hA0]
    have h3 : Gω (t, ξ) = 0 := by simp [Gω, hf0, h1]
    exact ⟨h1, by simp [Gux, h2, h3], by simp [Guy, h2, h3], by simp [Gφ, h1], h2, h3⟩
  have hinit : ∀ ξ : ℝ, Gη (0, ξ) = η₀ ξ ∧ Gψ (0, ξ) = ψ₀ ξ ∧ Gω (0, ξ) = ω₀ ξ := by
    intro ξ
    have hα_pos : 0 < stripAlpha 0 1 ξ := stripAlpha_pos 0 hk1 ξ
    have hS00 : propFn ξ 0 0 = 1 := by
      rw [hprop_def, symmPropagator_self (continuous_ionH_wp 1 hk1 ξ) (hm_c ξ) (hp_c ξ) 0]
    have hA0 : A (0, ξ) = a₀ ξ := by simp [A, hS00]
    have hsq : Real.sqrt c⁻¹ * Real.sqrt c = 1 := by
      rw [← Real.sqrt_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne', Real.sqrt_one]
    have hr14 : stripAlpha 0 1 ξ ^ (1 / 4 : ℝ) * stripAlpha 0 1 ξ ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hα_pos]; norm_num
    have hr34 : stripAlpha 0 1 ξ ^ (3 / 4 : ℝ) * stripAlpha 0 1 ξ ^ (-(3 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hα_pos]; norm_num
    have hη0 : Gη (0, ξ) = η₀ ξ := by
      dsimp only [Gη]; rw [hA0]; dsimp only [a₀]
      calc (Real.sqrt c⁻¹ : ℂ) * ((stripAlpha 0 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt c : ℂ) * ((stripAlpha 0 1 ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * η₀ ξ)
          = ((Real.sqrt c⁻¹ * Real.sqrt c : ℝ) : ℂ) *
              ((stripAlpha 0 1 ξ ^ (1 / 4 : ℝ) *
                stripAlpha 0 1 ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * η₀ ξ := by push_cast; ring
        _ = η₀ ξ := by rw [hsq, hr14]; simp
    have hψ0 : Gψ (0, ξ) = ψ₀ ξ := by
      dsimp only [Gψ]; rw [hA0]; dsimp only [a₀]
      rw [← mul_assoc, ← Complex.ofReal_mul, hr34]; simp
    refine ⟨hη0, hψ0, ?_⟩
    dsimp only [Gω, f₀]; rw [hη0]; ring
  refine ⟨⟨hGη_cd, hGux_cd, hGuy_cd, hGφ_cd, hGψ_cd, hGω_cd⟩, hsupp_all, hinit, fun t ξ ↦ ?_⟩
  have hrel := shear_vel_profile_eqs (t := t) (ξ := ξ) (gψ := Gψ (t, ξ)) (gω := Gω (t, ξ))
  let Afun : ℝ → ℂ × ℂ := fun τ ↦
    symmPropagator (ionH 1 ξ) (mfn ξ) (pfn ξ) τ 0 (a₀ ξ) +
      f₀ ξ • ∫ s in (0 : ℝ)..τ, symmPropagator (ionH 1 ξ) (mfn ξ) (pfn ξ) τ s (ionForcingVec 1 ξ s)
  have hA_d := hasDerivAt_duhamel_symm (continuous_ionH_wp 1 hk1 ξ) (hm_c ξ) (hp_c ξ)
    (a₀ ξ) (f₀ ξ) (ionForcingVec 1 ξ) (continuous_ionForcingVec_wp 1 hk1 ξ)
  have hA_eq : ∀ τ, A (τ, ξ) = Afun τ := by
    intro τ
    have hint_i : IntervalIntegrable (fun s ↦
        symmPropagator (ionH 1 ξ) (mfn ξ) (pfn ξ) τ s (ionForcingVec 1 ξ s)) volume 0 τ :=
      (((continuous_symmPropagator (continuous_ionH_wp 1 hk1 ξ) (hm_c ξ) (hp_c ξ)).comp
        (continuous_const.prodMk continuous_id)).clm_apply
        (continuous_ionForcingVec_wp 1 hk1 ξ)).intervalIntegrable 0 τ
    dsimp only [A, Afun]
    simp_rw [hprop_def]
    rw [intervalIntegral_symmPropagator_smul_complex (ionH 1 ξ) (mfn ξ) (pfn ξ)
      (continuous_ionH_wp 1 hk1 ξ) (hm_c ξ) (hp_c ξ) τ 0 τ (f₀ ξ) hint_i]
  have hGη_eq : (fun τ ↦ Gη (τ, ξ)) = fun τ ↦
      (Real.sqrt c⁻¹ : ℂ) * ((stripAlpha τ 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Afun τ).1 :=
    funext fun τ ↦ by dsimp only [Gη]; rw [hA_eq τ]
  have hGψ_eq : (fun τ ↦ Gψ (τ, ξ)) = fun τ ↦
      ((stripAlpha τ 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) * (Afun τ).2 :=
    funext fun τ ↦ by dsimp only [Gψ]; rw [hA_eq τ]
  have hsymm := symm_to_eta_psi_deriv hc (h := ionH 1 ξ) (m := mfn ξ) (pfn := pfn ξ)
    (A := Afun) (A_t := fun τ ↦ symmGeneratorCLM (ionH 1 ξ) (mfn ξ) (pfn ξ) τ (Afun τ) +
      f₀ ξ • ionForcingVec 1 ξ τ) (f₀ := f₀ ξ)
    (φ := fun τ ↦ (φCoeff (τ, ξ) : ℂ) * Gη (τ, ξ)) ξ
    hA_d (fun _ ↦ rfl) (fun _ ↦ rfl) (hm_eq ξ) (fun τ ↦ by
      have hGη_τ : Gη (τ, ξ) =
          (Real.sqrt c⁻¹ : ℂ) * ((stripAlpha τ 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Afun τ).1 := by
        dsimp only [Gη]; rw [hA_eq τ]
      rw [hGη_τ]
      exact hp_eq ξ τ (Afun τ)) t
  have hGψ_pt : ((stripAlpha t 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) * (Afun t).2 = Gψ (t, ξ) := by
    dsimp only [Gψ]; rw [hA_eq t]
  have hsymm_η : HasDerivAt (fun τ ↦ Gη (τ, ξ)) (-Gψ (t, ξ)) t := by
    rw [hGη_eq, ← hGψ_pt]
    exact hsymm.1
  have hsymm_ω : HasDerivAt (fun τ ↦ Gω (τ, ξ)) (Gψ (t, ξ)) t := by
    have hω_eq' : (fun τ ↦ Gω (τ, ξ)) = fun τ ↦ f₀ ξ -
        ((Real.sqrt c⁻¹ : ℂ) * ((stripAlpha τ 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Afun τ).1) :=
      funext fun τ ↦ by dsimp only [Gω, Gη]; rw [hA_eq τ]
    rw [hω_eq', ← hGψ_pt]
    exact hsymm.2.1
  have hsymm_ψ : HasDerivAt (fun τ ↦ Gψ (τ, ξ)) ((-2 / stripAlpha t 1 ξ : ℝ) * Gω (t, ξ) +
      ((-2 * (ξ - t) / stripAlpha t 1 ξ : ℝ) : ℂ) * Gψ (t, ξ) +
      ((cEta * stripAlpha t 1 ξ : ℝ) : ℂ) * Gη (t, ξ) +
      ((cPhi * stripAlpha t 1 ξ : ℝ) : ℂ) * Gφ (t, ξ)) t := by
    rw [hGψ_eq]
    have hω_pt : Gω (t, ξ) = f₀ ξ -
        ((Real.sqrt c⁻¹ : ℂ) * ((stripAlpha t 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Afun t).1) := by
      dsimp only [Gω, Gη]; rw [hA_eq t]
    have hη_pt : Gη (t, ξ) =
        (Real.sqrt c⁻¹ : ℂ) * ((stripAlpha t 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Afun t).1 := by
      dsimp only [Gη]; rw [hA_eq t]
    have hψ_pt : Gψ (t, ξ) = ((stripAlpha t 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) * (Afun t).2 := by
      dsimp only [Gψ]; rw [hA_eq t]
    have hφ_pt : Gφ (t, ξ) = (φCoeff (t, ξ) : ℂ) * Gη (t, ξ) := rfl
    rw [hω_pt, hψ_pt, hη_pt, hφ_pt]
    simpa only [mul_assoc, Complex.ofReal_mul] using hsymm.2.2
  exact ⟨hsymm_η, hsymm_ψ, hsymm_ω, hrel.1, hrel.2⟩

/-- Continuity equation verification for synthesized mode-`±1` wavepacket fields. -/
theorem wp_eq_eta {Gη Gux Guy Gψ : ℝ × ℝ → ℂ} (hGη1 : ContDiff ℝ 1 Gη)
    (hGuy1 : ContDiff ℝ 1 Guy) (hGψ_c : Continuous Gψ) (hGux_c : Continuous Gux)
    (hGuy_c : Continuous Guy)
    (hdη : ∀ t ξ, HasDerivAt (fun τ ↦ Gη (τ, ξ)) (-Gψ (t, ξ)) t)
    (hrel : ∀ t ξ, Complex.I * Gux (t, ξ) + Complex.I * ((ξ - t : ℝ) : ℂ) * Guy (t, ξ) =
      Gψ (t, ξ)) (t : ℝ) (q : PeriodicStrip) :
    stripDerivT (synthMode1 Gη) t q + q.2 * stripDerivX (synthMode1 Gη t) q +
      stripDiv (synthMode1 Gux t) (synthMode1 Guy t) q = 0 := by
  rw [stripMaterialDeriv_synthMode1 (Gt := fun r ↦ -Gψ r) hGη1 hdη t q, stripDiv_apply,
    stripDerivX_synthMode1, stripDerivY_synthMode1 hGuy1, ← add_assoc]
  exact (synthMode1_add_add_eq (G₁ := fun r ↦ -Gψ r) (G₂ := fun r ↦ Complex.I * Gux r)
    (G₃ := fun r ↦ Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * Guy r) (G₄ := 0)
    hGψ_c.neg (continuous_const.mul hGux_c)
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_snd.sub continuous_fst))).mul hGuy_c)
    (fun r ↦ by
      have hr := hrel r.1 r.2; simp only [Pi.zero_apply]; linear_combination hr) t q).trans
    (synthMode1_zero_apply t q)

/-- Horizontal and vertical momentum PDE verification for synthesized mode-`±1` wavepackets. -/
theorem wp_eq_ux_uy {Gη Gux Guy Gφ Gψ Gω : ℝ × ℝ → ℂ} (cEta cPhi : ℝ)
    (hGux_cd : ContDiff ℝ 2 Gux) (hGuy_cd : ContDiff ℝ 2 Guy) (hGψ_cd : ContDiff ℝ 2 Gψ)
    (hGω_cd : ContDiff ℝ 2 Gω) (hGη_cd : ContDiff ℝ 2 Gη) (hGφ_cd : ContDiff ℝ 2 Gφ)
    (hdψ : ∀ t ξ, HasDerivAt (fun τ ↦ Gψ (τ, ξ)) ((-2 / stripAlpha t 1 ξ : ℝ) * Gω (t, ξ) +
      ((-2 * (ξ - t) / stripAlpha t 1 ξ : ℝ) : ℂ) * Gψ (t, ξ) +
      ((cEta * stripAlpha t 1 ξ : ℝ) : ℂ) * Gη (t, ξ) +
      ((cPhi * stripAlpha t 1 ξ : ℝ) : ℂ) * Gφ (t, ξ)) t)
    (hdω : ∀ t ξ, HasDerivAt (fun τ ↦ Gω (τ, ξ)) (Gψ (t, ξ)) t)
    (hrel_ψ : ∀ t ξ, Complex.I * Gux (t, ξ) + Complex.I * ((ξ - t : ℝ) : ℂ) * Guy (t, ξ) =
      Gψ (t, ξ))
    (hrel_ω : ∀ t ξ, Complex.I * Guy (t, ξ) - Complex.I * ((ξ - t : ℝ) : ℂ) * Gux (t, ξ) =
      Gω (t, ξ)) :
    (∀ t q, stripDerivT (synthMode1 Gux) t q + q.2 * stripDerivX (synthMode1 Gux t) q +
      synthMode1 Guy t q + cEta * stripDerivX (synthMode1 Gη t) q =
      -cPhi * stripDerivX (synthMode1 Gφ t) q) ∧
    (∀ t q, stripDerivT (synthMode1 Guy) t q + q.2 * stripDerivX (synthMode1 Guy t) q +
      cEta * stripDerivY (synthMode1 Gη t) q = -cPhi * stripDerivY (synthMode1 Gφ t) q) := by
  have hGux1 : ContDiff ℝ 1 Gux := hGux_cd.of_le (by norm_num)
  have hGuy1 : ContDiff ℝ 1 Guy := hGuy_cd.of_le (by norm_num)
  have hGψ1 : ContDiff ℝ 1 Gψ := hGψ_cd.of_le (by norm_num)
  have hGω1 : ContDiff ℝ 1 Gω := hGω_cd.of_le (by norm_num)
  have hGη1 : ContDiff ℝ 1 Gη := hGη_cd.of_le (by norm_num)
  have hGφ1 : ContDiff ℝ 1 Gφ := hGφ_cd.of_le (by norm_num)
  let Gux_t : ℝ × ℝ → ℂ := fun r ↦ fderiv ℝ Gux r (1, 0)
  let Guy_t : ℝ × ℝ → ℂ := fun r ↦ fderiv ℝ Guy r (1, 0)
  let Gψ_t : ℝ × ℝ → ℂ := fun r ↦ fderiv ℝ Gψ r (1, 0)
  let Gω_t : ℝ × ℝ → ℂ := fun r ↦ fderiv ℝ Gω r (1, 0)
  have hGux_d : ∀ t ξ, HasDerivAt (fun τ ↦ Gux (τ, ξ)) (Gux_t (t, ξ)) t := fun t ξ ↦
    hasDerivAt_fst_line_wp hGux1 t ξ
  have hGuy_d : ∀ t ξ, HasDerivAt (fun τ ↦ Guy (τ, ξ)) (Guy_t (t, ξ)) t := fun t ξ ↦
    hasDerivAt_fst_line_wp hGuy1 t ξ
  have hGψ_d : ∀ t ξ, HasDerivAt (fun τ ↦ Gψ (τ, ξ)) (Gψ_t (t, ξ)) t := fun t ξ ↦
    hasDerivAt_fst_line_wp hGψ1 t ξ
  have hGω_d : ∀ t ξ, HasDerivAt (fun τ ↦ Gω (τ, ξ)) (Gω_t (t, ξ)) t := fun t ξ ↦
    hasDerivAt_fst_line_wp hGω1 t ξ
  have hGux_t_c : Continuous Gux_t :=
    (hGux1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hGuy_t_c : Continuous Guy_t :=
    (hGuy1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψ_t_eq : ∀ t ξ, Gψ_t (t, ξ) = -2 * Complex.I * Guy (t, ξ) +
      ((cEta : ℂ) * Gη (t, ξ) + (cPhi : ℂ) * Gφ (t, ξ)) * (stripAlpha t 1 ξ : ℂ) := fun t ξ ↦ by
    have hα_pos : 0 < stripAlpha t 1 ξ := stripAlpha_pos t (by decide : (1 : ℤ) ≠ 0) ξ
    have hαC : (stripAlpha t 1 ξ : ℂ) = 1 + ((ξ - t : ℝ) : ℂ) ^ 2 := by
      rw [stripAlpha_apply]; push_cast; ring
    have hα_ne : (stripAlpha t 1 ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα_pos.ne'
    rw [(hGψ_d t ξ).unique (hdψ t ξ), ← hrel_ω t ξ]
    calc ((-2 / stripAlpha t 1 ξ : ℝ) : ℂ) *
            (Complex.I * Guy (t, ξ) - Complex.I * ((ξ - t : ℝ) : ℂ) * Gux (t, ξ)) +
          ((-2 * (ξ - t) / stripAlpha t 1 ξ : ℝ) : ℂ) * Gψ (t, ξ) +
          ((cEta * stripAlpha t 1 ξ : ℝ) : ℂ) * Gη (t, ξ) +
          ((cPhi * stripAlpha t 1 ξ : ℝ) : ℂ) * Gφ (t, ξ)
        = ((-2 / stripAlpha t 1 ξ : ℝ) : ℂ) *
            (Complex.I * Guy (t, ξ) - Complex.I * ((ξ - t : ℝ) : ℂ) * Gux (t, ξ)) +
          ((-2 * (ξ - t) / stripAlpha t 1 ξ : ℝ) : ℂ) *
            (Complex.I * Gux (t, ξ) + Complex.I * ((ξ - t : ℝ) : ℂ) * Guy (t, ξ)) +
          ((cEta * stripAlpha t 1 ξ : ℝ) : ℂ) * Gη (t, ξ) +
          ((cPhi * stripAlpha t 1 ξ : ℝ) : ℂ) * Gφ (t, ξ) := by rw [hrel_ψ t ξ]
      _ = ((-2 : ℂ) * Complex.I * (1 + ((ξ - t : ℝ) : ℂ) ^ 2) / (stripAlpha t 1 ξ : ℂ)) *
            Guy (t, ξ) +
            ((cEta : ℂ) * Gη (t, ξ) + (cPhi : ℂ) * Gφ (t, ξ)) * (stripAlpha t 1 ξ : ℂ) := by
          push_cast; ring
      _ = _ := by rw [← hαC]; field_simp [hα_ne]
  have hω_t_eq : ∀ t ξ, Gω_t (t, ξ) = Gψ (t, ξ) := fun t ξ ↦ (hGω_d t ξ).unique (hdω t ξ)
  have hder := shear_vel_deriv_from_div_curl hGψ_d hGω_d hGux_d hGuy_d hrel_ψ hrel_ω cEta cPhi
    Gη Gφ hψ_t_eq hω_t_eq
  constructor
  · intro t q
    rw [stripMaterialDeriv_synthMode1 hGux1 hGux_d t q, stripDerivX_synthMode1,
      stripDerivX_synthMode1, ← synthMode1_real_mul cEta, ← synthMode1_real_mul (-cPhi)]
    refine synthMode1_add_add_eq (G₁ := Gux_t) (G₂ := Guy)
      (G₃ := fun r ↦ (cEta : ℂ) * (Complex.I * Gη r))
      (G₄ := fun r ↦ ((-cPhi : ℝ) : ℂ) * (Complex.I * Gφ r))
      hGux_t_c hGuy_cd.continuous
      (continuous_const.mul (continuous_const.mul hGη_cd.continuous)) (fun r ↦ ?_) t q
    have h0 := (hder r.1 r.2).1
    push_cast at h0 ⊢; linear_combination h0
  · intro t q
    rw [stripMaterialDeriv_synthMode1 hGuy1 hGuy_d t q, stripDerivY_synthMode1 hGη1,
      stripDerivY_synthMode1 hGφ1, ← synthMode1_real_mul cEta, ← synthMode1_real_mul (-cPhi)]
    refine synthMode1_add_eq (G₁ := Guy_t)
      (G₂ := fun r ↦ (cEta : ℂ) * (Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * Gη r))
      (G₃ := fun r ↦ ((-cPhi : ℝ) : ℂ) * (Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * Gφ r))
      hGuy_t_c (continuous_const.mul ((continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_fst))).mul
        hGη_cd.continuous)) (fun r ↦ ?_) t q
    have h0 := (hder r.1 r.2).2
    push_cast at h0 ⊢; linear_combination h0

/-- Divergence identification `stripDiv = synthMode1 Gψ` for mode-`±1` wavepackets. -/
theorem wp_stripDiv_eq {Gux Guy Gψ : ℝ × ℝ → ℂ} (hGux_c : Continuous Gux)
    (hGuy1 : ContDiff ℝ 1 Guy)
    (hrel : ∀ t ξ, Complex.I * Gux (t, ξ) + Complex.I * ((ξ - t : ℝ) : ℂ) * Guy (t, ξ) =
      Gψ (t, ξ)) (t : ℝ) (q : PeriodicStrip) :
    stripDiv (synthMode1 Gux t) (synthMode1 Guy t) q = synthMode1 Gψ t q := by
  rw [stripDiv_apply, stripDerivX_synthMode1, stripDerivY_synthMode1 hGuy1]
  exact synthMode1_add_eq (G₁ := fun r ↦ Complex.I * Gux r)
    (G₂ := fun r ↦ Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * Guy r)
    (continuous_const.mul hGux_c)
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_snd.sub continuous_fst))).mul hGuy1.continuous)
    (fun r ↦ hrel r.1 r.2) t q

/-- Curl identification `stripCurl = synthMode1 Gω` for mode-`±1` wavepackets. -/
theorem wp_stripCurl_eq {Gux Guy Gω : ℝ × ℝ → ℂ} (hGux1 : ContDiff ℝ 1 Gux)
    (hGuy_c : Continuous Guy)
    (hrel : ∀ t ξ, Complex.I * Guy (t, ξ) - Complex.I * ((ξ - t : ℝ) : ℂ) * Gux (t, ξ) =
      Gω (t, ξ)) (t : ℝ) (q : PeriodicStrip) :
    stripCurl (synthMode1 Gux t) (synthMode1 Guy t) q = synthMode1 Gω t q := by
  rw [stripCurl_apply, stripDerivX_synthMode1, stripDerivY_synthMode1 hGux1]
  exact synthMode1_sub_eq (G₁ := fun r ↦ Complex.I * Guy r)
    (G₂ := fun r ↦ Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * Gux r)
    (continuous_const.mul hGuy_c)
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_snd.sub continuous_fst))).mul hGux1.continuous)
    (fun r ↦ hrel r.1 r.2) t q

/-- Linear Poisson/Boltzmann-Poisson PDE verification for mode-`±1` wavepackets. -/
theorem wp_eq_phi_linear {Gη Gφ : ℝ × ℝ → ℂ} (hGη_c : Continuous Gη)
    (hGφ_cd : ContDiff ℝ 2 Gφ) (a b : ℝ)
    (hpt : ∀ r : ℝ × ℝ, -(stripAlpha r.1 1 r.2 : ℂ) * Gφ r = (a : ℂ) * Gφ r + (b : ℂ) * Gη r)
    (t : ℝ) (q : PeriodicStrip) :
    stripLaplacian (synthMode1 Gφ t) q =
      a * synthMode1 Gφ t q + b * synthMode1 Gη t q := by
  rw [stripLaplacian_synthMode1 hGφ_cd t q, ← synthMode1_real_mul a Gφ t q,
    ← synthMode1_real_mul b Gη t q]
  exact (synthMode1_add_eq
    (G₁ := fun r ↦ (a : ℂ) * Gφ r) (G₂ := fun r ↦ (b : ℂ) * Gη r)
    (continuous_const.mul hGφ_cd.continuous) (continuous_const.mul hGη_c)
    (fun r ↦ (hpt r).symm) t q).symm

end WavepacketBuilder

end Papers.arxiv_2401_17102

end
