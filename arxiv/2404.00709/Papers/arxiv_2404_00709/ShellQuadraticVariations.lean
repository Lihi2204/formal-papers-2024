module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Morfe, Felix Otto, Christian Wagner,
   "The Gaussian free-field as a stream function: continuum version of the scale-by-scale
   homogenization result", arXiv:2404.00709, https://arxiv.org/abs/2404.00709. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00709.DriverCalculus

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial Quadratic Variations of the White-Noise Drivers and Gaussian Stream Moments

Formalizes the quadratic variation identities of Section 3 (`\label{sec:proofs}`) of
Morfe–Otto–Wagner:
1. Spatial stationarity, isotropy, and spectral-shell predicate `IsShellCovarianceDriver`
   (`[\tr\nabla d\phi(\nabla d\phi)^*] = [d\phi \cdot (-\Delta)d\phi]`, `\label{wr30}`,
   `[J\nabla d\psi \cdot d\phi] = \tr(J[d\psi\,\nabla d\phi])`, spectral shell $L^2(-\Delta) = 1$,
   isotropy of $[\partial_i d\phi \cdot \partial_j d\phi]$, and Helmholtz orthogonality).
2. Derivation of all driver quadratic variations:
   - `quadVar_gradDφ_eq` (`\label{wr18}`):
     $\tilde\lambda(s)^2 [\mathrm{tr}\nabla d\phi(\nabla d\phi)^*] = ds$,
   - `quadVar_gradDψ_eq` (`\label{wr32}`, `\label{wr35}`):
     $L(s)^2 [\nabla d\psi \cdot \nabla d\psi] = ds$,
   - `quadVar_gradPartialDφ_eq` (`\label{wr26}`):
     $\tilde\lambda(s)^2 L(s)^2 \sum_i [\mathrm{tr}\nabla\partial_i d\phi(\nabla\partial_i d\phi)^*]
     = ds$,
   - `quadVar_partialDφ_eq` (`\label{wr18b}`):
     $2\tilde\lambda(s)^2 [\partial_i d\phi \cdot \partial_j d\phi] = \delta_{ij} ds$,
   - `quadVar_dφ_eq` (`\label{wr18c}`):
     $\tilde\lambda(s)^2 [d\phi \cdot d\phi] = L(s)^2 ds$,
   - `quadVar_gradDσ_eq` & `quadVar_dσ_eq` (`\label{fosw02}`):
     $[d\sigma \cdot d\sigma] = L(s)^2 ds$.
3. Second and fourth moments of the Gaussian stream function $\psi_s$ via iterated Itô calculus:
   `psi_second_and_fourth_moment` ($\mathbb{E}[\psi_s^2] = s = \log L(s)$ and
   $\mathbb{E}[\psi_s^4] = 3 s^2$).

## Main declarations

* `Papers.«arxiv-2404.00709».IsShellCovarianceDriver`,
  `Papers.«arxiv-2404.00709».isShellCovarianceDriver_iff`.
* `Papers.«arxiv-2404.00709».quadVar_gradDφ_eq`,
  `Papers.«arxiv-2404.00709».quadVar_gradDψ_eq`,
  `Papers.«arxiv-2404.00709».quadVar_gradPartialDφ_eq`,
  `Papers.«arxiv-2404.00709».quadVar_partialDφ_eq`,
  `Papers.«arxiv-2404.00709».quadVar_dφ_eq`,
  `Papers.«arxiv-2404.00709».quadVar_gradDσ_eq`,
  `Papers.«arxiv-2404.00709».quadVar_dσ_eq`.
* `Papers.«arxiv-2404.00709».psi_second_and_fourth_moment`.

## Source correspondence

* `7009527.tex`: Section 2 (`\label{wr30}`) and Section 3
  (`\label{wr18}`, `\label{wr26}`, `\label{wr32}`, `\label{wr35}`, `\label{wr18b}`, `\label{wr18c}`,
  `\label{fosw02}`, and Gaussian 4th-moment identity in Proof of Proposition `\label{proposition}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2404_00709

section ShellQuadraticVariations

/-- **Spatial stationarity, isotropy, and spectral-shell relations** for the white-noise drivers
at scale $L(s) = e^s$ and effective diffusivity proxy
$\tilde\lambda(s) = \sqrt{1 + \varepsilon^2 s}$:
1. Stationarity IBP $[\mathrm{tr}\nabla d\phi(\nabla d\phi)^*] = [d\phi \cdot (-\Delta)d\phi]$;
2. Vectorial Helmholtz–Laplace relation $\tilde\lambda(s) \Delta d\phi = (J\nabla d\psi)\cdot$
   (`\label{wr30}`);
3. Stationarity IBP $[(-J\nabla d\psi) \cdot d\phi] = \mathrm{tr}(J[d\psi\,\nabla d\phi])$;
4. Spectral-shell concentration $L(s)^2 (-\Delta) = \mathrm{id}$ for $d\psi$ (`\label{wr35}`),
   $\nabla\partial_i d\phi$ (`\label{wr26}`), $d\phi$ (`\label{wr18c}`), and $d\sigma$
   (`\label{fosw02}`);
5. Isotropy of the $2 \times 2$ gradient covariation $[\partial_i d\phi \cdot \partial_j d\phi]$
   (`\label{wr18b}`);
6. Helmholtz orthogonality $\mathrm{tr}(\mathbb{E}[\nabla d\phi (J\nabla d\sigma)^*]) = 0$. -/
def IsShellCovarianceDriver {κ : Type*} [Fintype κ] (ε : ℝ)
    (dψ : κ → ℝ≥0 → ℝ)
    (gradDψ : Fin 2 → κ → ℝ≥0 → ℝ)
    (dφ : Fin 2 → κ → ℝ≥0 → ℝ)
    (lapDφ : Fin 2 → κ → ℝ≥0 → ℝ)
    (gradDφ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (dσ : Fin 2 → κ → ℝ≥0 → ℝ)
    (gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ s : ℝ≥0,
    (∑ k : κ, frobNormSq (gradDφ k s) =
      ∑ k : κ, ∑ i : Fin 2, dφ i k s * (-lapDφ i k s)) ∧
    (∀ (k : κ) (i : Fin 2),
      effDiffProxy ε (s : ℝ) * lapDφ i k s = (rot90.mulVec (fun m ↦ gradDψ m k s)) i) ∧
    (∑ k : κ, ∑ i : Fin 2, dφ i k s * (-(rot90.mulVec (fun m ↦ gradDψ m k s)) i) =
      Matrix.trace (rot90 * (Matrix.of fun a b ↦ covRate dψ (fun k u ↦ gradDφ k u a b) s))) ∧
    (∑ k : κ, ∑ i : Fin 2, (gradDψ i k s) ^ 2 =
      ((scaleL (s : ℝ)) ^ 2)⁻¹ * covRate dψ dψ s) ∧
    (∑ i : Fin 2, ∑ k : κ, frobNormSq (gradPartialDφ i k s) =
      ((scaleL (s : ℝ)) ^ 2)⁻¹ * ∑ k : κ, frobNormSq (gradDφ k s)) ∧
    (∀ i j : Fin 2,
      ∑ k : κ, ∑ m : Fin 2, gradDφ k s i m * gradDφ k s j m =
        if i = j then (1 / 2) * ∑ k : κ, frobNormSq (gradDφ k s) else 0) ∧
    (∑ i : Fin 2, covRate (dφ i) (dφ i) s =
      (scaleL (s : ℝ)) ^ 2 * ∑ k : κ, frobNormSq (gradDφ k s)) ∧
    (∑ k : κ, Matrix.trace (gradDφ k s * (rot90 * gradDσ k s)ᵀ) = 0) ∧
    (∑ i : Fin 2, covRate (dσ i) (dσ i) s =
      (scaleL (s : ℝ)) ^ 2 * ∑ k : κ, frobNormSq (gradDσ k s))

/-- Definitional `↔` characterization of `IsShellCovarianceDriver`. -/
@[simp, grind =]
theorem isShellCovarianceDriver_iff {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {gradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ} :
    IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ ↔
      ∀ s : ℝ≥0,
        (∑ k : κ, frobNormSq (gradDφ k s) =
          ∑ k : κ, ∑ i : Fin 2, dφ i k s * (-lapDφ i k s)) ∧
        (∀ (k : κ) (i : Fin 2),
          effDiffProxy ε (s : ℝ) * lapDφ i k s = (rot90.mulVec (fun m ↦ gradDψ m k s)) i) ∧
        (∑ k : κ, ∑ i : Fin 2, dφ i k s * (-(rot90.mulVec (fun m ↦ gradDψ m k s)) i) =
          Matrix.trace (rot90 * (Matrix.of fun a b ↦ covRate dψ (fun k u ↦ gradDφ k u a b) s))) ∧
        (∑ k : κ, ∑ i : Fin 2, (gradDψ i k s) ^ 2 =
          ((scaleL (s : ℝ)) ^ 2)⁻¹ * covRate dψ dψ s) ∧
        (∑ i : Fin 2, ∑ k : κ, frobNormSq (gradPartialDφ i k s) =
          ((scaleL (s : ℝ)) ^ 2)⁻¹ * ∑ k : κ, frobNormSq (gradDφ k s)) ∧
        (∀ i j : Fin 2,
          ∑ k : κ, ∑ m : Fin 2, gradDφ k s i m * gradDφ k s j m =
            if i = j then (1 / 2) * ∑ k : κ, frobNormSq (gradDφ k s) else 0) ∧
        (∑ i : Fin 2, covRate (dφ i) (dφ i) s =
          (scaleL (s : ℝ)) ^ 2 * ∑ k : κ, frobNormSq (gradDφ k s)) ∧
        (∑ k : κ, Matrix.trace (gradDφ k s * (rot90 * gradDσ k s)ᵀ) = 0) ∧
        (∑ i : Fin 2, covRate (dσ i) (dσ i) s =
          (scaleL (s : ℝ)) ^ 2 * ∑ k : κ, frobNormSq (gradDσ k s)) :=
  Iff.rfl

/-- **Quadratic variation of `∇dφ` (`\label{wr18}`)**:
$\tilde\lambda(s)^2 [\mathrm{tr}\nabla d\phi\,(\nabla d\phi)^*] = ds$, i.e.
$\tilde\lambda(s)^2 \sum_k \|\nabla d\phi_k(s)\|_F^2 = 1$. -/
theorem quadVar_gradDφ_eq {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (s : ℝ≥0) :
    (effDiffProxy ε (s : ℝ)) ^ 2 * ∑ k : κ, frobNormSq (gradDφ k s) = 1 := by
  obtain ⟨hibp1, hwr30, hibp2, _, _, _, _, _, _⟩ := hSh s
  have hwr14 := covRate_dψ_gradDφ_eq hH hIso s
  have htr_JB : Matrix.trace
      (rot90 * (Matrix.of fun a b ↦ covRate dψ (fun k u ↦ gradDφ k u a b) s)) =
      (effDiffProxy ε (s : ℝ))⁻¹ := by
    rw [hwr14, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_rot90_mul_rot90]
    ring
  have hstep : effDiffProxy ε (s : ℝ) * ∑ k : κ, frobNormSq (gradDφ k s) =
      (effDiffProxy ε (s : ℝ))⁻¹ := by
    calc effDiffProxy ε (s : ℝ) * ∑ k : κ, frobNormSq (gradDφ k s)
        = effDiffProxy ε (s : ℝ) * ∑ k : κ, ∑ i : Fin 2, dφ i k s * (-lapDφ i k s) := by
          rw [hibp1]
      _ = ∑ k : κ, ∑ i : Fin 2, dφ i k s * (-(effDiffProxy ε (s : ℝ) * lapDφ i k s)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ k : κ, ∑ i : Fin 2, dφ i k s * (-(rot90.mulVec (fun m ↦ gradDψ m k s)) i) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hwr30 k i]
      _ = Matrix.trace (rot90 * (Matrix.of fun a b ↦ covRate dψ (fun k u ↦ gradDφ k u a b) s)) :=
          hibp2
      _ = (effDiffProxy ε (s : ℝ))⁻¹ := htr_JB
  have hne : effDiffProxy ε (s : ℝ) ≠ 0 := effDiffProxy_ne_zero s.coe_nonneg
  calc (effDiffProxy ε (s : ℝ)) ^ 2 * ∑ k : κ, frobNormSq (gradDφ k s)
      = effDiffProxy ε (s : ℝ) * (effDiffProxy ε (s : ℝ) * ∑ k : κ, frobNormSq (gradDφ k s)) := by
        ring
    _ = effDiffProxy ε (s : ℝ) * (effDiffProxy ε (s : ℝ))⁻¹ := by rw [hstep]
    _ = 1 := mul_inv_cancel₀ hne

/-- **Quadratic variation of `∇dψ` (`\label{wr32}`, `\label{wr35}`)**:
$L(s)^2 [\nabla d\psi \cdot \nabla d\psi] = ds$, i.e.
$L(s)^2 \sum_k |\nabla d\psi_k(s)|^2 = 1$. -/
theorem quadVar_gradDψ_eq {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {gradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (s : ℝ≥0) :
    (scaleL (s : ℝ)) ^ 2 * ∑ k : κ, ∑ i : Fin 2, (gradDψ i k s) ^ 2 = 1 := by
  obtain ⟨hnorm, _, _, _, _, _, _⟩ := hIso s
  obtain ⟨_, _, _, hshell, _, _, _, _, _⟩ := hSh s
  rw [hshell, hnorm, mul_one]
  exact mul_inv_cancel₀ (pow_ne_zero 2 (scaleL_pos (s : ℝ)).ne')

/-- **Quadratic variation of `∇∂_i dφ` (`\label{wr26}`)**:
$\tilde\lambda(s)^2 L(s)^2
\sum_{i=0}^1 [\mathrm{tr}\nabla\partial_i d\phi\,(\nabla\partial_i d\phi)^*] = ds$. -/
theorem quadVar_gradPartialDφ_eq {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (s : ℝ≥0) :
    (effDiffProxy ε (s : ℝ)) ^ 2 * (scaleL (s : ℝ)) ^ 2 *
      ∑ i : Fin 2, ∑ k : κ, frobNormSq (gradPartialDφ i k s) = 1 := by
  obtain ⟨_, _, _, _, hshell, _, _, _, _⟩ := hSh s
  have h18 := quadVar_gradDφ_eq hH hIso hSh s
  have hL_ne : (scaleL (s : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (scaleL_pos (s : ℝ)).ne'
  rw [hshell]
  calc (effDiffProxy ε (s : ℝ)) ^ 2 * (scaleL (s : ℝ)) ^ 2 *
        (((scaleL (s : ℝ)) ^ 2)⁻¹ * ∑ k : κ, frobNormSq (gradDφ k s))
      = ((scaleL (s : ℝ)) ^ 2 * ((scaleL (s : ℝ)) ^ 2)⁻¹) *
          ((effDiffProxy ε (s : ℝ)) ^ 2 * ∑ k : κ, frobNormSq (gradDφ k s)) := by ring
    _ = 1 * 1 := by rw [mul_inv_cancel₀ hL_ne, h18]
    _ = 1 := mul_one 1

/-- **Isotropic gradient covariation (`\label{wr18b}`)**:
$2\tilde\lambda(s)^2 [\partial_i d\phi \cdot \partial_j d\phi] = \delta_{ij} ds$. -/
theorem quadVar_partialDφ_eq {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (s : ℝ≥0) (i j : Fin 2) :
    2 * (effDiffProxy ε (s : ℝ)) ^ 2 *
      ∑ k : κ, ∑ m : Fin 2, gradDφ k s i m * gradDφ k s j m = if i = j then 1 else 0 := by
  obtain ⟨_, _, _, _, _, hiso_grad, _, _, _⟩ := hSh s
  have h18 := quadVar_gradDφ_eq hH hIso hSh s
  rw [hiso_grad i j]
  split_ifs
  · linarith
  · ring

/-- **Quadratic variation of `dφ` (`\label{wr18c}`)**:
$\tilde\lambda(s)^2 [d\phi \cdot d\phi] = L(s)^2 ds$. -/
theorem quadVar_dφ_eq {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (s : ℝ≥0) :
    (effDiffProxy ε (s : ℝ)) ^ 2 * ∑ i : Fin 2, covRate (dφ i) (dφ i) s = (scaleL (s : ℝ)) ^ 2 := by
  obtain ⟨_, _, _, _, _, _, hshell, _, _⟩ := hSh s
  have h18 := quadVar_gradDφ_eq hH hIso hSh s
  rw [hshell]
  calc (effDiffProxy ε (s : ℝ)) ^ 2 * ((scaleL (s : ℝ)) ^ 2 * ∑ k : κ, frobNormSq (gradDφ k s))
      = (scaleL (s : ℝ)) ^ 2 * ((effDiffProxy ε (s : ℝ)) ^ 2 * ∑ k : κ, frobNormSq (gradDφ k s)) :=
        by ring
    _ = (scaleL (s : ℝ)) ^ 2 * 1 := by rw [h18]
    _ = (scaleL (s : ℝ)) ^ 2 := mul_one _

/-- **Quadratic variation of `∇dσ`** (Section 3, Proof of `(\ref{fosw02})`):
from $\tilde\lambda \nabla d\phi + d\psi J = J\nabla d\sigma$ (`\label{wr01}`), Helmholtz
orthogonality, $[d\psi\,d\psi] = ds$ (`\label{wr31}`), and `(\ref{wr18})`, we have
$[\mathrm{tr}\nabla d\sigma\,(\nabla d\sigma)^*] =
2[d\psi\,d\psi] - \tilde\lambda^2[\mathrm{tr}\nabla d\phi\,(\nabla d\phi)^*] = ds$. -/
theorem quadVar_gradDσ_eq {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (s : ℝ≥0) :
    ∑ k : κ, frobNormSq (gradDσ k s) = 1 := by
  obtain ⟨hnorm, _, _, _, _, _, _⟩ := hIso s
  obtain ⟨_, _, _, _, _, _, _, horth, _⟩ := hSh s
  have h18 := quadVar_gradDφ_eq hH hIso hSh s
  have hterm (k : κ) :
      2 * (dψ k s) ^ 2 =
        (effDiffProxy ε (s : ℝ)) ^ 2 * frobNormSq (gradDφ k s) +
        frobNormSq (gradDσ k s) -
        2 * effDiffProxy ε (s : ℝ) * Matrix.trace (gradDφ k s * (rot90 * gradDσ k s)ᵀ) := by
    have hhelm := (hH k s).1
    have hdψ_lhs : (dψ k s • rot90) = rot90 * gradDσ k s - effDiffProxy ε (s : ℝ) • gradDφ k s := by
      calc dψ k s • rot90
          = (effDiffProxy ε (s : ℝ) • gradDφ k s + dψ k s • rot90) -
              effDiffProxy ε (s : ℝ) • gradDφ k s := by abel
        _ = rot90 * gradDσ k s - effDiffProxy ε (s : ℝ) • gradDφ k s := by rw [hhelm]
    have hnorm_eq : frobNormSq (dψ k s • rot90) =
        frobNormSq (rot90 * gradDσ k s - effDiffProxy ε (s : ℝ) • gradDφ k s) := by
      rw [hdψ_lhs]
    have hlhs_val : frobNormSq (dψ k s • rot90) = 2 * (dψ k s) ^ 2 := by
      simp only [frobNormSq_apply, Matrix.smul_apply, rot90_zero_zero, rot90_zero_one,
        rot90_one_zero, rot90_one_one, smul_eq_mul]
      ring
    have hrhs_val :
        frobNormSq (rot90 * gradDσ k s - effDiffProxy ε (s : ℝ) • gradDφ k s) =
        (effDiffProxy ε (s : ℝ)) ^ 2 * frobNormSq (gradDφ k s) +
        frobNormSq (gradDσ k s) -
        2 * effDiffProxy ε (s : ℝ) * Matrix.trace (gradDφ k s * (rot90 * gradDσ k s)ᵀ) := by
      simp only [frobNormSq_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.trace, Matrix.diag, Matrix.transpose_apply, rot90_zero_zero, rot90_zero_one,
        rot90_one_zero, rot90_one_one, Fin.sum_univ_two, smul_eq_mul]
      ring
    linarith [hnorm_eq, hlhs_val, hrhs_val]
  have hsum_eq :
      2 * covRate dψ dψ s =
        (effDiffProxy ε (s : ℝ)) ^ 2 * ∑ k : κ, frobNormSq (gradDφ k s) +
        ∑ k : κ, frobNormSq (gradDσ k s) -
        2 * effDiffProxy ε (s : ℝ) *
          ∑ k : κ, Matrix.trace (gradDφ k s * (rot90 * gradDσ k s)ᵀ) := by
    simp only [covRate_apply, sq]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := hterm k
    simp only [sq] at hk
    linarith
  rw [hnorm, h18, horth] at hsum_eq
  linarith

/-- **Quadratic variation of `dσ` (`\label{fosw02}`)**:
$\varepsilon^2 [d\sigma \cdot d\sigma] = \varepsilon^2 L(s)^2 ds$, i.e.
$[d\sigma \cdot d\sigma] / ds = L(s)^2$. -/
theorem quadVar_dσ_eq {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (s : ℝ≥0) :
    ∑ i : Fin 2, covRate (dσ i) (dσ i) s = (scaleL (s : ℝ)) ^ 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, hshell⟩ := hSh s
  rw [hshell, quadVar_gradDσ_eq hH hIso hSh s, mul_one]

/-- **Second and fourth moments of the Gaussian stream function $\psi_s$** (Section 3, Proof of
Proposition `\label{proposition}`): for $d\psi_s = \sum_k \dot\psi_k(s)\,dW^{(k)}_s$ with
$[d\psi\,d\psi] = ds$, iterated Itô calculus gives $\mathbb{E}[\psi_s^2] = s = \log L(s)$ and
$\mathbb{E}[\psi_s^4] = 3 s^2$. -/
theorem psi_second_and_fourth_moment {κ : Type*} [Fintype κ]
    {dψ : κ → ℝ≥0 → ℝ} {ψ : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hψ : IsMultiLocalItoProcess ψ (fun _ ↦ 0) (fun _ _ ↦ 0) (fun k s _ ↦ dψ k s))
    (hdψ_norm : ∀ s : ℝ≥0, covRate dψ dψ s = 1)
    (hψ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ (ψ s ω) ^ 2) 2 (multiWienerMeasure κ))
    (hψ4_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ (ψ s ω) ^ 4) 2 (multiWienerMeasure κ))
    (hψ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ (ψ s ω) ^ 2))
    (hψdψ_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ 2 * ψ s ω * dψ k s))
    (hψ3dψ_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ 2 * (ψ s ω) ^ 2 * (2 * ψ s ω * dψ k s)))
    (s : ℝ≥0) :
    (∫ ω, (ψ s ω) ^ 2 ∂multiWienerMeasure κ) = (s : ℝ) ∧
    (∫ ω, (ψ s ω) ^ 4 ∂multiWienerMeasure κ) = 3 * (s : ℝ) ^ 2 := by
  let P := multiWienerMeasure κ
  let hW := fun k : κ ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hW_cont (k : κ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hψ2_loc := isMultiLocalItoProcess_sq hψ
  have hdrift2_eq : (fun t (ω : MultiWienerSpace κ) ↦ 2 * ψ t ω * 0 + ∑ k : κ, (dψ k t) ^ 2) =
      fun _ _ ↦ (1 : ℝ) := by
    ext t ω
    have hn := hdψ_norm t
    simp only [covRate_apply, ← sq] at hn
    linarith
  have hψ2_ito :
      IsMultiItoProcess (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
        P hW (fun t ω ↦ (ψ t ω) ^ 2) (fun _ ↦ 0 ^ 2)
        (fun t ω ↦ 2 * ψ t ω * 0 + ∑ k : κ, (dψ k t) ^ 2)
        (fun k t ω ↦ 2 * ψ t ω * dψ k t) := by
    refine isMultiLocalItoProcess_to_isMultiItoProcess hψ2_loc
      stronglyMeasurable_const (memLp_const _) hψ2_lp ?_ hψdψ_bi
    refine ⟨hψ2_loc.isStronglyPredictable_drift, fun T ↦ ?_⟩
    have h1 := ((brownianIntegrable_const_iff (ℱ := multiWienerFiltration κ) (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const (1 : ℝ)⟩).memLp T
    convert h1 using 1
    ext ⟨t, ω⟩
    exact congrFun (congrFun hdrift2_eq t) ω
  have h2_eq (t : ℝ≥0) : ∫ ω, (ψ t ω) ^ 2 ∂P = (t : ℝ) := by
    have heq := hψ2_ito.integral_eq hW_cont t
    simp only [zero_pow two_ne_zero, integral_zero, zero_add] at heq
    have hpt : ∀ s ω, 2 * ψ s ω * 0 + ∑ k : κ, (dψ k s) ^ 2 = 1 :=
      fun s ω ↦ congrFun (congrFun hdrift2_eq s) ω
    simp only [hpt, integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
      nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, measure_univ, ENNReal.toReal_one,
      mul_one] at heq
    exact heq
  refine ⟨h2_eq s, ?_⟩
  have hψ4_loc := isMultiLocalItoProcess_sq hψ2_loc
  have hdrift4_eq :
      (fun t ω ↦ 2 * (ψ t ω) ^ 2 * (2 * ψ t ω * 0 + ∑ k : κ, (dψ k t) ^ 2) +
        ∑ k : κ, (2 * ψ t ω * dψ k t) ^ 2) =
      fun t ω ↦ 6 * (ψ t ω) ^ 2 := by
    ext t ω
    have hn := hdψ_norm t
    simp only [covRate_apply, ← sq] at hn
    have hsum_k : ∑ k : κ, (2 * ψ t ω * dψ k t) ^ 2 =
        4 * (ψ t ω) ^ 2 * ∑ k : κ, (dψ k t) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_k, hn]
    ring
  have hψ4_ito :
      IsMultiItoProcess (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
        P hW (fun t ω ↦ ((ψ t ω) ^ 2) ^ 2) (fun _ ↦ (0 ^ 2) ^ 2)
        (fun t ω ↦ 2 * (ψ t ω) ^ 2 * (2 * ψ t ω * 0 + ∑ k : κ, (dψ k t) ^ 2) +
          ∑ k : κ, (2 * ψ t ω * dψ k t) ^ 2)
        (fun k t ω ↦ 2 * (ψ t ω) ^ 2 * (2 * ψ t ω * dψ k t)) := by
    refine isMultiLocalItoProcess_to_isMultiItoProcess hψ4_loc
      stronglyMeasurable_const (memLp_const _)
      (fun t ↦ by
        convert hψ4_lp t using 1
        ext ω; ring)
      ?_ hψ3dψ_bi
    refine ⟨hψ4_loc.isStronglyPredictable_drift, fun T ↦ ?_⟩
    have h6 := (hψ2_bi.const_mul 6).memLp T
    convert h6 using 1
    ext ⟨t, ω⟩
    exact congrFun (congrFun hdrift4_eq t) ω
  have h4_eq := hψ4_ito.integral_eq hW_cont s
  simp only [zero_pow two_ne_zero, integral_zero, zero_add] at h4_eq
  have h4_lhs : ∫ ω, ((ψ s ω) ^ 2) ^ 2 ∂P = ∫ ω, (ψ s ω) ^ 4 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by ring)
  have hpt4 : ∀ v ω,
      2 * (ψ v ω) ^ 2 * (2 * ψ v ω * 0 + ∑ k : κ, (dψ k v) ^ 2) +
        ∑ k : κ, (2 * ψ v ω * dψ k v) ^ 2 = 6 * (ψ v ω) ^ 2 :=
    fun v ω ↦ congrFun (congrFun hdrift4_eq v) ω
  simp only [hpt4] at h4_eq
  rw [h4_lhs] at h4_eq
  rw [h4_eq]
  have hdrift4 : ∫ v in Ioc 0 s, (∫ ω, 6 * (ψ v ω) ^ 2 ∂P) ∂nnvolume =
      ∫ v in Ioc 0 s, (6 * (v : ℝ)) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    rw [integral_const_mul, h2_eq v]
  rw [hdrift4, setIntegral_Ioc_nnvolume_eq_intervalIntegral s (g := fun x : ℝ ↦ 6 * x)
    (continuous_const.mul continuous_id).continuousOn]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (s : ℝ),
      HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * x) x := fun x _ ↦
    ((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul continuous_id).intervalIntegrable 0 (s : ℝ))]
  ring

end ShellQuadraticVariations

end Papers.arxiv_2404_00709
