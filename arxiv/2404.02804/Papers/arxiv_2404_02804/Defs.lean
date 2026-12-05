module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Jha, "Residual-Based a Posteriori
   Error Estimators for Algebraic Stabilizations", arXiv:2404.02804,
   https://arxiv.org/abs/2404.02804. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.AlgebraicStabilization
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BoundaryTrace
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions for Convection-Diffusion-Reaction Algebraic Stabilizations and Estimators

This module defines the variational forms, energy and algebraically stabilized norms,
Symmetric Monotone Upwind-type Algebraically Stabilized (SMUAS) flux limiters, element and facet
residuals, and residual-based a posteriori error estimator components of `arXiv:2404.02804`.

## Main declarations

* `Papers.«arxiv-2404.02804».cdrBilinearForm`: convection-diffusion-reaction bilinear form
  `a(u, v)`.
* `Papers.«arxiv-2404.02804».energyNormSq`, `Papers.«arxiv-2404.02804».asNormSq`: energy norm
  squared `‖u‖_a^2` and algebraically stabilized norm squared `‖u‖_{AS}^2`.
* `Papers.«arxiv-2404.02804».asStabCoeff`, `Papers.«arxiv-2404.02804».asStabForm`,
  `Papers.«arxiv-2404.02804».asStabilizedForm`: nonlinear algebraic stabilization form
  `b_h(u; v, w)` and stabilized form `a_{AS}(u; v, w)`.
* `Papers.«arxiv-2404.02804».smuasPPlus`, `Papers.«arxiv-2404.02804».smuasPMinus`,
  `Papers.«arxiv-2404.02804».smuasQPlus`, `Papers.«arxiv-2404.02804».smuasQMinus`,
  `Papers.«arxiv-2404.02804».smuasRPlus`, `Papers.«arxiv-2404.02804».smuasRMinus`,
  `Papers.«arxiv-2404.02804».smuasLimiter`: four-step SMUAS flux limiter construction.
* `Papers.«arxiv-2404.02804».cellResidual`, `Papers.«arxiv-2404.02804».facetResidual`,
  `Papers.«arxiv-2404.02804».cellEstimatorSq`, `Papers.«arxiv-2404.02804».facetEstimatorSq`,
  `Papers.«arxiv-2404.02804».edgeEstimatorSq`, `Papers.«arxiv-2404.02804».totalEstimatorSq`:
  cell/facet residuals and a posteriori error estimator components `η_1^2, η_2^2, η_3^2, η^2`.

## Source correspondence

* `introduction.tex` (`\label{eq:cdr_eqn}`):
  `cdrBilinearForm`, `domainPairing`, `neumannBoundaryPairing`.
* `algebraic_stab.tex`
  (`\label{eq:cdr_cond}`, `\label{eq:as_scheme}`, `\label{eq:as_stab}`):
  `asStabCoeff`, `asStabForm`, `asStabilizedForm`, `smuasPPlus`, `smuasPMinus`,
  `smuasQPlus`, `smuasQMinus`, `smuasRPlus`, `smuasRMinus`, `smuasLimiter`.
* `afc_apost.tex`
  (`\label{eq:as_norm_calc_2}`, `\label{eq:post_upper_bound}`):
  `energyNormSq`, `asNormSq`, `cellResidual`, `facetResidual`, `kappaOne`, `kappaTwo`,
  `cellEstimatorSq`, `facetEstimatorSq`, `edgeEstimatorSq`, `totalEstimatorSq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_02804

open FiniteElement MeasureTheory Metric Set
open scoped RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Convection-Diffusion-Reaction Bilinear Form and Energy Norms -/

section CDRForm

variable {d : ℕ}

/-- Convection-diffusion-reaction bilinear form
`a(u, v) = ε (∇u, ∇v) + (b · ∇u, v) + (c u, v)` on `W^{1,2}(Ω)`. -/
def cdrBilinearForm (ε : ℝ) (b : Euc[d] → Euc[d]) (c : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {hΩ : IsOpen Ω}
    (u v : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) : ℝ :=
  ε * (∫ x in Ω, ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫) +
    (∫ x in Ω, ⟪b x, TauCeti.W1p.gradient u x⟫ * TauCeti.W1p.value v x) +
    ∫ x in Ω, c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x

/-- Definitional unfolding of `cdrBilinearForm`. -/
theorem cdrBilinearForm_def (ε : ℝ) (b : Euc[d] → Euc[d]) (c : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {hΩ : IsOpen Ω}
    (u v : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) :
    cdrBilinearForm ε b c u v =
      ε * (∫ x in Ω, ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫) +
        (∫ x in Ω, ⟪b x, TauCeti.W1p.gradient u x⟫ * TauCeti.W1p.value v x) +
        ∫ x in Ω, c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x := by
  simp only [cdrBilinearForm]

/-- Interior `L^2(Ω)` pairing `⟨f, v⟩ = ∫_Ω f(x) v(x) dx`. -/
def domainPairing (f : Euc[d] → ℝ) (Ω : Set Euc[d]) (v : Euc[d] → ℝ) : ℝ :=
  ∫ x in Ω, f x * v x

/-- Definitional unfolding of `domainPairing`. -/
theorem domainPairing_def (f : Euc[d] → ℝ) (Ω : Set Euc[d]) (v : Euc[d] → ℝ) :
    domainPairing f Ω v = ∫ x in Ω, f x * v x := by
  simp only [domainPairing]

/-- Neumann boundary pairing `⟨g, v⟩_{Γ_N} = ∑_{p ∈ Γ_N} ∫_{face(p)} g(x) v(x) dS`. -/
def neumannBoundaryPairing (g : Euc[d] → ℝ)
    (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) (v : Euc[d] → ℝ) : ℝ :=
  ∑ p ∈ Γ_N, ∫ x in simplexFace p.1 p.2, g x * v x ∂μHE[d - 1]

/-- Definitional unfolding of `neumannBoundaryPairing`. -/
theorem neumannBoundaryPairing_def (g : Euc[d] → ℝ)
    (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) (v : Euc[d] → ℝ) :
    neumannBoundaryPairing g Γ_N v =
      ∑ p ∈ Γ_N, ∫ x in simplexFace p.1 p.2, g x * v x ∂μHE[d - 1] := by
  simp only [neumannBoundaryPairing]

/-- Squared energy norm `‖w‖_a^2 = ε ‖∇w‖_{0,Ω}^2 + σ ‖w‖_{0,Ω}^2`. -/
def energyNormSq (ε σ : ℝ) {Ω : Set Euc[d]} {hΩ : IsOpen Ω}
    (w : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) : ℝ :=
  ε * ‖TauCeti.W1p.gradient w‖ ^ 2 + σ * ‖TauCeti.W1p.value w‖ ^ 2

/-- Definitional unfolding of `energyNormSq`. -/
theorem energyNormSq_def (ε σ : ℝ) {Ω : Set Euc[d]} {hΩ : IsOpen Ω}
    (w : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) :
    energyNormSq ε σ w =
      ε * ‖TauCeti.W1p.gradient w‖ ^ 2 + σ * ‖TauCeti.W1p.value w‖ ^ 2 := by
  simp only [energyNormSq]

/-- Non-negativity of `energyNormSq` when `0 ≤ ε` and `0 ≤ σ`. -/
theorem energyNormSq_nonneg {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    {Ω : Set Euc[d]} {hΩ : IsOpen Ω} (w : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) :
    0 ≤ energyNormSq ε σ w := by
  rw [energyNormSq_def]
  exact add_nonneg (mul_nonneg hε (sq_nonneg _)) (mul_nonneg hσ (sq_nonneg _))

/-- Squared algebraically stabilized norm `‖w‖_{AS}^2 = ‖w‖_a^2 + b_h(w; w, w)`. -/
def asNormSq (ε σ : ℝ) {Ω : Set Euc[d]} {hΩ : IsOpen Ω}
    (b_h : (Euc[d] → ℝ) → (Euc[d] → ℝ) → (Euc[d] → ℝ) → ℝ)
    (w : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) (wCont : Euc[d] → ℝ) : ℝ :=
  energyNormSq ε σ w + b_h wCont wCont wCont

/-- Definitional unfolding of `asNormSq`. -/
theorem asNormSq_def (ε σ : ℝ) {Ω : Set Euc[d]} {hΩ : IsOpen Ω}
    (b_h : (Euc[d] → ℝ) → (Euc[d] → ℝ) → (Euc[d] → ℝ) → ℝ)
    (w : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) (wCont : Euc[d] → ℝ) :
    asNormSq ε σ b_h w wCont = energyNormSq ε σ w + b_h wCont wCont wCont := by
  simp only [asNormSq]

end CDRForm

/-! ### 2. Algebraic Stabilization Form and SMUAS Flux Limiters -/

section AlgebraicStabAndSMUAS

variable {d N : ℕ}

/-- Pointwise evaluation functional `v ↦ v(x_i)` at node `x_i`. -/
def nodalEvalLM (x : Fin N → Euc[d]) (i : Fin N) : (Euc[d] → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem nodalEvalLM_apply (x : Fin N → Euc[d]) (i : Fin N) (v : Euc[d] → ℝ) :
    nodalEvalLM x i v = v (x i) := by
  simp only [nodalEvalLM, LinearMap.coe_mk, AddHom.coe_mk]

/-- Stabilization matrix entry `b_{ij}(u)` built from stiffness matrix `A` and limiters
`limiter u`. -/
def asStabCoeff (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (u : Euc[d] → ℝ) (i j : Fin N) : ℝ :=
  algebraicStabCoeff A (limiter u) i j

/-- Definitional unfolding of `asStabCoeff`. -/
theorem asStabCoeff_def (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (u : Euc[d] → ℝ) (i j : Fin N) :
    asStabCoeff A limiter u i j = algebraicStabCoeff A (limiter u) i j := by
  simp only [asStabCoeff]

/-- Nonlinear algebraic stabilization form
`b_h(u; v, w) = ∑_{i, j} b_{ij}(u) v(x_j) w(x_i)` as a bilinear map in `(v, w)`. -/
def asStabBilinearForm (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d]) (u : Euc[d] → ℝ) :
    (Euc[d] → ℝ) →ₗ[ℝ] (Euc[d] → ℝ) →ₗ[ℝ] ℝ :=
  algebraicStabForm A (limiter u) (nodalEvalLM x)

/-- Scalar evaluation of the algebraic stabilization form `b_h(u; v, w)`. -/
def asStabForm (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d]) (u v w : Euc[d] → ℝ) : ℝ :=
  asStabBilinearForm A limiter x u v w

/-- Definitional unfolding of `asStabForm`. -/
theorem asStabForm_def (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d]) (u v w : Euc[d] → ℝ) :
    asStabForm A limiter x u v w =
      ∑ i : Fin N, ∑ j : Fin N, asStabCoeff A limiter u i j * v (x j) * w (x i) := by
  simp only [asStabForm, asStabBilinearForm, algebraicStabForm_apply, asStabCoeff,
    nodalEvalLM_apply]

/-- Total algebraically stabilized form `a_{AS}(u; v, w) = a(v, w) + b_h(u; v, w)`. -/
def asStabilizedForm (ε : ℝ) (b : Euc[d] → Euc[d]) (c : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {hΩ : IsOpen Ω}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d])
    (uCont : Euc[d] → ℝ)
    (v w : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2)
    (vCont wCont : Euc[d] → ℝ) : ℝ :=
  cdrBilinearForm ε b c v w + asStabForm A limiter x uCont vCont wCont

/-- Definitional unfolding of `asStabilizedForm`. -/
theorem asStabilizedForm_def (ε : ℝ) (b : Euc[d] → Euc[d]) (c : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {hΩ : IsOpen Ω}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d])
    (uCont : Euc[d] → ℝ)
    (v w : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2)
    (vCont wCont : Euc[d] → ℝ) :
    asStabilizedForm ε b c A limiter x uCont v w vCont wCont =
      cdrBilinearForm ε b c v w + asStabForm A limiter x uCont vCont wCont := by
  simp only [asStabilizedForm]

/-- Positive part `t^+ = max(t, 0)`. -/
def posPart (t : ℝ) : ℝ := max t 0

/-- Negative part `t^- = min(t, 0)`. -/
def negPart (t : ℝ) : ℝ := min t 0

@[simp, grind =]
theorem posPart_apply (t : ℝ) : posPart t = max t 0 := by
  simp only [posPart]

@[simp, grind =]
theorem negPart_apply (t : ℝ) : negPart t = min t 0 := by
  simp only [negPart]

/-- Stencil `S_i = {j : a_{ij} ≠ 0}` of node `i`. -/
def smuasStencil (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j ↦ A i j ≠ 0)

/-- Symmetric upper-bound entry `s_{ij} = max{|a_{ij}|, a_{ji}}` in SMUAS Step 2. -/
def smuasSymmCoeff (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : ℝ :=
  max |A i j| (A j i)

/-- Upwind extrapolated nodal value `u_{ij} = u_i + ⟪∇u_h|_{K_i^j}, x_i - x_j⟫`. -/
def smuasUpwindVal (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d])
    (x : Fin N → Euc[d]) (i j : Fin N) : ℝ :=
  uVal i + ⟪gradCell i j, x i - x j⟫

/-- SMUAS Step 1 positive denominator `P_i^+`. -/
def smuasPPlus (A D : Matrix (Fin N) (Fin N) ℝ) (uVal : Fin N → ℝ)
    (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d]) (i : Fin N) : ℝ :=
  ∑ j ∈ smuasStencil A i,
    |D i j| * (posPart (uVal i - uVal j) +
      posPart (uVal i - smuasUpwindVal uVal gradCell x i j))

/-- SMUAS Step 1 negative denominator `P_i^-`. -/
def smuasPMinus (A D : Matrix (Fin N) (Fin N) ℝ) (uVal : Fin N → ℝ)
    (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d]) (i : Fin N) : ℝ :=
  ∑ j ∈ smuasStencil A i,
    |D i j| * (negPart (uVal i - uVal j) +
      negPart (uVal i - smuasUpwindVal uVal gradCell x i j))

/-- SMUAS Step 2 positive numerator `Q_i^+`. -/
def smuasQPlus (A : Matrix (Fin N) (Fin N) ℝ) (uVal : Fin N → ℝ)
    (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d]) (i : Fin N) : ℝ :=
  ∑ j ∈ smuasStencil A i,
    smuasSymmCoeff A i j * (posPart (uVal j - uVal i) +
      posPart (smuasUpwindVal uVal gradCell x i j - uVal i))

/-- SMUAS Step 2 negative numerator `Q_i^-`. -/
def smuasQMinus (A : Matrix (Fin N) (Fin N) ℝ) (uVal : Fin N → ℝ)
    (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d]) (i : Fin N) : ℝ :=
  ∑ j ∈ smuasStencil A i,
    smuasSymmCoeff A i j * (negPart (uVal j - uVal i) +
      negPart (smuasUpwindVal uVal gradCell x i j - uVal i))

/-- SMUAS Step 3 positive nodal limiter `R_i^+` (equal to `1` if `P_i^+ = 0` or `i` is a
Dirichlet node). -/
def smuasRPlus (A D : Matrix (Fin N) (Fin N) ℝ) (isDirichlet : Fin N → Bool)
    (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d])
    (x : Fin N → Euc[d]) (i : Fin N) : ℝ :=
  if isDirichlet i || decide (smuasPPlus A D uVal gradCell x i = 0) then
    1
  else
    min 1 (smuasQPlus A uVal gradCell x i / smuasPPlus A D uVal gradCell x i)

/-- SMUAS Step 3 negative nodal limiter `R_i^-` (equal to `1` if `P_i^- = 0` or `i` is a
Dirichlet node). -/
def smuasRMinus (A D : Matrix (Fin N) (Fin N) ℝ) (isDirichlet : Fin N → Bool)
    (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d])
    (x : Fin N → Euc[d]) (i : Fin N) : ℝ :=
  if isDirichlet i || decide (smuasPMinus A D uVal gradCell x i = 0) then
    1
  else
    min 1 (smuasQMinus A uVal gradCell x i / smuasPMinus A D uVal gradCell x i)

/-- SMUAS Step 4 flux limiter `α_{ij}`: `R_i^+` if `u_i > u_j`, `1` if `u_i = u_j`, and
`R_i^-` if `u_i < u_j`. -/
def smuasLimiter (A D : Matrix (Fin N) (Fin N) ℝ) (isDirichlet : Fin N → Bool)
    (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d])
    (x : Fin N → Euc[d]) (i j : Fin N) : ℝ :=
  if uVal j < uVal i then
    smuasRPlus A D isDirichlet uVal gradCell x i
  else if uVal i = uVal j then
    1
  else
    smuasRMinus A D isDirichlet uVal gradCell x i

/-- Definitional unfolding of `smuasSymmCoeff`. -/
theorem smuasSymmCoeff_def (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    smuasSymmCoeff A i j = max |A i j| (A j i) := by
  simp only [smuasSymmCoeff]

/-- Definitional unfolding of `smuasPPlus`. -/
theorem smuasPPlus_def (A D : Matrix (Fin N) (Fin N) ℝ) (uVal : Fin N → ℝ)
    (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d]) (i : Fin N) :
    smuasPPlus A D uVal gradCell x i =
      ∑ j ∈ smuasStencil A i,
        |D i j| * (posPart (uVal i - uVal j) +
          posPart (uVal i - smuasUpwindVal uVal gradCell x i j)) := by
  simp only [smuasPPlus]

/-- Definitional unfolding of `smuasPMinus`. -/
theorem smuasPMinus_def (A D : Matrix (Fin N) (Fin N) ℝ) (uVal : Fin N → ℝ)
    (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d]) (i : Fin N) :
    smuasPMinus A D uVal gradCell x i =
      ∑ j ∈ smuasStencil A i,
        |D i j| * (negPart (uVal i - uVal j) +
          negPart (uVal i - smuasUpwindVal uVal gradCell x i j)) := by
  simp only [smuasPMinus]

/-- Definitional unfolding of `smuasQPlus`. -/
theorem smuasQPlus_def (A : Matrix (Fin N) (Fin N) ℝ) (uVal : Fin N → ℝ)
    (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d]) (i : Fin N) :
    smuasQPlus A uVal gradCell x i =
      ∑ j ∈ smuasStencil A i,
        smuasSymmCoeff A i j * (posPart (uVal j - uVal i) +
          posPart (smuasUpwindVal uVal gradCell x i j - uVal i)) := by
  simp only [smuasQPlus]

/-- Definitional unfolding of `smuasQMinus`. -/
theorem smuasQMinus_def (A : Matrix (Fin N) (Fin N) ℝ) (uVal : Fin N → ℝ)
    (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d]) (i : Fin N) :
    smuasQMinus A uVal gradCell x i =
      ∑ j ∈ smuasStencil A i,
        smuasSymmCoeff A i j * (negPart (uVal j - uVal i) +
          negPart (smuasUpwindVal uVal gradCell x i j - uVal i)) := by
  simp only [smuasQMinus]

/-- Definitional unfolding of `smuasRPlus`. -/
theorem smuasRPlus_def (A D : Matrix (Fin N) (Fin N) ℝ) (isDirichlet : Fin N → Bool)
    (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d])
    (x : Fin N → Euc[d]) (i : Fin N) :
    smuasRPlus A D isDirichlet uVal gradCell x i =
      if isDirichlet i || decide (smuasPPlus A D uVal gradCell x i = 0) then
        1
      else
        min 1 (smuasQPlus A uVal gradCell x i / smuasPPlus A D uVal gradCell x i) := by
  simp only [smuasRPlus]

/-- Definitional unfolding of `smuasRMinus`. -/
theorem smuasRMinus_def (A D : Matrix (Fin N) (Fin N) ℝ) (isDirichlet : Fin N → Bool)
    (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d])
    (x : Fin N → Euc[d]) (i : Fin N) :
    smuasRMinus A D isDirichlet uVal gradCell x i =
      if isDirichlet i || decide (smuasPMinus A D uVal gradCell x i = 0) then
        1
      else
        min 1 (smuasQMinus A uVal gradCell x i / smuasPMinus A D uVal gradCell x i) := by
  simp only [smuasRMinus]

/-- Definitional unfolding of `smuasLimiter`. -/
theorem smuasLimiter_def (A D : Matrix (Fin N) (Fin N) ℝ) (isDirichlet : Fin N → Bool)
    (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d])
    (x : Fin N → Euc[d]) (i j : Fin N) :
    smuasLimiter A D isDirichlet uVal gradCell x i j =
      if uVal j < uVal i then
        smuasRPlus A D isDirichlet uVal gradCell x i
      else if uVal i = uVal j then
        1
      else
        smuasRMinus A D isDirichlet uVal gradCell x i := by
  simp only [smuasLimiter]

end AlgebraicStabAndSMUAS

/-! ### 3. Residuals and Residual-Based A Posteriori Estimator Components -/

section ResidualsAndEstimators

variable {d : ℕ} [NeZero d]

/-- Constant gradient vector of a `P_1` conforming finite element function `u_h` on cell `T`. -/
def cellP1Grad {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} (u_h : ConformingScalarFE hmesh 1)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) : Euc[d] :=
  gradient ((localPolyRep hT (ConformingFE.toSubmoduleLM u_h) :
    Module.polyFunSubmodule Euc[d] 1) : Euc[d] → ℝ) (T.points 0)

/-- Definitional unfolding of `cellP1Grad`. -/
theorem cellP1Grad_def {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} (u_h : ConformingScalarFE hmesh 1)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    cellP1Grad u_h hT =
      gradient ((localPolyRep hT (ConformingFE.toSubmoduleLM u_h) :
        Module.polyFunSubmodule Euc[d] 1) : Euc[d] → ℝ) (T.points 0) := by
  simp only [cellP1Grad]

/-- Element residual `R_K(u_h)(x) = f(x) - ⟪b(x), ∇u_h|_K⟫ - c(x) u_h(x)` for a `P_1`
conforming finite element function `u_h` (where `Δ u_h|_K = 0`). -/
def cellResidual (ε : ℝ) (b : Euc[d] → Euc[d]) (c f : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} (u_h : ConformingScalarFE hmesh 1)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (x : Euc[d]) : ℝ :=
  let _ := ε
  f x - ⟪b x, cellP1Grad u_h hT⟫ - c x * u_h x

/-- Definitional unfolding of `cellResidual`. -/
theorem cellResidual_def (ε : ℝ) (b : Euc[d] → Euc[d]) (c f : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} (u_h : ConformingScalarFE hmesh 1)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (x : Euc[d]) :
    cellResidual ε b c f u_h hT x = f x - ⟪b x, cellP1Grad u_h hT⟫ - c x * u_h x := by
  simp only [cellResidual]

/-- Facet residual `R_F(u_h)` on an oriented mesh facet `p = (T, i)`:
`-ε (∇u_h|_{T} - ∇u_h|_{T'}) · n_F` on interior facets `F ∈ F_{h,Ω}`,
`g - ε ∇u_h|_T · n_F` on Neumann facets `F ∈ F_{h,N}`, and `0` on Dirichlet facets `F ∈ F_{h,D}`. -/
def facetResidual (ε : ℝ) (g : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1)))
    (u_h : ConformingScalarFE hmesh 1)
    (p : MeshSimplex[d] × Fin (d + 1)) (x : Euc[d]) : ℝ :=
  let _ := Γ_D
  @dite ℝ (p ∈ interiorMeshFacets Ω mesh) (Classical.dec _)
    (fun hp ↦ -ε * (⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp hp).1,
        simplexOutwardNormal p.1 p.2⟫ -
      ⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1,
        simplexOutwardNormal p.1 p.2⟫))
    (fun _ ↦ @ite ℝ (p ∈ Γ_N) (Classical.dec _)
      (@dite ℝ (p.1 ∈ mesh) (Classical.dec _)
        (fun hT ↦ g x - ε * ⟪cellP1Grad u_h hT, simplexOutwardNormal p.1 p.2⟫)
        (fun _ ↦ 0))
      0)

/-- Evaluation of `facetResidual` on an interior mesh facet `p ∈ interiorMeshFacets Ω mesh`. -/
theorem facetResidual_of_mem_interior (ε : ℝ) (g : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1)))
    (u_h : ConformingScalarFE hmesh 1)
    {p : MeshSimplex[d] × Fin (d + 1)} (hp : p ∈ interiorMeshFacets Ω mesh) (x : Euc[d]) :
    facetResidual ε g hmesh Γ_D Γ_N u_h p x =
      -ε * (⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp hp).1,
          simplexOutwardNormal p.1 p.2⟫ -
        ⟪cellP1Grad u_h (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1,
          simplexOutwardNormal p.1 p.2⟫) := by
  simp only [facetResidual, dite_eq_left hp]

/-- Evaluation of `facetResidual` on a Neumann boundary facet `p ∈ Γ_N`. -/
theorem facetResidual_of_mem_neumann (ε : ℝ) (g : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (u_h : ConformingScalarFE hmesh 1)
    {p : MeshSimplex[d] × Fin (d + 1)} (hp : p ∈ Γ_N) (x : Euc[d]) :
    facetResidual ε g hmesh Γ_D Γ_N u_h p x =
      g x - ε * ⟪cellP1Grad u_h (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hp)).1,
        simplexOutwardNormal p.1 p.2⟫ := by
  have hnot_int : p ∉ interiorMeshFacets Ω mesh :=
    Finset.disjoint_left.mp (disjoint_boundaryMeshFacets_interiorMeshFacets Ω mesh)
      (hpart.subset_neumann hp)
  have hT : p.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hp)).1
  simp only [facetResidual, dite_eq_right hnot_int, ite_eq_left hp, dite_eq_left hT]

/-- Edge stabilization constant `κ_1 = C C_{edge,max} (1 + (1 + C_I)^2)`. -/
def kappaOne (C C_edge_max C_I : ℝ) : ℝ :=
  C * C_edge_max * (1 + (1 + C_I) ^ 2)

/-- Definitional unfolding of `kappaOne`. -/
theorem kappaOne_def (C C_edge_max C_I : ℝ) :
    kappaOne C C_edge_max C_I = C * C_edge_max * (1 + (1 + C_I) ^ 2) := by
  simp only [kappaOne]

/-- Edge stabilization constant `κ_2 = C C_{inv}^2 C_{edge,max} (1 + (1 + C_I)^2)`. -/
def kappaTwo (C C_inv C_edge_max C_I : ℝ) : ℝ :=
  C * C_inv ^ 2 * C_edge_max * (1 + (1 + C_I) ^ 2)

/-- Definitional unfolding of `kappaTwo`. -/
theorem kappaTwo_def (C C_inv C_edge_max C_I : ℝ) :
    kappaTwo C C_inv C_edge_max C_I = C * C_inv ^ 2 * C_edge_max * (1 + (1 + C_I) ^ 2) := by
  simp only [kappaTwo]

/-- Cell residual estimator squared `η_1^2`. -/
def cellEstimatorSq (ε σ C_I : ℝ) (b : Euc[d] → Euc[d]) (c f : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ_m Q} (u_h : ConformingScalarFE hmesh 1) : ℝ :=
  ∑ T ∈ mesh.attach,
    min (4 * C_I ^ 2 / σ) (4 * C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) *
      ∫ x in T.1.closedInterior, (cellResidual ε b c f u_h T.2 x) ^ 2

/-- Definitional unfolding of `cellEstimatorSq`. -/
theorem cellEstimatorSq_def (ε σ C_I : ℝ) (b : Euc[d] → Euc[d]) (c f : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ_m Q} (u_h : ConformingScalarFE hmesh 1) :
    cellEstimatorSq ε σ C_I b c f u_h =
      ∑ T ∈ mesh.attach,
        min (4 * C_I ^ 2 / σ) (4 * C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) *
          ∫ x in T.1.closedInterior, (cellResidual ε b c f u_h T.2 x) ^ 2 := by
  simp only [cellEstimatorSq]

/-- Facet residual estimator squared `η_2^2` (counting each interior face once via `1 / 2` over
oriented interior facets plus Neumann boundary facets). -/
def facetEstimatorSq (ε σ C_F : ℝ) (g : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    (Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1)))
    (u_h : ConformingScalarFE hmesh 1) : ℝ :=
  (1 / 2 : ℝ) *
    (∑ p ∈ interiorMeshFacets Ω mesh,
      min (4 * C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
        (4 * C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
        ∫ x in simplexFace p.1 p.2, (facetResidual ε g hmesh Γ_D Γ_N u_h p x) ^ 2 ∂μHE[d - 1]) +
  ∑ p ∈ Γ_N,
    min (4 * C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
      (4 * C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
      ∫ x in simplexFace p.1 p.2, (facetResidual ε g hmesh Γ_D Γ_N u_h p x) ^ 2 ∂μHE[d - 1]

/-- Definitional unfolding of `facetEstimatorSq`. -/
theorem facetEstimatorSq_def (ε σ C_F : ℝ) (g : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    (Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1)))
    (u_h : ConformingScalarFE hmesh 1) :
    facetEstimatorSq ε σ C_F g hmesh Γ_D Γ_N u_h =
      (1 / 2 : ℝ) *
        (∑ p ∈ interiorMeshFacets Ω mesh,
          min (4 * C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
            (4 * C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
            ∫ x in simplexFace p.1 p.2,
              (facetResidual ε g hmesh Γ_D Γ_N u_h p x) ^ 2 ∂μHE[d - 1]) +
      ∑ p ∈ Γ_N,
        min (4 * C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
          (4 * C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
          ∫ x in simplexFace p.1 p.2,
            (facetResidual ε g hmesh Γ_D Γ_N u_h p x) ^ 2 ∂μHE[d - 1] := by
  simp only [facetEstimatorSq]

/-- Edge algebraic-stabilization estimator squared `η_3^2`. -/
def edgeEstimatorSq {E_idx : Type*} (edges : Finset E_idx)
    (ε σ κ₁ κ₂ : ℝ) (hE bE tangDerivNormSq : E_idx → ℝ) : ℝ :=
  ∑ e ∈ edges,
    min (4 * κ₁ * hE e ^ 2 / ε) (4 * κ₂ / σ) *
      (bE e) ^ 2 * (hE e) ^ ((1 : ℝ) - (d : ℝ)) * tangDerivNormSq e

omit [NeZero d] in
/-- Definitional unfolding of `edgeEstimatorSq`. -/
theorem edgeEstimatorSq_def {E_idx : Type*} (edges : Finset E_idx)
    (ε σ κ₁ κ₂ : ℝ) (hE bE tangDerivNormSq : E_idx → ℝ) :
    edgeEstimatorSq (d := d) edges ε σ κ₁ κ₂ hE bE tangDerivNormSq =
      ∑ e ∈ edges,
        min (4 * κ₁ * hE e ^ 2 / ε) (4 * κ₂ / σ) *
          (bE e) ^ 2 * (hE e) ^ ((1 : ℝ) - (d : ℝ)) * tangDerivNormSq e := by
  simp only [edgeEstimatorSq]

/-- Total residual-based a posteriori error estimator squared `η^2 = η_1^2 + η_2^2 + η_3^2`. -/
def totalEstimatorSq {E_idx : Type*} (edges : Finset E_idx)
    (ε σ C_I C_F κ₁ κ₂ : ℝ) (b : Euc[d] → Euc[d]) (c f g : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    (Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1)))
    (u_h : ConformingScalarFE hmesh 1)
    (hE bE tangDerivNormSq : E_idx → ℝ) : ℝ :=
  cellEstimatorSq ε σ C_I b c f u_h +
    facetEstimatorSq ε σ C_F g hmesh Γ_D Γ_N u_h +
    edgeEstimatorSq (d := d) edges ε σ κ₁ κ₂ hE bE tangDerivNormSq

/-- Definitional unfolding of `totalEstimatorSq`. -/
theorem totalEstimatorSq_def {E_idx : Type*} (edges : Finset E_idx)
    (ε σ C_I C_F κ₁ κ₂ : ℝ) (b : Euc[d] → Euc[d]) (c f g : Euc[d] → ℝ)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    (Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1)))
    (u_h : ConformingScalarFE hmesh 1)
    (hE bE tangDerivNormSq : E_idx → ℝ) :
    totalEstimatorSq (d := d) edges ε σ C_I C_F κ₁ κ₂ b c f g hmesh Γ_D Γ_N u_h
        hE bE tangDerivNormSq =
      cellEstimatorSq ε σ C_I b c f u_h +
        facetEstimatorSq ε σ C_F g hmesh Γ_D Γ_N u_h +
        edgeEstimatorSq (d := d) edges ε σ κ₁ κ₂ hE bE tangDerivNormSq := by
  simp only [totalEstimatorSq]

end ResidualsAndEstimators

end Papers.arxiv_2404_02804

end
