module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Section 1: Non-Conservative Elastodynamics, Strict Hyperbolicity, and Riemann Invariants

This module formalizes Section 1 (`main.tex`, lines 41–208) of K. D. Joseph and P. A. Dinesh,
*Initial Boundary Value Problem For A Non-conservative System In Elastodynamics*
(`arXiv:2408.08748`):

1. **System (1.1)–(1.3)**: The coupled velocity–stress PDE system
   `u_t + u u_x - σ_x = 0`, `σ_t + u σ_x - k^2 u_x = 0` on `x > 0, t > 0` with wave speed `k > 0`,
   initial condition `(u(x, 0), σ(x, 0)) = (u_0(x), σ_0(x))`, strong boundary
   condition `(u(0, t), σ(0, t)) = (u_b(t), σ_b(t))`, and matrix form
   `A(u, σ) = !![u, -1; -k^2, u]`.
2. **Non-conservativity (`main.tex`, lines 97–109)**: Proof that `A(u, σ)` is not the Jacobian
   matrix of any differentiable flux `f : ℝ × ℝ → ℝ × ℝ` globally on `ℝ × ℝ` or locally on any
   open ball.
3. **Strict hyperbolicity (Eq. (1.4), lines 110–140)**: Characteristic polynomial
   `det (λ I - A(u, σ)) = (λ - u)^2 - k^2`, distinct real characteristic speeds
   `λ_1(u) = u - k < u + k = λ_2(u)` for `k > 0`, and right eigenvectors `r_1 = ![1, k]`,
   `r_2 = ![1, -k]`.
4. **Riemann invariants and Lemma (Lemma (1.5), lines 141–207)**: Definitions of `1`- and
   `2`-Riemann invariants `Dw_i(u, σ) · r_i = 0`, explicit global invariants
   `w_1(u, σ) = σ - k u` and `w_2(u, σ) = σ + k u`, complete characterization via arbitrary
   differentiable scalar profiles `φ_1(σ - k u)` and `φ_2(σ + k u)`, equivalence between the
   nonlinear system (1.1) and the characteristic transport equations
   `∂_t w_1 + λ_2 ∂_x w_1 = 0`, `∂_t w_2 + λ_1 ∂_x w_2 = 0`, constancy of `w_1` along
   `2`-characteristic curves and `w_2` along `1`-characteristic curves, and explicit non-constant
   classical solution witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology Matrix

/-! ### 1.1 The non-conservative elastodynamics PDE and matrix representation -/

/-- The `2 × 2` quasilinear coefficient matrix `A(u, σ) = !![u, -1; -k^2, u]` of system (1.1)
(`main.tex`, lines 90–96). Note that `A(u, σ)` depends on velocity `u` and wave speed `k`, and is
independent of stress `σ`. -/
@[expose] def elastodynamicsMatrix (k u _σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u, -1; -k ^ 2, u]

@[simp]
theorem elastodynamicsMatrix_00 (k u σ : ℝ) : elastodynamicsMatrix k u σ 0 0 = u := by
  rfl

@[simp]
theorem elastodynamicsMatrix_01 (k u σ : ℝ) : elastodynamicsMatrix k u σ 0 1 = -1 := by
  rfl

@[simp]
theorem elastodynamicsMatrix_10 (k u σ : ℝ) : elastodynamicsMatrix k u σ 1 0 = -k ^ 2 := by
  rfl

@[simp]
theorem elastodynamicsMatrix_11 (k u σ : ℝ) : elastodynamicsMatrix k u σ 1 1 = u := by
  rfl

/-- The quarter-plane spacetime domain `{(x, t) : x > 0 ∧ t > 0}` (`main.tex`, line 58). -/
@[expose] def quarterPlane : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}

@[simp]
theorem mem_quarterPlane_iff {x t : ℝ} : (x, t) ∈ quarterPlane ↔ 0 < x ∧ 0 < t := by
  rfl

/-- Classical pointwise solution of the nonlinear elastodynamics system (1.1) (`main.tex`,
lines 43–51) on a spacetime domain `Ω ⊆ ℝ × ℝ`:
`∂_t u + u ∂_x u - ∂_x σ = 0` and `∂_t σ + u ∂_x σ - k^2 ∂_x u = 0`. -/
@[expose]
def IsClassicalElastodynamicsSolution (k : ℝ) (Ω : Set (ℝ × ℝ)) (u σ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ Ω →
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
    DifferentiableAt ℝ (fun z ↦ u z t) x ∧
    DifferentiableAt ℝ (fun s ↦ σ x s) t ∧
    DifferentiableAt ℝ (fun z ↦ σ z t) x ∧
    deriv (fun s ↦ u x s) t + u x t * deriv (fun z ↦ u z t) x -
      deriv (fun z ↦ σ z t) x = 0 ∧
    deriv (fun s ↦ σ x s) t + u x t * deriv (fun z ↦ σ z t) x -
      k ^ 2 * deriv (fun z ↦ u z t) x = 0

/-- Matrix–vector reformulation of system (1.1) (`main.tex`, lines 71–88):
`[u_t, σ_t]^T + A(u, σ) [u_x, σ_x]^T = 0`. -/
theorem elastodynamics_matrix_form_iff (k uVal σVal ut ux σt σx : ℝ) :
    (![ut, σt] + elastodynamicsMatrix k uVal σVal *ᵥ ![ux, σx] = 0) ↔
      (ut + uVal * ux - σx = 0 ∧ σt + uVal * σx - k ^ 2 * ux = 0) := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [elastodynamicsMatrix, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.add_apply, Pi.zero_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Pointwise initial condition `(u(x, 0), σ(x, 0)) = (u_0(x), σ_0(x))` for `x > 0` (Eq. (1.2),
`main.tex`, lines 60–64). -/
@[expose] def HasQuarterPlaneInitialTrace (u σ : ℝ → ℝ → ℝ) (u₀ σ₀ : ℝ → ℝ) : Prop :=
  ∀ x > 0, u x 0 = u₀ x ∧ σ x 0 = σ₀ x

/-- Strong pointwise Dirichlet boundary condition `(u(0, t), σ(0, t)) = (u_b(t), σ_b(t))` for
`t > 0` (Eq. (1.3), `main.tex`, lines 66–70). -/
@[expose] def HasStrongBoundaryTrace (u σ : ℝ → ℝ → ℝ) (u_b σ_b : ℝ → ℝ) : Prop :=
  ∀ t > 0, u 0 t = u_b t ∧ σ 0 t = σ_b t

/-! ### 1.2 Non-conservativity of system (1.1) (`main.tex`, lines 97–109) -/

/-- Predicate expressing that a map `f : ℝ × ℝ → ℝ × ℝ` is a conservative flux representation for
`A(u, σ)` on a state-space region `S ⊆ ℝ × ℝ`, i.e., `f` has partial derivatives on `S` matching
the entries of `elastodynamicsMatrix k u σ` (`main.tex`, lines 103–109). -/
@[expose] def IsConservativeFluxOn (k : ℝ) (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ u σ, (u, σ) ∈ S →
    HasDerivAt (fun z ↦ (f (z, σ)).1) u u ∧
    HasDerivAt (fun w ↦ (f (u, w)).1) (-1) σ ∧
    HasDerivAt (fun z ↦ (f (z, σ)).2) (-k ^ 2) u ∧
    HasDerivAt (fun w ↦ (f (u, w)).2) u σ

/-- **Local non-conservativity (`main.tex`, lines 97–109)**: on any open ball `Metric.ball p₀ r`
with `r > 0`, there is no flux `f : ℝ × ℝ → ℝ × ℝ` whose partial-derivative Jacobian equals
`A(u, σ)`. In fact, the second equation alone (`∂_u f_2 = -k^2` and `∂_σ f_2 = u`) already violates
mixed-increment compatibility without requiring `C^2` smoothness. -/
theorem not_exists_local_conservativeFlux (k : ℝ) (p₀ : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    ¬ ∃ f : ℝ × ℝ → ℝ × ℝ, IsConservativeFluxOn k (Metric.ball p₀ r) f := by
  rintro ⟨f, hf⟩
  let δ : ℝ := r / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < r := by dsimp [δ]; linarith
  have hmem : ∀ u ∈ Icc p₀.1 (p₀.1 + δ), ∀ σ ∈ Icc p₀.2 (p₀.2 + δ),
      (u, σ) ∈ Metric.ball p₀ r := by
    intro u ⟨hu1, hu2⟩ σ ⟨hσ1, hσ2⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have h1 : |u - p₀.1| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |σ - p₀.2| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨by simp [Real.dist_eq]; linarith, by simp [Real.dist_eq]; linarith⟩
  have hconst_u : ∀ σ ∈ Icc p₀.2 (p₀.2 + δ),
      (f (p₀.1 + δ, σ)).2 - (f (p₀.1, σ)).2 = -k ^ 2 * δ := by
    intro σ hσ
    let g : ℝ → ℝ := fun z ↦ (f (z, σ)).2 + k ^ 2 * z
    have hg_deriv : ∀ z ∈ Icc p₀.1 (p₀.1 + δ), HasDerivAt g 0 z := by
      intro z hz
      have hz_f := (hf z σ (hmem z hz σ hσ)).2.2.1
      have hz_lin : HasDerivAt (fun w : ℝ ↦ k ^ 2 * w) (k ^ 2 * 1) z :=
        (hasDerivAt_id' z).const_mul (k ^ 2)
      have hsum := hz_f.fun_add hz_lin
      simpa [g] using hsum
    have hle := (convex_Icc p₀.1 (p₀.1 + δ)).norm_image_sub_le_of_norm_deriv_le (C := 0)
      (fun z hz ↦ (hg_deriv z hz).differentiableAt)
      (fun z hz ↦ by simp [(hg_deriv z hz).deriv])
      (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
    have hgeq : g (p₀.1 + δ) = g p₀.1 :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (hle.trans_eq (zero_mul _)))
    dsimp [g] at hgeq
    linarith
  have hσ0_mem : p₀.2 ∈ Icc p₀.2 (p₀.2 + δ) := left_mem_Icc.mpr (by linarith)
  have hu0_mem : p₀.1 ∈ Icc p₀.1 (p₀.1 + δ) := left_mem_Icc.mpr (by linarith)
  have hu1_mem : p₀.1 + δ ∈ Icc p₀.1 (p₀.1 + δ) := right_mem_Icc.mpr (by linarith)
  have hd1 := (hf (p₀.1 + δ) p₀.2 (hmem (p₀.1 + δ) hu1_mem p₀.2 hσ0_mem)).2.2.2
  have hd0 := (hf p₀.1 p₀.2 (hmem p₀.1 hu0_mem p₀.2 hσ0_mem)).2.2.2
  have hdiff : HasDerivAt (fun w ↦ (f (p₀.1 + δ, w)).2 - (f (p₀.1, w)).2) δ p₀.2 := by
    simpa using hd1.fun_sub hd0
  have hwithin1 : HasDerivWithinAt (fun w ↦ (f (p₀.1 + δ, w)).2 - (f (p₀.1, w)).2)
      δ (Icc p₀.2 (p₀.2 + δ)) p₀.2 := hdiff.hasDerivWithinAt
  have hwithin0 : HasDerivWithinAt (fun w ↦ (f (p₀.1 + δ, w)).2 - (f (p₀.1, w)).2)
      0 (Icc p₀.2 (p₀.2 + δ)) p₀.2 := by
    refine (hasDerivWithinAt_const p₀.2 (Icc p₀.2 (p₀.2 + δ)) (-k ^ 2 * δ)).congr ?_ ?_
    · intro w hw
      exact hconst_u w hw
    · exact hconst_u p₀.2 hσ0_mem
  have hud : UniqueDiffWithinAt ℝ (Icc p₀.2 (p₀.2 + δ)) p₀.2 :=
    uniqueDiffOn_Icc (by linarith : p₀.2 < p₀.2 + δ) p₀.2 hσ0_mem
  have hδ0 : δ = 0 := hud.eq_deriv _ hwithin1 hwithin0
  linarith

/-- **Global non-conservativity (`main.tex`, lines 97–109)**: there does not exist any map
`f : ℝ × ℝ → ℝ × ℝ` whose partial-derivative Jacobian on `ℝ × ℝ` equals `A(u, σ)`. -/
theorem not_exists_conservativeFlux (k : ℝ) :
    ¬ ∃ f : ℝ × ℝ → ℝ × ℝ, IsConservativeFluxOn k univ f := by
  rintro ⟨f, hf⟩
  exact not_exists_local_conservativeFlux k (0, 0) zero_lt_one
    ⟨f, fun u σ _ ↦ hf u σ (mem_univ _)⟩

/-! ### 1.3 Characteristic speeds, strict hyperbolicity, and right eigenvectors -/

/-- First (smaller) characteristic speed `λ_1(u) = u - k` (Eq. (1.4), `main.tex`, line 129). -/
@[expose] def charSpeedOne (k u : ℝ) : ℝ :=
  u - k

/-- Second (larger) characteristic speed `λ_2(u) = u + k` (Eq. (1.4), `main.tex`, line 129). -/
@[expose] def charSpeedTwo (k u : ℝ) : ℝ :=
  u + k

/-- First right eigenvector `r_1 = ![1, k]` for `λ_1 = u - k` (`main.tex`, line 138). -/
@[expose] def rightEigvecOne (k : ℝ) : Fin 2 → ℝ :=
  ![1, k]

/-- Second right eigenvector `r_2 = ![1, -k]` for `λ_2 = u + k` (`main.tex`, lines 138–139). -/
@[expose] def rightEigvecTwo (k : ℝ) : Fin 2 → ℝ :=
  ![1, -k]

/-- Characteristic determinant identity `det (λ I - A(u, σ)) = (λ - u)^2 - k^2` (`main.tex`,
lines 114–125). -/
theorem det_sub_elastodynamicsMatrix (k u σ lam : ℝ) :
    det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - elastodynamicsMatrix k u σ) =
      (lam - u) ^ 2 - k ^ 2 := by
  rw [det_fin_two]
  suffices (lam - u) * (lam - u) - (0 - -1) * (0 - -k ^ 2) = (lam - u) ^ 2 - k ^ 2 by
    convert this using 1
    simp [elastodynamicsMatrix]
  ring

/-- The roots of `det (λ I - A(u, σ)) = 0` are precisely `λ_1(u) = u - k` and `λ_2(u) = u + k`
(Eq. (1.4), `main.tex`, lines 124–131). -/
theorem det_sub_elastodynamicsMatrix_eq_zero_iff (k u σ lam : ℝ) :
    det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - elastodynamicsMatrix k u σ) = 0 ↔
      lam = charSpeedOne k u ∨ lam = charSpeedTwo k u := by
  rw [det_sub_elastodynamicsMatrix, charSpeedOne, charSpeedTwo]
  have hfac : (lam - u) ^ 2 - k ^ 2 = (lam - (u - k)) * (lam - (u + k)) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Strict hyperbolicity (`main.tex`, lines 126–131): whenever `k > 0`, the characteristic speeds
are real and strictly ordered: `λ_1(u) < λ_2(u)`. -/
theorem charSpeedOne_lt_charSpeedTwo {k : ℝ} (hk : 0 < k) (u : ℝ) :
    charSpeedOne k u < charSpeedTwo k u := by
  rw [charSpeedOne, charSpeedTwo]
  linarith

/-- Right-eigenvector equation `A(u, σ) r_1 = λ_1(u) r_1` (`main.tex`, lines 133–139). -/
theorem elastodynamicsMatrix_mulVec_rightEigvecOne (k u σ : ℝ) :
    elastodynamicsMatrix k u σ *ᵥ rightEigvecOne k = charSpeedOne k u • rightEigvecOne k := by
  ext i
  fin_cases i <;>
    · simp only [elastodynamicsMatrix, rightEigvecOne, charSpeedOne, mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
        smul_eq_mul]
      ring

/-- Right-eigenvector equation `A(u, σ) r_2 = λ_2(u) r_2` (`main.tex`, lines 133–139). -/
theorem elastodynamicsMatrix_mulVec_rightEigvecTwo (k u σ : ℝ) :
    elastodynamicsMatrix k u σ *ᵥ rightEigvecTwo k = charSpeedTwo k u • rightEigvecTwo k := by
  ext i
  fin_cases i <;>
    · simp only [elastodynamicsMatrix, rightEigvecTwo, charSpeedTwo, mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
        smul_eq_mul]
      ring

/-- For `k ≠ 0`, the right eigenvectors `r_1 = ![1, k]` and `r_2 = ![1, -k]` span `ℝ^2` (their
determinant is `-2 k ≠ 0`). -/
theorem det_rightEigvecs_ne_zero {k : ℝ} (hk : k ≠ 0) :
    det !![1, 1; k, -k] ≠ 0 := by
  rw [det_fin_two_of]
  intro h
  apply hk
  linarith

/-! ### 1.4 Riemann invariants and Lemma (Lemma (1.5), `main.tex`, lines 141–207) -/

/-- A function `w : ℝ × ℝ → ℝ` is a `1`-Riemann invariant of system (1.1) if `w` is Fréchet
differentiable everywhere and `Dw(u, σ) · r_1 = ∂_u w(u, σ) + k ∂_σ w(u, σ) = 0` (`main.tex`,
lines 141–147, 161–163). -/
@[expose] def IsFirstRiemannInvariant (k : ℝ) (w : ℝ × ℝ → ℝ) : Prop :=
  ∀ u σ : ℝ, DifferentiableAt ℝ w (u, σ) ∧ fderiv ℝ w (u, σ) (1, k) = 0

/-- A function `w : ℝ × ℝ → ℝ` is a `2`-Riemann invariant of system (1.1) if `w` is Fréchet
differentiable everywhere and `Dw(u, σ) · r_2 = ∂_u w(u, σ) - k ∂_σ w(u, σ) = 0` (`main.tex`,
lines 141–147, 163–164). -/
@[expose] def IsSecondRiemannInvariant (k : ℝ) (w : ℝ × ℝ → ℝ) : Prop :=
  ∀ u σ : ℝ, DifferentiableAt ℝ w (u, σ) ∧ fderiv ℝ w (u, σ) (1, -k) = 0

/-- Partial-derivative formulation `w_u + k w_σ = 0` of `IsFirstRiemannInvariant` (`main.tex`,
line 163). -/
theorem isFirstRiemannInvariant_iff_partials (k : ℝ) (w : ℝ × ℝ → ℝ) :
    IsFirstRiemannInvariant k w ↔
      ∀ u σ : ℝ, DifferentiableAt ℝ w (u, σ) ∧
        deriv (fun z ↦ w (z, σ)) u + k * deriv (fun s ↦ w (u, s)) σ = 0 := by
  constructor
  · intro hw u σ
    obtain ⟨hd, h0⟩ := hw u σ
    have hdu : HasDerivAt (fun z ↦ w (z, σ)) (fderiv ℝ w (u, σ) (1, 0)) u := by
      simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt u
        (HasDerivAt.prodMk (hasDerivAt_id' u) (hasDerivAt_const u σ))
    have hdσ : HasDerivAt (fun s ↦ w (u, s)) (fderiv ℝ w (u, σ) (0, 1)) σ := by
      simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt σ
        (HasDerivAt.prodMk (hasDerivAt_const σ u) (hasDerivAt_id' σ))
    have hdec : ((1 : ℝ), k) = (1, 0) + k • ((0 : ℝ), 1) := by ext <;> simp
    refine ⟨hd, ?_⟩
    rw [hdu.deriv, hdσ.deriv, ← smul_eq_mul, ← map_smul, ← map_add, ← hdec, h0]
  · intro hw u σ
    obtain ⟨hd, h0⟩ := hw u σ
    have hdu : HasDerivAt (fun z ↦ w (z, σ)) (fderiv ℝ w (u, σ) (1, 0)) u := by
      simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt u
        (HasDerivAt.prodMk (hasDerivAt_id' u) (hasDerivAt_const u σ))
    have hdσ : HasDerivAt (fun s ↦ w (u, s)) (fderiv ℝ w (u, σ) (0, 1)) σ := by
      simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt σ
        (HasDerivAt.prodMk (hasDerivAt_const σ u) (hasDerivAt_id' σ))
    have hdec : ((1 : ℝ), k) = (1, 0) + k • ((0 : ℝ), 1) := by ext <;> simp
    refine ⟨hd, ?_⟩
    rw [hdec, map_add, map_smul, smul_eq_mul, ← hdu.deriv, ← hdσ.deriv, h0]

/-- Partial-derivative formulation `w_u - k w_σ = 0` of `IsSecondRiemannInvariant` (`main.tex`,
line 164). -/
theorem isSecondRiemannInvariant_iff_partials (k : ℝ) (w : ℝ × ℝ → ℝ) :
    IsSecondRiemannInvariant k w ↔
      ∀ u σ : ℝ, DifferentiableAt ℝ w (u, σ) ∧
        deriv (fun z ↦ w (z, σ)) u - k * deriv (fun s ↦ w (u, s)) σ = 0 := by
  constructor
  · intro hw u σ
    obtain ⟨hd, h0⟩ := hw u σ
    have hdu : HasDerivAt (fun z ↦ w (z, σ)) (fderiv ℝ w (u, σ) (1, 0)) u := by
      simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt u
        (HasDerivAt.prodMk (hasDerivAt_id' u) (hasDerivAt_const u σ))
    have hdσ : HasDerivAt (fun s ↦ w (u, s)) (fderiv ℝ w (u, σ) (0, 1)) σ := by
      simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt σ
        (HasDerivAt.prodMk (hasDerivAt_const σ u) (hasDerivAt_id' σ))
    have hdec : ((1 : ℝ), -k) = (1, 0) - k • ((0 : ℝ), 1) := by ext <;> simp
    refine ⟨hd, ?_⟩
    rw [hdu.deriv, hdσ.deriv, ← smul_eq_mul, ← map_smul, ← map_sub, ← hdec, h0]
  · intro hw u σ
    obtain ⟨hd, h0⟩ := hw u σ
    have hdu : HasDerivAt (fun z ↦ w (z, σ)) (fderiv ℝ w (u, σ) (1, 0)) u := by
      simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt u
        (HasDerivAt.prodMk (hasDerivAt_id' u) (hasDerivAt_const u σ))
    have hdσ : HasDerivAt (fun s ↦ w (u, s)) (fderiv ℝ w (u, σ) (0, 1)) σ := by
      simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt σ
        (HasDerivAt.prodMk (hasDerivAt_const σ u) (hasDerivAt_id' σ))
    have hdec : ((1 : ℝ), -k) = (1, 0) - k • ((0 : ℝ), 1) := by ext <;> simp
    refine ⟨hd, ?_⟩
    rw [hdec, map_sub, map_smul, smul_eq_mul, ← hdu.deriv, ← hdσ.deriv, h0]

/-- Canonical first Riemann invariant `w_1(u, σ) = σ - k u` (Eq. (1.5), `main.tex`, line 153). -/
@[expose] def riemannInvariantOne (k : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 - k * p.1

/-- Canonical second Riemann invariant `w_2(u, σ) = σ + k u` (Eq. (1.5), `main.tex`, line 154). -/
@[expose] def riemannInvariantTwo (k : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 + k * p.1

@[simp]
theorem riemannInvariantOne_apply (k u σ : ℝ) :
    riemannInvariantOne k (u, σ) = σ - k * u := by
  rfl

@[simp]
theorem riemannInvariantTwo_apply (k u σ : ℝ) :
    riemannInvariantTwo k (u, σ) = σ + k * u := by
  rfl

/-- Reconstruction of velocity `u = (w_2 - w_1) / (2 k)` and stress `σ = (w_1 + w_2) / 2` from the
Riemann invariants `(w_1, w_2)` (`main.tex`, line 333). -/
theorem state_from_riemannInvariants {k : ℝ} (hk : k ≠ 0) (u σ : ℝ) :
    (riemannInvariantTwo k (u, σ) - riemannInvariantOne k (u, σ)) / (2 * k) = u ∧
    (riemannInvariantOne k (u, σ) + riemannInvariantTwo k (u, σ)) / 2 = σ := by
  simp only [riemannInvariantOne_apply, riemannInvariantTwo_apply]
  refine ⟨?_, by ring⟩
  have hnum : σ + k * u - (σ - k * u) = 2 * k * u := by ring
  rw [hnum, mul_div_cancel_left₀ u (mul_ne_zero two_ne_zero hk)]

/-- Complete general representation of `1`-Riemann invariants (`main.tex`, lines 165–167): `w` is a
`1`-Riemann invariant if and only if `w(u, σ) = φ_1(σ - k u)` for a differentiable function
`φ_1 : ℝ → ℝ`. -/
theorem isFirstRiemannInvariant_iff_exists_profile (k : ℝ) (w : ℝ × ℝ → ℝ) :
    IsFirstRiemannInvariant k w ↔
      ∃ φ₁ : ℝ → ℝ, Differentiable ℝ φ₁ ∧ ∀ u σ, w (u, σ) = φ₁ (σ - k * u) := by
  constructor
  · intro hw
    refine ⟨fun z ↦ w (0, z), ?_, ?_⟩
    · intro z
      have hc := (hw 0 z).1.hasFDerivAt.comp_hasDerivAt z
        (HasDerivAt.prodMk (hasDerivAt_const z (0 : ℝ)) (hasDerivAt_id' z))
      simpa [Function.comp_def] using hc.differentiableAt
    · intro u σ
      let γ : ℝ → ℝ := fun s ↦ w (s, σ - k * u + k * s)
      have hγ : ∀ s ∈ univ, HasDerivAt γ 0 s := by
        intro s _
        obtain ⟨hd, h0⟩ := hw s (σ - k * u + k * s)
        have hpath2 : HasDerivAt (fun r : ℝ ↦ σ - k * u + k * r) k s := by
          simpa using ((hasDerivAt_id' s).const_mul k).const_add (σ - k * u)
        have hpath : HasDerivAt (fun r : ℝ ↦ (r, σ - k * u + k * r)) (1, k) s :=
          HasDerivAt.prodMk (hasDerivAt_id' s) hpath2
        have hc := hd.hasFDerivAt.comp_hasDerivAt s hpath
        simpa [γ, Function.comp_def, h0] using hc
      have hle := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := 0)
        (fun s hs ↦ (hγ s hs).differentiableAt)
        (fun s hs ↦ by simp [(hγ s hs).deriv])
        (mem_univ (0 : ℝ)) (mem_univ u)
      have heq : γ u = γ 0 :=
        sub_eq_zero.mp (norm_le_zero_iff.mp (hle.trans_eq (zero_mul _)))
      simpa [γ] using heq
  · rintro ⟨φ₁, hφ₁, hw_eq⟩
    have hw_fun : w = fun p : ℝ × ℝ ↦ φ₁ (p.2 - k * p.1) := by
      ext ⟨u, σ⟩
      exact hw_eq u σ
    rw [hw_fun, isFirstRiemannInvariant_iff_partials]
    intro u σ
    have hlin : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 - k * p.1) (u, σ) :=
      differentiableAt_snd.fun_sub (differentiableAt_fst.const_mul k)
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ φ₁ (p.2 - k * p.1)) (u, σ) :=
      (hφ₁ (σ - k * u)).comp (u, σ) hlin
    have hdu : HasDerivAt (fun z ↦ φ₁ (σ - k * z)) (deriv φ₁ (σ - k * u) * (-k)) u := by
      have hin : HasDerivAt (fun z : ℝ ↦ σ - k * z) (-k) u := by
        simpa using ((hasDerivAt_id' u).const_mul k).const_sub σ
      simpa [Function.comp_def] using (hφ₁ (σ - k * u)).hasDerivAt.comp u hin
    have hdσ : HasDerivAt (fun s ↦ φ₁ (s - k * u)) (deriv φ₁ (σ - k * u) * 1) σ := by
      have hin : HasDerivAt (fun s : ℝ ↦ s - k * u) 1 σ :=
        (hasDerivAt_id' σ).sub_const (k * u)
      simpa [Function.comp_def] using (hφ₁ (σ - k * u)).hasDerivAt.comp σ hin
    refine ⟨hd, ?_⟩
    rw [hdu.deriv, hdσ.deriv]
    ring

/-- Complete general representation of `2`-Riemann invariants (`main.tex`, lines 168–170): `w` is a
`2`-Riemann invariant if and only if `w(u, σ) = φ_2(σ + k u)` for a differentiable function
`φ_2 : ℝ → ℝ`. -/
theorem isSecondRiemannInvariant_iff_exists_profile (k : ℝ) (w : ℝ × ℝ → ℝ) :
    IsSecondRiemannInvariant k w ↔
      ∃ φ₂ : ℝ → ℝ, Differentiable ℝ φ₂ ∧ ∀ u σ, w (u, σ) = φ₂ (σ + k * u) := by
  constructor
  · intro hw
    refine ⟨fun z ↦ w (0, z), ?_, ?_⟩
    · intro z
      have hc := (hw 0 z).1.hasFDerivAt.comp_hasDerivAt z
        (HasDerivAt.prodMk (hasDerivAt_const z (0 : ℝ)) (hasDerivAt_id' z))
      simpa [Function.comp_def] using hc.differentiableAt
    · intro u σ
      let γ : ℝ → ℝ := fun s ↦ w (s, σ + k * u - k * s)
      have hγ : ∀ s ∈ univ, HasDerivAt γ 0 s := by
        intro s _
        obtain ⟨hd, h0⟩ := hw s (σ + k * u - k * s)
        have hpath2 : HasDerivAt (fun r : ℝ ↦ σ + k * u - k * r) (-k) s := by
          simpa using ((hasDerivAt_id' s).const_mul k).const_sub (σ + k * u)
        have hpath : HasDerivAt (fun r : ℝ ↦ (r, σ + k * u - k * r)) (1, -k) s :=
          HasDerivAt.prodMk (hasDerivAt_id' s) hpath2
        have hc := hd.hasFDerivAt.comp_hasDerivAt s hpath
        simpa [γ, Function.comp_def, h0] using hc
      have hle := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := 0)
        (fun s hs ↦ (hγ s hs).differentiableAt)
        (fun s hs ↦ by simp [(hγ s hs).deriv])
        (mem_univ (0 : ℝ)) (mem_univ u)
      have heq : γ u = γ 0 :=
        sub_eq_zero.mp (norm_le_zero_iff.mp (hle.trans_eq (zero_mul _)))
      simpa [γ] using heq
  · rintro ⟨φ₂, hφ₂, hw_eq⟩
    have hw_fun : w = fun p : ℝ × ℝ ↦ φ₂ (p.2 + k * p.1) := by
      ext ⟨u, σ⟩
      exact hw_eq u σ
    rw [hw_fun, isSecondRiemannInvariant_iff_partials]
    intro u σ
    have hlin : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 + k * p.1) (u, σ) :=
      differentiableAt_snd.fun_add (differentiableAt_fst.const_mul k)
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ φ₂ (p.2 + k * p.1)) (u, σ) :=
      (hφ₂ (σ + k * u)).comp (u, σ) hlin
    have hdu : HasDerivAt (fun z ↦ φ₂ (σ + k * z)) (deriv φ₂ (σ + k * u) * k) u := by
      have hin : HasDerivAt (fun z : ℝ ↦ σ + k * z) k u := by
        simpa using ((hasDerivAt_id' u).const_mul k).const_add σ
      simpa [Function.comp_def] using (hφ₂ (σ + k * u)).hasDerivAt.comp u hin
    have hdσ : HasDerivAt (fun s ↦ φ₂ (s + k * u)) (deriv φ₂ (σ + k * u) * 1) σ := by
      have hin : HasDerivAt (fun s : ℝ ↦ s + k * u) 1 σ :=
        (hasDerivAt_id' σ).add_const (k * u)
      simpa [Function.comp_def] using (hφ₂ (σ + k * u)).hasDerivAt.comp σ hin
    refine ⟨hd, ?_⟩
    rw [hdu.deriv, hdσ.deriv]
    ring

/-- **Lemma (Lemma (1.5), part 1, `main.tex`, lines 151–158)**: `w_1(u, σ) = σ - k u` is a
`1`-Riemann invariant and `w_2(u, σ) = σ + k u` is a `2`-Riemann invariant. -/
theorem riemannInvariants_are_first_and_second (k : ℝ) :
    IsFirstRiemannInvariant k (riemannInvariantOne k) ∧
      IsSecondRiemannInvariant k (riemannInvariantTwo k) := by
  refine ⟨?_, ?_⟩
  · rw [isFirstRiemannInvariant_iff_exists_profile]
    exact ⟨id, differentiable_id, fun _ _ ↦ rfl⟩
  · rw [isSecondRiemannInvariant_iff_exists_profile]
    exact ⟨id, differentiable_id, fun _ _ ↦ rfl⟩

/-- Non-triviality / distinctness of the two Riemann invariant classes when `k ≠ 0`: `w_1` is not
a `2`-Riemann invariant. -/
theorem not_isSecondRiemannInvariant_one {k : ℝ} (hk : k ≠ 0) :
    ¬ IsSecondRiemannInvariant k (riemannInvariantOne k) := by
  rw [isSecondRiemannInvariant_iff_exists_profile]
  rintro ⟨φ₂, _, h⟩
  have h1 : (0 : ℝ) = φ₂ 0 := by simpa using h 0 0
  have h2 : -2 * k = φ₂ 0 := by
    have h2' := h 1 (-k)
    simp only [riemannInvariantOne_apply] at h2'
    have harg : -k + k * 1 = (0 : ℝ) := by ring
    rw [harg] at h2'
    linarith
  apply hk
  linarith

/-- Algebraic identity decomposing the Riemann-invariant transport operators into linear
combinations of the two PDEs in (1.1) (`main.tex`, lines 180–190). -/
theorem riemannInvariant_transport_algebraic_identities (k u ut ux σt σx : ℝ) :
    (σt - k * ut) + charSpeedTwo k u * (σx - k * ux) =
      (σt + u * σx - k ^ 2 * ux) - k * (ut + u * ux - σx) ∧
    (σt + k * ut) + charSpeedOne k u * (σx + k * ux) =
      (σt + u * σx - k ^ 2 * ux) + k * (ut + u * ux - σx) := by
  simp only [charSpeedOne, charSpeedTwo]
  exact ⟨by ring, by ring⟩

/-- Composite spacetime field `W_1(x, t) = σ(x, t) - k u(x, t)` (`main.tex`, lines 172–177). -/
@[expose] def fieldRiemannOne (k : ℝ) (u σ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  riemannInvariantOne k (u x t, σ x t)

theorem fieldRiemannOne_def (k : ℝ) (u σ : ℝ → ℝ → ℝ) (x t : ℝ) :
    fieldRiemannOne k u σ x t = riemannInvariantOne k (u x t, σ x t) :=
  rfl

/-- Composite spacetime field `W_2(x, t) = σ(x, t) + k u(x, t)` (`main.tex`, lines 172–177). -/
@[expose] def fieldRiemannTwo (k : ℝ) (u σ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  riemannInvariantTwo k (u x t, σ x t)

theorem fieldRiemannTwo_def (k : ℝ) (u σ : ℝ → ℝ → ℝ) (x t : ℝ) :
    fieldRiemannTwo k u σ x t = riemannInvariantTwo k (u x t, σ x t) :=
  rfl

/-- **Characteristic diagonalization of system (1.1) (`main.tex`, lines 178–197)**: for `k ≠ 0` and
spacetime functions `(u, σ)` with partial derivatives on `Ω`, `(u, σ)` solves system (1.1) on `Ω`
if and only if `W_1 = σ - k u` and `W_2 = σ + k u` satisfy the diagonal transport equations
`∂_t W_1 + λ_2(u) ∂_x W_1 = 0` and `∂_t W_2 + λ_1(u) ∂_x W_2 = 0` on `Ω`. -/
theorem isClassicalElastodynamicsSolution_iff_riemannTransport {k : ℝ} (hk : k ≠ 0)
    {Ω : Set (ℝ × ℝ)} {u σ : ℝ → ℝ → ℝ}
    (hdiff : ∀ x t, (x, t) ∈ Ω →
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun z ↦ u z t) x ∧
      DifferentiableAt ℝ (fun s ↦ σ x s) t ∧
      DifferentiableAt ℝ (fun z ↦ σ z t) x) :
    IsClassicalElastodynamicsSolution k Ω u σ ↔
      ∀ x t, (x, t) ∈ Ω →
        deriv (fun s ↦ fieldRiemannOne k u σ x s) t +
          charSpeedTwo k (u x t) * deriv (fun z ↦ fieldRiemannOne k u σ z t) x = 0 ∧
        deriv (fun s ↦ fieldRiemannTwo k u σ x s) t +
          charSpeedOne k (u x t) * deriv (fun z ↦ fieldRiemannTwo k u σ z t) x = 0 := by
  have hpart : ∀ x t, (x, t) ∈ Ω →
      deriv (fun s ↦ fieldRiemannOne k u σ x s) t =
        deriv (fun s ↦ σ x s) t - k * deriv (fun s ↦ u x s) t ∧
      deriv (fun z ↦ fieldRiemannOne k u σ z t) x =
        deriv (fun z ↦ σ z t) x - k * deriv (fun z ↦ u z t) x ∧
      deriv (fun s ↦ fieldRiemannTwo k u σ x s) t =
        deriv (fun s ↦ σ x s) t + k * deriv (fun s ↦ u x s) t ∧
      deriv (fun z ↦ fieldRiemannTwo k u σ z t) x =
        deriv (fun z ↦ σ z t) x + k * deriv (fun z ↦ u z t) x := by
    intro x t hxt
    obtain ⟨hut, hux, hσt, hσx⟩ := hdiff x t hxt
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hσt.hasDerivAt.fun_sub (hut.hasDerivAt.const_mul k)).deriv
    · exact (hσx.hasDerivAt.fun_sub (hux.hasDerivAt.const_mul k)).deriv
    · exact (hσt.hasDerivAt.fun_add (hut.hasDerivAt.const_mul k)).deriv
    · exact (hσx.hasDerivAt.fun_add (hux.hasDerivAt.const_mul k)).deriv
  constructor
  · intro hsol x t hxt
    obtain ⟨_, _, _, _, heq1, heq2⟩ := hsol x t hxt
    obtain ⟨hw1t, hw1x, hw2t, hw2x⟩ := hpart x t hxt
    obtain ⟨halg1, halg2⟩ := riemannInvariant_transport_algebraic_identities k (u x t)
      (deriv (fun s ↦ u x s) t) (deriv (fun z ↦ u z t) x)
      (deriv (fun s ↦ σ x s) t) (deriv (fun z ↦ σ z t) x)
    rw [hw1t, hw1x, hw2t, hw2x, halg1, halg2, heq1, heq2]
    simp
  · intro htr x t hxt
    obtain ⟨hut, hux, hσt, hσx⟩ := hdiff x t hxt
    obtain ⟨hw1t, hw1x, hw2t, hw2x⟩ := hpart x t hxt
    obtain ⟨ht1, ht2⟩ := htr x t hxt
    obtain ⟨halg1, halg2⟩ := riemannInvariant_transport_algebraic_identities k (u x t)
      (deriv (fun s ↦ u x s) t) (deriv (fun z ↦ u z t) x)
      (deriv (fun s ↦ σ x s) t) (deriv (fun z ↦ σ z t) x)
    rw [hw1t, hw1x] at ht1
    rw [hw2t, hw2x] at ht2
    rw [halg1] at ht1
    rw [halg2] at ht2
    have h2eq : deriv (fun s ↦ σ x s) t + u x t * deriv (fun z ↦ σ z t) x -
        k ^ 2 * deriv (fun z ↦ u z t) x = 0 := by linarith
    have h1k : k * (deriv (fun s ↦ u x s) t + u x t * deriv (fun z ↦ u z t) x -
        deriv (fun z ↦ σ z t) x) = 0 := by linarith
    have h1eq : deriv (fun s ↦ u x s) t + u x t * deriv (fun z ↦ u z t) x -
        deriv (fun z ↦ σ z t) x = 0 := (mul_eq_zero.mp h1k).resolve_left hk
    exact ⟨hut, hux, hσt, hσx, h1eq, h2eq⟩

/-- **Lemma (Lemma (1.5), part 2, `main.tex`, lines 199–206)**: along any `2`-characteristic
curve `x = β_2(t)` satisfying `β_2'(t) = λ_2(u(β_2(t), t)) = u(β_2(t), t) + k` in `Ω`, the
`1`-Riemann invariant `t ↦ w_1(u(β_2(t), t), σ(β_2(t), t))` has zero time derivative and is
constant on any convex time interval `I`. -/
theorem fieldRiemannOne_const_along_secondCharacteristic
    {k : ℝ} {Ω : Set (ℝ × ℝ)} {I : Set ℝ} {u σ : ℝ → ℝ → ℝ} {β₂ : ℝ → ℝ}
    (hI : Convex ℝ I)
    (hsol : IsClassicalElastodynamicsSolution k Ω u σ)
    (hu_diff : ∀ s ∈ I, DifferentiableAt ℝ (Function.uncurry u) (β₂ s, s))
    (hσ_diff : ∀ s ∈ I, DifferentiableAt ℝ (Function.uncurry σ) (β₂ s, s))
    (hβ₂ : ∀ s ∈ I, (β₂ s, s) ∈ Ω ∧ HasDerivAt β₂ (charSpeedTwo k (u (β₂ s) s)) s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    fieldRiemannOne k u σ (β₂ t₁) t₁ = fieldRiemannOne k u σ (β₂ t₂) t₂ := by
  let g : ℝ → ℝ := fun s ↦ fieldRiemannOne k u σ (β₂ s) s
  have hg : ∀ s ∈ I, HasDerivAt g 0 s := by
    intro s hs
    obtain ⟨hmem, hβd⟩ := hβ₂ s hs
    obtain ⟨hut, hux, hσt, hσx, heq1, heq2⟩ := hsol (β₂ s) s hmem
    have hW : DifferentiableAt ℝ
        (fun p : ℝ × ℝ ↦ σ p.1 p.2 - k * u p.1 p.2) (β₂ s, s) :=
      (hσ_diff s hs).fun_sub ((hu_diff s hs).const_mul k)
    have hpath : HasDerivAt (fun r ↦ (β₂ r, r)) (charSpeedTwo k (u (β₂ s) s), 1) s :=
      hβd.prodMk (hasDerivAt_id' s)
    have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (β₂ r, r)) s hW.hasFDerivAt hpath
    have h1 : HasDerivAt (fun z ↦ σ z s - k * u z s)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ σ p.1 p.2 - k * u p.1 p.2) (β₂ s, s) (1, 0)) (β₂ s) := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (f := fun z ↦ (z, s)) (β₂ s) hW.hasFDerivAt
          (HasDerivAt.prodMk (hasDerivAt_id' (β₂ s)) (hasDerivAt_const (β₂ s) s))
    have h2 : HasDerivAt (fun r ↦ σ (β₂ s) r - k * u (β₂ s) r)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ σ p.1 p.2 - k * u p.1 p.2) (β₂ s, s) (0, 1)) s := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (β₂ s, r)) s hW.hasFDerivAt
          (HasDerivAt.prodMk (hasDerivAt_const s (β₂ s)) (hasDerivAt_id' s))
    have h1' : deriv (fun z ↦ σ z s - k * u z s) (β₂ s) =
        deriv (fun z ↦ σ z s) (β₂ s) - k * deriv (fun z ↦ u z s) (β₂ s) :=
      (hσx.hasDerivAt.fun_sub (hux.hasDerivAt.const_mul k)).deriv
    have h2' : deriv (fun r ↦ σ (β₂ s) r - k * u (β₂ s) r) s =
        deriv (fun r ↦ σ (β₂ s) r) s - k * deriv (fun r ↦ u (β₂ s) r) s :=
      (hσt.hasDerivAt.fun_sub (hut.hasDerivAt.const_mul k)).deriv
    have hdec : (charSpeedTwo k (u (β₂ s) s), (1 : ℝ)) =
        charSpeedTwo k (u (β₂ s) s) • ((1 : ℝ), 0) + (0, 1) := by ext <;> simp
    have hval : fderiv ℝ (fun p : ℝ × ℝ ↦ σ p.1 p.2 - k * u p.1 p.2) (β₂ s, s)
        (charSpeedTwo k (u (β₂ s) s), 1) = 0 := by
      rw [hdec, map_add, map_smul, smul_eq_mul, ← h1.deriv, ← h2.deriv, h1', h2']
      have halg := (riemannInvariant_transport_algebraic_identities k (u (β₂ s) s)
        (deriv (fun r ↦ u (β₂ s) r) s) (deriv (fun z ↦ u z s) (β₂ s))
        (deriv (fun r ↦ σ (β₂ s) r) s) (deriv (fun z ↦ σ z s) (β₂ s))).1
      rw [heq1, heq2] at halg
      linarith
    simpa [g, fieldRiemannOne, riemannInvariantOne, Function.comp_def, hval] using hcomp
  have hle := hI.norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun s hs ↦ (hg s hs).differentiableAt)
    (fun s hs ↦ by simp [(hg s hs).deriv]) ht₂ ht₁
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (hle.trans_eq (zero_mul _)))

/-- **Lemma (Lemma (1.5), part 3, `main.tex`, lines 199–206)**: along any `1`-characteristic
curve `x = β_1(t)` satisfying `β_1'(t) = λ_1(u(β_1(t), t)) = u(β_1(t), t) - k` in `Ω`, the
`2`-Riemann invariant `t ↦ w_2(u(β_1(t), t), σ(β_1(t), t))` has zero time derivative and is
constant on any convex time interval `I`. -/
theorem fieldRiemannTwo_const_along_firstCharacteristic
    {k : ℝ} {Ω : Set (ℝ × ℝ)} {I : Set ℝ} {u σ : ℝ → ℝ → ℝ} {β₁ : ℝ → ℝ}
    (hI : Convex ℝ I)
    (hsol : IsClassicalElastodynamicsSolution k Ω u σ)
    (hu_diff : ∀ s ∈ I, DifferentiableAt ℝ (Function.uncurry u) (β₁ s, s))
    (hσ_diff : ∀ s ∈ I, DifferentiableAt ℝ (Function.uncurry σ) (β₁ s, s))
    (hβ₁ : ∀ s ∈ I, (β₁ s, s) ∈ Ω ∧ HasDerivAt β₁ (charSpeedOne k (u (β₁ s) s)) s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    fieldRiemannTwo k u σ (β₁ t₁) t₁ = fieldRiemannTwo k u σ (β₁ t₂) t₂ := by
  let g : ℝ → ℝ := fun s ↦ fieldRiemannTwo k u σ (β₁ s) s
  have hg : ∀ s ∈ I, HasDerivAt g 0 s := by
    intro s hs
    obtain ⟨hmem, hβd⟩ := hβ₁ s hs
    obtain ⟨hut, hux, hσt, hσx, heq1, heq2⟩ := hsol (β₁ s) s hmem
    have hW : DifferentiableAt ℝ
        (fun p : ℝ × ℝ ↦ σ p.1 p.2 + k * u p.1 p.2) (β₁ s, s) :=
      (hσ_diff s hs).fun_add ((hu_diff s hs).const_mul k)
    have hpath : HasDerivAt (fun r ↦ (β₁ r, r)) (charSpeedOne k (u (β₁ s) s), 1) s :=
      hβd.prodMk (hasDerivAt_id' s)
    have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (β₁ r, r)) s hW.hasFDerivAt hpath
    have h1 : HasDerivAt (fun z ↦ σ z s + k * u z s)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ σ p.1 p.2 + k * u p.1 p.2) (β₁ s, s) (1, 0)) (β₁ s) := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (f := fun z ↦ (z, s)) (β₁ s) hW.hasFDerivAt
          (HasDerivAt.prodMk (hasDerivAt_id' (β₁ s)) (hasDerivAt_const (β₁ s) s))
    have h2 : HasDerivAt (fun r ↦ σ (β₁ s) r + k * u (β₁ s) r)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ σ p.1 p.2 + k * u p.1 p.2) (β₁ s, s) (0, 1)) s := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (β₁ s, r)) s hW.hasFDerivAt
          (HasDerivAt.prodMk (hasDerivAt_const s (β₁ s)) (hasDerivAt_id' s))
    have h1' : deriv (fun z ↦ σ z s + k * u z s) (β₁ s) =
        deriv (fun z ↦ σ z s) (β₁ s) + k * deriv (fun z ↦ u z s) (β₁ s) :=
      (hσx.hasDerivAt.fun_add (hux.hasDerivAt.const_mul k)).deriv
    have h2' : deriv (fun r ↦ σ (β₁ s) r + k * u (β₁ s) r) s =
        deriv (fun r ↦ σ (β₁ s) r) s + k * deriv (fun r ↦ u (β₁ s) r) s :=
      (hσt.hasDerivAt.fun_add (hut.hasDerivAt.const_mul k)).deriv
    have hdec : (charSpeedOne k (u (β₁ s) s), (1 : ℝ)) =
        charSpeedOne k (u (β₁ s) s) • ((1 : ℝ), 0) + (0, 1) := by ext <;> simp
    have hval : fderiv ℝ (fun p : ℝ × ℝ ↦ σ p.1 p.2 + k * u p.1 p.2) (β₁ s, s)
        (charSpeedOne k (u (β₁ s) s), 1) = 0 := by
      rw [hdec, map_add, map_smul, smul_eq_mul, ← h1.deriv, ← h2.deriv, h1', h2']
      have halg := (riemannInvariant_transport_algebraic_identities k (u (β₁ s) s)
        (deriv (fun r ↦ u (β₁ s) r) s) (deriv (fun z ↦ u z s) (β₁ s))
        (deriv (fun r ↦ σ (β₁ s) r) s) (deriv (fun z ↦ σ z s) (β₁ s))).2
      rw [heq1, heq2] at halg
      linarith
    simpa [g, fieldRiemannTwo, riemannInvariantTwo, Function.comp_def, hval] using hcomp
  have hle := hI.norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun s hs ↦ (hg s hs).differentiableAt)
    (fun s hs ↦ by simp [(hg s hs).deriv]) ht₂ ht₁
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (hle.trans_eq (zero_mul _)))

/-! ### 1.5 Non-degenerate classical solution and non-solution witnesses -/

/-- Explicit non-constant centered simple-wave solution `(u(x, t), σ(x, t)) = (x/t + k, k(x/t + k))`
of the nonlinear elastodynamics system (1.1) on the quarter plane `x > 0, t > 0`: it lies on the
`1`-Riemann invariant level set `w_1 = 0` while `w_2(x, t) = 2 k (x/t + k)` varies genuinely in
both `x` and `t`. -/
theorem isClassicalElastodynamicsSolution_centeredRarefaction (k : ℝ) :
    IsClassicalElastodynamicsSolution k quarterPlane
      (fun x t ↦ x / t + k) (fun x t ↦ k * (x / t + k)) := by
  intro x t ⟨_, ht⟩
  have hne : t ≠ 0 := ht.ne'
  have hut : HasDerivAt (fun s : ℝ ↦ x / s + k) (-x / t ^ 2) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x * s⁻¹) (x * (-(t ^ 2)⁻¹)) t :=
      (hasDerivAt_inv hne).const_mul x
    have h2 : HasDerivAt (fun s : ℝ ↦ x / s + k) (x * (-(t ^ 2)⁻¹)) t := by
      simpa [div_eq_mul_inv] using h1.add_const k
    convert h2 using 1
    ring
  have hux : HasDerivAt (fun z : ℝ ↦ z / t + k) (1 / t) x :=
    ((hasDerivAt_id' x).div_const t).add_const k
  have hσt : HasDerivAt (fun s : ℝ ↦ k * (x / s + k)) (k * (-x / t ^ 2)) t :=
    hut.const_mul k
  have hσx : HasDerivAt (fun z : ℝ ↦ k * (z / t + k)) (k * (1 / t)) x :=
    hux.const_mul k
  refine ⟨hut.differentiableAt, hux.differentiableAt, hσt.differentiableAt, hσx.differentiableAt,
    ?_, ?_⟩
  · rw [hut.deriv, hux.deriv, hσx.deriv]
    field_simp [hne]
    ring
  · rw [hσt.deriv, hσx.deriv, hux.deriv]
    field_simp [hne]
    ring

/-- Negative witness: pure temporal growth `u(x, t) = t`, `σ(x, t) = 0` is NOT a classical solution
of system (1.1) on the quarter plane. -/
theorem not_isClassicalElastodynamicsSolution_timeLinear (k : ℝ) :
    ¬ IsClassicalElastodynamicsSolution k quarterPlane (fun _ t ↦ t) (fun _ _ ↦ 0) := by
  intro h
  obtain ⟨_, _, _, _, heq1, _⟩ := h 1 1 ⟨zero_lt_one, zero_lt_one⟩
  have hdt : deriv (fun s : ℝ ↦ s) 1 = 1 := (hasDerivAt_id' (1 : ℝ)).deriv
  have hdx : deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 = 0 := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).deriv
  have hdσ : deriv (fun _ : ℝ ↦ (0 : ℝ)) 1 = 0 := (hasDerivAt_const (1 : ℝ) (0 : ℝ)).deriv
  rw [hdt, hdx, hdσ] at heq1
  norm_num at heq1

end Papers.arxiv_2408_08748
