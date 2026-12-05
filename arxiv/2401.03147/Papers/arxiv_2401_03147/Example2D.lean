module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Fu, Min Tang, "A fast offline/online
   forward solver for stationary transport equation with multiple inflow boundary conditions and
   varying coefficients", arXiv:2401.03147v1, https://arxiv.org/abs/2401.03147v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Constructions
public import Papers.arxiv_2401_03147.CellBasis2D

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 Example 2: Oblique Three-Wave Solution, Spectral Order, and Basis Contrast

Formalizes the oblique discrete-ordinate plane-wave operator and the Section 5.2 Example 2
three-wave exact transport solution (`\eqref{es}`, `main.tex:1544–1554`) of `arXiv:2401.03147v1`
under standard Lean axioms:

1. **General Oblique & Three-Wave PDE**: `obliqueExpField`, `obliqueExpField_solvesPDE`,
   `example2ExactSolution`, `example2ExactSolution_eq_oblique_add_modes`,
   `example2_exactSolution_solvesPDE`, and `transportEigMatrix_secular_eigenpair`.
2. **Full `S_1` (`N = 1`) Verification for All `0 < ε` with `ε² < 2`** (`example2_sn2D_one_of_eps`)
   and explicit `ε = 1` specialization (`example2_sn2D_one_solvesPDE`):
   - non-characteristic oblique direction `(1 / 2) c_m + (√3 / 2) s_m ≠ 0`;
   - unit sup-norm eigenvectors `‖ζ‖ = ‖ξ‖ = ‖η‖ = 1` (`Pi` `ℓ^∞` norm on `Fin 4 → ℝ`);
   - proof that `τ = √(3 (2 + ε²) - 3 √(4 + 2 ε² + ε⁴))` (so `√(9 - 3 √7)` at `ε = 1`) is the
     smallest positive eigenvalue of `C.obliqueEigMatrix Q (1 / 2) (√3 / 2)`;
   - proof that `√3` is the second smallest positive eigenvalue of both `C.matLambdaC Q` and
     `C.matLambdaS Q` (strictly above `ε √(3 / 2)`);
   - exact PDE satisfaction `C.SolvesPDE`; and
   - exact basis membership of the horizontal and vertical `√3` waves (`modes 1` and `modes 5` of
     `sn2D_one_cellBasis C`) contrasted with proof that the oblique wave does not lie in the
     linear span of `sn2D_one_cellBasis C`.

## Main declarations

- `Papers.arxiv_2401_03147.obliqueExpField`, `obliqueExpField_solvesPDE`,
  `example2ExactSolution`, `example2ExactSolution_eq_oblique_add_modes`,
  `example2_exactSolution_solvesPDE`, `transportEigMatrix_secular_eigenpair`.
- `Papers.arxiv_2401_03147.example2Cell`, `example2ObliqueDir`, `example2Tau`,
  `example2Zeta`, `example2Xi`, `example2Eta`, `example2_sn2D_one_of_eps`,
  `example2_sn2D_one_solvesPDE`.

## Source correspondence

- Section 5.2 Example 2 (`\label{es}`, `main.tex:1544–1554`): `obliqueExpField`,
  `example2ExactSolution`, `example2_exactSolution_solvesPDE`, `example2_sn2D_one_of_eps`,
  `example2_sn2D_one_solvesPDE`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_03147

open scoped BigOperators Matrix
open Real Finset

/-! ### 1. General Oblique Plane-Wave Modes and Three-Wave Superposition -/

/-- Oblique exponential plane-wave field
`exp((cosθ * τ * (x - x₀) + sinθ * τ * (y - y₀)) / ε) * ζ_m` anchored at `(x₀, y₀)`. -/
@[expose] noncomputable def obliqueExpField {Mbar : ℕ} (C : Cell2D)
    (x₀ y₀ cosθ sinθ τ : ℝ) (ζ : Fin Mbar → ℝ) (x y : ℝ) (m : Fin Mbar) : ℝ :=
  Real.exp ((cosθ * τ * (x - x₀) + sinθ * τ * (y - y₀)) / C.eps) * ζ m

/-- Unfolding formula for `obliqueExpField`. -/
theorem obliqueExpField_def {Mbar : ℕ} (C : Cell2D) (x₀ y₀ cosθ sinθ τ : ℝ)
    (ζ : Fin Mbar → ℝ) (x y : ℝ) (m : Fin Mbar) :
    obliqueExpField C x₀ y₀ cosθ sinθ τ ζ x y m =
      Real.exp ((cosθ * τ * (x - x₀) + sinθ * τ * (y - y₀)) / C.eps) * ζ m :=
  rfl

/-- Any oblique exponential mode whose profile `ζ` is an eigenvector of
`C.obliqueEigMatrix Q cosθ sinθ` with eigenvalue `τ` along a non-characteristic direction
`∀ m, cosθ * c_m + sinθ * s_m ≠ 0` solves the 2D discrete-ordinate transport PDE on `ℝ²`. -/
theorem obliqueExpField_solvesPDE {Mbar : ℕ} {C : Cell2D} {Q : Quad2D Mbar}
    {x₀ y₀ cosθ sinθ τ : ℝ} {ζ : Fin Mbar → ℝ}
    (hv : ∀ m, cosθ * Q.c m + sinθ * Q.s m ≠ 0)
    (heig : C.obliqueEigMatrix Q cosθ sinθ *ᵥ ζ = τ • ζ) :
    C.SolvesPDE Q (obliqueExpField C x₀ y₀ cosθ sinθ τ ζ) := by
  intro x y m
  simp only [obliqueExpField_def]
  set E := Real.exp ((cosθ * τ * (x - x₀) + sinθ * τ * (y - y₀)) / C.eps)
  have hlinx : HasDerivAt
      (fun t ↦ (cosθ * τ * (t - x₀) + sinθ * τ * (y - y₀)) / C.eps)
      (cosθ * (τ / C.eps)) x := by
    have h1 : HasDerivAt (fun t ↦ cosθ * τ * (t - x₀)) (cosθ * τ) x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).const_mul (cosθ * τ)
    have h2 := (h1.add_const (sinθ * τ * (y - y₀))).div_const C.eps
    convert h2 using 1
    ring
  have hliny : HasDerivAt
      (fun t ↦ (cosθ * τ * (x - x₀) + sinθ * τ * (t - y₀)) / C.eps)
      (sinθ * (τ / C.eps)) y := by
    have h1 : HasDerivAt (fun t ↦ sinθ * τ * (t - y₀)) (sinθ * τ) y := by
      simpa using ((hasDerivAt_id y).sub_const y₀).const_mul (sinθ * τ)
    have h2 := ((h1.const_add (cosθ * τ * (x - x₀)))).div_const C.eps
    convert h2 using 1
    ring
  have hdx : HasDerivAt
      (fun t ↦ Real.exp ((cosθ * τ * (t - x₀) + sinθ * τ * (y - y₀)) / C.eps) * ζ m)
      (E * (cosθ * (τ / C.eps)) * ζ m) x := by
    simpa [E, mul_assoc] using (hlinx.exp).mul_const (ζ m)
  have hdy : HasDerivAt
      (fun t ↦ Real.exp ((cosθ * τ * (x - x₀) + sinθ * τ * (t - y₀)) / C.eps) * ζ m)
      (E * (sinθ * (τ / C.eps)) * ζ m) y := by
    simpa [E, mul_assoc] using (hliny.exp).mul_const (ζ m)
  refine ⟨_, _, hdx, hdy, ?_⟩
  rw [C.obliqueEigMatrix_def] at heig
  have hbal := transportEigenpair_balance C.eps_pos.ne' hv heig m
  have hsum : (∑ k : Fin Mbar, Q.omega k * (E * ζ k)) = E * ∑ k : Fin Mbar, Q.omega k * ζ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  calc Q.c m * (E * (cosθ * (τ / C.eps)) * ζ m) +
        Q.s m * (E * (sinθ * (τ / C.eps)) * ζ m) + (C.sigmaT / C.eps) * (E * ζ m)
      = E * ((cosθ * Q.c m + sinθ * Q.s m) * (τ / C.eps) * ζ m +
          (C.sigmaT / C.eps) * ζ m) := by ring
    _ = E * ((C.sigmaT / C.eps - C.eps * C.sigmaA) * ∑ k, Q.omega k * ζ k) := by rw [hbal]
    _ = (C.sigmaT / C.eps - C.eps * C.sigmaA) * (E * ∑ k, Q.omega k * ζ k) := by ring

/-- Three-wave superposition `ζ exp(((1/2) τ (x - 1) + (√3 / 2) τ (y - 1)) / ε) +
ξ exp(lam (x - 1) / ε) + η exp(nu (y - 1) / ε)` anchored at `(1, 1)` along oblique angle `π / 3`
plus horizontal and vertical boundary layers. -/
@[expose] noncomputable def example2ExactSolution {Mbar : ℕ} (C : Cell2D)
    (τ lam nu : ℝ) (ζ ξ η : Fin Mbar → ℝ) (x y : ℝ) (m : Fin Mbar) : ℝ :=
  obliqueExpField C 1 1 (1 / 2) (Real.sqrt 3 / 2) τ ζ x y m +
    Real.exp (lam * (x - 1) / C.eps) * ξ m +
    Real.exp (nu * (y - 1) / C.eps) * η m

/-- Unfolding formula for `example2ExactSolution`. -/
theorem example2ExactSolution_def {Mbar : ℕ} (C : Cell2D)
    (τ lam nu : ℝ) (ζ ξ η : Fin Mbar → ℝ) (x y : ℝ) (m : Fin Mbar) :
    example2ExactSolution C τ lam nu ζ ξ η x y m =
      obliqueExpField C 1 1 (1 / 2) (Real.sqrt 3 / 2) τ ζ x y m +
        Real.exp (lam * (x - 1) / C.eps) * ξ m +
        Real.exp (nu * (y - 1) / C.eps) * η m :=
  rfl

/-- When `xR = 1`, `yT = 1`, `0 ≤ lam`, and `0 ≤ nu`, the horizontal and vertical components of
`example2ExactSolution` coincide directly with `Mode2D.expX lam ξ` and `Mode2D.expY nu η`. -/
theorem example2ExactSolution_eq_oblique_add_modes {Mbar : ℕ} (C : Cell2D) (Q : Quad2D Mbar)
    {τ lam nu : ℝ} (ζ ξ η : Fin Mbar → ℝ)
    (hxR : C.xR = 1) (hyT : C.yT = 1) (hlam : 0 ≤ lam) (hnu : 0 ≤ nu)
    (x y : ℝ) (m : Fin Mbar) :
    example2ExactSolution C τ lam nu ζ ξ η x y m =
      obliqueExpField C 1 1 (1 / 2) (Real.sqrt 3 / 2) τ ζ x y m +
        (Mode2D.expX lam ξ).eval C Q x y m +
        (Mode2D.expY nu η).eval C Q x y m := by
  simp only [example2ExactSolution_def, Mode2D.eval_expX, Mode2D.eval_expY,
    not_lt.mpr hlam, not_lt.mpr hnu, ↓reduceIte, hxR, hyT]

/-- Exact PDE verification for `example2ExactSolution` whenever `(1/2) c_m + (√3/2) s_m`, `c_m`,
and `s_m` are nonvanishing and `(τ, ζ)`, `(lam, ξ)`, `(nu, η)` are eigenpairs of
`obliqueEigMatrix`, `matLambdaC`, and `matLambdaS`. -/
theorem example2_exactSolution_solvesPDE {Mbar : ℕ} {C : Cell2D} {Q : Quad2D Mbar}
    {τ lam nu : ℝ} {ζ ξ η : Fin Mbar → ℝ}
    (hoblique : ∀ m, (1 / 2 : ℝ) * Q.c m + (Real.sqrt 3 / 2) * Q.s m ≠ 0)
    (hc : ∀ m, Q.c m ≠ 0) (hs : ∀ m, Q.s m ≠ 0)
    (hζ : C.obliqueEigMatrix Q (1 / 2) (Real.sqrt 3 / 2) *ᵥ ζ = τ • ζ)
    (hξ : C.matLambdaC Q *ᵥ ξ = lam • ξ)
    (hη : C.matLambdaS Q *ᵥ η = nu • η) :
    C.SolvesPDE Q (example2ExactSolution C τ lam nu ζ ξ η) := by
  have h1 : C.SolvesPDE Q (obliqueExpField C 1 1 (1 / 2) (Real.sqrt 3 / 2) τ ζ) :=
    obliqueExpField_solvesPDE hoblique hζ
  have hc1 : ∀ m, 1 * Q.c m + 0 * Q.s m ≠ 0 := fun m ↦ by simpa using hc m
  have hs1 : ∀ m, 0 * Q.c m + 1 * Q.s m ≠ 0 := fun m ↦ by simpa using hs m
  have hξ' : C.obliqueEigMatrix Q 1 0 *ᵥ ξ = lam • ξ := by
    have heq : C.obliqueEigMatrix Q 1 0 = C.matLambdaC Q := by
      rw [C.obliqueEigMatrix_def, C.matLambdaC_def]
      congr 1; ext m; ring
    exact heq ▸ hξ
  have hη' : C.obliqueEigMatrix Q 0 1 *ᵥ η = nu • η := by
    have heq : C.obliqueEigMatrix Q 0 1 = C.matLambdaS Q := by
      rw [C.obliqueEigMatrix_def, C.matLambdaS_def]
      congr 1; ext m; ring
    exact heq ▸ hη
  have h2 := obliqueExpField_solvesPDE (x₀ := 1) (y₀ := 1) hc1 hξ'
  have h3 := obliqueExpField_solvesPDE (x₀ := 1) (y₀ := 1) hs1 hη'
  have hsum := (h1.add h2).add h3
  have hfun : example2ExactSolution C τ lam nu ζ ξ η =
      (fun x y m ↦
        (obliqueExpField C 1 1 (1 / 2) (Real.sqrt 3 / 2) τ ζ x y m +
          obliqueExpField C 1 1 1 0 lam ξ x y m) +
          obliqueExpField C 1 1 0 1 nu η x y m) := by
    ext x y m
    simp only [example2ExactSolution_def, obliqueExpField_def]
    ring_nf
  exact hfun ▸ hsum

/-- Secular-equation construction of an eigenvector `(σ_T - ε² σ_a) / (σ_T + τ v_m)` of
`transportEigMatrix v ω σT σa ε` with eigenvalue `τ`. -/
theorem transportEigMatrix_secular_eigenpair {n : ℕ} {v ω : Fin n → ℝ}
    {σT σa ε τ : ℝ} (hv : ∀ m, v m ≠ 0) (hden : ∀ m, σT + τ * v m ≠ 0)
    (hsec : ∑ k : Fin n, ω k * ((σT - ε ^ 2 * σa) / (σT + τ * v k)) = 1) :
    transportEigMatrix v ω σT σa ε *ᵥ (fun m ↦ (σT - ε ^ 2 * σa) / (σT + τ * v m)) =
      τ • (fun m ↦ (σT - ε ^ 2 * σa) / (σT + τ * v m)) := by
  funext m
  rw [transportEigMatrix_mulVec_apply, hsec, Pi.smul_apply, smul_eq_mul]
  set z := (σT - ε ^ 2 * σa) / (σT + τ * v m)
  have hz : z * (σT + τ * v m) = σT - ε ^ 2 * σa := div_mul_cancel₀ _ (hden m)
  have hsub : (σT - ε ^ 2 * σa) * 1 - σT * z = v m * (τ * z) := by rw [← hz]; ring
  rw [hsub, inv_mul_cancel_left₀ (hv m)]

/-! ### 2. Example 2 Unit Square Setup, Spectral Ordering, and `S_1` Basis Contrast -/

/-- Unit-square Example 2 cell `[0, 1] × [0, 1]` with `σ_T = 1`, `σ_a = 1 / 2`, and `eps = ε`. -/
@[expose] noncomputable def example2Cell (ε : ℝ) (hε : 0 < ε) : Cell2D where
  xL := 0
  xR := 1
  yB := 0
  yT := 1
  sigmaT := 1
  sigmaA := 1 / 2
  eps := ε
  xL_lt_xR := by norm_num
  yB_lt_yT := by norm_num
  sigmaT_pos := by norm_num
  sigmaA_nonneg := by norm_num
  eps_pos := hε

@[simp] theorem example2Cell_xL (ε : ℝ) (hε : 0 < ε) : (example2Cell ε hε).xL = 0 := rfl
@[simp] theorem example2Cell_xR (ε : ℝ) (hε : 0 < ε) : (example2Cell ε hε).xR = 1 := rfl
@[simp] theorem example2Cell_yB (ε : ℝ) (hε : 0 < ε) : (example2Cell ε hε).yB = 0 := rfl
@[simp] theorem example2Cell_yT (ε : ℝ) (hε : 0 < ε) : (example2Cell ε hε).yT = 1 := rfl
@[simp] theorem example2Cell_sigmaT (ε : ℝ) (hε : 0 < ε) : (example2Cell ε hε).sigmaT = 1 := rfl
@[simp] theorem example2Cell_sigmaA (ε : ℝ) (hε : 0 < ε) :
    (example2Cell ε hε).sigmaA = 1 / 2 := rfl
@[simp] theorem example2Cell_eps (ε : ℝ) (hε : 0 < ε) : (example2Cell ε hε).eps = ε := rfl

/-- Oblique advection speeds `(1 / 2) c_m + (√3 / 2) s_m` for the four-direction `S_1`
quadrature along direction angle `π / 3`. -/
@[expose] noncomputable def example2ObliqueDir (m : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (sn2D (N := 1) le_rfl).c m + (Real.sqrt 3 / 2) * (sn2D (N := 1) le_rfl).s m

/-- Unfolding formula for `example2ObliqueDir`. -/
theorem example2ObliqueDir_def (m : Fin 4) :
    example2ObliqueDir m =
      (1 / 2 : ℝ) * (sn2D (N := 1) le_rfl).c m +
        (Real.sqrt 3 / 2) * (sn2D (N := 1) le_rfl).s m := rfl

/-- Smallest positive oblique eigenvalue `√(3 (2 + ε²) - 3 √(4 + 2 ε² + ε⁴))` of
`C.obliqueEigMatrix (sn2D (N := 1) le_rfl) (1 / 2) (√3 / 2)` for Example 2. -/
@[expose] noncomputable def example2Tau (ε : ℝ) : ℝ :=
  Real.sqrt (3 * (2 + ε ^ 2) - 3 * Real.sqrt (4 + 2 * ε ^ 2 + ε ^ 4))

/-- Unfolding formula for `example2Tau`. -/
theorem example2Tau_def (ε : ℝ) :
    example2Tau ε = Real.sqrt (3 * (2 + ε ^ 2) - 3 * Real.sqrt (4 + 2 * ε ^ 2 + ε ^ 4)) := rfl

/-- At `ε = 1`, `example2Tau 1 = √(9 - 3 √7)`. -/
theorem example2Tau_one : example2Tau 1 = Real.sqrt (9 - 3 * Real.sqrt 7) := by
  rw [example2Tau_def]; congr 1; norm_num

/-- Normalized oblique eigenvector `ζ_m = (1 - τ v_0) / (1 + τ v_m)` with `‖ζ‖ = 1`
(`ζ_2 = 1`). -/
@[expose] noncomputable def example2Zeta (ε : ℝ) (m : Fin 4) : ℝ :=
  (1 - example2Tau ε * example2ObliqueDir 0) / (1 + example2Tau ε * example2ObliqueDir m)

/-- Unfolding formula for `example2Zeta`. -/
theorem example2Zeta_def (ε : ℝ) (m : Fin 4) :
    example2Zeta ε m =
      (1 - example2Tau ε * example2ObliqueDir 0) /
        (1 + example2Tau ε * example2ObliqueDir m) := rfl

/-- Unit-sup-norm horizontal `Λ^c` eigenvector `![0, 1, -1, 0]` for eigenvalue `√3`. -/
@[expose] def example2Xi : Fin 4 → ℝ := ![0, 1, -1, 0]

/-- Unfolding formula for `example2Xi`. -/
theorem example2Xi_def : example2Xi = ![0, 1, -1, 0] := rfl

/-- Unit-sup-norm vertical `Λ^s` eigenvector `![0, 0, 1, -1]` for eigenvalue `√3`. -/
@[expose] def example2Eta : Fin 4 → ℝ := ![0, 0, 1, -1]

/-- Unfolding formula for `example2Eta`. -/
theorem example2Eta_def : example2Eta = ![0, 0, 1, -1] := rfl

private lemma fin4_cases (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
  fin_cases m <;> simp

private lemma fin8_cases (k : Fin 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
  fin_cases k <;> simp

private lemma norm_eq_one_of_fin4 {f : Fin 4 → ℝ} (hle : ∀ m, |f m| ≤ 1)
    {m₀ : Fin 4} (heq : |f m₀| = 1) : ‖f‖ = 1 :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun m ↦ by simpa [Real.norm_eq_abs] using hle m)
    (by simpa [Real.norm_eq_abs, heq] using norm_le_pi_norm f m₀)

private lemma example2_v_props :
    example2ObliqueDir 0 = (1 + Real.sqrt 3) / (2 * Real.sqrt 3) ∧
      example2ObliqueDir 1 = (-1 + Real.sqrt 3) / (2 * Real.sqrt 3) ∧
      example2ObliqueDir 2 = -example2ObliqueDir 0 ∧
      example2ObliqueDir 3 = -example2ObliqueDir 1 ∧
      0 < example2ObliqueDir 1 ∧ example2ObliqueDir 1 < example2ObliqueDir 0 ∧
      example2ObliqueDir 0 ^ 2 = (2 + Real.sqrt 3) / 6 ∧
      example2ObliqueDir 1 ^ 2 = (2 - Real.sqrt 3) / 6 := by
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_gt : 1 < Real.sqrt 3 := by nlinarith only [hs3_sq, hs3_pos]
  have hv0 : example2ObliqueDir 0 = (1 + Real.sqrt 3) / (2 * Real.sqrt 3) := by
    rw [example2ObliqueDir_def, sn2D_one_c, sn2D_one_s]; simp; field_simp [hs3]
  have hv1 : example2ObliqueDir 1 = (-1 + Real.sqrt 3) / (2 * Real.sqrt 3) := by
    rw [example2ObliqueDir_def, sn2D_one_c, sn2D_one_s]; simp; field_simp [hs3]
  have hv2 : example2ObliqueDir 2 = -example2ObliqueDir 0 := by
    rw [example2ObliqueDir_def, example2ObliqueDir_def, sn2D_one_c, sn2D_one_s]; simp; ring
  have hv3 : example2ObliqueDir 3 = -example2ObliqueDir 1 := by
    rw [example2ObliqueDir_def, example2ObliqueDir_def, sn2D_one_c, sn2D_one_s]; simp; ring
  refine ⟨hv0, hv1, hv2, hv3, ?_, ?_, ?_, ?_⟩
  · rw [hv1]; exact div_pos (by linarith) (by positivity)
  · rw [hv0, hv1]; exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · rw [hv0, div_pow, mul_pow, hs3_sq]
    have hnum : (1 + Real.sqrt 3) ^ 2 = 4 + 2 * Real.sqrt 3 := by nlinarith only [hs3_sq]
    rw [hnum]; ring
  · rw [hv1, div_pow, mul_pow, hs3_sq]
    have hnum : (-1 + Real.sqrt 3) ^ 2 = 4 - 2 * Real.sqrt 3 := by nlinarith only [hs3_sq]
    rw [hnum]; ring

private lemma example2_v_ne_zero :
    (∀ m, example2ObliqueDir m ≠ 0) ∧
      (∀ m k, m ≠ k → example2ObliqueDir m ≠ example2ObliqueDir k) := by
  obtain ⟨_, _, hv2, hv3, hv1_pos, hv1_lt, _, _⟩ := example2_v_props
  have hv0_pos : 0 < example2ObliqueDir 0 := hv1_pos.trans hv1_lt
  refine ⟨fun m ↦ ?_, fun m k hmk ↦ ?_⟩
  · rcases fin4_cases m with rfl | rfl | rfl | rfl
    · exact hv0_pos.ne'
    · exact hv1_pos.ne'
    · rw [hv2]; exact neg_ne_zero.mpr hv0_pos.ne'
    · rw [hv3]; exact neg_ne_zero.mpr hv1_pos.ne'
  · rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      try exact absurd rfl hmk
    all_goals linarith [hv2, hv3, hv1_pos, hv1_lt, hv0_pos]

private lemma example2Tau_props {ε : ℝ} (hε : 0 < ε) (hε2 : ε ^ 2 < 2) :
    0 < example2Tau ε ∧
      example2Tau ε ^ 2 = 3 * (2 + ε ^ 2) - 3 * Real.sqrt (4 + 2 * ε ^ 2 + ε ^ 4) ∧
      0 < 1 - example2Tau ε * example2ObliqueDir 0 ∧
      0 < 1 - example2Tau ε * example2ObliqueDir 1 ∧
      0 < 1 + example2Tau ε * example2ObliqueDir 1 ∧
      0 < 1 + example2Tau ε * example2ObliqueDir 0 ∧
      example2Tau ε ^ 4 - 6 * (2 + ε ^ 2) * example2Tau ε ^ 2 + 18 * ε ^ 2 = 0 := by
  obtain ⟨_, _, _, _, hv1_pos, hv1_lt, hv0_sq, _⟩ := example2_v_props
  have hv0_pos : 0 < example2ObliqueDir 0 := hv1_pos.trans hv1_lt
  have hdisc_pos : 0 < 4 + 2 * ε ^ 2 + ε ^ 4 := by positivity
  set r := Real.sqrt (4 + 2 * ε ^ 2 + ε ^ 4)
  have hr_sq : r ^ 2 = 4 + 2 * ε ^ 2 + ε ^ 4 := Real.sq_sqrt hdisc_pos.le
  have hr_lt : r < 2 + ε ^ 2 := by
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have h2_pos : 0 < 2 + ε ^ 2 := by positivity
    have hlt_sq : r ^ 2 < (2 + ε ^ 2) ^ 2 := by
      rw [hr_sq]; nlinarith only [sq_pos_of_pos hε]
    nlinarith only [hlt_sq, hr_nn, h2_pos]
  have harg_pos : 0 < 3 * (2 + ε ^ 2) - 3 * r := by linarith
  have hτ_pos : 0 < example2Tau ε := Real.sqrt_pos.mpr harg_pos
  have hτ_sq : example2Tau ε ^ 2 = 3 * (2 + ε ^ 2) - 3 * r := Real.sq_sqrt harg_pos.le
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have h2s3 : 3 < 2 * Real.sqrt 3 := by nlinarith only [hs3_sq, hs3_pos]
  have hlb_sq : (2 * Real.sqrt 3 + ε ^ 2 - 2) ^ 2 < r ^ 2 := by
    have hgap : 0 < 2 * (2 * Real.sqrt 3 - 3) * (2 - ε ^ 2) :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr h2s3)) (sub_pos.mpr hε2)
    rw [hr_sq]; nlinarith only [hgap, hs3_sq]
  have hlb : 2 * Real.sqrt 3 + ε ^ 2 - 2 < r := by
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith only [hlb_sq, hr_nn]
  have hτ_ub : example2Tau ε ^ 2 < 12 - 6 * Real.sqrt 3 := by linarith
  have hrhs : (12 - 6 * Real.sqrt 3) * example2ObliqueDir 0 ^ 2 = 1 := by
    rw [hv0_sq]; nlinarith only [hs3_sq]
  have hprod_lt : example2Tau ε ^ 2 * example2ObliqueDir 0 ^ 2 < 1 := by
    have hmul := mul_lt_mul_of_pos_right hτ_ub (sq_pos_of_pos hv0_pos)
    exact hmul.trans_eq hrhs
  have htv0_pos : 0 < example2Tau ε * example2ObliqueDir 0 := mul_pos hτ_pos hv0_pos
  have htv0_sq : (example2Tau ε * example2ObliqueDir 0) ^ 2 < 1 := by nlinarith only [hprod_lt]
  have hm0 : 0 < 1 - example2Tau ε * example2ObliqueDir 0 := by
    have : example2Tau ε * example2ObliqueDir 0 < 1 := by nlinarith only [htv0_sq, htv0_pos]
    linarith
  have hm1 : 0 < 1 - example2Tau ε * example2ObliqueDir 1 :=
    by linarith [mul_lt_mul_of_pos_left hv1_lt hτ_pos]
  have hp1 : 0 < 1 + example2Tau ε * example2ObliqueDir 1 :=
    by linarith [mul_pos hτ_pos hv1_pos]
  have hp0 : 0 < 1 + example2Tau ε * example2ObliqueDir 0 := by linarith
  have hpoly : example2Tau ε ^ 4 - 6 * (2 + ε ^ 2) * example2Tau ε ^ 2 + 18 * ε ^ 2 = 0 := by
    have hsq : (example2Tau ε ^ 2 - 3 * (2 + ε ^ 2)) ^ 2 = (3 * r) ^ 2 := by rw [hτ_sq]; ring
    rw [mul_pow, hr_sq] at hsq
    linarith
  exact ⟨hτ_pos, hτ_sq, hm0, hm1, hp1, hp0, hpoly⟩

private lemma pair_recip_sum {a b : ℝ} (ha : 1 + a ≠ 0) (hb : 1 - a ≠ 0) :
    b / (1 + a) + b / (1 - a) = 2 * b / (1 - a ^ 2) := by
  have hsq : 1 - a ^ 2 ≠ 0 := by
    have h : 1 - a ^ 2 = (1 + a) * (1 - a) := by ring
    rw [h]; exact mul_ne_zero ha hb
  field_simp [ha, hb, hsq]; ring

private lemma quartic_secular_zero {g u v0sq v1sq : ℝ}
    (h1 : 1 - u * v0sq ≠ 0) (h2 : 1 - u * v1sq ≠ 0)
    (hsum : v0sq + v1sq = 2 / 3) (hprod : v0sq * v1sq = 1 / 36) :
    (1 / 4 : ℝ) * (2 * g / (1 - u * v0sq)) + (1 / 4 : ℝ) * (2 * g / (1 - u * v1sq)) = 1 ↔
      u ^ 2 - 24 * u + 36 = 36 * g * (1 - u / 3) := by
  have h12 : (1 - u * v0sq) * (1 - u * v1sq) ≠ 0 := mul_ne_zero h1 h2
  have hlhs :
      (1 / 4 : ℝ) * (2 * g / (1 - u * v0sq)) + (1 / 4 : ℝ) * (2 * g / (1 - u * v1sq)) =
        (g * (1 - u * (v0sq + v1sq) / 2)) / ((1 - u * v0sq) * (1 - u * v1sq)) := by
    field_simp [h1, h2]; ring
  rw [hlhs, div_eq_one_iff_eq h12]
  have hden : (1 - u * v0sq) * (1 - u * v1sq) = 1 - (2 / 3 : ℝ) * u + (1 / 36 : ℝ) * u ^ 2 := by
    calc (1 - u * v0sq) * (1 - u * v1sq)
        = 1 - u * (v0sq + v1sq) + u ^ 2 * (v0sq * v1sq) := by ring
      _ = 1 - (2 / 3 : ℝ) * u + (1 / 36 : ℝ) * u ^ 2 := by rw [hsum, hprod]; ring
  rw [hsum, hden]
  constructor <;> intro h <;> linarith

private lemma example2_oblique_eigenpair_and_norm {ε : ℝ} (hε : 0 < ε) (hε2 : ε ^ 2 < 2) :
    let C := example2Cell ε hε
    let Q := sn2D (N := 1) le_rfl
    C.obliqueEigMatrix Q (1 / 2) (Real.sqrt 3 / 2) *ᵥ example2Zeta ε =
        example2Tau ε • example2Zeta ε ∧
      ‖example2Zeta ε‖ = 1 ∧ example2Zeta ε 2 = 1 ∧
      ∀ m, 0 < example2Zeta ε m ∧ example2Zeta ε m ≤ 1 := by
  intro C Q
  set τ := example2Tau ε
  obtain ⟨_, _, hv2, hv3, hv1_pos, hv1_lt, hv0_sq, hv1_sq⟩ := example2_v_props
  obtain ⟨hτ_pos, _, hm0, hm1, hp1, hp0, hpoly⟩ := example2Tau_props hε hε2
  have hv_ne := example2_v_ne_zero.1
  have hden : ∀ m, (1 : ℝ) + τ * example2ObliqueDir m ≠ 0 := fun m ↦ by
    rcases fin4_cases m with rfl | rfl | rfl | rfl
    · exact hp0.ne'
    · exact hp1.ne'
    · rw [hv2]; linarith
    · rw [hv3]; linarith
  have hsec : ∑ k : Fin 4,
      Q.omega k * ((1 - ε ^ 2 * (1 / 2 : ℝ)) / (1 + τ * example2ObliqueDir k)) = 1 := by
    rw [Fin.sum_univ_four]
    simp only [Q, sn2D_one_omega, hv2, hv3, mul_neg, ← sub_eq_add_neg]
    set g := 1 - ε ^ 2 * (1 / 2 : ℝ)
    have hr0 : (1 / 4 : ℝ) * (g / (1 + τ * example2ObliqueDir 0)) +
        (1 / 4 : ℝ) * (g / (1 - τ * example2ObliqueDir 0)) =
        (1 / 4 : ℝ) * (2 * g / (1 - τ ^ 2 * example2ObliqueDir 0 ^ 2)) := by
      dsimp only [τ]; rw [← mul_add, pair_recip_sum hp0.ne' hm0.ne']; ring
    have hr1 : (1 / 4 : ℝ) * (g / (1 + τ * example2ObliqueDir 1)) +
        (1 / 4 : ℝ) * (g / (1 - τ * example2ObliqueDir 1)) =
        (1 / 4 : ℝ) * (2 * g / (1 - τ ^ 2 * example2ObliqueDir 1 ^ 2)) := by
      dsimp only [τ]; rw [← mul_add, pair_recip_sum hp1.ne' hm1.ne']; ring
    have hre : (1 / 4 : ℝ) * (g / (1 + τ * example2ObliqueDir 0)) +
        (1 / 4 : ℝ) * (g / (1 + τ * example2ObliqueDir 1)) +
        (1 / 4 : ℝ) * (g / (1 - τ * example2ObliqueDir 0)) +
        (1 / 4 : ℝ) * (g / (1 - τ * example2ObliqueDir 1)) =
        (1 / 4 : ℝ) * (2 * g / (1 - τ ^ 2 * example2ObliqueDir 0 ^ 2)) +
          (1 / 4 : ℝ) * (2 * g / (1 - τ ^ 2 * example2ObliqueDir 1 ^ 2)) := by
      rw [← hr0, ← hr1]; ring
    rw [hre]
    have hsq0 : 1 - τ ^ 2 * example2ObliqueDir 0 ^ 2 ≠ 0 := by nlinarith only [hp0, hm0]
    have hsq1 : 1 - τ ^ 2 * example2ObliqueDir 1 ^ 2 ≠ 0 := by nlinarith only [hp1, hm1]
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsum_v : example2ObliqueDir 0 ^ 2 + example2ObliqueDir 1 ^ 2 = 2 / 3 := by
      rw [hv0_sq, hv1_sq]; ring
    have hprod_v : example2ObliqueDir 0 ^ 2 * example2ObliqueDir 1 ^ 2 = 1 / 36 := by
      rw [hv0_sq, hv1_sq]; nlinarith only [hs3_sq]
    rw [quartic_secular_zero hsq0 hsq1 hsum_v hprod_v]
    dsimp only [g]
    linarith only [hpoly]
  have hraw := transportEigMatrix_secular_eigenpair (ω := Q.omega)
    (σT := 1) (σa := 1 / 2) (ε := ε) hv_ne hden hsec
  have hgam_ne : (1 - ε ^ 2 * (1 / 2 : ℝ)) ≠ 0 := by linarith
  have hzeta_smul : example2Zeta ε =
      ((1 - τ * example2ObliqueDir 0) / (1 - ε ^ 2 * (1 / 2 : ℝ))) •
        fun m ↦ (1 - ε ^ 2 * (1 / 2 : ℝ)) / (1 + τ * example2ObliqueDir m) := by
    ext m
    rw [example2Zeta_def, Pi.smul_apply, smul_eq_mul]
    dsimp only [τ]; field_simp [hgam_ne, hden m]
  have heig : C.obliqueEigMatrix Q (1 / 2) (Real.sqrt 3 / 2) *ᵥ example2Zeta ε =
      τ • example2Zeta ε := by
    have hdir : (fun m ↦ (1 / 2 : ℝ) * Q.c m + (Real.sqrt 3 / 2) * Q.s m) =
        example2ObliqueDir := rfl
    rw [C.obliqueEigMatrix_def, hdir, example2Cell_sigmaT, example2Cell_sigmaA, example2Cell_eps,
      hzeta_smul, Matrix.mulVec_smul, hraw, smul_comm]
  have hz2 : example2Zeta ε 2 = 1 := by
    rw [example2Zeta_def, hv2, mul_neg, ← sub_eq_add_neg, div_self hm0.ne']
  have hz_bounds : ∀ m, 0 < example2Zeta ε m ∧ example2Zeta ε m ≤ 1 := by
    intro m
    rw [example2Zeta_def]
    have hden_pos : 0 < 1 + τ * example2ObliqueDir m := by
      rcases fin4_cases m with rfl | rfl | rfl | rfl
      · exact hp0
      · exact hp1
      · rw [hv2]; linarith
      · rw [hv3]; linarith
    have hle_den : 1 - τ * example2ObliqueDir 0 ≤ 1 + τ * example2ObliqueDir m := by
      rcases fin4_cases m with rfl | rfl | rfl | rfl
      · linarith [mul_pos hτ_pos (hv1_pos.trans hv1_lt)]
      · linarith [mul_pos hτ_pos hv1_pos, mul_lt_mul_of_pos_left hv1_lt hτ_pos]
      · rw [hv2]; linarith
      · rw [hv3]; linarith [mul_lt_mul_of_pos_left hv1_lt hτ_pos]
    exact ⟨div_pos hm0 hden_pos, (div_le_one hden_pos).mpr hle_den⟩
  have hnorm : ‖example2Zeta ε‖ = 1 :=
    norm_eq_one_of_fin4 (fun m ↦ by
      have h := hz_bounds m; rw [abs_of_pos h.1]; exact h.2)
      (m₀ := 2) (by rw [hz2, abs_one])
  exact ⟨heig, hnorm, hz2, hz_bounds⟩

private lemma example2_oblique_min_pos_eigenvalue {ε : ℝ} (hε : 0 < ε) (hε2 : ε ^ 2 < 2)
    {τ' : ℝ} (hτ' : 0 < τ') {ζ' : Fin 4 → ℝ} (hζ' : ζ' ≠ 0)
    (heig : (example2Cell ε hε).obliqueEigMatrix (sn2D (N := 1) le_rfl)
      (1 / 2) (Real.sqrt 3 / 2) *ᵥ ζ' = τ' • ζ') :
    example2Tau ε ≤ τ' := by
  set Q := sn2D (N := 1) le_rfl
  obtain ⟨_, _, hv2, hv3, _, _, hv0_sq, hv1_sq⟩ := example2_v_props
  have hv_ne := example2_v_ne_zero.1
  have hv_inj := example2_v_ne_zero.2
  set s : ℝ := (ζ' 0 + ζ' 1 + ζ' 2 + ζ' 3) / 4
  have hrow (m : Fin 4) : (1 + τ' * example2ObliqueDir m) * ζ' m = (1 - ε ^ 2 / 2) * s := by
    have hm := congrFun heig m
    have hdir : (fun k ↦ (1 / 2 : ℝ) * Q.c k + (Real.sqrt 3 / 2) * Q.s k) =
        example2ObliqueDir := rfl
    rw [Cell2D.obliqueEigMatrix_def, hdir, transportEigMatrix_mulVec_apply] at hm
    simp only [example2Cell_sigmaT, example2Cell_sigmaA, example2Cell_eps,
      Pi.smul_apply, smul_eq_mul] at hm
    have hs : (∑ k : Fin 4, Q.omega k * ζ' k) = s := by
      rw [Fin.sum_univ_four]; simp only [Q, sn2D_one_omega, s]; ring
    rw [hs] at hm
    have hmul := congrArg (example2ObliqueDir m * ·) hm
    rw [mul_inv_cancel_left₀ (hv_ne m)] at hmul
    linarith
  have hs_ne : s ≠ 0 := by
    intro hs0
    rcases Function.ne_iff.mp hζ' with ⟨m₀, hm₀⟩
    have h0 := hrow m₀
    rw [hs0, mul_zero] at h0
    have hfac : 1 + τ' * example2ObliqueDir m₀ = 0 := (mul_eq_zero.mp h0).resolve_right hm₀
    have hothers : ∀ k, k ≠ m₀ → ζ' k = 0 := fun k hkm ↦ by
      have hk := hrow k
      rw [hs0, mul_zero] at hk
      have hne : 1 + τ' * example2ObliqueDir k ≠ 0 := by
        intro hk0
        have hdiff : τ' * (example2ObliqueDir k - example2ObliqueDir m₀) = 0 := by linarith
        rcases mul_eq_zero.mp hdiff with hτ0 | hvd
        · exact hτ'.ne' hτ0
        · exact hv_inj k m₀ hkm (sub_eq_zero.mp hvd)
      exact (mul_eq_zero.mp hk).resolve_left hne
    have hsum4 : 4 * s = ζ' m₀ := by
      rcases fin4_cases m₀ with rfl | rfl | rfl | rfl
      · have h1 := hothers 1 (by decide)
        have h2 := hothers 2 (by decide)
        have h3 := hothers 3 (by decide)
        dsimp only [s]; linarith
      · have h0' := hothers 0 (by decide)
        have h2 := hothers 2 (by decide)
        have h3 := hothers 3 (by decide)
        dsimp only [s]; linarith
      · have h0' := hothers 0 (by decide)
        have h1 := hothers 1 (by decide)
        have h3 := hothers 3 (by decide)
        dsimp only [s]; linarith
      · have h0' := hothers 0 (by decide)
        have h1 := hothers 1 (by decide)
        have h2 := hothers 2 (by decide)
        dsimp only [s]; linarith
    rw [hs0, mul_zero] at hsum4
    exact hm₀ hsum4.symm
  have hgam_pos : 0 < 1 - ε ^ 2 / 2 := by linarith
  have hden (m : Fin 4) : 1 + τ' * example2ObliqueDir m ≠ 0 := by
    intro h0
    have hm := hrow m
    rw [h0, zero_mul] at hm
    exact (mul_ne_zero hgam_pos.ne' hs_ne) hm.symm
  have hp0' : 1 + τ' * example2ObliqueDir 0 ≠ 0 := hden 0
  have hp1' : 1 + τ' * example2ObliqueDir 1 ≠ 0 := hden 1
  have hm0' : 1 - τ' * example2ObliqueDir 0 ≠ 0 := by
    simpa [hv2, sub_eq_add_neg, mul_neg] using hden 2
  have hm1' : 1 - τ' * example2ObliqueDir 1 ≠ 0 := by
    simpa [hv3, sub_eq_add_neg, mul_neg] using hden 3
  have hζ_eq (m : Fin 4) : ζ' m = ((1 - ε ^ 2 / 2) * s) / (1 + τ' * example2ObliqueDir m) :=
    (eq_div_iff (hden m)).mpr (by rw [mul_comm]; exact hrow m)
  set g := 1 - ε ^ 2 / 2
  have hsec_raw :
      (1 / 4 : ℝ) * (2 * g / (1 - τ' ^ 2 * example2ObliqueDir 0 ^ 2)) +
        (1 / 4 : ℝ) * (2 * g / (1 - τ' ^ 2 * example2ObliqueDir 1 ^ 2)) = 1 := by
    have hr0 : (1 / 4 : ℝ) * (g / (1 + τ' * example2ObliqueDir 0)) +
        (1 / 4 : ℝ) * (g / (1 - τ' * example2ObliqueDir 0)) =
        (1 / 4 : ℝ) * (2 * g / (1 - τ' ^ 2 * example2ObliqueDir 0 ^ 2)) := by
      rw [← mul_add, pair_recip_sum hp0' hm0']; ring
    have hr1 : (1 / 4 : ℝ) * (g / (1 + τ' * example2ObliqueDir 1)) +
        (1 / 4 : ℝ) * (g / (1 - τ' * example2ObliqueDir 1)) =
        (1 / 4 : ℝ) * (2 * g / (1 - τ' ^ 2 * example2ObliqueDir 1 ^ 2)) := by
      rw [← mul_add, pair_recip_sum hp1' hm1']; ring
    have hs_eq : s = s * ((1 / 4 : ℝ) * (2 * g / (1 - τ' ^ 2 * example2ObliqueDir 0 ^ 2)) +
        (1 / 4 : ℝ) * (2 * g / (1 - τ' ^ 2 * example2ObliqueDir 1 ^ 2))) := by
      rw [← hr0, ← hr1]
      calc s = (ζ' 0 + ζ' 1 + ζ' 2 + ζ' 3) / 4 := rfl
        _ = ((g * s) / (1 + τ' * example2ObliqueDir 0) +
              (g * s) / (1 + τ' * example2ObliqueDir 1) +
              (g * s) / (1 - τ' * example2ObliqueDir 0) +
              (g * s) / (1 - τ' * example2ObliqueDir 1)) / 4 := by
            rw [hζ_eq 0, hζ_eq 1, hζ_eq 2, hζ_eq 3, hv2, hv3]
            simp only [mul_neg, ← sub_eq_add_neg, g]
        _ = _ := by ring
    exact mul_left_cancel₀ hs_ne (by simpa only [mul_one] using hs_eq.symm)
  have hsq0 : 1 - τ' ^ 2 * example2ObliqueDir 0 ^ 2 ≠ 0 := by
    have h : 1 - τ' ^ 2 * example2ObliqueDir 0 ^ 2 =
        (1 + τ' * example2ObliqueDir 0) * (1 - τ' * example2ObliqueDir 0) := by ring
    rw [h]; exact mul_ne_zero hp0' hm0'
  have hsq1 : 1 - τ' ^ 2 * example2ObliqueDir 1 ^ 2 ≠ 0 := by
    have h : 1 - τ' ^ 2 * example2ObliqueDir 1 ^ 2 =
        (1 + τ' * example2ObliqueDir 1) * (1 - τ' * example2ObliqueDir 1) := by ring
    rw [h]; exact mul_ne_zero hp1' hm1'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum_v : example2ObliqueDir 0 ^ 2 + example2ObliqueDir 1 ^ 2 = 2 / 3 := by
    rw [hv0_sq, hv1_sq]; ring
  have hprod_v : example2ObliqueDir 0 ^ 2 * example2ObliqueDir 1 ^ 2 = 1 / 36 := by
    rw [hv0_sq, hv1_sq]; nlinarith only [hs3_sq]
  rw [quartic_secular_zero hsq0 hsq1 hsum_v hprod_v] at hsec_raw
  have hpoly' : τ' ^ 4 - 6 * (2 + ε ^ 2) * τ' ^ 2 + 18 * ε ^ 2 = 0 := by
    dsimp only [g] at hsec_raw; linarith only [hsec_raw]
  set r := Real.sqrt (4 + 2 * ε ^ 2 + ε ^ 4)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 4 + 2 * ε ^ 2 + ε ^ 4 := Real.sq_sqrt (by positivity)
  set uMin := 3 * (2 + ε ^ 2) - 3 * r
  set uMax := 3 * (2 + ε ^ 2) + 3 * r
  have hfac : (τ' ^ 2 - uMin) * (τ' ^ 2 - uMax) = 0 := by
    have hid : (τ' ^ 2 - uMin) * (τ' ^ 2 - uMax) =
        τ' ^ 4 - 6 * (2 + ε ^ 2) * τ' ^ 2 + 18 * ε ^ 2 := by
      dsimp only [uMin, uMax]; nlinarith only [hr_sq]
    rw [hid, hpoly']
  obtain ⟨hτ_pos, hτ_sq, _, _, _, _, _⟩ := example2Tau_props hε hε2
  have hu_le : example2Tau ε ^ 2 ≤ τ' ^ 2 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith [hτ_sq]
    · linarith [hτ_sq, hr_nn]
  nlinarith only [hu_le, hτ_pos, hτ']

private lemma sn2D_one_c_pm (m : Fin 4) :
    (sn2D (N := 1) le_rfl).c m = 1 / Real.sqrt 3 ∨
      (sn2D (N := 1) le_rfl).c m = -(1 / Real.sqrt 3) := by
  rw [sn2D_one_c]
  rcases fin4_cases m with rfl | rfl | rfl | rfl <;> simp

private lemma sn2D_one_s_pm (m : Fin 4) :
    (sn2D (N := 1) le_rfl).s m = 1 / Real.sqrt 3 ∨
      (sn2D (N := 1) le_rfl).s m = -(1 / Real.sqrt 3) := by
  rw [sn2D_one_s]
  rcases fin4_cases m with rfl | rfl | rfl | rfl <;> simp

private lemma sn2D_one_axis_spectrum {ε : ℝ} (hε : 0 < ε) (hε2 : ε ^ 2 < 2)
    {d : Fin 4 → ℝ}
    (hd : ∀ m, d m = 1 / Real.sqrt 3 ∨ d m = -(1 / Real.sqrt 3))
    (hneg_ex : ∃ m, d m = -(1 / Real.sqrt 3))
    (hsum_inv : ∀ lam : ℝ,
      (∑ m : Fin 4, (1 / 4 : ℝ) / (1 + lam * d m)) =
        (1 / 2 : ℝ) * (1 / (1 + lam / Real.sqrt 3) + 1 / (1 - lam / Real.sqrt 3)))
    {lam : ℝ} (hlam : 0 < lam) {u : Fin 4 → ℝ} (hu : u ≠ 0)
    (heig : transportEigMatrix d (sn2D (N := 1) le_rfl).omega 1 (1 / 2) ε *ᵥ u = lam • u) :
    lam = ε * Real.sqrt (3 / 2) ∨ lam = Real.sqrt 3 := by
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd_ne : ∀ m, d m ≠ 0 := fun m ↦ by
    rcases hd m with h | h <;> rw [h]
    · exact one_div_ne_zero hs3
    · exact neg_ne_zero.mpr (one_div_ne_zero hs3)
  set s : ℝ := (u 0 + u 1 + u 2 + u 3) / 4
  have hrow (m : Fin 4) : (1 + lam * d m) * u m = (1 - ε ^ 2 / 2) * s := by
    have hm := congrFun heig m
    rw [transportEigMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hm
    have hs : (∑ k : Fin 4, (sn2D (N := 1) le_rfl).omega k * u k) = s := by
      rw [Fin.sum_univ_four]; simp only [sn2D_one_omega, s]; ring
    rw [hs] at hm
    have hmul := congrArg (d m * ·) hm
    rw [mul_inv_cancel_left₀ (hd_ne m)] at hmul
    linarith
  by_cases hs0 : s = 0
  · right
    rcases Function.ne_iff.mp hu with ⟨m, hm⟩
    have h0 := hrow m
    rw [hs0, mul_zero] at h0
    have hfac : 1 + lam * d m = 0 := (mul_eq_zero.mp h0).resolve_right hm
    rcases hd m with hdp | hdn
    · rw [hdp] at hfac
      have hpos : 0 < 1 + lam * (1 / Real.sqrt 3) := by positivity
      linarith
    · rw [hdn] at hfac
      have hmul : lam * (1 / Real.sqrt 3) = 1 := by linarith
      calc lam = (lam * (1 / Real.sqrt 3)) * Real.sqrt 3 := by field_simp [hs3]
        _ = 1 * Real.sqrt 3 := by rw [hmul]
        _ = Real.sqrt 3 := one_mul _
  · left
    have hgam_pos : 0 < 1 - ε ^ 2 / 2 := by linarith
    have hrhs_ne : (1 - ε ^ 2 / 2) * s ≠ 0 := mul_ne_zero hgam_pos.ne' hs0
    have hden_d (m : Fin 4) : 1 + lam * d m ≠ 0 := by
      intro h0
      have hm := hrow m
      rw [h0, zero_mul] at hm
      exact hrhs_ne hm.symm
    have hden_pos : 1 + lam / Real.sqrt 3 ≠ 0 := by positivity
    have hden_neg : 1 - lam / Real.sqrt 3 ≠ 0 := by
      rcases hneg_ex with ⟨m, hm⟩
      have hdm := hden_d m
      rw [hm] at hdm
      simpa [sub_eq_add_neg, mul_neg, div_eq_mul_inv] using hdm
    have hu_eq (m : Fin 4) : u m = ((1 - ε ^ 2 / 2) * s) / (1 + lam * d m) :=
      (eq_div_iff (hden_d m)).mpr (by rw [mul_comm]; exact hrow m)
    have h1 : s = ∑ m : Fin 4, (1 / 4 : ℝ) * u m := by
      rw [Fin.sum_univ_four]; dsimp only [s]; ring
    have hs_eq : s = ((1 - ε ^ 2 / 2) * s) * ∑ m : Fin 4, (1 / 4 : ℝ) / (1 + lam * d m) :=
      calc s = ∑ m : Fin 4, (1 / 4 : ℝ) * u m := h1
        _ = ∑ m : Fin 4, ((1 - ε ^ 2 / 2) * s) * ((1 / 4 : ℝ) / (1 + lam * d m)) :=
            Finset.sum_congr rfl fun m _ ↦ by rw [hu_eq m]; ring
        _ = ((1 - ε ^ 2 / 2) * s) * ∑ m : Fin 4, (1 / 4 : ℝ) / (1 + lam * d m) :=
            (Finset.mul_sum _ _ _).symm
    rw [hsum_inv lam] at hs_eq
    have hs_eq' : s * ((1 - ε ^ 2 / 2) *
        ((1 / 2 : ℝ) * (1 / (1 + lam / Real.sqrt 3) + 1 / (1 - lam / Real.sqrt 3)))) = s := by
      calc s * ((1 - ε ^ 2 / 2) *
            ((1 / 2 : ℝ) * (1 / (1 + lam / Real.sqrt 3) + 1 / (1 - lam / Real.sqrt 3))))
          = ((1 - ε ^ 2 / 2) * s) *
              ((1 / 2 : ℝ) * (1 / (1 + lam / Real.sqrt 3) + 1 / (1 - lam / Real.sqrt 3))) := by
            ring
        _ = s := hs_eq.symm
    have hsec :
        (1 - ε ^ 2 / 2) *
          ((1 / 2 : ℝ) * (1 / (1 + lam / Real.sqrt 3) + 1 / (1 - lam / Real.sqrt 3))) = 1 :=
      mul_left_cancel₀ hs0 (by simpa only [mul_one] using hs_eq')
    have hden_sq : 1 - lam ^ 2 / 3 ≠ 0 := by
      have hid : 1 - lam ^ 2 / 3 = (1 + lam / Real.sqrt 3) * (1 - lam / Real.sqrt 3) := by
        have : (lam / Real.sqrt 3) ^ 2 = lam ^ 2 / 3 := by rw [div_pow, hs3_sq]
        linarith [show (1 + lam / Real.sqrt 3) * (1 - lam / Real.sqrt 3) =
          1 - (lam / Real.sqrt 3) ^ 2 by ring]
      rw [hid]; exact mul_ne_zero hden_pos hden_neg
    have hpair :
        (1 / 2 : ℝ) * (1 / (1 + lam / Real.sqrt 3) + 1 / (1 - lam / Real.sqrt 3)) =
          1 / (1 - lam ^ 2 / 3) := by
      have hid := pair_recip_sum hden_pos hden_neg (b := (1 : ℝ))
      have hsq : 1 - (lam / Real.sqrt 3) ^ 2 = 1 - lam ^ 2 / 3 := by rw [div_pow, hs3_sq]
      rw [hsq] at hid
      rw [show 1 / (1 + lam / Real.sqrt 3) + 1 / (1 - lam / Real.sqrt 3) =
          2 * 1 / (1 - lam ^ 2 / 3) from by simpa using hid]
      ring
    rw [hpair, mul_one_div, div_eq_one_iff_eq hden_sq] at hsec
    have hlam_sq : lam ^ 2 = (3 / 2 : ℝ) * ε ^ 2 := by linarith
    have hslow_pos : 0 < ε * Real.sqrt (3 / 2) := by positivity
    have hslow_sq : (ε * Real.sqrt (3 / 2)) ^ 2 = (3 / 2 : ℝ) * ε ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    nlinarith only [hlam_sq, hslow_sq, hlam, hslow_pos]

private lemma example2_axis_spectra {ε : ℝ} (hε : 0 < ε) (hε2 : ε ^ 2 < 2) :
    let C := example2Cell ε hε
    let Q := sn2D (N := 1) le_rfl
    let lamSlow := ε * Real.sqrt (3 / 2)
    0 < lamSlow ∧ lamSlow < Real.sqrt 3 ∧
      (C.matLambdaC Q *ᵥ example2Xi = (Real.sqrt 3) • example2Xi ∧ ‖example2Xi‖ = 1) ∧
      (C.matLambdaS Q *ᵥ example2Eta = (Real.sqrt 3) • example2Eta ∧ ‖example2Eta‖ = 1) ∧
      (∃ v0 ≠ 0, C.matLambdaC Q *ᵥ v0 = lamSlow • v0) ∧
      (∃ v1 ≠ 0, C.matLambdaS Q *ᵥ v1 = lamSlow • v1) ∧
      (∀ lam > 0, (∃ v0 ≠ 0, C.matLambdaC Q *ᵥ v0 = lam • v0) →
        lam = lamSlow ∨ lam = Real.sqrt 3) ∧
      (∀ nu > 0, (∃ v1 ≠ 0, C.matLambdaS Q *ᵥ v1 = nu • v1) →
        nu = lamSlow ∨ nu = Real.sqrt 3) := by
  intro C Q lamSlow
  have hslow_pos : 0 < lamSlow := by positivity
  have hslow_sq : lamSlow ^ 2 = (3 / 2 : ℝ) * ε ^ 2 := by
    dsimp only [lamSlow]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hslow_lt : lamSlow < Real.sqrt 3 := by
    have hs3_pos : 0 < Real.sqrt 3 := by positivity
    nlinarith only [hslow_sq, hs3_sq, hε2, hslow_pos, hs3_pos]
  have hsa : 0 < C.sigmaA := by dsimp only [C]; rw [example2Cell_sigmaA]; norm_num
  have hB1 := (sn2D_one_cellBasis C).isBasis 1
  have hB5 := (sn2D_one_cellBasis C).isBasis 5
  have hB3 := (sn2D_one_cellBasis C).isBasis 3
  have hB7 := (sn2D_one_cellBasis C).isBasis 7
  have hmode1 : (sn2D_one_cellBasis C).modes 1 = Mode2D.expX (Real.sqrt 3) example2Xi := by
    rw [sn2D_one_cellBasis_modes_of_ne_zero hsa.ne']; simp [C, example2Xi_def]
  have hmode5 : (sn2D_one_cellBasis C).modes 5 = Mode2D.expY (Real.sqrt 3) example2Eta := by
    rw [sn2D_one_cellBasis_modes_of_ne_zero hsa.ne']; simp [C, example2Eta_def]
  have hξ_eig : C.matLambdaC Q *ᵥ example2Xi = (Real.sqrt 3) • example2Xi := by
    rw [hmode1] at hB1; exact hB1.2.1
  have hη_eig : C.matLambdaS Q *ᵥ example2Eta = (Real.sqrt 3) • example2Eta := by
    rw [hmode5] at hB5; exact hB5.2.1
  have hξ_norm : ‖example2Xi‖ = 1 :=
    norm_eq_one_of_fin4 (fun m ↦ by rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      norm_num [example2Xi]) (m₀ := 1) (by norm_num [example2Xi])
  have hη_norm : ‖example2Eta‖ = 1 :=
    norm_eq_one_of_fin4 (fun m ↦ by rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      norm_num [example2Eta]) (m₀ := 2) (by norm_num [example2Eta])
  have hlam_eq : C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA) = lamSlow := by
    rw [example2Cell_eps, example2Cell_sigmaT, example2Cell_sigmaA]
    dsimp only [lamSlow]; congr 2; norm_num
  have hcslow : ∃ v0 ≠ 0, C.matLambdaC Q *ᵥ v0 = lamSlow • v0 := by
    let b := lamSlow / Real.sqrt 3
    refine ⟨![C.sigmaT - b, C.sigmaT + b, C.sigmaT + b, C.sigmaT - b], ?_⟩
    have hm3 : (sn2D_one_cellBasis C).modes 3 =
        Mode2D.expX lamSlow ![C.sigmaT - b, C.sigmaT + b, C.sigmaT + b, C.sigmaT - b] := by
      rw [sn2D_one_cellBasis_modes_of_ne_zero hsa.ne', hlam_eq]; rfl
    rw [hm3] at hB3
    exact ⟨hB3.2.2.2, hB3.2.1⟩
  have hsslow : ∃ v1 ≠ 0, C.matLambdaS Q *ᵥ v1 = lamSlow • v1 := by
    let b := lamSlow / Real.sqrt 3
    refine ⟨![C.sigmaT - b, C.sigmaT - b, C.sigmaT + b, C.sigmaT + b], ?_⟩
    have hm7 : (sn2D_one_cellBasis C).modes 7 =
        Mode2D.expY lamSlow ![C.sigmaT - b, C.sigmaT - b, C.sigmaT + b, C.sigmaT + b] := by
      rw [sn2D_one_cellBasis_modes_of_ne_zero hsa.ne', hlam_eq]; rfl
    rw [hm7] at hB7
    exact ⟨hB7.2.2.2, hB7.2.1⟩
  have hc_spec : ∀ lam > 0, (∃ v0 ≠ 0, C.matLambdaC Q *ᵥ v0 = lam • v0) →
      lam = lamSlow ∨ lam = Real.sqrt 3 := fun lam hlam ⟨v0, hv0, heig⟩ ↦ by
    rw [C.matLambdaC_def, example2Cell_sigmaT, example2Cell_sigmaA, example2Cell_eps] at heig
    exact sn2D_one_axis_spectrum hε hε2 sn2D_one_c_pm
      ⟨1, by rw [sn2D_one_c]; simp⟩
      (fun lam ↦ by
        rw [Fin.sum_univ_four, sn2D_one_c]; norm_num [div_eq_mul_inv]; ring)
      hlam hv0 heig
  have hs_spec : ∀ nu > 0, (∃ v1 ≠ 0, C.matLambdaS Q *ᵥ v1 = nu • v1) →
      nu = lamSlow ∨ nu = Real.sqrt 3 := fun nu hnu ⟨v1, hv1, heig⟩ ↦ by
    rw [C.matLambdaS_def, example2Cell_sigmaT, example2Cell_sigmaA, example2Cell_eps] at heig
    exact sn2D_one_axis_spectrum hε hε2 sn2D_one_s_pm
      ⟨2, by rw [sn2D_one_s]; simp⟩
      (fun lam ↦ by
        rw [Fin.sum_univ_four, sn2D_one_s]; norm_num [div_eq_mul_inv]; ring)
      hnu hv1 heig
  exact ⟨hslow_pos, hslow_lt, ⟨hξ_eig, hξ_norm⟩, ⟨hη_eig, hη_norm⟩, hcslow, hsslow,
    hc_spec, hs_spec⟩

private lemma sn2D_one_cellBasis_rectDiff_zero {C : Cell2D} (hsa : 0 < C.sigmaA)
    (α : Fin 8 → ℝ) (x₁ x₂ y₁ y₂ : ℝ) (m : Fin 4) :
    (sn2D_one_cellBasis C).eval α x₁ y₁ m - (sn2D_one_cellBasis C).eval α x₁ y₂ m -
      (sn2D_one_cellBasis C).eval α x₂ y₁ m + (sn2D_one_cellBasis C).eval α x₂ y₂ m = 0 := by
  simp only [CellBasis2D.eval_apply]
  set Q := sn2D (N := 1) le_rfl
  have hmode (k : Fin 8) :
      ((sn2D_one_cellBasis C).modes k).eval C Q x₁ y₁ m -
        ((sn2D_one_cellBasis C).modes k).eval C Q x₁ y₂ m -
        ((sn2D_one_cellBasis C).modes k).eval C Q x₂ y₁ m +
        ((sn2D_one_cellBasis C).modes k).eval C Q x₂ y₂ m = 0 := by
    rw [sn2D_one_cellBasis_modes_of_ne_zero hsa.ne']
    rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  calc (∑ k : Fin 8, α k * ((sn2D_one_cellBasis C).modes k).eval C Q x₁ y₁ m) -
        (∑ k : Fin 8, α k * ((sn2D_one_cellBasis C).modes k).eval C Q x₁ y₂ m) -
        (∑ k : Fin 8, α k * ((sn2D_one_cellBasis C).modes k).eval C Q x₂ y₁ m) +
        (∑ k : Fin 8, α k * ((sn2D_one_cellBasis C).modes k).eval C Q x₂ y₂ m)
      = ∑ k : Fin 8, α k *
          (((sn2D_one_cellBasis C).modes k).eval C Q x₁ y₁ m -
            ((sn2D_one_cellBasis C).modes k).eval C Q x₁ y₂ m -
            ((sn2D_one_cellBasis C).modes k).eval C Q x₂ y₁ m +
            ((sn2D_one_cellBasis C).modes k).eval C Q x₂ y₂ m) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 0 := by simp [hmode]

private lemma example2_basis_contrast {ε : ℝ} (hε : 0 < ε) (hε2 : ε ^ 2 < 2) :
    let C := example2Cell ε hε
    let Q := sn2D (N := 1) le_rfl
    let τ := example2Tau ε
    let ζ := example2Zeta ε
    ((sn2D_one_cellBasis C).modes 1).eval C Q =
        (fun x _ m ↦ Real.exp (Real.sqrt 3 * (x - 1) / ε) * example2Xi m) ∧
      ((sn2D_one_cellBasis C).modes 5).eval C Q =
        (fun _ y m ↦ Real.exp (Real.sqrt 3 * (y - 1) / ε) * example2Eta m) ∧
      ¬ ∃ α : Fin 8 → ℝ, ∀ x y m,
        obliqueExpField C 1 1 (1 / 2) (Real.sqrt 3 / 2) τ ζ x y m =
          (sn2D_one_cellBasis C).eval α x y m := by
  intro C Q τ ζ
  have hsa : 0 < C.sigmaA := by dsimp only [C]; rw [example2Cell_sigmaA]; norm_num
  have hmode1 : (sn2D_one_cellBasis C).modes 1 = Mode2D.expX (Real.sqrt 3) example2Xi := by
    rw [sn2D_one_cellBasis_modes_of_ne_zero hsa.ne']; simp [C, example2Xi_def]
  have hmode5 : (sn2D_one_cellBasis C).modes 5 = Mode2D.expY (Real.sqrt 3) example2Eta := by
    rw [sn2D_one_cellBasis_modes_of_ne_zero hsa.ne']; simp [C, example2Eta_def]
  have hnlt : ¬ Real.sqrt 3 < 0 := not_lt.mpr (by positivity)
  have h1 : ((sn2D_one_cellBasis C).modes 1).eval C Q =
      fun x _ m ↦ Real.exp (Real.sqrt 3 * (x - 1) / ε) * example2Xi m := by
    rw [hmode1]; ext x y m; dsimp only [C]; simp [hnlt]
  have h5 : ((sn2D_one_cellBasis C).modes 5).eval C Q =
      fun _ y m ↦ Real.exp (Real.sqrt 3 * (y - 1) / ε) * example2Eta m := by
    rw [hmode5]; ext x y m; dsimp only [C]; simp [hnlt]
  refine ⟨h1, h5, fun ⟨α, hα⟩ ↦ ?_⟩
  obtain ⟨hτ_pos, _, _, _, _, _, _⟩ := example2Tau_props hε hε2
  obtain ⟨_, _, hz2, _⟩ := example2_oblique_eigenpair_and_norm hε hε2
  have hrect := sn2D_one_cellBasis_rectDiff_zero hsa α 1 0 1 0 2
  rw [← hα 1 1 2, ← hα 1 0 2, ← hα 0 1 2, ← hα 0 0 2] at hrect
  dsimp only [C, τ, ζ] at hrect
  simp only [obliqueExpField_def, hz2, mul_one, sub_self, mul_zero, zero_add, add_zero, zero_div,
    Real.exp_zero, example2Cell_eps, zero_sub, mul_neg_one] at hrect
  have ha : 0 < ((1 / 2 : ℝ) * example2Tau ε) / ε := by positivity
  have hb : 0 < ((Real.sqrt 3 / 2 : ℝ) * example2Tau ε) / ε := by positivity
  have hprod : 0 < (1 - Real.exp (-(((1 / 2 : ℝ) * example2Tau ε) / ε))) *
      (1 - Real.exp (-(((Real.sqrt 3 / 2 : ℝ) * example2Tau ε) / ε))) :=
    mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)))
  have hexp : Real.exp ((-(1 / 2 * example2Tau ε) + -(Real.sqrt 3 / 2 * example2Tau ε)) / ε) =
      Real.exp (-(((1 / 2 : ℝ) * example2Tau ε) / ε)) *
        Real.exp (-(((Real.sqrt 3 / 2 : ℝ) * example2Tau ε) / ε)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos_diff :
      1 - Real.exp (-(Real.sqrt 3 / 2 * example2Tau ε) / ε) -
        Real.exp (-(1 / 2 * example2Tau ε) / ε) +
        Real.exp ((-(1 / 2 * example2Tau ε) + -(Real.sqrt 3 / 2 * example2Tau ε)) / ε) =
      (1 - Real.exp (-(((1 / 2 : ℝ) * example2Tau ε) / ε))) *
        (1 - Real.exp (-(((Real.sqrt 3 / 2 : ℝ) * example2Tau ε) / ε))) := by
    rw [hexp]; simp only [neg_div]; ring
  linarith [hrect, hpos_diff, hprod]

/-- Complete verification of Section 5.2 Example 2 (`\eqref{es}`, `main.tex:1544–1554`) in the
four-direction (`N = 1`) 2D $S_N$ regime for every `0 < ε` with `ε² < 2`:
- `τ = example2Tau ε > 0` is the smallest positive eigenvalue of
  `C.obliqueEigMatrix Q (1 / 2) (√3 / 2)`;
- `ζ = example2Zeta ε` is a unit-sup-norm eigenvector (`‖ζ‖ = 1`, `ζ 2 = 1`);
- `√3` is the second smallest positive eigenvalue of both `C.matLambdaC Q` and `C.matLambdaS Q`
  (strictly above `ε √(3 / 2)`), with unit-sup-norm eigenvectors `ξ = ![0, 1, -1, 0]` (`‖ξ‖ = 1`)
  and `η = ![0, 0, 1, -1]` (`‖η‖ = 1`);
- the three-wave superposition `example2ExactSolution` solves `C.SolvesPDE Q`; and
- the horizontal and vertical `√3` modes equal modes `1` and `5` of `sn2D_one_cellBasis C`, whereas
  the oblique wave does not lie in the linear span of `sn2D_one_cellBasis C`. -/
theorem example2_sn2D_one_of_eps {ε : ℝ} (hε : 0 < ε) (hε2 : ε ^ 2 < 2) :
    let C := example2Cell ε hε
    let Q := sn2D (N := 1) le_rfl
    let τ := example2Tau ε
    let ζ := example2Zeta ε
    let lamSlow := ε * Real.sqrt (3 / 2)
    0 < τ ∧ (∀ m, example2ObliqueDir m ≠ 0) ∧
      C.obliqueEigMatrix Q (1 / 2) (Real.sqrt 3 / 2) *ᵥ ζ = τ • ζ ∧
      ‖ζ‖ = 1 ∧
      (∀ τ' > 0, (∃ ζ' ≠ 0, C.obliqueEigMatrix Q (1 / 2) (Real.sqrt 3 / 2) *ᵥ ζ' = τ' • ζ') →
        τ ≤ τ') ∧
      0 < lamSlow ∧ lamSlow < Real.sqrt 3 ∧
      C.matLambdaC Q *ᵥ example2Xi = (Real.sqrt 3) • example2Xi ∧ ‖example2Xi‖ = 1 ∧
      C.matLambdaS Q *ᵥ example2Eta = (Real.sqrt 3) • example2Eta ∧ ‖example2Eta‖ = 1 ∧
      (∃ v0 ≠ 0, C.matLambdaC Q *ᵥ v0 = lamSlow • v0) ∧
      (∃ v1 ≠ 0, C.matLambdaS Q *ᵥ v1 = lamSlow • v1) ∧
      (∀ lam > 0, (∃ v0 ≠ 0, C.matLambdaC Q *ᵥ v0 = lam • v0) →
        lam = lamSlow ∨ lam = Real.sqrt 3) ∧
      (∀ nu > 0, (∃ v1 ≠ 0, C.matLambdaS Q *ᵥ v1 = nu • v1) →
        nu = lamSlow ∨ nu = Real.sqrt 3) ∧
      C.SolvesPDE Q (example2ExactSolution C τ (Real.sqrt 3) (Real.sqrt 3) ζ
        example2Xi example2Eta) ∧
      ((sn2D_one_cellBasis C).modes 1).eval C Q =
        (fun x _ m ↦ Real.exp (Real.sqrt 3 * (x - 1) / ε) * example2Xi m) ∧
      ((sn2D_one_cellBasis C).modes 5).eval C Q =
        (fun _ y m ↦ Real.exp (Real.sqrt 3 * (y - 1) / ε) * example2Eta m) ∧
      ¬ ∃ α : Fin 8 → ℝ, ∀ x y m,
        obliqueExpField C 1 1 (1 / 2) (Real.sqrt 3 / 2) τ ζ x y m =
          (sn2D_one_cellBasis C).eval α x y m := by
  intro C Q τ ζ lamSlow
  obtain ⟨hτ_pos, _, _, _, _, _, _⟩ := example2Tau_props hε hε2
  obtain ⟨hζ_eig, hζ_norm, _, _⟩ := example2_oblique_eigenpair_and_norm hε hε2
  have hv_ne := example2_v_ne_zero.1
  have hmin : ∀ τ' > 0,
      (∃ ζ' ≠ 0, C.obliqueEigMatrix Q (1 / 2) (Real.sqrt 3 / 2) *ᵥ ζ' = τ' • ζ') →
      τ ≤ τ' := fun τ' hτ' ⟨ζ', hζ', heig⟩ ↦
    example2_oblique_min_pos_eigenvalue hε hε2 hτ' hζ' heig
  obtain ⟨hslow_pos, hslow_lt, ⟨hξ_eig, hξ_norm⟩, ⟨hη_eig, hη_norm⟩,
    hcslow, hsslow, hc_spec, hs_spec⟩ := example2_axis_spectra hε hε2
  have hpde : C.SolvesPDE Q (example2ExactSolution C τ (Real.sqrt 3) (Real.sqrt 3) ζ
      example2Xi example2Eta) :=
    example2_exactSolution_solvesPDE hv_ne (sn2D_c_ne_zero (N := 1) le_rfl)
      (sn2D_s_ne_zero (N := 1) le_rfl) hζ_eig hξ_eig hη_eig
  obtain ⟨hm1, hm5, hnob⟩ := example2_basis_contrast hε hε2
  exact ⟨hτ_pos, hv_ne, hζ_eig, hζ_norm, hmin, hslow_pos, hslow_lt, hξ_eig, hξ_norm,
    hη_eig, hη_norm, hcslow, hsslow, hc_spec, hs_spec, hpde, hm1, hm5, hnob⟩

/-- Explicit `ε = 1` specialization of `example2_sn2D_one_of_eps` on `[0, 1] × [0, 1]` with
`σ_T = 1`, `σ_a = 1 / 2`, `τ = √(9 - 3 √7)`, normalized `‖ζ‖ = ‖ξ‖ = ‖η‖ = 1`, spectral
ordering (`√(3 / 2) < √3`), PDE satisfaction, and `sn2D_one_cellBasis` contrast. -/
theorem example2_sn2D_one_solvesPDE :
    let C := example2Cell 1 one_pos
    let Q := sn2D (N := 1) le_rfl
    let v : Fin 4 → ℝ := fun m ↦ (1 / 2 : ℝ) * Q.c m + (Real.sqrt 3 / 2) * Q.s m
    let τ : ℝ := Real.sqrt (9 - 3 * Real.sqrt 7)
    let ζ : Fin 4 → ℝ := fun m ↦ (1 - τ * v 0) / (1 + τ * v m)
    0 < τ ∧ (∀ m, v m ≠ 0) ∧
      C.obliqueEigMatrix Q (1 / 2) (Real.sqrt 3 / 2) *ᵥ ζ = τ • ζ ∧
      ‖ζ‖ = 1 ∧ ‖(![0, 1, -1, 0] : Fin 4 → ℝ)‖ = 1 ∧ ‖(![0, 0, 1, -1] : Fin 4 → ℝ)‖ = 1 ∧
      (∀ τ' > 0, (∃ ζ' ≠ 0, C.obliqueEigMatrix Q (1 / 2) (Real.sqrt 3 / 2) *ᵥ ζ' = τ' • ζ') →
        τ ≤ τ') ∧
      (∀ lam > 0, (∃ v0 ≠ 0, C.matLambdaC Q *ᵥ v0 = lam • v0) →
        lam = Real.sqrt (3 / 2) ∨ lam = Real.sqrt 3) ∧
      (∀ nu > 0, (∃ v1 ≠ 0, C.matLambdaS Q *ᵥ v1 = nu • v1) →
        nu = Real.sqrt (3 / 2) ∨ nu = Real.sqrt 3) ∧
      Real.sqrt (3 / 2) < Real.sqrt 3 ∧
      C.SolvesPDE Q
        (example2ExactSolution C τ (Real.sqrt 3) (Real.sqrt 3) ζ
          ![0, 1, -1, 0] ![0, 0, 1, -1]) ∧
      ((sn2D_one_cellBasis C).modes 1).eval C Q =
        (fun x _ m ↦ Real.exp (Real.sqrt 3 * (x - 1) / 1) * (![0, 1, -1, 0] : Fin 4 → ℝ) m) ∧
      ((sn2D_one_cellBasis C).modes 5).eval C Q =
        (fun _ y m ↦ Real.exp (Real.sqrt 3 * (y - 1) / 1) * (![0, 0, 1, -1] : Fin 4 → ℝ) m) ∧
      ¬ ∃ α : Fin 8 → ℝ, ∀ x y m,
        obliqueExpField C 1 1 (1 / 2) (Real.sqrt 3 / 2) τ ζ x y m =
          (sn2D_one_cellBasis C).eval α x y m := by
  intro C Q v τ ζ
  have hfull := example2_sn2D_one_of_eps (ε := 1) one_pos (by norm_num)
  have hτ_eq : example2Tau 1 = τ := example2Tau_one
  have hv_eq : example2ObliqueDir = v := rfl
  have hζ_eq : example2Zeta 1 = ζ := by
    ext m; simp only [example2Zeta_def, hτ_eq, hv_eq, ζ]
  rcases hfull with ⟨hτ, hv, hζ_eig, hζ_norm, hmin, _, hslow_lt, _, hξ_norm, _, hη_norm,
    _, _, hc_spec, hs_spec, hpde, hm1, hm5, hnob⟩
  rw [one_mul] at hslow_lt hc_spec hs_spec
  rw [hv_eq] at hv
  rw [hτ_eq] at hτ hmin hζ_eig hpde hnob
  rw [hζ_eq] at hζ_eig hζ_norm hpde hnob
  exact ⟨hτ, hv, hζ_eig, hζ_norm, hξ_norm, hη_norm, hmin, hc_spec, hs_spec, hslow_lt,
    hpde, hm1, hm5, hnob⟩

end Papers.arxiv_2401_03147
