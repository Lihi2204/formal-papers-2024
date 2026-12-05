module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas A. Corbin, Boris Kramer, "Scalable
   Computation of $\mathcal{H}_\infty$ Energy Functions for Polynomial Control-Affine Systems",
   arXiv:2408.08970v1, https://arxiv.org/abs/2408.08970v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08970.PolynomialEnergy

import PaperLib.Analysis.ODE.Observability
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Illustrative 1D and 2D Examples, Taylor Remainder Convergence, and Sign Witness (Section IV)

This module formalizes Section IV of `arXiv:2408.08970v1` under standard
Lean axioms, providing concrete non-degenerate polynomial control-affine systems, exact 1D
analytical ground-truth energy integrals, local Taylor remainder `=o[𝓝 0] (‖x‖ ^ d)` convergence,
non-quadraticity and nonlinear-input sensitivity against Kramer et al. [2024], the compiling
counterexample for the sign in the proof of Theorem 3 (`main.tex:974–976`), and the 2D
Kawano–Scherpen quadratic-bilinear system:

1. **Section IV.A — 1D Polynomial Model and Analytical Ground-Truth Energy (`main.tex:1088–1274`)**:
   - `oneDimPolySystem a n_d b g₁ g₂ c`: scalar polynomial control-affine model
     `ẋ = a x + n_d x² + (b + g₁ x + g₂ x²) u`, `y = c x`.
   - `oneDimPastEnergyTrue` and `oneDimFutureEnergyTrue`: exact analytical integral solutions
     `∫ t in 0..(x 0), t * q∓(t)` solving the 1D algebraic quadratic HJB derivative equations
     (`pastHJBOp = 0` and `futureHJBOp = 0` on the open neighborhood of `0` where the discriminant
     and input gain are strictly positive).
   - `oneDimFutureRemainder` (`R^+_d(x)`) and `oneDimPastRemainder` (`R^-_d(x)`): proof that for
     every truncation degree `d ≥ 2`, the Algorithm 1 polynomial approximations converge at true
     Taylor order `R^±_d(x) =o[𝓝 0] (‖x‖ ^ d)`.
   - `example1Sys` (`a = -2, n_d = 1, b = 2, g₁ = -1/5, g₂ = 1/5, c = 2`, `η = 1/2`, `γ = √2`) vs.
     `example1KramerSys` (`g₁ = g₂ = 0`): stabilizing ARE solutions `V₂ = (1 + √3) / 2` and
     `W₂ = √3 - 1`, exact critical gain
     `gammaZero example1Sys.A example1Sys.B example1Sys.C = 2 / √5` (`example1_gammaZero_eq`),
     strict non-quadraticity (`v₃ ≠ 0`, `w₃ ≠ 0`), strict cubic discrepancy when neglecting `g₁`
     (`w₃(example1Sys) ≠ w₃(example1KramerSys)`), and the Theorem 3 proof-step sign witness
     `example1_thm3_past_closedLoop_not_hurwitz`.
2. **Section IV.B — 2D Kawano–Scherpen Quadratic-Bilinear System (`main.tex:1275–1343`)**:
   - `kawanoScherpenSys : PolyControlAffineSystem 2 1 1` (`ẋ₁ = -x₁ + x₂ - x₂² + u + 2 x₂ u`,
     `ẋ₂ = -x₂ + u`, `y = x₁`), Hurwitz stability, controllability, observability, open-loop
     (`η = 0`) and `1 < γ` degree-`d` (`d ≥ 2`, e.g. `d = 4`) HJB residual decay
     `pastHJBResidual =o[𝓝 0] (‖x‖ ^ d)` and `futureHJBResidual =o[𝓝 0] (‖x‖ ^ d)`, plus Remark 2
     non-uniqueness of unsymmetrized `Fin (2 ^ 2) → ℝ` solutions.

## Main declarations

* `Papers.arxiv_2408_08970.oneDimPolySystem`,
  `Papers.arxiv_2408_08970.oneDimPastEnergyTrue`,
  `Papers.arxiv_2408_08970.oneDimFutureEnergyTrue`,
  `Papers.arxiv_2408_08970.oneDimFutureRemainder`,
  `Papers.arxiv_2408_08970.oneDimPastRemainder`
* `Papers.arxiv_2408_08970.pastHJBOp_oneDimPastEnergyTrue_eq_zero`,
  `Papers.arxiv_2408_08970.futureHJBOp_oneDimFutureEnergyTrue_eq_zero`,
  `Papers.arxiv_2408_08970.oneDimFutureRemainder_isLittleO`,
  `Papers.arxiv_2408_08970.oneDimPastRemainder_isLittleO`
* `Papers.arxiv_2408_08970.example1Sys`,
  `Papers.arxiv_2408_08970.example1KramerSys`,
  `Papers.arxiv_2408_08970.example1_gammaZero_eq`,
  `Papers.arxiv_2408_08970.example1_nonquadratic_and_kramer_discrepancy`,
  `Papers.arxiv_2408_08970.example1_thm3_past_closedLoop_not_hurwitz`
* `Papers.arxiv_2408_08970.kawanoScherpenSys`,
  `Papers.arxiv_2408_08970.kawanoScherpenSys_dynamics`,
  `Papers.arxiv_2408_08970.kawanoScherpenSys_openLoop_balancing`,
  `Papers.arxiv_2408_08970.kawanoScherpenSys_remark2_nonunique_unsymmetrized`

## Source correspondence

Corresponds to Nicholas A. Corbin and Boris Kramer, `arXiv:2408.08970v1`:
* Section IV.A (, lines 1088–1274) and Theorem 3 proof (`main.tex:974–976`).
* Section IV.B (, lines 1275–1343) and Remark 2 (`main.tex:958–962`).

## Formalization Notes

`example1_thm3_past_closedLoop_not_hurwitz` provides the concrete intended-domain counterexample
logged in `README.md#formalization-notes` for `main.tex:974–976`: on `example1Sys` at `γ = √2`
(`η = 1 / 2`),
`A + B Bᵀ V₂ = [2 √3]` is anti-Hurwitz (`¬ IsHurwitzStable`), whereas `-(A + B Bᵀ V₂) = [-2 √3]` is
Hurwitz stable and `pastLinearSysLHS` remains invertible (`IsUnit`) for every `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2408_08970

open Matrix Filter Set
open scoped Kronecker Topology Asymptotics

/-! ### 1. 1D Matrix and Kronecker Power Preliminaries -/

private lemma fin_one_pow_eq_zero {k : ℕ} (idx : Fin (1 ^ k)) : idx = ⟨0, by simp⟩ := by
  ext
  exact Nat.lt_one_iff.mp (by simpa only [one_pow] using idx.isLt)

private lemma sum_fin_one_pow {k : ℕ} (f : Fin (1 ^ k) → ℝ) :
    ∑ idx : Fin (1 ^ k), f idx = f ⟨0, by simp⟩ := by
  have huniv : (Finset.univ : Finset (Fin (1 ^ k))) = {⟨0, by simp⟩} := by
    ext idx
    simp [fin_one_pow_eq_zero idx]
  rw [huniv, Finset.sum_singleton]

private lemma reindexVec_vecFlat_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) (idx : Fin (1 ^ 2)) :
    reindexVec (sq 1).symm (vecFlat M) idx = M 0 0 := by
  rw [reindexVec_apply]
  have h : Fin.cast (sq 1) idx = finProdFinEquiv (0, 0) := by
    ext; exact Nat.lt_one_iff.mp (by simp)
  rw [h, vecFlat_apply_finProdFinEquiv]

private lemma isHurwitzStable_fin_one_iff (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.IsHurwitzStable ↔ M 0 0 < 0 := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  constructor
  · intro h
    let v : Fin 1 → ℂ := fun _ ↦ 1
    have hv : v ≠ 0 := fun h0 ↦ one_ne_zero (congr_fun h0 0)
    have heig : (M.map (algebraMap ℝ ℂ)) *ᵥ v = (M 0 0 : ℂ) • v := by
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, v]
    simpa using h (M 0 0 : ℂ) v hv heig
  · intro hneg z v hv heig
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
    have h0 := congr_fun heig 0
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h0
    have hz : z = (algebraMap ℝ ℂ) (M 0 0) := mul_right_cancel₀ hv0 h0.symm
    subst hz
    simpa using hneg

private lemma isObservable_fin_one {a c : ℝ} (hc : c ≠ 0) :
    (Matrix.of fun _ _ : Fin 1 ↦ a).IsObservable (Matrix.of fun _ _ : Fin 1 ↦ c) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := congr_fun (hx 0) 0
  simp only [pow_zero, Matrix.mul_one, Matrix.mulVec, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, Pi.zero_apply] at h0
  ext i
  fin_cases i
  exact (mul_eq_zero.mp h0).resolve_left hc

private lemma isControllable_fin_one {a b : ℝ} (hb : b ≠ 0) :
    (Matrix.of fun _ _ : Fin 1 ↦ a).IsControllable (Matrix.of fun _ _ : Fin 1 ↦ b) := by
  rw [Matrix.isControllable_iff_isObservable_transpose]
  have hAt : (Matrix.of fun _ _ : Fin 1 ↦ a)ᵀ = Matrix.of fun _ _ : Fin 1 ↦ a := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hBt : (Matrix.of fun _ _ : Fin 1 ↦ b)ᵀ = Matrix.of fun _ _ : Fin 1 ↦ b := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [hAt, hBt]
  exact isObservable_fin_one hb

private lemma kronPow_fin_one (x : Fin 1 → ℝ) :
    ∀ (k : ℕ) (idx : Fin (1 ^ k)), kronPow x k idx = (x 0) ^ k
  | 0, idx => by
      rw [fin_one_pow_eq_zero idx]
      simp [kronPow_zero]
  | k + 1, idx => by
      rw [kronPow_succ x k, reindexVec_apply]
      obtain ⟨⟨a, b⟩, hab⟩ :=
        finProdFinEquiv.surjective (Fin.cast (by ring : 1 ^ (k + 1) = 1 ^ k * 1) idx)
      rw [← hab, kronVec_apply_finProdFinEquiv, kronPow_fin_one x k a]
      have hb : b = 0 := Subsingleton.elim _ _
      rw [hb, pow_succ]

private lemma polyInput_term_mulVec {n m : ℕ} (x : Fin n → ℝ) (p : ℕ) (u : Fin m → ℝ) :
    reindexMat rfl (Nat.one_mul m)
        (kronMat (colMat (kronPow x p)) (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ u =
      kronVec (kronPow x p) u := by
  have hu : u = reindexVec (Nat.one_mul m) (kronVec (fun _ : Fin 1 ↦ 1) u) := by
    simpa using (one_kronVec (fun _ : Fin 1 ↦ 1) u).symm
  conv_lhs => rw [hu]
  rw [reindexMat_mulVec, reindexVec_rfl, kronMat_mulVec_kronVec, Matrix.one_mulVec]
  congr 1
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma coordGrad_fin_one_eq {E : (Fin 1 → ℝ) → ℝ} {φ : ℝ → ℝ}
    (hE : ∀ z : Fin 1 → ℝ, E z = φ (z 0)) {x : Fin 1 → ℝ} {d : ℝ}
    (hφ : HasDerivAt φ d (x 0)) :
    coordGrad E x = fun _ ↦ d := by
  have hEq : E = fun z : Fin 1 → ℝ ↦ φ (z 0) := funext hE
  rw [hEq]
  have hproj : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hcomp : HasFDerivAt (fun z : Fin 1 → ℝ ↦ φ (z 0))
      (d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x := by
    simpa [Function.comp_def] using hφ.comp_hasFDerivAt x hproj
  ext i
  fin_cases i
  rw [coordGrad_apply, hcomp.fderiv]
  simp

private lemma norm_fin_one (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  rw [Pi.norm_def]
  simp

private lemma uIcc_zero_subset_Ioo {r s : ℝ} (hr : 0 < r) (hs : s ∈ Ioo (-r) r) :
    uIcc (0 : ℝ) s ⊆ Ioo (-r) r := by
  intro t ht
  rcases le_total 0 s with hnn | hnp
  · rw [uIcc_of_le hnn] at ht
    exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  · rw [uIcc_of_ge hnp] at ht
    exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩

/-! ### 2. Section IV.A: 1D Polynomial System, Ground-Truth Energy & Taylor Convergence -/

/-- General 1D polynomial control-affine system from Section IV.A (`main.tex:1090–1093`):
`ẋ = a x + n_d x² + (b + g₁ x + g₂ x²) u`, `y = c x`. -/
def oneDimPolySystem (a n_d b g₁ g₂ c : ℝ) : PolyControlAffineSystem 1 1 1 where
  deg := 2
  A := Matrix.of fun _ _ ↦ a
  B := Matrix.of fun _ _ ↦ b
  C := Matrix.of fun _ _ ↦ c
  F p := if p = 2 then Matrix.of fun _ _ ↦ n_d else 0
  G p := if p = 1 then Matrix.of fun _ _ ↦ g₁ else if p = 2 then Matrix.of fun _ _ ↦ g₂ else 0
  H _ := 0

/-- Explicit scalar formulas for the drift, input map, and output map of `oneDimPolySystem`. -/
theorem oneDimPolySystem_dynamics (a n_d b g₁ g₂ c : ℝ) (x u : Fin 1 → ℝ) :
    (oneDimPolySystem a n_d b g₁ g₂ c).polyDrift x 0 = a * x 0 + n_d * (x 0) ^ 2 ∧
      ((oneDimPolySystem a n_d b g₁ g₂ c).polyInput x *ᵥ u) 0 =
        (b + g₁ * x 0 + g₂ * (x 0) ^ 2) * u 0 ∧
      (oneDimPolySystem a n_d b g₁ g₂ c).polyOutput x 0 = c * x 0 := by
  have hIcc2 : (Finset.Icc 2 2 : Finset ℕ) = {2} := by decide
  have hIcc12 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [PolyControlAffineSystem.polyDrift_def]
    change ((oneDimPolySystem a n_d b g₁ g₂ c).A *ᵥ x +
      ∑ p ∈ Finset.Icc 2 2, (oneDimPolySystem a n_d b g₁ g₂ c).F p *ᵥ kronPow x p) 0 = _
    rw [hIcc2, Finset.sum_singleton]
    simp only [oneDimPolySystem, ↓reduceIte, Pi.add_apply, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply]
    rw [sum_fin_one_pow, kronPow_fin_one]
  · rw [PolyControlAffineSystem.polyInput_def]
    change ((∑ p ∈ Finset.Icc 1 2,
          (oneDimPolySystem a n_d b g₁ g₂ c).G p *
            reindexMat rfl (Nat.one_mul 1)
              (kronMat (colMat (kronPow x p)) (1 : Matrix (Fin 1) (Fin 1) ℝ))) +
        (oneDimPolySystem a n_d b g₁ g₂ c).B).mulVec u 0 = _
    rw [hIcc12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Matrix.add_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, polyInput_term_mulVec, polyInput_term_mulVec]
    have hk1 : kronVec (kronPow x 1) u ⟨0, by decide⟩ = x 0 * u 0 := by
      have h0 : (⟨0, by decide⟩ : Fin (1 ^ 1 * 1)) = finProdFinEquiv (0, 0) := by decide
      rw [h0, kronVec_apply_finProdFinEquiv, kronPow_fin_one, pow_one]
    have hk2 : kronVec (kronPow x 2) u ⟨0, by decide⟩ = (x 0) ^ 2 * u 0 := by
      have h0 : (⟨0, by decide⟩ : Fin (1 ^ 2 * 1)) = finProdFinEquiv (0, 0) := by decide
      rw [h0, kronVec_apply_finProdFinEquiv, kronPow_fin_one]
    have hs1 : ∑ j : Fin (1 ^ 1 * 1), g₁ * kronVec (kronPow x 1) u j = g₁ * (x 0 * u 0) := by
      have hu1 : (Finset.univ : Finset (Fin (1 ^ 1 * 1))) = {⟨0, by decide⟩} := by decide
      rw [hu1, Finset.sum_singleton, hk1]
    have hs2 : ∑ j : Fin (1 ^ 2 * 1), g₂ * kronVec (kronPow x 2) u j = g₂ * ((x 0) ^ 2 * u 0) := by
      have hu2 : (Finset.univ : Finset (Fin (1 ^ 2 * 1))) = {⟨0, by decide⟩} := by decide
      rw [hu2, Finset.sum_singleton, hk2]
    simp only [oneDimPolySystem, ↓reduceIte, (by decide : (2 : ℕ) ≠ 1), Pi.add_apply,
      Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply, hs1, hs2]
    ring
  · rw [PolyControlAffineSystem.polyOutput_def]
    change ((oneDimPolySystem a n_d b g₁ g₂ c).C *ᵥ x +
      ∑ p ∈ Finset.Icc 2 2, (oneDimPolySystem a n_d b g₁ g₂ c).H p *ᵥ kronPow x p) 0 = _
    rw [hIcc2, Finset.sum_singleton]
    simp [oneDimPolySystem, Matrix.mulVec, dotProduct]

/-- Factored 1D HJB discriminant `(a + n_d s)² + η (b + g₁ s + g₂ s²)² c²`. -/
def oneDimHJBDiscr (a n_d b g₁ g₂ c η s : ℝ) : ℝ :=
  (a + n_d * s) ^ 2 + η * (b + g₁ * s + g₂ * s ^ 2) ^ 2 * c ^ 2

/-- Factored 1D HJB denominator `-(a + n_d s) + √((a + n_d s)² + η g(s)² c²)`. -/
noncomputable def oneDimHJBDenom (a n_d b g₁ g₂ c η s : ℝ) : ℝ :=
  -(a + n_d * s) + Real.sqrt (oneDimHJBDiscr a n_d b g₁ g₂ c η s)

/-- Analytical derivative factor `q^-(s)` such that `dE^-_{γ,true}/ds = s * q^-(s)` solves the 1D
past HJB quadratic equation (`main.tex:1100–1102`). -/
noncomputable def oneDimPastSlope (a n_d b g₁ g₂ c η s : ℝ) : ℝ :=
  oneDimHJBDenom a n_d b g₁ g₂ c η s / (b + g₁ * s + g₂ * s ^ 2) ^ 2

/-- Analytical derivative factor `q^+(s)` such that `dE^+_{γ,true}/ds = s * q^+(s)` solves the 1D
future HJB quadratic equation (`main.tex:1100–1102`). -/
noncomputable def oneDimFutureSlope (a n_d b g₁ g₂ c η s : ℝ) : ℝ :=
  c ^ 2 / oneDimHJBDenom a n_d b g₁ g₂ c η s

/-- Exact analytical past energy function `E^-_{γ,true}(x) = ∫ t in 0..(x 0), t * q^-(t)` for the
1D polynomial system (`main.tex:1100–1104`). -/
noncomputable def oneDimPastEnergyTrue (a n_d b g₁ g₂ c η : ℝ) (x : Fin 1 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(x 0), t * oneDimPastSlope a n_d b g₁ g₂ c η t

/-- Definitional expansion of `oneDimPastEnergyTrue`. -/
theorem oneDimPastEnergyTrue_def (a n_d b g₁ g₂ c η : ℝ) (x : Fin 1 → ℝ) :
    oneDimPastEnergyTrue a n_d b g₁ g₂ c η x =
      ∫ t in (0 : ℝ)..(x 0), t * oneDimPastSlope a n_d b g₁ g₂ c η t := by rfl

/-- Exact analytical future energy function `E^+_{γ,true}(x) = ∫ t in 0..(x 0), t * q^+(t)` for
the 1D polynomial system (`main.tex:1100–1104`). -/
noncomputable def oneDimFutureEnergyTrue (a n_d b g₁ g₂ c η : ℝ) (x : Fin 1 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(x 0), t * oneDimFutureSlope a n_d b g₁ g₂ c η t

/-- Definitional expansion of `oneDimFutureEnergyTrue`. -/
theorem oneDimFutureEnergyTrue_def (a n_d b g₁ g₂ c η : ℝ) (x : Fin 1 → ℝ) :
    oneDimFutureEnergyTrue a n_d b g₁ g₂ c η x =
      ∫ t in (0 : ℝ)..(x 0), t * oneDimFutureSlope a n_d b g₁ g₂ c η t := by rfl

/-- Future energy approximation remainder `R^+_d(x) = E^+_{γ,true}(x) - E^+_{γ,d}(x)` from
Section IV.A (`main.tex:1199–1202`). -/
noncomputable def oneDimFutureRemainder (a n_d b g₁ g₂ c η : ℝ) (d : ℕ)
    (w : ∀ i : ℕ, Fin (1 ^ i) → ℝ) (x : Fin 1 → ℝ) : ℝ :=
  oneDimFutureEnergyTrue a n_d b g₁ g₂ c η x - polyEnergy d w x

/-- Definitional expansion of `oneDimFutureRemainder`. -/
theorem oneDimFutureRemainder_def (a n_d b g₁ g₂ c η : ℝ) (d : ℕ)
    (w : ∀ i : ℕ, Fin (1 ^ i) → ℝ) (x : Fin 1 → ℝ) :
    oneDimFutureRemainder a n_d b g₁ g₂ c η d w x =
      oneDimFutureEnergyTrue a n_d b g₁ g₂ c η x - polyEnergy d w x := by rfl

/-- Past energy approximation remainder `R^-_d(x) = E^-_{γ,true}(x) - E^-_{γ,d}(x)`. -/
noncomputable def oneDimPastRemainder (a n_d b g₁ g₂ c η : ℝ) (d : ℕ)
    (v : ∀ i : ℕ, Fin (1 ^ i) → ℝ) (x : Fin 1 → ℝ) : ℝ :=
  oneDimPastEnergyTrue a n_d b g₁ g₂ c η x - polyEnergy d v x

/-- Definitional expansion of `oneDimPastRemainder`. -/
theorem oneDimPastRemainder_def (a n_d b g₁ g₂ c η : ℝ) (d : ℕ)
    (v : ∀ i : ℕ, Fin (1 ^ i) → ℝ) (x : Fin 1 → ℝ) :
    oneDimPastRemainder a n_d b g₁ g₂ c η d v x =
      oneDimPastEnergyTrue a n_d b g₁ g₂ c η x - polyEnergy d v x := by rfl

private lemma oneDimPastSlope_quad_eq {a n_d b g₁ g₂ c η s : ℝ}
    (hg : b + g₁ * s + g₂ * s ^ 2 ≠ 0) (hΔ : 0 ≤ oneDimHJBDiscr a n_d b g₁ g₂ c η s) :
    let q := oneDimPastSlope a n_d b g₁ g₂ c η s
    q * (a + n_d * s) + (1 / 2 : ℝ) * (b + g₁ * s + g₂ * s ^ 2) ^ 2 * q ^ 2 -
      (η / 2) * c ^ 2 = 0 := by
  intro q
  set G := b + g₁ * s + g₂ * s ^ 2
  set sr := Real.sqrt (oneDimHJBDiscr a n_d b g₁ g₂ c η s)
  have hG2 : G ^ 2 ≠ 0 := pow_ne_zero 2 hg
  have hsq : sr ^ 2 = (a + n_d * s) ^ 2 + η * G ^ 2 * c ^ 2 := Real.sq_sqrt hΔ
  change ((-(a + n_d * s) + sr) / G ^ 2) * (a + n_d * s) +
    (1 / 2 : ℝ) * G ^ 2 * ((-(a + n_d * s) + sr) / G ^ 2) ^ 2 - (η / 2) * c ^ 2 = 0
  field_simp [hG2]
  linear_combination hsq

private lemma oneDimFutureSlope_quad_eq {a n_d b g₁ g₂ c η s : ℝ}
    (hD : oneDimHJBDenom a n_d b g₁ g₂ c η s ≠ 0)
    (hΔ : 0 ≤ oneDimHJBDiscr a n_d b g₁ g₂ c η s) :
    let q := oneDimFutureSlope a n_d b g₁ g₂ c η s
    q * (a + n_d * s) - (η / 2) * (b + g₁ * s + g₂ * s ^ 2) ^ 2 * q ^ 2 +
      (1 / 2 : ℝ) * c ^ 2 = 0 := by
  intro q
  set sr := Real.sqrt (oneDimHJBDiscr a n_d b g₁ g₂ c η s)
  set D := -(a + n_d * s) + sr
  have hD' : D ≠ 0 := hD
  have hsq : sr ^ 2 = (a + n_d * s) ^ 2 + η * (b + g₁ * s + g₂ * s ^ 2) ^ 2 * c ^ 2 :=
    Real.sq_sqrt hΔ
  have hprod : η * (b + g₁ * s + g₂ * s ^ 2) ^ 2 * c ^ 2 = D * (D + 2 * (a + n_d * s)) := by
    dsimp only [D]; linear_combination -hsq
  change (c ^ 2 / D) * (a + n_d * s) -
    (η / 2) * (b + g₁ * s + g₂ * s ^ 2) ^ 2 * (c ^ 2 / D) ^ 2 + (1 / 2 : ℝ) * c ^ 2 = 0
  field_simp [hD']
  linear_combination -c ^ 2 * hprod

private lemma hasDerivAt_oneDimPastEnergyTrue (a n_d b g₁ g₂ c η : ℝ) {r R : ℝ} (hr : 0 < r)
    (hg : ∀ s ∈ Ioo (-r) r, b + g₁ * s + g₂ * s ^ 2 ≠ 0) (hR : R ∈ Ioo (-r) r) :
    HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, t * oneDimPastSlope a n_d b g₁ g₂ c η t)
      (R * oneDimPastSlope a n_d b g₁ g₂ c η R) R := by
  have hcont_Ioo : ContinuousOn (fun t ↦ t * oneDimPastSlope a n_d b g₁ g₂ c η t) (Ioo (-r) r) := by
    refine ContinuousOn.mul continuousOn_id
      (ContinuousOn.div ?_ ?_ fun s hs ↦ pow_ne_zero 2 (hg s hs))
    · refine ContinuousOn.add (Continuous.continuousOn (by fun_prop)) ?_
      exact Real.continuous_sqrt.comp_continuousOn
        (Continuous.continuousOn (by unfold oneDimHJBDiscr; fun_prop))
    · exact Continuous.continuousOn (by fun_prop)
  have hcont_at : ContinuousAt (fun t ↦ t * oneDimPastSlope a n_d b g₁ g₂ c η t) R :=
    hcont_Ioo.continuousAt (Ioo_mem_nhds hR.1 hR.2)
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont_Ioo.mono (uIcc_zero_subset_Ioo hr hR)).intervalIntegrable
    (hcont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo R hR)
    hcont_at

private lemma hasDerivAt_oneDimFutureEnergyTrue (a n_d b g₁ g₂ c η : ℝ) {r R : ℝ} (hr : 0 < r)
    (hD : ∀ s ∈ Ioo (-r) r, oneDimHJBDenom a n_d b g₁ g₂ c η s ≠ 0) (hR : R ∈ Ioo (-r) r) :
    HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, t * oneDimFutureSlope a n_d b g₁ g₂ c η t)
      (R * oneDimFutureSlope a n_d b g₁ g₂ c η R) R := by
  have hcont_Ioo : ContinuousOn (fun t ↦ t * oneDimFutureSlope a n_d b g₁ g₂ c η t)
      (Ioo (-r) r) := by
    refine ContinuousOn.mul continuousOn_id (ContinuousOn.div continuousOn_const ?_ hD)
    refine ContinuousOn.add (Continuous.continuousOn (by fun_prop)) ?_
    exact Real.continuous_sqrt.comp_continuousOn
      (Continuous.continuousOn (by unfold oneDimHJBDiscr; fun_prop))
  have hcont_at : ContinuousAt (fun t ↦ t * oneDimFutureSlope a n_d b g₁ g₂ c η t) R :=
    hcont_Ioo.continuousAt (Ioo_mem_nhds hR.1 hR.2)
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont_Ioo.mono (uIcc_zero_subset_Ioo hr hR)).intervalIntegrable
    (hcont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo R hR)
    hcont_at

/-- **Exact 1D Past HJB Verification (`main.tex:1100–1104`)**: on any open interval `(-r, r)` around
`0` (`r > 0`) where `b + g₁ s + g₂ s² ≠ 0` and the discriminant `oneDimHJBDiscr ≥ 0`, the integral
`oneDimPastEnergyTrue` vanishes at `0` and solves `pastHJBOp = 0` identically. -/
theorem pastHJBOp_oneDimPastEnergyTrue_eq_zero {a n_d b g₁ g₂ c η r : ℝ} (hr : 0 < r)
    (hg : ∀ s ∈ Ioo (-r) r, b + g₁ * s + g₂ * s ^ 2 ≠ 0)
    (hΔ : ∀ s ∈ Ioo (-r) r, 0 ≤ oneDimHJBDiscr a n_d b g₁ g₂ c η s) :
    oneDimPastEnergyTrue a n_d b g₁ g₂ c η 0 = 0 ∧
      ∀ x : Fin 1 → ℝ, x 0 ∈ Ioo (-r) r →
        pastHJBOp (oneDimPolySystem a n_d b g₁ g₂ c).toControlAffineSystem η
          (oneDimPastEnergyTrue a n_d b g₁ g₂ c η) x = 0 := by
  refine ⟨by simp [oneDimPastEnergyTrue_def], fun x hx ↦ ?_⟩
  have hderiv := hasDerivAt_oneDimPastEnergyTrue a n_d b g₁ g₂ c η hr hg hx
  have hgrad := coordGrad_fin_one_eq (oneDimPastEnergyTrue_def a n_d b g₁ g₂ c η) hderiv
  obtain ⟨hf, hg_in, hh⟩ := oneDimPolySystem_dynamics a n_d b g₁ g₂ c x (fun _ ↦ 1)
  rw [pastHJBOp_def, PolyControlAffineSystem.toControlAffineSystem_drift,
    PolyControlAffineSystem.toControlAffineSystem_inputMap,
    PolyControlAffineSystem.toControlAffineSystem_outputMap, hgrad]
  have h_in_t : (((oneDimPolySystem a n_d b g₁ g₂ c).polyInput x)ᵀ *ᵥ
      fun _ : Fin 1 ↦ x 0 * oneDimPastSlope a n_d b g₁ g₂ c η (x 0)) 0 =
      (b + g₁ * x 0 + g₂ * (x 0) ^ 2) * (x 0 * oneDimPastSlope a n_d b g₁ g₂ c η (x 0)) := by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, mul_one] at hg_in ⊢
    rw [hg_in]
  simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hf, hh,
    h_in_t]
  have hq := oneDimPastSlope_quad_eq (hg (x 0) hx) (hΔ (x 0) hx)
  dsimp only at hq
  linear_combination (x 0) ^ 2 * hq

/-- **Exact 1D Future HJB Verification (`main.tex:1100–1104`)**: on any open interval `(-r, r)`
around `0` (`r > 0`) where `a + n_d s < 0` and `oneDimHJBDiscr ≥ 0`, the integral
`oneDimFutureEnergyTrue` vanishes at `0` and solves `futureHJBOp = 0` identically. -/
theorem futureHJBOp_oneDimFutureEnergyTrue_eq_zero {a n_d b g₁ g₂ c η r : ℝ} (hr : 0 < r)
    (ha : ∀ s ∈ Ioo (-r) r, a + n_d * s < 0)
    (hΔ : ∀ s ∈ Ioo (-r) r, 0 ≤ oneDimHJBDiscr a n_d b g₁ g₂ c η s) :
    oneDimFutureEnergyTrue a n_d b g₁ g₂ c η 0 = 0 ∧
      ∀ x : Fin 1 → ℝ, x 0 ∈ Ioo (-r) r →
        futureHJBOp (oneDimPolySystem a n_d b g₁ g₂ c).toControlAffineSystem η
          (oneDimFutureEnergyTrue a n_d b g₁ g₂ c η) x = 0 := by
  have hD_pos : ∀ s ∈ Ioo (-r) r, 0 < oneDimHJBDenom a n_d b g₁ g₂ c η s := fun s hs ↦ by
    have h1 := ha s hs
    have h2 : 0 ≤ Real.sqrt (oneDimHJBDiscr a n_d b g₁ g₂ c η s) := Real.sqrt_nonneg _
    unfold oneDimHJBDenom; linarith
  refine ⟨by simp [oneDimFutureEnergyTrue_def], fun x hx ↦ ?_⟩
  have hderiv :=
    hasDerivAt_oneDimFutureEnergyTrue a n_d b g₁ g₂ c η hr (fun s hs ↦ (hD_pos s hs).ne') hx
  have hgrad := coordGrad_fin_one_eq (oneDimFutureEnergyTrue_def a n_d b g₁ g₂ c η) hderiv
  obtain ⟨hf, hg_in, hh⟩ := oneDimPolySystem_dynamics a n_d b g₁ g₂ c x (fun _ ↦ 1)
  rw [futureHJBOp_def, PolyControlAffineSystem.toControlAffineSystem_drift,
    PolyControlAffineSystem.toControlAffineSystem_inputMap,
    PolyControlAffineSystem.toControlAffineSystem_outputMap, hgrad]
  have h_in_t : (((oneDimPolySystem a n_d b g₁ g₂ c).polyInput x)ᵀ *ᵥ
      fun _ : Fin 1 ↦ x 0 * oneDimFutureSlope a n_d b g₁ g₂ c η (x 0)) 0 =
      (b + g₁ * x 0 + g₂ * (x 0) ^ 2) * (x 0 * oneDimFutureSlope a n_d b g₁ g₂ c η (x 0)) := by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, mul_one] at hg_in ⊢
    rw [hg_in]
  simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hf, hh,
    h_in_t]
  have hq := oneDimFutureSlope_quad_eq (hD_pos (x 0) hx).ne' (hΔ (x 0) hx)
  dsimp only at hq
  linear_combination (x 0) ^ 2 * hq

private lemma polyEnergy_fin_one_eq (d : ℕ) (w : ∀ i : ℕ, Fin (1 ^ i) → ℝ) (x : Fin 1 → ℝ) :
    polyEnergy d w x = (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 d, w k ⟨0, by simp⟩ * (x 0) ^ k := by
  rw [polyEnergy_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct, sum_fin_one_pow, kronPow_fin_one]

private lemma hasDerivAt_polyEnergy_fin_one {d : ℕ} (hd : 2 ≤ d)
    (w : ∀ i : ℕ, Fin (1 ^ i) → ℝ) {q₂ : ℝ} (hq₂ : w 2 ⟨0, by simp⟩ = q₂) (s : ℝ) :
    let q_poly := q₂ + (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, (k : ℝ) * w k ⟨0, by simp⟩ * s ^ (k - 2)
    HasDerivAt (fun u ↦ polyEnergy d w (fun _ ↦ u)) (s * q_poly) s := by
  intro q_poly
  have hsplit : Finset.Icc 2 d = insert 2 (Finset.Icc 3 d) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hfn : (fun u : ℝ ↦ polyEnergy d w (fun _ ↦ u)) =
      fun u ↦ (1 / 2 : ℝ) * (q₂ * u ^ 2 + ∑ k ∈ Finset.Icc 3 d, w k ⟨0, by simp⟩ * u ^ k) := by
    ext u
    rw [polyEnergy_fin_one_eq, hsplit, Finset.sum_insert (by simp), hq₂]
  rw [hfn]
  have hd_sum : HasDerivAt
      (fun u : ℝ ↦ (1 / 2 : ℝ) * (q₂ * u ^ 2 + ∑ k ∈ Finset.Icc 3 d, w k ⟨0, by simp⟩ * u ^ k))
      ((1 / 2 : ℝ) * (q₂ * (2 * s ^ (2 - 1)) +
        ∑ k ∈ Finset.Icc 3 d, w k ⟨0, by simp⟩ * ((k : ℝ) * s ^ (k - 1)))) s := by
    refine HasDerivAt.const_mul (1 / 2 : ℝ) (HasDerivAt.add ?_ ?_)
    · exact (hasDerivAt_pow 2 s).const_mul q₂
    · exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow k s).const_mul _
  refine hd_sum.congr_deriv ?_
  dsimp only [q_poly]
  have hsum_eq : ∑ k ∈ Finset.Icc 3 d, w k ⟨0, by simp⟩ * ((k : ℝ) * s ^ (k - 1)) =
      s * ∑ k ∈ Finset.Icc 3 d, (k : ℝ) * w k ⟨0, by simp⟩ * s ^ (k - 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow : s ^ (k - 1) = s * s ^ (k - 2) := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    rw [hpow]
    ring
  rw [hsum_eq]
  ring

private lemma mvt_isLittleO_of_deriv_isLittleO {φ : ℝ → ℝ} {φ' : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h0 : φ 0 = 0) (hderiv : ∀ s ∈ Ioo (-r) r, HasDerivAt φ (φ' s) s)
    {d : ℕ} (hd : 1 ≤ d) (ho : φ' =o[𝓝 0] fun s : ℝ ↦ |s| ^ (d - 1)) :
    (fun x : Fin 1 → ℝ ↦ φ (x 0)) =o[𝓝 0] fun x : Fin 1 → ℝ ↦ ‖x‖ ^ d := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have h_ev := (Asymptotics.isLittleO_iff.mp ho) hε
  rw [Metric.eventually_nhds_iff] at h_ev ⊢
  obtain ⟨δ₁, hδ₁, hbound⟩ := h_ev
  refine ⟨min r δ₁, lt_min hr hδ₁, fun x hx ↦ ?_⟩
  rw [dist_zero_right] at hx
  rw [norm_fin_one] at hx ⊢
  have hx_r : |x 0| < r := lt_of_lt_of_le hx (min_le_left _ _)
  have hx_δ : |x 0| < δ₁ := lt_of_lt_of_le hx (min_le_right _ _)
  have hIoo : uIcc (0 : ℝ) (x 0) ⊆ Ioo (-r) r := uIcc_zero_subset_Ioo hr (abs_lt.mp hx_r)
  have hdiff : ∀ t ∈ uIcc (0 : ℝ) (x 0), HasDerivWithinAt φ (φ' t) (uIcc 0 (x 0)) t :=
    fun t ht ↦ (hderiv t (hIoo ht)).hasDerivWithinAt
  have hslope : ∀ t ∈ uIcc (0 : ℝ) (x 0), ‖φ' t‖ ≤ ε * |x 0| ^ (d - 1) := by
    intro t ht
    have ht_le : |t| ≤ |x 0| := by
      rcases le_total 0 (x 0) with hnn | hnp
      · rw [uIcc_of_le hnn] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hnn]
        exact ht.2
      · rw [uIcc_of_ge hnp] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hnp]
        linarith [ht.1]
    have ht_δ : dist t 0 < δ₁ := by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact lt_of_le_of_lt ht_le hx_δ
    have hb := hbound ht_δ
    simp only [Real.norm_eq_abs, abs_pow, abs_abs] at hb ⊢
    exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht_le _) hε.le)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hslope (convex_uIcc 0 (x 0))
    left_mem_uIcc right_mem_uIcc
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc ‖φ (x 0)‖ = |φ (x 0)| := Real.norm_eq_abs _
    _ ≤ ε * |x 0| ^ (d - 1) * |x 0| := hmvt
    _ = ε * ‖|x 0| ^ d‖ := by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _), mul_assoc, ← pow_succ,
          Nat.sub_add_cancel hd]

private lemma deriv_isLittleO_of_hjb_bracket {HJB : (Fin 1 → ℝ) → ℝ} {φ' bracket : ℝ → ℝ}
    {r c₀ : ℝ} {d : ℕ} (hd : 2 ≤ d) (hr : 0 < r) (hc₀ : 0 < c₀) (hφ'0 : φ' 0 = 0)
    (hHJB : HJB =o[𝓝 0] fun x : Fin 1 → ℝ ↦ ‖x‖ ^ d)
    (hbr_eq : ∀ s ∈ Ioo (-r) r, -HJB (fun _ ↦ s) = φ' s * (s * bracket s))
    (hbr_lb : ∀ᶠ s : ℝ in 𝓝 0, c₀ ≤ |bracket s|) :
    φ' =o[𝓝 0] fun s : ℝ ↦ |s| ^ (d - 1) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hw_ev : {x : Fin 1 → ℝ | ‖HJB x‖ ≤ (ε * c₀) * ‖‖x‖ ^ d‖} ∈
      𝓝 ((fun _ : Fin 1 ↦ (0 : ℝ))) := (Asymptotics.isLittleO_iff.mp hHJB) (mul_pos hε hc₀)
  have h_emb : Continuous (fun s : ℝ ↦ (fun _ : Fin 1 ↦ s)) := continuous_pi fun _ ↦ continuous_id
  have hw_1d : ∀ᶠ s : ℝ in 𝓝 0, |HJB (fun _ ↦ s)| ≤ (ε * c₀) * |s| ^ d := by
    filter_upwards [h_emb.continuousAt.preimage_mem_nhds hw_ev] with s hs
    change ‖HJB (fun _ ↦ s)‖ ≤ (ε * c₀) * ‖‖(fun _ : Fin 1 ↦ s)‖ ^ d‖ at hs
    rwa [norm_fin_one, Real.norm_eq_abs,
      Real.norm_of_nonneg (pow_nonneg (abs_nonneg s) d)] at hs
  filter_upwards [hw_1d, hbr_lb, Ioo_mem_nhds (by linarith : -r < 0) hr] with s hs hlb hs_r
  simp only [Real.norm_eq_abs, abs_pow, abs_abs]
  by_cases hs0 : s = 0
  · subst hs0
    rw [hφ'0, abs_zero]
    positivity
  · have hprod_le : |φ' s| * (|s| * c₀) ≤ (ε * c₀) * |s| ^ d := by
      calc |φ' s| * (|s| * c₀)
          ≤ |φ' s| * (|s| * |bracket s|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlb (abs_nonneg s)) (abs_nonneg _)
        _ = |φ' s * (s * bracket s)| := by rw [abs_mul, abs_mul]
        _ = |-HJB (fun _ ↦ s)| := by rw [hbr_eq s hs_r]
        _ = |HJB (fun _ ↦ s)| := abs_neg _
        _ ≤ (ε * c₀) * |s| ^ d := hs
    have hpos_sc : 0 < |s| * c₀ := mul_pos (abs_pos.mpr hs0) hc₀
    have hpow_split : (ε * c₀) * |s| ^ d = (ε * |s| ^ (d - 1)) * (|s| * c₀) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow_split] at hprod_le
    exact le_of_mul_le_mul_right hprod_le hpos_sc

private lemma oneDim_hjbDiscr_pos_eventually {a n_d b g₁ g₂ c η : ℝ} (ha : a < 0) (hη : 0 ≤ η) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 < oneDimHJBDiscr a n_d b g₁ g₂ c η s := by
  have h0 : 0 < oneDimHJBDiscr a n_d b g₁ g₂ c η 0 := by
    unfold oneDimHJBDiscr
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha.ne
    have hrem : 0 ≤ η * (b + g₁ * 0 + g₂ * 0 ^ 2) ^ 2 * c ^ 2 := by positivity
    linarith
  exact (show Continuous (oneDimHJBDiscr a n_d b g₁ g₂ c η) by
    unfold oneDimHJBDiscr; fun_prop).continuousAt.eventually (Ioi_mem_nhds h0)

/-- **Taylor Remainder Convergence for 1D Future Energy (`main.tex:1199–1207`)**: when `a < 0` and
`0 ≤ η`, for every stabilizing future ARE solution `W₂` and truncation degree `d ≥ 2`, the
Algorithm 1 coefficients `w = futureEnergyCoeffs ...` satisfy
`R^+_d(x) = E^+_{γ,true}(x) - polyEnergy d w x =o[𝓝 0] (‖x‖ ^ d)`. -/
theorem oneDimFutureRemainder_isLittleO {a n_d b g₁ g₂ c η : ℝ}
    (ha : a < 0) (hη : 0 ≤ η)
    {W₂ : Matrix (Fin 1) (Fin 1) ℝ}
    (hW₂ : IsStabilizingFutureARE (oneDimPolySystem a n_d b g₁ g₂ c).A
      (oneDimPolySystem a n_d b g₁ g₂ c).B (oneDimPolySystem a n_d b g₁ g₂ c).C η W₂)
    (d : ℕ) (hd : 2 ≤ d) :
    let w := futureEnergyCoeffs (oneDimPolySystem a n_d b g₁ g₂ c) η
      (reindexVec (sq 1).symm (vecFlat W₂))
    oneDimFutureRemainder a n_d b g₁ g₂ c η d w =o[𝓝 0] fun x : Fin 1 → ℝ ↦ ‖x‖ ^ d := by
  intro w
  let sys := oneDimPolySystem a n_d b g₁ g₂ c
  obtain ⟨_, hHJB_w⟩ := futureEnergyCoeffs_isLittleO sys η hW₂ d hd
  obtain ⟨_, hw2_eq, _⟩ := futureEnergyCoeffs_two_of_isSymm sys η hW₂.1.1
  have hW₂_stab : a - η * b ^ 2 * W₂ 0 0 < 0 := by
    have h := (isHurwitzStable_fin_one_iff _).mp hW₂.2
    simp only [oneDimPolySystem, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply, smul_eq_mul] at h
    linarith [show η * (b * b * W₂ 0 0) = η * b ^ 2 * W₂ 0 0 by ring]
  have hΔ0 : 0 ≤ oneDimHJBDiscr a n_d b g₁ g₂ c η 0 := by unfold oneDimHJBDiscr; positivity
  have hD0_pos : 0 < oneDimHJBDenom a n_d b g₁ g₂ c η 0 := by
    have := Real.sqrt_nonneg (oneDimHJBDiscr a n_d b g₁ g₂ c η 0)
    unfold oneDimHJBDenom; linarith
  have hW₂_eq_slope0 : W₂ 0 0 = oneDimFutureSlope a n_d b g₁ g₂ c η 0 := by
    have hare := congr_fun (congr_fun hW₂.1.2.2 0) 0
    simp only [futureAREResidual_def, oneDimPolySystem, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, Matrix.zero_apply,
      smul_eq_mul] at hare
    have hq0 := oneDimFutureSlope_quad_eq hD0_pos.ne' hΔ0
    dsimp only at hq0
    have hdiff : (W₂ 0 0 - oneDimFutureSlope a n_d b g₁ g₂ c η 0) *
        (2 * a - η * b ^ 2 * (W₂ 0 0 + oneDimFutureSlope a n_d b g₁ g₂ c η 0)) = 0 := by
      linear_combination hare - 2 * hq0
    have hfac_neg : 2 * a - η * b ^ 2 * (W₂ 0 0 + oneDimFutureSlope a n_d b g₁ g₂ c η 0) < 0 := by
      have hq0_nn : 0 ≤ oneDimFutureSlope a n_d b g₁ g₂ c η 0 :=
        div_nonneg (sq_nonneg c) hD0_pos.le
      have : 0 ≤ η * b ^ 2 * oneDimFutureSlope a n_d b g₁ g₂ c η 0 := by positivity
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hfac_neg.ne)
  have h_open : ∀ᶠ s : ℝ in 𝓝 0, a + n_d * s < 0 :=
    (show Continuous (fun s : ℝ ↦ a + n_d * s) by fun_prop).continuousAt.eventually
      (Iio_mem_nhds (by simpa using ha))
  obtain ⟨r, hr, hr_prop⟩ :=
    Metric.eventually_nhds_iff.mp (h_open.and (oneDim_hjbDiscr_pos_eventually ha hη))
  have ha_r : ∀ s ∈ Ioo (-r) r, a + n_d * s < 0 := fun s hs ↦
    (hr_prop (by rw [dist_zero_right, Real.norm_eq_abs]; exact abs_lt.mpr hs)).1
  have hΔ_r : ∀ s ∈ Ioo (-r) r, 0 ≤ oneDimHJBDiscr a n_d b g₁ g₂ c η s := fun s hs ↦
    (hr_prop (by rw [dist_zero_right, Real.norm_eq_abs]; exact abs_lt.mpr hs)).2.le
  have hD_r : ∀ s ∈ Ioo (-r) r, oneDimHJBDenom a n_d b g₁ g₂ c η s ≠ 0 := fun s hs ↦ by
    have := ha_r s hs
    have := Real.sqrt_nonneg (oneDimHJBDiscr a n_d b g₁ g₂ c η s)
    unfold oneDimHJBDenom; linarith
  let q_poly : ℝ → ℝ := fun s ↦
    W₂ 0 0 + (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, (k : ℝ) * w k ⟨0, by simp⟩ * s ^ (k - 2)
  let φ : ℝ → ℝ := fun s ↦ oneDimFutureRemainder a n_d b g₁ g₂ c η d w (fun _ ↦ s)
  let φ' : ℝ → ℝ := fun s ↦ s * (oneDimFutureSlope a n_d b g₁ g₂ c η s - q_poly s)
  have hw2_val : w 2 ⟨0, by simp⟩ = W₂ 0 0 := by
    change futureEnergyCoeffs sys η (reindexVec (sq 1).symm (vecFlat W₂)) 2 ⟨0, by simp⟩ = W₂ 0 0
    rw [hw2_eq, reindexVec_vecFlat_fin_one]
  have hpoly_deriv : ∀ s : ℝ,
      HasDerivAt (fun u ↦ polyEnergy d w (fun _ ↦ u)) (s * q_poly s) s :=
    fun s ↦ hasDerivAt_polyEnergy_fin_one hd w hw2_val s
  have hφ_deriv : ∀ s ∈ Ioo (-r) r, HasDerivAt φ (φ' s) s := fun s hs ↦
    ((hasDerivAt_oneDimFutureEnergyTrue a n_d b g₁ g₂ c η hr hD_r hs).sub
      (hpoly_deriv s)).congr_deriv (by dsimp [φ']; ring)
  let bracket : ℝ → ℝ := fun s ↦
    (a + n_d * s) - (η / 2) * (b + g₁ * s + g₂ * s ^ 2) ^ 2 *
      (oneDimFutureSlope a n_d b g₁ g₂ c η s + q_poly s)
  have hbracket_eq : ∀ s ∈ Ioo (-r) r,
      -futureHJBOp sys.toControlAffineSystem η (polyEnergy d w) (fun _ ↦ s) =
        φ' s * (s * bracket s) := by
    intro s hs
    have hgrad_w := coordGrad_fin_one_eq
      (fun z : Fin 1 → ℝ ↦ congr_arg (polyEnergy d w) (funext fun i ↦ by fin_cases i; rfl))
      (x := fun _ ↦ s) (hpoly_deriv s)
    have hq_true := oneDimFutureSlope_quad_eq (hD_r s hs) (hΔ_r s hs)
    dsimp only at hq_true
    obtain ⟨hf, hg_in, hh⟩ := oneDimPolySystem_dynamics a n_d b g₁ g₂ c (fun _ ↦ s) (fun _ ↦ 1)
    have h_in_w : ((sys.polyInput (fun _ ↦ s))ᵀ *ᵥ fun _ : Fin 1 ↦ s * q_poly s) 0 =
        (b + g₁ * s + g₂ * s ^ 2) * (s * q_poly s) := by
      simp only [sys, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, mul_one] at hg_in ⊢
      rw [hg_in]
    rw [futureHJBOp_def, PolyControlAffineSystem.toControlAffineSystem_drift,
      PolyControlAffineSystem.toControlAffineSystem_inputMap,
      PolyControlAffineSystem.toControlAffineSystem_outputMap, hgrad_w]
    simp only [sys, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hf, hh, h_in_w, φ', bracket]
    linear_combination -s ^ 2 * hq_true
  have hbracket_0 : bracket 0 = a - η * b ^ 2 * W₂ 0 0 := by
    have hsum0 : ∑ k ∈ Finset.Icc 3 d, (k : ℝ) * w k ⟨0, by simp⟩ * (0 : ℝ) ^ (k - 2) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega), mul_zero]
    dsimp only [bracket, q_poly]
    rw [hsum0, ← hW₂_eq_slope0]; ring
  have hbracket_cont : ContinuousAt bracket 0 := by
    refine ContinuousAt.sub (by fun_prop) (ContinuousAt.mul (by fun_prop) (ContinuousAt.add ?_ ?_))
    · refine ContinuousAt.div continuousAt_const ?_ hD0_pos.ne'
      refine ContinuousAt.add (by fun_prop) (Real.continuous_sqrt.continuousAt.comp ?_)
      unfold oneDimHJBDiscr; fun_prop
    · dsimp only [q_poly]; fun_prop
  let c₀ : ℝ := |a - η * b ^ 2 * W₂ 0 0| / 2
  have hbracket_lb : ∀ᶠ s : ℝ in 𝓝 0, c₀ ≤ |bracket s| :=
    hbracket_cont.abs.eventually (Ici_mem_nhds (by
      dsimp only; rw [hbracket_0]; exact half_lt_self (abs_pos.mpr hW₂_stab.ne)))
  have hφ'_o := deriv_isLittleO_of_hjb_bracket hd hr (half_pos (abs_pos.mpr hW₂_stab.ne))
    (by simp [φ']) hHJB_w hbracket_eq hbracket_lb
  have hφ0 : φ 0 = 0 := by
    have hsum0 : ∑ k ∈ Finset.Icc 2 d, w k 0 * (0 : ℝ) ^ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega), mul_zero]
    simp [φ, oneDimFutureRemainder_def, oneDimFutureEnergyTrue_def, polyEnergy_fin_one_eq, hsum0]
  rw [show oneDimFutureRemainder a n_d b g₁ g₂ c η d w = fun x : Fin 1 → ℝ ↦ φ (x 0) from
    funext fun x ↦ congr_arg _ (funext fun i ↦ by fin_cases i; rfl)]
  exact mvt_isLittleO_of_deriv_isLittleO hr hφ0 hφ_deriv (by omega : 1 ≤ d) hφ'_o

/-- **Taylor Remainder Convergence for 1D Past Energy**: when `a < 0`, `b ≠ 0`, and `0 ≤ η`, for
every stabilizing past ARE solution `V₂` and truncation degree `d ≥ 2`, the Algorithm 1
coefficients `v = pastEnergyCoeffs ...` satisfy
`R^-_d(x) = E^-_{γ,true}(x) - polyEnergy d v x =o[𝓝 0] (‖x‖ ^ d)`. -/
theorem oneDimPastRemainder_isLittleO {a n_d b g₁ g₂ c η : ℝ}
    (ha : a < 0) (hb : b ≠ 0) (hη : 0 ≤ η)
    {V₂ : Matrix (Fin 1) (Fin 1) ℝ}
    (hV₂ : IsStabilizingPastARE (oneDimPolySystem a n_d b g₁ g₂ c).A
      (oneDimPolySystem a n_d b g₁ g₂ c).B (oneDimPolySystem a n_d b g₁ g₂ c).C η V₂)
    (d : ℕ) (hd : 2 ≤ d) :
    let v := pastEnergyCoeffs (oneDimPolySystem a n_d b g₁ g₂ c) η
      (reindexVec (sq 1).symm (vecFlat V₂))
    oneDimPastRemainder a n_d b g₁ g₂ c η d v =o[𝓝 0] fun x : Fin 1 → ℝ ↦ ‖x‖ ^ d := by
  intro v
  let sys := oneDimPolySystem a n_d b g₁ g₂ c
  obtain ⟨_, hHJB_v⟩ := pastEnergyCoeffs_isLittleO sys η hV₂ d hd
  obtain ⟨_, hv2_eq, _⟩ := pastEnergyCoeffs_two_of_isSymm sys η hV₂.1.1
  have hV₂_stab : 0 < a + b ^ 2 * V₂ 0 0 := by
    have h := (isHurwitzStable_fin_one_iff _).mp hV₂.2
    simp only [oneDimPolySystem, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply, neg_lt_zero] at h
    linarith [show b * b * V₂ 0 0 = b ^ 2 * V₂ 0 0 by ring]
  have hΔ0 : 0 ≤ oneDimHJBDiscr a n_d b g₁ g₂ c η 0 := by unfold oneDimHJBDiscr; positivity
  have hg0 : b + g₁ * 0 + g₂ * 0 ^ 2 ≠ 0 := by simpa using hb
  have hV₂_eq_slope0 : V₂ 0 0 = oneDimPastSlope a n_d b g₁ g₂ c η 0 := by
    have hare := congr_fun (congr_fun hV₂.1.2.2 0) 0
    simp only [pastAREResidual_def, oneDimPolySystem, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, Matrix.zero_apply,
      smul_eq_mul] at hare
    have hq0 := oneDimPastSlope_quad_eq hg0 hΔ0
    dsimp only at hq0
    have hdiff : (V₂ 0 0 - oneDimPastSlope a n_d b g₁ g₂ c η 0) *
        (2 * a + b ^ 2 * (V₂ 0 0 + oneDimPastSlope a n_d b g₁ g₂ c η 0)) = 0 := by
      linear_combination hare - 2 * hq0
    have hfac_pos : 0 < 2 * a + b ^ 2 * (V₂ 0 0 + oneDimPastSlope a n_d b g₁ g₂ c η 0) := by
      have hq_ab : 0 < a + b ^ 2 * oneDimPastSlope a n_d b g₁ g₂ c η 0 := by
        dsimp only [oneDimPastSlope, oneDimHJBDenom]
        rw [show (b + g₁ * 0 + g₂ * 0 ^ 2) ^ 2 = b ^ 2 by ring,
          mul_div_cancel₀ _ (pow_ne_zero 2 hb)]
        have hsq_pos : 0 < oneDimHJBDiscr a n_d b g₁ g₂ c η 0 := by
          unfold oneDimHJBDiscr
          have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha.ne
          have : 0 ≤ η * (b + g₁ * 0 + g₂ * 0 ^ 2) ^ 2 * c ^ 2 := by positivity
          linarith
        linarith [Real.sqrt_pos.mpr hsq_pos]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hfac_pos.ne')
  have hg_ev : ∀ᶠ s : ℝ in 𝓝 0, b + g₁ * s + g₂ * s ^ 2 ≠ 0 :=
    (show Continuous (fun s : ℝ ↦ b + g₁ * s + g₂ * s ^ 2) by
      fun_prop).continuousAt.eventually_ne hg0
  obtain ⟨r, hr, hr_prop⟩ :=
    Metric.eventually_nhds_iff.mp (hg_ev.and (oneDim_hjbDiscr_pos_eventually ha hη))
  have hg_r : ∀ s ∈ Ioo (-r) r, b + g₁ * s + g₂ * s ^ 2 ≠ 0 := fun s hs ↦
    (hr_prop (by rw [dist_zero_right, Real.norm_eq_abs]; exact abs_lt.mpr hs)).1
  have hΔ_r : ∀ s ∈ Ioo (-r) r, 0 ≤ oneDimHJBDiscr a n_d b g₁ g₂ c η s := fun s hs ↦
    (hr_prop (by rw [dist_zero_right, Real.norm_eq_abs]; exact abs_lt.mpr hs)).2.le
  let q_poly : ℝ → ℝ := fun s ↦
    V₂ 0 0 + (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, (k : ℝ) * v k ⟨0, by simp⟩ * s ^ (k - 2)
  let φ : ℝ → ℝ := fun s ↦ oneDimPastRemainder a n_d b g₁ g₂ c η d v (fun _ ↦ s)
  let φ' : ℝ → ℝ := fun s ↦ s * (oneDimPastSlope a n_d b g₁ g₂ c η s - q_poly s)
  have hv2_val : v 2 ⟨0, by simp⟩ = V₂ 0 0 := by
    change pastEnergyCoeffs sys η (reindexVec (sq 1).symm (vecFlat V₂)) 2 ⟨0, by simp⟩ = V₂ 0 0
    rw [hv2_eq, reindexVec_vecFlat_fin_one]
  have hpoly_deriv : ∀ s : ℝ,
      HasDerivAt (fun u ↦ polyEnergy d v (fun _ ↦ u)) (s * q_poly s) s :=
    fun s ↦ hasDerivAt_polyEnergy_fin_one hd v hv2_val s
  have hφ_deriv : ∀ s ∈ Ioo (-r) r, HasDerivAt φ (φ' s) s := fun s hs ↦
    ((hasDerivAt_oneDimPastEnergyTrue a n_d b g₁ g₂ c η hr hg_r hs).sub
      (hpoly_deriv s)).congr_deriv (by dsimp [φ']; ring)
  let bracket : ℝ → ℝ := fun s ↦
    (a + n_d * s) + (1 / 2 : ℝ) * (b + g₁ * s + g₂ * s ^ 2) ^ 2 *
      (oneDimPastSlope a n_d b g₁ g₂ c η s + q_poly s)
  have hbracket_eq : ∀ s ∈ Ioo (-r) r,
      -pastHJBOp sys.toControlAffineSystem η (polyEnergy d v) (fun _ ↦ s) =
        φ' s * (s * bracket s) := by
    intro s hs
    have hgrad_v := coordGrad_fin_one_eq
      (fun z : Fin 1 → ℝ ↦ congr_arg (polyEnergy d v) (funext fun i ↦ by fin_cases i; rfl))
      (x := fun _ ↦ s) (hpoly_deriv s)
    have hq_true := oneDimPastSlope_quad_eq (hg_r s hs) (hΔ_r s hs)
    dsimp only at hq_true
    obtain ⟨hf, hg_in, hh⟩ := oneDimPolySystem_dynamics a n_d b g₁ g₂ c (fun _ ↦ s) (fun _ ↦ 1)
    have h_in_v : ((sys.polyInput (fun _ ↦ s))ᵀ *ᵥ fun _ : Fin 1 ↦ s * q_poly s) 0 =
        (b + g₁ * s + g₂ * s ^ 2) * (s * q_poly s) := by
      simp only [sys, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, mul_one] at hg_in ⊢
      rw [hg_in]
    rw [pastHJBOp_def, PolyControlAffineSystem.toControlAffineSystem_drift,
      PolyControlAffineSystem.toControlAffineSystem_inputMap,
      PolyControlAffineSystem.toControlAffineSystem_outputMap, hgrad_v]
    simp only [sys, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hf, hh, h_in_v, φ', bracket]
    linear_combination -s ^ 2 * hq_true
  have hbracket_0 : bracket 0 = a + b ^ 2 * V₂ 0 0 := by
    have hsum0 : ∑ k ∈ Finset.Icc 3 d, (k : ℝ) * v k ⟨0, by simp⟩ * (0 : ℝ) ^ (k - 2) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega), mul_zero]
    dsimp only [bracket, q_poly]
    rw [hsum0, ← hV₂_eq_slope0]; ring
  have hbracket_cont : ContinuousAt bracket 0 := by
    refine ContinuousAt.add (by fun_prop) (ContinuousAt.mul (by fun_prop) (ContinuousAt.add ?_ ?_))
    · refine ContinuousAt.div ?_ (by fun_prop) (pow_ne_zero 2 hg0)
      refine ContinuousAt.add (by fun_prop) (Real.continuous_sqrt.continuousAt.comp ?_)
      unfold oneDimHJBDiscr; fun_prop
    · dsimp only [q_poly]; fun_prop
  let c₀ : ℝ := |a + b ^ 2 * V₂ 0 0| / 2
  have hbracket_lb : ∀ᶠ s : ℝ in 𝓝 0, c₀ ≤ |bracket s| :=
    hbracket_cont.abs.eventually (Ici_mem_nhds (by
      dsimp only; rw [hbracket_0]; exact half_lt_self (abs_pos.mpr hV₂_stab.ne')))
  have hφ'_o := deriv_isLittleO_of_hjb_bracket hd hr (half_pos (abs_pos.mpr hV₂_stab.ne'))
    (by simp [φ']) hHJB_v hbracket_eq hbracket_lb
  have hφ0 : φ 0 = 0 := by
    have hsum0 : ∑ k ∈ Finset.Icc 2 d, v k 0 * (0 : ℝ) ^ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega), mul_zero]
    simp [φ, oneDimPastRemainder_def, oneDimPastEnergyTrue_def, polyEnergy_fin_one_eq, hsum0]
  rw [show oneDimPastRemainder a n_d b g₁ g₂ c η d v = fun x : Fin 1 → ℝ ↦ φ (x 0) from
    funext fun x ↦ congr_arg _ (funext fun i ↦ by fin_cases i; rfl)]
  exact mvt_isLittleO_of_deriv_isLittleO hr hφ0 hφ_deriv (by omega : 1 ≤ d) hφ'_o

/-! ### 3. Concrete Example 1 (`main.tex:1103`, Kramer et al. [2024] Comparison & Theorem 3 Sign) -/

/-- Concrete 1D polynomial benchmark from Section IV.A (`main.tex:1103`):
`a = -2`, `n_d = 1`, `b = 2`, `g₁ = -1/5`, `g₂ = 1/5`, `c = 2`. -/
noncomputable def example1Sys : PolyControlAffineSystem 1 1 1 :=
  oneDimPolySystem (-2) 1 2 (-1 / 5) (1 / 5) 2

/-- Simplified Kramer et al. [2024] quadratic-drift model for Example 1 (`main.tex:1095–1096`,
`1268–1273`), setting `g₁ = g₂ = 0`. -/
def example1KramerSys : PolyControlAffineSystem 1 1 1 :=
  oneDimPolySystem (-2) 1 2 0 0 2

/-- Explicit stabilizing past ARE matrix `V₂ = [(1 + √3) / 2]` for `example1Sys` at `η = 1 / 2`
(`γ = √2`). -/
noncomputable def example1PastV2 : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (1 + Real.sqrt 3) / 2

/-- Explicit stabilizing future ARE matrix `W₂ = [√3 - 1]` for `example1Sys` at `η = 1 / 2`
(`γ = √2`). -/
noncomputable def example1FutureW2 : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ Real.sqrt 3 - 1

private lemma sqrt_three_bounds : (1 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  refine ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num), ?_⟩
  rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma posSemidef_fin_one_of_nonneg {v : ℝ} (hv : 0 ≤ v) :
    (Matrix.of fun _ _ : Fin 1 ↦ v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i; fin_cases j; rfl
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply]
    nlinarith [sq_nonneg (x 0)]

private lemma isStabilizingPastARE_example1PastV2 :
    IsStabilizingPastARE example1Sys.A example1Sys.B example1Sys.C (1 / 2) example1PastV2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hgt1, _⟩ := sqrt_three_bounds
  refine ⟨⟨by ext i j; fin_cases i; fin_cases j; rfl,
      posSemidef_fin_one_of_nonneg (by linarith), ?_⟩, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp only [pastAREResidual_def, example1Sys, oneDimPolySystem, example1PastV2,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply, Matrix.zero_apply, smul_eq_mul]
    linear_combination hsq
  · rw [isHurwitzStable_fin_one_iff]
    simp only [example1Sys, oneDimPolySystem, example1PastV2, Matrix.neg_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply]
    linarith

private lemma isStabilizingFutureARE_example1FutureW2 :
    IsStabilizingFutureARE example1Sys.A example1Sys.B example1Sys.C (1 / 2) example1FutureW2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hgt1, _⟩ := sqrt_three_bounds
  refine ⟨⟨by ext i j; fin_cases i; fin_cases j; rfl,
      posSemidef_fin_one_of_nonneg (by linarith), ?_⟩, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp only [futureAREResidual_def, example1Sys, oneDimPolySystem, example1FutureW2,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply, Matrix.zero_apply, smul_eq_mul]
    linear_combination -2 * hsq
  · rw [isHurwitzStable_fin_one_iff]
    simp only [example1Sys, oneDimPolySystem, example1FutureW2, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, smul_eq_mul]
    linarith

/-- **Theorem 3 Proof-Step Sign Counterexample (`main.tex:974–976`,
`README.md#formalization-notes`)**: on `example1Sys`
at `γ = √2 > 1` (`η = 1 / 2`), `example1PastV2` is the unique stabilizing past ARE solution and
`-(A + B Bᵀ V₂) = [-2 √3]` is Hurwitz stable, whereas `A + B Bᵀ V₂ = [2 √3]` is **not** Hurwitz
stable; nevertheless `pastLinearSysLHS` is invertible (`IsUnit`) for every `k ≥ 1`. -/
theorem example1_thm3_past_closedLoop_not_hurwitz :
    let γ : ℝ := Real.sqrt 2
    1 < γ ∧
      etaOfGamma γ = 1 / 2 ∧
      IsStabilizingPastARE example1Sys.A example1Sys.B example1Sys.C (etaOfGamma γ)
        example1PastV2 ∧
      ¬ (example1Sys.A + example1Sys.B * example1Sys.Bᵀ * example1PastV2).IsHurwitzStable ∧
      (-(example1Sys.A + example1Sys.B * example1Sys.Bᵀ * example1PastV2)).IsHurwitzStable ∧
      ∀ k : ℕ, 1 ≤ k →
        IsUnit (pastLinearSysLHS example1Sys
          (reindexVec (sq 1).symm (vecFlat example1PastV2)) k) := by
  intro γ
  have hγ : 1 < γ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hη : etaOfGamma γ = 1 / 2 := by
    rw [etaOfGamma_def, inv_pow]; simp only [γ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hV₂ := isStabilizingPastARE_example1PastV2
  obtain ⟨hgt1, _⟩ := sqrt_three_bounds
  have hnot :
      ¬ (example1Sys.A + example1Sys.B * example1Sys.Bᵀ * example1PastV2).IsHurwitzStable := by
    rw [isHurwitzStable_fin_one_iff]
    simp only [example1Sys, oneDimPolySystem, example1PastV2, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply, not_lt]
    linarith
  obtain ⟨_, _, hquad⟩ := pastEnergyCoeffs_two_of_isSymm example1Sys (1 / 2) hV₂.1.1
  refine ⟨hγ, hη, hη.symm ▸ hV₂, hnot, hV₂.2, fun k hk ↦ ?_⟩
  refine pastLinearSysLHS_isUnit example1Sys ?_ hk
  rw [hquad]; exact hV₂.2

open scoped Matrix.Norms.L2Operator in
private lemma example1_freq_eval_entry {K : Matrix (Fin 1) (Fin 1) ℝ}
    (hK : K 0 0 < 1) (ω : ℝ) (z : ℂ)
    (hz : z = Complex.I * (ω : ℂ) - ((2 * K 0 0 - 2 : ℝ) : ℂ)) (v : EuclideanSpace ℂ (Fin 1)) :
    let T := closedLoopFreqResponse example1Sys.A example1Sys.B example1Sys.C K ω
    (Matrix.toEuclideanLin T v) (Sum.inl 0) = (4 : ℂ) * z⁻¹ * v 0 ∧
      (Matrix.toEuclideanLin T v) (Sum.inr 0) = (2 * (K 0 0 : ℂ)) * z⁻¹ * v 0 ∧
      2 * (1 - K 0 0) ≤ ‖z‖ := by
  have hznorm : 2 * (1 - K 0 0) ≤ ‖z‖ := by
    have hz_re : z.re = 2 * (1 - K 0 0) := by rw [hz]; simp; ring
    calc 2 * (1 - K 0 0) = |z.re| := by rw [hz_re, abs_of_pos (by linarith)]
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hznorm; linarith
  have hSinv : (((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      (example1Sys.A + example1Sys.B * K).map Complex.ofReal)⁻¹ 0 0) = z⁻¹ := by
    have hS : ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        (example1Sys.A + example1Sys.B * K).map Complex.ofReal) = Matrix.of fun _ _ ↦ z := by
      ext i j; fin_cases i; fin_cases j
      simp [example1Sys, oneDimPolySystem, Matrix.mul_apply, hz]; ring
    have hmul : (Matrix.of fun _ _ : Fin 1 ↦ z) * (Matrix.of fun _ _ : Fin 1 ↦ z⁻¹) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ hz_ne]
    rw [hS, Matrix.inv_eq_right_inv hmul]; rfl
  refine ⟨?_, ?_, hznorm⟩
  · rw [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin]; change (_ *ᵥ v.ofLp) (Sum.inl 0) = _
    simp only [closedLoopFreqResponse_def, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.mul_apply, Matrix.fromRows_apply_inl,
      Matrix.map_apply]
    rw [hSinv]
    change (((example1Sys.C 0 0 : ℂ) * z⁻¹) * (example1Sys.B 0 0 : ℂ)) * v 0 = _
    simp only [example1Sys, oneDimPolySystem, Matrix.of_apply]; push_cast; ring
  · rw [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin]; change (_ *ᵥ v.ofLp) (Sum.inr 0) = _
    simp only [closedLoopFreqResponse_def, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.mul_apply, Matrix.fromRows_apply_inr,
      Matrix.map_apply]
    rw [hSinv]
    change (((K 0 0 : ℂ) * z⁻¹) * (example1Sys.B 0 0 : ℂ)) * v 0 = _
    simp only [example1Sys, oneDimPolySystem, Matrix.of_apply]; push_cast; ring

open scoped Matrix.Norms.L2Operator in
/-- **Exact critical $\mathcal{H}_\infty$ gain for Example 1**: for `example1Sys` (`A = [-2]`,
`B = [2]`, `C = [2]`), `gammaZero example1Sys.A example1Sys.B example1Sys.C = 2 / Real.sqrt 5`,
matching the future ARE solvability threshold `1 + 4 η > 0 ↔ γ > 2 / √5` (achieved by feedback
`K = [-4]` with `‖closedLoopFreqResponse ... K‖ = 2 / √5`). -/
theorem example1_gammaZero_eq :
    gammaZero example1Sys.A example1Sys.B example1Sys.C = 2 / Real.sqrt 5 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  let γ0 : ℝ := 2 / Real.sqrt 5
  have hγ0_sq : γ0 ^ 2 = 4 / 5 := by dsimp [γ0]; rw [div_pow, hsq5]; norm_num
  have hne : (hInftyAdmissibleGainSet example1Sys.A example1Sys.B example1Sys.C).Nonempty :=
    (hInftyAdmissibleGainSet_nonempty_iff _ _ _).mpr
      (isControllable_fin_one (by norm_num : (2 : ℝ) ≠ 0)).isContinuousStabilizable
  let Kstar : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -4
  have hKs_hurw : (example1Sys.A + example1Sys.B * Kstar).IsHurwitzStable := by
    rw [isHurwitzStable_fin_one_iff]
    simp [example1Sys, oneDimPolySystem, Kstar, Matrix.mul_apply]; norm_num
  have hKs_norm :
      RobustControl.hInftyNorm (closedLoopFreqResponse example1Sys.A example1Sys.B example1Sys.C
        Kstar) ≤ γ0 := by
    refine (RobustControl.hInftyNorm_le_iff
      (closedLoopFreqResponse_bddAbove _ _ _ hKs_hurw) (div_pos (by norm_num) hs5_pos).le).mpr
      fun ω ↦ ?_
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (div_pos (by norm_num) hs5_pos).le fun v ↦ ?_
    let z : ℂ := Complex.I * (ω : ℂ) - ((2 * Kstar 0 0 - 2 : ℝ) : ℂ)
    obtain ⟨hinl, hinr, hznorm⟩ :=
      example1_freq_eval_entry (by simp [Kstar]; norm_num) ω z rfl v
    have hK0 : Kstar 0 0 = -4 := rfl
    rw [hK0] at hinr hznorm
    have hv_sq : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
    have hzin_sq : ‖z‖⁻¹ ^ 2 ≤ (10 : ℝ)⁻¹ ^ 2 := by
      have hzin : ‖z‖⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      exact sq_le_sq' (by nlinarith [inv_nonneg.mpr (norm_nonneg z)]) hzin
    have hrhs : (γ0 * ‖v‖) ^ 2 = 4 / 5 * ‖v 0‖ ^ 2 := by rw [mul_pow, hv_sq, hγ0_sq]
    have hsq : ‖Matrix.toEuclideanLin
        (closedLoopFreqResponse example1Sys.A example1Sys.B example1Sys.C Kstar ω) v‖ ^ 2 ≤
        (γ0 * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hrhs]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hinl, hinr,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      norm_num
      calc (4 * ‖z‖⁻¹ * ‖v 0‖) ^ 2 + (8 * ‖z‖⁻¹ * ‖v 0‖) ^ 2
          = 80 * (‖z‖⁻¹ ^ 2 * ‖v 0‖ ^ 2) := by ring
        _ ≤ 80 * ((10 : ℝ)⁻¹ ^ 2 * ‖v 0‖ ^ 2) := by gcongr
        _ = 4 / 5 * ‖v 0‖ ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hle : gammaZero example1Sys.A example1Sys.B example1Sys.C ≤ γ0 := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hmem : γ0 + ε / 2 ∈ hInftyAdmissibleGainSet example1Sys.A example1Sys.B example1Sys.C :=
      ⟨by positivity, Kstar, hKs_hurw, hKs_norm.trans_lt (by linarith)⟩
    have hbdd : BddBelow (hInftyAdmissibleGainSet example1Sys.A example1Sys.B example1Sys.C) :=
      ⟨0, fun _ hx ↦ hx.1.le⟩
    exact (csInf_le hbdd hmem).trans_lt (by linarith)
  have hge : γ0 ≤ gammaZero example1Sys.A example1Sys.B example1Sys.C := by
    refine le_csInf hne ?_
    rintro γTilde ⟨_, K, hK_hurw, hnorm_lt⟩
    let k : ℝ := K 0 0
    have hK_lt : k < 1 := by
      have hh := (isHurwitzStable_fin_one_iff _).mp hK_hurw
      simp only [example1Sys, oneDimPolySystem, Matrix.add_apply, Matrix.mul_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply] at hh
      change -2 + 2 * k < 0 at hh; linarith
    let w0 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    have hw0_norm : ‖w0‖ = 1 := by
      have hsq : ‖w0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [w0]
      nlinarith [norm_nonneg w0]
    let T0 := closedLoopFreqResponse example1Sys.A example1Sys.B example1Sys.C K 0
    have hop : ‖Matrix.toEuclideanLin T0 w0‖ ≤ ‖T0‖ := by
      rw [Matrix.l2_opNorm_def]
      calc ‖Matrix.toEuclideanLin T0 w0‖
          ≤ ‖(Matrix.toEuclideanLin T0).toContinuousLinearMap‖ * ‖w0‖ :=
            ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin T0).toContinuousLinearMap w0
        _ = ‖(Matrix.toEuclideanLin T0).toContinuousLinearMap‖ := by rw [hw0_norm, mul_one]
    have h0_le_norm : ‖T0‖ ≤
        RobustControl.hInftyNorm
          (closedLoopFreqResponse example1Sys.A example1Sys.B example1Sys.C K) := by
      rw [RobustControl.hInftyNorm_def]
      exact le_csSup (closedLoopFreqResponse_bddAbove _ _ _ hK_hurw) ⟨0, rfl⟩
    let z0 : ℂ := Complex.I * ((0 : ℝ) : ℂ) - ((2 * k - 2 : ℝ) : ℂ)
    obtain ⟨hinl, hinr, _⟩ := example1_freq_eval_entry hK_lt 0 z0 rfl w0
    have hz0 : z0⁻¹ = (((2 * (1 - k))⁻¹ : ℝ) : ℂ) := by
      have h1 : z0 = ((2 * (1 - k) : ℝ) : ℂ) := by dsimp [z0]; push_cast; ring
      rw [h1, Complex.ofReal_inv]
    have hw0_0 : w0 0 = 1 := rfl
    have hden : (1 - k : ℝ) ≠ 0 := by linarith
    have hval_sq : ‖Matrix.toEuclideanLin T0 w0‖ ^ 2 = (4 + k ^ 2) / (1 - k) ^ 2 := by
      have hT0_inl : (Matrix.toEuclideanLin T0 w0) (Sum.inl 0) = ((2 / (1 - k) : ℝ) : ℂ) := by
        change (Matrix.toEuclideanLin (closedLoopFreqResponse example1Sys.A example1Sys.B
          example1Sys.C K 0) w0) (Sum.inl 0) = _
        rw [hinl, hz0, hw0_0]; push_cast; field_simp [hden]; ring
      have hT0_inr : (Matrix.toEuclideanLin T0 w0) (Sum.inr 0) = ((k / (1 - k) : ℝ) : ℂ) := by
        change (Matrix.toEuclideanLin (closedLoopFreqResponse example1Sys.A example1Sys.B
          example1Sys.C K 0) w0) (Sum.inr 0) = _
        rw [hinr, hz0, hw0_0]; push_cast [k]; field_simp [hden]
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hT0_inl,
        hT0_inr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      field_simp [hden]; ring
    have hsq_le : γ0 ^ 2 ≤ ‖Matrix.toEuclideanLin T0 w0‖ ^ 2 := by
      rw [hval_sq, hγ0_sq, div_le_div_iff₀ (by norm_num) (sq_pos_of_pos (by linarith))]
      nlinarith [sq_nonneg (k + 4)]
    have hnorm0 : γ0 ≤ ‖T0‖ := (le_of_sq_le_sq hsq_le (norm_nonneg _)).trans hop
    linarith [hnorm0, h0_le_norm, hnorm_lt]
  exact le_antisymm hle hge

private lemma hasDerivAt_zero_of_sq_mul_isLittleO_cube {P : ℝ → ℝ} (hP0 : P 0 = 0)
    (ho : (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2 * P (x 0)) =o[𝓝 0] fun x : Fin 1 → ℝ ↦ ‖x‖ ^ 3) :
    HasDerivAt P 0 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hev : {x : Fin 1 → ℝ | ‖(x 0) ^ 2 * P (x 0)‖ ≤ ε * ‖‖x‖ ^ 3‖} ∈
      𝓝 ((fun _ : Fin 1 ↦ (0 : ℝ))) := (Asymptotics.isLittleO_iff.mp ho) hε
  have hemb : Continuous (fun s : ℝ ↦ (fun _ : Fin 1 ↦ s)) := continuous_pi fun _ ↦ continuous_id
  filter_upwards [hemb.continuousAt.preimage_mem_nhds hev] with s hs
  change ‖s ^ 2 * P s‖ ≤ ε * ‖‖(fun _ : Fin 1 ↦ s)‖ ^ 3‖ at hs
  rw [norm_fin_one, Real.norm_eq_abs, abs_mul, abs_pow,
    Real.norm_of_nonneg (pow_nonneg (abs_nonneg s) 3)] at hs
  simp only [hP0, sub_zero, smul_zero, Real.norm_eq_abs]
  by_cases hs0 : s = 0
  · subst hs0; simp [hP0]
  · have hcube : ε * |s| ^ 3 = |s| ^ 2 * (ε * |s|) := by ring
    rw [hcube] at hs
    exact le_of_mul_le_mul_left hs (sq_pos_of_pos (abs_pos.mpr hs0))

private lemma oneDim_past_cubic_relation {a n_d b g₁ g₂ c η : ℝ}
    {v : ∀ i : ℕ, Fin (1 ^ i) → ℝ}
    (hare : a * v 2 0 + (1 / 2 : ℝ) * b ^ 2 * (v 2 0) ^ 2 - (η / 2) * c ^ 2 = 0)
    (ho : pastHJBOp (oneDimPolySystem a n_d b g₁ g₂ c).toControlAffineSystem η
      (polyEnergy 3 v) =o[𝓝 0] fun x : Fin 1 → ℝ ↦ ‖x‖ ^ 3) :
    (3 / 2 : ℝ) * (a + b ^ 2 * v 2 0) * v 3 0 + n_d * v 2 0 + b * g₁ * (v 2 0) ^ 2 = 0 := by
  let P : ℝ → ℝ := fun s ↦
    (v 2 0 + (3 / 2 : ℝ) * v 3 0 * s) * (a + n_d * s) +
      (1 / 2 : ℝ) * (b + g₁ * s + g₂ * s ^ 2) ^ 2 * (v 2 0 + (3 / 2 : ℝ) * v 3 0 * s) ^ 2 -
      (η / 2) * c ^ 2
  have hP0 : P 0 = 0 := by dsimp [P]; linear_combination hare
  have hexp : ∀ x : Fin 1 → ℝ,
      pastHJBOp (oneDimPolySystem a n_d b g₁ g₂ c).toControlAffineSystem η (polyEnergy 3 v) x =
        (x 0) ^ 2 * P (x 0) := by
    intro x
    have hgrad : coordGrad (polyEnergy 3 v) x =
        fun _ ↦ v 2 0 * x 0 + (3 / 2 : ℝ) * v 3 0 * (x 0) ^ 2 := by
      refine coordGrad_fin_one_eq
        (φ := fun u ↦ (1 / 2 : ℝ) * (v 2 0 * u ^ 2 + v 3 0 * u ^ 3)) (fun z ↦ by
          have hIcc : (Finset.Icc 2 3 : Finset ℕ) = {2, 3} := by decide
          rw [polyEnergy_fin_one_eq, hIcc, Finset.sum_pair (by decide)]; rfl) ?_
      exact (((hasDerivAt_pow 2 (x 0)).const_mul (v 2 0)).add
        ((hasDerivAt_pow 3 (x 0)).const_mul (v 3 0))).const_mul (1 / 2)
        |>.congr_deriv (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
    obtain ⟨hf, hg_in, hh⟩ := oneDimPolySystem_dynamics a n_d b g₁ g₂ c x (fun _ ↦ 1)
    have hin : (((oneDimPolySystem a n_d b g₁ g₂ c).polyInput x)ᵀ *ᵥ
        fun _ : Fin 1 ↦ v 2 0 * x 0 + (3 / 2 : ℝ) * v 3 0 * (x 0) ^ 2) 0 =
        (b + g₁ * x 0 + g₂ * (x 0) ^ 2) * (v 2 0 * x 0 + (3 / 2 : ℝ) * v 3 0 * (x 0) ^ 2) := by
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, mul_one] at hg_in ⊢
      rw [hg_in]
    rw [pastHJBOp_def, PolyControlAffineSystem.toControlAffineSystem_drift,
      PolyControlAffineSystem.toControlAffineSystem_inputMap,
      PolyControlAffineSystem.toControlAffineSystem_outputMap, hgrad]
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hf, hh, hin, P]; ring
  have hd0 := hasDerivAt_zero_of_sq_mul_isLittleO_cube hP0
    (ho.congr' (Eventually.of_forall hexp) EventuallyEq.rfl)
  have hu : HasDerivAt (fun s : ℝ ↦ v 2 0 + (3 / 2 : ℝ) * v 3 0 * s) ((3 / 2 : ℝ) * v 3 0) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((3 / 2 : ℝ) * v 3 0) |>.const_add (v 2 0)
  have hv_lin : HasDerivAt (fun s : ℝ ↦ a + n_d * s) n_d 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul n_d |>.const_add a
  have hg_d : HasDerivAt (fun s : ℝ ↦ b + g₁ * s + g₂ * s ^ 2) g₁ 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul g₁).const_add b).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul g₂)).congr_deriv (by ring)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
  exact ((hu.mul hv_lin).add (HasDerivAt.const_mul (1 / 2) ((hg_d.pow 2).mul (hu.pow 2)))
    |>.sub_const ((η / 2) * c ^ 2) |>.congr_deriv (by simp only [Pi.pow_apply]; ring)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [P]; ring)).unique hd0

private lemma oneDim_future_cubic_relation {a n_d b g₁ g₂ c η : ℝ}
    {w : ∀ i : ℕ, Fin (1 ^ i) → ℝ}
    (hare : a * w 2 0 - (η / 2) * b ^ 2 * (w 2 0) ^ 2 + (1 / 2 : ℝ) * c ^ 2 = 0)
    (ho : futureHJBOp (oneDimPolySystem a n_d b g₁ g₂ c).toControlAffineSystem η
      (polyEnergy 3 w) =o[𝓝 0] fun x : Fin 1 → ℝ ↦ ‖x‖ ^ 3) :
    (3 / 2 : ℝ) * (a - η * b ^ 2 * w 2 0) * w 3 0 + n_d * w 2 0 -
      η * b * g₁ * (w 2 0) ^ 2 = 0 := by
  let P : ℝ → ℝ := fun s ↦
    (w 2 0 + (3 / 2 : ℝ) * w 3 0 * s) * (a + n_d * s) -
      (η / 2) * (b + g₁ * s + g₂ * s ^ 2) ^ 2 * (w 2 0 + (3 / 2 : ℝ) * w 3 0 * s) ^ 2 +
      (1 / 2 : ℝ) * c ^ 2
  have hP0 : P 0 = 0 := by dsimp [P]; linear_combination hare
  have hexp : ∀ x : Fin 1 → ℝ,
      futureHJBOp (oneDimPolySystem a n_d b g₁ g₂ c).toControlAffineSystem η (polyEnergy 3 w) x =
        (x 0) ^ 2 * P (x 0) := by
    intro x
    have hgrad : coordGrad (polyEnergy 3 w) x =
        fun _ ↦ w 2 0 * x 0 + (3 / 2 : ℝ) * w 3 0 * (x 0) ^ 2 := by
      refine coordGrad_fin_one_eq
        (φ := fun u ↦ (1 / 2 : ℝ) * (w 2 0 * u ^ 2 + w 3 0 * u ^ 3)) (fun z ↦ by
          have hIcc : (Finset.Icc 2 3 : Finset ℕ) = {2, 3} := by decide
          rw [polyEnergy_fin_one_eq, hIcc, Finset.sum_pair (by decide)]; rfl) ?_
      exact (((hasDerivAt_pow 2 (x 0)).const_mul (w 2 0)).add
        ((hasDerivAt_pow 3 (x 0)).const_mul (w 3 0))).const_mul (1 / 2)
        |>.congr_deriv (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
    obtain ⟨hf, hg_in, hh⟩ := oneDimPolySystem_dynamics a n_d b g₁ g₂ c x (fun _ ↦ 1)
    have hin : (((oneDimPolySystem a n_d b g₁ g₂ c).polyInput x)ᵀ *ᵥ
        fun _ : Fin 1 ↦ w 2 0 * x 0 + (3 / 2 : ℝ) * w 3 0 * (x 0) ^ 2) 0 =
        (b + g₁ * x 0 + g₂ * (x 0) ^ 2) * (w 2 0 * x 0 + (3 / 2 : ℝ) * w 3 0 * (x 0) ^ 2) := by
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, mul_one] at hg_in ⊢
      rw [hg_in]
    rw [futureHJBOp_def, PolyControlAffineSystem.toControlAffineSystem_drift,
      PolyControlAffineSystem.toControlAffineSystem_inputMap,
      PolyControlAffineSystem.toControlAffineSystem_outputMap, hgrad]
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hf, hh, hin, P]; ring
  have hd0 := hasDerivAt_zero_of_sq_mul_isLittleO_cube hP0
    (ho.congr' (Eventually.of_forall hexp) EventuallyEq.rfl)
  have hu : HasDerivAt (fun s : ℝ ↦ w 2 0 + (3 / 2 : ℝ) * w 3 0 * s) ((3 / 2 : ℝ) * w 3 0) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((3 / 2 : ℝ) * w 3 0) |>.const_add (w 2 0)
  have hv_lin : HasDerivAt (fun s : ℝ ↦ a + n_d * s) n_d 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul n_d |>.const_add a
  have hg_d : HasDerivAt (fun s : ℝ ↦ b + g₁ * s + g₂ * s ^ 2) g₁ 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul g₁).const_add b).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul g₂)).congr_deriv (by ring)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
  exact (((hu.mul hv_lin).sub (HasDerivAt.const_mul (η / 2) ((hg_d.pow 2).mul (hu.pow 2))))
    |>.add_const ((1 / 2 : ℝ) * c ^ 2) |>.congr_deriv (by simp only [Pi.pow_apply]; ring)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [P]; ring)).unique hd0

/-- **Example 1 Non-Quadraticity and Discrepancy vs. Kramer et al. [2024] (`main.tex:1194–1196`,
`1268–1274`)**: on `example1Sys` at `η = 1 / 2`:
1. the linearization is Hurwitz stable, controllable, and observable;
2. both past and future energy approximations have strictly nonzero cubic coefficients (`v₃ ≠ 0`,
   `w₃ ≠ 0`), proving that quadratic Gramian approximations fail to capture the true energy;
3. the cubic future energy coefficient of `example1Sys` differs strictly from that of
   `example1KramerSys` (`g₁ = g₂ = 0`), proving that neglecting `g₁` alters the energy already at
   degree `3`;
4. for every `d ≥ 2`, `oneDimPastRemainder` and `oneDimFutureRemainder` are `=o[𝓝 0] (‖x‖ ^ d)`. -/
theorem example1_nonquadratic_and_kramer_discrepancy :
    let v₂ := reindexVec (sq 1).symm (vecFlat example1PastV2)
    let w₂ := reindexVec (sq 1).symm (vecFlat example1FutureW2)
    let v := pastEnergyCoeffs example1Sys (1 / 2) v₂
    let w := futureEnergyCoeffs example1Sys (1 / 2) w₂
    let wKramer := futureEnergyCoeffs example1KramerSys (1 / 2) w₂
    example1Sys.A.IsHurwitzStable ∧
      example1Sys.A.IsControllable example1Sys.B ∧
      example1Sys.A.IsObservable example1Sys.C ∧
      v 3 ≠ 0 ∧
      w 3 ≠ 0 ∧
      w 3 ≠ wKramer 3 ∧
      ∀ d : ℕ, 2 ≤ d →
        (oneDimPastRemainder (-2) 1 2 (-1 / 5) (1 / 5) 2 (1 / 2) d v =o[𝓝 0]
          fun x : Fin 1 → ℝ ↦ ‖x‖ ^ d) ∧
        (oneDimFutureRemainder (-2) 1 2 (-1 / 5) (1 / 5) 2 (1 / 2) d w =o[𝓝 0]
          fun x : Fin 1 → ℝ ↦ ‖x‖ ^ d) := by
  intro v₂ w₂ v w wKramer
  have hA : example1Sys.A.IsHurwitzStable := by
    rw [isHurwitzStable_fin_one_iff]; norm_num [example1Sys, oneDimPolySystem]
  have hctrl : example1Sys.A.IsControllable example1Sys.B :=
    isControllable_fin_one (by norm_num : (2 : ℝ) ≠ 0)
  have hobs : example1Sys.A.IsObservable example1Sys.C :=
    isObservable_fin_one (by norm_num : (2 : ℝ) ≠ 0)
  have hV₂ := isStabilizingPastARE_example1PastV2
  have hW₂ := isStabilizingFutureARE_example1FutureW2
  have hW₂_kramer : IsStabilizingFutureARE example1KramerSys.A example1KramerSys.B
      example1KramerSys.C (1 / 2) example1FutureW2 := hW₂
  obtain ⟨_, hv_O⟩ := pastEnergyCoeffs_isLittleO example1Sys (1 / 2) hV₂ 3 (by decide)
  obtain ⟨_, hw_O⟩ := futureEnergyCoeffs_isLittleO example1Sys (1 / 2) hW₂ 3 (by decide)
  obtain ⟨_, hwK_O⟩ :=
    futureEnergyCoeffs_isLittleO example1KramerSys (1 / 2) hW₂_kramer 3 (by decide)
  obtain ⟨_, hv2_eq, _⟩ := pastEnergyCoeffs_two_of_isSymm example1Sys (1 / 2) hV₂.1.1
  obtain ⟨_, hw2_eq, _⟩ := futureEnergyCoeffs_two_of_isSymm example1Sys (1 / 2) hW₂.1.1
  obtain ⟨_, hwK2_eq, _⟩ :=
    futureEnergyCoeffs_two_of_isSymm example1KramerSys (1 / 2) hW₂_kramer.1.1
  have hv2_0 : v 2 0 = (1 + Real.sqrt 3) / 2 := by
    change pastEnergyCoeffs example1Sys (1 / 2) v₂ 2 0 = _
    rw [hv2_eq, reindexVec_vecFlat_fin_one]; rfl
  have hw2_0 : w 2 0 = Real.sqrt 3 - 1 := by
    change futureEnergyCoeffs example1Sys (1 / 2) w₂ 2 0 = _
    rw [hw2_eq, reindexVec_vecFlat_fin_one]; rfl
  have hwK2_0 : wKramer 2 0 = Real.sqrt 3 - 1 := by
    change futureEnergyCoeffs example1KramerSys (1 / 2) w₂ 2 0 = _
    rw [hwK2_eq, reindexVec_vecFlat_fin_one]; rfl
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hgt1, _⟩ := sqrt_three_bounds
  have hare_v : (-2 : ℝ) * v 2 0 + (1 / 2 : ℝ) * 2 ^ 2 * (v 2 0) ^ 2 -
      ((1 / 2 : ℝ) / 2) * 2 ^ 2 = 0 := by rw [hv2_0]; linear_combination (1 / 2 : ℝ) * hsq3
  have hare_w : (-2 : ℝ) * w 2 0 - ((1 / 2 : ℝ) / 2) * 2 ^ 2 * (w 2 0) ^ 2 +
      (1 / 2 : ℝ) * 2 ^ 2 = 0 := by rw [hw2_0]; linear_combination -hsq3
  have hare_wK : (-2 : ℝ) * wKramer 2 0 - ((1 / 2 : ℝ) / 2) * 2 ^ 2 * (wKramer 2 0) ^ 2 +
      (1 / 2 : ℝ) * 2 ^ 2 = 0 := by rw [hwK2_0]; linear_combination -hsq3
  have hv3_rel := oneDim_past_cubic_relation hare_v hv_O
  have hw3_rel := oneDim_future_cubic_relation hare_w hw_O
  have hwK3_rel := oneDim_future_cubic_relation hare_wK hwK_O
  have hv3_ne : v 3 ≠ 0 := fun h0 ↦ by
    have hv3_0 : v 3 0 = 0 := congr_fun h0 0
    rw [hv3_0, hv2_0] at hv3_rel
    have hc : (1 + 3 * Real.sqrt 3) / 10 = 0 := by linear_combination hv3_rel + (1 / 10 : ℝ) * hsq3
    linarith
  have hw3_ne : w 3 ≠ 0 := fun h0 ↦ by
    have hw3_0 : w 3 0 = 0 := congr_fun h0 0
    rw [hw3_0, hw2_0] at hw3_rel
    have hc : (3 * Real.sqrt 3 - 1) / 5 = 0 := by linear_combination hw3_rel - (1 / 5 : ℝ) * hsq3
    linarith
  have hw_ne_K : w 3 ≠ wKramer 3 := fun h0 ↦ by
    have heq0 := congr_fun h0 0; rw [hw2_0] at hw3_rel; rw [hwK2_0, ← heq0] at hwK3_rel
    have hd : (1 / 5 : ℝ) * (Real.sqrt 3 - 1) ^ 2 = 0 := by linear_combination hw3_rel - hwK3_rel
    have hpos : 0 < (1 / 5 : ℝ) * (Real.sqrt 3 - 1) ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
    linarith
  exact ⟨hA, hctrl, hobs, hv3_ne, hw3_ne, hw_ne_K, fun d hd ↦
    ⟨oneDimPastRemainder_isLittleO (by norm_num) (by norm_num) (by norm_num) hV₂ d hd,
      oneDimFutureRemainder_isLittleO (by norm_num) (by norm_num) hW₂ d hd⟩⟩

/-! ### 4. Section IV.B: 2D Kawano–Scherpen Quadratic-Bilinear System (`main.tex:1275–1343`) -/

/-- 2D quadratic-bilinear control-affine system from Section IV.B (`main.tex:1276–1281`, citing
Kawano & Scherpen 2017):
`ẋ₁ = -x₁ + x₂ - x₂² + u + 2 x₂ u`, `ẋ₂ = -x₂ + u`, `y = x₁`. -/
def kawanoScherpenSys : PolyControlAffineSystem 2 1 1 where
  deg := 2
  A := Matrix.of fun | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -1
  B := Matrix.of fun _ _ ↦ 1
  C := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  F p := if p = 2 then Matrix.of fun i k ↦ if i = 0 ∧ k.val = 3 then -1 else 0 else 0
  G p := if p = 1 then Matrix.of fun i k ↦ if i = 0 ∧ k.val = 1 then 2 else 0 else 0
  H _ := 0

/-- Explicit coordinate equations for `kawanoScherpenSys`, matching `main.tex:1278–1280`. -/
theorem kawanoScherpenSys_dynamics (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    kawanoScherpenSys.polyDrift x 0 = -x 0 + x 1 - (x 1) ^ 2 ∧
      kawanoScherpenSys.polyDrift x 1 = -x 1 ∧
      (kawanoScherpenSys.polyInput x *ᵥ u) 0 = u 0 + 2 * x 1 * u 0 ∧
      (kawanoScherpenSys.polyInput x *ᵥ u) 1 = u 0 ∧
      kawanoScherpenSys.polyOutput x 0 = x 0 := by
  have hIcc2 : (Finset.Icc 2 2 : Finset ℕ) = {2} := by decide
  have hIcc12 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hx1_eq : kronPow x 1 ⟨1, by decide⟩ = x 1 := by
    have h := congr_fun (kronPow_one x) 1; rwa [reindexVec_apply] at h
  have hx2_3 : kronPow x 2 ⟨3, by decide⟩ = (x 1) ^ 2 := by
    rw [kronPow_succ x 1, reindexVec_apply]
    have hcast : Fin.cast (by decide : 2 ^ 2 = 2 ^ 1 * 2) ⟨3, by decide⟩ =
        finProdFinEquiv (⟨1, by decide⟩, 1) := by decide
    rw [hcast, kronVec_apply_finProdFinEquiv, hx1_eq, sq]
  have hk1_1 : kronVec (kronPow x 1) u 1 = x 1 * u 0 := by
    have h1 : (1 : Fin (2 ^ 1 * 1)) = finProdFinEquiv (⟨1, by decide⟩, 0) := by decide
    conv_lhs => rw [h1, kronVec_apply_finProdFinEquiv, hx1_eq]
  have huniv4 : (Finset.univ : Finset (Fin (2 ^ 2))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  have hd0 : kawanoScherpenSys.polyDrift x 0 = -x 0 + x 1 - (x 1) ^ 2 := by
    rw [PolyControlAffineSystem.polyDrift_def]
    change (kawanoScherpenSys.A *ᵥ x + ∑ p ∈ Finset.Icc 2 2, kawanoScherpenSys.F p *ᵥ kronPow x p)
      0 = _
    rw [hIcc2, Finset.sum_singleton]
    simp only [kawanoScherpenSys, ↓reduceIte, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, huniv4]
    norm_num [hx2_3]; ring
  have hd1 : kawanoScherpenSys.polyDrift x 1 = -x 1 := by
    rw [PolyControlAffineSystem.polyDrift_def]
    change (kawanoScherpenSys.A *ᵥ x + ∑ p ∈ Finset.Icc 2 2, kawanoScherpenSys.F p *ᵥ kronPow x p)
      1 = _
    rw [hIcc2, Finset.sum_singleton]
    simp only [kawanoScherpenSys, ↓reduceIte, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, huniv4]; norm_num
  have hin_all : ∀ i : Fin 2,
      (kawanoScherpenSys.polyInput x *ᵥ u) i = (if i = 0 then 2 * x 1 * u 0 else 0) + u 0 := by
    intro i; rw [PolyControlAffineSystem.polyInput_def]
    change ((∑ p ∈ Finset.Icc 1 2, kawanoScherpenSys.G p * reindexMat rfl (Nat.one_mul 1)
          (kronMat (colMat (kronPow x p)) (1 : Matrix (Fin 1) (Fin 1) ℝ))) +
        kawanoScherpenSys.B).mulVec u i = _
    rw [hIcc12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Matrix.add_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, polyInput_term_mulVec, polyInput_term_mulVec]
    have huniv2 : (Finset.univ : Finset (Fin (2 ^ 1 * 1))) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
    fin_cases i <;> simp [kawanoScherpenSys, Matrix.mulVec, dotProduct, huniv2, hk1_1]; ring
  have hout : kawanoScherpenSys.polyOutput x 0 = x 0 := by
    rw [PolyControlAffineSystem.polyOutput_def]
    change (kawanoScherpenSys.C *ᵥ x + ∑ p ∈ Finset.Icc 2 2, kawanoScherpenSys.H p *ᵥ kronPow x p)
      0 = _
    rw [hIcc2, Finset.sum_singleton]; simp [kawanoScherpenSys, Matrix.mulVec, dotProduct]
  exact ⟨hd0, hd1, by have h := hin_all 0; simp only [↓reduceIte] at h; linarith,
    by simpa using hin_all 1, hout⟩

/-- **Open-Loop (`η = 0`) and $\mathcal{H}_\infty$ Balancing + HJB Residual Decay on the 2D
Kawano–Scherpen System (`main.tex:1283–1339`)**:
1. `(A, B, C)` is Hurwitz stable, controllable, and observable;
2. at `η = 0` (open-loop balancing, `main.tex:1284`), there exist unique stabilizing symmetric
   positive-definite ARE matrices `V₂` and `W₂`, and for every truncation degree `d ≥ 2` (in
   particular `d = 4`, Figure 4), the Algorithm 1 approximations satisfy
   `pastHJBResidual =o[𝓝 0] (‖x‖ ^ d)` and `futureHJBResidual =o[𝓝 0] (‖x‖ ^ d)`;
3. for every `γ > 1`, `exists_past_and_future_polyEnergy_of_one_lt` yields unique symmetric
   degree-`d` past and future $\mathcal{H}_\infty$ energy approximations. -/
theorem kawanoScherpenSys_openLoop_balancing :
    kawanoScherpenSys.A.IsHurwitzStable ∧
      kawanoScherpenSys.A.IsControllable kawanoScherpenSys.B ∧
      kawanoScherpenSys.A.IsObservable kawanoScherpenSys.C ∧
      (∃ V₂ W₂ : Matrix (Fin 2) (Fin 2) ℝ,
        IsStabilizingPastARE kawanoScherpenSys.A kawanoScherpenSys.B kawanoScherpenSys.C 0 V₂ ∧
        IsStabilizingFutureARE kawanoScherpenSys.A kawanoScherpenSys.B kawanoScherpenSys.C 0 W₂ ∧
        V₂.PosDef ∧ W₂.PosDef ∧
        ∀ d : ℕ, 2 ≤ d →
          let v := pastEnergyCoeffs kawanoScherpenSys 0 (reindexVec (sq 2).symm (vecFlat V₂))
          let w := futureEnergyCoeffs kawanoScherpenSys 0 (reindexVec (sq 2).symm (vecFlat W₂))
          (pastHJBResidual kawanoScherpenSys.toControlAffineSystem 0 (polyEnergy d v) =o[𝓝 0]
            fun x : Fin 2 → ℝ ↦ ‖x‖ ^ d) ∧
          (futureHJBResidual kawanoScherpenSys.toControlAffineSystem 0 (polyEnergy d w) =o[𝓝 0]
            fun x : Fin 2 → ℝ ↦ ‖x‖ ^ d)) := by
  have hA : kawanoScherpenSys.A.IsHurwitzStable :=
    (rfl : kawanoScherpenSys.A = Matrix.hurwitzControllableAFinTwo) ▸
      Matrix.isHurwitzStable_hurwitzControllableAFinTwo
  have hctrl : kawanoScherpenSys.A.IsControllable kawanoScherpenSys.B := by
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congr_fun (hx 0) 0; have h1 := congr_fun (hx 1) 0
    simp only [pow_zero, pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply, kawanoScherpenSys, Matrix.of_apply, Pi.zero_apply,
      Matrix.mul_apply, Matrix.one_apply] at h0 h1
    norm_num at h0 h1; have hx1 : x 1 = 0 := by linarith
    have hx0 : x 0 = 0 := by linarith
    ext i; fin_cases i <;> assumption
  have hobs : kawanoScherpenSys.A.IsObservable kawanoScherpenSys.C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congr_fun (hx 0) 0; have h1 := congr_fun (hx 1) 0
    simp only [pow_zero, pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, kawanoScherpenSys,
      Matrix.of_apply, Pi.zero_apply, Matrix.mul_apply, Matrix.one_apply] at h0 h1
    norm_num at h0 h1; have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    ext i; fin_cases i <;> assumption
  obtain ⟨⟨V₂, hV₂, _⟩, hV₂_pd⟩ := existsUnique_isStabilizingPastARE_zero hA hctrl
  obtain ⟨⟨W₂, hW₂, _⟩, hW₂_pd⟩ :=
    existsUnique_isStabilizingFutureARE_zero kawanoScherpenSys.B hA hobs
  refine ⟨hA, hctrl, hobs, V₂, W₂, hV₂, hW₂, hV₂_pd V₂ hV₂, hW₂_pd W₂ hW₂, fun d hd ↦ ?_⟩
  obtain ⟨_, hv_O⟩ := pastEnergyCoeffs_isLittleO kawanoScherpenSys 0 hV₂ d hd
  obtain ⟨_, hw_O⟩ := futureEnergyCoeffs_isLittleO kawanoScherpenSys 0 hW₂ d hd
  exact ⟨(hv_O.norm_left).congr' (Eventually.of_forall fun x ↦ by
      dsimp only; rw [pastHJBResidual_def, Real.norm_eq_abs]) EventuallyEq.rfl,
    (hw_O.norm_left).congr' (Eventually.of_forall fun x ↦ by
      dsimp only; rw [futureHJBResidual_def, Real.norm_eq_abs]) EventuallyEq.rfl⟩

/-- **Remark 2 Non-Uniqueness of Unsymmetrized Solutions (`main.tex:958–962`)**: on `Fin 2` with
`M = kawanoScherpenSys.A`, there exist distinct vectors `vTilde ≠ 0 : Fin (2 ^ 2) → ℝ` whose
`kWayLyapunov 2 M` contractions against `x^{[2]}` agree for every `x : Fin 2 → ℝ`, while
`symmetrizeCoeff vTilde = 0`. -/
theorem kawanoScherpenSys_remark2_nonunique_unsymmetrized :
    ∃ vTilde : Fin (2 ^ 2) → ℝ,
      vTilde ≠ 0 ∧
        (∀ x : Fin 2 → ℝ,
          ((kWayLyapunov 2 kawanoScherpenSys.A)ᵀ *ᵥ vTilde) ⬝ᵥ kronPow x 2 =
            ((kWayLyapunov 2 kawanoScherpenSys.A)ᵀ *ᵥ 0) ⬝ᵥ kronPow x 2) ∧
        symmetrizeCoeff vTilde = 0 := by
  have hA : kawanoScherpenSys.A.IsHurwitzStable :=
    Matrix.isHurwitzStable_hurwitzControllableAFinTwo
  have hunit := (kWayLyapunov_isUnit_of_isHurwitzStable (by decide : 1 ≤ 2) hA).2
  let u : Fin (2 ^ 2) → ℝ := fun i ↦ if i.val = 1 then 1 else if i.val = 2 then -1 else 0
  have hu_ne : u ≠ 0 := fun h0 ↦ by have h := congr_fun h0 ⟨1, by decide⟩; norm_num [u] at h
  let vTilde : Fin (2 ^ 2) → ℝ := solveLinearSys (kWayLyapunov 2 kawanoScherpenSys.A)ᵀ u
  have hsol : (kWayLyapunov 2 kawanoScherpenSys.A)ᵀ *ᵥ vTilde = u := mulVec_solveLinearSys hunit u
  have hv_ne : vTilde ≠ 0 := fun h0 ↦ hu_ne (by rw [← hsol, h0, Matrix.mulVec_zero])
  have huniv4 : (Finset.univ : Finset (Fin (2 ^ 2))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  have hdot : ∀ x : Fin 2 → ℝ,
      ((kWayLyapunov 2 kawanoScherpenSys.A)ᵀ *ᵥ vTilde) ⬝ᵥ kronPow x 2 = 0 := fun x ↦ by
    rw [hsol]
    have hx0 : kronPow x 1 ⟨0, by decide⟩ = x 0 := by
      have h := congr_fun (kronPow_one x) 0; rwa [reindexVec_apply] at h
    have hx1 : kronPow x 1 ⟨1, by decide⟩ = x 1 := by
      have h := congr_fun (kronPow_one x) 1; rwa [reindexVec_apply] at h
    have hp1 : kronPow x 2 1 = x 0 * x 1 := by
      rw [kronPow_succ x 1, reindexVec_apply]
      have hc : Fin.cast (by decide : 2 ^ 2 = 2 ^ 1 * 2) 1 =
          finProdFinEquiv (⟨0, by decide⟩, 1) := by decide
      rw [hc, kronVec_apply_finProdFinEquiv, hx0]
    have hp2 : kronPow x 2 ⟨2, by decide⟩ = x 1 * x 0 := by
      rw [kronPow_succ x 1, reindexVec_apply]
      have hc : Fin.cast (by decide : 2 ^ 2 = 2 ^ 1 * 2) ⟨2, by decide⟩ =
          finProdFinEquiv (⟨1, by decide⟩, 0) := by decide
      rw [hc, kronVec_apply_finProdFinEquiv, hx1]
    rw [dotProduct, huniv4]; norm_num [u, hp1, hp2]; ring
  have hsym0 : IsSymmetricCoeff (0 : Fin (2 ^ 2) → ℝ) := by
    rw [isSymmetricCoeff_iff_perm]; intro _ _; rfl
  have hsym : symmetrizeCoeff vTilde = 0 := by
    refine eq_of_isSymmetricCoeff_of_kWayLyapunov_contraction (by decide : 1 ≤ 2) (Or.inl hA)
      (isSymmetricCoeff_symmetrizeCoeff vTilde) hsym0 fun x ↦ ?_
    rw [symmetrizeCoeff_solves_dotProduct_kronPow _ hsol, ← hsol, hdot x, Matrix.mulVec_zero,
      zero_dotProduct]
  exact ⟨vTilde, hv_ne, fun x ↦ by rw [hdot x, Matrix.mulVec_zero, zero_dotProduct], hsym⟩

end Papers.arxiv_2408_08970
