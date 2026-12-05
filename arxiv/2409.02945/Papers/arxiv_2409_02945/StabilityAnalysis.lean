module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abednego Orobosa Isere, "A Mathematical
   Model of The Effects of Strike On Nigerian Universities", arXiv:2409.02945 (v1),
   https://arxiv.org/abs/2409.02945v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Papers.arxiv_2409_02945.Defs

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.RouthHurwitz

/-!
# Three-Compartment University Strike Model: Local Stability Analysis

Local asymptotic stability analysis of equilibria in the three-compartment Nigerian university
population ODE model across the three industrial-strike regimes of `arXiv:2409.02945v1`:

1. **Lower-triangular `3 × 3` spectral and Poincaré–Lyapunov helpers**: exact characteristic
   polynomial factorization, complex eigenvalue characterization, Hurwitz stability criterion for
   real `3 × 3` lower-triangular matrices, and the local asymptotic stability bridge from
   `r.jacobianMatrix.IsHurwitzStable` to `IsLocallyAsymptoticallyStable r.vectorField uStar`.
2. **All State and Private universities in session during strike**: upper-triangular vanishing and
   exact eigenvalues `-d - αfs - αfp`, `-d - αsp - λs`, `-d - λp` of `r.jacobianMatrix`, Hurwitz
   stability, analysis of the displayed matrix `displayedRegime1Matrix`, and local asymptotic
   stability of equilibria under both nonnegative and strictly positive graduation rates.
3. **Some State universities partially in session**: analysis of the displayed matrix `J₀`
   (`regime2MatrixJ0`), the repaired cubic characteristic polynomial
   `charpoly_regime2MatrixJ0_repaired`, exact eigenvalues `-d - λp`, `-d - αsp - λs`, `-d - αfs`,
   Hurwitz stability of both `J₀` and `r.jacobianMatrix`, and local asymptotic stability of
   equilibria.
4. **Only Private universities in session**: analysis of the displayed matrix `J(p)`
   (`regime3MatrixJp`), the repaired cubic characteristic polynomial
   `charpoly_regime3MatrixJp_repaired`, exact eigenvalues `-d`, `-d - λp`, `-d - αsp`, Hurwitz
   stability of both `J(p)` and `r.jacobianMatrix`, explicit closed-form equilibrium coordinates
   `equilibrium_onlyPrivateInSession_eq`, and local asymptotic stability of equilibria.

## Main declarations

* `Papers.arxiv_2409_02945.charpoly_fin_three_of_lowerTriangular`,
  `Papers.arxiv_2409_02945.aeval_charpoly_fin_three_of_lowerTriangular`,
  `Papers.arxiv_2409_02945.isHurwitzStable_fin_three_of_lowerTriangular`,
  `Papers.arxiv_2409_02945.isLocallyAsymptoticallyStable_of_jacobian_isHurwitzStable`.
* `Papers.arxiv_2409_02945.jacobianMatrix_allStateAndPrivateInSession_upper_zero`,
  `Papers.arxiv_2409_02945.eigenvalues_allStateAndPrivateInSession`,
  `Papers.arxiv_2409_02945.isHurwitzStable_jacobianMatrix_allStateAndPrivateInSession`,
  `Papers.arxiv_2409_02945.displayedRegime1Matrix`,
  `Papers.arxiv_2409_02945.displayedRegime1Matrix_def`,
  `Papers.arxiv_2409_02945.displayedRegime1Matrix_apply`,
  `Papers.arxiv_2409_02945.charpoly_displayedRegime1Matrix`,
  `Papers.arxiv_2409_02945.eigenvalues_displayedRegime1Matrix`,
  `Papers.arxiv_2409_02945.isHurwitzStable_displayedRegime1Matrix`,
  `Papers.arxiv_2409_02945.theorem_2_1_allStateAndPrivateInSession_stable`,
  `Papers.arxiv_2409_02945.theorem_2_1_allStateAndPrivateInSession_posGrad_stable`.
* `Papers.arxiv_2409_02945.regime2MatrixJ0`,
  `Papers.arxiv_2409_02945.regime2MatrixJ0_def`,
  `Papers.arxiv_2409_02945.regime2MatrixJ0_apply`,
  `Papers.arxiv_2409_02945.charpoly_regime2MatrixJ0_repaired`,
  `Papers.arxiv_2409_02945.eigenvalues_regime2MatrixJ0`,
  `Papers.arxiv_2409_02945.isHurwitzStable_regime2MatrixJ0`,
  `Papers.arxiv_2409_02945.isHurwitzStable_jacobianMatrix_someStatePartiallyInSession`,
  `Papers.arxiv_2409_02945.theorem_2_2_someStatePartiallyInSession_stable`,
  `Papers.arxiv_2409_02945.theorem_2_2_someStatePartiallyInSession_posGrad_stable`.
* `Papers.arxiv_2409_02945.regime3MatrixJp`,
  `Papers.arxiv_2409_02945.regime3MatrixJp_def`,
  `Papers.arxiv_2409_02945.regime3MatrixJp_apply`,
  `Papers.arxiv_2409_02945.charpoly_regime3MatrixJp_repaired`,
  `Papers.arxiv_2409_02945.eigenvalues_regime3MatrixJp`,
  `Papers.arxiv_2409_02945.isHurwitzStable_regime3MatrixJp`,
  `Papers.arxiv_2409_02945.isHurwitzStable_jacobianMatrix_onlyPrivateInSession`,
  `Papers.arxiv_2409_02945.equilibrium_onlyPrivateInSession_eq`,
  `Papers.arxiv_2409_02945.theorem_2_3_onlyPrivateInSession_stable`.

## Source correspondence

* Section 2.2, Theorem 2.1: `jacobianMatrix_allStateAndPrivateInSession_upper_zero`,
  `eigenvalues_allStateAndPrivateInSession`,
  `isHurwitzStable_jacobianMatrix_allStateAndPrivateInSession`, `displayedRegime1Matrix`,
  `charpoly_displayedRegime1Matrix`, `eigenvalues_displayedRegime1Matrix`,
  `isHurwitzStable_displayedRegime1Matrix`, `theorem_2_1_allStateAndPrivateInSession_stable`,
  `theorem_2_1_allStateAndPrivateInSession_posGrad_stable`.
* Section 2.2, Theorem 2.2 and Equation (7): `regime2MatrixJ0`,
  `charpoly_regime2MatrixJ0_repaired`, `eigenvalues_regime2MatrixJ0`,
  `isHurwitzStable_regime2MatrixJ0`,
  `isHurwitzStable_jacobianMatrix_someStatePartiallyInSession`,
  `theorem_2_2_someStatePartiallyInSession_stable`,
  `theorem_2_2_someStatePartiallyInSession_posGrad_stable`.
* Section 2.2, Theorem 2.3, Equations (4)--(6), and Equation (8): `regime3MatrixJp`,
  `charpoly_regime3MatrixJp_repaired`, `eigenvalues_regime3MatrixJp`,
  `isHurwitzStable_regime3MatrixJp`, `isHurwitzStable_jacobianMatrix_onlyPrivateInSession`,
  `equilibrium_onlyPrivateInSession_eq`, `theorem_2_3_onlyPrivateInSession_stable`.

## Formalization Notes

* In Section 2.2, Theorem 2.1 (`arXiv:2409.02945v1`, lines 246--253 of `main.tex`), the displayed
  matrix omits `-\alpha_{sp}` in entry `(1, 1)` and `\alpha_{sp}` in entry `(2, 1)` while retaining
  `-\alpha_{ps}` in entries `(1, 2)` and `(2, 2)`. Both `r.jacobianMatrix` and
  `displayedRegime1Matrix r` are analyzed here.
* In Section 2.2, Theorem 2.2 (`arXiv:2409.02945v1`, lines 264--278 of `main.tex`), `J₀` omits
  `-\alpha_{fp}` in `(0, 0)` and `\alpha_{sp}` in `(2, 1)`, Equation (7) prints `-a₁ λ` in place of
  `-a₂ λ`, and the displayed coefficient `a₂` omits `-2 d \alpha_{fs}` while duplicating
  `-\alpha_{fs} \lambda_p`. `charpoly_regime2MatrixJ0_repaired` establishes the exact characteristic
  polynomial of `J₀`.
* In Section 2.2, Theorem 2.3 (`arXiv:2409.02945v1`, lines 291--302 of `main.tex`), `J(p)` omits
  `-\alpha_{fp}` in `(0, 0)` and `\alpha_{sp}` in `(2, 1)`, and Equation (8) prints
  `a₁ = 3 d - \lambda_p - \alpha_{sp}` with `+3 d` instead of `-3 d`.
  `charpoly_regime3MatrixJp_repaired` establishes the exact characteristic polynomial of `J(p)`.
-/

@[expose] public section

open Filter Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2409_02945

/-! ### 1. Lower-Triangular `3 × 3` Eigenvalue & Hurwitz Stability Helpers -/

section LowerTriangularHelpers

/-- Characteristic polynomial factorization for a lower-triangular `3 × 3` real matrix. -/
theorem charpoly_fin_three_of_lowerTriangular {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) :
    M.charpoly = (X - C (M 0 0)) * (X - C (M 1 1)) * (X - C (M 2 2)) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three, h01, h02, h12]
  simp only [map_add, map_sub, map_mul, map_zero]
  ring

/-- Complex roots of the characteristic polynomial of a lower-triangular `3 × 3` real matrix
coincide with its three diagonal entries. -/
theorem aeval_charpoly_fin_three_of_lowerTriangular {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) (z : ℂ) :
    aeval z M.charpoly = 0 ↔
      z = (M 0 0 : ℂ) ∨ z = (M 1 1 : ℂ) ∨ z = (M 2 2 : ℂ) := by
  rw [charpoly_fin_three_of_lowerTriangular h01 h02 h12]
  simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero, or_assoc]
  rfl

/-- A lower-triangular `3 × 3` real matrix with strictly negative diagonal entries is Hurwitz
stable. -/
theorem isHurwitzStable_fin_three_of_lowerTriangular {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h12 : M 1 2 = 0)
    (h00 : M 0 0 < 0) (h11 : M 1 1 < 0) (h22 : M 2 2 < 0) :
    M.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [aeval_charpoly_fin_three_of_lowerTriangular h01 h02 h12 z] at hz
  rcases hz with rfl | rfl | rfl
  · simpa only [Complex.ofReal_re] using h00
  · simpa only [Complex.ofReal_re] using h11
  · simpa only [Complex.ofReal_re] using h22

/-- Local asymptotic stability of an equilibrium `uStar` of `r.vectorField` whenever the Jacobian
matrix `r.jacobianMatrix` is Hurwitz stable. -/
theorem isLocallyAsymptoticallyStable_of_jacobian_isHurwitzStable
    {r : CompartmentRates} {uStar : EuclideanSpace ℝ (Fin 3)}
    (hu : r.vectorField uStar = 0) (hJ : r.jacobianMatrix.IsHurwitzStable) :
    IsLocallyAsymptoticallyStable r.vectorField uStar := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  let A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap r.jacobianMatrix.mulVecLin
  have hA : A.IsHurwitzStable :=
    (Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff r.jacobianMatrix).mpr hJ
  have hconj :
      ((e : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        (A.comp (e.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ)))).IsHurwitzStable :=
    (ContinuousLinearMap.isHurwitzStable_conj_iff e A).mpr hA
  have hCLMeq :
      r.jacobianCLM =
        (e : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
          (A.comp (e.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))) := by
    ext u i
    simp [e, A]
  have hCLM : r.jacobianCLM.IsHurwitzStable := hCLMeq ▸ hconj
  rw [isLocallyAsymptoticallyStable_def]
  refine ⟨hu, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, _, _, _, _, hdec⟩ :=
      ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable
        hε hu (r.hasFDerivAt_vectorField uStar) hCLM
    exact ⟨δ, hδ.1, fun x hx_cont hx_deriv hx0 t ht ↦
      (hdec x hx_cont hx_deriv hx0 t ht).1⟩
  · obtain ⟨δ₀, hδ₀, K, _, α, hα, hdec⟩ :=
      ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable
        one_pos hu (r.hasFDerivAt_vectorField uStar) hCLM
    refine ⟨δ₀, hδ₀.1, fun x hx_cont hx_deriv hx0 ↦ ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - uStar‖) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
        (hdec x hx_cont hx_deriv hx0 t ht).2
    · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα)
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp harg
      simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x 0 - uStar‖

end LowerTriangularHelpers

/-! ### 2. All State and Private Universities in Session During Strike -/

section AllStateAndPrivateInSession

/-- Under `r.IsAllStateAndPrivateInSession`, the strict upper-triangular entries `(0, 1)`,
`(0, 2)`, and `(1, 2)` of `r.jacobianMatrix` vanish. -/
theorem jacobianMatrix_allStateAndPrivateInSession_upper_zero {r : CompartmentRates}
    (hr : r.IsAllStateAndPrivateInSession) :
    r.jacobianMatrix 0 1 = 0 ∧ r.jacobianMatrix 0 2 = 0 ∧ r.jacobianMatrix 1 2 = 0 := by
  rcases (r.isAllStateAndPrivateInSession_iff).mp hr with ⟨hps, hpf, hsf, _⟩
  simp [hsf, hpf, hps]

/-- Exact eigenvalues `-d - αfs - αfp`, `-d - αsp - λs`, and `-d - λp` of `r.jacobianMatrix`
when all State and Private universities are in session during a Federal strike. -/
theorem eigenvalues_allStateAndPrivateInSession {r : CompartmentRates}
    (hr : r.IsAllStateAndPrivateInSession) (z : ℂ) :
    aeval z r.jacobianMatrix.charpoly = 0 ↔
      z = ((-r.deathRate - r.transferFederalToState - r.transferFederalToPrivate : ℝ) : ℂ) ∨
      z = ((-r.deathRate - r.transferStateToPrivate - r.graduationState : ℝ) : ℂ) ∨
      z = ((-r.deathRate - r.graduationPrivate : ℝ) : ℂ) := by
  obtain ⟨h01, h02, h12⟩ := jacobianMatrix_allStateAndPrivateInSession_upper_zero hr
  rcases (r.isAllStateAndPrivateInSession_iff).mp hr with ⟨hps, hpf, hsf, hlf⟩
  rw [aeval_charpoly_fin_three_of_lowerTriangular h01 h02 h12]
  simp [hsf, hpf, hps, hlf]

/-- Hurwitz stability of `r.jacobianMatrix` when all State and Private universities are in
session during a Federal strike, `0 < d`, and transfer and graduation rates are nonnegative. -/
theorem isHurwitzStable_jacobianMatrix_allStateAndPrivateInSession {r : CompartmentRates}
    (hr : r.IsAllStateAndPrivateInSession) (hd : 0 < r.deathRate)
    (hfs : 0 ≤ r.transferFederalToState) (hfp : 0 ≤ r.transferFederalToPrivate)
    (hsp : 0 ≤ r.transferStateToPrivate) (hls : 0 ≤ r.graduationState)
    (hlp : 0 ≤ r.graduationPrivate) :
    r.jacobianMatrix.IsHurwitzStable := by
  obtain ⟨h01, h02, h12⟩ := jacobianMatrix_allStateAndPrivateInSession_upper_zero hr
  rcases (r.isAllStateAndPrivateInSession_iff).mp hr with ⟨hps, hpf, hsf, hlf⟩
  refine isHurwitzStable_fin_three_of_lowerTriangular h01 h02 h12 ?_ ?_ ?_
  · simp [hlf]; linarith
  · simp [hsf]; linarith
  · simp [hps, hpf]; linarith

/-- Displayed Jacobian matrix printed in the proof for the regime where all State and Private
universities are in session during a Federal strike. -/
def displayedRegime1Matrix (r : CompartmentRates) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -r.deathRate - r.transferFederalToState - r.transferFederalToPrivate
    | 0, 1 => 0
    | 0, 2 => 0
    | 1, 0 => r.transferFederalToState
    | 1, 1 => -r.deathRate - r.graduationState
    | 1, 2 => -r.transferPrivateToState
    | 2, 0 => r.transferFederalToPrivate
    | 2, 1 => 0
    | 2, 2 => -r.deathRate - r.transferPrivateToState - r.graduationPrivate

/-- Defining equality for `displayedRegime1Matrix`. -/
theorem displayedRegime1Matrix_def (r : CompartmentRates) :
    displayedRegime1Matrix r = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -r.deathRate - r.transferFederalToState - r.transferFederalToPrivate
      | 0, 1 => 0
      | 0, 2 => 0
      | 1, 0 => r.transferFederalToState
      | 1, 1 => -r.deathRate - r.graduationState
      | 1, 2 => -r.transferPrivateToState
      | 2, 0 => r.transferFederalToPrivate
      | 2, 1 => 0
      | 2, 2 => -r.deathRate - r.transferPrivateToState - r.graduationPrivate := rfl

/-- Entrywise evaluation for `displayedRegime1Matrix`. -/
@[simp, grind =]
theorem displayedRegime1Matrix_apply (r : CompartmentRates) (i j : Fin 3) :
    displayedRegime1Matrix r i j =
      match i, j with
      | 0, 0 => -r.deathRate - r.transferFederalToState - r.transferFederalToPrivate
      | 0, 1 => 0
      | 0, 2 => 0
      | 1, 0 => r.transferFederalToState
      | 1, 1 => -r.deathRate - r.graduationState
      | 1, 2 => -r.transferPrivateToState
      | 2, 0 => r.transferFederalToPrivate
      | 2, 1 => 0
      | 2, 2 => -r.deathRate - r.transferPrivateToState - r.graduationPrivate := rfl

/-- Exact factored characteristic polynomial of `displayedRegime1Matrix r`. -/
theorem charpoly_displayedRegime1Matrix (r : CompartmentRates) :
    (displayedRegime1Matrix r).charpoly =
      (X - C (-r.deathRate - r.graduationState)) *
        (X - C (-r.deathRate - r.transferPrivateToState - r.graduationPrivate)) *
        (X - C (-r.deathRate - r.transferFederalToState - r.transferFederalToPrivate)) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [displayedRegime1Matrix_apply, map_add, map_sub, map_mul, map_neg, map_zero]
  ring

/-- Exact complex eigenvalues `-d - λs`, `-d - αps - λp`, and `-d - αfs - αfp` of
`displayedRegime1Matrix r`. -/
theorem eigenvalues_displayedRegime1Matrix (r : CompartmentRates) (z : ℂ) :
    aeval z (displayedRegime1Matrix r).charpoly = 0 ↔
      z = ((-r.deathRate - r.graduationState : ℝ) : ℂ) ∨
      z = ((-r.deathRate - r.transferPrivateToState - r.graduationPrivate : ℝ) : ℂ) ∨
      z = ((-r.deathRate - r.transferFederalToState - r.transferFederalToPrivate : ℝ) : ℂ) := by
  rw [charpoly_displayedRegime1Matrix]
  simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero, or_assoc]
  simp only [← Complex.coe_algebraMap, ← map_sub]

/-- Hurwitz stability of `displayedRegime1Matrix r` under positive death rate `0 < d` and
nonnegative transfer and graduation rates `αfs`, `αfp`, `αps`, `λs`, `λp`. -/
theorem isHurwitzStable_displayedRegime1Matrix {r : CompartmentRates}
    (hd : 0 < r.deathRate) (hfs : 0 ≤ r.transferFederalToState)
    (hfp : 0 ≤ r.transferFederalToPrivate) (hps : 0 ≤ r.transferPrivateToState)
    (hls : 0 ≤ r.graduationState) (hlp : 0 ≤ r.graduationPrivate) :
    (displayedRegime1Matrix r).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [eigenvalues_displayedRegime1Matrix] at hz
  rcases hz with rfl | rfl | rfl
  · simp only [Complex.ofReal_re]; linarith
  · simp only [Complex.ofReal_re]; linarith
  · simp only [Complex.ofReal_re]; linarith

/-- Local asymptotic stability of any equilibrium `uStar` when all State and Private universities
are in session during a Federal strike, with `0 < d` and nonnegative transfer and graduation
rates. -/
theorem theorem_2_1_allStateAndPrivateInSession_stable {r : CompartmentRates}
    (hr : r.IsAllStateAndPrivateInSession) (hd : 0 < r.deathRate)
    (hfs : 0 ≤ r.transferFederalToState) (hfp : 0 ≤ r.transferFederalToPrivate)
    (hsp : 0 ≤ r.transferStateToPrivate) (hls : 0 ≤ r.graduationState)
    (hlp : 0 ≤ r.graduationPrivate) {uStar : EuclideanSpace ℝ (Fin 3)}
    (hu : r.vectorField uStar = 0) :
    IsLocallyAsymptoticallyStable r.vectorField uStar :=
  isLocallyAsymptoticallyStable_of_jacobian_isHurwitzStable hu
    (isHurwitzStable_jacobianMatrix_allStateAndPrivateInSession hr hd hfs hfp hsp hls hlp)

/-- Local asymptotic stability of any equilibrium `uStar` when all State and Private universities
are in session during a Federal strike with strictly positive State and Private graduation rates
`0 < λs` and `0 < λp`. -/
theorem theorem_2_1_allStateAndPrivateInSession_posGrad_stable {r : CompartmentRates}
    (hr : r.IsAllStateAndPrivateInSession) (hd : 0 < r.deathRate)
    (hfs : 0 ≤ r.transferFederalToState) (hfp : 0 ≤ r.transferFederalToPrivate)
    (hsp : 0 ≤ r.transferStateToPrivate) (hls : 0 < r.graduationState)
    (hlp : 0 < r.graduationPrivate) {uStar : EuclideanSpace ℝ (Fin 3)}
    (hu : r.vectorField uStar = 0) :
    IsLocallyAsymptoticallyStable r.vectorField uStar :=
  theorem_2_1_allStateAndPrivateInSession_stable hr hd hfs hfp hsp hls.le hlp.le hu

end AllStateAndPrivateInSession

/-! ### 3. Some State Universities Partially in Session -/

section SomeStatePartiallyInSession

/-- Lower-triangular Jacobian matrix `J₀` printed in the analysis of the regime where some State
universities are partially in session during a strike. -/
def regime2MatrixJ0 (r : CompartmentRates) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -r.deathRate - r.transferFederalToState
    | 0, 1 => 0
    | 0, 2 => 0
    | 1, 0 => r.transferFederalToState
    | 1, 1 => -r.deathRate - r.transferStateToPrivate - r.graduationState
    | 1, 2 => 0
    | 2, 0 => r.transferFederalToPrivate
    | 2, 1 => 0
    | 2, 2 => -r.deathRate - r.graduationPrivate

/-- Defining equality for `regime2MatrixJ0`. -/
theorem regime2MatrixJ0_def (r : CompartmentRates) :
    regime2MatrixJ0 r = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -r.deathRate - r.transferFederalToState
      | 0, 1 => 0
      | 0, 2 => 0
      | 1, 0 => r.transferFederalToState
      | 1, 1 => -r.deathRate - r.transferStateToPrivate - r.graduationState
      | 1, 2 => 0
      | 2, 0 => r.transferFederalToPrivate
      | 2, 1 => 0
      | 2, 2 => -r.deathRate - r.graduationPrivate := rfl

/-- Entrywise evaluation for `regime2MatrixJ0`. -/
@[simp, grind =]
theorem regime2MatrixJ0_apply (r : CompartmentRates) (i j : Fin 3) :
    regime2MatrixJ0 r i j =
      match i, j with
      | 0, 0 => -r.deathRate - r.transferFederalToState
      | 0, 1 => 0
      | 0, 2 => 0
      | 1, 0 => r.transferFederalToState
      | 1, 1 => -r.deathRate - r.transferStateToPrivate - r.graduationState
      | 1, 2 => 0
      | 2, 0 => r.transferFederalToPrivate
      | 2, 1 => 0
      | 2, 2 => -r.deathRate - r.graduationPrivate := rfl

/-- Repaired cubic characteristic polynomial of `regime2MatrixJ0 r`:
`(regime2MatrixJ0 r).charpoly = X ^ 3 - C a₁ * X ^ 2 - C a₂ * X + C a₃` with exact expanded
coefficients `a₁`, `a₂`, and `a₃`. -/
theorem charpoly_regime2MatrixJ0_repaired (r : CompartmentRates) :
    let a₁ : ℝ :=
      -3 * r.deathRate - r.graduationPrivate - r.transferStateToPrivate -
        r.graduationState - r.transferFederalToState
    let a₂ : ℝ :=
      -3 * r.deathRate ^ 2 - 2 * r.deathRate * r.transferFederalToState -
        2 * r.deathRate * r.transferStateToPrivate - 2 * r.deathRate * r.graduationState -
        2 * r.deathRate * r.graduationPrivate -
        r.transferFederalToState * r.transferStateToPrivate -
        r.transferFederalToState * r.graduationState -
        r.transferFederalToState * r.graduationPrivate -
        r.transferStateToPrivate * r.graduationPrivate -
        r.graduationPrivate * r.graduationState
    let a₃ : ℝ :=
      (r.deathRate + r.graduationPrivate) *
        (r.deathRate + r.transferStateToPrivate + r.graduationState) *
        (r.deathRate + r.transferFederalToState)
    (regime2MatrixJ0 r).charpoly = X ^ 3 - C a₁ * X ^ 2 - C a₂ * X + C a₃ := by
  dsimp only
  rw [charpoly_fin_three_of_lowerTriangular rfl rfl rfl]
  simp only [regime2MatrixJ0_apply, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

/-- Exact complex eigenvalues `-d - λp`, `-d - αsp - λs`, and `-d - αfs` of
`regime2MatrixJ0 r`. -/
theorem eigenvalues_regime2MatrixJ0 (r : CompartmentRates) (z : ℂ) :
    aeval z (regime2MatrixJ0 r).charpoly = 0 ↔
      z = ((-r.deathRate - r.graduationPrivate : ℝ) : ℂ) ∨
      z = ((-r.deathRate - r.transferStateToPrivate - r.graduationState : ℝ) : ℂ) ∨
      z = ((-r.deathRate - r.transferFederalToState : ℝ) : ℂ) := by
  rw [aeval_charpoly_fin_three_of_lowerTriangular rfl rfl rfl]
  simp only [regime2MatrixJ0_apply]
  tauto

/-- Hurwitz stability of `regime2MatrixJ0 r` under positive death rate `0 < d` and nonnegative
rates `αfs`, `αsp`, `λs`, `λp`. -/
theorem isHurwitzStable_regime2MatrixJ0 {r : CompartmentRates}
    (hd : 0 < r.deathRate) (hfs : 0 ≤ r.transferFederalToState)
    (hsp : 0 ≤ r.transferStateToPrivate) (hls : 0 ≤ r.graduationState)
    (hlp : 0 ≤ r.graduationPrivate) :
    (regime2MatrixJ0 r).IsHurwitzStable := by
  refine isHurwitzStable_fin_three_of_lowerTriangular rfl rfl rfl ?_ ?_ ?_
  · simp only [regime2MatrixJ0_apply]; linarith
  · simp only [regime2MatrixJ0_apply]; linarith
  · simp only [regime2MatrixJ0_apply]; linarith

/-- Hurwitz stability of `r.jacobianMatrix` when some State universities are partially in session
during a strike, with `0 < d` and nonnegative transfer and graduation rates. -/
theorem isHurwitzStable_jacobianMatrix_someStatePartiallyInSession {r : CompartmentRates}
    (hr : r.IsSomeStatePartiallyInSession) (hd : 0 < r.deathRate)
    (hfs : 0 ≤ r.transferFederalToState) (hfp : 0 ≤ r.transferFederalToPrivate)
    (hsp : 0 ≤ r.transferStateToPrivate) (hls : 0 ≤ r.graduationState)
    (hlp : 0 ≤ r.graduationPrivate) :
    r.jacobianMatrix.IsHurwitzStable := by
  rcases (r.isSomeStatePartiallyInSession_iff).mp hr with ⟨hps, hpf, hsf, hlf⟩
  have h1 : r.IsAllStateAndPrivateInSession :=
    (r.isAllStateAndPrivateInSession_iff).mpr ⟨hps, hpf, hsf, hlf⟩
  exact isHurwitzStable_jacobianMatrix_allStateAndPrivateInSession h1 hd hfs hfp hsp hls hlp

/-- Local asymptotic stability of any equilibrium `uStar` when some State universities are
partially in session during a strike, with `0 < d` and nonnegative transfer and graduation
rates. -/
theorem theorem_2_2_someStatePartiallyInSession_stable {r : CompartmentRates}
    (hr : r.IsSomeStatePartiallyInSession) (hd : 0 < r.deathRate)
    (hfs : 0 ≤ r.transferFederalToState) (hfp : 0 ≤ r.transferFederalToPrivate)
    (hsp : 0 ≤ r.transferStateToPrivate) (hls : 0 ≤ r.graduationState)
    (hlp : 0 ≤ r.graduationPrivate) {uStar : EuclideanSpace ℝ (Fin 3)}
    (hu : r.vectorField uStar = 0) :
    IsLocallyAsymptoticallyStable r.vectorField uStar :=
  isLocallyAsymptoticallyStable_of_jacobian_isHurwitzStable hu
    (isHurwitzStable_jacobianMatrix_someStatePartiallyInSession hr hd hfs hfp hsp hls hlp)

/-- Local asymptotic stability of any equilibrium `uStar` when some State universities are
partially in session during a strike with strictly positive State and Private graduation rates
`0 < λs` and `0 < λp`. -/
theorem theorem_2_2_someStatePartiallyInSession_posGrad_stable {r : CompartmentRates}
    (hr : r.IsSomeStatePartiallyInSession) (hd : 0 < r.deathRate)
    (hfs : 0 ≤ r.transferFederalToState) (hfp : 0 ≤ r.transferFederalToPrivate)
    (hsp : 0 ≤ r.transferStateToPrivate) (hls : 0 < r.graduationState)
    (hlp : 0 < r.graduationPrivate) {uStar : EuclideanSpace ℝ (Fin 3)}
    (hu : r.vectorField uStar = 0) :
    IsLocallyAsymptoticallyStable r.vectorField uStar :=
  theorem_2_2_someStatePartiallyInSession_stable hr hd hfs hfp hsp hls.le hlp.le hu

end SomeStatePartiallyInSession

/-! ### 4. Only Private Universities in Session -/

section OnlyPrivateInSession

/-- Lower-triangular Jacobian matrix `J(p)` printed in the analysis of the regime where both
Federal and State universities are on strike and only Private universities are in session. -/
def regime3MatrixJp (r : CompartmentRates) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -r.deathRate
    | 0, 1 => 0
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => -r.deathRate - r.transferStateToPrivate
    | 1, 2 => 0
    | 2, 0 => r.transferFederalToPrivate
    | 2, 1 => 0
    | 2, 2 => -r.deathRate - r.graduationPrivate

/-- Defining equality for `regime3MatrixJp`. -/
theorem regime3MatrixJp_def (r : CompartmentRates) :
    regime3MatrixJp r = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -r.deathRate
      | 0, 1 => 0
      | 0, 2 => 0
      | 1, 0 => 0
      | 1, 1 => -r.deathRate - r.transferStateToPrivate
      | 1, 2 => 0
      | 2, 0 => r.transferFederalToPrivate
      | 2, 1 => 0
      | 2, 2 => -r.deathRate - r.graduationPrivate := rfl

/-- Entrywise evaluation for `regime3MatrixJp`. -/
@[simp, grind =]
theorem regime3MatrixJp_apply (r : CompartmentRates) (i j : Fin 3) :
    regime3MatrixJp r i j =
      match i, j with
      | 0, 0 => -r.deathRate
      | 0, 1 => 0
      | 0, 2 => 0
      | 1, 0 => 0
      | 1, 1 => -r.deathRate - r.transferStateToPrivate
      | 1, 2 => 0
      | 2, 0 => r.transferFederalToPrivate
      | 2, 1 => 0
      | 2, 2 => -r.deathRate - r.graduationPrivate := rfl

/-- Repaired cubic characteristic polynomial of `regime3MatrixJp r`:
`(regime3MatrixJp r).charpoly = X ^ 3 - C a₁ * X ^ 2 - C a₂ * X + C (a₃ * d)` with exact
coefficients `a₁ = -3 * d - λp - αsp`, `a₂ = -3 * d ^ 2 - 2 * d * αsp - 2 * d * λp - αsp * λp`,
and `a₃ = (d + λp) * (d + αsp)`. -/
theorem charpoly_regime3MatrixJp_repaired (r : CompartmentRates) :
    let a₁ : ℝ := -3 * r.deathRate - r.graduationPrivate - r.transferStateToPrivate
    let a₂ : ℝ :=
      -3 * r.deathRate ^ 2 - 2 * r.deathRate * r.transferStateToPrivate -
        2 * r.deathRate * r.graduationPrivate - r.transferStateToPrivate * r.graduationPrivate
    let a₃ : ℝ := (r.deathRate + r.graduationPrivate) * (r.deathRate + r.transferStateToPrivate)
    (regime3MatrixJp r).charpoly =
      X ^ 3 - C a₁ * X ^ 2 - C a₂ * X + C (a₃ * r.deathRate) := by
  dsimp only
  rw [charpoly_fin_three_of_lowerTriangular rfl rfl rfl]
  simp only [regime3MatrixJp_apply, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

/-- Exact complex eigenvalues `-d`, `-d - λp`, and `-d - αsp` of `regime3MatrixJp r`. -/
theorem eigenvalues_regime3MatrixJp (r : CompartmentRates) (z : ℂ) :
    aeval z (regime3MatrixJp r).charpoly = 0 ↔
      z = ((-r.deathRate : ℝ) : ℂ) ∨
      z = ((-r.deathRate - r.graduationPrivate : ℝ) : ℂ) ∨
      z = ((-r.deathRate - r.transferStateToPrivate : ℝ) : ℂ) := by
  rw [aeval_charpoly_fin_three_of_lowerTriangular rfl rfl rfl]
  simp only [regime3MatrixJp_apply]
  tauto

/-- Hurwitz stability of `regime3MatrixJp r` under positive death rate `0 < d` and nonnegative
rates `αsp` and `λp`. -/
theorem isHurwitzStable_regime3MatrixJp {r : CompartmentRates}
    (hd : 0 < r.deathRate) (hsp : 0 ≤ r.transferStateToPrivate)
    (hlp : 0 ≤ r.graduationPrivate) :
    (regime3MatrixJp r).IsHurwitzStable := by
  refine isHurwitzStable_fin_three_of_lowerTriangular rfl rfl rfl ?_ ?_ ?_
  · simp only [regime3MatrixJp_apply]; linarith
  · simp only [regime3MatrixJp_apply]; linarith
  · simp only [regime3MatrixJp_apply]; linarith

/-- Hurwitz stability of `r.jacobianMatrix` when only Private universities are in session during
a strike, with `0 < d` and nonnegative rates `αfp`, `αsp`, and `λp`. -/
theorem isHurwitzStable_jacobianMatrix_onlyPrivateInSession {r : CompartmentRates}
    (hr : r.IsOnlyPrivateInSession) (hd : 0 < r.deathRate)
    (hfp : 0 ≤ r.transferFederalToPrivate) (hsp : 0 ≤ r.transferStateToPrivate)
    (hlp : 0 ≤ r.graduationPrivate) :
    r.jacobianMatrix.IsHurwitzStable := by
  rcases (r.isOnlyPrivateInSession_iff).mp hr with ⟨hps, hpf, hsf, hfs, hlf, hls⟩
  have h1 : r.IsAllStateAndPrivateInSession :=
    (r.isAllStateAndPrivateInSession_iff).mpr ⟨hps, hpf, hsf, hlf⟩
  exact isHurwitzStable_jacobianMatrix_allStateAndPrivateInSession
    h1 hd (le_of_eq hfs.symm) hfp hsp (le_of_eq hls.symm) hlp

/-- Explicit closed-form equilibrium coordinates `(U*f, U*s, U*p)` when only Private universities
are in session (`r.IsOnlyPrivateInSession`), with `0 < d` and `0 ≤ αfp, αsp, λp`. -/
theorem equilibrium_onlyPrivateInSession_eq {r : CompartmentRates}
    (hr : r.IsOnlyPrivateInSession) (hd : 0 < r.deathRate)
    (hfp : 0 ≤ r.transferFederalToPrivate) (hsp : 0 ≤ r.transferStateToPrivate)
    (hlp : 0 ≤ r.graduationPrivate) {uStar : EuclideanSpace ℝ (Fin 3)}
    (hu : r.vectorField uStar = 0) :
    uStar 0 = r.admissionFederal / (r.deathRate + r.transferFederalToPrivate) ∧
    uStar 1 = r.admissionState / (r.deathRate + r.transferStateToPrivate) ∧
    uStar 2 =
      (r.admissionPrivate +
        r.transferFederalToPrivate *
          (r.admissionFederal / (r.deathRate + r.transferFederalToPrivate)) +
        r.transferStateToPrivate *
          (r.admissionState / (r.deathRate + r.transferStateToPrivate))) /
        (r.deathRate + r.graduationPrivate) := by
  rcases (r.isOnlyPrivateInSession_iff).mp hr with ⟨hps, hpf, hsf, hfs, hlf, hls⟩
  have h0 : r.vectorField uStar 0 = 0 := by rw [hu]; rfl
  have h1 : r.vectorField uStar 1 = 0 := by rw [hu]; rfl
  have h2 : r.vectorField uStar 2 = 0 := by rw [hu]; rfl
  rw [r.vectorField_apply, r.coordVectorField_zero, hsf, hpf, hfs, hlf] at h0
  rw [r.vectorField_apply, r.coordVectorField_one, hps, hfs, hsf, hls] at h1
  rw [r.vectorField_apply, r.coordVectorField_two, hps, hpf] at h2
  have hd_fp : r.deathRate + r.transferFederalToPrivate ≠ 0 := by linarith
  have hd_sp : r.deathRate + r.transferStateToPrivate ≠ 0 := by linarith
  have hd_lp : r.deathRate + r.graduationPrivate ≠ 0 := by linarith
  have hu0 : uStar 0 = r.admissionFederal / (r.deathRate + r.transferFederalToPrivate) := by
    refine eq_div_of_mul_eq hd_fp ?_
    linear_combination -h0
  have hu1 : uStar 1 = r.admissionState / (r.deathRate + r.transferStateToPrivate) := by
    refine eq_div_of_mul_eq hd_sp ?_
    linear_combination -h1
  have hu2 :
      uStar 2 =
        (r.admissionPrivate +
          r.transferFederalToPrivate *
            (r.admissionFederal / (r.deathRate + r.transferFederalToPrivate)) +
          r.transferStateToPrivate *
            (r.admissionState / (r.deathRate + r.transferStateToPrivate))) /
          (r.deathRate + r.graduationPrivate) := by
    refine eq_div_of_mul_eq hd_lp ?_
    rw [← hu0, ← hu1]
    linear_combination -h2
  exact ⟨hu0, hu1, hu2⟩

/-- Local asymptotic stability of any equilibrium `uStar` when both Federal and State universities
are on strike and only Private universities remain in session, with `0 < d` and `0 ≤ αfp, αsp, λp`.
-/
theorem theorem_2_3_onlyPrivateInSession_stable {r : CompartmentRates}
    (hr : r.IsOnlyPrivateInSession) (hd : 0 < r.deathRate)
    (hfp : 0 ≤ r.transferFederalToPrivate) (hsp : 0 ≤ r.transferStateToPrivate)
    (hlp : 0 ≤ r.graduationPrivate) {uStar : EuclideanSpace ℝ (Fin 3)}
    (hu : r.vectorField uStar = 0) :
    IsLocallyAsymptoticallyStable r.vectorField uStar :=
  isLocallyAsymptoticallyStable_of_jacobian_isHurwitzStable hu
    (isHurwitzStable_jacobianMatrix_onlyPrivateInSession hr hd hfp hsp hlp)

end OnlyPrivateInSession

end Papers.arxiv_2409_02945

end
