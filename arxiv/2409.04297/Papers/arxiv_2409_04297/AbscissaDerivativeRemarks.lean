module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mehrmann, Emre Mengi, "Minimization
   of the Pseudospectral Abscissa of a Quadratic Matrix Polynomial", arXiv:2409.04297,
   https://arxiv.org/abs/2409.04297v2, DOI: https://doi.org/10.1137/24m1692071. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04297.Basic
public import Papers.arxiv_2409_04297.SingularValueAnalyticity
public import Papers.arxiv_2409_04297.VariationalAbscissa
public import Papers.arxiv_2409_04297.AbscissaDerivative

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Boundedness Criterion, Counterexample, and Matrix-Pencil / Hermitian Remarks

Formalizes the square-QMP local uniform boundedness criterion, counterexample to Theorem 2.4
without local uniform boundedness, and Remarks 1 and 2 from Section 2.2 of Mehrmann and Mengi
(`arXiv:2409.04297`):

- Automatic local uniform boundedness when $\epsilon w_m < \sigma_{\min}(M(\nu_0))$
  (`exists_nhds_uniform_bounded_svPseudospectrum`) and square QMP derivative theorem
  (`poly_psa_der_square_of_wm_lt_minSingularValue`)
- Concrete `Fin 2` counterexample $P(\lambda; \nu) = \mathrm{diag}(\lambda + 1, \nu\lambda - 2)$
  (`counterexampleQMP_not_continuousAt_abscissa`)
- Remark 1: matrix-pencil derivative formulas and non-vanishing gradient criterion
- Remark 2: Hermitian upper-half-plane restriction (`poly_psa_der_hermitian_upperHalf`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2409_04297.poly_psa_der_square_of_wm_lt_minSingularValue`
- `Papers.arxiv_2409_04297.counterexampleQMP_not_continuousAt_abscissa`
- `Papers.arxiv_2409_04297.fderiv_matrixPencilGap_ne_zero_iff`
- `Papers.arxiv_2409_04297.poly_psa_der_hermitian_upperHalf`

## Source correspondence

- `MehM24_SISC_rev2-arXiv.tex`, Section 2.2 (`thm:poly_psa_der`,
  Remarks 1 and 2).

## Formalization Notes

- Theorem `thm:poly_psa_der` assumes only pointwise boundedness `ass:bounded_ps`;
  `counterexampleQMP_not_continuousAt_abscissa` shows $\nu \mapsto \alpha_\epsilon(P(\cdot;\nu))$
  can be discontinuous even when all point non-degeneracy hypotheses and pointwise boundedness hold.
-/

public section

noncomputable section

open Complex Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2409_04297

/-! ### 5. Automatic Boundedness Corollary and `Fin 2` Counterexample -/

section AutoBoundednessAndCounterexample

private theorem norm_smul_le_minSingularValue {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖c‖ * A.minSingularValue ≤ (c • A).minSingularValue := by
  obtain ⟨u, v, hu, hv, hcv, _⟩ := exists_unit_singularVectors_minSingularValue hn hnm (c • A)
  have h1 : ‖(c • A).toEuclideanLin v‖ = (c • A).minSingularValue := by
    rw [hcv, norm_smul, hu, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (c • A).minSingularValue_nonneg]
  have h2 : (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by
    ext i; change ((c • A) *ᵥ v.ofLp) i = c * (A *ᵥ v.ofLp) i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have h3 : A.minSingularValue ≤ ‖A.toEuclideanLin v‖ := by
    simpa [hv] using A.minSingularValue_mul_norm_le v
  rw [← h1, h2, norm_smul]
  exact mul_le_mul_of_nonneg_left h3 (norm_nonneg c)

private theorem scalingFun_le_quadratic (w : PerturbWeights) {r : ℝ} (hr : 0 ≤ r) :
    w.scalingFun r ≤ w.wm * r ^ 2 + w.wc * r + w.wk := by
  rw [w.scalingFun_def, Real.sqrt_le_iff]
  refine ⟨by have := w.wm_nonneg; have := w.wc_nonneg; have := w.wk_nonneg; positivity, ?_⟩
  rw [w.scalingSq_def]
  have h1 : 0 ≤ 2 * w.wm * w.wc * r ^ 3 := by
    have := w.wm_nonneg; have := w.wc_nonneg; positivity
  have h2 : 0 ≤ 2 * w.wm * w.wk * r ^ 2 := by
    have := w.wm_nonneg; have := w.wk_nonneg; positivity
  have h3 : 0 ≤ 2 * w.wc * w.wk * r := by
    have := w.wc_nonneg; have := w.wk_nonneg; positivity
  nlinarith

/-- Local uniform boundedness of $\Lambda_\epsilon(P(\cdot; \nu))$ near $\nu_0$ whenever
$\epsilon w_m < \sigma_{\min}(M(\nu_0))$ (`0 < n ≤ m`). -/
theorem RectParamQuadraticMatrixPoly.exists_nhds_uniform_bounded_svPseudospectrum
    {m n d sm sc sk : ℕ} (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (hn : 0 < n)
    (hnm : n ≤ m) (w : PerturbWeights) {ε : ℝ} (hε : 0 ≤ ε) {ν₀ : Fin d → ℝ}
    (hν₀ : ν₀ ∈ P.domain) (hM₀ : ε * w.wm < (P.M ν₀).minSingularValue) :
    ∃ U ∈ 𝓝 ν₀, ∃ R : ℝ,
      ∀ ν ∈ U, ∀ z ∈ (P.atParam ν).svPseudospectrum w ε, ‖z‖ ≤ R := by
  let σ₀ := ((P.M ν₀).minSingularValue + ε * w.wm) / 2
  have hσ₀_gt : ε * w.wm < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt : σ₀ < (P.M ν₀).minSingularValue := by dsimp [σ₀]; linarith
  let B_C := ‖P.C ν₀‖ + 1
  let B_K := ‖P.K ν₀‖ + 1
  have hM_cont : ContinuousAt (fun ν ↦ (P.M ν).minSingularValue) ν₀ :=
    continuous_minSingularValue.continuousAt.comp (P.analyticOnNhd_M ν₀ hν₀).continuousAt
  have hC_cont : ContinuousAt (fun ν ↦ ‖P.C ν‖) ν₀ :=
    continuous_norm.continuousAt.comp (P.analyticOnNhd_C ν₀ hν₀).continuousAt
  have hK_cont : ContinuousAt (fun ν ↦ ‖P.K ν‖) ν₀ :=
    continuous_norm.continuousAt.comp (P.analyticOnNhd_K ν₀ hν₀).continuousAt
  let U := { ν | σ₀ < (P.M ν).minSingularValue } ∩
    { ν | ‖P.C ν‖ < B_C } ∩ { ν | ‖P.K ν‖ < B_K }
  have hU : U ∈ 𝓝 ν₀ :=
    Filter.inter_mem (Filter.inter_mem
      (hM_cont.eventually (isOpen_Ioi.mem_nhds hσ₀_lt))
      (hC_cont.eventually (isOpen_Iio.mem_nhds (show ‖P.C ν₀‖ < B_C by dsimp [B_C]; linarith))))
      (hK_cont.eventually (isOpen_Iio.mem_nhds (show ‖P.K ν₀‖ < B_K by dsimp [B_K]; linarith)))
  let η := σ₀ - ε * w.wm
  have hη : 0 < η := sub_pos.mpr hσ₀_gt
  refine ⟨U, hU, max 1 ((B_C + ε * w.wc + B_K + ε * w.wk) / η), fun ν hν z hz ↦ ?_⟩
  rcases hν with ⟨⟨hMν, hCν⟩, hKν⟩
  rw [RectQuadraticMatrixPoly.mem_svPseudospectrum_iff] at hz
  have hweyl := abs_minSingularValue_sub_le (z ^ 2 • P.M ν) ((P.atParam ν).eval z)
  have hsub_eq : z ^ 2 • P.M ν - (P.atParam ν).eval z = -(z • P.C ν + P.K ν) := by
    rw [P.eval_atParam]; abel
  have hnorm_sub : ‖z ^ 2 • P.M ν - (P.atParam ν).eval z‖ ≤ B_C * ‖z‖ + B_K := by
    rw [hsub_eq, norm_neg]
    calc ‖z • P.C ν + P.K ν‖
        ≤ ‖z • P.C ν‖ + ‖P.K ν‖ := norm_add_le _ _
      _ = ‖z‖ * ‖P.C ν‖ + ‖P.K ν‖ := by rw [norm_smul]
      _ ≤ ‖z‖ * B_C + B_K := by
          gcongr
          · exact hCν.le
          · exact hKν.le
      _ = B_C * ‖z‖ + B_K := by ring
  have hlow : σ₀ * ‖z‖ ^ 2 - (B_C * ‖z‖ + B_K) ≤ ((P.atParam ν).eval z).minSingularValue := by
    have hsm : ‖z‖ ^ 2 * σ₀ ≤ (z ^ 2 • P.M ν).minSingularValue := by
      calc ‖z‖ ^ 2 * σ₀ = ‖z ^ 2‖ * σ₀ := by rw [norm_pow]
        _ ≤ ‖z ^ 2‖ * (P.M ν).minSingularValue := mul_le_mul_of_nonneg_left hMν.le (norm_nonneg _)
        _ ≤ (z ^ 2 • P.M ν).minSingularValue := norm_smul_le_minSingularValue hn hnm (z ^ 2) (P.M ν)
    linarith [(abs_sub_le_iff.mp hweyl).1]
  have hhigh : ((P.atParam ν).eval z).minSingularValue ≤
      ε * (w.wm * ‖z‖ ^ 2 + w.wc * ‖z‖ + w.wk) :=
    hz.trans (mul_le_mul_of_nonneg_left (scalingFun_le_quadratic w (norm_nonneg z)) hε)
  have hquad : η * ‖z‖ ^ 2 ≤ (B_C + ε * w.wc) * ‖z‖ + (B_K + ε * w.wk) := by
    dsimp [η]; linarith
  by_contra hgt
  push Not at hgt
  have hgt1 : 1 < ‖z‖ := (le_max_left _ _).trans_lt hgt
  have hgt2 : (B_C + ε * w.wc + B_K + ε * w.wk) / η < ‖z‖ := (le_max_right _ _).trans_lt hgt
  have hmul_η : B_C + ε * w.wc + B_K + ε * w.wk < ‖z‖ * η := (div_lt_iff₀ hη).mp hgt2
  have hBK_nn : 0 ≤ B_K + ε * w.wk := by
    have := norm_nonneg (P.K ν₀); have := w.wk_nonneg; dsimp [B_K]; positivity
  nlinarith

/-- Square QMP specialization of `exists_nhds_uniform_bounded_svPseudospectrum`. -/
theorem ParamQuadraticMatrixPoly.exists_nhds_uniform_bounded_svPseudospectrum
    {n d sm sc sk : ℕ} (P : ParamQuadraticMatrixPoly n d sm sc sk) (hn : 0 < n)
    (w : PerturbWeights) {ε : ℝ} (hε : 0 ≤ ε) {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain)
    (hM₀ : ε * w.wm < (P.M ν₀).minSingularValue) :
    ∃ U ∈ 𝓝 ν₀, ∃ R : ℝ,
      ∀ ν ∈ U, ∀ z ∈ (P.atParam ν).svPseudospectrum w ε, ‖z‖ ≤ R := by
  simpa only [ParamQuadraticMatrixPoly.toRect_atParam] using
    P.toRect.exists_nhds_uniform_bounded_svPseudospectrum hn le_rfl w hε
      (P.toRect_domain.symm ▸ hν₀) (by simpa only [ParamQuadraticMatrixPoly.toRect_M] using hM₀)

/-- **Corollary to Theorem 2.4 (`thm:poly_psa_der`) for square QMPs**: when
$\epsilon w_m < \sigma_{\min}(M(\nu_0))$, local uniform boundedness of $\Lambda_\epsilon$ holds
automatically and `poly_psa_der` applies without an explicit boundedness hypothesis. -/
theorem poly_psa_der_square_of_wm_lt_minSingularValue {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (hn : 0 < n) (w : PerturbWeights)
    {ε : ℝ} (hε : 0 < ε) {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain)
    (hM₀ : ε * w.wm < (P.M ν₀).minSingularValue) {s₀ : Fin 2 → ℝ} {μ₀ : ℝ}
    (hnd : P.toRect.IsNonDegeneratePSAPoint w ε ν₀ s₀ μ₀)
    (hpw : w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖ ≠ 0)
    (hgs : fderiv ℝ (fun s ↦ P.paramGap w ε ν₀ s) s₀ ≠ 0)
    {u v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) :
    AnalyticAt ℝ (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) ν₀ ∧
      μ₀ = 1 / (Complex.re ⟪u, ((P.atParam ν₀).derivEval
          ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin v⟫_ℂ -
        ε * ((2 * w.wm ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ 0 /
          w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖)) ∧
      ∀ j : Fin d, partialDeriv j (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) ν₀ =
        -μ₀ * Complex.re ⟪u,
          (partialDeriv j (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀).toEuclideanLin v⟫_ℂ := by
  have hν₀' : ν₀ ∈ P.toRect.domain := P.toRect_domain.symm ▸ hν₀
  have hbdd' : ∃ U ∈ 𝓝 ν₀, ∃ R : ℝ,
      ∀ ν ∈ U, ∀ z ∈ (P.toRect.atParam ν).svPseudospectrum w ε, ‖z‖ ≤ R := by
    simpa only [ParamQuadraticMatrixPoly.toRect_atParam] using
      P.exists_nhds_uniform_bounded_svPseudospectrum hn w hε.le hν₀ hM₀
  have hgs' : fderiv ℝ (fun s ↦ P.toRect.paramGap w ε ν₀ s) s₀ ≠ 0 := by
    simpa only [ParamQuadraticMatrixPoly.toRect_paramGap] using hgs
  have hAv' : ((P.toRect.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.toRect.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u := by
    simpa only [ParamQuadraticMatrixPoly.toRect_atParam] using hAv
  have hAadju' : ((P.toRect.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.toRect.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v := by
    simpa only [ParamQuadraticMatrixPoly.toRect_atParam] using hAadju
  simpa only [ParamQuadraticMatrixPoly.toRect_atParam] using
    poly_psa_der P.toRect w hν₀' hbdd' hnd hpw hgs' hv hAv' hAadju'

/-- Concrete `Fin 2` counterexample $P(\lambda; \nu) = \mathrm{diag}(\lambda + 1, \nu \lambda - 2)$
with $M = 0$, $C(\nu) = \mathrm{diag}(1, \nu)$, and $K(\nu) = \mathrm{diag}(1, -2)$. -/
def counterexampleQMP : ParamQuadraticMatrixPoly 2 1 0 2 1 where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  MMat := Fin.elim0
  CMat := fun j ↦ match j with
    | 0 => Matrix.diagonal ![1, 0]
    | 1 => Matrix.diagonal ![0, 1]
  KMat := fun _ ↦ Matrix.diagonal ![1, -2]
  psi := Fin.elim0
  zeta := fun j ν ↦ match j with
    | 0 => 1
    | 1 => ν 0
  kappa := fun _ _ ↦ 1
  analyticOnNhd_psi := fun i ↦ Fin.elim0 i
  analyticOnNhd_zeta := fun j ↦ by
    fin_cases j
    · exact analyticOnNhd_const
    · let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
      exact p0.analyticOnNhd Set.univ
  analyticOnNhd_kappa := fun _ ↦ analyticOnNhd_const

/-- Perturbation weights $w = (0, 0, 1)$ ($p_w(r) \equiv 1$) for `counterexampleQMP`. -/
def counterexampleQMPWeights : PerturbWeights where
  wm := 0
  wc := 0
  wk := 1
  wm_nonneg := le_rfl
  wc_nonneg := le_rfl
  wk_nonneg := zero_le_one

@[simp] private theorem counterexampleQMPWeights_scalingFun (r : ℝ) :
    counterexampleQMPWeights.scalingFun r = 1 := by
  simp [PerturbWeights.scalingFun_def, PerturbWeights.scalingSq_def, counterexampleQMPWeights]

private theorem counterexampleQMP_eval (ν : Fin 1 → ℝ) (z : ℂ) :
    (counterexampleQMP.atParam ν).eval z = Matrix.diagonal ![z + 1, (ν 0 : ℂ) * z - 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ParamQuadraticMatrixPoly.eval_atParam, ParamQuadraticMatrixPoly.M_def,
      ParamQuadraticMatrixPoly.C_def, ParamQuadraticMatrixPoly.K_def,
      counterexampleQMP, Fin.sum_univ_two]
  ring

private theorem minSingularValue_diagonal_fin2 (a b : ℂ) :
    (Matrix.diagonal ![a, b]).minSingularValue = min ‖a‖ ‖b‖ := by
  let D := Matrix.diagonal ![a, b]
  refine le_antisymm (le_min ?_ ?_) ?_
  · let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hDe₀ : D.toEuclideanLin e₀ = a • e₀ := by
      ext i; fin_cases i <;> simp [D, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h := D.minSingularValue_mul_norm_le e₀
    rwa [he₀, mul_one, hDe₀, norm_smul, he₀, mul_one] at h
  · let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hDe₁ : D.toEuclideanLin e₁ = b • e₁ := by
      ext i; fin_cases i <;> simp [D, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h := D.minSingularValue_mul_norm_le e₁
    rwa [he₁, mul_one, hDe₁, norm_smul, he₁, mul_one] at h
  · obtain ⟨u, v, hu, hv, hDv, _⟩ :=
      exists_unit_singularVectors_minSingularValue (by omega : 0 < 2) le_rfl D
    have hnorm_Dv : ‖D.toEuclideanLin v‖ = D.minSingularValue := by
      rw [hDv, norm_smul, hu, mul_one, Complex.norm_real,
        Real.norm_of_nonneg D.minSingularValue_nonneg]
    have hv_sq : ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq v
      rw [hv, one_pow, Fin.sum_univ_two] at this
      exact this.symm
    have hDv_sq : ‖D.toEuclideanLin v‖ ^ 2 =
        ‖a‖ ^ 2 * ‖v.ofLp 0‖ ^ 2 + ‖b‖ ^ 2 * ‖v.ofLp 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : (D.toEuclideanLin v).ofLp 0 = a * v.ofLp 0 := by
        change (D *ᵥ v.ofLp) 0 = _; simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : (D.toEuclideanLin v).ofLp 1 = b * v.ofLp 1 := by
        change (D *ᵥ v.ofLp) 1 = _; simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, h1, norm_mul, norm_mul, mul_pow, mul_pow]
    have hm_nn : 0 ≤ min ‖a‖ ‖b‖ := le_min (norm_nonneg _) (norm_nonneg _)
    have hsq_le : (min ‖a‖ ‖b‖) ^ 2 ≤ D.minSingularValue ^ 2 := by
      rw [← hnorm_Dv, hDv_sq]
      have ha : (min ‖a‖ ‖b‖) ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ hm_nn (min_le_left _ _) 2
      have hb : (min ‖a‖ ‖b‖) ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ hm_nn (min_le_right _ _) 2
      calc (min ‖a‖ ‖b‖) ^ 2
          = (min ‖a‖ ‖b‖) ^ 2 * (‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2) := by rw [hv_sq, mul_one]
        _ = (min ‖a‖ ‖b‖) ^ 2 * ‖v.ofLp 0‖ ^ 2 + (min ‖a‖ ‖b‖) ^ 2 * ‖v.ofLp 1‖ ^ 2 := by ring
        _ ≤ ‖a‖ ^ 2 * ‖v.ofLp 0‖ ^ 2 + ‖b‖ ^ 2 * ‖v.ofLp 1‖ ^ 2 := by gcongr
    exact (sq_le_sq₀ hm_nn D.minSingularValue_nonneg).mp hsq_le

/-- Pointwise boundedness (`ass:bounded_ps`) holds globally for `counterexampleQMP` at EVERY
parameter $\nu \in \mathbb{R}$. -/
theorem counterexampleQMP_isBounded_svPseudospectrum (ν : Fin 1 → ℝ) :
    Bornology.IsBounded
      ((counterexampleQMP.atParam ν).svPseudospectrum counterexampleQMPWeights 1) := by
  let R := if ν 0 = 0 then (2 : ℝ) else max 2 (3 / |ν 0|)
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun z hz ↦ ?_
  rw [RectQuadraticMatrixPoly.mem_svPseudospectrum_iff, counterexampleQMP_eval,
    minSingularValue_diagonal_fin2, counterexampleQMPWeights_scalingFun, mul_one] at hz
  rw [mem_closedBall_zero_iff]
  dsimp only [R]
  split_ifs with hν
  · simp only [hν, Complex.ofReal_zero] at hz
    have h2 : ¬ ‖(0 : ℂ) * z - 2‖ ≤ 1 := by norm_num
    have h1 : ‖z + 1‖ ≤ 1 := (min_le_iff.mp hz).resolve_right h2
    calc ‖z‖ = ‖(z + 1) - 1‖ := by ring_nf
      _ ≤ ‖z + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by linarith [norm_one (α := ℂ)]
      _ = 2 := by norm_num
  · rcases min_le_iff.mp hz with h1 | h2
    · exact le_trans (by
        calc ‖z‖ = ‖(z + 1) - 1‖ := by ring_nf
          _ ≤ ‖z + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by linarith [norm_one (α := ℂ)]
          _ = 2 := by norm_num) (le_max_left _ _)
    · have hmul : |ν 0| * ‖z‖ ≤ 3 := by
        calc |ν 0| * ‖z‖ = ‖(ν 0 : ℂ) * z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ = ‖((ν 0 : ℂ) * z - 2) + 2‖ := by ring_nf
          _ ≤ ‖(ν 0 : ℂ) * z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 + 2 := by linarith [show ‖(2 : ℂ)‖ = 2 by norm_num]
          _ = 3 := by norm_num
      exact le_trans ((le_div_iff₀' (abs_pos.mpr hν)).mpr hmul) (le_max_right _ _)

/-- All point hypotheses of `thm:poly_psa_der` hold for `counterexampleQMP` at `ν₀ = 0`, `s₀ = 0`,
`μ₀ = 1` (with `det L_yy = 1`, `p_w(0) = 1 ≠ 0`, and `g_s(0; 0) = (1, 0) ≠ 0`). -/
theorem counterexampleQMP_isNonDegeneratePSAPoint :
    counterexampleQMP.toRect.IsNonDegeneratePSAPoint counterexampleQMPWeights 1 0 0 1 ∧
      counterexampleQMPWeights.scalingFun
        ‖((0 : Fin 2 → ℝ) 0 : ℂ) + ((0 : Fin 2 → ℝ) 1 : ℂ) * Complex.I‖ ≠ 0 ∧
      fderiv ℝ (fun s ↦ counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s)
        0 ≠ 0 := by
  have hgap0 : ∀ s : Fin 2 → ℝ, counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s =
      min (Real.sqrt ((s 0 + 1) ^ 2 + s 1 ^ 2)) 2 - 1 := by
    intro s
    rw [ParamQuadraticMatrixPoly.toRect_paramGap, counterexampleQMP.paramGap_def,
      RectQuadraticMatrixPoly.evalReal_def, counterexampleQMP_eval,
      minSingularValue_diagonal_fin2, counterexampleQMPWeights_scalingFun, mul_one]
    have h1 : ‖(s 0 : ℂ) + (s 1 : ℂ) * Complex.I + 1‖ = Real.sqrt ((s 0 + 1) ^ 2 + s 1 ^ 2) := by
      have heq : (s 0 : ℂ) + (s 1 : ℂ) * Complex.I + 1 =
          (((s 0 + 1 : ℝ) : ℂ) + (s 1 : ℂ) * Complex.I) := by push_cast; ring
      rw [heq, ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, sq]
    have h2 : ‖((0 : Fin 1 → ℝ) 0 : ℂ) * ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) - 2‖ = 2 := by
      norm_num
    rw [h1, h2]
  have hopt : counterexampleQMP.toRect.IsUniquePSAOptimizer counterexampleQMPWeights 1 0 0 := by
    rw [RectParamQuadraticMatrixPoly.isUniquePSAOptimizer_iff]
    refine ⟨by simp [hgap0], fun s hs ↦ ?_⟩
    rw [hgap0] at hs
    have hmin : min (Real.sqrt ((s 0 + 1) ^ 2 + s 1 ^ 2)) 2 ≤ 1 := by linarith
    have hrt : Real.sqrt ((s 0 + 1) ^ 2 + s 1 ^ 2) ≤ 1 :=
      (min_le_iff.mp hmin).resolve_right (by norm_num)
    have hsq : (s 0 + 1) ^ 2 + s 1 ^ 2 ≤ 1 := Real.sqrt_le_one.mp hrt
    have hs0_le : s 0 ≤ 0 := by nlinarith
    refine ⟨hs0_le, fun heq ↦ ?_⟩
    ext i; fin_cases i
    · exact heq
    · simp only [Pi.zero_apply] at heq ⊢
      rw [heq, zero_add, one_pow] at hsq
      have hs1_sq : s 1 ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.mp (le_antisymm hs1_sq (sq_nonneg _))
  have heval0 :
      (counterexampleQMP.toRect.atParam 0).evalReal 0 = Matrix.diagonal ![(1 : ℂ), -2] := by
    rw [ParamQuadraticMatrixPoly.toRect_atParam, RectQuadraticMatrixPoly.evalReal_def]
    simpa using counterexampleQMP_eval 0 0
  have hsimp : IsSimpleSingularValue ((counterexampleQMP.toRect.atParam 0).evalReal 0) (2 - 1) := by
    rw [heval0, isSimpleSingularValue_sub_one_iff (by omega), minSingularValue_diagonal_fin2]
    refine ⟨by norm_num, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    rw [← Matrix.l2_opNorm_eq_singularValues_zero]
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hnorm2 : ‖(Matrix.diagonal ![(1 : ℂ), -2]).toEuclideanLin e₁‖ = 2 := by
      have hvec : (Matrix.diagonal ![(1 : ℂ), -2]).toEuclideanLin e₁ = (-2 : ℂ) • e₁ := by
        ext k; fin_cases k <;> simp [e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hvec, norm_smul, he₁]; norm_num
    have hle : ‖(Matrix.diagonal ![(1 : ℂ), -2]).toEuclideanLin e₁‖ ≤
        ‖Matrix.diagonal ![(1 : ℂ), -2]‖ * ‖e₁‖ :=
      (Matrix.diagonal ![(1 : ℂ), -2]).l2_opNorm_mulVec e₁
    rw [he₁, mul_one, hnorm2] at hle
    have hmin12 : min ‖(1 : ℂ)‖ ‖(-2 : ℂ)‖ = 1 := by norm_num
    linarith
  let q₀ : (Fin 2 → ℝ) → ℝ := fun s ↦ (s 0 + 1) ^ 2 + s 1 ^ 2
  let c₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let c₁ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hq₀_fd : ∀ s : Fin 2 → ℝ, HasFDerivAt q₀ ((2 * (s 0 + 1)) • c₀ + (2 * s 1) • c₁) s := by
    intro s
    have h0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 + 1) c₀ s := c₀.hasFDerivAt.add_const 1
    have h1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) c₁ s := c₁.hasFDerivAt
    refine ((h0.pow 2).add (h1.pow 2)).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, c₀, c₁]
    ring
  have hev_ball : ∀ᶠ s in 𝓝 (0 : Fin 2 → ℝ),
      counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s = Real.sqrt (q₀ s) - 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    rw [Metric.mem_ball, dist_zero_right] at hs
    have h0 : |s 0| < 1 / 2 := (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm s 0).trans_lt hs)
    have h1 : |s 1| < 1 / 2 := (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm s 1).trans_lt hs)
    have hlt2 : Real.sqrt (q₀ s) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have h0b := abs_lt.mp h0; have h1b := abs_lt.mp h1
      dsimp [q₀]; nlinarith
    rw [hgap0, min_eq_left hlt2.le]
  have hfd_ball : ∀ᶠ s in 𝓝 (0 : Fin 2 → ℝ),
      fderiv ℝ (fun s' ↦ counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s') s =
        (2 * Real.sqrt (q₀ s))⁻¹ • ((2 * (s 0 + 1)) • c₀ + (2 * s 1) • c₁) := by
    filter_upwards [hev_ball, hev_ball.eventually_nhds,
      Metric.ball_mem_nhds (0 : Fin 2 → ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs _ hball
    rw [Metric.mem_ball, dist_zero_right] at hball
    have h0 := abs_lt.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm s 0).trans_lt hball)
    have hq_pos : 0 < q₀ s := by dsimp [q₀]; nlinarith [sq_nonneg (s 1)]
    have hfd_s : HasFDerivAt (fun x ↦ Real.sqrt (q₀ x) - 1)
        ((2 * Real.sqrt (q₀ s))⁻¹ • ((2 * (s 0 + 1)) • c₀ + (2 * s 1) • c₁)) s := by
      refine (((Real.hasDerivAt_sqrt hq_pos.ne').comp_hasFDerivAt s (hq₀_fd s)).sub_const
        1).congr_fderiv ?_
      simp [one_div]
    have hev_s : (fun s' ↦
        counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s') =ᶠ[𝓝 s]
        fun x ↦ Real.sqrt (q₀ x) - 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hball)] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hx0 := abs_lt.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 0).trans_lt hx)
      have hx1 := abs_lt.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 1).trans_lt hx)
      have hx_lt2 : Real.sqrt (q₀ x) < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; dsimp [q₀]; nlinarith
      rw [hgap0, min_eq_left hx_lt2.le]
    rw [hev_s.fderiv_eq, hfd_s.fderiv]
  have hfd0 :
      fderiv ℝ (fun s' ↦ counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s') 0 =
        c₀ := by
    have h0 := hfd_ball.self_of_nhds
    ext v; rw [h0]; simp [q₀, c₀]
  have hgs_ne :
      fderiv ℝ (fun s' ↦ counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s') 0 ≠
        0 := by
    rw [hfd0]; intro h
    have h0 : (1 : ℝ) = 0 := by
      simpa [c₀] using DFunLike.congr_fun h (Pi.single (0 : Fin 2) (1 : ℝ))
    exact one_ne_zero h0
  have hg_an0 :
      AnalyticAt ℝ (fun s' ↦ counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s')
        0 := by
    have hσ0 : 0 < ((counterexampleQMP.toRect.atParam 0).evalReal 0).minSingularValue := by
      rw [minSingularValue_eq_singularValues]; exact hsimp.pos
    exact (analyticAt_paramGap_rect counterexampleQMP.toRect counterexampleQMPWeights 1
      (by simp [counterexampleQMP]) 0 hσ0 hsimp (by simp)).fun_comp
      (analyticAt_const.prod analyticAt_id)
  have hkkt₀ :
      fderiv ℝ (counterexampleQMP.toRect.psaLagrangian counterexampleQMPWeights 1 0) (0, 1) =
        0 := by
    rw [fderiv_psaLagrangian_eq_zero_iff _ _ _ _ _ hg_an0.differentiableAt]
    refine ⟨by simp [hgap0], ?_, ?_⟩
    · simp [ParamQuadraticMatrixPoly.toRect_paramGap] at hfd0
      simp [partialDeriv_def, hfd0, c₀]
    · simp [ParamQuadraticMatrixPoly.toRect_paramGap] at hfd0
      simp [partialDeriv_def, hfd0, c₀]
  have hp0 :
      partialDeriv 0 (fun s' ↦ counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s')
        =ᶠ[𝓝 0] fun s ↦ (s 0 + 1) * (Real.sqrt (q₀ s))⁻¹ := by
    filter_upwards [hfd_ball] with s hs
    rw [partialDeriv_def, hs]
    simp only [smul_apply, add_apply, c₀, c₁, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
    ring
  have hp1 :
      partialDeriv 1 (fun s' ↦ counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s')
        =ᶠ[𝓝 0] fun s ↦ s 1 * (Real.sqrt (q₀ s))⁻¹ := by
    filter_upwards [hfd_ball] with s hs
    rw [partialDeriv_def, hs]
    simp only [smul_apply, add_apply, c₀, c₁, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul]
    ring
  have hrt_fd0 : HasFDerivAt (fun s : Fin 2 → ℝ ↦ Real.sqrt (q₀ s)) c₀ 0 := by
    have hq1 : q₀ 0 = 1 := by simp [q₀]
    refine ((Real.hasDerivAt_sqrt (by rw [hq1]; norm_num)).comp_hasFDerivAt 0
      (hq₀_fd 0)).congr_fderiv ?_
    ext v; simp [hq1]
  have hinv_rt0 : HasFDerivAt (fun s : Fin 2 → ℝ ↦ (Real.sqrt (q₀ s))⁻¹) (-c₀) 0 := by
    have hrt1 : Real.sqrt (q₀ 0) = 1 := by simp [q₀]
    refine ((hasDerivAt_inv (by rw [hrt1]; norm_num)).comp_hasFDerivAt 0 hrt_fd0).congr_fderiv ?_
    ext v; simp [hrt1]
  have hnum0 : HasFDerivAt (fun s : Fin 2 → ℝ ↦ s 0 + 1) c₀ 0 := c₀.hasFDerivAt.add_const 1
  have hnum1 : HasFDerivAt (fun s : Fin 2 → ℝ ↦ s 1) c₁ 0 := c₁.hasFDerivAt
  have h00 : partialDeriv 0 (fun s ↦ partialDeriv 0
      (fun s' ↦ counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s') s) 0 = 0 := by
    rw [partialDeriv_def, hp0.fderiv_eq]
    have hdiv := hnum0.fun_mul hinv_rt0
    rw [hdiv.fderiv]; simp [q₀, c₀]
  have h01 : partialDeriv 0 (fun s ↦ partialDeriv 1
      (fun s' ↦ counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s') s) 0 = 0 := by
    rw [partialDeriv_def, hp1.fderiv_eq]
    have hdiv := hnum1.fun_mul hinv_rt0
    rw [hdiv.fderiv]; simp [q₀, c₁]
  have h10 : partialDeriv 1 (fun s ↦ partialDeriv 0
      (fun s' ↦ counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s') s) 0 = 0 := by
    rw [partialDeriv_def, hp0.fderiv_eq]
    have hdiv := hnum0.fun_mul hinv_rt0
    rw [hdiv.fderiv]; simp [q₀, c₀]
  have h11 : partialDeriv 1 (fun s ↦ partialDeriv 1
      (fun s' ↦ counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s') s) 0 = 1 := by
    rw [partialDeriv_def, hp1.fderiv_eq]
    have hdiv := hnum1.fun_mul hinv_rt0
    rw [hdiv.fderiv]; simp [q₀, c₁]
  have hhess : (fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦
      fderiv ℝ (counterexampleQMP.toRect.psaLagrangian counterexampleQMPWeights 1 0) y)
      (0, 1)).IsInvertible := by
    rw [isInvertible_fderiv_psaLagrangian_iff_isUnit_psaBlockHessian _ _ _ _ _ hg_an0,
      Matrix.isUnit_iff_isUnit_det]
    let e3 : Fin 3 ≃ Fin 2 ⊕ Fin 1 := (finSumFinEquiv (m := 2) (n := 1)).symm
    let B : Matrix (Fin 3) (Fin 3) ℝ :=
      (psaBlockHessian 1
        (Matrix.of fun i j : Fin 2 ↦ partialDeriv i (fun s ↦
          partialDeriv j (fun s' ↦
            counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s') s) 0)
        (fun i : Fin 2 ↦
          partialDeriv i (fun s' ↦
            counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s') 0)).submatrix e3 e3
    have he0 : e3 0 = Sum.inl 0 := rfl
    have he1 : e3 1 = Sum.inl 1 := rfl
    have he2 : e3 2 = Sum.inr 0 := rfl
    have hdetB : B.det = 1 := by
      rw [Matrix.det_fin_three]
      have h00' : B 0 0 = 0 := by
        simp only [B, Matrix.submatrix_apply, he0, psaBlockHessian_apply_inl_inl,
          Matrix.of_apply, h00, mul_zero]
      have h01' : B 0 1 = 0 := by
        simp only [B, Matrix.submatrix_apply, he0, he1, psaBlockHessian_apply_inl_inl,
          Matrix.of_apply, h01, mul_zero]
      have h02' : B 0 2 = -1 := by
        simp only [B, Matrix.submatrix_apply, he0, he2, psaBlockHessian_apply_inl_inr,
          partialDeriv_def, hfd0, c₀, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
      have h10' : B 1 0 = 0 := by
        simp only [B, Matrix.submatrix_apply, he1, he0, psaBlockHessian_apply_inl_inl,
          Matrix.of_apply, h10, mul_zero]
      have h11' : B 1 1 = -1 := by
        simp only [B, Matrix.submatrix_apply, he1, psaBlockHessian_apply_inl_inl,
          Matrix.of_apply, h11, mul_one]
      have h12' : B 1 2 = 0 := by
        simp only [B, Matrix.submatrix_apply, he1, he2, psaBlockHessian_apply_inl_inr,
          partialDeriv_def, hfd0, c₀, ContinuousLinearMap.proj_apply,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), neg_zero]
      have h20' : B 2 0 = -1 := by
        simp only [B, Matrix.submatrix_apply, he2, he0, psaBlockHessian_apply_inr_inl,
          partialDeriv_def, hfd0, c₀, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
      have h21' : B 2 1 = 0 := by
        simp only [B, Matrix.submatrix_apply, he2, he1, psaBlockHessian_apply_inr_inl,
          partialDeriv_def, hfd0, c₀, ContinuousLinearMap.proj_apply,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), neg_zero]
      have h22' : B 2 2 = 0 := by
        simp only [B, Matrix.submatrix_apply, he2, psaBlockHessian_apply_inr_inr]
      rw [h00', h01', h02', h10', h11', h12', h20', h21', h22']; norm_num
    have hdet_eq :
        (psaBlockHessian 1
          (Matrix.of fun i j : Fin 2 ↦ partialDeriv i (fun s ↦
            partialDeriv j (fun s' ↦
              counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s') s) 0)
          (fun i : Fin 2 ↦
            partialDeriv i (fun s' ↦
              counterexampleQMP.toRect.paramGap counterexampleQMPWeights 1 0 s') 0)).det = 1 := by
      rw [← Matrix.det_submatrix_equiv_self e3]; exact hdetB
    rw [hdet_eq]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨(RectParamQuadraticMatrixPoly.isNonDegeneratePSAPoint_iff _ _ _ _ _ _).mpr
      ⟨hopt, hsimp, hkkt₀, hhess⟩, by simp, hgs_ne⟩

/-- Lower bound $\alpha_1(P(\cdot; \nu)) \ge 3 / \nu$ for every $\nu > 0$
on `counterexampleQMP`. -/
theorem counterexampleQMP_abscissa_lower_bound {ν : Fin 1 → ℝ} (hν₀ : 0 < ν 0) :
    3 / ν 0 ≤ (counterexampleQMP.atParam ν).pseudospectralAbscissa counterexampleQMPWeights 1 := by
  let z : ℂ := ((3 / ν 0 : ℝ) : ℂ)
  have hz_mem : z ∈ (counterexampleQMP.atParam ν).svPseudospectrum counterexampleQMPWeights 1 := by
    rw [RectQuadraticMatrixPoly.mem_svPseudospectrum_iff, counterexampleQMP_eval,
      minSingularValue_diagonal_fin2, counterexampleQMPWeights_scalingFun, mul_one]
    have h2 : (ν 0 : ℂ) * z - 2 = 1 := by
      dsimp [z]; push_cast; field_simp [hν₀.ne']; ring
    rw [h2, norm_one]
    exact min_le_right _ _
  have hbdd_re : BddAbove (Complex.re ''
      (counterexampleQMP.atParam ν).svPseudospectrum counterexampleQMPWeights 1) :=
    ((Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨(counterexampleQMP.atParam ν).isClosed_svPseudospectrum _ _,
        counterexampleQMP_isBounded_svPseudospectrum ν⟩).image
      Complex.continuous_re).bddAbove
  rw [RectQuadraticMatrixPoly.pseudospectralAbscissa_def]
  exact le_csSup hbdd_re ⟨z, hz_mem, rfl⟩

/-- Failure of continuity of $\nu \mapsto \alpha_1(P(\cdot; \nu))$ at $\nu_0 = 0$ without local
uniform boundedness. -/
theorem counterexampleQMP_not_continuousAt_abscissa :
    ¬ ContinuousAt (fun ν : Fin 1 → ℝ ↦
      (counterexampleQMP.atParam ν).pseudospectralAbscissa counterexampleQMPWeights 1) 0 := by
  intro hcont
  have hopt0 : counterexampleQMP.toRect.IsUniquePSAOptimizer counterexampleQMPWeights 1 0 0 :=
    ((RectParamQuadraticMatrixPoly.isNonDegeneratePSAPoint_iff _ _ _ _ _ _).mp
      counterexampleQMP_isNonDegeneratePSAPoint.1).1
  have habs0 :
      (counterexampleQMP.atParam 0).pseudospectralAbscissa counterexampleQMPWeights 1 = 0 := by
    simpa only [ParamQuadraticMatrixPoly.toRect_atParam, Pi.zero_apply] using
      hopt0.pseudospectralAbscissa_eq
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let t := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  let ν : Fin 1 → ℝ := fun _ ↦ t
  have hdist : dist ν 0 < δ := by
    rw [dist_zero_right, pi_norm_lt_iff hδ_pos]
    intro i; fin_cases i
    rw [show ν 0 = t from rfl, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hlt1 := hδ hdist
  have hlow := counterexampleQMP_abscissa_lower_bound (ν := ν) ht_pos
  rw [habs0, Real.dist_eq, sub_zero, abs_of_nonneg
    ((by positivity : (0 : ℝ) ≤ 3 / ν 0).trans hlow)] at hlt1
  have hge6 : (6 : ℝ) ≤ 3 / ν 0 := by
    change 6 ≤ 3 / t
    rw [le_div_iff₀ ht_pos]
    linarith [show t ≤ 1 / 2 from min_le_right _ _]
  linarith

/-- Failure of real-analyticity of $\nu \mapsto \alpha_1(P(\cdot; \nu))$ at $\nu_0 = 0$. -/
theorem counterexampleQMP_not_analyticAt_abscissa :
    ¬ AnalyticAt ℝ (fun ν : Fin 1 → ℝ ↦
      (counterexampleQMP.atParam ν).pseudospectralAbscissa counterexampleQMPWeights 1) 0 :=
  fun h ↦ counterexampleQMP_not_continuousAt_abscissa h.continuousAt


end AutoBoundednessAndCounterexample

/-! ### 6. Remarks 1 and 2: Matrix Pencils and Hermitian Upper-Half-Plane Restriction -/

section Remarks

/-- Standard matrix pseudospectrum gap
$h(s; \nu) := \sigma_{\min}(A(\nu) - (s_0 + i s_1) I) - \epsilon$ (Remark 1). -/
def matrixPencilGap {n d : ℕ} (A : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (ε : ℝ)
    (s : Fin 2 → ℝ) (ν : Fin d → ℝ) : ℝ :=
  (A ν - ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)).minSingularValue - ε

theorem matrixPencilGap_def {n d : ℕ} (A : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (ε : ℝ)
    (s : Fin 2 → ℝ) (ν : Fin d → ℝ) :
    matrixPencilGap A ε s ν =
      (A ν - ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) •
        (1 : Matrix (Fin n) (Fin n) ℂ)).minSingularValue - ε := by rfl

@[simp] theorem matrixPencilGap_apply {n d : ℕ} (A : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (ε : ℝ) (s : Fin 2 → ℝ) (ν : Fin d → ℝ) :
    matrixPencilGap A ε s ν =
      (A ν - ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) •
        (1 : Matrix (Fin n) (Fin n) ℂ)).minSingularValue - ε := by rfl

private theorem hasFDerivAt_matrixPencil {n : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℂ) (s₀ : Fin 2 → ℝ) :
    let c0 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight (1 : ℂ)
    let c1 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight Complex.I
    let sm1 :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (1 : Matrix (Fin n) (Fin n) ℂ)).restrictScalars ℝ
    HasFDerivAt (fun s : Fin 2 → ℝ ↦
        A₀ - ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ))
      (-sm1.comp (c0 + c1)) s₀ := by
  intro c0 c1 sm1
  have hz : HasFDerivAt (fun s : Fin 2 → ℝ ↦ (s 0 : ℂ) + (s 1 : ℂ) * Complex.I) (c0 + c1) s₀ := by
    convert c0.hasFDerivAt.add c1.hasFDerivAt using 1
    ext s; simp [c0, c1, Complex.real_smul]
  exact ((hasFDerivAt_const A₀ s₀).fun_sub (sm1.hasFDerivAt.comp s₀ hz)).congr_fderiv
    (by ext ds; simp)

private theorem analyticAt_matrixPencil {n : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℂ) (s₀ : Fin 2 → ℝ) :
    AnalyticAt ℝ (fun s : Fin 2 → ℝ ↦
      A₀ - ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)) s₀ := by
  let c0 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight (1 : ℂ)
  let c1 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight Complex.I
  let sm1 :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (1 : Matrix (Fin n) (Fin n) ℂ)).restrictScalars ℝ
  have hlin : AnalyticAt ℝ (fun s : Fin 2 → ℝ ↦ (s 0 : ℂ) + (s 1 : ℂ) * Complex.I) s₀ :=
    ((c0 + c1).analyticAt s₀).congr (Eventually.of_forall fun s ↦ by
      simp [c0, c1, Complex.real_smul])
  exact (analyticAt_const (v := A₀)).fun_sub ((sm1.analyticAt _).fun_comp hlin)

/-- **Remark 1 (`s₀`-derivative)**:
$\partial_{s_0} h(s_0; \nu_0) = -\mathrm{Re}\langle u, v \rangle$. -/
theorem partialDeriv_matrixPencilGap_s_zero {n d : ℕ}
    (A : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) (ν₀ : Fin d → ℝ) (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < (A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).minSingularValue)
    (hsimp : IsSimpleSingularValue (A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1) (n - 1))
    {u v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : (A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).toEuclideanLin v =
      ((A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).minSingularValue : ℂ) • u)
    (hAadju : (A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).toEuclideanLin.adjoint u =
      ((A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).minSingularValue : ℂ) • v) :
    partialDeriv 0 (fun s ↦ matrixPencilGap A ε s ν₀) s₀ = -Complex.re ⟪u, v⟫_ℂ := by
  let B := fun s : Fin 2 → ℝ ↦
    A ν₀ - ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hσ_an : AnalyticAt ℝ (fun s ↦ (B s).minSingularValue) s₀ :=
    (analyticAt_singularValues_of_isSimple (analyticAt_matrixPencil (A ν₀) s₀)
      (by simpa [B, minSingularValue_eq_singularValues] using hσ_pos) hsimp).congr
      (Eventually.of_forall fun s ↦ (minSingularValue_eq_singularValues _).symm)
  have h0 : partialDeriv 0 B s₀ = -(1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [partialDeriv_def, (hasFDerivAt_matrixPencil (A ν₀) s₀).fderiv]
    ext i j; simp [Matrix.one_apply]
  have hsub : (fun s ↦ matrixPencilGap A ε s ν₀) = fun s ↦ (B s).minSingularValue - ε := rfl
  rw [hsub, partialDeriv_sub hσ_an.differentiableAt (differentiableAt_const ε),
    show partialDeriv 0 (fun _ : Fin 2 → ℝ ↦ ε) s₀ = 0 from by simp [partialDeriv_def], sub_zero]
  simp_rw [minSingularValue_eq_singularValues] at hσ_pos hAv hAadju ⊢
  rw [partialDeriv_singularValues_eq (analyticAt_matrixPencil (A ν₀) s₀)
    hσ_pos hsimp hv hAv hAadju 0, h0]
  have hlin : (-(1 : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin v = -v := by
    ext i; change (-(1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v.ofLp) i = -v.ofLp i
    simp [Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hlin, inner_neg_right, Complex.neg_re]

/-- **Remark 1 (`s₁`-derivative)**:
$\partial_{s_1} h(s_0; \nu_0) = \mathrm{Im}\langle u, v \rangle$. -/
theorem partialDeriv_matrixPencilGap_s_one {n d : ℕ}
    (A : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) (ν₀ : Fin d → ℝ) (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < (A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).minSingularValue)
    (hsimp : IsSimpleSingularValue (A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1) (n - 1))
    {u v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : (A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).toEuclideanLin v =
      ((A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).minSingularValue : ℂ) • u)
    (hAadju : (A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).toEuclideanLin.adjoint u =
      ((A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).minSingularValue : ℂ) • v) :
    partialDeriv 1 (fun s ↦ matrixPencilGap A ε s ν₀) s₀ = Complex.im ⟪u, v⟫_ℂ := by
  let B := fun s : Fin 2 → ℝ ↦
    A ν₀ - ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hσ_an : AnalyticAt ℝ (fun s ↦ (B s).minSingularValue) s₀ :=
    (analyticAt_singularValues_of_isSimple (analyticAt_matrixPencil (A ν₀) s₀)
      (by simpa [B, minSingularValue_eq_singularValues] using hσ_pos) hsimp).congr
      (Eventually.of_forall fun s ↦ (minSingularValue_eq_singularValues _).symm)
  have h1 : partialDeriv 1 B s₀ = -(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [partialDeriv_def, (hasFDerivAt_matrixPencil (A ν₀) s₀).fderiv]
    ext i j; simp [Matrix.one_apply]
  have hsub : (fun s ↦ matrixPencilGap A ε s ν₀) = fun s ↦ (B s).minSingularValue - ε := rfl
  rw [hsub, partialDeriv_sub hσ_an.differentiableAt (differentiableAt_const ε),
    show partialDeriv 1 (fun _ : Fin 2 → ℝ ↦ ε) s₀ = 0 from by simp [partialDeriv_def], sub_zero]
  simp_rw [minSingularValue_eq_singularValues] at hσ_pos hAv hAadju ⊢
  rw [partialDeriv_singularValues_eq (analyticAt_matrixPencil (A ν₀) s₀)
    hσ_pos hsimp hv hAv hAadju 1, h1]
  have hlin :
      (-(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin v = -Complex.I • v := by
    ext i
    change (-(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v.ofLp) i = (-Complex.I * v.ofLp i)
    simp [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hlin, inner_smul_right]
  simp [Complex.mul_re]

/-- **Remark 1 (non-vanishing gradient)**:
$h_s(s_0; \nu_0) \neq 0 \iff \langle u, v \rangle \neq 0$. -/
theorem fderiv_matrixPencilGap_ne_zero_iff {n d : ℕ}
    (A : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) (ν₀ : Fin d → ℝ) (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < (A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).minSingularValue)
    (hsimp : IsSimpleSingularValue (A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1) (n - 1))
    {u v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : (A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).toEuclideanLin v =
      ((A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).minSingularValue : ℂ) • u)
    (hAadju : (A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).toEuclideanLin.adjoint u =
      ((A ν₀ - ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • 1).minSingularValue : ℂ) • v) :
    fderiv ℝ (fun s ↦ matrixPencilGap A ε s ν₀) s₀ ≠ 0 ↔ ⟪u, v⟫_ℂ ≠ 0 := by
  have hd0 := partialDeriv_matrixPencilGap_s_zero A ε ν₀ s₀ hσ_pos hsimp hv hAv hAadju
  have hd1 := partialDeriv_matrixPencilGap_s_one A ε ν₀ s₀ hσ_pos hsimp hv hAv hAadju
  constructor
  · intro hne huv
    apply hne
    ext ds
    conv_lhs => rw [fin2_vec_decomp ds]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← partialDeriv_def,
      ← partialDeriv_def, hd0, hd1, huv]
    simp
  · intro huv hfd
    apply huv
    apply Complex.ext
    · have := DFunLike.congr_fun hfd (Pi.single 0 1)
      rw [← partialDeriv_def, hd0, zero_apply] at this
      rw [Complex.zero_re]; linarith
    · have := DFunLike.congr_fun hfd (Pi.single 1 1)
      rw [← partialDeriv_def, hd1, zero_apply] at this
      simpa using this

/-- **Remark 2 (Hermitian upper-half-plane variational formula)**: for a Hermitian QMP $P$,
$\alpha_\epsilon(P)$ equals the supremum of $s_0$ over $s_1 \ge 0$ with $g(s) \le 0$. -/
theorem QuadraticMatrixPoly.IsHermitian.pseudospectralAbscissa_eq_sSup_upperHalf {n : ℕ}
    {P : QuadraticMatrixPoly n} (hP : P.IsHermitian) (w : PerturbWeights) (ε : ℝ) :
    P.pseudospectralAbscissa w ε =
      sSup { r : ℝ | ∃ s : Fin 2 → ℝ, 0 ≤ s 1 ∧
        P.pseudospectrumGap w ε ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ≤ 0 ∧ r = s 0 } := by
  rw [P.pseudospectralAbscissa_eq_sSup_paramGap w ε]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨s, _, hs, hsr⟩ ↦ ⟨s, hs, hsr⟩⟩
  rintro ⟨s, hs, rfl⟩
  by_cases hs1 : 0 ≤ s 1
  · exact ⟨s, hs1, hs, rfl⟩
  · refine ⟨![s 0, -s 1], by simp; linarith, ?_, rfl⟩
    have hconj : ((![s 0, -s 1] 0 : ℂ) + (![s 0, -s 1] 1 : ℂ) * Complex.I) =
        starRingEnd ℂ ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) := by
      simp
    rw [hconj, ← P.mem_svPseudospectrum_iff_gap_nonpos, hP.conj_mem_svPseudospectrum_iff,
      P.mem_svPseudospectrum_iff_gap_nonpos]
    exact hs

/-- Uniqueness of the upper-half-plane optimizer ($s_1 \ge 0$) of (`eq:psa_opt`)
at $\nu$ (Remark 2). -/
def RectParamQuadraticMatrixPoly.IsUniqueUpperHalfOptimizer {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) : Prop :=
  0 ≤ s₀ 1 ∧ P.paramGap w ε ν s₀ ≤ 0 ∧
    ∀ s : Fin 2 → ℝ, 0 ≤ s 1 → P.paramGap w ε ν s ≤ 0 → s 0 ≤ s₀ 0 ∧ (s 0 = s₀ 0 → s = s₀)

theorem RectParamQuadraticMatrixPoly.isUniqueUpperHalfOptimizer_def {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) :
    P.IsUniqueUpperHalfOptimizer w ε ν s₀ = (0 ≤ s₀ 1 ∧ P.paramGap w ε ν s₀ ≤ 0 ∧
      ∀ s : Fin 2 → ℝ, 0 ≤ s 1 → P.paramGap w ε ν s ≤ 0 → s 0 ≤ s₀ 0 ∧ (s 0 = s₀ 0 → s = s₀)) := by
  rfl

@[simp] theorem RectParamQuadraticMatrixPoly.isUniqueUpperHalfOptimizer_iff {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) :
    P.IsUniqueUpperHalfOptimizer w ε ν s₀ ↔ (0 ≤ s₀ 1 ∧ P.paramGap w ε ν s₀ ≤ 0 ∧
      ∀ s : Fin 2 → ℝ, 0 ≤ s 1 → P.paramGap w ε ν s ≤ 0 →
        s 0 ≤ s₀ 0 ∧ (s 0 = s₀ 0 → s = s₀)) := by rfl

/-- Upper-half-plane non-degeneracy of $(\nu, s_0, \mu_0)$ for a Hermitian QMP (Remark 2). -/
def RectParamQuadraticMatrixPoly.IsNonDegenerateUpperHalfPSAPoint {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) (μ₀ : ℝ) : Prop :=
  P.IsUniqueUpperHalfOptimizer w ε ν s₀ ∧
    IsSimpleSingularValue ((P.atParam ν).evalReal s₀) (n - 1) ∧
    fderiv ℝ (P.psaLagrangian w ε ν) (s₀, μ₀) = 0 ∧
    (fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (P.psaLagrangian w ε ν) y)
      (s₀, μ₀)).IsInvertible

theorem RectParamQuadraticMatrixPoly.isNonDegenerateUpperHalfPSAPoint_def {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) (μ₀ : ℝ) :
    P.IsNonDegenerateUpperHalfPSAPoint w ε ν s₀ μ₀ = (P.IsUniqueUpperHalfOptimizer w ε ν s₀ ∧
      IsSimpleSingularValue ((P.atParam ν).evalReal s₀) (n - 1) ∧
      fderiv ℝ (P.psaLagrangian w ε ν) (s₀, μ₀) = 0 ∧
      (fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (P.psaLagrangian w ε ν) y)
        (s₀, μ₀)).IsInvertible) := by rfl

@[simp]
theorem RectParamQuadraticMatrixPoly.isNonDegenerateUpperHalfPSAPoint_iff {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) (μ₀ : ℝ) :
    P.IsNonDegenerateUpperHalfPSAPoint w ε ν s₀ μ₀ ↔ (P.IsUniqueUpperHalfOptimizer w ε ν s₀ ∧
      IsSimpleSingularValue ((P.atParam ν).evalReal s₀) (n - 1) ∧
      fderiv ℝ (P.psaLagrangian w ε ν) (s₀, μ₀) = 0 ∧
      (fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (P.psaLagrangian w ε ν) y)
        (s₀, μ₀)).IsInvertible) := by rfl

/-- For a Hermitian QMP, if the unique upper-half-plane optimizer lies on the real axis
(`s₀ 1 = 0`), then it is automatically the unique global optimizer on all of $\mathbb{R}^2$. -/
theorem isUniquePSAOptimizer_of_isHermitian_of_isUniqueUpperHalfOptimizer_zero
    {n d sm sc sk : ℕ} {P : ParamQuadraticMatrixPoly n d sm sc sk}
    {w : PerturbWeights} {ε : ℝ} {ν : Fin d → ℝ} {s₀ : Fin 2 → ℝ}
    (hHerm : (P.atParam ν).IsHermitian)
    (hopt : P.toRect.IsUniqueUpperHalfOptimizer w ε ν s₀) (hs₀1 : s₀ 1 = 0) :
    P.toRect.IsUniquePSAOptimizer w ε ν s₀ := by
  rw [RectParamQuadraticMatrixPoly.isUniquePSAOptimizer_iff]
  refine ⟨hopt.2.1, fun s hs ↦ ?_⟩
  by_cases hs1 : 0 ≤ s 1
  · exact hopt.2.2 s hs1 hs
  · let s' : Fin 2 → ℝ := ![s 0, -s 1]
    have hs'1 : 0 ≤ s' 1 := by simp [s']; linarith
    have hs'_gap : P.toRect.paramGap w ε ν s' ≤ 0 := by
      rw [P.toRect.paramGap_eq_pseudospectrumGap,
        ParamQuadraticMatrixPoly.toRect_atParam,
        ← RectQuadraticMatrixPoly.mem_svPseudospectrum_iff_gap_nonpos]
      have hconj : ((s' 0 : ℂ) + (s' 1 : ℂ) * Complex.I) =
          starRingEnd ℂ ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) := by
        simp [s']
      rw [hconj, hHerm.conj_mem_svPseudospectrum_iff,
        RectQuadraticMatrixPoly.mem_svPseudospectrum_iff_gap_nonpos,
        ← ParamQuadraticMatrixPoly.toRect_atParam,
        ← P.toRect.paramGap_eq_pseudospectrumGap]
      exact hs
    obtain ⟨hle, heq_imp⟩ := hopt.2.2 s' hs'1 hs'_gap
    refine ⟨hle, fun heq ↦ ?_⟩
    have hs'_eq := heq_imp heq
    have h1 := congrFun hs'_eq 1
    simp only [s', Matrix.cons_val_one, Matrix.cons_val_zero, hs₀1] at h1
    linarith

/-- **Remark 2 (Theorem 2.4 under Hermitian upper-half-plane non-degeneracy)**: for a Hermitian
parameter-dependent QMP, Theorem 2.4 holds under `IsNonDegenerateUpperHalfPSAPoint`, both when
`0 < s₀ 1` (interior upper-half-plane optimum) and when `s₀ 1 = 0` (real-axis optimum). -/
theorem poly_psa_der_hermitian_upperHalf {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (w : PerturbWeights) {ε : ℝ}
    {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain) (hHerm : ∀ ν ∈ P.domain, (P.atParam ν).IsHermitian)
    {s₀ : Fin 2 → ℝ} {μ₀ : ℝ}
    (hbdd : ∃ U ∈ 𝓝 ν₀, ∃ R : ℝ,
      ∀ ν ∈ U, ∀ z ∈ (P.atParam ν).svPseudospectrum w ε, ‖z‖ ≤ R)
    (hnd : P.toRect.IsNonDegenerateUpperHalfPSAPoint w ε ν₀ s₀ μ₀)
    (hpw : w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖ ≠ 0)
    (hgs : fderiv ℝ (fun s ↦ P.paramGap w ε ν₀ s) s₀ ≠ 0)
    {u v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) :
    AnalyticAt ℝ (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) ν₀ ∧
      μ₀ = 1 / (Complex.re ⟪u, ((P.atParam ν₀).derivEval
          ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin v⟫_ℂ -
        ε * ((2 * w.wm ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ 0 /
          w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖)) ∧
      ∀ j : Fin d, partialDeriv j (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) ν₀ =
        -μ₀ * Complex.re ⟪u,
          (partialDeriv j (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀).toEuclideanLin v⟫_ℂ := by
  obtain ⟨hopt_uh, hsimp, hkkt₀, hhess⟩ := hnd
  have hν₀' : ν₀ ∈ P.toRect.domain := P.toRect_domain.symm ▸ hν₀
  have hbdd' : ∃ U ∈ 𝓝 ν₀, ∃ R : ℝ,
      ∀ ν ∈ U, ∀ z ∈ (P.toRect.atParam ν).svPseudospectrum w ε, ‖z‖ ≤ R := by
    simpa only [ParamQuadraticMatrixPoly.toRect_atParam] using hbdd
  have hgs' : fderiv ℝ (fun s ↦ P.toRect.paramGap w ε ν₀ s) s₀ ≠ 0 := by
    simpa only [ParamQuadraticMatrixPoly.toRect_paramGap] using hgs
  have hAv' : ((P.toRect.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.toRect.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u := by
    simpa only [ParamQuadraticMatrixPoly.toRect_atParam] using hAv
  have hAadju' : ((P.toRect.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.toRect.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v := by
    simpa only [ParamQuadraticMatrixPoly.toRect_atParam] using hAadju
  rcases eq_or_lt_of_le hopt_uh.1 with hs₀1_zero | hs₀1_pos
  · simpa only [ParamQuadraticMatrixPoly.toRect_atParam] using
      poly_psa_der P.toRect w hν₀' hbdd'
        ((P.toRect.isNonDegeneratePSAPoint_iff _ _ _ _ _).mpr
          ⟨isUniquePSAOptimizer_of_isHermitian_of_isUniqueUpperHalfOptimizer_zero
            (hHerm ν₀ hν₀) hopt_uh hs₀1_zero.symm, hsimp, hkkt₀, hhess⟩)
        hpw hgs' hv hAv' hAadju'
  · have hσ_pos : 0 < ((P.toRect.atParam ν₀).evalReal s₀).minSingularValue := by
      rw [minSingularValue_eq_singularValues]; exact hsimp.pos
    have hpw_rt : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0 := by
      rwa [← norm_real_add_mul_I]
    have hg_an := (analyticAt_paramGap_rect P.toRect w ε hν₀' s₀ hσ_pos hsimp hpw_rt).fun_comp
      (analyticAt_const.prod analyticAt_id)
    obtain ⟨vdir, hvdir⟩ := exists_feasible_descent_dir P.toRect w ε ν₀ hopt_uh.2.1
      hg_an.differentiableAt hgs'
    let S : Set (Fin 2 → ℝ) := { s : Fin 2 → ℝ | 0 ≤ s 1 }
    have hS_closed : IsClosed S := isClosed_le continuous_const (continuous_apply 1)
    have hval_eq : ∀ᶠ ν in 𝓝 ν₀,
        sSup { r : ℝ | ∃ s ∈ S, P.toRect.paramGap w ε ν s ≤ 0 ∧ r = s 0 } =
          (P.toRect.atParam ν).pseudospectralAbscissa w ε := by
      filter_upwards [P.isOpen_domain.mem_nhds hν₀] with ν hν
      rw [ParamQuadraticMatrixPoly.toRect_atParam,
        QuadraticMatrixPoly.IsHermitian.pseudospectralAbscissa_eq_sSup_upperHalf (hHerm ν hν) w ε]
      simp_rw [P.toRect.paramGap_eq_pseudospectrumGap w ε ν,
        ParamQuadraticMatrixPoly.toRect_atParam]
      rfl
    have happrox : ∀ δ > 0, ∃ s₁ ∈ S, ‖s₁ - s₀‖ < δ ∧ P.toRect.paramGap w ε ν₀ s₁ < 0 := by
      intro δ hδ
      obtain ⟨t, _, _, htv, hg_neg⟩ := hvdir (min δ (s₀ 1 / 2)) (lt_min hδ (half_pos hs₀1_pos))
      have hmemS : s₀ + t • vdir ∈ S := by
        have h1 : |(t • vdir) 1| < s₀ 1 / 2 := by
          simpa [Real.norm_eq_abs] using
            (norm_le_pi_norm (t • vdir) 1).trans_lt (htv.trans_le (min_le_right _ _))
        have := (abs_lt.mp h1).1
        change 0 ≤ s₀ 1 + (t • vdir) 1
        linarith
      exact ⟨s₀ + t • vdir, hmemS,
        by simpa [add_sub_cancel_left] using htv.trans_le (min_le_left _ _), hg_neg⟩
    have hsel : ∀ U_s ∈ 𝓝 s₀, ∀ᶠ ν in 𝓝 ν₀, ∃ s ∈ U_s, P.toRect.paramGap w ε ν s ≤ 0 ∧
        IsLocalMaxOn (fun s' : Fin 2 → ℝ ↦ s' 0) { s' | P.toRect.paramGap w ε ν s' ≤ 0 } s ∧
        s 0 = (P.toRect.atParam ν).pseudospectralAbscissa w ε := by
      intro U_s hU_s
      let U_open := U_s ∩ { s : Fin 2 → ℝ | 0 < s 1 }
      have hU_open : U_open ∈ 𝓝 s₀ :=
        Filter.inter_mem hU_s ((isOpen_lt continuous_const (continuous_apply 1)).mem_nhds hs₀1_pos)
      have hcl := exists_local_selection_on_closed P.toRect w ε hν₀' hS_closed hbdd'
        hopt_uh.2.2 happrox hval_eq U_open hU_open
      filter_upwards [hcl] with ν ⟨s, ⟨_, hsU, hs1_pos⟩, hfeas_s, hmax_s, habs_s⟩
      refine ⟨s, hsU, hfeas_s, ?_, habs_s⟩
      have hnhds : { s' : Fin 2 → ℝ | 0 < s' 1 } ∈ 𝓝 s :=
        (isOpen_lt continuous_const (continuous_apply 1)).mem_nhds hs1_pos
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
      filter_upwards [hnhds] with s' hs'_pos hs'_gap
      exact hmax_s s' hs'_pos.le hs'_gap
    obtain ⟨han, hder⟩ := analyticAt_abscissa_of_localSelection P.toRect w ε hν₀' hsimp hkkt₀ hhess
      hpw hgs' hsel
    obtain ⟨_, _, _, hμ₀_eq, _⟩ :=
      kkt_stationarity_imp_equations P.toRect w ε ν₀ hg_an.differentiableAt hkkt₀
    simp only [ParamQuadraticMatrixPoly.toRect_atParam] at han hder
    refine ⟨han, ?_, fun j ↦ ?_⟩
    · rw [hμ₀_eq, P.toRect.psaMultiplier_apply, one_div,
        partialDeriv_paramGap_s_zero_rect P.toRect w ε ν₀ s₀ hσ_pos hsimp hpw_rt hv hAv' hAadju',
        norm_real_add_mul_I, ParamQuadraticMatrixPoly.toRect_atParam]
    · rw [hder j,
        partialDeriv_paramGap_param_rect P.toRect w ε hν₀' s₀ hσ_pos hsimp hv hAv' hAadju' j]
      simp_rw [ParamQuadraticMatrixPoly.toRect_atParam]

end Remarks

end Papers.arxiv_2409_04297
