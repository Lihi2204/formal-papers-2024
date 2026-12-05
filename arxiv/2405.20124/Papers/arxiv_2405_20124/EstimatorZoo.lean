module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v1),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20124.EstimatorProperties
public import Papers.arxiv_2405_20124.EstimatorZooTable
public import Papers.arxiv_2405_20124.GaussianFisherRao
public import Papers.arxiv_2405_20124.GaussianKLWasserstein
public import Papers.arxiv_2405_20124.MinimaxVerification

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Distributionally Robust Covariance Estimators (KL, Wasserstein, Fisher–Rao)

This module synthesizes the explicit distributionally robust covariance shrinkage estimators of
Section 4 (`arXiv:2405.20124v1`) and connects them to the unconditional Theorem 1 / Table 2
framework under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Unconditional Table 2 identification (`eigenvalueMap_genDiv_eq_tableAEigMap`) and unconditional
   structured-divergence instantiations of Theorem 1 (`thm_general_CSE_structured`,
   `thm_general_CSE_informal`, and the `Fig1.tex` problem-equivalence diagram);
2. Corollary `\label{thm:KL}`: closed-form KL covariance shrinkage estimator, dual root equation
   `\eqref{eq:KL-FOC}`, and explicit upper bound $\gamma_{\mathrm{KL}}$;
3. Corollary `\label{thm:Wass}`: closed-form Wasserstein covariance shrinkage estimator, dual root
   equation `\eqref{eq:Wass-FOC}`, explicit upper bound $\gamma_{\mathrm{W}}$, and trivial zero
   estimator characterization when $\varepsilon \ge \mathrm{Tr}(\widehat{\Sigma})$
   (`main.tex:532`);
4. Corollary `\label{thm:FR}`: closed-form Fisher–Rao covariance shrinkage estimator via the
   principal Lambert $W$ branch, dual root equation `\eqref{eq:FR_opt_gamma}`, explicit upper
   bound $\gamma_{\mathrm{FR}}$, and counterexample refuting the proof-line typo
   $\|\widehat{\Sigma}\|_{\mathrm{F}}^2 \sqrt{\varepsilon}$ on `main.tex:1689`.

## Main declarations

- `Papers.arxiv_2405_20124.eigenvalueMap_genDiv_eq_tableAEigMap`,
  `Papers.arxiv_2405_20124.thm_general_CSE_structured`,
  `Papers.arxiv_2405_20124.thm_general_CSE_informal`:
  unconditional Table 2 formulas and informal/formal Theorem 1 instantiations for every
  `k : DivergenceKind`.
- `Papers.arxiv_2405_20124.klResidual`, `Papers.arxiv_2405_20124.klGammaBound`,
  `Papers.arxiv_2405_20124.thm_KL`: KL covariance shrinkage estimator.
- `Papers.arxiv_2405_20124.wassResidual`, `Papers.arxiv_2405_20124.wassGammaBound`,
  `Papers.arxiv_2405_20124.thm_Wass`,
  `Papers.arxiv_2405_20124.wasserstein_trivial_zero_of_ge_trace`:
  Wasserstein covariance shrinkage estimator and $\varepsilon \ge
  \mathrm{Tr}(\widehat{\Sigma})$ degeneracy.
- `Papers.arxiv_2405_20124.frResidual`, `Papers.arxiv_2405_20124.frGammaBound`,
  `Papers.arxiv_2405_20124.thm_FR`,
  `Papers.arxiv_2405_20124.erratum_fr_gamma_bound_proof_counterexample`:
  Fisher–Rao covariance shrinkage estimator and proof-typo counterexample.

## Source correspondence

- `main.tex`: Theorem `\label{thm:general_CSE:informal}`
  (lines 174–182), `Fig1.tex` (`\label{fig:sketch}`, lines 301–307), Corollary `\label{thm:KL}`
  (lines 468–485), Corollary `\label{thm:Wass}` and remark (lines 516–533), Corollary
  `\label{thm:FR}` (lines 560–573), Table 2 (`\label{table:a}`, lines 581–601), and Appendix E
  (`main.tex:1627-1692`).

## Formalization Notes

- In the proof of Corollary `\label{thm:FR}` (`main.tex:1689`), the final bound misprints
  $\|\widehat{\Sigma}\|_{\mathrm{F}}^2 \sqrt{\varepsilon}$ instead of the statement formula
  $\gamma_{\mathrm{FR}} = \|\widehat{\Sigma}\|_{\mathrm{F}}^2 / \sqrt{\varepsilon}$ in
  `main.tex:568`. On $p = 1$, $\widehat{\Sigma} = I_1$, $\varepsilon = 1/4$, the true dual root
  is $\gamma^\star = 2/e > 1/2 = \|\widehat{\Sigma}\|_{\mathrm{F}}^2 \sqrt{\varepsilon}$
  (`erratum_fr_gamma_bound_proof_counterexample`), while `thm_FR` proves the correct bound
  $\gamma_{\mathrm{FR}}$ of `main.tex:568`.
-/

public section

namespace Papers.arxiv_2405_20124

open Finset Filter Matrix Set Topology
open scoped BigOperators Matrix

noncomputable section

/-! ### 1. Unconditional Table 2 Identification and Theorem 1 (Informal & Diagram) -/

section UnconditionalMaster

/-- Unconditional identification of `eigenvalueMap (genDiv k) γ b` with the closed-form Table 2
eigenvalue shrinkage map `tableAEigMap k γ b` for all `k : DivergenceKind`, `γ > 0`, `b > 0`. -/
theorem eigenvalueMap_genDiv_eq_tableAEigMap (k : DivergenceKind) {γ b : ℝ}
    (hγ : 0 < γ) (hb : 0 < b) :
    eigenvalueMap (genDiv k) γ b = tableAEigMap k γ b :=
  eigenvalueMap_genDiv_eq_tableAEigMap_of_conv k (generatorConvexSmooth_genDiv k) hγ hb

private lemma eigenvalueMap_kl_eq {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    eigenvalueMap (genDiv .kl) γ b = klEigMap γ b :=
  (eigenvalueMap_genDiv_eq_tableAEigMap .kl hγ hb).trans (tableAEigMap_kl γ b)

private lemma eigenvalueMap_wass_eq {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    eigenvalueMap (genDiv .wasserstein) γ b = wassEigMap γ b :=
  (eigenvalueMap_genDiv_eq_tableAEigMap .wasserstein hγ hb).trans (tableAEigMap_wasserstein γ b)

private lemma eigenvalueMap_fr_eq {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    eigenvalueMap (genDiv .fisherRao) γ b = frEigMap γ b :=
  (eigenvalueMap_genDiv_eq_tableAEigMap .fisherRao hγ hb).trans (tableAEigMap_fisherRao γ b)

private lemma optMat_eq_conj_diagonal {p : ℕ} (d : GenDiv)
    (Vhat : Matrix (Fin p) (Fin p) ℝ) {xhat : Fin p → ℝ} {ε : ℝ} {f : Fin p → ℝ}
    (hf : ∀ i, f i = eigenvalueMap d (optGamma d xhat ε) (xhat i)) :
    Vhat * Matrix.diagonal f * Vhatᵀ = optMat d Vhat xhat ε := by
  rw [optMat_def]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, optVec_apply, hf]
  · simp [hij]

/-- Complete structured-divergence instantiation of Theorem 1 for any `k : DivergenceKind` and
any positive semidefinite nominal covariance matrix `Shat` satisfying `InputRegularity`: combines
minimax verification (`thm_verification`), DRO equivalence, existence/uniqueness, closed-form
Table 2 spectrum reconstruction, Loewner shrinkage sandwich, and monotone eigenvalue decay. -/
theorem thm_general_CSE_structured (k : DivergenceKind) {p : ℕ}
    {Shat Vhat : Matrix (Fin p) (Fin p) ℝ} {ε : ℝ} (hShat : Shat.PosSemidef)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hShat_eq : Shat = Vhat * Matrix.diagonal (eigAsc hShat.1) * Vhatᵀ)
    (hReg : InputRegularity (genDiv k) (eigAsc hShat.1) ε) :
    let xhat := eigAsc hShat.1
    let γStar := optGamma (genDiv k) xhat ε
    let xStar := fun i ↦ if xhat i = 0 then 0 else tableAEigMap k γStar (xhat i)
    let XStar := Vhat * Matrix.diagonal xStar * Vhatᵀ
    (∃! X : Matrix (Fin p) (Fin p) ℝ, IsDroOpt (matrixDiv k) Shat ε X) ∧
    (∃! X : Matrix (Fin p) (Fin p) ℝ, IsPrimalOpt (matrixDiv k) Shat ε X) ∧
    (∃! S : Matrix (Fin p) (Fin p) ℝ, IsDualOpt (matrixDiv k) Shat ε S) ∧
    (∃! γ : ℝ, 0 < γ ∧ gammaResidual (genDiv k) xhat ε γ = 0) ∧
    IsDroOpt (matrixDiv k) Shat ε XStar ∧
    IsPrimalOpt (matrixDiv k) Shat ε XStar ∧
    IsDualOpt (matrixDiv k) Shat ε XStar ∧
    IsMatOpt (matrixDiv k) Shat ε XStar ∧
    IsShrinkageEstimator XStar Shat ∧
    XStar.PosSemidef ∧
    (Shat - XStar).PosSemidef ∧
    (∀ i : Fin p, AntitoneOn (fun t ↦ xStarExt (genDiv k) xhat t i)
      {t | 0 ≤ t ∧ (t : WithTop ℝ) ≤ epsBar (genDiv k) xhat}) := by
  obtain ⟨hMM, hSpec, hConv, _⟩ := thm_verification k Shat ε
  have hx_mono := monotone_eigAsc hShat.1
  have hx_nn := eigAsc_posSemidef_nonneg hShat
  have hCSE := thm_general_CSE hMM hSpec hReg hConv hVhat hx_mono hx_nn hShat_eq
  have hPropEig := prop_eigen_decreasing hMM hSpec hReg hConv hVhat hx_mono hx_nn hShat_eq
  have hγ_pos : 0 < optGamma (genDiv k) (eigAsc hShat.1) ε :=
    optGamma_pos hSpec hConv hx_nn hReg
  have hMat_eq : Vhat * Matrix.diagonal
        (fun i ↦ if eigAsc hShat.1 i = 0 then 0
          else tableAEigMap k (optGamma (genDiv k) (eigAsc hShat.1) ε) (eigAsc hShat.1 i)) * Vhatᵀ =
      optMat (genDiv k) Vhat (eigAsc hShat.1) ε := by
    refine optMat_eq_conj_diagonal (genDiv k) Vhat fun i ↦ ?_
    split_ifs with h0
    · rw [h0, eigenvalueMap_zero_right]
    · exact (eigenvalueMap_genDiv_eq_tableAEigMap k hγ_pos
        (lt_of_le_of_ne (hx_nn i) (Ne.symm h0))).symm
  have hDro_iff : ∀ X, IsDroOpt (matrixDiv k) Shat ε X ↔ IsPrimalOpt (matrixDiv k) Shat ε X :=
    fun X ↦ isDroOpt_iff_isPrimalOpt (matrixDiv k) Shat ε X
  refine ⟨?_, hCSE.1, ⟨optMat (genDiv k) Vhat (eigAsc hShat.1) ε,
      (hCSE.2.2.1 _).mpr rfl, fun _ hS ↦ (hCSE.2.2.1 _).mp hS⟩, hCSE.2.2.2.1, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hPropEig.1⟩
  · obtain ⟨X₀, hX₀, hX₀_uniq⟩ := hCSE.1
    exact ⟨X₀, (hDro_iff X₀).mpr hX₀, fun X hX ↦ hX₀_uniq X ((hDro_iff X).mp hX)⟩
  · rw [hMat_eq, hDro_iff]
    exact hPropEig.2.2.1
  · rw [hMat_eq]; exact hPropEig.2.2.1
  · rw [hMat_eq]; exact hPropEig.2.2.2.1
  · rw [hMat_eq]
    exact (isMatOpt_iff_eq_optMat hSpec hConv hVhat hx_mono hx_nn hShat_eq hReg).mpr rfl
  · rw [hMat_eq]; exact hPropEig.2.2.2.2.1
  · rw [hMat_eq]; exact hPropEig.2.2.2.2.2.1
  · rw [hMat_eq]; exact hPropEig.2.2.2.2.2.2

/-- **Theorem 1 (Informal, `\label{thm:general_CSE:informal}` & Figure 1 `\label{fig:sketch}`)**:
for every `k : DivergenceKind`, `0 < p`, positive definite nominal covariance matrix `Shat`, and
regular radius `ε`, the DRO/CSE problem has a unique solution
`X* = V̂ Diag(s(γ*, x̂)) V̂ᵀ`, which is a positive definite nonlinear shrinkage estimator improving
the condition number of `Shat`. -/
theorem thm_general_CSE_informal (k : DivergenceKind) {p : ℕ} (hp : 0 < p)
    {Shat Vhat : Matrix (Fin p) (Fin p) ℝ} {ε : ℝ} (hShat : Shat.PosDef)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hShat_eq : Shat = Vhat * Matrix.diagonal (eigAsc hShat.1) * Vhatᵀ)
    (hReg : InputRegularity (genDiv k) (eigAsc hShat.1) ε) :
    let xhat := eigAsc hShat.1
    let γStar := optGamma (genDiv k) xhat ε
    let xStar := fun i ↦ tableAEigMap k γStar (xhat i)
    let XStar := Vhat * Matrix.diagonal xStar * Vhatᵀ
    (∃! X : Matrix (Fin p) (Fin p) ℝ, IsDroOpt (matrixDiv k) Shat ε X) ∧
    (∃! X : Matrix (Fin p) (Fin p) ℝ, IsPrimalOpt (matrixDiv k) Shat ε X) ∧
    (∃! γ : ℝ, 0 < γ ∧ gammaResidual (genDiv k) xhat ε γ = 0) ∧
    IsDroOpt (matrixDiv k) Shat ε XStar ∧
    IsPrimalOpt (matrixDiv k) Shat ε XStar ∧
    IsDualOpt (matrixDiv k) Shat ε XStar ∧
    IsShrinkageEstimator XStar Shat ∧
    (∃ hX : XStar.PosDef, condNumber hp hX ≤ condNumber hp hShat) ∧
    (Shat - XStar).PosSemidef := by
  have hS := thm_general_CSE_structured k hShat.posSemidef hVhat hShat_eq hReg
  obtain ⟨hMM, hSpec, hConv, hDiff⟩ := thm_verification k Shat ε
  have hx_pos : ∀ i, 0 < eigAsc hShat.1 i := fun i ↦ eigAsc_posDef_pos hShat i
  have hX_eq : Vhat * Matrix.diagonal
      (fun i ↦ tableAEigMap k (optGamma (genDiv k) (eigAsc hShat.1) ε) (eigAsc hShat.1 i)) * Vhatᵀ =
      Vhat * Matrix.diagonal
        (fun i ↦ if eigAsc hShat.1 i = 0 then 0
          else tableAEigMap k (optGamma (genDiv k) (eigAsc hShat.1) ε) (eigAsc hShat.1 i)) *
        Vhatᵀ := by
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [(hx_pos i).ne']
    · simp [hij]
  obtain ⟨_, hCond⟩ := prop_condition hp hMM hSpec hShat hReg hConv hDiff
  refine ⟨hS.1, hS.2.1, hS.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hX_eq]; exact hS.2.2.2.2.1
  · rw [hX_eq]; exact hS.2.2.2.2.2.1
  · rw [hX_eq]; exact hS.2.2.2.2.2.2.1
  · rw [hX_eq]; exact hS.2.2.2.2.2.2.2.2.1
  · exact hCond _ (by rw [hX_eq]; exact hS.2.2.2.2.2.1)
  · rw [hX_eq]; exact hS.2.2.2.2.2.2.2.2.2.2.1

end UnconditionalMaster

/-! ### 2. The Kullback–Leibler Covariance Shrinkage Estimator (`thm:KL`) -/

section KLSection

/-- Explicit KL dual root residual `\eqref{eq:KL-FOC}` (`main.tex:478`):
$2\varepsilon + p + \sum_{i=1}^p \big( -s_{\mathrm{KL}}(\gamma, \widehat{x}_i)/\widehat{x}_i +
\log(s_{\mathrm{KL}}(\gamma, \widehat{x}_i)/\widehat{x}_i) \big)$. -/
def klResidual {p : ℕ} (xhat : Fin p → ℝ) (ε γ : ℝ) : ℝ :=
  2 * ε + (p : ℝ) + ∑ i, (-klEigMap γ (xhat i) / xhat i + Real.log (klEigMap γ (xhat i) / xhat i))

theorem klResidual_def {p : ℕ} (xhat : Fin p → ℝ) (ε γ : ℝ) :
    klResidual xhat ε γ =
      2 * ε + (p : ℝ) +
        ∑ i, (-klEigMap γ (xhat i) / xhat i + Real.log (klEigMap γ (xhat i) / xhat i)) := by rfl

/-- Explicit upper bound $\gamma_{\mathrm{KL}}$ (`main.tex:482`):
$4 \widehat{x}_p^2 \exp(-4\varepsilon / p) / (1 - \exp(-2\varepsilon / p))$. -/
def klGammaBound {p : ℕ} (xhat : Fin p → ℝ) (ε : ℝ) (hp : 0 < p) : ℝ :=
  4 * xhat ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ^ 2 * Real.exp (-4 * ε / (p : ℝ)) /
    (1 - Real.exp (-2 * ε / (p : ℝ)))

theorem klGammaBound_def {p : ℕ} (xhat : Fin p → ℝ) (ε : ℝ) (hp : 0 < p) :
    klGammaBound xhat ε hp =
      4 * xhat ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ^ 2 * Real.exp (-4 * ε / (p : ℝ)) /
        (1 - Real.exp (-2 * ε / (p : ℝ))) := by rfl

private lemma klGammaBound_pos {p : ℕ} (hp : 0 < p) {xhat : Fin p → ℝ}
    (hx_pos : ∀ i, 0 < xhat i) {ε : ℝ} (hε : 0 < ε) :
    0 < klGammaBound xhat ε hp := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hexp_lt : Real.exp (-2 * ε / (p : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hp_pos)
  have hden : 0 < 1 - Real.exp (-2 * ε / (p : ℝ)) := sub_pos.mpr hexp_lt
  have hx : 0 < xhat ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ := hx_pos _
  rw [klGammaBound_def]
  positivity

private lemma klEigMap_klGammaBound {p : ℕ} (hp : 0 < p) {xhat : Fin p → ℝ}
    (hx_pos : ∀ i, 0 < xhat i) {ε : ℝ} (hε : 0 < ε) :
    let b := xhat ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
    klEigMap (klGammaBound xhat ε hp) b = b * Real.exp (-2 * ε / (p : ℝ)) := by
  intro b
  set r := Real.exp (-2 * ε / (p : ℝ))
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hp_pos)
  have hr_sq : r ^ 2 = Real.exp (-4 * ε / (p : ℝ)) := by
    dsimp only [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  set γb := klGammaBound xhat ε hp
  have hγb_eq : γb = 4 * b ^ 2 * r ^ 2 / (1 - r) := by
    rw [show γb = klGammaBound xhat ε hp from rfl, klGammaBound_def, hr_sq]
  have hγb_pos : 0 < γb := klGammaBound_pos hp hx_pos hε
  have hb_pos : 0 < b := hx_pos _
  have hden : 1 - r ≠ 0 := (sub_pos.mpr hr_lt).ne'
  have hrad : (γb + 8 * b ^ 2 * r) ^ 2 = γb ^ 2 + 16 * b ^ 2 * γb := by
    rw [hγb_eq]
    field_simp [hden]
    ring
  have hsqrt : Real.sqrt (γb ^ 2 + 16 * b ^ 2 * γb) = γb + 8 * b ^ 2 * r := by
    rw [← hrad, Real.sqrt_sq (by positivity)]
  rw [klEigMap_def, hsqrt]
  field_simp [hb_pos.ne']
  ring

private lemma klResidual_eq_neg_two_mul {p : ℕ} {xhat : Fin p → ℝ} (hx_pos : ∀ i, 0 < xhat i)
    (ε : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    klResidual xhat ε γ = -2 * gammaResidual (genDiv .kl) xhat ε γ := by
  have heig : ∀ i, eigenvalueMap (genDiv .kl) γ (xhat i) = klEigMap γ (xhat i) := fun i ↦
    eigenvalueMap_kl_eq hγ (hx_pos i)
  have hterm : ∀ i, -klEigMap γ (xhat i) / xhat i + Real.log (klEigMap γ (xhat i) / xhat i) =
      -1 - 2 * dReal (genDiv .kl) (eigenvalueMap (genDiv .kl) γ (xhat i)) (xhat i) := fun i ↦ by
    rw [heig i]
    have hpos : 0 < klEigMap γ (xhat i) := by
      rw [← heig i]
      exact (eigenvalueMap_mem_Ioo (spectralDivergence_matrixDiv .kl (p := 1)) Nat.one_pos
        (generatorConvexSmooth_genDiv .kl) hγ (hx_pos i)).1
    rw [dReal_def, genDiv_kl hpos (hx_pos i), WithTop.untopD_coe]
    ring
  rw [klResidual_def, gammaResidual_apply]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- Equivalence between the explicit KL dual equation `klResidual xhat ε γ = 0` and
`gammaResidual (genDiv .kl) xhat ε γ = 0` for positive spectra and $\gamma > 0$. -/
theorem klResidual_eq_zero_iff {p : ℕ} {xhat : Fin p → ℝ} (hx_pos : ∀ i, 0 < xhat i)
    (ε : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    klResidual xhat ε γ = 0 ↔ gammaResidual (genDiv .kl) xhat ε γ = 0 := by
  rw [klResidual_eq_neg_two_mul hx_pos ε hγ]
  constructor <;> intro h <;> linarith

/-- **Corollary (`\label{thm:KL}`, `main.tex:468-485`)**: for $p > 0$, positive definite
$\widehat{\Sigma}$, and $\varepsilon > 0$, the KL DRO/CSE problem is uniquely solved by
$X^\star =
\widehat{V}\,\mathrm{Diag}(s_{\mathrm{KL}}(\gamma^\star, \widehat{x}_i))\,\widehat{V}^\top$,
where $\gamma^\star \in (0, \gamma_{\mathrm{KL}}]$ is the unique positive root of
`klResidual xhat ε γ = 0`. -/
theorem thm_KL {p : ℕ} (hp : 0 < p) {Shat Vhat : Matrix (Fin p) (Fin p) ℝ}
    {ε : ℝ} (hShat : Shat.PosDef) (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hShat_eq : Shat = Vhat * Matrix.diagonal (eigAsc hShat.1) * Vhatᵀ) (hε : 0 < ε) :
    let xhat := eigAsc hShat.1
    let γStar := optGamma (genDiv .kl) xhat ε
    let XStar := Vhat * Matrix.diagonal (fun i ↦ klEigMap γStar (xhat i)) * Vhatᵀ
    0 < klGammaBound xhat ε hp ∧
      γStar ∈ Set.Ioc 0 (klGammaBound xhat ε hp) ∧
      (∃! γ : ℝ, 0 < γ ∧ klResidual xhat ε γ = 0) ∧
      klResidual xhat ε γStar = 0 ∧
      (∀ X, IsDroOpt (matrixDiv .kl) Shat ε X ↔ X = XStar) ∧
      (∀ X, IsPrimalOpt (matrixDiv .kl) Shat ε X ↔ X = XStar) ∧
      (∀ S, IsDualOpt (matrixDiv .kl) Shat ε S ↔ S = XStar) := by
  intro xhat γStar XStar
  have hx_pos : ∀ i, 0 < xhat i := fun i ↦ eigAsc_posDef_pos hShat i
  have hx_nn : ∀ i, 0 ≤ xhat i := fun i ↦ (hx_pos i).le
  have hx_mono : Monotone xhat := monotone_eigAsc hShat.1
  have hReg : InputRegularity (genDiv .kl) xhat ε := by
    refine ⟨fun i ↦ (genDiv_ne_top_iff .kl _ _).mpr ⟨hx_pos i, hx_pos i⟩, hε, ?_⟩
    have htop : ∑ i, genDiv .kl 0 (xhat i) = ⊤ := by
      refine WithTop.sum_eq_top.mpr ⟨⟨0, hp⟩, mem_univ _, ?_⟩
      rw [genDiv_eq_top_iff]; simp [genDivDomain_kl]
    rw [htop]
    exact WithTop.coe_lt_top ε
  obtain ⟨hMM, hSpec, hConv, hDiff⟩ := thm_verification .kl Shat ε
  have hCSE := thm_general_CSE hMM hSpec hReg hConv hVhat hx_mono hx_nn hShat_eq
  have hγ_pos : 0 < γStar := optGamma_pos hSpec hConv hx_nn hReg
  have hγ_res : gammaResidual (genDiv .kl) xhat ε γStar = 0 := optGamma_spec hSpec hConv hx_nn hReg
  have hkl_res : klResidual xhat ε γStar = 0 := (klResidual_eq_zero_iff hx_pos ε hγ_pos).mpr hγ_res
  have hb_pos : 0 < klGammaBound xhat ε hp := klGammaBound_pos hp hx_pos hε
  have hγ_le : γStar ≤ klGammaBound xhat ε hp := by
    set xp := xhat ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
    have hxp_pos : 0 < xp := hx_pos _
    have hs_lt : ∀ i, klEigMap γStar (xhat i) / xhat i < 1 := fun i ↦ by
      rw [← eigenvalueMap_kl_eq hγ_pos (hx_pos i)]
      exact (div_lt_one (hx_pos i)).mpr
        (eigenvalueMap_mem_Ioo hSpec hp hConv hγ_pos (hx_pos i)).2
    have hsum_nn : 0 ≤ (p : ℝ) + ∑ i, (-klEigMap γStar (xhat i) / xhat i) := by
      have h1 : (p : ℝ) + ∑ i, (-klEigMap γStar (xhat i) / xhat i) =
          ∑ i : Fin p, (1 - klEigMap γStar (xhat i) / xhat i) := by
        simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_one, neg_div]
      rw [h1]
      exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hs_lt i).le
    have hlog_le : 2 * ε + ∑ i, Real.log (klEigMap γStar (xhat i) / xhat i) ≤ 0 := by
      have hres := hkl_res
      rw [klResidual_def, Finset.sum_add_distrib] at hres
      linarith
    have hlog_xp : ∀ i, Real.log (klEigMap γStar xp / xp) ≤
        Real.log (klEigMap γStar (xhat i) / xhat i) := fun i ↦ by
      have hxi_le : xhat i ≤ xp :=
        hx_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))
      have hcond := lem_cond_decrease_ratio hSpec hp hConv hDiff hγ_pos (hx_pos i) hxi_le
      rw [eigenvalueMap_kl_eq hγ_pos hxp_pos, eigenvalueMap_kl_eq hγ_pos (hx_pos i)] at hcond
      have hsp_pos : 0 < klEigMap γStar xp := by
        rw [← eigenvalueMap_kl_eq hγ_pos hxp_pos]
        exact (eigenvalueMap_mem_Ioo hSpec hp hConv hγ_pos hxp_pos).1
      exact Real.log_le_log (div_pos hsp_pos hxp_pos) hcond
    have hsum_xp : (p : ℝ) * Real.log (klEigMap γStar xp / xp) ≤
        ∑ i, Real.log (klEigMap γStar (xhat i) / xhat i) := by
      calc (p : ℝ) * Real.log (klEigMap γStar xp / xp)
          = ∑ _i : Fin p, Real.log (klEigMap γStar xp / xp) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i, Real.log (klEigMap γStar (xhat i) / xhat i) :=
            Finset.sum_le_sum fun i _ ↦ hlog_xp i
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hlog_bound : Real.log (klEigMap γStar xp / xp) ≤ -2 * ε / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      linarith
    have hdiv_bound : klEigMap γStar xp / xp ≤ Real.exp (-2 * ε / (p : ℝ)) := by
      have hsp_pos : 0 < klEigMap γStar xp := by
        rw [← eigenvalueMap_kl_eq hγ_pos hxp_pos]
        exact (eigenvalueMap_mem_Ioo hSpec hp hConv hγ_pos hxp_pos).1
      calc klEigMap γStar xp / xp
          = Real.exp (Real.log (klEigMap γStar xp / xp)) :=
            (Real.exp_log (div_pos hsp_pos hxp_pos)).symm
        _ ≤ Real.exp (-2 * ε / (p : ℝ)) := Real.exp_le_exp.mpr hlog_bound
    have hs_le : eigenvalueMap (genDiv .kl) γStar xp ≤
        eigenvalueMap (genDiv .kl) (klGammaBound xhat ε hp) xp := by
      rw [eigenvalueMap_kl_eq hγ_pos hxp_pos, eigenvalueMap_kl_eq hb_pos hxp_pos,
        klEigMap_klGammaBound hp hx_pos hε]
      exact ((div_le_iff₀ hxp_pos).mp hdiv_bound).trans_eq (mul_comm _ _)
    by_contra! hgt
    have hstrict := strictMonoOn_eigenvalueMap_Ici hSpec hp hConv hxp_pos
      hb_pos.le hγ_pos.le hgt
    linarith
  have hX_eq : XStar = optMat (genDiv .kl) Vhat xhat ε :=
    optMat_eq_conj_diagonal (genDiv .kl) Vhat fun i ↦
      (eigenvalueMap_kl_eq hγ_pos (hx_pos i)).symm
  refine ⟨hb_pos, ⟨hγ_pos, hγ_le⟩, ⟨γStar, ⟨hγ_pos, hkl_res⟩, fun γ ⟨hγp, hres⟩ ↦ ?_⟩,
      hkl_res, fun X ↦ ?_, fun X ↦ ?_, fun S ↦ ?_⟩
  · exact hCSE.2.2.2.1.unique ⟨hγp, (klResidual_eq_zero_iff hx_pos ε hγp).mp hres⟩
      ⟨hγ_pos, hγ_res⟩
  · rw [isDroOpt_iff_isPrimalOpt, hX_eq]; exact hCSE.2.1 X
  · rw [hX_eq]; exact hCSE.2.1 X
  · rw [hX_eq]; exact hCSE.2.2.1 S

end KLSection

/-! ### 3. The Wasserstein Covariance Shrinkage Estimator (`thm:Wass`) -/

section WassersteinSection

/-- Explicit Wasserstein dual root residual `\eqref{eq:Wass-FOC}` (`main.tex:525`):
$\varepsilon - \sum_{i=1}^p (\sqrt{\widehat{x}_i} -
\sqrt{s_{\mathrm{W}}(\gamma, \widehat{x}_i)})^2$. -/
def wassResidual {p : ℕ} (xhat : Fin p → ℝ) (ε γ : ℝ) : ℝ :=
  ε - ∑ i, (Real.sqrt (xhat i) - Real.sqrt (wassEigMap γ (xhat i))) ^ 2

theorem wassResidual_def {p : ℕ} (xhat : Fin p → ℝ) (ε γ : ℝ) :
    wassResidual xhat ε γ =
      ε - ∑ i, (Real.sqrt (xhat i) - Real.sqrt (wassEigMap γ (xhat i))) ^ 2 := by rfl

/-- Explicit upper bound $\gamma_{\mathrm{W}}$ (`main.tex:528`):
$2 \sqrt{p \, \widehat{x}_p^3 / \varepsilon}$. -/
def wassGammaBound {p : ℕ} (xhat : Fin p → ℝ) (ε : ℝ) (hp : 0 < p) : ℝ :=
  2 * Real.sqrt ((p : ℝ) * xhat ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ^ 3 / ε)

theorem wassGammaBound_def {p : ℕ} (xhat : Fin p → ℝ) (ε : ℝ) (hp : 0 < p) :
    wassGammaBound xhat ε hp =
      2 * Real.sqrt ((p : ℝ) * xhat ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ^ 3 / ε) := by rfl

/-- At `b = 0` and `γ > 0`, the closed-form Wasserstein eigenvalue map evaluates to `0`. -/
theorem wassEigMap_zero_right {γ : ℝ} (hγ : 0 < γ) : wassEigMap γ 0 = 0 := by
  set w := (γ / 4) * (Real.sqrt 0 + Real.sqrt (0 + 2 / 27 * γ))
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hw_sq : w ^ 2 = (γ / 6) ^ 3 := by
    dsimp only [w]
    rw [Real.sqrt_zero, zero_add, zero_add, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hw_twothird : w ^ (2 / 3 : ℝ) = γ / 6 := by
    calc w ^ (2 / 3 : ℝ)
        = (w ^ (2 : ℝ)) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul hw_pos.le]; norm_num
      _ = ((γ / 6) ^ 3) ^ (1 / 3 : ℝ) := by rw [Real.rpow_two, hw_sq]
      _ = ((γ / 6) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by norm_cast
      _ = γ / 6 := by rw [← Real.rpow_mul (by positivity)]; norm_num
  have hmul : w ^ (1 / 3 : ℝ) * w ^ (1 / 3 : ℝ) = γ / 6 := by
    rw [← Real.rpow_add hw_pos, show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num, hw_twothird]
  have hp_pos : 0 < w ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hw_pos _
  rw [wassEigMap_def]
  dsimp only
  change (w ^ (1 / 3 : ℝ) - (γ / 6) * w ^ (-(1 / 3 : ℝ))) ^ 2 = 0
  rw [Real.rpow_neg hw_pos.le, ← hmul]
  field_simp [hp_pos.ne']
  ring

private lemma wassResidual_eq_neg {p : ℕ} {xhat : Fin p → ℝ} (hx_nn : ∀ i, 0 ≤ xhat i)
    (ε : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    wassResidual xhat ε γ = -gammaResidual (genDiv .wasserstein) xhat ε γ := by
  have hterm : ∀ i, (Real.sqrt (xhat i) - Real.sqrt (wassEigMap γ (xhat i))) ^ 2 =
      dReal (genDiv .wasserstein) (eigenvalueMap (genDiv .wasserstein) γ (xhat i)) (xhat i) := by
    intro i
    rcases eq_or_lt_of_le (hx_nn i) with hx0 | hx_pos
    · rw [← hx0, wassEigMap_zero_right hγ, eigenvalueMap_zero_right, Real.sqrt_zero, sub_zero,
        sq, mul_zero, dReal_def, genDiv_wasserstein le_rfl le_rfl, WithTop.untopD_coe]
      norm_num
    · have heig : eigenvalueMap (genDiv .wasserstein) γ (xhat i) = wassEigMap γ (xhat i) := by
        simpa only [tableAEigMap_wasserstein] using
          eigenvalueMap_genDiv_eq_tableAEigMap .wasserstein hγ hx_pos
      have hs_pos : 0 < wassEigMap γ (xhat i) := by
        rw [← heig]
        exact (eigenvalueMap_mem_Ioo (spectralDivergence_matrixDiv .wasserstein (p := 1))
          Nat.one_pos (generatorConvexSmooth_genDiv .wasserstein) hγ hx_pos).1
      rw [heig, dReal_def, genDiv_wasserstein hs_pos.le hx_pos.le, WithTop.untopD_coe]
      calc (Real.sqrt (xhat i) - Real.sqrt (wassEigMap γ (xhat i))) ^ 2
          = Real.sqrt (xhat i) ^ 2 + Real.sqrt (wassEigMap γ (xhat i)) ^ 2 -
              2 * (Real.sqrt (wassEigMap γ (xhat i)) * Real.sqrt (xhat i)) := by ring
        _ = wassEigMap γ (xhat i) + xhat i -
              2 * Real.sqrt (wassEigMap γ (xhat i) * xhat i) := by
            rw [Real.sq_sqrt hx_pos.le, Real.sq_sqrt hs_pos.le, Real.sqrt_mul hs_pos.le]; ring
  rw [wassResidual_def, gammaResidual_apply]
  simp_rw [hterm]
  ring

/-- Equivalence between the explicit Wasserstein dual equation `wassResidual xhat ε γ = 0` and
`gammaResidual (genDiv .wasserstein) xhat ε γ = 0`. -/
theorem wassResidual_eq_zero_iff {p : ℕ} {xhat : Fin p → ℝ} (hx_nn : ∀ i, 0 ≤ xhat i)
    (ε : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    wassResidual xhat ε γ = 0 ↔ gammaResidual (genDiv .wasserstein) xhat ε γ = 0 := by
  rw [wassResidual_eq_neg hx_nn ε hγ, neg_eq_zero]

private lemma sum_eigAsc_eq_trace {p : ℕ} {Shat Vhat : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.IsHermitian) (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hShat_eq : Shat = Vhat * Matrix.diagonal (eigAsc hShat) * Vhatᵀ) :
    ∑ i, eigAsc hShat i = Shat.trace := by
  have hVtV : Vhatᵀ * Vhat = 1 := hVhat.1
  calc ∑ i, eigAsc hShat i
      = (Matrix.diagonal (eigAsc hShat)).trace := (Matrix.trace_diagonal _).symm
    _ = (Vhatᵀ * Vhat * Matrix.diagonal (eigAsc hShat)).trace := by rw [hVtV, Matrix.one_mul]
    _ = (Vhat * Matrix.diagonal (eigAsc hShat) * Vhatᵀ).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = Shat.trace := by rw [← hShat_eq]

private lemma deriv_dReal_wass_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (fun x ↦ dReal (genDiv .wasserstein) x b) a = 1 - Real.sqrt b / Real.sqrt a := by
  have hev : (fun x ↦ dReal (genDiv .wasserstein) x b) =ᶠ[𝓝 a]
      fun x ↦ x + b - 2 * Real.sqrt (x * b) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
    rw [dReal_def, genDiv_wasserstein hx.le hb.le, WithTop.untopD_coe]
  have hmul : HasDerivAt (fun x : ℝ ↦ x * b) b a := by
    convert (hasDerivAt_id' a).fun_mul (hasDerivAt_const a b) using 1
    ring
  have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x * b)) (b / (2 * Real.sqrt (a * b))) a :=
    hmul.sqrt (mul_pos ha hb).ne'
  have hg : HasDerivAt (fun x ↦ x + b - 2 * Real.sqrt (x * b))
      (1 - Real.sqrt b / Real.sqrt a) a := by
    convert ((hasDerivAt_id' a).fun_add (hasDerivAt_const a b)).fun_sub
      ((hasDerivAt_const a (2 : ℝ)).fun_mul hsq) using 1
    rw [Real.sqrt_mul ha.le]
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    field_simp
    nlinarith [Real.sq_sqrt hb.le]
  exact hev.deriv_eq.trans hg.deriv

/-- **Corollary (`\label{thm:Wass}`, `main.tex:516-529`)**: for positive semidefinite
$\widehat{\Sigma}$ and $\varepsilon \in (0, \mathrm{Tr}(\widehat{\Sigma}))$, the Wasserstein
DRO/CSE problem is uniquely solved by
$X^\star =
\widehat{V}\,\mathrm{Diag}(s_{\mathrm{W}}(\gamma^\star, \widehat{x}_i))\,\widehat{V}^\top$,
where $\gamma^\star \in (0, \gamma_{\mathrm{W}}]$ is the unique positive root of
`wassResidual xhat ε γ = 0`. -/
theorem thm_Wass {p : ℕ} {Shat Vhat : Matrix (Fin p) (Fin p) ℝ}
    {ε : ℝ} (hShat : Shat.PosSemidef) (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hShat_eq : Shat = Vhat * Matrix.diagonal (eigAsc hShat.1) * Vhatᵀ)
    (hε_pos : 0 < ε) (hε_lt : ε < Shat.trace) :
    ∃ hp : 0 < p,
      let xhat := eigAsc hShat.1
      let γStar := optGamma (genDiv .wasserstein) xhat ε
      let XStar := Vhat * Matrix.diagonal (fun i ↦ wassEigMap γStar (xhat i)) * Vhatᵀ
      0 < wassGammaBound xhat ε hp ∧
        γStar ∈ Set.Ioc 0 (wassGammaBound xhat ε hp) ∧
        (∃! γ : ℝ, 0 < γ ∧ wassResidual xhat ε γ = 0) ∧
        wassResidual xhat ε γStar = 0 ∧
        (∀ X, IsDroOpt (matrixDiv .wasserstein) Shat ε X ↔ X = XStar) ∧
        (∀ X, IsPrimalOpt (matrixDiv .wasserstein) Shat ε X ↔ X = XStar) ∧
        (∀ S, IsDualOpt (matrixDiv .wasserstein) Shat ε S ↔ S = XStar) := by
  have hp : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ by
    subst hp0
    have htr0 : Shat.trace = 0 := by simp [Matrix.trace]
    linarith
  refine ⟨hp, ?_⟩
  intro xhat γStar XStar
  have hx_nn : ∀ i, 0 ≤ xhat i := eigAsc_posSemidef_nonneg hShat
  have hx_mono : Monotone xhat := monotone_eigAsc hShat.1
  have htrace : ∑ i, xhat i = Shat.trace := sum_eigAsc_eq_trace hShat.1 hVhat hShat_eq
  have hReg : InputRegularity (genDiv .wasserstein) xhat ε := by
    refine ⟨fun i ↦ (genDiv_ne_top_iff .wasserstein _ _).mpr ⟨hx_nn i, hx_nn i⟩, hε_pos, ?_⟩
    have hsum : ∑ i, genDiv .wasserstein 0 (xhat i) = (Shat.trace : WithTop ℝ) := by
      have hterm : ∀ i, genDiv .wasserstein 0 (xhat i) = (xhat i : WithTop ℝ) := fun i ↦ by
        rw [genDiv_wasserstein le_rfl (hx_nn i)]
        simp
      simp_rw [hterm, ← WithTop.coe_sum, htrace]
    rw [hsum, WithTop.coe_lt_coe]
    exact hε_lt
  obtain ⟨hMM, hSpec, hConv, hDiff⟩ := thm_verification .wasserstein Shat ε
  have hCSE := thm_general_CSE hMM hSpec hReg hConv hVhat hx_mono hx_nn hShat_eq
  have hγ_pos : 0 < γStar := optGamma_pos hSpec hConv hx_nn hReg
  have hγ_res : gammaResidual (genDiv .wasserstein) xhat ε γStar = 0 :=
    optGamma_spec hSpec hConv hx_nn hReg
  have hw_res : wassResidual xhat ε γStar = 0 :=
    (wassResidual_eq_zero_iff hx_nn ε hγ_pos).mpr hγ_res
  set xp := xhat ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
  have hxp_pos : 0 < xp := by
    by_contra! hle
    have hx0 : ∀ i, xhat i = 0 := fun i ↦ le_antisymm
      ((hx_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))).trans hle) (hx_nn i)
    have ht0 : Shat.trace = 0 := by rw [← htrace]; exact Finset.sum_eq_zero fun i _ ↦ hx0 i
    linarith
  have hbound_pos : 0 < wassGammaBound xhat ε hp := by
    rw [wassGammaBound_def]
    positivity
  have hγ_le : γStar ≤ wassGammaBound xhat ε hp := by
    have hterm_le : ∀ i, (Real.sqrt (xhat i) - Real.sqrt (wassEigMap γStar (xhat i))) ^ 2 ≤
        (Real.sqrt xp - Real.sqrt (wassEigMap γStar xp)) ^ 2 := fun i ↦ by
      rcases eq_or_lt_of_le (hx_nn i) with hx0 | hxi_pos
      · rw [← hx0, wassEigMap_zero_right hγ_pos, Real.sqrt_zero, sub_zero, sq, mul_zero]
        exact sq_nonneg _
      · have hxi_le : xhat i ≤ xp :=
          hx_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))
        have hcond := lem_cond_decrease_ratio hSpec hp hConv hDiff hγ_pos hxi_pos hxi_le
        rw [eigenvalueMap_wass_eq hγ_pos hxp_pos, eigenvalueMap_wass_eq hγ_pos hxi_pos] at hcond
        have hi_lt : wassEigMap γStar (xhat i) < xhat i := by
          rw [← eigenvalueMap_wass_eq hγ_pos hxi_pos]
          exact (eigenvalueMap_mem_Ioo hSpec hp hConv hγ_pos hxi_pos).2
        have hsq_le : Real.sqrt (wassEigMap γStar xp / xp) ≤
            Real.sqrt (wassEigMap γStar (xhat i) / xhat i) :=
          Real.sqrt_le_sqrt hcond
        have hsq_lt : Real.sqrt (wassEigMap γStar (xhat i) / xhat i) ≤ 1 :=
          Real.sqrt_le_one.mpr ((div_le_one hxi_pos).mpr hi_lt.le)
        have hone_sub : 0 ≤ 1 - Real.sqrt (wassEigMap γStar (xhat i) / xhat i) := by linarith
        have hone_sub_le : 1 - Real.sqrt (wassEigMap γStar (xhat i) / xhat i) ≤
            1 - Real.sqrt (wassEigMap γStar xp / xp) := by linarith
        have hsq_diff : (1 - Real.sqrt (wassEigMap γStar (xhat i) / xhat i)) ^ 2 ≤
            (1 - Real.sqrt (wassEigMap γStar xp / xp)) ^ 2 :=
          pow_le_pow_left₀ hone_sub hone_sub_le 2
        have hfac (b a : ℝ) (hb : 0 < b) (ha : 0 ≤ a) :
            (Real.sqrt b - Real.sqrt a) ^ 2 = b * (1 - Real.sqrt (a / b)) ^ 2 := by
          rw [Real.sqrt_div ha]
          have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
          calc (Real.sqrt b - Real.sqrt a) ^ 2
              = Real.sqrt b ^ 2 * (1 - Real.sqrt a / Real.sqrt b) ^ 2 := by
                field_simp [hsb.ne']
            _ = b * (1 - Real.sqrt a / Real.sqrt b) ^ 2 := by rw [Real.sq_sqrt hb.le]
        have hsi_nn : 0 ≤ wassEigMap γStar (xhat i) := by
          rw [← eigenvalueMap_wass_eq hγ_pos hxi_pos]
          exact eigenvalueMap_nonneg _ _ _
        have hsp_nn : 0 ≤ wassEigMap γStar xp := by
          rw [← eigenvalueMap_wass_eq hγ_pos hxp_pos]
          exact eigenvalueMap_nonneg _ _ _
        rw [hfac (xhat i) (wassEigMap γStar (xhat i)) hxi_pos hsi_nn,
          hfac xp (wassEigMap γStar xp) hxp_pos hsp_nn]
        exact mul_le_mul hxi_le hsq_diff (sq_nonneg _) hxp_pos.le
    have hsum_eps : ε ≤ (p : ℝ) * (Real.sqrt xp - Real.sqrt (wassEigMap γStar xp)) ^ 2 := by
      have hres := sub_eq_zero.mp hw_res
      calc ε = ∑ i, (Real.sqrt (xhat i) - Real.sqrt (wassEigMap γStar (xhat i))) ^ 2 := hres
        _ ≤ ∑ _i : Fin p, (Real.sqrt xp - Real.sqrt (wassEigMap γStar xp)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (p : ℝ) * (Real.sqrt xp - Real.sqrt (wassEigMap γStar xp)) ^ 2 := by
            simp [nsmul_eq_mul]
    set a := wassEigMap γStar xp
    have ha_eq : eigenvalueMap (genDiv .wasserstein) γStar xp = a :=
      eigenvalueMap_wass_eq hγ_pos hxp_pos
    have ha_mem := ha_eq ▸ eigenvalueMap_mem_Ioo hSpec hp hConv hγ_pos hxp_pos
    have hfoc := ha_eq ▸ eigenvalueMap_foc hSpec hp hConv hγ_pos hxp_pos
    rw [deriv_dReal_wass_pos ha_mem.1 hxp_pos] at hfoc
    have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_mem.1
    have hsub_id : Real.sqrt xp - Real.sqrt a = 2 * a * Real.sqrt a / γStar := by
      have h1 : γStar * (Real.sqrt xp - Real.sqrt a) = 2 * a * Real.sqrt a := by
        have hmul := congrArg (Real.sqrt a * ·) hfoc
        rw [mul_zero] at hmul
        field_simp [hsa_pos.ne'] at hmul
        nlinarith [Real.sq_sqrt ha_mem.1.le]
      rw [eq_div_iff hγ_pos.ne', mul_comm, h1]
    have hsub_sq : (Real.sqrt xp - Real.sqrt a) ^ 2 = 4 * a ^ 3 / γStar ^ 2 := by
      rw [hsub_id, div_pow, mul_pow, mul_pow,
        show (Real.sqrt a) ^ 2 = a from Real.sq_sqrt ha_mem.1.le]
      ring
    have ha3_le : a ^ 3 ≤ xp ^ 3 := pow_le_pow_left₀ ha_mem.1.le ha_mem.2.le 3
    have hε_le : ε ≤ 4 * (p : ℝ) * xp ^ 3 / γStar ^ 2 := by
      calc ε ≤ (p : ℝ) * (Real.sqrt xp - Real.sqrt a) ^ 2 := hsum_eps
        _ = 4 * (p : ℝ) * a ^ 3 / γStar ^ 2 := by rw [hsub_sq]; ring
        _ ≤ 4 * (p : ℝ) * xp ^ 3 / γStar ^ 2 := by gcongr
    have hγ_sq : γStar ^ 2 ≤ wassGammaBound xhat ε hp ^ 2 := by
      have h1 : γStar ^ 2 ≤ 4 * (p : ℝ) * xp ^ 3 / ε := by
        rw [le_div_iff₀ hε_pos]
        rw [le_div_iff₀ (sq_pos_of_pos hγ_pos)] at hε_le
        linarith
      rw [wassGammaBound_def, mul_pow, Real.sq_sqrt (by positivity)]
      have h2 : (2 : ℝ) ^ 2 * ((p : ℝ) * xp ^ 3 / ε) = 4 * (p : ℝ) * xp ^ 3 / ε := by ring
      exact h1.trans_eq h2.symm
    exact le_of_sq_le_sq hγ_sq hbound_pos.le
  have hX_eq : XStar = optMat (genDiv .wasserstein) Vhat xhat ε := by
    dsimp only [XStar]
    rw [optMat_def]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, optVec_apply]
      rcases eq_or_lt_of_le (hx_nn i) with hx0 | hxi_pos
      · rw [← hx0, wassEigMap_zero_right hγ_pos, eigenvalueMap_zero_right]
      · exact (eigenvalueMap_wass_eq hγ_pos hxi_pos).symm
    · simp [hij]
  refine ⟨hbound_pos, ⟨hγ_pos, hγ_le⟩, ⟨γStar, ⟨hγ_pos, hw_res⟩, fun γ ⟨hγp, hres⟩ ↦ ?_⟩,
      hw_res, fun X ↦ ?_, fun X ↦ ?_, fun S ↦ ?_⟩
  · exact hCSE.2.2.2.1.unique ⟨hγp, (wassResidual_eq_zero_iff hx_nn ε hγp).mp hres⟩
      ⟨hγ_pos, hγ_res⟩
  · rw [isDroOpt_iff_isPrimalOpt, hX_eq]; exact hCSE.2.1 X
  · rw [hX_eq]; exact hCSE.2.1 X
  · rw [hX_eq]; exact hCSE.2.2.1 S

/-- Remark (`main.tex:532`): when $\widehat{\Sigma} \succeq 0$ and $\varepsilon \ge
\mathrm{Tr}(\widehat{\Sigma})$, $0$ lies in the Wasserstein ambiguity set and is the unique
optimal estimator solving the Wasserstein DRO/CSE and minimum-Frobenius matrix problems. -/
theorem wasserstein_trivial_zero_of_ge_trace {p : ℕ} {Shat : Matrix (Fin p) (Fin p) ℝ}
    {ε : ℝ} (hShat : Shat.PosSemidef) (hle : Shat.trace ≤ ε) :
    0 ∈ UncertaintySet (matrixDiv .wasserstein) Shat ε ∧
      (∀ X, IsMatOpt (matrixDiv .wasserstein) Shat ε X ↔ X = 0) ∧
      (∀ X, IsPrimalOpt (matrixDiv .wasserstein) Shat ε X ↔ X = 0) ∧
      (∀ X, IsDroOpt (matrixDiv .wasserstein) Shat ε X ↔ X = 0) := by
  have h0_div : matrixDiv .wasserstein (0 : Matrix (Fin p) (Fin p) ℝ) Shat =
      (Shat.trace : WithTop ℝ) := by
    rw [matrixDiv_wasserstein Matrix.PosSemidef.zero hShat]
    simp
  have h0_mem : (0 : Matrix (Fin p) (Fin p) ℝ) ∈ UncertaintySet (matrixDiv .wasserstein) Shat ε :=
    ⟨Matrix.PosSemidef.zero, by rw [h0_div, WithTop.coe_le_coe]; exact hle⟩
  have hMat : IsMatOpt (matrixDiv .wasserstein) Shat ε 0 :=
    ⟨h0_mem, fun S _ ↦ by rw [frobNormSq_zero]; exact frobNormSq_nonneg S⟩
  have hMat_iff : ∀ X, IsMatOpt (matrixDiv .wasserstein) Shat ε X ↔ X = 0 := fun X ↦ by
    refine ⟨fun hX ↦ ?_, fun hEq ↦ hEq ▸ hMat⟩
    have hle0 : frobNormSq X ≤ frobNormSq (0 : Matrix (Fin p) (Fin p) ℝ) := hX.2 h0_mem
    rw [frobNormSq_zero] at hle0
    exact (frobNormSq_eq_zero_iff X).mp (le_antisymm hle0 (frobNormSq_nonneg X))
  have hMM := prop_minimax_assumption .wasserstein Shat ε
  obtain ⟨hP0, hD0⟩ := prop_exist_i hMM hMat
  have hP_iff : ∀ X, IsPrimalOpt (matrixDiv .wasserstein) Shat ε X ↔ X = 0 := fun X ↦
    ⟨fun hP ↦ (prop_exist_ii hMM hP hD0).1, fun hEq ↦ hEq ▸ hP0⟩
  refine ⟨h0_mem, hMat_iff, hP_iff, fun X ↦ ?_⟩
  rw [isDroOpt_iff_isPrimalOpt]
  exact hP_iff X

end WassersteinSection

/-! ### 4. The Fisher–Rao Covariance Shrinkage Estimator (`thm:FR`) & Proof Typo Erratum -/

section FisherRaoSection

/-- Explicit Fisher–Rao dual root residual `\eqref{eq:FR_opt_gamma}` (`main.tex:570`):
$\sum_{i=1}^p W_0^2(2\widehat{x}_i^2 / \gamma) - 4\varepsilon$. -/
def frResidual {p : ℕ} (xhat : Fin p → ℝ) (ε γ : ℝ) : ℝ :=
  (∑ i, Real.lambertW (2 * xhat i ^ 2 / γ) ^ 2) - 4 * ε

theorem frResidual_def {p : ℕ} (xhat : Fin p → ℝ) (ε γ : ℝ) :
    frResidual xhat ε γ = (∑ i, Real.lambertW (2 * xhat i ^ 2 / γ) ^ 2) - 4 * ε := by rfl

/-- Explicit upper bound $\gamma_{\mathrm{FR}}$ (`main.tex:568`):
$\|\widehat{\Sigma}\|_{\mathrm{F}}^2 / \sqrt{\varepsilon}$. -/
def frGammaBound {p : ℕ} (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) : ℝ :=
  frobNormSq Shat / Real.sqrt ε

theorem frGammaBound_def {p : ℕ} (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    frGammaBound Shat ε = frobNormSq Shat / Real.sqrt ε := by rfl

private lemma frResidual_eq_four_mul {p : ℕ} {xhat : Fin p → ℝ} (hx_pos : ∀ i, 0 < xhat i)
    (ε : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    frResidual xhat ε γ = 4 * gammaResidual (genDiv .fisherRao) xhat ε γ := by
  have heig : ∀ i, eigenvalueMap (genDiv .fisherRao) γ (xhat i) = frEigMap γ (xhat i) := fun i ↦ by
    simpa only [tableAEigMap_fisherRao] using
      eigenvalueMap_genDiv_eq_tableAEigMap .fisherRao hγ (hx_pos i)
  have hterm : ∀ i, Real.lambertW (2 * xhat i ^ 2 / γ) ^ 2 =
      4 * dReal (genDiv .fisherRao) (eigenvalueMap (genDiv .fisherRao) γ (xhat i)) (xhat i) := by
    intro i
    rw [heig i]
    have hpos : 0 < frEigMap γ (xhat i) := by
      rw [frEigMap_def]; exact mul_pos (hx_pos i) (Real.exp_pos _)
    have hdiv : frEigMap γ (xhat i) / xhat i =
        Real.exp (-(1 / 2 : ℝ) * Real.lambertW (2 * xhat i ^ 2 / γ)) := by
      rw [frEigMap_def]; field_simp [(hx_pos i).ne']
    rw [dReal_def, genDiv_fisherRao hpos (hx_pos i), WithTop.untopD_coe, hdiv, Real.log_exp]
    ring
  rw [frResidual_def, gammaResidual_apply]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Equivalence between the explicit Fisher–Rao dual equation `frResidual xhat ε γ = 0` and
`gammaResidual (genDiv .fisherRao) xhat ε γ = 0`. -/
theorem frResidual_eq_zero_iff {p : ℕ} {xhat : Fin p → ℝ} (hx_pos : ∀ i, 0 < xhat i)
    (ε : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    frResidual xhat ε γ = 0 ↔ gammaResidual (genDiv .fisherRao) xhat ε γ = 0 := by
  rw [frResidual_eq_four_mul hx_pos ε hγ]
  constructor <;> intro h <;> linarith

/-- **Corollary (`\label{thm:FR}`, `main.tex:560-573`)**: for $p > 0$, positive definite
$\widehat{\Sigma}$, and $\varepsilon > 0$, the Fisher–Rao DRO/CSE problem is uniquely solved by
$X^\star =
\widehat{V}\,\mathrm{Diag}(s_{\mathrm{FR}}(\gamma^\star, \widehat{x}_i))\,\widehat{V}^\top$,
where $\gamma^\star \in (0, \gamma_{\mathrm{FR}}]$ is the unique positive root of
$\sum_{i=1}^p W_0^2(2 \widehat{x}_i^2 / \gamma) = 4\varepsilon$. -/
theorem thm_FR {p : ℕ} (hp : 0 < p) {Shat Vhat : Matrix (Fin p) (Fin p) ℝ}
    {ε : ℝ} (hShat : Shat.PosDef) (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hShat_eq : Shat = Vhat * Matrix.diagonal (eigAsc hShat.1) * Vhatᵀ) (hε : 0 < ε) :
    let xhat := eigAsc hShat.1
    let γStar := optGamma (genDiv .fisherRao) xhat ε
    let XStar := Vhat * Matrix.diagonal (fun i ↦ frEigMap γStar (xhat i)) * Vhatᵀ
    0 < frGammaBound Shat ε ∧
      γStar ∈ Set.Ioc 0 (frGammaBound Shat ε) ∧
      (∃! γ : ℝ, 0 < γ ∧ ∑ i, Real.lambertW (2 * xhat i ^ 2 / γ) ^ 2 = 4 * ε) ∧
      ∑ i, Real.lambertW (2 * xhat i ^ 2 / γStar) ^ 2 = 4 * ε ∧
      (∀ X, IsDroOpt (matrixDiv .fisherRao) Shat ε X ↔ X = XStar) ∧
      (∀ X, IsPrimalOpt (matrixDiv .fisherRao) Shat ε X ↔ X = XStar) ∧
      (∀ S, IsDualOpt (matrixDiv .fisherRao) Shat ε S ↔ S = XStar) := by
  intro xhat γStar XStar
  have hx_pos : ∀ i, 0 < xhat i := fun i ↦ eigAsc_posDef_pos hShat i
  have hx_nn : ∀ i, 0 ≤ xhat i := fun i ↦ (hx_pos i).le
  have hx_mono : Monotone xhat := monotone_eigAsc hShat.1
  have hReg : InputRegularity (genDiv .fisherRao) xhat ε := by
    refine ⟨fun i ↦ (genDiv_ne_top_iff .fisherRao _ _).mpr ⟨hx_pos i, hx_pos i⟩, hε, ?_⟩
    have htop : ∑ i, genDiv .fisherRao 0 (xhat i) = ⊤ := by
      refine WithTop.sum_eq_top.mpr ⟨⟨0, hp⟩, mem_univ _, ?_⟩
      rw [genDiv_eq_top_iff]; simp [genDivDomain_fisherRao]
    rw [htop]
    exact WithTop.coe_lt_top ε
  obtain ⟨hMM, hSpec, hConv, _⟩ := thm_verification .fisherRao Shat ε
  have hCSE := thm_general_CSE hMM hSpec hReg hConv hVhat hx_mono hx_nn hShat_eq
  have hγ_pos : 0 < γStar := optGamma_pos hSpec hConv hx_nn hReg
  have hγ_res : gammaResidual (genDiv .fisherRao) xhat ε γStar = 0 :=
    optGamma_spec hSpec hConv hx_nn hReg
  have hfr_eq : ∑ i, Real.lambertW (2 * xhat i ^ 2 / γStar) ^ 2 = 4 * ε := by
    have hr := (frResidual_eq_zero_iff hx_pos ε hγ_pos).mpr hγ_res
    rw [frResidual_def, sub_eq_zero] at hr
    exact hr
  have hfrob_pos : 0 < frobNormSq Shat := by
    rw [frobNormSq_eq_sum_sq_eigAsc hShat.1, euclidNormSq_def]
    exact Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hx_pos i)) ⟨⟨0, hp⟩, mem_univ _⟩
  have hbound_pos : 0 < frGammaBound Shat ε := by
    rw [frGammaBound_def]; exact div_pos hfrob_pos (Real.sqrt_pos.mpr hε)
  have hγ_le : γStar ≤ frGammaBound Shat ε := by
    have hW_le : ∀ i, Real.lambertW (2 * xhat i ^ 2 / γStar) ^ 2 ≤ 4 * xhat i ^ 4 / γStar ^ 2 :=
      fun i ↦ by
        have ht : 0 ≤ 2 * xhat i ^ 2 / γStar := by positivity
        have h1 : 0 ≤ Real.lambertW (2 * xhat i ^ 2 / γStar) := Real.lambertW_nonneg ht
        have h2 : Real.lambertW (2 * xhat i ^ 2 / γStar) ≤ 2 * xhat i ^ 2 / γStar :=
          Real.lambertW_le_self ht
        calc Real.lambertW (2 * xhat i ^ 2 / γStar) ^ 2
            ≤ (2 * xhat i ^ 2 / γStar) ^ 2 := pow_le_pow_left₀ h1 h2 2
          _ = 4 * xhat i ^ 4 / γStar ^ 2 := by ring
    have hsum4 : ∑ i, xhat i ^ 4 ≤ (∑ i, xhat i ^ 2) ^ 2 := by
      have hterm : ∀ i, xhat i ^ 4 ≤ xhat i ^ 2 * ∑ j, xhat j ^ 2 := fun i ↦ by
        have hsq_le : xhat i ^ 2 ≤ ∑ j, xhat j ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (xhat j)) (mem_univ i)
        calc xhat i ^ 4 = xhat i ^ 2 * xhat i ^ 2 := by ring
          _ ≤ xhat i ^ 2 * ∑ j, xhat j ^ 2 := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
      calc ∑ i, xhat i ^ 4
          ≤ ∑ i, xhat i ^ 2 * ∑ j, xhat j ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i, xhat i ^ 2) ^ 2 := by rw [← Finset.sum_mul, sq]
    have hfrob_eq : ∑ i, xhat i ^ 2 = frobNormSq Shat :=
      (frobNormSq_eq_sum_sq_eigAsc hShat.1).symm
    have h4ε : 4 * ε ≤ 4 * frobNormSq Shat ^ 2 / γStar ^ 2 := by
      calc 4 * ε = ∑ i, Real.lambertW (2 * xhat i ^ 2 / γStar) ^ 2 := hfr_eq.symm
        _ ≤ ∑ i, 4 * xhat i ^ 4 / γStar ^ 2 := Finset.sum_le_sum fun i _ ↦ hW_le i
        _ = (4 / γStar ^ 2) * ∑ i, xhat i ^ 4 := by
            simp_rw [show ∀ a : ℝ, 4 * a / γStar ^ 2 = (4 / γStar ^ 2) * a from fun a ↦ by ring,
              ← Finset.mul_sum]
        _ ≤ (4 / γStar ^ 2) * (∑ i, xhat i ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum4 (by positivity)
        _ = 4 * frobNormSq Shat ^ 2 / γStar ^ 2 := by rw [hfrob_eq]; ring
    have hγ_sq : γStar ^ 2 ≤ frGammaBound Shat ε ^ 2 := by
      rw [frGammaBound_def, div_pow, Real.sq_sqrt hε.le]
      rw [le_div_iff₀ (sq_pos_of_pos hγ_pos)] at h4ε
      rw [le_div_iff₀ hε]
      linarith
    exact le_of_sq_le_sq hγ_sq hbound_pos.le
  have hX_eq : XStar = optMat (genDiv .fisherRao) Vhat xhat ε := by
    dsimp only [XStar]
    rw [optMat_def]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, optVec_apply]
      exact (eigenvalueMap_fr_eq hγ_pos (hx_pos i)).symm
    · simp [hij]
  refine ⟨hbound_pos, ⟨hγ_pos, hγ_le⟩, ⟨γStar, ⟨hγ_pos, hfr_eq⟩, fun γ ⟨hγp, heq⟩ ↦ ?_⟩,
      hfr_eq, fun X ↦ ?_, fun X ↦ ?_, fun S ↦ ?_⟩
  · have hres : frResidual xhat ε γ = 0 := by rw [frResidual_def, sub_eq_zero]; exact heq
    exact hCSE.2.2.2.1.unique ⟨hγp, (frResidual_eq_zero_iff hx_pos ε hγp).mp hres⟩
      ⟨hγ_pos, hγ_res⟩
  · rw [isDroOpt_iff_isPrimalOpt, hX_eq]; exact hCSE.2.1 X
  · rw [hX_eq]; exact hCSE.2.1 X
  · rw [hX_eq]; exact hCSE.2.2.1 S

/-- **Erratum witness for `main.tex:1689`**: in the proof of Corollary `\label{thm:FR}`, the
printed upper bound $\|\widehat{\Sigma}\|_{\mathrm{F}}^2 \sqrt{\varepsilon}$ omits the division
from `main.tex:568` ($\gamma_{\mathrm{FR}} = \|\widehat{\Sigma}\|_{\mathrm{F}}^2 /
\sqrt{\varepsilon}$). On $p = 1$, $\widehat{\Sigma} = I_1$, $\varepsilon = 1/4$, the true dual
root is $\gamma^\star = 2 / e > 1/2 = \|\widehat{\Sigma}\|_{\mathrm{F}}^2 \sqrt{\varepsilon}$,
whereas $\gamma_{\mathrm{FR}} = 2 \ge \gamma^\star$. -/
theorem erratum_fr_gamma_bound_proof_counterexample :
    let Shat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ε : ℝ := 1 / 4
    ∃ hShat : Shat.PosDef,
      optGamma (genDiv .fisherRao) (eigAsc hShat.1) ε = 2 / Real.exp 1 ∧
      frobNormSq Shat * Real.sqrt ε < optGamma (genDiv .fisherRao) (eigAsc hShat.1) ε ∧
      optGamma (genDiv .fisherRao) (eigAsc hShat.1) ε ≤ frGammaBound Shat ε := by
  intro Shat ε
  have hShat : Shat.PosDef := Matrix.PosDef.one
  have heig : eigAsc hShat.1 = fun _ : Fin 1 ↦ (1 : ℝ) := by
    have hdiag1 : Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    have hD : (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))).IsHermitian := by
      simp [hdiag1]
    have h := eigAsc_diagonal_of_monotone (fun _ _ _ ↦ le_rfl) hD
    convert h using 2
  have hShat_eq :
      Shat = 1 * Matrix.diagonal (eigAsc hShat.1) * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ := by
    rw [heig]
    ext i j; fin_cases i; fin_cases j; simp [Shat]
  have hFR := thm_FR Nat.one_pos hShat (one_mem _) hShat_eq (by norm_num : 0 < ε)
  obtain ⟨_, hmem, huniq, hFR_eq, _, _, _⟩ := hFR
  set γ₀ := 2 / Real.exp 1
  have hγ₀_pos : 0 < γ₀ := by positivity
  have hγ₀_sol : ∑ i : Fin 1, Real.lambertW (2 * eigAsc hShat.1 i ^ 2 / γ₀) ^ 2 = 4 * ε := by
    rw [heig]
    simp only [Fin.sum_univ_one, one_pow, mul_one]
    have hdiv : 2 / γ₀ = Real.exp 1 := by dsimp only [γ₀]; field_simp [(Real.exp_pos 1).ne']
    rw [hdiv, Real.lambertW_exp_one]
    norm_num [ε]
  have hγ_eq : optGamma (genDiv .fisherRao) (eigAsc hShat.1) ε = 2 / Real.exp 1 :=
    huniq.unique ⟨hmem.1, hFR_eq⟩ ⟨hγ₀_pos, hγ₀_sol⟩
  have hfrob : frobNormSq Shat = 1 := by
    rw [frobNormSq_def]
    simp [Shat]
  have hsqrt : Real.sqrt ε = 1 / 2 := by
    rw [show ε = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp_lt : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  refine ⟨hShat, hγ_eq, ?_, hmem.2⟩
  rw [hγ_eq, hfrob, hsqrt, one_mul]
  exact (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos 1)).mpr (by linarith)

end FisherRaoSection

end

end Papers.arxiv_2405_20124
