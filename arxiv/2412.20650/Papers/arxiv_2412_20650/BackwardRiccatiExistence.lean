module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.ForwardRiccatiSolvability
public import Papers.arxiv_2412_20650.BackwardRiccatiLimit

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Forward Riccati Monotonicity, Backward Riccati Existence, and Filtration Erratum

Formalizes Proposition 3.3 (`\label{Th: monoticity}`, `lines 798–887`), Theorem 3.4
(`\label{Th: solva RE backward}`, `lines 913–1059`), and two explicit counterexamples documenting
why Proposition 3.3 and Theorem 3.4 as stated in `main.tex` fail for the fluctuation matrix
$\Pi_\lambda$ under the null-augmented natural Wiener filtration `IsStandardWienerFiltration`
(`line 205`), for Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of
mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`).

## Main declarations

- **Proposition 3.3**:
  `Papers.arxiv_2412_20650.proposition_forwardRiccati_posSemidef_and_mono`.
- **Theorem 3.4**:
  `Papers.arxiv_2412_20650.theorem_backwardRiccati_solvability`.
- **Erratum 1 counterexamples under `IsStandardWienerFiltration`**:
  `Papers.arxiv_2412_20650.erratum1a_prop3_3_counterexample`,
  `Papers.arxiv_2412_20650.erratum1b_prop3_3_all_lam_and_thm3_4_counterexample`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 3.2, `Proposition 3.3` (`\label{Th: monoticity}`, `lines 798–887`).
  - Section 3.3, `Theorem 3.4` (`\label{Th: solva RE backward}`, `lines 913–1059`).
- **Erratum 1**: Under the paper's standing assumption (`line 205`) that $\mathcal{F}_t$ is the
  $\mathbb{P}$-null-augmented natural filtration of $W$ (`IsStandardWienerFiltration`), every
  $\mathcal{F}_0$-measurable $L^2$ random variable $\xi$ satisfies $\xi = \mathbb{E}[\xi]$ a.s.
  (`IsStandardWienerFiltration.ae_eq_integral_of_memAtTimeL2_zero`), so the step at `lines
  806–810` choosing $\xi \neq 0$ with $\mathbb{E}[\xi] = 0$ is vacuous. While the mean-field
  matrix $\widetilde{\Pi}_\lambda(t) \geq 0$ still follows unconditionally from constant $\xi$,
  `erratum1a_prop3_3_counterexample` shows that $\Pi_{\lambda_0}(0)$ can be strictly negative,
  and `erratum1b_prop3_3_all_lam_and_thm3_4_counterexample` shows that $\Pi_\lambda(0) < -1/2 < 0$
  for every $\lambda > 0$ AND `\eqref{eq.RE1}` admits no global solution on $[0, 2]$ (finite-time
  blow-up at $t = 1$). Theorem 3.4 is therefore stated with the minimal extra initial-positivity
  hypothesis `∃ lam₁ > 0, ∃ PiMat₁, IsForwardRiccati1Sol T c w lam₁ PiMat₁ ∧ (PiMat₁ 0).PosSemidef`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section BackwardRiccatiExistence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma neg_of_eq_zero_simp {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (h : M = 0) :
    (-M).PosSemidef := by
  rw [h, neg_zero]; exact Matrix.PosSemidef.zero

private lemma posSemidef_piTilde0_of_isForwardRiccatiSol (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} (hc : IsBoundedCoeffs T c)
    (hw : IsBoundedSymmWeights T w) {lam : ℝ}
    {PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPi : IsForwardRiccati1Sol T c w lam PiMat)
    (hPT : IsForwardRiccati2Sol T c w lam PiMat PiTilde)
    (hV_nn : ∀ ξ, MemAtTimeL2 ℱ P 0 ξ → 0 ≤ forwardValueFunction hSW T c w lam ξ) :
    (PiTilde 0).PosSemidef := by
  have := hSW.isProbabilityMeasure
  refine (posSemidef_iff_isSymm_and_inner_nonneg (PiTilde 0)).mpr
    ⟨hPT.2.1 0 ⟨le_rfl, T.coe_nonneg⟩, fun x ↦ ?_⟩
  let ξ : Ω → EuclideanSpace ℝ (Fin n) := fun _ ↦ x
  have hξ : MemAtTimeL2 ℱ P 0 ξ := memAtTimeL2_const ℱ P 0 x
  have hV_eq := forwardValueFunction_eq_of_isForwardRiccatiSol hSW hc hw hPi hPT hξ
  have hint_x : ∫ ω', ξ ω' ∂P = x := by
    simp only [ξ, integral_const, probReal_univ, one_smul]
  have hV_val : forwardValueFunction hSW T c w lam ξ =
      (1 / 2 : ℝ) * ⟪matVecMul (PiTilde 0) x, x⟫_ℝ := by
    rw [hV_eq]
    simp only [hint_x, ξ, sub_self, matVecMul_zero, inner_zero_left, zero_add,
      integral_const, probReal_univ, one_smul]
  linarith [hV_nn ξ hξ]

/-- **Proposition 3.3 (`\label{Th: monoticity}`, `lines 798–887` of `main.tex`)**:
Under Assumptions `A1`–`A3` and `\eqref{eq: simcoeff}`, there exists `lam₀ > 0` such that the
unique global forward Riccati solutions `(PiMat, PiTilde)` for `lam ≥ lam₀` satisfy:
1. Unconditionally under `IsStandardWienerFiltration`, `(PiTilde t).PosSemidef` on `[0, T]` (and
   `(PiTilde t).PosDef` for `lam > lam₀`).
2. Strict $\lambda$-monotonicity: for `lam₀ ≤ lam₁ < lam₂`, `PiMat₂ t - PiMat₁ t` and
   `PiTilde₂ t - PiTilde₁ t` are positive definite everywhere on `[0, T]`.
3. Nonnegativity propagation for the fluctuation matrix: `(PiMat 0).PosSemidef` implies
   `(PiMat t).PosSemidef` on `[0, T]` (and `(PiMat t).PosDef` for `lam > lam₁`). -/
theorem proposition_forwardRiccati_posSemidef_and_mono (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} (hc : IsBoundedCoeffs T c)
    (hw : IsBoundedSymmWeights T w) (hsimp : IsSimplifiedWeights T w)
    (ha3 : IsAssumptionA3 hSW T c w) :
    ∃ lam₀ > 0,
      (∀ lam ≥ lam₀, ∃ PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ,
        IsForwardRiccati1Sol T c w lam PiMat ∧ IsForwardRiccati2Sol T c w lam PiMat PiTilde ∧
        (∀ t ∈ Icc (0 : ℝ) T, (PiTilde t).PosSemidef) ∧
        (lam₀ < lam → ∀ t ∈ Icc (0 : ℝ) T, (PiTilde t).PosDef) ∧
        ((PiMat 0).PosSemidef → ∀ t ∈ Icc (0 : ℝ) T, (PiMat t).PosSemidef)) ∧
      (∀ lam₁ lam₂ PiMat₁ PiTilde₁ PiMat₂ PiTilde₂, lam₀ ≤ lam₁ → lam₁ < lam₂ →
        IsForwardRiccati1Sol T c w lam₁ PiMat₁ →
        IsForwardRiccati2Sol T c w lam₁ PiMat₁ PiTilde₁ →
        IsForwardRiccati1Sol T c w lam₂ PiMat₂ →
        IsForwardRiccati2Sol T c w lam₂ PiMat₂ PiTilde₂ →
        ∀ t ∈ Icc (0 : ℝ) T, (PiMat₂ t - PiMat₁ t).PosDef ∧ (PiTilde₂ t - PiTilde₁ t).PosDef) := by
  obtain ⟨lam₁, hlam₁, hcor⟩ := corollary_forwardRiccati_solvability hSW hc hw ha3
  obtain ⟨lam₂, _, hopt⟩ := exists_unique_isForwardOptimalControl_of_isAssumptionA3 hSW hc hw ha3
  let lam₀ : ℝ := max lam₁ lam₂
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le hlam₁ (le_max_left _ _)
  have hG0 : (-w.G).PosSemidef := neg_of_eq_zero_simp hsimp.1
  have hGT0 : (-w.GTilde).PosSemidef := neg_of_eq_zero_simp hsimp.2.1
  refine ⟨lam₀, hlam₀_pos, fun lam hlam ↦ ?_,
    fun μ₁ μ₂ P₁ PT₁ P₂ PT₂ _ hμ h1₁ h2₁ h1₂ h2₂ t ht ↦
      ⟨posDef_sub_of_isForwardRiccati1Sol hc hw h1₁ h1₂ hμ t ht,
       posDef_sub_of_isForwardRiccati2Sol hc hw h1₁ h1₂ h2₁ h2₂ hμ t ht⟩⟩
  obtain ⟨PiMat, PiTilde, hPi, hPT, _⟩ := hcor lam ((le_max_left _ _).trans hlam)
  have hV_nn : ∀ ξ, MemAtTimeL2 ℱ P 0 ξ → 0 ≤ forwardValueFunction hSW T c w lam ξ :=
    (hopt lam ((le_max_right _ _).trans hlam)).2 hG0 hGT0
  have hPT_psd : ∀ t ∈ Icc (0 : ℝ) T, (PiTilde t).PosSemidef :=
    posSemidef_of_isForwardRiccati2Sol_of_initial_posSemidef hc hw hsimp hPi.memDetLinfty hPT
      (posSemidef_piTilde0_of_isForwardRiccatiSol hSW hc hw hPi hPT hV_nn)
  refine ⟨PiMat, PiTilde, hPi, hPT, hPT_psd, fun hgt t ht ↦ ?_,
    fun h0 ↦ posSemidef_of_isForwardRiccati1Sol_of_initial_posSemidef hc hw hsimp hPi h0⟩
  obtain ⟨P₀, PT₀, hP₀, hPT₀, _⟩ := hcor lam₀ (le_max_left _ _)
  have hV0_nn : ∀ ξ, MemAtTimeL2 ℱ P 0 ξ → 0 ≤ forwardValueFunction hSW T c w lam₀ ξ :=
    (hopt lam₀ (le_max_right _ _)).2 hG0 hGT0
  have hPT₀_psd := posSemidef_of_isForwardRiccati2Sol_of_initial_posSemidef hc hw hsimp
    hP₀.memDetLinfty hPT₀
    (posSemidef_piTilde0_of_isForwardRiccatiSol hSW hc hw hP₀ hPT₀ hV0_nn) t ht
  have hdiff := posDef_sub_of_isForwardRiccati2Sol hc hw hP₀ hPi hPT₀ hPT hgt t ht
  simpa only [sub_add_cancel] using hdiff.add_posSemidef hPT₀_psd

/-- **Theorem 3.4 (`\label{Th: solva RE backward}`, `lines 913–1059` of `main.tex`)**:
Under Assumptions `A1`–`A3`, `\eqref{eq: simcoeff}`, and the initial-positivity hypothesis
`(hPi0 : ∃ lam₁ > 0, ∃ PiMat₁, IsForwardRiccati1Sol T c w lam₁ PiMat₁ ∧ (PiMat₁ 0).PosSemidef)`
(needed because `IsStandardWienerFiltration` has trivial $\mathcal{F}_0$; see Erratum 1), the
backward Riccati equations `\eqref{eq.RE1}` and `\eqref{eq.RE2}` admit unique global positive
semidefinite solutions `Υ, ΥTilde` on `[0, T]` with `MemDetLinfty` resolvents and positive
semidefinite `(1 + Υ * R11)⁻¹ * Υ` and `(1 + Υ * R11Tilde)⁻¹ * Υ`. -/
theorem theorem_backwardRiccati_solvability (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} (hc : IsBoundedCoeffs T c)
    (hw : IsBoundedSymmWeights T w) (hsimp : IsSimplifiedWeights T w)
    (ha3 : IsAssumptionA3 hSW T c w)
    (hPi0 : ∃ lam₁ > 0, ∃ PiMat₁,
      IsForwardRiccati1Sol T c w lam₁ PiMat₁ ∧ (PiMat₁ 0).PosSemidef) :
    ∃ Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsBackwardRiccati1Sol T c w Υ ∧
      IsBackwardRiccati2Sol T c w Υ ΥTilde ∧
      (∀ Υ', IsBackwardRiccati1Sol T c w Υ' → EqOn Υ' Υ (Icc (0 : ℝ) T)) ∧
      (∀ ΥTilde', IsBackwardRiccati2Sol T c w Υ ΥTilde' → EqOn ΥTilde' ΥTilde (Icc (0 : ℝ) T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, (Υ t).PosSemidef ∧ (ΥTilde t).PosSemidef) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        ((1 + Υ t * w.R11 t)⁻¹ * Υ t).PosSemidef ∧
        ((1 + Υ t * w.R11Tilde t)⁻¹ * Υ t).PosSemidef) := by
  classical
  obtain ⟨lam₁, _, PiMat₁, hPi₁, hPi₁0⟩ := hPi0
  obtain ⟨lam_c, _, hprop, _⟩ :=
    proposition_forwardRiccati_posSemidef_and_mono hSW hc hw hsimp ha3
  obtain ⟨lam_s, _, hcor⟩ := corollary_forwardRiccati_solvability hSW hc hw ha3
  let lamStar : ℝ := max (max lam_c lam_s) lam₁
  have hlamStar_c : lam_c ≤ lamStar := (le_max_left _ _).trans (le_max_left _ _)
  have hlamStar_s : lam_s ≤ lamStar := (le_max_right _ _).trans (le_max_left _ _)
  have hlam₁_le : lam₁ ≤ lamStar := le_max_right _ _
  obtain ⟨P₀, PT₀, hP₀, hPT₀, hPT₀_psd, _, _⟩ := hprop lamStar hlamStar_c
  have hP₀0_psd : (P₀ 0).PosSemidef := by
    rcases hlam₁_le.eq_or_lt with heq | hlt
    · have heqOn := (heq ▸ hP₀ : IsForwardRiccati1Sol T c w lam₁ P₀).eqOn hc hw hPi₁
      rwa [heqOn ⟨le_rfl, T.coe_nonneg⟩]
    · have hdiff := posDef_sub_of_isForwardRiccati1Sol hc hw hPi₁ hP₀ hlt 0 ⟨le_rfl, T.coe_nonneg⟩
      simpa only [sub_add_cancel] using (hdiff.add_posSemidef hPi₁0).posSemidef
  have hP₀_psd : ∀ t ∈ Icc (0 : ℝ) T, (P₀ t).PosSemidef :=
    posSemidef_of_isForwardRiccati1Sol_of_initial_posSemidef hc hw hsimp hP₀ hP₀0_psd
  let PiMat (lam : ℝ) : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    if h : lam_s ≤ lam then (hcor lam h).choose else 0
  let PiTilde (lam : ℝ) : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    if h : lam_s ≤ lam then (hcor lam h).choose_spec.choose else 0
  have hsol1 : ∀ lam > lamStar, IsForwardRiccati1Sol T c w lam (PiMat lam) := fun lam hlam ↦ by
    have hge : lam_s ≤ lam := hlamStar_s.trans hlam.le
    simpa only [PiMat, dite_eq_left hge] using (hcor lam hge).choose_spec.choose_spec.1
  have hsol2 : ∀ lam > lamStar, IsForwardRiccati2Sol T c w lam (PiMat lam) (PiTilde lam) :=
    fun lam hlam ↦ by
    have hge : lam_s ≤ lam := hlamStar_s.trans hlam.le
    simpa only [PiMat, PiTilde, dite_eq_left hge] using (hcor lam hge).choose_spec.choose_spec.2.1
  have hpd : ∀ lam > lamStar, ∀ t ∈ Icc (0 : ℝ) T,
      (PiMat lam t).PosDef ∧ (PiTilde lam t).PosDef ∧
      (PiMat lam t - P₀ t).PosDef ∧ (PiTilde lam t - PT₀ t).PosDef := fun lam hlam t ht ↦ by
    have hd1 := posDef_sub_of_isForwardRiccati1Sol hc hw hP₀ (hsol1 lam hlam) hlam t ht
    have hd2 := posDef_sub_of_isForwardRiccati2Sol hc hw hP₀ (hsol1 lam hlam) hPT₀
      (hsol2 lam hlam) hlam t ht
    exact ⟨by simpa only [sub_add_cancel] using hd1.add_posSemidef (hP₀_psd t ht),
      by simpa only [sub_add_cancel] using hd2.add_posSemidef (hPT₀_psd t ht), hd1, hd2⟩
  have hmono : ∀ μ₁ μ₂, lamStar < μ₁ → μ₁ < μ₂ → ∀ t ∈ Icc (0 : ℝ) T,
      (PiMat μ₂ t - PiMat μ₁ t).PosDef ∧ (PiTilde μ₂ t - PiTilde μ₁ t).PosDef :=
    fun μ₁ μ₂ hμ₁ hμ t ht ↦
      ⟨posDef_sub_of_isForwardRiccati1Sol hc hw (hsol1 μ₁ hμ₁) (hsol1 μ₂ (hμ₁.trans hμ)) hμ t ht,
       posDef_sub_of_isForwardRiccati2Sol hc hw (hsol1 μ₁ hμ₁) (hsol1 μ₂ (hμ₁.trans hμ))
         (hsol2 μ₁ hμ₁) (hsol2 μ₂ (hμ₁.trans hμ)) hμ t ht⟩
  have hR22 := isUniformlyPosDefOn_R22_of_isAssumptionA3 hSW hc hw ha3
  have hR22T := isUniformlyPosDefOn_R22Tilde_of_isAssumptionA3 hSW hc hw ha3
  obtain ⟨Υ, ΥTilde, _, h1, h2, hpsd, hres, _⟩ :=
    exists_isBackwardRiccatiSol_of_forwardLimit hc hw hsimp hR22 hR22T hP₀ hPT₀
      hsol1 hsol2 hpd hmono
  have hΥ_mem : MemDetLinfty T Υ := memDetLinfty_of_continuousOn
    (uIcc_of_le T.coe_nonneg ▸ h1.1.continuousOn)
  exact ⟨Υ, ΥTilde, h1, h2,
    fun Υ' h1' ↦ eqOn_of_isBackwardRiccati1Sol hc hw hR22 h1' h1,
    fun ΥTilde' h2' ↦ eqOn_of_isBackwardRiccati2Sol hc hw hR22T hΥ_mem h2' h2,
    hpsd, hres⟩

/-! ### Erratum 1 Counterexamples under `IsStandardWienerFiltration` -/

private lemma isUniformlyPosDefOn_scalarMat {T : ℝ≥0} {f : ℝ → ℝ}
    {α : ℝ} (hα : 0 < α) (hle : ∀ t ∈ Icc (0 : ℝ) T, α ≤ f t) :
    IsUniformlyPosDefOn T (fun t ↦ f t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  refine (isUniformlyPosDefOn_iff_ae_posSemidef T _).mpr ⟨α, hα, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [← sub_smul]
  exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr (hle t ht))

private lemma isUniformlyPosDefOn_one_mat {T : ℝ≥0} :
    IsUniformlyPosDefOn T (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  simpa only [one_smul] using isUniformlyPosDefOn_scalarMat (T := T) (f := fun _ ↦ 1) one_pos
    fun _ _ ↦ le_rfl

private lemma isUnit_scalarMat {r : ℝ} (hr : r ≠ 0) :
    IsUnit (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by simp [hr]))

private lemma not_posSemidef_scalarMat_neg {r : ℝ} (hr : r < 0) :
    ¬ (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
  intro hpsd
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hnn := posSemidef_inner_matVecMul_nonneg hpsd e0
  rw [smul_matVecMul, one_matVecMul, inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq] at hnn
  have he0 : ‖e0‖ = 1 := by simp [e0]
  rw [he0, one_pow, mul_one] at hnn
  linarith

private lemma ac_scalarMat_of_hasDerivAt {T : ℝ≥0} {f f' : ℝ → ℝ} {K : ℝ}
    (hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt f (f' t) t)
    (hbnd : ∀ t ∈ uIcc (0 : ℝ) T, |f' t| ≤ K) :
    AbsolutelyContinuousOnInterval (fun t ↦ f t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 T := by
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 :=
    (sq_eq_one_iff.mp (by rw [frobenius_norm_sq_eq]; simp)).resolve_right
      (by linarith [norm_nonneg (1 : Matrix (Fin 1) (Fin 1) ℝ)])
  let K₀ : ℝ≥0 := ⟨max K 0, le_max_right _ _⟩
  have hlip := (convex_uIcc (0 : ℝ) T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f := fun t ↦ f t • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (f' := fun t ↦ f' t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (C := K₀)
    (fun t ht ↦ ((hderiv t ht).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, norm_smul, hnorm1, mul_one, Real.norm_eq_abs]
      exact (hbnd t ht).trans (le_max_left _ _))
  exact hlip.absolutelyContinuousOnInterval

private lemma scalarMat_quad_smul {a b c : ℝ} (hb : b ≠ 0) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *
        (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (a * b⁻¹ * c) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  simp [inv_smul_one_of_ne_zero hb]; ring

private lemma isForwardRiccati2Sol_const_scalar_of_zero_tilde {T : ℝ≥0}
    {c : MeanFieldCoeffs 1 1} {w : MeanFieldWeights 1 1} (hsimp : IsSimplifiedWeights T w)
    (hQT : ∀ t, w.QTilde t = 0) (hR12T : ∀ t, w.R12Tilde t = 0)
    (hR22T : ∀ t, w.R22Tilde t = (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (hcAT : ∀ t, c.ATilde t = 0) (hcBT : ∀ t, c.BTilde t = 0) (hcCT : ∀ t, c.CTilde t = 0)
    (hS1T : ∀ t, w.S1Tilde t = 0) (hS2T : ∀ t, w.S2Tilde t = 0) {lam : ℝ}
    {PiMat : ℝ → Matrix (Fin 1) (Fin 1) ℝ} {r : ℝ → ℝ}
    (hr11 : ∀ t, w.R11Tilde t + PiMat t = r t • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (hr11_lb : ∀ t ∈ Icc (0 : ℝ) T, (1 : ℝ) ≤ r t) :
    IsForwardRiccati2Sol T c w lam PiMat (fun _ ↦ lam • 1) := by
  refine ⟨ac_scalarMat_of_hasDerivAt (f := fun _ ↦ lam) (f' := 0) (K := 0)
    (fun t _ ↦ hasDerivAt_const t lam) (fun _ _ ↦ by simp),
    fun _ _ ↦ Matrix.isSymm_one.smul lam, rfl, ?_, ?_⟩
  · rw [hsimp.isUniformlyPosDefOn_forwardRiccatiBlockR2_iff]
    refine ⟨?_, ?_⟩
    · rw [show (fun t ↦ w.R11Tilde t + PiMat t) = fun t ↦ r t • 1 from funext hr11]
      exact isUniformlyPosDefOn_scalarMat one_pos hr11_lb
    · rw [show w.R22Tilde = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) from funext hR22T]
      exact isUniformlyPosDefOn_one_mat
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h11T : IsUnit (w.R11Tilde t + PiMat t) := by
      rw [hr11 t]; exact isUnit_scalarMat (by linarith [hr11_lb t ht])
    have hR22u : IsUnit (w.R22Tilde t) := by rw [hR22T t]; exact isUnit_one
    have hrhs := forwardRiccati2RHS_eq_of_simplified c w t (PiMat t) (lam • 1)
      (hQT t) (hR12T t) h11T hR22u
    rw [hcAT t, hcBT t, hcCT t, hS1T t, hS2T t] at hrhs
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero, add_zero,
      sub_zero, neg_zero] at hrhs
    rw [hrhs]; exact hasDerivAt_const t (lam • 1)

private lemma hasDerivAt_inv_add_sub {c₀ : ℝ} (hc₀ : 0 < c₀) {T : ℝ} (hT0 : 0 ≤ T) :
    ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ (c₀ + (T - s))⁻¹ - 1) ((c₀ + (T - t))⁻¹ ^ 2) t := by
  intro t ht
  rw [uIcc_of_le hT0] at ht
  have hden : c₀ + (T - t) ≠ 0 := by linarith [ht.2]
  have hd : HasDerivAt (fun s ↦ c₀ + (T - s)) (-1) t :=
    ((hasDerivAt_id t).neg.add_const (c₀ + T)).congr_of_eventuallyEq
      (.of_forall fun s ↦ by dsimp; ring)
  simpa [neg_neg, div_eq_mul_inv, one_mul, pow_two] using (hd.inv hden).sub_const 1

private lemma stateBSDE_zero_coeffs_eq_zero {T : ℝ≥0} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hSW : IsStandardWienerFiltration ℱ W P)
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hsol : IsStateBSDESol hSW.isFilteredPreBrownian T (0 : MeanFieldCoeffs 1 1) 0 0 u Y Z) :
    (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, Y t ω = 0) ∧
      Function.uncurry Z =ᵐ[(timeMeasure T).prod P] 0 ∧
      (∀ t ≤ T, expectedProcess P Y t = 0) ∧
      (∀ᵐ t ∂(timeMeasure T), expectedProcess P Z t = 0) := by
  have := hSW.isProbabilityMeasure
  have h0_inh : stateBSDEInhomog P (0 : MeanFieldCoeffs 1 1) 0 u = 0 := by
    ext t ω i; simp
  have hsol_lin : IsLinearMeanFieldBSDESol hSW.isFilteredPreBrownian T 0 0 0 0 0 0 Y Z := by
    rw [isStateBSDESol_def] at hsol
    simpa only [MeanFieldCoeffs.zero_A, MeanFieldCoeffs.zero_AHat,
      MeanFieldCoeffs.zero_C, MeanFieldCoeffs.zero_CHat, h0_inh] using hsol
  have h0_lin : IsLinearMeanFieldBSDESol hSW.isFilteredPreBrownian T 0 0 0 0 0 0 0 0 :=
    IsLinearMeanFieldBSDESol.zero (d := 1) hSW.isFilteredPreBrownian hSW.ae_continuous T 0 0 0 0
  have hY_ae := hsol_lin.ae_eq_on_Icc hSW.ae_continuous (memDetLinfty_zero T) (memDetLinfty_zero T)
    (memDetLinfty_zero T) (memDetLinfty_zero T) h0_lin
  have hZ_ae := hsol_lin.ae_eq_prod hSW.ae_continuous (memDetLinfty_zero T) (memDetLinfty_zero T)
    (memDetLinfty_zero T) (memDetLinfty_zero T) h0_lin
  refine ⟨hY_ae, hZ_ae, fun t ht ↦ ?_, ?_⟩
  · have hYt := hY_ae.mono fun ω hω ↦ hω t ⟨bot_le, ht⟩
    simp only [expectedProcess_apply]
    rw [integral_congr_ae hYt]; simp
  · filter_upwards [expectedProcess_congr_ae_prod hZ_ae] with t ht
    simpa [expectedProcess_apply] using ht

private lemma forwardValueFunction_nonneg_of_fluct_triv {T : ℝ≥0} {c : MeanFieldCoeffs 1 1}
    {w : MeanFieldWeights 1 1} (hSW : IsStandardWienerFiltration ℱ W P)
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) {lam : ℝ} (hlam : 0 ≤ lam)
    {PiMat : ℝ → Matrix (Fin 1) (Fin 1) ℝ} (hPi : IsForwardRiccati1Sol T c w lam PiMat)
    (hPT : IsForwardRiccati2Sol T c w lam PiMat (fun _ ↦ lam • 1))
    {ξ : Ω → EuclideanSpace ℝ (Fin 1)} (hξ : MemAtTimeL2 ℱ P 0 ξ) :
    0 ≤ forwardValueFunction hSW T c w lam ξ := by
  have := hSW.isProbabilityMeasure
  rw [forwardValueFunction_eq_of_isForwardRiccatiSol hSW hc hw hPi hPT hξ]
  have hξ_ae := hSW.ae_eq_integral_of_memAtTimeL2_zero hξ
  have hint : ∫ ω, (⟪matVecMul (PiMat 0) (ξ ω - ∫ ω', ξ ω' ∂P), ξ ω - ∫ ω', ξ ω' ∂P⟫_ℝ +
      ⟪matVecMul (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (∫ ω', ξ ω' ∂P),
        ∫ ω', ξ ω' ∂P⟫_ℝ) ∂P =
      lam * ‖∫ ω', ξ ω' ∂P‖ ^ 2 := by
    have hae : (fun ω ↦ ⟪matVecMul (PiMat 0) (ξ ω - ∫ ω', ξ ω' ∂P), ξ ω - ∫ ω', ξ ω' ∂P⟫_ℝ +
        ⟪matVecMul (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (∫ ω', ξ ω' ∂P),
          ∫ ω', ξ ω' ∂P⟫_ℝ) =ᵐ[P] fun _ ↦ lam * ‖∫ ω', ξ ω' ∂P‖ ^ 2 :=
      hξ_ae.mono fun ω hω ↦ by
        dsimp only
        rw [hω, sub_self, matVecMul_zero, inner_zero_left, zero_add, smul_matVecMul,
          one_matVecMul, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hint]
  positivity

/-- **Erratum 1a (Proposition 3.3 fluctuation counterexample at `lam = 1`)**:
Under `IsStandardWienerFiltration` (trivial $\mathcal{F}_0$), there exist a horizon $T = 1$,
coefficients `c`, and simplified weights `w` satisfying Assumptions `A1`–`A3` such that
at `lam = 1`, the forward Riccati solutions `(PiMat, PiTilde)` already exist and the
forward value function is nonnegative for all $\mathcal{F}_0$-measurable $L^2$ initial states,
yet `(PiMat 0)` is strictly negative (`\sqrt{9401} - 100 < 0`), refuting Proposition 3.3's
unconditional nonnegativity claim on $\Pi_\lambda$ (`lines 806–810` of `main.tex`). -/
theorem erratum1a_prop3_3_counterexample :
    ∃ (T : ℝ≥0) (c : MeanFieldCoeffs 1 1) (w : MeanFieldWeights 1 1),
      IsBoundedCoeffs T c ∧ IsBoundedSymmWeights T w ∧ IsSimplifiedWeights T w ∧
      IsAssumptionA3 isStandardWienerFiltration_gluedWiener_natural T c w ∧
      ∃ PiMat PiTilde : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
        IsForwardRiccati1Sol T c w 1 PiMat ∧
        IsForwardRiccati2Sol T c w 1 PiMat PiTilde ∧
        (∀ ξ, MemAtTimeL2
          (Filtration.natural gluedWienerProcess
            (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable))
          stdWienerInfinitePi 0 ξ →
          0 ≤ forwardValueFunction isStandardWienerFiltration_gluedWiener_natural T c w 1 ξ) ∧
        ¬ (PiMat 0).PosSemidef := by
  let hSW := isStandardWienerFiltration_gluedWiener_natural
  have := hSW.isProbabilityMeasure
  let T : ℝ≥0 := 1
  let c : MeanFieldCoeffs 1 1 := 0
  let w : MeanFieldWeights 1 1 :=
    { G := 0, GHat := 0, Q := 0, QHat := 0, S1 := fun _ ↦ (20 : ℝ) • 1,
      S1Hat := fun _ ↦ (-20 : ℝ) • 1, S2 := 0, S2Hat := 0, R11 := fun _ ↦ (100 : ℝ) • 1,
      R11Hat := 0, R12 := 0, R12Hat := 0, R22 := fun _ ↦ 1, R22Hat := 0 }
  have hc : IsBoundedCoeffs T c := isBoundedCoeffs_zero T
  have hw : IsBoundedSymmWeights T w := by
    refine ⟨Matrix.isSymm_zero, Matrix.isSymm_zero, memDetLinfty_zero T,
      .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T,
      .of_forall fun _ ↦ Matrix.isSymm_zero,
      memDetLinfty_const T _, memDetLinfty_const T _, memDetLinfty_zero T, memDetLinfty_zero T,
      memDetLinfty_const T _, .of_forall fun _ ↦ Matrix.isSymm_one.smul 100, memDetLinfty_zero T,
      .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T, memDetLinfty_zero T,
      memDetLinfty_const T _, .of_forall fun _ ↦ Matrix.isSymm_one, memDetLinfty_zero T,
      .of_forall fun _ ↦ Matrix.isSymm_zero⟩
  have hsimp : IsSimplifiedWeights T w := by
    refine ⟨rfl, ?_, .of_forall fun _ ↦ ⟨rfl, ?_, rfl, ?_⟩⟩ <;> ext i j <;> simp [w]
  have ha3 : IsAssumptionA3 hSW T c w := by
    refine ⟨1 / 2, by norm_num, fun u hu ↦ ?_⟩
    let Y := stateBSDEY hSW T c 0 0 u
    let Z := stateBSDEZ hSW T c 0 0 u
    obtain ⟨hY_ae, hZ_ae, hEY_t, hEZ_t⟩ := stateBSDE_zero_coeffs_eq_zero hSW
      (isStateBSDESol_stateBSDE hSW ⟨hc, memProgressiveL2_zero _ _ T⟩ (memAtTimeL2_zero _ _ T) hu)
    have hY_prod : Function.uncurry Y =ᵐ[(timeMeasure T).prod stdWienerInfinitePi] 0 :=
      ae_prod_eq_of_ae_eq_on_Icc hY_ae
    have hJ : homogCostFunctional hSW T c w 0 u =
        (1 / 2 : ℝ) * expectedTimeEnergy stdWienerInfinitePi T u := by
      rw [homogCostFunctional_def, costFunctional_def, quadraticCostOfTriple_def]
      have hp : ∫ p, runningQuadForm (w.Q p.1) (w.S1 p.1) (w.S2 p.1) (w.R11 p.1) (w.R12 p.1)
          (w.R22 p.1) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2)
          ∂((timeMeasure T).prod stdWienerInfinitePi) =
          expectedTimeEnergy stdWienerInfinitePi T u := by
        rw [expectedTimeEnergy_apply]
        refine integral_congr_ae ?_
        filter_upwards [hY_prod, hZ_ae] with p hYp hZp
        change Y p.1 p.2 = 0 at hYp; change Z p.1 p.2 = 0 at hZp
        rw [hYp, hZp]; simp [runningQuadForm_def, w]
      have ht : ∫ t, runningQuadForm (w.QHat t) (w.S1Hat t) (w.S2Hat t) (w.R11Hat t)
          (w.R12Hat t) (w.R22Hat t) (expectedProcess stdWienerInfinitePi Y t)
          (expectedProcess stdWienerInfinitePi Z t) (expectedProcess stdWienerInfinitePi u t)
          ∂(timeMeasure T) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_timeMeasure_mem_Ioc T, hEZ_t] with t ht htZ
        have htY : expectedProcess stdWienerInfinitePi Y t = 0 := hEY_t t ht.2
        rw [htY, htZ]; simp [runningQuadForm_def, w]
      have hG0 : w.G = 0 := rfl
      have hGH0 : w.GHat = 0 := rfl
      simp only [hG0, hGH0, NonhomogTerms.zero_g, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
        NonhomogTerms.zero_rho2, Pi.zero_apply, zero_matVecMul, inner_zero_left, integral_zero,
        mul_zero, add_zero, zero_add] at hp ht ⊢
      rw [hp, ht, add_zero]
    rw [hJ]
  let g : ℝ → ℝ := fun t ↦ 9401 + 800 * t
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (g t) - 100
  let PiMat : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ φ t • 1
  let PiTilde : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 : ℝ) • 1
  have hg_pos : ∀ t ∈ Icc (0 : ℝ) 1, (8100 : ℝ) ≤ g t :=
    fun t ht ↦ by dsimp [g]; linarith [ht.1]
  have hφ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (400 / Real.sqrt (g t)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hgt : 0 < g t := lt_of_lt_of_le (by norm_num) (hg_pos t ht)
    have hdg : HasDerivAt g 800 t := by
      simpa [g] using ((hasDerivAt_id t).const_mul 800).const_add 9401
    have hds := (hdg.sqrt hgt.ne').sub_const 100
    exact hds.congr_deriv (by field_simp; ring)
  have hPi_ac : AbsolutelyContinuousOnInterval PiMat 0 (T : ℝ) :=
    ac_scalarMat_of_hasDerivAt (T := T) hφ_deriv (K := 400) fun t ht ↦ by
      rw [show (T : ℝ) = 1 from rfl, uIcc_of_le zero_le_one] at ht
      have hs : 90 ≤ Real.sqrt (g t) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 90)]
        exact Real.sqrt_le_sqrt (le_trans (by norm_num : (90 : ℝ) ^ 2 ≤ 8100) (hg_pos t ht))
      rw [abs_of_nonneg (by positivity)]
      exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)
  have hPi : IsForwardRiccati1Sol T c w 1 PiMat := by
    refine ⟨hPi_ac, fun _ _ ↦ Matrix.isSymm_one.smul _, ?_, ?_, ?_⟩
    · have hg1 : g 1 = 101 ^ 2 := by dsimp [g]; norm_num
      simp [PiMat, T, φ, hg1, show (101 - 100 : ℝ) = 1 by norm_num]
    · rw [hsimp.isUniformlyPosDefOn_forwardRiccatiBlockR1_iff]
      refine ⟨?_, ?_⟩
      · rw [show (fun t ↦ w.R11 t + PiMat t) = fun t ↦ Real.sqrt (g t) • 1 from funext fun t ↦ by
          simp [w, PiMat, φ, ← add_smul]]
        exact isUniformlyPosDefOn_scalarMat (by norm_num : (0 : ℝ) < 90) fun t ht ↦ by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 90)]
          exact Real.sqrt_le_sqrt
            (le_trans (by norm_num : (90 : ℝ) ^ 2 ≤ 8100) (hg_pos t (by simpa [T] using ht)))
      · rw [show w.R22 = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl]
        exact isUniformlyPosDefOn_one_mat
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := by simpa [T] using ht
      have hgt : 0 < g t := lt_of_lt_of_le (by norm_num) (hg_pos t ht01)
      have hsq_ne : Real.sqrt (g t) ≠ 0 := (Real.sqrt_pos.mpr hgt).ne'
      have h11 : IsUnit (w.R11 t + PiMat t) := by
        rw [show w.R11 t + PiMat t = Real.sqrt (g t) • 1 by simp [w, PiMat, φ, ← add_smul]]
        exact isUnit_scalarMat hsq_ne
      have hrhs := forwardRiccati1RHS_eq_of_simplified c w t (PiMat t) rfl rfl h11 isUnit_one
      rw [show c.A t = 0 from rfl, show c.C t = 0 from rfl, show c.B t = 0 from rfl,
        show w.S2 t = 0 from rfl, show w.R22 t = 1 from rfl, show w.S1 t = (20 : ℝ) • 1 from rfl,
        show w.R11 t + PiMat t = Real.sqrt (g t) • 1 by simp [w, PiMat, φ, ← add_smul]] at hrhs
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero, Matrix.transpose_smul,
        Matrix.transpose_one, add_zero, zero_add] at hrhs
      rw [scalarMat_quad_smul hsq_ne, zero_sub, neg_neg,
        show (20 * (Real.sqrt (g t))⁻¹ * 20 : ℝ) = 400 / Real.sqrt (g t) by ring] at hrhs
      rw [hrhs]
      exact (hφ_deriv t (by rw [uIcc_of_le zero_le_one]; exact ht01)).smul_const 1
  have hPT : IsForwardRiccati2Sol T c w 1 PiMat PiTilde :=
    isForwardRiccati2Sol_const_scalar_of_zero_tilde hsimp
      (fun _ ↦ by ext i j; simp [w]) (fun _ ↦ by ext i j; simp [w])
      (fun _ ↦ by ext i j; simp [w]) (fun _ ↦ by ext i j; simp [c])
      (fun _ ↦ by ext i j; simp [c]) (fun _ ↦ by ext i j; simp [c])
      (fun _ ↦ by ext i j; simp [w]) (fun _ ↦ by ext i j; simp [w])
      (r := fun t ↦ Real.sqrt (g t))
      (fun t ↦ by ext i j; fin_cases i; fin_cases j; simp [w, PiMat, φ])
      (fun t ht ↦ by
        rw [← Real.sqrt_sq zero_le_one]
        exact Real.sqrt_le_sqrt
          (le_trans (by norm_num : (1 : ℝ) ^ 2 ≤ 8100) (hg_pos t (by simpa [T] using ht))))
  refine ⟨T, c, w, hc, hw, hsimp, ha3, PiMat, PiTilde, hPi, hPT,
    fun ξ hξ ↦ forwardValueFunction_nonneg_of_fluct_triv hSW hc hw zero_le_one hPi hPT hξ, ?_⟩
  apply not_posSemidef_scalarMat_neg
  have hg0 : Real.sqrt (g 0) < 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    dsimp [g]; norm_num
  dsimp [φ]; linarith

/-- **Erratum 1b (Prop. 3.3 failure for all `lam > 0` & Thm. 3.4 backward Riccati blow-up)**:
Under `IsStandardWienerFiltration` (trivial $\mathcal{F}_0$), there exist a horizon $T = 2$,
coefficients `c`, and simplified weights `w` satisfying Assumptions `A1`–`A3` such that:
1. For every $\lambda > 0$, the forward Riccati equations admit global solutions
   $(\Pi_\lambda, \widetilde{\Pi}_\lambda)$ with $\Pi_\lambda(0) < -\frac{1}{2} < 0$ (not
   positive semidefinite).
2. The backward Riccati equation `\eqref{eq.RE1}` admits no global solution on $[0, 2]$ (finite-time
   blow-up at $t = 1$), proving that Theorem 3.4's initial-positivity hypothesis `hPi0` in
   `theorem_backwardRiccati_solvability` is genuinely necessary. -/
theorem erratum1b_prop3_3_all_lam_and_thm3_4_counterexample :
    ∃ (T : ℝ≥0) (c : MeanFieldCoeffs 1 1) (w : MeanFieldWeights 1 1),
      IsBoundedCoeffs T c ∧ IsBoundedSymmWeights T w ∧ IsSimplifiedWeights T w ∧
      IsAssumptionA3 isStandardWienerFiltration_gluedWiener_natural T c w ∧
      (∀ lam > 0, ∃ PiMat PiTilde : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
        IsForwardRiccati1Sol T c w lam PiMat ∧
        IsForwardRiccati2Sol T c w lam PiMat PiTilde ∧
        (∀ ξ, MemAtTimeL2
          (Filtration.natural gluedWienerProcess
            (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable))
          stdWienerInfinitePi 0 ξ →
          0 ≤ forwardValueFunction isStandardWienerFiltration_gluedWiener_natural T c w lam ξ) ∧
        ¬ (PiMat 0).PosSemidef) ∧
      ¬ ∃ Υ, IsBackwardRiccati1Sol T c w Υ := by
  let hSW := isStandardWienerFiltration_gluedWiener_natural
  have := hSW.isProbabilityMeasure
  let T : ℝ≥0 := 2
  let c : MeanFieldCoeffs 1 1 :=
    { A := 0, AHat := 0, B := fun _ ↦ 1, BHat := fun _ ↦ -1, C := 0, CHat := 0 }
  let w : MeanFieldWeights 1 1 :=
    { G := 0, GHat := 0, Q := 0, QHat := 0, S1 := 0, S1Hat := 0, S2 := fun _ ↦ 1,
      S2Hat := fun _ ↦ -1, R11 := fun _ ↦ (2 : ℝ) • 1, R11Hat := 0, R12 := 0,
      R12Hat := 0, R22 := fun _ ↦ 1, R22Hat := 0 }
  have hc : IsBoundedCoeffs T c :=
    ⟨memDetLinfty_zero T, memDetLinfty_zero T, memDetLinfty_const T _, memDetLinfty_const T _,
      memDetLinfty_zero T, memDetLinfty_zero T⟩
  have hw : IsBoundedSymmWeights T w := by
    refine ⟨Matrix.isSymm_zero, Matrix.isSymm_zero, memDetLinfty_zero T,
      .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T,
      .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T, memDetLinfty_zero T,
      memDetLinfty_const T _, memDetLinfty_const T _,
      memDetLinfty_const T _, .of_forall fun _ ↦ Matrix.isSymm_one.smul 2, memDetLinfty_zero T,
      .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T, memDetLinfty_zero T,
      memDetLinfty_const T _, .of_forall fun _ ↦ Matrix.isSymm_one, memDetLinfty_zero T,
      .of_forall fun _ ↦ Matrix.isSymm_zero⟩
  have hsimp : IsSimplifiedWeights T w := by
    refine ⟨rfl, ?_, .of_forall fun _ ↦ ⟨rfl, ?_, rfl, ?_⟩⟩ <;> ext i j <;> simp [w]
  have ha3 : IsAssumptionA3 hSW T c w := by
    refine ⟨1 / 2, by norm_num, fun u hu ↦ ?_⟩
    let Y := stateBSDEY hSW T c 0 0 u
    let Z := stateBSDEZ hSW T c 0 0 u
    have hsol := isStateBSDESol_stateBSDE hSW ⟨hc, memProgressiveL2_zero _ _ T⟩
      (memAtTimeL2_zero _ _ T) hu
    obtain ⟨Y₀, hY_ito⟩ := hsol.2.2.2
    have hEY0_val : (∫ ω, Y₀ ω ∂stdWienerInfinitePi).ofLp 0 = 0 := by
      obtain ⟨bi, _, hbi, _, hi⟩ := hY_ito.2.2.2.2.2 0
      have hint := hi.integral_eq hSW.ae_continuous T
      rw [min_self] at hint
      have hYT0 : ∫ ω, (Y T ω).ofLp 0 ∂stdWienerInfinitePi = 0 := by
        refine integral_eq_zero_of_ae (hsol.2.2.1.mono fun ω hω ↦ ?_)
        dsimp only [Y]
        rw [hω]; simp
      have hbi_eq : Function.uncurry bi =ᵐ[(timeMeasure T).prod stdWienerInfinitePi]
          fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
            (u p.1 p.2 - expectedProcess stdWienerInfinitePi u p.1).ofLp 0 := by
        filter_upwards [hbi] with p hp
        dsimp only [Function.uncurry] at hp ⊢
        rw [hp]
        simp [c, neg_matVecMul, one_matVecMul, sub_eq_add_neg]
      have hu_sub_int : Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
          (u p.1 p.2 - expectedProcess stdWienerInfinitePi u p.1).ofLp 0)
          ((timeMeasure T).prod stdWienerInfinitePi) :=
        (memLp_coord_timeMeasure le_rfl (hu.sub hu.expectedProcess).2 0).integrable one_le_two
      have hbi_0 : ∫ p, bi p.1 p.2 ∂((timeMeasure T).prod stdWienerInfinitePi) = 0 := by
        change ∫ p, Function.uncurry bi p ∂((timeMeasure T).prod stdWienerInfinitePi) = 0
        rw [integral_congr_ae hbi_eq, integral_prod _ hu_sub_int]
        refine integral_eq_zero_of_ae ((ae_memLp_two_of_memProgressiveL2 hu).mono fun t hut ↦ ?_)
        have hi_u : Integrable (fun ω ↦ (u t ω).ofLp 0) stdWienerInfinitePi :=
          (EuclideanSpace.proj (0 : Fin 1) :
            EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).integrable_comp (hut.integrable one_le_two)
        have hproj := (EuclideanSpace.proj (0 : Fin 1)).integral_comp_comm
          (hut.integrable one_le_two)
        change ∫ ω, (u t ω).ofLp 0 ∂stdWienerInfinitePi =
          (∫ ω, u t ω ∂stdWienerInfinitePi).ofLp 0 at hproj
        simp only [PiLp.sub_apply, Pi.zero_apply]
        rw [integral_sub hi_u (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
          one_mul, expectedProcess_apply, hproj, sub_self]
      rw [hYT0, hbi_0, add_zero] at hint
      have hcomp := (EuclideanSpace.proj (0 : Fin 1)).integral_comp_comm
        (hY_ito.memAtTimeL2_init.2.integrable one_le_two)
      change ∫ ω, (Y₀ ω).ofLp 0 ∂stdWienerInfinitePi =
        (∫ ω, Y₀ ω ∂stdWienerInfinitePi).ofLp 0 at hcomp
      exact hcomp.symm.trans hint.symm
    have hY0_ae0 : Y₀ =ᵐ[stdWienerInfinitePi] 0 := by
      refine (hSW.ae_eq_integral_of_memAtTimeL2_zero hY_ito.memAtTimeL2_init).mono fun ω hω ↦ ?_
      rw [hω]; ext i; fin_cases i; exact hEY0_val
    have hito_eq := hY_ito.integral_inner_eq hSW.ae_continuous hY_ito le_rfl
    have hYT_norm : ∫ ω, ⟪Y T ω, Y T ω⟫_ℝ ∂stdWienerInfinitePi = 0 := by
      refine integral_eq_zero_of_ae (hsol.2.2.1.mono fun ω hω ↦ ?_)
      dsimp only [Y]
      rw [hω]; simp
    have hY0_norm : ∫ ω, ⟪Y₀ ω, Y₀ ω⟫_ℝ ∂stdWienerInfinitePi = 0 := by
      refine integral_eq_zero_of_ae (hY0_ae0.mono fun ω hω ↦ ?_)
      change ⟪Y₀ ω, Y₀ ω⟫_ℝ = 0
      rw [hω, Pi.zero_apply, inner_zero_left]
    rw [hYT_norm, hY0_norm, zero_add] at hito_eq
    have hY_p := hsol.1.memProgressiveL2; have hZ_p := hsol.2.1
    have hb_eq : ∫ p, (⟪Y p.1 p.2, meanFieldBSDEDrift stdWienerInfinitePi c.A c.AHat c.C c.CHat
          (stateBSDEInhomog stdWienerInfinitePi c 0 u) Y Z p.1 p.2⟫_ℝ +
        ⟪meanFieldBSDEDrift stdWienerInfinitePi c.A c.AHat c.C c.CHat
          (stateBSDEInhomog stdWienerInfinitePi c 0 u) Y Z p.1 p.2, Y p.1 p.2⟫_ℝ +
        ⟪Z p.1 p.2, Z p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod stdWienerInfinitePi) =
        2 * ∫ p, ⟪u p.1 p.2 - expectedProcess stdWienerInfinitePi u p.1, Y p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod stdWienerInfinitePi) +
          expectedTimeEnergy stdWienerInfinitePi T Z := by
      have iUY : Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
          2 * ⟪u p.1 p.2 - expectedProcess stdWienerInfinitePi u p.1, Y p.1 p.2⟫_ℝ)
          ((timeMeasure T).prod stdWienerInfinitePi) :=
        ((hu.sub hu.expectedProcess).2.integrable_inner (𝕜 := ℝ) hY_p.2).const_mul 2
      have iZZ : Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ ‖Z p.1 p.2‖ ^ 2)
          ((timeMeasure T).prod stdWienerInfinitePi) := by
        simpa [Function.uncurry] using
          memLp_one_iff_integrable.mp (hZ_p.2.norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
      rw [expectedTimeEnergy_apply, ← integral_const_mul, ← integral_add iUY iZZ]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      have hdr : meanFieldBSDEDrift stdWienerInfinitePi c.A c.AHat c.C c.CHat
          (stateBSDEInhomog stdWienerInfinitePi c 0 u) Y Z p.1 p.2 =
          u p.1 p.2 - expectedProcess stdWienerInfinitePi u p.1 := by
        simp [meanFieldBSDEDrift_apply, stateBSDEInhomog_apply, c, neg_matVecMul,
          one_matVecMul, sub_eq_add_neg]
      dsimp only
      rw [hdr, real_inner_comm (Y p.1 p.2), real_inner_self_eq_norm_sq]; ring
    rw [hb_eq] at hito_eq
    have hcross : 2 * ∫ p, ⟪u p.1 p.2 - expectedProcess stdWienerInfinitePi u p.1, Y p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod stdWienerInfinitePi) =
        2 * ∫ p, ⟪u p.1 p.2, Y p.1 p.2⟫_ℝ ∂((timeMeasure T).prod stdWienerInfinitePi) -
          2 * ∫ t, ⟪expectedProcess stdWienerInfinitePi u t,
            expectedProcess stdWienerInfinitePi Y t⟫_ℝ ∂(timeMeasure T) := by
      have iuY : Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ ⟪u p.1 p.2, Y p.1 p.2⟫_ℝ)
          ((timeMeasure T).prod stdWienerInfinitePi) :=
        hu.2.integrable_inner (𝕜 := ℝ) hY_p.2
      have iEuY : Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
          ⟪expectedProcess stdWienerInfinitePi u p.1, Y p.1 p.2⟫_ℝ)
          ((timeMeasure T).prod stdWienerInfinitePi) :=
        hu.expectedProcess.2.integrable_inner (𝕜 := ℝ) hY_p.2
      have heq_sub : ∫ p, ⟪u p.1 p.2 - expectedProcess stdWienerInfinitePi u p.1, Y p.1 p.2⟫_ℝ
            ∂((timeMeasure T).prod stdWienerInfinitePi) =
          ∫ p, ⟪u p.1 p.2, Y p.1 p.2⟫_ℝ ∂((timeMeasure T).prod stdWienerInfinitePi) -
            ∫ p, ⟪expectedProcess stdWienerInfinitePi u p.1, Y p.1 p.2⟫_ℝ
              ∂((timeMeasure T).prod stdWienerInfinitePi) := by
        rw [← integral_sub iuY iEuY]
        exact integral_congr_ae (.of_forall fun p ↦ inner_sub_left _ _ _)
      rw [heq_sub, integral_prod _ iEuY]
      have ht_eq : ∫ t, ∫ ω, ⟪expectedProcess stdWienerInfinitePi u t, Y t ω⟫_ℝ
            ∂stdWienerInfinitePi ∂(timeMeasure T) =
          ∫ t, ⟪expectedProcess stdWienerInfinitePi u t,
            expectedProcess stdWienerInfinitePi Y t⟫_ℝ ∂(timeMeasure T) := by
        refine integral_congr_ae ((ae_memLp_two_of_memProgressiveL2 hY_p).mono fun t ht ↦ ?_)
        dsimp only
        let cl : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
          innerSL ℝ (expectedProcess stdWienerInfinitePi u t)
        change ∫ ω, cl (Y t ω) ∂stdWienerInfinitePi = cl (expectedProcess stdWienerInfinitePi Y t)
        rw [expectedProcess_apply]
        dsimp only [Y]
        exact cl.integral_comp_comm (ht.integrable one_le_two)
      rw [ht_eq]; ring
    have hJ : homogCostFunctional hSW T c w 0 u =
        (1 / 2 : ℝ) * (expectedTimeEnergy stdWienerInfinitePi T Z +
          expectedTimeEnergy stdWienerInfinitePi T u) := by
      rw [homogCostFunctional_def, costFunctional_def, quadraticCostOfTriple_def]
      have i2uY : Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
          2 * ⟪u p.1 p.2, Y p.1 p.2⟫_ℝ) ((timeMeasure T).prod stdWienerInfinitePi) :=
        (hu.2.integrable_inner (𝕜 := ℝ) hY_p.2).const_mul 2
      have i2ZZ : Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ 2 * ‖Z p.1 p.2‖ ^ 2)
          ((timeMeasure T).prod stdWienerInfinitePi) := by
        simpa [Function.uncurry] using (memLp_one_iff_integrable.mp
          (hZ_p.2.norm_rpow two_ne_zero ENNReal.ofNat_ne_top)).const_mul 2
      have iuu : Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ ‖u p.1 p.2‖ ^ 2)
          ((timeMeasure T).prod stdWienerInfinitePi) := by
        simpa [Function.uncurry] using
          memLp_one_iff_integrable.mp (hu.2.norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
      have i_lhs : Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
          2 * ⟪u p.1 p.2, Y p.1 p.2⟫_ℝ + 2 * ‖Z p.1 p.2‖ ^ 2)
          ((timeMeasure T).prod stdWienerInfinitePi) := i2uY.add i2ZZ
      have hp : ∫ p, runningQuadForm (w.Q p.1) (w.S1 p.1) (w.S2 p.1) (w.R11 p.1) (w.R12 p.1)
          (w.R22 p.1) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2)
          ∂((timeMeasure T).prod stdWienerInfinitePi) =
          2 * ∫ p, ⟪u p.1 p.2, Y p.1 p.2⟫_ℝ ∂((timeMeasure T).prod stdWienerInfinitePi) +
            2 * expectedTimeEnergy stdWienerInfinitePi T Z +
            expectedTimeEnergy stdWienerInfinitePi T u := by
        rw [expectedTimeEnergy_apply, expectedTimeEnergy_apply, ← integral_const_mul,
          ← integral_const_mul, ← integral_add i2uY i2ZZ, ← integral_add i_lhs iuu]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only
        simp [runningQuadForm_def, w, smul_matVecMul, real_inner_smul_left]
      have ht : ∫ t, runningQuadForm (w.QHat t) (w.S1Hat t) (w.S2Hat t) (w.R11Hat t)
          (w.R12Hat t) (w.R22Hat t) (expectedProcess stdWienerInfinitePi Y t)
          (expectedProcess stdWienerInfinitePi Z t) (expectedProcess stdWienerInfinitePi u t)
          ∂(timeMeasure T) =
          -(2 * ∫ t, ⟪expectedProcess stdWienerInfinitePi u t,
            expectedProcess stdWienerInfinitePi Y t⟫_ℝ ∂(timeMeasure T)) := by
        rw [← integral_const_mul, ← integral_neg]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        simp [runningQuadForm_def, w, neg_matVecMul, one_matVecMul]
      have hG0 : w.G = 0 := rfl
      have hGH0 : w.GHat = 0 := rfl
      simp only [hG0, hGH0, NonhomogTerms.zero_g, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
        NonhomogTerms.zero_rho2, Pi.zero_apply, zero_matVecMul, inner_zero_left, integral_zero,
        mul_zero, add_zero, zero_add] at hp ht ⊢
      rw [hp, ht]
      linarith
    rw [hJ]
    nlinarith [expectedTimeEnergy_nonneg stdWienerInfinitePi T Z]
  refine ⟨T, c, w, hc, hw, hsimp, ha3, fun lam hlam ↦ ?_, ?_⟩
  · let c₀ : ℝ := (lam + 1)⁻¹
    have hc₀_pos : 0 < c₀ := inv_pos.mpr (by linarith)
    let φ : ℝ → ℝ := fun t ↦ (c₀ + (2 - t))⁻¹ - 1
    let PiMat : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ φ t • 1
    let PiTilde : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ lam • 1
    have hφ_deriv : ∀ t ∈ uIcc (0 : ℝ) 2, HasDerivAt φ ((c₀ + (2 - t))⁻¹ ^ 2) t :=
      hasDerivAt_inv_add_sub hc₀_pos zero_le_two
    have hPi_ac : AbsolutelyContinuousOnInterval PiMat 0 (T : ℝ) :=
      ac_scalarMat_of_hasDerivAt (T := T) hφ_deriv (K := c₀⁻¹ ^ 2) fun t ht ↦ by
        rw [show (T : ℝ) = 2 from rfl, uIcc_of_le zero_le_two] at ht
        have hden_le : c₀ ≤ c₀ + (2 - t) := by linarith [ht.2]
        have hinv : (c₀ + (2 - t))⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀_pos hden_le
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le hc₀_pos hden_le).le) hinv 2
    have hr11 (t : ℝ) : w.R11 t + PiMat t = ((c₀ + (2 - t))⁻¹ + 1) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp [w, PiMat, φ]; ring
    have hPi : IsForwardRiccati1Sol T c w lam PiMat := by
      refine ⟨hPi_ac, fun _ _ ↦ Matrix.isSymm_one.smul _, ?_, ?_, ?_⟩
      · simp [PiMat, T, φ, c₀]
      · rw [hsimp.isUniformlyPosDefOn_forwardRiccatiBlockR1_iff]
        refine ⟨?_, ?_⟩
        · rw [show (fun t ↦ w.R11 t + PiMat t) = fun t ↦ ((c₀ + (2 - t))⁻¹ + 1) • 1 from
            funext hr11]
          exact isUniformlyPosDefOn_scalarMat one_pos fun t ht ↦ by
            have ht2 : t ≤ 2 := by simpa [T] using ht.2
            have hinv : 0 ≤ (c₀ + (2 - t))⁻¹ := inv_nonneg.mpr (by linarith)
            linarith
        · rw [show w.R22 = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl]
          exact isUniformlyPosDefOn_one_mat
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have ht2 : t ∈ Icc (0 : ℝ) 2 := by simpa [T] using ht
        have hden : 0 < c₀ + (2 - t) := by linarith [ht2.2]
        have h11 : IsUnit (w.R11 t + PiMat t) := by
          rw [hr11 t]
          exact isUnit_scalarMat (by linarith [inv_pos.mpr hden])
        have hrhs := forwardRiccati1RHS_eq_of_simplified c w t (PiMat t) rfl rfl h11 isUnit_one
        rw [show c.A t = 0 from rfl, show c.C t = 0 from rfl, show w.S1 t = 0 from rfl,
          show c.B t = 1 from rfl, show w.S2 t = 1 from rfl, show w.R22 t = 1 from rfl] at hrhs
        simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero, add_zero, zero_add,
          Matrix.transpose_one, Matrix.one_mul, inv_one, Matrix.mul_one, neg_sub, sub_zero,
          PiMat, φ] at hrhs
        have hsq : ((c₀ + (2 - t))⁻¹ - 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 =
            (c₀ + (2 - t))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; fin_cases i; fin_cases j; simp
        rw [hsq] at hrhs
        have hprod : ((c₀ + (2 - t))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ *
            ((c₀ + (2 - t))⁻¹ • 1) = ((c₀ + (2 - t))⁻¹ ^ 2) • 1 := by
          ext i j; fin_cases i; fin_cases j; simp [pow_two]
        rw [hprod] at hrhs
        rw [hrhs]
        exact (hφ_deriv t (by rw [uIcc_of_le zero_le_two]; exact ht2)).smul_const 1
    have hPT : IsForwardRiccati2Sol T c w lam PiMat PiTilde :=
      isForwardRiccati2Sol_const_scalar_of_zero_tilde hsimp
        (fun _ ↦ by ext i j; simp [w]) (fun _ ↦ by ext i j; simp [w])
        (fun _ ↦ by ext i j; simp [w]) (fun _ ↦ by ext i j; simp [c])
        (fun _ ↦ by ext i j; simp [c]) (fun _ ↦ by ext i j; simp [c])
        (fun _ ↦ by ext i j; simp [w]) (fun _ ↦ by ext i j; simp [w])
        (fun t ↦ by simpa [w] using hr11 t)
        (fun t ht ↦ by
          have ht2 : t ≤ 2 := by simpa [T] using ht.2
          have hinv : 0 ≤ (c₀ + (2 - t))⁻¹ := inv_nonneg.mpr (by linarith)
          linarith)
    refine ⟨PiMat, PiTilde, hPi, hPT,
      fun ξ hξ ↦ forwardValueFunction_nonneg_of_fluct_triv hSW hc hw hlam.le hPi hPT hξ, ?_⟩
    apply not_posSemidef_scalarMat_neg
    have h2lt : (2 : ℝ) < c₀ + 2 := by
      dsimp [c₀]; linarith [inv_pos.mpr (by linarith : 0 < lam + 1)]
    have hinv_lt : (c₀ + (2 - 0))⁻¹ < 1 := by
      rw [sub_zero]
      exact (inv_lt_one_iff₀.mpr (Or.inr (by linarith))).trans_le le_rfl
    dsimp [φ]; linarith
  · rintro ⟨Υ, hΥ⟩
    let cl0 : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        1 (fun M ↦ by
          change |M 0 0| ≤ 1 * ‖M‖
          rw [one_mul]; exact abs_apply_le_frobenius_norm M 0 0)
    let f : ℝ → ℝ := fun t ↦ 1 + Υ t 0 0
    have hΥ_ac : AbsolutelyContinuousOnInterval Υ 0 (T : ℝ) := hΥ.1
    have hf_ac02 : AbsolutelyContinuousOnInterval f 0 2 :=
      (LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval.add
        (hΥ_ac.comp_of_contDiffAt (φ := cl0) fun _ _ ↦ cl0.contDiff.contDiffAt)
    have hf_ac : AbsolutelyContinuousOnInterval f 1 2 :=
      hf_ac02.mono (by
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2), uIcc_of_le zero_le_two]
        exact Icc_subset_Icc_left (by norm_num))
    have hf_cont : ContinuousOn f (Icc 1 2) := by
      simpa only [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hf_ac.continuousOn
    have hf_deriv : ∀ᵐ t ∂volume.restrict (Icc (1 : ℝ) 2), HasDerivAt f (-(f t ^ 2)) t := by
      have hsub : Icc (1 : ℝ) 2 ⊆ Icc (0 : ℝ) T := by
        simpa [T] using Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hΥ.2.2.2.2.2,
        ae_restrict_mem measurableSet_Icc] with t hd ht
      have hd_cl := (cl0.hasFDerivAt.comp_hasDerivAt t hd).const_add 1
      have hrhs : backwardRiccati1RHS c w t (Υ t) = -((1 + (Υ t)ᵀ) * (1 + Υ t)) := by
        rw [backwardRiccati1RHS_def]
        simp [c, w, Matrix.transpose_add, Matrix.transpose_one]
      have hsym : (Υ t).IsSymm := hΥ.2.1 t (hsub ht)
      have hcl0 : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, cl0 M = M 0 0 := fun _ ↦ rfl
      have hsq : cl0 (backwardRiccati1RHS c w t (Υ t)) = -(f t ^ 2) := by
        rw [hrhs, hcl0]
        simp only [hsym.eq, Matrix.neg_apply, neg_inj]
        rw [Matrix.mul_apply, Fin.sum_univ_one]
        simp [f, pow_two]
      exact hd_cl.congr_deriv hsq
    let g : ℝ → ℝ := fun t ↦ (t - 1) * f t - 1
    have ht1_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t - 1) 1 2 :=
      (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).sub
        (LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval
    have hg_ac : AbsolutelyContinuousOnInterval g 1 2 :=
      (ht1_ac.mul hf_ac).sub (LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval
    have hg_cont : ContinuousOn g (Icc 1 2) := by
      simpa only [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hg_ac.continuousOn
    have hg_deriv : ∀ᵐ t ∂volume.restrict (Icc (1 : ℝ) 2), HasDerivAt g (-(f t * g t)) t := by
      filter_upwards [hf_deriv] with t hft
      have hmul := ((hasDerivAt_id t).sub_const 1).fun_mul hft
      exact (hmul.sub_const 1).congr_deriv (by dsimp [g]; ring)
    have hfg_int : IntegrableOn (fun t ↦ -(f t * g t)) (Icc 1 2) :=
      (hf_cont.mul hg_cont).neg.integrableOn_Icc
    have hg_eq :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        (by norm_num : (1 : ℝ) ≤ 2) hfg_int).mp ⟨hg_ac, hg_deriv⟩
    have hg2 : g 2 = 0 := by
      have hΥ2 : Υ 2 = 0 := by simpa [T] using hΥ.2.2.1
      simp [g, f, hΥ2]; norm_num
    have hgron : ∀ t ∈ Icc (1 : ℝ) 2, ‖g t‖ ≤ 0 * Real.exp (∫ s in t..2, |f s|) :=
      ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hg_cont.norm
        hf_cont.abs.integrableOn_Icc (.of_forall fun _ ↦ abs_nonneg _) fun t ht ↦ by
        rw [zero_add, hg_eq t ht, hg2, zero_sub, intervalIntegral.integral_neg, neg_neg]
        refine (intervalIntegral.norm_integral_le_of_norm_le ht.2
          (.of_forall fun s _ ↦ by rw [norm_mul, Real.norm_eq_abs]) ?_)
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          ((hf_cont.abs.mul hg_cont.norm).integrableOn_Icc.mono_set (Icc_subset_Icc_left ht.1))
    have hg1_le := hgron 1 ⟨le_rfl, by norm_num⟩
    have hg1_val : g 1 = -1 := by simp [g]
    rw [hg1_val, norm_neg, norm_one, zero_mul] at hg1_le
    linarith

end BackwardRiccatiExistence

end Papers.arxiv_2412_20650

end

