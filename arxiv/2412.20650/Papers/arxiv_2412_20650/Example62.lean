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

public import Papers.arxiv_2412_20650.OptimalValue

import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 5 Example 6.2 and Equivalent-Weight Erratum (`lines 1544–1652`)

This module formalizes Example 6.2 from Section 5 (`\section{Examples}`, `lines 1544–1652`)
of Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of mean-field backward
stochastic differential equation* (`arXiv:2412.20650v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_20650.example62Coeffs`,
- `Papers.arxiv_2412_20650.example62Weights`,
- `Papers.arxiv_2412_20650.example62_cost_formula`,
- `Papers.arxiv_2412_20650.example62_equivWeights_h0`,
- `Papers.arxiv_2412_20650.example62_isAssumptionA3`,
- `Papers.arxiv_2412_20650.example62_forward_initial_posSemidef`,
- `Papers.arxiv_2412_20650.example62_backwardRiccati_solvability`,
- `Papers.arxiv_2412_20650.example62_optimalControl_and_value`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`): Section 5, Example 6.2
  (`lines 1544–1652`, `\eqref{eq.APP2RE1}`, `\eqref{eq.APP2RE2}`).
- **Erratum 3 (`line 1600`)**: for $h_0 = (H_0, \widetilde{H}_0) = (3, 2)$ and
  $\widetilde{R}_{11} = -1$, the general formula `\eqref{eq:equicoeff}` (`line 1333`) gives
  $\widetilde{N}_{1, h_0} = \widetilde{R}_{11} + H_0 = -1 + 3 = 2$, whereas `line 1600` prints
  $\widetilde{N}_{1, h} = 1$ (using $\widetilde{H}_0 = 2$ instead of $H_0 = 3$). Because both $1$
  and $2$ are strictly positive, the uniform convexity deduction at `lines 1603–1607` remains valid.
  Both the exact identity `wh.R11Tilde t = (2 : ℝ) • 1` and the inequality `wh.R11Tilde t ≠ 1` are
  proved in `example62_equivWeights_h0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section Example62

private lemma isUniformlyPosDefOn_scalarMat62 {T : ℝ≥0} {f : ℝ → ℝ}
    {α : ℝ} (hα : 0 < α) (hle : ∀ t ∈ Icc (0 : ℝ) T, α ≤ f t) :
    IsUniformlyPosDefOn T (fun t ↦ f t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  refine (isUniformlyPosDefOn_iff_ae_posSemidef T _).mpr ⟨α, hα, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [← sub_smul]
  exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr (hle t ht))

private lemma ac_const_mat62 (M : Matrix (Fin 1) (Fin 1) ℝ) (T : ℝ≥0) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ M) 0 T :=
  (show LipschitzOnWith 0 (fun _ : ℝ ↦ M) (uIcc (0 : ℝ) T) from
    fun _ _ _ _ ↦ by simp).absolutelyContinuousOnInterval

private lemma matFin1_eq_smul_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M = (M 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp

private def entry00CLM62 : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun M ↦ by
      change ‖M 0 0‖ ≤ 1 * ‖M‖
      simpa only [one_mul] using Matrix.norm_apply_le_frobenius_norm M 0 0

private lemma hasDerivAt_entry00_62 {U : ℝ → Matrix (Fin 1) (Fin 1) ℝ}
    {U' : Matrix (Fin 1) (Fin 1) ℝ} {t : ℝ} (hU : HasDerivAt U U' t) :
    HasDerivAt (fun s ↦ U s 0 0) (U' 0 0) t :=
  (entry00CLM62.hasFDerivAt.comp_hasDerivAt t hU).congr_deriv rfl

private lemma expectedTimeEnergy_eq_fluct_add_mean62 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0} {c : MeanFieldCoeffs 1 1}
    (hc : IsBoundedCoeffs T c) {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hu : MemProgressiveL2 ℱ P T u) :
    expectedTimeEnergy P T u =
      ∫ p : ℝ≥0 × Ω, ‖u p.1 p.2 - expectedProcess P u p.1‖ ^ 2 ∂((timeMeasure T).prod P) +
        ∫ t : ℝ≥0, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) := by
  have := hSW.isProbabilityMeasure
  let wId : MeanFieldWeights 1 1 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ ↦ 1, 0⟩
  have hwId : IsBoundedSymmWeights T wId :=
    ⟨Matrix.isSymm_zero, Matrix.isSymm_zero, memDetLinfty_zero T,
      .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T,
      .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T, memDetLinfty_zero T,
      memDetLinfty_zero T, memDetLinfty_zero T, memDetLinfty_zero T,
      .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T,
      .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T, memDetLinfty_zero T,
      memDetLinfty_const T 1, .of_forall fun _ ↦ Matrix.isSymm_one, memDetLinfty_zero T,
      .of_forall fun _ ↦ Matrix.isSymm_zero⟩
  have hcA1 : IsAssumptionA1 ℱ P T c 0 := ⟨hc, memProgressiveL2_zero ℱ P T⟩
  let Y := stateBSDEY hSW T c 0 0 u
  let Z := stateBSDEZ hSW T c 0 0 u
  have hY0 := memAtTimeL2_stateBSDEY_zero hSW hcA1 (memAtTimeL2_zero ℱ P T) hu
  have hY := (memContinuousL2_stateBSDEY hSW hcA1 (memAtTimeL2_zero ℱ P T) hu).memProgressiveL2
  have hZ := memProgressiveL2_stateBSDEZ hSW hcA1 (memAtTimeL2_zero ℱ P T) hu
  have hsplit := quadraticCostOfTriple_eq_fluct_add_mean hwId (nh := (0 : NonhomogTerms Ω 1 1))
    hY0 hY hZ hu
  have hLHS : quadraticCostOfTriple P T wId 0 Y Z u =
      (1 / 2 : ℝ) * expectedTimeEnergy P T u := by
    rw [quadraticCostOfTriple_def, expectedTimeEnergy_def]
    simp only [wId, NonhomogTerms.zero_g, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
      NonhomogTerms.zero_rho2, Pi.zero_apply, zero_matVecMul, inner_zero_left, integral_zero,
      mul_zero, add_zero, zero_add]
    have hp : ∫ p : ℝ≥0 × Ω, runningQuadForm 0 0 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2) ∂((timeMeasure T).prod P) =
        ∫ p : ℝ≥0 × Ω, ‖u p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      simp [runningQuadForm_def]
    have ht : ∫ t : ℝ≥0, runningQuadForm 0 0 0 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)
          (expectedProcess P Y t) (expectedProcess P Z t) (expectedProcess P u t)
          ∂(timeMeasure T) = 0 := by
      simp [runningQuadForm_def]
    rw [hp, ht, add_zero]
  have hRHS : quadraticCostOfTriple P T wId 0 Y Z u =
      (1 / 2 : ℝ) * (∫ p : ℝ≥0 × Ω, ‖u p.1 p.2 - expectedProcess P u p.1‖ ^ 2
          ∂((timeMeasure T).prod P) +
        ∫ t : ℝ≥0, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T)) := by
    rw [hsplit]
    simp only [wId, NonhomogTerms.zero_g, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
      NonhomogTerms.zero_rho2, Pi.zero_apply, zero_matVecMul, inner_zero_left, integral_zero,
      mul_zero, add_zero, zero_add, MeanFieldWeights.GTilde_def, MeanFieldWeights.QTilde_apply,
      MeanFieldWeights.S1Tilde_apply, MeanFieldWeights.S2Tilde_apply,
      MeanFieldWeights.R11Tilde_apply, MeanFieldWeights.R12Tilde_apply,
      MeanFieldWeights.R22Tilde_apply]
    have hp : ∫ p : ℝ≥0 × Ω, runningQuadForm 0 0 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (Y p.1 p.2 - expectedProcess P Y p.1) (Z p.1 p.2 - expectedProcess P Z p.1)
          (u p.1 p.2 - expectedProcess P u p.1) ∂((timeMeasure T).prod P) =
        ∫ p : ℝ≥0 × Ω, ‖u p.1 p.2 - expectedProcess P u p.1‖ ^ 2 ∂((timeMeasure T).prod P) := by
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      simp [runningQuadForm_def]
    have ht : ∫ t : ℝ≥0, runningQuadForm 0 0 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (expectedProcess P Y t) (expectedProcess P Z t) (expectedProcess P u t)
          ∂(timeMeasure T) =
        ∫ t : ℝ≥0, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T) := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp [runningQuadForm_def]
    rw [hp, ht]
  linarith

/-- State BSDE coefficients of Example 6.2 (`line 1547` of `main.tex`):
$dY = (Y + \mathbb{E}[Y] + u + \mathbb{E}[u] + Z)\,dt + Z\,dW$ on $[0, 1]$. -/
def example62Coeffs : MeanFieldCoeffs 1 1 where
  A := fun _ ↦ 1
  AHat := fun _ ↦ 1
  B := fun _ ↦ 1
  BHat := fun _ ↦ 1
  C := fun _ ↦ 1
  CHat := 0

/-- Cost weighting matrices of Example 6.2 (`lines 1554–1555` of `main.tex`):
$J(\xi; u) = \frac{1}{2}\mathbb{E}[\int_0^1 (-8YZ - 6Yu - 2Z^2 + u^2 +
4\mathbb{E}[Y]\mathbb{E}[Z] - 2\mathbb{E}[Y]\mathbb{E}[u] + \mathbb{E}[Z]^2)\,dt]$. -/
def example62Weights : MeanFieldWeights 1 1 where
  G := 0
  GHat := 0
  Q := 0
  QHat := 0
  S1 := fun _ ↦ (-4 : ℝ) • 1
  S1Hat := fun _ ↦ (2 : ℝ) • 1
  S2 := fun _ ↦ (-3 : ℝ) • 1
  S2Hat := fun _ ↦ (-1 : ℝ) • 1
  R11 := fun _ ↦ (-2 : ℝ) • 1
  R11Hat := fun _ ↦ 1
  R12 := 0
  R12Hat := 0
  R22 := fun _ ↦ 1
  R22Hat := 0

/-- Boundedness of `example62Coeffs`. -/
theorem example62_isBoundedCoeffs : IsBoundedCoeffs 1 example62Coeffs :=
  ⟨memDetLinfty_const 1 _, memDetLinfty_const 1 _, memDetLinfty_const 1 _,
    memDetLinfty_const 1 _, memDetLinfty_const 1 _, memDetLinfty_zero 1⟩

/-- Boundedness and symmetry of `example62Weights`. -/
theorem example62_isBoundedSymmWeights : IsBoundedSymmWeights 1 example62Weights :=
  ⟨Matrix.isSymm_zero, Matrix.isSymm_zero, memDetLinfty_zero 1,
    .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero 1,
    .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_const 1 _, memDetLinfty_const 1 _,
    memDetLinfty_const 1 _, memDetLinfty_const 1 _, memDetLinfty_const 1 _,
    .of_forall fun _ ↦ Matrix.isSymm_one.smul _, memDetLinfty_const 1 _,
    .of_forall fun _ ↦ Matrix.isSymm_one, memDetLinfty_zero 1, memDetLinfty_zero 1,
    memDetLinfty_const 1 _, .of_forall fun _ ↦ Matrix.isSymm_one,
    memDetLinfty_zero 1, .of_forall fun _ ↦ Matrix.isSymm_zero⟩

/-- `example62Weights` satisfies `\eqref{eq: simcoeff}`. -/
theorem example62_isSimplifiedWeights : IsSimplifiedWeights 1 example62Weights :=
  ⟨rfl, by ext i j; simp [example62Weights],
    .of_forall fun _ ↦ ⟨rfl, by ext i j; simp [example62Weights], rfl,
      by ext i j; simp [example62Weights]⟩⟩

/-- Strict positive definiteness of `R22 = 1` and `\widetilde{R}_{22} = 1` in Example 6.2. -/
theorem example62_isUniformlyPosDefOn_R22 :
    IsUniformlyPosDefOn 1 example62Weights.R22 ∧
      IsUniformlyPosDefOn 1 example62Weights.R22Tilde := by
  have h1 : example62Weights.R22 = fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext t i j; simp [example62Weights]
  have h2 : example62Weights.R22Tilde = fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext t i j; fin_cases i; fin_cases j; simp [example62Weights]
  rw [h1, h2]
  exact ⟨isUniformlyPosDefOn_scalarMat62 one_pos fun _ _ ↦ le_rfl,
    isUniformlyPosDefOn_scalarMat62 one_pos fun _ _ ↦ le_rfl⟩

/-- Exact match between `costFunctional` on `(example62Coeffs, example62Weights)` and the
display for $J(\xi; u)$ in Example 6.2 (`lines 1554–1555` of `main.tex`). -/
theorem example62_cost_formula {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hSW : IsStandardWienerFiltration ℱ W P) {ζ : Ω → EuclideanSpace ℝ (Fin 1)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} :
    let Y := stateBSDEY hSW 1 example62Coeffs 0 ζ u
    let Z := stateBSDEZ hSW 1 example62Coeffs 0 ζ u
    costFunctional hSW 1 example62Coeffs example62Weights 0 0 ζ u =
      (1 / 2 : ℝ) * (∫ p : ℝ≥0 × Ω,
          (-8 * ⟪Y p.1 p.2, Z p.1 p.2⟫_ℝ - 6 * ⟪Y p.1 p.2, u p.1 p.2⟫_ℝ -
            2 * ‖Z p.1 p.2‖ ^ 2 + ‖u p.1 p.2‖ ^ 2) ∂((timeMeasure 1).prod P) +
        ∫ t : ℝ≥0, (4 * ⟪expectedProcess P Y t, expectedProcess P Z t⟫_ℝ -
          2 * ⟪expectedProcess P Y t, expectedProcess P u t⟫_ℝ +
          ‖expectedProcess P Z t‖ ^ 2) ∂(timeMeasure 1)) := by
  intro Y Z
  rw [costFunctional_def, quadraticCostOfTriple_def]
  have hG0 : example62Weights.G = 0 := rfl
  have hGH0 : example62Weights.GHat = 0 := rfl
  simp only [hG0, hGH0, NonhomogTerms.zero_g, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
    NonhomogTerms.zero_rho2, Pi.zero_apply, zero_matVecMul, inner_zero_left, integral_zero,
    mul_zero, add_zero, zero_add]
  have hp_eq : ∫ p : ℝ≥0 × Ω, runningQuadForm (example62Weights.Q (p.1 : ℝ))
        (example62Weights.S1 (p.1 : ℝ)) (example62Weights.S2 (p.1 : ℝ))
        (example62Weights.R11 (p.1 : ℝ)) (example62Weights.R12 (p.1 : ℝ))
        (example62Weights.R22 (p.1 : ℝ)) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2)
        ∂((timeMeasure 1).prod P) =
      ∫ p : ℝ≥0 × Ω, (-8 * ⟪Y p.1 p.2, Z p.1 p.2⟫_ℝ - 6 * ⟪Y p.1 p.2, u p.1 p.2⟫_ℝ -
        2 * ‖Z p.1 p.2‖ ^ 2 + ‖u p.1 p.2‖ ^ 2) ∂((timeMeasure 1).prod P) := by
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [runningQuadForm_def, example62Weights, Pi.zero_apply, zero_matVecMul,
      inner_zero_left, mul_zero, zero_add, smul_matVecMul, one_matVecMul,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (Z p.1 p.2) (Y p.1 p.2), real_inner_comm (u p.1 p.2) (Y p.1 p.2)]
    ring
  have ht_eq : ∫ t : ℝ≥0, runningQuadForm (example62Weights.QHat (t : ℝ))
        (example62Weights.S1Hat (t : ℝ)) (example62Weights.S2Hat (t : ℝ))
        (example62Weights.R11Hat (t : ℝ)) (example62Weights.R12Hat (t : ℝ))
        (example62Weights.R22Hat (t : ℝ)) (expectedProcess P Y t) (expectedProcess P Z t)
        (expectedProcess P u t) ∂(timeMeasure 1) =
      ∫ t : ℝ≥0, (4 * ⟪expectedProcess P Y t, expectedProcess P Z t⟫_ℝ -
        2 * ⟪expectedProcess P Y t, expectedProcess P u t⟫_ℝ +
        ‖expectedProcess P Z t‖ ^ 2) ∂(timeMeasure 1) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [runningQuadForm_def, example62Weights, Pi.zero_apply, zero_matVecMul,
      inner_zero_left, mul_zero, zero_add, add_zero, smul_matVecMul, one_matVecMul,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (expectedProcess P Z t) (expectedProcess P Y t),
      real_inner_comm (expectedProcess P u t) (expectedProcess P Y t)]
    ring
  rw [hp_eq, ht_eq]

/-- Equivalent cost weighting matrices for $h_0 = (H_0, \widetilde{H}_0) = (3, 2)$ in Example 6.2
(`lines 1595–1601` of `main.tex`), together with **Erratum 3**: $\widetilde{N}_{1, h_0} = 2 \neq 1$
(`line 1600` mistakenly substituted $\widetilde{H}_0 = 2$ for $H_0 = 3$). -/
theorem example62_equivWeights_h0 :
    let H₀ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (3 : ℝ) • 1
    let HT₀ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (2 : ℝ) • 1
    let wh := equivWeights example62Coeffs example62Weights H₀ 0 HT₀ 0
    wh.G = (3 : ℝ) • 1 ∧ wh.GTilde = (2 : ℝ) • 1 ∧
      ∀ t : ℝ, wh.Q t = (6 : ℝ) • 1 ∧ wh.S1 t = (-1 : ℝ) • 1 ∧ wh.S2 t = 0 ∧
        wh.R11 t = 1 ∧ wh.R12 t = 0 ∧ wh.R22 t = 1 ∧
        wh.QTilde t = (8 : ℝ) • 1 ∧ wh.S1Tilde t = 0 ∧ wh.S2Tilde t = 0 ∧
        wh.R11Tilde t = (2 : ℝ) • 1 ∧ wh.R11Tilde t ≠ 1 ∧ wh.R12Tilde t = 0 ∧
        wh.R22Tilde t = 1 := by
  intro H₀ HT₀ wh
  refine ⟨by simp [wh, H₀, example62Weights],
    by dsimp only [wh]; rw [equivWeights_GTilde]; ext i j; fin_cases i; fin_cases j
       simp [HT₀, example62Weights],
    fun t ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_, by simp [wh, equivWeights_R12, example62Weights],
    by simp [wh, equivWeights_R22, example62Weights], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [wh, H₀, example62Coeffs, example62Weights]; norm_num
  · ext i j; fin_cases i; fin_cases j; simp [wh, H₀, example62Coeffs, example62Weights]; norm_num
  · ext i j; fin_cases i; fin_cases j; simp [wh, H₀, example62Coeffs, example62Weights]
  · ext i j; fin_cases i; fin_cases j; simp [wh, H₀, example62Weights]; norm_num
  · dsimp only [wh]; rw [equivWeights_QTilde]
    ext i j; fin_cases i; fin_cases j; simp [HT₀, example62Coeffs, example62Weights]; norm_num
  · dsimp only [wh]; rw [equivWeights_S1Tilde]
    ext i j; fin_cases i; fin_cases j; simp [HT₀, example62Coeffs, example62Weights]; norm_num
  · dsimp only [wh]; rw [equivWeights_S2Tilde]
    ext i j; fin_cases i; fin_cases j; simp [HT₀, example62Coeffs, example62Weights]; norm_num
  · dsimp only [wh]; rw [equivWeights_R11Tilde]
    ext i j; fin_cases i; fin_cases j; simp [H₀, example62Weights]; norm_num
  · intro heq
    have h00 : wh.R11Tilde t 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := congrFun (congrFun heq 0) 0
    dsimp only [wh] at h00
    rw [equivWeights_R11Tilde] at h00
    simp [H₀, example62Weights] at h00
    norm_num at h00
  · dsimp only [wh]; rw [equivWeights_R12Tilde]
    simp [MeanFieldWeights.R12Tilde_apply, example62Weights]
  · dsimp only [wh]; rw [equivWeights_R22Tilde]
    simp [MeanFieldWeights.R22Tilde_apply, example62Weights]

/-- **Uniform convexity (Assumption `A3`) for Example 6.2 (`lines 1603–1607` of `main.tex`)**:
via the equivalent cost functional at $h_0 = (3, 2)$, `J_0(0; u) ≥ (1 / 2) E[∫_0^1 |u|^2 dt]`
for all `u ∈ MemProgressiveL2 ℱ P 1`. -/
theorem example62_isAssumptionA3 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hSW : IsStandardWienerFiltration ℱ W P) :
    IsAssumptionA3 hSW 1 example62Coeffs example62Weights := by
  have := hSW.isProbabilityMeasure
  let H₀ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (3 : ℝ) • 1
  let HT₀ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (2 : ℝ) • 1
  have hH₀_ac : AbsolutelyContinuousOnInterval H₀ 0 (1 : ℝ≥0) := ac_const_mat62 _ 1
  have hHT₀_ac : AbsolutelyContinuousOnInterval HT₀ 0 (1 : ℝ≥0) := ac_const_mat62 _ 1
  have hH₀_s : ∀ t ∈ Icc (0 : ℝ) (1 : ℝ≥0), (H₀ t).IsSymm := fun _ _ ↦ Matrix.isSymm_one.smul 3
  have hHT₀_s : ∀ t ∈ Icc (0 : ℝ) (1 : ℝ≥0), (HT₀ t).IsSymm := fun _ _ ↦ Matrix.isSymm_one.smul 2
  have hH₀_d : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (1 : ℝ≥0)), HasDerivAt H₀ ((0 : ℝ → _) t) t :=
    .of_forall fun t ↦ hasDerivAt_const t _
  have hHT₀_d : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (1 : ℝ≥0)), HasDerivAt HT₀ ((0 : ℝ → _) t) t :=
    .of_forall fun t ↦ hasDerivAt_const t _
  let wh := equivWeights example62Coeffs example62Weights H₀ 0 HT₀ 0
  have hwh_bd : IsBoundedSymmWeights 1 wh :=
    isBoundedSymmWeights_equivWeights example62_isBoundedCoeffs example62_isBoundedSymmWeights
      hH₀_ac hH₀_s (memDetLinfty_zero 1) hH₀_d hHT₀_ac hHT₀_s (memDetLinfty_zero 1) hHT₀_d
  have hwh_eq := example62_equivWeights_h0
  dsimp only at hwh_eq
  refine ⟨1 / 2, by norm_num, fun u hu ↦ ?_⟩
  rw [homogCostFunctional_zero_eq_equiv hSW example62_isBoundedCoeffs example62_isBoundedSymmWeights
    hu hH₀_ac hH₀_s (memDetLinfty_zero 1) hH₀_d hHT₀_ac hHT₀_s (memDetLinfty_zero 1) hHT₀_d]
  rw [homogCostFunctional_def, costFunctional_def]
  have hcA1 : IsAssumptionA1 ℱ P 1 example62Coeffs 0 :=
    ⟨example62_isBoundedCoeffs, memProgressiveL2_zero ℱ P 1⟩
  have hY0 := memAtTimeL2_stateBSDEY_zero hSW hcA1 (memAtTimeL2_zero ℱ P 1) hu
  have hY := (memContinuousL2_stateBSDEY hSW hcA1 (memAtTimeL2_zero ℱ P 1) hu).memProgressiveL2
  have hZ := memProgressiveL2_stateBSDEZ hSW hcA1 (memAtTimeL2_zero ℱ P 1) hu
  let Y := stateBSDEY hSW 1 example62Coeffs 0 0 u
  let Z := stateBSDEZ hSW 1 example62Coeffs 0 0 u
  have hsplit := quadraticCostOfTriple_eq_fluct_add_mean hwh_bd (nh := (0 : NonhomogTerms Ω 1 1))
    hY0 hY hZ hu
  change _ = (1 / 2 : ℝ) * _ at hsplit
  rw [hsplit]
  simp only [NonhomogTerms.zero_g, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
    NonhomogTerms.zero_rho2, Pi.zero_apply, inner_zero_left, integral_zero, mul_zero,
    add_zero]
  have hG_nn : 0 ≤ ∫ ω, ⟪matVecMul wh.G (Y 0 ω - expectedProcess P Y 0),
      Y 0 ω - expectedProcess P Y 0⟫_ℝ ∂P := by
    refine integral_nonneg fun ω ↦ ?_
    rw [show wh.G = (3 : ℝ) • 1 from hwh_eq.1, smul_matVecMul, one_matVecMul,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    positivity
  have hGT_nn : 0 ≤ ⟪matVecMul wh.GTilde (expectedProcess P Y 0), expectedProcess P Y 0⟫_ℝ := by
    rw [show wh.GTilde = (2 : ℝ) • 1 from hwh_eq.2.1, smul_matVecMul, one_matVecMul,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    positivity
  have hYf := hY.sub hY.expectedProcess
  have hZf := hZ.sub hZ.expectedProcess
  have huf := hu.sub hu.expectedProcess
  have hp_le : ∫ p : ℝ≥0 × Ω, ‖u p.1 p.2 - expectedProcess P u p.1‖ ^ 2
        ∂((timeMeasure 1).prod P) ≤
      ∫ p : ℝ≥0 × Ω, runningQuadForm (wh.Q (p.1 : ℝ)) (wh.S1 (p.1 : ℝ)) (wh.S2 (p.1 : ℝ))
        (wh.R11 (p.1 : ℝ)) (wh.R12 (p.1 : ℝ)) (wh.R22 (p.1 : ℝ))
        (Y p.1 p.2 - expectedProcess P Y p.1) (Z p.1 p.2 - expectedProcess P Z p.1)
        (u p.1 p.2 - expectedProcess P u p.1) ∂((timeMeasure 1).prod P) := by
    have iL : Integrable (fun p : ℝ≥0 × Ω ↦ ‖u p.1 p.2 - expectedProcess P u p.1‖ ^ 2)
        ((timeMeasure 1).prod P) := by
      simpa only [Pi.sub_apply] using integrable_norm_sq_prod huf
    have iR : Integrable (fun p : ℝ≥0 × Ω ↦ runningQuadForm (wh.Q (p.1 : ℝ)) (wh.S1 (p.1 : ℝ))
        (wh.S2 (p.1 : ℝ)) (wh.R11 (p.1 : ℝ)) (wh.R12 (p.1 : ℝ)) (wh.R22 (p.1 : ℝ))
        (Y p.1 p.2 - expectedProcess P Y p.1) (Z p.1 p.2 - expectedProcess P Z p.1)
        (u p.1 p.2 - expectedProcess P u p.1)) ((timeMeasure 1).prod P) := by
      simpa only [Pi.sub_apply] using
        (integrable_runningBilinForm_prod hwh_bd.memDetLinfty_Q hwh_bd.memDetLinfty_S1
          hwh_bd.memDetLinfty_S2 hwh_bd.memDetLinfty_R11 hwh_bd.memDetLinfty_R12
          hwh_bd.memDetLinfty_R22 hYf hZf huf hYf hZf huf).congr
          (.of_forall fun _ ↦ (runningQuadForm_eq_runningBilinForm _ _ _ _ _ _ _ _ _).symm)
    refine integral_mono_ae iL iR (.of_forall fun p ↦ ?_)
    obtain ⟨hQ, hS1, hS2, hR11, hR12, hR22, _⟩ := hwh_eq.2.2 (p.1 : ℝ)
    simp only [wh, H₀, HT₀, runningQuadForm_def, hQ, hS1, hS2, hR11, hR12, hR22, zero_matVecMul,
      inner_zero_left, mul_zero, add_zero, smul_matVecMul, one_matVecMul,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hsq := norm_sub_sq_real (Z p.1 p.2 - expectedProcess P Z p.1)
      (Y p.1 p.2 - expectedProcess P Y p.1)
    have hyn : 0 ≤ ‖Y p.1 p.2 - expectedProcess P Y p.1‖ ^ 2 := sq_nonneg _
    have hzyn : 0 ≤ ‖(Z p.1 p.2 - expectedProcess P Z p.1) -
        (Y p.1 p.2 - expectedProcess P Y p.1)‖ ^ 2 := sq_nonneg _
    linarith
  have ht_le : ∫ t : ℝ≥0, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure 1) ≤
      ∫ t : ℝ≥0, runningQuadForm (wh.QTilde (t : ℝ)) (wh.S1Tilde (t : ℝ)) (wh.S2Tilde (t : ℝ))
        (wh.R11Tilde (t : ℝ)) (wh.R12Tilde (t : ℝ)) (wh.R22Tilde (t : ℝ))
        (expectedProcess P Y t) (expectedProcess P Z t) (expectedProcess P u t)
        ∂(timeMeasure 1) := by
    have iL : Integrable (fun t : ℝ≥0 ↦ ‖expectedProcess P u t‖ ^ 2) (timeMeasure 1) := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        (integrable_norm_sq_prod hu.expectedProcess).integral_prod_left
    have iR : Integrable (fun t : ℝ≥0 ↦ runningQuadForm (wh.QTilde (t : ℝ)) (wh.S1Tilde (t : ℝ))
        (wh.S2Tilde (t : ℝ)) (wh.R11Tilde (t : ℝ)) (wh.R12Tilde (t : ℝ)) (wh.R22Tilde (t : ℝ))
        (expectedProcess P Y t) (expectedProcess P Z t) (expectedProcess P u t))
        (timeMeasure 1) := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        ((integrable_runningBilinForm_prod hwh_bd.memDetLinfty_QTilde hwh_bd.memDetLinfty_S1Tilde
          hwh_bd.memDetLinfty_S2Tilde hwh_bd.memDetLinfty_R11Tilde hwh_bd.memDetLinfty_R12Tilde
          hwh_bd.memDetLinfty_R22Tilde hY.expectedProcess hZ.expectedProcess hu.expectedProcess
          hY.expectedProcess hZ.expectedProcess hu.expectedProcess).congr
          (.of_forall fun _ ↦
            (runningQuadForm_eq_runningBilinForm _ _ _ _ _ _ _ _ _).symm)).integral_prod_left
    refine integral_mono_ae iL iR (.of_forall fun t ↦ ?_)
    obtain ⟨_, _, _, _, _, _, hQT, hS1T, hS2T, hR11T, _, hR12T, hR22T⟩ := hwh_eq.2.2 (t : ℝ)
    simp only [wh, H₀, HT₀, runningQuadForm_def, hQT, hS1T, hS2T, hR11T, hR12T, hR22T,
      zero_matVecMul, inner_zero_left, mul_zero, add_zero, smul_matVecMul, one_matVecMul,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖expectedProcess P Y t‖, sq_nonneg ‖expectedProcess P Z t‖]
  have hen := expectedTimeEnergy_eq_fluct_add_mean62 hSW example62_isBoundedCoeffs hu
  linarith

/-- Explicit constant positive definite solution $\Pi_{\lambda_1}(t) \equiv \pi_*$ of
`\eqref{eq: Pi riccati1}` for Example 6.2 with $\pi_* \in [6, 7]$, supplying the initial-positivity
hypothesis of `theorem_backwardRiccati_solvability`. -/
theorem example62_forward_initial_posSemidef :
    ∃ lam₁ > 0, ∃ PiMat₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      IsForwardRiccati1Sol 1 example62Coeffs example62Weights lam₁ PiMat₁ ∧
        (PiMat₁ 0).PosSemidef := by
  let f : ℝ → ℝ := fun π ↦ (π - 4) ^ 2 / (π - 2) + (π - 3) ^ 2 - 2 * π
  have hcont : ContinuousOn f (Icc (6 : ℝ) 7) := by
    refine (((continuousOn_id.sub continuousOn_const).pow 2).div
      (continuousOn_id.sub continuousOn_const)
      (fun x hx ↦ sub_ne_zero.mpr (by dsimp; linarith [hx.1]))).add
      ((continuousOn_id.sub continuousOn_const).pow 2) |>.sub
      (continuousOn_const.mul continuousOn_id)
  have hf6 : f 6 = -2 := by norm_num [f]
  have hf7 : f 7 = 19 / 5 := by norm_num [f]
  have h0_mem : (0 : ℝ) ∈ Icc (f 6) (f 7) := by norm_num [hf6, hf7]
  obtain ⟨π, hπ_mem, hfπ⟩ := intermediate_value_Icc (by norm_num : (6 : ℝ) ≤ 7) hcont h0_mem
  have hπ6 : 6 ≤ π := hπ_mem.1
  have hπ_pos : 0 < π := by linarith
  have hden : π - 2 ≠ 0 := by linarith
  refine ⟨π, hπ_pos, fun _ ↦ π • 1, ?_, Matrix.PosDef.one.posSemidef.smul hπ_pos.le⟩
  refine ⟨ac_const_mat62 _ 1, fun _ _ ↦ Matrix.isSymm_one.smul π, rfl, ?_, ?_⟩
  · rw [example62_isSimplifiedWeights.isUniformlyPosDefOn_forwardRiccatiBlockR1_iff]
    refine ⟨?_, example62_isUniformlyPosDefOn_R22.1⟩
    have heq : (fun t ↦ example62Weights.R11 t + π • 1) =
        fun _ ↦ (-2 + π) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext t i j; fin_cases i; fin_cases j; simp [example62Weights]
    rw [heq]
    exact isUniformlyPosDefOn_scalarMat62 (by norm_num : (0 : ℝ) < 4) fun _ _ ↦ by linarith
  · refine ae_of_all _ fun t ↦ ?_
    have h11 : IsUnit (example62Weights.R11 t + π • 1) := by
      have hm : example62Weights.R11 t + π • 1 =
          (π - 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; fin_cases i; fin_cases j; simp [example62Weights]; ring
      rw [hm]
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by simp [hden]))
    have h22 : IsUnit (example62Weights.R22 t) := by
      have hm : example62Weights.R22 t = 1 := rfl
      rw [hm]; exact isUnit_one
    have hrhs := forwardRiccati1RHS_eq_of_simplified example62Coeffs example62Weights t (π • 1)
      rfl rfl h11 h22
    have hrhs0 : forwardRiccati1RHS example62Coeffs example62Weights t (π • 1) = 0 := by
      rw [hrhs]
      have hinv : (example62Weights.R11 t + π • 1)⁻¹ =
          (π - 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        have hm : example62Weights.R11 t + π • 1 =
            (π - 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; fin_cases i; fin_cases j; simp [example62Weights]; ring
        rw [hm, inv_smul_one_of_ne_zero hden]
      have h22_inv : (example62Weights.R22 t)⁻¹ = 1 := by
        change (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1; exact inv_one
      have hf_eq : (π - 4) ^ 2 * (π - 2)⁻¹ + (π - 3) ^ 2 - 2 * π = 0 := by
        simpa [f, div_eq_mul_inv] using hfπ
      rw [hinv, h22_inv]
      ext i j; fin_cases i; fin_cases j
      have hcalc : ((π - 2)⁻¹ * π + -((π - 2)⁻¹ * 4)) * (π + -4) +
          (π + -3) * (π + -3) - (π + π) = 0 := by
        calc ((π - 2)⁻¹ * π + -((π - 2)⁻¹ * 4)) * (π + -4) +
              (π + -3) * (π + -3) - (π + π)
            = (π - 4) ^ 2 * (π - 2)⁻¹ + (π - 3) ^ 2 - 2 * π := by ring
          _ = 0 := hf_eq
      simpa [example62Coeffs, example62Weights, Matrix.mul_apply] using hcalc
    rw [hrhs0]
    exact hasDerivAt_const t (π • 1)

/-- **Unique solvability of `\eqref{eq.APP2RE1}` and `\eqref{eq.APP2RE2}` in Example 6.2
(`lines 1575–1593, 1607` of `main.tex`)**: Theorem 3.4 (`theorem_backwardRiccati_solvability`)
yields unique global positive semidefinite solutions `(Υ, ΥTilde)` on `[0, 1]`, whose scalar
entries satisfy the explicit scalar ODEs `\eqref{eq.APP2RE1}` and `\eqref{eq.APP2RE2}` a.e. on
`[0, 1]`. -/
theorem example62_backwardRiccati_solvability {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hSW : IsStandardWienerFiltration ℱ W P) :
    ∃ Υ ΥTilde : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      IsBackwardRiccati1Sol 1 example62Coeffs example62Weights Υ ∧
      IsBackwardRiccati2Sol 1 example62Coeffs example62Weights Υ ΥTilde ∧
      (∀ Υ', IsBackwardRiccati1Sol 1 example62Coeffs example62Weights Υ' →
        EqOn Υ' Υ (Icc (0 : ℝ) 1)) ∧
      (∀ ΥTilde', IsBackwardRiccati2Sol 1 example62Coeffs example62Weights Υ ΥTilde' →
        EqOn ΥTilde' ΥTilde (Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (Υ t).PosSemidef ∧ (ΥTilde t).PosSemidef) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        1 - 2 * (Υ t 0 0) ≠ 0 ∧ 1 - (Υ t 0 0) ≠ 0 ∧
        HasDerivAt (fun s ↦ Υ s 0 0)
          (2 * Υ t 0 0 - Υ t 0 0 * (1 - 4 * Υ t 0 0) ^ 2 / (1 - 2 * Υ t 0 0) -
            (1 - 3 * Υ t 0 0) ^ 2) t ∧
        HasDerivAt (fun s ↦ ΥTilde s 0 0)
          (4 * ΥTilde t 0 0 - Υ t 0 0 * (1 - 2 * ΥTilde t 0 0) ^ 2 / (1 - Υ t 0 0) -
            (2 - 4 * ΥTilde t 0 0) ^ 2) t) := by
  obtain ⟨Υ, ΥTilde, h1, h2, huniq1, huniq2, hpsd, _⟩ :=
    theorem_backwardRiccati_solvability hSW example62_isBoundedCoeffs
      example62_isBoundedSymmWeights example62_isSimplifiedWeights (example62_isAssumptionA3 hSW)
      example62_forward_initial_posSemidef
  refine ⟨Υ, ΥTilde, h1, h2, by simpa using huniq1, by simpa using huniq2,
    by simpa using hpsd, ?_⟩
  filter_upwards [h1.2.2.2.1, h1.2.2.2.2.2, h2.2.2.2.1, h2.2.2.2.2.2] with t hu1 hd1 hu2 hd2
  have h1R11 : 1 + Υ t * example62Weights.R11 t =
      (1 - 2 * Υ t 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [matFin1_eq_smul_one (Υ t)]
    ext i j; fin_cases i; fin_cases j; simp [example62Weights]; ring
  have h1R11T : 1 + Υ t * example62Weights.R11Tilde t =
      (1 - Υ t 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [matFin1_eq_smul_one (Υ t)]
    ext i j; fin_cases i; fin_cases j; simp [example62Weights]; ring
  have hne1 : 1 - 2 * Υ t 0 0 ≠ 0 := by
    intro hz; rw [h1R11, hz, zero_smul] at hu1; exact not_isUnit_zero hu1
  have hne2 : 1 - Υ t 0 0 ≠ 0 := by
    intro hz; rw [h1R11T, hz, zero_smul] at hu2; exact not_isUnit_zero hu2
  have hinv1 : (1 + Υ t * example62Weights.R11 t)⁻¹ =
      (1 - 2 * Υ t 0 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [h1R11, inv_smul_one_of_ne_zero hne1]
  have hinv2 : (1 + Υ t * example62Weights.R11Tilde t)⁻¹ =
      (1 - Υ t 0 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [h1R11T, inv_smul_one_of_ne_zero hne2]
  have hder1 : HasDerivAt (fun s ↦ Υ s 0 0)
      (2 * Υ t 0 0 - Υ t 0 0 * (1 - 4 * Υ t 0 0) ^ 2 / (1 - 2 * Υ t 0 0) -
        (1 - 3 * Υ t 0 0) ^ 2) t :=
    (hasDerivAt_entry00_62 hd1).congr_deriv (by
      rw [backwardRiccati1RHS_def, hinv1]
      have hΥ1 : Υ t = (Υ t 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := matFin1_eq_smul_one (Υ t)
      conv_lhs => rw [hΥ1]
      simp [example62Coeffs, example62Weights, Matrix.mul_apply, div_eq_mul_inv]; ring)
  have hder2 : HasDerivAt (fun s ↦ ΥTilde s 0 0)
      (4 * ΥTilde t 0 0 - Υ t 0 0 * (1 - 2 * ΥTilde t 0 0) ^ 2 / (1 - Υ t 0 0) -
        (2 - 4 * ΥTilde t 0 0) ^ 2) t :=
    (hasDerivAt_entry00_62 hd2).congr_deriv (by
      rw [backwardRiccati2RHS_def, hinv2]
      have hΥ1 : Υ t = (Υ t 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := matFin1_eq_smul_one (Υ t)
      have hΥT1 : ΥTilde t = (ΥTilde t 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
        matFin1_eq_smul_one (ΥTilde t)
      conv_lhs => rw [hΥ1, hΥT1]
      simp [example62Coeffs, example62Weights, MeanFieldCoeffs.ATilde_apply,
        MeanFieldCoeffs.BTilde_apply, MeanFieldCoeffs.CTilde_apply, MeanFieldWeights.S1Tilde_apply,
        MeanFieldWeights.S2Tilde_apply, MeanFieldWeights.R22Tilde_apply, Matrix.mul_apply,
        div_eq_mul_inv]; ring)
  exact ⟨hne1, hne2, hder1, hder2⟩

/-- **Optimal control and value function of Example 6.2 (`lines 1608–1652` of `main.tex`)**:
under `IsStandardWienerFiltration ℱ W P` and `hζ : MemAtTimeL2 ℱ P 1 ζ`, the unique backward
Riccati solutions `(Υ, ΥTilde)` yield unique solutions `(η, β)` to the auxiliary BSDE
(`lines 1612–1615`) and `X` to the decoupled adjoint SDE (`lines 1629–1640`), the unique optimal
control (`line 1623`), and the explicit value function formula (`lines 1648–1650`). -/
theorem example62_optimalControl_and_value {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hSW : IsStandardWienerFiltration ℱ W P) {ζ : Ω → EuclideanSpace ℝ (Fin 1)}
    (hζ : MemAtTimeL2 ℱ P 1 ζ) :
    ∃ Υ ΥTilde : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      IsBackwardRiccati1Sol 1 example62Coeffs example62Weights Υ ∧
      IsBackwardRiccati2Sol 1 example62Coeffs example62Weights Υ ΥTilde ∧
      ∃ η β X,
        IsAuxBSDESol hSW.isFilteredPreBrownian 1 example62Coeffs example62Weights 0 0
          Υ ΥTilde ζ η β ∧
        IsDecoupledAdjointSDESol hSW.isFilteredPreBrownian 1 example62Coeffs example62Weights 0
          Υ ΥTilde η β X ∧
        IsOptimalControl hSW 1 example62Coeffs example62Weights 0 0 ζ
          (optimalControlOfAux P example62Coeffs example62Weights 0 Υ ΥTilde η X) ∧
        (∀ u', IsOptimalControl hSW 1 example62Coeffs example62Weights 0 0 ζ u' →
          Function.uncurry u' =ᵐ[(timeMeasure 1).prod P]
            Function.uncurry
              (optimalControlOfAux P example62Coeffs example62Weights 0 Υ ΥTilde η X)) ∧
        (∀ t ω, meanFieldBSDEDrift P (auxBSDEA example62Coeffs example62Weights Υ)
            (auxBSDEAHat example62Coeffs example62Weights Υ ΥTilde)
            (auxBSDEC example62Coeffs example62Weights Υ)
            (auxBSDECHat example62Coeffs example62Weights Υ ΥTilde)
            (auxBSDEInhomog P example62Coeffs example62Weights 0 0 Υ ΥTilde) η β t ω =
          (η t ω + expectedProcess P η t) +
            matVecMul ((1 - (4 : ℝ) • Υ (t : ℝ)) * (1 - (2 : ℝ) • Υ (t : ℝ))⁻¹)
              (matVecMul ((4 : ℝ) • Υ (t : ℝ)) (η t ω - expectedProcess P η t) +
                (β t ω - expectedProcess P β t)) +
            matVecMul ((3 : ℝ) • (1 - (3 : ℝ) • Υ (t : ℝ))) (η t ω - expectedProcess P η t) +
            matVecMul ((1 - (2 : ℝ) • ΥTilde (t : ℝ)) * (1 - Υ (t : ℝ))⁻¹)
              (matVecMul ((2 : ℝ) • Υ (t : ℝ)) (expectedProcess P η t) +
                expectedProcess P β t) +
            matVecMul ((4 : ℝ) • ((2 : ℝ) • 1 - (4 : ℝ) • ΥTilde (t : ℝ)))
              (expectedProcess P η t)) ∧
        (∀ t ω, optimalControlOfAux P example62Coeffs example62Weights 0 Υ ΥTilde η X t ω =
          -(matVecMul (1 - (3 : ℝ) • Υ (t : ℝ)) (X t ω - expectedProcess P X t) -
              (3 : ℝ) • (η t ω - expectedProcess P η t)) -
            (matVecMul ((2 : ℝ) • 1 - (4 : ℝ) • ΥTilde (t : ℝ)) (expectedProcess P X t) -
              (4 : ℝ) • expectedProcess P η t)) ∧
        (∀ t ω, meanFieldSDEDrift P (decoupledAdjointA example62Coeffs example62Weights Υ)
            (decoupledAdjointAHat example62Coeffs example62Weights Υ ΥTilde)
            (decoupledAdjointDrift P example62Weights 0 Υ η β) X t ω =
          -(matVecMul ((4 : ℝ) • 1 - (9 : ℝ) • Υ (t : ℝ) +
                (4 : ℝ) • Υ (t : ℝ) * (1 - (2 : ℝ) • Υ (t : ℝ))⁻¹ * (1 - (4 : ℝ) • Υ (t : ℝ)))
              (X t ω - expectedProcess P X t) -
            matVecMul ((4 : ℝ) • (1 - (2 : ℝ) • Υ (t : ℝ))⁻¹)
              (matVecMul ((4 : ℝ) • Υ (t : ℝ)) (η t ω - expectedProcess P η t) +
                (β t ω - expectedProcess P β t)) -
            (9 : ℝ) • (η t ω - expectedProcess P η t) +
            matVecMul ((2 : ℝ) • 1 + (2 : ℝ) • (1 - Υ (t : ℝ))⁻¹ * Υ (t : ℝ) *
                (1 - (2 : ℝ) • ΥTilde (t : ℝ)) +
                (4 : ℝ) • ((2 : ℝ) • 1 - (4 : ℝ) • ΥTilde (t : ℝ)))
              (expectedProcess P X t) -
            matVecMul ((2 : ℝ) • (1 - Υ (t : ℝ))⁻¹)
              (matVecMul ((2 : ℝ) • Υ (t : ℝ)) (expectedProcess P η t) +
                expectedProcess P β t) -
            (16 : ℝ) • expectedProcess P η t)) ∧
        (∀ t ω, meanFieldSDEDiff P (decoupledAdjointC example62Coeffs example62Weights Υ)
            (decoupledAdjointCHat example62Coeffs example62Weights Υ ΥTilde)
            (decoupledAdjointDiff P example62Weights 0 Υ η β) X t ω =
          -(matVecMul (1 - (2 : ℝ) • Υ (t : ℝ))⁻¹
              (matVecMul (1 - (4 : ℝ) • Υ (t : ℝ)) (X t ω - expectedProcess P X t) -
                (4 : ℝ) • (η t ω - expectedProcess P η t) -
                (2 : ℝ) • (β t ω - expectedProcess P β t)) +
            matVecMul (1 - Υ (t : ℝ))⁻¹
              (matVecMul (1 - (2 : ℝ) • ΥTilde (t : ℝ)) (expectedProcess P X t) -
                (2 : ℝ) • expectedProcess P η t - expectedProcess P β t))) ∧
        valueFunction hSW 1 example62Coeffs example62Weights 0 0 ζ =
          -(1 / 2 : ℝ) * ∫ p : ℝ≥0 × Ω,
            (⟪β p.1 p.2, matVecMul ((2 : ℝ) • (1 - (2 : ℝ) • Υ (p.1 : ℝ))⁻¹)
                (β p.1 p.2 - expectedProcess P β p.1) +
              matVecMul (1 - Υ (p.1 : ℝ))⁻¹ (expectedProcess P β p.1)⟫_ℝ +
            ⟪η p.1 p.2,
              matVecMul ((16 : ℝ) • Υ (p.1 : ℝ) * (1 - (2 : ℝ) • Υ (p.1 : ℝ))⁻¹ + (9 : ℝ) • 1)
                (η p.1 p.2 - expectedProcess P η p.1) +
              matVecMul ((4 : ℝ) • Υ (p.1 : ℝ) * (1 - Υ (p.1 : ℝ))⁻¹ + (16 : ℝ) • 1)
                (expectedProcess P η p.1)⟫_ℝ +
            2 * ⟪η p.1 p.2,
              matVecMul ((4 : ℝ) • (1 - (2 : ℝ) • Υ (p.1 : ℝ))⁻¹)
                (β p.1 p.2 - expectedProcess P β p.1) +
              matVecMul ((2 : ℝ) • (1 - Υ (p.1 : ℝ))⁻¹) (expectedProcess P β p.1)⟫_ℝ)
            ∂((timeMeasure 1).prod P) := by
  have := hSW.isProbabilityMeasure
  obtain ⟨Υ, ΥTilde, hsol1, hsol2, _⟩ := example62_backwardRiccati_solvability hSW
  have ha1 : IsAssumptionA1 ℱ P 1 example62Coeffs 0 :=
    ⟨example62_isBoundedCoeffs, memProgressiveL2_zero ℱ P 1⟩
  have ha2 : IsAssumptionA2 ℱ P 1 example62Weights 0 :=
    example62_isBoundedSymmWeights.isAssumptionA2_zero_nh ℱ P
  have ha3 := example62_isAssumptionA3 hSW
  obtain ⟨η, β, X, hη, hX, hopt, huniq, hval⟩ :=
    theorem_backward_optimalControl_and_valueFunction hSW ha1 ha2
      example62_isSimplifiedWeights ha3 hsol1 hsol2 hζ
  have h1R11 (t : ℝ) : 1 + example62Weights.R11 t * Υ t = 1 - (2 : ℝ) • Υ t := by
    ext i j; fin_cases i; fin_cases j; simp [example62Weights]; ring
  have h1R11' (t : ℝ) : 1 + Υ t * example62Weights.R11 t = 1 - (2 : ℝ) • Υ t := by
    ext i j; fin_cases i; fin_cases j; simp [example62Weights]; ring
  have h1R11T (t : ℝ) : 1 + example62Weights.R11Tilde t * Υ t = 1 - Υ t := by
    ext i j; fin_cases i; fin_cases j
    simp [example62Weights, MeanFieldWeights.R11Tilde_apply, Matrix.mul_apply]; ring
  have h1R11T' (t : ℝ) : 1 + Υ t * example62Weights.R11Tilde t = 1 - Υ t := by
    ext i j; fin_cases i; fin_cases j
    simp [example62Weights, MeanFieldWeights.R11Tilde_apply, Matrix.mul_apply]; ring
  have hR22_inv (t : ℝ) : (example62Weights.R22 t)⁻¹ = 1 := by
    change (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1; exact inv_one
  have hR22T_inv (t : ℝ) : (example62Weights.R22Tilde t)⁻¹ = 1 := by
    have heq : example62Weights.R22Tilde t = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [example62Weights]
    rw [heq, inv_one]
  refine ⟨Υ, ΥTilde, hsol1, hsol2, η, β, X, hη, hX, hopt, huniq,
    fun t ω ↦ ?_, fun t ω ↦ ?_, fun t ω ↦ ?_, fun t ω ↦ ?_, ?_⟩
  · rw [auxBSDE_drift_apply, h1R11', h1R11T', hR22_inv, hR22T_inv]
    ext i; fin_cases i
    simp [example62Coeffs, example62Weights, MeanFieldCoeffs.ATilde_apply,
      MeanFieldCoeffs.BTilde_apply, MeanFieldCoeffs.CTilde_apply, MeanFieldWeights.S1Tilde_apply,
      MeanFieldWeights.S2Tilde_apply, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
      NonhomogTerms.zero_rho2, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    ring
  · rw [optimalControlOfAux_apply, hR22_inv, hR22T_inv]
    ext i; fin_cases i
    simp [example62Coeffs, example62Weights, MeanFieldCoeffs.BTilde_apply,
      MeanFieldWeights.S2Tilde_apply, NonhomogTerms.zero_rho2, Matrix.mulVec, dotProduct,
      Matrix.mul_apply]
    ring
  · rw [meanFieldSDEDrift_apply, decoupledAdjointAHat_apply, decoupledAdjointA_apply,
      decoupledAdjointATilde_apply, decoupledAdjointDrift_apply, h1R11', h1R11T', hR22_inv,
      hR22T_inv]
    ext i; fin_cases i
    simp [example62Coeffs, example62Weights, MeanFieldCoeffs.ATilde_apply,
      MeanFieldCoeffs.BTilde_apply, MeanFieldCoeffs.CTilde_apply, MeanFieldWeights.S1Tilde_apply,
      MeanFieldWeights.S2Tilde_apply, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
      NonhomogTerms.zero_rho2, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    ring
  · rw [meanFieldSDEDiff_apply, decoupledAdjointCHat_apply, decoupledAdjointC_apply,
      decoupledAdjointCTilde_apply, decoupledAdjointDiff_apply, h1R11, h1R11T]
    ext i; fin_cases i
    simp [example62Coeffs, example62Weights, MeanFieldCoeffs.CTilde_apply,
      MeanFieldWeights.S1Tilde_apply, MeanFieldWeights.R11Tilde_apply, NonhomogTerms.zero_rho1,
      Matrix.mulVec, dotProduct, Matrix.mul_apply]
    ring
  · rw [hval, optimalValueFormula_def]
    simp only [NonhomogTerms.zero_g, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
      NonhomogTerms.zero_rho2, Pi.zero_apply, inner_zero_left, integral_zero, mul_zero,
      zero_add, add_zero, sub_zero]
    have hneg : ∀ (r : ℝ), -(1 / 2 : ℝ) * r = (1 / 2 : ℝ) * (-r) := fun r ↦ by ring
    rw [hneg, ← integral_neg]
    congr 1
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    have h1_eq : (1 + example62Weights.R11 (p.1 : ℝ) * Υ (p.1 : ℝ))⁻¹ *
        example62Weights.R11 (p.1 : ℝ) = -((2 : ℝ) • (1 - (2 : ℝ) • Υ (p.1 : ℝ))⁻¹) := by
      rw [h1R11]
      ext i j; fin_cases i; fin_cases j; simp [example62Weights]; ring
    have h2_eq : (1 + example62Weights.R11Tilde (p.1 : ℝ) * Υ (p.1 : ℝ))⁻¹ *
        example62Weights.R11Tilde (p.1 : ℝ) = -(1 - Υ (p.1 : ℝ))⁻¹ := by
      rw [h1R11T]
      ext i j; fin_cases i; fin_cases j
      simp [example62Weights, MeanFieldWeights.R11Tilde_apply]; ring
    have h3_eq : example62Weights.S1 (p.1 : ℝ) *
          (1 + Υ (p.1 : ℝ) * example62Weights.R11 (p.1 : ℝ))⁻¹ *
          Υ (p.1 : ℝ) * (example62Weights.S1 (p.1 : ℝ))ᵀ +
        example62Weights.S2 (p.1 : ℝ) * (example62Weights.R22 (p.1 : ℝ))⁻¹ *
          (example62Weights.S2 (p.1 : ℝ))ᵀ =
        (16 : ℝ) • Υ (p.1 : ℝ) * (1 - (2 : ℝ) • Υ (p.1 : ℝ))⁻¹ + (9 : ℝ) • 1 := by
      rw [h1R11', hR22_inv]
      ext i j; fin_cases i; fin_cases j; simp [example62Weights, Matrix.mul_apply]; ring
    have h4_eq : example62Weights.S1Tilde (p.1 : ℝ) *
          (1 + Υ (p.1 : ℝ) * example62Weights.R11Tilde (p.1 : ℝ))⁻¹ *
          Υ (p.1 : ℝ) * (example62Weights.S1Tilde (p.1 : ℝ))ᵀ +
        example62Weights.S2Tilde (p.1 : ℝ) * (example62Weights.R22Tilde (p.1 : ℝ))⁻¹ *
          (example62Weights.S2Tilde (p.1 : ℝ))ᵀ =
        (4 : ℝ) • Υ (p.1 : ℝ) * (1 - Υ (p.1 : ℝ))⁻¹ + (16 : ℝ) • 1 := by
      rw [h1R11T', hR22T_inv]
      ext i j; fin_cases i; fin_cases j
      simp [example62Weights, MeanFieldWeights.S1Tilde_apply, MeanFieldWeights.S2Tilde_apply,
        Matrix.mul_apply]
      ring
    have h5_eq : example62Weights.S1 (p.1 : ℝ) *
        (1 + Υ (p.1 : ℝ) * example62Weights.R11 (p.1 : ℝ))⁻¹ =
        -((4 : ℝ) • (1 - (2 : ℝ) • Υ (p.1 : ℝ))⁻¹) := by
      rw [h1R11']
      ext i j; fin_cases i; fin_cases j; simp [example62Weights]
    have h6_eq : example62Weights.S1Tilde (p.1 : ℝ) *
        (1 + Υ (p.1 : ℝ) * example62Weights.R11Tilde (p.1 : ℝ))⁻¹ =
        -((2 : ℝ) • (1 - Υ (p.1 : ℝ))⁻¹) := by
      rw [h1R11T']
      ext i j; fin_cases i; fin_cases j
      simp [example62Weights, MeanFieldWeights.S1Tilde_apply]; ring
    rw [h1_eq, h2_eq, h3_eq, h4_eq, h5_eq, h6_eq]
    simp only [Pi.zero_apply, expectedProcess_apply, integral_zero, zero_sub, neg_matVecMul,
      matVecMul_neg, matVecMul_zero, inner_neg_right, inner_add_right, inner_zero_right, sub_zero]
    ring

end Example62

end Papers.arxiv_2412_20650

end
