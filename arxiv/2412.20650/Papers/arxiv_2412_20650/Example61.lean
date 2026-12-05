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
public import Papers.arxiv_2412_20650.Sufficiency

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 5 Example 6.1 (`lines 1408–1498`)

This module formalizes Example 6.1 from Section 5 (`\section{Examples}`, `lines 1400–1498`)
of Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of mean-field backward
stochastic differential equation* (`arXiv:2412.20650v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_20650.example61Coeffs`,
- `Papers.arxiv_2412_20650.example61Weights`,
- `Papers.arxiv_2412_20650.example61Upsilon`,
- `Papers.arxiv_2412_20650.example61UpsilonTilde`,
- `Papers.arxiv_2412_20650.example61_cost_formula`,
- `Papers.arxiv_2412_20650.example61_isBackwardRiccati1Sol`,
- `Papers.arxiv_2412_20650.example61_isBackwardRiccati2Sol`,
- `Papers.arxiv_2412_20650.example61_isAssumptionA3`,
- `Papers.arxiv_2412_20650.example61_optimalControl_and_value`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`): Section 5, Example 6.1
  (`lines 1408–1498`, `\eqref{optimal control-exa}`, `\eqref{adjoint decouple-exa}`).

## Formalization Notes

None for Example 6.1. (Section `\section{Examples}` at `line 1400` is Section 5, matching
`line 198` and "Example 5.2" at `line 1402`, while the two example headings at `lines 1408`
and `1544` are hardcoded as `\textbf{Example 6.1}` and `\textbf{Example 6.2}`; `lines 1460–1496`
write $T$ for the horizon $T = 1$, and `line 1494` writes $E[\beta]$ for $\mathbb{E}[\beta]$.)
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section Example61

private lemma isUniformlyPosDefOn_scalarMat61 {T : ℝ≥0} {f : ℝ → ℝ}
    {α : ℝ} (hα : 0 < α) (hle : ∀ t ∈ Icc (0 : ℝ) T, α ≤ f t) :
    IsUniformlyPosDefOn T (fun t ↦ f t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  refine (isUniformlyPosDefOn_iff_ae_posSemidef T _).mpr ⟨α, hα, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [← sub_smul]
  exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr (hle t ht))

private lemma isUnit_scalarMat61 {r : ℝ} (hr : r ≠ 0) :
    IsUnit (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by simp [hr]))

private lemma ac_scalarMat_of_hasDerivAt61 {T : ℝ≥0} {f f' : ℝ → ℝ} {K : ℝ}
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

private lemma memDetLinfty_scalar61 {T : ℝ≥0} {f : ℝ → ℝ}
    (hsm : ContinuousOn f (Icc (0 : ℝ) T)) :
    MemDetLinfty T (fun t ↦ f t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
  memDetLinfty_of_continuousOn (hsm.smul continuousOn_const)

/-- State BSDE coefficients of Example 6.1 (`line 1411` of `main.tex`):
$dY = (2Y - 2\mathbb{E}[Y] + 2u - \mathbb{E}[u])dt + Z dW$ on $[0, 1]$. -/
def example61Coeffs : MeanFieldCoeffs 1 1 where
  A := fun _ ↦ (2 : ℝ) • 1
  AHat := fun _ ↦ (-2 : ℝ) • 1
  B := fun _ ↦ (2 : ℝ) • 1
  BHat := fun _ ↦ (-1 : ℝ) • 1
  C := 0
  CHat := 0

/-- Cost weighting matrices of Example 6.1 (`line 1418` of `main.tex`):
$J(\xi; u) = \frac{1}{2}\mathbb{E}[\int_0^1 (-Z^2 + 2u^2 - 2\mathbb{E}[Y]\mathbb{E}[u]
- \mathbb{E}[Z]^2 - \mathbb{E}[u]^2)\,dt]$. -/
def example61Weights : MeanFieldWeights 1 1 where
  G := 0
  GHat := 0
  Q := 0
  QHat := 0
  S1 := 0
  S1Hat := 0
  S2 := 0
  S2Hat := fun _ ↦ (-1 : ℝ) • 1
  R11 := fun _ ↦ (-1 : ℝ) • 1
  R11Hat := fun _ ↦ (-1 : ℝ) • 1
  R12 := 0
  R12Hat := 0
  R22 := fun _ ↦ (2 : ℝ) • 1
  R22Hat := fun _ ↦ (-1 : ℝ) • 1

/-- Explicit solution $\Upsilon(t) = \frac{1}{2} - \frac{\exp(4t - 4)}{2}$ of `\eqref{eq.RE1}` for
Example 6.1 (`line 1454` of `main.tex`). -/
def example61Upsilon (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  ((1 - Real.exp (4 * t - 4)) / 2) • 1

/-- Explicit solution $\widetilde{\Upsilon}(t) = \frac{1}{t - 2} + 1$ of `\eqref{eq.RE2}` for
Example 6.1 (`line 1454` of `main.tex`). -/
def example61UpsilonTilde (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  ((t - 2)⁻¹ + 1) • 1

/-- Boundedness of `example61Coeffs`. -/
theorem example61_isBoundedCoeffs : IsBoundedCoeffs 1 example61Coeffs :=
  ⟨memDetLinfty_const 1 _, memDetLinfty_const 1 _, memDetLinfty_const 1 _,
    memDetLinfty_const 1 _, memDetLinfty_zero 1, memDetLinfty_zero 1⟩

/-- Boundedness and symmetry of `example61Weights`. -/
theorem example61_isBoundedSymmWeights : IsBoundedSymmWeights 1 example61Weights :=
  ⟨Matrix.isSymm_zero, Matrix.isSymm_zero, memDetLinfty_zero 1,
    .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero 1,
    .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero 1, memDetLinfty_zero 1,
    memDetLinfty_zero 1, memDetLinfty_const 1 _, memDetLinfty_const 1 _,
    .of_forall fun _ ↦ Matrix.isSymm_one.smul _, memDetLinfty_const 1 _,
    .of_forall fun _ ↦ Matrix.isSymm_one.smul _, memDetLinfty_zero 1, memDetLinfty_zero 1,
    memDetLinfty_const 1 _, .of_forall fun _ ↦ Matrix.isSymm_one.smul _,
    memDetLinfty_const 1 _, .of_forall fun _ ↦ Matrix.isSymm_one.smul _⟩

/-- `example61Weights` satisfies `\eqref{eq: simcoeff}`. -/
theorem example61_isSimplifiedWeights : IsSimplifiedWeights 1 example61Weights :=
  ⟨rfl, by ext i j; simp [example61Weights],
    .of_forall fun _ ↦ ⟨rfl, by ext i j; simp [example61Weights], rfl,
      by ext i j; simp [example61Weights]⟩⟩

/-- Strict positive definiteness of `R22 = 2` and `\widetilde{R}_{22} = 1` in Example 6.1. -/
theorem example61_isUniformlyPosDefOn_R22 :
    IsUniformlyPosDefOn 1 example61Weights.R22 ∧
      IsUniformlyPosDefOn 1 example61Weights.R22Tilde := by
  refine ⟨isUniformlyPosDefOn_scalarMat61 one_pos fun _ _ ↦ by norm_num, ?_⟩
  have hEq : example61Weights.R22Tilde = fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext t i j; fin_cases i; fin_cases j; simp [example61Weights]; norm_num
  rw [hEq]
  exact isUniformlyPosDefOn_scalarMat61 one_pos fun _ _ ↦ le_rfl

/-- Exact match between `quadraticCostOfTriple` on `example61Weights` and the display for
$J(\xi; u)$ in Example 6.1 (`line 1418` of `main.tex`). -/
theorem example61_cost_formula {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hSW : IsStandardWienerFiltration ℱ W P) {ζ : Ω → EuclideanSpace ℝ (Fin 1)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hζ : MemAtTimeL2 ℱ P 1 ζ)
    (hu : MemProgressiveL2 ℱ P 1 u) :
    let Y := stateBSDEY hSW 1 example61Coeffs 0 ζ u
    let Z := stateBSDEZ hSW 1 example61Coeffs 0 ζ u
    costFunctional hSW 1 example61Coeffs example61Weights 0 0 ζ u =
      (1 / 2 : ℝ) * (∫ p : ℝ≥0 × Ω,
          (-‖Z p.1 p.2‖ ^ 2 + 2 * ‖u p.1 p.2‖ ^ 2) ∂((timeMeasure 1).prod P) +
        ∫ t : ℝ≥0, (-2 * ⟪expectedProcess P Y t, expectedProcess P u t⟫_ℝ -
          ‖expectedProcess P Z t‖ ^ 2 - ‖expectedProcess P u t‖ ^ 2) ∂(timeMeasure 1)) := by
  have := hSW.isProbabilityMeasure
  intro Y Z
  have hc : IsAssumptionA1 ℱ P 1 example61Coeffs 0 :=
    ⟨example61_isBoundedCoeffs, memProgressiveL2_zero ℱ P 1⟩
  have hsol := isStateBSDESol_stateBSDE hSW hc hζ hu
  have hYp := hsol.1.memProgressiveL2
  have hZp := hsol.2.1
  have hhw := example61_isBoundedSymmWeights
  rw [costFunctional_def, quadraticCostOfTriple_def]
  have hG0 : example61Weights.G = 0 := rfl
  have hGH0 : example61Weights.GHat = 0 := rfl
  simp only [hG0, hGH0, NonhomogTerms.zero_g, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
    NonhomogTerms.zero_rho2, Pi.zero_apply, zero_matVecMul, inner_zero_left, integral_zero,
    mul_zero, add_zero, zero_add]
  have hp_eq : ∫ p : ℝ≥0 × Ω, runningQuadForm (example61Weights.Q (p.1 : ℝ))
        (example61Weights.S1 (p.1 : ℝ)) (example61Weights.S2 (p.1 : ℝ))
        (example61Weights.R11 (p.1 : ℝ)) (example61Weights.R12 (p.1 : ℝ))
        (example61Weights.R22 (p.1 : ℝ)) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2)
        ∂((timeMeasure 1).prod P) =
      ∫ p : ℝ≥0 × Ω, (-‖Z p.1 p.2‖ ^ 2 + 2 * ‖u p.1 p.2‖ ^ 2) ∂((timeMeasure 1).prod P) := by
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [runningQuadForm_def, example61Weights, Pi.zero_apply, zero_matVecMul,
      inner_zero_left, mul_zero, zero_add, add_zero, smul_matVecMul, one_matVecMul,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have ht_eq : ∫ t : ℝ≥0, runningQuadForm (example61Weights.QHat (t : ℝ))
        (example61Weights.S1Hat (t : ℝ)) (example61Weights.S2Hat (t : ℝ))
        (example61Weights.R11Hat (t : ℝ)) (example61Weights.R12Hat (t : ℝ))
        (example61Weights.R22Hat (t : ℝ)) (expectedProcess P Y t) (expectedProcess P Z t)
        (expectedProcess P u t) ∂(timeMeasure 1) =
      ∫ t : ℝ≥0, (-2 * ⟪expectedProcess P Y t, expectedProcess P u t⟫_ℝ -
        ‖expectedProcess P Z t‖ ^ 2 - ‖expectedProcess P u t‖ ^ 2) ∂(timeMeasure 1) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [runningQuadForm_def, example61Weights, Pi.zero_apply, zero_matVecMul,
      inner_zero_left, mul_zero, zero_add, add_zero, smul_matVecMul, one_matVecMul,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (expectedProcess P u t) (expectedProcess P Y t)]
    ring
  rw [hp_eq, ht_eq]

/-- `example61Upsilon` satisfies `IsBackwardRiccati1Sol 1 example61Coeffs example61Weights`. -/
theorem example61_isBackwardRiccati1Sol :
    IsBackwardRiccati1Sol 1 example61Coeffs example61Weights example61Upsilon := by
  let υ : ℝ → ℝ := fun t ↦ (1 - Real.exp (4 * t - 4)) / 2
  let υ' : ℝ → ℝ := fun t ↦ -2 * Real.exp (4 * t - 4)
  have hderiv : ∀ t : ℝ, HasDerivAt υ (υ' t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 4 * s - 4) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul 4).sub_const 4
    have hd2 := (Real.hasDerivAt_exp (4 * t - 4)).comp t hd1
    have hd3 := ((hasDerivAt_const t (1 : ℝ)).sub hd2).div_const 2
    exact hd3.congr_deriv (by dsimp [υ']; ring)
  have hbnd : ∀ t ∈ uIcc (0 : ℝ) (1 : ℝ≥0), |υ' t| ≤ 2 := fun t ht ↦ by
    rw [NNReal.coe_one, uIcc_of_le zero_le_one] at ht
    have h4 : 4 * t - 4 ≤ 0 := by linarith [ht.2]
    have hexp : Real.exp (4 * t - 4) ≤ 1 := Real.exp_le_one_iff.mpr h4
    dsimp [υ']
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _)]
    linarith
  have hAC := ac_scalarMat_of_hasDerivAt61 (T := (1 : ℝ≥0)) (fun t _ ↦ hderiv t) hbnd
  have hsymm : ∀ t ∈ Icc (0 : ℝ) (1 : ℝ≥0), (example61Upsilon t).IsSymm :=
    fun _ _ ↦ Matrix.isSymm_one.smul _
  have hT : example61Upsilon 1 = 0 := by
    simp [example61Upsilon]
  have hunit : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (1 : ℝ≥0)),
      IsUnit (1 + example61Upsilon t * example61Weights.R11 t) := by
    refine .of_forall fun t ↦ ?_
    have heq : 1 + example61Upsilon t * example61Weights.R11 t =
        ((1 + Real.exp (4 * t - 4)) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [example61Upsilon, example61Weights]; ring
    rw [heq]
    exact isUnit_scalarMat61 (by linarith [Real.exp_pos (4 * t - 4)])
  have hres_mem : MemDetLinfty 1 (fun t ↦ (1 + example61Upsilon t * example61Weights.R11 t)⁻¹) := by
    have heq : (fun t ↦ (1 + example61Upsilon t * example61Weights.R11 t)⁻¹) =
        fun t ↦ (((1 + Real.exp (4 * t - 4)) / 2)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext t i j; fin_cases i; fin_cases j
      have hne : (1 + Real.exp (4 * t - 4)) / 2 ≠ 0 := by linarith [Real.exp_pos (4 * t - 4)]
      have hm : 1 + example61Upsilon t * example61Weights.R11 t =
          ((1 + Real.exp (4 * t - 4)) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext a b; fin_cases a; fin_cases b; simp [example61Upsilon, example61Weights]; ring
      rw [hm, inv_smul_one_of_ne_zero hne]
    rw [heq]
    have hcont : ContinuousOn (fun t ↦ ((1 + Real.exp (4 * t - 4)) / 2)⁻¹) (Icc (0 : ℝ) 1) :=
      ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun t _ ↦ by positivity
    exact memDetLinfty_scalar61 hcont
  refine ⟨hAC, hsymm, hT, hunit, hres_mem, ?_⟩
  refine ae_of_all _ fun t ↦ ?_
  have hd : HasDerivAt example61Upsilon (υ' t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t :=
    (hderiv t).smul_const 1
  have hrhs : backwardRiccati1RHS example61Coeffs example61Weights t (example61Upsilon t) =
      υ' t • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [backwardRiccati1RHS_def]
    ext i j; fin_cases i; fin_cases j
    simp [example61Coeffs, example61Weights, example61Upsilon, υ']
    ring
  exact hd.congr_deriv hrhs.symm

/-- `example61UpsilonTilde` satisfies
`IsBackwardRiccati2Sol 1 example61Coeffs example61Weights example61Upsilon`. -/
theorem example61_isBackwardRiccati2Sol :
    IsBackwardRiccati2Sol 1 example61Coeffs example61Weights
      example61Upsilon example61UpsilonTilde := by
  let υt : ℝ → ℝ := fun t ↦ (t - 2)⁻¹ + 1
  let υt' : ℝ → ℝ := fun t ↦ -((t - 2)⁻¹ ^ 2)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 : ℝ≥0), HasDerivAt υt (υt' t) t := fun t ht ↦ by
    rw [NNReal.coe_one, uIcc_of_le zero_le_one] at ht
    have hne : t - 2 ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s - 2) 1 t := (hasDerivAt_id t).sub_const 2
    have hd2 := (hd1.inv hne).add_const 1
    exact hd2.congr_deriv (by dsimp [υt']; field_simp)
  have hbnd : ∀ t ∈ uIcc (0 : ℝ) (1 : ℝ≥0), |υt' t| ≤ 1 := fun t ht ↦ by
    rw [NNReal.coe_one, uIcc_of_le zero_le_one] at ht
    have hge : (1 : ℝ) ≤ |t - 2| := by
      rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
    dsimp [υt']
    rw [abs_neg, abs_pow, abs_inv]
    exact (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ hge) 2).trans_eq (one_pow 2)
  have hAC := ac_scalarMat_of_hasDerivAt61 (T := (1 : ℝ≥0)) hderiv hbnd
  have hsymm : ∀ t ∈ Icc (0 : ℝ) (1 : ℝ≥0), (example61UpsilonTilde t).IsSymm :=
    fun _ _ ↦ Matrix.isSymm_one.smul _
  have hT : example61UpsilonTilde 1 = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [example61UpsilonTilde]; norm_num
  have hunit : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (1 : ℝ≥0)),
      IsUnit (1 + example61Upsilon t * example61Weights.R11Tilde t) := by
    refine .of_forall fun t ↦ ?_
    have heq : 1 + example61Upsilon t * example61Weights.R11Tilde t =
        Real.exp (4 * t - 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [example61Upsilon, example61Weights]; ring
    rw [heq]
    exact isUnit_scalarMat61 (Real.exp_pos _).ne'
  have hres_mem : MemDetLinfty 1
      (fun t ↦ (1 + example61Upsilon t * example61Weights.R11Tilde t)⁻¹) := by
    have heq : (fun t ↦ (1 + example61Upsilon t * example61Weights.R11Tilde t)⁻¹) =
        fun t ↦ (Real.exp (4 * t - 4))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext t i j; fin_cases i; fin_cases j
      have hm : 1 + example61Upsilon t * example61Weights.R11Tilde t =
          Real.exp (4 * t - 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext a b; fin_cases a; fin_cases b; simp [example61Upsilon, example61Weights]; ring
      rw [hm, inv_smul_one_of_ne_zero (Real.exp_pos _).ne']
    rw [heq]
    have hcont : ContinuousOn (fun t ↦ (Real.exp (4 * t - 4))⁻¹) (Icc (0 : ℝ) 1) :=
      (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn.inv₀
        fun t _ ↦ (Real.exp_pos _).ne'
    exact memDetLinfty_scalar61 hcont
  refine ⟨hAC, hsymm, hT, hunit, hres_mem, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have htu : t ∈ uIcc (0 : ℝ) (1 : ℝ≥0) := by rwa [NNReal.coe_one, uIcc_of_le zero_le_one]
  have hd : HasDerivAt example61UpsilonTilde (υt' t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t :=
    (hderiv t htu).smul_const 1
  have hrhs : backwardRiccati2RHS example61Coeffs example61Weights t
      (example61Upsilon t) (example61UpsilonTilde t) =
      υt' t • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have ht1 : t ≤ 1 := by simpa using ht.2
    have hne : t - 2 ≠ 0 := by linarith
    rw [backwardRiccati2RHS_def]
    ext i j; fin_cases i; fin_cases j
    simp only [example61Coeffs, example61Weights, example61Upsilon, example61UpsilonTilde, υt']
    simp [MeanFieldCoeffs.ATilde_apply, MeanFieldCoeffs.BTilde_apply, MeanFieldCoeffs.CTilde_apply,
      MeanFieldWeights.S1Tilde_apply, MeanFieldWeights.S2Tilde_apply,
      MeanFieldWeights.R11Tilde_apply, MeanFieldWeights.R22Tilde_apply, Matrix.mul_apply]
    field_simp; ring
  exact hd.congr_deriv hrhs.symm

/-- Nonnegativity of $\Upsilon$, $\widetilde{\Upsilon}$, $(1 - \Upsilon)^{-1}\Upsilon$, and
$(1 - 2\Upsilon)^{-1}\Upsilon$ in Example 6.1 (`lines 1456–1458` of `main.tex`). -/
theorem example61_riccati_positivity :
    ∀ t ∈ Icc (0 : ℝ) (1 : ℝ≥0),
      (example61Upsilon t).PosSemidef ∧ (example61UpsilonTilde t).PosSemidef ∧
        ((1 + example61Upsilon t * example61Weights.R11 t)⁻¹ * example61Upsilon t).PosSemidef ∧
        ((1 + example61Upsilon t * example61Weights.R11Tilde t)⁻¹ *
          example61Upsilon t).PosSemidef := by
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := by simpa using ht.2
  have hexp_pos : 0 < Real.exp (4 * t - 4) := Real.exp_pos _
  have hexp_le : Real.exp (4 * t - 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hυ_nn : 0 ≤ (1 - Real.exp (4 * t - 4)) / 2 := by linarith
  have hυt_nn : 0 ≤ (t - 2)⁻¹ + 1 := by
    have htm2 : t - 2 ≤ -1 := by linarith
    have hneg1 : (-1 : ℝ) ≤ (t - 2)⁻¹ := by
      rw [← neg_le_neg_iff, neg_neg, ← inv_neg]
      exact inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hr1 : (1 + example61Upsilon t * example61Weights.R11 t)⁻¹ * example61Upsilon t =
      (((1 + Real.exp (4 * t - 4)) / 2)⁻¹ * ((1 - Real.exp (4 * t - 4)) / 2)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hm : 1 + example61Upsilon t * example61Weights.R11 t =
        ((1 + Real.exp (4 * t - 4)) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [example61Upsilon, example61Weights]; ring
    rw [hm, inv_smul_one_of_ne_zero (by linarith), example61Upsilon, smul_mul_smul_comm,
      Matrix.one_mul]
  have hr2 : (1 + example61Upsilon t * example61Weights.R11Tilde t)⁻¹ * example61Upsilon t =
      ((Real.exp (4 * t - 4))⁻¹ * ((1 - Real.exp (4 * t - 4)) / 2)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hm : 1 + example61Upsilon t * example61Weights.R11Tilde t =
        Real.exp (4 * t - 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [example61Upsilon, example61Weights]; ring
    rw [hm, inv_smul_one_of_ne_zero hexp_pos.ne', example61Upsilon, smul_mul_smul_comm,
      Matrix.one_mul]
  refine ⟨Matrix.PosDef.one.posSemidef.smul hυ_nn, Matrix.PosDef.one.posSemidef.smul hυt_nn,
    ?_, ?_⟩
  · rw [hr1]; exact Matrix.PosDef.one.posSemidef.smul (mul_nonneg (by positivity) hυ_nn)
  · rw [hr2]; exact Matrix.PosDef.one.posSemidef.smul (mul_nonneg (by positivity) hυ_nn)

/-- **Uniform convexity of Example 6.1 (`lines 1460–1461` of `main.tex`)** deduced via Theorem 4.1
(`theorem_backwardRiccati_sufficiency`). -/
theorem example61_isAssumptionA3 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hSW : IsStandardWienerFiltration ℱ W P) :
    IsAssumptionA3 hSW 1 example61Coeffs example61Weights :=
  theorem_backwardRiccati_sufficiency hSW example61_isBoundedCoeffs
    example61_isBoundedSymmWeights example61_isSimplifiedWeights
    example61_isUniformlyPosDefOn_R22.1 example61_isUniformlyPosDefOn_R22.2
    example61_isBackwardRiccati1Sol example61_isBackwardRiccati2Sol
    (fun t ht ↦ ⟨(example61_riccati_positivity t ht).1,
      (example61_riccati_positivity t ht).2.1⟩)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
      ⟨(example61_riccati_positivity t ht).2.2.1,
       (example61_riccati_positivity t ht).2.2.2⟩)

/-- **Optimal control and value function of Example 6.1 (`lines 1462–1498` of `main.tex`)**:
under `IsStandardWienerFiltration ℱ W P` and `hζ : MemAtTimeL2 ℱ P 1 ζ`, Theorem 3.5 yields unique
solutions `(η, β)` to the auxiliary BSDE (`line 1466`) and `X` to the decoupled adjoint SDE
`\eqref{adjoint decouple-exa}` (`lines 1480–1487`), the unique optimal control
`\eqref{optimal control-exa}` (`line 1475`), and the explicit value function formula
(`lines 1494–1496`). -/
theorem example61_optimalControl_and_value {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hSW : IsStandardWienerFiltration ℱ W P) {ζ : Ω → EuclideanSpace ℝ (Fin 1)}
    (hζ : MemAtTimeL2 ℱ P 1 ζ) :
    let c := example61Coeffs
    let w := example61Weights
    let Υ := example61Upsilon
    let ΥTilde := example61UpsilonTilde
    ∃ η β X,
      IsAuxBSDESol hSW.isFilteredPreBrownian 1 c w 0 0 Υ ΥTilde ζ η β ∧
      IsDecoupledAdjointSDESol hSW.isFilteredPreBrownian 1 c w 0 Υ ΥTilde η β X ∧
      IsOptimalControl hSW 1 c w 0 0 ζ (optimalControlOfAux P c w 0 Υ ΥTilde η X) ∧
      (∀ u', IsOptimalControl hSW 1 c w 0 0 ζ u' →
        Function.uncurry u' =ᵐ[(timeMeasure 1).prod P]
          Function.uncurry (optimalControlOfAux P c w 0 Υ ΥTilde η X)) ∧
      (∀ t ω, meanFieldBSDEDrift P (auxBSDEA c w Υ) (auxBSDEAHat c w Υ ΥTilde)
          (auxBSDEC c w Υ) (auxBSDECHat c w Υ ΥTilde) (auxBSDEInhomog P c w 0 0 Υ ΥTilde)
          η β t ω =
        (2 : ℝ) • (η t ω - expectedProcess P η t) +
          matVecMul (1 - ΥTilde (t : ℝ)) (expectedProcess P η t)) ∧
      (∀ t ω, optimalControlOfAux P c w 0 Υ ΥTilde η X t ω =
        -X t ω + matVecMul (ΥTilde (t : ℝ)) (expectedProcess P X t) +
          expectedProcess P η t) ∧
      (∀ t ω, meanFieldSDEDrift P (decoupledAdjointA c w Υ) (decoupledAdjointAHat c w Υ ΥTilde)
          (decoupledAdjointDrift P w 0 Υ η β) X t ω =
        -((2 : ℝ) • (X t ω - expectedProcess P X t) +
          matVecMul (1 - ΥTilde (t : ℝ)) (expectedProcess P X t) -
          expectedProcess P η t)) ∧
      (∀ t ω, meanFieldSDEDiff P (decoupledAdjointC c w Υ) (decoupledAdjointCHat c w Υ ΥTilde)
          (decoupledAdjointDiff P w 0 Υ η β) X t ω =
        matVecMul (1 - Υ (t : ℝ))⁻¹ (β t ω - expectedProcess P β t) +
          (2 : ℝ) • matVecMul (1 - (2 : ℝ) • Υ (t : ℝ))⁻¹ (expectedProcess P β t)) ∧
      valueFunction hSW 1 c w 0 0 ζ =
        -(1 / 2 : ℝ) * ∫ p : ℝ≥0 × Ω,
          (⟪β p.1 p.2, matVecMul (1 - Υ (p.1 : ℝ))⁻¹ (β p.1 p.2 - expectedProcess P β p.1) +
            (2 : ℝ) • matVecMul (1 - (2 : ℝ) • Υ (p.1 : ℝ))⁻¹
              (expectedProcess P β p.1)⟫_ℝ +
          ⟪η p.1 p.2, expectedProcess P η p.1⟫_ℝ) ∂((timeMeasure 1).prod P) := by
  have := hSW.isProbabilityMeasure
  intro c w Υ ΥTilde
  have ha1 : IsAssumptionA1 ℱ P 1 c 0 :=
    ⟨example61_isBoundedCoeffs, memProgressiveL2_zero ℱ P 1⟩
  have ha2 : IsAssumptionA2 ℱ P 1 w 0 :=
    example61_isBoundedSymmWeights.isAssumptionA2_zero_nh ℱ P
  have ha3 := example61_isAssumptionA3 hSW
  obtain ⟨η, β, X, hη, hX, hopt, huniq, hval⟩ :=
    theorem_backward_optimalControl_and_valueFunction hSW ha1 ha2
      example61_isSimplifiedWeights ha3 example61_isBackwardRiccati1Sol
      example61_isBackwardRiccati2Sol hζ
  have hA (t : ℝ) : example61Coeffs.A t = (2 : ℝ) • 1 := rfl
  have hAT (t : ℝ) : example61Coeffs.ATilde t = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [example61Coeffs]
  have hB (t : ℝ) : example61Coeffs.B t = (2 : ℝ) • 1 := rfl
  have hBT (t : ℝ) : example61Coeffs.BTilde t = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [example61Coeffs]; norm_num
  have hC (t : ℝ) : example61Coeffs.C t = 0 := rfl
  have hCT (t : ℝ) : example61Coeffs.CTilde t = 0 := by
    ext i j; simp [example61Coeffs]
  have hS1 (t : ℝ) : example61Weights.S1 t = 0 := rfl
  have hS1T (t : ℝ) : example61Weights.S1Tilde t = 0 := by
    ext i j; simp [example61Weights]
  have hS2 (t : ℝ) : example61Weights.S2 t = 0 := rfl
  have hS2T (t : ℝ) : example61Weights.S2Tilde t = (-1 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j; simp [example61Weights]
  have hR11 (t : ℝ) : example61Weights.R11 t = (-1 : ℝ) • 1 := rfl
  have hR11T (t : ℝ) : example61Weights.R11Tilde t = (-2 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j; simp [example61Weights]; norm_num
  have hR22_inv (t : ℝ) :
      (example61Weights.R22 t)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    change ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = _
    rw [inv_smul_one_of_ne_zero (by norm_num)]; norm_num
  have hR22T_inv (t : ℝ) :
      (example61Weights.R22Tilde t)⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have heq : example61Weights.R22Tilde t = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [example61Weights]; norm_num
    rw [heq, inv_one]
  have h1R11 (t : ℝ) :
      1 + example61Weights.R11 t * example61Upsilon t = 1 - example61Upsilon t := by
    ext i j; fin_cases i; fin_cases j; simp [example61Weights, sub_eq_add_neg]
  have h1R11T (t : ℝ) :
      1 + example61Weights.R11Tilde t * example61Upsilon t = 1 - (2 : ℝ) • example61Upsilon t := by
    ext i j; fin_cases i; fin_cases j
    simp [example61Weights, Matrix.mul_apply, sub_eq_add_neg]; ring
  refine ⟨η, β, X, hη, hX, hopt, huniq, fun t ω ↦ ?_, fun t ω ↦ ?_, fun t ω ↦ ?_,
    fun t ω ↦ ?_, ?_⟩
  · dsimp only [c, w, Υ, ΥTilde]
    rw [auxBSDE_drift_apply, hA, hAT, hB, hBT, hC, hCT, hS1, hS1T, hS2, hS2T, hR22_inv, hR22T_inv]
    ext i; fin_cases i
    simp [NonhomogTerms.zero_q, NonhomogTerms.zero_rho1, NonhomogTerms.zero_rho2,
      Matrix.mulVec, dotProduct, Matrix.mul_apply]
    ring
  · dsimp only [c, w, Υ, ΥTilde]
    rw [optimalControlOfAux_apply, hB, hBT, hS2, hS2T, hR22_inv, hR22T_inv]
    ext i; fin_cases i
    simp [NonhomogTerms.zero_rho2, Matrix.mulVec, dotProduct]
    ring
  · dsimp only [c, w, Υ, ΥTilde]
    rw [meanFieldSDEDrift_apply, decoupledAdjointAHat_apply, decoupledAdjointA_apply,
      decoupledAdjointATilde_apply, decoupledAdjointDrift_apply, hA, hAT, hB, hBT, hC, hCT, hS1,
      hS1T, hS2, hS2T, hR22_inv, hR22T_inv]
    ext i; fin_cases i
    simp [NonhomogTerms.zero_q, NonhomogTerms.zero_rho1, NonhomogTerms.zero_rho2,
      Matrix.mulVec, dotProduct, Matrix.mul_apply]
    ring
  · dsimp only [c, w, Υ, ΥTilde]
    rw [meanFieldSDEDiff_apply, decoupledAdjointCHat_apply, decoupledAdjointC_apply,
      decoupledAdjointCTilde_apply, decoupledAdjointDiff_apply, h1R11, h1R11T, hC, hCT, hS1, hS1T,
      hR11, hR11T]
    ext i; fin_cases i
    simp [NonhomogTerms.zero_rho1, Matrix.mulVec, dotProduct]
    ring
  · dsimp only [c, w, Υ, ΥTilde] at hval ⊢
    rw [hval, optimalValueFormula_def]
    simp only [NonhomogTerms.zero_g, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
      NonhomogTerms.zero_rho2, Pi.zero_apply, inner_zero_left, integral_zero, mul_zero,
      zero_add, add_zero, sub_zero]
    have hneg : ∀ (r : ℝ), -(1 / 2 : ℝ) * r = (1 / 2 : ℝ) * (-r) := fun r ↦ by ring
    rw [hneg, ← integral_neg]
    congr 1
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    have h1_eq : (1 + example61Weights.R11 (p.1 : ℝ) * example61Upsilon (p.1 : ℝ))⁻¹ *
        example61Weights.R11 (p.1 : ℝ) = -(1 - example61Upsilon (p.1 : ℝ))⁻¹ := by
      rw [h1R11, hR11, Matrix.mul_smul, Matrix.mul_one, neg_one_smul]
    have h2_eq : (1 + example61Weights.R11Tilde (p.1 : ℝ) * example61Upsilon (p.1 : ℝ))⁻¹ *
        example61Weights.R11Tilde (p.1 : ℝ) =
        -((2 : ℝ) • (1 - (2 : ℝ) • example61Upsilon (p.1 : ℝ))⁻¹) := by
      rw [h1R11T, hR11T, Matrix.mul_smul, Matrix.mul_one,
        show (-2 : ℝ) = -(2 : ℝ) by ring, neg_smul]
    have h3_eq : example61Weights.S1 (p.1 : ℝ) *
          (1 + example61Upsilon (p.1 : ℝ) * example61Weights.R11 (p.1 : ℝ))⁻¹ *
          example61Upsilon (p.1 : ℝ) * (example61Weights.S1 (p.1 : ℝ))ᵀ +
        example61Weights.S2 (p.1 : ℝ) * (example61Weights.R22 (p.1 : ℝ))⁻¹ *
          (example61Weights.S2 (p.1 : ℝ))ᵀ = 0 := by
      rw [hS1, hS2]; simp
    have h4_eq : example61Weights.S1Tilde (p.1 : ℝ) *
          (1 + example61Upsilon (p.1 : ℝ) * example61Weights.R11Tilde (p.1 : ℝ))⁻¹ *
          example61Upsilon (p.1 : ℝ) * (example61Weights.S1Tilde (p.1 : ℝ))ᵀ +
        example61Weights.S2Tilde (p.1 : ℝ) * (example61Weights.R22Tilde (p.1 : ℝ))⁻¹ *
          (example61Weights.S2Tilde (p.1 : ℝ))ᵀ =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hS1T, hS2T, hR22T_inv]; simp
    have h5_eq : example61Weights.S1 (p.1 : ℝ) *
        (1 + example61Upsilon (p.1 : ℝ) * example61Weights.R11 (p.1 : ℝ))⁻¹ = 0 := by
      rw [hS1, Matrix.zero_mul]
    have h6_eq : example61Weights.S1Tilde (p.1 : ℝ) *
        (1 + example61Upsilon (p.1 : ℝ) * example61Weights.R11Tilde (p.1 : ℝ))⁻¹ = 0 := by
      rw [hS1T, Matrix.zero_mul]
    rw [h1_eq, h2_eq, h3_eq, h4_eq, h5_eq, h6_eq]
    simp only [Pi.zero_apply, zero_matVecMul, zero_add, neg_matVecMul, smul_matVecMul,
      one_matVecMul, matVecMul_zero, inner_neg_right, inner_add_right, inner_smul_right,
      inner_zero_right, expectedProcess_apply, integral_zero, sub_zero, mul_zero]
    ring

end Example61

end Papers.arxiv_2412_20650

end
