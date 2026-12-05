module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Hetényi, "Scaling of the bulk
   polarization in extended and localized phases of a quasiperiodic model", arXiv:2408.16876
   (v1), https://arxiv.org/abs/2408.16876v1, DOI: https://doi.org/10.1103/PhysRevB.110.125124.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16876.Cumulants
public import Papers.arxiv_2408_16876.GeometricBinder
public import Papers.arxiv_2408_16876.AubryAndre

/-!
# Counterexamples and Repairs for Source Discrepancies in `arXiv:2408.16876v1`

Formal counterexamples and repaired statements for the two mathematical discrepancies in
`artcl1_rxv.tex`:

1. **Erratum 1 (Section II.B, Eq. `\label{eqn:C_M}`, line 105)**: the printed formula
   $C_3 = M_3 - 3 M_2 M_1^2 + 2 M_1^3$ yields $-30 \neq 0$ at $M_1 = 2, M_2 = 5, M_3 = 14$,
   whereas the repaired relation $C_3 = M_3 - 3 M_2 M_1 + 2 M_1^3$ vanishes.
2. **Erratum 2 (Section II.E, line 197 & Section V, lines 264, 299)**: for $L = 6 > 0$, $Z_0 = 1$,
   $|Z_1| = 1/2$, $Z_2 = 0$, Eqs.– give $U_4 = 2/3 \neq 1/3$,
   witnessed both by `raisedCosineDensity 6` and by `twoComponentLatticeState`.
-/

public section

namespace Papers.arxiv_2408_16876

open Complex
open scoped Real InnerProductSpace Matrix

/-! ### Erratum 1: Third Cumulant Moment Expansion (Section II.B, Eq. `eqn:C_M`, line 105) -/

/-- The formula $M_3 - 3 M_2 M_1^2 + 2 M_1^3$ printed for the third cumulant in
`artcl1_rxv.tex` Eq. (`\label{eqn:C_M}`, line 105) of `arXiv:2408.16876v1`. -/
def paperPrintedThirdCumulant {R : Type*} [Ring R] (M₁ M₂ M₃ : R) : R :=
  M₃ - 3 * M₂ * M₁ ^ 2 + 2 * M₁ ^ 3

lemma paperPrintedThirdCumulant_def {R : Type*} [Ring R] (M₁ M₂ M₃ : R) :
    paperPrintedThirdCumulant M₁ M₂ M₃ = M₃ - 3 * M₂ * M₁ ^ 2 + 2 * M₁ ^ 3 := by
  unfold paperPrintedThirdCumulant; rfl

/-- Counterexample to `artcl1_rxv.tex` Eq. (`\label{eqn:C_M}`, line 105): the shifted Rademacher
variable $X(x) = x + 2$ (uniform on $\{1, 3\}$) has raw moments $M_1 = 2$, $M_2 = 5$, $M_3 = 14$
and $\kappa_3 = 0$, whereas `paperPrintedThirdCumulant 2 5 14 = -30 ≠ 0`. -/
theorem erratum_thirdCumulant_counterexample :
    let X : ℝ → ℝ := fun x ↦ x + 2
    ProbabilityTheory.moment X 1 TauCeti.Probability.rademacherMeasure = 2 ∧
      ProbabilityTheory.moment X 2 TauCeti.Probability.rademacherMeasure = 5 ∧
      ProbabilityTheory.moment X 3 TauCeti.Probability.rademacherMeasure = 14 ∧
      ProbabilityTheory.cumulant X 3 TauCeti.Probability.rademacherMeasure = 0 ∧
      cumulantThree (2 : ℝ) 5 14 = 0 ∧
      paperPrintedThirdCumulant (2 : ℝ) 5 14 = -30 ∧
      paperPrintedThirdCumulant (2 : ℝ) 5 14 ≠ 0 := by
  intro X
  have hm1 : ProbabilityTheory.moment X 1 TauCeti.Probability.rademacherMeasure = 2 := by
    rw [ProbabilityTheory.moment_def]
    change ∫ x : ℝ, (x + 2) ^ 1 ∂TauCeti.Probability.rademacherMeasure = 2
    rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
  have hm2 : ProbabilityTheory.moment X 2 TauCeti.Probability.rademacherMeasure = 5 := by
    rw [ProbabilityTheory.moment_def]
    change ∫ x : ℝ, (x + 2) ^ 2 ∂TauCeti.Probability.rademacherMeasure = 5
    rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
  have hm3 : ProbabilityTheory.moment X 3 TauCeti.Probability.rademacherMeasure = 14 := by
    rw [ProbabilityTheory.moment_def]
    change ∫ x : ℝ, (x + 2) ^ 3 ∂TauCeti.Probability.rademacherMeasure = 14
    rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
  have hc3 : ProbabilityTheory.cumulant X 3 TauCeti.Probability.rademacherMeasure = 0 := by
    change ProbabilityTheory.cumulant (fun ω : ℝ ↦ id ω + 2) 3
      TauCeti.Probability.rademacherMeasure = 0
    rw [ProbabilityTheory.cumulant_add_const_of_two_le
      ProbabilityTheory.zero_mem_interior_integrableExpSet_rademacherMeasure 2 (by decide),
      ProbabilityTheory.cumulant_id_rademacherMeasure_three]
  refine ⟨hm1, hm2, hm3, hc3, ?_, ?_, ?_⟩
  · rw [cumulantThree_def]; norm_num
  · rw [paperPrintedThirdCumulant_def]; norm_num
  · rw [paperPrintedThirdCumulant_def]; norm_num

/-- Repaired third cumulant formula $C_3 = M_3 - 3 M_2 M_1 + 2 M_1^3$ over any ring $R$. -/
theorem erratum_thirdCumulant_repair {R : Type*} [Ring R] (M₁ M₂ M₃ : R) :
    cumulantThree M₁ M₂ M₃ = M₃ - 3 * M₂ * M₁ + 2 * M₁ ^ 3 :=
  cumulantThree_def M₁ M₂ M₃

/-! ### Erratum 2: Two-Fold Degenerate Geometric Binder Cumulant (Section II.E & Section V) -/

/-- Equal-weight superposition of two adjacent Bloch plane waves
$\Psi = \frac{1}{\sqrt{2}}(\psi_0 + \psi_1)$ on `EuclideanSpace ℂ (Fin 6)`, realizing a
two-fold degenerate extended state whose two momenta are separated by $2\pi/6$. -/
noncomputable def twoComponentLatticeState : EuclideanSpace ℂ (Fin 6) :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (planeWaveState 6 0 + planeWaveState 6 1)

lemma twoComponentLatticeState_def :
    twoComponentLatticeState =
      ((Real.sqrt 2)⁻¹ : ℂ) • (planeWaveState 6 0 + planeWaveState 6 1) := by
  unfold twoComponentLatticeState; rfl

private lemma slaterTwistExpectation_fin_one_inner {L : ℕ} (ψ : EuclideanSpace ℂ (Fin L))
    (q : ℤ) :
    slaterTwistExpectation (fun _ : Fin 1 ↦ ψ) q = ⟪ψ, oneBodyTwist L q ψ⟫_ℂ := by
  rw [slaterTwistExpectation_eq_det, Matrix.det_fin_one]
  rfl

private lemma oneBodyTwist_planeWaveState (L : ℕ) (m q : ℤ) :
    oneBodyTwist L q (planeWaveState L m) = planeWaveState L (m + q) := by
  ext j
  simp only [oneBodyTwist_apply, planeWaveState_apply, Int.cast_add]
  have harg : Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ) +
      Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ) =
      Complex.I * (2 * (Real.pi : ℂ) * ((m : ℂ) + (q : ℂ)) / (L : ℂ)) * (j.val : ℂ) := by
    ring
  rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, harg]

private lemma planeWaveState_inner_add (L : ℕ) [NeZero L] (m : ℤ) {q : ℤ} (hq1 : 1 ≤ q)
    (hqL : q < (L : ℤ)) :
    ⟪planeWaveState L m, planeWaveState L (m + q)⟫_ℂ = 0 := by
  rw [← oneBodyTwist_planeWaveState L m q, ← slaterTwistExpectation_fin_one_inner]
  exact planeWaveState_twistExpectation_eq_zero L m hq1 hqL

/-- Twist expectation values $Z_0 = 1$, $Z_1 = 1/2$, $\|Z_1\| = 1/2$, $Z_2 = 0$, and geometric
Binder cumulant $U_4 = 2/3 \neq 1/3$ for `twoComponentLatticeState` on `Fin 6`. -/
theorem twoComponentLatticeState_geometricBinderCumulant :
    let Z : ℤ → ℂ := fun q ↦ slaterTwistExpectation (fun _ : Fin 1 ↦ twoComponentLatticeState) q
    Z 0 = 1 ∧ Z 1 = 1 / 2 ∧ ‖Z 1‖ = 1 / 2 ∧ Z 2 = 0 ∧
      geometricBinderCumulant 6 (Z 1) (Z 2) = 2 / 3 ∧
      geometricBinderCumulant 6 (Z 1) (Z 2) ≠ 1 / 3 := by
  intro Z
  have h00 : ⟪planeWaveState 6 0, planeWaveState 6 0⟫_ℂ = 1 := planeWaveState_inner_self 6 0
  have h11 : ⟪planeWaveState 6 1, planeWaveState 6 1⟫_ℂ = 1 := planeWaveState_inner_self 6 1
  have h01 : ⟪planeWaveState 6 0, planeWaveState 6 1⟫_ℂ = 0 :=
    planeWaveState_inner_add 6 0 (q := 1) (by decide) (by decide)
  have h10 : ⟪planeWaveState 6 1, planeWaveState 6 0⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h01, map_zero]
  have h02 : ⟪planeWaveState 6 0, planeWaveState 6 2⟫_ℂ = 0 :=
    planeWaveState_inner_add 6 0 (q := 2) (by decide) (by decide)
  have h03 : ⟪planeWaveState 6 0, planeWaveState 6 3⟫_ℂ = 0 :=
    planeWaveState_inner_add 6 0 (q := 3) (by decide) (by decide)
  have h12 : ⟪planeWaveState 6 1, planeWaveState 6 2⟫_ℂ = 0 :=
    planeWaveState_inner_add 6 1 (q := 1) (by decide) (by decide)
  have h13 : ⟪planeWaveState 6 1, planeWaveState 6 3⟫_ℂ = 0 :=
    planeWaveState_inner_add 6 1 (q := 2) (by decide) (by decide)
  have hc2 : starRingEnd ℂ ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    simp only [map_inv₀, Complex.conj_ofReal]
    field_simp [hne]; rw [hsq]
  have hZ0 : Z 0 = 1 := by
    dsimp only [Z]
    rw [slaterTwistExpectation_fin_one_inner, oneBodyTwist_zero, LinearMap.id_apply,
      twoComponentLatticeState_def, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, inner_add_right, h00, h01, h10, h11]
    simp only [add_zero, zero_add]
    change (starRingEnd ℂ) (↑√2)⁻¹ * ((↑√2)⁻¹ * (1 + 1)) = 1
    linear_combination hc2 * (1 + 1)
  have hZ1 : Z 1 = 1 / 2 := by
    dsimp only [Z]
    rw [slaterTwistExpectation_fin_one_inner, twoComponentLatticeState_def, map_smul, map_add,
      oneBodyTwist_planeWaveState, oneBodyTwist_planeWaveState, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, inner_add_right]
    have h01' : ⟪planeWaveState 6 0, planeWaveState 6 (0 + 1)⟫_ℂ = 0 := h01
    have h02' : ⟪planeWaveState 6 0, planeWaveState 6 (1 + 1)⟫_ℂ = 0 := h02
    have h11' : ⟪planeWaveState 6 1, planeWaveState 6 (0 + 1)⟫_ℂ = 1 := h11
    have h12' : ⟪planeWaveState 6 1, planeWaveState 6 (1 + 1)⟫_ℂ = 0 := h12
    rw [h01', h02', h11', h12']
    simp only [add_zero, zero_add]
    change (starRingEnd ℂ) (↑√2)⁻¹ * ((↑√2)⁻¹ * 1) = 1 / 2
    rw [mul_one]; exact hc2
  have hZ2 : Z 2 = 0 := by
    dsimp only [Z]
    rw [slaterTwistExpectation_fin_one_inner, twoComponentLatticeState_def, map_smul, map_add,
      oneBodyTwist_planeWaveState, oneBodyTwist_planeWaveState, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, inner_add_right]
    have h02' : ⟪planeWaveState 6 0, planeWaveState 6 (0 + 2)⟫_ℂ = 0 := h02
    have h03' : ⟪planeWaveState 6 0, planeWaveState 6 (1 + 2)⟫_ℂ = 0 := h03
    have h12' : ⟪planeWaveState 6 1, planeWaveState 6 (0 + 2)⟫_ℂ = 0 := h12
    have h13' : ⟪planeWaveState 6 1, planeWaveState 6 (1 + 2)⟫_ℂ = 0 := h13
    rw [h02', h03', h12', h13']
    simp
  have hnormZ1 : ‖Z 1‖ = 1 / 2 := by rw [hZ1]; norm_num
  have hgbc : geometricBinderCumulant 6 (Z 1) (Z 2) = 2 / 3 := by
    rw [hZ2]; exact geometricBinderCumulant_degenerate (by norm_num) hnormZ1
  refine ⟨hZ0, hZ1, hnormZ1, hZ2, hgbc, ?_⟩
  rw [hgbc]; norm_num

/-- Counterexample to `artcl1_rxv.tex` Section II.E (line 197) and Section V (lines 264, 299):
for $L = 6 > 0$, $Z_0 = 1$, $Z_1 = 1/2$, $Z_2 = 0$ (realized both by `raisedCosineDensity 6` and
by `twoComponentLatticeState`), $C_2^{\mathrm{GBC}} = 9/\pi^2$, $C_4^{\mathrm{GBC}} = -162/\pi^4$,
and $U_4^{\mathrm{GBC}} = 2/3 \neq 1/3$. -/
theorem erratum_degenerate_gbc_counterexample :
    gbcSecondCumulant 6 (1 / 2) = 9 / Real.pi ^ 2 ∧
      gbcFourthCumulant 6 (1 / 2) 0 = -162 / Real.pi ^ 4 ∧
      geometricBinderCumulant 6 (1 / 2) 0 = 2 / 3 ∧
      geometricBinderCumulant 6 (1 / 2) 0 ≠ 1 / 3 ∧
      discreteCharFun (raisedCosineDensity 6) 6 0 = 1 ∧
      discreteCharFun (raisedCosineDensity 6) 6 1 = 1 / 2 ∧
      discreteCharFun (raisedCosineDensity 6) 6 2 = 0 ∧
      geometricBinderCumulant 6
        (discreteCharFun (raisedCosineDensity 6) 6 1)
        (discreteCharFun (raisedCosineDensity 6) 6 2) = 2 / 3 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc2 : gbcSecondCumulant 6 (1 / 2) = 9 / Real.pi ^ 2 := by
    rw [gbcSecondCumulant_def]; norm_num; field_simp [hpi]; ring
  have hc4 : gbcFourthCumulant 6 (1 / 2) 0 = -162 / Real.pi ^ 4 := by
    rw [gbcFourthCumulant_def]; norm_num; field_simp [hpi]; ring
  have hu4 : geometricBinderCumulant 6 (1 / 2) 0 = 2 / 3 :=
    geometricBinderCumulant_degenerate (by norm_num) (by norm_num)
  refine ⟨hc2, hc4, hu4, ?_, ?_, ?_, ?_, raisedCosine_geometricBinderCumulant (by norm_num)⟩
  · rw [hu4]; norm_num
  · rw [raisedCosine_discreteCharFun (by norm_num) 0]; simp
  · rw [raisedCosine_discreteCharFun (by norm_num) 1]; simp
  · rw [raisedCosine_discreteCharFun (by norm_num) 2]; simp

end Papers.arxiv_2408_16876
