module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl F. Warnick, Frederic Broyde, Lukas
   Jelinek, Miloslav Capek, Evelyne Clavelier, "Generalized Friis Transmission Formula Using
   Active Antenna Available Power and Unnamed Power Gain", arXiv:2401.13775 (v1),
   https://arxiv.org/abs/2401.13775, DOI: https://doi.org/10.1109/TAP.2024.3427400. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.13775/README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2401_13775.MaximizationAndBounds

/-!
# Intended-Domain Non-Vacuity Witness and Unequal-Port Counterexamples

Concrete finite-dimensional multiport impedance networks verifying intended-domain joint
satisfiability and sharpness of the port-count hypotheses in `arXiv:2401.13775v1`:

1. **`2 × 2` reciprocal multiport witness (`multiport_twoByTwo_intendedDomain_witness`)**:
   A coupled `2 × 2` reciprocal antenna array system with `50 Ω` source/load terminations and
   distinct singular values (`4` and `2`), demonstrating jointly that all reciprocity,
   invertibility, positive-definiteness, and non-degeneracy hypotheses hold simultaneously, that
   link-direction reciprocity `G_AU^a = G_BU^a` holds under conjugate pattern matching, and that
   `0 < G_AU,MIN < G_AU,MAX` with `G_AU,MAX = G_BU,MAX` and `G_AU,MIN = G_BU,MIN`.
2. **`2 × 1` unequal-port counterexample (`exists_twoByOne_reciprocal_unnamedPowerGainMin_ne`)**:
   A reciprocal `2 × 1` multiport system (`N₁ = 2`, `N₂ = 1`) satisfying all standing network
   assumptions for which `G_AU,MIN = 0 < G_BU,MIN`, disproving the unconditional equality
   `G_AU,MIN = G_BU,MIN` when `N₁ ≠ N₂`.
3. **`1 × 2` unequal-port counterexample (`exists_oneByTwo_reciprocal_minA_gt_sSupB`)**:
   A reciprocal `1 × 2` multiport system (`N₁ = 1`, `N₂ = 2`) with a nullspace reverse excitation
   `v_s2 ≠ 0` satisfying `max_{w_1oc ≠ 0} G_BU^a(v_s2, w_1oc) = 0 < G_AU,MIN`, disproving the
   unconditional lower bound `G_AU,MIN ≤ max_{w₁} G_BU^a(i₂, w₁)` when `N₁ < N₂`.

## Main declarations

- `Papers.«arxiv-2401.13775».multiport_twoByTwo_intendedDomain_witness`
- `Papers.«arxiv-2401.13775».exists_twoByOne_reciprocal_unnamedPowerGainMin_ne`
- `Papers.«arxiv-2401.13775».exists_oneByTwo_reciprocal_minA_gt_sSupB`
-/

public section

namespace Papers.arxiv_2401_13775

open scoped Matrix ComplexOrder MatrixOrder

section Helpers

private lemma isSymm_diagonal_complex {n : Type*} [DecidableEq n] (d : n → ℂ) :
    (Matrix.diagonal d).IsSymm := by
  ext i j
  by_cases h : i = j
  · simp [Matrix.transpose_apply, h]
  · simp [Matrix.transpose_apply, h, Ne.symm h]

private lemma realPart_diagonal {n : Type*} [DecidableEq n] (d : n → ℂ) :
    realPart (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ (d i).re) := by
  ext i j
  by_cases h : i = j <;> simp [realPart_apply, h]

private lemma ofRealPart_diagonal {n : Type*} [DecidableEq n] (d : n → ℂ) :
    ofRealPart (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ ((d i).re : ℂ)) := by
  rw [ofRealPart_def, realPart_diagonal]
  ext i j
  by_cases h : i = j <;> simp [h]

private lemma isUnit_diagonal_complex {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℂ}
    (hd : ∀ i, d i ≠ 0) : IsUnit (Matrix.diagonal d) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i

private lemma inv_diagonal_complex {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℂ}
    (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    simp [mul_inv_cancel₀ (hd i)]
  · simp [h]

private lemma posDef_hermitianPart_diagonal {n : Type*} [Finite n] [DecidableEq n] {d : n → ℂ}
    (hd : ∀ i, 0 < (d i).re) :
    (hermitianPart (Matrix.diagonal d)).PosDef := by
  rw [posDef_hermitianPart_iff_realPart_of_isSymm (isSymm_diagonal_complex d),
    realPart_diagonal]
  exact Matrix.PosDef.diagonal hd

private lemma weightedQuadForm_ofRealPart_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) (x : n → ℂ) :
    weightedQuadForm (ofRealPart (Matrix.diagonal d)) x =
      ∑ i, (d i).re * Complex.normSq (x i) := by
  rw [ofRealPart_def, realPart_diagonal, weightedQuadForm_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : (∑ j, ((Matrix.diagonal (fun k ↦ (d k).re)) i j : ℂ) * x j) =
      ((d i).re : ℂ) * x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hrow]
  have hterm : star (x i) * (((d i).re : ℂ) * x i) =
      (((d i).re * Complex.normSq (x i) : ℝ) : ℂ) := by
    have hmul : star (x i) * (((d i).re : ℂ) * x i) =
        ((d i).re : ℂ) * (star (x i) * x i) := by ring
    have hns : star (x i) * x i = (Complex.normSq (x i) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hmul, hns, Complex.ofReal_mul]
  rw [hterm, Complex.ofReal_re]

private lemma isUnit_cfc_sqrt_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.PosDef) : IsUnit (CFC.sqrt B) := by
  have hmul : IsUnit (CFC.sqrt B * CFC.sqrt B) := by
    rw [CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB.posSemidef)]
    exact hB.isUnit
  exact isUnit_of_mul_isUnit_left hmul

private lemma pos_quadForm_inv_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {H A : Matrix n n ℂ} (hH : H.PosDef) (hu : IsUnit A) {v : n → ℂ} (hv : v ≠ 0) :
    0 < weightedQuadForm H (A⁻¹ *ᵥ v) := by
  have hudet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hAv : A⁻¹ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    calc v = (A * A⁻¹) *ᵥ v := by rw [Matrix.mul_nonsing_inv _ hudet, Matrix.one_mulVec]
      _ = A *ᵥ (A⁻¹ *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  exact weightedQuadForm_pos hH hAv

end Helpers

section TwoByTwoWitness

private lemma zin1Two_eq :
    inputImpedance₁ (Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ)))
        (Matrix.diagonal ![4, 2]) (Matrix.diagonal ![4, 2])ᵀ
        (Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ)))
        (Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ))) =
      Matrix.diagonal ![(50 - 16 / 100 : ℂ), 50 - 4 / 100] := by
  have hsum :
      Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ)) +
        Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ)) =
      Matrix.diagonal (fun _ : Fin 2 ↦ (100 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  ext i j
  rw [inputImpedance₁_def, hsum,
    inv_diagonal_complex (fun i ↦ by fin_cases i <;> norm_num)]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma zin2Two_eq :
    inputImpedance₂ (Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ)))
        (Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ)))
        (Matrix.diagonal ![4, 2]) (Matrix.diagonal ![4, 2])ᵀ
        (Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ))) =
      Matrix.diagonal ![(50 - 16 / 100 : ℂ), 50 - 4 / 100] := by
  have hsum :
      Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ)) +
        Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ)) =
      Matrix.diagonal (fun _ : Fin 2 ↦ (100 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  ext i j
  rw [inputImpedance₂_def, hsum,
    inv_diagonal_complex (fun i ↦ by fin_cases i <;> norm_num)]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Intended-domain joint non-vacuity witness on a concrete `2 × 2` reciprocal multiport
antenna system (`N₁ = N₂ = 2`) with `50 Ω` source and load terminations and distinct singular
transfer couplings `4` and `2`: all reciprocity, invertibility, and positive-definiteness
hypotheses hold simultaneously, link-direction reciprocity `G_AU^a = G_BU^a` holds under
conjugate pattern matching, `max_{w_2oc ≠ 0} G_AU^a = G_AU`, `G_AU,MAX = G_BU,MAX`,
`G_AU,MIN = G_BU,MIN`, and `0 < G_AU,MIN < G_AU,MAX`. -/
theorem multiport_twoByTwo_intendedDomain_witness :
    let Z₁₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
    let Z_s : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
    let Z₁₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![4, 2]
    let Z₂₁ : Matrix (Fin 2) (Fin 2) ℂ := Z₁₂ᵀ
    let v_s1 : Fin 2 → ℂ := ![1, 0]
    let v_s2 : Fin 2 → ℂ := ![0, 1]
    (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₁₁).IsSymm ∧
      Z_s.IsSymm ∧
      IsUnit (Z_s + Z₁₁) ∧
      IsUnit (Z_s + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₁₁ Z_s) ∧
      IsUnit (Z_s + inputImpedance₂ Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁) ∧
      (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₁₁ Z_s)).PosDef ∧
      (hermitianPart (inputImpedance₂ Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁)).PosDef ∧
      activeUnnamedPowerGainFromVoltagesA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s v_s1
        ((1 : ℂ) • star (sourceCurrentB Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s v_s2)) =
      activeUnnamedPowerGainFromVoltagesB Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s v_s2
        ((1 : ℂ) • star (sourceCurrentA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s v_s1)) ∧
      sSup { r : ℝ | ∃ w_2oc : Fin 2 → ℂ, w_2oc ≠ 0 ∧
        r = activeUnnamedPowerGainHermA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s v_s1 w_2oc } =
        unnamedPowerGainA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s v_s1 ∧
      unnamedPowerGainMaxA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s =
        unnamedPowerGainMaxB Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s ∧
      unnamedPowerGainMinA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s =
        unnamedPowerGainMinB Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s ∧
      0 < unnamedPowerGainMinA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s ∧
      unnamedPowerGainMinA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s <
        unnamedPowerGainMaxA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s := by
  dsimp only
  set Z₁₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
  set Z_s : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
  set Z₁₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![4, 2]
  set Z₂₁ : Matrix (Fin 2) (Fin 2) ℂ := Z₁₂ᵀ
  have hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₁₁).IsSymm :=
    (fromBlocks_isSymm_iff Z₁₁ Z₁₂ Z₂₁ Z₁₁).mpr
      ⟨isSymm_diagonal_complex _, isSymm_diagonal_complex _, rfl⟩
  have hs : Z_s.IsSymm := isSymm_diagonal_complex _
  have hsum : Z_s + Z₁₁ = Matrix.diagonal (fun _ ↦ (100 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z_s, Z₁₁] <;> norm_num
  have hu : IsUnit (Z_s + Z₁₁) := by
    rw [hsum]
    exact isUnit_diagonal_complex fun i ↦ by fin_cases i <;> norm_num
  have hzin1 : inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₁₁ Z_s =
      Matrix.diagonal ![(50 - 16 / 100 : ℂ), 50 - 4 / 100] := zin1Two_eq
  have hzin2 : inputImpedance₂ Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ =
      Matrix.diagonal ![(50 - 16 / 100 : ℂ), 50 - 4 / 100] := zin2Two_eq
  have hsum_in1 : Z_s + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₁₁ Z_s =
      Matrix.diagonal ![(100 - 16 / 100 : ℂ), 100 - 4 / 100] := by
    rw [hzin1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z_s] <;> norm_num
  have hsum_in2 : Z_s + inputImpedance₂ Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ =
      Matrix.diagonal ![(100 - 16 / 100 : ℂ), 100 - 4 / 100] := by
    rw [hzin2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z_s] <;> norm_num
  have hu_in1 : IsUnit (Z_s + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₁₁ Z_s) := by
    rw [hsum_in1]
    exact isUnit_diagonal_complex fun i ↦ by fin_cases i <;> norm_num
  have hu_in2 : IsUnit (Z_s + inputImpedance₂ Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁) := by
    rw [hsum_in2]
    exact isUnit_diagonal_complex fun i ↦ by fin_cases i <;> norm_num
  have hH1 : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₁₁ Z_s)).PosDef := by
    rw [hzin1]
    exact posDef_hermitianPart_diagonal fun i ↦ by fin_cases i <;> norm_num
  have hH2 : (hermitianPart (inputImpedance₂ Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁)).PosDef := by
    rw [hzin2]
    exact posDef_hermitianPart_diagonal fun i ↦ by fin_cases i <;> norm_num
  have hv1 : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  have hv2 : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 1
  have hH1_pos : 0 < weightedQuadForm
      (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₁₁ Z_s))
      ((Z_s + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₁₁ Z_s)⁻¹ *ᵥ ![1, 0]) :=
    pos_quadForm_inv_mulVec hH1 hu_in1 hv1
  have hZin1_symm : (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₁₁ Z_s).IsSymm := by
    rw [hzin1]
    exact isSymm_diagonal_complex _
  have hZin2_symm : (inputImpedance₂ Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁).IsSymm := by
    rw [hzin2]
    exact isSymm_diagonal_complex _
  have hQ1 : weightedQuadForm (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₁₁ Z_s))
      (sourceCurrentA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s ![1, 0]) ≠ 0 := by
    have h1 := hH1_pos
    rw [hermitianPart_eq_ofRealPart_of_isSymm hZin1_symm, add_comm] at h1
    rw [sourceCurrentA_def]
    exact h1.ne'
  have hQ2 : weightedQuadForm (ofRealPart (inputImpedance₂ Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁))
      (sourceCurrentB Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s ![0, 1]) ≠ 0 := by
    have h2 := pos_quadForm_inv_mulVec hH2 hu_in2 hv2
    rw [hermitianPart_eq_ofRealPart_of_isSymm hZin2_symm, add_comm] at h2
    rw [sourceCurrentB_def]
    exact h2.ne'
  have hinv1 : (Z_s + Matrix.diagonal ![(50 - 16 / 100 : ℂ), 50 - 4 / 100])⁻¹ =
      Matrix.diagonal ![(100 - 16 / 100 : ℂ)⁻¹, (100 - 4 / 100)⁻¹] := by
    rw [← hzin1, hsum_in1,
      inv_diagonal_complex (fun i ↦ by fin_cases i <;> norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hinv_s : (Z_s + Z₁₁)⁻¹ = Matrix.diagonal (fun _ ↦ (100 : ℂ)⁻¹) := by
    rw [hsum, inv_diagonal_complex (fun i ↦ by fin_cases i <;> norm_num)]
  have hgain_e0 :
      unnamedPowerGainA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s ![1, 0] =
        (4 / 100 : ℝ) ^ 2 * (100 - 16 / 100) ^ 2 / (4 * (50 - 16 / 100) ^ 2) := by
    rw [unnamedPowerGainA_def, hzin1, hzin2,
      hermitianPart_eq_ofRealPart_of_isSymm (isSymm_diagonal_complex _),
      hinv1, hinv_s, weightedQuadForm_ofRealPart_diagonal,
      ofRealPart_diagonal,
      inv_diagonal_complex (fun i ↦ by fin_cases i <;> norm_num),
      weightedQuadForm_def]
    simp [Z₁₂, Z₂₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Complex.normSq_apply]
    norm_num
  have hgain_e1 :
      unnamedPowerGainA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s ![0, 1] =
        (2 / 100 : ℝ) ^ 2 * (100 - 4 / 100) ^ 2 / (4 * (50 - 4 / 100) ^ 2) := by
    rw [unnamedPowerGainA_def, hzin1, hzin2,
      hermitianPart_eq_ofRealPart_of_isSymm (isSymm_diagonal_complex _),
      hinv1, hinv_s, weightedQuadForm_ofRealPart_diagonal,
      ofRealPart_diagonal,
      inv_diagonal_complex (fun i ↦ by fin_cases i <;> norm_num),
      weightedQuadForm_def]
    simp [Z₁₂, Z₂₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Complex.normSq_apply]
    norm_num
  have hmin_pos : 0 < unnamedPowerGainMinA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s := by
    rw [unnamedPowerGainMinA_eq_quarter_rayleighInf hH1 hH2 hu_in1]
    have hZ21_diag : Z₂₁ = Matrix.diagonal ![4, 2] := by
      dsimp only [Z₂₁, Z₁₂]
      exact Matrix.diagonal_transpose _
    have hK_unit : IsUnit (whitenedTransferA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s) := by
      have hM : IsUnit (transferMatrixA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s) := by
        rw [transferMatrixA_def, hsum_in1, hinv_s, hZ21_diag]
        refine IsUnit.mul (IsUnit.mul ?_ ?_) ?_
        · exact isUnit_diagonal_complex fun i ↦ by fin_cases i <;> norm_num
        · exact isUnit_diagonal_complex fun i ↦ by fin_cases i <;> norm_num
        · exact isUnit_diagonal_complex fun i ↦ by fin_cases i <;> norm_num
      rw [whitenedTransferA_def]
      exact IsUnit.mul (IsUnit.mul (isUnit_cfc_sqrt_posDef hH2.inv) hM)
        (isUnit_cfc_sqrt_posDef hH1.inv)
    have hK_det : IsUnit (whitenedTransferA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hK_unit
    have h_frob : ∀ x : Fin 2 → ℂ, normSqVec x ≤
        (∑ i, ∑ j, Complex.normSq
          ((whitenedTransferA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s)⁻¹ i j)) *
        normSqVec (whitenedTransferA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s *ᵥ x) := by
      intro x
      have h1 := normSqVec_mulVec_le_frobenius
        (whitenedTransferA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s)⁻¹
        (whitenedTransferA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s *ᵥ x)
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK_det, Matrix.one_mulVec] at h1
      exact h1
    set C : ℝ := ∑ i, ∑ j, Complex.normSq
      ((whitenedTransferA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s)⁻¹ i j)
    have hC_pos : 0 < C := by
      by_contra hC
      have hC0 : C = 0 := le_antisymm (not_lt.mp hC) (Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _)
      have h0 := h_frob ![1, 0]
      rw [hC0, zero_mul] at h0
      have hx_pos : 0 < normSqVec (![1, 0] : Fin 2 → ℂ) :=
        (normSqVec_pos_iff _).mpr hv1
      linarith
    have hinf_ge : (1 / C) ≤
        rayleighInf (whitenedTransferA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s) := by
      rw [rayleighInf_def]
      refine le_csInf (rayleigh_nonempty _) ?_
      rintro r ⟨x, hx, rfl⟩
      have hx_pos : 0 < normSqVec x := (normSqVec_pos_iff x).mpr hx
      have h1 := h_frob x
      rw [div_le_div_iff₀ hC_pos hx_pos]
      linarith
    exact mul_pos (by norm_num) (lt_of_lt_of_le (one_div_pos.mpr hC_pos) hinf_ge)
  have hmin_lt_max :
      unnamedPowerGainMinA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s <
        unnamedPowerGainMaxA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s := by
    have hle0 := (unnamedPowerGainMinA_le_unnamedPowerGainA_le_unnamedPowerGainMaxA
      hH1 hH2 hu_in1 hv1).2
    have hle1 := (unnamedPowerGainMinA_le_unnamedPowerGainA_le_unnamedPowerGainMaxA
      hH1 hH2 hu_in1 hv2).1
    have hstrict :
        unnamedPowerGainA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s ![0, 1] <
          unnamedPowerGainA Z₁₁ Z_s Z₁₂ Z₂₁ Z₁₁ Z_s ![1, 0] := by
      rw [hgain_e0, hgain_e1]
      norm_num
    exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hstrict hle0)
  refine ⟨hZ, hs, hu, hu_in1, hu_in2, hH1, hH2, ?_, ?_, ?_, ?_, hmin_pos, hmin_lt_max⟩
  · exact activeUnnamedPowerGain_reciprocity_sources
      hZ hs hs hu hu hu_in1 hu_in2 one_ne_zero one_ne_zero ![1, 0] ![0, 1] hQ1 hQ2
  · exact sSup_activeUnnamedPowerGainHermA_eq_unnamedPowerGainA hH2 hH1_pos
  · exact unnamedPowerGainMaxA_eq_unnamedPowerGainMaxB
      hZ hs hs hu hu hu_in1 hu_in2 hH1 hH2
  · exact unnamedPowerGainMinA_eq_unnamedPowerGainMinB_of_card_eq
      rfl hZ hs hs hu hu hu_in1 hu_in2 hH1 hH2

end TwoByTwoWitness

section UnequalPortCounterexamples

private lemma zin1_2x1_eq :
    inputImpedance₁ (Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ)))
        (Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then (4 : ℂ) else 0)
        (Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then (4 : ℂ) else 0)ᵀ
        (Matrix.diagonal (fun _ : Fin 1 ↦ (50 : ℂ)))
        (Matrix.diagonal (fun _ : Fin 1 ↦ (50 : ℂ))) =
      Matrix.diagonal ![(50 - 16 / 100 : ℂ), 50] := by
  ext i j
  rw [inputImpedance₁_def]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply];
    norm_num

private lemma zin2_2x1_eq :
    inputImpedance₂ (Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ)))
        (Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ)))
        (Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then (4 : ℂ) else 0)
        (Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then (4 : ℂ) else 0)ᵀ
        (Matrix.diagonal (fun _ : Fin 1 ↦ (50 : ℂ))) =
      Matrix.diagonal ![(50 - 16 / 100 : ℂ)] := by
  have hsum :
      Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ)) +
        Matrix.diagonal (fun _ : Fin 2 ↦ (50 : ℂ)) =
      Matrix.diagonal (fun _ : Fin 2 ↦ (100 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  ext i j
  rw [inputImpedance₂_def, hsum,
    inv_diagonal_complex (fun i ↦ by fin_cases i <;> norm_num)]
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]
  norm_num

/-- Counterexample on a concrete `2 × 1` reciprocal multiport network (`N₁ = 2`, `N₂ = 1`)
satisfying all standing reciprocity, invertibility, and passivity assumptions: `G_AU,MIN = 0`
while `G_BU,MIN > 0`, refuting the unconditional equality `G_AU,MIN = G_BU,MIN` when `N₁ ≠ N₂`. -/
theorem exists_twoByOne_reciprocal_unnamedPowerGainMin_ne :
    let Z₁₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
    let Z_s1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
    let Z₂₂ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
    let Z_s2 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
    let Z₁₂ : Matrix (Fin 2) (Fin 1) ℂ :=
      Matrix.of fun i _ ↦ if i = 0 then (4 : ℂ) else 0
    let Z₂₁ : Matrix (Fin 1) (Fin 2) ℂ := Z₁₂ᵀ
    (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm ∧
      Z_s1.IsSymm ∧
      Z_s2.IsSymm ∧
      IsUnit (Z_s1 + Z₁₁) ∧
      IsUnit (Z_s2 + Z₂₂) ∧
      IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2) ∧
      IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂) ∧
      (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef ∧
      (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef ∧
      unnamedPowerGainMinA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 = 0 ∧
      0 < unnamedPowerGainMinB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ∧
      unnamedPowerGainMinA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ≠
        unnamedPowerGainMinB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 := by
  dsimp only
  set Z₁₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
  set Z_s1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
  set Z₂₂ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
  set Z_s2 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
  set Z₁₂ : Matrix (Fin 2) (Fin 1) ℂ :=
    Matrix.of fun i _ ↦ if i = 0 then (4 : ℂ) else 0
  set Z₂₁ : Matrix (Fin 1) (Fin 2) ℂ := Z₁₂ᵀ
  have hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm :=
    (fromBlocks_isSymm_iff Z₁₁ Z₁₂ Z₂₁ Z₂₂).mpr
      ⟨isSymm_diagonal_complex _, isSymm_diagonal_complex _, rfl⟩
  have hs1 : Z_s1.IsSymm := isSymm_diagonal_complex _
  have hs2 : Z_s2.IsSymm := isSymm_diagonal_complex _
  have hsum1 : Z_s1 + Z₁₁ = Matrix.diagonal (fun _ ↦ (100 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z_s1, Z₁₁] <;> norm_num
  have hsum2 : Z_s2 + Z₂₂ = Matrix.diagonal (fun _ ↦ (100 : ℂ)) := by
    ext i j
    fin_cases i; fin_cases j; simp [Z_s2, Z₂₂]; norm_num
  have hu1 : IsUnit (Z_s1 + Z₁₁) := by
    rw [hsum1]
    exact isUnit_diagonal_complex fun i ↦ by fin_cases i <;> norm_num
  have hu2 : IsUnit (Z_s2 + Z₂₂) := by
    rw [hsum2]
    exact isUnit_diagonal_complex fun i ↦ by fin_cases i; norm_num
  have hzin1 : inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      Matrix.diagonal ![(50 - 16 / 100 : ℂ), 50] := zin1_2x1_eq
  have hzin2 : inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ =
      Matrix.diagonal ![(50 - 16 / 100 : ℂ)] := zin2_2x1_eq
  have hsum_in1 : Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      Matrix.diagonal ![(100 - 16 / 100 : ℂ), 100] := by
    rw [hzin1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z_s1] <;> norm_num
  have hsum_in2 : Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ =
      Matrix.diagonal ![(100 - 16 / 100 : ℂ)] := by
    rw [hzin2]
    ext i j
    fin_cases i; fin_cases j; simp [Z_s2]; norm_num
  have hu_in1 : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2) := by
    rw [hsum_in1]
    exact isUnit_diagonal_complex fun i ↦ by fin_cases i <;> norm_num
  have hu_in2 : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂) := by
    rw [hsum_in2]
    exact isUnit_diagonal_complex fun i ↦ by fin_cases i; norm_num
  have hH1 : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef := by
    rw [hzin1]
    exact posDef_hermitianPart_diagonal fun i ↦ by fin_cases i <;> norm_num
  have hH2 : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef := by
    rw [hzin2]
    exact posDef_hermitianPart_diagonal fun i ↦ by fin_cases i; norm_num
  have hminA : unnamedPowerGainMinA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 = 0 :=
    unnamedPowerGainMinA_eq_zero_of_card_lt (by decide) hH1 hH2 hu_in1
  have hgainB_unit :
      unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ![1] =
        (4 / 100 : ℝ) ^ 2 * (100 - 16 / 100) ^ 2 / (4 * (50 - 16 / 100) ^ 2) := by
    rw [unnamedPowerGainB_def, hzin1, hzin2,
      hermitianPart_eq_ofRealPart_of_isSymm (isSymm_diagonal_complex _),
      hermitianPart_eq_ofRealPart_of_isSymm (isSymm_diagonal_complex _)]
    have hinv_in2 : (Z_s2 + Matrix.diagonal ![(50 - 16 / 100 : ℂ)])⁻¹ =
        Matrix.diagonal ![(100 - 16 / 100 : ℂ)⁻¹] := by
      rw [← hzin2, hsum_in2,
        inv_diagonal_complex (fun i ↦ by fin_cases i; norm_num)]
      ext i j
      fin_cases i; fin_cases j; simp
    have hinv_s2 : (Z_s2 + Z₂₂)⁻¹ = Matrix.diagonal (fun _ ↦ (100 : ℂ)⁻¹) := by
      rw [hsum2, inv_diagonal_complex (fun i ↦ by fin_cases i; norm_num)]
    rw [hinv_in2, hinv_s2, weightedQuadForm_ofRealPart_diagonal,
      ofRealPart_diagonal,
      inv_diagonal_complex (fun i ↦ by fin_cases i <;> norm_num),
      weightedQuadForm_def]
    simp [Z₁₂, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Complex.normSq_apply]
    norm_num
  have hgainB_all : ∀ v_s2 : Fin 1 → ℂ, v_s2 ≠ 0 →
      unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 =
        unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ![1] := by
    intro v_s2 hv
    have hv0 : v_s2 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
    have hvec : v_s2 = (v_s2 0) • (![1] : Fin 1 → ℂ) :=
      funext fun i ↦ by fin_cases i; simp
    rw [hvec, unnamedPowerGainB_def, unnamedPowerGainB_def]
    simp only [Matrix.mulVec_smul, weightedQuadForm_smul]
    have hns : Complex.normSq (v_s2 0) ≠ 0 := (Complex.normSq_pos.mpr hv0).ne'
    have hden : weightedQuadForm
        (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
        ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ *ᵥ ![1]) ≠ 0 := by
      have h1 : (![1] : Fin 1 → ℂ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
      exact (pos_quadForm_inv_mulVec hH2 hu_in2 h1).ne'
    field_simp [hns, hden]
  have hminB_eq :
      unnamedPowerGainMinB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
        unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ![1] := by
    rw [unnamedPowerGainMinB_def]
    have hset :
        { r : ℝ | ∃ v_s2 : Fin 1 → ℂ, v_s2 ≠ 0 ∧
          r = unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 } =
        { unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ![1] } := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact hgainB_all v hv
      · rintro rfl
        exact ⟨![1], fun h0 ↦ by simpa using congrFun h0 0, rfl⟩
    rw [hset, csInf_singleton]
  have hminB_pos : 0 < unnamedPowerGainMinB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 := by
    rw [hminB_eq, hgainB_unit]
    norm_num
  refine ⟨hZ, hs1, hs2, hu1, hu2, hu_in1, hu_in2, hH1, hH2, hminA, hminB_pos, ?_⟩
  linarith

/-- Counterexample on the swapped `1 × 2` reciprocal multiport network (`N₁ = 1`, `N₂ = 2`):
`G_AU,MIN > 0`, whereas the nonzero reverse excitation `v_s2 = ![0, 1]` lies in the nullspace
of the forward transfer operator so `max_{w_1oc ≠ 0} G_BU^a(v_s2, w_1oc) = 0 < G_AU,MIN`,
disproving the unconditional inequality `G_AU,MIN ≤ max_{w₁} G_BU^a(i₂, w₁)` when `N₁ < N₂`. -/
theorem exists_oneByTwo_reciprocal_minA_gt_sSupB :
    let Z₁₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
    let Z_s1 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
    let Z₂₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
    let Z_s2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
    let Z₂₁ : Matrix (Fin 2) (Fin 1) ℂ :=
      Matrix.of fun i _ ↦ if i = 0 then (4 : ℂ) else 0
    let Z₁₂ : Matrix (Fin 1) (Fin 2) ℂ := Z₂₁ᵀ
    (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm ∧
      Z_s1.IsSymm ∧
      Z_s2.IsSymm ∧
      IsUnit (Z_s1 + Z₁₁) ∧
      IsUnit (Z_s2 + Z₂₂) ∧
      IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2) ∧
      IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂) ∧
      (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef ∧
      (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef ∧
      (![0, 1] : Fin 2 → ℂ) ≠ 0 ∧
      sSup { r : ℝ | ∃ w_1oc : Fin 1 → ℂ, w_1oc ≠ 0 ∧
        r = activeUnnamedPowerGainHermB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ![0, 1] w_1oc } = 0 ∧
      0 < unnamedPowerGainMinA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ∧
      sSup { r : ℝ | ∃ w_1oc : Fin 1 → ℂ, w_1oc ≠ 0 ∧
        r = activeUnnamedPowerGainHermB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ![0, 1] w_1oc } <
        unnamedPowerGainMinA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 := by
  dsimp only
  set Z₁₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
  set Z_s1 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
  set Z₂₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
  set Z_s2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ ↦ (50 : ℂ))
  set Z₂₁ : Matrix (Fin 2) (Fin 1) ℂ :=
    Matrix.of fun i _ ↦ if i = 0 then (4 : ℂ) else 0
  set Z₁₂ : Matrix (Fin 1) (Fin 2) ℂ := Z₂₁ᵀ
  have hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm :=
    (fromBlocks_isSymm_iff Z₁₁ Z₁₂ Z₂₁ Z₂₂).mpr
      ⟨isSymm_diagonal_complex _, isSymm_diagonal_complex _, rfl⟩
  have hs1 : Z_s1.IsSymm := isSymm_diagonal_complex _
  have hs2 : Z_s2.IsSymm := isSymm_diagonal_complex _
  have hsum1 : Z_s1 + Z₁₁ = Matrix.diagonal (fun _ ↦ (100 : ℂ)) := by
    ext i j
    fin_cases i; fin_cases j; simp [Z_s1, Z₁₁]; norm_num
  have hsum2 : Z_s2 + Z₂₂ = Matrix.diagonal (fun _ ↦ (100 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z_s2, Z₂₂] <;> norm_num
  have hu1 : IsUnit (Z_s1 + Z₁₁) := by
    rw [hsum1]
    exact isUnit_diagonal_complex fun i ↦ by fin_cases i; norm_num
  have hu2 : IsUnit (Z_s2 + Z₂₂) := by
    rw [hsum2]
    exact isUnit_diagonal_complex fun i ↦ by fin_cases i <;> norm_num
  have hzin1_swap : inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      inputImpedance₂ Z₂₂ Z_s2 Z₂₁ Z₁₂ Z₁₁ := by
    rw [inputImpedance₁_def, inputImpedance₂_def]
  have hzin2_swap : inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ =
      inputImpedance₁ Z₂₂ Z₂₁ Z₁₂ Z₁₁ Z_s1 := by
    rw [inputImpedance₂_def, inputImpedance₁_def]
  have hsum_in1 : Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      Matrix.diagonal ![(100 - 16 / 100 : ℂ)] := by
    rw [hzin1_swap, zin2_2x1_eq]
    ext i j
    fin_cases i; fin_cases j; simp [Z_s1]; norm_num
  have hsum_in2 : Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ =
      Matrix.diagonal ![(100 - 16 / 100 : ℂ), 100] := by
    rw [hzin2_swap, zin1_2x1_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z_s2] <;> norm_num
  have hu_in1 : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2) := by
    rw [hsum_in1]
    exact isUnit_diagonal_complex fun i ↦ by fin_cases i; norm_num
  have hu_in2 : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂) := by
    rw [hsum_in2]
    exact isUnit_diagonal_complex fun i ↦ by fin_cases i <;> norm_num
  have hH1 : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef := by
    rw [hzin1_swap, zin2_2x1_eq]
    exact posDef_hermitianPart_diagonal fun i ↦ by fin_cases i; norm_num
  have hH2 : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef := by
    rw [hzin2_swap, zin1_2x1_eq]
    exact posDef_hermitianPart_diagonal fun i ↦ by fin_cases i <;> norm_num
  have hv2 : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 1
  have hH2_pos : 0 < weightedQuadForm
      (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
      ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ *ᵥ ![0, 1]) :=
    pos_quadForm_inv_mulVec hH2 hu_in2 hv2
  have hsSupB :
      sSup { r : ℝ | ∃ w_1oc : Fin 1 → ℂ, w_1oc ≠ 0 ∧
        r = activeUnnamedPowerGainHermB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ![0, 1] w_1oc } = 0 := by
    rw [sSup_activeUnnamedPowerGainHermB_eq_unnamedPowerGainB hH1 hH2_pos,
      unnamedPowerGainB_def]
    have hnull : (Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ (![0, 1] : Fin 2 → ℂ) = 0 := by
      have hinv_s2 : (Z_s2 + Z₂₂)⁻¹ = Matrix.diagonal (fun _ ↦ (100 : ℂ)⁻¹) := by
        rw [hsum2, inv_diagonal_complex (fun i ↦ by fin_cases i <;> norm_num)]
      rw [hinv_s2]
      ext i
      fin_cases i
      simp [Z₁₂, Z₂₁, Matrix.mulVec, dotProduct]
    simp [hnull]
  have hminA_pos : 0 < unnamedPowerGainMinA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 := by
    have hswap_min : unnamedPowerGainMinA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
        unnamedPowerGainMinB Z₂₂ Z_s2 Z₂₁ Z₁₂ Z₁₁ Z_s1 := by
      simp only [unnamedPowerGainMinA_def, unnamedPowerGainMinB_def,
        unnamedPowerGainA_def, unnamedPowerGainB_def, hzin1_swap, hzin2_swap]
    rw [hswap_min]
    exact exists_twoByOne_reciprocal_unnamedPowerGainMin_ne.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hZ, hs1, hs2, hu1, hu2, hu_in1, hu_in2, hH1, hH2, hv2, hsSupB, hminA_pos, ?_⟩
  linarith

end UnequalPortCounterexamples

end Papers.arxiv_2401_13775
