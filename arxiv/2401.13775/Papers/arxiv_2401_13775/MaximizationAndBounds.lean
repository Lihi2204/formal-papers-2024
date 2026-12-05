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
public import Papers.arxiv_2401_13775.MultiportFriis

/-!
# Maximization, Bounds, and Reciprocity for Multiport Unnamed Power Gain

Formalization of the non-reciprocal network unnamed power gain, maximization of the active
antenna unnamed power gain over receiving beamformer weights, upper and lower bounds in terms
of extremal generalized eigenvalues, and link-direction reciprocity relations:

1. **Non-reciprocal network unnamed power gain (`unnamedPowerGainA`, `unnamedPowerGainB`,
   `activeUnnamedPowerGainHermA`, `activeUnnamedPowerGainHermB`)**: Hermitian-part formulations
   valid without reciprocity, rank-1 numerator kernel identity, eigenvalue/trace formulas for
   `R = u (H(Z_in,2)⁻¹ u)ᴴ`, and exact maximization `max_{w_2oc ≠ 0} G_AU^a = G_AU` and
   `max_{w_1oc ≠ 0} G_BU^a = G_BU`, plus optimal active antenna available power
   `P_a,2 = (1 / 8) v_2,ocᴴ H(Z_in,2)⁻¹ v_2,oc` at `w_2oc = H(Z_in,2)⁻¹ v_2,oc`.
2. **Whitened transfer matrices and Rayleigh extrema (`whitenedTransferA`, `whitenedTransferB`,
   `unnamedPowerGainMaxA`, `unnamedPowerGainMinA`, `unnamedPowerGainMaxB`,
   `unnamedPowerGainMinB`)**: equivalence of extremal unnamed power gains with one-quarter of
   the Euclidean Rayleigh supremum and infimum of `K_A = H(Z_in,2)^{-1/2} M_A H(Z_in,1)^{-1/2}`
   and `K_B = H(Z_in,1)^{-1/2} M_B H(Z_in,2)^{-1/2}`.
3. **Bounds and reciprocity (`unnamedPowerGainMaxA_eq_unnamedPowerGainMaxB`,
   `unnamedPowerGainMinA_eq_unnamedPowerGainMinB_of_card_eq`,
   `unnamedPowerGainMinA_eq_zero_of_card_lt`)**: upper bounds `G_AU^a ≤ G_AU,MAX` and
   `G_BU^a ≤ G_BU,MAX`, two-sided sandwich bounds on `max_{w_2} G_AU^a` and `max_{w_1} G_BU^a`,
   reciprocity `K_Aᵀ = K_B`, `G_AU,MAX = G_BU,MAX` for arbitrary port counts,
   `G_AU,MIN = G_BU,MIN` for equal port counts, and vanishing `G_AU,MIN = 0` when array 1 has
   strictly more ports than array 2, illustrated on concrete `2 × 2` and `2 × 1` reciprocal
   networks.
-/

public section

namespace Papers.arxiv_2401_13775

open scoped Matrix MatrixOrder ComplexOrder Pointwise

section QuadFormHelpers

private lemma star_mulVec_dotProduct_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix m m ℂ) (v : n → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (B *ᵥ (A *ᵥ v)) = star v ⬝ᵥ ((Aᴴ * B * A) *ᵥ v) := by
  calc star (A *ᵥ v) ⬝ᵥ (B *ᵥ (A *ᵥ v))
      = star ((Aᴴ)ᴴ *ᵥ v) ⬝ᵥ (B *ᵥ (A *ᵥ v)) := by rw [Matrix.conjTranspose_conjTranspose]
    _ = star v ⬝ᵥ (Aᴴ *ᵥ (B *ᵥ (A *ᵥ v))) := star_conjTranspose_mulVec_dotProduct Aᴴ v _
    _ = star v ⬝ᵥ ((Aᴴ * B * A) *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private lemma weightedQuadForm_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix m m ℂ) (v : n → ℂ) :
    weightedQuadForm B (A *ᵥ v) = weightedQuadForm (Aᴴ * B * A) v := by
  rw [weightedQuadForm_def, weightedQuadForm_def, star_mulVec_dotProduct_mulVec]

private lemma weightedQuadForm_vecMulVec_star {n : Type*} [Fintype n] (u w : n → ℂ) :
    weightedQuadForm (Matrix.vecMulVec u (star u)) w = Complex.normSq (star w ⬝ᵥ u) := by
  have h1 : star w ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ w) =
      (star w ⬝ᵥ u) * star (star w ⬝ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
      star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [weightedQuadForm_def, h1, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma isGreatest_div_const_pos {S : Set ℝ} {m c : ℝ} (hc : 0 < c)
    (h : IsGreatest S m) :
    IsGreatest { r : ℝ | ∃ q ∈ S, r = q / c } (m / c) := by
  refine ⟨⟨m, h.1, rfl⟩, ?_⟩
  rintro r ⟨q, hq, rfl⟩
  exact div_le_div_of_nonneg_right (h.2 hq) hc.le

end QuadFormHelpers

section NonReciprocalMaximization

/-- Forward (case A) network unnamed power gain `G_AU` for a general (not necessarily reciprocal)
multiport system excited by source open-circuit voltages `v_s1`, defined via the Hermitian parts
`H(Z_in,1)` and `H(Z_in,2)`:
`(uᴴ H(Z_in,2)⁻¹ u) / (4 * (i_1Aᴴ H(Z_in,1) i_1A))` where `u = Z₂₁ (Z_s1 + Z₁₁)⁻¹ v_s1` and
`i_1A = (Z_s1 + Z_in,1)⁻¹ v_s1`. -/
noncomputable def unnamedPowerGainA {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) (v_s1 : n₁ → ℂ) : ℝ :=
  let Z_in1 := inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2
  let Z_in2 := inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂
  let u := (Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1
  let i₁ := (Z_s1 + Z_in1)⁻¹ *ᵥ v_s1
  weightedQuadForm (hermitianPart Z_in2)⁻¹ u /
    (4 * weightedQuadForm (hermitianPart Z_in1) i₁)

/-- Unfolding lemma for `unnamedPowerGainA`. -/
theorem unnamedPowerGainA_def {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) (v_s1 : n₁ → ℂ) :
    unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 =
      weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹
          ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1) /
        (4 * weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
          ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹ *ᵥ v_s1)) := by rfl

/-- Reverse (case B) network unnamed power gain `G_BU` for a general (not necessarily reciprocal)
multiport system excited by source open-circuit voltages `v_s2`:
`(uᴴ H(Z_in,1)⁻¹ u) / (4 * (i_2Bᴴ H(Z_in,2) i_2B))` where `u = Z₁₂ (Z_s2 + Z₂₂)⁻¹ v_s2` and
`i_2B = (Z_s2 + Z_in,2)⁻¹ v_s2`. -/
noncomputable def unnamedPowerGainB {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) (v_s2 : n₂ → ℂ) : ℝ :=
  let Z_in1 := inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2
  let Z_in2 := inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂
  let u := (Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2
  let i₂ := (Z_s2 + Z_in2)⁻¹ *ᵥ v_s2
  weightedQuadForm (hermitianPart Z_in1)⁻¹ u /
    (4 * weightedQuadForm (hermitianPart Z_in2) i₂)

/-- Unfolding lemma for `unnamedPowerGainB`. -/
theorem unnamedPowerGainB_def {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) (v_s2 : n₂ → ℂ) :
    unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 =
      weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹
          ((Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2) /
        (4 * weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
          ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ *ᵥ v_s2)) := by rfl

/-- Explicit matrix-kernel expansion of `unnamedPowerGainA` in terms of `v_s1`:
`(v_s1ᴴ (Z_s1 + Z₁₁)⁻¹ᴴ Z₂₁ᴴ H(Z_in,2)⁻¹ Z₂₁ (Z_s1 + Z₁₁)⁻¹ v_s1) /
  (4 * v_s1ᴴ (Z_s1 + Z_in,1)⁻¹ᴴ H(Z_in,1) (Z_s1 + Z_in,1)⁻¹ v_s1)`. -/
theorem unnamedPowerGainA_eq_matrixForm {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) (v_s1 : n₁ → ℂ) :
    unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 =
      weightedQuadForm
          ((Z_s1 + Z₁₁)⁻¹ᴴ * Z₂₁ᴴ *
            (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹ *
            Z₂₁ * (Z_s1 + Z₁₁)⁻¹) v_s1 /
        (4 * weightedQuadForm
          ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹ᴴ *
            hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2) *
            (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹) v_s1) := by
  rw [unnamedPowerGainA_def, weightedQuadForm_mulVec, weightedQuadForm_mulVec]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Explicit matrix-kernel expansion of `unnamedPowerGainB` in terms of `v_s2`. -/
theorem unnamedPowerGainB_eq_matrixForm {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) (v_s2 : n₂ → ℂ) :
    unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 =
      weightedQuadForm
          ((Z_s2 + Z₂₂)⁻¹ᴴ * Z₁₂ᴴ *
            (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹ *
            Z₁₂ * (Z_s2 + Z₂₂)⁻¹) v_s2 /
        (4 * weightedQuadForm
          ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ᴴ *
            hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂) *
            (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹) v_s2) := by
  rw [unnamedPowerGainB_def, weightedQuadForm_mulVec, weightedQuadForm_mulVec]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Forward (case A) active antenna unnamed power gain `G_AU^a` using the Hermitian parts
`H(Z_in,1)` and `H(Z_in,2)`, valid without assuming network reciprocity. -/
noncomputable def activeUnnamedPowerGainHermA {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ)
    (v_s1 : n₁ → ℂ) (w_2oc : n₂ → ℂ) : ℝ :=
  let Z_in1 := inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2
  let Z_in2 := inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂
  Complex.normSq (star w_2oc ⬝ᵥ ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1)) /
    (4 * weightedQuadForm (hermitianPart Z_in2) w_2oc *
      weightedQuadForm (hermitianPart Z_in1) ((Z_s1 + Z_in1)⁻¹ *ᵥ v_s1))

/-- Unfolding lemma for `activeUnnamedPowerGainHermA`. -/
theorem activeUnnamedPowerGainHermA_def {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ)
    (v_s1 : n₁ → ℂ) (w_2oc : n₂ → ℂ) :
    activeUnnamedPowerGainHermA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 w_2oc =
      Complex.normSq (star w_2oc ⬝ᵥ ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1)) /
        (4 * weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) w_2oc *
          weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
            ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹ *ᵥ v_s1)) := by rfl

/-- Reverse (case B) active antenna unnamed power gain `G_BU^a` using the Hermitian parts
`H(Z_in,1)` and `H(Z_in,2)`, valid without assuming network reciprocity. -/
noncomputable def activeUnnamedPowerGainHermB {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ)
    (v_s2 : n₂ → ℂ) (w_1oc : n₁ → ℂ) : ℝ :=
  let Z_in1 := inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2
  let Z_in2 := inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂
  Complex.normSq (star w_1oc ⬝ᵥ ((Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2)) /
    (4 * weightedQuadForm (hermitianPart Z_in1) w_1oc *
      weightedQuadForm (hermitianPart Z_in2) ((Z_s2 + Z_in2)⁻¹ *ᵥ v_s2))

/-- Unfolding lemma for `activeUnnamedPowerGainHermB`. -/
theorem activeUnnamedPowerGainHermB_def {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ)
    (v_s2 : n₂ → ℂ) (w_1oc : n₁ → ℂ) :
    activeUnnamedPowerGainHermB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 w_1oc =
      Complex.normSq (star w_1oc ⬝ᵥ ((Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2)) /
        (4 * weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) w_1oc *
          weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
            ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ *ᵥ v_s2)) := by rfl

/-- When `Z_in,1` and `Z_in,2` are complex symmetric (e.g. under reciprocity),
`activeUnnamedPowerGainHermA` agrees with `activeUnnamedPowerGainFromVoltagesA`. -/
theorem activeUnnamedPowerGainHermA_eq_fromVoltagesA_of_isSymm {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hZin1 : (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2).IsSymm)
    (hZin2 : (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂).IsSymm)
    (v_s1 : n₁ → ℂ) (w_2oc : n₂ → ℂ) :
    activeUnnamedPowerGainHermA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 w_2oc =
      activeUnnamedPowerGainFromVoltagesA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 w_2oc := by
  rw [activeUnnamedPowerGainHermA_def, activeUnnamedPowerGainFromVoltagesA_def,
    openCircuitVoltageA_def, sourceCurrentA_def,
    hermitianPart_eq_ofRealPart_of_isSymm hZin1,
    hermitianPart_eq_ofRealPart_of_isSymm hZin2,
    add_comm Z_s1 (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)]

/-- When `Z_in,1` and `Z_in,2` are complex symmetric, `activeUnnamedPowerGainHermB` agrees with
`activeUnnamedPowerGainFromVoltagesB`. -/
theorem activeUnnamedPowerGainHermB_eq_fromVoltagesB_of_isSymm {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hZin1 : (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2).IsSymm)
    (hZin2 : (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂).IsSymm)
    (v_s2 : n₂ → ℂ) (w_1oc : n₁ → ℂ) :
    activeUnnamedPowerGainHermB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 w_1oc =
      activeUnnamedPowerGainFromVoltagesB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 w_1oc := by
  rw [activeUnnamedPowerGainHermB_def, activeUnnamedPowerGainFromVoltagesB_def,
    openCircuitVoltageB_def, sourceCurrentB_def,
    hermitianPart_eq_ofRealPart_of_isSymm hZin1,
    hermitianPart_eq_ofRealPart_of_isSymm hZin2,
    add_comm Z_s2 (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)]

/-- Rank-1 matrix-kernel form of `activeUnnamedPowerGainHermA`, rewriting the squared inner
product `|w_2ocᴴ u|²` as the quadratic form `w_2ocᴴ (u uᴴ) w_2oc`. -/
theorem activeUnnamedPowerGainHermA_eq_rankOneKernel {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ)
    (v_s1 : n₁ → ℂ) (w_2oc : n₂ → ℂ) :
    activeUnnamedPowerGainHermA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 w_2oc =
      weightedQuadForm
          (Matrix.vecMulVec ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1)
            (star ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1))) w_2oc /
        (4 * weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) w_2oc *
          weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
            ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹ *ᵥ v_s1)) := by
  rw [activeUnnamedPowerGainHermA_def, weightedQuadForm_vecMulVec_star]

/-- The rank-1 matrix `R = u uᴴ H(Z_in,2)⁻¹` with `u = Z₂₁ (Z_s1 + Z₁₁)⁻¹ v_s1` governing
receive-beamformer maximization in case A. -/
noncomputable def rankOneGainMatrixA {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ : Matrix n₂ n₂ ℂ) (v_s1 : n₁ → ℂ) : Matrix n₂ n₂ ℂ :=
  rankOneWeightedMatrix (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
    ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1)

/-- Unfolding lemma for `rankOneGainMatrixA`. -/
theorem rankOneGainMatrixA_def {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ : Matrix n₂ n₂ ℂ) (v_s1 : n₁ → ℂ) :
    rankOneGainMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ v_s1 =
      rankOneWeightedMatrix (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
        ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1) := by rfl

/-- The trace of `rankOneGainMatrixA` equals `uᴴ H(Z_in,2)⁻¹ u`. -/
theorem trace_rankOneGainMatrixA {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ : Matrix n₂ n₂ ℂ}
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (v_s1 : n₁ → ℂ) :
    Matrix.trace (rankOneGainMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ v_s1) =
      (weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹
        ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1) : ℂ) :=
  trace_rankOneWeightedMatrix hH₂ _

/-- Every eigenvalue of `rankOneGainMatrixA` is either `0` or `uᴴ H(Z_in,2)⁻¹ u`. -/
theorem eigenvalue_eq_zero_or_numerator_of_rankOneGainMatrixA {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ : Matrix n₂ n₂ ℂ}
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (v_s1 : n₁ → ℂ) {v : n₂ → ℂ} (hv : v ≠ 0) {μ : ℂ}
    (heig : rankOneGainMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ v_s1 *ᵥ v = μ • v) :
    μ = 0 ∨ μ = (weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹
      ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1) : ℂ) :=
  eigenvalue_eq_zero_or_weightedQuadForm_of_rankOneWeightedMatrix hH₂ _ hv heig

/-- Main maximization theorem in forward direction (case A): when `H(Z_in,2)` is positive
definite and `i_1Aᴴ H(Z_in,1) i_1A > 0`, the maximum of `activeUnnamedPowerGainHermA` over all
nonzero open-circuit receive beamformer weights `w_2oc` equals `unnamedPowerGainA`. -/
theorem isGreatest_activeUnnamedPowerGainHermA {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    {v_s1 : n₁ → ℂ}
    (hH₁_pos : 0 < weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
      ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹ *ᵥ v_s1)) :
    IsGreatest
      { r : ℝ | ∃ w_2oc : n₂ → ℂ, w_2oc ≠ 0 ∧
        r = activeUnnamedPowerGainHermA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 w_2oc }
      (unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1) := by
  let Z_in1 := inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2
  let Z_in2 := inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂
  let u := (Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1
  let c := 4 * weightedQuadForm (hermitianPart Z_in1) ((Z_s1 + Z_in1)⁻¹ *ᵥ v_s1)
  have hc : 0 < c := mul_pos (by norm_num) hH₁_pos
  have hbase := isGreatest_div_const_pos hc (isGreatest_weightedQuadForm_rankOne hH₂ u)
  convert hbase using 1
  · ext r
    simp only [Set.mem_ofPred_eq, activeUnnamedPowerGainHermA_def]
    dsimp only [Z_in1, Z_in2, u, c]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨Complex.normSq (star w ⬝ᵥ ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1)) /
        weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) w,
        ⟨w, hw, rfl⟩, ?_⟩
      ring
    · rintro ⟨q, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      ring
  · rfl

/-- Attainment of the maximum forward active antenna unnamed power gain at the matched
beamformer weight vector `w_2oc = H(Z_in,2)⁻¹ Z₂₁ (Z_s1 + Z₁₁)⁻¹ v_s1`. -/
theorem activeUnnamedPowerGainHermA_eq_unnamedPowerGainA_at_opt {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (v_s1 : n₁ → ℂ) :
    activeUnnamedPowerGainHermA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1
        ((hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹ *ᵥ
          ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1)) =
      unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 := by
  let Z_in1 := inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2
  let Z_in2 := inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂
  let u := (Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1
  by_cases hu : u = 0
  · simp [activeUnnamedPowerGainHermA_def, unnamedPowerGainA_def, u, hu]
  · have hH₂_det : IsUnit (hermitianPart Z_in2).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hH₂.isUnit
    have hw : (hermitianPart Z_in2)⁻¹ *ᵥ u ≠ 0 := fun h0 ↦ hu <| by
      calc u = (hermitianPart Z_in2 * (hermitianPart Z_in2)⁻¹) *ᵥ u := by
            rw [Matrix.mul_nonsing_inv _ hH₂_det, Matrix.one_mulVec]
        _ = hermitianPart Z_in2 *ᵥ ((hermitianPart Z_in2)⁻¹ *ᵥ u) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hpos : 0 < weightedQuadForm (hermitianPart Z_in2) ((hermitianPart Z_in2)⁻¹ *ᵥ u) :=
      weightedQuadForm_pos hH₂ hw
    rw [activeUnnamedPowerGainHermA_def, unnamedPowerGainA_def]
    change Complex.normSq (star ((hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹ *ᵥ u) ⬝ᵥ
        u) /
        (4 * weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
          ((hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹ *ᵥ u) *
          weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
            ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹ *ᵥ v_s1)) =
      weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹ u /
        (4 * weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
          ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹ *ᵥ v_s1))
    rw [weighted_cauchy_schwarz_eq_at_inv hH₂ u]
    have hpos_ne :
        weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
          ((hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹ *ᵥ u) ≠ 0 := hpos.ne'
    by_cases hQ₁ :
        weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
          ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹ *ᵥ v_s1) = 0
    · simp [hQ₁]
    · field_simp [hpos_ne, hQ₁]

/-- Supremum corollary of `isGreatest_activeUnnamedPowerGainHermA`:
`sSup { r | ∃ w_2oc ≠ 0, r = G_AU^a(v_s1, w_2oc) } = G_AU(v_s1)`. -/
theorem sSup_activeUnnamedPowerGainHermA_eq_unnamedPowerGainA {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    {v_s1 : n₁ → ℂ}
    (hH₁_pos : 0 < weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
      ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹ *ᵥ v_s1)) :
    sSup
        { r : ℝ | ∃ w_2oc : n₂ → ℂ, w_2oc ≠ 0 ∧
          r = activeUnnamedPowerGainHermA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 w_2oc } =
      unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 :=
  (isGreatest_activeUnnamedPowerGainHermA hH₂ hH₁_pos).csSup_eq

/-- Main maximization theorem in reverse direction (case B): when `H(Z_in,1)` is positive
definite and `i_2Bᴴ H(Z_in,2) i_2B > 0`, the maximum of `activeUnnamedPowerGainHermB` over all
nonzero open-circuit receive beamformer weights `w_1oc` equals `unnamedPowerGainB`. -/
theorem isGreatest_activeUnnamedPowerGainHermB {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₁]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    {v_s2 : n₂ → ℂ}
    (hH₂_pos : 0 < weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
      ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ *ᵥ v_s2)) :
    IsGreatest
      { r : ℝ | ∃ w_1oc : n₁ → ℂ, w_1oc ≠ 0 ∧
        r = activeUnnamedPowerGainHermB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 w_1oc }
      (unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2) := by
  let Z_in1 := inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2
  let Z_in2 := inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂
  let u := (Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2
  let c := 4 * weightedQuadForm (hermitianPart Z_in2) ((Z_s2 + Z_in2)⁻¹ *ᵥ v_s2)
  have hc : 0 < c := mul_pos (by norm_num) hH₂_pos
  have hbase := isGreatest_div_const_pos hc (isGreatest_weightedQuadForm_rankOne hH₁ u)
  convert hbase using 1
  · ext r
    simp only [Set.mem_ofPred_eq, activeUnnamedPowerGainHermB_def]
    dsimp only [Z_in1, Z_in2, u, c]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨Complex.normSq (star w ⬝ᵥ ((Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2)) /
        weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) w,
        ⟨w, hw, rfl⟩, ?_⟩
      ring
    · rintro ⟨q, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      ring
  · rfl

/-- Attainment of the maximum reverse active antenna unnamed power gain at the matched
beamformer weight vector `w_1oc = H(Z_in,1)⁻¹ Z₁₂ (Z_s2 + Z₂₂)⁻¹ v_s2`. -/
theorem activeUnnamedPowerGainHermB_eq_unnamedPowerGainB_at_opt {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (v_s2 : n₂ → ℂ) :
    activeUnnamedPowerGainHermB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2
        ((hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹ *ᵥ
          ((Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2)) =
      unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 := by
  let Z_in1 := inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2
  let Z_in2 := inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂
  let u := (Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2
  by_cases hu : u = 0
  · simp [activeUnnamedPowerGainHermB_def, unnamedPowerGainB_def, u, hu]
  · have hH₁_det : IsUnit (hermitianPart Z_in1).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hH₁.isUnit
    have hw : (hermitianPart Z_in1)⁻¹ *ᵥ u ≠ 0 := fun h0 ↦ hu <| by
      calc u = (hermitianPart Z_in1 * (hermitianPart Z_in1)⁻¹) *ᵥ u := by
            rw [Matrix.mul_nonsing_inv _ hH₁_det, Matrix.one_mulVec]
        _ = hermitianPart Z_in1 *ᵥ ((hermitianPart Z_in1)⁻¹ *ᵥ u) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hpos : 0 < weightedQuadForm (hermitianPart Z_in1) ((hermitianPart Z_in1)⁻¹ *ᵥ u) :=
      weightedQuadForm_pos hH₁ hw
    rw [activeUnnamedPowerGainHermB_def, unnamedPowerGainB_def]
    change Complex.normSq (star ((hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹ *ᵥ u) ⬝ᵥ
        u) /
        (4 * weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
          ((hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹ *ᵥ u) *
          weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
            ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ *ᵥ v_s2)) =
      weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹ u /
        (4 * weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
          ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ *ᵥ v_s2))
    rw [weighted_cauchy_schwarz_eq_at_inv hH₁ u]
    have hpos_ne :
        weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
          ((hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹ *ᵥ u) ≠ 0 := hpos.ne'
    by_cases hQ₂ :
        weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
          ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ *ᵥ v_s2) = 0
    · simp [hQ₂]
    · field_simp [hpos_ne, hQ₂]

/-- Supremum corollary of `isGreatest_activeUnnamedPowerGainHermB`:
`sSup { r | ∃ w_1oc ≠ 0, r = G_BU^a(v_s2, w_1oc) } = G_BU(v_s2)`. -/
theorem sSup_activeUnnamedPowerGainHermB_eq_unnamedPowerGainB {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₁]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    {v_s2 : n₂ → ℂ}
    (hH₂_pos : 0 < weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
      ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ *ᵥ v_s2)) :
    sSup
        { r : ℝ | ∃ w_1oc : n₁ → ℂ, w_1oc ≠ 0 ∧
          r = activeUnnamedPowerGainHermB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 w_1oc } =
      unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 :=
  (isGreatest_activeUnnamedPowerGainHermB hH₁ hH₂_pos).csSup_eq

/-- Active antenna available power at array 2 written with the Hermitian part `H(Z_in,2)`:
`P_A,2 = |w_2,ocᴴ v_2,oc|² / (8 * w_2,ocᴴ H(Z_in,2) w_2,oc)`. -/
noncomputable def activeAvailablePowerHerm {n₂ : Type*} [Fintype n₂]
    (Z_in2 : Matrix n₂ n₂ ℂ) (w_2oc v_2oc : n₂ → ℂ) : ℝ :=
  Complex.normSq (star w_2oc ⬝ᵥ v_2oc) / (8 * weightedQuadForm (hermitianPart Z_in2) w_2oc)

/-- Unfolding lemma for `activeAvailablePowerHerm`. -/
theorem activeAvailablePowerHerm_def {n₂ : Type*} [Fintype n₂]
    (Z_in2 : Matrix n₂ n₂ ℂ) (w_2oc v_2oc : n₂ → ℂ) :
    activeAvailablePowerHerm Z_in2 w_2oc v_2oc =
      Complex.normSq (star w_2oc ⬝ᵥ v_2oc) /
        (8 * weightedQuadForm (hermitianPart Z_in2) w_2oc) := by
  rfl

/-- For a reciprocal (complex symmetric) input impedance matrix `Z_in,2`,
`activeAvailablePowerHerm` reduces to `activeAvailablePowerMultiport`. -/
theorem activeAvailablePowerHerm_eq_multiport_of_isSymm {n₂ : Type*} [Fintype n₂]
    {Z_in2 : Matrix n₂ n₂ ℂ} (hZ : Z_in2.IsSymm) (w_2oc v_2oc : n₂ → ℂ) :
    activeAvailablePowerHerm Z_in2 w_2oc v_2oc =
      activeAvailablePowerMultiport Z_in2 w_2oc v_2oc := by
  rw [activeAvailablePowerHerm_def, activeAvailablePowerMultiport_def,
    hermitianPart_eq_ofRealPart_of_isSymm hZ]

/-- Maximum active antenna available power at array 2 over all nonzero beamformer weights
`w_2oc` equals `(1 / 8) * v_2,ocᴴ H(Z_in,2)⁻¹ v_2,oc`, the available power from the array
network ports. -/
theorem isGreatest_activeAvailablePowerHerm {n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    [Nonempty n₂] {Z_in2 : Matrix n₂ n₂ ℂ} (hH₂ : (hermitianPart Z_in2).PosDef)
    (v_2oc : n₂ → ℂ) :
    IsGreatest
      { r : ℝ | ∃ w_2oc : n₂ → ℂ, w_2oc ≠ 0 ∧ r = activeAvailablePowerHerm Z_in2 w_2oc v_2oc }
      ((1 / 8 : ℝ) * weightedQuadForm (hermitianPart Z_in2)⁻¹ v_2oc) := by
  have hbase := isGreatest_div_const_pos (by norm_num : (0 : ℝ) < 8)
    (isGreatest_weightedQuadForm_rankOne hH₂ v_2oc)
  convert hbase using 1
  · ext r
    simp only [Set.mem_ofPred_eq, activeAvailablePowerHerm_def]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨Complex.normSq (star w ⬝ᵥ v_2oc) / weightedQuadForm (hermitianPart Z_in2) w,
        ⟨w, hw, rfl⟩, ?_⟩
      ring
    · rintro ⟨q, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      ring
  · ring

/-- Attainment of the maximum active antenna available power at the conjugate-matched
beamformer weight vector `w_2,oc = H(Z_in,2)⁻¹ v_2,oc`. -/
theorem activeAvailablePowerHerm_eq_at_opt {n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    {Z_in2 : Matrix n₂ n₂ ℂ} (hH₂ : (hermitianPart Z_in2).PosDef) (v_2oc : n₂ → ℂ) :
    activeAvailablePowerHerm Z_in2 ((hermitianPart Z_in2)⁻¹ *ᵥ v_2oc) v_2oc =
      (1 / 8 : ℝ) * weightedQuadForm (hermitianPart Z_in2)⁻¹ v_2oc := by
  by_cases hv : v_2oc = 0
  · simp [activeAvailablePowerHerm_def, hv]
  · have hH₂_det : IsUnit (hermitianPart Z_in2).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hH₂.isUnit
    have hw : (hermitianPart Z_in2)⁻¹ *ᵥ v_2oc ≠ 0 := fun h0 ↦ hv <| by
      calc v_2oc = (hermitianPart Z_in2 * (hermitianPart Z_in2)⁻¹) *ᵥ v_2oc := by
            rw [Matrix.mul_nonsing_inv _ hH₂_det, Matrix.one_mulVec]
        _ = hermitianPart Z_in2 *ᵥ ((hermitianPart Z_in2)⁻¹ *ᵥ v_2oc) := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hpos : 0 < weightedQuadForm (hermitianPart Z_in2) ((hermitianPart Z_in2)⁻¹ *ᵥ v_2oc) :=
      weightedQuadForm_pos hH₂ hw
    rw [activeAvailablePowerHerm_def, weighted_cauchy_schwarz_eq_at_inv hH₂ v_2oc]
    field_simp [hpos.ne']

/-- Reciprocal specialization: at `w_2,oc = Re{Z_in,2}⁻¹ v_2,oc`, `activeAvailablePowerMultiport`
equals `(1 / 8) * v_2,ocᴴ Re{Z_in,2}⁻¹ v_2,oc`. -/
theorem activeAvailablePowerMultiport_eq_at_opt {n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    {Z_in2 : Matrix n₂ n₂ ℂ} (hZ : Z_in2.IsSymm) (hR₂ : (ofRealPart Z_in2).PosDef)
    (v_2oc : n₂ → ℂ) :
    activeAvailablePowerMultiport Z_in2 ((ofRealPart Z_in2)⁻¹ *ᵥ v_2oc) v_2oc =
      (1 / 8 : ℝ) * weightedQuadForm (ofRealPart Z_in2)⁻¹ v_2oc := by
  have hH₂ : (hermitianPart Z_in2).PosDef := by
    rwa [hermitianPart_eq_ofRealPart_of_isSymm hZ]
  have h1 := activeAvailablePowerHerm_eq_at_opt hH₂ v_2oc
  rwa [activeAvailablePowerHerm_eq_multiport_of_isSymm hZ,
    hermitianPart_eq_ofRealPart_of_isSymm hZ] at h1

end NonReciprocalMaximization

section WhiteningHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isUnit_cfc_sqrt_of_posDef {B : Matrix n n ℂ} (hB : B.PosDef) :
    IsUnit (CFC.sqrt B) := by
  have hmul : IsUnit (CFC.sqrt B * CFC.sqrt B) := by
    rw [CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB.posSemidef)]
    exact hB.isUnit
  exact isUnit_of_mul_isUnit_left hmul

private lemma cfc_sqrt_inv_mul_self {B : Matrix n n ℂ} (hB : B.PosDef) :
    CFC.sqrt B⁻¹ * CFC.sqrt B = 1 := by
  have hdet : IsUnit (CFC.sqrt B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt_of_posDef hB)
  rw [← hB.posSemidef.inv_sqrt, Matrix.nonsing_inv_mul _ hdet]

private lemma cfc_sqrt_mul_inv_self {B : Matrix n n ℂ} (hB : B.PosDef) :
    CFC.sqrt B * CFC.sqrt B⁻¹ = 1 := by
  have hdet : IsUnit (CFC.sqrt B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt_of_posDef hB)
  rw [← hB.posSemidef.inv_sqrt, Matrix.mul_nonsing_inv _ hdet]

end WhiteningHelpers

section BoundsAndReciprocity

/-- Whitened forward transfer matrix `K_A = H(Z_in,2)^{-1/2} M_A H(Z_in,1)^{-1/2}` whose
squared singular values equal `4` times the stationary values of `G_AU`. -/
noncomputable def whitenedTransferA {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) : Matrix n₂ n₁ ℂ :=
  let Z_in1 := inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2
  let Z_in2 := inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂
  CFC.sqrt (hermitianPart Z_in2)⁻¹ *
    transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *
    CFC.sqrt (hermitianPart Z_in1)⁻¹

/-- Unfolding lemma for `whitenedTransferA`. -/
theorem whitenedTransferA_def {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) :
    whitenedTransferA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      CFC.sqrt (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹ *
        transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *
        CFC.sqrt (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹ := by rfl

/-- Whitened reverse transfer matrix `K_B = H(Z_in,1)^{-1/2} M_B H(Z_in,2)^{-1/2}` whose
squared singular values equal `4` times the stationary values of `G_BU`. -/
noncomputable def whitenedTransferB {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) : Matrix n₁ n₂ ℂ :=
  let Z_in1 := inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2
  let Z_in2 := inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂
  CFC.sqrt (hermitianPart Z_in1)⁻¹ *
    transferMatrixB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *
    CFC.sqrt (hermitianPart Z_in2)⁻¹

/-- Unfolding lemma for `whitenedTransferB`. -/
theorem whitenedTransferB_def {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) :
    whitenedTransferB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      CFC.sqrt (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹ *
        transferMatrixB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *
        CFC.sqrt (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹ := by rfl

/-- Maximum forward unnamed power gain `G_AU,MAX = sup_{v_s1 ≠ 0} G_AU(v_s1)`. -/
noncomputable def unnamedPowerGainMaxA {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) : ℝ :=
  sSup { r : ℝ | ∃ v_s1 : n₁ → ℂ, v_s1 ≠ 0 ∧
    r = unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 }

/-- Unfolding lemma for `unnamedPowerGainMaxA`. -/
theorem unnamedPowerGainMaxA_def {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) :
    unnamedPowerGainMaxA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      sSup { r : ℝ | ∃ v_s1 : n₁ → ℂ, v_s1 ≠ 0 ∧
        r = unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 } := by rfl

/-- Minimum forward unnamed power gain `G_AU,MIN = inf_{v_s1 ≠ 0} G_AU(v_s1)`. -/
noncomputable def unnamedPowerGainMinA {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) : ℝ :=
  sInf { r : ℝ | ∃ v_s1 : n₁ → ℂ, v_s1 ≠ 0 ∧
    r = unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 }

/-- Unfolding lemma for `unnamedPowerGainMinA`. -/
theorem unnamedPowerGainMinA_def {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) :
    unnamedPowerGainMinA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      sInf { r : ℝ | ∃ v_s1 : n₁ → ℂ, v_s1 ≠ 0 ∧
        r = unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 } := by rfl

/-- Maximum reverse unnamed power gain `G_BU,MAX = sup_{v_s2 ≠ 0} G_BU(v_s2)`. -/
noncomputable def unnamedPowerGainMaxB {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) : ℝ :=
  sSup { r : ℝ | ∃ v_s2 : n₂ → ℂ, v_s2 ≠ 0 ∧
    r = unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 }

/-- Unfolding lemma for `unnamedPowerGainMaxB`. -/
theorem unnamedPowerGainMaxB_def {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) :
    unnamedPowerGainMaxB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      sSup { r : ℝ | ∃ v_s2 : n₂ → ℂ, v_s2 ≠ 0 ∧
        r = unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 } := by rfl

/-- Minimum reverse unnamed power gain `G_BU,MIN = inf_{v_s2 ≠ 0} G_BU(v_s2)`. -/
noncomputable def unnamedPowerGainMinB {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) : ℝ :=
  sInf { r : ℝ | ∃ v_s2 : n₂ → ℂ, v_s2 ≠ 0 ∧
    r = unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 }

/-- Unfolding lemma for `unnamedPowerGainMinB`. -/
theorem unnamedPowerGainMinB_def {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ) :
    unnamedPowerGainMinB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      sInf { r : ℝ | ∃ v_s2 : n₂ → ℂ, v_s2 ≠ 0 ∧
        r = unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 } := by rfl

private theorem weightedQuadForm_eq_normSqVec_of_sq {m : Type*} [Fintype m]
    {B sB : Matrix m m ℂ} (hsq : sB * sB = B) (hnn : (0 : Matrix m m ℂ) ≤ sB) (y : m → ℂ) :
    weightedQuadForm B y = normSqVec (sB *ᵥ y) := by
  have hHerm : sB.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hnn).isHermitian
  calc weightedQuadForm B y
      = (star y ⬝ᵥ (B *ᵥ y)).re := weightedQuadForm_def B y
    _ = (star y ⬝ᵥ ((sB * sB) *ᵥ y)).re := by rw [hsq]
    _ = (star y ⬝ᵥ (sB *ᵥ (sB *ᵥ y))).re := by rw [Matrix.mulVec_mulVec]
    _ = (star (sBᴴ *ᵥ y) ⬝ᵥ (sB *ᵥ y)).re := by rw [star_conjTranspose_mulVec_dotProduct]
    _ = (star (sB *ᵥ y) ⬝ᵥ (sB *ᵥ y)).re := by rw [hHerm.eq]
    _ = normSqVec (sB *ᵥ y) := (normSqVec_eq_re_star_dotProduct _).symm

/-- Pointwise whitened Rayleigh quotient formula for `unnamedPowerGainA`:
with `x = H(Z_in,1)^{1/2} (Z_s1 + Z_in,1)⁻¹ v_s1`,
`G_AU(v_s1) = (1 / 4) * ‖K_A x‖₂² / ‖x‖₂²`. -/
theorem unnamedPowerGainA_eq_quarter_rayleigh {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₁ : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
    (v_s1 : n₁ → ℂ) :
    unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 =
      (1 / 4 : ℝ) *
        (normSqVec (whitenedTransferA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ
          (CFC.sqrt (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) *ᵥ
            ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹ *ᵥ v_s1))) /
        normSqVec (CFC.sqrt (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) *ᵥ
          ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹ *ᵥ v_s1))) := by
  let Z_in1 := inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2
  let Z_in2 := inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂
  let H₁ := hermitianPart Z_in1
  let H₂ := hermitianPart Z_in2
  let i₁ := (Z_s1 + Z_in1)⁻¹ *ᵥ v_s1
  let x := CFC.sqrt H₁ *ᵥ i₁
  have hK : whitenedTransferA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ x =
      CFC.sqrt H₂⁻¹ *ᵥ ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1) := by
    have h1 : CFC.sqrt H₁⁻¹ *ᵥ x = i₁ := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, cfc_sqrt_inv_mul_self hH₁, Matrix.one_mulVec]
    have h2 : transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ i₁ =
        (Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1 := by
      have hi₁_eq : i₁ = sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 := by
        rw [sourceCurrentA_def, add_comm Z_in1 Z_s1]
      rw [hi₁_eq, ← openCircuitVoltageA_eq_transferMatrixA_mulVec hu₁, openCircuitVoltageA_def]
    calc whitenedTransferA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ x
        = (CFC.sqrt H₂⁻¹ * transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 * CFC.sqrt H₁⁻¹) *ᵥ x :=
          rfl
      _ = CFC.sqrt H₂⁻¹ *ᵥ (transferMatrixA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ
            (CFC.sqrt H₁⁻¹ *ᵥ x)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = CFC.sqrt H₂⁻¹ *ᵥ ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1) := by rw [h1, h2]
  have hnum : weightedQuadForm H₂⁻¹ ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1) =
      normSqVec (whitenedTransferA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ x) := by
    rw [weightedQuadForm_eq_normSqVec_of_sq
      (CFC.sqrt_mul_sqrt_self H₂⁻¹ (Matrix.nonneg_iff_posSemidef.mpr hH₂.inv.posSemidef))
      (CFC.sqrt_nonneg H₂⁻¹), ← hK]
  have hden : weightedQuadForm H₁ i₁ = normSqVec x :=
    weightedQuadForm_eq_normSqVec_of_sq
      (CFC.sqrt_mul_sqrt_self H₁ (Matrix.nonneg_iff_posSemidef.mpr hH₁.posSemidef))
      (CFC.sqrt_nonneg H₁) i₁
  rw [unnamedPowerGainA_def]
  change weightedQuadForm H₂⁻¹ ((Z₂₁ * (Z_s1 + Z₁₁)⁻¹) *ᵥ v_s1) / (4 * weightedQuadForm H₁ i₁) =
    (1 / 4 : ℝ) * (normSqVec (whitenedTransferA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ x) / normSqVec x)
  rw [hnum, hden]
  ring

/-- Pointwise whitened Rayleigh quotient formula for `unnamedPowerGainB`. -/
theorem unnamedPowerGainB_eq_quarter_rayleigh {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₂ : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
    (v_s2 : n₂ → ℂ) :
    unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 =
      (1 / 4 : ℝ) *
        (normSqVec (whitenedTransferB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ
          (CFC.sqrt (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) *ᵥ
            ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ *ᵥ v_s2))) /
        normSqVec (CFC.sqrt (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) *ᵥ
          ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ *ᵥ v_s2))) := by
  let Z_in1 := inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2
  let Z_in2 := inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂
  let H₁ := hermitianPart Z_in1
  let H₂ := hermitianPart Z_in2
  let i₂ := (Z_s2 + Z_in2)⁻¹ *ᵥ v_s2
  let x := CFC.sqrt H₂ *ᵥ i₂
  have hK : whitenedTransferB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ x =
      CFC.sqrt H₁⁻¹ *ᵥ ((Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2) := by
    have h1 : CFC.sqrt H₂⁻¹ *ᵥ x = i₂ := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, cfc_sqrt_inv_mul_self hH₂, Matrix.one_mulVec]
    have h2 : transferMatrixB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ i₂ =
        (Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2 := by
      have hi₂_eq : i₂ = sourceCurrentB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 := by
        rw [sourceCurrentB_def, add_comm Z_in2 Z_s2]
      rw [hi₂_eq, ← openCircuitVoltageB_eq_transferMatrixB_mulVec hu₂, openCircuitVoltageB_def]
    calc whitenedTransferB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ x
        = (CFC.sqrt H₁⁻¹ * transferMatrixB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 * CFC.sqrt H₂⁻¹) *ᵥ x :=
          rfl
      _ = CFC.sqrt H₁⁻¹ *ᵥ (transferMatrixB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ
            (CFC.sqrt H₂⁻¹ *ᵥ x)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = CFC.sqrt H₁⁻¹ *ᵥ ((Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2) := by rw [h1, h2]
  have hnum : weightedQuadForm H₁⁻¹ ((Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2) =
      normSqVec (whitenedTransferB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ x) := by
    rw [weightedQuadForm_eq_normSqVec_of_sq
      (CFC.sqrt_mul_sqrt_self H₁⁻¹ (Matrix.nonneg_iff_posSemidef.mpr hH₁.inv.posSemidef))
      (CFC.sqrt_nonneg H₁⁻¹), ← hK]
  have hden : weightedQuadForm H₂ i₂ = normSqVec x :=
    weightedQuadForm_eq_normSqVec_of_sq
      (CFC.sqrt_mul_sqrt_self H₂ (Matrix.nonneg_iff_posSemidef.mpr hH₂.posSemidef))
      (CFC.sqrt_nonneg H₂) i₂
  rw [unnamedPowerGainB_def]
  change weightedQuadForm H₁⁻¹ ((Z₁₂ * (Z_s2 + Z₂₂)⁻¹) *ᵥ v_s2) / (4 * weightedQuadForm H₂ i₂) =
    (1 / 4 : ℝ) * (normSqVec (whitenedTransferB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ x) / normSqVec x)
  rw [hnum, hden]
  ring

private lemma unnamedPowerGainA_set_eq {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₁ : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) :
    { r : ℝ | ∃ v_s1 : n₁ → ℂ, v_s1 ≠ 0 ∧
        r = unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 } =
      { r : ℝ | ∃ x : n₁ → ℂ, x ≠ 0 ∧
        r = (1 / 4 : ℝ) *
          (normSqVec (whitenedTransferA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ x) / normSqVec x) } := by
  let Z_in1 := inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2
  let H₁ := hermitianPart Z_in1
  have hu₁_det : IsUnit (Z_s1 + Z_in1).det := (Matrix.isUnit_iff_isUnit_det _).mp hu₁
  have hS₁_det : IsUnit (CFC.sqrt H₁).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt_of_posDef hH₁)
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v_s1, hv, rfl⟩
    let x := CFC.sqrt H₁ *ᵥ ((Z_s1 + Z_in1)⁻¹ *ᵥ v_s1)
    have hx : x ≠ 0 := fun h0 ↦ hv <| by
      have hi : (Z_s1 + Z_in1)⁻¹ *ᵥ v_s1 = 0 := by
        calc (Z_s1 + Z_in1)⁻¹ *ᵥ v_s1
            = ((CFC.sqrt H₁)⁻¹ * CFC.sqrt H₁) *ᵥ ((Z_s1 + Z_in1)⁻¹ *ᵥ v_s1) := by
              rw [Matrix.nonsing_inv_mul _ hS₁_det, Matrix.one_mulVec]
          _ = (CFC.sqrt H₁)⁻¹ *ᵥ x := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      calc v_s1 = ((Z_s1 + Z_in1) * (Z_s1 + Z_in1)⁻¹) *ᵥ v_s1 := by
            rw [Matrix.mul_nonsing_inv _ hu₁_det, Matrix.one_mulVec]
        _ = (Z_s1 + Z_in1) *ᵥ ((Z_s1 + Z_in1)⁻¹ *ᵥ v_s1) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hi, Matrix.mulVec_zero]
    exact ⟨x, hx, unnamedPowerGainA_eq_quarter_rayleigh hH₁ hH₂ hu₁ v_s1⟩
  · rintro ⟨x, hx, rfl⟩
    let v_s1 := (Z_s1 + Z_in1) *ᵥ (CFC.sqrt H₁⁻¹ *ᵥ x)
    have hv : v_s1 ≠ 0 := fun h0 ↦ hx <| by
      have hS₁inv_x : CFC.sqrt H₁⁻¹ *ᵥ x = 0 := by
        calc CFC.sqrt H₁⁻¹ *ᵥ x
            = ((Z_s1 + Z_in1)⁻¹ * (Z_s1 + Z_in1)) *ᵥ (CFC.sqrt H₁⁻¹ *ᵥ x) := by
              rw [Matrix.nonsing_inv_mul _ hu₁_det, Matrix.one_mulVec]
          _ = (Z_s1 + Z_in1)⁻¹ *ᵥ v_s1 := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      calc x = (CFC.sqrt H₁ * CFC.sqrt H₁⁻¹) *ᵥ x := by
            rw [cfc_sqrt_mul_inv_self hH₁, Matrix.one_mulVec]
        _ = CFC.sqrt H₁ *ᵥ (CFC.sqrt H₁⁻¹ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hS₁inv_x, Matrix.mulVec_zero]
    have hx_back : CFC.sqrt H₁ *ᵥ ((Z_s1 + Z_in1)⁻¹ *ᵥ v_s1) = x := by
      dsimp only [v_s1]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hu₁_det, Matrix.mul_one,
        Matrix.mulVec_mulVec, cfc_sqrt_mul_inv_self hH₁, Matrix.one_mulVec]
    refine ⟨v_s1, hv, ?_⟩
    rw [unnamedPowerGainA_eq_quarter_rayleigh hH₁ hH₂ hu₁ v_s1]
    change (1 / 4 : ℝ) * (normSqVec (whitenedTransferA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ x) /
      normSqVec x) =
      (1 / 4 : ℝ) * (normSqVec (whitenedTransferA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ
        (CFC.sqrt H₁ *ᵥ ((Z_s1 + Z_in1)⁻¹ *ᵥ v_s1))) /
        normSqVec (CFC.sqrt H₁ *ᵥ ((Z_s1 + Z_in1)⁻¹ *ᵥ v_s1)))
    rw [hx_back]

private lemma unnamedPowerGainB_set_eq {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₂ : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) :
    { r : ℝ | ∃ v_s2 : n₂ → ℂ, v_s2 ≠ 0 ∧
        r = unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 } =
      { r : ℝ | ∃ x : n₂ → ℂ, x ≠ 0 ∧
        r = (1 / 4 : ℝ) *
          (normSqVec (whitenedTransferB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ x) / normSqVec x) } := by
  let Z_in2 := inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂
  let H₂ := hermitianPart Z_in2
  have hu₂_det : IsUnit (Z_s2 + Z_in2).det := (Matrix.isUnit_iff_isUnit_det _).mp hu₂
  have hS₂_det : IsUnit (CFC.sqrt H₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt_of_posDef hH₂)
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v_s2, hv, rfl⟩
    let x := CFC.sqrt H₂ *ᵥ ((Z_s2 + Z_in2)⁻¹ *ᵥ v_s2)
    have hx : x ≠ 0 := fun h0 ↦ hv <| by
      have hi : (Z_s2 + Z_in2)⁻¹ *ᵥ v_s2 = 0 := by
        calc (Z_s2 + Z_in2)⁻¹ *ᵥ v_s2
            = ((CFC.sqrt H₂)⁻¹ * CFC.sqrt H₂) *ᵥ ((Z_s2 + Z_in2)⁻¹ *ᵥ v_s2) := by
              rw [Matrix.nonsing_inv_mul _ hS₂_det, Matrix.one_mulVec]
          _ = (CFC.sqrt H₂)⁻¹ *ᵥ x := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      calc v_s2 = ((Z_s2 + Z_in2) * (Z_s2 + Z_in2)⁻¹) *ᵥ v_s2 := by
            rw [Matrix.mul_nonsing_inv _ hu₂_det, Matrix.one_mulVec]
        _ = (Z_s2 + Z_in2) *ᵥ ((Z_s2 + Z_in2)⁻¹ *ᵥ v_s2) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hi, Matrix.mulVec_zero]
    exact ⟨x, hx, unnamedPowerGainB_eq_quarter_rayleigh hH₁ hH₂ hu₂ v_s2⟩
  · rintro ⟨x, hx, rfl⟩
    let v_s2 := (Z_s2 + Z_in2) *ᵥ (CFC.sqrt H₂⁻¹ *ᵥ x)
    have hv : v_s2 ≠ 0 := fun h0 ↦ hx <| by
      have hS₂inv_x : CFC.sqrt H₂⁻¹ *ᵥ x = 0 := by
        calc CFC.sqrt H₂⁻¹ *ᵥ x
            = ((Z_s2 + Z_in2)⁻¹ * (Z_s2 + Z_in2)) *ᵥ (CFC.sqrt H₂⁻¹ *ᵥ x) := by
              rw [Matrix.nonsing_inv_mul _ hu₂_det, Matrix.one_mulVec]
          _ = (Z_s2 + Z_in2)⁻¹ *ᵥ v_s2 := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      calc x = (CFC.sqrt H₂ * CFC.sqrt H₂⁻¹) *ᵥ x := by
            rw [cfc_sqrt_mul_inv_self hH₂, Matrix.one_mulVec]
        _ = CFC.sqrt H₂ *ᵥ (CFC.sqrt H₂⁻¹ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hS₂inv_x, Matrix.mulVec_zero]
    have hx_back : CFC.sqrt H₂ *ᵥ ((Z_s2 + Z_in2)⁻¹ *ᵥ v_s2) = x := by
      dsimp only [v_s2]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hu₂_det, Matrix.mul_one,
        Matrix.mulVec_mulVec, cfc_sqrt_mul_inv_self hH₂, Matrix.one_mulVec]
    refine ⟨v_s2, hv, ?_⟩
    rw [unnamedPowerGainB_eq_quarter_rayleigh hH₁ hH₂ hu₂ v_s2]
    change (1 / 4 : ℝ) * (normSqVec (whitenedTransferB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ x) /
      normSqVec x) =
      (1 / 4 : ℝ) * (normSqVec (whitenedTransferB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 *ᵥ
        (CFC.sqrt H₂ *ᵥ ((Z_s2 + Z_in2)⁻¹ *ᵥ v_s2))) /
        normSqVec (CFC.sqrt H₂ *ᵥ ((Z_s2 + Z_in2)⁻¹ *ᵥ v_s2)))
    rw [hx_back]

private lemma sSup_quarter_set_eq {m n : Type*} [Fintype m] [Fintype n] (K : Matrix m n ℂ) :
    sSup { r : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧ r = (1 / 4 : ℝ) * (normSqVec (K *ᵥ x) / normSqVec x) } =
      (1 / 4 : ℝ) * rayleighSup K := by
  have hset : { r : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧
      r = (1 / 4 : ℝ) * (normSqVec (K *ᵥ x) / normSqVec x) } =
      (1 / 4 : ℝ) • { q : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧ q = normSqVec (K *ᵥ x) / normSqVec x } := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨normSqVec (K *ᵥ x) / normSqVec x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [hset, Real.sSup_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), rayleighSup_def,
    smul_eq_mul]

private lemma sInf_quarter_set_eq {m n : Type*} [Fintype m] [Fintype n] (K : Matrix m n ℂ) :
    sInf { r : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧ r = (1 / 4 : ℝ) * (normSqVec (K *ᵥ x) / normSqVec x) } =
      (1 / 4 : ℝ) * rayleighInf K := by
  have hset : { r : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧
      r = (1 / 4 : ℝ) * (normSqVec (K *ᵥ x) / normSqVec x) } =
      (1 / 4 : ℝ) • { q : ℝ | ∃ x : n → ℂ, x ≠ 0 ∧ q = normSqVec (K *ᵥ x) / normSqVec x } := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨normSqVec (K *ᵥ x) / normSqVec x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [hset, Real.sInf_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), rayleighInf_def,
    smul_eq_mul]

/-- Characterization of `G_AU,MAX` as `(1 / 4) * rayleighSup K_A`. -/
theorem unnamedPowerGainMaxA_eq_quarter_rayleighSup {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₁ : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) :
    unnamedPowerGainMaxA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      (1 / 4 : ℝ) * rayleighSup (whitenedTransferA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2) := by
  rw [unnamedPowerGainMaxA_def, unnamedPowerGainA_set_eq hH₁ hH₂ hu₁, sSup_quarter_set_eq]

/-- Characterization of `G_AU,MIN` as `(1 / 4) * rayleighInf K_A`. -/
theorem unnamedPowerGainMinA_eq_quarter_rayleighInf {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₁ : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) :
    unnamedPowerGainMinA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      (1 / 4 : ℝ) * rayleighInf (whitenedTransferA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2) := by
  rw [unnamedPowerGainMinA_def, unnamedPowerGainA_set_eq hH₁ hH₂ hu₁, sInf_quarter_set_eq]

/-- Characterization of `G_BU,MAX` as `(1 / 4) * rayleighSup K_B`. -/
theorem unnamedPowerGainMaxB_eq_quarter_rayleighSup {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₂ : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) :
    unnamedPowerGainMaxB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      (1 / 4 : ℝ) * rayleighSup (whitenedTransferB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2) := by
  rw [unnamedPowerGainMaxB_def, unnamedPowerGainB_set_eq hH₁ hH₂ hu₂, sSup_quarter_set_eq]

/-- Characterization of `G_BU,MIN` as `(1 / 4) * rayleighInf K_B`. -/
theorem unnamedPowerGainMinB_eq_quarter_rayleighInf {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₂ : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) :
    unnamedPowerGainMinB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      (1 / 4 : ℝ) * rayleighInf (whitenedTransferB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2) := by
  rw [unnamedPowerGainMinB_def, unnamedPowerGainB_set_eq hH₁ hH₂ hu₂, sInf_quarter_set_eq]

private lemma bddAbove_unnamedPowerGainA_set {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₁ : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) :
    BddAbove { r : ℝ | ∃ v_s1 : n₁ → ℂ, v_s1 ≠ 0 ∧
      r = unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 } := by
  rw [unnamedPowerGainA_set_eq hH₁ hH₂ hu₁]
  obtain ⟨M, hM⟩ := rayleigh_bddAbove (whitenedTransferA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2)
  refine ⟨(1 / 4 : ℝ) * M, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  exact mul_le_mul_of_nonneg_left (hM ⟨x, hx, rfl⟩) (by norm_num)

private lemma bddBelow_unnamedPowerGainA_set {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₁ : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) :
    BddBelow { r : ℝ | ∃ v_s1 : n₁ → ℂ, v_s1 ≠ 0 ∧
      r = unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 } := by
  rw [unnamedPowerGainA_set_eq hH₁ hH₂ hu₁]
  refine ⟨0, ?_⟩
  rintro r ⟨x, _, rfl⟩
  exact mul_nonneg (by norm_num) (div_nonneg (normSqVec_nonneg _) (normSqVec_nonneg _))

private lemma bddAbove_unnamedPowerGainB_set {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₂ : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) :
    BddAbove { r : ℝ | ∃ v_s2 : n₂ → ℂ, v_s2 ≠ 0 ∧
      r = unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 } := by
  rw [unnamedPowerGainB_set_eq hH₁ hH₂ hu₂]
  obtain ⟨M, hM⟩ := rayleigh_bddAbove (whitenedTransferB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2)
  refine ⟨(1 / 4 : ℝ) * M, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  exact mul_le_mul_of_nonneg_left (hM ⟨x, hx, rfl⟩) (by norm_num)

private lemma bddBelow_unnamedPowerGainB_set {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₂ : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)) :
    BddBelow { r : ℝ | ∃ v_s2 : n₂ → ℂ, v_s2 ≠ 0 ∧
      r = unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 } := by
  rw [unnamedPowerGainB_set_eq hH₁ hH₂ hu₂]
  refine ⟨0, ?_⟩
  rintro r ⟨x, _, rfl⟩
  exact mul_nonneg (by norm_num) (div_nonneg (normSqVec_nonneg _) (normSqVec_nonneg _))

/-- Two-sided bounds `G_AU,MIN ≤ G_AU(v_s1) ≤ G_AU,MAX` for any nonzero excitation `v_s1`. -/
theorem unnamedPowerGainMinA_le_unnamedPowerGainA_le_unnamedPowerGainMaxA {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₁ : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
    {v_s1 : n₁ → ℂ} (hv : v_s1 ≠ 0) :
    unnamedPowerGainMinA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ≤
        unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 ∧
      unnamedPowerGainA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 ≤
        unnamedPowerGainMaxA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 :=
  ⟨csInf_le (bddBelow_unnamedPowerGainA_set hH₁ hH₂ hu₁) ⟨v_s1, hv, rfl⟩,
   le_csSup (bddAbove_unnamedPowerGainA_set hH₁ hH₂ hu₁) ⟨v_s1, hv, rfl⟩⟩

/-- Two-sided bounds `G_BU,MIN ≤ G_BU(v_s2) ≤ G_BU,MAX` for any nonzero excitation `v_s2`. -/
theorem unnamedPowerGainMinB_le_unnamedPowerGainB_le_unnamedPowerGainMaxB {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₂ : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
    {v_s2 : n₂ → ℂ} (hv : v_s2 ≠ 0) :
    unnamedPowerGainMinB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ≤
        unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 ∧
      unnamedPowerGainB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 ≤
        unnamedPowerGainMaxB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 :=
  ⟨csInf_le (bddBelow_unnamedPowerGainB_set hH₁ hH₂ hu₂) ⟨v_s2, hv, rfl⟩,
   le_csSup (bddAbove_unnamedPowerGainB_set hH₁ hH₂ hu₂) ⟨v_s2, hv, rfl⟩⟩

private lemma pos_quadForm_i1_of_ne_zero {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hu₁ : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
    {v_s1 : n₁ → ℂ} (hv : v_s1 ≠ 0) :
    0 < weightedQuadForm (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
      ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹ *ᵥ v_s1) := by
  have hu₁_det : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu₁
  have hi₁ : (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹ *ᵥ v_s1 ≠ 0 := fun h0 ↦ hv <| by
    calc v_s1 = ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2) *
          (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹) *ᵥ v_s1 := by
          rw [Matrix.mul_nonsing_inv _ hu₁_det, Matrix.one_mulVec]
      _ = (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2) *ᵥ
          ((Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)⁻¹ *ᵥ v_s1) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  exact weightedQuadForm_pos hH₁ hi₁

private lemma pos_quadForm_i2_of_ne_zero {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₂ : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
    {v_s2 : n₂ → ℂ} (hv : v_s2 ≠ 0) :
    0 < weightedQuadForm (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
      ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ *ᵥ v_s2) := by
  have hu₂_det : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu₂
  have hi₂ : (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ *ᵥ v_s2 ≠ 0 := fun h0 ↦ hv <| by
    calc v_s2 = ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂) *
          (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹) *ᵥ v_s2 := by
          rw [Matrix.mul_nonsing_inv _ hu₂_det, Matrix.one_mulVec]
      _ = (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂) *ᵥ
          ((Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)⁻¹ *ᵥ v_s2) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  exact weightedQuadForm_pos hH₂ hi₂

/-- Global upper bound `G_AU^a(v_s1, w_2oc) ≤ G_AU,MAX` for all nonzero excitations `v_s1` and
nonzero receive beamformer weights `w_2oc`. -/
theorem activeUnnamedPowerGainHermA_le_unnamedPowerGainMaxA {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₁ : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
    {v_s1 : n₁ → ℂ} (hv : v_s1 ≠ 0) {w_2oc : n₂ → ℂ} (hw : w_2oc ≠ 0) :
    activeUnnamedPowerGainHermA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 w_2oc ≤
      unnamedPowerGainMaxA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 := by
  have hmax := (isGreatest_activeUnnamedPowerGainHermA hH₂
    (pos_quadForm_i1_of_ne_zero hH₁ hu₁ hv)).2 ⟨w_2oc, hw, rfl⟩
  have htop := (unnamedPowerGainMinA_le_unnamedPowerGainA_le_unnamedPowerGainMaxA
    hH₁ hH₂ hu₁ hv).2
  exact le_trans hmax htop

/-- Global upper bound `G_BU^a(v_s2, w_1oc) ≤ G_BU,MAX` for all nonzero excitations `v_s2` and
nonzero receive beamformer weights `w_1oc`. -/
theorem activeUnnamedPowerGainHermB_le_unnamedPowerGainMaxB {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₁]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₂ : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
    {v_s2 : n₂ → ℂ} (hv : v_s2 ≠ 0) {w_1oc : n₁ → ℂ} (hw : w_1oc ≠ 0) :
    activeUnnamedPowerGainHermB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 w_1oc ≤
      unnamedPowerGainMaxB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 := by
  have hmax := (isGreatest_activeUnnamedPowerGainHermB hH₁
    (pos_quadForm_i2_of_ne_zero hH₂ hu₂ hv)).2 ⟨w_1oc, hw, rfl⟩
  have htop := (unnamedPowerGainMinB_le_unnamedPowerGainB_le_unnamedPowerGainMaxB
    hH₁ hH₂ hu₂ hv).2
  exact le_trans hmax htop

/-- Two-sided sandwich bounds `G_AU,MIN ≤ max_{w_2oc ≠ 0} G_AU^a(v_s1, w_2oc) ≤ G_AU,MAX` for
any nonzero forward excitation `v_s1`. -/
theorem unnamedPowerGainMinA_le_sSup_activeUnnamedPowerGainHermA_le_unnamedPowerGainMaxA
    {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₁ : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
    {v_s1 : n₁ → ℂ} (hv : v_s1 ≠ 0) :
    unnamedPowerGainMinA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ≤
        sSup { r : ℝ | ∃ w_2oc : n₂ → ℂ, w_2oc ≠ 0 ∧
          r = activeUnnamedPowerGainHermA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 w_2oc } ∧
      sSup { r : ℝ | ∃ w_2oc : n₂ → ℂ, w_2oc ≠ 0 ∧
          r = activeUnnamedPowerGainHermA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1 w_2oc } ≤
        unnamedPowerGainMaxA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 := by
  rw [sSup_activeUnnamedPowerGainHermA_eq_unnamedPowerGainA hH₂
    (pos_quadForm_i1_of_ne_zero hH₁ hu₁ hv)]
  exact unnamedPowerGainMinA_le_unnamedPowerGainA_le_unnamedPowerGainMaxA hH₁ hH₂ hu₁ hv

/-- Two-sided sandwich bounds `G_BU,MIN ≤ max_{w_1oc ≠ 0} G_BU^a(v_s2, w_1oc) ≤ G_BU,MAX` for
any nonzero reverse excitation `v_s2`. -/
theorem unnamedPowerGainMinB_le_sSup_activeUnnamedPowerGainHermB_le_unnamedPowerGainMaxB
    {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₁]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₂ : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
    {v_s2 : n₂ → ℂ} (hv : v_s2 ≠ 0) :
    unnamedPowerGainMinB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ≤
        sSup { r : ℝ | ∃ w_1oc : n₁ → ℂ, w_1oc ≠ 0 ∧
          r = activeUnnamedPowerGainHermB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 w_1oc } ∧
      sSup { r : ℝ | ∃ w_1oc : n₁ → ℂ, w_1oc ≠ 0 ∧
          r = activeUnnamedPowerGainHermB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 w_1oc } ≤
        unnamedPowerGainMaxB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 := by
  rw [sSup_activeUnnamedPowerGainHermB_eq_unnamedPowerGainB hH₁
    (pos_quadForm_i2_of_ne_zero hH₂ hu₂ hv)]
  exact unnamedPowerGainMinB_le_unnamedPowerGainB_le_unnamedPowerGainMaxB hH₁ hH₂ hu₂ hv

/-- Reciprocity transpose identity `K_Aᵀ = K_B` for the whitened transfer matrices when the
block antenna impedance matrix `Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂` and source/load impedances
`Z_s1`, `Z_s2` are complex symmetric. -/
theorem whitenedTransferA_transpose_eq_whitenedTransferB {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm)
    (hs₁ : Z_s1.IsSymm) (hs₂ : Z_s2.IsSymm)
    (hu₁ : IsUnit (Z_s1 + Z₁₁)) (hu₂ : IsUnit (Z_s2 + Z₂₂))
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef) :
    (whitenedTransferA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2)ᵀ =
      whitenedTransferB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 := by
  have hZin1 : (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2).IsSymm :=
    isSymm_inputImpedance₁_of_fromBlocks hZ hs₂
  have hZin2 : (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂).IsSymm :=
    isSymm_inputImpedance₂_of_fromBlocks hZ hs₁
  have hSymm_H1 : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).IsSymm := by
    rw [hermitianPart_eq_ofRealPart_of_isSymm hZin1, ofRealPart_def]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply, Complex.ofReal_inj]
    exact congrFun (congrFun (isSymm_realPart_of_isSymm hZin1) i) j
  have hSymm_H2 : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).IsSymm := by
    rw [hermitianPart_eq_ofRealPart_of_isSymm hZin2, ofRealPart_def]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply, Complex.ofReal_inj]
    exact congrFun (congrFun (isSymm_realPart_of_isSymm hZin2) i) j
  have hSymm_H1_inv : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSymm_H1.eq]
  have hSymm_H2_inv : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSymm_H2.eq]
  have hsqrt1 :
      (CFC.sqrt (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹)ᵀ =
        CFC.sqrt (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹ := by
    have hnn : (0 : Matrix n₁ n₁ ℂ) ≤
        (CFC.sqrt (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹)ᵀ :=
      Matrix.nonneg_iff_posSemidef.mpr
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).transpose
    have hsq : (CFC.sqrt (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹)ᵀ *
        (CFC.sqrt (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹)ᵀ =
        (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))⁻¹ := by
      rw [← Matrix.transpose_mul,
        CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hH₁.inv.posSemidef),
        hSymm_H1_inv.eq]
    exact (CFC.sqrt_unique hsq hnn).symm
  have hsqrt2 :
      (CFC.sqrt (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹)ᵀ =
        CFC.sqrt (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹ := by
    have hnn : (0 : Matrix n₂ n₂ ℂ) ≤
        (CFC.sqrt (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹)ᵀ :=
      Matrix.nonneg_iff_posSemidef.mpr
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).transpose
    have hsq : (CFC.sqrt (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹)ᵀ *
        (CFC.sqrt (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹)ᵀ =
        (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))⁻¹ := by
      rw [← Matrix.transpose_mul,
        CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hH₂.inv.posSemidef),
        hSymm_H2_inv.eq]
    exact (CFC.sqrt_unique hsq hnn).symm
  rw [whitenedTransferA_def, whitenedTransferB_def,
    Matrix.transpose_mul, Matrix.transpose_mul,
    hsqrt1, hsqrt2,
    transferMatrixA_transpose_eq_transferMatrixB hZ hs₁ hs₂ hu₁ hu₂,
    ← Matrix.mul_assoc]

/-- Link-direction reciprocity of the maximum unnamed power gain: `G_AU,MAX = G_BU,MAX` for
any reciprocal multiport system with arbitrary port counts `n₁, n₂`. -/
theorem unnamedPowerGainMaxA_eq_unnamedPowerGainMaxB {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm)
    (hs₁ : Z_s1.IsSymm) (hs₂ : Z_s2.IsSymm)
    (hu₁ : IsUnit (Z_s1 + Z₁₁)) (hu₂ : IsUnit (Z_s2 + Z₂₂))
    (hu_in1 : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
    (hu_in2 : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef) :
    unnamedPowerGainMaxA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      unnamedPowerGainMaxB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 := by
  rw [unnamedPowerGainMaxA_eq_quarter_rayleighSup hH₁ hH₂ hu_in1,
    unnamedPowerGainMaxB_eq_quarter_rayleighSup hH₁ hH₂ hu_in2,
    ← whitenedTransferA_transpose_eq_whitenedTransferB hZ hs₁ hs₂ hu₁ hu₂ hH₁ hH₂,
    rayleighSup_transpose]

/-- Link-direction reciprocity of the minimum unnamed power gain when the two arrays have equal
port counts (`Fintype.card n₁ = Fintype.card n₂`): `G_AU,MIN = G_BU,MIN`. -/
theorem unnamedPowerGainMinA_eq_unnamedPowerGainMinB_of_card_eq {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (hcard : Fintype.card n₁ = Fintype.card n₂)
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm)
    (hs₁ : Z_s1.IsSymm) (hs₂ : Z_s2.IsSymm)
    (hu₁ : IsUnit (Z_s1 + Z₁₁)) (hu₂ : IsUnit (Z_s2 + Z₂₂))
    (hu_in1 : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
    (hu_in2 : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef) :
    unnamedPowerGainMinA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 =
      unnamedPowerGainMinB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 := by
  rw [unnamedPowerGainMinA_eq_quarter_rayleighInf hH₁ hH₂ hu_in1,
    unnamedPowerGainMinB_eq_quarter_rayleighInf hH₁ hH₂ hu_in2,
    ← whitenedTransferA_transpose_eq_whitenedTransferB hZ hs₁ hs₂ hu₁ hu₂ hH₁ hH₂,
    rayleighInf_transpose_of_card_eq hcard.symm]

/-- Cross-direction lower bound `G_AU,MIN ≤ max_{w_1oc ≠ 0} G_BU^a(v_s2, w_1oc)` for reciprocal
networks with equal port counts `Fintype.card n₁ = Fintype.card n₂`. -/
theorem unnamedPowerGainMinA_le_sSup_activeUnnamedPowerGainHermB_of_card_eq {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₁]
    (hcard : Fintype.card n₁ = Fintype.card n₂)
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm)
    (hs₁ : Z_s1.IsSymm) (hs₂ : Z_s2.IsSymm)
    (hu₁ : IsUnit (Z_s1 + Z₁₁)) (hu₂ : IsUnit (Z_s2 + Z₂₂))
    (hu_in1 : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
    (hu_in2 : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    {v_s2 : n₂ → ℂ} (hv : v_s2 ≠ 0) :
    unnamedPowerGainMinA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 ≤
      sSup { r : ℝ | ∃ w_1oc : n₁ → ℂ, w_1oc ≠ 0 ∧
        r = activeUnnamedPowerGainHermB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2 w_1oc } := by
  rw [unnamedPowerGainMinA_eq_unnamedPowerGainMinB_of_card_eq
    hcard hZ hs₁ hs₂ hu₁ hu₂ hu_in1 hu_in2 hH₁ hH₂]
  exact (unnamedPowerGainMinB_le_sSup_activeUnnamedPowerGainHermB_le_unnamedPowerGainMaxB
    hH₁ hH₂ hu_in2 hv).1

/-- Vanishing of the minimum forward unnamed power gain (`G_AU,MIN = 0`) whenever the
transmitting array has strictly more ports than the receiving array
(`Fintype.card n₂ < Fintype.card n₁`), due to a nontrivial nullspace excitation. -/
theorem unnamedPowerGainMinA_eq_zero_of_card_lt {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (hcard : Fintype.card n₂ < Fintype.card n₁)
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hH₁ : (hermitianPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)).PosDef)
    (hH₂ : (hermitianPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂)).PosDef)
    (hu₁ : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2)) :
    unnamedPowerGainMinA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 = 0 := by
  rw [unnamedPowerGainMinA_eq_quarter_rayleighInf hH₁ hH₂ hu₁,
    rayleighInf_eq_zero_of_card_lt hcard, mul_zero]

/-- Reciprocity symmetry `G_AU^a(i_1A, c₂ • i_2B*) = G_BU^a(i_2B, c₁ • i_1A*)` for
`activeUnnamedPowerGainHermA` and `activeUnnamedPowerGainHermB` under conjugate pattern
matching. -/
theorem activeUnnamedPowerGainHerm_reciprocity_sources {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Z₁₁ Z_s1 : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ Z_s2 : Matrix n₂ n₂ ℂ}
    (hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm)
    (hs₁ : Z_s1.IsSymm) (hs₂ : Z_s2.IsSymm)
    (hu₁ : IsUnit (Z_s1 + Z₁₁)) (hu₂ : IsUnit (Z_s2 + Z₂₂))
    (hu_in1 : IsUnit (Z_s1 + inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
    (hu_in2 : IsUnit (Z_s2 + inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (v_s1 : n₁ → ℂ) (v_s2 : n₂ → ℂ)
    (hQ₁ : weightedQuadForm (ofRealPart (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2))
      (sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1) ≠ 0)
    (hQ₂ : weightedQuadForm (ofRealPart (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂))
      (sourceCurrentB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2) ≠ 0) :
    activeUnnamedPowerGainHermA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1
        (c₂ • star (sourceCurrentB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2)) =
      activeUnnamedPowerGainHermB Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s2
        (c₁ • star (sourceCurrentA Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂ Z_s2 v_s1)) := by
  have hZin1 : (inputImpedance₁ Z₁₁ Z₁₂ Z₂₁ Z₂₂ Z_s2).IsSymm :=
    isSymm_inputImpedance₁_of_fromBlocks hZ hs₂
  have hZin2 : (inputImpedance₂ Z₁₁ Z_s1 Z₁₂ Z₂₁ Z₂₂).IsSymm :=
    isSymm_inputImpedance₂_of_fromBlocks hZ hs₁
  rw [activeUnnamedPowerGainHermA_eq_fromVoltagesA_of_isSymm hZin1 hZin2,
    activeUnnamedPowerGainHermB_eq_fromVoltagesB_of_isSymm hZin1 hZin2]
  exact activeUnnamedPowerGain_reciprocity_sources
    hZ hs₁ hs₂ hu₁ hu₂ hu_in1 hu_in2 hc₁ hc₂ v_s1 v_s2 hQ₁ hQ₂

end BoundsAndReciprocity

end Papers.arxiv_2401_13775
