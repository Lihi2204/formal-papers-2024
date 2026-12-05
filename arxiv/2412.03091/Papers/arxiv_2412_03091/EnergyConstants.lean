module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charão, Ryo Ikehata, "Fast
   energy decay for damped wave equations with a potential and rotational inertia terms",
   arXiv:2412.03091, https://arxiv.org/abs/2412.03091, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129939. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03091.Multiplication

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Total Energy, Second Energy, and Decay-Estimate Constants

Energy functionals `totalEnergy` (`E_u`), `secondEnergy` (`E*`), Young parameters `epsChoice` and
`cEps`, potential constant `CStar`, signed inner-product quantities `I0Signed`, `K0FastSigned`,
`C0Signed`, and repaired Section 2–3 constants with nonnegativity and polynomial upper bounds
for `arXiv:2412.03091` (`main.tex`).

## Main declarations

* `totalEnergy`, `secondEnergy`, `epsChoice`, `cEps`, `CStar`, `I0Signed`, `K0FastSigned`,
  `C0Signed`.
* `J0Sq`, `I1Sq`, `K0Sq`, `K1Sq`, `K2Sq`, `C1SqRep`, `K3SqRep`, `J1SqRep`, `J2Sq`, `E2Init`,
  `L0SqRep`, `L1SqRep`, `C2SqRep`, `E0SqRep`, plus `*_nonneg` and `*_le` polynomial bounds.

## Source correspondence

* Section 1 (`main.tex:107`): total energy `E_u`.
* Section 2 (`main.tex:192–193, 250, 260, 280, 303, 308, 314, 323`): `J₀²`, `I₀`, `I₁`, `K₀²`,
  `K₁²`, `C₁²`, `K₂²`.
* Section 3 (`main.tex:355, 399, 417, 470, 478–479, 500, 530, 533, 582, 600–603, 686`): `K₃`,
  `K₀` (`K0FastSigned`), `E*`, `J₁²`, `C*`, `E₀²`, `J₂²`, `E₂(0)`, `L₀²`, `C₀`, `L₁²`, `C₂²`.

## Formalization Notes

* `I0Signed`, `K0FastSigned`, and `C0Signed` avoid real square roots or positivity claims on
  signed initial inner products (`main.tex:250, 399, 601–603`).
* `C1SqRep` (`main.tex:314`) and `K3SqRep` (`main.tex:355`) restore the omitted `+ K₁²` term.
* `J1SqRep` (`main.tex:470`) drops the spurious `1/2` in front of `J₀²` inherited from
  `\label{lem21}`.
* `L0SqRep` (`main.tex:530, 582`) uses the exact `δ = 1/4` multiplier constant retaining squared
  `‖V''‖_∞²` and `4 ‖V'‖_∞²`, `K₁²`, and `1/2 ∫ V |Δu₀|²`.
* `L1SqRep` (`main.tex:600, 676–678`) restores the outer factor of `2` and `‖V‖_∞` in `(3.21)`.
-/

public section
noncomputable section
namespace Papers.arxiv_2412_03091

open Filter MeasureTheory Set TauCeti
open scoped InnerProductSpace Real

/-! ### 1. Energies and Basic Parameters -/

private lemma integral_mul_sq_le_realSupNorm {V : ℝ → ℝ} (hV : IsBC V)
    (f : Lp ℝ 2 (volume : Measure ℝ)) : ∫ x : ℝ, V x * (f x) ^ 2 ≤ realSupNorm V * ‖f‖ ^ 2 := by
  have hf_sq : Integrable (fun x : ℝ ↦ (f x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hf_eq : ∫ x : ℝ, (f x) ^ 2 = ‖f‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  have hVf_int : Integrable (fun x : ℝ ↦ V x * (f x) ^ 2) volume :=
    (hf_sq.const_mul (realSupNorm V)).mono'
      (hV.continuous.aestronglyMeasurable.mul hf_sq.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f x))]
        exact mul_le_mul_of_nonneg_right (hV.abs_le_realSupNorm x) (sq_nonneg _))
  rw [← hf_eq, ← integral_const_mul]
  exact integral_mono_ae hVf_int (hf_sq.const_mul (realSupNorm V)) (.of_forall fun x ↦
    mul_le_mul_of_nonneg_right ((le_abs_self (V x)).trans (hV.abs_le_realSupNorm x)) (sq_nonneg _))

private lemma norm_value_sq_add_deriv_sq_le {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖wkpValue1D k u‖ ^ 2 + ‖wkpIterDeriv1D 1 k hk u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_wkp_eq_sum_iterDeriv1D k u]
  let i0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  let i1 : Fin (k + 1) := ⟨1, Nat.succ_lt_succ hk⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i0, i1} : Finset (Fin (k + 1))))
    (f := fun j : Fin (k + 1) ↦ ‖wkpIterDeriv1D j.1 k (Nat.lt_succ_iff.mp j.2) u‖ ^ 2)
    (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_pair (by simp [i0, i1])] at hsum; simpa [i0, i1, wkpIterDeriv1D_zero] using hsum

/-- Total energy `E_u`: `1/2 (‖u_t‖² + ‖∇u_t‖² + ‖∇u‖² + ∫ V u²)`. -/
def totalEnergy (V : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (u u_t : Wkp (volume : Measure ℝ) ⊤ 2 k) : ℝ :=
  (1 / 2) * (‖wkpValue1D k u_t‖ ^ 2 + ‖wkpIterDeriv1D 1 k hk u_t‖ ^ 2 +
    ‖wkpIterDeriv1D 1 k hk u‖ ^ 2 + ∫ x : ℝ, V x * (wkpValue1D k u x) ^ 2)

theorem totalEnergy_def (V : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (u u_t : Wkp (volume : Measure ℝ) ⊤ 2 k) : totalEnergy V hk u u_t = (1 / 2) *
      (‖wkpValue1D k u_t‖ ^ 2 + ‖wkpIterDeriv1D 1 k hk u_t‖ ^ 2 + ‖wkpIterDeriv1D 1 k hk u‖ ^ 2 +
        ∫ x : ℝ, V x * (wkpValue1D k u x) ^ 2) := by unfold totalEnergy; rfl

/-- Nonnegativity of `totalEnergy` when `V ≥ 0`. -/
theorem totalEnergy_nonneg {V : ℝ → ℝ} (hV : ∀ x : ℝ, 0 ≤ V x) {k : ℕ} (hk : 1 ≤ k)
    (u u_t : Wkp (volume : Measure ℝ) ⊤ 2 k) : 0 ≤ totalEnergy V hk u u_t := by
  rw [totalEnergy_def]; have hint : 0 ≤ ∫ x : ℝ, V x * (wkpValue1D k u x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hV x) (sq_nonneg _); positivity

/-- Invariance of `totalEnergy` under `Wkp.lowerOrder`. -/
theorem totalEnergy_lowerOrder (V : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (u u_t : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) : totalEnergy V hk
      (Wkp.lowerOrder k u) (Wkp.lowerOrder k u_t) = totalEnergy V (by omega) u u_t := by
  simp only [totalEnergy_def, wkpValue1D_lowerOrder, wkpIterDeriv1D_lowerOrder]

/-- Upper bound `totalEnergy V hk u u_t ≤ 1/2 (1 + ‖V‖_∞) (‖u‖² + ‖u_t‖²)`. -/
theorem totalEnergy_le {V : ℝ → ℝ} (hV : IsBC V) {k : ℕ} (hk : 1 ≤ k)
    (u u_t : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    totalEnergy V hk u u_t ≤ (1 / 2) * (1 + realSupNorm V) * (‖u‖ ^ 2 + ‖u_t‖ ^ 2) := by
  rw [totalEnergy_def]
  have hut := norm_value_sq_add_deriv_sq_le hk u_t
  have hu1sq := pow_le_pow_left₀ (norm_nonneg _) (norm_wkpIterDeriv1D_le 1 k hk u) 2
  have hu0 : ‖wkpValue1D k u‖ ≤ ‖u‖ := by
    simpa [wkpIterDeriv1D_zero] using norm_wkpIterDeriv1D_le 0 k (Nat.zero_le k) u
  have hVint := (integral_mul_sq_le_realSupNorm hV (wkpValue1D k u)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu0 2) (realSupNorm_nonneg V))
  nlinarith [realSupNorm_nonneg V, sq_nonneg ‖u‖, sq_nonneg ‖u_t‖]

/-- Second energy `E*` on `W^{2,2}(ℝ)`: `1/2 (‖∇u_t‖² + ‖Δu_t‖² + ‖Δu‖²)`. -/
def secondEnergy (u u_t : Wkp (volume : Measure ℝ) ⊤ 2 2) : ℝ := (1 / 2) *
  (‖wkpIterDeriv1D 1 2 (by omega) u_t‖ ^ 2 + ‖wkpIterDeriv1D 2 2 le_rfl u_t‖ ^ 2 +
    ‖wkpIterDeriv1D 2 2 le_rfl u‖ ^ 2)

theorem secondEnergy_def (u u_t : Wkp (volume : Measure ℝ) ⊤ 2 2) : secondEnergy u u_t = (1 / 2) *
    (‖wkpIterDeriv1D 1 2 (by omega) u_t‖ ^ 2 + ‖wkpIterDeriv1D 2 2 le_rfl u_t‖ ^ 2 +
      ‖wkpIterDeriv1D 2 2 le_rfl u‖ ^ 2) := by unfold secondEnergy; rfl

/-- Nonnegativity of `secondEnergy`. -/
theorem secondEnergy_nonneg (u u_t : Wkp (volume : Measure ℝ) ⊤ 2 2) : 0 ≤ secondEnergy u u_t := by
  rw [secondEnergy_def]; positivity

/-- Upper bound `secondEnergy u u_t ≤ 1/2 (‖u‖² + ‖u_t‖²)`. -/
theorem secondEnergy_le (u u_t : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    secondEnergy u u_t ≤ (1 / 2) * (‖u‖ ^ 2 + ‖u_t‖ ^ 2) := by
  rw [secondEnergy_def, norm_sq_wkp2_eq u, norm_sq_wkp2_eq u_t]
  nlinarith [sq_nonneg ‖wkpValue1D 2 u‖, sq_nonneg ‖wkpIterDeriv1D 1 2 (by omega) u‖,
    sq_nonneg ‖wkpValue1D 2 u_t‖]

/-- Canonical Young parameter `ε = (2 (1 + ‖V'‖_∞))⁻¹` ensuring `1 - ε ‖V'‖_∞ > 1/2`. -/
def epsChoice (V : ℝ → ℝ) : ℝ := (2 * (1 + realSupNorm (deriv V)))⁻¹

theorem epsChoice_def (V : ℝ → ℝ) : epsChoice V = (2 * (1 + realSupNorm (deriv V)))⁻¹ := by
  unfold epsChoice; rfl

/-- Strict positivity of `epsChoice V`. -/
theorem epsChoice_pos (V : ℝ → ℝ) : 0 < epsChoice V := by
  rw [epsChoice_def]; have h := realSupNorm_nonneg (deriv V); positivity

/-- Young's inequality multiplier `C_ε = (4 ε)⁻¹`. -/
def cEps (ε : ℝ) : ℝ := (4 * ε)⁻¹

theorem cEps_def (ε : ℝ) : cEps ε = (4 * ε)⁻¹ := by unfold cEps; rfl

/-- Strict positivity of `cEps ε` for `ε > 0`. -/
theorem cEps_pos {ε : ℝ} (hε : 0 < ε) : 0 < cEps ε := by rw [cEps_def]; positivity

/-- Uniform lower bound `1/2 < 1 - epsChoice V * ‖V'‖_∞`. -/
theorem one_sub_epsChoice_mul_gt_half (V : ℝ → ℝ) :
    1 / 2 < 1 - epsChoice V * realSupNorm (deriv V) := by
  rw [epsChoice_def]; have hnn := realSupNorm_nonneg (deriv V)
  have hden : 0 < 2 * (1 + realSupNorm (deriv V)) := by positivity
  have hlt : realSupNorm (deriv V) * (2 * (1 + realSupNorm (deriv V)))⁻¹ < 1 / 2 := by
    rw [← div_eq_mul_inv, div_lt_div_iff₀ hden two_pos]; linarith
  linarith

/-- Uniform reciprocal bound `(1 - epsChoice V * ‖V'‖_∞)⁻¹ ≤ 2`. -/
theorem inv_one_sub_epsChoice_mul_le_two (V : ℝ → ℝ) :
    (1 - epsChoice V * realSupNorm (deriv V))⁻¹ ≤ 2 := by
  have hhalf := one_sub_epsChoice_mul_gt_half V; rw [inv_le_comm₀ (by linarith) two_pos]; linarith

/-- Quadratic bound `cEps (epsChoice V) * ‖V'‖_∞ ≤ (1 + ‖V'‖_∞)²`. -/
theorem cEps_epsChoice_mul_le (V : ℝ → ℝ) :
    cEps (epsChoice V) * realSupNorm (deriv V) ≤ (1 + realSupNorm (deriv V)) ^ 2 := by
  rw [cEps_def, epsChoice_def]; have hnn := realSupNorm_nonneg (deriv V)
  have hden : 0 < 1 + realSupNorm (deriv V) := by positivity
  rw [show (4 * (2 * (1 + realSupNorm (deriv V)))⁻¹)⁻¹ = (1 + realSupNorm (deriv V)) / 2 by
    field_simp [hden.ne']; ring]; nlinarith

/-- Weighted fast-decay constant `C* = (1 - α² ‖V‖_∞)⁻¹`. -/
def CStar (V : ℝ → ℝ) (α : ℝ) : ℝ := (1 - α ^ 2 * realSupNorm V)⁻¹

theorem CStar_def (V : ℝ → ℝ) (α : ℝ) : CStar V α = (1 - α ^ 2 * realSupNorm V)⁻¹ := by
  unfold CStar; rfl

/-- Strict positivity of `CStar V α` when `α² ‖V‖_∞ < 1`. -/
theorem CStar_pos {V : ℝ → ℝ} {α : ℝ} (h : α ^ 2 * realSupNorm V < 1) : 0 < CStar V α := by
  rw [CStar_def]; exact inv_pos.mpr (by linarith)

/-! ### 2. Signed Inner-Product Quantities and Order-2/3 Constants -/

/-- Signed initial inner product `(u₀, u₁) + (∇u₀, ∇u₁) + 1/2 ‖u₀‖²`. -/
def I0Signed {k : ℕ} (hk : 1 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) : ℝ :=
  inner ℝ (wkpValue1D k u₀) (wkpValue1D k u₁) +
    inner ℝ (wkpIterDeriv1D 1 k hk u₀) (wkpIterDeriv1D 1 k hk u₁) + (1 / 2) * ‖wkpValue1D k u₀‖ ^ 2

theorem I0Signed_def {k : ℕ} (hk : 1 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    I0Signed hk u₀ u₁ = inner ℝ (wkpValue1D k u₀) (wkpValue1D k u₁) +
      inner ℝ (wkpIterDeriv1D 1 k hk u₀) (wkpIterDeriv1D 1 k hk u₁) +
      (1 / 2) * ‖wkpValue1D k u₀‖ ^ 2 := by unfold I0Signed; rfl

/-- Signed initial quantity `(∇u₁, ∇u₀) - 1/2 ‖∇u₀‖² + (u₁, u₀)` from the `(1+t) u` multiplier. -/
def K0FastSigned {k : ℕ} (hk : 1 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) : ℝ :=
  inner ℝ (wkpIterDeriv1D 1 k hk u₁) (wkpIterDeriv1D 1 k hk u₀) -
    (1 / 2) * ‖wkpIterDeriv1D 1 k hk u₀‖ ^ 2 + inner ℝ (wkpValue1D k u₁) (wkpValue1D k u₀)

theorem K0FastSigned_def {k : ℕ} (hk : 1 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    K0FastSigned hk u₀ u₁ =
      inner ℝ (wkpIterDeriv1D 1 k hk u₁) (wkpIterDeriv1D 1 k hk u₀) -
        (1 / 2) * ‖wkpIterDeriv1D 1 k hk u₀‖ ^ 2 + inner ℝ (wkpValue1D k u₁) (wkpValue1D k u₀) := by
  unfold K0FastSigned; rfl

section Order2Constants
variable (V : ℝ → ℝ) {k : ℕ} (hk : 2 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k)

/-- Initial quantity `J₀² = 1/2 (‖u₀‖² + ‖∇u₀‖²) + 1/2 ‖(u₀ + u₁ - Δu₁) / √V‖²`. -/
def J0Sq : ℝ := (1 / 2) * (‖wkpValue1D k u₀‖ ^ 2 + ‖wkpIterDeriv1D 1 k (by omega) u₀‖ ^ 2) +
  (1 / 2) * weightedL2NormSq V hk u₀ u₁

theorem J0Sq_def : J0Sq V hk u₀ u₁ = (1 / 2) * (‖wkpValue1D k u₀‖ ^ 2 +
    ‖wkpIterDeriv1D 1 k (by omega) u₀‖ ^ 2) + (1 / 2) * weightedL2NormSq V hk u₀ u₁ := by
  unfold J0Sq; rfl

/-- Initial second-order energy `I₁² = 1/2 (‖∇u₁‖² + ‖Δu₁‖² + ‖Δu₀‖²)`. -/
def I1Sq : ℝ := (1 / 2) * ‖wkpIterDeriv1D 1 k (by omega) u₁‖ ^ 2 +
  (1 / 2) * ‖wkpIterDeriv1D 2 k hk u₁‖ ^ 2 + (1 / 2) * ‖wkpIterDeriv1D 2 k hk u₀‖ ^ 2

theorem I1Sq_def : I1Sq hk u₀ u₁ = (1 / 2) * ‖wkpIterDeriv1D 1 k (by omega) u₁‖ ^ 2 +
    (1 / 2) * ‖wkpIterDeriv1D 2 k hk u₁‖ ^ 2 + (1 / 2) * ‖wkpIterDeriv1D 2 k hk u₀‖ ^ 2 := by
  unfold I1Sq; rfl

/-- Constant `K₀² = I₁² + 1/2 ∫ V |∇u₀|² + C_ε ‖V'‖_∞ J₀²`. -/
def K0Sq : ℝ := I1Sq hk u₀ u₁ +
  (1 / 2) * (∫ x : ℝ, V x * (wkpIterDeriv1D 1 k (by omega) u₀ x) ^ 2) +
  cEps (epsChoice V) * realSupNorm (deriv V) * J0Sq V hk u₀ u₁

theorem K0Sq_def : K0Sq V hk u₀ u₁ = I1Sq hk u₀ u₁ +
    (1 / 2) * (∫ x : ℝ, V x * (wkpIterDeriv1D 1 k (by omega) u₀ x) ^ 2) +
    cEps (epsChoice V) * realSupNorm (deriv V) * J0Sq V hk u₀ u₁ := by
  unfold K0Sq; rfl

/-- Constant `K₁²` bounding `∫₀ᵗ ‖∇u‖²` via `I0Signed`. -/
def K1Sq : ℝ := I0Signed (by omega) u₀ u₁ + totalEnergy V (by omega) u₀ u₁ +
  (1 - epsChoice V * realSupNorm (deriv V))⁻¹ *
    (I1Sq hk u₀ u₁ + ∫ x : ℝ, V x * (wkpIterDeriv1D 1 k (by omega) u₀ x) ^ 2) +
  (cEps (epsChoice V) * realSupNorm (deriv V) / (1 - epsChoice V * realSupNorm (deriv V))) *
    J0Sq V hk u₀ u₁

theorem K1Sq_def : K1Sq V hk u₀ u₁ = I0Signed (by omega) u₀ u₁ + totalEnergy V (by omega) u₀ u₁ +
    (1 - epsChoice V * realSupNorm (deriv V))⁻¹ *
      (I1Sq hk u₀ u₁ + ∫ x : ℝ, V x * (wkpIterDeriv1D 1 k (by omega) u₀ x) ^ 2) +
    (cEps (epsChoice V) * realSupNorm (deriv V) / (1 - epsChoice V * realSupNorm (deriv V))) *
      J0Sq V hk u₀ u₁ := by unfold K1Sq; rfl

/-- Constant `K₂² = K₀² / (1 - ε ‖V'‖_∞)`. -/
def K2Sq : ℝ := K0Sq V hk u₀ u₁ / (1 - epsChoice V * realSupNorm (deriv V))

theorem K2Sq_def : K2Sq V hk u₀ u₁ =
    K0Sq V hk u₀ u₁ / (1 - epsChoice V * realSupNorm (deriv V)) := by unfold K2Sq; rfl

/-- Repaired slow-decay constant `C₁² = 2 E_u(0) + ‖V‖_∞ J₀² + K₂² + K₁²`. -/
def C1SqRep : ℝ := 2 * totalEnergy V (by omega) u₀ u₁ + realSupNorm V * J0Sq V hk u₀ u₁ +
  K2Sq V hk u₀ u₁ + K1Sq V hk u₀ u₁

theorem C1SqRep_def : C1SqRep V hk u₀ u₁ = 2 * totalEnergy V (by omega) u₀ u₁ +
    realSupNorm V * J0Sq V hk u₀ u₁ + K2Sq V hk u₀ u₁ + K1Sq V hk u₀ u₁ := by
  unfold C1SqRep; rfl

/-- Repaired weighted dissipation constant `K₃² = 2 E_u(0) + ‖V‖_∞ J₀² + K₂² + K₁²`. -/
def K3SqRep : ℝ := 2 * totalEnergy V (by omega) u₀ u₁ + realSupNorm V * J0Sq V hk u₀ u₁ +
  K2Sq V hk u₀ u₁ + K1Sq V hk u₀ u₁

theorem K3SqRep_def : K3SqRep V hk u₀ u₁ = 2 * totalEnergy V (by omega) u₀ u₁ +
    realSupNorm V * J0Sq V hk u₀ u₁ + K2Sq V hk u₀ u₁ + K1Sq V hk u₀ u₁ := by
  unfold K3SqRep; rfl

/-- Identity `K3SqRep = C1SqRep`. -/
theorem k3SqRep_eq_c1SqRep : K3SqRep V hk u₀ u₁ = C1SqRep V hk u₀ u₁ := by
  rw [K3SqRep_def, C1SqRep_def]

/-- Repaired constant `J₁² = E_u(0) + J₀²` bounding `K(t)`. -/
def J1SqRep : ℝ := totalEnergy V (by omega) u₀ u₁ + J0Sq V hk u₀ u₁

theorem J1SqRep_def : J1SqRep V hk u₀ u₁ =
    totalEnergy V (by omega) u₀ u₁ + J0Sq V hk u₀ u₁ := by unfold J1SqRep; rfl

/-- Constant `J₂² = I₁² + 1/2 ∫ V |∇u₀|² + C_ε ‖V'‖_∞ J₀²` bounding `1/2 ‖Δu(t)‖²`. -/
def J2Sq : ℝ := I1Sq hk u₀ u₁ +
  (1 / 2) * (∫ x : ℝ, V x * (wkpIterDeriv1D 1 k (by omega) u₀ x) ^ 2) +
  cEps (epsChoice V) * realSupNorm (deriv V) * J0Sq V hk u₀ u₁

theorem J2Sq_def : J2Sq V hk u₀ u₁ = I1Sq hk u₀ u₁ +
    (1 / 2) * (∫ x : ℝ, V x * (wkpIterDeriv1D 1 k (by omega) u₀ x) ^ 2) +
    cEps (epsChoice V) * realSupNorm (deriv V) * J0Sq V hk u₀ u₁ := by unfold J2Sq; rfl

/-- Identity `J2Sq = K0Sq`. -/
theorem j2Sq_eq_k0Sq : J2Sq V hk u₀ u₁ = K0Sq V hk u₀ u₁ := by rw [J2Sq_def, K0Sq_def]

/-- Signed constant `C₀ = (∇u₁, ∇u₀) + (Δu₁, Δu₀) + 1/2 ‖∇u₀‖²`. -/
def C0Signed : ℝ := inner ℝ (wkpIterDeriv1D 1 k (by omega) u₁) (wkpIterDeriv1D 1 k (by omega) u₀) +
  inner ℝ (wkpIterDeriv1D 2 k hk u₁) (wkpIterDeriv1D 2 k hk u₀) +
  (1 / 2) * ‖wkpIterDeriv1D 1 k (by omega) u₀‖ ^ 2

theorem C0Signed_def : C0Signed hk u₀ u₁ =
    inner ℝ (wkpIterDeriv1D 1 k (by omega) u₁) (wkpIterDeriv1D 1 k (by omega) u₀) +
      inner ℝ (wkpIterDeriv1D 2 k hk u₁) (wkpIterDeriv1D 2 k hk u₀) +
      (1 / 2) * ‖wkpIterDeriv1D 1 k (by omega) u₀‖ ^ 2 := by unfold C0Signed; rfl

end Order2Constants

section Order3Constants
variable (V : ℝ → ℝ) {k : ℕ} (hk : 3 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k)

/-- Initial third-order energy `E₂(0) = 1/2 (‖Δu₁‖² + ‖Δu₁'‖² + ‖Δu₀'‖²)`. -/
def E2Init : ℝ := (1 / 2) * (‖wkpIterDeriv1D 2 k (by omega) u₁‖ ^ 2 +
  ‖wkpIterDeriv1D 3 k hk u₁‖ ^ 2 + ‖wkpIterDeriv1D 3 k hk u₀‖ ^ 2)

theorem E2Init_def : E2Init hk u₀ u₁ = (1 / 2) * (‖wkpIterDeriv1D 2 k (by omega) u₁‖ ^ 2 +
    ‖wkpIterDeriv1D 3 k hk u₁‖ ^ 2 + ‖wkpIterDeriv1D 3 k hk u₀‖ ^ 2) := by unfold E2Init; rfl

/-- Repaired third-order dissipation constant (`δ = 1/4`, `C_δ = 1`). -/
def L0SqRep : ℝ := E2Init hk u₀ u₁ + realSupNorm (iteratedDeriv 2 V) ^ 2 * J0Sq V (by omega) u₀ u₁ +
  4 * realSupNorm (deriv V) ^ 2 * K1Sq V (by omega) u₀ u₁ +
  (1 / 2) * ∫ x : ℝ, V x * (wkpIterDeriv1D 2 k (by omega) u₀ x) ^ 2

theorem L0SqRep_def : L0SqRep V hk u₀ u₁ = E2Init hk u₀ u₁ +
    realSupNorm (iteratedDeriv 2 V) ^ 2 * J0Sq V (by omega) u₀ u₁ +
    4 * realSupNorm (deriv V) ^ 2 * K1Sq V (by omega) u₀ u₁ +
    (1 / 2) * ∫ x : ℝ, V x * (wkpIterDeriv1D 2 k (by omega) u₀ x) ^ 2 := by
  unfold L0SqRep; rfl

/-- Repaired constant bounding `∫₀ᵗ ‖Δu‖² ds`. -/
def L1SqRep : ℝ := 2 * (C0Signed (by omega) u₀ u₁ + totalEnergy V (by omega) u₀ u₁ +
  2 * L0SqRep V hk u₀ u₁ + K2Sq V (by omega) u₀ u₁ +
  (1 / 2) * realSupNorm V ^ 2 * J0Sq V (by omega) u₀ u₁ + I1Sq (by omega) u₀ u₁ +
  (1 / 2) * realSupNorm V * (J0Sq V (by omega) u₀ u₁ + 2 * L0SqRep V hk u₀ u₁))

theorem L1SqRep_def : L1SqRep V hk u₀ u₁ = 2 * (C0Signed (by omega) u₀ u₁ +
    totalEnergy V (by omega) u₀ u₁ + 2 * L0SqRep V hk u₀ u₁ + K2Sq V (by omega) u₀ u₁ +
    (1 / 2) * realSupNorm V ^ 2 * J0Sq V (by omega) u₀ u₁ + I1Sq (by omega) u₀ u₁ +
    (1 / 2) * realSupNorm V * (J0Sq V (by omega) u₀ u₁ + 2 * L0SqRep V hk u₀ u₁)) := by
  unfold L1SqRep; rfl

/-- Repaired constant `C₂² = K₂² + L₀² + L₁²` bounding `∫₀ᵗ E*(s) ds`. -/
def C2SqRep : ℝ := K2Sq V (by omega) u₀ u₁ + L0SqRep V hk u₀ u₁ + L1SqRep V hk u₀ u₁

theorem C2SqRep_def : C2SqRep V hk u₀ u₁ =
    K2Sq V (by omega) u₀ u₁ + L0SqRep V hk u₀ u₁ + L1SqRep V hk u₀ u₁ := by
  unfold C2SqRep; rfl

/-- Repaired constant `E₀²` for the weighted gradient and potential estimates. -/
def E0SqRep : ℝ := K0FastSigned (by omega) u₀ u₁ + 3 * C1SqRep V (by omega) u₀ u₁ +
  J1SqRep V (by omega) u₀ u₁ + 2 * I1Sq (by omega) u₀ u₁ +
  (∫ x : ℝ, V x * (wkpIterDeriv1D 1 k (by omega) u₀ x) ^ 2) +
  realSupNorm V * K1Sq V (by omega) u₀ u₁ + K3SqRep V (by omega) u₀ u₁

theorem E0SqRep_def : E0SqRep V hk u₀ u₁ =
    K0FastSigned (by omega) u₀ u₁ + 3 * C1SqRep V (by omega) u₀ u₁ +
      J1SqRep V (by omega) u₀ u₁ + 2 * I1Sq (by omega) u₀ u₁ +
      (∫ x : ℝ, V x * (wkpIterDeriv1D 1 k (by omega) u₀ x) ^ 2) +
      realSupNorm V * K1Sq V (by omega) u₀ u₁ + K3SqRep V (by omega) u₀ u₁ := by
  unfold E0SqRep; rfl

end Order3Constants

/-! ### 3. Nonnegativity and Polynomial Upper Bounds -/

private lemma inner_le_half_sum_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) : inner ℝ a b ≤ (1 / 2) * ‖a‖ ^ 2 + (1 / 2) * ‖b‖ ^ 2 := by
  have h1 := real_inner_le_norm a b; nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma totalEnergy_add_I0Signed_nonneg {V : ℝ → ℝ} (hV : ∀ x : ℝ, 0 ≤ V x)
    {k : ℕ} (hk : 2 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    0 ≤ I0Signed (by omega) u₀ u₁ + totalEnergy V (by omega) u₀ u₁ := by
  rw [I0Signed_def, totalEnergy_def]
  have h1 : 0 ≤ (1 / 2) * ‖wkpValue1D k u₀ + wkpValue1D k u₁‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2) * ‖wkpIterDeriv1D 1 k (by omega) u₀ +
      wkpIterDeriv1D 1 k (by omega) u₁‖ ^ 2 := by positivity
  have h3 : 0 ≤ ∫ x : ℝ, V x * (wkpValue1D k u₀ x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hV x) (sq_nonneg _)
  rw [norm_add_sq_real] at h1 h2; linarith

private lemma C0Signed_add_I1Sq_nonneg {k : ℕ} (hk : 2 ≤ k)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) : 0 ≤ C0Signed hk u₀ u₁ + I1Sq hk u₀ u₁ := by
  rw [C0Signed_def, I1Sq_def]
  have h1 : 0 ≤ (1 / 2) * ‖wkpIterDeriv1D 1 k (by omega) u₁ +
      wkpIterDeriv1D 1 k (by omega) u₀‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2) * ‖wkpIterDeriv1D 2 k hk u₁ + wkpIterDeriv1D 2 k hk u₀‖ ^ 2 := by
    positivity
  rw [norm_add_sq_real] at h1 h2; linarith

/-- Nonnegativity of `J0Sq`. -/
theorem J0Sq_nonneg (V : ℝ → ℝ) {k : ℕ} (hk : 2 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    0 ≤ J0Sq V hk u₀ u₁ := by
  rw [J0Sq_def]; have h := weightedL2NormSq_nonneg V hk u₀ u₁; positivity

/-- Nonnegativity of `I1Sq`. -/
theorem I1Sq_nonneg {k : ℕ} (hk : 2 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    0 ≤ I1Sq hk u₀ u₁ := by rw [I1Sq_def]; positivity

/-- Nonnegativity of `E2Init`. -/
theorem E2Init_nonneg {k : ℕ} (hk : 3 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    0 ≤ E2Init hk u₀ u₁ := by rw [E2Init_def]; positivity

section Nonneg2
variable {V : ℝ → ℝ} (hV : ∀ x : ℝ, 0 ≤ V x) {k : ℕ} (hk : 2 ≤ k)
  (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k)
include hV

/-- Nonnegativity of `K0Sq`. -/
theorem K0Sq_nonneg : 0 ≤ K0Sq V hk u₀ u₁ := by
  rw [K0Sq_def]
  have hint : 0 ≤ ∫ x : ℝ, V x * (wkpIterDeriv1D 1 k (by omega) u₀ x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hV x) (sq_nonneg _)
  have h3 := mul_nonneg (mul_nonneg (cEps_pos (epsChoice_pos V)).le (realSupNorm_nonneg (deriv V)))
    (J0Sq_nonneg V hk u₀ u₁)
  linarith [I1Sq_nonneg hk u₀ u₁]

/-- Nonnegativity of `J2Sq`. -/
theorem J2Sq_nonneg : 0 ≤ J2Sq V hk u₀ u₁ := K0Sq_nonneg hV hk u₀ u₁

/-- Nonnegativity of `K1Sq`. -/
theorem K1Sq_nonneg : 0 ≤ K1Sq V hk u₀ u₁ := by
  rw [K1Sq_def]
  have hden : 0 < 1 - epsChoice V * realSupNorm (deriv V) := by
    linarith [one_sub_epsChoice_mul_gt_half V]
  have hint : 0 ≤ ∫ x : ℝ, V x * (wkpIterDeriv1D 1 k (by omega) u₀ x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hV x) (sq_nonneg _)
  exact add_nonneg (add_nonneg (totalEnergy_add_I0Signed_nonneg hV hk u₀ u₁)
      (mul_nonneg (inv_nonneg.mpr hden.le) (add_nonneg (I1Sq_nonneg hk u₀ u₁) hint)))
    (mul_nonneg (div_nonneg (mul_nonneg (cEps_pos (epsChoice_pos V)).le
      (realSupNorm_nonneg (deriv V))) hden.le) (J0Sq_nonneg V hk u₀ u₁))

/-- Nonnegativity of `K2Sq`. -/
theorem K2Sq_nonneg : 0 ≤ K2Sq V hk u₀ u₁ := by
  rw [K2Sq_def]; exact div_nonneg (K0Sq_nonneg hV hk u₀ u₁)
    (by linarith [one_sub_epsChoice_mul_gt_half V] : 0 ≤ 1 - epsChoice V * realSupNorm (deriv V))

/-- Nonnegativity of `C1SqRep`. -/
theorem C1SqRep_nonneg : 0 ≤ C1SqRep V hk u₀ u₁ := by
  rw [C1SqRep_def]; nlinarith [totalEnergy_nonneg hV (by omega : 1 ≤ k) u₀ u₁,
    realSupNorm_nonneg V, J0Sq_nonneg V hk u₀ u₁, K2Sq_nonneg hV hk u₀ u₁, K1Sq_nonneg hV hk u₀ u₁]

/-- Nonnegativity of `K3SqRep`. -/
theorem K3SqRep_nonneg : 0 ≤ K3SqRep V hk u₀ u₁ := C1SqRep_nonneg hV hk u₀ u₁

/-- Nonnegativity of `J1SqRep`. -/
theorem J1SqRep_nonneg : 0 ≤ J1SqRep V hk u₀ u₁ :=
  add_nonneg (totalEnergy_nonneg hV (by omega) u₀ u₁) (J0Sq_nonneg V hk u₀ u₁)

end Nonneg2

section Nonneg3
variable {V : ℝ → ℝ} (hV : ∀ x : ℝ, 0 ≤ V x) {k : ℕ} (hk : 3 ≤ k)
  (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k)
include hV

/-- Nonnegativity of `L0SqRep`. -/
theorem L0SqRep_nonneg : 0 ≤ L0SqRep V hk u₀ u₁ := by
  rw [L0SqRep_def]
  have hint : 0 ≤ ∫ x : ℝ, V x * (wkpIterDeriv1D 2 k (by omega) u₀ x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hV x) (sq_nonneg _)
  exact add_nonneg (add_nonneg (add_nonneg (E2Init_nonneg hk u₀ u₁)
    (mul_nonneg (sq_nonneg _) (J0Sq_nonneg V (by omega) u₀ u₁)))
    (mul_nonneg (by positivity) (K1Sq_nonneg hV (by omega) u₀ u₁))) (by linarith)

/-- Nonnegativity of `L1SqRep`. -/
theorem L1SqRep_nonneg : 0 ≤ L1SqRep V hk u₀ u₁ := by
  rw [L1SqRep_def]; nlinarith [C0Signed_add_I1Sq_nonneg (by omega : 2 ≤ k) u₀ u₁,
    totalEnergy_nonneg hV (by omega : 1 ≤ k) u₀ u₁, L0SqRep_nonneg hV hk u₀ u₁,
    K2Sq_nonneg hV (by omega : 2 ≤ k) u₀ u₁, J0Sq_nonneg V (by omega : 2 ≤ k) u₀ u₁,
    realSupNorm_nonneg V]

/-- Nonnegativity of `C2SqRep`. -/
theorem C2SqRep_nonneg : 0 ≤ C2SqRep V hk u₀ u₁ :=
  add_nonneg (add_nonneg (K2Sq_nonneg hV (by omega) u₀ u₁) (L0SqRep_nonneg hV hk u₀ u₁))
    (L1SqRep_nonneg hV hk u₀ u₁)

/-- Nonnegativity of `E0SqRep`. -/
theorem E0SqRep_nonneg : 0 ≤ E0SqRep V hk u₀ u₁ := by
  rw [E0SqRep_def, K0FastSigned_def]
  have h1 : 0 ≤ (1 / 2) * ‖wkpValue1D k u₁ + wkpValue1D k u₀‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2) * ‖wkpIterDeriv1D 1 k (by omega) u₁ +
      wkpIterDeriv1D 1 k (by omega) u₀‖ ^ 2 := by positivity
  rw [norm_add_sq_real] at h1 h2
  have hint0 : 0 ≤ ∫ x : ℝ, V x * (wkpValue1D k u₀ x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hV x) (sq_nonneg _)
  have hE : (1 / 2) * ‖wkpValue1D k u₁‖ ^ 2 + (1 / 2) * ‖wkpIterDeriv1D 1 k (by omega) u₁‖ ^ 2 +
      (1 / 2) * ‖wkpIterDeriv1D 1 k (by omega) u₀‖ ^ 2 ≤ totalEnergy V (by omega) u₀ u₁ := by
    rw [totalEnergy_def]; linarith
  have hJ0 : (1 / 2) * ‖wkpValue1D k u₀‖ ^ 2 +
      (1 / 2) * ‖wkpIterDeriv1D 1 k (by omega) u₀‖ ^ 2 ≤ J0Sq V (by omega) u₀ u₁ := by
    rw [J0Sq_def]; linarith [weightedL2NormSq_nonneg V (by omega : 2 ≤ k) u₀ u₁]
  have hint1 : 0 ≤ ∫ x : ℝ, V x * (wkpIterDeriv1D 1 k (by omega) u₀ x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hV x) (sq_nonneg _)
  have hJ1 : totalEnergy V (by omega) u₀ u₁ + J0Sq V (by omega) u₀ u₁ =
      J1SqRep V (by omega) u₀ u₁ := (J1SqRep_def V (by omega) u₀ u₁).symm
  nlinarith [C1SqRep_nonneg hV (by omega : 2 ≤ k) u₀ u₁, I1Sq_nonneg (by omega : 2 ≤ k) u₀ u₁,
    K1Sq_nonneg hV (by omega : 2 ≤ k) u₀ u₁, K3SqRep_nonneg hV (by omega : 2 ≤ k) u₀ u₁,
    J1SqRep_nonneg hV (by omega : 2 ≤ k) u₀ u₁, realSupNorm_nonneg V]

end Nonneg3

private lemma norm_iterDeriv_sq_le {j k : ℕ} (hjk : j ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) : ‖wkpIterDeriv1D j k hjk u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_wkpIterDeriv1D_le j k hjk u) 2

private lemma integral_V_iterDeriv_sq_le {V : ℝ → ℝ} (hV : IsBC V) {j k : ℕ} (hjk : j ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ∫ x : ℝ, V x * (wkpIterDeriv1D j k hjk u x) ^ 2 ≤ realSupNorm V * ‖u‖ ^ 2 :=
  (integral_mul_sq_le_realSupNorm hV _).trans
    (mul_le_mul_of_nonneg_left (norm_iterDeriv_sq_le hjk u) (realSupNorm_nonneg V))

private lemma norm_d1_sq_add_d2_sq_le {k : ℕ} (hk : 2 ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖wkpIterDeriv1D 1 k (by omega) u‖ ^ 2 + ‖wkpIterDeriv1D 2 k hk u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_wkp_eq_sum_iterDeriv1D k u]
  let i1 : Fin (k + 1) := ⟨1, Nat.succ_lt_succ (by omega)⟩
  let i2 : Fin (k + 1) := ⟨2, Nat.succ_lt_succ hk⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i1, i2} : Finset (Fin (k + 1))))
    (f := fun j : Fin (k + 1) ↦ ‖wkpIterDeriv1D j.1 k (Nat.lt_succ_iff.mp j.2) u‖ ^ 2)
    (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_pair (by simp [i1, i2])] at hsum; simpa [i1, i2] using hsum

private lemma inv_eps_mul_le (V : ℝ → ℝ) {A B : ℝ} (hB : 0 ≤ B) (hAB : A ≤ B) :
    (1 - epsChoice V * realSupNorm (deriv V))⁻¹ * A ≤ 2 * B := by
  have hc0 : 0 ≤ (1 - epsChoice V * realSupNorm (deriv V))⁻¹ :=
    inv_nonneg.mpr (by linarith [one_sub_epsChoice_mul_gt_half V])
  have hc2 := inv_one_sub_epsChoice_mul_le_two V; nlinarith

private lemma cEps_mul_inv_eps_le (V : ℝ → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    (cEps (epsChoice V) * realSupNorm (deriv V) / (1 - epsChoice V * realSupNorm (deriv V))) * A ≤
      2 * (1 + realSupNorm (deriv V)) ^ 2 * B := by
  rw [div_eq_mul_inv]
  have hden : 0 ≤ (1 - epsChoice V * realSupNorm (deriv V))⁻¹ :=
    inv_nonneg.mpr (by linarith [one_sub_epsChoice_mul_gt_half V])
  have hcf : cEps (epsChoice V) * realSupNorm (deriv V) *
      (1 - epsChoice V * realSupNorm (deriv V))⁻¹ ≤ 2 * (1 + realSupNorm (deriv V)) ^ 2 := by
    calc _ ≤ (1 + realSupNorm (deriv V)) ^ 2 * 2 :=
          mul_le_mul (cEps_epsChoice_mul_le V) (inv_one_sub_epsChoice_mul_le_two V) hden
            (by positivity)
      _ = _ := by ring
  exact mul_le_mul hcf hAB hA (by positivity)

/-- Upper bound on `I0Signed` in terms of `‖u₀‖² + ‖u₁‖²`. -/
theorem I0Signed_le {k : ℕ} (hk : 1 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    I0Signed hk u₀ u₁ ≤ ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 := by
  rw [I0Signed_def]; linarith [inner_le_half_sum_sq (wkpValue1D k u₀) (wkpValue1D k u₁),
    inner_le_half_sum_sq (wkpIterDeriv1D 1 k hk u₀) (wkpIterDeriv1D 1 k hk u₁),
    norm_value_sq_add_deriv_sq_le hk u₀, norm_value_sq_add_deriv_sq_le hk u₁,
    sq_nonneg ‖wkpIterDeriv1D 1 k hk u₀‖, sq_nonneg ‖wkpValue1D k u₀‖,
    sq_nonneg ‖wkpValue1D k u₁‖, sq_nonneg ‖wkpIterDeriv1D 1 k hk u₁‖]

/-- Upper bound on `J0Sq`. -/
theorem J0Sq_le (V : ℝ → ℝ) {k : ℕ} (hk : 2 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    J0Sq V hk u₀ u₁ ≤ ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V hk u₀ u₁ := by
  rw [J0Sq_def]; have h01 := norm_value_sq_add_deriv_sq_le (by omega : 1 ≤ k) u₀
  linarith [sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖, weightedL2NormSq_nonneg V hk u₀ u₁]

/-- Upper bound on `I1Sq`. -/
theorem I1Sq_le {k : ℕ} (hk : 2 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    I1Sq hk u₀ u₁ ≤ ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 := by
  rw [I1Sq_def]; linarith [norm_d1_sq_add_d2_sq_le hk u₁, norm_iterDeriv_sq_le hk u₀,
    sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖]

/-- Upper bound on `C0Signed`. -/
theorem C0Signed_le {k : ℕ} (hk : 2 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    C0Signed hk u₀ u₁ ≤ ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 := by
  rw [C0Signed_def]; linarith [inner_le_half_sum_sq (wkpIterDeriv1D 1 k (by omega) u₁)
      (wkpIterDeriv1D 1 k (by omega) u₀),
    inner_le_half_sum_sq (wkpIterDeriv1D 2 k hk u₁) (wkpIterDeriv1D 2 k hk u₀),
    norm_d1_sq_add_d2_sq_le hk u₀, norm_d1_sq_add_d2_sq_le hk u₁,
    sq_nonneg ‖wkpIterDeriv1D 2 k hk u₀‖, sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖]

/-- Upper bound on `E2Init`. -/
theorem E2Init_le {k : ℕ} (hk : 3 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    E2Init hk u₀ u₁ ≤ ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 := by
  rw [E2Init_def]; linarith [norm_iterDeriv_sq_le (by omega : 2 ≤ k) u₁,
    norm_iterDeriv_sq_le hk u₁, norm_iterDeriv_sq_le hk u₀, sq_nonneg ‖u₀‖]

section Bounds2
variable {V : ℝ → ℝ} (hV : IsBC V) {k : ℕ} (hk : 2 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k)
include hV

/-- Polynomial upper bound on `K0Sq`. -/
theorem K0Sq_le : K0Sq V hk u₀ u₁ ≤ (1 + realSupNorm V + (1 + realSupNorm (deriv V)) ^ 2) *
    (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V hk u₀ u₁) := by
  rw [K0Sq_def]; have hc := mul_le_mul (cEps_epsChoice_mul_le V) (J0Sq_le V hk u₀ u₁)
    (J0Sq_nonneg V hk u₀ u₁) (by positivity)
  nlinarith [I1Sq_le hk u₀ u₁, integral_V_iterDeriv_sq_le hV (by omega : 1 ≤ k) u₀,
    weightedL2NormSq_nonneg V hk u₀ u₁, realSupNorm_nonneg V, sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖]

/-- Polynomial upper bound on `J2Sq`. -/
theorem J2Sq_le : J2Sq V hk u₀ u₁ ≤ (1 + realSupNorm V + (1 + realSupNorm (deriv V)) ^ 2) *
    (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V hk u₀ u₁) := by
  rw [j2Sq_eq_k0Sq]; exact K0Sq_le hV hk u₀ u₁

/-- Polynomial upper bound on `K1Sq`. -/
theorem K1Sq_le : K1Sq V hk u₀ u₁ ≤ (4 + 3 * realSupNorm V + 2 * (1 + realSupNorm (deriv V)) ^ 2) *
    (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V hk u₀ u₁) := by
  rw [K1Sq_def]; have hW := weightedL2NormSq_nonneg V hk u₀ u₁; have hM0 := realSupNorm_nonneg V
  have hQ : 0 ≤ ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V hk u₀ u₁ := by
    have := sq_nonneg ‖u₀‖; have := sq_nonneg ‖u₁‖; linarith
  have ht3 := inv_eps_mul_le V (mul_nonneg (by positivity) hQ) (show
    I1Sq hk u₀ u₁ + ∫ x : ℝ, V x * (wkpIterDeriv1D 1 k (by omega) u₀ x) ^ 2 ≤
      (1 + realSupNorm V) * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V hk u₀ u₁) by
    nlinarith [I1Sq_le hk u₀ u₁, integral_V_iterDeriv_sq_le hV (by omega : 1 ≤ k) u₀,
      sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖])
  have ht4 := cEps_mul_inv_eps_le V (J0Sq_nonneg V hk u₀ u₁) (J0Sq_le V hk u₀ u₁)
  nlinarith [I0Signed_le (by omega : 1 ≤ k) u₀ u₁,
    totalEnergy_le hV (by omega : 1 ≤ k) u₀ u₁, sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖]

/-- Polynomial upper bound on `K2Sq`. -/
theorem K2Sq_le : K2Sq V hk u₀ u₁ ≤ 2 * (1 + realSupNorm V + (1 + realSupNorm (deriv V)) ^ 2) *
    (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V hk u₀ u₁) := by
  rw [K2Sq_def, div_eq_mul_inv, mul_comm]; have hW := weightedL2NormSq_nonneg V hk u₀ u₁
  have hM0 := realSupNorm_nonneg V
  have hQ : 0 ≤ ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V hk u₀ u₁ := by
    have := sq_nonneg ‖u₀‖; have := sq_nonneg ‖u₁‖; linarith
  simpa only [mul_assoc] using
    inv_eps_mul_le V (mul_nonneg (by positivity) hQ) (K0Sq_le hV hk u₀ u₁)

/-- Polynomial upper bound on `C1SqRep`. -/
theorem C1SqRep_le : C1SqRep V hk u₀ u₁ ≤
    (7 + 7 * realSupNorm V + 4 * (1 + realSupNorm (deriv V)) ^ 2) *
      (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V hk u₀ u₁) := by
  rw [C1SqRep_def]; have hW := weightedL2NormSq_nonneg V hk u₀ u₁; have hM0 := realSupNorm_nonneg V
  have hMJ := mul_le_mul_of_nonneg_left (J0Sq_le V hk u₀ u₁) hM0
  nlinarith [totalEnergy_le hV (by omega : 1 ≤ k) u₀ u₁, K2Sq_le hV hk u₀ u₁,
    K1Sq_le hV hk u₀ u₁, sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖]

/-- Polynomial upper bound on `K3SqRep`. -/
theorem K3SqRep_le : K3SqRep V hk u₀ u₁ ≤
    (7 + 7 * realSupNorm V + 4 * (1 + realSupNorm (deriv V)) ^ 2) *
      (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V hk u₀ u₁) := by
  rw [k3SqRep_eq_c1SqRep]; exact C1SqRep_le hV hk u₀ u₁

/-- Polynomial upper bound on `J1SqRep`. -/
theorem J1SqRep_le : J1SqRep V hk u₀ u₁ ≤
    (2 + realSupNorm V) * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V hk u₀ u₁) := by
  rw [J1SqRep_def]; have hW := weightedL2NormSq_nonneg V hk u₀ u₁; have hM0 := realSupNorm_nonneg V
  nlinarith [totalEnergy_le hV (by omega : 1 ≤ k) u₀ u₁, J0Sq_le V hk u₀ u₁,
    sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖]

end Bounds2

section Bounds3
variable {V : ℝ → ℝ} (hV : IsBC V) {k : ℕ} (hk : 3 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k)
include hV

/-- Polynomial upper bound on `L0SqRep`. -/
theorem L0SqRep_le : L0SqRep V hk u₀ u₁ ≤
    (1 + realSupNorm V + realSupNorm (iteratedDeriv 2 V) ^ 2 + 4 * realSupNorm (deriv V) ^ 2 *
        (4 + 3 * realSupNorm V + 2 * (1 + realSupNorm (deriv V)) ^ 2)) *
      (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁) := by
  rw [L0SqRep_def]
  have h1 := mul_le_mul_of_nonneg_left (J0Sq_le V (by omega : 2 ≤ k) u₀ u₁)
    (sq_nonneg (realSupNorm (iteratedDeriv 2 V)))
  have h2 := mul_le_mul_of_nonneg_left (K1Sq_le hV (by omega : 2 ≤ k) u₀ u₁)
    (by positivity : 0 ≤ 4 * realSupNorm (deriv V) ^ 2)
  nlinarith [E2Init_le hk u₀ u₁, integral_V_iterDeriv_sq_le hV (by omega : 2 ≤ k) u₀,
    weightedL2NormSq_nonneg V (by omega : 2 ≤ k) u₀ u₁, realSupNorm_nonneg V,
    sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖]

/-- Polynomial upper bound on `L1SqRep`. -/
theorem L1SqRep_le : L1SqRep V hk u₀ u₁ ≤ 2 * (3 + 2 * realSupNorm V + 1 / 2 * realSupNorm V ^ 2 +
      2 * (1 + realSupNorm V + (1 + realSupNorm (deriv V)) ^ 2) +
      (2 + realSupNorm V) * (1 + realSupNorm V + realSupNorm (iteratedDeriv 2 V) ^ 2 +
        4 * realSupNorm (deriv V) ^ 2 *
          (4 + 3 * realSupNorm V + 2 * (1 + realSupNorm (deriv V)) ^ 2))) *
      (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁) := by
  rw [L1SqRep_def]
  let Q := ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁
  let pL0 := 1 + realSupNorm V + realSupNorm (iteratedDeriv 2 V) ^ 2 +
    4 * realSupNorm (deriv V) ^ 2 * (4 + 3 * realSupNorm V + 2 * (1 + realSupNorm (deriv V)) ^ 2)
  have hL0 : L0SqRep V hk u₀ u₁ ≤ pL0 * Q := L0SqRep_le hV hk u₀ u₁
  have hJ0 : J0Sq V (by omega) u₀ u₁ ≤ Q := J0Sq_le V (by omega : 2 ≤ k) u₀ u₁
  have hW := weightedL2NormSq_nonneg V (by omega : 2 ≤ k) u₀ u₁; have hM0 := realSupNorm_nonneg V
  have ht1 := mul_le_mul_of_nonneg_left hJ0 (by positivity : 0 ≤ 1 / 2 * realSupNorm V ^ 2)
  have ht2 := mul_le_mul_of_nonneg_left (by linarith :
    J0Sq V (by omega) u₀ u₁ + 2 * L0SqRep V hk u₀ u₁ ≤ (1 + 2 * pL0) * Q)
    (by positivity : 0 ≤ 1 / 2 * realSupNorm V)
  have hC0 := C0Signed_le (by omega : 2 ≤ k) u₀ u₁
  have hE := totalEnergy_le hV (by omega : 1 ≤ k) u₀ u₁
  have hK2 := K2Sq_le hV (by omega : 2 ≤ k) u₀ u₁; have hI1 := I1Sq_le (by omega : 2 ≤ k) u₀ u₁
  have h0 : 0 ≤ ‖u₀‖ ^ 2 := sq_nonneg _; have h1 : 0 ≤ ‖u₁‖ ^ 2 := sq_nonneg _
  have hQ : 0 ≤ Q := by linarith
  calc _ ≤ 2 * (Q + (1 / 2) * (1 + realSupNorm V) * Q + 2 * (pL0 * Q) +
        2 * (1 + realSupNorm V + (1 + realSupNorm (deriv V)) ^ 2) * Q +
        (1 / 2) * realSupNorm V ^ 2 * Q + Q +
        (1 / 2) * realSupNorm V * ((1 + 2 * pL0) * Q)) := by nlinarith
    _ ≤ 2 * (3 + 2 * realSupNorm V + 1 / 2 * realSupNorm V ^ 2 +
        2 * (1 + realSupNorm V + (1 + realSupNorm (deriv V)) ^ 2) +
        (2 + realSupNorm V) * pL0) * Q := by
      have hm : (1 + (1 / 2) * (1 + realSupNorm V) + 1 + (1 / 2) * realSupNorm V) * Q ≤
          (3 + 2 * realSupNorm V) * Q := mul_le_mul_of_nonneg_right (by linarith) hQ
      linarith

/-- Polynomial upper bound on `C2SqRep`. -/
theorem C2SqRep_le : C2SqRep V hk u₀ u₁ ≤
    (2 * (1 + realSupNorm V + (1 + realSupNorm (deriv V)) ^ 2) +
      (1 + realSupNorm V + realSupNorm (iteratedDeriv 2 V) ^ 2 +
        4 * realSupNorm (deriv V) ^ 2 *
          (4 + 3 * realSupNorm V + 2 * (1 + realSupNorm (deriv V)) ^ 2)) +
      2 * (3 + 2 * realSupNorm V + 1 / 2 * realSupNorm V ^ 2 +
        2 * (1 + realSupNorm V + (1 + realSupNorm (deriv V)) ^ 2) +
        (2 + realSupNorm V) * (1 + realSupNorm V + realSupNorm (iteratedDeriv 2 V) ^ 2 +
          4 * realSupNorm (deriv V) ^ 2 *
            (4 + 3 * realSupNorm V + 2 * (1 + realSupNorm (deriv V)) ^ 2)))) *
      (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁) := by
  rw [C2SqRep_def]
  linarith [K2Sq_le hV (by omega : 2 ≤ k) u₀ u₁, L0SqRep_le hV hk u₀ u₁, L1SqRep_le hV hk u₀ u₁]

/-- Polynomial upper bound on `E0SqRep`. -/
theorem E0SqRep_le : E0SqRep V hk u₀ u₁ ≤ (33 + 34 * realSupNorm V + 3 * realSupNorm V ^ 2 +
      (16 + 2 * realSupNorm V) * (1 + realSupNorm (deriv V)) ^ 2) *
      (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁) := by
  rw [E0SqRep_def, K0FastSigned_def]
  let Q := ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + weightedL2NormSq V (by omega) u₀ u₁
  let pC1 := 7 + 7 * realSupNorm V + 4 * (1 + realSupNorm (deriv V)) ^ 2
  let pK1 := 4 + 3 * realSupNorm V + 2 * (1 + realSupNorm (deriv V)) ^ 2
  have hW := weightedL2NormSq_nonneg V (by omega : 2 ≤ k) u₀ u₁; have hM0 := realSupNorm_nonneg V
  have hQ : 0 ≤ Q := by have := sq_nonneg ‖u₀‖; have := sq_nonneg ‖u₁‖; linarith
  have hMK1 : realSupNorm V * K1Sq V (by omega) u₀ u₁ ≤ realSupNorm V * (pK1 * Q) :=
    mul_le_mul_of_nonneg_left (K1Sq_le hV (by omega : 2 ≤ k) u₀ u₁) hM0
  have hsigned : inner ℝ (wkpIterDeriv1D 1 k (by omega) u₁) (wkpIterDeriv1D 1 k (by omega) u₀) -
      (1 / 2) * ‖wkpIterDeriv1D 1 k (by omega) u₀‖ ^ 2 +
      inner ℝ (wkpValue1D k u₁) (wkpValue1D k u₀) ≤ Q := by
    linarith [inner_le_half_sum_sq (wkpIterDeriv1D 1 k (by omega) u₁)
        (wkpIterDeriv1D 1 k (by omega) u₀),
      inner_le_half_sum_sq (wkpValue1D k u₁) (wkpValue1D k u₀),
      norm_value_sq_add_deriv_sq_le (by omega : 1 ≤ k) u₀,
      norm_value_sq_add_deriv_sq_le (by omega : 1 ≤ k) u₁,
      sq_nonneg ‖wkpIterDeriv1D 1 k (by omega) u₀‖, sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖]
  have hC1 : C1SqRep V (by omega) u₀ u₁ ≤ pC1 * Q := C1SqRep_le hV (by omega : 2 ≤ k) u₀ u₁
  have hJ1 : J1SqRep V (by omega) u₀ u₁ ≤ (2 + realSupNorm V) * Q :=
    J1SqRep_le hV (by omega : 2 ≤ k) u₀ u₁
  have hI1 : I1Sq (by omega : 2 ≤ k) u₀ u₁ ≤ Q := by linarith [I1Sq_le (by omega : 2 ≤ k) u₀ u₁]
  have hint : ∫ x : ℝ, V x * (wkpIterDeriv1D 1 k (by omega) u₀ x) ^ 2 ≤ realSupNorm V * Q := by
    nlinarith [integral_V_iterDeriv_sq_le hV (by omega : 1 ≤ k) u₀, sq_nonneg ‖u₁‖]
  have hK3 : K3SqRep V (by omega) u₀ u₁ ≤ pC1 * Q := K3SqRep_le hV (by omega : 2 ≤ k) u₀ u₁
  calc _ ≤ Q + 3 * (pC1 * Q) + (2 + realSupNorm V) * Q + 2 * Q + realSupNorm V * Q +
        realSupNorm V * (pK1 * Q) + pC1 * Q := by linarith
    _ = _ := by dsimp only [Q, pC1, pK1]; ring

end Bounds3

end Papers.arxiv_2412_03091
