module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė,
   "A Comparison of Mixed Precision Iterative Refinement Approaches for Least-Squares Problems",
   arXiv:2405.18363 (v2), https://arxiv.org/abs/2405.18363v2
   (DOI: https://doi.org/10.1137/24m1664927, SIAM J. Matrix Anal. Appl., 2025). Original paper
   copyright (c) 2024-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.FloatingPoint.TriangularSolve

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Floating-Point Householder Vector Computation and Application (Higham Lemmas 19.1–19.2)

Concrete IEEE-style floating-point implementation and backward/forward error bounds for Householder
vector computation (`flHouseholderVec`) and rank-one Householder reflection application
(`flHouseholderApplyVec`), following Higham (*Accuracy and Stability of Numerical Algorithms*,
2nd ed., Chapter 19, Lemmas 19.1 and 19.2).
-/

public section

open PaperLib PaperLib.Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_18363

/-! ### 1. Floating-point square root and Higham error-constant helpers -/

section Helpers

/-- Floating-point square root `fl(√x) = √x * (1 + δ)`. -/
@[expose] noncomputable def flSqrt (x δ : ℝ) : ℝ := Real.sqrt x * (1 + δ)

theorem flSqrt_def (x δ : ℝ) : flSqrt x δ = Real.sqrt x * (1 + δ) := rfl

@[simp, grind =] theorem flSqrt_zero_pert (x : ℝ) : flSqrt x 0 = Real.sqrt x := by
  simp [flSqrt_def]

lemma norm_toLp_sq_fin {m : ℕ} (v : Fin m → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

lemma norm_toLp_le_of_mul_norm {m : ℕ} {v : Fin m → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∑ i : Fin m, (v i) ^ 2 ≤ C ^ 2) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ ≤ C := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq_fin]
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hC)

private lemma frobenius_sq_eq_sum_col_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 =
      ∑ j : Fin n, ‖(WithLp.toLp 2 (fun i ↦ M i j) : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_toLp_sq_fin]

lemma frobenius_le_of_col_le {m n : ℕ} (E A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hcol : ∀ j : Fin n,
      ‖(WithLp.toLp 2 (fun i ↦ E i j) : EuclideanSpace ℝ (Fin m))‖ ≤
        ε * ‖(WithLp.toLp 2 (fun i ↦ A i j) : EuclideanSpace ℝ (Fin m))‖) :
    Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
      ε * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := by
  rw [frobenius_sq_eq_sum_col_norm_sq E, frobenius_sq_eq_sum_col_norm_sq A,
    ← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg ε), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hcol j) 2
  simpa only [mul_pow] using h1

private lemma abs_sqrt_one_add_sub_one_le {θ : ℝ} (hθ : |θ| < 1) :
    |Real.sqrt (1 + θ) - 1| ≤ |θ| := by
  have hpos : 0 < 1 + θ := by linarith [(abs_lt.mp hθ).1]
  have hsum_pos : 1 ≤ Real.sqrt (1 + θ) + 1 := by linarith [Real.sqrt_nonneg (1 + θ)]
  have hsum_gt : 0 < Real.sqrt (1 + θ) + 1 := by linarith
  have hdiff : Real.sqrt (1 + θ) - 1 = θ / (Real.sqrt (1 + θ) + 1) := by
    rw [eq_div_iff hsum_gt.ne']
    nlinarith [Real.mul_self_sqrt hpos.le]
  rw [hdiff, abs_div, abs_of_pos hsum_gt]
  exact div_le_self (abs_nonneg θ) hsum_pos

private lemma abs_mul_one_add_sub_one_le_triGammaConst_succ {m : ℕ} {u θ δ : ℝ}
    (hu : 0 ≤ u) (hlt : ((m + 1 : ℕ) : ℝ) * u < 1)
    (hθ : |θ| ≤ FloatingPoint.triGammaConst m u) (hδ : |δ| ≤ u) :
    |(1 + θ) * (1 + δ) - 1| ≤ FloatingPoint.triGammaConst (m + 1) u := by
  have hm_lt : (m : ℝ) * u < 1 := by
    have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right this hu) hlt
  have h1m : 0 < 1 - (m : ℝ) * u := sub_pos.mpr hm_lt
  have h1m1 : 0 < 1 - ((m + 1 : ℕ) : ℝ) * u := sub_pos.mpr hlt
  have htri : |(1 + θ) * (1 + δ) - 1| ≤
      FloatingPoint.triGammaConst m u * (1 + u) + u := by
    have hsplit : (1 + θ) * (1 + δ) - 1 = θ * (1 + δ) + δ := by ring
    rw [hsplit]
    calc |θ * (1 + δ) + δ|
        ≤ |θ * (1 + δ)| + |δ| := abs_add_le _ _
      _ = |θ| * |1 + δ| + |δ| := by rw [abs_mul]
      _ ≤ FloatingPoint.triGammaConst m u * (1 + u) + u := by
          have h1d : |1 + δ| ≤ 1 + u := (abs_add_le 1 δ).trans (by simpa using hδ)
          gcongr
          exact FloatingPoint.triGammaConst_nonneg hu hm_lt
  refine htri.trans ?_
  rw [FloatingPoint.triGammaConst_eq_div, FloatingPoint.triGammaConst_eq_div]
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have h1m1' : 0 < 1 - ((m : ℝ) + 1) * u := by simpa only [hcast] using h1m1
  rw [hcast, div_mul_eq_mul_div, div_add' _ _ _ h1m.ne', div_le_div_iff₀ h1m h1m1']
  nlinarith only [sq_nonneg u, mul_nonneg (Nat.cast_nonneg m) (sq_nonneg u)]

private lemma triGammaConst_add_u_le_succ {m : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hlt : ((m + 1 : ℕ) : ℝ) * u < 1) :
    FloatingPoint.triGammaConst m u + u ≤ FloatingPoint.triGammaConst (m + 1) u := by
  have hm_lt : (m : ℝ) * u < 1 := by
    have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right this hu) hlt
  have h1m : 0 < 1 - (m : ℝ) * u := sub_pos.mpr hm_lt
  have h1m1 : 0 < 1 - ((m + 1 : ℕ) : ℝ) * u := sub_pos.mpr hlt
  rw [FloatingPoint.triGammaConst_eq_div, FloatingPoint.triGammaConst_eq_div]
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have h1m1' : 0 < 1 - ((m : ℝ) + 1) * u := by simpa only [hcast] using h1m1
  rw [hcast, div_add' _ _ _ h1m.ne', div_le_div_iff₀ h1m h1m1']
  have hdiff_id : ((m : ℝ) + 1) * u * (1 - (m : ℝ) * u) -
      ((m : ℝ) * u + u * (1 - (m : ℝ) * u)) * (1 - ((m : ℝ) + 1) * u) =
      ((m : ℝ) + 1) * u ^ 2 + (m : ℝ) * (1 - ((m : ℝ) + 1) * u) * u ^ 2 := by ring
  have hdiff_nn : 0 ≤ ((m : ℝ) + 1) * u ^ 2 + (m : ℝ) * (1 - ((m : ℝ) + 1) * u) * u ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (sq_nonneg u))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) h1m1'.le) (sq_nonneg u))
  linarith only [hdiff_id, hdiff_nn]

lemma one_add_pow_sub_one_le_gammaTilde {m n : ℕ} {c u : ℝ}
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hlt : c * ((m * n : ℕ) : ℝ) * u < 1) :
    (1 + c * (m : ℝ) * u) ^ n - 1 ≤ FloatingPoint.gammaTilde c (m * n) u := by
  have hcm_nonneg : 0 ≤ c * (m : ℝ) * u := by positivity
  have hn_lt : (n : ℝ) * (c * (m : ℝ) * u) < 1 := by
    simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hlt
  have htri := FloatingPoint.one_add_pow_sub_one_le_triGammaConst hcm_nonneg hn_lt
  rw [FloatingPoint.triGammaConst_eq_div] at htri
  rw [FloatingPoint.gammaTilde_def]
  simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using htri

private lemma sqrt_flDot_self_props {m : ℕ} (x : Fin (m + 1) → ℝ) (δ η : Fin (m + 1) → ℝ)
    (δSqrt : ℝ) {u : ℝ} (hu : 0 ≤ u) (hlt : ((m + 2 : ℕ) : ℝ) * u ≤ 1 / 8)
    (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) (hδs : |δSqrt| ≤ u) :
    let s_sq := FloatingPoint.flDot x x δ η
    let σ_hat := flSqrt s_sq δSqrt
    let nx := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m + 1)))‖
    0 ≤ s_sq ∧ 0 ≤ σ_hat ∧ (s_sq = 0 ↔ x = 0) ∧ (σ_hat = 0 ↔ x = 0) ∧
      |σ_hat - nx| ≤ FloatingPoint.triGammaConst (m + 2) u * nx := by
  intro s_sq σ_hat nx
  have hm1_le8 : ((m + 1 : ℕ) : ℝ) * u ≤ 1 / 8 := by
    have : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact (mul_le_mul_of_nonneg_right this hu).trans hlt
  have hm1_lt : ((m + 1 : ℕ) : ℝ) * u < 1 := by linarith
  have hm2_lt : ((m + 2 : ℕ) : ℝ) * u < 1 := by linarith
  have hγ1_le : FloatingPoint.triGammaConst (m + 1) u ≤ 1 / 4 := by
    have := FloatingPoint.triGammaConst_le_two_mul hu (by linarith : ((m + 1 : ℕ) : ℝ) * u ≤ 1 / 2)
    linarith
  have hdot := FloatingPoint.abs_dot_sub_flDot_le_norm
    (WithLp.toLp 2 x) (WithLp.toLp 2 x) δ η hu hδ hη
  have hpow : (1 + u) ^ (m + 1) - 1 ≤ FloatingPoint.triGammaConst (m + 1) u :=
    FloatingPoint.one_add_pow_sub_one_le_triGammaConst hu hm1_lt
  have hdot_sq : |nx ^ 2 - s_sq| ≤ FloatingPoint.triGammaConst (m + 1) u * nx ^ 2 := by
    have hsum_eq : ∑ i : Fin (m + 1), x i * x i = nx ^ 2 := by
      simpa [nx, pow_two] using (norm_toLp_sq_fin x).symm
    have h1 : |nx ^ 2 - s_sq| ≤ ((1 + u) ^ (m + 1) - 1) * nx ^ 2 := by
      simpa [hsum_eq, s_sq, mul_assoc, pow_two] using hdot
    exact h1.trans (mul_le_mul_of_nonneg_right hpow (sq_nonneg nx))
  have hs_lo : (1 - FloatingPoint.triGammaConst (m + 1) u) * nx ^ 2 ≤ s_sq := by
    linarith [(abs_le.mp hdot_sq).2]
  have hs_nn : 0 ≤ s_sq :=
    le_trans (mul_nonneg (by linarith) (sq_nonneg nx)) hs_lo
  have h1d_pos : 0 < 1 + δSqrt := by
    have hu_le : u ≤ 1 / 8 :=
      (le_mul_of_one_le_left hu (by push_cast; linarith)).trans hlt
    linarith [(abs_le.mp hδs).1]
  have hσ_nn : 0 ≤ σ_hat := mul_nonneg (Real.sqrt_nonneg _) h1d_pos.le
  have hnx_zero : nx = 0 ↔ x = 0 := by simp [nx]
  have hs_zero : s_sq = 0 ↔ x = 0 := by
    constructor
    · intro hs0
      have hsq0 : nx ^ 2 = 0 := by nlinarith
      exact hnx_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro hx0
      subst hx0
      have hnx0 : nx = 0 := hnx_zero.mpr rfl
      rw [hnx0, zero_pow two_ne_zero, mul_zero] at hdot_sq
      simpa using abs_nonpos_iff.mp hdot_sq
  have hσ_zero : σ_hat = 0 ↔ x = 0 := by
    simp only [σ_hat, flSqrt_def, mul_eq_zero, Real.sqrt_eq_zero hs_nn, hs_zero]
    constructor
    · rintro (h | h)
      · exact h
      · linarith
    · exact Or.inl
  refine ⟨hs_nn, hσ_nn, hs_zero, hσ_zero, ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    have hσ0 : σ_hat = 0 := hσ_zero.mpr rfl
    have hnx0 : nx = 0 := hnx_zero.mpr rfl
    simp [hσ0, hnx0]
  · have hnx_pos : 0 < nx := norm_pos_iff.mpr (fun h ↦ hx0 (congrArg WithLp.ofLp h))
    set θ : ℝ := (s_sq - nx ^ 2) / nx ^ 2
    have hθ_abs : |θ| ≤ FloatingPoint.triGammaConst (m + 1) u := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hnx_pos), div_le_iff₀ (sq_pos_of_pos hnx_pos)]
      simpa only [abs_sub_comm] using hdot_sq
    have hθ_lt : |θ| < 1 := hθ_abs.trans_lt (by linarith)
    have hs_eq : s_sq = nx ^ 2 * (1 + θ) := by
      have hnx2 : nx ^ 2 ≠ 0 := (sq_pos_of_pos hnx_pos).ne'
      simp only [θ]; field_simp; ring
    have hsqrt_eq : Real.sqrt s_sq = nx * Real.sqrt (1 + θ) := by
      rw [hs_eq, Real.sqrt_mul (sq_nonneg nx), Real.sqrt_sq hnx_pos.le]
    have hdiff : σ_hat - nx = nx * (Real.sqrt (1 + θ) * (1 + δSqrt) - 1) := by
      simp only [σ_hat, flSqrt_def, hsqrt_eq]; ring
    rw [hdiff, abs_mul, abs_of_pos hnx_pos, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hnx_pos.le
    have hsqrt_sub : |Real.sqrt (1 + θ) - 1| ≤ FloatingPoint.triGammaConst (m + 1) u :=
      (abs_sqrt_one_add_sub_one_le hθ_lt).trans hθ_abs
    have := abs_mul_one_add_sub_one_le_triGammaConst_succ hu hm2_lt
      (θ := Real.sqrt (1 + θ) - 1) hsqrt_sub hδs
    simpa only [add_sub_cancel] using this

end Helpers

/-! ### 2. Householder vector computation and application (Higham Lemmas 19.1 & 19.2) -/

section HouseholderPrimitives

/-- Rounding-error schedule for `flHouseholderVec` on `Fin (m + 1)`. -/
structure HouseholderVecRound (m : ℕ) where
  /-- Multiplicative rounding perturbations for `‖x‖²` dot product. -/
  δSq : Fin (m + 1) → ℝ
  /-- Additive rounding perturbations for `‖x‖²` dot product. -/
  ηSq : Fin (m + 1) → ℝ
  /-- Rounding perturbation for `flSqrt (flDot x x)`. -/
  δSqrt : ℝ
  /-- Rounding perturbation for `flSub (x 0) τ`. -/
  δV0 : ℝ
  /-- Multiplicative rounding perturbations for `‖v_hat‖²` dot product. -/
  δVsq : Fin (m + 1) → ℝ
  /-- Additive rounding perturbations for `‖v_hat‖²` dot product. -/
  ηVsq : Fin (m + 1) → ℝ
  /-- Rounding perturbation for `flDiv 2 v_sq`. -/
  δBeta : ℝ

/-- Uniform unit-roundoff bound `|δ| ≤ u` on every perturbation in `HouseholderVecRound`. -/
@[expose] def HouseholderVecRound.BoundedBy {m : ℕ} (ρ : HouseholderVecRound m) (u : ℝ) : Prop :=
  (∀ i, |ρ.δSq i| ≤ u) ∧ (∀ i, |ρ.ηSq i| ≤ u) ∧ |ρ.δSqrt| ≤ u ∧ |ρ.δV0| ≤ u ∧
    (∀ i, |ρ.δVsq i| ≤ u) ∧ (∀ i, |ρ.ηVsq i| ≤ u) ∧ |ρ.δBeta| ≤ u

/-- Concrete floating-point computation of the Householder vector `v_hat`, reflection scalar
`β_hat`, and target diagonal scalar `τ` for eliminating coordinates `1..m` of `x : Fin (m + 1) → ℝ`
without subtractive cancellation. -/
@[expose] noncomputable def flHouseholderVec {m : ℕ} (x : Fin (m + 1) → ℝ)
    (ρ : HouseholderVecRound m) : (Fin (m + 1) → ℝ) × ℝ × ℝ :=
  let s_sq := FloatingPoint.flDot x x ρ.δSq ρ.ηSq
  let σ_hat := flSqrt s_sq ρ.δSqrt
  let τ := if 0 ≤ x 0 then -σ_hat else σ_hat
  let v₀ := FloatingPoint.flSub (x 0) τ ρ.δV0
  let v_hat : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i : Fin m ↦ x i.succ)
  let v_sq := FloatingPoint.flDot v_hat v_hat ρ.δVsq ρ.ηVsq
  let β_hat := if v_sq = 0 then 0 else FloatingPoint.flDiv 2 v_sq ρ.δBeta
  (v_hat, β_hat, τ)

private lemma householderVec_dot_identity {m : ℕ} (x : Fin (m + 1) → ℝ) (v₀ : ℝ) :
    let v : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i : Fin m ↦ x i.succ)
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 - 2 * (v ⬝ᵥ x) =
      (v₀ - x 0) ^ 2 - ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 := by
  intro v
  rw [norm_toLp_sq_fin, norm_toLp_sq_fin, dotProduct,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [v, Fin.cons_zero, Fin.cons_succ, sq]
  ring

/-- **Higham Lemma 19.1 (floating-point Householder vector)**: `flHouseholderVec` yields
`(v_hat, β_hat, τ)` satisfying exact vanishing at `0`, accurate scaling `β_hat ≈ 2 / ‖v_hat‖²`,
and backward/forward reflection accuracy `‖P x - τ e₀‖₂ ≤ 150 (m + 1) u ‖x‖₂`. -/
theorem flHouseholderVec_props {m : ℕ} (x : Fin (m + 1) → ℝ)
    (ρ : HouseholderVecRound m) {u : ℝ} (hu : 0 ≤ u)
    (hlt : ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8) (hρ : ρ.BoundedBy u) :
    let res := flHouseholderVec x ρ
    let v_hat := res.1
    let β_hat := res.2.1
    let τ := res.2.2
    let P := Matrix.householder (WithLp.toLp 2 v_hat)
    let nx := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m + 1)))‖
    (v_hat = 0 → β_hat = 0) ∧
    (v_hat ≠ 0 →
      |β_hat - 2 / ‖(WithLp.toLp 2 v_hat : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2| ≤
        2 * FloatingPoint.triGammaConst (m + 2) u *
          (2 / ‖(WithLp.toLp 2 v_hat : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2)) ∧
    ‖WithLp.toLp 2 (P *ᵥ x - τ • Pi.single 0 1)‖ ≤
      150 * ((m + 1 : ℕ) : ℝ) * u * nx := by
  rcases hρ with ⟨hδsq, hηsq, hδs, hδv0, hδvsq, hηvsq, hδb⟩
  have hm1_le8 : ((m + 1 : ℕ) : ℝ) * u ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) hu).trans hlt
  have hm2_le : ((m + 2 : ℕ) : ℝ) * u ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) hu).trans hlt
  have hm3_le8 : ((m + 3 : ℕ) : ℝ) * u ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) hu).trans hlt
  have hm1_lt : ((m + 1 : ℕ) : ℝ) * u < 1 := by linarith
  have hm2_lt : ((m + 2 : ℕ) : ℝ) * u < 1 := by linarith
  have hm3_lt : ((m + 3 : ℕ) : ℝ) * u < 1 := by linarith
  have hm4_lt : ((m + 4 : ℕ) : ℝ) * u < 1 := by linarith
  have hu_le : u ≤ 1 / 8 :=
    (le_mul_of_one_le_left hu (by push_cast; linarith)).trans hlt
  have hγ2_le : FloatingPoint.triGammaConst (m + 2) u ≤ 1 / 4 := by
    have := FloatingPoint.triGammaConst_le_two_mul hu (by linarith : ((m + 2 : ℕ) : ℝ) * u ≤ 1 / 2)
    linarith
  have hγ1_le : FloatingPoint.triGammaConst (m + 1) u ≤ 1 / 4 :=
    (FloatingPoint.triGammaConst_mono_nat (Nat.le_succ _) hu hm2_lt).trans hγ2_le
  have hγ4_le : FloatingPoint.triGammaConst (m + 4) u ≤ 1 / 4 :=
    (FloatingPoint.triGammaConst_le_two_mul hu (by linarith)).trans (by linarith)
  obtain ⟨_, hσ_nn, _, hσ_zero, hσ_err⟩ :=
    sqrt_flDot_self_props x ρ.δSq ρ.ηSq ρ.δSqrt hu hm2_le hδsq hηsq hδs
  set s_sq := FloatingPoint.flDot x x ρ.δSq ρ.ηSq
  set σ_hat := flSqrt s_sq ρ.δSqrt
  set τ := if 0 ≤ x 0 then -σ_hat else σ_hat
  set v₀ := FloatingPoint.flSub (x 0) τ ρ.δV0
  set v_hat : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i : Fin m ↦ x i.succ)
  set v_sq := FloatingPoint.flDot v_hat v_hat ρ.δVsq ρ.ηVsq
  set β_hat := if v_sq = 0 then 0 else FloatingPoint.flDiv 2 v_sq ρ.δBeta
  set nx := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m + 1)))‖
  set nv := ‖(WithLp.toLp 2 v_hat : EuclideanSpace ℝ (Fin (m + 1)))‖
  have hv_sq_err : |nv ^ 2 - v_sq| ≤ FloatingPoint.triGammaConst (m + 1) u * nv ^ 2 := by
    have hdot := FloatingPoint.abs_dot_sub_flDot_le_norm
      (WithLp.toLp 2 v_hat) (WithLp.toLp 2 v_hat) ρ.δVsq ρ.ηVsq hu hδvsq hηvsq
    have hpow := FloatingPoint.one_add_pow_sub_one_le_triGammaConst hu hm1_lt
    have hsum_eq : ∑ i : Fin (m + 1), v_hat i * v_hat i = nv ^ 2 := by
      simpa [nv, pow_two] using (norm_toLp_sq_fin v_hat).symm
    have h1 : |nv ^ 2 - v_sq| ≤ ((1 + u) ^ (m + 1) - 1) * nv ^ 2 := by
      simpa [hsum_eq, v_sq, mul_assoc, pow_two] using hdot
    exact h1.trans (mul_le_mul_of_nonneg_right hpow (sq_nonneg nv))
  have hv_zero : v_hat = 0 → β_hat = 0 := by
    intro hv0
    have hnv0 : nv = 0 := by simp [nv, hv0]
    rw [hnv0, zero_pow two_ne_zero, mul_zero] at hv_sq_err
    have hvsq0 : v_sq = 0 := by
      have := abs_nonpos_iff.mp hv_sq_err
      linarith
    simp [β_hat, hvsq0]
  have hβ_bound : v_hat ≠ 0 →
      |β_hat - 2 / nv ^ 2| ≤ 2 * FloatingPoint.triGammaConst (m + 2) u * (2 / nv ^ 2) := by
    intro hv_ne
    have hnv_pos : 0 < nv := norm_pos_iff.mpr (fun h ↦ hv_ne (congrArg WithLp.ofLp h))
    have hv_sq_lo : (1 - FloatingPoint.triGammaConst (m + 1) u) * nv ^ 2 ≤ v_sq := by
      linarith [(abs_le.mp hv_sq_err).2]
    have hv_sq_pos : 0 < v_sq :=
      lt_of_lt_of_le (mul_pos (by linarith) (sq_pos_of_pos hnv_pos)) hv_sq_lo
    have hβ_eq : β_hat = (2 / v_sq) * (1 + ρ.δBeta) := by
      simp [β_hat, hv_sq_pos.ne', FloatingPoint.flDiv_def]
    set θd := (v_sq - nv ^ 2) / nv ^ 2
    have hθd_abs : |θd| ≤ FloatingPoint.triGammaConst (m + 1) u := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hnv_pos), div_le_iff₀ (sq_pos_of_pos hnv_pos)]
      simpa only [abs_sub_comm] using hv_sq_err
    have hv_sq_eq : v_sq = nv ^ 2 * (1 + θd) := by
      have hnv2 : nv ^ 2 ≠ 0 := (sq_pos_of_pos hnv_pos).ne'
      simp only [θd]; field_simp; ring
    have h1θ_pos : 0 < 1 + θd := by linarith [(abs_le.mp hθd_abs).1]
    have hsub : β_hat - 2 / nv ^ 2 = (2 / nv ^ 2) * ((ρ.δBeta - θd) / (1 + θd)) := by
      rw [hβ_eq, hv_sq_eq]; field_simp; ring
    rw [hsub, abs_mul, abs_of_pos (div_pos two_pos (sq_pos_of_pos hnv_pos)), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg two_pos.le (sq_nonneg nv))
    rw [abs_div, abs_of_pos h1θ_pos, div_le_iff₀ h1θ_pos]
    have hnum : |ρ.δBeta - θd| ≤ FloatingPoint.triGammaConst (m + 2) u := by
      have := (abs_sub ρ.δBeta θd).trans (add_le_add hδb hθd_abs)
      rw [add_comm] at this
      exact this.trans (triGammaConst_add_u_le_succ hu hm2_lt)
    have h1θ_ge : 1 / 2 ≤ 1 + θd := by linarith [(abs_le.mp hθd_abs).1]
    nlinarith [FloatingPoint.triGammaConst_nonneg hu hm2_lt]
  refine ⟨hv_zero, hβ_bound, ?_⟩
  by_cases hx0 : x = 0
  · have hσ0 : σ_hat = 0 := hσ_zero.mpr hx0
    have hx0_0 : x 0 = 0 := by simp [hx0]
    have hτ0 : τ = 0 := by simp [τ, hx0_0, hσ0]
    have hv0 : v_hat = 0 := by
      ext i; cases i using Fin.cases with
      | zero => simp [v_hat, v₀, hx0_0, hτ0, FloatingPoint.flSub_def]
      | succ j => simp [v_hat, hx0]
    have hvL : (WithLp.toLp 2 v_hat : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by
      ext i; simp [hv0]
    have hnx0 : nx = 0 := by simp [nx, hx0]
    change ‖WithLp.toLp 2 (Matrix.householder (WithLp.toLp 2 v_hat) *ᵥ x - τ • Pi.single 0 1)‖ ≤
      150 * ((m + 1 : ℕ) : ℝ) * u * nx
    rw [hvL, hτ0, hnx0, hx0]
    simp
  · have hnx_pos : 0 < nx := norm_pos_iff.mpr (fun h ↦ hx0 (congrArg WithLp.ofLp h))
    have hσ_err_le : FloatingPoint.triGammaConst (m + 2) u * nx ≤ (1 / 4) * nx :=
      mul_le_mul_of_nonneg_right hγ2_le hnx_pos.le
    have hσ_lo : (3 / 4 : ℝ) * nx ≤ σ_hat := by linarith [(abs_le.mp hσ_err).1]
    have hσ_hi : σ_hat ≤ (5 / 4 : ℝ) * nx := by linarith [(abs_le.mp hσ_err).2]
    have hx0_le : |x 0| ≤ nx := by
      simpa [nx] using (PiLp.norm_apply_le (WithLp.toLp 2 x) 0)
    have hx0_sub_τ_abs : |x 0 - τ| = |x 0| + σ_hat := by
      by_cases h0 : 0 ≤ x 0
      · simp only [τ, h0, ↓reduceIte, sub_neg_eq_add, abs_of_nonneg (add_nonneg h0 hσ_nn),
          abs_of_nonneg h0]
      · have h0' : x 0 < 0 := lt_of_not_ge h0
        simp only [τ, h0, ↓reduceIte]
        rw [abs_of_neg (by linarith), abs_of_neg h0']
        ring
    have hv0_sq_ge : (1 - u) ^ 2 * (x 0 ^ 2 + σ_hat ^ 2) ≤ v₀ ^ 2 := by
      have hv0_abs : (1 - u) * (|x 0| + σ_hat) ≤ |v₀| := by
        have h1d : 1 - u ≤ |1 + ρ.δV0| := by
          have := (abs_le.mp hδv0).1
          rw [abs_of_nonneg (by linarith)]
          linarith
        rw [show v₀ = (x 0 - τ) * (1 + ρ.δV0) from by simp [v₀, FloatingPoint.flSub_def],
          abs_mul, hx0_sub_τ_abs]
        calc (1 - u) * (|x 0| + σ_hat) = (|x 0| + σ_hat) * (1 - u) := mul_comm _ _
          _ ≤ (|x 0| + σ_hat) * |1 + ρ.δV0| :=
              mul_le_mul_of_nonneg_left h1d (add_nonneg (abs_nonneg _) hσ_nn)
      have hsq : ((1 - u) * (|x 0| + σ_hat)) ^ 2 ≤ v₀ ^ 2 := by
        have h1u_nn : 0 ≤ 1 - u := by linarith only [hu_le]
        have hpos_base : 0 ≤ (1 - u) * (|x 0| + σ_hat) :=
          mul_nonneg h1u_nn (add_nonneg (abs_nonneg _) hσ_nn)
        simpa [sq_abs] using pow_le_pow_left₀ hpos_base hv0_abs 2
      have hcross : 0 ≤ 2 * |x 0| * σ_hat := by
        exact mul_nonneg (mul_nonneg two_pos.le (abs_nonneg _)) hσ_nn
      have hsum : x 0 ^ 2 + σ_hat ^ 2 ≤ (|x 0| + σ_hat) ^ 2 := by
        rw [add_sq, sq_abs]; linarith only [hcross]
      calc (1 - u) ^ 2 * (x 0 ^ 2 + σ_hat ^ 2)
          ≤ (1 - u) ^ 2 * (|x 0| + σ_hat) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
        _ = ((1 - u) * (|x 0| + σ_hat)) ^ 2 := by ring
        _ ≤ v₀ ^ 2 := hsq
    have hnv_sq_ge : nx ^ 2 ≤ nv ^ 2 := by
      have hnv_split : nv ^ 2 = v₀ ^ 2 + nx ^ 2 - x 0 ^ 2 := by
        rw [norm_toLp_sq_fin, norm_toLp_sq_fin, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [v_hat, Fin.cons_zero, Fin.cons_succ]
        ring
      have h1u2 : (49 / 64 : ℝ) ≤ (1 - u) ^ 2 := by nlinarith only [hu, hu_le]
      have hσ2 : (9 / 16 : ℝ) * nx ^ 2 ≤ σ_hat ^ 2 := by
        nlinarith only [hσ_lo, hnx_pos]
      have hx02 : x 0 ^ 2 ≤ nx ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hx0_le 2
        simpa [sq_abs] using this
      nlinarith only [hnv_split, hv0_sq_ge, h1u2, hσ2, hx02, sq_nonneg (x 0)]
    have hnv_pos : 0 < nv := lt_of_lt_of_le hnx_pos (by
      have := Real.sqrt_le_sqrt hnv_sq_ge
      rwa [Real.sqrt_sq hnx_pos.le, Real.sqrt_sq (norm_nonneg _)] at this)
    have hv_ne : (WithLp.toLp 2 v_hat : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := by
      intro h; simp [nv, h] at hnv_pos
    have hτ_abs : |τ| = σ_hat := by
      by_cases h0 : 0 ≤ x 0 <;> simp [τ, h0, abs_of_nonneg hσ_nn]
    have hv0_sub_x0_err : |(|v₀ - x 0|) - nx| ≤
        FloatingPoint.triGammaConst (m + 4) u * nx := by
      have hv0_split : v₀ - x 0 = -τ * (1 + ρ.δV0) + ρ.δV0 * x 0 := by
        simp only [v₀, FloatingPoint.flSub_def]; ring
      have hτ1 : |(-τ) * (1 + ρ.δV0)| = σ_hat * (1 + ρ.δV0) := by
        rw [abs_mul, abs_neg, hτ_abs, abs_of_nonneg (by linarith only [(abs_le.mp hδv0).1, hu_le])]
      have hdiff1 : |(|(-τ) * (1 + ρ.δV0)|) - nx| ≤
          FloatingPoint.triGammaConst (m + 3) u * nx := by
        rw [hτ1]
        set θσ := (σ_hat - nx) / nx
        have hθσ_abs : |θσ| ≤ FloatingPoint.triGammaConst (m + 2) u := by
          rw [abs_div, abs_of_pos hnx_pos, div_le_iff₀ hnx_pos]; exact hσ_err
        have hσ_eq : σ_hat = nx * (1 + θσ) := by
          have hnx0 : nx ≠ 0 := hnx_pos.ne'
          simp only [θσ]; field_simp; ring
        rw [hσ_eq, mul_assoc, show nx * ((1 + θσ) * (1 + ρ.δV0)) - nx =
          nx * ((1 + θσ) * (1 + ρ.δV0) - 1) from by ring, abs_mul, abs_of_pos hnx_pos, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_mul_one_add_sub_one_le_triGammaConst_succ hu hm3_lt hθσ_abs hδv0) hnx_pos.le
      have htri : |(|v₀ - x 0|) - (|(-τ) * (1 + ρ.δV0)|)| ≤ |ρ.δV0 * x 0| := by
        have hsub : (v₀ - x 0) - (-τ * (1 + ρ.δV0)) = ρ.δV0 * x 0 := by rw [hv0_split]; ring
        exact (abs_abs_sub_abs_le_abs_sub (v₀ - x 0) (-τ * (1 + ρ.δV0))).trans_eq (by rw [hsub])
      have hterm2 : |ρ.δV0 * x 0| ≤ u * nx := by
        rw [abs_mul]; exact mul_le_mul hδv0 hx0_le (abs_nonneg _) hu
      have hcomb := (abs_sub_le _ |(-τ) * (1 + ρ.δV0)| nx).trans (add_le_add htri hdiff1)
      have hcomb2 := hcomb.trans (add_le_add hterm2 le_rfl)
      have htri4 := triGammaConst_add_u_le_succ hu hm4_lt
      calc |(|v₀ - x 0|) - nx|
          ≤ u * nx + FloatingPoint.triGammaConst (m + 3) u * nx := hcomb2
        _ = (FloatingPoint.triGammaConst (m + 3) u + u) * nx := by ring
        _ ≤ FloatingPoint.triGammaConst (m + 4) u * nx :=
            mul_le_mul_of_nonneg_right htri4 hnx_pos.le
    have hcoeff_err : |1 - 2 * (v_hat ⬝ᵥ x) / nv ^ 2| ≤
        3 * FloatingPoint.triGammaConst (m + 4) u := by
      have hid : nv ^ 2 - 2 * (v_hat ⬝ᵥ x) = (v₀ - x 0) ^ 2 - nx ^ 2 :=
        householderVec_dot_identity x v₀
      have hfrac : 1 - 2 * (v_hat ⬝ᵥ x) / nv ^ 2 = ((v₀ - x 0) ^ 2 - nx ^ 2) / nv ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 hnv_pos.ne')]
        field_simp
        linarith only [hid]
      rw [hfrac, abs_div, abs_of_pos (sq_pos_of_pos hnv_pos), div_le_iff₀ (sq_pos_of_pos hnv_pos)]
      have hsq_diff : |(v₀ - x 0) ^ 2 - nx ^ 2| = |(|v₀ - x 0|) - nx| * (|v₀ - x 0| + nx) := by
        rw [← sq_abs (v₀ - x 0), sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), mul_comm]
      have hsum_le : |v₀ - x 0| + nx ≤ 3 * nx := by
        have h1 := (abs_le.mp hv0_sub_x0_err).2
        have hγ4nx : FloatingPoint.triGammaConst (m + 4) u * nx ≤ (1 / 4) * nx :=
          mul_le_mul_of_nonneg_right hγ4_le hnx_pos.le
        linarith only [h1, hγ4nx, hnx_pos]
      calc |(v₀ - x 0) ^ 2 - nx ^ 2|
          = |(|v₀ - x 0|) - nx| * (|v₀ - x 0| + nx) := hsq_diff
        _ ≤ (FloatingPoint.triGammaConst (m + 4) u * nx) * (3 * nx) :=
            mul_le_mul hv0_sub_x0_err hsum_le (by positivity)
              (mul_nonneg (FloatingPoint.triGammaConst_nonneg hu hm4_lt) hnx_pos.le)
        _ = 3 * FloatingPoint.triGammaConst (m + 4) u * nx ^ 2 := by ring
        _ ≤ 3 * FloatingPoint.triGammaConst (m + 4) u * nv ^ 2 :=
            mul_le_mul_of_nonneg_left hnv_sq_ge
              (mul_nonneg (by norm_num) (FloatingPoint.triGammaConst_nonneg hu hm4_lt))
    set c_err := 1 - 2 * (v_hat ⬝ᵥ x) / nv ^ 2
    set diff := Matrix.householder (WithLp.toLp 2 v_hat) *ᵥ x - τ • Pi.single 0 1
    have hP_apply : ∀ i : Fin (m + 1),
        (Matrix.householder (WithLp.toLp 2 v_hat) *ᵥ x) i =
          x i - (2 * (v_hat ⬝ᵥ x) / nv ^ 2) * v_hat i := by
      intro i
      rw [Matrix.householder_of_ne_zero hv_ne, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul, star_trivial, nv]
      ring
    have hdiff_succ : ∀ j : Fin m, diff j.succ = c_err * x j.succ := by
      intro j
      simp only [diff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Fin.succ_ne_zero, ↓reduceIte, mul_zero, sub_zero, hP_apply j.succ, c_err]
      simp only [v_hat, Fin.cons_succ]
      ring
    have hdiff_zero : diff 0 = (τ * ρ.δV0 - ρ.δV0 * x 0) + c_err * v₀ := by
      have hp0 := hP_apply 0
      simp only [diff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, c_err]
      rw [hp0]
      simp only [v_hat, Fin.cons_zero, v₀, FloatingPoint.flSub_def]
      ring
    have hv0_le : |v₀| ≤ 3 * nx := by
      have htri := abs_add_le (v₀ - x 0) (x 0)
      have h1 := (abs_le.mp hv0_sub_x0_err).2
      have hγ4nx : FloatingPoint.triGammaConst (m + 4) u * nx ≤ (1 / 4) * nx :=
        mul_le_mul_of_nonneg_right hγ4_le hnx_pos.le
      have h2 : |v₀ - x 0| ≤ (5 / 4 : ℝ) * nx := by linarith only [h1, hγ4nx]
      have h3 : |v₀| ≤ |v₀ - x 0| + |x 0| := by simpa [sub_add_cancel] using htri
      linarith only [h3, h2, hx0_le, hnx_pos]
    have hdiff_zero_abs : |diff 0| ≤ 12 * FloatingPoint.triGammaConst (m + 4) u * nx := by
      rw [hdiff_zero]
      have h1 : |τ * ρ.δV0 - ρ.δV0 * x 0| ≤ (9 / 4 : ℝ) * u * nx := by
        have ht1 : σ_hat * |ρ.δV0| ≤ (5 / 4 * nx) * u :=
          mul_le_mul hσ_hi hδv0 (abs_nonneg _) (by positivity)
        have ht2 : |ρ.δV0| * |x 0| ≤ u * nx :=
          mul_le_mul hδv0 hx0_le (abs_nonneg _) hu
        calc |τ * ρ.δV0 - ρ.δV0 * x 0|
            ≤ |τ * ρ.δV0| + |ρ.δV0 * x 0| := abs_sub _ _
          _ = σ_hat * |ρ.δV0| + |ρ.δV0| * |x 0| := by rw [abs_mul, hτ_abs, abs_mul]
          _ ≤ ((5 / 4) * nx) * u + u * nx := add_le_add ht1 ht2
          _ = (9 / 4 : ℝ) * u * nx := by ring
      have h2 : |c_err * v₀| ≤ 9 * FloatingPoint.triGammaConst (m + 4) u * nx := by
        rw [abs_mul]
        calc |c_err| * |v₀|
            ≤ (3 * FloatingPoint.triGammaConst (m + 4) u) * (3 * nx) :=
              mul_le_mul hcoeff_err hv0_le (abs_nonneg _)
                (mul_nonneg (by norm_num) (FloatingPoint.triGammaConst_nonneg hu hm4_lt))
          _ = 9 * FloatingPoint.triGammaConst (m + 4) u * nx := by ring
      have hu_tri : u ≤ FloatingPoint.triGammaConst (m + 4) u := by
        have hm4_ge1 : (1 : ℝ) ≤ ((m + 4 : ℕ) : ℝ) := by push_cast; linarith only []
        rw [FloatingPoint.triGammaConst_eq_div, le_div_iff₀ (sub_pos.mpr hm4_lt)]
        have hmu : u ≤ ((m + 4 : ℕ) : ℝ) * u := le_mul_of_one_le_left hu hm4_ge1
        have hnn : 0 ≤ ((m + 4 : ℕ) : ℝ) * u * u := mul_nonneg (by positivity) hu
        linarith only [hmu, hnn]
      have h94 : (9 / 4 : ℝ) * u * nx ≤
          (9 / 4 : ℝ) * FloatingPoint.triGammaConst (m + 4) u * nx :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_tri (by norm_num)) hnx_pos.le
      have htri_nn := FloatingPoint.triGammaConst_nonneg hu hm4_lt
      calc |τ * ρ.δV0 - ρ.δV0 * x 0 + c_err * v₀|
          ≤ |τ * ρ.δV0 - ρ.δV0 * x 0| + |c_err * v₀| := abs_add_le _ _
        _ ≤ (9 / 4 : ℝ) * u * nx + 9 * FloatingPoint.triGammaConst (m + 4) u * nx :=
            add_le_add h1 h2
        _ ≤ 12 * FloatingPoint.triGammaConst (m + 4) u * nx := by
            nlinarith only [h94, htri_nn, hnx_pos]
    have hsum_sq : ∑ i : Fin (m + 1), (diff i) ^ 2 ≤
        (15 * FloatingPoint.triGammaConst (m + 4) u * nx) ^ 2 := by
      rw [Fin.sum_univ_succ]
      have htail : ∑ j : Fin m, (diff j.succ) ^ 2 ≤
          (3 * FloatingPoint.triGammaConst (m + 4) u * nx) ^ 2 := by
        calc ∑ j : Fin m, (diff j.succ) ^ 2
            = c_err ^ 2 * ∑ j : Fin m, (x j.succ) ^ 2 := by
              simp_rw [hdiff_succ, mul_pow, ← Finset.mul_sum]
          _ ≤ c_err ^ 2 * nx ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              rw [norm_toLp_sq_fin, Fin.sum_univ_succ]
              linarith only [sq_nonneg (x 0)]
          _ ≤ (3 * FloatingPoint.triGammaConst (m + 4) u) ^ 2 * nx ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg nx)
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcoeff_err 2
          _ = (3 * FloatingPoint.triGammaConst (m + 4) u * nx) ^ 2 := by ring
      have h0sq : (diff 0) ^ 2 ≤ (12 * FloatingPoint.triGammaConst (m + 4) u * nx) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff_zero_abs 2
      have hcross : 0 ≤ 2 * (12 * FloatingPoint.triGammaConst (m + 4) u * nx) *
          (3 * FloatingPoint.triGammaConst (m + 4) u * nx) := by
        have := FloatingPoint.triGammaConst_nonneg hu hm4_lt
        positivity
      nlinarith only [htail, h0sq, hcross]
    have hnorm_tri : ‖WithLp.toLp 2 diff‖ ≤
        15 * FloatingPoint.triGammaConst (m + 4) u * nx := by
      refine norm_toLp_le_of_mul_norm ?_ hsum_sq
      have := FloatingPoint.triGammaConst_nonneg hu hm4_lt
      positivity
    refine hnorm_tri.trans ?_
    have htri_lin : FloatingPoint.triGammaConst (m + 4) u ≤ 2 * ((m + 4 : ℕ) : ℝ) * u :=
      FloatingPoint.triGammaConst_le_two_mul hu (by linarith only [hlt])
    have hm4_le : ((m + 4 : ℕ) : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
      push_cast; linarith only []
    have hbound : 15 * FloatingPoint.triGammaConst (m + 4) u ≤
        150 * ((m + 1 : ℕ) : ℝ) * u := by
      nlinarith only [htri_lin, hm4_le, hu]
    exact mul_le_mul_of_nonneg_right hbound hnx_pos.le

/-- Rounding-error schedule for `flHouseholderApplyVec` on `Fin m`. -/
structure HouseholderApplyRound (m : ℕ) where
  /-- Multiplicative perturbations for `v_hat ⬝ᵥ b`. -/
  δDot : Fin m → ℝ
  /-- Additive perturbations for `v_hat ⬝ᵥ b`. -/
  ηDot : Fin m → ℝ
  /-- Rounding perturbation for `β_hat * (v_hat ⬝ᵥ b)`. -/
  δAlpha : ℝ
  /-- Rounding perturbations for `(β_hat * (v_hat ⬝ᵥ b)) * v_hat i`. -/
  δMul : Fin m → ℝ
  /-- Subtraction perturbations for `b i - alpha * v_hat i`. -/
  ηSub : Fin m → ℝ

/-- Uniform unit-roundoff bound `|δ| ≤ u` on every perturbation in `HouseholderApplyRound`. -/
@[expose] def HouseholderApplyRound.BoundedBy {m : ℕ} (ρ : HouseholderApplyRound m) (u : ℝ) :
    Prop :=
  (∀ i, |ρ.δDot i| ≤ u) ∧ (∀ i, |ρ.ηDot i| ≤ u) ∧ |ρ.δAlpha| ≤ u ∧
    (∀ i, |ρ.δMul i| ≤ u) ∧ (∀ i, |ρ.ηSub i| ≤ u)

/-- Concrete floating-point application of a computed Householder reflection
`I - β_hat v_hat v_hatᵀ` to a vector `b : Fin m → ℝ`. -/
@[expose] noncomputable def flHouseholderApplyVec {m : ℕ} (v_hat : Fin m → ℝ) (β_hat : ℝ)
    (b : Fin m → ℝ) (ρ : HouseholderApplyRound m) : Fin m → ℝ :=
  if β_hat = 0 then b else
    let t := FloatingPoint.flDot v_hat b ρ.δDot ρ.ηDot
    let alpha := FloatingPoint.flMul β_hat t ρ.δAlpha
    fun i ↦ FloatingPoint.flSub (b i) (FloatingPoint.flMul alpha (v_hat i) (ρ.δMul i)) (ρ.ηSub i)

/-- **Higham Lemma 19.2 (floating-point Householder reflection application)**: applying
`flHouseholderApplyVec` satisfies
`‖flHouseholderApplyVec v_hat β_hat b ρ - householder v_hat *ᵥ b‖₂ ≤ 150 (m + 1) u ‖b‖₂`. -/
theorem norm_flHouseholderApplyVec_sub_householder_le {m : ℕ} (v_hat : Fin (m + 1) → ℝ)
    (β_hat : ℝ) (b : Fin (m + 1) → ℝ) (ρ : HouseholderApplyRound (m + 1)) {u : ℝ}
    (hu : 0 ≤ u) (hlt : ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8) (hρ : ρ.BoundedBy u)
    (hzero : v_hat = 0 → β_hat = 0)
    (hβ : v_hat ≠ 0 →
      |β_hat - 2 / ‖(WithLp.toLp 2 v_hat : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2| ≤
        2 * FloatingPoint.triGammaConst (m + 2) u *
          (2 / ‖(WithLp.toLp 2 v_hat : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2)) :
    ‖WithLp.toLp 2 (flHouseholderApplyVec v_hat β_hat b ρ -
        Matrix.householder (WithLp.toLp 2 v_hat) *ᵥ b)‖ ≤
      150 * ((m + 1 : ℕ) : ℝ) * u * ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
  by_cases hv0 : v_hat = 0
  · have hβ0 : β_hat = 0 := hzero hv0
    have hvL : (WithLp.toLp 2 v_hat : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by
      ext i; simp [hv0]
    simp only [flHouseholderApplyVec, hβ0, ↓reduceIte, hvL, Matrix.householder_zero,
      Matrix.one_mulVec, sub_self]
    rw [show (WithLp.toLp 2 (0 : Fin (m + 1) → ℝ) : EuclideanSpace ℝ (Fin (m + 1))) = 0 from rfl,
      norm_zero]
    positivity
  · rcases hρ with ⟨hδdot, hηdot, hδa, hδmul, hηsub⟩
    set vL : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 v_hat
    set bL : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 b
    set nv := ‖vL‖
    set nb := ‖bL‖
    have hvL_ne : vL ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
    have hnv_pos : 0 < nv := norm_pos_iff.mpr hvL_ne
    have hm1_le8 : ((m + 1 : ℕ) : ℝ) * u ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) hu).trans hlt
    have hm2_le8 : ((m + 2 : ℕ) : ℝ) * u ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) hu).trans hlt
    have hm1_lt : ((m + 1 : ℕ) : ℝ) * u < 1 := by linarith only [hm1_le8]
    have hm2_lt : ((m + 2 : ℕ) : ℝ) * u < 1 := by linarith only [hm2_le8]
    have hu_le : u ≤ 1 / 8 :=
      (le_mul_of_one_le_left hu (by push_cast; linarith)).trans hlt
    have hγ1_le : FloatingPoint.triGammaConst (m + 1) u ≤ 2 * ((m + 1 : ℕ) : ℝ) * u :=
      FloatingPoint.triGammaConst_le_two_mul hu (by linarith only [hm1_le8])
    have hγ2_le : FloatingPoint.triGammaConst (m + 2) u ≤ 2 * ((m + 2 : ℕ) : ℝ) * u :=
      FloatingPoint.triGammaConst_le_two_mul hu (by linarith only [hm2_le8])
    have hγ2_nn : 0 ≤ FloatingPoint.triGammaConst (m + 2) u :=
      FloatingPoint.triGammaConst_nonneg hu hm2_lt
    have hγ2_quarter : FloatingPoint.triGammaConst (m + 2) u ≤ 1 / 4 := by
      linarith only [hγ2_le, hm2_le8]
    set θβ := (β_hat - 2 / nv ^ 2) / (2 / nv ^ 2)
    have hθβ_abs : |θβ| ≤ 2 * FloatingPoint.triGammaConst (m + 2) u := by
      have hpos2 : 0 < 2 / nv ^ 2 := div_pos two_pos (sq_pos_of_pos hnv_pos)
      rw [abs_div, abs_of_pos hpos2, div_le_iff₀ hpos2]
      exact hβ hv0
    have hθβ_half : |θβ| ≤ 1 / 2 := hθβ_abs.trans (by linarith only [hγ2_quarter])
    have hβ_eq : β_hat = (2 / nv ^ 2) * (1 + θβ) := by
      have hpos2 : (2 / nv ^ 2) ≠ 0 := (div_pos two_pos (sq_pos_of_pos hnv_pos)).ne'
      simp only [θβ]; field_simp; ring
    have hβ_ne : β_hat ≠ 0 := by
      rw [hβ_eq]
      exact mul_ne_zero (div_pos two_pos (sq_pos_of_pos hnv_pos)).ne'
        (by linarith only [(abs_le.mp hθβ_half).1])
    set t := FloatingPoint.flDot v_hat b ρ.δDot ρ.ηDot
    set Δt := t - (v_hat ⬝ᵥ b)
    have hΔt_abs : |Δt| ≤ FloatingPoint.triGammaConst (m + 1) u * nv * nb := by
      have hdot := FloatingPoint.abs_dot_sub_flDot_le_norm vL bL ρ.δDot ρ.ηDot hu hδdot hηdot
      have hpow := FloatingPoint.one_add_pow_sub_one_le_triGammaConst hu hm1_lt
      have h1 : |Δt| ≤ ((1 + u) ^ (m + 1) - 1) * nv * nb := by
        simpa only [Δt, abs_sub_comm, dotProduct, mul_assoc] using hdot
      exact h1.trans (by
        have := mul_le_mul_of_nonneg_right hpow (mul_nonneg (norm_nonneg vL) (norm_nonneg bL))
        simpa only [mul_assoc] using this)
    have hdot_cs : |v_hat ⬝ᵥ b| ≤ nv * nb := by
      have hinner : v_hat ⬝ᵥ b = @inner ℝ _ _ vL bL := by
        simp [vL, bL, PiLp.inner_apply, dotProduct, mul_comm]
      rw [hinner]
      exact abs_real_inner_le_norm vL bL
    set diff := flHouseholderApplyVec v_hat β_hat b ρ - Matrix.householder vL *ᵥ b
    have hP_apply : ∀ i : Fin (m + 1),
        (Matrix.householder vL *ᵥ b) i = b i - (2 / nv ^ 2) * (v_hat ⬝ᵥ b) * v_hat i := by
      intro i
      rw [Matrix.householder_of_ne_zero hvL_ne, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul, star_trivial, nv, vL]
      ring
    have hdiff_bound : ∀ i : Fin (m + 1),
        |diff i| ≤ u * |b i| + (56 * ((m + 1 : ℕ) : ℝ) * u * nb / nv) * |v_hat i| := by
      intro i
      set f_i := (1 + θβ) * (1 + ρ.δAlpha) * (1 + ρ.δMul i) * (1 + ρ.ηSub i)
      have hf_abs : |f_i| ≤ 3 := by
        have h1θ : |1 + θβ| ≤ 3 / 2 := (abs_add_le 1 θβ).trans (by linarith only [hθβ_half])
        have h1a : |1 + ρ.δAlpha| ≤ 9 / 8 :=
          (abs_add_le 1 ρ.δAlpha).trans (by linarith only [hδa, hu_le])
        have h1m : |1 + ρ.δMul i| ≤ 9 / 8 :=
          (abs_add_le 1 (ρ.δMul i)).trans (by linarith only [hδmul i, hu_le])
        have h1s : |1 + ρ.ηSub i| ≤ 9 / 8 :=
          (abs_add_le 1 (ρ.ηSub i)).trans (by linarith only [hηsub i, hu_le])
        have hmul : |f_i| = |1 + θβ| * |1 + ρ.δAlpha| * |1 + ρ.δMul i| * |1 + ρ.ηSub i| := by
          simp [f_i, abs_mul]
        rw [hmul]
        have h1 : |1 + θβ| * |1 + ρ.δAlpha| ≤ (3 / 2) * (9 / 8) :=
          mul_le_mul h1θ h1a (abs_nonneg _) (by positivity)
        have h2 : |1 + θβ| * |1 + ρ.δAlpha| * |1 + ρ.δMul i| ≤ (3 / 2) * (9 / 8) * (9 / 8) :=
          mul_le_mul h1 h1m (abs_nonneg _) (by positivity)
        have h3 := mul_le_mul h2 h1s (abs_nonneg _) (by positivity)
        linarith only [h3]
      have hf_sub_abs : |f_i - 1| ≤ 2 * |θβ| + 6 * u := by
        set p := (1 + ρ.δAlpha) * (1 + ρ.δMul i) * (1 + ρ.ηSub i)
        have hp_sub : |p - 1| ≤ 4 * u := by
          have hp_eq : p - 1 = ρ.δAlpha + ρ.δMul i + ρ.ηSub i +
              ρ.δAlpha * ρ.δMul i + ρ.δAlpha * ρ.ηSub i +
              ρ.δMul i * ρ.ηSub i + ρ.δAlpha * ρ.δMul i * ρ.ηSub i := by
            simp only [p]; ring
          rw [hp_eq]
          have hda := hδa
          have hdm := hδmul i
          have hds := hηsub i
          have h1 : |ρ.δAlpha * ρ.δMul i| ≤ u * u := by
            rw [abs_mul]; exact mul_le_mul hda hdm (abs_nonneg _) hu
          have h2 : |ρ.δAlpha * ρ.ηSub i| ≤ u * u := by
            rw [abs_mul]; exact mul_le_mul hda hds (abs_nonneg _) hu
          have h3 : |ρ.δMul i * ρ.ηSub i| ≤ u * u := by
            rw [abs_mul]; exact mul_le_mul hdm hds (abs_nonneg _) hu
          have h4 : |ρ.δAlpha * ρ.δMul i * ρ.ηSub i| ≤ u * u * u := by
            rw [abs_mul]; exact mul_le_mul h1 hds (abs_nonneg _) (mul_nonneg hu hu)
          have htri := abs_add_le (ρ.δAlpha + ρ.δMul i + ρ.ηSub i + ρ.δAlpha * ρ.δMul i +
              ρ.δAlpha * ρ.ηSub i + ρ.δMul i * ρ.ηSub i)
              (ρ.δAlpha * ρ.δMul i * ρ.ηSub i)
          have htri2 := (abs_add_le
            (ρ.δAlpha + ρ.δMul i + ρ.ηSub i + ρ.δAlpha * ρ.δMul i + ρ.δAlpha * ρ.ηSub i)
            (ρ.δMul i * ρ.ηSub i)).trans (add_le_add le_rfl h3)
          have htri3 := (abs_add_le
            (ρ.δAlpha + ρ.δMul i + ρ.ηSub i + ρ.δAlpha * ρ.δMul i)
            (ρ.δAlpha * ρ.ηSub i)).trans (add_le_add le_rfl h2)
          have htri4 := (abs_add_le
            (ρ.δAlpha + ρ.δMul i + ρ.ηSub i)
            (ρ.δAlpha * ρ.δMul i)).trans (add_le_add le_rfl h1)
          have htri5 := (abs_add_le (ρ.δAlpha + ρ.δMul i) (ρ.ηSub i)).trans
            (add_le_add le_rfl hds)
          have htri6 := (abs_add_le ρ.δAlpha (ρ.δMul i)).trans (add_le_add hda hdm)
          have hu2 : u * u ≤ (1 / 8) * u := mul_le_mul_of_nonneg_right hu_le hu
          have hu3 : u * u * u ≤ (1 / 64) * u :=
            (mul_le_mul_of_nonneg_right hu2 hu).trans (by nlinarith only [hu2])
          linarith only [htri, htri2, htri3, htri4, htri5, htri6, h4, hu2, hu3, hu]
        have hf_eq : f_i - 1 = θβ * p + (p - 1) := by simp only [f_i, p]; ring
        have hp_abs : |p| ≤ 3 / 2 := by
          have := abs_add_le (p - 1) 1
          simpa using this.trans (by linarith only [hp_sub, hu_le])
        rw [hf_eq]
        calc |θβ * p + (p - 1)|
            ≤ |θβ| * |p| + |p - 1| := by simpa [abs_mul] using abs_add_le (θβ * p) (p - 1)
          _ ≤ |θβ| * (3 / 2) + 4 * u :=
              add_le_add (mul_le_mul_of_nonneg_left hp_abs (abs_nonneg _)) hp_sub
          _ ≤ 2 * |θβ| + 6 * u := by linarith only [abs_nonneg θβ, hu]
      have hdiff_eq : diff i = ρ.ηSub i * b i -
          (2 / nv ^ 2) * v_hat i * (f_i * Δt + (f_i - 1) * (v_hat ⬝ᵥ b)) := by
        simp only [diff, Pi.sub_apply, flHouseholderApplyVec, hβ_ne, ↓reduceIte,
          FloatingPoint.flSub_def, FloatingPoint.flMul_def, hP_apply i, t, Δt, f_i]
        rw [hβ_eq]
        ring
      rw [hdiff_eq]
      have hterm1 : |ρ.ηSub i * b i| ≤ u * |b i| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hηsub i) (abs_nonneg _)
      have hinner28 : |f_i * Δt + (f_i - 1) * (v_hat ⬝ᵥ b)| ≤
          28 * ((m + 1 : ℕ) : ℝ) * u * nv * nb := by
        have ht1 : |f_i * Δt| ≤ 3 * FloatingPoint.triGammaConst (m + 1) u * nv * nb := by
          rw [abs_mul]
          calc |f_i| * |Δt|
              ≤ 3 * (FloatingPoint.triGammaConst (m + 1) u * nv * nb) :=
                mul_le_mul hf_abs hΔt_abs (abs_nonneg _) (by norm_num)
            _ = 3 * FloatingPoint.triGammaConst (m + 1) u * nv * nb := by ring
        have ht2 : |(f_i - 1) * (v_hat ⬝ᵥ b)| ≤
            (4 * FloatingPoint.triGammaConst (m + 2) u + 6 * u) * (nv * nb) := by
          rw [abs_mul]
          exact mul_le_mul (by linarith only [hf_sub_abs, hθβ_abs]) hdot_cs (abs_nonneg _)
            (add_nonneg (mul_nonneg (by norm_num) hγ2_nn) (mul_nonneg (by norm_num) hu))
        have hm2_le' : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hu_le' : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hterm_a : 2 * ((m + 2 : ℕ) : ℝ) * u ≤ 4 * ((m + 1 : ℕ) : ℝ) * u :=
          mul_le_mul_of_nonneg_right (by linarith only [hm2_le']) hu
        have hterm_b : u ≤ ((m + 1 : ℕ) : ℝ) * u :=
          le_mul_of_one_le_left hu hu_le'
        have hnb_nn : 0 ≤ nv * nb := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        calc |f_i * Δt + (f_i - 1) * (v_hat ⬝ᵥ b)|
            ≤ |f_i * Δt| + |(f_i - 1) * (v_hat ⬝ᵥ b)| := abs_add_le _ _
          _ ≤ (3 * FloatingPoint.triGammaConst (m + 1) u +
                (4 * FloatingPoint.triGammaConst (m + 2) u + 6 * u)) * (nv * nb) := by
              nlinarith only [ht1, ht2]
          _ ≤ (3 * (2 * ((m + 1 : ℕ) : ℝ) * u) +
                (4 * (2 * ((m + 2 : ℕ) : ℝ) * u) + 6 * u)) * (nv * nb) := by
              exact mul_le_mul_of_nonneg_right (by linarith only [hγ1_le, hγ2_le]) hnb_nn
          _ ≤ (6 * ((m + 1 : ℕ) : ℝ) * u +
                (16 * ((m + 1 : ℕ) : ℝ) * u + 6 * ((m + 1 : ℕ) : ℝ) * u)) * (nv * nb) := by
              exact mul_le_mul_of_nonneg_right (by linarith only [hterm_a, hterm_b]) hnb_nn
          _ = 28 * ((m + 1 : ℕ) : ℝ) * u * nv * nb := by ring
      have hterm2 : |(2 / nv ^ 2) * v_hat i * (f_i * Δt + (f_i - 1) * (v_hat ⬝ᵥ b))| ≤
          (56 * ((m + 1 : ℕ) : ℝ) * u * nb / nv) * |v_hat i| := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos two_pos (sq_pos_of_pos hnv_pos))]
        calc (2 / nv ^ 2) * |v_hat i| * |f_i * Δt + (f_i - 1) * (v_hat ⬝ᵥ b)|
            ≤ (2 / nv ^ 2) * |v_hat i| * (28 * ((m + 1 : ℕ) : ℝ) * u * nv * nb) :=
              mul_le_mul_of_nonneg_left hinner28
                (mul_nonneg (div_nonneg two_pos.le (sq_nonneg _)) (abs_nonneg _))
          _ = (56 * ((m + 1 : ℕ) : ℝ) * u * nb / nv) * |v_hat i| := by
              field_simp; ring
      exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)
    set c : ℝ := 56 * ((m + 1 : ℕ) : ℝ) * u * nb / nv
    have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num) (Nat.cast_nonneg _)) hu) (norm_nonneg _)) hnv_pos.le
    let bAbs : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun i ↦ |b i|)
    let vAbs : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun i ↦ |v_hat i|)
    have hbAbs : ‖bAbs‖ = nb := by
      rw [← Real.sqrt_sq (norm_nonneg bAbs), norm_toLp_sq_fin]
      simp only [sq_abs]
      rw [← norm_toLp_sq_fin b, Real.sqrt_sq (norm_nonneg bL)]
    have hvAbs : ‖vAbs‖ = nv := by
      rw [← Real.sqrt_sq (norm_nonneg vAbs), norm_toLp_sq_fin]
      simp only [sq_abs]
      rw [← norm_toLp_sq_fin v_hat, Real.sqrt_sq (norm_nonneg vL)]
    have hnorm_sq : ∑ i : Fin (m + 1), (diff i) ^ 2 ≤
        ‖u • bAbs + c • vAbs‖ ^ 2 := by
      rw [norm_toLp_sq_fin]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : |diff i| ≤ (u • bAbs + c • vAbs).ofLp i := by
        simpa [bAbs, vAbs] using hdiff_bound i
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hi 2
      simpa [sq_abs] using hsq
    have hnorm_le : ‖WithLp.toLp 2 diff‖ ≤ ‖u • bAbs + c • vAbs‖ :=
      norm_toLp_le_of_mul_norm (norm_nonneg _) hnorm_sq
    have htri : ‖u • bAbs + c • vAbs‖ ≤ u * nb + c * nv := by
      calc ‖u • bAbs + c • vAbs‖
          ≤ ‖u • bAbs‖ + ‖c • vAbs‖ := norm_add_le _ _
        _ = u * nb + c * nv := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hc_nn,
              hbAbs, hvAbs]
    have hcnv : c * nv = 56 * ((m + 1 : ℕ) : ℝ) * u * nb := by
      simp only [c]; field_simp
    have hm1_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hu_le_m1 : u * nb ≤ ((m + 1 : ℕ) : ℝ) * u * nb :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hu hm1_ge) (norm_nonneg bL)
    have hpos_m1 : 0 ≤ ((m + 1 : ℕ) : ℝ) * u * nb :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hu) (norm_nonneg bL)
    linarith only [hnorm_le, htri, hcnv, hu_le_m1, hpos_m1]

end HouseholderPrimitives

end Papers.arxiv_2405_18363
