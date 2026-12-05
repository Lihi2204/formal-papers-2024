module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Lotito, Miriam Aquaro, Chiara
   Marullo, "Learning in Associative Networks through Pavlovian Dynamics", arXiv:2405.03823
   (v1), https://arxiv.org/abs/2405.03823. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03823.Defs
public import Papers.arxiv_2405_03823.StochasticDynamics
public import PaperLib.Analysis.Matrix.BauerHouseholder

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Dreaming Prescription, Mixed-Family Kernels, Mattis Magnetization, and Power-Law Patterns

Formalization of Sections `\ref{sec:dreaming}` and `\ref{sec:experiment}` (`arXiv:2405.03823v1`,
lines 449–630): Kanter–Sompolinsky dreaming kernel, line 503 erratum and strong-field limit,
two- and multi-family mixtures, Mattis magnetization, power-law patterns, and an `N = 2, K = 2`
witness.
-/

namespace Papers.arxiv_2405_03823
open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder NNReal Topology
public section
noncomputable section

section DreamingKernel
/-- Symmetry of `patternCorrelationMatrix ξ`. -/
theorem patternCorrelationMatrix_isSymm {N K : ℕ} (ξ : Fin K → Fin N → ℝ) :
    (patternCorrelationMatrix ξ).IsSymm := by
  ext μ ν; simp only [Matrix.transpose_apply, patternCorrelationMatrix_apply]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ mul_comm _ _)
/-- Hermiticity of `patternCorrelationMatrix ξ`. -/
theorem patternCorrelationMatrix_isHermitian {N K : ℕ} (ξ : Fin K → Fin N → ℝ) :
    (patternCorrelationMatrix ξ).IsHermitian :=
  (Matrix.conjTranspose_eq_transpose_of_trivial _).trans (patternCorrelationMatrix_isSymm ξ)
private theorem patternCorrelationMatrix_quadForm {N K : ℕ} (ξ : Fin K → Fin N → ℝ)
    (x : Fin K → ℝ) : star x ⬝ᵥ (patternCorrelationMatrix ξ *ᵥ x) =
      (1 / (N : ℝ)) * ∑ i : Fin N, (∑ μ : Fin K, x μ * ξ μ i) ^ 2 := by
  simp only [dotProduct, mulVec, patternCorrelationMatrix_apply, star_trivial]
  calc ∑ μ, x μ * ∑ ν, ((1 / (N : ℝ)) * ∑ i, ξ μ i * ξ ν i) * x ν
      = ∑ μ, ∑ ν, ∑ i, (1 / (N : ℝ)) * ((x μ * ξ μ i) * (x ν * ξ ν i)) := by
        refine sum_congr rfl fun _ _ ↦ ?_; simp_rw [mul_sum, sum_mul, mul_sum]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by simp_rw [sq, sum_mul, mul_sum]
/-- Positive semidefiniteness of `patternCorrelationMatrix ξ` for `0 < N`. -/
theorem patternCorrelationMatrix_posSemidef {N K : ℕ} (hN : 0 < N) (ξ : Fin K → Fin N → ℝ) :
    (patternCorrelationMatrix ξ).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (patternCorrelationMatrix_isHermitian ξ) fun x ↦ by
    rw [patternCorrelationMatrix_quadForm]
    exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_pos.mpr hN).le) (by positivity)
/-- Positive definiteness of `patternCorrelationMatrix ξ` for `0 < N` and independent `ξ`. -/
theorem patternCorrelationMatrix_posDef_of_linearIndependent {N K : ℕ} (hN : 0 < N)
    {ξ : Fin K → Fin N → ℝ} (hξ : LinearIndependent ℝ ξ) : (patternCorrelationMatrix ξ).PosDef :=
  .of_dotProduct_mulVec_pos (patternCorrelationMatrix_isHermitian ξ) fun x hx ↦ by
    rw [patternCorrelationMatrix_quadForm]
    refine mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hN)) (lt_of_le_of_ne (by positivity)
      fun hz ↦ hx <| funext <| Fintype.linearIndependent_iff.mp hξ x <| funext fun i ↦ by
        have := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hz.symm i (mem_univ i)
        simpa [Finset.sum_apply, smul_eq_mul] using sq_eq_zero_iff.mp this)
private theorem cfcSqrt_inv_isSymm {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    (CFC.sqrt C⁻¹).IsSymm := by
  simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C⁻¹)).isHermitian.eq
/-- Factorization of `dreamingKernel ξ` in terms of `rotatedPattern ξ` (`eq:dreaming`). -/
theorem dreamingKernel_eq_rotatedPattern {N K : ℕ} {ξ : Fin K → Fin N → ℝ}
    (hC : (patternCorrelationMatrix ξ).PosDef) (i j : Fin N) : dreamingKernel ξ i j =
      (1 / (K : ℝ)) * ∑ μ : Fin K, rotatedPattern ξ μ i * rotatedPattern ξ μ j := by
  let S := CFC.sqrt (patternCorrelationMatrix ξ)⁻¹
  have hS : S * S = _ := CFC.sqrt_mul_sqrt_self _ hC.inv.posSemidef.nonneg
  rw [dreamingKernel_apply]; congr 1; symm; simp_rw [rotatedPattern_def, sum_mul, mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun ν₁ _ ↦ ?_; rw [sum_comm]
  refine sum_congr rfl fun ν₂ _ ↦ ?_
  calc ∑ μ, S μ ν₁ * ξ ν₁ i * (S μ ν₂ * ξ ν₂ j)
      = ∑ μ, ξ ν₁ i * (S ν₁ μ * S μ ν₂) * ξ ν₂ j := sum_congr rfl fun μ _ ↦ by
        rw [show S μ ν₁ = S ν₁ μ from congrFun (congrFun (cfcSqrt_inv_isSymm _) ν₁) μ]; ring
    _ = _ := by simp_rw [← sum_mul, ← mul_sum, ← Matrix.mul_apply, hS]
/-- Orthonormality of `rotatedPattern ξ μ` when `patternCorrelationMatrix ξ` is `PosDef`. -/
theorem rotatedPattern_orthonormal_sum {N K : ℕ} {ξ : Fin K → Fin N → ℝ}
    (hC : (patternCorrelationMatrix ξ).PosDef) (μ ν : Fin K) :
    ∑ i : Fin N, rotatedPattern ξ μ i * rotatedPattern ξ ν i = if μ = ν then (N : ℝ) else 0 := by
  let S := CFC.sqrt (patternCorrelationMatrix ξ)⁻¹
  have hN : 0 < N := by_contra fun h ↦ by
    have hz : patternCorrelationMatrix ξ = 0 := by
      ext a b; simp [patternCorrelationMatrix_apply, Nat.eq_zero_of_not_pos h]
    simpa [hz] using hC.dotProduct_mulVec_pos (x := Pi.single μ 1) fun h0 ↦ by
      simpa using congrFun h0 μ
  have heq : (1 / (N : ℝ)) * ∑ i, rotatedPattern ξ μ i * rotatedPattern ξ ν i =
      (S * patternCorrelationMatrix ξ * S) μ ν := by
    simp_rw [rotatedPattern_def, Matrix.mul_apply, patternCorrelationMatrix_apply]
    calc (1 / (N : ℝ)) * ∑ i, (∑ α, S μ α * ξ α i) * ∑ β, S ν β * ξ β i
        = ∑ i, ∑ α, ∑ β, S μ α * ((1 / (N : ℝ)) * (ξ α i * ξ β i)) * S β ν := by
          rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_; simp_rw [sum_mul, mul_sum]
          refine sum_congr rfl fun α _ ↦ sum_congr rfl fun β _ ↦ ?_
          rw [show S ν β = S β ν from congrFun (congrFun (cfcSqrt_inv_isSymm _) β) ν]; ring
      _ = _ := by
          simp_rw [mul_sum, sum_mul]; rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
          exact sum_congr rfl fun _ _ ↦ sum_comm
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hres := congrArg ((N : ℝ) * ·)
    (heq.trans (by rw [hC.sqrt_inv_mul_self_mul_sqrt_inv, Matrix.one_apply]))
  simp only [← mul_assoc, mul_one_div_cancel hNne, one_mul] at hres; simpa [mul_ite] using hres
/-- Squared Euclidean norm of each rotated pattern vector equals `N`. -/
theorem rotatedPattern_sq_sum {N K : ℕ} {ξ : Fin K → Fin N → ℝ}
    (hC : (patternCorrelationMatrix ξ).PosDef) (μ : Fin K) :
    ∑ i : Fin N, (rotatedPattern ξ μ i) ^ 2 = (N : ℝ) :=
  by simpa [sq] using rotatedPattern_orthonormal_sum hC μ μ
/-- Euclidean norm of each rotated pattern vector equals `√N`. -/
theorem rotatedPattern_norm {N K : ℕ} {ξ : Fin K → Fin N → ℝ}
    (hC : (patternCorrelationMatrix ξ).PosDef) (μ : Fin K) :
    Real.sqrt (∑ i : Fin N, (rotatedPattern ξ μ i) ^ 2) = Real.sqrt (N : ℝ) :=
  by rw [rotatedPattern_sq_sum hC μ]
/-- Kanter–Sompolinsky eigenpattern property: `dreamingKernel ξ *ᵥ ξ lam = (N / K) • ξ lam`. -/
theorem dreamingKernel_mulVec_pattern {N K : ℕ} (hN : 0 < N) {ξ : Fin K → Fin N → ℝ}
    (hC : (patternCorrelationMatrix ξ).PosDef) (lam : Fin K) :
    dreamingKernel ξ *ᵥ ξ lam = ((N : ℝ) / (K : ℝ)) • ξ lam := by
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hinv : _ = (1 : Matrix (Fin K) (Fin K) ℝ) :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, dreamingKernel_apply]
  calc ∑ j, ((1 / (K : ℝ)) * ∑ μ, ∑ ν, ξ μ i * (patternCorrelationMatrix ξ)⁻¹ μ ν * ξ ν j) *
        ξ lam j = ∑ μ, ∑ ν, ∑ j, ((N : ℝ) / (K : ℝ)) * (ξ μ i *
        ((patternCorrelationMatrix ξ)⁻¹ μ ν * ((1 / (N : ℝ)) * (ξ ν j * ξ lam j)))) := by
        rw [sum_congr rfl fun _ _ ↦ ?_, sum_comm]; · exact sum_congr rfl fun _ _ ↦ sum_comm
        · simp_rw [mul_assoc, sum_mul, mul_sum]
          exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by field_simp
    _ = _ := by
        simp_rw [← mul_sum, ← patternCorrelationMatrix_apply, ← Matrix.mul_apply, hinv]
        simp [Matrix.one_apply]
end DreamingKernel

section DreamingNormalizationAndDynamics
/-- Erratum counterexample (line 503): for `N = 2`, `H ≡ 2`, `‖H / V‖ = 4√2 ≠ √2`. -/
theorem dreamingNormFactorLiteral_counterexample :
    let H : Fin 2 → ℝ := fun _ ↦ 2
    dreamingNormFactorLiteral H = 1 / 2 ∧
      Real.sqrt (∑ i : Fin 2, (H i / dreamingNormFactorLiteral H) ^ 2) = 4 * Real.sqrt 2 ∧
      Real.sqrt (∑ i : Fin 2, (H i / dreamingNormFactorLiteral H) ^ 2) ≠ Real.sqrt 2 := by
  intro H
  have hV : dreamingNormFactorLiteral H = 1 / 2 := by
    rw [dreamingNormFactorLiteral_def, Fin.sum_univ_two]; norm_num [H]
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]; field_simp
  have hnorm : Real.sqrt (∑ i : Fin 2, (H i / dreamingNormFactorLiteral H) ^ 2) =
      4 * Real.sqrt 2 := by
    rw [hV, Fin.sum_univ_two]; norm_num [H]; rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  exact ⟨hV, hnorm, by rw [hnorm]; linarith [Real.sqrt_pos.mpr zero_lt_two]⟩
/-- Repaired normalization: for `0 < N` and `H ≠ 0`, `∑ i, (H i / dreamingNormFactor H)^2 = N`. -/
theorem sum_sq_div_dreamingNormFactor_eq {N : ℕ} (hN : 0 < N) {H : Fin N → ℝ} (hH : H ≠ 0) :
    ∑ i : Fin N, (H i / dreamingNormFactor H) ^ 2 = (N : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hH
  have hsp : 0 < ∑ i : Fin N, H i ^ 2 :=
    sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, mem_univ _, sq_pos_of_ne_zero hi₀⟩
  simp_rw [show ∀ i, (H i / dreamingNormFactor H) ^ 2 = ((N : ℝ) / ∑ k, H k ^ 2) * H i ^ 2 from
    fun i ↦ by rw [dreamingNormFactor_def, div_div_eq_mul_div, div_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_pos.mpr hN).le, Real.sq_sqrt hsp.le]; ring, ← mul_sum]
  exact div_mul_cancel₀ (N : ℝ) hsp.ne'
/-- Repaired Euclidean norm identity: `Real.sqrt (∑ i, (H i / dreamingNormFactor H)^2) = √N`. -/
theorem norm_div_dreamingNormFactor_eq_sqrt {N : ℕ} (hN : 0 < N) {H : Fin N → ℝ} (hH : H ≠ 0) :
    Real.sqrt (∑ i : Fin N, (H i / dreamingNormFactor H) ^ 2) = Real.sqrt (N : ℝ) :=
  sum_sq_div_dreamingNormFactor_eq hN hH ▸ rfl
private theorem abs_div_dreamingNormFactor_le_sqrt {N : ℕ} (hN : 0 < N) {H : Fin N → ℝ}
    (hH : H ≠ 0) (i : Fin N) : |H i / dreamingNormFactor H| ≤ Real.sqrt (N : ℝ) :=
  Real.abs_le_sqrt (sum_sq_div_dreamingNormFactor_eq hN hH ▸ single_le_sum
    (f := fun j : Fin N ↦ (H j / dreamingNormFactor H) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i))
/-- Normalized total field `(r i + u * hTilde i) / dreamingNormFactor (...)` (`eq:J_dream`). -/
def dreamingTotalField_normalized {N : ℕ} (r hTilde : Fin N → ℝ) (u : ℝ) (i : Fin N) : ℝ :=
  (r i + u * hTilde i) / dreamingNormFactor (fun k ↦ r k + u * hTilde k)
/-- Definitional unfolding of `dreamingTotalField_normalized`. -/
theorem dreamingTotalField_normalized_def {N : ℕ} (r hTilde : Fin N → ℝ) (u : ℝ) (i : Fin N) :
    dreamingTotalField_normalized r hTilde u i =
      (r i + u * hTilde i) / dreamingNormFactor (fun k ↦ r k + u * hTilde k) := by rfl
private theorem threshold_props {A C u : ℝ} (hu : max (max A 1) (C + 1) ≤ u) :
    1 ≤ u ∧ A ≤ u ∧ C < u :=
  ⟨(le_max_right _ _).trans ((le_max_left _ _).trans hu), (le_max_left _ _).trans
    ((le_max_left _ _).trans hu), (lt_add_one C).trans_le ((le_max_right _ _).trans hu)⟩
/-- Uniform strong-field error bound for `dreamingTotalField_normalized`. -/
theorem abs_dreamingTotalField_normalized_sub_le {N : ℕ} (hN : 0 < N) {r hTilde : Fin N → ℝ}
    (hh : ∑ k : Fin N, hTilde k ^ 2 = (N : ℝ)) {R : ℝ} (hR : 0 ≤ R) (hr : ∀ k : Fin N, |r k| ≤ R)
    {u : ℝ} (hu1 : 1 ≤ u) (hu2 : 4 * R * Real.sqrt (N : ℝ) ≤ u) :
    (fun k ↦ r k + u * hTilde k) ≠ 0 ∧
      ∀ i : Fin N, |dreamingTotalField_normalized r hTilde u i - hTilde i| ≤
        2 * (R + 2 * (N : ℝ) * R + Real.sqrt (N : ℝ) * R ^ 2) / u := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  let sN := Real.sqrt (N : ℝ); have hsN_pos : 0 < sN := Real.sqrt_pos.mpr hNpos
  have hsN_sq : sN ^ 2 = N := Real.sq_sqrt hNpos.le; let H (k) := r k + u * hTilde k
  have hh_le (k) : |hTilde k| ≤ sN :=
    Real.abs_le_sqrt (hh ▸ single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ k))
  have hH_sum : ∑ k, H k ^ 2 = u ^ 2 * N + 2 * u * ∑ k, r k * hTilde k + ∑ k, r k ^ 2 := by
    simp_rw [show ∀ k, H k ^ 2 = u ^ 2 * hTilde k ^ 2 + 2 * u * (r k * hTilde k) + r k ^ 2 from
      fun k ↦ by dsimp [H]; ring, sum_add_distrib, ← mul_sum, hh]
  have hcross : |∑ k, r k * hTilde k| ≤ (N : ℝ) * R * sN := (abs_sum_le_sum_abs _ _).trans <|
    (sum_le_sum (g := fun _ ↦ R * sN) fun k _ ↦ (abs_mul _ _).trans_le (mul_le_mul (hr k)
      (hh_le k) (abs_nonneg _) hR)).trans_eq (by simp [mul_assoc])
  have hS_lo : (1 / 2 : ℝ) * u * sN ≤ Real.sqrt (∑ k, H k ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * u * sN), mul_pow, mul_pow, hsN_sq]
    refine Real.sqrt_le_sqrt ?_; linarith [hH_sum, sum_nonneg (s := univ) fun k _ ↦
      sq_nonneg (r k), mul_nonneg (sq_nonneg u) hNpos.le, mul_le_mul_of_nonneg_left
      (abs_le.mp hcross).1 (by positivity : 0 ≤ 2 * u), mul_le_mul_of_nonneg_left hu2
      (by positivity : 0 ≤ (1 / 2 : ℝ) * u * N)]
  have hS_pos : 0 < Real.sqrt (∑ k, H k ^ 2) := lt_of_lt_of_le (by positivity) hS_lo
  refine ⟨fun h0 ↦ hS_pos.ne' (by simp [show ∀ k, H k = 0 from congrFun h0]), fun i ↦ ?_⟩
  let S := Real.sqrt (∑ k, H k ^ 2); have hSne : S ≠ 0 := hS_pos.ne'
  have hdiff_id : dreamingTotalField_normalized r hTilde u i - hTilde i =
      (r i * sN + hTilde i * (u * sN - S)) / S := by
    rw [dreamingTotalField_normalized_def]; change H i / dreamingNormFactor H - hTilde i = _
    rw [dreamingNormFactor_def H, div_div_eq_mul_div]; field_simp; dsimp [H]; ring
  have hS_diff : |u * sN - S| ≤ 2 * (N : ℝ) * R + sN * R ^ 2 := by
    refine le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hS_pos.le)
      (abs_nonneg _)).trans ?_) (mul_pos hu_pos hsN_pos)
    have hdiff_sq : (u * sN - S) * (u * sN + S) =
        -(2 * u * ∑ k, r k * hTilde k + ∑ k, r k ^ 2) := by
      rw [show (u * sN - S) * (u * sN + S) = (u * sN) ^ 2 - S ^ 2 by ring, mul_pow, hsN_sq,
        Real.sq_sqrt (by positivity), hH_sum]; ring
    rw [← abs_of_pos (by positivity : 0 < u * sN + S), ← abs_mul, hdiff_sq, abs_neg]
    have hsr : ∑ k, r k ^ 2 ≤ u * ((N : ℝ) * R ^ 2) := ((sum_le_sum (g := fun _ ↦ R ^ 2) fun k
      _ ↦ sq_le_sq.mpr (by simpa [abs_of_nonneg hR] using hr k)).trans_eq (by simp)).trans
      (le_mul_of_one_le_left (by positivity) hu1)
    have h1 : |2 * u * ∑ k, r k * hTilde k| ≤ 2 * u * ((N : ℝ) * R * sN) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hcross (by positivity)
    linarith [abs_add_le (2 * u * ∑ k, r k * hTilde k) (∑ k, r k ^ 2), abs_of_nonneg
      (sum_nonneg (s := univ) fun k _ ↦ sq_nonneg (r k)), show 2 * u * ((N : ℝ) * R * sN) + u *
      ((N : ℝ) * R ^ 2) = (2 * N * R + sN * R ^ 2) * (u * sN) by rw [← hsN_sq]; ring]
  have hnum : |r i * sN + hTilde i * (u * sN - S)| ≤ sN * (R + 2 * N * R + sN * R ^ 2) :=
    (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul, abs_of_pos hsN_pos]
      linarith [mul_le_mul_of_nonneg_right (hr i) hsN_pos.le,
        mul_le_mul (hh_le i) hS_diff (abs_nonneg _) hsN_pos.le]
  rw [hdiff_id, abs_div, abs_of_pos hS_pos]
  exact (div_le_div₀ (by positivity) hnum (by positivity) hS_lo).trans_eq <|
    by dsimp [sN]; field_simp
/-- Strong-field limit `u → ∞` for `dreamingTotalField_normalized` (`eq:J_dream`). -/
theorem tendsto_dreamingTotalField_normalized {N : ℕ} (hN : 0 < N) (r : Fin N → ℝ)
    {hTilde : Fin N → ℝ} (hh : ∑ k : Fin N, hTilde k ^ 2 = (N : ℝ)) (i : Fin N) :
    Tendsto (fun u ↦ dreamingTotalField_normalized r hTilde u i) atTop (𝓝 (hTilde i)) := by
  let R := ∑ k : Fin N, |r k|; let C := 2 * (R + 2 * (N : ℝ) * R + Real.sqrt (N : ℝ) * R ^ 2)
  rw [Metric.tendsto_atTop]; intro δ hδ
  refine ⟨max (max (4 * R * Real.sqrt (N : ℝ)) 1) (C / δ + 1), fun u hu ↦ ?_⟩
  obtain ⟨hu1, hu2, huC⟩ := threshold_props hu; rw [Real.dist_eq]
  exact ((abs_dreamingTotalField_normalized_sub_le hN hh (sum_nonneg fun _ _ ↦ abs_nonneg _)
    (fun k ↦ single_le_sum (f := fun k ↦ |r k|) (fun _ _ ↦ abs_nonneg _) (mem_univ k))
    hu1 hu2).2 i).trans_lt ((div_lt_iff₀ (zero_lt_one.trans_le hu1)).mpr <|
      by linarith [(div_lt_iff₀ hδ).mp huC])
private theorem abs_convex_comb_le {ε M a b : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : |a| ≤ M)
    (hb : |b| ≤ M) : |(1 - ε) * a + ε * b| ≤ M :=
  ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε1),
    abs_of_nonneg hε0])).trans ((add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hε1))
    (mul_le_mul_of_nonneg_left hb hε0)).trans_eq (by ring))
private theorem abs_dreamingSynapseStep_le {N : ℕ} (hN : 0 < N) {ε β M : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hβ : 0 ≤ β) (hM : (N : ℝ) * Real.tanh β ≤ M) {H : Fin N → ℝ} (hH : H ≠ 0)
    {J : Matrix (Fin N) (Fin N) ℝ} (i j : Fin N) (hJ : |J i j| ≤ M) :
    |dreamingSynapseStep ε β H (dreamingNormFactor H) J i j| ≤ M := by
  rw [dreamingSynapseStep_apply]; have htanh := Real.tanh_nonneg hβ
  refine abs_convex_comb_le hε0 hε1 hJ (le_trans ?_ hM)
  rw [abs_mul, abs_mul, abs_of_nonneg htanh, show (N : ℝ) * Real.tanh β = Real.sqrt (N : ℝ) *
    Real.sqrt (N : ℝ) * Real.tanh β by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_div_dreamingNormFactor_le_sqrt hN hH i)
    (abs_div_dreamingNormFactor_le_sqrt hN hH j) (abs_nonneg _) (Real.sqrt_nonneg _)) htanh
/-- Uniform-in-`n` trajectory bound for any dreaming synaptic sequence with `H_n ≠ 0`. -/
theorem dreamingSynapseSeq_abs_le {N : ℕ} (hN : 0 < N) {ε β : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hβ : 0 ≤ β) (HSeq : ℕ → Fin N → ℝ) (hH : ∀ n, HSeq n ≠ 0)
    (JSeq : ℕ → Matrix (Fin N) (Fin N) ℝ) (hstep : ∀ n, JSeq (n + 1) = dreamingSynapseStep ε β
      (HSeq n) (dreamingNormFactor (HSeq n)) (JSeq n)) (n : ℕ) (i j : Fin N) :
    |JSeq n i j| ≤ max |JSeq 0 i j| ((N : ℝ) * Real.tanh β) := by
  induction n with | zero => exact le_max_left _ _ | succ n ih =>
    rw [hstep n]; exact abs_dreamingSynapseStep_le hN hε0 hε1 hβ (le_max_right _ _) (hH n) i j ih
/-- Coupled discrete-time dreaming step `(J, σ) ↦ (J', σ')` driven by `rotatedPattern ξ μ`. -/
def dreamingProcessStep {N K : ℕ} (ε β u : ℝ) (ξ : Fin K → Fin N → ℝ) (μ : Fin K)
    (state : Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ)) :
    Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ) :=
  let H := dreamingTotalField state.1 state.2 u (rotatedPattern ξ μ)
  (dreamingSynapseStep ε β H (dreamingNormFactor H) state.1, fun i ↦ Real.tanh (β * H i))
/-- Definitional unfolding of `dreamingProcessStep`. -/
theorem dreamingProcessStep_def {N K : ℕ} (ε β u : ℝ) (ξ : Fin K → Fin N → ℝ) (μ : Fin K)
    (state : Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ)) : dreamingProcessStep ε β u ξ μ state =
      let H := dreamingTotalField state.1 state.2 u (rotatedPattern ξ μ)
      (dreamingSynapseStep ε β H (dreamingNormFactor H) state.1, fun i ↦ Real.tanh (β * H i)) :=
  by rfl
/-- Coupled discrete-time dreaming trajectory `(J^(n)(ω), σ^(n)(ω))`. -/
def dreamingTrajectory {Ω : Type*} {N K : ℕ} (ε β u : ℝ) (ξ : Fin K → Fin N → ℝ)
    (μSeq : ℕ → Ω → Fin K) (J₀ : Matrix (Fin N) (Fin N) ℝ) (σ₀ : Fin N → ℝ) :
    ℕ → Ω → Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ)
  | 0, _ => (J₀, σ₀)
  | n + 1, ω => dreamingProcessStep ε β u ξ (μSeq n ω) (dreamingTrajectory ε β u ξ μSeq J₀ σ₀ n ω)
/-- Initial value of `dreamingTrajectory` at `n = 0`. -/
@[simp, grind =] theorem dreamingTrajectory_zero {Ω : Type*} {N K : ℕ} (ε β u : ℝ)
    (ξ : Fin K → Fin N → ℝ) (μSeq : ℕ → Ω → Fin K) (J₀ : Matrix (Fin N) (Fin N) ℝ)
    (σ₀ : Fin N → ℝ) (ω : Ω) : dreamingTrajectory ε β u ξ μSeq J₀ σ₀ 0 ω = (J₀, σ₀) := by rfl
/-- Recursive step of `dreamingTrajectory`. -/
@[simp, grind =] theorem dreamingTrajectory_succ {Ω : Type*} {N K : ℕ} (ε β u : ℝ)
    (ξ : Fin K → Fin N → ℝ) (μSeq : ℕ → Ω → Fin K) (J₀ : Matrix (Fin N) (Fin N) ℝ)
    (σ₀ : Fin N → ℝ) (n : ℕ) (ω : Ω) : dreamingTrajectory ε β u ξ μSeq J₀ σ₀ (n + 1) ω =
      dreamingProcessStep ε β u ξ (μSeq n ω) (dreamingTrajectory ε β u ξ μSeq J₀ σ₀ n ω) :=
  by rfl
private theorem measurable_dreamingTrajectory_pair {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (ε β u : ℝ) (ξ : Fin K → Fin N → ℝ) {μSeq : ℕ → Ω → Fin K} (hμ : ∀ k, Measurable (μSeq k))
    (J₀ : Matrix (Fin N) (Fin N) ℝ) (σ₀ : Fin N → ℝ) (m : ℕ) :
    (∀ i j, Measurable fun ω ↦ (dreamingTrajectory ε β u ξ μSeq J₀ σ₀ m ω).1 i j) ∧
      (∀ i, Measurable fun ω ↦ (dreamingTrajectory ε β u ξ μSeq J₀ σ₀ m ω).2 i) := by
  induction m with
  | zero => exact ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  | succ m ih =>
    let H (ω : Ω) := dreamingTotalField (dreamingTrajectory ε β u ξ μSeq J₀ σ₀ m ω).1
      (dreamingTrajectory ε β u ξ μSeq J₀ σ₀ m ω).2 u (rotatedPattern ξ (μSeq m ω))
    have hH (i) : Measurable (fun ω ↦ H ω i) := by
      simp_rw [H, dreamingTotalField_apply]
      have hr (k) : Measurable fun ω ↦ rotatedPattern ξ (μSeq m ω) k :=
        (Measurable.of_discrete (f := fun x ↦ rotatedPattern ξ x k)).comp (hμ m)
      exact (Finset.measurable_sum _ fun l _ ↦ (ih.1 i l).mul (ih.2 l)).add
        (measurable_const.mul (hr i))
    have hV : Measurable (fun ω ↦ dreamingNormFactor (H ω)) := by
      simp_rw [dreamingNormFactor_def]
      exact (Finset.measurable_sum _ fun l _ ↦ (hH l).pow_const 2).sqrt.div measurable_const
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [dreamingTrajectory_succ, dreamingProcessStep_def, dreamingSynapseStep_apply]
      change Measurable fun ω ↦ (1 - ε) * (dreamingTrajectory ε β u ξ μSeq J₀ σ₀ m ω).1 i j +
        ε * ((H ω i / dreamingNormFactor (H ω)) * (H ω j / dreamingNormFactor (H ω)) *
        Real.tanh β)
      exact (measurable_const.mul (ih.1 i j)).add
        (measurable_const.mul ((((hH i).div hV).mul ((hH j).div hV)).mul measurable_const))
    · simp only [dreamingTrajectory_succ, dreamingProcessStep_def]
      change Measurable fun ω ↦ Real.tanh (β * H ω i)
      exact Real.continuous_tanh.measurable.comp (measurable_const.mul (hH i))
/-- Measurability of every entry `(dreamingTrajectory ... n ω).1 i j`. -/
theorem measurable_dreamingTrajectory_entry {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (ε β u : ℝ) (ξ : Fin K → Fin N → ℝ) {μSeq : ℕ → Ω → Fin K} (hμ : ∀ k, Measurable (μSeq k))
    (J₀ : Matrix (Fin N) (Fin N) ℝ) (σ₀ : Fin N → ℝ) (n : ℕ) (i j : Fin N) :
    Measurable fun ω ↦ (dreamingTrajectory ε β u ξ μSeq J₀ σ₀ n ω).1 i j :=
  (measurable_dreamingTrajectory_pair ε β u ξ hμ J₀ σ₀ n).1 i j
private theorem dreamingField_r_bound {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {J : Matrix (Fin N) (Fin N) ℝ} (hJ : ∀ k l, |J k l| ≤ M) {σ : Fin N → ℝ} (hσ : ∀ l, |σ l| ≤ 1)
    (k : Fin N) : |∑ l ∈ Finset.univ.erase k, J k l * σ l| ≤ (N : ℝ) * M :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ ↦ M) fun l _ ↦ by
    rw [abs_mul]; exact (mul_le_mul (hJ k l) (hσ l) (abs_nonneg _) hM).trans_eq (mul_one M)).trans
    ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ ↦ hM).trans_eq (by simp)))
private theorem abs_dreaming_prod_sub_le {N : ℕ} (hN : 0 < N) {β C u : ℝ} (hβ : 0 ≤ β)
    {H hTilde : Fin N → ℝ} (hH : H ≠ 0) (hh : ∑ k : Fin N, hTilde k ^ 2 = (N : ℝ))
    (hbd : ∀ k : Fin N, |H k / dreamingNormFactor H - hTilde k| ≤ C / u) (i j : Fin N) :
    |(H i / dreamingNormFactor H) * (H j / dreamingNormFactor H) * Real.tanh β -
      hTilde i * hTilde j * Real.tanh β| ≤ 2 * Real.sqrt (N : ℝ) * (C / u) * Real.tanh β := by
  let V := dreamingNormFactor H; let sN := Real.sqrt (N : ℝ); have htanh := Real.tanh_nonneg hβ
  have hB : |hTilde j| ≤ sN :=
    Real.abs_le_sqrt (hh ▸ single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ j))
  rw [show (H i / V) * (H j / V) * Real.tanh β - hTilde i * hTilde j * Real.tanh β =
    ((H i / V - hTilde i) * hTilde j + (H i / V) * (H j / V - hTilde j)) * Real.tanh β by ring,
    abs_mul, abs_of_nonneg htanh]
  refine (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul]))
    htanh).trans ((mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul (hbd i) hB (abs_nonneg _)
      ((abs_nonneg _).trans (hbd i))) (mul_le_mul (abs_div_dreamingNormFactor_le_sqrt hN hH i)
      (hbd j) (abs_nonneg _) (Real.sqrt_nonneg _))) htanh).trans_eq (by ring))
/-- Strong-field stationary expectation convergence for `dreamingTrajectory`. -/
theorem tendsto_expect_dreamingTrajectory_near {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N K : ℕ} (hN : 0 < N) {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hβ : 0 ≤ β) {ξ : Fin K → Fin N → ℝ} (hC : (patternCorrelationMatrix ξ).PosDef)
    {μSeq : ℕ → Ω → Fin K} (hμ : ∀ k, Measurable (μSeq k)) (p : PMF (Fin K))
    (hmap : ∀ n, P.map (μSeq n) = p.toMeasure) (J₀ : Matrix (Fin N) (Fin N) ℝ)
    {σ₀ : Fin N → ℝ} (hσ₀ : ∀ i, |σ₀ i| ≤ 1) (i j : Fin N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : ℝ, ∀ u ≥ U, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      |(∫ ω, (dreamingTrajectory ε β u ξ μSeq J₀ σ₀ n ω).1 i j ∂P) - ∑ μ : Fin K,
        (p μ).toReal * rotatedPattern ξ μ i * rotatedPattern ξ μ j * Real.tanh β| < δ := by
  let B₀ := ∑ a : Fin N, ∑ b : Fin N, |J₀ a b|; let M := max B₀ ((N : ℝ) * Real.tanh β)
  let R := (N : ℝ) * M; let C := 2 * (R + 2 * (N : ℝ) * R + Real.sqrt (N : ℝ) * R ^ 2)
  let C_tot := 4 * Real.sqrt (N : ℝ) * C * Real.tanh β
  have hB₀ (a b) : |J₀ a b| ≤ B₀ := (single_le_sum (f := fun b ↦ |J₀ a b|)
    (fun _ _ ↦ abs_nonneg _) (mem_univ b)).trans (single_le_sum (f := fun a ↦ ∑ b, |J₀ a b|)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ a))
  have hM : 0 ≤ M := le_max_of_le_right (mul_nonneg (Nat.cast_nonneg N) (Real.tanh_nonneg hβ))
  refine ⟨max (max (4 * R * Real.sqrt (N : ℝ)) 1) (C_tot / δ + 1), fun u hu ↦ ?_⟩
  obtain ⟨hu1, hu2, huC⟩ := threshold_props hu
  set tr := dreamingTrajectory ε β u ξ μSeq J₀ σ₀
  have hUbd : ∀ n ω, (∀ a b, |(tr n ω).1 a b| ≤ M) ∧ (∀ a, |(tr n ω).2 a| ≤ 1) := fun n ω ↦ by
    induction n with
    | zero => exact ⟨fun a b ↦ (hB₀ a b).trans (le_max_left _ _), hσ₀⟩
    | succ n ih =>
      rcases ih with ⟨hJ, hσ⟩; simp only [tr, dreamingTrajectory_succ, dreamingProcessStep_def]
      have hH := (abs_dreamingTotalField_normalized_sub_le hN
        (rotatedPattern_sq_sum hC (μSeq n ω))
        (by positivity) (dreamingField_r_bound hM hJ hσ) hu1 hu2).1
      rw [← funext fun k ↦
        dreamingTotalField_apply (tr n ω).1 (tr n ω).2 u (rotatedPattern ξ (μSeq n ω)) k] at hH
      exact ⟨fun a b ↦ abs_dreamingSynapseStep_le hN hε0.le hε1 hβ (le_max_right _ _) hH a b
        (hJ a b), fun _ ↦ (Real.abs_tanh_lt_one _).le⟩
  let cIdeal : Fin K → ℝ := fun μ ↦ rotatedPattern ξ μ i * rotatedPattern ξ μ j * Real.tanh β
  let sSeq := stochSynapseSeq ε cIdeal μSeq (J₀ i j)
  have herr_step : ∀ n ω, |(tr n ω).1 i j - sSeq n ω| ≤ C_tot / (2 * u) := fun n ↦ by
    induction n with
    | zero => intro ω; simpa [tr, sSeq] using
      div_nonneg (mul_nonneg (by positivity) (Real.tanh_nonneg hβ)) (by positivity)
    | succ n ih =>
      intro ω; rw [show tr (n + 1) ω = _ from dreamingTrajectory_succ _ _ _ _ _ _ _ _ _,
        dreamingProcessStep_def]; dsimp only [sSeq]; rw [stochSynapseSeq_succ]
      let H := dreamingTotalField (tr n ω).1 (tr n ω).2 u (rotatedPattern ξ (μSeq n ω))
      let a := (H i / dreamingNormFactor H) * (H j / dreamingNormFactor H) * Real.tanh β
      have hH_eq : H = fun k ↦ (∑ l ∈ Finset.univ.erase k, (tr n ω).1 k l * (tr n ω).2 l) +
          u * rotatedPattern ξ (μSeq n ω) k := funext fun k ↦ dreamingTotalField_apply _ _ _ _ _
      have hbd := abs_dreamingTotalField_normalized_sub_le hN
        (rotatedPattern_sq_sum hC (μSeq n ω)) (by positivity)
        (dreamingField_r_bound hM (hUbd n ω).1 (hUbd n ω).2) hu1 hu2
      rw [dreamingSynapseStep_apply, show (1 - ε) * (tr n ω).1 i j + ε * a - ((1 - ε) * sSeq n ω +
          ε * cIdeal (μSeq n ω)) = (1 - ε) * ((tr n ω).1 i j - sSeq n ω) +
          ε * (a - cIdeal (μSeq n ω)) by ring]
      exact abs_convex_comb_le hε0.le hε1 (ih ω) ((abs_dreaming_prod_sub_le hN hβ (hH_eq.symm ▸
        hbd.1) (rotatedPattern_sq_sum hC (μSeq n ω)) (fun k ↦ by
          simpa only [hH_eq, dreamingTotalField_normalized_def] using hbd.2 k) i j).trans_eq
        (by dsimp [C_tot, C, R]; ring))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_integral_stochSynapseSeq (ε := ε)
    (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩) cIdeal hμ p hmap (J₀ i j)) (δ / 2)
    (half_pos hδ)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hJ : Integrable (fun ω ↦ (tr n ω).1 i j) P := .of_bound
    (measurable_dreamingTrajectory_entry ε β u ξ hμ J₀ σ₀ n i j).aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using (hUbd n ω).1 i j)
  have hS := integrable_stochSynapseSeq (P := P) ε cIdeal hμ (J₀ i j) n
  have herr_i : |(∫ ω, (tr n ω).1 i j ∂P) - ∫ ω, sSeq n ω ∂P| ≤ C_tot / (2 * u) := by
    rw [← integral_sub hJ hS]; exact abs_integral_le_integral_abs.trans
      ((integral_mono (hJ.sub hS).abs (integrable_const _) (herr_step n)).trans_eq (by simp))
  have h_id : |(∫ ω, sSeq n ω ∂P) - ∑ μ : Fin K, (p μ).toReal * rotatedPattern ξ μ i *
      rotatedPattern ξ μ j * Real.tanh β| < δ / 2 :=
    by simpa [Real.dist_eq, sSeq, cIdeal, mul_assoc] using hN₀ n hn
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt (herr_i.trans_lt
    ((div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hδ).mp huC]))).le
    h_id).trans_eq (add_halves δ))
/-- Low-temperature uniform-probability limit recovers `dreamingKernel ξ i j` (lines 507, 511). -/
theorem tendsto_dreaming_uniform_tanh_atTop {N K : ℕ} {ξ : Fin K → Fin N → ℝ}
    (hC : (patternCorrelationMatrix ξ).PosDef) (i j : Fin N) :
    Tendsto (fun β : ℝ ↦
      ∑ μ : Fin K, (1 / (K : ℝ)) * rotatedPattern ξ μ i * rotatedPattern ξ μ j * Real.tanh β)
      atTop (𝓝 (dreamingKernel ξ i j)) := by
  rw [show (fun β : ℝ ↦ ∑ μ : Fin K, (1 / (K : ℝ)) * rotatedPattern ξ μ i * rotatedPattern ξ μ j *
      Real.tanh β) = fun β ↦ dreamingKernel ξ i j * Real.tanh β from funext fun β ↦ by
    rw [dreamingKernel_eq_rotatedPattern hC i j, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ring]
  simpa using (tendsto_const_nhds (x := dreamingKernel ξ i j)).mul Real.tendsto_tanh_atTop
end DreamingNormalizationAndDynamics

section MixedFamiliesAndMattis
private theorem pmf_map_equiv_apply {α β : Type*} (q : PMF α) (e : α ≃ β) (x : α) :
    q.map e (e x) = q x := by
  rw [PMF.map_apply]; exact (tsum_eq_single x fun y hy ↦ by simp [hy.symm]).trans (by simp)
private theorem map_pmf_comp_eq {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {q : PMF α} {μ : Ω → α} (hμ : Measurable μ)
    (hmap : P.map μ = q.toMeasure) {f : α → β} (hf : Measurable f) :
    P.map (fun ω ↦ f (μ ω)) = (q.map f).toMeasure :=
  (Measure.map_map hf hμ).symm.trans (by rw [hmap, PMF.toMeasure_map _ _ hf])
/-- Two-family mixture distribution on `Fin K₁ ⊕ Fin K₂`. -/
def mixedFamilyPMF {K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (p : ℝ) (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) : PMF (Fin K₁ ⊕ Fin K₂) :=
  PMF.ofFintype (fun x : Fin K₁ ⊕ Fin K₂ ↦ match x with
    | .inl _ => ENNReal.ofReal (p / K₁) | .inr _ => ENNReal.ofReal ((1 - p) / K₂)) (by
    have h1 : (K₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK₁.ne'
    have h2 : (K₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK₂.ne'
    rw [Fintype.sum_sum_type]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ h1,
      mul_div_cancel₀ _ h2, ← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁), add_sub_cancel,
      ENNReal.ofReal_one])
/-- Evaluation of `mixedFamilyPMF` on `Sum.inl`. -/
@[simp] theorem mixedFamilyPMF_inl_toReal {K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (μ : Fin K₁) :
    (mixedFamilyPMF hK₁ hK₂ p hp₀ hp₁ (Sum.inl μ)).toReal = p / (K₁ : ℝ) :=
  by simp [mixedFamilyPMF, div_nonneg hp₀ (Nat.cast_nonneg K₁)]
/-- Evaluation of `mixedFamilyPMF` on `Sum.inr`. -/
@[simp] theorem mixedFamilyPMF_inr_toReal {K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ν : Fin K₂) :
    (mixedFamilyPMF hK₁ hK₂ p hp₀ hp₁ (Sum.inr ν)).toReal = (1 - p) / (K₂ : ℝ) :=
  by simp [mixedFamilyPMF, div_nonneg (sub_nonneg.mpr hp₁) (Nat.cast_nonneg K₂)]
private theorem measurable_finSumFinEquiv {K₁ K₂ : ℕ} :
    Measurable (⇑(finSumFinEquiv (m := K₁) (n := K₂))) := by
  rw [show ⇑(finSumFinEquiv (m := K₁) (n := K₂)) = Sum.elim (finSumFinEquiv ∘ Sum.inl)
    (finSumFinEquiv ∘ Sum.inr) from funext fun x ↦ by cases x <;> rfl]
  exact .sumElim .of_discrete .of_discrete
/-- Representation of `mixedHebbKernel p ξ₁ ξ₂` (`eq:we_are_family`) as a `weightedHebbKernel`. -/
theorem mixedHebbKernel_eq_weightedHebbKernel {N K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ξ₁ : Fin K₁ → Fin N → ℝ) (ξ₂ : Fin K₂ → Fin N → ℝ) :
    mixedHebbKernel p ξ₁ ξ₂ = weightedHebbKernel
      (fun k ↦ ((mixedFamilyPMF hK₁ hK₂ p hp₀ hp₁).map finSumFinEquiv k).toReal)
      (Sum.elim ξ₁ ξ₂ ∘ finSumFinEquiv.symm) := by
  let q := mixedFamilyPMF hK₁ hK₂ p hp₀ hp₁; let ξs := Sum.elim ξ₁ ξ₂ ∘ finSumFinEquiv.symm
  ext i j
  rw [mixedHebbKernel_apply, hebbKernel_apply, hebbKernel_apply, weightedHebbKernel_apply,
    ← Fintype.sum_equiv finSumFinEquiv (fun x ↦ (q x).toReal * Sum.elim ξ₁ ξ₂ x i *
      Sum.elim ξ₁ ξ₂ x j) (fun k ↦ (q.map finSumFinEquiv k).toReal * ξs k i * ξs k j)
      (fun x ↦ by simp [ξs, pmf_map_equiv_apply q finSumFinEquiv x]), Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, q, mixedFamilyPMF_inl_toReal, mixedFamilyPMF_inr_toReal,
    div_eq_mul_inv, mul_assoc, ← mul_sum]; ring
/-- Balanced equal-size reduction: `mixedHebbKernel (1 / 2) ξ₁ ξ₂` equals `hebbKernel`. -/
theorem mixedHebbKernel_half_eq_hebbKernel {N K : ℕ} (ξ₁ ξ₂ : Fin K → Fin N → ℝ) :
    mixedHebbKernel (1 / 2 : ℝ) ξ₁ ξ₂ = hebbKernel (Sum.elim ξ₁ ξ₂ ∘ finSumFinEquiv.symm) := by
  let ξs := Sum.elim ξ₁ ξ₂ ∘ finSumFinEquiv.symm; ext i j
  rw [mixedHebbKernel_apply, hebbKernel_apply, hebbKernel_apply, hebbKernel_apply,
    ← Fintype.sum_equiv finSumFinEquiv (fun x ↦ Sum.elim ξ₁ ξ₂ x i * Sum.elim ξ₁ ξ₂ x j)
      (fun k ↦ ξs k i * ξs k j) (fun x ↦ by simp [ξs]), Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Nat.cast_add]; ring
/-- Stationary expectation convergence for two-family pattern sampling (`eq:we_are_family`). -/
theorem tendsto_integral_stochSynapseSeq_mixed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) {ε : ℝ}
    (hε : |1 - ε| < 1) (β p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ξ₁ : Fin K₁ → Fin N → Bool)
    (ξ₂ : Fin K₂ → Fin N → Bool) (i j : Fin N) {μSeq : ℕ → Ω → Fin K₁ ⊕ Fin K₂}
    (hμ : ∀ k, Measurable (μSeq k)) (hmap : ∀ n, P.map (μSeq n) =
      (mixedFamilyPMF hK₁ hK₂ p hp₀ hp₁).toMeasure) (J₀ : ℝ) :
    Tendsto (fun n ↦ ∫ ω, stochSynapseSeq ε
      (fun k ↦ isingSpin ((Sum.elim ξ₁ ξ₂ ∘ finSumFinEquiv.symm) k i) *
        isingSpin ((Sum.elim ξ₁ ξ₂ ∘ finSumFinEquiv.symm) k j) * Real.tanh β)
      (fun n ω ↦ finSumFinEquiv (μSeq n ω)) J₀ n ω ∂P) atTop (𝓝 (mixedHebbKernel p
        (fun μ k ↦ isingSpin (ξ₁ μ k)) (fun ν k ↦ isingSpin (ξ₂ ν k)) i j * Real.tanh β)) := by
  let s1 μ k := isingSpin (ξ₁ μ k); let s2 ν k := isingSpin (ξ₂ ν k)
  have hlim := tendsto_integral_stochSynapseSeq_binary hε β (Sum.elim ξ₁ ξ₂ ∘ finSumFinEquiv.symm)
    i j (fun k ↦ measurable_finSumFinEquiv.comp (hμ k)) ((mixedFamilyPMF hK₁ hK₂ p hp₀ hp₁).map
    finSumFinEquiv) (fun n ↦ map_pmf_comp_eq (hμ n) (hmap n) measurable_finSumFinEquiv) J₀
  have hfun : (fun k x ↦ isingSpin ((Sum.elim ξ₁ ξ₂ ∘ finSumFinEquiv.symm) k x)) =
      (Sum.elim s1 s2 ∘ finSumFinEquiv.symm) := by
    funext k x; cases hk : finSumFinEquiv.symm k <;> simp [hk, s1, s2]
  rwa [hfun, ← congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j)
    (mixedHebbKernel_eq_weightedHebbKernel hK₁ hK₂ p hp₀ hp₁ s1 s2)] at hlim
/-- Low-temperature limit of `mixedHebbKernel p ξ₁ ξ₂ i j * Real.tanh β`. -/
theorem tendsto_mixedHebbKernel_tanh_atTop {N K₁ K₂ : ℕ} (p : ℝ) (ξ₁ : Fin K₁ → Fin N → ℝ)
    (ξ₂ : Fin K₂ → Fin N → ℝ) (i j : Fin N) : Tendsto (fun β : ℝ ↦ mixedHebbKernel p ξ₁ ξ₂ i j *
      Real.tanh β) atTop (𝓝 (mixedHebbKernel p ξ₁ ξ₂ i j)) :=
  by simpa using tendsto_const_nhds.mul Real.tendsto_tanh_atTop
/-- Normalized Frobenius fluctuation norm for the two-family mixed kernel (`eq:frob_distance`). -/
theorem normalizedFrobeniusNorm_fluctuationMatrix_mixed {N K₁ K₂ : ℕ} (hN : 0 < N) (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) {β ε p : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (ξ₁ : Fin K₁ → Fin N → Bool) (ξ₂ : Fin K₂ → Fin N → Bool) :
    normalizedFrobeniusNorm (fluctuationMatrix β ε
      (fun k ↦ ((mixedFamilyPMF hK₁ hK₂ p hp₀ hp₁).map finSumFinEquiv k).toReal)
      (Sum.elim (fun μ k ↦ isingSpin (ξ₁ μ k)) (fun ν k ↦ isingSpin (ξ₂ ν k)) ∘
        finSumFinEquiv.symm)) = (Real.tanh β / (N : ℝ)) * Real.sqrt ((1 / 2 : ℝ) * ε *
      ∑ i : Fin N, ∑ j : Fin N, (1 - (mixedHebbKernel p (fun μ k ↦ isingSpin (ξ₁ μ k))
        (fun ν k ↦ isingSpin (ξ₂ ν k)) i j) ^ 2)) := by
  let q := (mixedFamilyPMF hK₁ hK₂ p hp₀ hp₁).map finSumFinEquiv
  let s1 μ k := isingSpin (ξ₁ μ k); let s2 ν k := isingSpin (ξ₂ ν k)
  have hsum : ∑ k : Fin (K₁ + K₂), (q k).toReal = 1 := by
    have h := congrArg ENNReal.toReal (by simpa [tsum_fintype] using PMF.tsum_coe q)
    rwa [ENNReal.toReal_sum (fun x _ ↦ q.apply_ne_top x), ENNReal.toReal_one] at h
  have hnorm := normalizedFrobeniusNorm_fluctuationMatrix hN hβ hε (p := fun k ↦ (q k).toReal)
    (ξ := Sum.elim s1 s2 ∘ finSumFinEquiv.symm) (fun _ ↦ ENNReal.toReal_nonneg) hsum
    (fun k x ↦ by cases hk : finSumFinEquiv.symm k <;> simp [hk, s1, s2, (abs_isingSpin _).le])
  rwa [← mixedHebbKernel_eq_weightedHebbKernel hK₁ hK₂ p hp₀ hp₁ s1 s2] at hnorm
/-- Product-weighted distribution over `Ωf` concept families `(a : Fin Ωf) × Fin (Kfam a)`. -/
def familyProductPMF {Ωf : ℕ} (Kfam : Fin Ωf → ℕ) (hK : ∀ a, 0 < Kfam a)
    (p : PMF (Fin Ωf)) : PMF ((a : Fin Ωf) × Fin (Kfam a)) :=
  PMF.ofFintype (fun x : (a : Fin Ωf) × Fin (Kfam a) ↦ p x.1 * (Kfam x.1 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_sigma]; simp_rw [show ∀ a : Fin Ωf, (∑ _ : Fin (Kfam a), p a *
        (Kfam a : ℝ≥0∞)⁻¹) = p a from fun a ↦ by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_left_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (hK a).ne')
        (ENNReal.natCast_ne_top _), mul_one]]
    simpa [tsum_fintype] using PMF.tsum_coe p)
/-- Real-valued probability weight of `familyProductPMF`. -/
@[simp] theorem familyProductPMF_apply_toReal {Ωf : ℕ} (Kfam : Fin Ωf → ℕ)
    (hK : ∀ a, 0 < Kfam a) (p : PMF (Fin Ωf)) (x : (a : Fin Ωf) × Fin (Kfam a)) :
    (familyProductPMF Kfam hK p x).toReal = (p x.1).toReal * (Kfam x.1 : ℝ)⁻¹ :=
  by simp [familyProductPMF]
/-- Representation of `familyMixedHebbKernel` (`generalJ`, line 564) as a `weightedHebbKernel`. -/
theorem familyMixedHebbKernel_eq_weightedHebbKernel {N Ωf Ktot : ℕ} (Kfam : Fin Ωf → ℕ)
    (hK : ∀ a, 0 < Kfam a) (p : PMF (Fin Ωf)) (ξ : (a : Fin Ωf) → Fin (Kfam a) → Fin N → ℝ)
    (e : (a : Fin Ωf) × Fin (Kfam a) ≃ Fin Ktot) :
    familyMixedHebbKernel Kfam (fun a ↦ (p a).toReal) ξ =
      weightedHebbKernel (fun m ↦ ((familyProductPMF Kfam hK p).map e m).toReal)
        (fun m i ↦ ξ (e.symm m).1 (e.symm m).2 i) := by
  let q := familyProductPMF Kfam hK p; ext i j
  rw [familyMixedHebbKernel_apply, weightedHebbKernel_apply, ← Fintype.sum_equiv e (fun x ↦
    (q x).toReal * ξ x.1 x.2 i * ξ x.1 x.2 j) (fun m ↦ (q.map e m).toReal *
      ξ (e.symm m).1 (e.symm m).2 i * ξ (e.symm m).1 (e.symm m).2 j)
    (fun x ↦ by rw [pmf_map_equiv_apply q e x, Equiv.symm_apply_apply]), Fintype.sum_sigma]
  refine sum_congr rfl fun a _ ↦ ?_; rw [hebbKernel_apply, mul_sum, mul_sum]
  exact sum_congr rfl fun μ _ ↦ by simp only [q, familyProductPMF_apply_toReal, one_div]; ring
/-- Stationary expectation convergence for multi-family pattern sampling (`generalJ`). -/
theorem tendsto_integral_stochSynapseSeq_familyMixed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N Ωf Ktot : ℕ} (Kfam : Fin Ωf → ℕ)
    (hK : ∀ a, 0 < Kfam a) {ε : ℝ} (hε : |1 - ε| < 1) (β : ℝ) (p : PMF (Fin Ωf))
    (ξ : (a : Fin Ωf) → Fin (Kfam a) → Fin N → Bool) (e : (a : Fin Ωf) × Fin (Kfam a) ≃ Fin Ktot)
    (i j : Fin N) {μSeq : ℕ → Ω → (a : Fin Ωf) × Fin (Kfam a)} (hμ : ∀ k, Measurable (μSeq k))
    (hmap : ∀ n, P.map (μSeq n) = (familyProductPMF Kfam hK p).toMeasure) (J₀ : ℝ) :
    Tendsto (fun n ↦ ∫ ω, stochSynapseSeq ε
      (fun m ↦ isingSpin (ξ (e.symm m).1 (e.symm m).2 i) *
        isingSpin (ξ (e.symm m).1 (e.symm m).2 j) * Real.tanh β)
      (fun n ω ↦ e (μSeq n ω)) J₀ n ω ∂P) atTop (𝓝 (familyMixedHebbKernel Kfam
        (fun a ↦ (p a).toReal) (fun a μ k ↦ isingSpin (ξ a μ k)) i j * Real.tanh β)) := by
  have he : Measurable (⇑e) := fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mpr fun a ↦
    (Measurable.of_discrete (f := fun μ : Fin (Kfam a) ↦ e ⟨a, μ⟩)) hs
  have hlim := tendsto_integral_stochSynapseSeq_binary hε β
    (fun m k ↦ ξ (e.symm m).1 (e.symm m).2 k) i j (fun k ↦ he.comp (hμ k))
    ((familyProductPMF Kfam hK p).map e) (fun n ↦ map_pmf_comp_eq (hμ n) (hmap n) he) J₀
  rwa [← congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j)
    (familyMixedHebbKernel_eq_weightedHebbKernel Kfam hK p (fun a μ k ↦ isingSpin (ξ a μ k)) e)]
    at hlim
/-- Low-temperature limit of `familyMixedHebbKernel Kfam p ξ i j * Real.tanh β`. -/
theorem tendsto_familyMixedHebbKernel_tanh_atTop {N Ωf : ℕ} (Kfam : Fin Ωf → ℕ) (p : Fin Ωf → ℝ)
    (ξ : (a : Fin Ωf) → Fin (Kfam a) → Fin N → ℝ) (i j : Fin N) :
    Tendsto (fun β : ℝ ↦ familyMixedHebbKernel Kfam p ξ i j * Real.tanh β) atTop
      (𝓝 (familyMixedHebbKernel Kfam p ξ i j)) :=
  by simpa using tendsto_const_nhds.mul Real.tendsto_tanh_atTop
/-- Mattis magnetization of two binary configurations lies in `[-1, 1]`. -/
theorem mattisMagnetization_mem_Icc {N : ℕ} (hN : 0 < N) (σ₁ σ₂ : Fin N → Bool) :
    mattisMagnetization (fun i ↦ isingSpin (σ₁ i)) (fun i ↦ isingSpin (σ₂ i)) ∈
      Set.Icc (-1 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [mattisMagnetization_def, Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hNpos]
  exact (div_le_one hNpos).mpr
    ((abs_sum_le_sum_abs _ _).trans_eq <| by simp [abs_mul, abs_isingSpin])
/-- Mattis magnetization equals `1` iff the two binary configurations coincide. -/
theorem mattisMagnetization_eq_one_iff {N : ℕ} (hN : 0 < N) (σ₁ σ₂ : Fin N → Bool) :
    mattisMagnetization (fun i ↦ isingSpin (σ₁ i)) (fun i ↦ isingSpin (σ₂ i)) = 1 ↔ σ₁ = σ₂ := by
  rw [mattisMagnetization_def, div_eq_one_iff_eq (Nat.cast_pos.mpr hN).ne']
  refine ⟨fun hsum ↦ ?_, by rintro rfl; simp [← sq, isingSpin_sq]⟩
  have hdiff : ∑ i : Fin N, (1 - isingSpin (σ₁ i) * isingSpin (σ₂ i)) = 0 :=
    by simp [sum_sub_distrib, hsum]
  rw [sum_eq_zero_iff_of_nonneg fun i _ ↦ by cases σ₁ i <;> cases σ₂ i <;> norm_num] at hdiff
  ext i; have hi := hdiff i (mem_univ i); cases h1 : σ₁ i <;> cases h2 : σ₂ i <;>
    simp [h1, h2] at hi ⊢
/-- Mattis magnetization of orthogonal spin configurations vanishes. -/
theorem mattisMagnetization_of_orthogonal {N : ℕ} {s₁ s₂ : Fin N → ℝ}
    (h : ∑ i : Fin N, s₁ i * s₂ i = 0) : mattisMagnetization s₁ s₂ = 0 :=
  by rw [mattisMagnetization_def, h, zero_div]
/-- Symmetry of Mattis magnetization. -/
theorem mattisMagnetization_comm {N : ℕ} (s₁ s₂ : Fin N → ℝ) :
    mattisMagnetization s₁ s₂ = mattisMagnetization s₂ s₁ :=
  by simp only [mattisMagnetization_def]; congr 1; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Linearity of Mattis magnetization under spin flip `-s₁`. -/
theorem mattisMagnetization_neg_left {N : ℕ} (s₁ s₂ : Fin N → ℝ) :
    mattisMagnetization (-s₁) s₂ = -mattisMagnetization s₁ s₂ :=
  by simp [mattisMagnetization_def, neg_div, sum_neg_distrib]
end MixedFamiliesAndMattis

section PowerLawAndWitness
/-- Strict positivity of `powerLawNormConst K γ` for `0 < K`. -/
theorem powerLawNormConst_pos {K : ℕ} (hK : 0 < K) (γ : ℝ) : 0 < powerLawNormConst K γ := by
  rw [powerLawNormConst_def, inv_pos]
  exact sum_pos (fun _ _ ↦ Real.rpow_pos_of_pos (by positivity) _) ⟨⟨0, hK⟩, mem_univ _⟩
/-- Strict positivity of `powerLawProb K γ μ` for `0 < K`. -/
theorem powerLawProb_pos {K : ℕ} (hK : 0 < K) (γ : ℝ) (μ : Fin K) : 0 < powerLawProb K γ μ :=
  by rw [powerLawProb_def]; exact mul_pos (powerLawNormConst_pos hK γ) (by positivity)
/-- Normalization `∑ μ, powerLawProb K γ μ = 1` for `0 < K`. -/
theorem sum_powerLawProb_eq_one {K : ℕ} (hK : 0 < K) (γ : ℝ) :
    ∑ μ : Fin K, powerLawProb K γ μ = 1 := by
  simp_rw [powerLawProb_def, ← mul_sum, powerLawNormConst_def]
  exact inv_mul_cancel₀ (by simpa [powerLawNormConst_def] using (powerLawNormConst_pos hK γ).ne')
/-- Scale-free power-law PMF `p_μ = c_{K,γ} (μ + 1)^{-γ}` (`eq:power_law_prob`). -/
def powerLawPMF (K : ℕ) (hK : 0 < K) (γ : ℝ) : PMF (Fin K) :=
  PMF.ofFintype (fun μ ↦ ENNReal.ofReal (powerLawProb K γ μ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun μ _ ↦ (powerLawProb_pos hK γ μ).le,
      sum_powerLawProb_eq_one hK γ, ENNReal.ofReal_one])
/-- Real probability value of `powerLawPMF`. -/
@[simp] theorem powerLawPMF_apply_toReal (K : ℕ) (hK : 0 < K) (γ : ℝ) (μ : Fin K) :
    (powerLawPMF K hK γ μ).toReal = powerLawProb K γ μ :=
  by simp [powerLawPMF, (powerLawProb_pos hK γ μ).le]
/-- `powerLawHebbKernel γ ξ` equals `weightedHebbKernel (powerLawProb K γ) ξ`. -/
theorem powerLawHebbKernel_eq_weightedHebbKernel {N K : ℕ} (γ : ℝ) (ξ : Fin K → Fin N → ℝ) :
    powerLawHebbKernel γ ξ = weightedHebbKernel (powerLawProb K γ) ξ :=
  by ext i j; rw [powerLawHebbKernel_apply, weightedHebbKernel_apply]
/-- `powerLawHebbKernel γ ξ` coincides with `familyMixedHebbKernel` for `K_a = 1`, `Ω = K`. -/
theorem powerLawHebbKernel_eq_familyMixedHebbKernel {N K : ℕ} (γ : ℝ) (ξ : Fin K → Fin N → ℝ) :
    powerLawHebbKernel γ ξ =
      familyMixedHebbKernel (fun _ : Fin K ↦ 1) (powerLawProb K γ) (fun μ _ ↦ ξ μ) := by
  ext i j; rw [powerLawHebbKernel_apply, familyMixedHebbKernel_apply]
  exact sum_congr rfl fun μ _ ↦ by rw [hebbKernel_apply]; simp [mul_assoc]
/-- At `γ = 0`, `powerLawHebbKernel 0 ξ` reduces to the uniform `hebbKernel ξ`. -/
theorem powerLawHebbKernel_zero_eq_hebbKernel {N K : ℕ} (ξ : Fin K → Fin N → ℝ) :
    powerLawHebbKernel 0 ξ = hebbKernel ξ := by
  ext i j; rw [powerLawHebbKernel_apply, hebbKernel_apply, mul_sum]
  exact sum_congr rfl fun μ _ ↦ by rw [show powerLawProb K 0 μ = 1 / (K : ℝ) by
    rw [powerLawProb_def, powerLawNormConst_def]; simp [one_div]]; ring
/-- Stationary expectation convergence under power-law pattern sampling (`eq:power_law_hebb`). -/
theorem tendsto_integral_stochSynapseSeq_powerLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : |1 - ε| < 1) (β γ : ℝ)
    (ξ : Fin K → Fin N → Bool) (i j : Fin N) {μSeq : ℕ → Ω → Fin K}
    (hμ : ∀ k, Measurable (μSeq k)) (hmap : ∀ n, P.map (μSeq n) = (powerLawPMF K hK γ).toMeasure)
    (J₀ : ℝ) : Tendsto (fun n ↦ ∫ ω, stochSynapseSeq ε
      (fun μ ↦ isingSpin (ξ μ i) * isingSpin (ξ μ j) * Real.tanh β) μSeq J₀ n ω ∂P) atTop
      (𝓝 (powerLawHebbKernel γ (fun μ k ↦ isingSpin (ξ μ k)) i j * Real.tanh β)) := by
  have hlim := tendsto_integral_stochSynapseSeq_binary hε β ξ i j hμ (powerLawPMF K hK γ) hmap J₀
  rwa [show weightedHebbKernel (fun μ ↦ (powerLawPMF K hK γ μ).toReal)
    (fun μ k ↦ isingSpin (ξ μ k)) = powerLawHebbKernel γ (fun μ k ↦ isingSpin (ξ μ k)) from by
    ext a b; simp [powerLawHebbKernel_apply, powerLawPMF_apply_toReal]] at hlim
/-- Low-temperature limit of the power-law steady state recovers `powerLawHebbKernel γ ξ`. -/
theorem tendsto_powerLawHebbKernel_tanh_atTop {N K : ℕ} (γ : ℝ) (ξ : Fin K → Fin N → ℝ)
    (i j : Fin N) : Tendsto (fun β : ℝ ↦ powerLawHebbKernel γ ξ i j * Real.tanh β) atTop
      (𝓝 (powerLawHebbKernel γ ξ i j)) := by
  rw [powerLawHebbKernel_eq_weightedHebbKernel]
  exact tendsto_weightedHebbKernel_tanh_atTop (powerLawProb K γ) ξ i j
private def orthoTwoBool (μ i : Fin 2) : Bool := decide (μ = 0 ∨ i = 0)
private theorem linearIndependent_orthoTwoBool :
    LinearIndependent ℝ (fun μ i ↦ isingSpin (orthoTwoBool μ i)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc μ
  have h0 := congrFun hc 0; have h1 := congrFun hc 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_two,
    orthoTwoBool] at h0 h1; norm_num at h0 h1
  fin_cases μ <;> (first | change c 0 = 0 | change c 1 = 0) <;> linarith
/-- Joint `N = 2, K = 2` witness verifying `PosDef`, dreaming, power-law, and mixed limits. -/
theorem exists_dreaming_and_experiment_witness :
    ∃ (ξ : Fin 2 → Fin 2 → Bool) (P_pow : Measure (ℕ → Fin 2))
      (P_mix : Measure (ℕ → Fin 1 ⊕ Fin 1)), IsProbabilityMeasure P_pow ∧
      IsProbabilityMeasure P_mix ∧
      (patternCorrelationMatrix (fun μ i ↦ isingSpin (ξ μ i))).PosDef ∧
      (∀ i j, dreamingKernel (fun μ k ↦ isingSpin (ξ μ k)) i j = (1 / 2 : ℝ) * ∑ μ : Fin 2,
        rotatedPattern (fun μ k ↦ isingSpin (ξ μ k)) μ i *
        rotatedPattern (fun μ k ↦ isingSpin (ξ μ k)) μ j) ∧
      (∀ μ : Fin 2, Real.sqrt (∑ i : Fin 2,
        (rotatedPattern (fun ν k ↦ isingSpin (ξ ν k)) μ i) ^ 2) = Real.sqrt 2) ∧
      (∀ i j, Tendsto (fun n ↦ ∫ ω, stochSynapseSeq (1 / 2) (fun μ ↦ isingSpin (ξ μ i) *
        isingSpin (ξ μ j) * Real.tanh 1) (fun n ω ↦ ω n) 0 n ω ∂P_pow) atTop
        (𝓝 (powerLawHebbKernel 1 (fun μ k ↦ isingSpin (ξ μ k)) i j * Real.tanh 1))) ∧
      (∀ i j, Tendsto (fun n ↦ ∫ ω, stochSynapseSeq (1 / 2) (fun k ↦ isingSpin ((Sum.elim
        (fun _ : Fin 1 ↦ ξ 0) (fun _ : Fin 1 ↦ ξ 1) ∘ finSumFinEquiv.symm) k i) *
        isingSpin ((Sum.elim (fun _ : Fin 1 ↦ ξ 0) (fun _ : Fin 1 ↦ ξ 1) ∘
          finSumFinEquiv.symm) k j) * Real.tanh 1) (fun n ω ↦ finSumFinEquiv (ω n)) 0 n ω
        ∂P_mix) atTop (𝓝 (mixedHebbKernel (K₁ := 1) (K₂ := 1) (1 / 3)
          (fun _ : Fin 1 ↦ fun k ↦ isingSpin (ξ 0 k))
          (fun _ : Fin 1 ↦ fun k ↦ isingSpin (ξ 1 k)) i j * Real.tanh 1))) := by
  let qPow := powerLawPMF 2 (by decide) 1
  let qMix := mixedFamilyPMF (K₁ := 1) (K₂ := 1) (by decide) (by decide) (1 / 3) (by norm_num)
    (by norm_num)
  have hC := patternCorrelationMatrix_posDef_of_linearIndependent (by decide)
    linearIndependent_orthoTwoBool
  refine ⟨orthoTwoBool, canonicalPatternMeasure qPow, Measure.infinitePi fun _ ↦ qMix.toMeasure,
    inferInstance, inferInstance, hC, fun i j ↦ dreamingKernel_eq_rotatedPattern hC i j,
    fun μ ↦ by simpa using rotatedPattern_norm hC μ, fun i j ↦
      tendsto_integral_stochSynapseSeq_powerLaw (by decide) (by norm_num) 1 1 orthoTwoBool i j
        measurable_pi_apply (map_eval_canonicalPatternMeasure qPow) 0, fun i j ↦
      tendsto_integral_stochSynapseSeq_mixed (by decide) (by decide) (by norm_num) 1 (1 / 3)
        (by norm_num) (by norm_num) (fun _ ↦ orthoTwoBool 0) (fun _ ↦ orthoTwoBool 1) i j
        measurable_pi_apply (Measure.infinitePi_map_eval fun _ ↦ qMix.toMeasure) 0⟩
end PowerLawAndWitness
end
end
end Papers.arxiv_2405_03823
