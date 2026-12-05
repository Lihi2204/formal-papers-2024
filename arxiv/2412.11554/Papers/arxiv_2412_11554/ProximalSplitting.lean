module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungdong Lee, Joshua Bang, Youngrae Kim,
   Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won, "Learning Massive-scale Partial Correlation
   Networks in Clinical Multi-omics Studies with HP-ACCORD", arXiv:2412.11554 (v1),
   https://arxiv.org/abs/2412.11554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11554.Defs

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Proximal Splitting, Distributed Matrix Multiplication, and Sublevel Bounds for ACCORD

This module formalizes the forward-backward splitting algorithm (ACCORD-FBS), smooth quadratic
gradient Lipschitz continuity and tightness, non-Lipschitz behavior of the alternative ACCORD-ISTA
splitting, closed-form proximal operator optimality and subdifferential characterizations,
adaptive backtracking line search, one-dimensionally distributed matrix multiplication (1DMM) for
HP-ACCORD, canonical sublevel bounds, and proximal step descent under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_11554

open Filter Topology
open scoped BigOperators NNReal Matrix MatrixOrder RealInnerProductSpace

/-! ### Smooth Quadratic Part, Lipschitz Gradient Bound, and ACCORD-ISTA Contrast -/

section SmoothAndIsta
variable {p : ℕ}

/-- Exact quadratic expansion of `accordSmoothPart S` for symmetric `S`. -/
theorem accordSmoothPart_add {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    (Ω Δ : Matrix (Fin p) (Fin p) ℝ) :
    accordSmoothPart S (Ω + Δ) =
      accordSmoothPart S Ω + Matrix.frobInner (Ω * S) Δ + accordSmoothPart S Δ := by
  rw [accordSmoothPart_def, accordSmoothPart_def, accordSmoothPart_def,
    frobInner_eq_trace_transpose_mul]
  have h1 : (Ωᵀ * Δ * S).trace = ((Ω * S)ᵀ * Δ).trace := by
    rw [Matrix.transpose_mul, hS.eq, Matrix.trace_mul_comm (Ωᵀ * Δ) S, Matrix.mul_assoc]
  have h2 : (Δᵀ * Ω * S).trace = ((Ω * S)ᵀ * Δ).trace := by
    rw [← Matrix.trace_transpose (Δᵀ * Ω * S)]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc]
  have hexp : (Ω + Δ)ᵀ * (Ω + Δ) * S = Ωᵀ * Ω * S + Ωᵀ * Δ * S + Δᵀ * Ω * S + Δᵀ * Δ * S := by
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, h1, h2]; ring

private lemma accordSmoothPart_eq_half_frobNormSq_mul_sqrt {S : Matrix (Fin p) (Fin p) ℝ}
    (hPSD : S.PosSemidef) (Δ : Matrix (Fin p) (Fin p) ℝ) :
    accordSmoothPart S Δ = (1 / 2 : ℝ) * (Δ * CFC.sqrt S).frobNorm ^ 2 := by
  rw [accordSmoothPart_def, frobNorm_sq_eq_trace]; congr 1
  calc (Δᵀ * Δ * S).trace
      = (Δᵀ * Δ * (CFC.sqrt S * (CFC.sqrt S)ᵀ)).trace := by rw [hPSD.sqrt_mul_transpose_sqrt]
    _ = ((Δᵀ * Δ * CFC.sqrt S) * (CFC.sqrt S)ᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = ((CFC.sqrt S)ᵀ * (Δᵀ * Δ * CFC.sqrt S)).trace := Matrix.trace_mul_comm _ _
    _ = ((Δ * CFC.sqrt S)ᵀ * (Δ * CFC.sqrt S)).trace := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Nonnegativity of `accordSmoothPart S` when `S` is positive semidefinite. -/
theorem accordSmoothPart_nonneg {S : Matrix (Fin p) (Fin p) ℝ} (hPSD : S.PosSemidef)
    (Δ : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ accordSmoothPart S Δ := by
  rw [accordSmoothPart_eq_half_frobNormSq_mul_sqrt hPSD]
  exact mul_nonneg (by positivity) (sq_nonneg _)

/-- Quadratic upper bound on `accordSmoothPart S` in terms of `Matrix.spectralNorm S`. -/
theorem accordSmoothPart_le_spectralNorm_div_two (S Δ : Matrix (Fin p) (Fin p) ℝ) :
    accordSmoothPart S Δ ≤ (Matrix.spectralNorm S / 2) * Δ.frobNorm ^ 2 := by
  have htr : (Δᵀ * Δ * S).trace = Matrix.frobInner Δ (Δ * S) := by
    rw [frobInner_eq_trace_transpose_mul, Matrix.mul_assoc]
  have hcs := (le_abs_self _).trans (abs_frobInner_le_frobNorm_mul Δ (Δ * S))
  have hmul := mul_le_mul_of_nonneg_left (frobNorm_mul_spectralNorm_le Δ S)
    (Matrix.frobNorm_nonneg Δ)
  have hsq : Δ.frobNorm * (Δ.frobNorm * Matrix.spectralNorm S) =
      Matrix.spectralNorm S * Δ.frobNorm ^ 2 := by ring
  rw [accordSmoothPart_def, htr]; linarith

/-- Smooth quadratic majorization bound for symmetric `S`. -/
theorem accordSmoothPart_quadratic_upper_bound {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    (Ω Ω' : Matrix (Fin p) (Fin p) ℝ) :
    accordSmoothPart S Ω' ≤ accordSmoothPart S Ω + Matrix.frobInner (Ω * S) (Ω' - Ω) +
      (Matrix.spectralNorm S / 2) * (Ω' - Ω).frobNorm ^ 2 := by
  have hadd := accordSmoothPart_add hS Ω (Ω' - Ω)
  rw [add_sub_cancel] at hadd
  linarith [accordSmoothPart_le_spectralNorm_div_two S (Ω' - Ω)]

/-- Global Frobenius Lipschitz continuity of the smooth gradient `Ω ↦ Ω * S` with constant
`Matrix.spectralNorm S`. -/
theorem frobNorm_accordSmoothGrad_sub_le (S Ω₁ Ω₂ : Matrix (Fin p) (Fin p) ℝ) :
    (Ω₁ * S - Ω₂ * S).frobNorm ≤ Matrix.spectralNorm S * (Ω₁ - Ω₂).frobNorm := by
  rw [← Matrix.sub_mul, mul_comm (Matrix.spectralNorm S)]
  exact frobNorm_mul_spectralNorm_le (Ω₁ - Ω₂) S

/-- Tightness of the global Lipschitz constant `Matrix.spectralNorm S` for `Ω ↦ Ω * S`
when `1 ≤ p`. -/
theorem exists_frobNorm_accordSmoothGrad_eq_spectralNorm (hp : 1 ≤ p)
    (S : Matrix (Fin p) (Fin p) ℝ) :
    ∃ Δ : Matrix (Fin p) (Fin p) ℝ,
      Δ ≠ 0 ∧ (Δ * S).frobNorm = Matrix.spectralNorm S * Δ.frobNorm := by
  let i₀ : Fin p := ⟨0, hp⟩
  have : Nonempty (Fin p) := ⟨i₀⟩
  obtain ⟨y, x, hyx⟩ := PaperLib.Matrix.exists_isMaxSingularVecPair S
  obtain ⟨hy1, _, _⟩ := (PaperLib.Matrix.isMaxSingularVecPair_def S y x).mp hyx
  let Δ : Matrix (Fin p) (Fin p) ℝ := fun i j ↦ if i = i₀ then y j else 0
  have hrowΔ : ∀ i : Fin p, PaperLib.Matrix.rowVec Δ i = if i = i₀ then y else 0 := fun i ↦ by
    ext j; change PaperLib.Matrix.rowVec Δ i j = (if i = i₀ then y else 0) j
    rw [PaperLib.Matrix.rowVec_apply]; by_cases hi : i = i₀ <;> simp [Δ, hi]
  have hrowΔS : ∀ i : Fin p,
      PaperLib.Matrix.rowVec (Δ * S) i = if i = i₀ then Sᵀ.toEuclideanLin y else 0 :=
    fun i ↦ by
      have hmul : PaperLib.Matrix.rowVec (Δ * S) i =
          Sᵀ.toEuclideanLin (PaperLib.Matrix.rowVec Δ i) := by
        ext j; change (Δ * S) i j = (Sᵀ *ᵥ Δ i) j
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      rw [hmul, hrowΔ i]; split_ifs <;> simp
  have hfrobΔ : Δ.frobNorm = 1 := by
    have hsq : Δ.frobNorm ^ 2 = 1 := by
      rw [Matrix.frobNorm_sq_eq_sum_row_norm_sq,
        Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hrowΔ i, hi]) (by simp)]
      simp [hrowΔ i₀, hy1]
    rw [← Real.sqrt_sq (Matrix.frobNorm_nonneg Δ), hsq, Real.sqrt_one]
  have hfrobΔS : (Δ * S).frobNorm ^ 2 = Matrix.spectralNorm S ^ 2 := by
    rw [Matrix.frobNorm_sq_eq_sum_row_norm_sq,
      Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hrowΔS i, hi]) (by simp)]
    simp [hrowΔS i₀, hyx.norm_toEuclideanLin_transpose_left, spectralNorm_eq_maxSingularValue]
  refine ⟨Δ, fun h0 ↦ by simp [h0] at hfrobΔ, ?_⟩
  rw [← Real.sqrt_sq (Matrix.frobNorm_nonneg (Δ * S)), hfrobΔS,
    Real.sqrt_sq (Matrix.spectralNorm_nonneg S), hfrobΔ, mul_one]

/-- Smooth component `g̃(Ω) = accordRisk S Ω` in the alternative ACCORD-ISTA splitting. -/
noncomputable def accordIstaSmoothPart (S Ω : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  accordRisk S Ω

theorem accordIstaSmoothPart_def (S Ω : Matrix (Fin p) (Fin p) ℝ) :
    accordIstaSmoothPart S Ω = accordRisk S Ω := by rfl

@[simp] theorem accordIstaSmoothPart_add_l1 (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (Ω : Matrix (Fin p) (Fin p) ℝ) :
    accordIstaSmoothPart S Ω + lam * Ω.entryL1Norm = accordObj S lam Ω :=
  (accordObj_def S lam Ω).symm

/-- Non-existence of a global Frobenius Lipschitz constant on `accordDom p` for the ACCORD-ISTA
gradient `accordEmpGrad S` whenever `1 ≤ p`. -/
theorem not_lipschitz_accordEmpGrad (hp : 1 ≤ p) (S : Matrix (Fin p) (Fin p) ℝ) :
    ¬ ∃ L : ℝ, 0 ≤ L ∧ ∀ Ω₁ ∈ accordDom p, ∀ Ω₂ ∈ accordDom p,
      (accordEmpGrad S Ω₁ - accordEmpGrad S Ω₂).frobNorm ≤ L * (Ω₁ - Ω₂).frobNorm := by
  rintro ⟨L, hL0, hLip⟩
  let i₀ : Fin p := ⟨0, hp⟩
  let M : ℝ := L + |S i₀ i₀| + 1
  have hMpos : 0 < M := by positivity
  let t : ℝ := (2 * M)⁻¹
  have htpos : 0 < t := by positivity
  let diagAt : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦
    Matrix.diagonal fun i ↦ if i = i₀ then s else 1
  have hmem1 : diagAt t ∈ accordDom p :=
    mem_accordDom_iff.mpr fun i ↦ by by_cases hi : i = i₀ <;> simp [diagAt, hi, htpos]
  have hmem2 : diagAt (2 * t) ∈ accordDom p :=
    mem_accordDom_iff.mpr fun i ↦ by by_cases hi : i = i₀ <;> simp [diagAt, hi, htpos]
  have hdiff : diagAt t - diagAt (2 * t) = Matrix.single i₀ i₀ (-t) := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : i = i₀
      · subst hi; simp [diagAt]; ring
      · simp [diagAt, hi, Ne.symm hi]
    · simp only [diagAt, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, sub_self,
        Matrix.single_apply]
      exact (ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hij).symm
  have hnorm_diff : (diagAt t - diagAt (2 * t)).frobNorm = t := by
    have hsq : (Matrix.single i₀ i₀ (-t)).frobNorm ^ 2 = t ^ 2 := by
      rw [Matrix.frobNorm_sq_eq_sum_sq, Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp
      · exact fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi.symm]
      · simp
    rw [hdiff, Matrix.frobNorm_def, ← Matrix.frobNorm_sq_eq_sum_sq, hsq, Real.sqrt_sq htpos.le]
  have hentry :
      |(accordEmpGrad S (diagAt t) - accordEmpGrad S (diagAt (2 * t))) i₀ i₀| ≤ L * t := by
    have hb := hLip (diagAt t) hmem1 (diagAt (2 * t)) hmem2
    rw [hnorm_diff] at hb
    exact ((Matrix.abs_entry_le_entryMaxNorm _ i₀ i₀).trans (entryMaxNorm_le_frobNorm _)).trans hb
  have hgrad_val : (accordEmpGrad S (diagAt t) - accordEmpGrad S (diagAt (2 * t))) i₀ i₀ =
      -(1 / (2 * t)) - t * S i₀ i₀ := by
    have h1 : ((diagAt t - diagAt (2 * t)) * S) i₀ i₀ = -t * S i₀ i₀ := by
      rw [hdiff, Matrix.mul_apply, Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [hk.symm])
        (by simp)]; simp
    have hmul_sub : (diagAt t * S) i₀ i₀ - (diagAt (2 * t) * S) i₀ i₀ = -t * S i₀ i₀ := by
      simpa [Matrix.sub_mul] using h1
    rw [Matrix.sub_apply, accordEmpGrad_def, accordEmpGrad_def]
    simp only [Matrix.add_apply, Matrix.neg_apply, inv_diagPart_apply hmem1,
      inv_diagPart_apply hmem2, ↓reduceIte, diagAt, Matrix.diagonal_apply_eq]
    have ht0 : t ≠ 0 := htpos.ne'
    have hinv : -t⁻¹ - -(2 * t)⁻¹ = -(1 / (2 * t)) := by field_simp; ring
    linarith
  rw [hgrad_val] at hentry
  have hlow : 1 / (2 * t) ≤ L * t + t * |S i₀ i₀| := by
    have h1 : 1 / (2 * t) + t * S i₀ i₀ ≤ |-(1 / (2 * t)) - t * S i₀ i₀| := by
      rw [show -(1 / (2 * t)) - t * S i₀ i₀ = -(1 / (2 * t) + t * S i₀ i₀) by ring, abs_neg]
      exact le_abs_self _
    have h2 : -(t * |S i₀ i₀|) ≤ t * S i₀ i₀ := by nlinarith [neg_abs_le (S i₀ i₀), htpos.le]
    linarith
  have h1 : 1 / (2 * t) = M := by dsimp [t]; field_simp
  have ht_lt_one : t < 1 :=
    inv_lt_one_of_one_lt₀ (by dsimp [M]; linarith [abs_nonneg (S i₀ i₀)])
  have hLM : L + |S i₀ i₀| < M := by dsimp [M]; linarith
  nlinarith [abs_nonneg (S i₀ i₀)]

end SmoothAndIsta

/-! ### Closed-Form Proximal Operator, Subdifferentials, and Backtracking Line Search -/

section ProximalAndBacktrack
variable {p : ℕ}

private lemma accordProxDiag_opt_eq {τ : ℝ} (hτ : 0 < τ) (lam y : ℝ) :
    (accordProxDiag τ lam y - y) / τ = (accordProxDiag τ lam y)⁻¹ - lam := by
  set d := accordProxDiag τ lam y
  have hd : 0 < d := accordProxDiag_pos hτ lam y
  have hq : d ^ 2 - (y - τ * lam) * d - τ = 0 := accordProxDiag_quad_eq hτ.le lam y
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hd0 : d ≠ 0 := hd.ne'
  apply sub_eq_zero.mp
  have hcalc : (d - y) / τ - (d⁻¹ - lam) = (d ^ 2 - (y - τ * lam) * d - τ) / (τ * d) := by
    field_simp; ring
  rw [hcalc, hq, zero_div]

private lemma accordProxDiag_gap {τ : ℝ} (hτ : 0 < τ) (lam y : ℝ) {u : ℝ} (hu : 0 < u) :
    -Real.log (accordProxDiag τ lam y) + lam * |accordProxDiag τ lam y| +
        (1 / (2 * τ)) * (accordProxDiag τ lam y - y) ^ 2 +
        (1 / (2 * τ)) * (u - accordProxDiag τ lam y) ^ 2 ≤
      -Real.log u + lam * |u| + (1 / (2 * τ)) * (u - y) ^ 2 := by
  set d := accordProxDiag τ lam y
  have hd : 0 < d := accordProxDiag_pos hτ lam y
  have hopt : (d - y) / τ = d⁻¹ - lam := accordProxDiag_opt_eq hτ lam y
  have hlog : Real.log u - Real.log d ≤ u / d - 1 := by
    rw [← Real.log_div hu.ne' hd.ne']; exact Real.log_le_sub_one_of_pos (div_pos hu hd)
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hd0 : d ≠ 0 := hd.ne'
  have hquad : (1 / (2 * τ)) * (u - y) ^ 2 - (1 / (2 * τ)) * (d - y) ^ 2 -
      (1 / (2 * τ)) * (u - d) ^ 2 = ((d - y) / τ) * (u - d) := by field_simp; ring
  have hlin : lam * u - lam * d + ((d - y) / τ) * (u - d) = u / d - 1 := by
    rw [hopt]; field_simp; ring
  rw [abs_of_pos hd, abs_of_pos hu]; linarith

/-- Strong `1 / τ`-convexity proximal optimality gap and domain membership for the closed-form
ACCORD proximal update `accordProxStep`. -/
theorem accordProxStep_isUniqueMin {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (S Ω : Matrix (Fin p) (Fin p) ℝ) :
    accordProxStep S lam τ Ω ∈ accordDom p ∧
      ∀ Ω' ∈ accordDom p,
        accordNonsmoothPart lam (accordProxStep S lam τ Ω) +
            (1 / (2 * τ)) * (accordProxStep S lam τ Ω - (Ω - τ • (Ω * S))).frobNorm ^ 2 +
            (1 / (2 * τ)) * (Ω' - accordProxStep S lam τ Ω).frobNorm ^ 2 ≤
          accordNonsmoothPart lam Ω' +
            (1 / (2 * τ)) * (Ω' - (Ω - τ • (Ω * S))).frobNorm ^ 2 := by
  refine ⟨accordProxStep_mem_accordDom hτ S lam Ω, fun Ω' hΩ' ↦ ?_⟩
  set Ωp := accordProxStep S lam τ Ω with hΩp_def
  set Y := Ω - τ • (Ω * S) with hY_def
  have hΩ'pos : ∀ i : Fin p, 0 < Ω' i i := mem_accordDom_iff.mp hΩ'
  have hentry : ∀ i j : Fin p,
      (if i = j then -Real.log (Ωp i i) else 0) + lam * |Ωp i j| +
          (1 / (2 * τ)) * (Ωp i j - Y i j) ^ 2 + (1 / (2 * τ)) * (Ω' i j - Ωp i j) ^ 2 ≤
        (if i = j then -Real.log (Ω' i i) else 0) + lam * |Ω' i j| +
          (1 / (2 * τ)) * (Ω' i j - Y i j) ^ 2 := fun i j ↦ by
    have hYij : Y i j = Ω i j - τ * (Ω * S) i j := by
      simp [hY_def, Matrix.sub_apply, Matrix.smul_apply]
    by_cases hij : i = j
    · subst hij
      have hΩpii : Ωp i i = accordProxDiag τ lam (Y i i) := by
        simp [hΩp_def, accordProxStep_apply, hYij]
      simp only [↓reduceIte, hΩpii]; exact accordProxDiag_gap hτ lam (Y i i) (hΩ'pos i)
    · have hΩpij : Ωp i j = Real.softThreshold (τ * lam) (Y i j) := by
        simp [hΩp_def, accordProxStep_apply, hij, hYij]
      simp only [hij, ↓reduceIte, zero_add, hΩpij]
      have hst := mul_le_mul_of_nonneg_left
        (Real.proximal_gap_softThreshold (mul_nonneg hτ.le hlam) (Y i j) (Ω' i j))
        (inv_nonneg.mpr hτ.le)
      have hτ0 : τ ≠ 0 := hτ.ne'
      have hL : τ⁻¹ * ((1 / 2) * (Y i j - Real.softThreshold (τ * lam) (Y i j)) ^ 2 +
          τ * lam * |Real.softThreshold (τ * lam) (Y i j)| +
          (1 / 2) * (Ω' i j - Real.softThreshold (τ * lam) (Y i j)) ^ 2) =
          lam * |Real.softThreshold (τ * lam) (Y i j)| +
            (1 / (2 * τ)) * (Real.softThreshold (τ * lam) (Y i j) - Y i j) ^ 2 +
            (1 / (2 * τ)) * (Ω' i j - Real.softThreshold (τ * lam) (Y i j)) ^ 2 := by
        field_simp; ring
      have hR : τ⁻¹ * ((1 / 2) * (Y i j - Ω' i j) ^ 2 + τ * lam * |Ω' i j|) =
          lam * |Ω' i j| + (1 / (2 * τ)) * (Ω' i j - Y i j) ^ 2 := by field_simp; ring
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hentry i j
  have hlog_eq : ∀ M : Matrix (Fin p) (Fin p) ℝ,
      (∑ i : Fin p, ∑ j : Fin p, if i = j then -Real.log (M i i) else 0) =
        -(∑ i : Fin p, Real.log (M i i)) := fun M ↦ by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hlog_eq] at hsum
  rw [accordNonsmoothPart_def, accordNonsmoothPart_def, Matrix.entryL1Norm_def,
    Matrix.entryL1Norm_def, Matrix.frobNorm_sq_eq_sum_sq, Matrix.frobNorm_sq_eq_sum_sq,
    Matrix.frobNorm_sq_eq_sum_sq]
  simpa only [Matrix.sub_apply] using hsum

/-- Uniqueness of the proximal minimizer `accordProxStep S lam τ Ω` on `accordDom p`. -/
theorem eq_accordProxStep_of_proximal_le {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    {S Ω Ω' : Matrix (Fin p) (Fin p) ℝ} (hΩ' : Ω' ∈ accordDom p)
    (hle : accordNonsmoothPart lam Ω' +
        (1 / (2 * τ)) * (Ω' - (Ω - τ • (Ω * S))).frobNorm ^ 2 ≤
      accordNonsmoothPart lam (accordProxStep S lam τ Ω) +
        (1 / (2 * τ)) * (accordProxStep S lam τ Ω - (Ω - τ • (Ω * S))).frobNorm ^ 2) :
    Ω' = accordProxStep S lam τ Ω := by
  have hgap := (accordProxStep_isUniqueMin hτ hlam S Ω).2 Ω' hΩ'
  have hnonpos : (1 / (2 * τ)) * (Ω' - accordProxStep S lam τ Ω).frobNorm ^ 2 ≤ 0 := by linarith
  have hsq0 : (Ω' - accordProxStep S lam τ Ω).frobNorm ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hnonpos (by positivity)) (sq_nonneg _)
  exact sub_eq_zero.mp ((Matrix.frobNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hsq0))

/-- Subdifferential membership `G ∈ ∂h(Ω)` for the nonsmooth ACCORD component
`accordNonsmoothPart lam`. -/
def MemAccordNonsmoothSubdiff (lam : ℝ) (Ω G : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Ω ∈ accordDom p ∧ ∃ Z, MemEntryL1Subdiff Ω Z ∧ G = -Ω.diagPart⁻¹ + lam • Z

@[simp] theorem memAccordNonsmoothSubdiff_iff {lam : ℝ} {Ω G : Matrix (Fin p) (Fin p) ℝ} :
    MemAccordNonsmoothSubdiff lam Ω G ↔
      Ω ∈ accordDom p ∧ ∃ Z, MemEntryL1Subdiff Ω Z ∧ G = -Ω.diagPart⁻¹ + lam • Z := by rfl

/-- Subdifferential membership `W ∈ ∂f(Ω)` for the full ACCORD objective `accordObj S lam`. -/
def MemAccordObjSubdiff (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (Ω W : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∃ G, MemAccordNonsmoothSubdiff lam Ω G ∧ W = Ω * S + G

@[simp] theorem memAccordObjSubdiff_iff {S : Matrix (Fin p) (Fin p) ℝ} {lam : ℝ}
    {Ω W : Matrix (Fin p) (Fin p) ℝ} :
    MemAccordObjSubdiff S lam Ω W ↔
      ∃ G, MemAccordNonsmoothSubdiff lam Ω G ∧ W = Ω * S + G := by rfl

/-- Subgradient inequality for `MemAccordNonsmoothSubdiff`. -/
theorem MemAccordNonsmoothSubdiff.subgrad_ineq {lam : ℝ} (hlam : 0 ≤ lam)
    {Ω G : Matrix (Fin p) (Fin p) ℝ} (hG : MemAccordNonsmoothSubdiff lam Ω G)
    {Ω' : Matrix (Fin p) (Fin p) ℝ} (hΩ' : Ω' ∈ accordDom p) :
    accordNonsmoothPart lam Ω + Matrix.frobInner G (Ω' - Ω) ≤ accordNonsmoothPart lam Ω' := by
  obtain ⟨hΩ, Z, hZ, rfl⟩ := memAccordNonsmoothSubdiff_iff.mp hG
  have hlog : -(∑ i : Fin p, Real.log (Ω i i)) + Matrix.frobInner (-Ω.diagPart⁻¹) (Ω' - Ω) ≤
      -(∑ i : Fin p, Real.log (Ω' i i)) := by
    rw [Matrix.frobInner_eq_sum]
    have hdiag_sum : (∑ i : Fin p, ∑ j : Fin p, (-Ω.diagPart⁻¹) i j * (Ω' - Ω) i j) =
        ∑ i : Fin p, -(Ω i i)⁻¹ * (Ω' i i - Ω i i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [inv_diagPart_apply hΩ, hj.symm])
          (by simp)]
        simp [inv_diagPart_apply hΩ]
    rw [hdiag_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : 0 < Ω i i := mem_accordDom_iff.mp hΩ i
    have hi' : 0 < Ω' i i := mem_accordDom_iff.mp hΩ' i
    have h1 : Real.log (Ω' i i) - Real.log (Ω i i) ≤ Ω' i i / Ω i i - 1 := by
      rw [← Real.log_div hi'.ne' hi.ne']; exact Real.log_le_sub_one_of_pos (div_pos hi' hi)
    have hi0 : Ω i i ≠ 0 := hi.ne'
    have h2 : -(Ω i i)⁻¹ * (Ω' i i - Ω i i) = 1 - Ω' i i / Ω i i := by field_simp; ring
    linarith
  have hl1 : lam * Ω.entryL1Norm + Matrix.frobInner (lam • Z) (Ω' - Ω) ≤
      lam * Ω'.entryL1Norm := by
    rw [Matrix.frobInner_smul_left, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hZ.subgrad_ineq Ω') hlam
  rw [accordNonsmoothPart_def, accordNonsmoothPart_def, Matrix.frobInner_add_left]; linarith

/-- Convex subgradient inequality for `MemAccordObjSubdiff` when `S` is symmetric and positive
semidefinite. -/
theorem MemAccordObjSubdiff.subgrad_ineq {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    (hPSD : S.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) {Ω W : Matrix (Fin p) (Fin p) ℝ}
    (hW : MemAccordObjSubdiff S lam Ω W) {Ω' : Matrix (Fin p) (Fin p) ℝ}
    (hΩ' : Ω' ∈ accordDom p) :
    accordObj S lam Ω + Matrix.frobInner W (Ω' - Ω) ≤ accordObj S lam Ω' := by
  obtain ⟨G, hG, rfl⟩ := memAccordObjSubdiff_iff.mp hW
  have hsm := accordSmoothPart_add hS Ω (Ω' - Ω); rw [add_sub_cancel] at hsm
  rw [← accordSmoothPart_add_accordNonsmoothPart S lam Ω,
    ← accordSmoothPart_add_accordNonsmoothPart S lam Ω', Matrix.frobInner_add_left]
  linarith [accordSmoothPart_nonneg hPSD (Ω' - Ω), hG.subgrad_ineq hlam hΩ']

/-- Nonsmooth subdifferential optimality condition for `accordProxStep`. -/
theorem memAccordNonsmoothSubdiff_accordProxStep {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (S Ω : Matrix (Fin p) (Fin p) ℝ) :
    MemAccordNonsmoothSubdiff lam (accordProxStep S lam τ Ω)
      (-(Ω * S) - τ⁻¹ • (accordProxStep S lam τ Ω - Ω)) := by
  have hΩp : accordProxStep S lam τ Ω ∈ accordDom p := accordProxStep_mem_accordDom hτ S lam Ω
  set Ωp := accordProxStep S lam τ Ω with hΩp_def
  let Y : Matrix (Fin p) (Fin p) ℝ := fun i j ↦ Ω i j - τ * (Ω * S) i j
  rw [memAccordNonsmoothSubdiff_iff]; refine ⟨hΩp, ?_⟩
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · let Z : Matrix (Fin p) (Fin p) ℝ := fun i j ↦ if Ωp i j = 0 then 0 else Real.sign (Ωp i j)
    refine ⟨Z, memEntryL1Subdiff_iff.mpr fun i j ↦
      ⟨fun hne ↦ by simp only [Z, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne],
       fun h0 ↦ by simp only [Z, h0, ↓reduceIte, Set.mem_Icc]; norm_num⟩, ?_⟩
    ext i j
    simp only [zero_smul, add_zero, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hτ0 : τ ≠ 0 := hτ.ne'
    by_cases hij : i = j
    · subst hij
      have hΩpii : Ωp i i = accordProxDiag τ 0 (Y i i) := by
        simp [hΩp_def, Y, accordProxStep_apply]
      have hopt := accordProxDiag_opt_eq hτ 0 (Y i i); rw [← hΩpii, sub_zero] at hopt
      rw [inv_diagPart_apply hΩp i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hrel : τ⁻¹ * (Ωp i i - Y i i) = (Ωp i i)⁻¹ := by simpa [div_eq_inv_mul] using hopt
      dsimp [Y] at hrel
      have hexp : -(Ω * S) i i - τ⁻¹ * (Ωp i i - Ω i i) =
          -(τ⁻¹ * (Ωp i i - (Ω i i - τ * (Ω * S) i i))) := by field_simp; ring
      rw [hexp, hrel]
    · have hΩpij : Ωp i j = Ω i j - τ * (Ω * S) i j := by
        simp [hΩp_def, accordProxStep_apply, hij]
      rw [inv_diagPart_apply hΩp i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij, neg_zero, hΩpij]
      field_simp; ring
  · let Z : Matrix (Fin p) (Fin p) ℝ := fun i j ↦
      if i = j then 1 else (Y i j - Ωp i j) / (τ * lam)
    refine ⟨Z, ?_, ?_⟩
    · rw [memEntryL1Subdiff_iff]; intro i j
      by_cases hij : i = j
      · subst hij
        have hpos : 0 < Ωp i i := mem_accordDom_iff.mp hΩp i
        exact ⟨fun _ ↦ by simp only [Z, ↓reduceIte, Real.sign_of_pos hpos],
          fun h0 ↦ absurd h0 hpos.ne'⟩
      · have hΩpij : Ωp i j = Real.softThreshold (τ * lam) (Y i j) := by
          simp [hΩp_def, Y, accordProxStep_apply, hij]
        have hτlam : 0 < τ * lam := mul_pos hτ hlam_pos
        refine ⟨fun hne ↦ ?_, fun h0 ↦ ?_⟩
        · simp only [Z, hij, ↓reduceIte]
          rcases lt_trichotomy (Ωp i j) 0 with hlt | heq | hgt
          · rw [Real.sign_of_neg hlt]
            have hYlt := (Real.softThreshold_neg_iff hτlam.le).mp (hΩpij ▸ hlt)
            rw [hΩpij, Real.softThreshold_of_le_neg hτlam.le hYlt.le]
            field_simp [hτlam.ne']; ring
          · exact absurd heq hne
          · rw [Real.sign_of_pos hgt]
            have hYgt := (Real.softThreshold_pos_iff hτlam.le).mp (hΩpij ▸ hgt)
            rw [hΩpij, Real.softThreshold_of_ge hτlam.le hYgt.le]; field_simp [hτlam.ne']; ring
        · have habs : |Y i j| ≤ τ * lam :=
            (Real.softThreshold_eq_zero_iff hτlam.le).mp (by rw [← hΩpij, h0])
          have hZij : Z i j = Y i j / (τ * lam) := by simp [Z, hij, h0]
          rw [hZij, Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hτlam]
          exact (div_le_one hτlam).mpr habs
    · ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]
      have hτ0 : τ ≠ 0 := hτ.ne'
      have hlam0 : lam ≠ 0 := hlam_pos.ne'
      by_cases hij : i = j
      · subst hij
        have hΩpii : Ωp i i = accordProxDiag τ lam (Y i i) := by
          simp [hΩp_def, Y, accordProxStep_apply]
        have hopt := accordProxDiag_opt_eq hτ lam (Y i i); rw [← hΩpii] at hopt
        rw [inv_diagPart_apply hΩp i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        simp only [Z, ↓reduceIte, mul_one]; dsimp [Y] at hopt
        have hexp : -(Ω * S) i i - τ⁻¹ * (Ωp i i - Ω i i) =
            -((Ωp i i - (Ω i i - τ * (Ω * S) i i)) / τ) := by field_simp; ring
        linarith
      · rw [inv_diagPart_apply hΩp i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij, neg_zero,
          zero_add]
        simp only [Z, hij, ↓reduceIte]; dsimp [Y]; field_simp; ring

/-- Full-objective subgradient witness at the proximal iterate `accordProxStep S lam τ Ω`. -/
theorem memAccordObjSubdiff_accordProxStep {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (S Ω : Matrix (Fin p) (Fin p) ℝ) :
    MemAccordObjSubdiff S lam (accordProxStep S lam τ Ω)
      (accordProxStep S lam τ Ω * S - Ω * S - τ⁻¹ • (accordProxStep S lam τ Ω - Ω)) :=
  memAccordObjSubdiff_iff.mpr
    ⟨_, memAccordNonsmoothSubdiff_accordProxStep hτ hlam S Ω, by abel⟩

/-- Backtracking line-search acceptance condition for ACCORD-FBS. -/
def AccordLineSearchCond (S : Matrix (Fin p) (Fin p) ℝ) (lam τ : ℝ)
    (Ω : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  let Ω' := accordProxStep S lam τ Ω
  accordSmoothPart S Ω' ≤ accordSmoothPart S Ω + Matrix.frobInner (Ω * S) (Ω' - Ω) +
    (1 / (2 * τ)) * (Ω' - Ω).frobNorm ^ 2 ∨ τ ≤ 1 / Matrix.spectralNorm S

@[simp] theorem accordLineSearchCond_iff {S : Matrix (Fin p) (Fin p) ℝ} {lam τ : ℝ}
    {Ω : Matrix (Fin p) (Fin p) ℝ} :
    AccordLineSearchCond S lam τ Ω ↔
      (accordSmoothPart S (accordProxStep S lam τ Ω) ≤
        accordSmoothPart S Ω + Matrix.frobInner (Ω * S) (accordProxStep S lam τ Ω - Ω) +
          (1 / (2 * τ)) * (accordProxStep S lam τ Ω - Ω).frobNorm ^ 2 ∨
        τ ≤ 1 / Matrix.spectralNorm S) := by rfl

/-- Both branches of `AccordLineSearchCond` imply the smooth quadratic majorization bound at
`accordProxStep S lam τ Ω`. -/
theorem AccordLineSearchCond.quadratic_upper_bound {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    {lam τ : ℝ} (hτ : 0 < τ) {Ω : Matrix (Fin p) (Fin p) ℝ}
    (hCond : AccordLineSearchCond S lam τ Ω) :
    accordSmoothPart S (accordProxStep S lam τ Ω) ≤
      accordSmoothPart S Ω + Matrix.frobInner (Ω * S) (accordProxStep S lam τ Ω - Ω) +
        (1 / (2 * τ)) * (accordProxStep S lam τ Ω - Ω).frobNorm ^ 2 := by
  rcases accordLineSearchCond_iff.mp hCond with hquad | hstep
  · exact hquad
  · have hL : Matrix.spectralNorm S / 2 ≤ 1 / (2 * τ) := by
      rcases eq_or_lt_of_le (Matrix.spectralNorm_nonneg S) with h0 | hpos
      · rw [← h0, zero_div]; positivity
      · have hle : Matrix.spectralNorm S ≤ 1 / τ := by
          rw [le_div_iff₀ hpos] at hstep; rw [le_div_iff₀ hτ]; linarith
        linarith [show 1 / (2 * τ) = (1 / τ) / 2 by ring]
    linarith [accordSmoothPart_quadratic_upper_bound hS Ω (accordProxStep S lam τ Ω),
      mul_le_mul_of_nonneg_right hL (sq_nonneg ((accordProxStep S lam τ Ω - Ω).frobNorm))]

/-- Finite termination of geometric backtracking `τ = β ^ m * τ₀` whenever
`0 < Matrix.spectralNorm S` and `0 < β < 1`. -/
theorem exists_accordLineSearchCond_pow {S : Matrix (Fin p) (Fin p) ℝ}
    (hL : 0 < Matrix.spectralNorm S) (lam τ₀ : ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (Ω : Matrix (Fin p) (Fin p) ℝ) :
    ∃ m : ℕ, AccordLineSearchCond S lam (β ^ m * τ₀) Ω := by
  have htend : Tendsto (fun m : ℕ ↦ β ^ m * τ₀) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀.le hβ₁).mul_const τ₀
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds (one_div_pos.mpr hL))).exists
  exact ⟨m, accordLineSearchCond_iff.mpr (Or.inr hm.le)⟩

/-- Adaptive backtracking step size selected by the first geometric trial `β ^ m * τ₀` satisfying
`AccordLineSearchCond`. -/
noncomputable def accordBacktrackStepSize (S : Matrix (Fin p) (Fin p) ℝ) (lam τ₀ β : ℝ)
    (Ω : Matrix (Fin p) (Fin p) ℝ) : ℝ := by
  classical
  exact if h : ∃ m : ℕ, AccordLineSearchCond S lam (β ^ m * τ₀) Ω then
    β ^ Nat.find h * τ₀
  else τ₀

/-- First-hit characterization of `accordBacktrackStepSize` when a valid backtracking power
exists. -/
theorem exists_pow_accordBacktrackStepSize {S : Matrix (Fin p) (Fin p) ℝ} {lam τ₀ β : ℝ}
    {Ω : Matrix (Fin p) (Fin p) ℝ}
    (hex : ∃ m : ℕ, AccordLineSearchCond S lam (β ^ m * τ₀) Ω) :
    ∃ m : ℕ, accordBacktrackStepSize S lam τ₀ β Ω = β ^ m * τ₀ ∧
      AccordLineSearchCond S lam (β ^ m * τ₀) Ω ∧
      ∀ k < m, ¬ AccordLineSearchCond S lam (β ^ k * τ₀) Ω := by
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩
  dsimp [accordBacktrackStepSize]; split_ifs; rfl

/-- Acceptance, lower bound `≥ min τ₀ (β / Matrix.spectralNorm S)`, and upper bound `≤ τ₀` for
`accordBacktrackStepSize`. -/
theorem accordBacktrackStepSize_spec {S : Matrix (Fin p) (Fin p) ℝ}
    (hL : 0 < Matrix.spectralNorm S) (lam : ℝ) {τ₀ β : ℝ} (hτ₀ : 0 < τ₀) (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (Ω : Matrix (Fin p) (Fin p) ℝ) :
    AccordLineSearchCond S lam (accordBacktrackStepSize S lam τ₀ β Ω) Ω ∧
      min τ₀ (β / Matrix.spectralNorm S) ≤ accordBacktrackStepSize S lam τ₀ β Ω ∧
      accordBacktrackStepSize S lam τ₀ β Ω ≤ τ₀ := by
  obtain ⟨m, hval, hcond, hmin_m⟩ :=
    exists_pow_accordBacktrackStepSize (exists_accordLineSearchCond_pow hL lam τ₀ hβ₀ hβ₁ Ω)
  rw [hval]
  refine ⟨hcond, ?_, ?_⟩
  · cases m with
    | zero => simp
    | succ k =>
      have hnot := hmin_m k (Nat.lt_succ_self k)
      have hgt : 1 / Matrix.spectralNorm S < β ^ k * τ₀ := by
        by_contra hle; push Not at hle; exact hnot (accordLineSearchCond_iff.mpr (Or.inr hle))
      have hmul : β / Matrix.spectralNorm S < β ^ (k + 1) * τ₀ := by
        calc β / Matrix.spectralNorm S = β * (1 / Matrix.spectralNorm S) :=
              div_eq_mul_one_div _ _
          _ < β * (β ^ k * τ₀) := mul_lt_mul_of_pos_left hgt hβ₀
          _ = β ^ (k + 1) * τ₀ := by rw [pow_succ']; ring
      exact (min_le_right τ₀ (β / Matrix.spectralNorm S)).trans hmul.le
  · calc β ^ m * τ₀ ≤ 1 * τ₀ := mul_le_mul_of_nonneg_right (pow_le_one₀ hβ₀.le hβ₁.le) hτ₀.le
      _ = τ₀ := one_mul τ₀

theorem accordBacktrackStepSize_pos {S : Matrix (Fin p) (Fin p) ℝ}
    (hL : 0 < Matrix.spectralNorm S) (lam : ℝ) {τ₀ β : ℝ} (hτ₀ : 0 < τ₀) (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (Ω : Matrix (Fin p) (Fin p) ℝ) :
    0 < accordBacktrackStepSize S lam τ₀ β Ω :=
  (lt_min hτ₀ (div_pos hβ₀ hL)).trans_le (accordBacktrackStepSize_spec hL lam hτ₀ hβ₀ hβ₁ Ω).2.1

/-- General prescribed-step-size ACCORD-FBS iterate sequence. -/
noncomputable def accordFbsSeq (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (τ : ℕ → ℝ)
    (Ω₀ : Matrix (Fin p) (Fin p) ℝ) : ℕ → Matrix (Fin p) (Fin p) ℝ
  | 0 => Ω₀
  | t + 1 => accordProxStep S lam (τ t) (accordFbsSeq S lam τ Ω₀ t)

@[simp] theorem accordFbsSeq_zero (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (τ : ℕ → ℝ)
    (Ω₀ : Matrix (Fin p) (Fin p) ℝ) : accordFbsSeq S lam τ Ω₀ 0 = Ω₀ := by rfl

@[simp] theorem accordFbsSeq_succ (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (τ : ℕ → ℝ)
    (Ω₀ : Matrix (Fin p) (Fin p) ℝ) (t : ℕ) :
    accordFbsSeq S lam τ Ω₀ (t + 1) =
      accordProxStep S lam (τ t) (accordFbsSeq S lam τ Ω₀ t) := by rfl

/-- Fixed-step-size ACCORD-FBS iterate sequence. -/
noncomputable def accordFixedFbsSeq (S : Matrix (Fin p) (Fin p) ℝ) (lam τ : ℝ)
    (Ω₀ : Matrix (Fin p) (Fin p) ℝ) : ℕ → Matrix (Fin p) (Fin p) ℝ :=
  accordFbsSeq S lam (fun _ ↦ τ) Ω₀

theorem accordFixedFbsSeq_def (S : Matrix (Fin p) (Fin p) ℝ) (lam τ : ℝ)
    (Ω₀ : Matrix (Fin p) (Fin p) ℝ) :
    accordFixedFbsSeq S lam τ Ω₀ = accordFbsSeq S lam (fun _ ↦ τ) Ω₀ := by rfl

@[simp] theorem accordFixedFbsSeq_zero (S : Matrix (Fin p) (Fin p) ℝ) (lam τ : ℝ)
    (Ω₀ : Matrix (Fin p) (Fin p) ℝ) : accordFixedFbsSeq S lam τ Ω₀ 0 = Ω₀ := by rfl

@[simp] theorem accordFixedFbsSeq_succ (S : Matrix (Fin p) (Fin p) ℝ) (lam τ : ℝ)
    (Ω₀ : Matrix (Fin p) (Fin p) ℝ) (t : ℕ) :
    accordFixedFbsSeq S lam τ Ω₀ (t + 1) =
      accordProxStep S lam τ (accordFixedFbsSeq S lam τ Ω₀ t) := by rfl

/-- Backtracking-line-search ACCORD-FBS iterate sequence. -/
noncomputable def accordBacktrackFbsSeq (S : Matrix (Fin p) (Fin p) ℝ) (lam τ₀ β : ℝ)
    (Ω₀ : Matrix (Fin p) (Fin p) ℝ) : ℕ → Matrix (Fin p) (Fin p) ℝ
  | 0 => Ω₀
  | t + 1 =>
      let Ωt := accordBacktrackFbsSeq S lam τ₀ β Ω₀ t
      accordProxStep S lam (accordBacktrackStepSize S lam τ₀ β Ωt) Ωt

@[simp] theorem accordBacktrackFbsSeq_zero (S : Matrix (Fin p) (Fin p) ℝ) (lam τ₀ β : ℝ)
    (Ω₀ : Matrix (Fin p) (Fin p) ℝ) : accordBacktrackFbsSeq S lam τ₀ β Ω₀ 0 = Ω₀ := by rfl

@[simp] theorem accordBacktrackFbsSeq_succ (S : Matrix (Fin p) (Fin p) ℝ) (lam τ₀ β : ℝ)
    (Ω₀ : Matrix (Fin p) (Fin p) ℝ) (t : ℕ) :
    accordBacktrackFbsSeq S lam τ₀ β Ω₀ (t + 1) =
      accordProxStep S lam
        (accordBacktrackStepSize S lam τ₀ β (accordBacktrackFbsSeq S lam τ₀ β Ω₀ t))
        (accordBacktrackFbsSeq S lam τ₀ β Ω₀ t) := by rfl

end ProximalAndBacktrack

/-! ### One-Dimensionally Distributed Matrix Multiplication (1DMM) for HP-ACCORD -/

section DistributedMatMul
variable {m r q n p P : ℕ}

/-- Row-block slice of a matrix `A` held initially by computational node `b`. -/
def rowBlockSubmatrix (rowBlock : Fin m → Fin P) (A : Matrix (Fin m) (Fin r) ℝ) (b : Fin P) :
    Matrix {i : Fin m // rowBlock i = b} (Fin r) ℝ :=
  fun i k ↦ A i.1 k

theorem rowBlockSubmatrix_def (rowBlock : Fin m → Fin P) (A : Matrix (Fin m) (Fin r) ℝ)
    (b : Fin P) : rowBlockSubmatrix rowBlock A b = fun i k ↦ A i.1 k := by rfl

@[simp] theorem rowBlockSubmatrix_apply (rowBlock : Fin m → Fin P) (A : Matrix (Fin m) (Fin r) ℝ)
    (b : Fin P) (i : {i : Fin m // rowBlock i = b}) (k : Fin r) :
    rowBlockSubmatrix rowBlock A b i k = A i.1 k := by rfl

/-- Column-block slice of a matrix `B` stored permanently on computational node `k`. -/
def colBlockSubmatrix (colBlock : Fin q → Fin P) (B : Matrix (Fin r) (Fin q) ℝ) (k : Fin P) :
    Matrix (Fin r) {c : Fin q // colBlock c = k} ℝ :=
  fun l c ↦ B l c.1

theorem colBlockSubmatrix_def (colBlock : Fin q → Fin P) (B : Matrix (Fin r) (Fin q) ℝ)
    (k : Fin P) : colBlockSubmatrix colBlock B k = fun l c ↦ B l c.1 := by rfl

@[simp] theorem colBlockSubmatrix_apply (colBlock : Fin q → Fin P) (B : Matrix (Fin r) (Fin q) ℝ)
    (k : Fin P) (l : Fin r) (c : {c : Fin q // colBlock c = k}) :
    colBlockSubmatrix colBlock B k l c = B l c.1 := by rfl

/-- Local column-block product `G_k = [(A_1 B_k)ᵀ, ..., (A_P B_k)ᵀ]ᵀ` computed on node `k`
from received row blocks `A_b` and local column block `B_k`. -/
def oneDimNodeColOut (rowBlock : Fin m → Fin P) (colBlock : Fin q → Fin P)
    (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin q) ℝ) (k : Fin P) :
    Matrix (Fin m) {c : Fin q // colBlock c = k} ℝ :=
  fun i c ↦ (rowBlockSubmatrix rowBlock A (rowBlock i) * colBlockSubmatrix colBlock B k)
    ⟨i, rfl⟩ c

theorem oneDimNodeColOut_def (rowBlock : Fin m → Fin P) (colBlock : Fin q → Fin P)
    (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin q) ℝ) (k : Fin P) :
    oneDimNodeColOut rowBlock colBlock A B k =
      fun i c ↦ (rowBlockSubmatrix rowBlock A (rowBlock i) * colBlockSubmatrix colBlock B k)
        ⟨i, rfl⟩ c := by rfl

@[simp] theorem oneDimNodeColOut_apply (rowBlock : Fin m → Fin P) (colBlock : Fin q → Fin P)
    (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin q) ℝ) (k : Fin P) (i : Fin m)
    (c : {c : Fin q // colBlock c = k}) :
    oneDimNodeColOut rowBlock colBlock A B k i c = (A * B) i c.1 := by
  simp [oneDimNodeColOut_def, Matrix.mul_apply]

/-- Assembled output `G = [G_1, ..., G_P]` of one-dimensionally distributed matrix multiplication
(1DMM) across `P` computational nodes. -/
def oneDimDistMatMul (rowBlock : Fin m → Fin P) (colBlock : Fin q → Fin P)
    (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin q) ℝ) : Matrix (Fin m) (Fin q) ℝ :=
  fun i j ↦ oneDimNodeColOut rowBlock colBlock A B (colBlock j) i ⟨j, rfl⟩

theorem oneDimDistMatMul_def (rowBlock : Fin m → Fin P) (colBlock : Fin q → Fin P)
    (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin q) ℝ) :
    oneDimDistMatMul rowBlock colBlock A B =
      fun i j ↦ oneDimNodeColOut rowBlock colBlock A B (colBlock j) i ⟨j, rfl⟩ := by rfl

@[simp] theorem oneDimDistMatMul_apply (rowBlock : Fin m → Fin P) (colBlock : Fin q → Fin P)
    (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin q) ℝ) (i : Fin m) (j : Fin q) :
    oneDimDistMatMul rowBlock colBlock A B i j = (A * B) i j := by
  simp [oneDimDistMatMul_def]

/-- Assembling the local node outputs of 1DMM reproduces the exact matrix product `A * B`. -/
theorem oneDimDistMatMul_eq_mul (rowBlock : Fin m → Fin P) (colBlock : Fin q → Fin P)
    (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin q) ℝ) :
    oneDimDistMatMul rowBlock colBlock A B = A * B := by
  ext i j; exact oneDimDistMatMul_apply rowBlock colBlock A B i j

/-- Cyclic ring shifts `k + j` over `j : Fin P` visit every block index `b : Fin P`
on node `k`. -/
theorem oneDimRingShift_surjective [NeZero P] (k : Fin P) :
    Function.Surjective (fun j : Fin P ↦ k + j) :=
  add_left_surjective k

/-- Two-stage HP-ACCORD gradient identity
`(1 / n) • ((Ω * Xᵀ) * X) = Ω * TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)` for
the `n ≪ p` regime, together with exact realization via two successive 1DMM passes. -/
theorem twoStepOneDimDistMatMul_eq_accordSmoothGrad (rowBlock : Fin p → Fin P)
    (sampleBlock : Fin n → Fin P) (colBlock : Fin p → Fin P)
    (X : Matrix (Fin n) (Fin p) ℝ) (Ω : Matrix (Fin p) (Fin p) ℝ) :
    (1 / (n : ℝ)) • oneDimDistMatMul rowBlock colBlock
        (oneDimDistMatMul rowBlock sampleBlock Ω Xᵀ) X =
        Ω * TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k) ∧
      (1 / (n : ℝ)) • ((Ω * Xᵀ) * X) =
        Ω * TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k) := by
  rw [oneDimDistMatMul_eq_mul, oneDimDistMatMul_eq_mul]
  have h : (1 / (n : ℝ)) • ((Ω * Xᵀ) * X) =
      Ω * TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k) := by
    rw [sampleSecondMoment_eq_inv_smul_transpose_mul, Matrix.mul_smul, Matrix.mul_assoc]
  exact ⟨h, h⟩

end DistributedMatMul

/-! ### Canonical Sublevel Bounds, Proximal Descent, and Sample-Covariance Smooth Part -/

section SublevelAndDescent
variable {n p : ℕ}

/-- Canonical sublevel `ℓ₁`-radius bound `R(p, λ, M)` on `{Ω ∈ accordDom p | f(Ω) ≤ M}`. -/
noncomputable def sublevelRadius (p : ℕ) (lam M : ℝ) : ℝ :=
  max 1 ((2 / lam) * (M - (p : ℝ) * (1 + Real.log (lam / 2))))

theorem sublevelRadius_def (p : ℕ) (lam M : ℝ) :
    sublevelRadius p lam M =
      max 1 ((2 / lam) * (M - (p : ℝ) * (1 + Real.log (lam / 2)))) := by rfl

/-- Canonical sublevel positive diagonal lower bound `c_min(p, λ, M)` on
`{Ω ∈ accordDom p | f(Ω) ≤ M}`. -/
noncomputable def sublevelDiagMin (p : ℕ) (lam M : ℝ) : ℝ :=
  min (1 / 2) (Real.exp (-(M + (p : ℝ) * Real.log (sublevelRadius p lam M))))

theorem sublevelDiagMin_def (p : ℕ) (lam M : ℝ) :
    sublevelDiagMin p lam M =
      min (1 / 2) (Real.exp (-(M + (p : ℝ) * Real.log (sublevelRadius p lam M)))) := by rfl

/-- Uniform sublevel-set `ℓ₁` upper bound and diagonal lower bound on
`{Ω ∈ accordDom p | accordObj S lam Ω ≤ M}`. -/
theorem sublevel_bounds {S : Matrix (Fin p) (Fin p) ℝ} (hPSD : S.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (M : ℝ) :
    1 ≤ sublevelRadius p lam M ∧ 0 < sublevelDiagMin p lam M ∧
      sublevelDiagMin p lam M ≤ 1 / 2 ∧
      ∀ Ω ∈ accordDom p, accordObj S lam Ω ≤ M →
        Ω.entryL1Norm ≤ sublevelRadius p lam M ∧
          ∀ i : Fin p, sublevelDiagMin p lam M ≤ Ω i i := by
  let R := sublevelRadius p lam M
  let c := sublevelDiagMin p lam M
  let β₀ := 1 + Real.log (lam / 2)
  have hR1 : 1 ≤ R := le_max_left 1 _
  refine ⟨hR1, lt_min (by norm_num) (Real.exp_pos _), min_le_left _ _, fun Ω hΩ hM ↦ ?_⟩
  have hΩpos : ∀ i : Fin p, 0 < Ω i i := mem_accordDom_iff.mp hΩ
  have hdiag_lb : ∀ i : Fin p, β₀ ≤ -Real.log (Ω i i) + (lam / 2) * Ω i i := fun i ↦ by
    have hle := Real.log_le_sub_one_of_pos (mul_pos (half_pos hlam) (hΩpos i))
    rw [Real.log_mul (half_pos hlam).ne' (hΩpos i).ne'] at hle; dsimp [β₀]; linarith
  have hsum_lb : (p : ℝ) * β₀ ≤
      -(∑ i : Fin p, Real.log (Ω i i)) + (lam / 2) * ∑ i : Fin p, Ω i i := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hdiag_lb i
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using hsum
  have htr_le_l1 : (∑ i : Fin p, Ω i i) ≤ Ω.entryL1Norm := by
    rw [Matrix.entryL1Norm_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← abs_of_pos (hΩpos i)]
    exact Finset.single_le_sum (f := fun j : Fin p ↦ |Ω i j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
  have htr_mul : (lam / 2) * ∑ i : Fin p, Ω i i ≤ (lam / 2) * Ω.entryL1Norm :=
    mul_le_mul_of_nonneg_left htr_le_l1 (half_pos hlam).le
  have hobj_eq : accordObj S lam Ω =
      -(∑ i : Fin p, Real.log (Ω i i)) + accordSmoothPart S Ω + lam * Ω.entryL1Norm := by
    rw [← accordSmoothPart_add_accordNonsmoothPart, accordNonsmoothPart_def]; ring
  have hl1_half : (lam / 2) * Ω.entryL1Norm ≤ M - (p : ℝ) * β₀ := by
    linarith [accordSmoothPart_nonneg hPSD Ω]
  have hl1_R : Ω.entryL1Norm ≤ R := by
    have hmul := mul_le_mul_of_nonneg_left hl1_half (div_nonneg zero_le_two hlam.le)
    have hlam0 : lam ≠ 0 := hlam.ne'
    have hcancel : (2 / lam) * ((lam / 2) * Ω.entryL1Norm) = Ω.entryL1Norm := by field_simp
    rw [hcancel] at hmul; exact hmul.trans (le_max_right 1 _)
  refine ⟨hl1_R, fun i₀ ↦ ?_⟩
  have hΩ_le_R : ∀ i : Fin p, Ω i i ≤ R := fun i ↦
    (abs_of_pos (hΩpos i)).symm.trans_le <|
      ((Matrix.abs_entry_le_entryMaxNorm Ω i i).trans
        ((entryMaxNorm_le_frobNorm Ω).trans (frobNorm_le_entryL1Norm Ω))).trans hl1_R
  have herase_le : (∑ i ∈ Finset.univ.erase i₀, Real.log (Ω i i)) ≤ (p : ℝ) * Real.log R := by
    calc (∑ i ∈ Finset.univ.erase i₀, Real.log (Ω i i))
        ≤ ∑ _ ∈ Finset.univ.erase i₀, Real.log R :=
          Finset.sum_le_sum fun i _ ↦ Real.log_le_log (hΩpos i) (hΩ_le_R i)
      _ = ((Finset.univ.erase i₀).card : ℝ) * Real.log R := by simp
      _ ≤ (p : ℝ) * Real.log R := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin p))
          (Real.log_nonneg hR1)
  have hsplit := (Finset.add_sum_erase Finset.univ (fun i : Fin p ↦ Real.log (Ω i i))
    (Finset.mem_univ i₀)).symm
  have hlog_lb : -(M + (p : ℝ) * Real.log R) ≤ Real.log (Ω i₀ i₀) := by
    linarith [accordSmoothPart_nonneg hPSD Ω, mul_nonneg hlam.le (Matrix.entryL1Norm_nonneg Ω)]
  exact (min_le_right _ _).trans
    ((Real.exp_le_exp.mpr hlog_lb).trans_eq (Real.exp_log (hΩpos i₀)))

/-- Nonsmooth proximal descent inequality for `accordProxStep`. -/
theorem prox_step_descent (S : Matrix (Fin p) (Fin p) ℝ) {lam τ : ℝ} (hτ : 0 < τ)
    (hlam : 0 ≤ lam) {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω ∈ accordDom p) :
    accordNonsmoothPart lam (accordProxStep S lam τ Ω) +
        Matrix.frobInner (Ω * S) (accordProxStep S lam τ Ω - Ω) +
        (1 / τ) * (accordProxStep S lam τ Ω - Ω).frobNorm ^ 2 ≤
      accordNonsmoothPart lam Ω := by
  set Ωp := accordProxStep S lam τ Ω
  have hineq := (memAccordNonsmoothSubdiff_accordProxStep hτ hlam S Ω).subgrad_ineq hlam hΩ
  have hinner : Matrix.frobInner (-(Ω * S) - τ⁻¹ • (Ωp - Ω)) (Ω - Ωp) =
      Matrix.frobInner (Ω * S) (Ωp - Ω) + (1 / τ) * (Ωp - Ω).frobNorm ^ 2 := by
    have h1 : Ω - Ωp = (-1 : ℝ) • (Ωp - Ω) := by ext i j; simp
    have h2 : -(Ω * S) = (-1 : ℝ) • (Ω * S) := by ext i j; simp
    rw [h1, h2, Matrix.frobInner_sub_left, Matrix.frobInner_smul_right,
      Matrix.frobInner_smul_right, Matrix.frobInner_smul_left, Matrix.frobInner_smul_left,
      ← frobNorm_sq_eq_frobInner (Ωp - Ω), one_div]
    ring
  linarith

/-- Sample-covariance representation `(1 / (2 n)) ‖Ω Xᵀ‖_F²` of `accordSmoothPart`. -/
theorem accordSmoothPart_sampleSecondMoment {X : Matrix (Fin n) (Fin p) ℝ}
    (Ω : Matrix (Fin p) (Fin p) ℝ) :
    accordSmoothPart (TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)) Ω =
      (1 / (2 * (n : ℝ))) * (Ω * Xᵀ).frobNorm ^ 2 := by
  rw [accordSmoothPart_def, sampleSecondMoment_eq_inv_smul_transpose_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, frobNorm_sq_eq_trace]
  have htr : (Ωᵀ * Ω * (Xᵀ * X)).trace = ((Ω * Xᵀ)ᵀ * (Ω * Xᵀ)).trace := by
    calc (Ωᵀ * Ω * (Xᵀ * X)).trace
        = ((Ωᵀ * Ω * Xᵀ) * X).trace := by simp only [Matrix.mul_assoc]
      _ = (X * (Ωᵀ * Ω * Xᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = ((Ω * Xᵀ)ᵀ * (Ω * Xᵀ)).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr]; ring

end SublevelAndDescent

end Papers.arxiv_2412_11554
