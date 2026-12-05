module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Xiang, Haifeng Wang, Jiayi Lv, Yujie
   Wang, Yuxue Wang, Yuxuan Ma, Jinchi Chen, "Riemannian Gradient Descent Method to Joint Blind
   Super-Resolution and Demixing in ISAC", arXiv:2410.08607 (v1),
   https://arxiv.org/abs/2410.08607. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08607.Perturbation
public import Papers.arxiv_2410_08607.TangentRIP
public import Papers.arxiv_2410_08607.SpectralInitConcentration

/-!
# Section VI Five-Term Decomposition, One-Step Contraction, and Theorem IV.3

Formalization of `arXiv:2410.08607v1` (`iccFIHT.tex`, lines
503–517, 602–684) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Five-term tangent-step decomposition (`rgdTangentStep_sub_eq_five_terms`, `termI1`–`termI4`).
2. Individual bounds and one-step contraction (`termI1_le`–`termI4_le`,
   `prodFrobNorm_rgdStep_sub_le_rate`, `prodFrobNorm_rgdStep_sub_le_half`).
3. Theorem IV.3: `rgdIter_prodFrobNorm_le`, `rgdIter_rank_eq`,
   `theorem_4_3_deterministic_linear_convergence`, and unconditional high-probability guarantees
   `theorem_4_3_high_prob_spectralInit`, `theorem_4_3_high_prob_from_obs`,
   `theorem_4_3_high_prob_spectralInit_fixed_eps`, and `theorem_4_3_high_prob_from_obs_fixed_eps`.
-/

public section

namespace Papers.arxiv_2410_08607

open scoped BigOperators Matrix ComplexConjugate

/-! ### 1. Five-Term Decomposition of $\bm{W}_t - \bm{Z}_\natural$ (`iccFIHT.tex`, lines 612–639) -/

section FiveTermDecomposition

/-- Term $I_1 := \|(\mathcal{I} - \mathcal{P}_{\mathcal{S}_t})(\bm{Z}_t - \bm{Z}_\natural)\|$
(`iccFIHT.tex`, line 635). -/
noncomputable def termI1 {K n₁ s n₂ : ℕ}
    (Z_nat Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) : ℝ :=
  prodFrobNorm (fun k ↦ tangentComplProj (Z_t k) (Z_t k - Z_nat k))

theorem termI1_def {K n₁ s n₂ : ℕ} (Z_nat Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    termI1 Z_nat Z_t = prodFrobNorm (fun k ↦ tangentComplProj (Z_t k) (Z_t k - Z_nat k)) := by rfl

/-- $I_1 = \|(\mathcal{I} - \mathcal{P}_{\mathcal{S}_t})(\bm{Z}_\natural)\|_{\mathsf{F}}$
(`iccFIHT.tex`, lines 648–649). -/
theorem termI1_eq_prodFrobNorm_tangentComplProj_nat {K n₁ s n₂ : ℕ}
    (Z_nat Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    termI1 Z_nat Z_t = prodFrobNorm (fun k ↦ tangentComplProj (Z_t k) (Z_nat k)) := by
  rw [termI1]
  have h : (fun k ↦ tangentComplProj (Z_t k) (Z_t k - Z_nat k)) =
      fun k ↦ -(tangentComplProj (Z_t k) (Z_nat k)) := by
    ext k : 1; exact tangentComplProj_sub_self_left (Z_t k) (Z_nat k)
  rw [h, prodFrobNorm_neg]

/-- Term $I_2 := \|\mathcal{P}_{\mathcal{S}_t}\widetilde{\mathcal{G}}\mathcal{A}^*\mathcal{A}
\widetilde{\mathcal{G}}^*(\mathcal{I} - \mathcal{P}_{\mathcal{S}_t})
(\bm{Z}_t - \bm{Z}_\natural)\|_{\mathsf{F}}$ (`iccFIHT.tex`, line 636). -/
noncomputable def termI2 {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) : ℝ :=
  prodFrobNorm (fun k ↦ tangentProj (Z_t k) (normHankelLift hn (jointMeasAdjoint B
    (jointMeasOp B (fun l ↦ normHankelAdjoint n (tangentComplProj (Z_t l) (Z_t l - Z_nat l)))) k)))

theorem termI2_def {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1) (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    termI2 hn B Z_nat Z_t = prodFrobNorm (fun k ↦ tangentProj (Z_t k) (normHankelLift hn
      (jointMeasAdjoint B (jointMeasOp B
        (fun l ↦ normHankelAdjoint n (tangentComplProj (Z_t l) (Z_t l - Z_nat l)))) k))) := by rfl

/-- Term $I_3 := \|\mathcal{P}_{\mathcal{S}_t}\widetilde{\mathcal{G}}\widetilde{\mathcal{G}}^*
(\mathcal{I} - \mathcal{P}_{\mathcal{S}_t})(\bm{Z}_t - \bm{Z}_\natural)\|_{\mathsf{F}}$
(`iccFIHT.tex`, line 637). -/
noncomputable def termI3 {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z_nat Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) : ℝ :=
  prodFrobNorm (fun k ↦ tangentProj (Z_t k)
    (normHankelProj hn (tangentComplProj (Z_t k) (Z_t k - Z_nat k))))

theorem termI3_def {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z_nat Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    termI3 hn Z_nat Z_t = prodFrobNorm (fun k ↦ tangentProj (Z_t k)
      (normHankelProj hn (tangentComplProj (Z_t k) (Z_t k - Z_nat k)))) := by rfl

/-- Term $I_4 := \|\mathcal{P}_{\mathcal{S}_t}\widetilde{\mathcal{G}}(\mathcal{I} -
\mathcal{A}^*\mathcal{A})\widetilde{\mathcal{G}}^*\mathcal{P}_{\mathcal{S}_t}
(\bm{Z}_t - \bm{Z}_\natural)\|_{\mathsf{F}}$ (`iccFIHT.tex`, line 638). -/
noncomputable def termI4 {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) : ℝ :=
  prodFrobNorm (riemannianMeasOp hn B Z_t (fun k ↦ Z_t k - Z_nat k))

theorem termI4_def {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1) (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    termI4 hn B Z_nat Z_t =
      prodFrobNorm (riemannianMeasOp hn B Z_t (fun k ↦ Z_t k - Z_nat k)) := by rfl

/-- **Exact five-term decomposition of $\bm{W}_t - \bm{Z}_\natural$ (`iccFIHT.tex`,
lines 612–630).** -/
theorem rgdTangentStep_sub_eq_five_terms {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (α : ℝ) (k : Fin K)
    (hZnat : normHankelComplProj hn (Z_nat k) = 0) :
    rgdTangentStep hn B Z_nat α Z_t k - Z_nat k =
      ((1 - α : ℝ) : ℂ) • tangentProj (Z_t k) (Z_t k - Z_nat k) +
        tangentComplProj (Z_t k) (Z_t k - Z_nat k) -
        (α : ℂ) • tangentProj (Z_t k) (normHankelLift hn (jointMeasAdjoint B (jointMeasOp B
          (fun l ↦ normHankelAdjoint n (tangentComplProj (Z_t l) (Z_t l - Z_nat l)))) k)) +
        (α : ℂ) • tangentProj (Z_t k)
          (normHankelProj hn (tangentComplProj (Z_t k) (Z_t k - Z_nat k))) +
        (α : ℂ) • riemannianMeasOp hn B Z_t (fun l ↦ Z_t l - Z_nat l) k := by
  let E := fun l ↦ Z_t l - Z_nat l; let P_E := fun l ↦ tangentProj (Z_t l) (E l)
  let N_E := fun l ↦ tangentComplProj (Z_t l) (E l)
  have hE_split : ∀ l : Fin K, E l = P_E l + N_E l := fun l ↦ by
    dsimp [P_E, N_E]; rw [tangentComplProj_def]; abel
  have hW : rgdTangentStep hn B Z_nat α Z_t k - Z_nat k =
      P_E k + N_E k - (α : ℂ) • tangentProj (Z_t k) (rgdGradient hn B Z_nat Z_t k) := by
    rw [rgdTangentStep_def, show Z_t k - (α : ℂ) • tangentProj (Z_t k)
      (rgdGradient hn B Z_nat Z_t k) - Z_nat k = E k - (α : ℂ) • tangentProj (Z_t k)
      (rgdGradient hn B Z_nat Z_t k) by dsimp [E]; abel, hE_split k]
  have hgrad' : rgdGradient hn B Z_nat Z_t k = E k - (normHankelProj hn (E k) - normHankelLift hn
      (jointMeasAdjoint B (jointMeasOp B (fun l ↦ normHankelAdjoint n (E l))) k)) := by
    dsimp [E]; rw [← sub_rgdGradient_eq_of_normHankelComplProj_eq_zero hn B Z_nat Z_t k hZnat]; abel
  have hproj_E : normHankelProj hn (E k) = normHankelProj hn (P_E k) + normHankelProj hn (N_E k) :=
    by conv_lhs => rw [hE_split k]; exact normHankelProj_add hn (P_E k) (N_E k)
  have hmeas_E : normHankelLift hn
      (jointMeasAdjoint B (jointMeasOp B (fun l ↦ normHankelAdjoint n (E l))) k) =
      normHankelLift hn (jointMeasAdjoint B (jointMeasOp B (fun l ↦ normHankelAdjoint n (P_E l))) k)
        + normHankelLift hn
          (jointMeasAdjoint B (jointMeasOp B (fun l ↦ normHankelAdjoint n (N_E l))) k) := by
    have hop : jointMeasOp B (fun l ↦ normHankelAdjoint n (E l)) =
        fun j ↦ jointMeasOp B (fun l ↦ normHankelAdjoint n (P_E l)) j +
          jointMeasOp B (fun l ↦ normHankelAdjoint n (N_E l)) j := by
      ext j; simp only [jointMeasOp_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [hE_split l, normHankelAdjoint_add, measOp_add, Pi.add_apply]
    rw [hop, jointMeasAdjoint_add, normHankelLift_add]
  have hM : riemannianMeasOp hn B Z_t E k =
      tangentProj (Z_t k) (normHankelProj hn (P_E k)) - tangentProj (Z_t k) (normHankelLift hn
        (jointMeasAdjoint B (jointMeasOp B (fun l ↦ normHankelAdjoint n (P_E l))) k)) := by
    rw [riemannianMeasOp_def, normHankelLift_sub, ← normHankelProj_def, tangentProj_sub]
  rw [hW, hgrad', tangentProj_sub, show tangentProj (Z_t k) (E k) = P_E k from rfl,
    hproj_E, hmeas_E, tangentProj_sub, tangentProj_add, tangentProj_add, hM]
  ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Complex.ofReal_sub, Complex.ofReal_one]; ring

/-- **Five-term triangle inequality for $\|\bm{W}_t - \bm{Z}_\natural\|_{\mathsf{F}}$
(`iccFIHT.tex`, lines 633–639).** -/
theorem prodFrobNorm_rgdTangentStep_sub_le_terms {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (α : ℝ) (hα_nonneg : 0 ≤ α) (hα_le_one : α ≤ 1)
    (hZnat : ∀ k : Fin K, normHankelComplProj hn (Z_nat k) = 0) :
    prodFrobNorm (fun k ↦ rgdTangentStep hn B Z_nat α Z_t k - Z_nat k) ≤
      (1 - α) * prodFrobNorm (fun k ↦ Z_t k - Z_nat k) + termI1 Z_nat Z_t +
        α * termI2 hn B Z_nat Z_t + α * termI3 hn Z_nat Z_t + α * termI4 hn B Z_nat Z_t := by
  let S0 := fun k ↦ ((1 - α : ℝ) : ℂ) • tangentProj (Z_t k) (Z_t k - Z_nat k)
  let S1 := fun k ↦ tangentComplProj (Z_t k) (Z_t k - Z_nat k)
  let S2 := fun k ↦ -((α : ℂ) • tangentProj (Z_t k) (normHankelLift hn (jointMeasAdjoint B
    (jointMeasOp B (fun l ↦ normHankelAdjoint n (tangentComplProj (Z_t l) (Z_t l - Z_nat l)))) k)))
  let S3 := fun k ↦ (α : ℂ) • tangentProj (Z_t k)
    (normHankelProj hn (tangentComplProj (Z_t k) (Z_t k - Z_nat k)))
  let S4 := fun k ↦ (α : ℂ) • riemannianMeasOp hn B Z_t (fun l ↦ Z_t l - Z_nat l) k
  rw [show (fun k ↦ rgdTangentStep hn B Z_nat α Z_t k - Z_nat k) =
      fun k ↦ S0 k + S1 k + S2 k + S3 k + S4 k by
    ext k : 1; rw [rgdTangentStep_sub_eq_five_terms hn B Z_nat Z_t α k (hZnat k)]
    dsimp [S0, S1, S2, S3, S4]; abel]
  have hS0 : prodFrobNorm S0 ≤ (1 - α) * prodFrobNorm (fun k ↦ Z_t k - Z_nat k) := by
    rw [prodFrobNorm_smul_real (1 - α) _, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (prodFrobNorm_tangentProj_le Z_t _) (by linarith)
  have hS1 : prodFrobNorm S1 = termI1 Z_nat Z_t := rfl
  have hS2 : prodFrobNorm S2 = α * termI2 hn B Z_nat Z_t := by
    rw [prodFrobNorm_neg, prodFrobNorm_smul_real, abs_of_nonneg hα_nonneg, termI2]
  have hS3 : prodFrobNorm S3 = α * termI3 hn Z_nat Z_t := by
    rw [prodFrobNorm_smul_real, abs_of_nonneg hα_nonneg, termI3]
  have hS4 : prodFrobNorm S4 = α * termI4 hn B Z_nat Z_t := by
    rw [prodFrobNorm_smul_real, abs_of_nonneg hα_nonneg, termI4]
  linarith [prodFrobNorm_add_le (fun k ↦ S0 k + S1 k + S2 k + S3 k) S4,
    prodFrobNorm_add_le (fun k ↦ S0 k + S1 k + S2 k) S3,
    prodFrobNorm_add_le (fun k ↦ S0 k + S1 k) S2, prodFrobNorm_add_le S0 S1]

end FiveTermDecomposition

/-! ### 2. Bounds on $I_1, I_2, I_3, I_4$ and One-Step Contraction (`iccFIHT.tex`, lines 643–683) -/

section OneStepContraction

open scoped Matrix.Norms.Frobenius

private lemma div_two_mul_le_div {ε d : ℝ} (hε : 0 ≤ ε) (hd : 0 ≤ d) :
    ε / (2 * d) ≤ ε / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  linarith [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (inv_nonneg.mpr hd)) hε]

/-- **Bound on $I_1$ (`iccFIHT.tex`, lines 647–653).** -/
theorem termI1_le {K s n₁ n₂ r : ℕ} {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ}
    {σ : Fin K → Fin r → ℝ} {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k))
    {σ_r : Fin K → ℝ} (hσ_pos : ∀ k : Fin K, 0 < σ_r k)
    (hσ_le : ∀ (k : Fin K) (i : Fin r), σ_r k ≤ σ k i)
    {Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₀ ε : ℝ} (hε : 0 ≤ ε)
    (hrel : ∀ k : Fin K, ‖Z_t k - Z_nat k‖ / σ_r k ≤ ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) :
    termI1 Z_nat Z_t ≤
      (ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) * prodFrobNorm (fun k ↦ Z_t k - Z_nat k) := by
  rw [termI1_eq_prodFrobNorm_tangentComplProj_nat]
  exact prodFrobNorm_tangentComplProj_le hSVD hσ_pos hσ_le
    (div_nonneg hε (mul_nonneg zero_le_two (Real.sqrt_nonneg _))) hrel

/-- **Bound on $I_2$ (`iccFIHT.tex`, lines 656–659).** -/
theorem termI2_le {K n s n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ} (hB : HasMu0IncoherentColumns B μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ} {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k))
    {σ_r : Fin K → ℝ} (hσ_pos : ∀ k : Fin K, 0 < σ_r k)
    (hσ_le : ∀ (k : Fin K) (i : Fin r), σ_r k ≤ σ k i)
    {Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} (hrank : ∀ k : Fin K, (Z_t k).rank ≤ r)
    {ε : ℝ} (hRIP : HasTangentRIP hn B Z_nat ε)
    (hrel : ∀ k : Fin K, ‖Z_t k - Z_nat k‖ / σ_r k ≤ ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) :
    termI2 hn B Z_nat Z_t ≤ (3 * ε / 2) * prodFrobNorm (fun k ↦ Z_t k - Z_nat k) := by
  have hε : 0 ≤ ε := hRIP.1
  have hKμs : 0 ≤ (K : ℝ) * μ₀ * s := by positivity [hB.mu0_nonneg]
  let N_t := fun k ↦ tangentComplProj (Z_t k) (Z_t k - Z_nat k)
  have h1 := prodFrobNorm_tangentProj_iter_jointMeasAdjoint_le hn₁ hn₂ hn hB hSVD hσ_pos hσ_le
    hrank hRIP (fun k ↦ (hrel k).trans (div_two_mul_le_div hε (Real.sqrt_nonneg _)))
    (jointMeasOp B (fun l ↦ normHankelAdjoint n (N_t l)))
  have h2 := vecL2Norm_jointMeasOp_normHankelAdjoint_le hn₁ hn₂ hn hB N_t
  have h3 := termI1_le hSVD hσ_pos hσ_le hε hrel
  have hcoeff : 3 * Real.sqrt (1 + ε) * Real.sqrt (K * μ₀ * s) *
      (ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) ≤ 3 * ε / 2 := by
    rw [Real.sqrt_mul hKμs]
    by_cases h0 : Real.sqrt (K * μ₀ * s) = 0
    · rw [h0, mul_zero, zero_mul]; linarith
    · have h1e_ne : Real.sqrt (1 + ε) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
      exact le_of_eq (by field_simp [h0, h1e_ne])
  have hstep := h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)) (by positivity)))
  rw [termI2_def]
  calc prodFrobNorm (fun k ↦ tangentProj (Z_t k) (normHankelLift hn (jointMeasAdjoint B
          (jointMeasOp B (fun l ↦ normHankelAdjoint n (N_t l))) k)))
      ≤ (3 * Real.sqrt (1 + ε) * Real.sqrt (K * μ₀ * s) *
          (ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε))))) *
          prodFrobNorm (fun k ↦ Z_t k - Z_nat k) := by linarith
    _ ≤ (3 * ε / 2) * prodFrobNorm (fun k ↦ Z_t k - Z_nat k) :=
        mul_le_mul_of_nonneg_right hcoeff (prodFrobNorm_nonneg _)

/-- **Bound on $I_3$ (`iccFIHT.tex`, lines 662–665):** $I_3 \le I_1$. -/
theorem termI3_le_termI1 {K n s n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    (Z_nat Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    termI3 hn Z_nat Z_t ≤ termI1 Z_nat Z_t :=
  prodFrobNorm_le_of_component_le fun k ↦
    (frobenius_norm_tangentProj_le (Z_t k) _).trans (frobenius_norm_normHankelProj_le hn₁ hn₂ hn _)

theorem termI3_le {K n s n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ} {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k))
    {σ_r : Fin K → ℝ} (hσ_pos : ∀ k : Fin K, 0 < σ_r k)
    (hσ_le : ∀ (k : Fin K) (i : Fin r), σ_r k ≤ σ k i)
    {Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₀ ε : ℝ} (hε : 0 ≤ ε)
    (hrel : ∀ k : Fin K, ‖Z_t k - Z_nat k‖ / σ_r k ≤ ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) :
    termI3 hn Z_nat Z_t ≤
      (ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) * prodFrobNorm (fun k ↦ Z_t k - Z_nat k) :=
  (termI3_le_termI1 hn₁ hn₂ hn Z_nat Z_t).trans (termI1_le hSVD hσ_pos hσ_le hε hrel)

/-- **Bound on $I_4$ (`iccFIHT.tex`, lines 668–669).** -/
theorem termI4_le {K n s n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ} (hB : HasMu0IncoherentColumns B μ₀)
    (hKμs_ge_one : 1 ≤ (K : ℝ) * μ₀ * s) {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ}
    {σ : Fin K → Fin r → ℝ} {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k))
    {σ_r : Fin K → ℝ} (hσ_pos : ∀ k : Fin K, 0 < σ_r k)
    (hσ_le : ∀ (k : Fin K) (i : Fin r), σ_r k ≤ σ k i)
    {Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} (hrank : ∀ k : Fin K, (Z_t k).rank ≤ r)
    {ε : ℝ} (hRIP : HasTangentRIP hn B Z_nat ε)
    (hrel : ∀ k : Fin K, ‖Z_t k - Z_nat k‖ / σ_r k ≤ ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) :
    termI4 hn B Z_nat Z_t ≤ 21 * ε * prodFrobNorm (fun k ↦ Z_t k - Z_nat k) :=
  prodFrobNorm_riemannianMeasOp_iter_le hn₁ hn₂ hn hB hKμs_ge_one hSVD hσ_pos hσ_le hrank hRIP
    (fun k ↦ (hrel k).trans (div_two_mul_le_div hRIP.1 (Real.sqrt_nonneg _)))
    (fun k ↦ Z_t k - Z_nat k)

/-- **Combined one-step contraction rate (`iccFIHT.tex`, lines 673–680).** -/
theorem prodFrobNorm_rgdStep_sub_le_rate {K n s n₁ n₂ r : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ} (hB : HasMu0IncoherentColumns B μ₀)
    (hKμs_ge_one : 1 ≤ (K : ℝ) * μ₀ * s) {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ}
    {σ : Fin K → Fin r → ℝ} {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k))
    (hZnat : ∀ k : Fin K, normHankelComplProj hn (Z_nat k) = 0)
    {σ_r : Fin K → ℝ} (hσ_pos : ∀ k : Fin K, 0 < σ_r k)
    (hσ_le : ∀ (k : Fin K) (i : Fin r), σ_r k ≤ σ k i)
    {Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} (hrank : ∀ k : Fin K, (Z_t k).rank ≤ r)
    (α : ℝ) (hα_low : 7 / 8 ≤ α) (hα_high : α ≤ 1) {ε : ℝ} (hRIP : HasTangentRIP hn B Z_nat ε)
    (hrel : ∀ k : Fin K, ‖Z_t k - Z_nat k‖ / σ_r k ≤ ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) :
    prodFrobNorm (fun k ↦ rgdStep hn B Z_nat r α Z_t k - Z_nat k) ≤
      (2 * (1 - α) + 50 * α * ε) * prodFrobNorm (fun k ↦ Z_t k - Z_nat k) := by
  have hε : 0 ≤ ε := hRIP.1
  have hα_nn : 0 ≤ α := by linarith
  have hretract := prodFrobNorm_rgdStep_sub_le hn B Z_nat r α Z_t
    (fun k ↦ le_of_eq (IsPosCompactSVD.rank_eq (hSVD k)))
  have hfive := prodFrobNorm_rgdTangentStep_sub_le_terms hn B Z_nat Z_t α hα_nn hα_high hZnat
  have hδ_le : ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε))) ≤ ε / 2 := by
    have hden : 1 ≤ Real.sqrt (K * μ₀ * s * (1 + ε)) := by
      simpa [Real.sqrt_one] using Real.sqrt_le_sqrt
        (one_le_mul_of_one_le_of_one_le hKμs_ge_one (by linarith))
    exact div_le_div_of_nonneg_left hε zero_lt_two (by linarith)
  have hE_nn : 0 ≤ prodFrobNorm (fun k ↦ Z_t k - Z_nat k) := prodFrobNorm_nonneg _
  have hI1 := (termI1_le hSVD hσ_pos hσ_le hε hrel).trans
    (mul_le_mul_of_nonneg_right (hδ_le.trans (by nlinarith : ε / 2 ≤ 2 * α * ε)) hE_nn)
  have hαI2 := (mul_le_mul_of_nonneg_left
    (termI2_le hn₁ hn₂ hn hB hSVD hσ_pos hσ_le hrank hRIP hrel) hα_nn).trans
    (by nlinarith : α * ((3 * ε / 2) * prodFrobNorm (fun k ↦ Z_t k - Z_nat k)) ≤
      (3 * α * ε / 2) * prodFrobNorm (fun k ↦ Z_t k - Z_nat k))
  have hαI3 := (mul_le_mul_of_nonneg_left
    ((termI3_le hn₁ hn₂ hn hSVD hσ_pos hσ_le hε hrel).trans
      (mul_le_mul_of_nonneg_right hδ_le hE_nn)) hα_nn).trans
    (by nlinarith : α * ((ε / 2) * prodFrobNorm (fun k ↦ Z_t k - Z_nat k)) ≤
      (α * ε / 2) * prodFrobNorm (fun k ↦ Z_t k - Z_nat k))
  have hαI4 := (mul_le_mul_of_nonneg_left
    (termI4_le hn₁ hn₂ hn hB hKμs_ge_one hSVD hσ_pos hσ_le hrank hRIP hrel) hα_nn).trans
    (by nlinarith : α * (21 * ε * prodFrobNorm (fun k ↦ Z_t k - Z_nat k)) ≤
      (21 * α * ε) * prodFrobNorm (fun k ↦ Z_t k - Z_nat k))
  linarith

/-- **Factor-$1/2$ one-step RGD linear contraction (`iccFIHT.tex`, line 681).** -/
theorem prodFrobNorm_rgdStep_sub_le_half {K n s n₁ n₂ r : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ} (hB : HasMu0IncoherentColumns B μ₀)
    (hKμs_ge_one : 1 ≤ (K : ℝ) * μ₀ * s) {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ}
    {σ : Fin K → Fin r → ℝ} {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k))
    (hZnat : ∀ k : Fin K, normHankelComplProj hn (Z_nat k) = 0)
    {σ_r : Fin K → ℝ} (hσ_pos : ∀ k : Fin K, 0 < σ_r k)
    (hσ_le : ∀ (k : Fin K) (i : Fin r), σ_r k ≤ σ k i)
    {Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} (hrank : ∀ k : Fin K, (Z_t k).rank ≤ r)
    (α : ℝ) (hα_low : 7 / 8 ≤ α) (hα_high : α ≤ 1)
    {ε : ℝ} (hRIP : HasTangentRIP hn B Z_nat ε) (hε_le : ε ≤ 1 / 200)
    (hrel : ∀ k : Fin K, ‖Z_t k - Z_nat k‖ / σ_r k ≤ ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) :
    prodFrobNorm (fun k ↦ rgdStep hn B Z_nat r α Z_t k - Z_nat k) ≤
      (1 / 2 : ℝ) * prodFrobNorm (fun k ↦ Z_t k - Z_nat k) :=
  (prodFrobNorm_rgdStep_sub_le_rate hn₁ hn₂ hn hB hKμs_ge_one hSVD hZnat
    hσ_pos hσ_le hrank α hα_low hα_high hRIP hrel).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [hRIP.1]) (prodFrobNorm_nonneg _))

end OneStepContraction

/-! ### 3. Theorem IV.3 and Remark IV.4 (`iccFIHT.tex`, lines 504–516) -/

section MainTheorem

open scoped Matrix.Norms.Frobenius

/-- Target energy parameter $\sigma_0^2 = \sum_{k=1}^K \sigma_r^2(\bm{Z}_{k,\natural})$
(`iccFIHT.tex`, line 511). -/
def targetSigma0Sq {K : ℕ} (σ_r : Fin K → ℝ) : ℝ := ∑ k : Fin K, (σ_r k) ^ 2

theorem targetSigma0Sq_def {K : ℕ} (σ_r : Fin K → ℝ) :
    targetSigma0Sq σ_r = ∑ k : Fin K, (σ_r k) ^ 2 := by rfl

theorem targetSigma0Sq_nonneg {K : ℕ} (σ_r : Fin K → ℝ) : 0 ≤ targetSigma0Sq σ_r :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Target condition number $\kappa = \frac{\max_k \sigma_1(\bm{Z}_{k,\natural})}
{\min_k \sigma_r(\bm{Z}_{k,\natural})}$ (`iccFIHT.tex`, line 511). -/
noncomputable def targetConditionNumber {K : ℕ} [Nonempty (Fin K)] (σ₁ σ_r : Fin K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty σ₁ / Finset.univ.inf' Finset.univ_nonempty σ_r

theorem targetConditionNumber_def {K : ℕ} [Nonempty (Fin K)] (σ₁ σ_r : Fin K → ℝ) :
    targetConditionNumber σ₁ σ_r =
      Finset.univ.sup' Finset.univ_nonempty σ₁ /
        Finset.univ.inf' Finset.univ_nonempty σ_r := by rfl

/-- **Multi-step inductive RGD contraction and basin invariance (`iccFIHT.tex`, lines 603–683).** -/
theorem rgdIter_prodFrobNorm_le {K n s n₁ n₂ r : ℕ} [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀) (hKμs_ge_one : 1 ≤ (K : ℝ) * μ₀ * s)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ} {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k))
    (hZnat : ∀ k : Fin K, normHankelComplProj hn (Z_nat k) = 0)
    (α : ℕ → ℝ) (hα_low : ∀ t : ℕ, 7 / 8 ≤ α t) (hα_high : ∀ t : ℕ, α t ≤ 1)
    {ε : ℝ} (hRIP : HasTangentRIP hn B Z_nat ε) (hε_le : ε ≤ 1 / 200)
    {Z₀ : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} (hrank₀ : ∀ k : Fin K, (Z₀ k).rank ≤ r)
    (hinit : ∀ k : Fin K, prodFrobNorm (fun l ↦ Z₀ l - Z_nat l) / minSV (σ k) ≤
      ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) (t : ℕ) :
    (∀ k : Fin K, (rgdIter hn B Z_nat r α Z₀ t k).rank ≤ r) ∧
      prodFrobNorm (fun k ↦ rgdIter hn B Z_nat r α Z₀ t k - Z_nat k) ≤
        (1 / 2 : ℝ) ^ t * prodFrobNorm (fun k ↦ Z₀ k - Z_nat k) := by
  have hσ_pos : ∀ k : Fin K, 0 < minSV (σ k) := fun k ↦
    minSV_pos (((isPosCompactSVD_iff _ _ _ _).mp (hSVD k)).2.2.1)
  induction t with
  | zero => exact ⟨hrank₀, by simp⟩
  | succ t ih =>
    rcases ih with ⟨hrank_t, herr_t⟩
    refine ⟨fun k ↦ rank_rgdStep_le hn B Z_nat r (α t) _ k, ?_⟩
    have hpow : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have herr_le : prodFrobNorm (fun k ↦ rgdIter hn B Z_nat r α Z₀ t k - Z_nat k) ≤
        prodFrobNorm (fun k ↦ Z₀ k - Z_nat k) :=
      herr_t.trans (by simpa using mul_le_mul_of_nonneg_right hpow (prodFrobNorm_nonneg _))
    have hrel_t : ∀ k : Fin K, ‖rgdIter hn B Z_nat r α Z₀ t k - Z_nat k‖ / minSV (σ k) ≤
        ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε))) := fun k ↦
      (div_le_div_of_nonneg_right ((frobenius_norm_component_le_prodFrobNorm _ k).trans herr_le)
        (hσ_pos k).le).trans (hinit k)
    have hstep := prodFrobNorm_rgdStep_sub_le_half hn₁ hn₂ hn hB hKμs_ge_one hSVD hZnat hσ_pos
      (fun k i ↦ minSV_le (σ k) i) hrank_t (α t) (hα_low t) (hα_high t) hRIP hε_le hrel_t
    rw [rgdIter_succ]
    exact hstep.trans ((mul_le_mul_of_nonneg_left herr_t (by norm_num)).trans
      (le_of_eq (by rw [pow_succ']; ring)))

/-- **Exact rank-$r$ manifold preservation along the RGD trajectory.** -/
theorem rgdIter_rank_eq {K n s n₁ n₂ r : ℕ} [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀) (hKμs_ge_one : 1 ≤ (K : ℝ) * μ₀ * s)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ} {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k))
    (hZnat : ∀ k : Fin K, normHankelComplProj hn (Z_nat k) = 0)
    (α : ℕ → ℝ) (hα_low : ∀ t : ℕ, 7 / 8 ≤ α t) (hα_high : ∀ t : ℕ, α t ≤ 1)
    {ε : ℝ} (hRIP : HasTangentRIP hn B Z_nat ε) (hε_le : ε ≤ 1 / 200)
    {Z₀ : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} (hrank₀ : ∀ k : Fin K, (Z₀ k).rank ≤ r)
    (hinit : ∀ k : Fin K, prodFrobNorm (fun l ↦ Z₀ l - Z_nat l) / minSV (σ k) ≤
      ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) (t : ℕ) (k : Fin K) :
    (rgdIter hn B Z_nat r α Z₀ t k).rank = r := by
  have hiter := rgdIter_prodFrobNorm_le hn₁ hn₂ hn hB hKμs_ge_one hSVD hZnat
    α hα_low hα_high hRIP hε_le hrank₀ hinit t
  have hσ_pos : 0 < minSV (σ k) := minSV_pos (((isPosCompactSVD_iff _ _ _ _).mp (hSVD k)).2.2.1)
  have hpow : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcomp : ‖rgdIter hn B Z_nat r α Z₀ t k - Z_nat k‖ ≤ prodFrobNorm (fun l ↦ Z₀ l - Z_nat l) :=
    ((frobenius_norm_component_le_prodFrobNorm _ k).trans hiter.2).trans
      (by simpa using mul_le_mul_of_nonneg_right hpow (prodFrobNorm_nonneg _))
  have hsqrt : 1 ≤ Real.sqrt ((K : ℝ) * μ₀ * s * (1 + ε)) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt
      (one_le_mul_of_one_le_of_one_le hKμs_ge_one (by linarith [hRIP.1]))
  have hdist : ‖rgdIter hn B Z_nat r α Z₀ t k - Z_nat k‖ < minSV (σ k) :=
    (div_lt_one hσ_pos).mp (lt_of_le_of_lt
      ((div_le_div_of_nonneg_right hcomp hσ_pos.le).trans (hinit k))
      (lt_of_le_of_lt (div_le_div_of_nonneg_left hRIP.1 zero_lt_two (by linarith)) (by linarith)))
  exact (hSVD k).rank_eq_of_frobenius_norm_sub_lt (hiter.1 k) hdist

/-- **Deterministic Theorem IV.3 (`\label{them}`, `\eqref{main result}`, `iccFIHT.tex`,
lines 504–513) and Remark IV.4 (lines 514–516).** -/
theorem theorem_4_3_deterministic_linear_convergence {K n s n₁ n₂ r : ℕ} [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀) (hKμs_ge_one : 1 ≤ (K : ℝ) * μ₀ * s)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ} {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k))
    (hZnat : ∀ k : Fin K, normHankelComplProj hn (Z_nat k) = 0)
    (α : ℕ → ℝ) (hα_low : ∀ t : ℕ, 7 / 8 ≤ α t) (hα_high : ∀ t : ℕ, α t ≤ 1)
    {ε : ℝ} (hRIP : HasTangentRIP hn B Z_nat ε) (hε_le : ε ≤ 1 / 200)
    {Z₀ : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} (hrank₀ : ∀ k : Fin K, (Z₀ k).rank ≤ r)
    (hinit_basin : ∀ k : Fin K, prodFrobNorm (fun l ↦ Z₀ l - Z_nat l) / minSV (σ k) ≤
      ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε))))
    (hinit_main : prodFrobNormSq (fun k ↦ Z₀ k - Z_nat k) ≤
      targetSigma0Sq (fun k ↦ minSV (σ k)) / (K * μ₀ * s * (1 + ε))) (t : ℕ) :
    (∑ k : Fin K, ‖rgdIter hn B Z_nat r α Z₀ t k - Z_nat k‖ ^ 2) ≤
      (1 / (2 : ℝ) ^ t) * (targetSigma0Sq (fun k ↦ minSV (σ k)) / (K * μ₀ * s * (1 + ε))) := by
  have hsq := pow_le_pow_left₀ (prodFrobNorm_nonneg _)
    (rgdIter_prodFrobNorm_le hn₁ hn₂ hn hB hKμs_ge_one hSVD hZnat
      α hα_low hα_high hRIP hε_le hrank₀ hinit_basin t).2 2
  rw [prodFrobNorm_sq, mul_pow, prodFrobNorm_sq] at hsq
  have hpow4 : ((1 / 2 : ℝ) ^ t) ^ 2 ≤ 1 / (2 : ℝ) ^ t := by
    rw [sq, ← one_div_pow]
    simpa using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := t))
      (by positivity : 0 ≤ (1 / 2 : ℝ) ^ t)
  exact hsq.trans (mul_le_mul hpow4 hinit_main (prodFrobNormSq_nonneg _) (by positivity))

private lemma continuous_sum_finset {X α M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset α) {f : α → X → M}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_tangentProj_entry {X m n : Type*} [TopologicalSpace X]
    [Fintype m] [Fintype n] (Z : Matrix m n ℂ) {f : X → Matrix m n ℂ}
    (hf : ∀ i j, Continuous (fun x ↦ f x i j)) (i : m) (j : n) :
    Continuous (fun x ↦ tangentProj Z (f x) i j) := by
  simp_rw [tangentProj_def, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
  exact ((continuous_sum_finset _ fun a _ ↦ continuous_const.mul (hf a j)).add
    (continuous_sum_finset _ fun b _ ↦ (hf i b).mul continuous_const)).sub
    (continuous_sum_finset _ fun b _ ↦
      (continuous_sum_finset _ fun a _ ↦ continuous_const.mul (hf a b)).mul continuous_const)

private lemma continuous_prodFrobNorm_entries {X : Type*} [TopologicalSpace X] {K : ℕ}
    {m n : Type*} [Fintype m] [Fintype n] {f : X → Fin K → Matrix m n ℂ}
    (hf : ∀ k i j, Continuous (fun x ↦ f x k i j)) :
    Continuous (fun x ↦ prodFrobNorm (f x)) := by
  simp_rw [prodFrobNorm_def, prodFrobNormSq_def, frobenius_norm_sq_eq_sum]
  exact Real.continuous_sqrt.comp (continuous_sum_finset _ fun k _ ↦
    continuous_sum_finset _ fun i _ ↦
      continuous_sum_finset _ fun j _ ↦ ((hf k i j).norm).pow 2)

private lemma continuous_prodFrobNorm_riemannianMeasOp_joint {K n s n₁ n₂ : ℕ}
    (hn : n₁ + n₂ = n + 1) (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    Continuous (fun p : (Fin K → Fin n → Fin s → ℂ) ×
        (Fin K → (Fin n₁ × Fin s) → Fin n₂ → ℂ) ↦
      prodFrobNorm (riemannianMeasOp hn (fun k ↦ Matrix.of (p.1 k)) Z_nat
        (fun k ↦ Matrix.of (p.2 k)))) := by
  let P := (Fin K → Fin n → Fin s → ℂ) × (Fin K → (Fin n₁ × Fin s) → Fin n₂ → ℂ)
  have hB : ∀ k j q, Continuous (fun p : P ↦ p.1 k j q) := fun k j q ↦
    (continuous_apply q).comp ((continuous_apply j).comp ((continuous_apply k).comp continuous_fst))
  have hY : ∀ k a b, Continuous (fun p : P ↦ Matrix.of (p.2 k) a b) := fun k a b ↦ by
    simp only [Matrix.of_apply]
    exact (continuous_apply b).comp
      ((continuous_apply a).comp ((continuous_apply k).comp continuous_snd))
  have hX : ∀ l q i, Continuous (fun p : P ↦
      normHankelAdjoint n (tangentProj (Z_nat l) (Matrix.of (p.2 l))) q i) := fun l q i ↦ by
    simp_rw [normHankelAdjoint_apply]
    exact continuous_const.mul (continuous_sum_finset _ fun jk _ ↦
      continuous_tangentProj_entry (Z_nat l) (hY l) (jk.1, q) jk.2)
  have hA : ∀ j, Continuous (fun p : P ↦ jointMeasOp (fun k ↦ Matrix.of (p.1 k))
      (fun l ↦ normHankelAdjoint n (tangentProj (Z_nat l) (Matrix.of (p.2 l)))) j) := fun j ↦ by
    simp_rw [jointMeasOp_apply, measOp_apply, Matrix.of_apply]
    exact continuous_sum_finset _ fun l _ ↦
      continuous_sum_finset _ fun q _ ↦ (hB l j q).mul (hX l q j)
  refine continuous_prodFrobNorm_entries fun k jp j₂ ↦ ?_
  simp_rw [riemannianMeasOp_def]
  refine continuous_tangentProj_entry (Z_nat k) (fun a b ↦ ?_) jp j₂
  simp_rw [normHankelLift_apply, Matrix.sub_apply, jointMeasAdjoint_apply, measAdjoint_apply,
    Matrix.of_apply]
  exact continuous_const.mul ((hX k a.2 _).sub ((hA _).mul (continuous_star.comp (hB k _ a.2))))

private lemma measurableSet_goodRIP {Ω : Type*} [MeasurableSpace Ω] {K n s n₁ n₂ : ℕ}
    (hn : n₁ + n₂ = n + 1) {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    (hmeas : ∀ (k : Fin K) (j : Fin n), Measurable (fun ω ↦ codebookVec (B ω k) j))
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (μ₀ ε : ℝ) :
    MeasurableSet {ω : Ω | HasMu0IncoherentColumns (B ω) μ₀ ∧ HasTangentRIP hn (B ω) Z_nat ε} := by
  have h1 : MeasurableSet {ω : Ω | HasMu0IncoherentColumns (B ω) μ₀} := by
    have heq : {ω : Ω | HasMu0IncoherentColumns (B ω) μ₀} = {ω : Ω | 0 ≤ μ₀} ∩
        ⋂ k, ⋂ j, ⋂ p, {ω : Ω | ‖codebookVec (B ω k) j p‖ ≤ Real.sqrt μ₀} := by
      ext ω; simp only [Set.mem_ofPred_eq, hasMu0IncoherentColumns_iff, Set.mem_inter_iff,
        Set.mem_iInter]
    rw [heq]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun p ↦
        measurableSet_le ((measurable_pi_apply p).comp (hmeas k j)).norm measurable_const)
  let F := Fin K → (Fin n₁ × Fin s) → Fin n₂ → ℂ
  let Φ : (Fin K → Fin n → Fin s → ℂ) × F → ℝ := fun p ↦
    prodFrobNorm (riemannianMeasOp hn (fun k ↦ Matrix.of (p.1 k)) Z_nat (fun k ↦ Matrix.of (p.2 k)))
  have hΦ : Continuous Φ := continuous_prodFrobNorm_riemannianMeasOp_joint hn Z_nat
  have hBmeas : Measurable (fun ω (k : Fin K) (j : Fin n) (p : Fin s) ↦ B ω k j p) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun p ↦ by
      have heq : (fun ω ↦ B ω k j p) = fun ω ↦ star (codebookVec (B ω k) j p) := by
        ext ω; simp [codebookVec_apply]
      rw [heq]; exact continuous_star.measurable.comp ((measurable_pi_apply p).comp (hmeas k j))
  have hdense := TopologicalSpace.denseRange_denseSeq F
  let Yseq : ℕ → F := TopologicalSpace.denseSeq F
  have hB_of : ∀ ω, (fun k ↦ Matrix.of (fun j p ↦ B ω k j p)) = B ω := fun _ ↦ by ext k j p; rfl
  have h2 : MeasurableSet {ω : Ω | HasTangentRIP hn (B ω) Z_nat ε} := by
    have heq : {ω : Ω | HasTangentRIP hn (B ω) Z_nat ε} = {ω : Ω | 0 ≤ ε} ∩
        ⋂ m : ℕ, {ω : Ω | Φ (fun k j p ↦ B ω k j p, Yseq m) ≤
          ε * prodFrobNorm (fun k ↦ Matrix.of (Yseq m k))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hasTangentRIP_iff, Set.mem_inter_iff, Set.mem_iInter, Φ, hB_of]
      refine and_congr_right fun _ ↦ ⟨fun h m ↦ h _, fun h Y ↦ ?_⟩
      let S : Set F := {y : F |
        Φ (fun k j p ↦ B ω k j p, y) ≤ ε * prodFrobNorm (fun k ↦ Matrix.of (y k))}
      have hS_closed : IsClosed S := isClosed_le (hΦ.comp (continuous_const.prodMk continuous_id))
        (continuous_const.mul (continuous_prodFrobNorm_entries fun k i j ↦ by
          simp only [Matrix.of_apply]
          exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply k))))
      have hcl : Set.univ ⊆ S := by
        rw [← hdense.closure_eq]; exact closure_minimal (by rintro _ ⟨m, rfl⟩; exact h m) hS_closed
      have hY_of : (fun k ↦ Matrix.of (fun i j ↦ Y k i j)) = Y := by ext k i j; rfl
      simpa [S, Φ, hB_of, hY_of] using hcl (Set.mem_univ (fun k i j ↦ Y k i j))
    rw [heq]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun m ↦
      measurableSet_le (hΦ.measurable.comp (hBmeas.prodMk measurable_const)) measurable_const)
  exact h1.inter h2

private lemma one_le_natCast_of_ne {m : ℕ} [Nonempty (Fin m)] : (1 : ℝ) ≤ m := by
  obtain ⟨i⟩ := ‹Nonempty (Fin m)›; exact_mod_cast Nat.succ_le_of_lt i.pos

private lemma log_le_two_sq_log {s n : ℕ} (hsn : 2 ≤ s * n) :
    Real.log ((s : ℝ) * n) ≤ 2 * (Real.log ((s : ℝ) * n)) ^ 2 := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((s : ℝ) * n) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hsn))
  nlinarith

private lemma one_le_targetConditionNumber {K r : ℕ} [Nonempty (Fin K)] [Nonempty (Fin r)]
    {σ : Fin K → Fin r → ℝ} (hσ_pos : ∀ (k : Fin K) (i : Fin r), 0 < σ k i) :
    1 ≤ targetConditionNumber (fun k ↦ maxSV (σ k)) (fun k ↦ minSV (σ k)) := by
  rw [targetConditionNumber_def]
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun k ↦ minSV (σ k)) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ minSV_pos (hσ_pos k)
  obtain ⟨k₀⟩ := ‹Nonempty (Fin K)›; obtain ⟨i₀⟩ := ‹Nonempty (Fin r)›
  exact (one_le_div hmin_pos).mpr <|
    ((Finset.inf'_le _ (Finset.mem_univ k₀)).trans (minSV_le (σ k₀) i₀)).trans
      ((le_maxSV (σ k₀) i₀).trans (Finset.le_sup' (f := fun k ↦ maxSV (σ k)) (Finset.mem_univ k₀)))

private lemma prob_rgdIter_of_init_and_samples {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω)
    {K n s n₁ n₂ r : ℕ} [Nonempty (Fin K)] [Nonempty (Fin s)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) (hsn : 2 ≤ s * n)
    {F : MeasureTheory.Measure (Fin s → ℂ)} {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    {μ₀ : ℝ} (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    {μ₁ : ℝ} (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ k : Fin K, normHankelComplProj hn (Z_nat k) = 0)
    (α : ℕ → ℝ) (hα_low : ∀ t : ℕ, 7 / 8 ≤ α t) (hα_high : ∀ t : ℕ, α t ≤ 1)
    {ε γ C K_pow : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 200)
    (hC : 2 * tangentRIPHalfConst γ ≤ C) (hK_pow : (K : ℝ) ^ 2 ≤ K_pow)
    (hSamples : (n : ℝ) ≥ C * ε ^ (-2 : ℝ) * K_pow * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
      (targetConditionNumber (fun k ↦ maxSV (σ k)) (fun k ↦ minSV (σ k))) ^ 2 *
      μ₀ ^ 2 * μ₁ * (Real.log (s * n)) ^ 2)
    (hInit_prob : ℙ.real {ω : Ω |
      (∀ k : Fin K, prodFrobNorm (fun l ↦ spectralInit hn (B ω) Z_nat r l - Z_nat l) /
        minSV (σ k) ≤ ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) ∧
      prodFrobNormSq (fun k ↦ spectralInit hn (B ω) Z_nat r k - Z_nat k) ≤
        targetSigma0Sq (fun k ↦ minSV (σ k)) / (K * μ₀ * s * (1 + ε))} ≥
      1 - (1 / 2 : ℝ) * ((s * n : ℝ)) ^ (-γ)) :
    ℙ.real {ω : Ω | ∀ t : ℕ, (∑ k : Fin K,
        ‖rgdIter hn (B ω) Z_nat r α (fun k ↦ spectralInit hn (B ω) Z_nat r k) t k -
          Z_nat k‖ ^ 2) ≤
        (1 / (2 : ℝ) ^ t) * (targetSigma0Sq (fun k ↦ minSV (σ k)) / (K * μ₀ * s * (1 + ε)))} ≥
      1 - ((s * n : ℝ)) ^ (-γ) := by
  have : MeasureTheory.IsProbabilityMeasure ℙ := hCode.isProb
  have hK_ge : (1 : ℝ) ≤ K := one_le_natCast_of_ne
  have hs_ge : (1 : ℝ) ≤ s := one_le_natCast_of_ne
  have hr_ge : (1 : ℝ) ≤ r := one_le_natCast_of_ne
  have hμ₀_ge : 1 ≤ μ₀ := hCode.dist.one_le_mu0
  let κ := targetConditionNumber (fun k ↦ maxSV (σ k)) (fun k ↦ minSV (σ k))
  have hκ_ge : 1 ≤ κ := one_le_targetConditionNumber fun k ↦
    ((isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD k)).2.2.1
  have hKμs : 1 ≤ (K : ℝ) * μ₀ * s :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK_ge hμ₀_ge) hs_ge
  have hSamples_RIP : (n : ℝ) ≥ tangentRIPHalfConst γ * ε ^ (-2 : ℝ) * (K : ℝ) ^ 2 *
      μ₀ * s * μ₁ * r * Real.log (s * n) := by
    have hC_pos : 0 < C := lt_of_lt_of_le (by linarith [tangentRIPHalfConst_pos γ]) hC
    have hKp : 0 ≤ K_pow := le_trans (sq_nonneg _) hK_pow
    have h1 : tangentRIPHalfConst γ * Real.log ((s : ℝ) * n) ≤ C * (Real.log ((s : ℝ) * n)) ^ 2 :=
      (mul_le_mul_of_nonneg_left (log_le_two_sq_log hsn) (tangentRIPHalfConst_pos γ).le).trans
        (by linarith [mul_le_mul_of_nonneg_right hC (sq_nonneg (Real.log ((s : ℝ) * n)))])
    have hbase : (K : ℝ) ^ 2 * μ₀ * s * μ₁ * r ≤
        K_pow * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 * κ ^ 2 * μ₀ ^ 2 * μ₁ := by
      have ha := mul_le_mul hK_pow (by nlinarith : μ₀ ≤ μ₀ ^ 2) (by linarith) hKp
      have hb := mul_le_mul ha (by nlinarith : (s : ℝ) ≤ (s : ℝ) ^ 2) (by linarith) (by positivity)
      have hc := mul_le_mul hb (by nlinarith : (r : ℝ) ≤ (r : ℝ) ^ 2) (by linarith) (by positivity)
      have hd := mul_le_mul hc (by nlinarith : (1 : ℝ) ≤ κ ^ 2) zero_le_one (by positivity)
      linarith [mul_le_mul_of_nonneg_right hd hAssump1.mu1_pos.le]
    have hμ₁_pos : 0 < μ₁ := hAssump1.mu1_pos
    linarith [mul_le_mul_of_nonneg_left
      (mul_le_mul h1 hbase (by positivity) (by positivity)) (Real.rpow_nonneg hε_pos.le (-2 : ℝ))]
  have hRIP_prob := lemma_6_1_tangent_RIP_half_tail ℙ hn₁ hn₂ hn hsn hCode hAssump1 hε_pos
    (by linarith) γ hSamples_RIP
  let Sinit : Set Ω := {ω : Ω |
    (∀ k : Fin K, prodFrobNorm (fun l ↦ spectralInit hn (B ω) Z_nat r l - Z_nat l) /
      minSV (σ k) ≤ ε / (2 * Real.sqrt (K * μ₀ * s * (1 + ε)))) ∧
    prodFrobNormSq (fun k ↦ spectralInit hn (B ω) Z_nat r k - Z_nat k) ≤
      targetSigma0Sq (fun k ↦ minSV (σ k)) / (K * μ₀ * s * (1 + ε))}
  let Srip : Set Ω := {ω : Ω | HasMu0IncoherentColumns (B ω) μ₀ ∧ HasTangentRIP hn (B ω) Z_nat ε}
  have hunion := MeasureTheory.measureReal_union_add_inter (μ := ℙ) (s := Sinit)
    (measurableSet_goodRIP hn hCode.measurable Z_nat μ₀ ε)
  have hle1 : ℙ.real (Sinit ∪ Srip) ≤ 1 :=
    (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans MeasureTheory.probReal_univ.le
  refine (by linarith : 1 - ((s * n : ℝ)) ^ (-γ) ≤ ℙ.real (Sinit ∩ Srip)).trans
    (MeasureTheory.measureReal_mono ?_)
  rintro ω ⟨⟨hbasin_ω, hmain_ω⟩, ⟨hB_ω, hRIP_ω⟩⟩ t
  exact theorem_4_3_deterministic_linear_convergence hn₁ hn₂ hn hB_ω hKμs hAssump1.isSVD
    hZnat α hα_low hα_high hRIP_ω hε_le
    (fun k ↦ rank_spectralInit_le hn (B ω) Z_nat r k) hbasin_ω hmain_ω t

/-- Explicit universal sample-complexity constant for `theorem_4_3_high_prob_spectralInit`. -/
def theorem43UncondConst (γ : ℝ) : ℝ := 2 * max (tangentRIPHalfConst γ) (spectralInitJointConst γ)

theorem theorem43UncondConst_def (γ : ℝ) :
    theorem43UncondConst γ = 2 * max (tangentRIPHalfConst γ) (spectralInitJointConst γ) := by rfl

theorem theorem43UncondConst_pos (γ : ℝ) : 0 < theorem43UncondConst γ := by
  rw [theorem43UncondConst_def]
  linarith [lt_of_lt_of_le (tangentRIPHalfConst_pos γ) (le_max_left _ (spectralInitJointConst γ))]

/-- **Unconditional High-Probability Linear Convergence of Algorithm 1 (`RGD--JBSD`) with Explicit
Spectral Initialization (`theorem_4_3_high_prob_spectralInit`).** -/
theorem theorem_4_3_high_prob_spectralInit {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω)
    {K n s n₁ n₂ r : ℕ} [Nonempty (Fin K)] [Nonempty (Fin s)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) (hsn : 2 ≤ s * n)
    {F : MeasureTheory.Measure (Fin s → ℂ)} {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    {μ₀ : ℝ} (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ} {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    {μ₁ : ℝ} (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ k : Fin K, normHankelComplProj hn (Z_nat k) = 0)
    (α : ℕ → ℝ) (hα_low : ∀ t : ℕ, 7 / 8 ≤ α t) (hα_high : ∀ t : ℕ, α t ≤ 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 200) (γ : ℝ)
    (hSamples : (n : ℝ) ≥ theorem43UncondConst γ * ε ^ (-2 : ℝ) * (K : ℝ) ^ 3 * (s : ℝ) ^ 2 *
      (r : ℝ) ^ 2 * (targetConditionNumber (fun k ↦ maxSV (σ k)) (fun k ↦ minSV (σ k))) ^ 2 *
      μ₀ ^ 2 * μ₁ * (Real.log (s * n)) ^ 2) :
    ℙ.real {ω : Ω | ∀ t : ℕ, (∑ k : Fin K,
        ‖rgdIter hn (B ω) Z_nat r α (fun k ↦ spectralInit hn (B ω) Z_nat r k) t k -
          Z_nat k‖ ^ 2) ≤
        (1 / (2 : ℝ) ^ t) * (targetSigma0Sq (fun k ↦ minSV (σ k)) / (K * μ₀ * s * (1 + ε)))} ≥
      1 - ((s * n : ℝ)) ^ (-γ) := by
  have : MeasureTheory.IsProbabilityMeasure ℙ := hCode.isProb
  have hK_ge : (1 : ℝ) ≤ K := one_le_natCast_of_ne
  have hSamples_init : (n : ℝ) ≥ spectralInitJointConst γ * ε ^ (-2 : ℝ) * (K : ℝ) ^ 3 *
      (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
      (Finset.univ.sup' Finset.univ_nonempty (fun k ↦ maxSV (σ k)) /
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ minSV (σ k))) ^ 2 *
      μ₀ ^ 2 * μ₁ * Real.log (s * n) := by
    have h1 : spectralInitJointConst γ * Real.log ((s : ℝ) * n) ≤
        theorem43UncondConst γ * (Real.log ((s : ℝ) * n)) ^ 2 := by
      rw [theorem43UncondConst_def]
      have h2 : 2 * spectralInitJointConst γ ≤
          2 * max (tangentRIPHalfConst γ) (spectralInitJointConst γ) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two
      exact (mul_le_mul_of_nonneg_left (log_le_two_sq_log hsn)
        (spectralInitJointConst_pos γ).le).trans
        (by linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.log ((s : ℝ) * n)))])
    have hμ₁_pos : 0 < μ₁ := hAssump1.mu1_pos
    have hstep := mul_le_mul_of_nonneg_right h1 (by positivity :
      0 ≤ ε ^ (-2 : ℝ) * (K : ℝ) ^ 3 * (s : ℝ) ^ 2 * (r : ℝ) ^ 2 *
        (targetConditionNumber (fun k ↦ maxSV (σ k)) (fun k ↦ minSV (σ k))) ^ 2 * μ₀ ^ 2 * μ₁)
    rw [targetConditionNumber_def] at hSamples hstep; linarith
  have hInit := spectralInit_joint_basin_high_prob_half_tail ℙ hn₁ hn₂ hn hsn hCode hAssump1
    hZnat hε_pos (by linarith) γ hSamples_init
  have hC : 2 * tangentRIPHalfConst γ ≤ theorem43UncondConst γ := by
    rw [theorem43UncondConst_def]
    linarith [le_max_left (tangentRIPHalfConst γ) (spectralInitJointConst γ)]
  refine prob_rgdIter_of_init_and_samples ℙ hn₁ hn₂ hn hsn hCode hAssump1 hZnat α hα_low hα_high
    hε_pos hε_le hC (by nlinarith : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3) hSamples
    (hInit.trans (MeasureTheory.measureReal_mono ?_))
  rintro ω ⟨_, hbasin, hmain⟩; exact ⟨hbasin, by rwa [targetSigma0Sq_def]⟩

/-- **Unconditional High-Probability Linear Convergence directly from Observations
`spectralInitFromObs` (`theorem_4_3_high_prob_from_obs`).** -/
theorem theorem_4_3_high_prob_from_obs {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω)
    {K n s n₁ n₂ r : ℕ} [Nonempty (Fin K)] [Nonempty (Fin s)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) (hsn : 2 ≤ s * n)
    {F : MeasureTheory.Measure (Fin s → ℂ)} {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    {μ₀ : ℝ} (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ} {X_nat : Fin K → Matrix (Fin s) (Fin n) ℂ}
    {μ₁ : ℝ} (hAssump1 : HasMu1Incoherence n U σ V (fun k ↦ vecHankelLift hn (X_nat k)) μ₁)
    (α : ℕ → ℝ) (hα_low : ∀ t : ℕ, 7 / 8 ≤ α t) (hα_high : ∀ t : ℕ, α t ≤ 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 200) (γ : ℝ)
    (hSamples : (n : ℝ) ≥ theorem43UncondConst γ * ε ^ (-2 : ℝ) * (K : ℝ) ^ 3 * (s : ℝ) ^ 2 *
      (r : ℝ) ^ 2 * (targetConditionNumber (fun k ↦ maxSV (σ k)) (fun k ↦ minSV (σ k))) ^ 2 *
      μ₀ ^ 2 * μ₁ * (Real.log (s * n)) ^ 2) :
    ℙ.real {ω : Ω | ∀ t : ℕ, (∑ k : Fin K,
        ‖rgdIter hn (B ω) (fun k ↦ vecHankelLift hn (X_nat k)) r α
          (spectralInitFromObs hn (B ω) r (jointMeasOp (B ω) X_nat)) t k -
          vecHankelLift hn (X_nat k)‖ ^ 2) ≤
        (1 / (2 : ℝ) ^ t) * (targetSigma0Sq (fun k ↦ minSV (σ k)) / (K * μ₀ * s * (1 + ε)))} ≥
      1 - ((s * n : ℝ)) ^ (-γ) := by
  have h := theorem_4_3_high_prob_spectralInit ℙ hn₁ hn₂ hn hsn hCode hAssump1
    (fun k ↦ normHankelComplProj_vecHankelLift hn₁ hn₂ hn (X_nat k))
    α hα_low hα_high hε_pos hε_le γ hSamples
  convert h using 3; ext ω; simp only [spectralInitFromObs_jointMeasOp hn₁ hn₂ hn (B ω) r X_nat]

/-- **Fixed-$\varepsilon = \frac{1}{200}$ Unconditional Corollary of Theorem IV.3
(`theorem_4_3_high_prob_spectralInit_fixed_eps`, `iccFIHT.tex`, line 506).** -/
theorem theorem_4_3_high_prob_spectralInit_fixed_eps {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω)
    {K n s n₁ n₂ r : ℕ} [Nonempty (Fin K)] [Nonempty (Fin s)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) (hsn : 2 ≤ s * n)
    {F : MeasureTheory.Measure (Fin s → ℂ)} {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    {μ₀ : ℝ} (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ} {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    {μ₁ : ℝ} (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ k : Fin K, normHankelComplProj hn (Z_nat k) = 0)
    (α : ℕ → ℝ) (hα_low : ∀ t : ℕ, 7 / 8 ≤ α t) (hα_high : ∀ t : ℕ, α t ≤ 1) (γ : ℝ)
    (hSamples : (n : ℝ) ≥ 40000 * theorem43UncondConst γ * (K : ℝ) ^ 3 * (s : ℝ) ^ 2 *
      (r : ℝ) ^ 2 * (targetConditionNumber (fun k ↦ maxSV (σ k)) (fun k ↦ minSV (σ k))) ^ 2 *
      μ₀ ^ 2 * μ₁ * (Real.log (s * n)) ^ 2) :
    ℙ.real {ω : Ω | ∀ t : ℕ, (∑ k : Fin K,
        ‖rgdIter hn (B ω) Z_nat r α (fun k ↦ spectralInit hn (B ω) Z_nat r k) t k -
          Z_nat k‖ ^ 2) ≤
        (1 / (2 : ℝ) ^ t) * (targetSigma0Sq (fun k ↦ minSV (σ k)) / (K * μ₀ * s * (1 + 1 / 200)))} ≥
      1 - ((s * n : ℝ)) ^ (-γ) := by
  have heps : ((1 / 200 : ℝ)) ^ (-2 : ℝ) = 40000 := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  refine theorem_4_3_high_prob_spectralInit ℙ hn₁ hn₂ hn hsn hCode hAssump1 hZnat
    α hα_low hα_high (ε := 1 / 200) (by norm_num) (le_refl _) γ ?_
  rw [heps]; linarith

/-- **Fixed-$\varepsilon = \frac{1}{200}$ Unconditional Corollary directly from Observations
(`theorem_4_3_high_prob_from_obs_fixed_eps`, `iccFIHT.tex`, line 506).** -/
theorem theorem_4_3_high_prob_from_obs_fixed_eps {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω)
    {K n s n₁ n₂ r : ℕ} [Nonempty (Fin K)] [Nonempty (Fin s)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) (hsn : 2 ≤ s * n)
    {F : MeasureTheory.Measure (Fin s → ℂ)} {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    {μ₀ : ℝ} (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ} {X_nat : Fin K → Matrix (Fin s) (Fin n) ℂ}
    {μ₁ : ℝ} (hAssump1 : HasMu1Incoherence n U σ V (fun k ↦ vecHankelLift hn (X_nat k)) μ₁)
    (α : ℕ → ℝ) (hα_low : ∀ t : ℕ, 7 / 8 ≤ α t) (hα_high : ∀ t : ℕ, α t ≤ 1) (γ : ℝ)
    (hSamples : (n : ℝ) ≥ 40000 * theorem43UncondConst γ * (K : ℝ) ^ 3 * (s : ℝ) ^ 2 *
      (r : ℝ) ^ 2 * (targetConditionNumber (fun k ↦ maxSV (σ k)) (fun k ↦ minSV (σ k))) ^ 2 *
      μ₀ ^ 2 * μ₁ * (Real.log (s * n)) ^ 2) :
    ℙ.real {ω : Ω | ∀ t : ℕ, (∑ k : Fin K,
        ‖rgdIter hn (B ω) (fun k ↦ vecHankelLift hn (X_nat k)) r α
          (spectralInitFromObs hn (B ω) r (jointMeasOp (B ω) X_nat)) t k -
          vecHankelLift hn (X_nat k)‖ ^ 2) ≤
        (1 / (2 : ℝ) ^ t) * (targetSigma0Sq (fun k ↦ minSV (σ k)) / (K * μ₀ * s * (1 + 1 / 200)))} ≥
      1 - ((s * n : ℝ)) ^ (-γ) := by
  have h := theorem_4_3_high_prob_spectralInit_fixed_eps ℙ hn₁ hn₂ hn hsn hCode hAssump1
    (fun k ↦ normHankelComplProj_vecHankelLift hn₁ hn₂ hn (X_nat k))
    α hα_low hα_high γ hSamples
  convert h using 3; ext ω; simp only [spectralInitFromObs_jointMeasOp hn₁ hn₂ hn (B ω) r X_nat]

end MainTheorem

end Papers.arxiv_2410_08607
