module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Zhao, Aaron J. Molstad, Adam J.
   Rothman, "Subspace decompositions for association structure learning in multivariate
   categorical response regression", arXiv:2410.04356 (v1), https://arxiv.org/abs/2410.04356.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04356.RestrictedStrongConvexity
public import TauCeti.Probability.Distributions.Categorical.Basic

/-!
# Rademacher Non-Vacuity Witness and Unbounded-Mean Counterexample for Lemma 3

Genuine `2 × 2` Rademacher predictor non-vacuity witness satisfying all hypotheses of
`lemma_3_poisson_rsc` and `lemma_3_multinomial_rsc` simultaneously, and an explicit
counterexample proving that the compiled statement of Lemma 3 (`\label{lem:justify_ass_3}`)
without the bounded-mean-log condition `(S31)` fails for multinomial regression.
-/

public section

namespace Papers.arxiv_2410_04356

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators ENNReal NNReal

private lemma bernoulliHalf_singleton (b : Bool) :
    bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ {b} =
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by decide) rfl,
      ENNReal.coe_inj]; ext; simp [p, unitInterval.symm]; norm_num
  · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by decide),
      ENNReal.coe_inj]; ext; simp [p]

private lemma bernoulliHalf_eq :
    bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ =
      (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false) :=
  Measure.ext_iff_singleton.mpr fun b ↦ by
    rw [bernoulliHalf_singleton, smul_apply, add_apply]; cases b <;> simp

private lemma isProbabilityMeasure_bernoulliHalf :
    IsProbabilityMeasure (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) :=
  isProbabilityMeasure_iff.mpr <| by
    rw [bernoulliHalf_eq, smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma col_mulVec_norm_sq {K : ℕ} (Δθ : Matrix (Fin K) (Fin 1) ℝ) {z : Fin 1 → ℝ}
    (hz : z 0 ^ 2 = 1) : ‖WithLp.toLp 2 (Δθ *ᵥ z)‖ ^ 2 = ‖Δθ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, hz, mul_one, sq]

private lemma rademacherOneDim_mean_and_moments {K : ℕ} :
    let μ_X : Measure (Fin 1 → ℝ) :=
      (2⁻¹ : ℝ≥0∞) • (Measure.dirac (fun _ ↦ 1) + Measure.dirac (fun _ ↦ -1))
    ∫ z, z ∂μ_X = 0 ∧ ∀ (Δθ : Matrix (Fin K) (Fin 1) ℝ), ‖Δθ‖ = 1 →
      1 ≤ ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 2 ∂μ_X ∧
        ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 4 ∂μ_X ≤ 1 := by
  intro μ_X; refine ⟨?_, fun Δθ hnorm ↦ ⟨?_, ?_⟩⟩
  · rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]; ext; simp
  · rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac,
      col_mulVec_norm_sq Δθ (by norm_num), col_mulVec_norm_sq Δθ (by norm_num), hnorm]; norm_num
  · rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]
    simp_rw [show ∀ z : Fin 1 → ℝ, ‖WithLp.toLp 2 (Δθ *ᵥ z)‖ ^ 4 =
      (‖WithLp.toLp 2 (Δθ *ᵥ z)‖ ^ 2) ^ 2 by intro; ring]
    rw [col_mulVec_norm_sq Δθ (by norm_num), col_mulVec_norm_sq Δθ (by norm_num), hnorm]; norm_num

private lemma rademacherOneDim_scaling {n : ℕ} {x : Fin n → Fin 1 → ℝ}
    (hx : ∀ i, x i = (fun _ ↦ 1) ∨ x i = (fun _ ↦ -1)) :
    HasPredictorScaling (q := 2) (d := 1) ![1] (fun _ _ ↦ 1) 1 x :=
  hasPredictorScaling_iff.mpr fun i j S _ ↦ by
    fin_cases j; simp only [one_mul]
    have hsq : ‖WithLp.toLp 2 (predSubvec ![1] (x i) 0)‖ ^ 2 = 1 := by
      let xi : Fin (∑ j, ![1] j) → ℝ := x i
      change ‖WithLp.toLp 2 (predSubvec ![1] xi 0)‖ ^ 2 = 1
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨0, by decide⟩
        (fun c _ hc ↦ False.elim (hc (Fin.ext (by have := c.isLt; simp at this; omega))))
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [predSubvec_apply]
      have hxi : xi = (fun _ ↦ 1) ∨ xi = (fun _ ↦ -1) := hx i
      rcases hxi with h | h <;> rw [h] <;> norm_num
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp hsq.le

private noncomputable def H0_mat_twoTwo_raw :
    Matrix (Fin (∏ k, ![2, 2] k)) (Fin (∑ j, ![1] j)) ℝ :=
  interactionBasis ![2, 2] (fun k ↦ helmertContrast (![2, 2] k)) {0} *
    Matrix.of fun (_ : Fin (interactionParamCount ![2, 2] {0}))
      (_ : Fin (∑ j, ![1] j)) ↦ (1 : ℝ)

private noncomputable def H0_mat_twoTwo : Matrix (Fin 4) (Fin 1) ℝ := H0_mat_twoTwo_raw

private lemma isContrastBasis_twoTwo (k : Fin 2) : IsContrastBasis (helmertContrast (![2, 2] k)) :=
  isContrastBasis_helmertContrast (by fin_cases k <;> decide)

private lemma mem_modelSubspace_H0_mat_twoTwo :
    H0_mat_twoTwo ∈ modelSubspace ![2, 2] (fun k ↦ helmertContrast (![2, 2] k)) 1 := by
  let S₀ : {S // S ∈ assocSpace 2 1} := ⟨{0}, mem_assocSpace.mpr (by simp)⟩
  refine mem_modelSubspace.mpr ⟨Matrix.of fun sc _ ↦ if sc.1 = S₀ then 1 else 0, ?_⟩; ext r j
  change (stackedBasis ![2, 2] (fun k ↦ helmertContrast (![2, 2] k)) 1 * Matrix.of fun
    (sc : Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount ![2, 2] S.1)) (_ : Fin 1) ↦
    if sc.1 = S₀ then (1 : ℝ) else 0) r j = (interactionBasis ![2, 2]
    (fun k ↦ helmertContrast (![2, 2] k)) {0} * Matrix.of fun
    (_ : Fin (interactionParamCount ![2, 2] {0})) (_ : Fin 1) ↦ (1 : ℝ)) r j
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma, stackedBasis_apply, mul_one]
  rw [Finset.sum_eq_single S₀ (fun S _ hS ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hS])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp [S₀]

private lemma identifiabilityProj_mul_H0_mat_twoTwo :
    identifiabilityProj 4 * H0_mat_twoTwo = H0_mat_twoTwo := by
  change identifiabilityProj (∏ k, ![2, 2] k) * H0_mat_twoTwo_raw = H0_mat_twoTwo_raw
  rw [H0_mat_twoTwo_raw, ← Matrix.mul_assoc]
  exact congrArg (· * _) (identifiabilityProj_mul_interactionBasis_of_ne_empty
    (J := ![2, 2]) (U := fun k ↦ helmertContrast (![2, 2] k)) isContrastBasis_twoTwo (by decide))

private lemma norm_H0_mat_twoTwo : ‖H0_mat_twoTwo‖ = 1 := by
  change ‖H0_mat_twoTwo_raw‖ = 1
  rw [H0_mat_twoTwo_raw, frobenius_norm_mul_left_eq_of_isOrthonormalCols
    (isOrthonormalCols_interactionBasis isContrastBasis_twoTwo _)]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [show interactionParamCount ![2, 2] {0} = 1 by simp [interactionParamCount_def]]

private lemma reparamGroupLassoPenalty_H0_mat_twoTwo :
    reparamGroupLassoPenalty ![2, 2] (fun k ↦ helmertContrast (![2, 2] k)) 1 ![1]
      (fun _ _ ↦ 1) H0_mat_twoTwo = 1 := by
  change reparamGroupLassoPenalty ![2, 2] (fun k ↦ helmertContrast (![2, 2] k)) 1 ![1]
    (fun _ _ ↦ 1) H0_mat_twoTwo_raw = 1
  let S₀ : {S // S ∈ assocSpace 2 1} := ⟨{0}, mem_assocSpace.mpr (by simp)⟩
  rw [reparamGroupLassoPenalty_eq_sum, Finset.sum_eq_single S₀]
  · rw [Fin.sum_univ_one, one_mul, H0_mat_twoTwo_raw, colBlock_mul, ← Matrix.mul_assoc]
    dsimp only [S₀]; rw [Matrix.isOrthonormalCols_iff.mp
      (isOrthonormalCols_interactionBasis isContrastBasis_twoTwo _), Matrix.one_mul]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [colBlock_apply, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one,
      show interactionParamCount ![2, 2] {0} = 1 by simp [interactionParamCount_def]]; norm_num
  · intro S _ hS
    rw [Fin.sum_univ_one, one_mul, H0_mat_twoTwo_raw, colBlock_mul, ← Matrix.mul_assoc,
      interactionBasis_transpose_mul_eq_zero isContrastBasis_twoTwo (fun h ↦ hS (Subtype.ext h)),
      Matrix.zero_mul, norm_zero]
  · simp

private lemma H0_mat_twoTwo_colMajor (i : (k : Fin 2) → Fin (![2, 2] k)) :
    H0_mat_twoTwo (Matrix.colMajorEquiv ![2, 2] i) 0 =
      if (i 0).1 = 0 then 1 / 2 else -(1 / 2) := by
  let J₂ : Fin 2 → ℕ := ![2, 2]
  let c₀ : Fin (interactionParamCount J₂ {0}) := ⟨0, by simp [J₂, interactionParamCount_def]⟩
  change H0_mat_twoTwo_raw (Matrix.colMajorEquiv J₂ i) ⟨0, by decide⟩ = _
  rw [H0_mat_twoTwo_raw, Matrix.mul_apply, Finset.sum_eq_single c₀ (fun b _ hb ↦ False.elim (hb
    (Fin.ext (by have := b.isLt; simp [J₂, interactionParamCount_def] at this; omega))))
    (fun h ↦ False.elim (h (Finset.mem_univ _))), Matrix.of_apply, mul_one, interactionBasis_apply]
  have hprod : (∏ k, if k ∈ ({0} : Finset (Fin 2)) then J₂ k - 1 else 1) = 1 := by simp [J₂]
  have hf : finCongr (interactionParamCount_def J₂ {0}) c₀ =
      Matrix.colMajorEquiv (fun k ↦ if k ∈ ({0} : Finset (Fin 2)) then J₂ k - 1 else 1)
        (fun k ↦ ⟨0, by fin_cases k <;> simp [J₂]⟩) := Fin.ext (by
    have h1 := lt_of_lt_of_eq (finCongr (interactionParamCount_def J₂ {0}) c₀).isLt hprod
    have h2 := lt_of_lt_of_eq (Matrix.colMajorEquiv
      (fun k ↦ if k ∈ ({0} : Finset (Fin 2)) then J₂ k - 1 else 1)
      (fun k ↦ ⟨0, by fin_cases k <;> simp [J₂]⟩)).isLt hprod; omega)
  rw [hf, colMajorKron_colMajorEquiv, Fin.prod_univ_two]
  simp only [interactionFactor_def, Finset.mem_singleton, ↓reduceDIte]
  rw [dite_eq_right (by decide : (1 : Fin 2) ≠ 0), Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply]
  have hc0 : ∀ {h : J₂ 0 - 1 = if (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) then J₂ 0 - 1 else 1}
      (x : Fin (if (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) then J₂ 0 - 1 else 1)),
      (finCongr h).symm x = ⟨0, by simp [J₂]⟩ := fun x ↦ Fin.ext (by
    have hlt : x.1 < 1 := by simpa [J₂] using x.isLt
    change x.1 = 0; omega)
  rw [hc0]; simp only [J₂, Matrix.cons_val_zero, Matrix.cons_val_one, helmertContrast_two]
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hi0 : i 0 = ⟨0, by decide⟩ ∨ i 0 = ⟨1, by decide⟩ := by
    have hlt : (i 0).1 < 2 := (i 0).isLt
    rcases (by omega : (i 0).1 = 0 ∨ (i 0).1 = 1) with h | h <;> [left; right] <;> exact Fin.ext h
  rcases hi0 with h0 | h0 <;> rw [h0] <;> simp [div_eq_mul_inv] <;> field_simp <;> linarith

private lemma H0_mat_twoTwo_cases (r : Fin 4) :
    H0_mat_twoTwo r 0 = 1 / 2 ∨ H0_mat_twoTwo r 0 = -(1 / 2) := by
  obtain ⟨i, rfl⟩ := (Matrix.colMajorEquiv ![2, 2]).surjective r
  rw [H0_mat_twoTwo_colMajor]; split_ifs <;> simp

private def twoTwoIdx (a b : Fin 2) : (k : Fin 2) → Fin (![2, 2] k) := fun k ↦
  if hk : k = 0 then ⟨a.1, hk ▸ a.isLt⟩
  else ⟨b.1, by have := b.isLt; fin_cases k <;> simp_all⟩

/-- Rademacher non-vacuity witness: all hypotheses of Lemma 3 (`lemma_3_poisson_rsc` and
`lemma_3_multinomial_rsc`) are jointly satisfiable on a genuine `2×2` model with `±1`
predictors under `rademacherProductMeasure (Fin n)`. -/
theorem lemma_3_rademacher_nonvacuity {n : ℕ} (hn : 0 < n)
    (Y : (Fin n → Bool) → Fin n → Fin 4 → ℝ) (hY_sum : ∀ ω i, (∑ k, Y ω i k) = 1) :
    let J : Fin 2 → ℕ := ![2, 2]
    let U := fun k ↦ helmertContrast (J k)
    let pBlk : Fin 1 → ℕ := ![1]
    let w : Finset (Fin 2) → Fin 1 → ℝ := fun _ _ ↦ 1
    let P := rademacherProductMeasure (Fin n)
    let X : Fin n → (Fin n → Bool) → Fin 1 → ℝ := fun i ω _ ↦ if ω i then 1 else -1
    let μ_X : Measure (Fin 1 → ℝ) :=
      (2⁻¹ : ℝ≥0∞) • (Measure.dirac (fun _ ↦ 1) + Measure.dirac (fun _ ↦ -1))
    let A : ℝ := 147456 / 2
    let T₀ : ℝ := Real.sqrt 8
    iIndepFun X P ∧ (∀ i, HasLaw (X i) μ_X P) ∧ ∫ z, z ∂μ_X = 0 ∧
      (∀ ω, HasPredictorScaling (d := 1) pBlk w 1 (fun i ↦ X i ω)) ∧
      (∀ Δθ ∈ modelSubspace J U 1, ‖Δθ‖ = 1 →
        1 ≤ ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 2 ∂μ_X ∧
          ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 4 ∂μ_X ≤ 1) ∧
      (∀ ω i, HasMeanLogBounded (0 : Matrix (Fin 4) (Fin 1) ℝ) 0 (X i ω)) ∧
      1 - Real.exp (-(n : ℝ) / 512) ≤
        P.real {ω | SatisfiesRSC (n := n) J U 1 pBlk w 1
          (poissonLoss (fun i ↦ X i ω) (Y ω)) (poissonLossGrad (fun i ↦ X i ω) (Y ω))
          0 1 A 1 ((Real.exp (-T₀) * 1) / 4)} ∧
      1 - Real.exp (-(n : ℝ) / 512) ≤
        P.real {ω | SatisfiesRSC (n := n) J U 1 pBlk w (identifiabilityProj 4)
          (multinomialLoss (fun i ↦ X i ω) (Y ω)) (multinomialLossGrad (fun i ↦ X i ω) (Y ω))
          0 1 A 1 ((4 : ℝ)⁻¹ * (Real.exp (-2 * T₀) * 1) / 4)} := by
  intro J U pBlk w P X μ_X A T₀
  let p₂ : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have _ : IsProbabilityMeasure (bernoulliMeasure true false p₂) :=
    isProbabilityMeasure_bernoulliHalf
  let φ : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 1 else -1
  have hindep : iIndepFun X P := by
    dsimp only [P]; rw [rademacherProductMeasure_def]
    exact iIndepFun_pi (X := fun _ b ↦ φ b) fun _ ↦ Measurable.of_discrete.aemeasurable
  have hlaw_φ : HasLaw φ μ_X (bernoulliMeasure true false p₂) :=
    ⟨Measurable.of_discrete.aemeasurable, by
      dsimp only [μ_X]; rw [bernoulliHalf_eq,
        Measure.map_smul _ Measurable.of_discrete.aemeasurable,
        Measure.map_add _ _ Measurable.of_discrete, Measure.map_dirac true, Measure.map_dirac false]
      simp [φ]⟩
  have hident : ∀ i, HasLaw (X i) μ_X P := fun i ↦ by
    dsimp only [P]; rw [rademacherProductMeasure_def]
    exact hlaw_φ.comp
      (measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure true false p₂) i).hasLaw
  have ⟨hmean, hmom_all⟩ := rademacherOneDim_mean_and_moments (K := ∏ k, J k)
  have hscale : ∀ ω, HasPredictorScaling (d := 1) pBlk w 1 (fun i ↦ X i ω) := fun ω ↦
    rademacherOneDim_scaling fun i ↦ by cases h : ω i <;> [right; left] <;> simp [X, h]
  have hmom : ∀ Δθ ∈ modelSubspace J U 1, ‖Δθ‖ = 1 →
      1 ≤ ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 2 ∂μ_X ∧
        ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 4 ∂μ_X ≤ 1 := fun Δθ _ ↦ hmom_all Δθ
  have hml : ∀ ω i, HasMeanLogBounded (0 : Matrix (Fin 4) (Fin 1) ℝ) 0 (X i ω) :=
    fun _ _ ↦ hasMeanLogBounded_iff.mpr fun _ ↦ by simp
  have hp_rsc := lemma_3_poisson_rsc (J := J) (U := U) isContrastBasis_twoTwo hn Nat.one_pos
    (pBlk := pBlk) (fun j ↦ by fin_cases j; decide) (w := w) (fun _ _ _ ↦ zero_lt_one)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one le_rfl X Y 0 hindep hident hscale hml hmom
  have hm_rsc := lemma_3_multinomial_rsc (J := J) (U := U) isContrastBasis_twoTwo hn Nat.one_pos
    (pBlk := pBlk) (fun j ↦ by fin_cases j; decide) (w := w) (fun _ _ _ ↦ zero_lt_one)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one le_rfl X Y 0 hindep hident hscale hml
    hY_sum hmom
  dsimp only at hp_rsc hm_rsc
  rw [show (147456 / 2 : ℝ) * 1 / 1 ^ 2 = A by dsimp [A]; norm_num,
    show -(1 ^ 4 / (512 * 1 ^ 2)) * (n : ℝ) = -(n : ℝ) / 512 by ring,
    show Real.exp (-0 - 1 * Real.sqrt (8 * 1 / 1)) * 1 / 4 = Real.exp (-T₀) * 1 / 4 by
      dsimp [T₀]; norm_num] at hp_rsc
  rw [show (147456 / 2 : ℝ) * 1 / 1 ^ 2 = A by dsimp [A]; norm_num,
    show -(1 ^ 4 / (512 * 1 ^ 2)) * (n : ℝ) = -(n : ℝ) / 512 by ring,
    show ((∏ k, J k : ℕ) : ℝ)⁻¹ * (Real.exp (-2 * 0 - 2 * 1 * Real.sqrt (8 * 1 / 1)) * 1) / 4 =
      (4 : ℝ)⁻¹ * (Real.exp (-2 * T₀) * 1) / 4 by
      dsimp [T₀]; rw [show (∏ k, J k : ℕ) = 4 from rfl]; norm_num] at hm_rsc
  exact ⟨hindep, hident, hmean, hscale, hmom, hml, hp_rsc, hm_rsc⟩

/-- Counterexample to omitting the bounded-mean-log condition `(S31)` in Lemma 3
(`lem:justify_ass_3`): every literal assumption of Lemma 3 holds for a genuine i.i.d.
Rademacher-predictor multinomial model (`n_i = 1`), yet `SatisfiesRSC` fails everywhere
(`P.real {...} = 0`) for any prescribed `R > 0`, `A`, `κ > 0`, `c₁ > 0`, `c₂ > 0`. -/
theorem erratum_lemma3_multinomial_unbounded_mean_counterexample
    {R : ℝ} (hR : 0 < R) (A : ℝ) {κ : ℝ} (hκ : 0 < κ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let J : Fin 2 → ℕ := ![2, 2]
    let U := fun k ↦ helmertContrast (J k)
    let pBlk : Fin 1 → ℕ := ![1]
    let w : Finset (Fin 2) → Fin 1 → ℝ := fun _ _ ↦ 1
    ∃ (n : ℕ) (P : Measure (Fin n → Bool × Fin 4)) (μ_X : Measure (Fin 1 → ℝ))
      (X : Fin n → (Fin n → Bool × Fin 4) → Fin 1 → ℝ)
      (Y_nat : Fin n → (Fin n → Bool × Fin 4) → Fin 4 → ℕ)
      (θDag : Matrix (Fin 4) (Fin 1) ℝ),
      0 < n ∧ IsProbabilityMeasure P ∧
      iIndepFun X P ∧ (∀ i, HasLaw (X i) μ_X P) ∧ ∫ z, z ∂μ_X = 0 ∧
      (∀ ω, HasPredictorScaling (d := 1) pBlk w 1 (fun i ↦ X i ω)) ∧
      (∀ Δθ ∈ modelSubspace J U 1, ‖Δθ‖ = 1 →
        1 ≤ ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 2 ∂μ_X ∧
          ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 4 ∂μ_X ≤ 1) ∧
      (∀ b : Fin n → Bool,
        let E_b : Set (Fin n → Bool × Fin 4) := {ω | ∀ i, X i ω = fun _ ↦ if b i then 1 else -1}
        0 < P E_b ∧ iIndepFun Y_nat (P[| E_b]) ∧
        ∀ i, ∃ p : Convexity.StdSimplex ℝ≥0 (Fin 4),
          (∀ k : Fin 4, (p.weights k : ℝ) =
            softmaxProb (θDag *ᵥ (fun _ ↦ if b i then 1 else -1)) k) ∧
          HasLaw (Y_nat i) (TauCeti.Probability.multinomialMeasure 1 p) (P[| E_b])) ∧
      (∀ ω i, (∑ k : Fin 4, (Y_nat i ω k : ℝ)) = 1 ∧ ∀ k, 0 ≤ (Y_nat i ω k : ℝ)) ∧
      P.real {ω | SatisfiesRSC (n := n) J U 1 pBlk w (identifiabilityProj 4)
        (multinomialLoss (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ)))
        (multinomialLossGrad (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ)))
        θDag R A 1 κ} = 0 ∧
      P.real {ω | SatisfiesRSC (n := n) J U 1 pBlk w (identifiabilityProj 4)
        (multinomialLoss (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ)))
        (multinomialLossGrad (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ)))
        θDag R A 1 κ} < 1 - c₁ * Real.exp (-c₂ * (n : ℝ)) := by
  intro J U pBlk w; let G := {S // S ∈ assocSpace 2 1} × Fin 1
  have _ : Nonempty G := ⟨⟨⟨∅, mem_assocSpace.mpr (by simp)⟩, 0⟩⟩
  let m : ℕ := Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2
  have hGpos : (1 : ℝ) ≤ Fintype.card G := Nat.one_le_cast.mpr Fintype.card_pos
  let L : ℝ := max A 0 * (Real.log (Fintype.card G : ℝ) + (m : ℝ))
  have hL_nn : 0 ≤ L := mul_nonneg (le_max_right _ _)
    (add_nonneg (Real.log_nonneg hGpos) (Nat.cast_nonneg m))
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (4 * L / κ) (c₁ / c₂))
  have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (le_max_of_le_right (div_pos hc₁ hc₂).le) hn_gt
  have hn : 0 < n := Nat.cast_pos.mp hn_pos
  have hn_L : 4 * L / κ < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hn_c : c₁ / c₂ < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_gt
  let r : ℝ := min R 1; have hr_pos : 0 < r := lt_min hR zero_lt_one
  let M₀ : ℝ := 16 / (κ * r); have hM₀_nn : 0 ≤ M₀ := by positivity
  let θDag : Matrix (Fin 4) (Fin 1) ℝ := M₀ • H0_mat_twoTwo
  let f : Bool → Fin 4 → ℝ≥0 := fun b k ↦
    ⟨softmaxProb (θDag *ᵥ (fun _ ↦ if b then (1 : ℝ) else -1)) k, softmaxProb_nonneg _ k⟩
  let p_bool : Bool → Convexity.StdSimplex ℝ≥0 (Fin 4) := fun b ↦
    { weights := Finsupp.equivFunOnFinite.symm (f b), nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; ext; push_cast
        have hfw : ∀ k : Fin 4, ((Finsupp.equivFunOnFinite.symm (f b) k : ℝ≥0) : ℝ) = f b k :=
          fun k ↦ congrArg NNReal.toReal
            (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (f b)) k)
        simp_rw [hfw]; dsimp only [f, NNReal.coe_mk]; exact sum_softmaxProb (by decide : 0 < 4) _ }
  have hp_eq : ∀ b k, ((p_bool b).weights k : ℝ) =
      softmaxProb (θDag *ᵥ (fun _ ↦ if b then (1 : ℝ) else -1)) k := fun b k ↦
    congrArg NNReal.toReal (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (f b)) k)
  let ν₀ : Measure (Bool × Fin 4) := (2⁻¹ : ℝ≥0∞) •
    ((Measure.dirac true).prod (TauCeti.Probability.categoricalMeasure (p_bool true)) +
      (Measure.dirac false).prod (TauCeti.Probability.categoricalMeasure (p_bool false)))
  have _ : ∀ b, IsProbabilityMeasure (TauCeti.Probability.categoricalMeasure (p_bool b)) :=
    fun b ↦ TauCeti.Probability.isProbabilityMeasure_categoricalMeasure _
  have hprob_ν₀ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_iff.mpr <| by
    simp only [ν₀, smul_apply, add_apply, smul_eq_mul, ← Set.univ_prod_univ,
      Measure.prod_prod, Measure.dirac_apply_of_mem (Set.mem_univ _), measure_univ, mul_one]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  let P : Measure (Fin n → Bool × Fin 4) := Measure.pi fun _ ↦ ν₀
  let μ_X : Measure (Fin 1 → ℝ) :=
    (2⁻¹ : ℝ≥0∞) • (Measure.dirac (fun _ ↦ 1) + Measure.dirac (fun _ ↦ -1))
  let φ : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 1 else -1
  let X : Fin n → (Fin n → Bool × Fin 4) → Fin 1 → ℝ := fun i ω ↦ φ (ω i).1
  let Y_nat : Fin n → (Fin n → Bool × Fin 4) → Fin 4 → ℕ := fun i ω ↦ Pi.single (ω i).2 1
  have hP_prob : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hindep : iIndepFun X P :=
    iIndepFun_pi (X := fun _ (p : Bool × Fin 4) ↦ φ p.1) fun _ ↦ Measurable.of_discrete.aemeasurable
  have hν_fst : ν₀.map Prod.fst = (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false) := by
    dsimp only [ν₀]; rw [Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_add _ _ measurable_fst, Measure.map_fst_prod, Measure.map_fst_prod,
      measure_univ, measure_univ, one_smul, one_smul]
  have hlaw_φ : HasLaw (fun p : Bool × Fin 4 ↦ φ p.1) μ_X ν₀ :=
    ⟨Measurable.of_discrete.aemeasurable, by
      change Measure.map (φ ∘ Prod.fst) ν₀ = μ_X
      rw [← Measure.map_map Measurable.of_discrete measurable_fst, hν_fst,
        Measure.map_smul _ Measurable.of_discrete.aemeasurable,
        Measure.map_add _ _ Measurable.of_discrete, Measure.map_dirac true, Measure.map_dirac false]
      simp [φ, μ_X]⟩
  have hident : ∀ i, HasLaw (X i) μ_X P := fun i ↦
    hlaw_φ.comp (measurePreserving_eval (fun _ ↦ ν₀) i).hasLaw
  have ⟨hmean, hmom_all⟩ := rademacherOneDim_mean_and_moments (K := ∏ k, J k)
  have hscale : ∀ ω, HasPredictorScaling (d := 1) pBlk w 1 (fun i ↦ X i ω) := fun ω ↦
    rademacherOneDim_scaling fun i ↦ by cases h : (ω i).1 <;> [right; left] <;> simp [X, φ, h]
  have hmom : ∀ Δθ ∈ modelSubspace J U 1, ‖Δθ‖ = 1 →
      1 ≤ ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 2 ∂μ_X ∧
        ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 4 ∂μ_X ≤ 1 := fun Δθ _ ↦ hmom_all Δθ
  have hcond_law : ∀ b : Fin n → Bool,
      let E_b : Set (Fin n → Bool × Fin 4) := {ω | ∀ i, X i ω = fun _ ↦ if b i then 1 else -1}
      0 < P E_b ∧ iIndepFun Y_nat (P[| E_b]) ∧
      ∀ i, ∃ p : Convexity.StdSimplex ℝ≥0 (Fin 4),
        (∀ k : Fin 4, (p.weights k : ℝ) =
          softmaxProb (θDag *ᵥ (fun _ ↦ if b i then 1 else -1)) k) ∧
        HasLaw (Y_nat i) (TauCeti.Probability.multinomialMeasure 1 p) (P[| E_b]) := fun b ↦ by
    intro E_b
    have hφ_inj : ∀ b₀ b₁ : Bool, φ b₀ = φ b₁ ↔ b₀ = b₁ := fun b₀ b₁ ↦ by
      cases b₀ <;> cases b₁ <;> simp [φ] <;> norm_num [funext_iff]
    have hE_eq : E_b = Set.univ.pi fun i ↦ ({b i} ×ˢ Set.univ) := by
      ext ω; simp only [E_b, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_univ, and_true]; exact forall_congr' fun i ↦ hφ_inj _ _
    have hE_meas : MeasurableSet E_b := hE_eq ▸ MeasurableSet.univ_pi fun i ↦
      (measurableSet_singleton _).prod MeasurableSet.univ
    have hν_slice : ∀ b₀ : Bool, ν₀ ({b₀} ×ˢ Set.univ) = (2⁻¹ : ℝ≥0∞) := fun b₀ ↦ by
      simp only [ν₀, smul_apply, add_apply, Measure.prod_prod, smul_eq_mul, measure_univ, mul_one]
      cases b₀ <;> simp
    have hPE : P E_b = (2⁻¹ : ℝ≥0∞) ^ n := by rw [hE_eq, Measure.pi_pi]; simp [hν_slice]
    let Q_b : Measure (Fin n → Bool × Fin 4) := Measure.pi fun i ↦
      (Measure.dirac (b i)).prod (TauCeti.Probability.categoricalMeasure (p_bool (b i)))
    have hcond_eq : P[| E_b] = Q_b := Measure.ext_iff_singleton.mpr fun ω ↦ by
      rw [cond_apply hE_meas, hPE]; by_cases hω : ω ∈ E_b
      · have hωi : ∀ i, (ω i).1 = b i := fun i ↦ (hφ_inj (ω i).1 (b i)).mp (hω i)
        rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hω)]
        simp only [Q_b, P, Measure.pi_singleton]
        have hν_s : ∀ i, ν₀ {ω i} =
            2⁻¹ * TauCeti.Probability.categoricalMeasure (p_bool (b i)) {(ω i).2} := fun i ↦ by
          rw [show ({ω i} : Set (Bool × Fin 4)) = {(ω i).1} ×ˢ {(ω i).2} by ext ⟨x, y⟩; simp]
          simp only [ν₀, smul_apply, add_apply, Measure.prod_prod, smul_eq_mul, hωi i]
          cases b i <;> simp
        simp_rw [hν_s, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← mul_assoc,
          ENNReal.inv_mul_cancel (pow_ne_zero n (by norm_num) : (2⁻¹ : ℝ≥0∞) ^ n ≠ 0)
            (ENNReal.pow_ne_top (by norm_num) : (2⁻¹ : ℝ≥0∞) ^ n ≠ ⊤), one_mul]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [show ({ω i} : Set (Bool × Fin 4)) = {(ω i).1} ×ˢ {(ω i).2} by ext ⟨x, y⟩; simp,
            Measure.prod_prod, hωi i, Measure.dirac_apply_of_mem rfl, one_mul]
      · rw [Set.inter_singleton_eq_empty.mpr hω, measure_empty, mul_zero]
        simp only [E_b, Set.mem_ofPred_eq, not_forall] at hω; obtain ⟨i₀, hi₀⟩ := hω
        have hne : (ω i₀).1 ≠ b i₀ := fun h ↦ hi₀ ((hφ_inj _ _).mpr h)
        symm; rw [Measure.pi_singleton]; refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [show ({ω i₀} : Set (Bool × Fin 4)) = {(ω i₀).1} ×ˢ {(ω i₀).2} by ext ⟨x, y⟩; simp,
          Measure.prod_prod, Measure.dirac_apply' (b i₀) (measurableSet_singleton _)]; simp [hne]
    have _ : ∀ i, IsProbabilityMeasure ((Measure.dirac (b i)).prod
        (TauCeti.Probability.categoricalMeasure (p_bool (b i)))) := fun i ↦ inferInstance
    refine ⟨hPE ▸ ENNReal.pow_pos (by norm_num) _, ?_, fun i ↦ ⟨p_bool (b i), hp_eq (b i), ?_⟩⟩
    · rw [hcond_eq]; exact iIndepFun_pi (X := fun _ (p : Bool × Fin 4) ↦ Pi.single p.2 1) fun _ ↦
        Measurable.of_discrete.aemeasurable
    · rw [hcond_eq]
      exact (TauCeti.Probability.hasLaw_piSingle_categoricalMeasure (p_bool (b i))).comp
        ((measurePreserving_snd (μ := Measure.dirac (b i))).hasLaw.comp (measurePreserving_eval
          (fun j ↦ (Measure.dirac (b j)).prod
            (TauCeti.Probability.categoricalMeasure (p_bool (b j)))) i).hasLaw)
  have hY_sum : ∀ ω i, (∑ k : Fin 4, (Y_nat i ω k : ℝ)) = 1 ∧ ∀ k, 0 ≤ (Y_nat i ω k : ℝ) :=
    fun ω i ↦ ⟨by norm_cast; simp [Y_nat], fun k ↦ Nat.cast_nonneg _⟩
  have hfail : ∀ ω, ¬SatisfiesRSC (n := n) J U 1 pBlk w (identifiabilityProj 4)
      (multinomialLoss (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ)))
      (multinomialLossGrad (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ))) θDag R A 1 κ := by
    intro ω hRSC; replace hRSC := satisfiesRSC_iff.mp hRSC
    let P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ := identifiabilityProj (∏ k, J k)
    let H0' : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ := H0_mat_twoTwo
    change ∀ Δθ ∈ modelSubspace J U 1, ‖Δθ‖ ≤ R → (κ / 2) * ‖P_V * Δθ‖ ^ 2 -
        A * 1 ^ 2 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
          sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U 1 pBlk w Δθ' ^ 2) ''
            {Δθ' | P_V * Δθ = P_V * Δθ'}) ≤
        bregmanRem (multinomialLoss (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ)))
          (multinomialLossGrad (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ))) θDag Δθ at hRSC
    have hr_mem : r • H0' ∈ modelSubspace J U 1 := by
      obtain ⟨B, hB⟩ := mem_modelSubspace.mp mem_modelSubspace_H0_mat_twoTwo
      have h0 : r • H0_mat_twoTwo ∈
          modelSubspace ![2, 2] (fun k ↦ helmertContrast (![2, 2] k)) 1 :=
        mem_modelSubspace.mpr ⟨r • B, by rw [Matrix.mul_smul]; exact congrArg (r • ·) hB⟩
      exact h0
    have hr_norm : ‖r • H0'‖ ≤ R := by
      change ‖r • H0_mat_twoTwo‖ ≤ R
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_H0_mat_twoTwo, mul_one]
      exact min_le_left _ _
    have hspec := hRSC (r • H0') hr_mem hr_norm
    have hPV_norm : ‖P_V * (r • H0')‖ = r := by
      change ‖identifiabilityProj 4 * (r • H0_mat_twoTwo)‖ = r
      rw [Matrix.mul_smul, identifiabilityProj_mul_H0_mat_twoTwo, norm_smul,
        Real.norm_of_nonneg hr_pos.le, norm_H0_mat_twoTwo, mul_one]
    have hsInf_le : sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U 1 pBlk w Δθ' ^ 2) ''
        {Δθ' | P_V * (r • H0') = P_V * Δθ'}) ≤ r ^ 2 := by
      have hbb : BddBelow ((fun Δθ' ↦ reparamGroupLassoPenalty J U 1 pBlk w Δθ' ^ 2) ''
          {Δθ' | P_V * (r • H0') = P_V * Δθ'}) := ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _⟩
      refine (csInf_le hbb ⟨r • H0', rfl, rfl⟩).trans_eq ?_
      change reparamGroupLassoPenalty ![2, 2] (fun k ↦ helmertContrast (![2, 2] k)) 1 ![1]
        (fun _ _ ↦ 1) (r • H0_mat_twoTwo_raw) ^ 2 = r ^ 2
      rw [reparamGroupLassoPenalty_smul _ _ _ _ _ hr_pos.le H0_mat_twoTwo_raw,
        show reparamGroupLassoPenalty ![2, 2] (fun k ↦ helmertContrast (![2, 2] k)) 1 ![1]
          (fun _ _ ↦ 1) H0_mat_twoTwo_raw = 1 from reparamGroupLassoPenalty_H0_mat_twoTwo, mul_one]
    have hA_bound : A * 1 ^ 2 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
        sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U 1 pBlk w Δθ' ^ 2) ''
          {Δθ' | P_V * (r • H0') = P_V * Δθ'}) ≤ (κ / 4) * r ^ 2 := by
      have hmn_nn : 0 ≤ Real.log (Fintype.card G : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ) := by
        have := Real.log_nonneg hGpos; positivity
      have hs_nn : 0 ≤ sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U 1 pBlk w Δθ' ^ 2) ''
          {Δθ' | P_V * (r • H0') = P_V * Δθ'}) :=
        Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _
      have hL_le : max A 0 * (Real.log (Fintype.card G : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) ≤
          κ / 4 := by
        rw [← add_div, mul_div_assoc', div_le_iff₀ hn_pos]
        nlinarith [mul_lt_mul_of_pos_left hn_L hκ, mul_div_cancel₀ (4 * L) hκ.ne']
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by simp) hmn_nn) hs_nn).trans
        (mul_le_mul hL_le hsInf_le hs_nn (by positivity))
    have hbreg_ub : bregmanRem (multinomialLoss (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ)))
        (multinomialLossGrad (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ)))
        θDag (r • H0') ≤ 4 * r * Real.exp (-M₀) := by
      change bregmanRem (multinomialLoss (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ)))
        (multinomialLossGrad (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ)))
        θDag (r • H0_mat_twoTwo) ≤ 4 * r * Real.exp (-M₀)
      rw [bregmanRem_multinomialLoss]
      have hunit_ub : ∀ i : Fin n, Real.log (∑ k, Real.exp (((θDag + r • H0_mat_twoTwo) *ᵥ
            X i ω) k)) - Real.log (∑ k, Real.exp ((θDag *ᵥ X i ω) k)) -
          softmaxProb (θDag *ᵥ X i ω) ⬝ᵥ ((r • H0_mat_twoTwo) *ᵥ X i ω) ≤
          4 * r * Real.exp (-M₀) := fun i ↦ by
        let η₀ := θDag *ᵥ X i ω; let δ := (r • H0_mat_twoTwo) *ᵥ X i ω
        rw [show ((θDag + r • H0_mat_twoTwo) *ᵥ X i ω) = fun k ↦ η₀ k + δ k by
            ext k; simp [η₀, δ, Matrix.add_mulVec],
          bregmanUnitMult_sub_const (by decide : 0 < 4) η₀ δ (r / 2)]
        have hsgn : X i ω 0 = 1 ∨ X i ω 0 = -1 := by simp only [X, φ]; cases (ω i).1 <;> simp
        have hδ_le : ∀ k : Fin 4, δ k - r / 2 ≤ 0 ∧ -(δ k - r / 2) ≤ r := fun k ↦ by
          have hk : δ k = r * H0_mat_twoTwo k 0 * X i ω 0 := by simp [δ, Matrix.mulVec, dotProduct]
          rcases H0_mat_twoTwo_cases k with h | h <;> rcases hsgn with hs | hs <;>
            rw [hk, h, hs] <;> constructor <;> linarith
        have hlog_le : Real.log (∑ k : Fin 4, Real.exp (η₀ k + (δ k - r / 2))) -
            Real.log (∑ k : Fin 4, Real.exp (η₀ k)) ≤ 0 := sub_nonpos.mpr
          (Real.log_le_log (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ _⟩)
            (Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr (by linarith [(hδ_le k).1])))
        obtain ⟨k_pos, hk_pos⟩ : ∃ k : Fin 4, H0_mat_twoTwo k 0 * X i ω 0 = 1 / 2 := by
          rcases hsgn with hs | hs
          · exact ⟨Matrix.colMajorEquiv ![2, 2] (twoTwoIdx 0 0), by
              rw [H0_mat_twoTwo_colMajor]; simp [twoTwoIdx, hs]⟩
          · exact ⟨Matrix.colMajorEquiv ![2, 2] (twoTwoIdx 1 0), by
              rw [H0_mat_twoTwo_colMajor]; simp [twoTwoIdx, hs]⟩
        have hden_ge : Real.exp (M₀ / 2) ≤ ∑ j : Fin 4, Real.exp (η₀ j) := by
          have hη_pos : η₀ k_pos = M₀ / 2 := by
            simp only [η₀, θDag, Matrix.smul_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
              Pi.smul_apply, smul_eq_mul]; rw [hk_pos]; ring
          exact hη_pos ▸ Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (η₀ j)).le)
            (Finset.mem_univ k_pos)
        have hterm_dot : ∀ k : Fin 4, -(softmaxProb η₀ k * (δ k - r / 2)) ≤ r * Real.exp (-M₀) :=
          fun k ↦ by
            rcases show H0_mat_twoTwo k 0 * X i ω 0 = 1 / 2 ∨
                H0_mat_twoTwo k 0 * X i ω 0 = -(1 / 2) from by
              rcases H0_mat_twoTwo_cases k with h | h <;> rcases hsgn with hs | hs <;>
                [left; right; right; left] <;> rw [h, hs] <;> norm_num with hk | hk
            · rw [show δ k - r / 2 = 0 by
                simp only [δ, Matrix.smul_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
                  Pi.smul_apply, smul_eq_mul]; rw [hk]; ring, mul_zero, neg_zero]; positivity
            · have hprob_le : softmaxProb η₀ k ≤ Real.exp (-M₀) := by
                rw [softmaxProb_apply, show η₀ k = -M₀ / 2 by
                    simp only [η₀, θDag, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
                      Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]; rw [hk]; ring,
                  show Real.exp (-M₀) = Real.exp (-M₀ / 2) / Real.exp (M₀ / 2) by
                    rw [← Real.exp_sub]; congr 1; ring]
                exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden_ge
              nlinarith [mul_le_mul hprob_le (hδ_le k).2 (neg_nonneg.mpr (hδ_le k).1)
                (Real.exp_pos _).le]
        have hdot_le : -(softmaxProb η₀ ⬝ᵥ fun k ↦ δ k - r / 2) ≤ 4 * r * Real.exp (-M₀) := by
          rw [dotProduct, ← Finset.sum_neg_distrib]
          exact (Finset.sum_le_sum fun k _ ↦ hterm_dot k).trans_eq (by simp; ring)
        linarith
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ k, (Y_nat i ω k : ℝ)) * _
          = (n : ℝ)⁻¹ * ∑ i : Fin n, _ := by
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [(hY_sum ω i).1, one_mul]
        _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (4 * r * Real.exp (-M₀)) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ hunit_ub i) (inv_nonneg.mpr hn_pos.le)
        _ = 4 * r * Real.exp (-M₀) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
    have hinv : Real.exp (-M₀) < (κ * r) / 16 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      linarith [Real.add_one_le_exp M₀]
    rw [hPV_norm] at hspec; nlinarith
  have hzero : P.real {ω | SatisfiesRSC (n := n) J U 1 pBlk w (identifiabilityProj 4)
      (multinomialLoss (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ)))
      (multinomialLossGrad (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ))) θDag R A 1 κ} = 0 := by
    rw [show {ω | SatisfiesRSC (n := n) J U 1 pBlk w (identifiabilityProj 4)
        (multinomialLoss (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ)))
        (multinomialLossGrad (fun i ↦ X i ω) (fun i k ↦ (Y_nat i ω k : ℝ))) θDag R A 1 κ} = ∅
      by ext ω; simp [hfail ω], measureReal_empty]
  have hpos_rhs : 0 < 1 - c₁ * Real.exp (-c₂ * (n : ℝ)) := by
    have h1 : c₁ < Real.exp (c₂ * (n : ℝ)) := by
      have := mul_lt_mul_of_pos_left hn_c hc₂; rw [mul_div_cancel₀ _ hc₂.ne'] at this
      linarith [Real.add_one_le_exp (c₂ * (n : ℝ))]
    rw [sub_pos, show c₁ * Real.exp (-c₂ * (n : ℝ)) = c₁ / Real.exp (c₂ * (n : ℝ)) by
      rw [show -c₂ * (n : ℝ) = -(c₂ * (n : ℝ)) by ring, Real.exp_neg, div_eq_mul_inv]]
    exact (div_lt_one (Real.exp_pos _)).mpr h1
  exact ⟨n, P, μ_X, X, Y_nat, θDag, hn, hP_prob, hindep, hident, hmean, hscale, hmom,
    hcond_law, hY_sum, hzero, hzero ▸ hpos_rhs⟩

end Papers.arxiv_2410_04356
