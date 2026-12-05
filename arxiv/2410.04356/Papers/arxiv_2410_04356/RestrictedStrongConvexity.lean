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

public import Papers.arxiv_2410_04356.RscConcentration

/-!
# High-Probability Restricted Strong Convexity (Lemma 3) and Curvature Scaling

Formalization of Lemma 3 (`\label{lem:justify_ass_3}`, `\label{rem:strong_convex}`) of
`arXiv:2410.04356v1` under standard Lean axioms: high-probability restricted strong convexity for
Poisson and multinomial categorical response models under i.i.d. bounded-mean-log (`(S31)`)
predictors, together with the exact curvature scaling comparison
`kappaMult = O(|J|^{-1} kappaPois)`.
-/

public section

namespace Papers.arxiv_2410_04356

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators ENNReal NNReal

/-- Positive homogeneity of `reparamGroupLassoPenalty` under nonnegative scalar multiplication. -/
theorem reparamGroupLassoPenalty_smul {q t : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (d : ℕ) (pBlk : Fin t → ℕ)
    (w : Finset (Fin q) → Fin t → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (Θ : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) :
    reparamGroupLassoPenalty J U d pBlk w (c • Θ) =
      c * reparamGroupLassoPenalty J U d pBlk w Θ := by
  simp_rw [reparamGroupLassoPenalty_eq_sum, colBlock_smul, Matrix.mul_smul, norm_smul,
    Real.norm_of_nonneg hc, Finset.mul_sum, mul_left_comm _ c]

private lemma sInf_sq_penalty_eq {q t : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} (hU : ∀ k, IsContrastBasis (U k))
    (d : ℕ) (pBlk : Fin t → ℕ) {w : Finset (Fin q) → Fin t → ℝ}
    (hw : ∀ S ∈ assocSpace q d, ∀ j, 0 < w S j)
    {P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ}
    (hPV : P_V = 1 ∨ P_V = identifiabilityProj (∏ k, J k))
    (Δθ : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) :
    sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
        {Δθ' | P_V * Δθ = P_V * Δθ'}) =
      reparamGroupLassoPenalty J U d pBlk w (P_V * Δθ) ^ 2 := by
  refine IsLeast.csInf_eq ⟨⟨P_V * Δθ,
    show P_V * Δθ = P_V * (P_V * Δθ) by rw [← Matrix.mul_assoc, proj_mul_self hU hPV], rfl⟩, ?_⟩
  rintro _ ⟨Δθ', hEq, rfl⟩
  have hnn : 0 ≤ reparamGroupLassoPenalty J U d pBlk w (P_V * Δθ) := by
    rw [reparamGroupLassoPenalty_eq_sum]
    exact Finset.sum_nonneg fun S _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hw S.1 S.2 j).le (norm_nonneg _)
  refine pow_le_pow_left₀ hnn ?_ 2
  rw [reparamGroupLassoPenalty_eq_sum, reparamGroupLassoPenalty_eq_sum]
  refine Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rcases hPV with rfl | rfl
  · simp only [Set.mem_ofPred_eq, Matrix.one_mul] at hEq ⊢; rw [hEq]
  · by_cases hS : S.1 = ∅
    · have h0 : (interactionBasis J U S.1)ᵀ *
          colBlock pBlk (identifiabilityProj (∏ k, J k) * Δθ) j = 0 := by
        rw [colBlock_mul, ← Matrix.mul_assoc, ← identifiabilityProj_transpose,
          ← Matrix.transpose_mul, hS,
          identifiabilityProj_mul_interactionBasis_empty (fun k ↦ (hU k).pos),
          Matrix.transpose_zero, Matrix.zero_mul]
      rw [h0, norm_zero, mul_zero]; exact mul_nonneg (hw S.1 S.2 j).le (norm_nonneg _)
    · rw [show (interactionBasis J U S.1)ᵀ * colBlock pBlk (identifiabilityProj (∏ k, J k) * Δθ) j
          = (interactionBasis J U S.1)ᵀ * colBlock pBlk Δθ' j by
        rw [hEq, colBlock_mul, ← Matrix.mul_assoc, ← identifiabilityProj_transpose,
          ← Matrix.transpose_mul, identifiabilityProj_mul_interactionBasis_of_ne_empty hU hS]]

private lemma satisfiesRSC_of_truncQuad_lower {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (hn : 0 < n) (ht : 0 < t)
    {pBlk : Fin t → ℕ} (hp : ∀ j, 0 < pBlk j) {w : Finset (Fin q) → Fin t → ℝ}
    (hw : ∀ S ∈ assocSpace q d, ∀ j, 0 < w S j)
    {P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ}
    (hPV : P_V = 1 ∨ P_V = identifiabilityProj (∏ k, J k))
    {loss : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ → ℝ}
    {grad : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ →
      Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ}
    {θDag : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ}
    {α β R C T₀ c_curv : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C)
    (hc_pos : 0 < c_curv) (hc_half : c_curv ≤ 1 / 2) (x : Fin n → Fin (∑ j, pBlk j) → ℝ)
    (hbreg_nn : ∀ Δθ, 0 ≤ bregmanRem loss grad θDag Δθ)
    (hbreg_tq : ∀ Δθ ∈ modelSubspace J U d, 0 < ‖P_V * Δθ‖ → ‖Δθ‖ ≤ R →
      c_curv * ‖P_V * Δθ‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          truncQuad T₀ ‖WithLp.toLp 2 ((‖P_V * Δθ‖⁻¹ • (P_V * Δθ)) *ᵥ x i)‖) ≤
        bregmanRem loss grad θDag Δθ)
    (hconc : ∀ u ∈ modelSubspace J U d, P_V * u = u → ‖u‖ = 1 →
      reparamGroupLassoPenalty J U d pBlk w u ≤
        Real.sqrt ((α / 8) / (((147456 / 2) * β / α ^ 2) * C ^ 2 *
          (((Finset.univ.sup fun g : {S // S ∈ assocSpace q d} × Fin t ↦
            interactionParamCount J g.1.1 * pBlk g.2 : ℕ) : ℝ) / (n : ℝ) +
            Real.log (Fintype.card ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / (n : ℝ)))) →
      α / 4 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, truncQuad T₀ ‖WithLp.toLp 2 (u *ᵥ x i)‖) :
    SatisfiesRSC (n := n) J U d pBlk w P_V loss grad θDag R
      ((147456 / 2) * β / α ^ 2) C (c_curv * α / 2) := by
  rw [satisfiesRSC_iff]; intro G_card m Δθ hΔ hR
  set A : ℝ := (147456 / 2) * β / α ^ 2
  set bMax : ℝ := Real.sqrt ((α / 8) / (A * C ^ 2 * ((m : ℝ) / (n : ℝ) +
    Real.log (G_card : ℝ) / (n : ℝ))))
  have _ : Nonempty ({S // S ∈ assocSpace q d} × Fin t) :=
    ⟨⟨⟨∅, mem_assocSpace.mpr (by simp)⟩, ⟨0, ht⟩⟩⟩
  have hm_pos : 0 < m := lt_of_lt_of_le (by simpa [interactionParamCount_empty] using hp ⟨0, ht⟩)
    (Finset.le_sup (f := fun g : {S // S ∈ assocSpace q d} × Fin t ↦
      interactionParamCount J g.1.1 * pBlk g.2)
      (Finset.mem_univ ⟨⟨∅, mem_assocSpace.mpr (by simp)⟩, ⟨0, ht⟩⟩))
  have hlog_nn : 0 ≤ Real.log (G_card : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hmn_pos : 0 < Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ) := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
  have hs_nn : 0 ≤ sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
      {Δθ' | P_V * Δθ = P_V * Δθ'}) := Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _
  by_cases hr0 : ‖P_V * Δθ‖ = 0
  · have hneg : -(A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
        sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
          {Δθ' | P_V * Δθ = P_V * Δθ'})) ≤ 0 := neg_nonpos.mpr (by positivity)
    rw [hr0]; nlinarith [hbreg_nn Δθ]
  · have hr_pos : 0 < ‖P_V * Δθ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
    let r := ‖P_V * Δθ‖; let u := r⁻¹ • (P_V * Δθ)
    have hu_mem : u ∈ modelSubspace J U d := by
      obtain ⟨B, hB⟩ := mem_modelSubspace.mp (proj_mul_mem_modelSubspace hU hPV hΔ)
      exact mem_modelSubspace.mpr ⟨r⁻¹ • B, by rw [Matrix.mul_smul, hB]⟩
    have hu_proj : P_V * u = u := by rw [Matrix.mul_smul, ← Matrix.mul_assoc, proj_mul_self hU hPV]
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    by_cases hpen : reparamGroupLassoPenalty J U d pBlk w u ≤ bMax
    · have htq := hconc u hu_mem hu_proj hu_norm (by simpa [bMax, A, add_comm] using hpen)
      dsimp only [u, r] at htq
      have h1 : (c_curv * α / 2 / 2) * ‖P_V * Δθ‖ ^ 2 ≤ bregmanRem loss grad θDag Δθ :=
        (le_of_eq (by ring :
            c_curv * α / 2 / 2 * ‖P_V * Δθ‖ ^ 2 = c_curv * ‖P_V * Δθ‖ ^ 2 * (α / 4))).trans
          ((mul_le_mul_of_nonneg_left htq (by positivity)).trans (hbreg_tq Δθ hΔ hr_pos hR))
      have hterm : 0 ≤ A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
          sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
            {Δθ' | P_V * Δθ = P_V * Δθ'}) := by positivity
      linarith
    · push Not at hpen
      rw [sInf_sq_penalty_eq hU d pBlk hw hPV Δθ,
        show P_V * Δθ = r • u by simp [u, r, smul_smul, mul_inv_cancel₀ hr_pos.ne'],
        reparamGroupLassoPenalty_smul J U d pBlk w hr_pos.le u, mul_pow]
      have hpen_eq : A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
          (r ^ 2 * bMax ^ 2) = (α / 8) * r ^ 2 := by
        have hA_ne : A ≠ 0 := by dsimp [A]; positivity
        dsimp [bMax]; rw [Real.sq_sqrt (by positivity), add_comm ((m : ℝ) / (n : ℝ))]
        field_simp [hA_ne]
      have hpen_ge : (α / 8) * r ^ 2 ≤ A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) +
            (m : ℝ) / (n : ℝ)) * (r ^ 2 * reparamGroupLassoPenalty J U d pBlk w u ^ 2) :=
        hpen_eq ▸ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hpen.le 2) (sq_nonneg _)) (by positivity)
      have hcurv_le : c_curv * α / 2 / 2 * r ^ 2 ≤ (α / 8) * r ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [hc_half, hα]) (sq_nonneg r)
      rw [show ‖r • u‖ = r by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm, mul_one]]
      linarith [hbreg_nn Δθ]

/-- High-probability restricted strong convexity for the Poisson regression model under
predictor scaling, bounded log-means, and lower-second / upper-fourth moment bounds. -/
theorem lemma_3_poisson_rsc {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (hn : 0 < n) (ht : 0 < t)
    {pBlk : Fin t → ℕ} (hp : ∀ j, 0 < pBlk j)
    {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ S ∈ assocSpace q d, ∀ j, 0 < w S j)
    {α β R C M : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) (hC : 0 < C) (hM : 0 ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ_X : Measure (Fin (∑ j, pBlk j) → ℝ)} (X : Fin n → Ω → Fin (∑ j, pBlk j) → ℝ)
    (Y : Ω → Fin n → Fin (∏ k, J k) → ℝ)
    (θDag : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, HasLaw (X i) μ_X P)
    (hscale : ∀ ω, HasPredictorScaling (d := d) pBlk w C (fun i ↦ X i ω))
    (hmeanLog : ∀ ω i, HasMeanLogBounded θDag M (X i ω))
    (hmom : ∀ Δθ ∈ modelSubspace J U d, ‖Δθ‖ = 1 →
      α ≤ ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 2 ∂μ_X ∧
        ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 4 ∂μ_X ≤ β) :
    let A : ℝ := (147456 / 2) * β / α ^ 2
    let T₀ : ℝ := Real.sqrt (8 * β / α)
    let kappaPois : ℝ := (Real.exp (-M - R * T₀) * α) / 4
    let c₂ : ℝ := α ^ 4 / (512 * β ^ 2)
    1 - Real.exp (-c₂ * (n : ℝ)) ≤
      P.real {ω | SatisfiesRSC (n := n) J U d pBlk w 1
        (poissonLoss (fun i ↦ X i ω) (Y ω)) (poissonLossGrad (fun i ↦ X i ω) (Y ω))
        θDag R A C kappaPois} := by
  intro A T₀ kappaPois c₂
  obtain ⟨E_bad, hE_meas, hE_prob, hE_good⟩ := rscTruncQuad_concentration_of_moments
    hU hn ht hp hw (Or.inl rfl) hα hβ hC X hindep hident hscale hmom
  have hT₀_nn : 0 ≤ T₀ := Real.sqrt_nonneg _
  have hc_half : Real.exp (-M - R * T₀) / 2 ≤ 1 / 2 := by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -M - R * T₀ ≤ 0)]
  have hE_compl : 1 - Real.exp (-c₂ * (n : ℝ)) ≤ P.real E_badᶜ := calc
    1 - Real.exp (-c₂ * (n : ℝ)) ≤ 1 - P.real E_bad := sub_le_sub_left hE_prob 1
    _ = P.real E_badᶜ := (probReal_compl_eq_one_sub hE_meas).symm
  refine hE_compl.trans (measureReal_mono fun ω hω ↦ ?_)
  rw [show kappaPois = (Real.exp (-M - R * T₀) / 2) * α / 2 by dsimp [kappaPois]; ring]
  refine satisfiesRSC_of_truncQuad_lower hU hn ht hp hw (Or.inl rfl) hα hβ hC (by positivity)
    hc_half (fun i ↦ X i ω) (fun Δθ ↦ ?_) (fun Δθ _ hr0 hrR ↦ ?_) (hE_good ω hω)
  · rw [bregmanRem_poissonLoss]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.exp_pos _).le
        (by linarith [Real.add_one_le_exp ((Δθ *ᵥ X i ω) k)]))
  · rw [Matrix.one_mul] at hr0; rw [bregmanRem_poissonLoss, Matrix.one_mul,
      show Real.exp (-M - R * T₀) / 2 * ‖Δθ‖ ^ 2 *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, truncQuad T₀ ‖WithLp.toLp 2 ((‖Δθ‖⁻¹ • Δθ) *ᵥ X i ω)‖) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (-M - R * T₀) / 2 * ‖Δθ‖ ^ 2 *
          truncQuad T₀ ‖WithLp.toLp 2 ((‖Δθ‖⁻¹ • Δθ) *ᵥ X i ω)‖ by
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (by positivity))
    refine (bregmanUnitPois_ge_truncQuad (η₀ := θDag *ᵥ X i ω) (δ := (‖Δθ‖⁻¹ • Δθ) *ᵥ X i ω)
      hT₀_nn hr0 hrR fun k ↦ (abs_le.mp (hasMeanLogBounded_iff.mp (hmeanLog ω i) k)).1).trans_eq
      ?_
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr0.ne',
        one_mul]

/-- High-probability restricted strong convexity for the multinomial regression model under
predictor scaling, bounded log-means, unit-sum responses, and second/fourth moments. -/
theorem lemma_3_multinomial_rsc {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (hn : 0 < n) (ht : 0 < t)
    {pBlk : Fin t → ℕ} (hp : ∀ j, 0 < pBlk j)
    {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ S ∈ assocSpace q d, ∀ j, 0 < w S j)
    {α β R C M : ℝ} (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) (hC : 0 < C) (hM : 0 ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ_X : Measure (Fin (∑ j, pBlk j) → ℝ)} (X : Fin n → Ω → Fin (∑ j, pBlk j) → ℝ)
    (Y : Ω → Fin n → Fin (∏ k, J k) → ℝ)
    (θDag : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, HasLaw (X i) μ_X P)
    (hscale : ∀ ω, HasPredictorScaling (d := d) pBlk w C (fun i ↦ X i ω))
    (hmeanLog : ∀ ω i, HasMeanLogBounded θDag M (X i ω))
    (hY_sum : ∀ ω i, (∑ k, Y ω i k) = 1)
    (hmom : ∀ Δθ ∈ modelSubspace J U d, ‖Δθ‖ = 1 →
      α ≤ ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 2 ∂μ_X ∧
        ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 4 ∂μ_X ≤ β) :
    let A : ℝ := (147456 / 2) * β / α ^ 2
    let T₀ : ℝ := Real.sqrt (8 * β / α)
    let kappaMult : ℝ := ((∏ k, J k : ℕ) : ℝ)⁻¹ * (Real.exp (-2 * M - 2 * R * T₀) * α) / 4
    let c₂ : ℝ := α ^ 4 / (512 * β ^ 2)
    1 - Real.exp (-c₂ * (n : ℝ)) ≤
      P.real {ω | SatisfiesRSC (n := n) J U d pBlk w (identifiabilityProj (∏ k, J k))
        (multinomialLoss (fun i ↦ X i ω) (Y ω)) (multinomialLossGrad (fun i ↦ X i ω) (Y ω))
        θDag R A C kappaMult} := by
  intro A T₀ kappaMult c₂; let P_V := identifiabilityProj (∏ k, J k)
  obtain ⟨E_bad, hE_meas, hE_prob, hE_good⟩ := rscTruncQuad_concentration_of_moments
    hU hn ht hp hw (Or.inr rfl) hα hβ hC X hindep hident hscale hmom
  have hK_pos : 0 < ∏ k, J k := Finset.prod_pos fun k _ ↦ (hU k).pos
  have hK_ge : (1 : ℝ) ≤ ((∏ k, J k : ℕ) : ℝ) := Nat.one_le_cast.mpr hK_pos
  let c_curv : ℝ := (2 * ((∏ k, J k : ℕ) : ℝ))⁻¹ * Real.exp (-2 * M - 2 * R * T₀)
  have hc_half : c_curv ≤ 1 / 2 := (mul_le_mul
    ((inv_anti₀ (by norm_num) (by linarith)).trans_eq (one_div 2).symm)
    (Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (8 * β / α)]))
    (Real.exp_pos _).le (by norm_num)).trans_eq (mul_one _)
  have hE_compl : 1 - Real.exp (-c₂ * (n : ℝ)) ≤ P.real E_badᶜ := calc
    1 - Real.exp (-c₂ * (n : ℝ)) ≤ 1 - P.real E_bad := sub_le_sub_left hE_prob 1
    _ = P.real E_badᶜ := (probReal_compl_eq_one_sub hE_meas).symm
  refine hE_compl.trans (measureReal_mono fun ω hω ↦ ?_)
  rw [show kappaMult = c_curv * α / 2 by dsimp [kappaMult, c_curv]; ring]
  refine satisfiesRSC_of_truncQuad_lower hU hn ht hp hw (Or.inr rfl) hα hβ hC (by positivity)
    hc_half (fun i ↦ X i ω) (fun Δθ ↦ ?_) (fun Δθ _ hr0 hrR ↦ ?_) (hE_good ω hω)
  · rw [bregmanRem_multinomialLoss]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [hY_sum ω i, one_mul]; simpa only [Matrix.add_mulVec, Pi.add_apply] using
      bregmanUnitMult_nonneg hK_pos (θDag *ᵥ X i ω) (Δθ *ᵥ X i ω)
  · rw [bregmanRem_multinomialLoss]; let r := ‖P_V * Δθ‖
    have hr_le : r ≤ R := (norm_proj_mul_le hU (Or.inr rfl) Δθ).trans hrR
    rw [show c_curv * r ^ 2 *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, truncQuad T₀ ‖WithLp.toLp 2 ((r⁻¹ • (P_V * Δθ)) *ᵥ X i ω)‖) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, c_curv * r ^ 2 *
          truncQuad T₀ ‖WithLp.toLp 2 ((r⁻¹ • (P_V * Δθ)) *ᵥ X i ω)‖ by
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (by positivity))
    rw [hY_sum ω i, one_mul]
    have hunit := bregmanUnitMult_ge_truncQuad hK_pos (η₀ := θDag *ᵥ X i ω)
      (δ := r⁻¹ • (Δθ *ᵥ X i ω)) (T₀ := T₀) hr0 hr_le
      (hasMeanLogBounded_iff.mp (hmeanLog ω i))
    rw [show P_V *ᵥ (r⁻¹ • (Δθ *ᵥ X i ω)) = (r⁻¹ • (P_V * Δθ)) *ᵥ X i ω by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mulVec],
      show ‖identifiabilityProj (∏ k, J k) * Δθ‖ = r from rfl] at hunit
    simp_rw [show ∀ k, (θDag *ᵥ X i ω) k + r * (r⁻¹ • (Δθ *ᵥ X i ω)) k =
        ((θDag + Δθ) *ᵥ X i ω) k from fun k ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec, Pi.add_apply]
        rw [← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul],
      show r • (r⁻¹ • (Δθ *ᵥ X i ω)) = Δθ *ᵥ X i ω by
        rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]] at hunit
    exact hunit

/-- Exact scaling comparison between `kappaMult` and `kappaPois` (`\asymp |\mathbf{J}|^{-1}`
and `kappaPois = O(1)` independent of `J, n, P, m, |G|`). -/
theorem kappaMult_asymp_inv_card_kappaPois {q : ℕ} (J : Fin q → ℕ) {α β R M : ℝ}
    (hα : 0 < α) (_hβ : 0 < β) (hR : 0 < R) (hM : 0 ≤ M) :
    let T₀ : ℝ := Real.sqrt (8 * β / α)
    let kappaPois : ℝ := (Real.exp (-M - R * T₀) * α) / 4
    let kappaMult : ℝ := ((∏ k, J k : ℕ) : ℝ)⁻¹ * (Real.exp (-2 * M - 2 * R * T₀) * α) / 4
    kappaMult = Real.exp (-M - R * T₀) * (((∏ k, J k : ℕ) : ℝ)⁻¹ * kappaPois) ∧
      kappaPois ≤ α / 4 := by
  intro T₀ kappaPois kappaMult; have hT₀ : 0 ≤ T₀ := Real.sqrt_nonneg _
  refine ⟨?_, by have : Real.exp (-M - R * T₀) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
                 dsimp [kappaPois]; nlinarith⟩
  dsimp [kappaMult, kappaPois]
  rw [show -2 * M - 2 * R * T₀ = (-M - R * T₀) + (-M - R * T₀) by ring, Real.exp_add]; ring

end Papers.arxiv_2410_04356
