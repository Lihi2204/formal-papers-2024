module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.GaussianCoordinates
public import Papers.arxiv_2412_19677.SubspaceInjectivity

/-!
# 3-Layer Random Duality Comparison, Concentration, and Typical Injectivity (Theorem 2)

Formalizes the compact domain setup, 3-fold continuum Gordon expectation and lower-tail bounds,
`O(1 / √n)` Gaussian Lipschitz concentration, proportional-regime operator-norm ball coercion,
and the random dual injectivity transfer chain (Theorem 2, `(eq:3layta17)`) for 3-layer ReLU
networks from Mihailo Stojnic, *"Deep ReLU networks -- injectivity capacity upper bounds"*,
`arXiv:2412.19677v1` (Section 3.1.1).

## Source Correspondence

- Continuum Gordon expectation & lower-tail comparison (`integral_fRd3Ball_le_integral_fRp3Ball`,
  `measureReal_fRp3Ball_le_sub_le`): Theorem 2 (`thm:3laythm1`, `(eq:3layta16)`–`(eq:3layta17)`).
- `O(1 / √n)` Lipschitz concentration (`lipschitzWith_fRd3Ball`,
  `measureReal_abs_fRd3Ball_sub_integral_ge_le`): Section 3.1.1 and `(eq:3layta16)`.
- Asymptotic probability transfer & Theorem 2 (`tendsto_measureReal_fRd3Ball_pos`,
  `tendsto_measureReal_fRp3Ball_gt_pos`, `tendsto_measureReal_fRp3_pos_of_ball`,
  `isTypicallyInjectiveByMode_three_of_phi0_3Ball_pos`): Theorem 2 (`thm:3laythm1`,
  `(eq:3layta17)`).
-/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2412_19677

/-! ### Part 1: Compact 3-Layer Domains and Flat Gordon Identities -/

private def outerSet3 (mode : InjectivityMode) (R₁ R₂ R₃ : ℝ) (n m₁ m₂ m₃ : ℕ) :
    Set ((Fin n → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₃ → ℝ)) :=
  {p | euclNorm p.1 = 1 ∧ euclNorm p.2.1 ≤ R₁ * √(n : ℝ) ∧
    euclNorm p.2.2.1 ≤ R₂ * (n : ℝ) ∧ euclNorm p.2.2.2 ≤ R₃ * (n : ℝ) * √(n : ℝ) ∧
    fInj mode n p.2.2.2 < 0}

private def innerSet3 (n m₁ m₂ m₃ : ℕ) :
    Set ((Fin m₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₃ → ℝ)) :=
  {q | euclNorm q.1 = 1 ∧ euclNorm q.2.1 = (√(n : ℝ))⁻¹ ∧ euclNorm q.2.2 = (n : ℝ)⁻¹}

private lemma outer3_compact_nonempty (mode : InjectivityMode) {R₁ R₂ R₃ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) (n m₁ m₂ m₃ : ℕ)
    [NeZero n] [NeZero m₁] [NeZero m₂] [NeZero m₃] :
    CompactSpace ↥(outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃) ∧
      Nonempty ↥(outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃) ∧
      CompactSpace ↥(innerSet3 n m₁ m₂ m₃) ∧ Nonempty ↥(innerSet3 n m₁ m₂ m₃) := by
  have hcomp_out : IsCompact (outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃) := by
    refine ((isCompact_euclNorm_eq n 1).prod ((isCompact_euclNorm_le m₁ _).prod
        ((isCompact_euclNorm_le m₂ _).prod (isCompact_euclNorm_le m₃ _)))).of_isClosed_subset
      ?_ fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
    rw [show outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃ = ({x | euclNorm x = 1} ×ˢ
        ({z | euclNorm z ≤ R₁ * √(n : ℝ)} ×ˢ ({t | euclNorm t ≤ R₂ * (n : ℝ)} ×ˢ
          {t₁ | euclNorm t₁ ≤ R₃ * (n : ℝ) * √(n : ℝ)}))) ∩
        {p | fInj mode n p.2.2.2 < 0} by ext p; simp [outerSet3, and_assoc]]
    exact ((isCompact_euclNorm_eq n 1).isClosed.prod ((isCompact_euclNorm_le m₁ _).isClosed.prod
      ((isCompact_euclNorm_le m₂ _).isClosed.prod (isCompact_euclNorm_le m₃ _).isClosed))).inter
      ((isClosed_setOf_fInj_lt_zero mode n m₃).preimage
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hne_out : (outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃).Nonempty :=
    ⟨((1 : ℝ) • Pi.single 0 1, 0, 0, 0), euclNorm_single_eq zero_le_one,
      by rw [euclNorm_zero]; positivity, by rw [euclNorm_zero]; positivity,
      by rw [euclNorm_zero]; positivity, fInj_zero_lt_zero mode n m₃⟩
  have hcomp_in : IsCompact (innerSet3 n m₁ m₂ m₃) := by
    rw [show innerSet3 n m₁ m₂ m₃ = {y₁ | euclNorm y₁ = 1} ×ˢ
        ({y₂ | euclNorm y₂ = (√(n : ℝ))⁻¹} ×ˢ {y₃ | euclNorm y₃ = (n : ℝ)⁻¹}) from rfl]
    exact (isCompact_euclNorm_eq m₁ 1).prod
      ((isCompact_euclNorm_eq m₂ (√(n : ℝ))⁻¹).prod (isCompact_euclNorm_eq m₃ (n : ℝ)⁻¹))
  have hne_in : (innerSet3 n m₁ m₂ m₃).Nonempty :=
    ⟨((1 : ℝ) • Pi.single 0 1, (√(n : ℝ))⁻¹ • Pi.single 0 1, (n : ℝ)⁻¹ • Pi.single 0 1),
      euclNorm_single_eq zero_le_one, euclNorm_single_eq (by positivity),
      euclNorm_single_eq (by positivity)⟩
  exact ⟨isCompact_iff_compactSpace.mp hcomp_out, hne_out.to_subtype,
    isCompact_iff_compactSpace.mp hcomp_in, hne_in.to_subtype⟩

private lemma phiRp3_primal3OfFlat_eq {n m₁ m₂ m₃ : ℕ}
    (p : (Fin n → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₃ → ℝ))
    (q : (Fin m₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₃ → ℝ)) (g : Primal3Idx n m₁ m₂ m₃ → ℝ) :
    phiRp3 (primal3OfFlat g).1 (primal3OfFlat g).2.1 (primal3OfFlat g).2.2
        p.1 p.2.1 p.2.2.1 p.2.2.2 q.1 q.2.1 q.2.2 =
      (∑ a : Primal3Idx n m₁ m₂ m₃, Sum.elim (layer1PrimalCoeff p.1 q.1)
          (Sum.elim (layerReluPrimalCoeff (reluVec p.2.1) q.2.1)
            (layerReluPrimalCoeff (reluVec p.2.2.1) q.2.2)) a * g a) +
      (-(∑ i : Fin m₁, q.1 i * p.2.1 i) - (∑ j : Fin m₂, q.2.1 j * p.2.2.1 j) -
        (∑ k : Fin m₃, q.2.2 k * p.2.2.2 k)) := by
  rw [phiRp3_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [matrix_inner_eq_sum_prod, matrix_inner_eq_sum_prod, matrix_inner_eq_sum_prod]
  simp only [primal3OfFlat_def, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
    layer1PrimalCoeff_apply, layerReluPrimalCoeff_apply]; ring

private lemma phiRd3_dual3OfFlat_eq {n m₁ m₂ m₃ : ℕ}
    (p : (Fin n → ℝ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₃ → ℝ))
    (q : (Fin m₁ → ℝ) × (Fin m₂ → ℝ) × (Fin m₃ → ℝ)) (h : Dual3Idx n m₁ m₂ m₃ → ℝ) :
    phiRd3 (dual3OfFlat h) p.1 p.2.1 p.2.2.1 p.2.2.2 q.1 q.2.1 q.2.2 =
      (∑ b : Dual3Idx n m₁ m₂ m₃, Sum.elim (layer1DualCoeff p.1 q.1)
          (Sum.elim (layerReluDualCoeff (√(n : ℝ))⁻¹ (reluVec p.2.1) q.2.1)
            (layerReluDualCoeff (n : ℝ)⁻¹ (reluVec p.2.2.1) q.2.2)) b * h b) +
      (-(∑ i : Fin m₁, q.1 i * p.2.1 i) - (∑ j : Fin m₂, q.2.1 j * p.2.2.1 j) -
        (∑ k : Fin m₃, q.2.2 k * p.2.2.2 k)) := by
  rw [phiRd3_def, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [dual3OfFlat_def, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    layer1DualCoeff_def, layerReluDualCoeff_def, reluVec_apply, Finset.mul_sum]
  simp_rw [mul_assoc (euclNorm (reluVec p.2.1)), mul_assoc (√(n : ℝ))⁻¹,
    mul_assoc (euclNorm (reluVec p.2.2.1)), mul_assoc (n : ℝ)⁻¹]; ring

private lemma fRp3Ball_eq_iInf_iSup (mode : InjectivityMode) (R₁ R₂ R₃ : ℝ) {n m₁ m₂ m₃ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (A₃ : Matrix (Fin m₃) (Fin m₂) ℝ) :
    fRp3Ball mode R₁ R₂ R₃ A₁ A₂ A₃ = (√(n : ℝ))⁻¹ *
      (⨅ p : ↥(outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃), ⨆ q : ↥(innerSet3 n m₁ m₂ m₃),
        phiRp3 A₁ A₂ A₃ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 q.1.1 q.1.2.1 q.1.2.2) := by
  rw [fRp3Ball_def]; congr 1
  rw [← sInf_sSup_subtype_eq (outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃) (innerSet3 n m₁ m₂ m₃)
    (fun p q ↦ phiRp3 A₁ A₂ A₃ p.1 p.2.1 p.2.2.1 p.2.2.2 q.1 q.2.1 q.2.2)]
  congr 1; ext v; simp only [Set.mem_ofPred_eq, Prod.exists, outerSet3, innerSet3, and_assoc]

private lemma fRd3Ball_eq_iInf_iSup (mode : InjectivityMode) (R₁ R₂ R₃ : ℝ) {n m₁ m₂ m₃ : ℕ}
    (G : GaussianDual3 n m₁ m₂ m₃) :
    fRd3Ball mode R₁ R₂ R₃ G = (√(n : ℝ))⁻¹ *
      (⨅ p : ↥(outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃), ⨆ q : ↥(innerSet3 n m₁ m₂ m₃),
        phiRd3 G p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 q.1.1 q.1.2.1 q.1.2.2) := by
  rw [fRd3Ball_def]; congr 1
  rw [← sInf_sSup_subtype_eq (outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃) (innerSet3 n m₁ m₂ m₃)
    (fun p q ↦ phiRd3 G p.1 p.2.1 p.2.2.1 p.2.2.2 q.1 q.2.1 q.2.2)]
  congr 1; ext v; simp only [Set.mem_ofPred_eq, Prod.exists, outerSet3, innerSet3, and_assoc]

private lemma gordon_hypotheses_3layer (mode : InjectivityMode) {R₁ R₂ R₃ : ℝ}
    (n m₁ m₂ m₃ : ℕ) :
    let X := ↥(outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃)
    let Y := ↥(innerSet3 n m₁ m₂ m₃)
    let A : X → Y → Primal3Idx n m₁ m₂ m₃ → ℝ := fun p q ↦
      Sum.elim (layer1PrimalCoeff p.1.1 q.1.1)
        (Sum.elim (layerReluPrimalCoeff (reluVec p.1.2.1) q.1.2.1)
          (layerReluPrimalCoeff (reluVec p.1.2.2.1) q.1.2.2))
    let B : X → Y → Dual3Idx n m₁ m₂ m₃ → ℝ := fun p q ↦
      Sum.elim (layer1DualCoeff p.1.1 q.1.1)
        (Sum.elim (layerReluDualCoeff (√(n : ℝ))⁻¹ (reluVec p.1.2.1) q.1.2.1)
          (layerReluDualCoeff (n : ℝ)⁻¹ (reluVec p.1.2.2.1) q.1.2.2))
    let d : X → Y → ℝ := fun p q ↦
      -(∑ i : Fin m₁, q.1.1 i * p.1.2.1 i) - (∑ j : Fin m₂, q.1.2.1 j * p.1.2.2.1 j) -
        (∑ k : Fin m₃, q.1.2.2 k * p.1.2.2.2 k)
    (∀ a, Continuous (Function.uncurry fun p q ↦ A p q a)) ∧
      (∀ b, Continuous (Function.uncurry fun p q ↦ B p q b)) ∧
      Continuous (Function.uncurry d) ∧
      (∀ p : X, ∀ q : Y, ∑ a, A p q a ^ 2 ≤ ∑ b, B p q b ^ 2) ∧
      (∀ p p' : X, ∀ q q' : Y, ∑ a, (A p q a - A p' q' a) ^ 2 ≤ ∑ b, (B p q b - B p' q' b) ^ 2) ∧
      (∀ p : X, ∀ q q' : Y, ∑ b, (B p q b - B p q' b) ^ 2 ≤ ∑ a, (A p q a - A p q' a) ^ 2) := by
  intro X Y A B d
  have hcr1 := continuous_reluVec m₁; have hcn1 := continuous_euclNorm m₁
  have hcr2 := continuous_reluVec m₂; have hcn2 := continuous_euclNorm m₂
  have hp1 : Continuous (fun pq : X × Y ↦ pq.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hp21 : Continuous (fun pq : X × Y ↦ pq.1.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  have hp221 : Continuous (fun pq : X × Y ↦ pq.1.1.2.2.1) :=
    continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
  have hp222 : Continuous (fun pq : X × Y ↦ pq.1.1.2.2.2) :=
    continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
  have hq1 : Continuous (fun pq : X × Y ↦ pq.2.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hq21 : Continuous (fun pq : X × Y ↦ pq.2.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have hq22 : Continuous (fun pq : X × Y ↦ pq.2.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨i, a⟩ | ⟨j, i⟩ | ⟨k, j⟩)
    · simp only [A, Sum.elim_inl, layer1PrimalCoeff_apply]
      exact ((continuous_apply i).comp hq1).mul ((continuous_apply a).comp hp1)
    · simp only [A, Sum.elim_inr, Sum.elim_inl, layerReluPrimalCoeff_apply]
      exact ((continuous_apply j).comp hq21).mul (((continuous_apply i).comp hcr1).comp hp21)
    · simp only [A, Sum.elim_inr, layerReluPrimalCoeff_apply]
      exact ((continuous_apply k).comp hq22).mul (((continuous_apply j).comp hcr2).comp hp221)
  · rintro ((i | a) | (j | i) | (k | j))
    · simp only [B, Sum.elim_inl, layer1DualCoeff_def]
      exact (continuous_apply i).comp hq1
    · simp only [B, Sum.elim_inl, layer1DualCoeff_def]
      exact (continuous_apply a).comp hp1
    · simp only [B, Sum.elim_inr, Sum.elim_inl, layerReluDualCoeff_def]
      exact ((hcn1.comp hcr1).comp hp21).mul ((continuous_apply j).comp hq21)
    · simp only [B, Sum.elim_inr, Sum.elim_inl, layerReluDualCoeff_def]
      exact continuous_const.mul (((continuous_apply i).comp hcr1).comp hp21)
    · simp only [B, Sum.elim_inr, layerReluDualCoeff_def]
      exact ((hcn2.comp hcr2).comp hp221).mul ((continuous_apply k).comp hq22)
    · simp only [B, Sum.elim_inr, layerReluDualCoeff_def]
      exact continuous_const.mul (((continuous_apply j).comp hcr2).comp hp221)
  · have h1 : Continuous (fun pq : X × Y ↦ ∑ i : Fin m₁, pq.2.1.1 i * pq.1.1.2.1 i) :=
      continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp hq1).mul ((continuous_apply i).comp hp21)
    have h2 : Continuous (fun pq : X × Y ↦ ∑ j : Fin m₂, pq.2.1.2.1 j * pq.1.1.2.2.1 j) :=
      continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp hq21).mul ((continuous_apply j).comp hp221)
    have h3 : Continuous (fun pq : X × Y ↦ ∑ k : Fin m₃, pq.2.1.2.2 k * pq.1.1.2.2.2 k) :=
      continuous_finsetSum _ fun k _ ↦
        ((continuous_apply k).comp hq22).mul ((continuous_apply k).comp hp222)
    exact (h1.neg.sub h2).sub h3
  · intro p q; dsimp only [A, B]
    rw [Fintype.sum_sum_type (f := fun a : Primal3Idx n m₁ m₂ m₃ ↦ _),
      Fintype.sum_sum_type (f := fun b : Dual3Idx n m₁ m₂ m₃ ↦ _)]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Fintype.sum_sum_type (f := fun a : (Fin m₂ × Fin m₁) ⊕ (Fin m₃ × Fin m₂) ↦ _),
      Fintype.sum_sum_type (f := fun b : (Fin m₂ ⊕ Fin m₁) ⊕ (Fin m₃ ⊕ Fin m₂) ↦ _)]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [layer1_primal_var_eq p.2.1 q.2.1, layerRelu_primal_var_eq _ q.2.2.1,
      layerRelu_primal_var_eq _ q.2.2.2, layer1_dual_var_eq p.2.1 q.2.1,
      layerRelu_dual_var_eq _ q.2.2.1, layerRelu_dual_var_eq _ q.2.2.2]
    nlinarith [sq_nonneg ((√(n : ℝ))⁻¹ * euclNorm (reluVec p.1.2.1)),
      sq_nonneg ((n : ℝ)⁻¹ * euclNorm (reluVec p.1.2.2.1))]
  · intro p p' q q'; dsimp only [A, B]
    rw [Fintype.sum_sum_type (f := fun a : Primal3Idx n m₁ m₂ m₃ ↦ _),
      Fintype.sum_sum_type (f := fun b : Dual3Idx n m₁ m₂ m₃ ↦ _)]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Fintype.sum_sum_type (f := fun a : (Fin m₂ × Fin m₁) ⊕ (Fin m₃ × Fin m₂) ↦ _),
      Fintype.sum_sum_type (f := fun b : (Fin m₂ ⊕ Fin m₁) ⊕ (Fin m₃ ⊕ Fin m₂) ↦ _)]
    simp only [Sum.elim_inl, Sum.elim_inr]
    linarith [layer1_increment_sub_nonneg p.2.1 p'.2.1 q.2.1 q'.2.1,
      layerRelu_increment_sub_nonneg (reluVec p.1.2.1) (reluVec p'.1.2.1) q.2.2.1 q'.2.2.1,
      layerRelu_increment_sub_nonneg (reluVec p.1.2.2.1) (reluVec p'.1.2.2.1) q.2.2.2 q'.2.2.2]
  · intro p q q'; dsimp only [A, B]
    rw [Fintype.sum_sum_type (f := fun b : Dual3Idx n m₁ m₂ m₃ ↦ _),
      Fintype.sum_sum_type (f := fun a : Primal3Idx n m₁ m₂ m₃ ↦ _)]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Fintype.sum_sum_type (f := fun b : (Fin m₂ ⊕ Fin m₁) ⊕ (Fin m₃ ⊕ Fin m₂) ↦ _),
      Fintype.sum_sum_type (f := fun a : (Fin m₂ × Fin m₁) ⊕ (Fin m₃ × Fin m₂) ↦ _)]
    simp only [Sum.elim_inl, Sum.elim_inr]
    linarith [layer1_increment_sub_eq_zero_of_eq p.2.1 q.2.1 q'.2.1,
      layerRelu_increment_sub_eq_zero_of_eq (reluVec p.1.2.1) q.2.2.1 q'.2.2.1,
      layerRelu_increment_sub_eq_zero_of_eq (reluVec p.1.2.2.1) q.2.2.2 q'.2.2.2]

private lemma gordon_dual3_var_bnd {mode : InjectivityMode} {R₁ R₂ R₃ : ℝ} (n m₁ m₂ m₃ : ℕ)
    (p : ↥(outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃)) (q : ↥(innerSet3 n m₁ m₂ m₃)) :
    ∑ b : Dual3Idx n m₁ m₂ m₃, Sum.elim (layer1DualCoeff p.1.1 q.1.1)
      (Sum.elim (layerReluDualCoeff (√(n : ℝ))⁻¹ (reluVec p.1.2.1) q.1.2.1)
        (layerReluDualCoeff (n : ℝ)⁻¹ (reluVec p.1.2.2.1) q.1.2.2)) b ^ 2 ≤
      2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2 := by
  rw [Fintype.sum_sum_type (f := fun b : Dual3Idx n m₁ m₂ m₃ ↦ _)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fintype.sum_sum_type (f := fun b : (Fin m₂ ⊕ Fin m₁) ⊕ (Fin m₃ ⊕ Fin m₂) ↦ _)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [layer1_dual_var_eq p.2.1 q.2.1,
    layerRelu_dual_var_eq _ q.2.2.1, layerRelu_dual_var_eq _ q.2.2.2]
  linarith [norm_inv_sqrt_sq_mul_le (euclNorm_nonneg _)
      ((euclNorm_reluVec_le_norm p.1.2.1).trans p.2.2.1),
    norm_inv_nat_sq_mul_le (euclNorm_nonneg _)
      ((euclNorm_reluVec_le_norm p.1.2.2.1).trans p.2.2.2.1)]

private lemma gordon_primal3_var_bnd {mode : InjectivityMode} {R₁ R₂ R₃ : ℝ} (n m₁ m₂ m₃ : ℕ)
    (p : ↥(outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃)) (q : ↥(innerSet3 n m₁ m₂ m₃)) :
    ∑ a : Primal3Idx n m₁ m₂ m₃, Sum.elim (layer1PrimalCoeff p.1.1 q.1.1)
      (Sum.elim (layerReluPrimalCoeff (reluVec p.1.2.1) q.1.2.1)
        (layerReluPrimalCoeff (reluVec p.1.2.2.1) q.1.2.2)) a ^ 2 ≤
      1 + R₁ ^ 2 + R₂ ^ 2 := by
  rw [Fintype.sum_sum_type (f := fun a : Primal3Idx n m₁ m₂ m₃ ↦ _)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fintype.sum_sum_type (f := fun a : (Fin m₂ × Fin m₁) ⊕ (Fin m₃ × Fin m₂) ↦ _)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [layer1_primal_var_eq p.2.1 q.2.1,
    layerRelu_primal_var_eq _ q.2.2.1, layerRelu_primal_var_eq _ q.2.2.2]
  linarith [norm_inv_sqrt_sq_mul_le (euclNorm_nonneg _)
      ((euclNorm_reluVec_le_norm p.1.2.1).trans p.2.2.1),
    norm_inv_nat_sq_mul_le (euclNorm_nonneg _)
      ((euclNorm_reluVec_le_norm p.1.2.2.1).trans p.2.2.2.1)]

private lemma fRp3Ball_primal3MeasEquiv_eq (mode : InjectivityMode) (R₁ R₂ R₃ : ℝ)
    {n m₁ m₂ m₃ : ℕ} (g : Primal3Idx n m₁ m₂ m₃ → ℝ) :
    fRp3Ball mode R₁ R₂ R₃ (primal3MeasEquiv n m₁ m₂ m₃ g).1
        (primal3MeasEquiv n m₁ m₂ m₃ g).2.1 (primal3MeasEquiv n m₁ m₂ m₃ g).2.2 =
      (√(n : ℝ))⁻¹ * ⨅ p : ↥(outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃), ⨆ q : ↥(innerSet3 n m₁ m₂ m₃),
        ((∑ a, Sum.elim (layer1PrimalCoeff p.1.1 q.1.1)
            (Sum.elim (layerReluPrimalCoeff (reluVec p.1.2.1) q.1.2.1)
              (layerReluPrimalCoeff (reluVec p.1.2.2.1) q.1.2.2)) a * g a) +
          (-(∑ i, q.1.1 i * p.1.2.1 i) - (∑ j, q.1.2.1 j * p.1.2.2.1 j) -
            ∑ k, q.1.2.2 k * p.1.2.2.2 k)) := by
  rw [primal3MeasEquiv_apply, fRp3Ball_eq_iInf_iSup]; congr 1
  exact iInf_congr fun p ↦ iSup_congr fun q ↦ phiRp3_primal3OfFlat_eq p.1 q.1 g

private lemma fRd3Ball_dual3MeasEquiv_eq (mode : InjectivityMode) (R₁ R₂ R₃ : ℝ)
    {n m₁ m₂ m₃ : ℕ} (h : Dual3Idx n m₁ m₂ m₃ → ℝ) :
    fRd3Ball mode R₁ R₂ R₃ (dual3MeasEquiv n m₁ m₂ m₃ h) =
      (√(n : ℝ))⁻¹ * ⨅ p : ↥(outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃), ⨆ q : ↥(innerSet3 n m₁ m₂ m₃),
        ((∑ b, Sum.elim (layer1DualCoeff p.1.1 q.1.1)
            (Sum.elim (layerReluDualCoeff (√(n : ℝ))⁻¹ (reluVec p.1.2.1) q.1.2.1)
              (layerReluDualCoeff (n : ℝ)⁻¹ (reluVec p.1.2.2.1) q.1.2.2)) b * h b) +
          (-(∑ i, q.1.1 i * p.1.2.1 i) - (∑ j, q.1.2.1 j * p.1.2.2.1 j) -
            ∑ k, q.1.2.2 k * p.1.2.2.2 k)) := by
  rw [dual3MeasEquiv_apply, fRd3Ball_eq_iInf_iSup]; congr 1
  exact iInf_congr fun p ↦ iSup_congr fun q ↦ phiRd3_dual3OfFlat_eq p.1 q.1 h

public section

/-! ### Part 2: 3-Layer Gordon Comparison, Concentration, and Theorem 2 -/

/-- `O(1 / √n)` Euclidean Lipschitz property of `G ↦ fRd3Ball mode R₁ R₂ R₃ G` on flat
`EuclideanSpace ℝ (Dual3Idx n m₁ m₂ m₃)` (`(eq:3layta16)`). -/
theorem lipschitzWith_fRd3Ball (mode : InjectivityMode) {R₁ R₂ R₃ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃)
    (n m₁ m₂ m₃ : ℕ) [NeZero n] [NeZero m₁] [NeZero m₂] [NeZero m₃] :
    LipschitzWith (⟨√(2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2) / √(n : ℝ), by positivity⟩ : ℝ≥0)
      (fun u : EuclideanSpace ℝ (Dual3Idx n m₁ m₂ m₃) ↦
        fRd3Ball mode R₁ R₂ R₃ (dual3OfFlat u.ofLp)) := by
  obtain ⟨_, _, _, _⟩ := outer3_compact_nonempty mode hR₁ hR₂ hR₃ n m₁ m₂ m₃
  obtain ⟨_, _, hdc, _, _, _⟩ :=
    gordon_hypotheses_3layer mode (R₁ := R₁) (R₂ := R₂) (R₃ := R₃) n m₁ m₂ m₃
  have hlip := lipschitzWith_iInf_iSup_linear
    (fun (p : ↥(outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃)) (q : ↥(innerSet3 n m₁ m₂ m₃)) ↦
      Sum.elim (layer1DualCoeff p.1.1 q.1.1)
        (Sum.elim (layerReluDualCoeff (√(n : ℝ))⁻¹ (reluVec p.1.2.1) q.1.2.1)
          (layerReluDualCoeff (n : ℝ)⁻¹ (reluVec p.1.2.2.1) q.1.2.2)))
    (fun p q ↦ -(∑ i : Fin m₁, q.1.1 i * p.1.2.1 i) -
      (∑ j : Fin m₂, q.1.2.1 j * p.1.2.2.1 j) - (∑ k : Fin m₃, q.1.2.2 k * p.1.2.2.2 k))
    hdc (inv_nonneg.mpr (Real.sqrt_nonneg n)) (by positivity) (gordon_dual3_var_bnd n m₁ m₂ m₃)
  have hconst : (⟨(√(n : ℝ))⁻¹ * √(2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2), by positivity⟩ : ℝ≥0) =
      ⟨√(2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2) / √(n : ℝ), by positivity⟩ := by
    ext; simp [div_eq_inv_mul]
  have hfn : (fun u : EuclideanSpace ℝ (Dual3Idx n m₁ m₂ m₃) ↦
      fRd3Ball mode R₁ R₂ R₃ (dual3OfFlat u.ofLp)) = fun u ↦ (√(n : ℝ))⁻¹ *
        ⨅ p : ↥(outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃), ⨆ q : ↥(innerSet3 n m₁ m₂ m₃),
          ((∑ b, Sum.elim (layer1DualCoeff p.1.1 q.1.1)
              (Sum.elim (layerReluDualCoeff (√(n : ℝ))⁻¹ (reluVec p.1.2.1) q.1.2.1)
                (layerReluDualCoeff (n : ℝ)⁻¹ (reluVec p.1.2.2.1) q.1.2.2)) b * u.ofLp b) +
            (-(∑ i, q.1.1 i * p.1.2.1 i) - (∑ j, q.1.2.1 j * p.1.2.2.1 j) -
              ∑ k, q.1.2.2 k * p.1.2.2.2 k)) :=
    funext fun u ↦ by rw [← dual3MeasEquiv_apply u.ofLp, fRd3Ball_dual3MeasEquiv_eq]
  rw [hfn, ← hconst]; exact hlip

/-- Measurability of `G ↦ fRd3Ball mode R₁ R₂ R₃ G`. -/
theorem measurable_fRd3Ball (mode : InjectivityMode) {R₁ R₂ R₃ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃)
    (n m₁ m₂ m₃ : ℕ) [NeZero n] [NeZero m₁] [NeZero m₂] [NeZero m₃] :
    Measurable (fun G : GaussianDual3 n m₁ m₂ m₃ ↦ fRd3Ball mode R₁ R₂ R₃ G) :=
  measurable_of_flat_equiv (dual3MeasEquiv n m₁ m₂ m₃) (by
    rw [show ((fun G : GaussianDual3 n m₁ m₂ m₃ ↦ fRd3Ball mode R₁ R₂ R₃ G) ∘
          ⇑(dual3MeasEquiv n m₁ m₂ m₃)) = fun h ↦ fRd3Ball mode R₁ R₂ R₃ (dual3OfFlat h) from
      funext fun h ↦ congrArg (fRd3Ball mode R₁ R₂ R₃) (dual3MeasEquiv_apply h)]
    exact (lipschitzWith_fRd3Ball mode hR₁ hR₂ hR₃ n m₁ m₂ m₃).continuous.comp
      (PiLp.continuous_toLp 2 _))

/-- Measurability of `(A₁, (A₂, A₃)) ↦ fRp3Ball mode R₁ R₂ R₃ A₁ A₂ A₃`. -/
theorem measurable_fRp3Ball (mode : InjectivityMode) {R₁ R₂ R₃ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃)
    (n m₁ m₂ m₃ : ℕ) [NeZero n] [NeZero m₁] [NeZero m₂] [NeZero m₃] :
    Measurable (fun A : Matrix (Fin m₁) (Fin n) ℝ ×
        (Matrix (Fin m₂) (Fin m₁) ℝ × Matrix (Fin m₃) (Fin m₂) ℝ) ↦
      fRp3Ball mode R₁ R₂ R₃ A.1 A.2.1 A.2.2) := by
  obtain ⟨_, _, _, _⟩ := outer3_compact_nonempty mode hR₁ hR₂ hR₃ n m₁ m₂ m₃
  obtain ⟨_, _, hdc, _, _, _⟩ :=
    gordon_hypotheses_3layer mode (R₁ := R₁) (R₂ := R₂) (R₃ := R₃) n m₁ m₂ m₃
  refine measurable_of_flat_equiv (primal3MeasEquiv n m₁ m₂ m₃) ?_
  have hc := continuous_scaled_iInf_iSup_flat
    (fun (p : ↥(outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃)) (q : ↥(innerSet3 n m₁ m₂ m₃)) ↦
      Sum.elim (layer1PrimalCoeff p.1.1 q.1.1)
        (Sum.elim (layerReluPrimalCoeff (reluVec p.1.2.1) q.1.2.1)
          (layerReluPrimalCoeff (reluVec p.1.2.2.1) q.1.2.2)))
    (fun p q ↦ -(∑ i : Fin m₁, q.1.1 i * p.1.2.1 i) -
      (∑ j : Fin m₂, q.1.2.1 j * p.1.2.2.1 j) - (∑ k : Fin m₃, q.1.2.2 k * p.1.2.2.2 k))
    hdc (inv_nonneg.mpr (Real.sqrt_nonneg n)) (by positivity) (gordon_primal3_var_bnd n m₁ m₂ m₃)
  have hfn : ((fun A : Matrix (Fin m₁) (Fin n) ℝ ×
        (Matrix (Fin m₂) (Fin m₁) ℝ × Matrix (Fin m₃) (Fin m₂) ℝ) ↦
        fRp3Ball mode R₁ R₂ R₃ A.1 A.2.1 A.2.2) ∘ ⇑(primal3MeasEquiv n m₁ m₂ m₃)) =
      fun g : Primal3Idx n m₁ m₂ m₃ → ℝ ↦ (√(n : ℝ))⁻¹ *
        ⨅ p : ↥(outerSet3 mode R₁ R₂ R₃ n m₁ m₂ m₃), ⨆ q : ↥(innerSet3 n m₁ m₂ m₃),
          ((∑ a, Sum.elim (layer1PrimalCoeff p.1.1 q.1.1)
              (Sum.elim (layerReluPrimalCoeff (reluVec p.1.2.1) q.1.2.1)
                (layerReluPrimalCoeff (reluVec p.1.2.2.1) q.1.2.2)) a * g a) +
            (-(∑ i, q.1.1 i * p.1.2.1 i) - (∑ j, q.1.2.1 j * p.1.2.2.1 j) -
              ∑ k, q.1.2.2 k * p.1.2.2.2 k)) :=
    funext fun g ↦ fRp3Ball_primal3MeasEquiv_eq mode R₁ R₂ R₃ g
  rw [hfn]; exact hc

/-- **3-Layer Continuum Gordon Expectation Comparison** (`(eq:3layta16)`–`(eq:3layta17)`):
`𝔼[fRd3Ball] ≤ 𝔼[fRp3Ball]` for all `R₁, R₂, R₃ ≥ 0` and positive dimensions. -/
theorem integral_fRd3Ball_le_integral_fRp3Ball (mode : InjectivityMode) {R₁ R₂ R₃ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃)
    (n m₁ m₂ m₃ : ℕ) [NeZero n] [NeZero m₁] [NeZero m₂] [NeZero m₃] :
    ∫ G, fRd3Ball mode R₁ R₂ R₃ G ∂gaussianDual3Measure n m₁ m₂ m₃ ≤
      ∫ A, fRp3Ball mode R₁ R₂ R₃ A.1 A.2.1 A.2.2
        ∂(stdGaussianMatrix m₁ n).prod
          ((stdGaussianMatrix m₂ m₁).prod (stdGaussianMatrix m₃ m₂)) := by
  obtain ⟨_, _, _, _⟩ := outer3_compact_nonempty mode hR₁ hR₂ hR₃ n m₁ m₂ m₃
  obtain ⟨hAc, hBc, hdc, _, hcross, hrow⟩ :=
    gordon_hypotheses_3layer mode (R₁ := R₁) (R₂ := R₂) (R₃ := R₃) n m₁ m₂ m₃
  exact integral_scaled_le_of_gordon (primal3MeasEquiv n m₁ m₂ m₃) (dual3MeasEquiv n m₁ m₂ m₃)
    (measurePreserving_primal3MeasEquiv n m₁ m₂ m₃) (measurePreserving_dual3MeasEquiv n m₁ m₂ m₃)
    _ _ _ (inv_nonneg.mpr (Real.sqrt_nonneg n)) _ _
    (fRp3Ball_primal3MeasEquiv_eq mode R₁ R₂ R₃) (fRd3Ball_dual3MeasEquiv_eq mode R₁ R₂ R₃)
    hAc hBc hdc hcross hrow

/-- **3-Layer Continuum Gordon Lower-Tail Comparison** (`(eq:3layta16)`–`(eq:3layta17)`):
For any `lam : ℝ` and `0 < ε`,
`ℙ(fRp3Ball ≤ lam - ε) ≤ ε⁻¹ * 𝔼[max 0 (lam - fRd3Ball)]`. -/
theorem measureReal_fRp3Ball_le_sub_le (mode : InjectivityMode) {R₁ R₂ R₃ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃)
    (n m₁ m₂ m₃ : ℕ) [NeZero n] [NeZero m₁] [NeZero m₂] [NeZero m₃]
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ((stdGaussianMatrix m₁ n).prod
        ((stdGaussianMatrix m₂ m₁).prod (stdGaussianMatrix m₃ m₂))).real
        {A | fRp3Ball mode R₁ R₂ R₃ A.1 A.2.1 A.2.2 ≤ lam - ε} ≤
      ε⁻¹ * ∫ G, max 0 (lam - fRd3Ball mode R₁ R₂ R₃ G) ∂gaussianDual3Measure n m₁ m₂ m₃ := by
  obtain ⟨_, _, _, _⟩ := outer3_compact_nonempty mode hR₁ hR₂ hR₃ n m₁ m₂ m₃
  obtain ⟨hAc, hBc, hdc, hdiag, hcross, hrow⟩ :=
    gordon_hypotheses_3layer mode (R₁ := R₁) (R₂ := R₂) (R₃ := R₃) n m₁ m₂ m₃
  have hn_pos : 0 < (√(n : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos n))
  exact measureReal_scaled_le_sub_le_of_gordon
    (primal3MeasEquiv n m₁ m₂ m₃) (dual3MeasEquiv n m₁ m₂ m₃)
    (measurePreserving_primal3MeasEquiv n m₁ m₂ m₃) (measurePreserving_dual3MeasEquiv n m₁ m₂ m₃)
    _ _ _ hn_pos _ _ (fRp3Ball_primal3MeasEquiv_eq mode R₁ R₂ R₃)
    (fRd3Ball_dual3MeasEquiv_eq mode R₁ R₂ R₃)
    (measurable_fRp3Ball mode hR₁ hR₂ hR₃ n m₁ m₂ m₃) lam hε hAc hBc hdc hdiag hcross hrow

/-- **3-Layer Gaussian Lipschitz Concentration** (`(eq:3layta16)`):
`ℙ(|fRd3Ball - 𝔼[fRd3Ball]| ≥ ε) ≤ 2 * exp (- n * ε ^ 2 / (2 * (2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2)))`.
-/
theorem measureReal_abs_fRd3Ball_sub_integral_ge_le (mode : InjectivityMode) {R₁ R₂ R₃ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃)
    (n m₁ m₂ m₃ : ℕ) [NeZero n] [NeZero m₁] [NeZero m₂] [NeZero m₃] {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussianDual3Measure n m₁ m₂ m₃).real
        {G | ε ≤ |fRd3Ball mode R₁ R₂ R₃ G -
          ∫ G', fRd3Ball mode R₁ R₂ R₃ G' ∂gaussianDual3Measure n m₁ m₂ m₃|} ≤
      2 * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * (2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2)))) :=
  measureReal_abs_sub_integral_ge_le_of_flat (dual3MeasEquiv n m₁ m₂ m₃)
    (measurePreserving_dual3MeasEquiv n m₁ m₂ m₃) (NeZero.pos n) (by positivity)
    (fRd3Ball mode R₁ R₂ R₃) (measurable_fRd3Ball mode hR₁ hR₂ hR₃ n m₁ m₂ m₃)
    (by simpa only [dual3MeasEquiv_apply] using
      lipschitzWith_fRd3Ball mode hR₁ hR₂ hR₃ n m₁ m₂ m₃) hε

private lemma eventually_dims4_pos {α₁ α₂ α₃ : ℝ} {m : ℕ → Fin 4 → ℕ}
    (hprop : IsProportionalRegime m ![1, α₁, α₂, α₃]) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα₃ : 0 < α₃) :
    ∀ᶠ n : ℕ in atTop, 0 < m n 0 ∧ 0 < m n 1 ∧ 0 < m n 2 ∧ 0 < m n 3 := by
  obtain ⟨hm0, _, hlim⟩ := (isProportionalRegime_iff m ![1, α₁, α₂, α₃]).mp hprop
  have hpos (i : Fin 4) {c : ℝ} (hc : 0 < c) (hi : Tendsto (fun n ↦ (m n i : ℝ) / (n : ℝ))
      atTop (nhds c)) : ∀ᶠ n : ℕ in atTop, 0 < m n i := by
    filter_upwards [hi.eventually (lt_mem_nhds hc), Filter.eventually_ge_atTop 1] with n hn _
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hn
  filter_upwards [Filter.eventually_ge_atTop 1,
    hpos 1 hα₁ (by simpa using hlim 1), hpos 2 hα₂ (by simpa using hlim 2),
    hpos 3 hα₃ (by simpa using hlim 3)] with n hn h1 h2 h3
  exact ⟨by rw [hm0 n]; exact hn, h1, h2, h3⟩

/-- **Theorem 2, first implication** (`(eq:3layta17)`): `phi0ThreeBall > 0` implies
`ℙ(fRd3Ball > 0) → 1` along `m`. -/
theorem tendsto_measureReal_fRd3Ball_pos (mode : InjectivityMode) {α₁ α₂ α₃ R₁ R₂ R₃ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) {m : ℕ → Fin 4 → ℕ}
    (hprop : IsProportionalRegime m ![1, α₁, α₂, α₃]) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα₃ : 0 < α₃)
    (hconv : ∃ L : ℝ, Tendsto (fun n ↦ ∫ G, fRd3Ball mode R₁ R₂ R₃ G
      ∂gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3)) atTop (nhds L))
    (hphi : 0 < phi0ThreeBall mode R₁ R₂ R₃ m) :
    Tendsto (fun n ↦ (gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3)).real
      {G | 0 < fRd3Ball mode R₁ R₂ R₃ G}) atTop (nhds 1) := by
  classical
  obtain ⟨hm0, _, _⟩ := (isProportionalRegime_iff m ![1, α₁, α₂, α₃]).mp hprop
  have hdims := eventually_dims4_pos hprop hα₁ hα₂ hα₃
  let f : ∀ n, GaussianDual3 (m n 0) (m n 1) (m n 2) (m n 3) → ℝ := fun n G ↦
    if 0 < m n 0 ∧ 0 < m n 1 ∧ 0 < m n 2 ∧ 0 < m n 3 then fRd3Ball mode R₁ R₂ R₃ G else 0
  have hf_m : ∀ n, Measurable (f n) := fun n ↦ by
    by_cases hn : 0 < m n 0 ∧ 0 < m n 1 ∧ 0 < m n 2 ∧ 0 < m n 3
    · have : NeZero (m n 0) := ⟨hn.1.ne'⟩
      have : NeZero (m n 1) := ⟨hn.2.1.ne'⟩
      have : NeZero (m n 2) := ⟨hn.2.2.1.ne'⟩
      have : NeZero (m n 3) := ⟨hn.2.2.2.ne'⟩
      have hfn : f n = fRd3Ball mode R₁ R₂ R₃ := funext fun G ↦ ite_eq_left hn
      rw [hfn]; exact measurable_fRd3Ball mode hR₁ hR₂ hR₃ (m n 0) (m n 1) (m n 2) (m n 3)
    · have hfn : f n = fun _ ↦ 0 := funext fun G ↦ ite_eq_right hn
      rw [hfn]; exact measurable_const
  obtain ⟨L, hL⟩ := hconv
  have hL_f : Tendsto (fun n ↦ ∫ G, f n G
      ∂gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3)) atTop (nhds L) := by
    refine hL.congr' ?_
    filter_upwards [hdims] with n hn
    have hfn : f n = fRd3Ball mode R₁ R₂ R₃ := funext fun G ↦ ite_eq_left hn
    rw [hfn]
  have hphi_eq : phi0ThreeBall mode R₁ R₂ R₃ m =
      limUnder atTop fun n ↦ ∫ G, f n G
        ∂gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3) := by
    rw [phi0_3Ball_def, hL.limUnder_eq, hL_f.limUnder_eq]
  have hprob_f := tendsto_measureReal_pos_of_concentration
    (fun n ↦ gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3)) f hf_m
    (2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2) (phi0ThreeBall mode R₁ R₂ R₃ m) (by positivity) hphi
    ⟨L, hL_f⟩ hphi_eq (by
      filter_upwards [hdims] with n hn
      have : NeZero (m n 0) := ⟨hn.1.ne'⟩
      have : NeZero (m n 1) := ⟨hn.2.1.ne'⟩
      have : NeZero (m n 2) := ⟨hn.2.2.1.ne'⟩
      have : NeZero (m n 3) := ⟨hn.2.2.2.ne'⟩
      have hf_eq : f n = fRd3Ball mode R₁ R₂ R₃ := funext fun G ↦ ite_eq_left hn
      have h1 := measureReal_abs_fRd3Ball_sub_integral_ge_le mode hR₁ hR₂ hR₃
        (m n 0) (m n 1) (m n 2) (m n 3) (ε := phi0ThreeBall mode R₁ R₂ R₃ m / 2) (by positivity)
      have hcast : ((m n 0 : ℝ)) = (n : ℝ) := by rw [hm0 n]
      rw [← hf_eq] at h1
      rwa [hcast] at h1)
  refine hprob_f.congr' ?_
  filter_upwards [hdims] with n hn
  have hfn : f n = fRd3Ball mode R₁ R₂ R₃ := funext fun G ↦ ite_eq_left hn
  rw [hfn]

/-- **Theorem 2, second implication (ball-regularized)** (`(eq:3layta17)`): `phi0ThreeBall > 0`
implies `ℙ(phi0ThreeBall / 4 < fRp3Ball) → 1` along `m`. -/
theorem tendsto_measureReal_fRp3Ball_gt_pos (mode : InjectivityMode) {α₁ α₂ α₃ R₁ R₂ R₃ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) {m : ℕ → Fin 4 → ℕ}
    (hprop : IsProportionalRegime m ![1, α₁, α₂, α₃]) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα₃ : 0 < α₃)
    (hconv : ∃ L : ℝ, Tendsto (fun n ↦ ∫ G, fRd3Ball mode R₁ R₂ R₃ G
      ∂gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3)) atTop (nhds L))
    (hphi : 0 < phi0ThreeBall mode R₁ R₂ R₃ m) :
    Tendsto (fun n ↦ ((stdGaussianMatrix (m n 1) (m n 0)).prod
        ((stdGaussianMatrix (m n 2) (m n 1)).prod (stdGaussianMatrix (m n 3) (m n 2)))).real
      {A | phi0ThreeBall mode R₁ R₂ R₃ m / 4 < fRp3Ball mode R₁ R₂ R₃ A.1 A.2.1 A.2.2})
      atTop (nhds 1) := by
  let φ := phi0ThreeBall mode R₁ R₂ R₃ m
  let V := 2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2
  have hV : 0 < V := by positivity
  obtain ⟨hm0, _, _⟩ := (isProportionalRegime_iff m ![1, α₁, α₂, α₃]).mp hprop
  obtain ⟨L, hL⟩ := hconv
  have hLφ : L = φ := by simpa [φ, phi0_3Ball_def] using hL.limUnder_eq.symm
  have hmean_ev : ∀ᶠ n : ℕ in atTop, φ / 2 + φ / 4 ≤
      ∫ G, fRd3Ball mode R₁ R₂ R₃ G ∂gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3) :=
    ((hLφ ▸ hL).eventually (lt_mem_nhds (by linarith : φ / 2 + φ / 4 < φ))).mono
      fun _ h ↦ h.le
  let a := (φ / 4) ^ 2 / (2 * V)
  have ha : 0 < a := by positivity
  refine tendsto_measureReal_one_of_one_sub_le
    (fun n ↦ (stdGaussianMatrix (m n 1) (m n 0)).prod
      ((stdGaussianMatrix (m n 2) (m n 1)).prod (stdGaussianMatrix (m n 3) (m n 2))))
    (fun n ↦ {A | φ / 4 < fRp3Ball mode R₁ R₂ R₃ A.1 A.2.1 A.2.2})
    (fun n ↦ (V / (φ / 4) ^ 2) * Real.exp (-a * (n : ℝ)))
    (by simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr ha) tendsto_natCast_atTop_atTop)).const_mul (V / (φ / 4) ^ 2)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_dims4_pos hprop hα₁ hα₂ hα₃, hmean_ev]
    with n hn1 hdims hmean
  have : NeZero (m n 0) := ⟨hdims.1.ne'⟩
  have : NeZero (m n 1) := ⟨hdims.2.1.ne'⟩
  have : NeZero (m n 2) := ⟨hdims.2.2.1.ne'⟩
  have : NeZero (m n 3) := ⟨hdims.2.2.2.ne'⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have htail := measureReal_fRp3Ball_le_sub_le mode hR₁ hR₂ hR₃ (m n 0) (m n 1) (m n 2) (m n 3)
    (φ / 2) (by positivity : 0 < φ / 4)
  have hmpD := measurePreserving_dual3MeasEquiv (m n 0) (m n 1) (m n 2) (m n 3)
  have hint_eq : (∫ G, max 0 (φ / 2 - fRd3Ball mode R₁ R₂ R₃ G)
        ∂gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3)) =
      ∫ h, max 0 (φ / 2 - fRd3Ball mode R₁ R₂ R₃ (dual3OfFlat h))
        ∂Measure.pi fun _ : Dual3Idx (m n 0) (m n 1) (m n 2) (m n 3) ↦ gaussianReal 0 1 := by
    rw [← hmpD.integral_comp' (fun G ↦ max 0 (φ / 2 - fRd3Ball mode R₁ R₂ R₃ G))]
    exact integral_congr_ae (ae_of_all _ fun h ↦ by dsimp only; rw [dual3MeasEquiv_apply])
  have hmean_flat : φ / 2 + φ / 4 ≤
      ∫ h, fRd3Ball mode R₁ R₂ R₃ (dual3OfFlat h)
        ∂Measure.pi fun _ : Dual3Idx (m n 0) (m n 1) (m n 2) (m n 3) ↦ gaussianReal 0 1 := by
    have hcomp := hmpD.integral_comp' (fRd3Ball mode R₁ R₂ R₃)
    have hcomp2 : ∫ h, fRd3Ball mode R₁ R₂ R₃ (dual3MeasEquiv (m n 0) (m n 1) (m n 2) (m n 3) h)
        ∂Measure.pi (fun _ : Dual3Idx (m n 0) (m n 1) (m n 2) (m n 3) ↦ gaussianReal 0 1) =
        ∫ h, fRd3Ball mode R₁ R₂ R₃ (dual3OfFlat h)
          ∂Measure.pi (fun _ : Dual3Idx (m n 0) (m n 1) (m n 2) (m n 3) ↦ gaussianReal 0 1) :=
      integral_congr_ae (ae_of_all _ fun h ↦ by dsimp only; rw [dual3MeasEquiv_apply])
    linarith
  have hlip := lipschitzWith_fRd3Ball mode hR₁ hR₂ hR₃ (m n 0) (m n 1) (m n 2) (m n 3)
  have hKpos : (0 : ℝ) <
      (⟨√(2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2) / √(m n 0 : ℝ), by positivity⟩ : ℝ≥0) := by
    change 0 < √(2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2) / √(m n 0 : ℝ)
    exact div_pos (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_pos.mpr (by exact_mod_cast hdims.1))
  have hmgf := integral_max_zero_sub_le_of_lipschitzWith hlip hKpos (by positivity : 0 < φ / 4)
    hmean_flat
  have hKsq : (√(2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2) / √(m n 0 : ℝ)) ^ 2 = V / (n : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by positivity), hm0 n, Real.sq_sqrt hn_pos.le]
  have hexp_eq : -(φ / 4) ^ 2 /
      (2 * (√(2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2) / √(m n 0 : ℝ)) ^ 2) = -a * (n : ℝ) := by
    rw [hKsq]; dsimp [a]; field_simp [hn_pos.ne', hV.ne']
  have hmgf' : (φ / 4)⁻¹ * ∫ G, max 0 (φ / 2 - fRd3Ball mode R₁ R₂ R₃ G)
        ∂gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3) ≤
      (V / (φ / 4) ^ 2) * Real.exp (-a * (n : ℝ)) := by
    rw [hint_eq]
    have hmul := mul_le_mul_of_nonneg_left hmgf (inv_nonneg.mpr (by positivity : 0 ≤ φ / 4))
    have hsimp : (φ / 4)⁻¹ * (((√(2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2) / √(m n 0 : ℝ)) ^ 2 / (φ / 4)) *
          Real.exp (-(φ / 4) ^ 2 /
            (2 * (√(2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2) / √(m n 0 : ℝ)) ^ 2))) =
        ((n : ℝ)⁻¹ * (V / (φ / 4) ^ 2)) * Real.exp (-a * (n : ℝ)) := by
      rw [hexp_eq, hKsq]; field_simp [hn_pos.ne', (show φ / 4 ≠ 0 by positivity)]
    have hn_inv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge
    calc (φ / 4)⁻¹ * ∫ h, max 0 (φ / 2 - fRd3Ball mode R₁ R₂ R₃ (dual3OfFlat h)) ∂_
        ≤ ((n : ℝ)⁻¹ * (V / (φ / 4) ^ 2)) * Real.exp (-a * (n : ℝ)) := hmul.trans_eq hsimp
      _ ≤ (1 * (V / (φ / 4) ^ 2)) * Real.exp (-a * (n : ℝ)) := by gcongr
      _ = (V / (φ / 4) ^ 2) * Real.exp (-a * (n : ℝ)) := by ring
  have hmeas_le : MeasurableSet
      {A : Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ ×
          (Matrix (Fin (m n 2)) (Fin (m n 1)) ℝ × Matrix (Fin (m n 3)) (Fin (m n 2)) ℝ) |
        fRp3Ball mode R₁ R₂ R₃ A.1 A.2.1 A.2.2 ≤ φ / 4} :=
    measurableSet_le (measurable_fRp3Ball mode hR₁ hR₂ hR₃ (m n 0) (m n 1) (m n 2) (m n 3))
      measurable_const
  have hcompl : {A : Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ ×
          (Matrix (Fin (m n 2)) (Fin (m n 1)) ℝ × Matrix (Fin (m n 3)) (Fin (m n 2)) ℝ) |
        fRp3Ball mode R₁ R₂ R₃ A.1 A.2.1 A.2.2 ≤ φ / 4}ᶜ =
      {A | φ / 4 < fRp3Ball mode R₁ R₂ R₃ A.1 A.2.1 A.2.2} := by
    ext A; simp [not_le]
  have hcompl_eq := probReal_compl_eq_one_sub
    (μ := (stdGaussianMatrix (m n 1) (m n 0)).prod
      ((stdGaussianMatrix (m n 2) (m n 1)).prod (stdGaussianMatrix (m n 3) (m n 2)))) hmeas_le
  rw [hcompl] at hcompl_eq
  have hle_tail : ((stdGaussianMatrix (m n 1) (m n 0)).prod
        ((stdGaussianMatrix (m n 2) (m n 1)).prod (stdGaussianMatrix (m n 3) (m n 2)))).real
        {A | fRp3Ball mode R₁ R₂ R₃ A.1 A.2.1 A.2.2 ≤ φ / 4} ≤
      (V / (φ / 4) ^ 2) * Real.exp (-a * (n : ℝ)) := by
    have hrew : φ / 2 - φ / 4 = φ / 4 := by ring
    exact (hrew ▸ htail).trans hmgf'
  linarith

/-- Reusable 3-layer operator-norm ball-to-unconstrained probability bridge: if
`ℙ(c < fRp3Ball mode R₁ R₂ R₃ A₁ A₂ A₃) → 1` with `c > 0`, `2 (√α₁ + 1) < R₁`,
`2 R₁ (√α₂ + √α₁) < R₂`, and `2 R₂ (√α₃ + √α₂) < R₃`, then `ℙ(0 < fRp3 mode A₁ A₂ A₃) → 1`. -/
theorem tendsto_measureReal_fRp3_pos_of_ball (mode : InjectivityMode) {α₁ α₂ α₃ R₁ R₂ R₃ c : ℝ}
    (hc : 0 < c) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hR₁ : 2 * (√α₁ + 1) < R₁) (hR₂ : 2 * R₁ * (√α₂ + √α₁) < R₂)
    (hR₃ : 2 * R₂ * (√α₃ + √α₂) < R₃)
    {m : ℕ → Fin 4 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂, α₃])
    (hball : Tendsto (fun n ↦ ((stdGaussianMatrix (m n 1) (m n 0)).prod
        ((stdGaussianMatrix (m n 2) (m n 1)).prod (stdGaussianMatrix (m n 3) (m n 2)))).real
      {A | c < fRp3Ball mode R₁ R₂ R₃ A.1 A.2.1 A.2.2}) atTop (nhds 1)) :
    Tendsto (fun n ↦ ((stdGaussianMatrix (m n 1) (m n 0)).prod
        ((stdGaussianMatrix (m n 2) (m n 1)).prod (stdGaussianMatrix (m n 3) (m n 2)))).real
      {A | 0 < fRp3 mode A.1 A.2.1 A.2.2}) atTop (nhds 1) := by
  classical
  have hR₁_pos : 0 < R₁ := by nlinarith [Real.sqrt_nonneg α₁]
  have hR₂_pos : 0 < R₂ := by nlinarith [Real.sqrt_nonneg α₂, Real.sqrt_nonneg α₁]
  have hR₃_pos : 0 < R₃ := by nlinarith [Real.sqrt_nonneg α₃, Real.sqrt_nonneg α₂]
  obtain ⟨hm0, _, hlim⟩ := (isProportionalRegime_iff m ![1, α₁, α₂, α₃]).mp hprop
  have hop1 : Tendsto (fun n ↦ (stdGaussianMatrix (m n 1) (m n 0)).real
      {A₁ | ‖A₁.toEuclideanLin.toContinuousLinearMap‖ ≤ (R₁ / 2) * √(n : ℝ)}) atTop (nhds 1) :=
    tendsto_measureReal_opNorm_le (by simpa using hlim 1) (by simpa using hlim 0)
      (by rw [Real.sqrt_one]; linarith)
  have hop2 : Tendsto (fun n ↦ (stdGaussianMatrix (m n 2) (m n 1)).real
      {A₂ | ‖A₂.toEuclideanLin.toContinuousLinearMap‖ ≤ (R₂ / (2 * R₁)) * √(n : ℝ)})
      atTop (nhds 1) :=
    tendsto_measureReal_opNorm_le (by simpa using hlim 2) (by simpa using hlim 1)
      (by rw [lt_div_iff₀ (by positivity : 0 < 2 * R₁)]; linarith)
  have hop3 : Tendsto (fun n ↦ (stdGaussianMatrix (m n 3) (m n 2)).real
      {A₃ | ‖A₃.toEuclideanLin.toContinuousLinearMap‖ ≤ (R₃ / (2 * R₂)) * √(n : ℝ)})
      atTop (nhds 1) :=
    tendsto_measureReal_opNorm_le (by simpa using hlim 3) (by simpa using hlim 2)
      (by rw [lt_div_iff₀ (by positivity : 0 < 2 * R₂)]; linarith)
  let μ := fun n ↦ (stdGaussianMatrix (m n 1) (m n 0)).prod
    ((stdGaussianMatrix (m n 2) (m n 1)).prod (stdGaussianMatrix (m n 3) (m n 2)))
  let S₁ := fun n ↦ ({A₁ : Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ |
    ‖A₁.toEuclideanLin.toContinuousLinearMap‖ ≤ (R₁ / 2) * √(n : ℝ)} ×ˢ
    (Set.univ : Set (Matrix (Fin (m n 2)) (Fin (m n 1)) ℝ ×
      Matrix (Fin (m n 3)) (Fin (m n 2)) ℝ)))
  let S₂ := fun n ↦ ((Set.univ : Set (Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ)) ×ˢ
    ({A₂ : Matrix (Fin (m n 2)) (Fin (m n 1)) ℝ |
      ‖A₂.toEuclideanLin.toContinuousLinearMap‖ ≤ (R₂ / (2 * R₁)) * √(n : ℝ)} ×ˢ
      (Set.univ : Set (Matrix (Fin (m n 3)) (Fin (m n 2)) ℝ))))
  let S₃ := fun n ↦ ((Set.univ : Set (Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ)) ×ˢ
    ((Set.univ : Set (Matrix (Fin (m n 2)) (Fin (m n 1)) ℝ)) ×ˢ
      {A₃ : Matrix (Fin (m n 3)) (Fin (m n 2)) ℝ |
        ‖A₃.toEuclideanLin.toContinuousLinearMap‖ ≤ (R₃ / (2 * R₂)) * √(n : ℝ)}))
  let S₄ := fun n ↦ if 0 < m n 0 ∧ 0 < m n 1 ∧ 0 < m n 2 ∧ 0 < m n 3
    then {A : Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ ×
        (Matrix (Fin (m n 2)) (Fin (m n 1)) ℝ × Matrix (Fin (m n 3)) (Fin (m n 2)) ℝ) |
      c < fRp3Ball mode R₁ R₂ R₃ A.1 A.2.1 A.2.2}
    else Set.univ
  have hS₁_m : ∀ n, MeasurableSet (S₁ n) := fun n ↦
    (measurableSet_opNorm_le _ _ _).prod MeasurableSet.univ
  have hS₂_m : ∀ n, MeasurableSet (S₂ n) := fun n ↦
    MeasurableSet.univ.prod ((measurableSet_opNorm_le _ _ _).prod MeasurableSet.univ)
  have hS₃_m : ∀ n, MeasurableSet (S₃ n) := fun n ↦
    MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_opNorm_le _ _ _))
  have hS₄_m : ∀ n, MeasurableSet (S₄ n) := fun n ↦ by
    by_cases hd : 0 < m n 0 ∧ 0 < m n 1 ∧ 0 < m n 2 ∧ 0 < m n 3
    · have : NeZero (m n 0) := ⟨hd.1.ne'⟩
      have : NeZero (m n 1) := ⟨hd.2.1.ne'⟩
      have : NeZero (m n 2) := ⟨hd.2.2.1.ne'⟩
      have : NeZero (m n 3) := ⟨hd.2.2.2.ne'⟩
      have hS4 : S₄ n = {A | c < fRp3Ball mode R₁ R₂ R₃ A.1 A.2.1 A.2.2} := ite_eq_left hd
      rw [hS4]
      exact measurableSet_lt measurable_const
        (measurable_fRp3Ball mode hR₁_pos.le hR₂_pos.le hR₃_pos.le
          (m n 0) (m n 1) (m n 2) (m n 3))
    · have hS4 : S₄ n = Set.univ := ite_eq_right hd
      rw [hS4]; exact MeasurableSet.univ
  have hS₁_t : Tendsto (fun n ↦ (μ n).real (S₁ n)) atTop (nhds 1) := by
    refine hop1.congr fun n ↦ ?_
    simp only [μ, S₁, Measure.real, Measure.prod_prod, measure_univ, mul_one]
  have hS₂_t : Tendsto (fun n ↦ (μ n).real (S₂ n)) atTop (nhds 1) := by
    refine hop2.congr fun n ↦ ?_
    simp only [μ, S₂, Measure.real, Measure.prod_prod, measure_univ, one_mul, mul_one]
  have hS₃_t : Tendsto (fun n ↦ (μ n).real (S₃ n)) atTop (nhds 1) := by
    refine hop3.congr fun n ↦ ?_
    simp only [μ, S₃, Measure.real, Measure.prod_prod, measure_univ, one_mul]
  have hS₄_t : Tendsto (fun n ↦ (μ n).real (S₄ n)) atTop (nhds 1) := by
    refine hball.congr' ?_
    filter_upwards [eventually_dims4_pos hprop hα₁ hα₂ hα₃] with n hd
    dsimp only [μ, S₄]; rw [ite_eq_left hd]
  have hinter12 : Tendsto (fun n ↦ (μ n).real (S₁ n ∩ S₂ n)) atTop (nhds 1) :=
    tendsto_measureReal_inter_one μ S₁ S₂ hS₁_m hS₂_m hS₁_t hS₂_t
  have hinter123 : Tendsto (fun n ↦ (μ n).real ((S₁ n ∩ S₂ n) ∩ S₃ n)) atTop (nhds 1) :=
    tendsto_measureReal_inter_one μ (fun n ↦ S₁ n ∩ S₂ n) S₃
      (fun n ↦ (hS₁_m n).inter (hS₂_m n)) hS₃_m hinter12 hS₃_t
  have hinter : Tendsto (fun n ↦ (μ n).real (((S₁ n ∩ S₂ n) ∩ S₃ n) ∩ S₄ n)) atTop (nhds 1) :=
    tendsto_measureReal_inter_one μ (fun n ↦ (S₁ n ∩ S₂ n) ∩ S₃ n) S₄
      (fun n ↦ ((hS₁_m n).inter (hS₂_m n)).inter (hS₃_m n)) hS₄_m hinter123 hS₄_t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_dims4_pos hprop hα₁ hα₂ hα₃] with n hd
  have : NeZero (m n 0) := ⟨hd.1.ne'⟩
  have : NeZero (m n 1) := ⟨hd.2.1.ne'⟩
  have : NeZero (m n 2) := ⟨hd.2.2.1.ne'⟩
  have : NeZero (m n 3) := ⟨hd.2.2.2.ne'⟩
  refine measureReal_mono fun A ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ?_
  dsimp only [S₁, S₂, S₃, S₄] at h1 h2 h3 h4 ⊢; rw [ite_eq_left hd] at h4
  simp only [Set.mem_prod, Set.mem_univ, and_true, true_and, Set.mem_ofPred_eq] at h1 h2 h3 h4 ⊢
  have hm0_sqrt : √(n : ℝ) = √(m n 0 : ℝ) := by rw [hm0 n]
  have hA₁ : ∀ x : Fin (m n 0) → ℝ,
      euclNorm (A.1.mulVec x) ≤ (R₁ / 2) * √(m n 0 : ℝ) * euclNorm x := fun x ↦ by
    rw [hm0_sqrt] at h1
    exact (euclNorm_mulVec_le_of_opNorm A.1 x).trans
      (mul_le_mul_of_nonneg_right h1 (euclNorm_nonneg _))
  have hA₂ : ∀ u : Fin (m n 1) → ℝ,
      euclNorm (A.2.1.mulVec u) ≤ (R₂ / (2 * R₁)) * √(m n 0 : ℝ) * euclNorm u := fun u ↦ by
    rw [hm0_sqrt] at h2
    exact (euclNorm_mulVec_le_of_opNorm A.2.1 u).trans
      (mul_le_mul_of_nonneg_right h2 (euclNorm_nonneg _))
  have hA₃ : ∀ w : Fin (m n 2) → ℝ,
      euclNorm (A.2.2.mulVec w) ≤ (R₃ / (2 * R₂)) * √(m n 0 : ℝ) * euclNorm w := fun w ↦ by
    rw [hm0_sqrt] at h3
    exact (euclNorm_mulVec_le_of_opNorm A.2.2 w).trans
      (mul_le_mul_of_nonneg_right h3 (euclNorm_nonneg _))
  have hmin := min_fRp3Ball_le_fRp3 mode hR₁_pos hR₂_pos hR₃_pos A.1 A.2.1 A.2.2 hA₁ hA₂ hA₃
  have hpos_min : 0 < min c (min (R₁ / 2) (min (R₂ / 2) (R₃ / 2))) :=
    lt_min hc (lt_min (half_pos hR₁_pos) (lt_min (half_pos hR₂_pos) (half_pos hR₃_pos)))
  exact lt_of_lt_of_le (lt_of_lt_of_le hpos_min (min_le_min h4.le le_rfl)) hmin

/-- Measurable equivalence splitting a 3-layer weight tuple `W` into `(W 0, (W 1, W 2))` and
preserving `matrixChainMeasure dims (fun _ ↦ 1)`. -/
theorem measurePreserving_three_matrixChainMeasure (dims : Fin 4 → ℕ) :
    MeasurePreserving (fun W : (l : Fin 3) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ ↦
        (W 0, (W 1, W 2)))
      (matrixChainMeasure dims (fun _ ↦ 1))
      ((stdGaussianMatrix (dims 1) (dims 0)).prod
        ((stdGaussianMatrix (dims 2) (dims 1)).prod (stdGaussianMatrix (dims 3) (dims 2)))) := by
  let α : Fin 3 → Type := fun l ↦ Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ
  let μl : (l : Fin 3) → Measure (α l) :=
    fun l ↦ scaledGaussianMatrix (dims l.succ) (dims l.castSucc) 1
  let e : ((l : Fin 3) → α l) ≃ᵐ α 0 × (α 1 × α 2) :=
    { toFun := fun W ↦ (W 0, (W 1, W 2))
      invFun := fun p ↦ Fin.cases p.1 (Fin.cases p.2.1 (Fin.cases p.2.2 fun i ↦ i.elim0))
      left_inv := fun W ↦ funext fun l ↦ by fin_cases l <;> rfl
      right_inv := fun p ↦ Prod.ext rfl (Prod.ext rfl rfl)
      measurable_toFun :=
        (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
      measurable_invFun := by
        refine measurable_pi_iff.mpr fun l ↦ ?_
        fin_cases l
        · exact measurable_fst
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd }
  have hinv : MeasurePreserving e.symm ((μl 0).prod ((μl 1).prod (μl 2))) (Measure.pi μl) := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    have hpre : e.symm ⁻¹' (Set.univ.pi s) = s 0 ×ˢ (s 1 ×ˢ s 2) := by
      ext ⟨A₁, ⟨A₂, A₃⟩⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      dsimp only [e]
      exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩,
        fun ⟨h0, h1, h2⟩ l ↦ by
          fin_cases l
          · exact h0
          · exact h1
          · exact h2⟩
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
      Measure.prod_prod, Fin.prod_univ_three, mul_assoc]
  have h0 : μl 0 = stdGaussianMatrix (dims 1) (dims 0) := by simp [μl, scaledGaussianMatrix_one]
  have h1 : μl 1 = stdGaussianMatrix (dims 2) (dims 1) := by simp [μl, scaledGaussianMatrix_one]
  have h2 : μl 2 = stdGaussianMatrix (dims 3) (dims 2) := by simp [μl, scaledGaussianMatrix_one]
  simpa [matrixChainMeasure_def, μl, h0, h1, h2, e] using hinv.symm e.symm

/-- Measurability of `{A | 0 < fRp3 mode A.1 A.2.1 A.2.2}` for positive dimensions. -/
theorem measurableSet_fRp3_pos (mode : InjectivityMode) (n m₁ m₂ m₃ : ℕ)
    [NeZero n] [NeZero m₁] [NeZero m₂] [NeZero m₃] :
    MeasurableSet {A : Matrix (Fin m₁) (Fin n) ℝ ×
        (Matrix (Fin m₂) (Fin m₁) ℝ × Matrix (Fin m₃) (Fin m₂) ℝ) |
      0 < fRp3 mode A.1 A.2.1 A.2.2} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hle_iff (c : ℝ) (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
      (A₃ : Matrix (Fin m₃) (Fin m₂) ℝ) :
      c ≤ fRp3 mode A₁ A₂ A₃ ↔ ∀ k : ℕ, c ≤ fRp3Ball mode (k : ℝ) (k : ℝ) (k : ℝ) A₁ A₂ A₃ := by
    let S : Set ℝ := {v : ℝ |
      ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
        euclNorm x = 1 ∧ fInj mode n t₁ < 0 ∧
        v = euclNorm (A₁.mulVec x - z) + (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) +
          (n : ℝ)⁻¹ * euclNorm (A₃.mulVec (reluVec t) - t₁)}
    let Sball (k : ℕ) : Set ℝ := {v : ℝ |
      ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
        euclNorm x = 1 ∧ euclNorm z ≤ (k : ℝ) * √(n : ℝ) ∧ euclNorm t ≤ (k : ℝ) * (n : ℝ) ∧
        euclNorm t₁ ≤ (k : ℝ) * (n : ℝ) * √(n : ℝ) ∧ fInj mode n t₁ < 0 ∧
        v = euclNorm (A₁.mulVec x - z) + (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) +
          (n : ℝ)⁻¹ * euclNorm (A₃.mulVec (reluVec t) - t₁)}
    have hSball_ne (k : ℕ) : (Sball k).Nonempty := by
      refine ⟨_, Pi.single 0 1, 0, 0, 0, by simp [euclNorm_def, Pi.single_apply], ?_, ?_, ?_,
        fInj_zero_lt_zero mode n m₃, rfl⟩ <;> rw [euclNorm_zero] <;> positivity
    have hSne : S.Nonempty := by
      obtain ⟨v, x, z, t, t₁, hx, _, _, _, hfi, hv⟩ := hSball_ne 0
      exact ⟨v, x, z, t, t₁, hx, hfi, hv⟩
    have hSbdd : BddBelow S := ⟨0, fun _ ⟨_, _, _, _, _, _, hv⟩ ↦ by
      rw [hv]; exact add_nonneg (add_nonneg (euclNorm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr hsn_pos.le) (euclNorm_nonneg _)))
        (mul_nonneg (inv_nonneg.mpr hn_pos.le) (euclNorm_nonneg _))⟩
    constructor
    · intro hc k
      have hle_inf : sInf S ≤ sInf (Sball k) :=
        csInf_le_csInf hSbdd (hSball_ne k) fun _ ⟨x, z, t, t₁, hx, _, _, _, hfi, hv⟩ ↦
          ⟨x, z, t, t₁, hx, hfi, hv⟩
      rw [fRp3_eq_sInf_norm] at hc
      rw [fRp3Ball_eq_sInf_norm]
      exact hc.trans (mul_le_mul_of_nonneg_left hle_inf (inv_nonneg.mpr hsn_pos.le))
    · intro hall
      rw [fRp3_eq_sInf_norm]
      have hle_sInf : c * √(n : ℝ) ≤ sInf S := by
        refine le_csInf hSne ?_
        rintro v ⟨x, z, t, t₁, hx, hfi, rfl⟩
        obtain ⟨k, hk⟩ := exists_nat_ge (max (euclNorm z / √(n : ℝ))
          (max (euclNorm t / (n : ℝ)) (euclNorm t₁ / ((n : ℝ) * √(n : ℝ)))))
        have hk1 : euclNorm z ≤ (k : ℝ) * √(n : ℝ) :=
          (div_le_iff₀ hsn_pos).mp ((le_max_left _ _).trans hk)
        have hk2 : euclNorm t ≤ (k : ℝ) * (n : ℝ) :=
          (div_le_iff₀ hn_pos).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hk)
        have hk3 : euclNorm t₁ ≤ (k : ℝ) * (n : ℝ) * √(n : ℝ) := by
          have hlt := (div_le_iff₀ (mul_pos hn_pos hsn_pos)).mp
            (((le_max_right _ _).trans (le_max_right _ _)).trans hk)
          linarith
        have hball_k := hall k
        rw [fRp3Ball_eq_sInf_norm] at hball_k
        have hcs : c * √(n : ℝ) ≤ sInf (Sball k) := by
          calc c * √(n : ℝ) ≤ ((√(n : ℝ))⁻¹ * sInf (Sball k)) * √(n : ℝ) :=
                mul_le_mul_of_nonneg_right hball_k hsn_pos.le
            _ = sInf (Sball k) := by field_simp [hsn_pos.ne']
        have hSball_bdd : BddBelow (Sball k) := ⟨0, fun _ ⟨_, _, _, _, _, _, _, _, _, hv⟩ ↦ by
          rw [hv]; exact add_nonneg (add_nonneg (euclNorm_nonneg _)
            (mul_nonneg (inv_nonneg.mpr hsn_pos.le) (euclNorm_nonneg _)))
            (mul_nonneg (inv_nonneg.mpr hn_pos.le) (euclNorm_nonneg _))⟩
        exact hcs.trans (csInf_le hSball_bdd ⟨x, z, t, t₁, hx, hk1, hk2, hk3, hfi, rfl⟩)
      calc c = (√(n : ℝ))⁻¹ * (c * √(n : ℝ)) := by field_simp [hsn_pos.ne']
        _ ≤ (√(n : ℝ))⁻¹ * sInf S :=
            mul_le_mul_of_nonneg_left hle_sInf (inv_nonneg.mpr hsn_pos.le)
  have hset : {A : Matrix (Fin m₁) (Fin n) ℝ ×
        (Matrix (Fin m₂) (Fin m₁) ℝ × Matrix (Fin m₃) (Fin m₂) ℝ) |
        0 < fRp3 mode A.1 A.2.1 A.2.2} =
      ⋃ r : ℕ, ⋂ k : ℕ,
        {A | ((r : ℝ) + 1)⁻¹ ≤ fRp3Ball mode (k : ℝ) (k : ℝ) (k : ℝ) A.1 A.2.1 A.2.2} := by
    ext A; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, ← hle_iff]
    exact ⟨fun h ↦ exists_nat_one_div_lt h |>.imp fun r hr ↦ by simpa [one_div] using hr.le,
      fun ⟨r, hr⟩ ↦ lt_of_lt_of_le (by positivity) hr⟩
  rw [hset]
  exact MeasurableSet.iUnion fun r ↦ MeasurableSet.iInter fun k ↦
    measurableSet_le measurable_const (measurable_fRp3Ball mode (Nat.cast_nonneg k)
      (Nat.cast_nonneg k) (Nat.cast_nonneg k) n m₁ m₂ m₃)

/-- **Theorem 2 (`thm:3laythm1`, `(eq:3layta17)`)**: Under a proportional regime `m` with positive
expansion ratios `α₁, α₂, α₃ > 0`, typically injective 2-layer prefix subnetwork, convergent
ball-regularized random dual expectation `𝔼[fRd3Ball]`, and positive limit `0 < phi0ThreeBall`
for radii `R₁ > 2(√α₁ + 1)`, `R₂ > 2 R₁ (√α₂ + √α₁)`, and `R₃ > 2 R₂ (√α₃ + √α₂)`, the
3-layer Gaussian ReLU network is typically injective in `mode`. -/
theorem isTypicallyInjectiveByMode_three_of_phi0_3Ball_pos (mode : InjectivityMode)
    {α₁ α₂ α₃ R₁ R₂ R₃ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hR₁ : 2 * (√α₁ + 1) < R₁) (hR₂ : 2 * R₁ * (√α₂ + √α₁) < R₂)
    (hR₃ : 2 * R₂ * (√α₃ + √α₂) < R₃)
    {m : ℕ → Fin 4 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂, α₃])
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hconv : ∃ L : ℝ, Tendsto (fun n ↦ ∫ G, fRd3Ball mode R₁ R₂ R₃ G
      ∂gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3)) atTop (nhds L))
    (hphi : 0 < phi0ThreeBall mode R₁ R₂ R₃ m) :
    IsTypicallyInjectiveByMode mode m := by
  have hR₁_nn : 0 ≤ R₁ := by nlinarith [Real.sqrt_nonneg α₁]
  have hR₂_nn : 0 ≤ R₂ := by nlinarith [Real.sqrt_nonneg α₂, Real.sqrt_nonneg α₁]
  have hR₃_nn : 0 ≤ R₃ := by nlinarith [Real.sqrt_nonneg α₃, Real.sqrt_nonneg α₂]
  obtain ⟨hm0, _, _⟩ := (isProportionalRegime_iff m ![1, α₁, α₂, α₃]).mp hprop
  have hball := tendsto_measureReal_fRp3Ball_gt_pos mode hR₁_nn hR₂_nn hR₃_nn hprop
    hα₁ hα₂ hα₃ hconv hphi
  have hprod := tendsto_measureReal_fRp3_pos_of_ball mode
    (by positivity : 0 < phi0ThreeBall mode R₁ R₂ R₃ m / 4)
    hα₁ hα₂ hα₃ hR₁ hR₂ hR₃ hprop hball
  refine isTypicallyInjectiveByMode_three_of_fRp3_pos mode hm0 hPrev (hprod.congr' ?_)
  filter_upwards [eventually_dims4_pos hprop hα₁ hα₂ hα₃] with n hd
  have : NeZero (m n 0) := ⟨hd.1.ne'⟩
  have : NeZero (m n 1) := ⟨hd.2.1.ne'⟩
  have : NeZero (m n 2) := ⟨hd.2.2.1.ne'⟩
  have : NeZero (m n 3) := ⟨hd.2.2.2.ne'⟩
  exact (measurePreserving_three_matrixChainMeasure (m n)).measureReal_preimage
    (measurableSet_fRp3_pos mode (m n 0) (m n 1) (m n 2) (m n 3)).nullMeasurableSet |>.symm

end

end Papers.arxiv_2412_19677
