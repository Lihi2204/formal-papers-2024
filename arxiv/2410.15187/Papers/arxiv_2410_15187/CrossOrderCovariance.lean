module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.CrossOrderExpansion

/-!
# Corollary 1: Cross-Order Asymptotic Covariance (`arXiv:2410.15187v1`)

Proves convergence of the scaled complex cross-covariance
`T * Cov_ℂ(M̂_{g₁}(f_{k₁}), conj M̂_{g₂}(f_{k₂})) → asympCov X P g₁ g₂`
(`tendsto_mul_complexJointCumulant_polyspectralMeanEst`), general cross-order Corollary 1
(`cor1_cross_order_covariance_general`), and `\label{cor:theo1}`
(`cor1_cross_order_covariance`) under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section CrossOrderCovariance

private noncomputable abbrev fGrid (T k : ℕ) : Finset (Fin k → ℝ) :=
  Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T

private noncomputable def crossResSub {k₁ k₂ : ℕ}
    (ν : Finpartition (Finset.univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))))
    (p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ)) : Finset ν.parts := by
  classical
  exact Finset.univ.filter fun B : ν.parts ↦
    ∃ q : ℤ, ∑ e ∈ B.1, crossSignedFreq (fun a ↦ decide (a = 1)) p.1 p.2 e =
      2 * Real.pi * (q : ℝ)

private lemma mem_crossResSub_iff {k₁ k₂ : ℕ}
    (ν : Finpartition (Finset.univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))))
    (p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ)) (B : ν.parts) :
    B ∈ crossResSub ν p ↔
      ∃ q : ℤ, ∑ e ∈ B.1, crossSignedFreq (fun a ↦ decide (a = 1)) p.1 p.2 e =
        2 * Real.pi * (q : ℝ) := by
  classical
  rw [crossResSub, mem_filter]
  simp

private noncomputable def crossMainTerm {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g₁ : (Fin k₁ → ℝ) → ℂ) (g₂ : (Fin k₂ → ℝ) → ℂ)
    (T : ℕ) : ℂ := by
  classical
  exact
    let sgn : Fin 2 → Bool := fun a ↦ decide (a = 1)
    let indecMixed := Finset.univ.filter (@IsMixedTwoRowPartition (k₁ + 1) (k₂ + 1))
    ((2 * Real.pi : ℂ) ^ (k₁ + k₂) / (T : ℂ) ^ (k₁ + k₂ + 1)) *
      ∑ ν ∈ indecMixed, ((T : ℂ) ^ ν.parts.card) *
        ∑ p ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter
          (fun p ↦ (isNonResonantFreq p.1 ∧ isNonResonantFreq p.2) ∧
            crossResSub ν p = Finset.univ),
          g₁ p.1 * conj (g₂ p.2) * ∏ B ∈ ν.parts, polyspectralDensity X P
            (fun i : Fin (B.card - 1) ↦ crossSignedFreq sgn p.1 p.2
              (B.equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1)

private lemma crossResSub_pairToFinpartition_iff {m k₁ k₂ : ℕ}
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    (p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ)) :
    crossResSub (pairToFinpartition hA hB) p = Finset.univ ↔ IsModRowCongruent A B p.1 p.2 := by
  let sgn : Fin 2 → Bool := fun a ↦ decide (a = 1)
  have hrow (j : Fin m) : ∑ e ∈ pairRowBlock A B j, crossSignedFreq sgn p.1 p.2 e =
      (∑ c, (A j c : ℝ) * zeroSumAugment p.1 c) -
        ∑ d, (B j d : ℝ) * zeroSumAugment p.2 d := by
    have hdisj : Disjoint ((rowSupport A j).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((rowSupport B j).map ⟨Sum.inr, Sum.inr_injective⟩) :=
      disjoint_left.mpr fun x h₁ h₂ ↦ by
        obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp h₁
        obtain ⟨d, _, hEq⟩ := Finset.mem_map.mp h₂
        exact Sum.inl_ne_inr hEq.symm
    change ∑ e ∈ (rowSupport A j).map _ ∪ (rowSupport B j).map _,
      crossSignedFreq sgn p.1 p.2 e = _
    rw [sum_union hdisj, sum_map, sum_map]
    have hA_sum : ∑ c ∈ rowSupport A j, zeroSumAugment p.1 c =
        ∑ c, (A j c : ℝ) * zeroSumAugment p.1 c := by
      rw [rowSupport_def, sum_filter]; refine sum_congr rfl fun c _ ↦ ?_
      rcases hA.1 j c with h0 | h1 <;> [simp [h0]; simp [h1]]
    have hB_sum : ∑ d ∈ rowSupport B j, zeroSumAugment p.2 d =
        ∑ d, (B j d : ℝ) * zeroSumAugment p.2 d := by
      rw [rowSupport_def, sum_filter]; refine sum_congr rfl fun d _ ↦ ?_
      rcases hB.1 j d with h0 | h1 <;> [simp [h0]; simp [h1]]
    simp [sgn, sum_neg_distrib, ← sub_eq_add_neg, hA_sum, hB_sum]
  rw [Finset.eq_univ_iff_forall]
  refine ⟨fun h j ↦ ?_, fun hcong S ↦ ?_⟩
  · have hj := (mem_crossResSub_iff _ _ _).mp (h ⟨pairRowBlock A B j,
      by rw [pairToFinpartition_parts]; exact mem_image_of_mem _ (Finset.mem_univ j)⟩)
    obtain ⟨q, hq⟩ := hj
    exact ⟨q, hrow j ▸ hq⟩
  · have hS2 : S.1 ∈ Finset.univ.image (pairRowBlock A B) := pairToFinpartition_parts hA hB ▸ S.2
    obtain ⟨j, _, hj⟩ := mem_image.mp hS2
    obtain ⟨q, hq⟩ := hcong j
    exact (mem_crossResSub_iff _ _ _).mpr ⟨q, by rw [← hj]; exact (hrow j).trans hq⟩

/-- Constrained Fourier-grid Riemann sum approximating `asympCov X P g₁ g₂`. -/
noncomputable def asympCovRiemannSum {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g₁ : (Fin k₁ → ℝ) → ℂ) (g₂ : (Fin k₂ → ℝ) → ℂ)
    (T : ℕ) : ℂ := by
  classical
  exact ∑ m ∈ Finset.Icc 1 (min (k₁ + 1) (k₂ + 1)),
    if _hm : 1 ≤ m then
      (((2 * Real.pi) ^ (m - 1) / (m.factorial : ℝ) : ℝ) : ℂ) *
        ∑ A ∈ validPartitionMatrices m (k₁ + 1), ∑ B ∈ validPartitionMatrices m (k₂ + 1),
          if IsBinaryPartitionMatrix A then
            ((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) *
              ∑ p ∈ ((Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
                  (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T)).filter
                  (fun p ↦ IsModRowCongruent A B p.1 p.2),
                blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)
          else 0
    else 0

theorem asympCovRiemannSum_def {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g₁ : (Fin k₁ → ℝ) → ℂ) (g₂ : (Fin k₂ → ℝ) → ℂ)
    (T : ℕ) :
    asympCovRiemannSum X P g₁ g₂ T = by
      classical
      exact ∑ m ∈ Finset.Icc 1 (min (k₁ + 1) (k₂ + 1)),
        if _hm : 1 ≤ m then
          (((2 * Real.pi) ^ (m - 1) / (m.factorial : ℝ) : ℝ) : ℂ) *
            ∑ A ∈ validPartitionMatrices m (k₁ + 1), ∑ B ∈ validPartitionMatrices m (k₂ + 1),
              if IsBinaryPartitionMatrix A then
                ((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) *
                  ∑ p ∈ ((Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
                      (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T)).filter
                      (fun p ↦ IsModRowCongruent A B p.1 p.2),
                    blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)
              else 0
        else 0 := rfl

private lemma exists_norm_crossMainTerm_sub_asympCovRiemannSum_le {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (hh1 : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hb₂ : IsBoundedOnTorus g₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      ‖crossMainTerm X P g₁ g₂ T - asympCovRiemannSum X P g₁ g₂ T‖ ≤ C / (T : ℝ) := by
  classical
  let sgn : Fin 2 → Bool := fun a ↦ decide (a = 1)
  let indecMixed := Finset.univ.filter (@IsMixedTwoRowPartition (k₁ + 1) (k₂ + 1))
  have hg1_nn : 0 ≤ torusNormSup g₁ := torusNormSup_nonneg g₁
  have hg2_nn : 0 ≤ torusNormSup g₂ := torusNormSup_nonneg g₂
  let covM (m : ℕ) (_hm : 1 ≤ m) (T : ℕ) : ℂ :=
    (((2 * Real.pi) ^ (m - 1) / (m.factorial : ℝ) : ℝ) : ℂ) *
      ∑ A ∈ validPartitionMatrices m (k₁ + 1), ∑ B ∈ validPartitionMatrices m (k₂ + 1),
        if IsBinaryPartitionMatrix A then
          ((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) *
            ∑ p ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter (fun p ↦ IsModRowCongruent A B p.1 p.2),
              blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)
        else 0
  let errM (m : ℕ) (_hm : 1 ≤ m) (T : ℕ) : ℂ :=
    (((2 * Real.pi) ^ (m - 1) / (m.factorial : ℝ) : ℝ) : ℂ) *
      ∑ A ∈ validPartitionMatrices m (k₁ + 1), ∑ B ∈ validPartitionMatrices m (k₂ + 1),
        if IsBinaryPartitionMatrix A then
          ((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) *
            ∑ p ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter (fun p ↦ IsModRowCongruent A B p.1 p.2 ∧
                ¬(isNonResonantFreq p.1 ∧ isNonResonantFreq p.2)),
              blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)
        else 0
  let C_sum : ℝ := ∑ r ∈ Finset.Icc 1 (k₁ + k₂ + 1), cumulantZeroNorm r X P
  have hC_sum : 0 ≤ C_sum := sum_nonneg fun _ _ ↦ cumulantZeroNorm_nonneg _ X P
  let C_m (m : ℕ) : ℝ := ((2 * Real.pi) ^ (m - 1) / (m.factorial : ℝ)) *
    ((validPartitionMatrices m (k₁ + 1)).card : ℝ) *
    ((validPartitionMatrices m (k₂ + 1)).card : ℝ) *
    (2 * Real.pi) ^ (k₁ + 1 - m + k₂) * ((2 ^ k₁ + 2 ^ k₂ : ℕ) : ℝ) *
    (C_sum ^ m * torusNormSup g₁ * torusNormSup g₂)
  have herrM_bd (m : ℕ) (hm : 1 ≤ m) (hmm : m ≤ min (k₁ + 1) (k₂ + 1)) (T : ℕ) (hT : 1 ≤ T) :
      ‖errM m hm T‖ ≤ C_m m * (T : ℝ)⁻¹ := by
    have hm1 : m ≤ k₁ + 1 := hmm.trans (min_le_left _ _)
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hT_pow : (T : ℝ) ^ (k₁ + 1 - m + k₂) =
        (T : ℝ) ^ ((k₁ + 1 - m + k₂) - 1) * (T : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    dsimp only [errM]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <|
      sum_le_sum (g := fun _ ↦ ((validPartitionMatrices m (k₂ + 1)).card : ℝ) *
        ((2 * Real.pi) ^ (k₁ + 1 - m + k₂) * (((2 ^ k₁ + 2 ^ k₂ : ℕ) : ℝ) *
          (C_sum ^ m * torusNormSup g₁ * torusNormSup g₂) * (T : ℝ)⁻¹)))
        fun A _ ↦ (norm_sum_le _ _).trans <| (sum_le_sum fun B hB ↦ ?_).trans_eq
          (by rw [sum_const, nsmul_eq_mul])) (by positivity)).trans_eq ?_
    · split_ifs with hA
      · have hB' := mem_validPartitionMatrices.mp hB
        rw [norm_mul, norm_pow, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_natCast, div_pow]
        have hsum_le : ‖∑ p ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter (fun p ↦ IsModRowCongruent A B p.1
              p.2 ∧ ¬(isNonResonantFreq p.1 ∧ isNonResonantFreq p.2)),
              blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)‖ ≤
            ((2 ^ k₁ + 2 ^ k₂ : ℕ) : ℝ) * (T : ℝ) ^ ((k₁ + 1 - m + k₂) - 1) *
              (C_sum ^ m * torusNormSup g₁ * torusNormSup g₂) := by
          have hcard := card_filter_isModRowCongruent_not_nonResonant hk₁ hk₂ hT hm hA hB'
          refine (norm_sum_le _ _).trans ((sum_le_sum
            (g := fun _ ↦ C_sum ^ m * torusNormSup g₁ * torusNormSup g₂) fun p hp ↦ ?_).trans ?_)
          · obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_filter.mp hp).1
            have hbp2 : (∏ j : Fin m, cumulantZeroNorm ((pairRowBlock A B j).card - 1) X P) ≤
                C_sum ^ m := by
              refine (prod_le_prod₀ (fun _ _ ↦ cumulantZeroNorm_nonneg _ X P)
                  (g := fun _ : Fin m ↦ C_sum) fun j _ ↦ ?_).trans_eq
                (by simp : (∏ _ : Fin m, C_sum) = C_sum ^ m)
              have h2 : 2 ≤ (pairRowBlock A B j).card := by
                obtain ⟨c, hc⟩ := hA.2.1 j; obtain ⟨d, hd⟩ := hB'.2.1 j
                exact (card_pair Sum.inl_ne_inr).symm.trans_le (card_le_card
                  (insert_subset_iff.mpr ⟨inl_mem_pairRowBlock.mpr hc,
                    singleton_subset_iff.mpr (inr_mem_pairRowBlock.mpr hd)⟩))
              have hle := card_le_univ (pairRowBlock A B j)
              simp only [Fintype.card_sum, Fintype.card_fin] at hle
              exact single_le_sum (fun r _ ↦ cumulantZeroNorm_nonneg r X P)
                (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            have h1 := norm_le_torusNormSup hb₁ (mem_torusBox_of_mem_prodGrid hT hp1)
            have h2 : ‖conj (g₂ p.2)‖ ≤ torusNormSup g₂ := by
              simpa using norm_le_torusNormSup hb₂ (mem_torusBox_of_mem_prodGrid hT hp2)
            exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
              (mul_le_mul ((norm_blockPolyspectrumProd_le hh1 A B hA hB' p.1 p.2).trans hbp2)
                h1 (norm_nonneg _) (pow_nonneg hC_sum m)))
              h2 (norm_nonneg _) (mul_nonneg (pow_nonneg hC_sum m) hg1_nn))
          · rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
        rw [hT_pow]; field_simp [hT_pos.ne']
      · rw [norm_zero]; positivity
    · rw [sum_const, nsmul_eq_mul]; dsimp only [C_m]; ring
  have hmain_eq (T : ℕ) (hT : 1 ≤ T) : crossMainTerm X P g₁ g₂ T =
      (∑ m ∈ Finset.Icc 1 (min (k₁ + 1) (k₂ + 1)), if hm : 1 ≤ m then covM m hm T else 0) -
      (∑ m ∈ Finset.Icc 1 (min (k₁ + 1) (k₂ + 1)), if hm : 1 ≤ m then errM m hm T else 0) := by
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    rw [← sum_sub_distrib]
    let Fν (ν : Finpartition (Finset.univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))) : ℂ :=
      ∑ p ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter
        (fun p ↦ (isNonResonantFreq p.1 ∧ isNonResonantFreq p.2) ∧ crossResSub ν p = Finset.univ),
        g₁ p.1 * conj (g₂ p.2) * ∏ B ∈ ν.parts, polyspectralDensity X P
          (fun i : Fin (B.card - 1) ↦ crossSignedFreq sgn p.1 p.2
            (B.equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1)
    have hfib : crossMainTerm X P g₁ g₂ T =
        ∑ m ∈ Finset.Icc 1 (min (k₁ + 1) (k₂ + 1)),
          ((2 * Real.pi : ℂ) ^ (k₁ + k₂) / (T : ℂ) ^ (k₁ + k₂ + 1)) * ((T : ℂ) ^ m *
            ∑ ν ∈ indecMixed.filter (fun ν ↦ ν.parts.card = m), Fν ν) := by
      have hcm_unfold : crossMainTerm X P g₁ g₂ T =
          ((2 * Real.pi : ℂ) ^ (k₁ + k₂) / (T : ℂ) ^ (k₁ + k₂ + 1)) *
            ∑ ν ∈ indecMixed, (T : ℂ) ^ ν.parts.card * Fν ν := by
        dsimp only [crossMainTerm]
      have hfib0 := sum_fiberwise_of_maps_to (s := indecMixed)
        (t := Finset.Icc 1 (min (k₁ + 1) (k₂ + 1))) (g := fun ν ↦ ν.parts.card)
        (fun ν hν ↦ Finset.mem_Icc.mpr
          ⟨(card_parts_le_min_of_isMixedTwoRowPartition (mem_filter.mp hν).2).1,
           (card_parts_le_min_of_isMixedTwoRowPartition (mem_filter.mp hν).2).2.1⟩)
        (fun ν ↦ (T : ℂ) ^ ν.parts.card * Fν ν)
      rw [hcm_unfold, ← hfib0, mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      have hm_eq : (∑ ν ∈ indecMixed with ν.parts.card = m, (T : ℂ) ^ ν.parts.card * Fν ν) =
          (T : ℂ) ^ m * ∑ ν ∈ indecMixed.filter (fun ν ↦ ν.parts.card = m), Fν ν := by
        rw [mul_sum]
        exact sum_congr (by ext ν; simp only [mem_filter]) fun ν hν ↦ by rw [(mem_filter.mp hν).2]
      rw [hm_eq]
    rw [hfib]
    refine sum_congr (by ext m; simp only [Finset.mem_Icc]) fun m hmI ↦ ?_
    obtain ⟨hm1, hmm⟩ := Finset.mem_Icc.mp hmI
    have hm_k1 : m ≤ k₁ + 1 := hmm.trans (min_le_left _ _)
    simp only [hm1, ↓reduceDIte]
    have hfac := sum_validPartitionMatrices_eq_factorial_mul_sum_mixed
      (n₁ := k₁ + 1) (n₂ := k₂ + 1) (m := m) Fν
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
    have hsum_mixed : (∑ ν ∈ indecMixed.filter (fun ν ↦ ν.parts.card = m), Fν ν) =
        (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ q ∈ (validPartitionMatrices m (k₁ + 1) ×ˢ validPartitionMatrices m (k₂ + 1)).attach,
            Fν (pairToFinpartition (mem_validPartitionMatrices.mp (mem_product.mp q.2).1)
              (mem_validPartitionMatrices.mp (mem_product.mp q.2).2)) := by
      rw [hfac, nsmul_eq_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hm_ne, Complex.ofReal_one, one_mul]
    rw [hsum_mixed]
    have hFν_eq (A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ)
        (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B) :
        Fν (pairToFinpartition hA hB) =
          (∑ p ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter (fun p ↦ IsModRowCongruent A B p.1 p.2),
            blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)) -
          ∑ p ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter (fun p ↦ IsModRowCongruent A B p.1 p.2 ∧
              ¬(isNonResonantFreq p.1 ∧ isNonResonantFreq p.2)),
            blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2) := by
      let G0 := (fGrid T k₁ ×ˢ fGrid T k₂).filter (fun p ↦ IsModRowCongruent A B p.1 p.2)
      have hG_iff (p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ)) :
          crossResSub (pairToFinpartition hA hB) p = Finset.univ ↔ IsModRowCongruent A B p.1 p.2 :=
        crossResSub_pairToFinpartition_iff hA hB p
      have hF_congr (p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ)) :
          (∏ S ∈ (pairToFinpartition hA hB).parts, polyspectralDensity X P
            (fun i : Fin (S.card - 1) ↦ crossSignedFreq sgn p.1 p.2
              (S.equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1)) =
          blockPolyspectrumProd X P A B p.1 p.2 := by
        rw [pairToFinpartition_parts, prod_image (fun j₁ _ j₂ _ h ↦ pairRowBlock_inj' hA B h),
          blockPolyspectrumProd_def]
        refine prod_congr rfl fun j _ ↦ congrArg (polyspectralDensity X P) (funext fun i ↦ ?_)
        rw [blockFreqVec_def]
        rcases h : ((pairRowBlock A B j).equivFin.symm
            ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 with c | d <;> simp [h, sgn]
      have hfilt_eq : (fGrid T k₁ ×ˢ fGrid T k₂).filter
            (fun p ↦ (isNonResonantFreq p.1 ∧ isNonResonantFreq p.2) ∧
              crossResSub (pairToFinpartition hA hB) p = Finset.univ) =
          G0.filter (fun p ↦ isNonResonantFreq p.1 ∧ isNonResonantFreq p.2) := by
        ext p; dsimp only [G0]; simp only [mem_filter, hG_iff]
        exact ⟨fun ⟨hp, hnr, hcr⟩ ↦ ⟨⟨hp, hcr⟩, hnr⟩, fun ⟨⟨hp, hcr⟩, hnr⟩ ↦ ⟨hp, hnr, hcr⟩⟩
      have hfilt_not_eq : (fGrid T k₁ ×ˢ fGrid T k₂).filter
            (fun p ↦ IsModRowCongruent A B p.1 p.2 ∧
              ¬(isNonResonantFreq p.1 ∧ isNonResonantFreq p.2)) =
          G0.filter (fun p ↦ ¬(isNonResonantFreq p.1 ∧ isNonResonantFreq p.2)) := by
        ext p; dsimp only [G0]; simp only [mem_filter]
        exact ⟨fun ⟨hp, hcr, hnr⟩ ↦ ⟨⟨hp, hcr⟩, hnr⟩, fun ⟨⟨hp, hcr⟩, hnr⟩ ↦ ⟨hp, hcr, hnr⟩⟩
      have hcongr_sum : Fν (pairToFinpartition hA hB) =
          ∑ p ∈ G0.filter (fun p ↦ isNonResonantFreq p.1 ∧ isNonResonantFreq p.2),
            blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2) := by
        dsimp only [Fν]; rw [hfilt_eq]
        exact sum_congr rfl fun p _ ↦ by rw [hF_congr p]; ring
      rw [hcongr_sum, hfilt_not_eq, eq_sub_iff_add_eq,
        sum_filter_add_sum_filter_not G0 (fun p ↦ isNonResonantFreq p.1 ∧ isNonResonantFreq p.2)]
    let G (A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ) : ℂ :=
      if hA : IsBinaryPartitionMatrix A then
        if hB : IsBinaryPartitionMatrix B then Fν (pairToFinpartition hA hB) else 0
      else 0
    have hsum_G :
        (∑ q ∈ (validPartitionMatrices m (k₁ + 1) ×ˢ validPartitionMatrices m (k₂ + 1)).attach,
          Fν (pairToFinpartition (mem_validPartitionMatrices.mp (mem_product.mp q.2).1)
            (mem_validPartitionMatrices.mp (mem_product.mp q.2).2))) =
        ∑ A ∈ validPartitionMatrices m (k₁ + 1),
        ∑ B ∈ validPartitionMatrices m (k₂ + 1), G A B := by
      have h1 :
          (∑ q ∈ (validPartitionMatrices m (k₁ + 1) ×ˢ
              validPartitionMatrices m (k₂ + 1)).attach,
            Fν (pairToFinpartition (mem_validPartitionMatrices.mp (mem_product.mp q.2).1)
              (mem_validPartitionMatrices.mp (mem_product.mp q.2).2))) =
          ∑ q ∈ (validPartitionMatrices m (k₁ + 1) ×ˢ
              validPartitionMatrices m (k₂ + 1)).attach, G q.1.1 q.1.2 := by
        refine sum_congr rfl fun q _ ↦ ?_
        have hA := mem_validPartitionMatrices.mp (mem_product.mp q.2).1
        have hB := mem_validPartitionMatrices.mp (mem_product.mp q.2).2
        simp only [G, hA, hB, ↓reduceDIte]
      rw [h1, sum_attach (validPartitionMatrices m (k₁ + 1) ×ˢ
        validPartitionMatrices m (k₂ + 1)) (fun p ↦ G p.1 p.2), sum_product]
    dsimp only [covM, errM]
    have hfactor : ((2 * Real.pi : ℂ) ^ (k₁ + k₂) / (T : ℂ) ^ (k₁ + k₂ + 1)) *
          ((T : ℂ) ^ m * ((((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ A ∈ validPartitionMatrices m (k₁ + 1),
            ∑ B ∈ validPartitionMatrices m (k₂ + 1), G A B)) =
        (((2 * Real.pi) ^ (m - 1) / (m.factorial : ℝ) : ℝ) : ℂ) *
          ∑ A ∈ validPartitionMatrices m (k₁ + 1),
          ∑ B ∈ validPartitionMatrices m (k₂ + 1),
            ((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) * G A B := by
      rw [← mul_assoc ((2 * Real.pi : ℂ) ^ _ / _) ((T : ℂ) ^ m),
        two_pi_real_mul_pow_eq k₁ k₂ m T hm1 hm_k1 hT_pos]
      simp only [← mul_assoc]
      rw [mul_assoc _ (((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ)),
        mul_comm (((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ)), ← mul_assoc,
        ← ofReal_mul, div_eq_mul_inv, mul_assoc, mul_sum]
      exact congrArg _ (sum_congr rfl fun _ _ ↦ by rw [mul_sum])
    rw [← mul_sub, hsum_G, hfactor, ← sum_sub_distrib]
    congr 1; refine sum_congr rfl fun A hA ↦ ?_
    have hAb := mem_validPartitionMatrices.mp hA
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun B hB ↦ ?_
    have hBb := mem_validPartitionMatrices.mp hB
    simp only [G, hAb, hBb, ↓reduceIte, ↓reduceDIte, hFν_eq A B hAb hBb]; ring
  refine ⟨∑ m ∈ Finset.Icc 1 (min (k₁ + 1) (k₂ + 1)), C_m m,
    sum_nonneg fun m _ ↦ by dsimp only [C_m]; positivity, fun T hT ↦ ?_⟩
  have hsub : crossMainTerm X P g₁ g₂ T - asympCovRiemannSum X P g₁ g₂ T =
      -(∑ m ∈ Finset.Icc 1 (min (k₁ + 1) (k₂ + 1)), if hm : 1 ≤ m then errM m hm T else 0) := by
    rw [hmain_eq T hT]; simp only [asympCovRiemannSum, covM]; ring
  rw [hsub, norm_neg, div_eq_mul_inv, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hmI ↦ ?_)
  obtain ⟨hm1, hmm⟩ := Finset.mem_Icc.mp hmI
  simp only [hm1, ↓reduceDIte]
  exact herrM_bd m hm1 hmm T hT

/-- Quantitative `O(T⁻¹)` bound between `T * Cov_ℂ(M̂_{g₁}(f_{k₁}), conj M̂_{g₂}(f_{k₂}))` and
the constrained Fourier-grid Riemann sum `asympCovRiemannSum X P g₁ g₂ T`. -/
theorem exists_norm_mul_complexJointCumulant_sub_asympCovRiemannSum_le {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P)
    (hX : IsMomentStationaryUpTo (k₁ + k₂ + 2) X P)
    (hh : ∀ r : ℕ, 2 ≤ r → r ≤ k₁ + k₂ + 2 → HasAssumptionA r X P)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hb₂ : IsBoundedOnTorus g₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      ‖(T : ℂ) * complexJointCumulant Finset.univ
          ![polyspectralMeanEst T X g₁, fun ω ↦ conj (polyspectralMeanEst T X g₂ ω)] P -
        asympCovRiemannSum X P g₁ g₂ T‖ ≤ C / (T : ℝ) := by
  classical
  let sgn : Fin 2 → Bool := fun a ↦ decide (a = 1)
  let indec : Finset (Finpartition (Finset.univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))) :=
    Finset.univ.filter (IsIndecomposablePartition
      (twoRowFinpartition (Nat.succ_pos k₁) (Nat.succ_pos k₂)))
  let indecGE2 := indec.filter fun ν ↦ ∀ B ∈ ν.parts, 2 ≤ B.card
  let indecMixed := Finset.univ.filter (@IsMixedTwoRowPartition (k₁ + 1) (k₂ + 1))
  let hh1 : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P := fun r hr₁ hr₂ ↦
    (hasAssumptionA_succ_iff r X P).mp (hh (r + 1) (by omega) (by omega))
  let kBlk (T : ℕ) (p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ))
      (B : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))) : ℂ :=
    complexJointCumulant B (fun e ↦ sampleDFT T X (crossSignedFreq sgn p.1 p.2 e)) P
  let wProd (p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ)) : ℂ :=
    g₁ p.1 * conj (g₂ p.2) * ((nonResonantIndicator p.1 * nonResonantIndicator p.2 : ℝ) : ℂ)
  have hg1_nn : 0 ≤ torusNormSup g₁ := torusNormSup_nonneg g₁
  have hg2_nn : 0 ≤ torusNormSup g₂ := torusNormSup_nonneg g₂
  have hwProd_le {T : ℕ} (hT : 1 ≤ T) {p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ)}
      (hp : p ∈ fGrid T k₁ ×ˢ fGrid T k₂) :
      ‖wProd p‖ ≤ torusNormSup g₁ * torusNormSup g₂ := by
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    have h1 := norm_le_torusNormSup hb₁ (mem_torusBox_of_mem_prodGrid hT hp1)
    have h2 : ‖conj (g₂ p.2)‖ ≤ torusNormSup g₂ := by
      simpa using norm_le_torusNormSup hb₂ (mem_torusBox_of_mem_prodGrid hT hp2)
    have hnr1 : ‖(nonResonantIndicator p.1 : ℝ)‖ ≤ 1 := by
      by_cases h : isNonResonantFreq p.1 <;> simp [h]
    have hnr2 : ‖(nonResonantIndicator p.2 : ℝ)‖ ≤ 1 := by
      by_cases h : isNonResonantFreq p.2 <;> simp [h]
    dsimp only [wProd]; rw [norm_mul, norm_mul, Complex.norm_real, norm_mul]
    exact (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hg1_nn)
      ((mul_le_mul hnr1 hnr2 (norm_nonneg _) zero_le_one).trans_eq (mul_one _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hg1_nn hg2_nn)).trans_eq (mul_one _)
  let bProd (ν : Finpartition (Finset.univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))) : ℝ :=
    ∏ B ∈ ν.parts, blockCumulantNorm B.card X P
  have hbProd ν : 0 ≤ bProd ν := prod_nonneg fun B _ ↦ blockCumulantNorm_nonneg B.card X P
  obtain ⟨C_main, hC_main, hmain_bd⟩ :=
    exists_norm_crossMainTerm_sub_asympCovRiemannSum_le hk₁ hk₂ X P hh1 hb₁ hb₂
  let gSup : ℝ := torusNormSup g₁ * torusNormSup g₂
  have hgSup : 0 ≤ gSup := mul_nonneg hg1_nn hg2_nn
  let C_rem : ℝ := (2 * Real.pi) ^ (k₁ + k₂) * gSup *
    (∑ ν ∈ indecGE2, (2 : ℝ) ^ ν.parts.card * bProd ν +
     ∑ ν ∈ indecMixed, (ν.parts.card : ℝ) *
       (max 1 (∑ B ∈ ν.parts, blockCumulantNorm B.card X P)) ^ ν.parts.card)
  have hC_rem_nn : 0 ≤ C_rem := mul_nonneg (mul_nonneg (by positivity) hgSup)
    (add_nonneg (sum_nonneg fun ν _ ↦ mul_nonneg (by positivity) (hbProd ν))
      (sum_nonneg fun ν _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)))
  have hdiff_bd (T : ℕ) (hT : 1 ≤ T) :
      ‖(T : ℂ) * complexJointCumulant Finset.univ
          ![polyspectralMeanEst T X g₁, fun ω ↦ conj (polyspectralMeanEst T X g₂ ω)] P -
        crossMainTerm X P g₁ g₂ T‖ ≤ C_rem * (T : ℝ)⁻¹ := by
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    rw [mul_complexJointCumulant_polyspectralMeanEst_eq_sum hT hmean hX g₁ g₂]
    let G_nr := (fGrid T k₁ ×ˢ fGrid T k₂).filter
      (fun p ↦ isNonResonantFreq p.1 ∧ isNonResonantFreq p.2)
    have hsplit_main :
        (∑ ν ∈ indecGE2, ∑ p ∈ G_nr, wProd p * ∏ B ∈ ν.parts, kBlk T p B) -
          (∑ ν ∈ indecMixed, ((T : ℂ) ^ ν.parts.card) *
            ∑ p ∈ G_nr.filter (fun p ↦ crossResSub ν p = Finset.univ),
              g₁ p.1 * conj (g₂ p.2) * ∏ B ∈ ν.parts, polyspectralDensity X P
                (fun i : Fin (B.card - 1) ↦ crossSignedFreq sgn p.1 p.2
                  (B.equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1)) =
        (∑ ν ∈ indecGE2, ∑ S ∈ (Finset.univ : Finset (Finset ν.parts)).erase Finset.univ,
          ∑ p ∈ G_nr.filter (fun p ↦ crossResSub ν p = S), wProd p * ∏ B ∈ ν.parts, kBlk T p B) +
        (∑ ν ∈ indecMixed, ∑ p ∈ G_nr.filter (fun p ↦ crossResSub ν p = Finset.univ),
          g₁ p.1 * conj (g₂ p.2) * (∏ B ∈ ν.parts, kBlk T p B - (T : ℂ) ^ ν.parts.card *
            ∏ B ∈ ν.parts, polyspectralDensity X P
              (fun i : Fin (B.card - 1) ↦ crossSignedFreq sgn p.1 p.2
                (B.equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1))) := by
      have hG_fib (ν : Finpartition (Finset.univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))) :
          (∑ p ∈ G_nr, wProd p * ∏ B ∈ ν.parts, kBlk T p B) =
            (∑ S ∈ (Finset.univ : Finset (Finset ν.parts)).erase Finset.univ,
              ∑ p ∈ G_nr.filter (fun p ↦ crossResSub ν p = S),
                wProd p * ∏ B ∈ ν.parts, kBlk T p B) +
            ∑ p ∈ G_nr.filter (fun p ↦ crossResSub ν p = Finset.univ),
              wProd p * ∏ B ∈ ν.parts, kBlk T p B := by
        rw [← sum_fiberwise_of_maps_to (g := crossResSub ν)
            (t := (Finset.univ : Finset (Finset ν.parts))) (fun _ _ ↦ Finset.mem_univ _),
          ← sum_erase_add (Finset.univ : Finset (Finset ν.parts)) _ (Finset.mem_univ _)]
      simp_rw [hG_fib, sum_add_distrib]
      have hind_mix : ∀ ν ∈ indecGE2, ¬ IsMixedTwoRowPartition ν →
          G_nr.filter (fun p ↦ crossResSub ν p = Finset.univ) = ∅ := fun ν hν hn ↦
        (crossResonantGrid_univ_dichotomy hT sgn (mem_filter.mp (mem_filter.mp hν).1).2
          (G_nr.filter (fun p ↦ crossResSub ν p = Finset.univ))
          ((filter_subset _ _).trans (filter_subset _ _))
          (fun p hp ↦ (mem_filter.mp (mem_filter.mp hp).1).2)
          fun p hp B hB ↦ (mem_crossResSub_iff ν p ⟨B, hB⟩).mp
            ((mem_filter.mp hp).2.symm ▸ Finset.mem_univ (⟨B, hB⟩ : ν.parts))).1 hn
      have hmixed_sub : indecMixed ⊆ indecGE2 := fun ν hν ↦ by
        have hmx := (mem_filter.mp hν).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨Finset.mem_univ _,
          hmx.isIndecomposablePartition (Nat.succ_pos k₁) (Nat.succ_pos k₂)⟩,
          (card_parts_le_min_of_isMixedTwoRowPartition hmx).2.2⟩
      have huniv_eq :
          (∑ ν ∈ indecGE2, ∑ p ∈ G_nr.filter (fun p ↦ crossResSub ν p = Finset.univ),
            wProd p * ∏ B ∈ ν.parts, kBlk T p B) =
          ∑ ν ∈ indecMixed, ∑ p ∈ G_nr.filter (fun p ↦ crossResSub ν p = Finset.univ),
            g₁ p.1 * conj (g₂ p.2) * ∏ B ∈ ν.parts, kBlk T p B := by
        rw [← sum_subset hmixed_sub fun ν hν hn ↦ by
          rw [hind_mix ν hν (fun hm ↦ hn (mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)), sum_empty]]
        refine sum_congr rfl fun ν _ ↦ sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hnr1, hnr2⟩ := (mem_filter.mp (mem_filter.mp hp).1).2
        simp [wProd, nonResonantIndicator_of_pos hnr1, nonResonantIndicator_of_pos hnr2]
      rw [huniv_eq, add_sub_assoc]
      refine congrArg (_ + ·) ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun ν _ ↦ by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun p _ ↦ by ring
    have hcm_eq : crossMainTerm X P g₁ g₂ T =
        ((2 * Real.pi : ℂ) ^ (k₁ + k₂) / (T : ℂ) ^ (k₁ + k₂ + 1)) *
          ∑ ν ∈ indecMixed, ((T : ℂ) ^ ν.parts.card) *
            ∑ p ∈ G_nr.filter (fun p ↦ crossResSub ν p = Finset.univ),
              g₁ p.1 * conj (g₂ p.2) * ∏ B ∈ ν.parts, polyspectralDensity X P
                (fun i : Fin (B.card - 1) ↦ crossSignedFreq sgn p.1 p.2
                  (B.equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1) := by
      dsimp only [crossMainTerm]
      have h1 : (Finset.univ.filter (@IsMixedTwoRowPartition (k₁ + 1) (k₂ + 1))) =
          indecMixed := by ext ν; simp only [indecMixed]
      have h2 (ν : Finpartition (Finset.univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))) :
          (fGrid T k₁ ×ˢ fGrid T k₂).filter (fun p ↦ (isNonResonantFreq p.1 ∧
              isNonResonantFreq p.2) ∧ crossResSub ν p = Finset.univ) =
            G_nr.filter (fun p ↦ crossResSub ν p = Finset.univ) := by
        ext p; dsimp only [G_nr]; simp only [mem_filter]
        exact ⟨fun ⟨hp, hnr, hcr⟩ ↦ ⟨⟨hp, hnr⟩, hcr⟩, fun ⟨⟨hp, hnr⟩, hcr⟩ ↦ ⟨hp, hnr, hcr⟩⟩
      rw [h1]; refine congrArg (_ * ·) (sum_congr rfl fun ν _ ↦ by rw [h2 ν])
    have hm1_eq : (Finset.univ.filter (IsIndecomposablePartition (twoRowFinpartition
          (Nat.succ_pos k₁) (Nat.succ_pos k₂)))).filter (fun ν ↦ ∀ B ∈ ν.parts, 2 ≤ B.card) =
        indecGE2 := by ext ν; simp only [indecGE2, indec]
    have hm2_eq : (fGrid T k₁ ×ˢ fGrid T k₂).filter
        (fun p ↦ isNonResonantFreq p.1 ∧ isNonResonantFreq p.2) = G_nr := by
      ext p; simp only [G_nr]
    rw [hcm_eq, hm1_eq, hm2_eq, ← mul_sub, hsplit_main]
    have hS_ne_le : ‖∑ ν ∈ indecGE2, ∑ S ∈ (Finset.univ : Finset (Finset ν.parts)).erase
        Finset.univ, ∑ p ∈ G_nr.filter (fun p ↦ crossResSub ν p = S),
          wProd p * ∏ B ∈ ν.parts, kBlk T p B‖ ≤
        (T : ℝ) ^ (k₁ + k₂) * (gSup * ∑ ν ∈ indecGE2, (2 : ℝ) ^ ν.parts.card * bProd ν) := by
      refine (norm_sum_le _ _).trans ?_; rw [mul_sum, mul_sum]; refine sum_le_sum fun ν hν ↦ ?_
      refine ((norm_sum_le _ _).trans (sum_le_sum (g := fun _ ↦
          gSup * bProd ν * (T : ℝ) ^ (k₁ + k₂)) fun S hS ↦ ?_)).trans ?_
      · let Sol := G_nr.filter (fun p ↦ crossResSub ν p = S)
        have hSol_le : (Sol.card : ℝ) * (T : ℝ) ^ S.card ≤ (T : ℝ) ^ (k₁ + k₂) := by
          exact_mod_cast card_crossResonantGrid_mul_pow_le_of_ne_univ hT sgn
            (mem_filter.mp (mem_filter.mp hν).1).2 (mem_erase.mp hS).1 Sol
            ((filter_subset _ _).trans (filter_subset _ _))
            fun p hp B hBS ↦ (mem_crossResSub_iff ν p B).mp ((mem_filter.mp hp).2.symm ▸ hBS)
        refine ((norm_sum_le _ _).trans (sum_le_sum (g := fun _ ↦
            gSup * ((T : ℝ) ^ S.card * bProd ν)) fun p hp ↦ ?_)).trans ?_
        · obtain ⟨hp1, hSp⟩ := mem_filter.mp hp; have hpG := (mem_filter.mp hp1).1
          refine (norm_mul_le _ _).trans (mul_le_mul (hwProd_le hT hpG) ?_ (norm_nonneg _) hgSup)
          rw [norm_prod, ← prod_coe_sort ν.parts (fun B ↦ ‖kBlk T p B‖)]
          dsimp only [bProd]; rw [← prod_coe_sort ν.parts (fun B ↦ blockCumulantNorm B.card X P)]
          refine (prod_le_prod₀ (g := fun B : ν.parts ↦ (if B ∈ S then (T : ℝ) else 1) *
              blockCumulantNorm B.1.card X P) (fun _ _ ↦ norm_nonneg _) fun B _ ↦ ?_).trans_eq <|
            by rw [prod_mul_distrib, prod_ite, prod_const, prod_const, one_pow, mul_one,
                filter_mem_eq_inter, Finset.univ_inter]
          refine (norm_crossBlock_cumulant_le hT hX hh1 sgn (mem_filter.mp hν).2 hpG B.2).trans ?_
          have hiff : (∃ q : ℤ, ∑ e ∈ B.1, crossSignedFreq sgn p.1 p.2 e =
              2 * Real.pi * (q : ℝ)) ↔ B ∈ S := by rw [← hSp, mem_crossResSub_iff]
          by_cases hBS : B ∈ S
          · simp [hiff.mpr hBS, hBS]
          · simp [mt hiff.mp hBS, hBS]
        · rw [sum_const, nsmul_eq_mul]
          exact (show (Sol.card : ℝ) * (gSup * ((T : ℝ) ^ S.card * bProd ν)) =
              gSup * bProd ν * ((Sol.card : ℝ) * (T : ℝ) ^ S.card) by ring).trans_le
            (mul_le_mul_of_nonneg_left hSol_le (mul_nonneg hgSup (hbProd ν)))
      · rw [sum_const, card_erase_of_mem (Finset.mem_univ _)]
        have hle : (Finset.univ : Finset (Finset ν.parts)).card - 1 ≤ 2 ^ ν.parts.card := by
          rw [card_univ, Fintype.card_finset, Fintype.card_coe]; exact Nat.sub_le _ _
        have hler : (((Finset.univ : Finset (Finset ν.parts)).card - 1 : ℕ) : ℝ) ≤
            (2 : ℝ) ^ ν.parts.card := by exact_mod_cast hle
        rw [nsmul_eq_mul]
        calc (((Finset.univ : Finset (Finset ν.parts)).card - 1 : ℕ) : ℝ) *
              (gSup * bProd ν * (T : ℝ) ^ (k₁ + k₂))
            ≤ (2 : ℝ) ^ ν.parts.card * (gSup * bProd ν * (T : ℝ) ^ (k₁ + k₂)) :=
              mul_le_mul_of_nonneg_right hler
                (mul_nonneg (mul_nonneg hgSup (hbProd ν)) (pow_nonneg (Nat.cast_nonneg T) _))
          _ = (T : ℝ) ^ (k₁ + k₂) * (gSup * ((2 : ℝ) ^ ν.parts.card * bProd ν)) := by ring
    have hUniv_le : ‖∑ ν ∈ indecMixed, ∑ p ∈ G_nr.filter (fun p ↦ crossResSub ν p = Finset.univ),
        g₁ p.1 * conj (g₂ p.2) * (∏ B ∈ ν.parts, kBlk T p B - (T : ℂ) ^ ν.parts.card *
          ∏ B ∈ ν.parts, polyspectralDensity X P
            (fun i : Fin (B.card - 1) ↦ crossSignedFreq sgn p.1 p.2
              (B.equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1))‖ ≤
        (T : ℝ) ^ (k₁ + k₂) * (gSup * ∑ ν ∈ indecMixed, (ν.parts.card : ℝ) *
          (max 1 (∑ B ∈ ν.parts, blockCumulantNorm B.card X P)) ^ ν.parts.card) := by
      refine (norm_sum_le _ _).trans ?_; rw [mul_sum, mul_sum]; refine sum_le_sum fun ν hν ↦ ?_
      have hmx := (mem_filter.mp hν).2
      obtain ⟨hm1, _, hge2⟩ := card_parts_le_min_of_isMixedTwoRowPartition hmx
      let M_ν : ℝ := max 1 (∑ B ∈ ν.parts, blockCumulantNorm B.card X P)
      have hM_ν : 1 ≤ M_ν := le_max_left _ _
      let Sol := G_nr.filter (fun p ↦ crossResSub ν p = Finset.univ)
      have hSol_pow : Sol.card * T ^ ν.parts.card ≤ T ^ (k₁ + k₂ + 1) :=
        (crossResonantGrid_univ_dichotomy hT sgn
          (hmx.isIndecomposablePartition (Nat.succ_pos k₁) (Nat.succ_pos k₂)) Sol
          ((filter_subset _ _).trans (filter_subset _ _))
          (fun p hp ↦ (mem_filter.mp (mem_filter.mp hp).1).2)
          fun p hp B hB ↦ (mem_crossResSub_iff ν p ⟨B, hB⟩).mp
            ((mem_filter.mp hp).2.symm ▸ Finset.mem_univ (⟨B, hB⟩ : ν.parts))).2 hmx
      have hSol_le : (Sol.card : ℝ) * (T : ℝ) ^ (ν.parts.card - 1) ≤ (T : ℝ) ^ (k₁ + k₂) := by
        have hN : Sol.card * T ^ (ν.parts.card - 1) * T ≤ T ^ (k₁ + k₂) * T := by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm1, ← pow_succ T (k₁ + k₂)]
          exact hSol_pow
        exact_mod_cast Nat.le_of_mul_le_mul_right hN hT
      refine ((norm_sum_le _ _).trans (sum_le_sum (g := fun _ ↦
          gSup * ((ν.parts.card : ℝ) * M_ν ^ ν.parts.card * (T : ℝ) ^ (ν.parts.card - 1)))
          fun p hp ↦ ?_)).trans ?_
      · obtain ⟨hp1, hSp⟩ := mem_filter.mp hp
        obtain ⟨hpG, _⟩ := mem_filter.mp hp1
        obtain ⟨hpG1, hpG2⟩ := mem_product.mp hpG
        have h1 := norm_le_torusNormSup hb₁ (mem_torusBox_of_mem_prodGrid hT hpG1)
        have h2 : ‖conj (g₂ p.2)‖ ≤ torusNormSup g₂ := by
          simpa using norm_le_torusNormSup hb₂ (mem_torusBox_of_mem_prodGrid hT hpG2)
        let fBlk (B : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))) : ℂ :=
          (T : ℂ) * polyspectralDensity X P (fun i : Fin (B.card - 1) ↦ crossSignedFreq sgn p.1 p.2
            (B.equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1)
        have hfprod : (T : ℂ) ^ ν.parts.card * ∏ B ∈ ν.parts, polyspectralDensity X P
              (fun i : Fin (B.card - 1) ↦ crossSignedFreq sgn p.1 p.2
                (B.equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1) =
            ∏ B ∈ ν.parts, fBlk B := by rw [prod_mul_distrib, prod_const]
        have hM_B : ∀ B ∈ ν.parts, blockCumulantNorm B.card X P ≤ M_ν := fun B hB ↦
          (single_le_sum (fun B' _ ↦ blockCumulantNorm_nonneg B'.card X P) hB).trans
            (le_max_right _ _)
        have hprod_le : ‖∏ B ∈ ν.parts, kBlk T p B - ∏ B ∈ ν.parts, fBlk B‖ ≤
            (ν.parts.card : ℝ) * M_ν ^ ν.parts.card * (T : ℝ) ^ (ν.parts.card - 1) := by
          refine (norm_prod_sub_prod_le ν.parts (M := (T : ℝ) * M_ν) (δ := M_ν)
              (by positivity) (fun B hB ↦ ?_) (fun B hB ↦ ?_) (fun B hB ↦ ?_)).trans_eq ?_
          · have hres : ∃ q : ℤ, ∑ e ∈ B, crossSignedFreq sgn p.1 p.2 e = 2 * Real.pi * (q : ℝ) :=
              (mem_crossResSub_iff ν p ⟨B, hB⟩).mp (hSp.symm ▸ Finset.mem_univ (⟨B, hB⟩ : ν.parts))
            refine (norm_crossBlock_cumulant_le hT hX hh1 sgn hge2 hpG hB).trans ?_
            rw [ite_eq_left hres]
            exact mul_le_mul_of_nonneg_left (hM_B B hB) (Nat.cast_nonneg T)
          · have hB2 := hge2 B hB
            have hBle : B.card ≤ k₁ + k₂ + 2 := (card_le_univ B).trans_eq
              (by simp only [Fintype.card_sum, Fintype.card_fin]; ring)
            have hhB := hh1 (B.card - 1) (by omega) (by omega)
            dsimp only [fBlk]
            rw [norm_mul, Complex.norm_natCast]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)
            refine (norm_polyspectralDensity_le
              (summable_abs_autocumulant_of_hasCumulantFirstMoment hhB) _).trans ?_
            have hbc : cumulantZeroNorm (B.card - 1) X P ≤ blockCumulantNorm B.card X P := by
              rw [blockCumulantNorm_def]
              linarith [cumulantFirstMomentNorm_nonneg (B.card - 1) X P]
            exact hbc.trans (hM_B B hB)
          · have hB2 := hge2 B hB
            have hBle : B.card ≤ k₁ + k₂ + 2 := (card_le_univ B).trans_eq
              (by simp only [Fintype.card_sum, Fintype.card_fin]; ring)
            have hhB := hh1 (B.card - 1) (by omega) (by omega)
            have hres : ∃ q : ℤ, ∑ e ∈ B, crossSignedFreq sgn p.1 p.2 e = 2 * Real.pi * (q : ℝ) :=
              (mem_crossResSub_iff ν p ⟨B, hB⟩).mp (hSp.symm ▸ Finset.mem_univ (⟨B, hB⟩ : ν.parts))
            refine (norm_complexJointCumulant_finset_sampleDFT_resonant_le
              (ν.nonempty_of_mem_parts hB) (hX.mono hBle) hhB T hres).trans ?_
            have hbc : 2 * cumulantFirstMomentNorm (B.card - 1) X P ≤
                blockCumulantNorm B.card X P := by
              rw [blockCumulantNorm_def]
              linarith [cumulantZeroNorm_nonneg (B.card - 1) X P]
            exact hbc.trans (hM_B B hB)
          · rw [mul_pow, show (ν.parts.card : ℝ) * M_ν *
                ((T : ℝ) ^ (ν.parts.card - 1) * M_ν ^ (ν.parts.card - 1)) =
                (ν.parts.card : ℝ) * (M_ν * M_ν ^ (ν.parts.card - 1)) *
                  (T : ℝ) ^ (ν.parts.card - 1) by ring,
              ← pow_succ', Nat.sub_add_cancel hm1]
        rw [hfprod]
        exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul h1 h2 (norm_nonneg _) hg1_nn)) hprod_le (norm_nonneg _) hgSup)
      · rw [sum_const, nsmul_eq_mul]
        calc (Sol.card : ℝ) * (gSup * ((ν.parts.card : ℝ) * M_ν ^ ν.parts.card *
              (T : ℝ) ^ (ν.parts.card - 1)))
            = gSup * ((ν.parts.card : ℝ) * M_ν ^ ν.parts.card) *
                ((Sol.card : ℝ) * (T : ℝ) ^ (ν.parts.card - 1)) := by ring
          _ ≤ gSup * ((ν.parts.card : ℝ) * M_ν ^ ν.parts.card) * (T : ℝ) ^ (k₁ + k₂) :=
              mul_le_mul_of_nonneg_left hSol_le (mul_nonneg hgSup
                (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hM_ν) _)))
          _ = (T : ℝ) ^ (k₁ + k₂) * (gSup * ((ν.parts.card : ℝ) * M_ν ^ ν.parts.card)) := by ring
    have hnorm_pref : ‖(2 * Real.pi : ℂ) ^ (k₁ + k₂) / (T : ℂ) ^ (k₁ + k₂ + 1)‖ =
        (2 * Real.pi) ^ (k₁ + k₂) / (T : ℝ) ^ (k₁ + k₂ + 1) := by
      simp [norm_pow, abs_of_pos Real.pi_pos]
    rw [norm_mul, hnorm_pref]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hS_ne_le hUniv_le))
      (by positivity)).trans_eq ?_
    rw [pow_succ (T : ℝ) (k₁ + k₂)]
    dsimp only [C_rem]; field_simp [hT_pos.ne']
  refine ⟨C_rem + C_main, add_nonneg hC_rem_nn hC_main, fun T hT ↦ ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (crossMainTerm X P g₁ g₂ T) _).trans ?_
  rw [add_div]
  exact add_le_add (by simpa [div_eq_mul_inv] using hdiff_bd T hT) (hmain_bd T hT)

/-- Quantitative asymptotic covariance convergence: for `1 ≤ k₁, k₂`, zero-mean stationary `X`
up to order `k₁ + k₂ + 2` satisfying `HasAssumptionA r` (`2 ≤ r ≤ k₁ + k₂ + 2`), and bounded
a.e.-continuous torus weights `g₁, g₂`,
`T * Cov_ℂ(M̂_{g₁}(f_{k₁}), conj M̂_{g₂}(f_{k₂})) → asympCov X P g₁ g₂` as `T → ∞`. -/
theorem tendsto_mul_complexJointCumulant_polyspectralMeanEst {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P)
    (hX : IsMomentStationaryUpTo (k₁ + k₂ + 2) X P)
    (hh : ∀ r : ℕ, 2 ≤ r → r ≤ k₁ + k₂ + 2 → HasAssumptionA r X P)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    Tendsto (fun T : ℕ ↦ (T : ℂ) * complexJointCumulant Finset.univ
        ![polyspectralMeanEst T X g₁, fun ω ↦ conj (polyspectralMeanEst T X g₂ ω)] P) atTop
      (𝓝 (asympCov X P g₁ g₂)) := by
  classical
  let hh1 : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P := fun r hr₁ hr₂ ↦
    (hasAssumptionA_succ_iff r X P).mp (hh (r + 1) (by omega) (by omega))
  obtain ⟨C, _, hC⟩ := exists_norm_mul_complexJointCumulant_sub_asympCovRiemannSum_le
    hk₁ hk₂ hmean hX hh hb₁ hb₂
  have hdiff : Tendsto (fun T : ℕ ↦ (T : ℂ) * complexJointCumulant Finset.univ
      ![polyspectralMeanEst T X g₁, fun ω ↦ conj (polyspectralMeanEst T X g₂ ω)] P -
      asympCovRiemannSum X P g₁ g₂ T) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun T hT ↦ by
        simpa [div_eq_mul_inv] using hC T hT)
      (show Tendsto (fun T : ℕ ↦ C * (T : ℝ)⁻¹) atTop (𝓝 0) by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C)
  have hcov : Tendsto (asympCovRiemannSum X P g₁ g₂) atTop (𝓝 (asympCov X P g₁ g₂)) := by
    rw [asympCov_def]
    refine tendsto_finsetSum _ fun m _ ↦ ?_
    split_ifs with hm
    · rw [asympCovLayer_def]
      refine Tendsto.const_mul _ (tendsto_finsetSum _ fun A _ ↦ tendsto_finsetSum _ fun B hB ↦ ?_)
      split_ifs with hA
      · exact tendsto_asympCovLayer_riemannSum hm X P hh1 hA (mem_validPartitionMatrices.mp hB)
          hb₁ hc₁ hb₂ hc₂
      · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  simpa using hdiff.add hcov

/-- **Corollary 1 (general cross-order covariance)**:
`T * Cov_ℂ(M̂_{g₁}(f_{k₁}), \overline{M̂_{g₂}(f_{k₂})}) → asympCov X P g₁ g₂`. -/
theorem cor1_cross_order_covariance_general {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P)
    (hX : IsMomentStationaryUpTo (k₁ + k₂ + 2) X P)
    (hh : ∀ r : ℕ, 2 ≤ r → r ≤ k₁ + k₂ + 2 → HasAssumptionA r X P)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    Tendsto (fun T : ℕ ↦ (T : ℂ) *
        ((∫ ω, polyspectralMeanEst T X g₁ ω * conj (polyspectralMeanEst T X g₂ ω) ∂P) -
          (∫ ω, polyspectralMeanEst T X g₁ ω ∂P) *
            conj (∫ ω, polyspectralMeanEst T X g₂ ω ∂P))) atTop (𝓝 (asympCov X P g₁ g₂)) := by
  refine (tendsto_mul_complexJointCumulant_polyspectralMeanEst hk₁ hk₂ hmean hX hh hb₁ hc₁ hb₂
    hc₂).congr fun T ↦ ?_
  congr 1
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    complexJointCumulant_pair (by decide : (0 : Fin 2) ≠ 1)]
  simp [integral_conj]

/-- **Corollary 1 (`\label{cor:theo1}`)**: for `k ≥ 1`, stationary `(2k+3)`-th order zero-mean `X`
satisfying Assumption `A[r]` (`2 ≤ r ≤ 2k+3`), and bounded a.e.-continuous `g₁, g₂`,
`T * Cov_ℂ(M̂_{g₁}(f_k), \overline{M̂_{g₂}(f_{k+1})}) → asympCov X P g₁ g₂`. -/
theorem cor1_cross_order_covariance {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P)
    (hX : IsMomentStationaryUpTo (2 * k + 3) X P)
    (hh : ∀ r : ℕ, 2 ≤ r → r ≤ 2 * k + 3 → HasAssumptionA r X P)
    {g₁ : (Fin k → ℝ) → ℂ} {g₂ : (Fin (k + 1) → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    Tendsto (fun T : ℕ ↦ (T : ℂ) *
        ((∫ ω, polyspectralMeanEst T X g₁ ω * conj (polyspectralMeanEst T X g₂ ω) ∂P) -
          (∫ ω, polyspectralMeanEst T X g₁ ω ∂P) *
            conj (∫ ω, polyspectralMeanEst T X g₂ ω ∂P))) atTop (𝓝 (asympCov X P g₁ g₂)) :=
  cor1_cross_order_covariance_general hk (by omega) hmean
    (by rw [show k + (k + 1) + 2 = 2 * k + 3 by ring]; exact hX)
    (fun r hr₁ hr₂ ↦ hh r hr₁ (by omega)) hb₁ hc₁ hb₂ hc₂

end CrossOrderCovariance

end Papers.arxiv_2410_15187
