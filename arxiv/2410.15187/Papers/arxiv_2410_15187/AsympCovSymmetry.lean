module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v2), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.CrossOrderRank

/-!
# Riemann-Sum Convergence and Symmetry of Asymptotic Covariance (`arXiv:2410.15187v2`)

Establishes constrained torus Riemann-sum convergence for each `asympCovLayer` summand together
with reality (`asympCov_im_eq_zero`), conjugate symmetry (`asympCov_conj_symm`), and symmetry
(`asympCov_symm`) of `asympCov` under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section RiemannAndSymmetry

private noncomputable abbrev fGrid (T k : ℕ) : Finset (Fin k → ℝ) :=
  Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T

/-- Constrained torus Riemann-sum convergence for each `(m, A, B)` summand of `asympCovLayer`. -/
theorem tendsto_asympCovLayer_riemannSum {m k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hm : 1 ≤ m) (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    Tendsto (fun T : ℕ ↦ ((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) *
      ∑ p ∈ ((Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
          (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T)).filter
          (fun p ↦ IsModRowCongruent A B p.1 p.2),
        blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)) atTop
      (𝓝 (∫ z in torusBox (k₁ + 1 - m + k₂),
        g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
          blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z)
        ∂(torusMeasure (k₁ + 1 - m + k₂)))) := by
  let Bf : ℝ := ∏ j : Fin m, cumulantZeroNorm ((pairRowBlock A B j).card - 1) X P
  obtain ⟨B₁, _, hB₁⟩ := hb₁.exists_nonneg
  obtain ⟨B₂, _, hB₂⟩ := hb₂.exists_nonneg
  have h := tendsto_constrainedGrid_riemannSum hm hA hB (blockPolyspectrumProd X P A B)
    g₁ (fun ω ↦ conj (g₂ ω)) (B₁ := B₁) (B₂ := B₂) (BF := Bf)
    (fun θ ω _ _ ↦ norm_blockPolyspectrumProd_le hh A B hA hB θ ω)
    (fun θ hθ ↦ hB₁ θ fun j _ ↦ hθ j)
    (fun ω hω ↦ by simpa using hB₂ ω fun s _ ↦ hω s)
    (continuous_blockPolyspectrumProd hh A B hA hB)
    (by simpa [torusMeasure_def, torusBox_def] using (isAEContinuousOnTorus_def g₁).mp hc₁)
    (by simpa [torusMeasure_def, torusBox_def] using
      (isAEContinuousOnTorus_def (fun ω ↦ conj (g₂ ω))).mp hc₂.conj)
  have heq :
      (∫ z in Set.pi Set.univ (fun _ : Fin (k₁ + 1 - m + k₂) ↦ Icc (-Real.pi) Real.pi),
        blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z) *
          g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z))
        ∂(Measure.pi fun _ ↦ (volume : Measure ℝ))) =
      ∫ z in torusBox (k₁ + 1 - m + k₂),
        g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
          blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z)
        ∂(torusMeasure (k₁ + 1 - m + k₂)) := by
    rw [torusBox_def, torusMeasure_def]
    exact setIntegral_congr_fun
      (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Icc)
      fun z _ ↦ by ring
  exact heq ▸ h

private lemma neg_mem_angularFourierGrid_odd {T : ℕ} (hT : 1 ≤ T) (hodd : Odd T)
    {θ : ℝ} (hθ : θ ∈ angularFourierGrid T) : -θ ∈ angularFourierGrid T := by
  obtain ⟨hIoc, ℓ, rfl⟩ := (mem_angularFourierGrid_iff hT).mp hθ
  have hne : angularFourierFreq T ℓ ≠ Real.pi := fun hEq ↦ by
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [angularFourierFreq_def, div_eq_iff hT_ne] at hEq
    have h2l : (2 : ℤ) * ℓ = (T : ℤ) := Int.cast_injective (α := ℝ) <| by
      push_cast; exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    obtain ⟨k, rfl⟩ := hodd; omega
  exact (mem_angularFourierGrid_iff hT).mpr
    ⟨⟨by linarith [lt_of_le_of_ne hIoc.2 hne], by linarith [hIoc.1]⟩,
      -ℓ, (angularFourierFreq_neg T ℓ).symm⟩

private lemma blockFreqVec_neg {m k₁ k₂ : ℕ}
    (A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ)
    (j : Fin m) (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) :
    blockFreqVec A B j (-θ) (-ω) = -blockFreqVec A B j θ ω := by
  ext i; rw [blockFreqVec_def, Pi.neg_apply, blockFreqVec_def]
  rcases h : ((pairRowBlock A B j).equivFin.symm
      ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 with c | d <;>
    simp [h, zeroSumAugment_neg]

private lemma polyspectralDensity_cast {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (hk : k₁ = k₂)
    (u : Fin k₁ → ℝ) (v : Fin k₂ → ℝ) (huv : ∀ i : Fin k₁, u i = v (Fin.cast hk i)) :
    polyspectralDensity X P u = polyspectralDensity X P v := by
  subst hk; exact congrArg _ (funext huv)

/-- For Hermitian weights `g₁, g₂` on `[-π, π]^{k₁}` and `[-π, π]^{k₂}`, `asympCov X P g₁ g₂`
is purely real. -/
theorem asympCov_im_eq_zero {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hg₁ : IsHermitianWeight g₁) (hg₂ : IsHermitianWeight g₂)
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    (asympCov X P g₁ g₂).im = 0 := by
  rw [← Complex.conj_eq_iff_im, asympCov_def, map_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  split_ifs with hm
  · rw [asympCovLayer_def, map_mul, Complex.conj_ofReal]; simp_rw [map_sum]; congr 1
    refine sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ ?_
    have hAb := mem_validPartitionMatrices.mp hA; have hBb := mem_validPartitionMatrices.mp hB
    simp only [hAb, ↓reduceDIte]
    let d := k₁ + 1 - m + k₂
    let S (T : ℕ) : ℂ := ((2 * Real.pi / (T : ℝ)) ^ d : ℂ) *
      ∑ p ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter (fun p ↦ IsModRowCongruent A B p.1 p.2),
        blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)
    have hlim_odd : Tendsto (fun n : ℕ ↦ S (2 * n + 1)) atTop
        (𝓝 (∫ z in torusBox d, g₁ (constrainedTheta hm hAb B z) * conj (g₂ (constrainedOmega z)) *
          blockPolyspectrumProd X P A B (constrainedTheta hm hAb B z) (constrainedOmega z)
          ∂(torusMeasure d))) :=
      (tendsto_asympCovLayer_riemannSum hm X P hh hAb hBb hb₁ hc₁ hb₂ hc₂).comp
        (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
    have hS_real (n : ℕ) : conj (S (2 * n + 1)) = S (2 * n + 1) := by
      let T := 2 * n + 1
      have hT : 1 ≤ T := by omega
      have hodd : Odd T := ⟨n, rfl⟩
      dsimp only [S]
      rw [map_mul, show conj ((2 * Real.pi / (T : ℝ)) ^ d : ℂ) = ((2 * Real.pi / (T : ℝ)) ^ d : ℂ)
        by simp [map_ofNat], map_sum]
      congr 1
      have hmem :
          ∀ p ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter (fun p ↦ IsModRowCongruent A B p.1 p.2),
          (-p.1, -p.2) ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter
            (fun p ↦ IsModRowCongruent A B p.1 p.2) := fun p hp ↦ by
        obtain ⟨hpG, hcong⟩ := mem_filter.mp hp; obtain ⟨hp1, hp2⟩ := mem_product.mp hpG
        refine mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
            neg_mem_angularFourierGrid_odd hT hodd (Fintype.mem_piFinset.mp hp1 j),
          Fintype.mem_piFinset.mpr fun s ↦
            neg_mem_angularFourierGrid_odd hT hodd (Fintype.mem_piFinset.mp hp2 s)⟩,
          fun i ↦ ?_⟩
        obtain ⟨q, hq⟩ := hcong i
        exact ⟨-q, by simp only [zeroSumAugment_neg, Pi.neg_apply, mul_neg, sum_neg_distrib,
          neg_sub_neg]; push_cast; linarith⟩
      refine Finset.sum_nbij (fun p ↦ (-p.1, -p.2)) hmem
        (fun _ _ _ _ h ↦ Prod.ext (neg_injective (congrArg Prod.fst h))
          (neg_injective (congrArg Prod.snd h)))
        (fun p hp ↦ ⟨(-p.1, -p.2), mem_coe.mpr (hmem p hp), by ext <;> simp⟩) (fun p _ ↦ ?_)
      simp only [map_mul, Complex.conj_conj, hg₁.neg_eq_conj, hg₂.neg_eq_conj]; congr 2
      rw [blockPolyspectrumProd_def, blockPolyspectrumProd_def, map_prod]
      exact prod_congr rfl fun j _ ↦ by rw [conj_polyspectralDensity, blockFreqVec_neg]
    exact tendsto_nhds_unique ((Complex.continuous_conj.continuousAt.tendsto.comp hlim_odd).congr
      hS_real) hlim_odd
  · simp

/-- Conjugate symmetry `conj (asympCov X P g₁ g₂) = asympCov X P g₂ g₁`. -/
theorem asympCov_conj_symm {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : IsMomentStationaryUpTo (k₁ + k₂ + 2) X P)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    conj (asympCov X P g₁ g₂) = asympCov X P g₂ g₁ := by
  rw [asympCov_def, asympCov_def, map_sum, min_comm]
  refine sum_congr rfl fun m _ ↦ ?_
  split_ifs with hm
  · rw [asympCovLayer_def, asympCovLayer_def, map_mul, Complex.conj_ofReal]
    simp_rw [map_sum]; congr 1; rw [Finset.sum_comm]
    refine sum_congr rfl fun B hB ↦ sum_congr rfl fun A hA ↦ ?_
    have hAb := mem_validPartitionMatrices.mp hA; have hBb := mem_validPartitionMatrices.mp hB
    simp only [hAb, hBb, ↓reduceDIte]
    have hm1 := le_of_isBinaryPartitionMatrix hAb; have hm2 := le_of_isBinaryPartitionMatrix hBb
    have hd : k₁ + 1 - m + k₂ = k₂ + 1 - m + k₁ := by omega
    have hlim₁ := tendsto_asympCovLayer_riemannSum hm X P hh hAb hBb hb₁ hc₁ hb₂ hc₂
    have hlim₂ := tendsto_asympCovLayer_riemannSum hm X P
      (fun r hr₁ hr₂ ↦ hh r hr₁ (by omega)) hBb hAb hb₂ hc₂ hb₁ hc₁
    have hS_eq (T : ℕ) :
        conj (((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) *
          ∑ p ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter (fun p ↦ IsModRowCongruent A B p.1 p.2),
            blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)) =
        ((2 * Real.pi / (T : ℝ)) ^ (k₂ + 1 - m + k₁) : ℂ) *
          ∑ p ∈ (fGrid T k₂ ×ˢ fGrid T k₁).filter (fun p ↦ IsModRowCongruent B A p.1 p.2),
            blockPolyspectrumProd X P B A p.1 p.2 * g₂ p.1 * conj (g₁ p.2) := by
      have hc0 : conj ((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) =
          ((2 * Real.pi / (T : ℝ)) ^ (k₂ + 1 - m + k₁) : ℂ) := by
        rw [← hd]; simp [map_ofNat]
      rw [map_mul, hc0, map_sum]; congr 1
      have hswap_cong : ∀ θ ω, IsModRowCongruent A B θ ω → IsModRowCongruent B A ω θ :=
        fun θ ω h i ↦ let ⟨q, hq⟩ := h i; ⟨-q, by push_cast; linarith⟩
      refine Finset.sum_nbij Prod.swap
        (fun p hp ↦ mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).2,
          (mem_product.mp (mem_filter.mp hp).1).1⟩, hswap_cong _ _ (mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun p hp ↦ ⟨p.swap, mem_coe.mpr (mem_filter.mpr
          ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).2,
            (mem_product.mp (mem_filter.mp hp).1).1⟩, fun i ↦ by
            obtain ⟨q, hq⟩ := (mem_filter.mp hp).2 i
            exact ⟨-q, by simp only [Prod.fst_swap, Prod.snd_swap]; push_cast; linarith⟩⟩),
          Prod.swap_swap p⟩)
        (fun p hp ↦ ?_)
      have hcong' := hswap_cong _ _ (mem_filter.mp hp).2
      simp only [map_mul, Complex.conj_conj, Prod.fst_swap, Prod.snd_swap]
      rw [mul_assoc, mul_comm (conj (g₁ p.1)) (g₂ p.2), ← mul_assoc]; congr 2
      have hswap_mem (j : Fin m) (x : Fin (k₂ + 1) ⊕ Fin (k₁ + 1)) :
          x ∈ pairRowBlock B A j ↔ Sum.swap x ∈ pairRowBlock A B j := by cases x <;> simp
      have hcard (j : Fin m) : (pairRowBlock B A j).card = (pairRowBlock A B j).card :=
        Finset.card_bij (fun x _ ↦ Sum.swap x) (fun x hx ↦ (hswap_mem j x).mp hx)
          (fun _ _ _ _ h ↦ (Equiv.sumComm _ _).injective h) fun y hy ↦
            ⟨Sum.swap y, (hswap_mem j (Sum.swap y)).mpr (by simp [hy]), by simp⟩
      let e (j : Fin m) : Fin ((pairRowBlock B A j).card) ≃ pairRowBlock B A j :=
        ⟨fun i ↦ let y := (pairRowBlock A B j).equivFin.symm ⟨i.1, hcard j ▸ i.2⟩
          ⟨Sum.swap y.1, (hswap_mem j (Sum.swap y.1)).mpr (by simp [y.2])⟩,
         fun x ↦ let i := (pairRowBlock A B j).equivFin ⟨Sum.swap x.1, (hswap_mem j x.1).mp x.2⟩
          ⟨i.1, (hcard j).symm ▸ i.2⟩,
         fun i ↦ Fin.ext <| by simp, fun x ↦ Subtype.ext <| by simp⟩
      rw [blockPolyspectrumProd_eq_prod_of_equiv X P hBb hAb hcong'
          (by rw [add_comm k₂ k₁]; exact hX) e,
        blockPolyspectrumProd_def, map_prod]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [conj_polyspectralDensity]
      refine polyspectralDensity_cast X P (by rw [hcard j]) _ _ fun i ↦ ?_
      dsimp only [e]; rw [Pi.neg_apply, blockFreqVec_def]; dsimp only
      let x := (pairRowBlock A B j).equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩
      change -((Sum.elim (zeroSumAugment p.1) (-zeroSumAugment p.2)) x.1) =
        (Sum.elim (zeroSumAugment p.2) (-zeroSumAugment p.1)) (Sum.swap x.1)
      rcases x.1 with c | d <;> simp
    exact tendsto_nhds_unique ((Complex.continuous_conj.continuousAt.tendsto.comp hlim₁).congr
      hS_eq) hlim₂
  · simp

/-- Symmetry `asympCov X P g₁ g₂ = asympCov X P g₂ g₁` for Hermitian bounded a.e.-continuous
weights. -/
theorem asympCov_symm {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : IsMomentStationaryUpTo (k₁ + k₂ + 2) X P)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hg₁ : IsHermitianWeight g₁) (hg₂ : IsHermitianWeight g₂)
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    asympCov X P g₁ g₂ = asympCov X P g₂ g₁ := by
  have him := asympCov_im_eq_zero X P hh hg₁ hg₂ hb₁ hc₁ hb₂ hc₂
  have hconj := asympCov_conj_symm X P hX hh hb₁ hc₁ hb₂ hc₂
  rwa [Complex.conj_eq_iff_im.mpr him] at hconj

end RiemannAndSymmetry

end Papers.arxiv_2410_15187
