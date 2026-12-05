module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Hui Lan, Vasilis Syrgkanis,
   Mengdi Wang, Masatoshi Uehara, "Regularized DeepIV with Model Selection", arXiv:2403.04236
   (v1), https://arxiv.org/abs/2403.04236v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_04236/README.md.
-/

public import Papers.arxiv_2403_04236.ModelSelectionOracle

/-!
# Critical-Radius Counterexamples for Squared-Norm and Projected Classes

Standalone finite-model counterexamples documenting two critical-radius hypotheses in
Li, Lan, Syrgkanis, Wang, and Uehara (`arXiv:2403.04236v1`, `icml_mleiv.tex`):

- `counterexample_chi2_critical_radius_sq_norm` (`Sections/appdx.tex:589-592`): shows
  `IsCriticalRadius` for `Function.uncurry '' 𝒢` under `jointXZMeasure μX PZ g₀` does not imply
  `IsCriticalRadius` for `condDensitySqNorm μX '' 𝒢` under `PZ`.
- `counterexample_projected_class_critical_radius` (`Sections/appdx.tex:118`): shows
  `IsCriticalRadius` on `(Function.uncurry '' 𝒢, ℋ)` does not imply `IsCriticalRadius` on
  `condExpFn μX g₁ '' ℋ` for `g₁ ∈ 𝒢`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2403_04236

section ProjectedClassCriticalRadiusCounterexamples

private def uniformFin3 : Measure (Fin 3) := ((3 : ℕ) : ℝ≥0∞)⁻¹ • Measure.count
private def uniformFin4 : Measure (Fin 4) := ((4 : ℕ) : ℝ≥0∞)⁻¹ • Measure.count

private lemma card_sign_fin2 : Fintype.card (Fin 2 → ℤˣ) = 2 ^ 2 := by
  rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card ℤˣ = 2 by decide]

private lemma expect_sign_eq_sum_fin2 {inst : Fintype (Fin 2 → ℤˣ)} (f : (Fin 2 → ℤˣ) → ℝ) :
    @Finset.expect (Fin 2 → ℤˣ) ℝ _ _ (@Finset.univ (Fin 2 → ℤˣ) inst) f =
      ((2 : ℝ) ^ 2)⁻¹ * ∑ ε ∈ @Finset.univ (Fin 2 → ℤˣ) Pi.instFintype, f ε := by
  have hcard : @Fintype.card (Fin 2 → ℤˣ) inst = 2 ^ 2 :=
    (@Fintype.card_congr _ _ inst Pi.instFintype (Equiv.refl _)).trans card_sign_fin2
  have hsum : @Finset.sum (Fin 2 → ℤˣ) ℝ _ (@Finset.univ (Fin 2 → ℤˣ) inst) f =
      ∑ ε ∈ @Finset.univ (Fin 2 → ℤˣ) Pi.instFintype, f ε :=
    @Fintype.sum_equiv (Fin 2 → ℤˣ) (Fin 2 → ℤˣ) ℝ inst Pi.instFintype _
      (Equiv.refl _) f f fun _ ↦ rfl
  change ((@Finset.univ (Fin 2 → ℤˣ) inst).card : ℚ≥0)⁻¹ •
      @Finset.sum (Fin 2 → ℤˣ) ℝ _ (@Finset.univ (Fin 2 → ℤˣ) inst) f = _
  rw [NNRat.smul_def, show (@Finset.univ (Fin 2 → ℤˣ) inst).card = 2 ^ 2 from hcard,
    NNRat.cast_inv, NNRat.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, hsum]

private lemma isProb_invCard {α : Type*} [MeasurableSpace α] [Fintype α] {k : ℕ} (hk : 0 < k)
    (hc : Fintype.card α = k) : IsProbabilityMeasure ((k : ℝ≥0∞)⁻¹ • (Measure.count : Measure α)) :=
  ⟨by rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, hc, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k)⟩

private lemma integral_invCard {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] {k : ℕ} (hk : 0 < k) (hc : Fintype.card α = k) (f : α → ℝ) :
    ∫ x, f x ∂((k : ℝ≥0∞)⁻¹ • (Measure.count : Measure α)) = (k : ℝ)⁻¹ * ∑ x : α, f x := by
  have := isProb_invCard hk hc
  have hs : ∀ i : α, ((k : ℝ≥0∞)⁻¹ • (Measure.count : Measure α)).real {i} = (k : ℝ)⁻¹ := fun i ↦
    by rw [Measure.real, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [integral_fintype Integrable.of_finite]; simp only [hs, smul_eq_mul, ← Finset.mul_sum]

private lemma isProb_uniformFin3 : IsProbabilityMeasure uniformFin3 :=
  isProb_invCard (by decide) (Fintype.card_fin 3)
private lemma isProb_uniformFin4 : IsProbabilityMeasure uniformFin4 :=
  isProb_invCard (by decide) (Fintype.card_fin 4)
private lemma integral_uniformFin3 (f : Fin 3 → ℝ) :
    ∫ x, f x ∂uniformFin3 = (1 / 3 : ℝ) * (f 0 + f 1 + f 2) := by
  rw [uniformFin3, integral_invCard (by decide) (Fintype.card_fin 3), Fin.sum_univ_three]
  norm_num [add_assoc]

private lemma expect_sign_fin2 {inst : Fintype (Fin 2 → ℤˣ)} (F : (Fin 2 → ℤˣ) → ℝ) :
    @Finset.expect (Fin 2 → ℤˣ) ℝ _ _ (@Finset.univ (Fin 2 → ℤˣ) inst) F =
      (1 / 4 : ℝ) * (F ![1, 1] + F ![1, -1] + F ![-1, 1] + F ![-1, -1]) := by
  rw [expect_sign_eq_sum_fin2, show ∑ ε ∈ @Finset.univ (Fin 2 → ℤˣ) Pi.instFintype, F ε =
      F ![1, 1] + F ![1, -1] + F ![-1, 1] + F ![-1, -1] by
    rw [show (@Finset.univ (Fin 2 → ℤˣ) Pi.instFintype) = {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]}
      by decide]; simp [Finset.sum_insert, add_assoc]]; norm_num

private lemma abs_half_sum_sign_le (ε : Fin 2 → ℤˣ) (v : Fin 2 → ℝ) {b0 b1 : ℝ}
    (h0 : |v 0| ≤ b0) (h1 : |v 1| ≤ b1) :
    |(2 : ℝ)⁻¹ * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * v i| ≤ (1 / 2 : ℝ) * (b0 + b1) := by
  rw [Fin.sum_univ_two, abs_mul, abs_of_nonneg (by norm_num)]
  have htri : |((ε 0 : ℤ) : ℝ) * v 0 + ((ε 1 : ℤ) : ℝ) * v 1| ≤ b0 + b1 := (abs_add_le _ _).trans
    (by rcases Int.units_eq_one_or (ε 0) with e0 | e0 <;>
          rcases Int.units_eq_one_or (ε 1) with e1 | e1 <;> simp [e0, e1] <;> linarith)
  linarith

private lemma bddAbove_absRad_fin2 {α : Type*} {ℬ : Set (α → ℝ)} {C : ℝ}
    (hC : ∀ f ∈ ℬ, ∀ a, |f a| ≤ C) (z : Fin 2 → α) (ε : Fin 2 → ℤˣ) :
    BddAbove ((fun f : α → ℝ ↦ |(2 : ℝ)⁻¹ * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (z i)|) '' ℬ) :=
  ⟨C, by rintro _ ⟨f, hf, rfl⟩; exact (abs_half_sum_sign_le ε (fun i ↦ f (z i))
    (hC f hf _) (hC f hf _)).trans (by linarith)⟩

private lemma absPopRad_fin2_le {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite α] (μ : Measure α) [IsProbabilityMeasure μ] {ℬ : Set (α → ℝ)} (b : α → ℝ)
    (hb_nn : ∀ x, 0 ≤ b x) (hb_m : Measurable b) (hℬ : ∀ f ∈ ℬ, ∀ x, |f x| ≤ b x) :
    ProbabilityTheory.absPopulationRademacherComplexity (Fin 2) μ ℬ ≤ ∫ x, b x ∂μ := by
  rw [ProbabilityTheory.absPopulationRademacherComplexity_def]
  have hemp (ω : Fin 2 → α) : ProbabilityTheory.absEmpiricalRademacherComplexity ℬ ω ≤
      (1 / 2 : ℝ) * (b (ω 0) + b (ω 1)) := by
    rw [ProbabilityTheory.absEmpiricalRademacherComplexity_def, Fintype.card_fin]
    refine (Finset.expect_le_expect fun ε _ ↦ Real.sSup_le (by
      rintro _ ⟨f, hf, rfl⟩
      exact abs_half_sum_sign_le ε (fun i ↦ f (ω i)) (hℬ f hf (ω 0)) (hℬ f hf (ω 1)))
      (mul_nonneg (by norm_num) (add_nonneg (hb_nn (ω 0)) (hb_nn (ω 1))))).trans_eq (by simp)
  have hpi (i : Fin 2) : ∫ ω : Fin 2 → α, b (ω i) ∂(Measure.pi fun _ : Fin 2 ↦ μ) = ∫ x, b x ∂μ :=
    by simpa [(measurePreserving_eval (fun _ : Fin 2 ↦ μ) i).map_eq] using (integral_map
      (μ := Measure.pi fun _ : Fin 2 ↦ μ) (measurable_pi_apply i).aemeasurable
      hb_m.aestronglyMeasurable).symm
  refine (integral_mono Integrable.of_finite Integrable.of_finite hemp).trans_eq ?_
  rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite, hpi 0, hpi 1]
  ring

private def g0Fin34 : Fin 3 → Fin 4 → ℝ := fun x _ ↦ if x = 0 then 3 else 0
private def gSFin34 (S : Fin 4 → Bool) : Fin 3 → Fin 4 → ℝ :=
  fun x z ↦ if x = 0 then 1 else if x = 1 then (if S z then 2 else 1) else (if S z then 0 else 1)
private def 𝒢Fin34 : Set (Fin 3 → Fin 4 → ℝ) := insert g0Fin34 (Set.range gSFin34)

/-- Counterexample showing `IsCriticalRadius` for `Function.uncurry '' 𝒢` under
`jointXZMeasure μX PZ g₀` does not imply `IsCriticalRadius` for `condDensitySqNorm μX '' 𝒢`
under `PZ` (`Fin 3 × Fin 4`, `n = 2`, `δ = 1 / 2`). -/
theorem counterexample_chi2_critical_radius_sq_norm :
    ∃ (μX : Measure (Fin 3)) (PZ : Measure (Fin 4)) (g₀ : Fin 3 → Fin 4 → ℝ)
      (𝒢 : Set (Fin 3 → Fin 4 → ℝ)),
      IsProbabilityMeasure μX ∧ IsProbabilityMeasure PZ ∧ 𝒢.Finite ∧ g₀ ∈ 𝒢 ∧
      (∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ 3) ∧
      ProbabilityTheory.IsCriticalRadius (jointXZMeasure μX PZ g₀) 2
        (Function.uncurry '' 𝒢) (1 / 2) ∧
      ¬ ProbabilityTheory.IsCriticalRadius PZ 2 (condDensitySqNorm μX '' 𝒢) (1 / 2) := by
  have hμX := isProb_uniformFin3; have hPZ := isProb_uniformFin4
  have hg0 : IsCondDensity uniformFin3 g0Fin34 := ⟨Measurable.of_discrete, fun x _ ↦ by
    fin_cases x <;> norm_num [g0Fin34], fun _ ↦ by rw [integral_uniformFin3]; norm_num [g0Fin34]⟩
  have h𝒢_dens : ∀ g ∈ 𝒢Fin34, IsCondDensity uniformFin3 g ∧ ∀ x z, g x z ≤ 3 := by
    rintro g (rfl | ⟨S, rfl⟩)
    · exact ⟨hg0, fun x _ ↦ by fin_cases x <;> norm_num [g0Fin34]⟩
    · exact ⟨⟨Measurable.of_discrete,
        fun x z ↦ by fin_cases x <;> cases h : S z <;> simp [gSFin34, h],
        fun z ↦ by rw [integral_uniformFin3]; cases h : S z <;> simp [gSFin34, h] <;> norm_num⟩,
        fun x z ↦ by fin_cases x <;> cases h : S z <;> simp [gSFin34, h]; norm_num⟩
  let PXZ := jointXZMeasure uniformFin3 uniformFin4 g0Fin34
  have hPXZ := isProbabilityMeasure_jointXZMeasure uniformFin3 uniformFin4 hg0
  have hPXZ_int (F : Fin 3 × Fin 4 → ℝ) : ∫ p, F p ∂PXZ = ∫ z, F (0, z) ∂uniformFin4 := by
    rw [integral_jointXZMeasure uniformFin3 uniformFin4 hg0 Integrable.of_finite]
    congr 1; ext z; rw [integral_uniformFin3]; norm_num [g0Fin34]; ring
  have hae0 : ∀ᵐ p ∂PXZ, p.1 = 0 := by
    have h1 := (integral_eq_zero_iff_of_nonneg (fun p ↦ by dsimp only; split_ifs <;> norm_num)
      Integrable.of_finite).mp (show ∫ p : Fin 3 × Fin 4, (if p.1 = 0 then (0 : ℝ) else 1)
        ∂PXZ = 0 by rw [hPXZ_int]; simp)
    filter_upwards [h1] with p hp; by_contra hne; simp [hne] at hp
  have hcrit_g : ProbabilityTheory.IsCriticalRadius PXZ 2 (Function.uncurry '' 𝒢Fin34) (1 / 2) := by
    rw [ProbabilityTheory.isCriticalRadius_iff]; refine ⟨by norm_num, ?_⟩
    let ℬ := { f ∈ ProbabilityTheory.symmStarHull (Function.uncurry '' 𝒢Fin34) |
      ProbabilityTheory.l2Norm PXZ f ≤ 1 / 2 }
    have hemp_ae : ∀ᵐ ω : Fin 2 → Fin 3 × Fin 4 ∂(Measure.pi fun _ : Fin 2 ↦ PXZ),
        ProbabilityTheory.absEmpiricalRademacherComplexity ℬ ω ≤ 1 / 4 := by
      filter_upwards [((measurePreserving_eval (fun _ : Fin 2 ↦ PXZ) 0).quasiMeasurePreserving.ae
        hae0).and ((measurePreserving_eval (fun _ : Fin 2 ↦ PXZ) 1).quasiMeasurePreserving.ae
        hae0)] with ω ⟨hω0, hω1⟩
      rw [ProbabilityTheory.absEmpiricalRademacherComplexity_def, expect_sign_fin2,
        Fintype.card_fin]
      norm_num only [Nat.cast_ofNat]
      have hs (ε : Fin 2 → ℤˣ) (c : ℝ) (hc : (if ε 0 = ε 1 then (1 / 2 : ℝ) else 0) = c) : sSup
          ((fun f : Fin 3 × Fin 4 → ℝ ↦ |(1 / 2 : ℝ) * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (ω i)|)
          '' ℬ) ≤ c := hc ▸ Real.sSup_le (by
        rintro _ ⟨f, ⟨hf_sym, hf_l2⟩, rfl⟩
        obtain ⟨γ, _, _, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, rfl⟩ :=
          ProbabilityTheory.mem_symmStarHull_iff.mp hf_sym
        have hfc (z : Fin 4) : γ * (g₁ 0 z - g₂ 0 z) = γ * (g₁ 0 0 - g₂ 0 0) := by
          rcases hg₁ with rfl | ⟨_, rfl⟩ <;> rcases hg₂ with rfl | ⟨_, rfl⟩ <;> rfl
        have hbd : |γ * (g₁ 0 0 - g₂ 0 0)| ≤ 1 / 2 := abs_le.mpr (abs_le_of_sq_le_sq' (by
          have hl2 := pow_le_pow_left₀ (ProbabilityTheory.l2Norm_nonneg _ _) hf_l2 2
          rw [ProbabilityTheory.l2Norm_sq, hPXZ_int] at hl2
          simpa [hfc, integral_const, probReal_univ] using hl2) (by norm_num))
        have hfi (i : Fin 2) : γ * (g₁ (ω i).1 (ω i).2 - g₂ (ω i).1 (ω i).2) =
            γ * (g₁ 0 0 - g₂ 0 0) := by
          have hi : (ω i).1 = 0 := by fin_cases i <;> assumption
          rw [hi]; exact hfc (ω i).2
        dsimp only [Function.uncurry]; rw [Fin.sum_univ_two, hfi 0, hfi 1]; rw [abs_le] at hbd
        rcases Int.units_eq_one_or (ε 0) with e0 | e0 <;>
          rcases Int.units_eq_one_or (ε 1) with e1 | e1 <;>
          simp [e0, e1, abs_le] <;> constructor <;> linarith) (by split_ifs <;> norm_num)
      linarith [hs ![1, 1] (1 / 2) (by simp), hs ![1, -1] 0 (by simp),
        hs ![-1, 1] 0 (by simp), hs ![-1, -1] (1 / 2) (by simp)]
    rw [ProbabilityTheory.absPopulationRademacherComplexity_def]
    exact (integral_mono_ae Integrable.of_finite (integrable_const _) hemp_ae).trans_eq
      (by simp; norm_num)
  have hnot_sq : ¬ ProbabilityTheory.IsCriticalRadius uniformFin4 2
      (condDensitySqNorm uniformFin3 '' 𝒢Fin34) (1 / 2) := by
    intro hcrit
    let ℬ := { f ∈ ProbabilityTheory.symmStarHull (condDensitySqNorm uniformFin3 '' 𝒢Fin34) |
      ProbabilityTheory.l2Norm uniformFin4 f ≤ 1 / 2 }
    have hsq_eval (S : Fin 4 → Bool) (z : Fin 4) :
        condDensitySqNorm uniformFin3 (gSFin34 S) z = if S z then (5 / 3 : ℝ) else 1 := by
      rw [condDensitySqNorm_def, integral_uniformFin3]; cases h : S z <;> simp [gSFin34, h] <;>
        norm_num
    have hfb : ∀ f ∈ ℬ, ∀ w, |f w| ≤ 6 := fun f ⟨hf, _⟩ w ↦
      (ProbabilityTheory.abs_le_of_mem_symmStarHull (B := 3) (by
        rintro _ ⟨g, (rfl | ⟨S, rfl⟩), rfl⟩ y
        · rw [condDensitySqNorm_def, integral_uniformFin3]; norm_num [g0Fin34]
        · rw [hsq_eval]; split_ifs <;> norm_num) hf w).trans_eq (by norm_num)
    have hemp_lb (z : Fin 2 → Fin 4) (hzne : z 0 ≠ z 1) :
        (2 / 3 : ℝ) ≤ ProbabilityTheory.absEmpiricalRademacherComplexity ℬ z := by
      rw [ProbabilityTheory.absEmpiricalRademacherComplexity_def, expect_sign_eq_sum_fin2,
        Fintype.card_fin]
      have hsum_lb : (4 : ℝ) * (2 / 3 : ℝ) ≤ ∑ ε : Fin 2 → ℤˣ, sSup ((fun f : Fin 4 → ℝ ↦
          |(2 : ℝ)⁻¹ * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (z i)|) '' ℬ) := by
        calc (4 : ℝ) * (2 / 3 : ℝ) = ∑ _ : Fin 2 → ℤˣ, (2 / 3 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, card_sign_fin2, nsmul_eq_mul]; norm_num
          _ ≤ _ := Finset.sum_le_sum fun ε _ ↦ ?_
        let S₁ : Fin 4 → Bool := fun w ↦ (w = z 0 ∧ ε 0 = 1) ∨ (w = z 1 ∧ ε 1 = 1)
        let S₂ : Fin 4 → Bool := fun w ↦ (w = z 0 ∧ ε 0 = -1) ∨ (w = z 1 ∧ ε 1 = -1)
        let h : Fin 4 → ℝ := fun w ↦ condDensitySqNorm uniformFin3 (gSFin34 S₁) w -
          condDensitySqNorm uniformFin3 (gSFin34 S₂) w
        have hhi (i : Fin 2) : h (z i) = (2 / 3 : ℝ) * ((ε i : ℤ) : ℝ) := by
          dsimp only [h]; rw [hsq_eval, hsq_eval]; fin_cases i
          · rcases Int.units_eq_one_or (ε 0) with hε | hε <;> simp [S₁, S₂, hε, hzne] <;> norm_num
          · rcases Int.units_eq_one_or (ε 1) with hε | hε <;>
              simp [S₁, S₂, hε, hzne.symm] <;> norm_num
        have hh_l2 : ProbabilityTheory.l2Norm uniformFin4 h ≤ 1 / 2 := by
          rw [← sq_le_sq₀ (ProbabilityTheory.l2Norm_nonneg _ _) (by norm_num),
            ProbabilityTheory.l2Norm_sq, uniformFin4,
            integral_invCard (by decide) (Fintype.card_fin 4)]
          have hsum_sq : ∑ w : Fin 4, (h w) ^ 2 = 8 / 9 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (z 0)),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hzne.symm, Finset.mem_univ (z 1)⟩),
              Finset.sum_eq_zero (fun w hw ↦ by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
                simp [h, hsq_eval, S₁, S₂, hw.1, hw.2]), add_zero, hhi 0, hhi 1]
            rcases Int.units_eq_one_or (ε 0) with e0 | e0 <;>
              rcases Int.units_eq_one_or (ε 1) with e1 | e1 <;> simp [e0, e1] <;> norm_num
          rw [hsum_sq]; norm_num
        exact (show (2 / 3 : ℝ) = |(2 : ℝ)⁻¹ * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * h (z i)| by
          rw [Fin.sum_univ_two, hhi 0, hhi 1]; rcases Int.units_eq_one_or (ε 0) with e0 | e0 <;>
            rcases Int.units_eq_one_or (ε 1) with e1 | e1 <;> simp [e0, e1] <;> norm_num) ▸
          le_csSup (bddAbove_absRad_fin2 hfb z ε) ⟨h, ⟨ProbabilityTheory.sub_mem_symmStarHull
            ⟨gSFin34 S₁, Or.inr ⟨S₁, rfl⟩, rfl⟩ ⟨gSFin34 S₂, Or.inr ⟨S₂, rfl⟩, rfl⟩, hh_l2⟩, rfl⟩
      nlinarith
    have hpop_lb : (1 / 2 : ℝ) ≤ ProbabilityTheory.absPopulationRademacherComplexity (Fin 2)
        uniformFin4 ℬ := by
      rw [ProbabilityTheory.absPopulationRademacherComplexity_def,
        integral_fintype Integrable.of_finite]
      have hsing (z : Fin 2 → Fin 4) : (Measure.pi fun _ : Fin 2 ↦ uniformFin4).real {z} =
          1 / 16 := by
        rw [Measure.real, show ({z} : Set (Fin 2 → Fin 4)) = Set.univ.pi fun i ↦ {z i} from
          by ext w; simp [funext_iff], Measure.pi_pi]
        simp_rw [fun i : Fin 2 ↦ show uniformFin4 {z i} = (4 : ℝ≥0∞)⁻¹ by
          rw [uniformFin4, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]; norm_num,
          Fin.prod_univ_two]; norm_num
      have hsum12 : ∑ z : Fin 2 → Fin 4, (if z 0 ≠ z 1 then (1 / 16 : ℝ) * (2 / 3 : ℝ) else 0) =
          1 / 2 := by
        simp [Finset.sum_ite, show (Finset.univ.filter fun z : Fin 2 → Fin 4 ↦ z 0 ≠ z 1).card =
          12 by decide]; norm_num
      refine hsum12.ge.trans (Finset.sum_le_sum fun z _ ↦ ?_)
      rw [hsing, smul_eq_mul]; split_ifs with h
      · exact mul_le_mul_of_nonneg_left (hemp_lb z h) (by norm_num)
      · exact mul_nonneg (by norm_num)
          (ProbabilityTheory.absEmpiricalRademacherComplexity_nonneg _ _)
    linarith [hcrit.2]
  exact ⟨uniformFin3, uniformFin4, g0Fin34, 𝒢Fin34, hμX, hPZ,
    Set.finite_insert.mpr (Set.finite_range _), Or.inl rfl, h𝒢_dens, hcrit_g, hnot_sq⟩

private def g0Fin3U : Fin 3 → Unit → ℝ := fun x _ ↦ if x = 2 then 2 else 1 / 2
private def g1Fin3U : Fin 3 → Unit → ℝ :=
  fun x _ ↦ if x = 0 then 3 / 4 else if x = 1 then 1 / 4 else 2
private def 𝒢Fin3U : Set (Fin 3 → Unit → ℝ) := {g0Fin3U, g1Fin3U}
private def h1Fin3 : Fin 3 → ℝ := fun x ↦ if x = 0 then 2 else 0
private def ℋFin3 : Set (Fin 3 → ℝ) := {0, h1Fin3}

/-- Counterexample showing `IsCriticalRadius` on `(Function.uncurry '' 𝒢, ℋ)` does not imply
`IsCriticalRadius` on `condExpFn μX g₁ '' ℋ` for `g₁ ∈ 𝒢` (`Fin 3 × Unit`, `n = 2`,
`δ = 49 / 100`). -/
theorem counterexample_projected_class_critical_radius :
    ∃ (μX : Measure (Fin 3)) (PZ : Measure Unit) (g₀ g₁ : Fin 3 → Unit → ℝ)
      (𝒢 : Set (Fin 3 → Unit → ℝ)) (ℋ : Set (Fin 3 → ℝ)),
      IsProbabilityMeasure μX ∧ IsProbabilityMeasure PZ ∧ 𝒢 = {g₀, g₁} ∧
      (∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, (1 / 4 : ℝ) ≤ g x z ∧ g x z ≤ 2) ∧
      ℋ.Finite ∧ (0 : Fin 3 → ℝ) ∈ ℋ ∧ (∀ h ∈ ℋ, Measurable h ∧ ∀ x, |h x| ≤ 2) ∧
      ProbabilityTheory.IsCriticalRadius (jointXZMeasure μX PZ g₀) 2
        (Function.uncurry '' 𝒢) (49 / 100) ∧
      ProbabilityTheory.IsCriticalRadius (marginalXMeasure μX PZ g₀) 2 ℋ (49 / 100) ∧
      ¬ ProbabilityTheory.IsCriticalRadius PZ 2 (condExpFn μX g₁ '' ℋ) (49 / 100) := by
  have hμX := isProb_uniformFin3; let PZ : Measure Unit := Measure.dirac ()
  let PXZ := jointXZMeasure uniformFin3 PZ g0Fin3U
  let PX := marginalXMeasure uniformFin3 PZ g0Fin3U
  have hg0 : IsCondDensity uniformFin3 g0Fin3U := ⟨Measurable.of_discrete, fun x _ ↦ by
    fin_cases x <;> norm_num [g0Fin3U], fun _ ↦ by rw [integral_uniformFin3]; norm_num [g0Fin3U]⟩
  have hg1 : IsCondDensity uniformFin3 g1Fin3U := ⟨Measurable.of_discrete, fun x _ ↦ by
    fin_cases x <;> norm_num [g1Fin3U], fun _ ↦ by rw [integral_uniformFin3]; norm_num [g1Fin3U]⟩
  have hPXZ := isProbabilityMeasure_jointXZMeasure uniformFin3 PZ hg0
  have hPX := isProbabilityMeasure_marginalXMeasure uniformFin3 PZ hg0
  have h𝒢_dens : ∀ g ∈ 𝒢Fin3U, IsCondDensity uniformFin3 g ∧ ∀ x z, (1 / 4 : ℝ) ≤ g x z ∧
    g x z ≤ 2 := by rintro g (rfl | rfl) <;> [exact ⟨hg0, fun x _ ↦ by fin_cases x <;>
      norm_num [g0Fin3U]⟩; exact ⟨hg1, fun x _ ↦ by fin_cases x <;> norm_num [g1Fin3U]⟩]
  have hℋ_bdd : ∀ h ∈ ℋFin3, Measurable h ∧ ∀ x, |h x| ≤ 2 := by rintro h (rfl | rfl) <;>
    exact ⟨Measurable.of_discrete, fun x ↦ by fin_cases x <;> norm_num [h1Fin3]⟩
  have hcrit_g : ProbabilityTheory.IsCriticalRadius PXZ 2 (Function.uncurry '' 𝒢Fin3U) (49 / 100) :=
    by rw [ProbabilityTheory.isCriticalRadius_iff]; refine ⟨by norm_num, ?_⟩
       let d₀ : Fin 3 × Unit → ℝ := fun p ↦ if p.1 = 2 then 0 else 1 / 4
       refine (absPopRad_fin2_le PXZ d₀ (fun p ↦ by dsimp [d₀]; split_ifs <;> norm_num)
         Measurable.of_discrete ?_).trans ?_
       · rintro f ⟨hf_sym, _⟩ ⟨x, u⟩
         obtain ⟨γ, ⟨hγ0, hγ1⟩, _, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, rfl⟩ :=
           ProbabilityTheory.mem_symmStarHull_iff.mp hf_sym
         dsimp only; rw [abs_mul, abs_of_nonneg hγ0]
         have h14 : |g₁ x u - g₂ x u| ≤ d₀ (x, u) := by rcases hg₁ with rfl | rfl <;>
           rcases hg₂ with rfl | rfl <;> fin_cases x <;> norm_num [g0Fin3U, g1Fin3U, d₀]
         exact (mul_le_mul_of_nonneg_left h14 hγ0).trans
           (mul_le_of_le_one_left (by dsimp [d₀]; split_ifs <;> norm_num) hγ1)
       · rw [integral_jointXZMeasure uniformFin3 PZ hg0 Integrable.of_finite]
         simp only [PZ, integral_dirac]; rw [integral_uniformFin3]; norm_num [g0Fin3U, d₀]
  have hcrit_h : ProbabilityTheory.IsCriticalRadius PX 2 ℋFin3 (49 / 100) := by
    rw [ProbabilityTheory.isCriticalRadius_iff]; refine ⟨by norm_num, ?_⟩
    let M : ℝ := Real.sqrt (6 * (49 / 100 : ℝ) ^ 2)
    let e₀ : Fin 3 → ℝ := fun x ↦ if x = 0 then M else 0
    refine (absPopRad_fin2_le PX e₀ (fun x ↦ by dsimp [e₀, M]; split_ifs <;> positivity)
      Measurable.of_discrete ?_).trans ?_
    · rintro f ⟨hf_sym, hf_l2⟩ x
      obtain ⟨γ, _, u, hu, v, hv, rfl⟩ := ProbabilityTheory.mem_symmStarHull_iff.mp hf_sym
      have h12 : γ * (u 1 - v 1) = 0 ∧ γ * (u 2 - v 2) = 0 := by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [h1Fin3]
      have hl2 : (1 / 6 : ℝ) * (γ * (u 0 - v 0)) ^ 2 ≤ (49 / 100 : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ (ProbabilityTheory.l2Norm_nonneg _ _) hf_l2 2
        rw [ProbabilityTheory.l2Norm_sq, integral_marginalXMeasure uniformFin3 PZ hg0
          Measurable.of_discrete (C := 16) (fun y ↦ by
            have hfb := ProbabilityTheory.abs_le_of_mem_symmStarHull
              (fun h hh w ↦ (hℋ_bdd h hh).2 w) hf_sym y
            rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hfb 2).trans (by norm_num))] at h
        simp only [PZ, integral_dirac] at h; rw [integral_uniformFin3] at h
        norm_num [g0Fin3U, h12.1, h12.2] at h; linarith
      have hf0 : |γ * (u 0 - v 0)| ≤ M := abs_le.mpr (abs_le_of_sq_le_sq'
        (by rw [Real.sq_sqrt (by norm_num)]; linarith) (Real.sqrt_nonneg _))
      fin_cases x; exacts [hf0, by simp [e₀, h12.1], by simp [e₀, h12.2]]
    · rw [integral_marginalXMeasure uniformFin3 PZ hg0 Measurable.of_discrete (C := M) (fun x ↦ by
        dsimp [e₀, M]
        split_ifs <;> [rw [abs_of_nonneg (Real.sqrt_nonneg _)]; (rw [abs_zero]; positivity)])]
      simp only [PZ, integral_dirac]; rw [integral_uniformFin3]
      have hM2 : M ^ 2 = 6 * (49 / 100 : ℝ) ^ 2 := Real.sq_sqrt (by norm_num)
      have hfin : ((1 / 3 : ℝ) * (g0Fin3U 0 () * e₀ 0 + g0Fin3U 1 () * e₀ 1 +
          g0Fin3U 2 () * e₀ 2)) ^ 2 ≤ ((49 / 100 : ℝ) ^ 2) ^ 2 := by
        norm_num [g0Fin3U, e₀]; nlinarith [hM2]
      nlinarith [Real.sqrt_nonneg (6 * (49 / 100 : ℝ) ^ 2)]
  have hnot_Z : ¬ ProbabilityTheory.IsCriticalRadius PZ 2
      (condExpFn uniformFin3 g1Fin3U '' ℋFin3) (49 / 100) := by
    intro hcrit
    let ℬ := { f ∈ ProbabilityTheory.symmStarHull (condExpFn uniformFin3 g1Fin3U '' ℋFin3) |
      ProbabilityTheory.l2Norm PZ f ≤ 49 / 100 }
    have hTh1 : condExpFn uniformFin3 g1Fin3U h1Fin3 = fun _ ↦ 1 / 2 := by
      ext _; rw [condExpFn_apply, integral_uniformFin3]; norm_num [g1Fin3U, h1Fin3]
    let f₀ : Unit → ℝ := fun _ ↦ 49 / 100
    have hf₀_mem : f₀ ∈ ℬ := ⟨ProbabilityTheory.mem_symmStarHull_iff.mpr ⟨49 / 50,
      ⟨by norm_num, by norm_num⟩, condExpFn uniformFin3 g1Fin3U h1Fin3, ⟨h1Fin3, Or.inr rfl, rfl⟩,
      condExpFn uniformFin3 g1Fin3U 0, ⟨0, Or.inl rfl, rfl⟩,
      by ext _; rw [hTh1, condExpFn_zero]; norm_num [f₀]⟩,
      ProbabilityTheory.l2Norm_le_of_forall_abs_le measurable_const (by norm_num)
        fun _ ↦ by norm_num [f₀]⟩
    have hfb : ∀ f ∈ ℬ, ∀ w, |f w| ≤ 4 := fun f ⟨hf, _⟩ w ↦
      (ProbabilityTheory.abs_le_of_mem_symmStarHull (B := 2) (by
        rintro _ ⟨h, hh, rfl⟩ u; exact abs_condExpFn_le uniformFin3 hg1 (hℋ_bdd h hh).1
          (hℋ_bdd h hh).2 u) hf w).trans_eq (by norm_num)
    have hemp_lb (z : Fin 2 → Unit) : (49 / 200 : ℝ) ≤
        ProbabilityTheory.absEmpiricalRademacherComplexity ℬ z := by
      rw [ProbabilityTheory.absEmpiricalRademacherComplexity_def, expect_sign_fin2,
        Fintype.card_fin]
      have hs (ε : Fin 2 → ℤˣ) (hε : ε 0 = ε 1) : (49 / 100 : ℝ) ≤ sSup ((fun f : Unit → ℝ ↦
          |(2 : ℝ)⁻¹ * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (z i)|) '' ℬ) :=
        (show (49 / 100 : ℝ) = |(2 : ℝ)⁻¹ * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f₀ (z i)| by
          rw [Fin.sum_univ_two, ← hε]; rcases Int.units_eq_one_or (ε 0) with h | h <;>
            simp [h, f₀] <;> norm_num) ▸ le_csSup (bddAbove_absRad_fin2 hfb z _) ⟨f₀, hf₀_mem, rfl⟩
      have hnn (ε : Fin 2 → ℤˣ) : 0 ≤ sSup ((fun f : Unit → ℝ ↦
          |(2 : ℝ)⁻¹ * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * f (z i)|) '' ℬ) :=
        Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _
      linarith [hs ![1, 1] rfl, hs ![-1, -1] rfl, hnn ![1, -1], hnn ![-1, 1]]
    have hpop_lb : (49 / 200 : ℝ) ≤
        ProbabilityTheory.absPopulationRademacherComplexity (Fin 2) PZ ℬ := by
      rw [ProbabilityTheory.absPopulationRademacherComplexity_def]
      calc (49 / 200 : ℝ) = ∫ _ : Fin 2 → Unit, (49 / 200 : ℝ) ∂(Measure.pi fun _ ↦ PZ) := by simp
        _ ≤ _ := integral_mono (integrable_const _) Integrable.of_finite hemp_lb
    linarith [hcrit.2]
  exact ⟨uniformFin3, PZ, g0Fin3U, g1Fin3U, 𝒢Fin3U, ℋFin3, hμX, inferInstance, rfl, h𝒢_dens,
    Set.finite_insert.mpr (Set.finite_singleton _), Or.inl rfl, hℋ_bdd, hcrit_g, hcrit_h, hnot_Z⟩

end ProjectedClassCriticalRadiusCounterexamples

end Papers.arxiv_2403_04236
