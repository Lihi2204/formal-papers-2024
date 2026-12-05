module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimal Communication-Cost Statistical Learning", arXiv:2406.08193 (v1),
   https://arxiv.org/abs/2406.08193v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08193.PACBayesBound

import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Stream-ORC Theorem 1 Part ii Generalization Bounds

This module proves Theorem 1 Part ii, the Remark 3 zero-distortion
corollary, and the fixed-$N$ samplewise decomposition (`decodedQuantizedGenSqGap`) for
`arXiv:2406.08193v1` (Section III lines 139–171, Section V Part ii lines 295–326).

## Main declarations

* `Papers.arxiv_2406_08193.orcStreamGenError`
* `Papers.arxiv_2406_08193.integral_orcExpectation_sq_genError_le`
* `Papers.arxiv_2406_08193.integral_mrcExpectation_sq_genError_le`
* `Papers.arxiv_2406_08193.orcStreamGenError_eq_integral_orcExpectation`
* `Papers.arxiv_2406_08193.thm1_part_ii_genError`
* `Papers.arxiv_2406_08193.thm1_part_ii_genError_noPrecision`
* `Papers.arxiv_2406_08193.decodedQuantizedGenSqGap`
* `Papers.arxiv_2406_08193.thm1_part_ii_genError_samplewise`
-/

public section

noncomputable section

namespace Papers.arxiv_2406_08193

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2406_08193

section StreamORCGeneralization

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] [NormedAddCommGroup W]

omit [MeasurableSpace Z] [NormedAddCommGroup W] in
/-- Measurability of the codebook importance-weight sum $\sum_i \rho_w(c_i)$. -/
theorem measurable_sum_rnDensity {M : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) :
    Measurable (fun c : Fin M → W ↦ ∑ i : Fin M, rnDensity P Q w (c i)) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_rnDensity P Q w).comp (measurable_pi_apply i)

omit [MeasurableSpace Z] [NormedAddCommGroup W] in
/-- Measurability of `orcExpectation P Q w c (F c)` when each coordinate map is measurable. -/
theorem measurable_orcExpectation {M : ℕ} [NeZero M] (P : Kernel W W) (Q : Measure W) (w : W)
    {F : (Fin M → W) → Fin M → ℝ} (hF : ∀ k, Measurable (fun c ↦ F c k)) :
    Measurable (fun c ↦ orcExpectation P Q w c (F c)) := by
  simp_rw [orcExpectation_def]
  refine Measurable.ite ((measurable_sum_rnDensity P Q w) (measurableSet_singleton 0)) (hF 0) ?_
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    (hF i).mul ((measurable_rnDensity P Q w).comp (measurable_pi_apply i))).div
    (measurable_sum_rnDensity P Q w)

omit [MeasurableSpace Z] [NormedAddCommGroup W] in
/-- Interval preservation for `orcExpectation`. -/
theorem orcExpectation_mem_Icc {M : ℕ} [NeZero M] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin M → W) {f : Fin M → ℝ} {a b : ℝ} (hf : ∀ k, f k ∈ Icc a b) :
    orcExpectation P Q w c f ∈ Icc a b :=
  ⟨(orcExpectation_const P Q w c a).symm.trans_le (orcExpectation_mono P Q w c fun k ↦ (hf k).1),
    (orcExpectation_mono P Q w c fun k ↦ (hf k).2).trans_eq (orcExpectation_const P Q w c b)⟩

/-- Stream-ORC expected generalization error on the unclipped stream codebook
$M_w = \lceil e^{L_w + t} \rceil$ (`orcStreamSize P Q t w`, `main.tex`, Eqs. (6), (10)). -/
def orcStreamGenError {n : ℕ} (μ : Measure Z) (ℓ : Z → W → ℝ) (P : Kernel W W) (Q : Measure W)
    (t : ℝ) (W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W) (s : Fin n → Z) (w : W) : ℝ :=
  let M_w := orcStreamSize P Q t w
  have : NeZero M_w := ⟨Nat.ne_of_gt (one_le_orcStreamSize P Q t w)⟩
  ∫ p : (ℕ → W) × (Fin M_w → ℝ),
    genError μ ℓ s
      (decodeModel (streamPrefix M_w p.1) (orcEncoder P Q w (streamPrefix M_w p.1) p.2)
        (W_e M_w w (streamPrefix M_w p.1) (orcEncoder P Q w (streamPrefix M_w p.1) p.2)))
    ∂((streamCodebookMeasure Q).prod (orcGumbelTupleLaw M_w))

/-- Definitional unfolding of `orcStreamGenError`. -/
theorem orcStreamGenError_def {n : ℕ} (μ : Measure Z) (ℓ : Z → W → ℝ) (P : Kernel W W)
    (Q : Measure W) (t : ℝ) (W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W) (s : Fin n → Z)
    (w : W) :
    orcStreamGenError μ ℓ P Q t W_e s w =
      let M_w := orcStreamSize P Q t w
      have : NeZero M_w := ⟨Nat.ne_of_gt (one_le_orcStreamSize P Q t w)⟩
      ∫ p : (ℕ → W) × (Fin M_w → ℝ),
        genError μ ℓ s
          (decodeModel (streamPrefix M_w p.1) (orcEncoder P Q w (streamPrefix M_w p.1) p.2)
            (W_e M_w w (streamPrefix M_w p.1) (orcEncoder P Q w (streamPrefix M_w p.1) p.2)))
        ∂((streamCodebookMeasure Q).prod (orcGumbelTupleLaw M_w)) := by rfl

variable [OpensMeasurableSpace W]

/-- Codebook-averaged importance-sampling bound for `orcExpectation` (`main.tex`, lines 298–301).
-/
theorem integral_orcExpectation_sq_genError_le (μ : Measure Z) [IsProbabilityMeasure μ] {n M : ℕ}
    [NeZero M] (hn : 1 ≤ n) (hM : 1 ≤ M) (P : Kernel W W) (Q : Measure W)
    [IsProbabilityMeasure Q] {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (s : Fin n → Z) (w : W) :
    ∫ c : Fin M → W, orcExpectation P Q w c (fun k ↦ genError μ ℓ s (c k) ^ 2)
        ∂codebookMeasure Q M ≤
      (Real.log (M : ℝ) + Real.log (pacBayesExpMoment μ ℓ Q s)) / (2 * (n : ℝ) - 1) := by
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have ha_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hgen_m : Measurable (fun w' : W ↦ genError μ ℓ s w' ^ 2) :=
    ((measurable_genErr μ hℓ hL hL_nn hℓ_meas).comp
      (measurable_const.prodMk measurable_id)).pow_const 2
  have hsq_le1 : ∀ w', genError μ ℓ s w' ^ 2 ≤ 1 := fun w' ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hℓ.abs_genError_le_one (μ := μ) s w') 2
  let e_fn : W → ℝ := fun w' ↦ Real.exp ((2 * (n : ℝ) - 1) * genError μ ℓ s w' ^ 2)
  let Y : (Fin M → W) → ℝ := fun c ↦ (M : ℝ)⁻¹ * ∑ k : Fin M, e_fn (c k)
  have he_m : Measurable e_fn := Real.measurable_exp.comp (measurable_const.mul hgen_m)
  have hY_meas : Measurable Y := Measurable.const_mul
    (Finset.measurable_sum Finset.univ fun k _ ↦ he_m.comp (measurable_pi_apply k)) _
  have hY_Icc : ∀ c, Y c ∈ Icc (1 : ℝ) (Real.exp (2 * (n : ℝ) - 1)) := fun c ↦ by
    have hk_le : ∀ k : Fin M, e_fn (c k) ≤ Real.exp (2 * (n : ℝ) - 1) := fun k ↦
      Real.exp_le_exp.mpr (by nlinarith [hsq_le1 (c k)])
    exact ⟨calc (1 : ℝ) = (M : ℝ)⁻¹ * ∑ _k : Fin M, (1 : ℝ) := by simp [hM_pos.ne']
        _ ≤ Y c := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            Real.one_le_exp (mul_nonneg ha_pos.le (sq_nonneg _))) (inv_nonneg.mpr hM_pos.le),
      calc Y c ≤ (M : ℝ)⁻¹ * ∑ _k : Fin M, Real.exp (2 * (n : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hk_le k)
              (inv_nonneg.mpr hM_pos.le)
        _ = Real.exp (2 * (n : ℝ) - 1) := by simp [hM_pos.ne']⟩
  have hY_int : Integrable Y (codebookMeasure Q M) :=
    Integrable.of_mem_Icc 1 (Real.exp (2 * (n : ℝ) - 1)) hY_meas.aemeasurable (ae_of_all _ hY_Icc)
  have hlogY_int : Integrable (fun c ↦ Real.log (Y c)) (codebookMeasure Q M) :=
    Integrable.of_mem_Icc 0 (2 * (n : ℝ) - 1) (Real.measurable_log.comp hY_meas).aemeasurable
      (ae_of_all _ fun c ↦ ⟨Real.log_nonneg (hY_Icc c).1,
        (Real.log_le_log (zero_lt_one.trans_le (hY_Icc c).1) (hY_Icc c).2).trans_eq
          (Real.log_exp _)⟩)
  have he_int : Integrable e_fn Q := Integrable.of_mem_Icc 0 (Real.exp (2 * (n : ℝ) - 1))
    he_m.aemeasurable (ae_of_all _ fun w' ↦ ⟨Real.exp_nonneg _,
      Real.exp_le_exp.mpr (by nlinarith [hsq_le1 w'])⟩)
  have hY_mean : ∫ c, Y c ∂codebookMeasure Q M = pacBayesExpMoment μ ℓ Q s := by
    dsimp [Y]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ by
      rw [codebookMeasure_def]
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ Q)
        k).integrable_comp_of_integrable he_int]
    simp_rw [fun k : Fin M ↦ integral_eval_codebookMeasure Q k he_int.aestronglyMeasurable]
    simp [hM_pos.ne', pacBayesExpMoment_def, e_fn]
  have hM_s_pos : 0 < pacBayesExpMoment μ ℓ Q s :=
    zero_lt_one.trans_le (pacBayesExpMoment_mem_Icc μ hn Q hℓ hL hL_nn hℓ_meas s).1
  have hlogY_le : ∫ c, Real.log (Y c) ∂codebookMeasure Q M ≤
      Real.log (pacBayesExpMoment μ ℓ Q s) := by
    have hpt : ∀ c, Real.log (Y c) ≤
        Real.log (pacBayesExpMoment μ ℓ Q s) + Y c / pacBayesExpMoment μ ℓ Q s - 1 := fun c ↦ by
      have hYc_pos : 0 < Y c := zero_lt_one.trans_le (hY_Icc c).1
      have h1 := Real.log_le_sub_one_of_pos (div_pos hYc_pos hM_s_pos)
      rw [Real.log_div hYc_pos.ne' hM_s_pos.ne'] at h1; linarith
    have hmono := integral_mono hlogY_int
      (((integrable_const _).fun_add (hY_int.div_const _)).sub (integrable_const 1)) hpt
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_sub ((integrable_const _).fun_add (hY_int.div_const _)) (integrable_const 1),
      integral_add (integrable_const _) (hY_int.div_const _), integral_div, hY_mean,
      div_self hM_s_pos.ne', integral_const, integral_const, probReal_univ, one_smul,
      one_smul] at hmono
    linarith
  have horc_int : Integrable (fun c : Fin M → W ↦
      orcExpectation P Q w c (fun k ↦ genError μ ℓ s (c k) ^ 2)) (codebookMeasure Q M) :=
    Integrable.of_mem_Icc 0 1 (measurable_orcExpectation P Q w fun k ↦
      hgen_m.comp (measurable_pi_apply k)).aemeasurable
      (ae_of_all _ fun c ↦ orcExpectation_mem_Icc P Q w c fun k ↦ ⟨sq_nonneg _, hsq_le1 (c k)⟩)
  rw [le_div_iff₀' ha_pos, ← integral_const_mul]
  have hmono := integral_mono (horc_int.const_mul _) ((integrable_const _).fun_add hlogY_int)
    fun c : Fin M → W ↦ by
      rw [← orcExpectation_const_mul]
      exact orcExpectation_le_log_card_add_log_avg_exp hM P Q w c
        (fun k ↦ mul_nonneg ha_pos.le (sq_nonneg _))
  rw [integral_add (integrable_const _) hlogY_int, integral_const, probReal_univ, one_smul] at hmono
  linarith

/-- Codebook-averaged importance-sampling bound for `mrcExpectation` (`main.tex`, lines 298–301).
-/
theorem integral_mrcExpectation_sq_genError_le (μ : Measure Z) [IsProbabilityMeasure μ] {n M : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (P : Kernel W W) (Q : Measure W) [IsProbabilityMeasure Q]
    {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ) (hL : IsHypothesisLipschitzLoss ℓ L)
    (hL_nn : 0 ≤ L) (hℓ_meas : Measurable (Function.uncurry ℓ)) (s : Fin n → Z) (w : W) :
    ∫ c : Fin M → W, mrcExpectation P Q w c (fun k ↦ genError μ ℓ s (c k) ^ 2)
        ∂codebookMeasure Q M ≤
      (Real.log (M : ℝ) + Real.log (pacBayesExpMoment μ ℓ Q s)) / (2 * (n : ℝ) - 1) := by
  have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  have hgen_m : Measurable (fun w' : W ↦ genError μ ℓ s w' ^ 2) :=
    ((measurable_genErr μ hℓ hL hL_nn hℓ_meas).comp
      (measurable_const.prodMk measurable_id)).pow_const 2
  have hmrc_int : Integrable (fun c : Fin M → W ↦
      mrcExpectation P Q w c (fun k ↦ genError μ ℓ s (c k) ^ 2)) (codebookMeasure Q M) :=
    Integrable.of_mem_Icc 0 1 ((Finset.measurable_sum Finset.univ fun k _ ↦
      (hgen_m.comp (measurable_pi_apply k)).mul
        ((measurable_rnDensity P Q w).comp (measurable_pi_apply k))).div
      (measurable_sum_rnDensity P Q w)).aemeasurable (ae_of_all _ fun c ↦
      ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _)
          (rnDensity_nonneg P Q w (c i)))
        (Finset.sum_nonneg fun i _ ↦ rnDensity_nonneg P Q w (c i)), by
        by_cases hsum : ∑ i : Fin M, rnDensity P Q w (c i) = 0
        · change (∑ i : Fin M, _ * rnDensity P Q w (c i)) /
              ∑ i : Fin M, rnDensity P Q w (c i) ≤ 1; simp [hsum]
        · exact (mrcExpectation_mono P Q w c fun k ↦ by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
              (hℓ.abs_genError_le_one (μ := μ) s (c k)) 2).trans_eq
            (mrcExpectation_const P Q w c 1 hsum)⟩)
  have horc_int : Integrable (fun c : Fin M → W ↦
      orcExpectation P Q w c (fun k ↦ genError μ ℓ s (c k) ^ 2)) (codebookMeasure Q M) :=
    Integrable.of_mem_Icc 0 1
      (measurable_orcExpectation P Q w fun k ↦ hgen_m.comp (measurable_pi_apply k)).aemeasurable
      (ae_of_all _ fun c ↦ orcExpectation_mem_Icc P Q w c fun k ↦ ⟨sq_nonneg _, by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (hℓ.abs_genError_le_one (μ := μ) s (c k)) 2⟩)
  exact (integral_mono hmrc_int horc_int fun c ↦
    mrcExpectation_le_orcExpectation_of_nonneg P Q w c fun _ ↦ sq_nonneg _).trans
    (integral_orcExpectation_sq_genError_le μ hn hM P Q hℓ hL hL_nn hℓ_meas s w)

/-- Exact ORC-to-MRC bridge identity for `orcStreamGenError` under permutation-equivariant
precision refinement. -/
theorem orcStreamGenError_eq_integral_orcExpectation {n : ℕ} (μ : Measure Z)
    [IsProbabilityMeasure μ] (P : Kernel W W) (Q : Measure W) [IsProbabilityMeasure Q]
    {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ) (hL : IsHypothesisLipschitzLoss ℓ L)
    (hL_nn : 0 ≤ L) (hℓ_meas : Measurable (Function.uncurry ℓ)) (t : ℝ)
    {W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W} (hW_perm : IsPermEquivariantPrecision W_e)
    (hW_dec : ∀ (m : ℕ) (w : W) (k : Fin m),
      Measurable (fun c' : Fin m → W ↦ decodeModel c' k (W_e m w c' k)))
    (s : Fin n → Z) (w : W) :
    orcStreamGenError μ ℓ P Q t W_e s w =
      let M_w := orcStreamSize P Q t w
      have : NeZero M_w := ⟨Nat.ne_of_gt (one_le_orcStreamSize P Q t w)⟩
      ∫ c' : Fin M_w → W,
        orcExpectation P Q w c' (fun k ↦ genError μ ℓ s (decodeModel c' k (W_e M_w w c' k)))
        ∂(codebookMeasure Q M_w) := by
  let M_w := orcStreamSize P Q t w
  have : NeZero M_w := ⟨Nat.ne_of_gt (one_le_orcStreamSize P Q t w)⟩
  have hgen_s : Measurable (fun w' : W ↦ genError μ ℓ s w') :=
    (measurable_genErr μ hℓ hL hL_nn hℓ_meas).comp (measurable_const.prodMk measurable_id)
  rw [orcStreamGenError_def]
  exact integral_streamOrcEncoder_permEquiv_eq_orcExpectation P Q w
    (F := fun c' k ↦ genError μ ℓ s (decodeModel c' k (W_e M_w w c' k)))
    (fun k ↦ hgen_s.comp (hW_dec M_w w k))
    ⟨1, fun c' k ↦ hℓ.abs_genError_le_one (μ := μ) s _⟩
    (fun c' σ k ↦ by
      simp only [decodeModel_def, Function.comp_apply,
        (isPermEquivariantPrecision_iff W_e).mp hW_perm M_w w c' σ k])

private theorem integral_lt_of_ae_lt {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hlt : ∀ᵐ x ∂ν, f x < g x) : ∫ x, f x ∂ν < ∫ x, g x ∂ν := by
  by_contra hnot
  have hle : ∫ x, (g x - f x) ∂ν ≤ 0 := by rw [integral_sub hg hf]; linarith
  have hnn : 0 ≤ᵐ[ν] fun x ↦ g x - f x := hlt.mono fun _ hx ↦ (sub_pos.mpr hx).le
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn (hg.sub hf)).mp
    (le_antisymm hle (integral_nonneg_of_ae hnn))
  have hfalse : ∀ᵐ _x ∂ν, False := by
    filter_upwards [hlt, hae0] with x hx hx0
    change g x - f x = 0 at hx0; linarith
  have h0 : ν univ = 0 := by simpa using ae_iff.mp hfalse
  exact one_ne_zero (measure_univ.symm.trans h0)

omit [MeasurableSpace Z] [NormedAddCommGroup W] [OpensMeasurableSpace W] in
private lemma log_orcStreamSize_le_of_ne_top (P : Kernel W W) (Q : Measure W) {t : ℝ} (ht : 0 ≤ t)
    (w : W) (hkl : klDiv (P w) Q ≠ ⊤) :
    Real.log (orcStreamSize P Q t w : ℝ) ≤ pointwiseKL P Q w + t + Real.log 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h1 : ENNReal.ofReal (Real.log (orcStreamSize P Q t w : ℝ)) ≤
      klDiv (P w) Q + ENNReal.ofReal (t + Real.log 2) := by
    refine (ENNReal.ofReal_le_ofReal (log_orcStreamSize_le P Q ht w)).trans ?_
    have hkl_ofReal : ENNReal.ofReal (pointwiseKL P Q w) = klDiv (P w) Q :=
      ENNReal.ofReal_toReal hkl
    rw [add_assoc, ENNReal.ofReal_add (pointwiseKL_nonneg P Q w) (add_nonneg ht hlog2), hkl_ofReal]
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hkl, ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_ofReal (Real.log_nonneg (Nat.one_le_cast.mpr (one_le_orcStreamSize P Q t w))),
    ENNReal.toReal_add hkl ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (add_nonneg ht hlog2)] at h2
  change Real.log (orcStreamSize P Q t w : ℝ) ≤ pointwiseKL P Q w + (t + Real.log 2) at h2
  linarith

private theorem sq_orcStreamGenError_le (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 1 ≤ n) (P : Kernel W W) (Q : Measure W) [IsProbabilityMeasure Q] {ℓ : Z → W → ℝ}
    {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ) (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) {W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W}
    (hW_perm : IsPermEquivariantPrecision W_e)
    (hW_dec : ∀ (m : ℕ) (w : W) (k : Fin m),
      Measurable (fun c' : Fin m → W ↦ decodeModel c' k (W_e m w c' k)))
    (hW_norm : ∀ (m : ℕ) (w : W) (k : Fin m),
      Measurable (fun c' : Fin m → W ↦ ‖W_e m w c' k‖))
    {t : ℝ} (ht : 0 ≤ t) (hkl : ∀ w, klDiv (P w) Q ≠ ⊤) {α : W → ℝ} (hα : ∀ w, 0 ≤ α w)
    (s : Fin n → Z) (w : W) :
    orcStreamGenError μ ℓ P Q t W_e s w ^ 2 ≤
      (pointwiseKL P Q w + t + Real.log 2 + Real.log (pacBayesExpMoment μ ℓ Q s)) /
        (2 * (n : ℝ) - 1) + orcStreamDistortionBound P Q L t W_e α w := by
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have ha_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  set M_w := orcStreamSize P Q t w
  have hM_ge : 1 ≤ M_w := one_le_orcStreamSize P Q t w
  have : NeZero M_w := ⟨Nat.ne_of_gt hM_ge⟩
  have hgen_s : Measurable (fun w' : W ↦ genError μ ℓ s w') :=
    (measurable_genErr μ hℓ hL hL_nn hℓ_meas).comp (measurable_const.prodMk measurable_id)
  have hℓ_int : ∀ w' : W, Integrable (fun z ↦ ℓ z w') μ := fun w' ↦ hℓ.integrable
    (hℓ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  let g₁ : (Fin M_w → W) → ℝ := fun c' ↦
    orcExpectation P Q w c' (fun k ↦ genError μ ℓ s (decodeModel c' k (W_e M_w w c' k)))
  let g₂ : (Fin M_w → W) → ℝ := fun c' ↦
    orcExpectation P Q w c' (fun k ↦ genError μ ℓ s (decodeModel c' k (W_e M_w w c' k)) ^ 2)
  let g₀ : (Fin M_w → W) → ℝ := fun c' ↦
    orcExpectation P Q w c' (fun k ↦ genError μ ℓ s (c' k) ^ 2)
  let gap : (Fin M_w → W) → ℝ := fun c' ↦
    orcExpectation P Q w c' (fun k ↦
      genError μ ℓ s (decodeModel c' k (W_e M_w w c' k)) ^ 2 - genError μ ℓ s (c' k) ^ 2)
  have hsq_bd : ∀ w', genError μ ℓ s w' ^ 2 ∈ Icc (0 : ℝ) 1 := fun w' ↦ ⟨sq_nonneg _, by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (hℓ.abs_genError_le_one (μ := μ) s w') 2⟩
  have hg₁_m : Measurable g₁ := measurable_orcExpectation P Q w fun k ↦ hgen_s.comp (hW_dec M_w w k)
  have hg₁_lp2 : MemLp g₁ 2 (codebookMeasure Q M_w) :=
    (memLp_two_iff_integrable_sq hg₁_m.aestronglyMeasurable).mpr
      (Integrable.of_mem_Icc 0 1 (hg₁_m.pow_const 2).aemeasurable (ae_of_all _ fun c' ↦
        ⟨sq_nonneg _, (sq_orcExpectation_le P Q w c' _).trans
          (orcExpectation_mem_Icc P Q w c' fun k ↦ hsq_bd _).2⟩))
  have hg₂_int : Integrable g₂ (codebookMeasure Q M_w) :=
    Integrable.of_mem_Icc 0 1 (measurable_orcExpectation P Q w fun k ↦
      (hgen_s.pow_const 2).comp (hW_dec M_w w k)).aemeasurable
      (ae_of_all _ fun c' ↦ orcExpectation_mem_Icc P Q w c' fun k ↦ hsq_bd _)
  have hg₀_int : Integrable g₀ (codebookMeasure Q M_w) :=
    Integrable.of_mem_Icc 0 1 (measurable_orcExpectation P Q w fun k ↦
      (hgen_s.pow_const 2).comp (measurable_pi_apply k)).aemeasurable
      (ae_of_all _ fun c' ↦ orcExpectation_mem_Icc P Q w c' fun k ↦ hsq_bd _)
  have horc_eq : orcStreamGenError μ ℓ P Q t W_e s w = ∫ c', g₁ c' ∂codebookMeasure Q M_w :=
    orcStreamGenError_eq_integral_orcExpectation μ P Q hℓ hL hL_nn hℓ_meas t hW_perm hW_dec s w
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hg₁_lp2
    (memLp_const (1 : ℝ) (μ := codebookMeasure Q M_w))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
  have hcs2 : (∫ c', g₁ c' ∂codebookMeasure Q M_w) ^ 2 ≤ ∫ c', g₂ c' ∂codebookMeasure Q M_w :=
    hcs.trans (integral_mono hg₁_lp2.integrable_sq hg₂_int fun c' ↦ sq_orcExpectation_le P Q w c' _)
  have hgap_eq : ∀ c', gap c' = g₂ c' - g₀ c' := fun c' ↦ orcExpectation_sub P Q w c' _ _
  have hgap_int : Integrable gap (codebookMeasure Q M_w) :=
    (hg₂_int.sub hg₀_int).congr (ae_of_all _ fun c' ↦ (hgap_eq c').symm)
  have hdecomp : ∫ c', g₂ c' ∂codebookMeasure Q M_w =
      ∫ c', g₀ c' ∂codebookMeasure Q M_w + ∫ c', gap c' ∂codebookMeasure Q M_w := by
    rw [integral_congr_ae (ae_of_all _ hgap_eq), integral_sub hg₂_int hg₀_int]; ring
  have h1 : ∫ c', g₀ c' ∂codebookMeasure Q M_w ≤
      (pointwiseKL P Q w + t + Real.log 2 + Real.log (pacBayesExpMoment μ ℓ Q s)) /
        (2 * (n : ℝ) - 1) :=
    (integral_orcExpectation_sq_genError_le μ hn hM_ge P Q hℓ hL hL_nn hℓ_meas s w).trans
      (div_le_div_of_nonneg_right
        (add_le_add_left (log_orcStreamSize_le_of_ne_top P Q ht w (hkl w)) _) ha_pos.le)
  let S_α : Set (Fin M_w → W) := {c' | α w < orcPrecisionNorm P Q (W_e M_w) w c'}
  have hnorm_m : Measurable (fun c' : Fin M_w → W ↦ orcPrecisionNorm P Q (W_e M_w) w c') := by
    simp_rw [orcPrecisionNorm_def]
    refine Measurable.ite ((measurable_sum_rnDensity P Q w) (measurableSet_singleton 0))
      (hW_norm M_w w 0) ?_
    exact (Finset.measurable_sum Finset.univ fun k _ ↦
      (hW_norm M_w w k).mul ((measurable_rnDensity P Q w).comp (measurable_pi_apply k))).div
      (measurable_sum_rnDensity P Q w)
  have hmeas : MeasurableSet S_α := hnorm_m measurableSet_Ioi
  have hgap_pt : ∀ c', gap c' ≤ S_α.indicator (fun _ ↦ (1 : ℝ)) c' + 4 * L * α w := fun c' ↦ by
    by_cases hgt : α w < orcPrecisionNorm P Q (W_e M_w) w c'
    · rw [indicator_of_mem hgt]
      have hle1 : gap c' ≤ 1 := (orcExpectation_mono P Q w c' fun k ↦
        sq_genError_decodeModel_sub_sq_le_one hℓ s c' k (W_e M_w w c' k)).trans_eq
        (orcExpectation_const P Q w c' 1)
      linarith [mul_nonneg hL_nn (hα w)]
    · rw [indicator_of_notMem hgt, zero_add]
      have hnorm_eq : orcPrecisionNorm P Q (W_e M_w) w c' =
          orcExpectation P Q w c' (fun k ↦ ‖W_e M_w w c' k‖) := by
        rw [orcPrecisionNorm_def, orcExpectation_def]; rfl
      have hle4 : gap c' ≤ 4 * L * orcPrecisionNorm P Q (W_e M_w) w c' := by
        rw [hnorm_eq, ← orcExpectation_const_mul]
        exact orcExpectation_mono P Q w c' fun k ↦
          sq_genError_decodeModel_sub_sq_le hℓ hL hL_nn s c' k (W_e M_w w c' k)
            (hℓ_int _) (hℓ_int _)
      exact hle4.trans (mul_le_mul_of_nonneg_left (not_lt.mp hgt) (by positivity))
  have hind_int : Integrable (S_α.indicator fun _ ↦ (1 : ℝ)) (codebookMeasure Q M_w) :=
    (integrable_const (1 : ℝ)).indicator hmeas
  have h2 : ∫ c', gap c' ∂codebookMeasure Q M_w ≤ orcStreamDistortionBound P Q L t W_e α w := by
    have hmono := integral_mono hgap_int (hind_int.fun_add (integrable_const _)) hgap_pt
    rw [integral_add hind_int (integrable_const _), integral_indicator_const 1 hmeas,
      smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul] at hmono
    rw [orcStreamDistortionBound_def]; exact hmono
  rw [horc_eq]; linarith

private theorem prob_mrcExpectedDist_pos_eq_zero_stream {M : ℕ} (hM : 1 ≤ M) (P : Kernel W W)
    (Q : Measure W) {t : ℝ} (ht : 0 ≤ t) (w : W) [IsProbabilityMeasure (P w)]
    [IsProbabilityMeasure Q] (hac : P w ≪ Q) (hscale : orcCodebookScale P Q t w ≤ (M : ℝ))
    (h2 : MemLp (fun x ↦ ‖w - x‖) 2 (P w)) (h0 : 0 = quantizationRMS P w) :
    (codebookMeasure Q M).real {c' : Fin M → W | 0 < mrcExpectedDist P Q w c'} = 0 := by
  have hI0 : quantizationMeanDist P w = 0 := le_antisymm
    ((quantizationMeanDist_le_quantizationRMS P w h2).trans_eq h0.symm)
    (quantizationMeanDist_nonneg P w)
  have hclaim := claim_empiricalWeightedDist_l1_bound hM P Q ht w hac hscale h2
  rw [← h0, zero_mul] at hclaim
  have hg := (integrable_mul_rnDensity_iff P Q w hac).mpr
    (memLp_one_iff_integrable.mp (h2.mono_exponent one_le_two))
  have havg : Integrable (fun c' : Fin M → W ↦ empiricalWeightedDist P Q w c')
      (codebookMeasure Q M) := Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ by
    rw [codebookMeasure_def]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ Q)
      i).integrable_comp_of_integrable hg) _
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
    ((havg.sub (integrable_const _)).norm)).mp
    (le_antisymm hclaim (integral_nonneg fun _ ↦ abs_nonneg _))
  have hnull : codebookMeasure Q M {c' : Fin M → W | 0 < mrcExpectedDist P Q w c'} = 0 := by
    refine measure_mono_null (fun c' (hc : 0 < mrcExpectedDist P Q w c') ↦ ?_) (ae_iff.mp hae)
    rw [mrcExpectedDist_eq_div hM P Q w c'] at hc
    intro (hzero : |empiricalWeightedDist P Q w c' - quantizationMeanDist P w| = 0)
    rw [hI0, sub_zero, abs_eq_zero] at hzero; rw [hzero, zero_div] at hc; exact lt_irrefl 0 hc
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

private theorem orcStreamDistortionBound_pointwise_le (P : Kernel W W) (Q : Measure W)
    [IsProbabilityMeasure Q] {W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W}
    (hW_eps : ∀ m, IsValidPrecision (W_e m)) {L t : ℝ} (hL_pos : 0 < L) (ht : 0 ≤ t) (w : W)
    [IsProbabilityMeasure (P w)] (hac : P w ≪ Q) (h2 : MemLp (fun x ↦ ‖w - x‖) 2 (P w)) :
    orcStreamDistortionBound P Q L t W_e (orcBalancingThreshold P Q L t) w ≤
      2 * orcErrorParam P Q t w +
        8 * Real.sqrt (L * orcErrorParam P Q t w * quantizationRMS P w) +
        4 * L * quantizationMeanDist P w := by
  set M_w := orcStreamSize P Q t w
  have hM_ge : 1 ≤ M_w := one_le_orcStreamSize P Q t w
  have : NeZero M_w := ⟨Nat.ne_of_gt hM_ge⟩
  have hscale : orcCodebookScale P Q t w ≤ (M_w : ℝ) := orcCodebookScale_le_orcStreamSize P Q t w
  set α_w := orcBalancingThreshold P Q L t w
  rw [orcStreamDistortionBound_def]
  change (codebookMeasure Q M_w).real {c' : Fin M_w → W |
      α_w < orcPrecisionNorm P Q (W_e M_w) w c'} + 4 * L * α_w ≤ _
  rcases eq_or_lt_of_le (quantizationRMS_nonneg P w) with hσ0 | hσ_pos
  · have hI0 : quantizationMeanDist P w = 0 := le_antisymm
      ((quantizationMeanDist_le_quantizationRMS P w h2).trans_eq hσ0.symm)
      (quantizationMeanDist_nonneg P w)
    have hα_eq : α_w = quantizationMeanDist P w +
        2 * quantizationRMS P w * orcBalancingEps P Q L t w /
          (1 - orcBalancingEps P Q L t w) := rfl
    have hα0 : α_w = 0 := by rw [hα_eq, hI0, ← hσ0]; simp
    let A₁ : Set (Fin M_w → W) := {c' | 0 < mrcExpectedDist P Q w c'}
    let A₂ : Set (Fin M_w → W) := {c' | (1 / 2 : ℝ) < |empiricalWeightMean P Q w c' - 1|}
    have hsub : {c' : Fin M_w → W | α_w < orcPrecisionNorm P Q (W_e M_w) w c'} ⊆ A₁ ∪ A₂ := by
      intro c' hc; rw [mem_ofPred_eq, hα0] at hc
      by_cases hsum : ∑ i : Fin M_w, rnDensity P Q w (c' i) = 0
      · right; have hew : empiricalWeightMean P Q w c' =
            (M_w : ℝ)⁻¹ * ∑ i : Fin M_w, rnDensity P Q w (c' i) := rfl
        change (1 / 2 : ℝ) < |empiricalWeightMean P Q w c' - 1|
        rw [hew, hsum, mul_zero, zero_sub, abs_neg, abs_one]; norm_num
      · left; exact hc.trans_le
          (orcPrecisionNorm_le_mrcExpectedDist_of_sum_ne_zero P Q (hW_eps M_w) w c' hsum)
    have hp1 := prob_mrcExpectedDist_pos_eq_zero_stream hM_ge P Q ht w hac hscale h2 hσ0
    have hp2 := prob_empiricalWeightMean_sub_one_gt_le hM_ge P Q ht (by norm_num : (0 : ℝ) < 1 / 2)
      w hac hscale
    have hprob : (codebookMeasure Q M_w).real {c' : Fin M_w → W |
        α_w < orcPrecisionNorm P Q (W_e M_w) w c'} ≤ 2 * orcErrorParam P Q t w :=
      (measureReal_mono hsub).trans ((measureReal_union_le A₁ A₂).trans (by linarith))
    simp only [hα0, hI0, ← hσ0, mul_zero, Real.sqrt_zero, add_zero]
    simpa [hα0] using hprob
  · set ε_w := orcBalancingEps P Q L t w
    have hε_pos : 0 < ε_w := orcBalancingEps_pos P Q L t w
    have hε_lt : ε_w < 1 := orcBalancingEps_lt_one P Q hL_pos t hσ_pos
    let E₁ : Set (Fin M_w → W) :=
      {c' | quantizationRMS P w * ε_w < |empiricalWeightedDist P Q w c' - quantizationMeanDist P w|}
    let E₂ : Set (Fin M_w → W) := {c' | ε_w < |empiricalWeightMean P Q w c' - 1|}
    have hsub : {c' : Fin M_w → W | α_w < orcPrecisionNorm P Q (W_e M_w) w c'} ⊆ E₁ ∪ E₂ := by
      intro c' hc
      by_cases hsum : ∑ i : Fin M_w, rnDensity P Q w (c' i) = 0
      · right; have hew : empiricalWeightMean P Q w c' =
            (M_w : ℝ)⁻¹ * ∑ i : Fin M_w, rnDensity P Q w (c' i) := rfl
        change ε_w < |empiricalWeightMean P Q w c' - 1|
        simpa [hew, hsum] using hε_lt
      · have hdist : α_w < mrcExpectedDist P Q w c' := (mem_ofPred_eq.mp hc).trans_le
          (orcPrecisionNorm_le_mrcExpectedDist_of_sum_ne_zero P Q (hW_eps M_w) w c' hsum)
        by_contra hnot; rcases not_or.mp hnot with ⟨h1, h2_not⟩
        simp only [E₁, E₂, mem_ofPred_eq, not_lt] at h1 h2_not
        have hrat := mrcExpectedDist_le_add_div hM_ge P Q w c' h1 h2_not hε_lt
        have hmean_le := quantizationMeanDist_le_quantizationRMS P w h2
        have hnum : quantizationRMS P w * ε_w + quantizationMeanDist P w * ε_w ≤
            2 * quantizationRMS P w * ε_w := by nlinarith
        have hle := hrat.trans (add_le_add_right
          (div_le_div_of_nonneg_right hnum (by linarith : 0 ≤ 1 - ε_w)) _)
        exact absurd (hdist.trans_le hle) (lt_irrefl _)
    have hp1 : (codebookMeasure Q M_w).real E₁ ≤ orcErrorParam P Q t w / ε_w :=
      (prob_empiricalWeightedDist_sub_gt_le hM_ge P Q ht (mul_pos hσ_pos hε_pos) w hac
        hscale h2).trans_eq (mul_div_mul_left _ _ hσ_pos.ne')
    have hp2 := prob_empiricalWeightMean_sub_one_gt_le hM_ge P Q ht hε_pos w hac hscale
    have hprob : (codebookMeasure Q M_w).real {c' : Fin M_w → W |
        α_w < orcPrecisionNorm P Q (W_e M_w) w c'} ≤ 2 * (orcErrorParam P Q t w / ε_w) :=
      (measureReal_mono hsub).trans ((measureReal_union_le E₁ E₂).trans (by linarith))
    have hbal := orcBalancing_identity P Q hL_pos.le t w
    have hα_eq : α_w = quantizationMeanDist P w + 2 * quantizationRMS P w * ε_w / (1 - ε_w) := rfl
    have halg : 4 * L * α_w = 4 * L * quantizationMeanDist P w +
        8 * L * (quantizationRMS P w * ε_w / (1 - ε_w)) := by rw [hα_eq]; ring
    linarith

private theorem orcStreamDistortion_integrated_bound (P : Kernel W W) [IsMarkovKernel P]
    (Q P_W ν_W : Measure W) [IsProbabilityMeasure Q] {W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W}
    (hW_eps : ∀ m, IsValidPrecision (W_e m)) {L t δ : ℝ} (hL_pos : 0 < L) (ht : 0 ≤ t)
    (hν : ν_W ∈ klBall P_W δ) (hac : ∀ᵐ w ∂ν_W, P w ≪ Q)
    (h2 : ∀ᵐ w ∂ν_W, MemLp (fun x ↦ ‖w - x‖) 2 (P w))
    (hB_int : Integrable (orcStreamDistortionBound P Q L t W_e (orcBalancingThreshold P Q L t)) ν_W)
    (hb_int : Integrable (orcErrorParam P Q t) ν_W) (hσ2 : MemLp (quantizationRMS P) 2 ν_W)
    (hI_int : Integrable (quantizationMeanDist P) ν_W)
    (hD_bdd : BddAbove (orcDistortionTerm P Q L t '' klBall P_W δ))
    (hI_bdd : BddAbove ((fun ν ↦ ∫ w, quantizationMeanDist P w ∂ν) '' klBall P_W δ)) :
    ∫ w, orcStreamDistortionBound P Q L t W_e (orcBalancingThreshold P Q L t) w ∂ν_W ≤
      orcDistortionEnvelope P Q P_W L t δ +
        4 * L * sSup ((fun ν ↦ ∫ w, quantizationMeanDist P w ∂ν) '' klBall P_W δ) := by
  have : IsProbabilityMeasure ν_W := hν.1
  have hσ_int := memLp_one_iff_integrable.mp (hσ2.mono_exponent one_le_two)
  have hprod_int : Integrable (fun w ↦ Real.sqrt (orcErrorParam P Q t w * quantizationRMS P w))
      ν_W :=
    ((memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hb_int.aestronglyMeasurable)).mpr (hb_int.congr (ae_of_all _ fun w ↦
        (Real.sq_sqrt (orcErrorParam_pos P Q t w).le).symm))).integrable_mul
      ((memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
        hσ_int.aestronglyMeasurable)).mpr (hσ_int.congr (ae_of_all _ fun w ↦
          (Real.sq_sqrt (quantizationRMS_nonneg P w)).symm))) |>.congr
      (ae_of_all _ fun w ↦ (Real.sqrt_mul (orcErrorParam_pos P Q t w).le _).symm)
  have hmono := integral_mono_ae hB_int (((hb_int.const_mul 2).fun_add
      (hprod_int.const_mul (8 * Real.sqrt L))).fun_add (hI_int.const_mul (4 * L)))
    (by filter_upwards [hac, h2] with w hw_ac hw2
        have hpt := orcStreamDistortionBound_pointwise_le P Q hW_eps hL_pos ht w hw_ac hw2
        rwa [mul_assoc L, Real.sqrt_mul hL_pos.le, ← mul_assoc 8] at hpt)
  rw [integral_add ((hb_int.const_mul 2).fun_add (hprod_int.const_mul (8 * Real.sqrt L)))
      (hI_int.const_mul (4 * L)),
    integral_add (hb_int.const_mul 2) (hprod_int.const_mul (8 * Real.sqrt L)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have hcs := orcDistortion_cauchy_schwarz_bound P Q ν_W hL_pos.le t hb_int hσ2
  have henv := orcDistortionTerm_le_orcDistortionEnvelope P Q P_W L t δ hν hD_bdd
  have hsup := le_csSup hI_bdd ⟨ν_W, hν, rfl⟩
  nlinarith [hcs.1, hcs.2, hL_pos]

private theorem thm1_part_ii_genError_of_distortionBound (μ : Measure Z) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] (P : Kernel W W)
    (Q : Measure W) [IsProbabilityMeasure Q] {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) {W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W}
    (hW_perm : IsPermEquivariantPrecision W_e)
    (hW_dec : ∀ (m : ℕ) (w : W) (k : Fin m),
      Measurable (fun c' : Fin m → W ↦ decodeModel c' k (W_e m w c' k)))
    (hW_norm : ∀ (m : ℕ) (w : W) (k : Fin m),
      Measurable (fun c' : Fin m → W ↦ ‖W_e m w c' k‖))
    {t δ : ℝ} (ht : 0 ≤ t) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hkl : ∀ w, klDiv (P w) Q ≠ ⊤)
    {α : W → ℝ} (hα : ∀ w, 0 ≤ α w) {ε_sup : ℝ} (hε_nn : 0 ≤ ε_sup)
    (hB_int : ∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
      Integrable (orcStreamDistortionBound P Q L t W_e α) ν_W)
    (hB_le : ∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
      ∫ w, orcStreamDistortionBound P Q L t W_e α w ∂ν_W ≤ ε_sup) :
    1 - δ ≤ (jointSampleModelMeasure μ n P_W_S).real {p : (Fin n → Z) × W |
      orcStreamGenError μ ℓ P Q t W_e p.1 p.2 ≤
        Real.sqrt ((pointwiseKL P Q p.2 + t + Real.log 2 +
          Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) + ε_sup)} := by
  set P_SW := jointSampleModelMeasure μ n P_W_S; set B := orcStreamDistortionBound P Q L t W_e α
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have ha_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hsqrt2n_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt2n_ge : 1 ≤ Real.sqrt (2 * (n : ℝ)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hlog_nn : 0 ≤ Real.log (Real.sqrt (2 * (n : ℝ)) / δ) :=
    Real.log_nonneg ((one_le_div hδ₀).mpr (hδ₁.trans hsqrt2n_ge))
  set G : Set ((Fin n → Z) × W) := {p | orcStreamGenError μ ℓ P Q t W_e p.1 p.2 ≤
    Real.sqrt ((pointwiseKL P Q p.2 + t + Real.log 2 +
      Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) + ε_sup)}
  by_contra hnot; push Not at hnot
  set M_G := toMeasurable P_SW G; set E := M_Gᶜ
  have hE_meas : MeasurableSet E := (measurableSet_toMeasurable P_SW G).compl
  have hMG_eq : P_SW.real M_G = P_SW.real G := by rw [measureReal_def, measure_toMeasurable]; rfl
  have hPE_gt : δ < P_SW.real E := by
    have hcompl := probReal_compl_eq_one_sub (μ := P_SW) (measurableSet_toMeasurable P_SW G)
    change P_SW.real E = 1 - P_SW.real M_G at hcompl; linarith
  have hcond := cond_snd_mem_klBall_of_measureReal_ge μ n P_W_S hE_meas hδ₀ hPE_gt.le
  set ν := P_SW[|E]
  have hPE_ne : P_SW E ≠ 0 := fun h0 ↦ by
    have : P_SW.real E = 0 := by simp [measureReal_def, h0]
    linarith
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hPE_ne
  have hpt_lt : ∀ᵐ p ∂ν,
      Real.log (Real.sqrt (2 * (n : ℝ)) / δ) / (2 * (n : ℝ) - 1) + ε_sup <
        Real.log (pacBayesExpMoment μ ℓ Q p.1) / (2 * (n : ℝ) - 1) + B p.2 := by
    refine (ae_cond_mem hE_meas).mono fun p hp ↦ ?_
    have hpG : p ∉ G := fun hmem ↦ hp (subset_toMeasurable P_SW G hmem)
    simp only [G, mem_ofPred_eq, not_le] at hpG
    have hrad_nn : 0 ≤ (pointwiseKL P Q p.2 + t + Real.log 2 +
        Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) + ε_sup := by
      have := pointwiseKL_nonneg P Q p.2; positivity
    have hsq_gt : (pointwiseKL P Q p.2 + t + Real.log 2 +
        Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) + ε_sup <
        orcStreamGenError μ ℓ P Q t W_e p.1 p.2 ^ 2 := by
      have hmul := mul_lt_mul_of_nonneg_of_pos hpG hpG.le (Real.sqrt_nonneg _)
        ((Real.sqrt_nonneg _).trans_lt hpG)
      rwa [Real.mul_self_sqrt hrad_nn, ← sq] at hmul
    have hlt := hsq_gt.trans_le (sq_orcStreamGenError_le μ hn P Q hℓ hL hL_nn hℓ_meas hW_perm
      hW_dec hW_norm ht hkl hα p.1 p.2)
    have hdiv1 : (pointwiseKL P Q p.2 + t + Real.log 2 +
        Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) =
        (pointwiseKL P Q p.2 + t + Real.log 2) / (2 * (n : ℝ) - 1) +
          Real.log (Real.sqrt (2 * (n : ℝ)) / δ) / (2 * (n : ℝ) - 1) := by ring
    have hdiv2 : (pointwiseKL P Q p.2 + t + Real.log 2 +
        Real.log (pacBayesExpMoment μ ℓ Q p.1)) / (2 * (n : ℝ) - 1) =
        (pointwiseKL P Q p.2 + t + Real.log 2) / (2 * (n : ℝ) - 1) +
          Real.log (pacBayesExpMoment μ ℓ Q p.1) / (2 * (n : ℝ) - 1) := by ring
    linarith
  let h_fn : (Fin n → Z) → ℝ := fun s ↦ Real.log (pacBayesExpMoment μ ℓ Q s)
  have hh_meas : Measurable h_fn :=
    Real.measurable_log.comp (measurable_pacBayesExpMoment μ Q hℓ hL hL_nn hℓ_meas)
  have hh_Icc : ∀ s, h_fn s ∈ Icc (0 : ℝ) (2 * (n : ℝ) - 1) := fun s ↦ by
    have hm := pacBayesExpMoment_mem_Icc μ hn Q hℓ hL hL_nn hℓ_meas s
    exact ⟨Real.log_nonneg hm.1,
      (Real.log_le_log (zero_lt_one.trans_le hm.1) hm.2).trans_eq (Real.log_exp _)⟩
  have hh_fst_int : Integrable h_fn ν.fst :=
    Integrable.of_mem_Icc 0 (2 * (n : ℝ) - 1) hh_meas.aemeasurable (ae_of_all _ hh_Icc)
  have hh_ν_int : Integrable (fun p : (Fin n → Z) × W ↦ h_fn p.1 / (2 * (n : ℝ) - 1)) ν :=
    (Integrable.of_mem_Icc 0 (2 * (n : ℝ) - 1) (hh_meas.comp measurable_fst).aemeasurable
      (ae_of_all _ fun p ↦ hh_Icc p.1)).div_const _
  have hB_snd_int : Integrable B ν.snd := hB_int ν.snd hcond.1
  have hB_ν_int : Integrable (fun p : (Fin n → Z) × W ↦ B p.2) ν := by
    rw [Measure.snd] at hB_snd_int
    exact (integrable_map_measure hB_snd_int.aestronglyMeasurable measurable_snd.aemeasurable).mp
      hB_snd_int
  have hint_lt := integral_lt_of_ae_lt ν (integrable_const _) (hh_ν_int.fun_add hB_ν_int) hpt_lt
  rw [integral_const, probReal_univ, one_smul, integral_add hh_ν_int hB_ν_int] at hint_lt
  have hfst_eq : ∫ p, h_fn p.1 / (2 * (n : ℝ) - 1) ∂ν =
      (∫ s, h_fn s ∂ν.fst) / (2 * (n : ℝ) - 1) := by
    rw [integral_div, Measure.fst,
      integral_map measurable_fst.aemeasurable hh_fst_int.aestronglyMeasurable]
  have hsnd_eq : ∫ p, B p.2 ∂ν = ∫ w, B w ∂ν.snd := by
    rw [Measure.snd, integral_map measurable_snd.aemeasurable hB_snd_int.aestronglyMeasurable]
  have hB_le_sup := hB_le ν.snd hcond.1
  have hstrict_log : Real.log (Real.sqrt (2 * (n : ℝ)) / δ) < ∫ s, h_fn s ∂ν.fst := by
    rw [hfst_eq, hsnd_eq] at hint_lt; exact (div_lt_div_iff_of_pos_right ha_pos).mp (by linarith)
  obtain ⟨hexp_int, hexp_le⟩ :=
    integral_pacBayesExpMoment_le_sqrt_two_mul μ hn Q hℓ hL hL_nn hℓ_meas
  have hexp_eq : (fun s ↦ Real.exp (h_fn s)) = pacBayesExpMoment μ ℓ Q := by
    ext s; exact Real.exp_log
      (zero_lt_one.trans_le (pacBayesExpMoment_mem_Icc μ hn Q hℓ hL hL_nn hℓ_meas s).1)
  have heh_int : Integrable (fun s ↦ Real.exp (h_fn s)) (sampleMeasure μ n) :=
    hexp_eq.symm ▸ hexp_int
  have hdv_enn := (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hh_fst_int heh_int).trans
    hcond.2
  have hdv : ∫ s, h_fn s ∂ν.fst - Real.log (∫ s, pacBayesExpMoment μ ℓ Q s ∂sampleMeasure μ n) ≤
      Real.log (1 / δ) := by
    rw [← hexp_eq]
    by_cases hpos : 0 ≤ ∫ s, h_fn s ∂ν.fst - Real.log (∫ s, Real.exp (h_fn s) ∂sampleMeasure μ n)
    · have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdv_enn
      rwa [ENNReal.toReal_ofReal hpos,
        ENNReal.toReal_ofReal (Real.log_nonneg (one_le_div hδ₀ |>.mpr hδ₁))] at htr
    · exact (le_of_not_ge hpos).trans (Real.log_nonneg (one_le_div hδ₀ |>.mpr hδ₁))
  have hint_M_pos : 0 < ∫ s, pacBayesExpMoment μ ℓ Q s ∂sampleMeasure μ n :=
    zero_lt_one.trans_le (by
      simpa using integral_mono (integrable_const (1 : ℝ)) hexp_int fun s ↦
        (pacBayesExpMoment_mem_Icc μ hn Q hℓ hL hL_nn hℓ_meas s).1)
  have hlog_M_le := Real.log_le_log hint_M_pos hexp_le
  have hlog_prod : Real.log (Real.sqrt (2 * (n : ℝ))) + Real.log (1 / δ) =
      Real.log (Real.sqrt (2 * (n : ℝ)) / δ) := by
    rw [← Real.log_mul hsqrt2n_pos.ne' (div_pos one_pos hδ₀).ne', mul_one_div]
  linarith

/-- **Theorem 1 Part ii (Connected Stream-ORC Generalization Bound, Eq. (6))** (`main.tex`,
lines 139–154 and 295–326):
with probability at least $1 - \delta$ over $(S, W) \sim P_{S,W}$, the stream-ORC expected
generalization error satisfies Eq. (6) with distortion controlled over $\mathcal{G}_\delta(P_W)$ by
`orcDistortionEnvelope` plus the mean quantization distance supremum. -/
theorem thm1_part_ii_genError (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] (P : Kernel W W) [IsMarkovKernel P]
    (Q : Measure W) [IsProbabilityMeasure Q] {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_pos : 0 < L)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) {W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W}
    (hW_eps : ∀ m, IsValidPrecision (W_e m)) (hW_perm : IsPermEquivariantPrecision W_e)
    (hW_dec : ∀ (m : ℕ) (w : W) (k : Fin m),
      Measurable (fun c' : Fin m → W ↦ decodeModel c' k (W_e m w c' k)))
    (hW_norm : ∀ (m : ℕ) (w : W) (k : Fin m),
      Measurable (fun c' : Fin m → W ↦ ‖W_e m w c' k‖))
    {t δ : ℝ} (ht : 0 ≤ t) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hkl : ∀ w, klDiv (P w) Q ≠ ⊤)
    (hac : ∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ, ∀ᵐ w ∂ν_W, P w ≪ Q)
    (h2 : ∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
      ∀ᵐ w ∂ν_W, MemLp (fun x ↦ ‖w - x‖) 2 (P w))
    (hB_int : ∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
      Integrable (orcStreamDistortionBound P Q L t W_e (orcBalancingThreshold P Q L t)) ν_W)
    (hb_int : ∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
      Integrable (orcErrorParam P Q t) ν_W)
    (hσ2 : ∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ, MemLp (quantizationRMS P) 2 ν_W)
    (hI_int : ∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
      Integrable (quantizationMeanDist P) ν_W)
    (hD_bdd : BddAbove (orcDistortionTerm P Q L t '' klBall (marginalModelMeasure μ n P_W_S) δ))
    (hI_bdd : BddAbove ((fun ν_W ↦ ∫ w, quantizationMeanDist P w ∂ν_W) ''
      klBall (marginalModelMeasure μ n P_W_S) δ)) :
    1 - δ ≤ (jointSampleModelMeasure μ n P_W_S).real {p : (Fin n → Z) × W |
      orcStreamGenError μ ℓ P Q t W_e p.1 p.2 ≤
        Real.sqrt ((pointwiseKL P Q p.2 + t + Real.log 2 +
            Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) +
          (orcDistortionEnvelope P Q (marginalModelMeasure μ n P_W_S) L t δ +
            4 * L * sSup ((fun ν_W ↦ ∫ w, quantizationMeanDist P w ∂ν_W) ''
              klBall (marginalModelMeasure μ n P_W_S) δ)))} := by
  set P_W := marginalModelMeasure μ n P_W_S; have hP_W := self_mem_klBall P_W δ
  have hε_nn : 0 ≤ orcDistortionEnvelope P Q P_W L t δ +
      4 * L * sSup ((fun ν_W ↦ ∫ w, quantizationMeanDist P w ∂ν_W) '' klBall P_W δ) := by
    have hd := (orcDistortionTerm_nonneg P Q L t P_W).trans
      (orcDistortionTerm_le_orcDistortionEnvelope P Q P_W L t δ hP_W hD_bdd)
    have hi := (integral_nonneg fun w ↦ quantizationMeanDist_nonneg P w).trans
      (le_csSup hI_bdd ⟨P_W, hP_W, rfl⟩)
    positivity
  exact thm1_part_ii_genError_of_distortionBound μ hn P_W_S P Q hℓ hL hL_pos.le hℓ_meas hW_perm
    hW_dec hW_norm ht hδ₀ hδ₁ hkl (orcBalancingThreshold_nonneg P Q L t) hε_nn hB_int
    fun ν_W hν ↦ orcStreamDistortion_integrated_bound P Q P_W ν_W hW_eps hL_pos ht hν (hac ν_W hν)
      (h2 ν_W hν) (hB_int ν_W hν) (hb_int ν_W hν) (hσ2 ν_W hν) (hI_int ν_W hν) hD_bdd hI_bdd

/-- **Remark 3 Corollary (`main.tex`, line 170)**: when `W_e = fun _ ↦ noPrecision` ($W_\epsilon =
0$), Theorem 1 Part ii holds over $(S, W) \sim P_{S,W}$ with **zero** distortion term $\varepsilon =
0$ inside the square root. -/
theorem thm1_part_ii_genError_noPrecision (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 1 ≤ n) (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] (P : Kernel W W)
    (Q : Measure W) [IsProbabilityMeasure Q] {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) {t δ : ℝ} (ht : 0 ≤ t) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hkl : ∀ w, klDiv (P w) Q ≠ ⊤) :
    1 - δ ≤ (jointSampleModelMeasure μ n P_W_S).real {p : (Fin n → Z) × W |
      orcStreamGenError μ ℓ P Q t (fun _ ↦ noPrecision) p.1 p.2 ≤
        Real.sqrt ((pointwiseKL P Q p.2 + t + Real.log 2 +
          Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1))} := by
  have h := thm1_part_ii_genError_of_distortionBound μ hn P_W_S P Q hℓ hL hL_nn hℓ_meas
    isPermEquivariantPrecision_noPrecision
    (fun m w k ↦ by simpa [decodeModel_noPrecision] using measurable_pi_apply k)
    (fun _ _ _ ↦ by simp) ht hδ₀ hδ₁ hkl (α := fun _ ↦ 0) (fun _ ↦ le_rfl)
    (ε_sup := 0) le_rfl
    (fun ν_W _ ↦ by
      have h0 : orcStreamDistortionBound P Q L t (fun _ ↦ noPrecision) (fun _ ↦ 0) =
          fun _ ↦ 0 := funext (orcStreamDistortionBound_noPrecision P Q L t)
      rw [h0]; exact integrable_zero _ _ _)
    (fun ν_W _ ↦ by simp)
  simpa using h

/-- High-probability sample lower bound from the PAC-Bayes quadratic moment tail. -/
theorem prob_compl_pacBayes_ge (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (Q : Measure W) [IsProbabilityMeasure Q] {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L) (hℓ_meas : Measurable (Function.uncurry ℓ))
    {δ : ℝ} (hδ : 0 < δ) {E : Set (Fin n → Z)}
    (h_sub : {s : Fin n → Z | Real.sqrt (2 * (n : ℝ)) / δ < pacBayesExpMoment μ ℓ Q s}ᶜ ⊆ E) :
    1 - δ ≤ (sampleMeasure μ n).real E := by
  set E_bad := {s : Fin n → Z | Real.sqrt (2 * (n : ℝ)) / δ < pacBayesExpMoment μ ℓ Q s}
  have h_prob_bad := prob_pacBayesExpMoment_gt_le μ hn Q hℓ hL hL_nn hℓ_meas hδ
  have huniv : (univ : Set (Fin n → Z)) ⊆ E_badᶜ ∪ E_bad :=
    fun s _ ↦ (Classical.em (s ∈ E_bad)).symm
  have hcompl : 1 - (sampleMeasure μ n).real E_bad ≤ (sampleMeasure μ n).real E_badᶜ := by
    linarith [measureReal_mono (μ := sampleMeasure μ n) huniv,
      measureReal_union_le (μ := sampleMeasure μ n) E_badᶜ E_bad,
      probReal_univ (μ := sampleMeasure μ n)]
  exact (sub_le_sub_left h_prob_bad 1).trans (hcompl.trans (measureReal_mono h_sub))

/-- Total squared generalization error gap between $\mathcal{D}(K, W_\epsilon)$ and
$P_{\hat{W}\mid W=w}$ on a fixed-$N$ codebook (`main.tex`, Eq. (6)). -/
def decodedQuantizedGenSqGap {n N : ℕ} (μ : Measure Z) (ℓ : Z → W → ℝ) (P : Kernel W W)
    (Q : Measure W) (W_e : W → (Fin N → W) → Fin N → W) (s : Fin n → Z) (w : W)
    (c : Fin N → W) : ℝ :=
  mrcExpectation P Q w c (fun k ↦ genError μ ℓ s (decodeModel c k (W_e w c k)) ^ 2) -
    ∫ w', genError μ ℓ s w' ^ 2 ∂(P w)

omit [OpensMeasurableSpace W] in
/-- Definitional unfolding of `decodedQuantizedGenSqGap`. -/
theorem decodedQuantizedGenSqGap_def {n N : ℕ} (μ : Measure Z) (ℓ : Z → W → ℝ) (P : Kernel W W)
    (Q : Measure W) (W_e : W → (Fin N → W) → Fin N → W) (s : Fin n → Z) (w : W)
    (c : Fin N → W) :
    decodedQuantizedGenSqGap μ ℓ P Q W_e s w c =
      mrcExpectation P Q w c (fun k ↦ genError μ ℓ s (decodeModel c k (W_e w c k)) ^ 2) -
        ∫ w', genError μ ℓ s w' ^ 2 ∂(P w) := by rfl

omit [OpensMeasurableSpace W] in
/-- Exact decomposition of `decodedQuantizedGenSqGap` into `expectedGenSqGap` and the MRC
importance-sampling gap. -/
theorem decodedQuantizedGenSqGap_eq {n N : ℕ} (μ : Measure Z) (ℓ : Z → W → ℝ) (P : Kernel W W)
    (Q : Measure W) (W_e : W → (Fin N → W) → Fin N → W) (s : Fin n → Z) (w : W) (c : Fin N → W) :
    decodedQuantizedGenSqGap μ ℓ P Q W_e s w c = expectedGenSqGap μ ℓ P Q W_e s w c +
      (mrcExpectation P Q w c (fun k ↦ genError μ ℓ s (c k) ^ 2) -
        ∫ w', genError μ ℓ s w' ^ 2 ∂(P w)) := by
  change mrcExpectation P Q w c _ - _ = mrcExpectation P Q w c (fun k ↦ _ - _) + _
  rw [mrcExpectation_sub]; ring

/-- Fixed-$N$ samplewise generalization bound via `decodedQuantizedGenSqGap`. -/
theorem thm1_part_ii_genError_samplewise (μ : Measure Z) [IsProbabilityMeasure μ] {n N : ℕ}
    (hn : 1 ≤ n) (P : Kernel W W) [IsMarkovKernel P] (Q : Measure W) [IsProbabilityMeasure Q]
    {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ) (hL : IsHypothesisLipschitzLoss ℓ L)
    (hL_nn : 0 ≤ L) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (W_e : W → (Fin N → W) → Fin N → W) {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    (hkl : ∀ w, klDiv (P w) Q ≠ ⊤) :
    1 - δ ≤ (sampleMeasure μ n).real {s : Fin n → Z | ∀ (w : W) (c : Fin N → W),
      mrcExpectation P Q w c (fun k ↦ genError μ ℓ s (decodeModel c k (W_e w c k))) ≤
        Real.sqrt ((pointwiseKL P Q w + t + Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) /
          (2 * (n : ℝ) - 1) + decodedQuantizedGenSqGap μ ℓ P Q W_e s w c)} := by
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have ha_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  refine prob_compl_pacBayes_ge μ hn Q hℓ hL hL_nn hℓ_meas hδ fun s hs w c ↦ ?_
  have hdv := integral_sq_genError_le_of_pacBayesExpMoment_le μ hn Q (P w) hℓ hL hL_nn hℓ_meas s
    (not_lt.mp hs) (hkl w)
  have hsq := sq_mrcExpectation_le P Q w c (fun k ↦ genError μ ℓ s (decodeModel c k (W_e w c k)))
  have ht_div : ((klDiv (P w) Q).toReal + Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) /
        (2 * (n : ℝ) - 1) ≤
      (pointwiseKL P Q w + t + Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) := by
    change (pointwiseKL P Q w + _) / _ ≤ _
    exact div_le_div_of_nonneg_right (by linarith) ha_pos.le
  rw [decodedQuantizedGenSqGap_def]; exact Real.le_sqrt_of_sq_le (by linarith)

end StreamORCGeneralization

end Papers.arxiv_2406_08193
