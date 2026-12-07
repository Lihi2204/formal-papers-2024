module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2402_08288.MainResultCounterexampleAux

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2402_08288.Defs
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Forward and Backward Gaussian Representations for the `thm:main_result` Counterexample

Proves the forward i.i.d. spiked Gaussian distribution (`map_pi_spikeCov`) and the backward
Gaussian conditioning independence and posterior law (`indepFun_X_eta_and_law_eta`).
-/

public section

namespace Papers.arxiv_2402_08288

open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

lemma map_pi_spikeCov {d N : ℕ} (σ₀ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).map
      (fun p ↦ fun i : Fin N ↦ (p.1.ofLp i * σ₀) • w + p.2 i) =
      Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 (spikeCov (σ₀ • w)) := by
  let ν_g := stdGaussian (EuclideanSpace ℝ (Fin N))
  let ν_Z := Measure.pi (fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
  let π_g := Measure.pi (fun _ : Fin N ↦ (gaussianReal 0 1 : Measure ℝ))
  have hg_law : ν_g = π_g.map (WithLp.toLp 2) := by
    rw [show ν_g = multivariateGaussian 0 1 from multivariateGaussian_zero_one.symm,
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
    rfl
  let F : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) →
      (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun q i ↦ (q.1 i * σ₀) • w + q.2 i
  have hstep1 : (ν_g.prod ν_Z).map
      (fun p ↦ fun i : Fin N ↦ (p.1.ofLp i * σ₀) • w + p.2 i) =
      (π_g.prod ν_Z).map F := by
    rw [hg_law]
    have hmp : (π_g.map (WithLp.toLp 2)).prod ν_Z =
        (π_g.prod ν_Z).map (Prod.map (WithLp.toLp 2) id) := by
      conv_lhs =>
        rw [← Measure.map_id (μ := ν_Z), Measure.map_prod_map π_g ν_Z (by fun_prop) measurable_id]
    rw [hmp, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hstep1]
  let prodLaw : Measure (Fin N → ℝ × EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin N ↦ (gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
  have hpi_prod : (π_g.prod ν_Z).map
      (fun q : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦ fun i ↦ (q.1 i, q.2 i)) =
      prodLaw := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    let Φ : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) →
        (Fin N → ℝ × EuclideanSpace ℝ (Fin d)) := fun q i ↦ (q.1 i, q.2 i)
    have hΦ_meas : Measurable Φ := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      exact ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    rw [Measure.map_apply hΦ_meas (MeasurableSet.univ_pi hs)]
    let f : (Fin N → ℝ) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
      fun g_fn z_fn ↦ ∏ i : Fin N, (s i).indicator 1 (g_fn i, z_fn i)
    have hf_meas : Measurable (Function.uncurry f) := by
      refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
      exact (measurable_one.indicator (hs i)).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    have hind : (Φ ⁻¹' (Set.univ.pi s)).indicator
          (1 : ((Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d))) → ℝ≥0∞) =
        Function.uncurry f := by
      ext ⟨g_fn, z_fn⟩
      by_cases h : ∀ i : Fin N, (g_fn i, z_fn i) ∈ s i
      · have h1 : (Φ ⁻¹' (Set.univ.pi s)).indicator
            (1 : ((Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d))) → ℝ≥0∞) (g_fn, z_fn) = 1 :=
          Set.indicator_of_mem (by simpa [Φ] using h) _
        have h2 : Function.uncurry f (g_fn, z_fn) = 1 :=
          Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (h i) _
        exact h1.trans h2.symm
      · have h1 : (Φ ⁻¹' (Set.univ.pi s)).indicator
            (1 : ((Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d))) → ℝ≥0∞) (g_fn, z_fn) = 0 :=
          Set.indicator_of_notMem (by simpa [Φ] using h) _
        have h2 : Function.uncurry f (g_fn, z_fn) = 0 := by
          push Not at h
          obtain ⟨i₀, hi₀⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
        exact h1.trans h2.symm
    rw [← lintegral_indicator_one (hΦ_meas (MeasurableSet.univ_pi hs)), hind,
      lintegral_prod _ hf_meas.aemeasurable]
    have hinner : ∀ g_fn : Fin N → ℝ,
        ∫⁻ z_fn : Fin N → EuclideanSpace ℝ (Fin d), f g_fn z_fn ∂ν_Z =
          ∏ i : Fin N, (stdGaussian (EuclideanSpace ℝ (Fin d))) {z | (g_fn i, z) ∈ s i} := by
      intro g_fn
      let t_i : Fin N → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ {z | (g_fn i, z) ∈ s i}
      have ht_meas : ∀ i : Fin N, MeasurableSet (t_i i) := fun i ↦
        (measurable_const.prodMk measurable_id) (hs i)
      have hprod_eq : f g_fn = (Set.univ.pi t_i).indicator
          (1 : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) := by
        ext z_fn
        by_cases h : ∀ i : Fin N, (g_fn i, z_fn i) ∈ s i
        · have h1 : f g_fn z_fn = 1 :=
            Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (h i) _
          have h2 : (Set.univ.pi t_i).indicator
              (1 : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) z_fn = 1 :=
            Set.indicator_of_mem (by simpa [t_i] using h) _
          exact h1.trans h2.symm
        · have h1 : f g_fn z_fn = 0 := by
            push Not at h
            obtain ⟨i₀, hi₀⟩ := h
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
          have h2 : (Set.univ.pi t_i).indicator
              (1 : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) z_fn = 0 :=
            Set.indicator_of_notMem (by simpa [t_i] using h) _
          exact h1.trans h2.symm
      rw [hprod_eq, lintegral_indicator_one (MeasurableSet.univ_pi ht_meas),
        Measure.pi_pi (fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) t_i]
    simp_rw [Function.uncurry_apply_pair, hinner]
    let φ_i : Fin N → ℝ → ℝ≥0∞ := fun i t ↦
      (stdGaussian (EuclideanSpace ℝ (Fin d))) {z | (t, z) ∈ s i}
    have hφ_meas : ∀ i : Fin N, Measurable (φ_i i) := fun i ↦
      measurable_measure_prodMk_left (hs i)
    have hφ_ne_top : ∀ (i : Fin N) (t : ℝ), φ_i i t ≠ ⊤ := fun i t ↦
      measure_ne_top (stdGaussian (EuclideanSpace ℝ (Fin d))) _
    have hφ_int : ∀ i : Fin N, Integrable (fun t : ℝ ↦ (φ_i i t).toReal) (gaussianReal 0 1) := by
      intro i
      refine Integrable.of_bound ((hφ_meas i).ennreal_toReal.aestronglyMeasurable) 1
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have hle : φ_i i t ≤ 1 := by
        simpa [φ_i] using (measure_mono (Set.subset_univ _) :
          (stdGaussian (EuclideanSpace ℝ (Fin d))) {z | (t, z) ∈ s i} ≤
            (stdGaussian (EuclideanSpace ℝ (Fin d))) Set.univ)
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    have hprod_int : Integrable (fun g_fn : Fin N → ℝ ↦ ∏ i : Fin N, (φ_i i (g_fn i)).toReal)
        π_g :=
      Integrable.fintype_prod hφ_int
    have hofReal_prod : ∀ (f : Fin N → ℝ), (∀ i, 0 ≤ f i) →
        ENNReal.ofReal (∏ i : Fin N, f i) = ∏ i : Fin N, ENNReal.ofReal (f i) := by
      intro f hf
      have : ∀ (S : Finset (Fin N)),
          ENNReal.ofReal (∏ i ∈ S, f i) = ∏ i ∈ S, ENNReal.ofReal (f i) := by
        intro S
        induction S using Finset.induction with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.ofReal_mul (hf a), ih]
      exact this Finset.univ
    have hlint_pi : ∫⁻ g_fn : Fin N → ℝ, ∏ i : Fin N, φ_i i (g_fn i) ∂π_g =
        ∏ i : Fin N, ∫⁻ t : ℝ, φ_i i t ∂gaussianReal 0 1 := by
      have h1 : (fun g_fn : Fin N → ℝ ↦ ∏ i : Fin N, φ_i i (g_fn i)) =
          fun g_fn ↦ ENNReal.ofReal (∏ i : Fin N, (φ_i i (g_fn i)).toReal) := by
        ext g_fn
        rw [hofReal_prod _ (fun _ ↦ ENNReal.toReal_nonneg)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact (ENNReal.ofReal_toReal (hφ_ne_top i (g_fn i))).symm
      have h2 : ∀ i : Fin N,
          ∫⁻ t : ℝ, φ_i i t ∂gaussianReal 0 1 =
            ENNReal.ofReal (∫ t : ℝ, (φ_i i t).toReal ∂gaussianReal 0 1) := fun i ↦ by
        rw [ofReal_integral_eq_lintegral_ofReal (hφ_int i)
          (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
        refine lintegral_congr fun t ↦ ?_
        exact (ENNReal.ofReal_toReal (hφ_ne_top i t)).symm
      simp_rw [h1, h2]
      rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
          (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
      dsimp only [π_g]
      have hfub := integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : Fin N ↦ ℝ)
        (fun i t ↦ (φ_i i t).toReal) (μ := fun _ : Fin N ↦ gaussianReal 0 1)
      rw [hfub,
        hofReal_prod _ (fun _ ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
    rw [hlint_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.prod_apply (hs i)]
    rfl
  let step1 : (Fin N → ℝ × EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun r i ↦ ((r i).1 * σ₀) • w + (r i).2
  have hstep1_meas : Measurable step1 := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact ((((measurable_fst.comp (measurable_pi_apply i)).mul_const σ₀).smul_const w)).add
      (measurable_snd.comp (measurable_pi_apply i))
  have hF_comp : F = step1 ∘ (fun q : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      fun i ↦ (q.1 i, q.2 i)) := rfl
  have hPhi_meas : Measurable (fun q : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      fun i ↦ (q.1 i, q.2 i)) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  rw [hF_comp, ← Measure.map_map hstep1_meas hPhi_meas, hpi_prod]
  have hmap_pi := Measure.pi_map_pi (μ := fun _ : Fin N ↦
      (gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (f := fun (_ : Fin N) (p : ℝ × EuclideanSpace ℝ (Fin d)) ↦ (p.1 * σ₀) • w + p.2)
    (fun _ ↦ (((measurable_fst.mul_const σ₀).smul_const w).add measurable_snd).aemeasurable)
  have h_one : ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1 * σ₀) • w + p.2) =
      multivariateGaussian 0 (spikeCov (σ₀ • w)) := by
    let γ_all := stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin d))
    let Gmap : EuclideanSpace ℝ (Fin 1 ⊕ Fin d) → ℝ × EuclideanSpace ℝ (Fin d) :=
      fun x ↦ ((EuclideanSpace.sumEquivProd x).1.ofLp 0, (EuclideanSpace.sumEquivProd x).2)
    have hG_law : γ_all.map Gmap =
        (gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      have hind : IndepFun (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin d) ↦
            (EuclideanSpace.sumEquivProd x).1)
          (fun x ↦ (EuclideanSpace.sumEquivProd x).2) γ_all := by
        rw [show γ_all = multivariateGaussian 0 (1 : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ)
          from multivariateGaussian_zero_one.symm,
          TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0
            Matrix.PosDef.one.posSemidef]
        ext i j; simp
      have hfst_law : γ_all.map (fun x ↦ (EuclideanSpace.sumEquivProd x).1.ofLp 0) =
          gaussianReal 0 1 := by
        let e₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin d) := EuclideanSpace.single (Sum.inl 0) 1
        have hcomp : (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin d) ↦
              (EuclideanSpace.sumEquivProd x).1.ofLp 0) =
            (innerSL ℝ e₀ : _ → ℝ) := by
          ext x
          rw [innerSL_apply_apply, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
          have h0 : e₀.ofLp (Sum.inl 0) = 1 := by simp [e₀]
          have h1 : ∀ j : Fin d, e₀.ofLp (Sum.inr j) = 0 := fun j ↦ by simp [e₀]
          simp [h0, h1]
        rw [hcomp]
        have h1 := IsGaussian.map_eq_gaussianReal (μ := γ_all) (innerSL ℝ e₀)
        have hm : γ_all[innerSL ℝ e₀] = 0 := integral_strongDual_stdGaussian _
        have hv : Var[innerSL ℝ e₀; γ_all] = 1 := by
          rw [variance_dual_stdGaussian, innerSL_apply_norm]
          simp [e₀]
        rw [h1, hm, hv]
        simp
      have hsnd_law : γ_all.map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
          stdGaussian (EuclideanSpace ℝ (Fin d)) := by
        let P : Matrix (Fin d) (Fin 1 ⊕ Fin d) ℝ :=
          Matrix.of fun (a : Fin d) (c : Fin 1 ⊕ Fin d) ↦ if c = Sum.inr a then (1 : ℝ) else 0
        have hL : (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin d) ↦
              (EuclideanSpace.sumEquivProd x).2) = P.toEuclideanLin := by
          ext x a
          change (EuclideanSpace.sumEquivProd x).2.ofLp a = (P *ᵥ x.ofLp) a
          rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
          simp [P]
        rw [hL, show γ_all = multivariateGaussian 0 1 from multivariateGaussian_zero_one.symm]
        have haff := TauCeti.Probability.map_affine_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin d)) Matrix.PosDef.one.posSemidef P 0
        simp only [map_zero, add_zero, Matrix.mul_one] at haff
        have hmul : P * Pᵀ = 1 := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, P,
            Matrix.of_apply]
          rw [Fintype.sum_sum_type, Fin.sum_univ_one]
          simp [eq_comm]
        rw [hmul] at haff
        rw [← multivariateGaussian_zero_one]
        exact haff
      have hind2 : IndepFun (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin d) ↦
            (EuclideanSpace.sumEquivProd x).1.ofLp 0)
          (fun x ↦ (EuclideanSpace.sumEquivProd x).2) γ_all :=
        hind.comp (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
          measurable_id
      have hprod := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind2
      rw [← hfst_law, ← hsnd_law]
      exact hprod
    let Lw : Matrix (Fin d) (Fin 1 ⊕ Fin d) ℝ := Matrix.of fun a c ↦ match c with
      | Sum.inl _ => σ₀ * w.ofLp a
      | Sum.inr b => if a = b then 1 else 0
    have hcomp : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1 * σ₀) • w + p.2) ∘ Gmap =
        Lw.toEuclideanLin := by
      ext x a
      simp only [Function.comp_apply, Gmap, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      change (EuclideanSpace.sumEquivProd x).1.ofLp 0 * σ₀ * w.ofLp a +
          (EuclideanSpace.sumEquivProd x).2.ofLp a =
        (Lw *ᵥ x.ofLp) a
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
      have hsum : (∑ b : Fin d, Lw a (Sum.inr b) * x.ofLp (Sum.inr b)) =
          (EuclideanSpace.sumEquivProd x).2.ofLp a := by
        simp only [Lw, Matrix.of_apply]
        rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Ne.symm hba])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp only [↓reduceIte, one_mul]
        rfl
      rw [hsum]
      simp only [Lw, Matrix.of_apply]
      have h0 : (EuclideanSpace.sumEquivProd x).1.ofLp 0 = x.ofLp (Sum.inl 0) := rfl
      rw [h0]; ring
    rw [← hG_law, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
      show γ_all = multivariateGaussian 0 1 from multivariateGaussian_zero_one.symm]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin d)) Matrix.PosDef.one.posSemidef Lw 0
    simp only [map_zero, add_zero, Matrix.mul_one] at haff
    have hLw_mul : Lw * Lwᵀ = spikeCov (σ₀ • w) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Lw, spikeCov_apply,
        Matrix.one_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_sum_type, Fin.sum_univ_one]
      have hsum : (∑ x : Fin d, (if a = x then (1 : ℝ) else 0) *
            (if b = x then (1 : ℝ) else 0)) = if a = b then 1 else 0 := by
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single a (fun x _ hxa ↦ by simp [Ne.symm hxa])
            (fun hm ↦ absurd (Finset.mem_univ _) hm)]
          simp
        · simp only [hab, ↓reduceIte]
          exact Finset.sum_eq_zero fun x _ ↦ by
            split_ifs with h1 h2
            · exact absurd (h1.trans h2.symm) hab
            · simp
            · simp
            · simp
      rw [hsum]
    rw [hLw_mul] at haff
    exact haff
  dsimp only [step1, prodLaw]
  rw [hmap_pi]
  congr 1
  funext i
  exact h_one

lemma indepFun_X_eta_and_law_eta {d N : ℕ} {σ₀ : ℝ} (hσ : 0 < σ₀)
    (g : EuclideanSpace ℝ (Fin N)) :
    let ν_W := stdGaussian (EuclideanSpace ℝ (Fin d))
    let ν_Z := Measure.pi (fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
    let τ2 : ℝ := (σ₀ ^ (-2 : ℤ) + ‖g‖ ^ 2)⁻¹
    let τ : ℝ := Real.sqrt τ2
    let X_fn : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) →
        (Fin N → EuclideanSpace ℝ (Fin d)) :=
      fun p i ↦ (g.ofLp i * σ₀) • p.1 + p.2 i
    let η_fn : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) :=
      fun p ↦ σ₀ • p.1 - τ2 • ∑ i : Fin N, g.ofLp i • X_fn p i
    IndepFun X_fn η_fn (ν_W.prod ν_Z) ∧
      (ν_W.prod ν_Z).map η_fn = (stdGaussian (EuclideanSpace ℝ (Fin d))).map (τ • ·) := by
  intro ν_W ν_Z τ2 τ X_fn η_fn
  have hτ2_pos : 0 < τ2 := by
    have h1 : 0 < σ₀ ^ (-2 : ℤ) := by positivity
    have h2 : 0 ≤ ‖g‖ ^ 2 := sq_nonneg _
    exact inv_pos.mpr (by linarith)
  have hτ_sq : τ ^ 2 = τ2 := Real.sq_sqrt hτ2_pos.le
  let ι := Fin d ⊕ (Fin N × Fin d)
  let κ := (Fin N × Fin d) ⊕ Fin d
  let π_all := Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))
  let Ψ : (ι → ℝ) → EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun z ↦ (WithLp.toLp 2 (fun a ↦ z (Sum.inl a)),
      fun i ↦ WithLp.toLp 2 (fun a ↦ z (Sum.inr (i, a))))
  have hΨ_meas : Measurable Ψ := by
    refine Measurable.prodMk ?_ ?_
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (Sum.inl a))
    · exact measurable_pi_iff.mpr fun i ↦
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
          (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (Sum.inr (i, a)))
  have hΨ_law : π_all.map Ψ = ν_W.prod ν_Z := by
    let Ψ₁ : (ι → ℝ) → EuclideanSpace ℝ (Fin d) := fun z ↦ WithLp.toLp 2 (fun a ↦ z (Sum.inl a))
    let Ψ₂ : (ι → ℝ) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
      fun z i ↦ WithLp.toLp 2 (fun a ↦ z (Sum.inr (i, a)))
    have hΨ₁_meas : Measurable Ψ₁ :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (Sum.inl a))
    have hΨ₂_meas : Measurable Ψ₂ :=
      measurable_pi_iff.mpr fun i ↦
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
          (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (Sum.inr (i, a)))
    have hind_Ψ : IndepFun Ψ₁ Ψ₂ π_all := by
      let S₁ : Finset ι := Finset.univ.image Sum.inl
      let S₂ : Finset ι := Finset.univ.image Sum.inr
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1
        obtain ⟨_, _, h⟩ := hx2
        exact Sum.inl_ne_inr h.symm
      have hind_rest := (ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))
        fun _ ↦ aemeasurable_id).indepFun_finset S₁ S₂ hdisj
        (fun i ↦ measurable_pi_apply i)
      let f₁ : (S₁ → ℝ) → EuclideanSpace ℝ (Fin d) := fun z ↦
        WithLp.toLp 2 (fun a ↦ z ⟨Sum.inl a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
      let f₂ : (S₂ → ℝ) → (Fin N → EuclideanSpace ℝ (Fin d)) := fun z i ↦
        WithLp.toLp 2
          (fun a ↦ z ⟨Sum.inr (i, a), Finset.mem_image_of_mem _ (Finset.mem_univ (i, a))⟩)
      have hf₁_meas : Measurable f₁ :=
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
          (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply _)
      have hf₂_meas : Measurable f₂ :=
        measurable_pi_iff.mpr fun i ↦
          (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
            (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply _)
      exact hind_rest.comp hf₁_meas hf₂_meas
    have hprod_Ψ := (indepFun_iff_map_prod_eq_prod_map_map hΨ₁_meas.aemeasurable
      hΨ₂_meas.aemeasurable).mp hind_Ψ
    have hmg_d :=
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin d))
    have hzero_d : (fun i : Fin d ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin d)) i) 1) =
        fun _ ↦ gaussianReal 0 1 := by funext i; simp
    rw [hzero_d] at hmg_d
    have h1_law : π_all.map Ψ₁ = ν_W := by
      have hfst : π_all.map (fun z : ι → ℝ ↦ fun a : Fin d ↦ z (Sum.inl a)) =
          Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
        refine (Measure.pi_eq fun s hs ↦ ?_).symm
        rw [Measure.map_apply (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (Sum.inl a))
          (MeasurableSet.univ_pi hs)]
        let s' : ι → Set ℝ := fun c ↦ match c with
          | Sum.inl a => s a
          | Sum.inr _ => Set.univ
        have hpre : (fun z : ι → ℝ ↦ fun a : Fin d ↦ z (Sum.inl a)) ⁻¹' (Set.univ.pi s) =
            Set.univ.pi s' := by
          ext z
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
          refine ⟨fun h c ↦ ?_, fun h a ↦ h (Sum.inl a)⟩
          cases c with
          | inl a => exact h a
          | inr _ => exact Set.mem_univ _
        rw [hpre, Measure.pi_pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) s',
          Fintype.prod_sum_type]
        have h_inr : ∏ x : Fin N × Fin d, (gaussianReal 0 1 : Measure ℝ) (s' (Sum.inr x)) = 1 :=
          Finset.prod_eq_one fun x _ ↦ by simp [s']
        rw [h_inr, mul_one]
      rw [show Ψ₁ = (WithLp.toLp 2) ∘ (fun z : ι → ℝ ↦ fun a : Fin d ↦ z (Sum.inl a)) from rfl,
        ← Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
          (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (Sum.inl a)),
        hfst, ← hmg_d, multivariateGaussian_zero_one]
    have h2_law : π_all.map Ψ₂ = ν_Z := by
      have h_inr_law :
          π_all.map (fun z : ι → ℝ ↦ fun i : Fin N ↦ fun a : Fin d ↦ z (Sum.inr (i, a))) =
          Measure.pi
            (fun _ : Fin N ↦ Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))) := by
        refine (Measure.pi_eq fun u hu ↦ ?_).symm
        rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun a ↦
            measurable_pi_apply (Sum.inr (i, a))) (MeasurableSet.univ_pi hu)]
        let flatProj : (ι → ℝ) → ((i : Fin N) × Fin d → ℝ) :=
          fun z p ↦ z (Sum.inr (p.1, p.2))
        have hflatProj_meas : Measurable flatProj :=
          measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (Sum.inr (p.1, p.2))
        have h_flat : π_all.map flatProj =
            Measure.pi (fun _ : (i : Fin N) × Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
          refine (Measure.pi_eq fun v hv ↦ ?_).symm
          rw [Measure.map_apply hflatProj_meas (MeasurableSet.univ_pi hv)]
          let s' : ι → Set ℝ := fun c ↦ match c with
            | Sum.inl _ => Set.univ
            | Sum.inr p => v ⟨p.1, p.2⟩
          have hpre' : flatProj ⁻¹' (Set.univ.pi v) = Set.univ.pi s' := by
            ext z
            simp only [flatProj, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
            refine ⟨fun h c ↦ ?_, fun h p ↦ h (Sum.inr (p.1, p.2))⟩
            cases c with
            | inl _ => exact Set.mem_univ _
            | inr p => exact h ⟨p.1, p.2⟩
          rw [hpre', Measure.pi_pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) s',
            Fintype.prod_sum_type]
          have h_inl : ∏ a : Fin d, (gaussianReal 0 1 : Measure ℝ) (s' (Sum.inl a)) = 1 :=
            Finset.prod_eq_one fun a _ ↦ by simp [s']
          rw [h_inl, one_mul, Fintype.prod_prod_type]
          change ∏ i : Fin N, ∏ a : Fin d, (gaussianReal 0 1 : Measure ℝ) (v ⟨i, a⟩) = _
          rw [← Fintype.prod_sigma']
        let curryMap := MeasurableEquiv.piCurry (fun (_ : Fin N) (_ : Fin d) ↦ ℝ)
        have hcomp_curry :
            (fun z : ι → ℝ ↦ fun i : Fin N ↦ fun a : Fin d ↦ z (Sum.inr (i, a))) =
            curryMap ∘ flatProj := rfl
        have hmap_curry : π_all.map (curryMap ∘ flatProj) =
            (Measure.pi (fun _ : (i : Fin N) × Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map
              curryMap := by
          rw [← Measure.map_map curryMap.measurable hflatProj_meas, h_flat]
        have hmp_curry_symm :
            (Measure.pi (fun _ : Fin N ↦
              Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)))).map
              curryMap.symm =
            Measure.pi (fun _ : (i : Fin N) × Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
          refine (Measure.pi_eq fun v hv ↦ ?_).symm
          rw [Measure.map_apply curryMap.symm.measurable (MeasurableSet.univ_pi hv)]
          have hpre_c : curryMap.symm ⁻¹' (Set.univ.pi v) =
              Set.univ.pi (fun i : Fin N ↦ Set.univ.pi (fun a : Fin d ↦ v ⟨i, a⟩)) := by
            ext f
            simp [curryMap, Sigma.uncurry, Sigma.forall]
          rw [hpre_c, Measure.pi_pi]
          have hpi_i : ∀ i : Fin N,
              (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))
                (Set.univ.pi fun a : Fin d ↦ v ⟨i, a⟩) =
              ∏ a : Fin d, (gaussianReal 0 1 : Measure ℝ) (v ⟨i, a⟩) := fun i ↦ by
            rw [Measure.pi_pi]
          simp_rw [hpi_i]
          rw [← Fintype.prod_sigma']
        have hmp_curry :
            (Measure.pi (fun _ : (i : Fin N) × Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map
              curryMap =
            Measure.pi
              (fun _ : Fin N ↦ Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))) := by
          rw [← hmp_curry_symm, Measure.map_map curryMap.measurable curryMap.symm.measurable]
          simp [curryMap]
        have heq_apply :
            π_all ((curryMap ∘ flatProj) ⁻¹' (Set.univ.pi u)) =
            (π_all.map (curryMap ∘ flatProj)) (Set.univ.pi u) :=
          (Measure.map_apply (curryMap.measurable.comp hflatProj_meas)
            (MeasurableSet.univ_pi hu)).symm
        rw [hcomp_curry, heq_apply, hmap_curry, hmp_curry, Measure.pi_pi _ u]
      have htoLp_pi : (Measure.pi (fun _ : Fin N ↦
            Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)))).map
          (fun f : Fin N → Fin d → ℝ ↦ fun i ↦ WithLp.toLp 2 (f i)) = ν_Z := by
        have hm := Measure.pi_map_pi (μ := fun _ : Fin N ↦
            Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)))
          (f := fun (_ : Fin N) (v : Fin d → ℝ) ↦ WithLp.toLp 2 v)
          (fun _ ↦ (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.aemeasurable)
        rw [hm]
        congr 1; funext i
        rw [← hmg_d, multivariateGaussian_zero_one]
      have hm1 : Measurable (fun f : Fin N → Fin d → ℝ ↦ fun i ↦ WithLp.toLp 2 (f i)) :=
        measurable_pi_iff.mpr fun i ↦
          (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (measurable_pi_apply i)
      have hm2 : Measurable (fun z : ι → ℝ ↦ fun i : Fin N ↦ fun a : Fin d ↦ z (Sum.inr (i, a))) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun a ↦
          measurable_pi_apply (Sum.inr (i, a))
      rw [show Ψ₂ = (fun f : Fin N → Fin d → ℝ ↦ fun i ↦ WithLp.toLp 2 (f i)) ∘
          (fun z : ι → ℝ ↦ fun i : Fin N ↦ fun a : Fin d ↦ z (Sum.inr (i, a))) from rfl,
        ← Measure.map_map hm1 hm2, h_inr_law, htoLp_pi]
    rw [show Ψ = fun ω ↦ (Ψ₁ ω, Ψ₂ ω) from rfl, hprod_Ψ, h1_law, h2_law]
  let Z_all : (ι → ℝ) → EuclideanSpace ℝ ι := WithLp.toLp 2
  have hZ_meas : Measurable Z_all := (PiLp.continuous_toLp 2 _).measurable
  have hZ_all_law : π_all.map Z_all = multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
    have hmg := TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ ι)
    have hzero_ι : (fun i : ι ↦ gaussianReal ((0 : EuclideanSpace ℝ ι) i) 1) =
        fun _ ↦ gaussianReal 0 1 := by funext i; simp
    rw [hzero_ι] at hmg
    exact hmg.symm
  let L : Matrix κ ι ℝ := Matrix.of fun r c ↦ match r, c with
    | Sum.inl (i, a), Sum.inl b => if a = b then g.ofLp i * σ₀ else 0
    | Sum.inl (i, a), Sum.inr (j, b) => if i = j ∧ a = b then 1 else 0
    | Sum.inr a, Sum.inl b => if a = b then τ2 / σ₀ else 0
    | Sum.inr a, Sum.inr (j, b) => if a = b then -τ2 * g.ofLp j else 0
  have hL_off : (L * Lᵀ).submatrix Sum.inl Sum.inr = 0 := by
    ext ⟨i, a⟩ b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Matrix.of_apply, L, ι]
    rw [Fintype.sum_sum_type]
    have hsum1 : (∑ x : Fin d, (if a = x then g.ofLp i * σ₀ else 0) *
          (if b = x then τ2 / σ₀ else 0)) = if a = b then g.ofLp i * τ2 else 0 := by
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single a (fun x _ hxa ↦ by simp [Ne.symm hxa])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp only [↓reduceIte]
        field_simp [hσ.ne']
      · simp only [hab, ↓reduceIte]
        exact Finset.sum_eq_zero fun x _ ↦ by
          split_ifs with h1 h2
          · exact absurd (h1.trans h2.symm) hab
          · simp
          · simp
          · simp
    have hsum2 : (∑ x : Fin N × Fin d, (if i = x.1 ∧ a = x.2 then (1 : ℝ) else 0) *
          (if b = x.2 then -τ2 * g.ofLp x.1 else 0)) = if a = b then -g.ofLp i * τ2 else 0 := by
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (i, a)
          (fun x _ hxi ↦ by
            have : ¬ (i = x.1 ∧ a = x.2) := fun h ↦ hxi (Prod.ext h.1.symm h.2.symm)
            simp [this])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp only [and_self, ↓reduceIte, one_mul]
        ring
      · simp only [hab, ↓reduceIte]
        exact Finset.sum_eq_zero fun x _ ↦ by
          split_ifs with h1 h2
          · exact absurd (h1.2.trans h2.symm) hab
          · simp
          · simp
          · simp
    rw [hsum1, hsum2]
    split_ifs <;> ring
  have hL_bot : (L * Lᵀ).submatrix Sum.inr Sum.inr = τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.of_apply, L, ι]
    rw [Fintype.sum_sum_type]
    have hsum1 : (∑ x : Fin d, (if a = x then τ2 / σ₀ else 0) *
          (if b = x then τ2 / σ₀ else 0)) = if a = b then τ2 ^ 2 * σ₀ ^ (-2 : ℤ) else 0 := by
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single a (fun x _ hxa ↦ by simp [Ne.symm hxa])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp only [↓reduceIte, _root_.zpow_neg]
        field_simp [hσ.ne']
      · simp only [hab, ↓reduceIte]
        exact Finset.sum_eq_zero fun x _ ↦ by
          split_ifs with h1 h2
          · exact absurd (h1.trans h2.symm) hab
          · simp
          · simp
          · simp
    have hsum2 : (∑ x : Fin N × Fin d, (if a = x.2 then -τ2 * g.ofLp x.1 else 0) *
          (if b = x.2 then -τ2 * g.ofLp x.1 else 0)) =
        if a = b then τ2 ^ 2 * ‖g‖ ^ 2 else 0 := by
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        rw [Fintype.sum_prod_type]
        have hrow : ∀ j : Fin N,
            (∑ x : Fin d, (if a = x then -τ2 * g.ofLp j else 0) *
              (if a = x then -τ2 * g.ofLp j else 0)) = τ2 ^ 2 * g.ofLp j ^ 2 := fun j ↦ by
          rw [Finset.sum_eq_single a (fun x _ hxa ↦ by simp [Ne.symm hxa])
            (fun hm ↦ absurd (Finset.mem_univ _) hm)]
          simp only [↓reduceIte]
          ring
        simp_rw [hrow, ← Finset.mul_sum]
        have hgn : ‖g‖ ^ 2 = ∑ j : Fin N, g.ofLp j ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
        rw [hgn]
      · simp only [hab, ↓reduceIte]
        exact Finset.sum_eq_zero fun x _ ↦ by
          split_ifs with h1 h2
          · exact absurd (h1.trans h2.symm) hab
          · simp
          · simp
          · simp
    rw [hsum1, hsum2]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, hτ_sq, mul_one]
      have hτ_inv : τ2 * (σ₀ ^ (-2 : ℤ) + ‖g‖ ^ 2) = 1 := by
        dsimp only [τ2]
        have hne : σ₀ ^ (-2 : ℤ) + ‖g‖ ^ 2 ≠ 0 := by positivity
        exact inv_mul_cancel₀ hne
      calc τ2 ^ 2 * σ₀ ^ (-2 : ℤ) + τ2 ^ 2 * ‖g‖ ^ 2
          = τ2 * (τ2 * (σ₀ ^ (-2 : ℤ) + ‖g‖ ^ 2)) := by ring
        _ = τ2 * 1 := by rw [hτ_inv]
        _ = τ2 := mul_one _
    · simp only [hab, ↓reduceIte, mul_zero, add_zero]
  have hlin_meas : Measurable L.toEuclideanLin :=
    L.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hLZ_law : π_all.map (fun z ↦ L.toEuclideanLin (Z_all z)) =
      multivariateGaussian 0 (L * Lᵀ) := by
    rw [show (fun z ↦ L.toEuclideanLin (Z_all z)) = L.toEuclideanLin ∘ Z_all from rfl,
      ← Measure.map_map hlin_meas hZ_meas, hZ_all_law]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosDef.one.posSemidef L 0
    simpa using haff
  have hLLT_psd : (L * Lᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose L
  have hind_prod := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
    (0 : EuclideanSpace ℝ κ) hLLT_psd).mpr hL_off
  let unpack : EuclideanSpace ℝ (Fin N × Fin d) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun v i ↦ WithLp.toLp 2 (fun a : Fin d ↦ v.ofLp (i, a))
  have hunpack_meas : Measurable unpack :=
    Measurable.of_eval fun i ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun a ↦ (continuous_apply (i, a)).measurable.comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin N × Fin d ↦ ℝ)).measurable)
  have hX_coord : ∀ z : ι → ℝ,
      X_fn (Ψ z) = unpack (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).1 := by
    intro z
    ext i a
    simp only [X_fn, Ψ, unpack, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.sumEquivProd]
    change (g.ofLp i * σ₀) * z (Sum.inl a) + z (Sum.inr (i, a)) =
      ∑ c : ι, L (Sum.inl (i, a)) c * (Z_all z).ofLp c
    rw [Fintype.sum_sum_type]
    have h1 : (∑ b : Fin d, L (Sum.inl (i, a)) (Sum.inl b) * (Z_all z).ofLp (Sum.inl b)) =
        (g.ofLp i * σ₀) * z (Sum.inl a) := by
      rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [L, Ne.symm hba])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [L, Z_all]
    have h2 : (∑ x : Fin N × Fin d, L (Sum.inl (i, a)) (Sum.inr x) * (Z_all z).ofLp (Sum.inr x)) =
        z (Sum.inr (i, a)) := by
      rw [Finset.sum_eq_single (i, a)
        (fun x _ hxi ↦ by
          have : ¬ (i = x.1 ∧ a = x.2) := fun h ↦ hxi (Prod.ext h.1.symm h.2.symm)
          simp [L, this])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [L, Z_all]
    rw [h1, h2]
  have hη_coord : ∀ z : ι → ℝ,
      η_fn (Ψ z) = (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).2 := by
    intro z
    ext a
    simp only [η_fn, Ψ, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.sumEquivProd]
    change σ₀ * z (Sum.inl a) - τ2 * ∑ i : Fin N, g.ofLp i * ((g.ofLp i * σ₀) * z (Sum.inl a) +
        z (Sum.inr (i, a))) =
      ∑ c : ι, L (Sum.inr a) c * (Z_all z).ofLp c
    rw [Fintype.sum_sum_type]
    have h1 : (∑ b : Fin d, L (Sum.inr a) (Sum.inl b) * (Z_all z).ofLp (Sum.inl b)) =
        (τ2 / σ₀) * z (Sum.inl a) := by
      rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [L, Ne.symm hba])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [L, Z_all]
    have h2 : (∑ x : Fin N × Fin d, L (Sum.inr a) (Sum.inr x) * (Z_all z).ofLp (Sum.inr x)) =
        -τ2 * ∑ i : Fin N, g.ofLp i * z (Sum.inr (i, a)) := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ j : Fin N,
          (∑ b : Fin d, L (Sum.inr a) (Sum.inr (j, b)) * (Z_all z).ofLp (Sum.inr (j, b))) =
            (-τ2 * g.ofLp j) * z (Sum.inr (j, a)) := fun j ↦ by
        rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [L, Ne.symm hba])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp [L, Z_all]
      simp_rw [hrow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2]
    have hgn : ∑ i : Fin N, g.ofLp i ^ 2 = ‖g‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    have hexp : σ₀ * z (Sum.inl a) - τ2 * ∑ i : Fin N, g.ofLp i *
          ((g.ofLp i * σ₀) * z (Sum.inl a) + z (Sum.inr (i, a))) =
        σ₀ * (1 - τ2 * ∑ i : Fin N, g.ofLp i ^ 2) * z (Sum.inl a) -
          τ2 * ∑ i : Fin N, g.ofLp i * z (Sum.inr (i, a)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hsum_sq : ∑ i : Fin N, g.ofLp i * ((g.ofLp i * σ₀) * z (Sum.inl a)) =
          σ₀ * z (Sum.inl a) * ∑ i : Fin N, g.ofLp i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_sq]; ring
    rw [hexp, hgn]
    have hcoeff : σ₀ * (1 - τ2 * ‖g‖ ^ 2) = τ2 / σ₀ := by
      have hτ_inv : τ2 * (σ₀ ^ (-2 : ℤ) + ‖g‖ ^ 2) = 1 := by
        dsimp only [τ2]
        exact inv_mul_cancel₀ (by positivity)
      have h1sub : 1 - τ2 * ‖g‖ ^ 2 = τ2 * σ₀ ^ (-2 : ℤ) := by linarith
      rw [h1sub, _root_.zpow_neg, zpow_two]
      field_simp [hσ.ne']
    rw [hcoeff]; ring
  have hX_meas : Measurable X_fn := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact (measurable_fst.const_smul (g.ofLp i * σ₀)).add
      ((measurable_pi_apply i).comp measurable_snd)
  have hη_meas : Measurable η_fn := by
    refine (measurable_fst.const_smul σ₀).sub ?_
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp hX_meas).const_smul (g.ofLp i)).const_smul τ2
  have hind_z : IndepFun (fun z ↦ X_fn (Ψ z)) (fun z ↦ η_fn (Ψ z)) π_all := by
    have heq1 : (fun z ↦ X_fn (Ψ z)) =
        unpack ∘ (fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).1) :=
      funext hX_coord
    have heq2 : (fun z ↦ η_fn (Ψ z)) =
        fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).2 :=
      funext hη_coord
    rw [heq1, heq2]
    have hind_LZ : IndepFun
        (fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).1)
        (fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).2) π_all := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t hs ht
      have hpre : ∀ u : Set (EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin d)),
          MeasurableSet u →
          π_all ((fun z ↦ EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))) ⁻¹' u) =
            (multivariateGaussian 0 (L * Lᵀ)) (EuclideanSpace.sumEquivProd ⁻¹' u) := by
        intro u hu
        rw [← hLZ_law, show (fun z ↦ L.toEuclideanLin (Z_all z)) = L.toEuclideanLin ∘ Z_all
          from rfl, Measure.map_apply (hlin_meas.comp hZ_meas)
          (EuclideanSpace.sumEquivProd.continuous.measurable hu)]
        rfl
      have h1 :
          π_all ((fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).1) ⁻¹' s) =
          (multivariateGaussian 0 (L * Lᵀ))
            ((fun x ↦ (EuclideanSpace.sumEquivProd x).1) ⁻¹' s) := by
        have hs1 :
            ((fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).1) ⁻¹' s) =
              ((fun z ↦ EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))) ⁻¹'
                (s ×ˢ Set.univ)) := by ext z; simp
        have hs2 :
            ((fun x : EuclideanSpace ℝ ((Fin N × Fin d) ⊕ Fin d) ↦
                (EuclideanSpace.sumEquivProd x).1) ⁻¹' s) =
              (EuclideanSpace.sumEquivProd ⁻¹'
                (s ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) := by
          ext x; simp
        rw [hs1, hs2]
        exact hpre (s ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))
          (hs.prod MeasurableSet.univ)
      have h2 :
          π_all ((fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).2) ⁻¹' t) =
          (multivariateGaussian 0 (L * Lᵀ))
            ((fun x ↦ (EuclideanSpace.sumEquivProd x).2) ⁻¹' t) := by
        have ht1 :
            ((fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).2) ⁻¹' t) =
              ((fun z ↦ EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))) ⁻¹'
                (Set.univ ×ˢ t)) := by ext z; simp
        have ht2 :
            ((fun x : EuclideanSpace ℝ ((Fin N × Fin d) ⊕ Fin d) ↦
                (EuclideanSpace.sumEquivProd x).2) ⁻¹' t) =
              (EuclideanSpace.sumEquivProd ⁻¹'
                ((Set.univ : Set (EuclideanSpace ℝ (Fin N × Fin d))) ×ˢ t)) := by
          ext x; simp
        rw [ht1, ht2]
        exact hpre ((Set.univ : Set (EuclideanSpace ℝ (Fin N × Fin d))) ×ˢ t)
          (MeasurableSet.univ.prod ht)
      have h12 :
          π_all ((fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).1) ⁻¹' s ∩
            (fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).2) ⁻¹' t) =
          (multivariateGaussian 0 (L * Lᵀ))
            ((fun x ↦ (EuclideanSpace.sumEquivProd x).1) ⁻¹' s ∩
              (fun x ↦ (EuclideanSpace.sumEquivProd x).2) ⁻¹' t) := by
        have hst1 :
            ((fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).1) ⁻¹' s ∩
              (fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).2) ⁻¹' t) =
              ((fun z ↦ EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))) ⁻¹'
                (s ×ˢ t)) := rfl
        have hst2 :
            ((fun x ↦ (EuclideanSpace.sumEquivProd x).1) ⁻¹' s ∩
              (fun x ↦ (EuclideanSpace.sumEquivProd x).2) ⁻¹' t) =
              (EuclideanSpace.sumEquivProd ⁻¹' (s ×ˢ t)) := rfl
        rw [hst1, hst2]
        exact hpre (s ×ˢ t) (hs.prod ht)
      rw [h1, h2, h12]
      exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_prod) s t hs ht
    exact hind_LZ.comp hunpack_meas measurable_id
  refine ⟨?_, ?_⟩
  · rw [← hΨ_law, indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    rw [Measure.map_apply hΨ_meas (hX_meas hs), Measure.map_apply hΨ_meas (hη_meas ht),
      Measure.map_apply hΨ_meas ((hX_meas hs).inter (hη_meas ht))]
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_z) s t hs ht
  · have hη_eq : (ν_W.prod ν_Z).map η_fn =
        (multivariateGaussian 0 (L * Lᵀ)).map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) := by
      rw [← hΨ_law, Measure.map_map hη_meas hΨ_meas, show η_fn ∘ Ψ = fun z ↦
          (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).2 from funext hη_coord,
        show (fun z ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (Z_all z))).2) =
          (fun x ↦ (EuclideanSpace.sumEquivProd x).2) ∘ (L.toEuclideanLin ∘ Z_all)
          from rfl,
        ← Measure.map_map (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin N × Fin d)
          (κ := Fin d)).continuous.snd.measurable (hlin_meas.comp hZ_meas),
        show π_all.map (L.toEuclideanLin ∘ Z_all) =
          π_all.map (fun z ↦ L.toEuclideanLin (Z_all z)) from rfl,
        hLZ_law]
    rw [hη_eq]
    have hproj : (fun x : EuclideanSpace ℝ κ ↦ (EuclideanSpace.sumEquivProd x).2) =
        fun x ↦ WithLp.toLp 2 (fun a : Fin d ↦ x.ofLp (Sum.inr a)) := rfl
    rw [hproj, TauCeti.Probability.map_comp_multivariateGaussian 0 hLLT_psd Sum.inr]
    have hsub_eq : (L * Lᵀ).submatrix Sum.inr Sum.inr = τ ^ 2 • 1 := hL_bot
    have hzero : WithLp.toLp 2 (fun k : Fin d ↦ (0 : EuclideanSpace ℝ κ) (Sum.inr k)) = 0 := by
      ext a; simp
    have hsmul := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosDef.one.posSemidef 0 τ
    simp only [smul_zero, add_zero] at hsmul
    rw [hzero, hsub_eq, ← hsmul]
    simp [multivariateGaussian_zero_one]

end Papers.arxiv_2402_08288
