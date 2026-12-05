module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Afonso Barrionuevo, Felipe Gonçalves, José Victor Medeiros, Lucas Oliveira, "On the Uniqueness
of the Norton-Sullivan Quasiconformal extension", arXiv:2409.19805v2 (2026-01-30),
https://arxiv.org/abs/2409.19805v2. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2409.19805/README.md. -/

public import Papers.arxiv_2409_19805.VariationalLemmas

import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.VectorMeasure.IntegrationByParts

/-!
# Variational Analysis and Two-Point Support (`arxiv-2409.19805`, Section 4, Steps 1–3)

Main interface for Section 4, Steps 1, 2, and 3 of Theorem 2 in Barrionuevo, Gonçalves, Medeiros,
and Oliveira, *On the Uniqueness of the Norton-Sullivan Quasiconformal extension*
(`FinalBGOM.tex`, lines 755–831), in
`namespace Papers.«arxiv-2409.19805»`.
Re-exports `eq_genid_of_linear_weak_at_I`, `etaTest`, `derivMulEta`, `var_identity_functional`,
and `var_identity_measures` from `Papers.«arxiv-2409.19805».VariationalLemmas`, and supplies:

- **Step 1 (Measure integral representation and general-point formula)**:
  `exists_integral_rep_at_I` (`\label{Enewform}`) and `eq_genid_measures_of_linear_weak_at_I`
  (`\label{eq:genid}`).
- **Step 3 (Two-point support modulo integration by parts)**:
  `exists_two_point_weights_of_linear_weak_at_I` (`\label{Enewfunc}`).

## Source correspondence

- `FinalBGOM.tex`, Section 4 (lines 755–831):
  - Step 1 (`\label{Enewform}`, `\label{eq:genid}`): `exists_integral_rep_at_I`,
    `eq_genid_of_linear_weak_at_I`, `eq_genid_measures_of_linear_weak_at_I`.
  - Step 2 (`\label{eq:varidentity}`): `etaTest`, `derivMulEta`, `var_identity_functional`,
    `var_identity_measures` (exported via `VariationalLemmas`).
  - Step 3 (`\label{Enewfunc}`): `exists_two_point_weights_of_linear_weak_at_I`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace UpperHalfPlane
open scoped ContDiff Distributions Topology

namespace Papers.arxiv_2409_19805

/-! ### 1. Step 1 Measure Forms (`\label{Enewform}`, `\label{eq:genid}`) -/

section Step1Measures

/-- **Step 1a (`\label{Enewform}`)**: any bounded `ℝ`-linear functional `Λ : C¹₀(ℝ) →L[ℝ] ℂ`
admits a representation by regular complex Borel measures `(ν, μ)`, yielding the integral
representation of `E(id + φ)(i)` for `φ ∈ ℬ_∞(ε₀)`. -/
theorem exists_integral_rep_at_I {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} {ε₀ : ℝ}
    {Λ : C1VanishingMap →L[ℝ] ℂ} {R : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ}
    (hE_I : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
      ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
        (E ⟨fun x ↦ x + φ x, hf⟩ UpperHalfPlane.I : ℂ) =
          Complex.I + Λ (C1VanishingMap.ofTestFunction φ) + R φ) :
    ∃ ν μ : ComplexMeasure ℝ,
      ν.variation.Regular ∧ μ.variation.Regular ∧
      C1VanishingMap.complexDualPairing ν μ = Λ ∧
      ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
        ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
          (E ⟨fun x ↦ x + φ x, hf⟩ UpperHalfPlane.I : ℂ) =
            Complex.I +
              (∫ᵛ t, (φ t : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) +
              Complex.I * ∫ᵛ t, ((deriv φ t : ℝ) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] +
              R φ := by
  obtain ⟨ν, μ, hν, hμ, hΛ, -, -⟩ := C1VanishingMap.exists_regular_complexDualPairing_eq Λ
  refine ⟨ν, μ, hν, hμ, hΛ, fun φ hφ hf ↦ ?_⟩
  rw [hE_I φ hφ hf, ← hΛ, C1VanishingMap.complexDualPairing_ofTestFunction]
  ring

/-- **Step 1b (`\label{eq:genid}`, measure form)**: when `Λ = complexDualPairing ν μ`, the
general-point identity expresses `E(id + φ)(z)` directly in terms of `ν` and `μ`. -/
theorem eq_genid_measures_of_linear_weak_at_I {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} {ε₀ : ℝ}
    {Λ : C1VanishingMap →L[ℝ] ℂ} {R : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ}
    {ν μ : ComplexMeasure ℝ}
    (hE : IsAdmissibleExtension E) (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hE_I : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
      ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
        (E ⟨fun x ↦ x + φ x, hf⟩ UpperHalfPlane.I : ℂ) =
          Complex.I + Λ (C1VanishingMap.ofTestFunction φ) + R φ)
    (hΛ : C1VanishingMap.complexDualPairing ν μ = Λ)
    (z : ℍ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : C1VanishingMap.derivNorm φ < ε₀)
    (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)) :
    (E ⟨fun x ↦ x + φ x, hf⟩ z : ℂ) =
      (z : ℂ) +
        (∫ᵛ t, (φ (z.re + z.im * t) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) +
        Complex.I * (z.im : ℂ) *
          ∫ᵛ t, ((deriv φ (z.re + z.im * t) : ℝ) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] +
        (z.im : ℂ) * R (C1VanishingMap.rescaleAffine z.re z.im φ) := by
  rw [eq_genid_of_linear_weak_at_I hE hε₀ hE_I z φ hφ hf, ← hΛ,
    C1VanishingMap.complexDualPairing_ofTestFunction]
  have hy_ne : z.im ≠ 0 := z.im_pos.ne'
  have hν_eq :
      (z.im : ℂ) * ∫ᵛ t, (C1VanishingMap.rescaleAffine z.re z.im φ t : ℂ)
          ∂[ContinuousLinearMap.mul ℝ ℂ; ν] =
        ∫ᵛ t, (φ (z.re + z.im * t) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
    rw [← VectorMeasure.integral_const_mul]
    congr 1 with t; rw [C1VanishingMap.rescaleAffine_apply]; push_cast
    rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hy_ne,
      Complex.ofReal_one, one_mul]
  have hμ_eq :
      ∫ᵛ t, ((deriv (C1VanishingMap.rescaleAffine z.re z.im φ) t : ℝ) : ℂ)
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        ∫ᵛ t, ((deriv φ (z.re + z.im * t) : ℝ) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
    congr 1 with t; rw [C1VanishingMap.deriv_rescaleAffine hy_ne z.re φ t]
  rw [mul_add, hν_eq, hμ_eq]; ring

end Step1Measures

/-! ### 2. Step 3: Two-Point Support Modulo Integration by Parts (`\label{Enewfunc}`) -/

section Step3

private lemma measurable_complexMeasure_Iic (σ : ComplexMeasure ℝ) :
    Measurable (fun t : ℝ ↦ σ (Iic t)) := by
  have hsm (ρ : SignedMeasure ℝ) : Measurable (fun t : ℝ ↦ ρ (Iic t)) := by
    have hsub : (fun t : ℝ ↦ ρ (Iic t)) = fun t : ℝ ↦
        ρ.toJordanDecomposition.posPart.real (Iic t) -
          ρ.toJordanDecomposition.negPart.real (Iic t) := funext fun t ↦
      ρ.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic
    have hm1 : Monotone (fun t : ℝ ↦ ρ.toJordanDecomposition.posPart.real (Iic t)) :=
      fun _ _ h ↦ measureReal_mono (Iic_subset_Iic.mpr h)
    have hm2 : Monotone (fun t : ℝ ↦ ρ.toJordanDecomposition.negPart.real (Iic t)) :=
      fun _ _ h ↦ measureReal_mono (Iic_subset_Iic.mpr h)
    rw [hsub]; exact hm1.measurable.sub hm2.measurable
  have hsplit : (fun t : ℝ ↦ σ (Iic t)) = fun t : ℝ ↦
      ((ComplexMeasure.re σ (Iic t) : ℝ) : ℂ) +
        Complex.I * ((ComplexMeasure.im σ (Iic t) : ℝ) : ℂ) := by
    ext t; apply Complex.ext <;> simp [show (σ (Iic t)).re = ComplexMeasure.re σ (Iic t) from rfl,
      show (σ (Iic t)).im = ComplexMeasure.im σ (Iic t) from rfl]
  rw [hsplit]
  exact (Complex.continuous_ofReal.measurable.comp (hsm (ComplexMeasure.re σ))).add
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hsm (ComplexMeasure.im σ))))

private lemma norm_complexMeasure_Iic_le (σ : ComplexMeasure ℝ) (t : ℝ) :
    ‖σ (Iic t)‖ ≤ σ.variation.real univ :=
  (VectorMeasure.norm_measure_le_variation).trans (measureReal_mono (subset_univ _))

private lemma intervalIntegrable_complexMeasure_Iic (σ : ComplexMeasure ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ σ (Iic t)) volume a b := by
  rw [intervalIntegrable_iff]
  have hfin : volume (Set.uIoc a b) < ⊤ := by
    rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  exact IntegrableOn.of_bound hfin (measurable_complexMeasure_Iic σ).aestronglyMeasurable
    (σ.variation.real univ) (ae_of_all _ fun t ↦ norm_complexMeasure_Iic_le σ t)

private lemma locallyIntegrable_W (ν μ : ComplexMeasure ℝ) :
    LocallyIntegrable (fun t ↦ (∫ s in (0 : ℝ)..t, ν (Iic s)) - Complex.I * μ (Iic t)) volume := by
  refine (intervalIntegral.continuous_primitive (intervalIntegrable_complexMeasure_Iic ν)
    0).locallyIntegrable.sub ?_
  rw [locallyIntegrable_iff]
  intro K hK
  exact IntegrableOn.of_bound hK.measure_lt_top
    ((measurable_complexMeasure_Iic μ).const_mul Complex.I).aestronglyMeasurable
    (μ.variation.real univ) (ae_of_all _ fun t ↦ by
      rw [norm_mul, Complex.norm_I, one_mul]; exact norm_complexMeasure_Iic_le μ t)

private lemma integrable_test_mul_W {ν μ : ComplexMeasure ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Integrable (fun t ↦ (f t : ℂ) * ((∫ s in (0 : ℝ)..t, ν (Iic s)) - Complex.I * μ (Iic t))) := by
  let tf : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨f, hf, hfc, by simp⟩
  exact (tf.integrable_smul ((locallyIntegrable_W ν μ).locallyIntegrableOn univ)).congr
    (ae_of_all _ fun t ↦ by simp [tf, Complex.real_smul])

private lemma continuousWithinAt_complexMeasure_Iic_Ici (σ : ComplexMeasure ℝ) (t₀ : ℝ) :
    ContinuousWithinAt (fun t ↦ σ (Iic t)) (Ici t₀) t₀ := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  let s : ℕ → Set ℝ := fun n ↦ Ioc t₀ (t₀ + 1 / ((n : ℝ) + 1))
  have hs_anti : Antitone s := fun m n hmn x hx ↦ ⟨hx.1, hx.2.trans <| by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    linarith [one_div_le_one_div_of_le hm1 hle]⟩
  have hs_inter : ⋂ n, s n = ∅ := by
    ext x
    refine ⟨fun hx ↦ ?_, False.elim⟩
    rw [mem_iInter] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (hx 0).1)
    linarith [(hx n).2]
  have hlim : Tendsto (fun n ↦ σ.variation (s n)) atTop (𝓝 0) := by
    have h0 := tendsto_measure_iInter_atTop (μ := σ.variation) (s := s)
      (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hs_anti ⟨0, measure_ne_top _ _⟩
    rw [hs_inter, measure_empty] at h0
    exact h0
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hlim) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hε))
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun y hy hdist ↦ ?_⟩
  have hy_lt : y < t₀ + 1 / ((N : ℝ) + 1) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hdist; linarith
  have hdiff : σ (Iic y) - σ (Iic t₀) = σ (Ioc t₀ y) := by
    have hdisj : Disjoint (Iic t₀) (Ioc t₀ y) := Set.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [mem_Iic] at h1; rw [mem_Ioc] at h2; linarith
    have hadd := VectorMeasure.of_union (v := σ) hdisj measurableSet_Iic measurableSet_Ioc
    rw [Iic_union_Ioc_eq_Iic hy] at hadd; exact (eq_sub_of_add_eq' hadd.symm).symm
  rw [dist_eq_norm, hdiff]
  have hn1 : ‖σ (Ioc t₀ y)‖ ≤ σ.variation.real (Ioc t₀ y) := VectorMeasure.norm_measure_le_variation
  have hn2 : σ.variation.real (Ioc t₀ y) ≤ σ.variation.real (s N) :=
    measureReal_mono fun x hx ↦ ⟨hx.1, hx.2.trans hy_lt.le⟩
  have hn3 : σ.variation.real (s N) ≤ ε / 2 := by
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hN N le_rfl)
  linarith

private lemma eqOn_Ioo_of_ae_eq_of_continuousOn_of_rightContinuous {p q : ℝ} {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Ioo p q)) (hg : ∀ t ∈ Ioo p q, ContinuousWithinAt g (Ici t) t)
    (hae : f =ᵐ[volume.restrict (Ioo p q)] g) : EqOn f g (Ioo p q) := by
  intro t₀ ht₀
  have hsub : ∀ n : ℕ, ∃ x ∈ Ioo t₀ (min q (t₀ + 1 / ((n : ℝ) + 1))), f x = g x := fun n ↦ by
    have hlt : t₀ < min q (t₀ + 1 / ((n : ℝ) + 1)) :=
      lt_min ht₀.2 (lt_add_of_pos_right t₀ (by positivity))
    set J := Ioo t₀ (min q (t₀ + 1 / ((n : ℝ) + 1)))
    have hJ_pos : 0 < volume J := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
    have hnull : volume (J ∩ {x | (p < x ∧ x < q) ∧ f x ≠ g x}) = 0 := by
      have h0 : volume {x | (p < x ∧ x < q) ∧ f x ≠ g x} = 0 := by
        simpa [ae_iff, not_imp, and_assoc] using (ae_restrict_iff' measurableSet_Ioo).mp hae
      exact measure_mono_null inter_subset_right h0
    by_contra hnone; push Not at hnone
    have hsub_null : J ⊆ J ∩ {x | (p < x ∧ x < q) ∧ f x ≠ g x} := fun x hx ↦
      ⟨hx, ⟨ht₀.1.trans hx.1, hx.2.trans_le (min_le_left _ _)⟩, hnone x hx⟩
    exact hJ_pos.ne' (measure_mono_null hsub_null hnull)
  choose xs hxs_mem hxs_eq using hsub
  have hxs_lim : Tendsto xs atTop (𝓝[≥] t₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := t₀)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ (hxs_mem n).1.le) (fun n ↦ (hxs_mem n).2.le.trans (min_le_right _ _)),
      Eventually.of_forall fun n ↦ (hxs_mem n).1.le⟩
  exact tendsto_nhds_unique (((hf.continuousWithinAt ht₀).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht₀))).tendsto.comp hxs_lim)
    (((hg t₀ ht₀).tendsto.comp hxs_lim).congr' (Eventually.of_forall fun n ↦ (hxs_eq n).symm))

private lemma integral_mul_complexMeasure_eq_neg_integral_Iic (σ : ComplexMeasure ℝ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) :
    ∫ᵛ x, (g x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; σ] =
      -∫ x, ((deriv g x : ℝ) : ℂ) * σ (Iic x) := by
  have hφw : σ.Integrable g := hg.continuous.integrable_of_hasCompactSupport hgs
  have hcompat : ∫ᵛ x, (g x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; σ] = ∫ᵛ x, g x ∂•σ := by
    have hm := VectorMeasure.map_integral_comp_eq_integral_mapRangeL σ hφw
      Complex.ofRealCLM (ContinuousLinearMap.id ℝ ℂ) (ContinuousLinearMap.id ℝ ℂ)
      (B := ContinuousLinearMap.mul ℝ ℂ)
      (B' := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ))
      fun x y ↦ by simp [Complex.real_smul]
    have hid : VectorMeasure.mapRangeL (ContinuousLinearMap.id ℝ ℂ) σ = σ := by ext s; simp
    simpa only [hid, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply] using hm
  rw [hcompat, ← neg_neg (∫ᵛ x, g x ∂•σ),
    ← VectorMeasure.integral_deriv_smul_apply_Iic_eq_neg_integral σ hg hgs]
  exact congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x ↦ by
    change ((deriv g x : ℝ) : ℂ) * σ (Iic x) = deriv g x • σ (Iic x)
    rw [Complex.real_smul]))

private lemma integral_mul_complexMeasure_Iic_eq_boundary_sub_integral_primitive
    (σ : ComplexMeasure ℝ) {p q : ℝ} (hpq : p ≤ q) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) :
    ∫ t in p..q, (h t : ℂ) * σ (Iic t) =
      (h q : ℂ) * (∫ s in (0 : ℝ)..q, σ (Iic s)) -
        (h p : ℂ) * (∫ s in (0 : ℝ)..p, σ (Iic s)) -
      ∫ u in p..q, ((deriv h u : ℝ) : ℂ) * (∫ s in (0 : ℝ)..u, σ (Iic s)) := by
  let F : ℝ → ℂ := fun t ↦ σ (Iic t)
  let G : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, F s
  have hF_int : ∀ a b, IntervalIntegrable F volume a b := intervalIntegrable_complexMeasure_Iic σ
  have hh_diff : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hdh_cont : Continuous (deriv h) := hh.continuous_deriv le_rfl
  have hG_cont : Continuous G := intervalIntegral.continuous_primitive hF_int 0
  rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq]
  let ker : ℝ → ℝ → ℂ := fun t u ↦ if t < u then ((deriv h u : ℝ) : ℂ) * F t else 0
  have hker : Integrable (Function.uncurry ker)
      ((volume.restrict (Ioc p q)).prod (volume.restrict (Ioc p q))) := by
    have : IsFiniteMeasure (volume.restrict (Ioc p q)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc p q) (f := deriv h) hdh_cont.continuousOn
    have hMh_nn : 0 ≤ Mh := le_trans (norm_nonneg _) (hMh p ⟨le_rfl, hpq⟩)
    refine Integrable.of_bound ?_ (Mh * σ.variation.real univ) ?_
    · refine (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        ((Complex.continuous_ofReal.measurable.comp
          (hdh_cont.measurable.comp measurable_snd)).mul
          ((measurable_complexMeasure_Iic σ).comp measurable_fst))
        measurable_const).aestronglyMeasurable
    · rw [Measure.prod_restrict (Ioc p q) (Ioc p q)]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with
        ⟨t, u⟩ ⟨_, hu⟩
      dsimp only [Function.uncurry, ker]
      split_ifs
      · rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hMh u (Ioc_subset_Icc_self hu)) (norm_complexMeasure_Iic_le σ t)
          (norm_nonneg _) hMh_nn
      · simp only [norm_zero]; exact mul_nonneg hMh_nn measureReal_nonneg
  have h_ftc : Set.EqOn (fun t ↦ (h t : ℂ) * F t)
      (fun t ↦ (h q : ℂ) * F t - ∫ u in Ioc p q, ker t u) (Ioc p q) := fun t ht ↦ by
    have h1 : h t = h q - ∫ u in t..q, deriv h u := by
      have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hh_diff u).hasDerivAt) (hdh_cont.intervalIntegrable t q)
      linarith
    have h2 : ((∫ u in t..q, deriv h u : ℝ) : ℂ) =
        ∫ u in Ioc p q, (if t < u then ((deriv h u : ℝ) : ℂ) else 0) := by
      have hc := (Complex.ofRealCLM.integral_comp_comm
        (hdh_cont.integrableOn_Ioc (μ := volume) (a := t) (b := q))).symm
      change ((∫ u in Ioc t q, deriv h u : ℝ) : ℂ) =
        ∫ u in Ioc t q, ((deriv h u : ℝ) : ℂ) at hc
      rw [intervalIntegral.integral_of_le ht.2, hc,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1 with u; simp only [indicator, mem_Ioc]
      by_cases htu : t < u <;> by_cases huq : u ≤ q
      · have hpu : p < u := ht.1.trans htu
        simp only [htu, huq, hpu, and_self, ↓reduceIte]
      · simp only [htu, huq, and_false, ↓reduceIte]
      · simp only [htu, huq, false_and, ↓reduceIte, ite_self]
      · simp only [htu, huq, and_false, ↓reduceIte]
    have h3 : (∫ u in Ioc p q, ker t u) =
        (∫ u in Ioc p q, (if t < u then ((deriv h u : ℝ) : ℂ) else 0)) * F t := by
      rw [← integral_mul_const]; congr 1 with u; dsimp only [ker]; split_ifs <;> simp
    change (h t : ℂ) * F t = (h q : ℂ) * F t - ∫ u in Ioc p q, ker t u
    rw [h3, ← h2, h1]; push_cast; ring
  have hsplit_t : ∫ t in Ioc p q, (h t : ℂ) * F t =
      (h q : ℂ) * (∫ t in Ioc p q, F t) - ∫ t in Ioc p q, ∫ u in Ioc p q, ker t u := by
    rw [setIntegral_congr_fun measurableSet_Ioc h_ftc]
    have ha : IntegrableOn (fun t ↦ (h q : ℂ) * F t) (Ioc p q) := (hF_int p q).1.const_mul _
    have hb : IntegrableOn (fun t ↦ ∫ u in Ioc p q, ker t u) (Ioc p q) := hker.integral_prod_left
    exact (integral_sub ha hb).trans (by rw [integral_const_mul])
  have hinner (u : ℝ) (hu : u ∈ Ioc p q) :
      (∫ t in Ioc p q, ker t u) = ((deriv h u : ℝ) : ℂ) * (G u - G p) := by
    have hcongr : Set.EqOn (fun t ↦ ker t u)
        (fun t ↦ ((deriv h u : ℝ) : ℂ) * (Ioo p u).indicator F t) (Ioc p q) := fun t ht ↦ by
      simp only [ker, indicator, mem_Ioo, ht.1, true_and]; split_ifs <;> simp
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul]
    have hind : (∫ t in Ioc p q, (Ioo p u).indicator F t) = ∫ t in Ioc p q ∩ Ioo p u, F t :=
      setIntegral_indicator measurableSet_Ioo
    have hinter : Ioc p q ∩ Ioo p u = Ioo p u :=
      inter_eq_right.mpr fun t ht ↦ ⟨ht.1, ht.2.le.trans hu.2⟩
    rw [hinter] at hind
    rw [hind, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu.1.le,
      intervalIntegral.integral_interval_sub_left (hF_int 0 u) (hF_int 0 p)]
  rw [hsplit_t, MeasureTheory.integral_integral_swap hker,
    setIntegral_congr_fun measurableSet_Ioc hinner]
  have h_sub_Gp : ∫ u in Ioc p q, ((deriv h u : ℝ) : ℂ) * (G u - G p) =
      (∫ u in Ioc p q, ((deriv h u : ℝ) : ℂ) * G u) - ((h q - h p : ℝ) : ℂ) * G p := by
    have ha : IntegrableOn (fun u ↦ ((deriv h u : ℝ) : ℂ) * G u) (Ioc p q) :=
      ((Complex.continuous_ofReal.comp hdh_cont).mul hG_cont).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hb : IntegrableOn (fun u ↦ ((deriv h u : ℝ) : ℂ) * G p) (Ioc p q) :=
      ((Complex.continuous_ofReal.comp hdh_cont).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).mul_const _
    have hc : ∫ u in Ioc p q, ((deriv h u : ℝ) : ℂ) = ((h q - h p : ℝ) : ℂ) := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm
        (hdh_cont.integrableOn_Ioc (μ := volume) (a := p) (b := q))
      change ∫ u in Ioc p q, ((deriv h u : ℝ) : ℂ) =
        ((∫ u in Ioc p q, deriv h u : ℝ) : ℂ) at hcomm
      rw [hcomm, ← intervalIntegral.integral_of_le hpq,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ (hh_diff u).hasDerivAt)
          (hdh_cont.intervalIntegrable p q)]
    rw [setIntegral_congr_fun measurableSet_Ioc (fun u _ ↦ show
        ((deriv h u : ℝ) : ℂ) * (G u - G p) =
          ((deriv h u : ℝ) : ℂ) * G u - ((deriv h u : ℝ) : ℂ) * G p by ring),
      integral_sub ha hb, integral_mul_const, hc]
  have hFG : ∫ t in Ioc p q, F t = G q - G p := by
    rw [← intervalIntegral.integral_of_le hpq,
      intervalIntegral.integral_interval_sub_left (hF_int 0 q) (hF_int 0 p)]
  rw [h_sub_Gp, hFG]; dsimp only [G, F]; push_cast; ring

private lemma integral_deriv_deriv_mul_W_eq_zero
    {Λ : C1VanishingMap →L[ℝ] ℂ} {ν μ : ComplexMeasure ℝ}
    (hΛ : C1VanishingMap.complexDualPairing ν μ = Λ)
    (hvar : ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ), Λ (C1VanishingMap.ofTestFunction (derivMulEta Λ φ ψ)) = 0)
    (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ t, ((deriv (deriv (derivMulEta Λ φ ψ : ℝ → ℝ)) t : ℝ) : ℂ) *
        ((∫ s in (0 : ℝ)..t, ν (Iic s)) - Complex.I * μ (Iic t)) = 0 := by
  set g := derivMulEta Λ φ ψ
  have hg_cinf : ContDiff ℝ ∞ (g : ℝ → ℝ) := g.contDiff
  have hdg_cinf : ContDiff ℝ ∞ (deriv (g : ℝ → ℝ)) := (contDiff_infty_iff_deriv.mp hg_cinf).2
  have hg_c1 : ContDiff ℝ 1 (g : ℝ → ℝ) := hg_cinf.of_le (by simp)
  have hdg_c1 : ContDiff ℝ 1 (deriv (g : ℝ → ℝ)) := hdg_cinf.of_le (by simp)
  have h0 := hvar φ ψ
  have h0' : (∫ᵛ t, (g t : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) +
      Complex.I * ∫ᵛ t, ((deriv (g : ℝ → ℝ) t : ℝ) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0 := by
    rw [← hΛ, C1VanishingMap.complexDualPairing_ofTestFunction] at h0
    rwa [hΛ] at h0
  rw [integral_mul_complexMeasure_eq_neg_integral_Iic ν hg_c1 g.hasCompactSupport,
      integral_mul_complexMeasure_eq_neg_integral_Iic μ hdg_c1 g.hasCompactSupport.deriv] at h0'
  obtain ⟨R₀, hR₀⟩ := g.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M := max R₀ 0 + 1
  have hsupp_g : ∀ t, t ∉ Ioo (-M) M →
      deriv (g : ℝ → ℝ) t = 0 ∧ deriv (deriv (g : ℝ → ℝ)) t = 0 := fun t ht ↦ by
    have ht_not : t ∉ tsupport (g : ℝ → ℝ) := fun hm ↦ by
      have h1 : |t| ≤ R₀ := by simpa [Real.norm_eq_abs] using hR₀ hm
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
      rcases ht with h | h
      · linarith [(abs_le.mp h1).1, le_max_left R₀ 0]
      · linarith [(abs_le.mp h1).2, le_max_left R₀ 0]
    exact ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ ht_not (tsupport_deriv_subset hm),
      image_eq_zero_of_notMem_tsupport fun hm ↦
        ht_not (tsupport_deriv_subset (tsupport_deriv_subset hm))⟩
  have h_nu : -∫ t, ((deriv (g : ℝ → ℝ) t : ℝ) : ℂ) * ν (Iic t) =
      ∫ t, ((deriv (deriv (g : ℝ → ℝ)) t : ℝ) : ℂ) * (∫ s in (0 : ℝ)..t, ν (Iic s)) := by
    have heq1 : ∫ t, ((deriv (g : ℝ → ℝ) t : ℝ) : ℂ) * ν (Iic t) =
        ∫ t in (-M)..M, ((deriv (g : ℝ → ℝ) t : ℝ) : ℂ) * ν (Iic t) := by
      rw [intervalIntegral.integral_of_le (by linarith [le_max_right R₀ 0]),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          simp [(hsupp_g t fun h ↦ ht (Ioo_subset_Ioc_self h)).1]]
    have heq2 : ∫ t, ((deriv (deriv (g : ℝ → ℝ)) t : ℝ) : ℂ) * (∫ s in (0 : ℝ)..t, ν (Iic s)) =
        ∫ t in (-M)..M, ((deriv (deriv (g : ℝ → ℝ)) t : ℝ) : ℂ) *
          (∫ s in (0 : ℝ)..t, ν (Iic s)) := by
      rw [intervalIntegral.integral_of_le (by linarith [le_max_right R₀ 0]),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          simp [(hsupp_g t fun h ↦ ht (Ioo_subset_Ioc_self h)).2]]
    rw [heq1, heq2, integral_mul_complexMeasure_Iic_eq_boundary_sub_integral_primitive ν
      (by linarith [le_max_right R₀ 0] : -M ≤ M) hdg_c1]
    rw [(hsupp_g M (by simp)).1, (hsupp_g (-M) (by simp)).1]; simp
  have h_mu : Complex.I * (-∫ x, ((deriv (deriv (g : ℝ → ℝ)) x : ℝ) : ℂ) * μ (Iic x)) =
      ∫ x, ((deriv (deriv (g : ℝ → ℝ)) x : ℝ) : ℂ) * (-(Complex.I * μ (Iic x))) := by
    rw [mul_neg, ← integral_const_mul, ← integral_neg]
    congr 1 with x; ring
  rw [h_nu, h_mu] at h0'
  have hint_nu : Integrable (fun t ↦ ((deriv (deriv (g : ℝ → ℝ)) t : ℝ) : ℂ) *
      (∫ s in (0 : ℝ)..t, ν (Iic s))) :=
    ((Complex.continuous_ofReal.comp (hdg_c1.continuous_deriv le_rfl)).mul
      (intervalIntegral.continuous_primitive (intervalIntegrable_complexMeasure_Iic ν)
        0)).integrable_of_hasCompactSupport
      ((g.hasCompactSupport.deriv.deriv.comp_left Complex.ofReal_zero).mul_right)
  have hint_mu : Integrable (fun t ↦ ((deriv (deriv (g : ℝ → ℝ)) t : ℝ) : ℂ) *
      (-(Complex.I * μ (Iic t)))) := by
    let dg : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨deriv g, hdg_cinf, g.hasCompactSupport.deriv, by simp⟩
    let ddg : 𝓓((⊤ : Opens ℝ), ℝ) :=
      ⟨deriv (deriv g), (contDiff_infty_iff_deriv.mp hdg_cinf).2,
        g.hasCompactSupport.deriv.deriv, by simp⟩
    have hloc : LocallyIntegrable (fun t ↦ -(Complex.I * μ (Iic t))) volume := by
      rw [locallyIntegrable_iff]; intro K hK
      refine IntegrableOn.of_bound hK.measure_lt_top
        ((measurable_complexMeasure_Iic μ).const_mul Complex.I).neg.aestronglyMeasurable
        (μ.variation.real univ) (ae_of_all _ fun t ↦ ?_)
      rw [norm_neg, norm_mul, Complex.norm_I, one_mul]; exact norm_complexMeasure_Iic_le μ t
    exact (ddg.integrable_smul (hloc.locallyIntegrableOn univ)).congr
      (ae_of_all _ fun t ↦ by simp [ddg, Complex.real_smul])
  rw [← integral_add hint_nu hint_mu] at h0'
  refine (integral_congr_ae (ae_of_all _ fun t ↦ ?_)).trans h0'
  ring

private lemma divEtaTest_exists {Λ : C1VanishingMap →L[ℝ] ℂ} {ψ : 𝓓((⊤ : Opens ℝ), ℝ)}
    {p q : ℝ} (hη : ∀ t ∈ Ioo p q, etaTest Λ ψ t ≠ 0)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθs : tsupport θ ⊆ Ioo p q) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ tsupport θ ∧
      ∀ t, χ t * etaTest Λ ψ t = θ t := by
  let χ : ℝ → ℝ := fun t ↦ if t ∈ Ioo p q then θ t / etaTest Λ ψ t else 0
  have hχ_cinf : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ Ioo p q
    · exact (hθ.contDiffAt.div ((ψ.contDiff.sub contDiff_const).sub
        (contDiff_const.mul contDiff_id)).contDiffAt (hη t ht)).congr_of_eventuallyEq
        ((isOpen_Ioo.eventually_mem ht).mono fun s hs ↦ by
          change (if s ∈ Ioo p q then θ s / etaTest Λ ψ s else 0) = θ s / etaTest Λ ψ s
          split_ifs with hmem; · rfl
          · exact absurd hs hmem)
    · have ht_not : t ∉ tsupport θ := fun hm ↦ ht (hθs hm)
      exact contDiffAt_const.congr_of_eventuallyEq <| by
        filter_upwards [(isClosed_tsupport θ).isOpen_compl.eventually_mem ht_not] with s hs
        have hθ0 : θ s = 0 := image_eq_zero_of_notMem_tsupport hs
        change (if s ∈ Ioo p q then θ s / etaTest Λ ψ s else 0) = 0
        split_ifs <;> simp [hθ0]
  have hχ_supp : tsupport χ ⊆ tsupport θ := by
    refine closure_minimal (fun t ht ↦ ?_) (isClosed_tsupport θ)
    rw [Function.mem_support] at ht; by_contra hnot
    have hθ0 : θ t = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply ht; dsimp only [χ]; split_ifs <;> simp [hθ0]
  refine ⟨χ, hχ_cinf, hχ_supp, fun t ↦ ?_⟩
  dsimp only [χ]; split_ifs with ht
  · exact div_mul_cancel₀ _ (hη t ht)
  · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hθs hm)]

private lemma exists_Ioo_subset_of_tsupport_subset_Ioo {θ : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Ioo p q) :
    ∃ p₁ q₁ : ℝ, p < p₁ ∧ p₁ < q₁ ∧ q₁ < q ∧ tsupport θ ⊆ Ioo p₁ q₁ := by
  rcases (tsupport θ).eq_empty_or_nonempty with hemp | hne
  · refine ⟨(3 * p + q) / 4, (p + 3 * q) / 4, by linarith, by linarith, by linarith, ?_⟩
    rw [hemp]; exact empty_subset _
  · obtain ⟨a, ha⟩ := hθc.isCompact.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨b, hb⟩ := hθc.isCompact.exists_isMaxOn hne continuous_id.continuousOn
    have haI := hθs ha.1; have hbI := hθs hb.1; have hab : a ≤ b := ha.2 hb.1
    refine ⟨(p + a) / 2, (b + q) / 2, by linarith [haI.1], by linarith, by linarith [hbI.2],
      fun x hx ↦ ⟨by linarith [haI.1, show a ≤ x from ha.2 hx],
        by linarith [hbI.2, show x ≤ b from hb.2 hx]⟩⟩

private lemma bump_mean_zero_primitive {p q : ℝ} {χ ρ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Ioo p q)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ Ioo p q)
    (hρint : ∫ t, ρ t = 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Ioo p q ∧
      deriv φ = fun t ↦ χ t - (∫ s, χ s) * ρ t := by
  have hχc : HasCompactSupport χ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hχs.trans Ioo_subset_Icc_self)
  refine (hχ.sub (contDiff_const.mul hρ)).exists_contDiff_deriv_eq_of_integral_eq_zero
    ((tsupport_sub _ _).trans (union_subset hχs (tsupport_mul_subset_right.trans hρs))) ?_
  rw [integral_sub (hχ.continuous.integrable_of_hasCompactSupport hχc)
    ((hρ.continuous.integrable_of_hasCompactSupport hρc).const_mul _),
    integral_const_mul, hρint, mul_one, sub_self]

private lemma integral_dd_sub_Q2_eq_zero
    {Λ : C1VanishingMap →L[ℝ] ℂ} {ν μ : ComplexMeasure ℝ}
    (hΛ : C1VanishingMap.complexDualPairing ν μ = Λ)
    (hvar : ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ), Λ (C1VanishingMap.ofTestFunction (derivMulEta Λ φ ψ)) = 0)
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {p q : ℝ} (hpq : p < q)
    (hη : ∀ t ∈ Ioo p q, etaTest Λ ψ t ≠ 0)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ Ioo p q)
    (hρint : ∫ t, ρ t = 1) :
    let p₀ := (p + q) / 2
    let W : ℝ → ℂ := fun t ↦ (∫ s in (0 : ℝ)..t, ν (Iic s)) - Complex.I * μ (Iic t)
    let invEta : ℝ → ℂ := fun s ↦ ((etaTest Λ ψ s : ℝ)⁻¹ : ℂ)
    let d₀ : ℂ := ∫ t, ((deriv (deriv (fun s ↦ ρ s * etaTest Λ ψ s)) t : ℝ) : ℂ) * W t
    let Q₁ : ℝ → ℂ := fun t ↦ d₀ * ∫ s in p₀..t, invEta s
    let Q₂ : ℝ → ℂ := fun t ↦ ∫ u in p₀..t, Q₁ u
    (∀ t ∈ Ioo p q, HasDerivAt Q₁ (d₀ * invEta t) t ∧ HasDerivAt Q₂ (Q₁ t) t) ∧
    (∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → tsupport θ ⊆ Ioo p q →
      ∫ t, ((deriv (deriv θ) t : ℝ) : ℂ) * (W t - Q₂ t) = 0) := by
  intro p₀ W invEta d₀ Q₁ Q₂
  have hη_cinf : ContDiff ℝ ∞ (etaTest Λ ψ) :=
    (ψ.contDiff.sub contDiff_const).sub (contDiff_const.mul contDiff_id)
  have hinv_cont : ContinuousOn invEta (Ioo p q) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.inv₀ hη_cinf.continuous.continuousOn hη)).congr fun s _ ↦ by
      simp [invEta, Function.comp_apply]
  have hp₀ : p₀ ∈ Ioo p q := ⟨by dsimp only [p₀]; linarith, by dsimp only [p₀]; linarith⟩
  have huIcc_sub : ∀ t ∈ Ioo p q, Set.uIcc p₀ t ⊆ Ioo p q := fun t ht x hx ↦ by
    rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by linarith [hp₀.1, ht.1], by linarith [hp₀.2, ht.2]⟩
  have hQ₁_deriv : ∀ t ∈ Ioo p q, HasDerivAt Q₁ (d₀ * invEta t) t := fun t ht ↦
    (intervalIntegral.integral_hasDerivAt_right
      ((hinv_cont.mono (huIcc_sub t ht)).intervalIntegrable)
      (hinv_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hinv_cont.continuousAt (isOpen_Ioo.mem_nhds ht))).const_mul d₀
  have hQ₁_cont : ContinuousOn Q₁ (Ioo p q) :=
    continuousOn_of_forall_continuousAt fun t ht ↦ (hQ₁_deriv t ht).continuousAt
  have hQ₂_deriv : ∀ t ∈ Ioo p q, HasDerivAt Q₂ (Q₁ t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hQ₁_cont.mono (huIcc_sub t ht)).intervalIntegrable)
      (hQ₁_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hQ₁_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hQ₂_cont : ContinuousOn Q₂ (Ioo p q) :=
    continuousOn_of_forall_continuousAt fun t ht ↦ (hQ₂_deriv t ht).continuousAt
  refine ⟨fun t ht ↦ ⟨hQ₁_deriv t ht, hQ₂_deriv t ht⟩, fun θ hθ hθs ↦ ?_⟩
  obtain ⟨χ, hχ, hχs, hχη⟩ := divEtaTest_exists hη hθ hθs
  have hχc : HasCompactSupport χ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      ((hχs.trans hθs).trans Ioo_subset_Icc_self)
  have hθc : HasCompactSupport θ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hθs.trans Ioo_subset_Icc_self)
  have hW_eq : ∫ t, ((deriv (deriv θ) t : ℝ) : ℂ) * W t = d₀ * (∫ s, χ s : ℂ) := by
    obtain ⟨φ, hφ, hφs, hφd⟩ := bump_mean_zero_primitive hχ (hχs.trans hθs) hρ hρc hρs hρint
    have hφc : HasCompactSupport φ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hφs.trans Ioo_subset_Icc_self)
    have h0 := integral_deriv_deriv_mul_W_eq_zero hΛ hvar ⟨φ, hφ, hφc, by simp⟩ ψ
    have h_eq : (fun s ↦ deriv φ s * etaTest Λ ψ s) =
        fun s ↦ θ s - (∫ u, χ u) * (ρ s * etaTest Λ ψ s) := by
      ext s; rw [hφd]; dsimp only; rw [sub_mul, ← hχη s]; ring
    have hdd : ∀ t, deriv (deriv (fun s ↦ deriv φ s * etaTest Λ ψ s)) t =
        deriv (deriv θ) t - (∫ u, χ u) * deriv (deriv (fun s ↦ ρ s * etaTest Λ ψ s)) t :=
      fun t ↦ by
        have h1 := hρ.mul hη_cinf; rw [h_eq]
        have hfun1 : deriv (fun s ↦ θ s - (∫ u, χ u) * (ρ s * etaTest Λ ψ s)) =
            fun s ↦ deriv θ s - (∫ u, χ u) * deriv (fun w ↦ ρ w * etaTest Λ ψ w) s := by
          ext s; exact (((hθ.differentiable (by simp) s).hasDerivAt).sub
            (((h1.differentiable (by simp) s).hasDerivAt).const_mul _)).deriv
        rw [hfun1]
        exact (((((contDiff_infty_iff_deriv.mp hθ).2.differentiable (by simp) t).hasDerivAt)).sub
          (((((contDiff_infty_iff_deriv.mp h1).2.differentiable
            (by simp) t).hasDerivAt)).const_mul _)).deriv
    have h0' : ∫ t, (((deriv (deriv θ) t : ℝ) : ℂ) * W t -
        (∫ u, χ u : ℂ) * (((deriv (deriv (fun s ↦ ρ s * etaTest Λ ψ s)) t : ℝ) : ℂ) * W t)) =
        0 := by
      refine (integral_congr_ae (ae_of_all _ fun t ↦ ?_)).symm.trans h0
      change ((deriv (deriv (fun s ↦ deriv φ s * etaTest Λ ψ s)) t : ℝ) : ℂ) * W t = _
      rw [hdd t]
      have hcx : ((∫ u, χ u : ℝ) : ℂ) = ∫ u, (χ u : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm
          (hχ.continuous.integrable_of_hasCompactSupport hχc)).symm
      push_cast; rw [hcx]; ring
    rw [integral_sub
      (integrable_test_mul_W (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hθ).2).2
        hθc.deriv.deriv)
      ((integrable_test_mul_W (contDiff_infty_iff_deriv.mp
        (contDiff_infty_iff_deriv.mp (hρ.mul hη_cinf)).2).2
        hρc.mul_right.deriv.deriv).const_mul _),
      integral_const_mul, sub_eq_zero] at h0'
    rw [h0', mul_comm]
  obtain ⟨p₁, q₁, hp₁, hp₁q₁, hq₁, hθ_sub⟩ :=
    exists_Ioo_subset_of_tsupport_subset_Ioo hpq hθc hθs
  have hIcc_sub : Icc p₁ q₁ ⊆ Ioo p q := fun s hs ↦ ⟨hp₁.trans_le hs.1, hs.2.trans_lt hq₁⟩
  have hθ_van : ∀ t ∉ Ioo p₁ q₁, θ t = 0 ∧ deriv θ t = 0 ∧ deriv (deriv θ) t = 0 := fun t ht ↦
    have hnt : t ∉ tsupport θ := fun hm ↦ ht (hθ_sub hm)
    ⟨image_eq_zero_of_notMem_tsupport hnt,
      image_eq_zero_of_notMem_tsupport fun hm ↦ hnt (tsupport_deriv_subset hm),
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hnt (tsupport_deriv_subset (tsupport_deriv_subset hm))⟩
  have hdθ_c1 : ContDiff ℝ 1 (deriv θ) := ((contDiff_infty_iff_deriv.mp hθ).2).of_le (by simp)
  have hddθ_cont : Continuous (deriv (deriv θ)) := hdθ_c1.continuous_deriv le_rfl
  have hQ₂_ibp : ∫ t, ((deriv (deriv θ) t : ℝ) : ℂ) * Q₂ t = d₀ * (∫ s, χ s : ℂ) := by
    have h1 : ∫ t, ((deriv (deriv θ) t : ℝ) : ℂ) * Q₂ t =
        ∫ t in p₁..q₁, ((deriv (deriv θ) t : ℝ) : ℂ) * Q₂ t := by
      rw [intervalIntegral.integral_of_le hp₁q₁.le,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          simp [(hθ_van t fun h ↦ ht (Ioo_subset_Ioc_self h)).2.2]]
    have h2 : ∫ t in p₁..q₁, ((deriv (deriv θ) t : ℝ) : ℂ) * Q₂ t =
        ((deriv θ q₁ : ℝ) : ℂ) * Q₂ q₁ - ((deriv θ p₁ : ℝ) : ℂ) * Q₂ p₁ -
          ∫ t in p₁..q₁, ((deriv θ t : ℝ) : ℂ) * Q₁ t := by
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        ((hQ₂_cont.mono hIcc_sub).mono (by rw [Set.uIcc_of_le hp₁q₁.le]))
        (Complex.continuous_ofReal.comp hdθ_c1.continuous).continuousOn
        (fun x hx ↦ hQ₂_deriv x (hIcc_sub (by
          rw [← Set.uIcc_of_le hp₁q₁.le]; exact Set.mem_Icc_of_Ioo hx)))
        (fun x _ ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
          ((hdθ_c1.differentiable one_ne_zero x).hasDerivAt))
        ((hQ₁_cont.mono (by rw [Set.uIcc_of_le hp₁q₁.le]; exact hIcc_sub)).intervalIntegrable)
        ((Complex.continuous_ofReal.comp hddθ_cont).intervalIntegrable p₁ q₁)
      have hibp' : ∫ x in p₁..q₁, Q₂ x * ((deriv (deriv θ) x : ℝ) : ℂ) =
          Q₂ q₁ * ((deriv θ q₁ : ℝ) : ℂ) - Q₂ p₁ * ((deriv θ p₁ : ℝ) : ℂ) -
            ∫ x in p₁..q₁, Q₁ x * ((deriv θ x : ℝ) : ℂ) := hibp
      simpa only [mul_comm (Q₂ _), mul_comm (Q₁ _)] using hibp'
    have h3 : ∫ t in p₁..q₁, ((deriv θ t : ℝ) : ℂ) * Q₁ t =
        (θ q₁ : ℂ) * Q₁ q₁ - (θ p₁ : ℂ) * Q₁ p₁ -
          ∫ t in p₁..q₁, (θ t : ℂ) * (d₀ * invEta t) := by
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (hQ₁_cont.mono (by rw [Set.uIcc_of_le hp₁q₁.le]; exact hIcc_sub))
        (Complex.continuous_ofReal.comp hθ.continuous).continuousOn
        (fun x hx ↦ hQ₁_deriv x (hIcc_sub (by
          rw [← Set.uIcc_of_le hp₁q₁.le]; exact Set.mem_Icc_of_Ioo hx)))
        (fun x _ ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
          ((hθ.differentiable (by simp) x).hasDerivAt))
        (((hinv_cont.mono (by rw [Set.uIcc_of_le hp₁q₁.le]; exact hIcc_sub)).const_mul
          d₀).intervalIntegrable)
        ((Complex.continuous_ofReal.comp hdθ_c1.continuous).intervalIntegrable p₁ q₁)
      have hibp' : ∫ x in p₁..q₁, Q₁ x * ((deriv θ x : ℝ) : ℂ) =
          Q₁ q₁ * (θ q₁ : ℂ) - Q₁ p₁ * (θ p₁ : ℂ) -
            ∫ x in p₁..q₁, (d₀ * invEta x) * (θ x : ℂ) := hibp
      simpa only [mul_comm (Q₁ _), mul_comm (d₀ * invEta _)] using hibp'
    have h4 : ∫ t in p₁..q₁, (θ t : ℂ) * (d₀ * invEta t) = d₀ * (∫ s, χ s : ℂ) := by
      have hprod : Set.EqOn (fun t ↦ (θ t : ℂ) * (d₀ * invEta t)) (fun t ↦ d₀ * (χ t : ℂ))
          (Ioc p₁ q₁) := fun t ht ↦ by
        calc (θ t : ℂ) * (d₀ * invEta t) = d₀ * ((θ t / etaTest Λ ψ t : ℝ) : ℂ) := by
              dsimp only [invEta]; push_cast; ring
          _ = d₀ * (χ t : ℂ) := by
              congr 2
              exact (eq_div_of_mul_eq (hη t (hIcc_sub (Ioc_subset_Icc_self ht))) (hχη t)).symm
      rw [intervalIntegral.integral_of_le hp₁q₁.le, setIntegral_congr_fun measurableSet_Ioc hprod,
        integral_const_mul]
      congr 1
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (Ioo_subset_Ioc_self (hθ_sub (hχs hm)))]
    rw [h1, h2, h3, (hθ_van q₁ (by simp)).2.1, (hθ_van p₁ (by simp)).2.1,
      (hθ_van q₁ (by simp)).1, (hθ_van p₁ (by simp)).1]
    simp [h4]
  have hintQ : Integrable (fun t ↦ ((deriv (deriv θ) t : ℝ) : ℂ) * Q₂ t) :=
    (integrableOn_iff_integrable_of_support_subset fun t ht ↦ by
      rw [Function.mem_support] at ht; by_contra hnot
      exact ht (by simp [(hθ_van t (fun h ↦ hnot (Ioo_subset_Icc_self h))).2.2])).mp
      ((Complex.continuous_ofReal.comp hddθ_cont).continuousOn.mul
        (hQ₂_cont.mono hIcc_sub)).integrableOn_Icc
  rw [show (fun t ↦ ((deriv (deriv θ) t : ℝ) : ℂ) * (W t - Q₂ t)) = fun t ↦
      ((deriv (deriv θ) t : ℝ) : ℂ) * W t - ((deriv (deriv θ) t : ℝ) : ℂ) * Q₂ t by
      ext t; ring,
    integral_sub (integrable_test_mul_W (contDiff_infty_iff_deriv.mp
      (contDiff_infty_iff_deriv.mp hθ).2).2 hθc.deriv.deriv) hintQ,
    hW_eq, hQ₂_ibp, sub_self]

private lemma exists_local_affine_add_Q2_on_Ioo
    {Λ : C1VanishingMap →L[ℝ] ℂ} {ν μ : ComplexMeasure ℝ}
    (hΛ : C1VanishingMap.complexDualPairing ν μ = Λ)
    (hvar : ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ), Λ (C1VanishingMap.ofTestFunction (derivMulEta Λ φ ψ)) = 0)
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {p q : ℝ} (hpq : p < q)
    (hη : ∀ t ∈ Ioo p q, etaTest Λ ψ t ≠ 0) :
    let p₀ := (p + q) / 2
    ∃ d₀ d₁ d₂ : ℂ,
      (∀ t ∈ Ioo p q,
        HasDerivAt (fun x ↦ d₀ * ∫ s in p₀..x, ((etaTest Λ ψ s : ℝ)⁻¹ : ℂ))
          (d₀ * ((etaTest Λ ψ t : ℝ)⁻¹ : ℂ)) t ∧
        HasDerivAt (fun x ↦ ∫ u in p₀..x, d₀ * ∫ s in p₀..u, ((etaTest Λ ψ s : ℝ)⁻¹ : ℂ))
          (d₀ * ∫ s in p₀..t, ((etaTest Λ ψ s : ℝ)⁻¹ : ℂ)) t) ∧
      (∀ t ∈ Ioo p q,
        Complex.I * μ (Iic t) - (∫ s in (0 : ℝ)..t, ν (Iic s)) =
          -(d₀ * ∫ u in p₀..t, ∫ s in p₀..u, ((etaTest Λ ψ s : ℝ)⁻¹ : ℂ)) + d₁ * t - d₂) := by
  intro p₀
  let W : ℝ → ℂ := fun t ↦ (∫ s in (0 : ℝ)..t, ν (Iic s)) - Complex.I * μ (Iic t)
  let β : ContDiffBump p₀ := ⟨(q - p) / 8, (q - p) / 4, by linarith, by linarith⟩
  set ρ : ℝ → ℝ := β.normed volume
  have hρ : ContDiff ℝ ∞ ρ := β.contDiff_normed
  have hρc : HasCompactSupport ρ := β.hasCompactSupport_normed
  have hρs : tsupport ρ ⊆ Ioo p q := by
    rw [β.tsupport_normed_eq, show β.rOut = (q - p) / 4 from rfl, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by dsimp only [p₀]; linarith) (by dsimp only [p₀]; linarith)
  have hρint : ∫ t, ρ t = 1 := β.integral_normed
  obtain ⟨hQ_deriv, htheta⟩ :=
    integral_dd_sub_Q2_eq_zero hΛ hvar ψ hpq hη hρ hρc hρs hρint
  let d₀ : ℂ := ∫ t, ((deriv (deriv (fun s ↦ ρ s * etaTest Λ ψ s)) t : ℝ) : ℂ) * W t
  let Q₁ : ℝ → ℂ := fun t ↦ d₀ * ∫ s in p₀..t, ((etaTest Λ ψ s : ℝ)⁻¹ : ℂ)
  let Q₂ : ℝ → ℂ := fun t ↦ ∫ u in p₀..t, Q₁ u
  have hQ₂_cont : ContinuousOn Q₂ (Ioo p q) :=
    continuousOn_of_forall_continuousAt fun t ht ↦ (hQ_deriv t ht).2.continuousAt
  set d₁ : ℂ := ∫ t, deriv ρ t • (W t - Q₂ t)
  have hf_loc : LocallyIntegrableOn (fun t ↦ W t - Q₂ t + d₁ * (t : ℂ)) (Ioo p q) :=
    (((locallyIntegrable_W ν μ).locallyIntegrableOn _).sub
      (hQ₂_cont.locallyIntegrableOn measurableSet_Ioo)).add
      ((continuous_const.mul Complex.continuous_ofReal).continuousOn.locallyIntegrableOn
        measurableSet_Ioo)
  have h_test : ∀ γ : ℝ → ℝ, ContDiff ℝ ∞ γ → tsupport γ ⊆ Ioo p q →
      ∫ t, deriv γ t • (W t - Q₂ t + d₁ * (t : ℂ)) = 0 := by
    intro γ hγ hγs
    have hγc : HasCompactSupport γ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hγs.trans Ioo_subset_Icc_self)
    obtain ⟨θ, hθ, hθs, hθd⟩ := bump_mean_zero_primitive hγ hγs hρ hρc hρs hρint
    have h0 := htheta θ hθ hθs
    have hddθ : ∀ t, deriv (deriv θ) t = deriv γ t - (∫ s, γ s) * deriv ρ t := fun t ↦ by
      rw [hθd]; exact (((hγ.differentiable (by simp) t).hasDerivAt).sub
        (((hρ.differentiable (by simp) t).hasDerivAt).const_mul _)).deriv
    have hint_g : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ Ioo p q →
        Integrable (fun t ↦ ((deriv g t : ℝ) : ℂ) * (W t - Q₂ t)) := fun g hg hgs ↦ by
      have hgc : HasCompactSupport g :=
        isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hgs.trans Ioo_subset_Icc_self)
      let dg_o : 𝓓(⟨Ioo p q, isOpen_Ioo⟩, ℝ) :=
        ⟨deriv g, (contDiff_infty_iff_deriv.mp hg).2, hgc.deriv, tsupport_deriv_subset.trans hgs⟩
      exact (dg_o.integrable_smul (((locallyIntegrable_W ν μ).locallyIntegrableOn _).sub
        (hQ₂_cont.locallyIntegrableOn measurableSet_Ioo))).congr
        (ae_of_all _ fun t ↦ by change ((dg_o t : ℝ) : ℂ) * _ = _; rfl)
    have h_int_sub : ∫ t, ((deriv γ t : ℝ) : ℂ) * (W t - Q₂ t) = (∫ s, (γ s : ℂ)) * d₁ := by
      have hiγ : Integrable γ := hγ.continuous.integrable_of_hasCompactSupport hγc
      have hcγ : ((∫ s, γ s : ℝ) : ℂ) = ∫ s, (γ s : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm hiγ).symm
      have h0' : ∫ t, (((deriv γ t : ℝ) : ℂ) * (W t - Q₂ t) -
          ((∫ s, γ s : ℝ) : ℂ) * (((deriv ρ t : ℝ) : ℂ) * (W t - Q₂ t))) = 0 := by
        refine (integral_congr_ae (ae_of_all _ fun t ↦ ?_)).symm.trans h0
        dsimp only [W, Q₂, Q₁, d₀]; rw [hddθ t]; push_cast; ring
      rw [integral_sub (hint_g γ hγ hγs) ((hint_g ρ hρ hρs).const_mul _),
        integral_const_mul, sub_eq_zero, hcγ] at h0'
      simpa only [d₁, smul_eq_mul, Complex.real_smul] using h0'
    have h_ibp_t : ∫ t, ((deriv γ t : ℝ) : ℂ) * (d₁ * (t : ℂ)) = -(∫ s, γ s : ℂ) * d₁ := by
      have hi1 : Integrable (fun t ↦ deriv γ t * t) :=
        ((contDiff_infty_iff_deriv.mp hγ).2.continuous.mul
          continuous_id).integrable_of_hasCompactSupport hγc.deriv.mul_right
      have hi2 : Integrable γ := hγ.continuous.integrable_of_hasCompactSupport hγc
      have h_ibp_r : ∫ t, deriv γ t * t + γ t = 0 :=
        integral_eq_zero_of_hasDerivAt_of_integrable
          (fun t ↦ by
            simpa using ((hγ.differentiable (by simp) t).hasDerivAt).mul (hasDerivAt_id t))
          (hi1.add hi2)
          ((hγ.continuous.mul continuous_id).integrable_of_hasCompactSupport hγc.mul_right)
      rw [integral_add hi1 hi2, add_eq_zero_iff_eq_neg] at h_ibp_r
      have hc : ∫ t, ((deriv γ t : ℝ) : ℂ) * (d₁ * (t : ℂ)) =
          d₁ * ((∫ t, deriv γ t * t : ℝ) : ℂ) := by
        rw [show (fun t ↦ ((deriv γ t : ℝ) : ℂ) * (d₁ * (t : ℂ))) =
            fun t ↦ d₁ * ((deriv γ t * t : ℝ) : ℂ) by ext t; push_cast; ring,
          integral_const_mul]
        exact congrArg (d₁ * ·) (Complex.ofRealCLM.integral_comp_comm hi1)
      have hc2 : ((∫ t, γ t : ℝ) : ℂ) = ∫ s, (γ s : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm hi2).symm
      rw [hc, h_ibp_r]; push_cast; rw [hc2]; ring
    have hint2 : Integrable (fun t ↦ ((deriv γ t : ℝ) : ℂ) * (d₁ * (t : ℂ))) :=
      ((Complex.continuous_ofReal.comp (contDiff_infty_iff_deriv.mp hγ).2.continuous).mul
        (continuous_const.mul Complex.continuous_ofReal)).integrable_of_hasCompactSupport
        ((hγc.deriv.comp_left Complex.ofReal_zero).mul_right)
    rw [show (fun t ↦ deriv γ t • (W t - Q₂ t + d₁ * (t : ℂ))) =
        fun t ↦ ((deriv γ t : ℝ) : ℂ) * (W t - Q₂ t) + ((deriv γ t : ℝ) : ℂ) * (d₁ * (t : ℂ)) by
        ext t; simp only [Complex.real_smul]; ring,
      integral_add (hint_g γ hγ hγs) hint2, h_int_sub, h_ibp_t]
    ring
  obtain ⟨d₂, hd₂⟩ := hf_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero h_test
  have hae : (fun t ↦ (∫ s in (0 : ℝ)..t, ν (Iic s)) - Q₂ t + d₁ * (t : ℂ) - d₂) =ᵐ[
      volume.restrict (Ioo p q)] (fun t ↦ Complex.I * μ (Iic t)) := by
    filter_upwards [hd₂] with t ht
    change W t - Q₂ t + d₁ * (t : ℂ) = d₂ at ht
    dsimp only [W] at ht; linear_combination ht
  have hcont_lhs : ContinuousOn
      (fun t ↦ (∫ s in (0 : ℝ)..t, ν (Iic s)) - Q₂ t + d₁ * (t : ℂ) - d₂) (Ioo p q) :=
    (((intervalIntegral.continuous_primitive (intervalIntegrable_complexMeasure_Iic ν)
      0).continuousOn.sub hQ₂_cont).add
      (continuous_const.mul Complex.continuous_ofReal).continuousOn).sub continuousOn_const
  have heq_on := eqOn_Ioo_of_ae_eq_of_continuousOn_of_rightContinuous hcont_lhs
    (fun t _ ↦ (continuousWithinAt_complexMeasure_Iic_Ici μ t).const_mul Complex.I) hae
  refine ⟨d₀, d₁, d₂, hQ_deriv, fun t ht ↦ ?_⟩
  have h_eq := heq_on ht
  have hQ₂_eq : Q₂ t = d₀ * ∫ u in p₀..t, ∫ s in p₀..u, ((etaTest Λ ψ s : ℝ)⁻¹ : ℂ) := by
    dsimp only [Q₂, Q₁]; rw [intervalIntegral.integral_const_mul]
  change (∫ s in (0 : ℝ)..t, ν (Iic s)) - Q₂ t + d₁ * (t : ℂ) - d₂ = Complex.I * μ (Iic t) at h_eq
  rw [hQ₂_eq] at h_eq; linear_combination -h_eq

private lemma cubic_third_diff (a b x h : ℝ) :
    ((x + 3 * h) ^ 3 - a - b * (x + 3 * h)) -
      3 * ((x + 2 * h) ^ 3 - a - b * (x + 2 * h)) +
      3 * ((x + h) ^ 3 - a - b * (x + h)) - (x ^ 3 - a - b * x) = 6 * h ^ 3 := by ring

private lemma exists_local_affine_on_Ioo_of_quad
    {Λ : C1VanishingMap →L[ℝ] ℂ} {ν μ : ComplexMeasure ℝ}
    (hΛ : C1VanishingMap.complexDualPairing ν μ = Λ)
    (hvar : ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ), Λ (C1VanishingMap.ofTestFunction (derivMulEta Λ φ ψ)) = 0)
    {R : ℝ} (ψ ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ))
    (hψ : ∀ t ∈ Ioo (-R) R, ψ t = t ^ 2) (hψ₀ : ∀ t ∈ Ioo (-R) R, ψ₀ t = t ^ 3)
    {p q : ℝ} (hpq : p < q) (hsub : Ioo p q ⊆ Ioo (-R) R)
    (hη : ∀ t ∈ Ioo p q, etaTest Λ ψ t ≠ 0) :
    ∃ d₁ d₂ : ℂ, ∀ t ∈ Ioo p q,
      Complex.I * μ (Iic t) - (∫ s in (0 : ℝ)..t, ν (Iic s)) = d₁ * t - d₂ := by
  obtain ⟨d₀, d₁, d₂, hQ_deriv, h_eq⟩ := exists_local_affine_add_Q2_on_Ioo hΛ hvar ψ hpq hη
  suffices hd₀ : d₀ = 0 by exact ⟨d₁, d₂, fun t ht ↦ by simpa [hd₀] using h_eq t ht⟩
  have hη₀_ne : ∃ t₀ ∈ Ioo p q, etaTest Λ ψ₀ t₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    let x₀ := (3 * p + q) / 4; let h := (q - p) / 8
    have hh : 0 < h := by dsimp only [h]; linarith
    have hev (t : ℝ) (ht : t ∈ Ioo p q) :
        t ^ 3 - (Λ (C1VanishingMap.ofTestFunction ψ₀)).re -
          (Λ (C1VanishingMap.ofTestFunction ψ₀)).im * t = 0 := by
      have := hnone t ht; rwa [etaTest_apply, hψ₀ t (hsub ht)] at this
    have hdiff := cubic_third_diff (Λ (C1VanishingMap.ofTestFunction ψ₀)).re
      (Λ (C1VanishingMap.ofTestFunction ψ₀)).im x₀ h
    rw [hev _ ⟨by dsimp [x₀, h]; linarith, by dsimp [x₀, h]; linarith⟩,
        hev _ ⟨by dsimp [x₀, h]; linarith, by dsimp [x₀, h]; linarith⟩,
        hev _ ⟨by dsimp [x₀, h]; linarith, by dsimp [x₀, h]; linarith⟩,
        hev _ ⟨by dsimp [x₀, h]; linarith, by dsimp [x₀, h]; linarith⟩] at hdiff
    norm_num at hdiff; linarith [pow_pos hh 3]
  obtain ⟨t₀, ht₀, hη₀_t₀⟩ := hη₀_ne
  have hη₀_cont : Continuous (etaTest Λ ψ₀) :=
    ((ψ₀.contDiff.sub contDiff_const).sub (contDiff_const.mul contDiff_id)).continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((isOpen_Ioo.eventually_mem ht₀).and (hη₀_cont.continuousAt.eventually_ne hη₀_t₀))
  set p₁ := t₀ - δ / 2; set q₁ := t₀ + δ / 2
  have hp₁q₁ : p₁ < q₁ := by dsimp only [p₁, q₁]; linarith
  have hsub₁ : Ioo p₁ q₁ ⊆ Ioo p q := fun t ht ↦
    (hball (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by dsimp only [p₁] at ht; linarith [ht.1],
        by dsimp only [q₁] at ht; linarith [ht.2]⟩)).1
  have hη₀ : ∀ t ∈ Ioo p₁ q₁, etaTest Λ ψ₀ t ≠ 0 := fun t ht ↦
    (hball (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by dsimp only [p₁] at ht; linarith [ht.1],
        by dsimp only [q₁] at ht; linarith [ht.2]⟩)).2
  obtain ⟨d₀', d₁', d₂', hQ_deriv', h_eq'⟩ :=
    exists_local_affine_add_Q2_on_Ioo hΛ hvar ψ₀ hp₁q₁ hη₀
  set p₀ := (p + q) / 2; set p₀' := (p₁ + q₁) / 2
  let f₁ : ℝ → ℂ := fun t ↦
    -(d₀ * ∫ u in p₀..t, ∫ s in p₀..u, ((etaTest Λ ψ s : ℝ)⁻¹ : ℂ)) + d₁ * t - d₂
  let f₂ : ℝ → ℂ := fun t ↦
    -(d₀' * ∫ u in p₀'..t, ∫ s in p₀'..u, ((etaTest Λ ψ₀ s : ℝ)⁻¹ : ℂ)) + d₁' * t - d₂'
  let g₁ : ℝ → ℂ := fun t ↦ -(d₀ * ∫ s in p₀..t, ((etaTest Λ ψ s : ℝ)⁻¹ : ℂ)) + d₁
  let g₂ : ℝ → ℂ := fun t ↦ -(d₀' * ∫ s in p₀'..t, ((etaTest Λ ψ₀ s : ℝ)⁻¹ : ℂ)) + d₁'
  have hg_eq : Set.EqOn g₁ g₂ (Ioo p₁ q₁) := fun t ht ↦ by
    have hev : f₁ =ᶠ[𝓝 t] f₂ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht)
      fun s hs ↦ (h_eq s (hsub₁ hs)).symm.trans (h_eq' s hs)
    have hlin1 : HasDerivAt (fun x : ℝ ↦ d₁ * (x : ℂ)) d₁ t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul d₁
    have hlin2 : HasDerivAt (fun x : ℝ ↦ d₁' * (x : ℂ)) d₁' t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul d₁'
    have h1 : HasDerivAt f₁ (g₁ t) t := by
      have hd2 : HasDerivAt (fun x : ℝ ↦
          -(d₀ * ∫ u in p₀..x, ∫ s in p₀..u, ((etaTest Λ ψ s : ℝ)⁻¹ : ℂ)))
          (-(d₀ * ∫ s in p₀..t, ((etaTest Λ ψ s : ℝ)⁻¹ : ℂ))) t := by
        convert (hQ_deriv t (hsub₁ ht)).2.neg using 1
        ext u; simp [intervalIntegral.integral_const_mul]
      exact (hd2.add hlin1).sub_const d₂
    have h2 : HasDerivAt f₂ (g₂ t) t := by
      have hd2 : HasDerivAt (fun x : ℝ ↦
          -(d₀' * ∫ u in p₀'..x, ∫ s in p₀'..u, ((etaTest Λ ψ₀ s : ℝ)⁻¹ : ℂ)))
          (-(d₀' * ∫ s in p₀'..t, ((etaTest Λ ψ₀ s : ℝ)⁻¹ : ℂ))) t := by
        convert (hQ_deriv' t ht).2.neg using 1
        ext u; simp [intervalIntegral.integral_const_mul]
      exact (hd2.add hlin2).sub_const d₂'
    have hder := hev.deriv_eq
    rwa [h1.deriv, h2.deriv] at hder
  have hcross (t : ℝ) (ht : t ∈ Ioo p₁ q₁) :
      d₀ * (etaTest Λ ψ₀ t : ℂ) = d₀' * (etaTest Λ ψ t : ℂ) := by
    have hev : g₁ =ᶠ[𝓝 t] g₂ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hg_eq
    have hder := hev.deriv_eq
    have hdg1 : HasDerivAt g₁ (-(d₀ * ((etaTest Λ ψ t : ℝ)⁻¹ : ℂ))) t := by
      convert (((hQ_deriv t (hsub₁ ht)).1.neg).add_const d₁) using 1
    have hdg2 : HasDerivAt g₂ (-(d₀' * ((etaTest Λ ψ₀ t : ℝ)⁻¹ : ℂ))) t := by
      convert (((hQ_deriv' t ht).1.neg).add_const d₁') using 1
    rw [hdg1.deriv, hdg2.deriv] at hder
    have h1 : (etaTest Λ ψ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hη t (hsub₁ ht))
    have h2 : (etaTest Λ ψ₀ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hη₀ t ht)
    have hinv : d₀ * (etaTest Λ ψ t : ℂ)⁻¹ = d₀' * (etaTest Λ ψ₀ t : ℂ)⁻¹ := by
      simpa [Complex.ofReal_inv] using neg_inj.mp hder
    calc d₀ * (etaTest Λ ψ₀ t : ℂ)
        = (d₀ * (etaTest Λ ψ t : ℂ)⁻¹) * (etaTest Λ ψ t : ℂ) * (etaTest Λ ψ₀ t : ℂ) := by
          field_simp [h1]
      _ = (d₀' * (etaTest Λ ψ₀ t : ℂ)⁻¹) * (etaTest Λ ψ t : ℂ) * (etaTest Λ ψ₀ t : ℂ) := by
          rw [hinv]
      _ = d₀' * (etaTest Λ ψ t : ℂ) := by field_simp [h2]
  let x₁ := (3 * p₁ + q₁) / 4; let h := (q₁ - p₁) / 8
  have hh : 0 < h := by dsimp only [h]; linarith
  have heval (t : ℝ) (ht : t ∈ Ioo p₁ q₁) :
      d₀ * (((t ^ 3 - (Λ (C1VanishingMap.ofTestFunction ψ₀)).re -
          (Λ (C1VanishingMap.ofTestFunction ψ₀)).im * t : ℝ) : ℂ)) =
        d₀' * (((t ^ 2 - (Λ (C1VanishingMap.ofTestFunction ψ)).re -
          (Λ (C1VanishingMap.ofTestFunction ψ)).im * t : ℝ) : ℂ)) := by
    have hc := hcross t ht
    rwa [etaTest_apply, etaTest_apply, hψ₀ t (hsub (hsub₁ ht)), hψ t (hsub (hsub₁ ht))] at hc
  have hdiff3 :=
    calc d₀ * ((6 * h ^ 3 : ℝ) : ℂ)
        = d₀ * ((((x₁ + 3 * h) ^ 3 - (Λ (C1VanishingMap.ofTestFunction ψ₀)).re -
              (Λ (C1VanishingMap.ofTestFunction ψ₀)).im * (x₁ + 3 * h) : ℝ) : ℂ)) -
            3 * (d₀ * ((((x₁ + 2 * h) ^ 3 - (Λ (C1VanishingMap.ofTestFunction ψ₀)).re -
              (Λ (C1VanishingMap.ofTestFunction ψ₀)).im * (x₁ + 2 * h) : ℝ) : ℂ))) +
            3 * (d₀ * ((((x₁ + h) ^ 3 - (Λ (C1VanishingMap.ofTestFunction ψ₀)).re -
              (Λ (C1VanishingMap.ofTestFunction ψ₀)).im * (x₁ + h) : ℝ) : ℂ))) -
            d₀ * (((x₁ ^ 3 - (Λ (C1VanishingMap.ofTestFunction ψ₀)).re -
              (Λ (C1VanishingMap.ofTestFunction ψ₀)).im * x₁ : ℝ) : ℂ)) := by
          push_cast; ring
      _ = d₀' * ((((x₁ + 3 * h) ^ 2 - (Λ (C1VanishingMap.ofTestFunction ψ)).re -
              (Λ (C1VanishingMap.ofTestFunction ψ)).im * (x₁ + 3 * h) : ℝ) : ℂ)) -
            3 * (d₀' * ((((x₁ + 2 * h) ^ 2 - (Λ (C1VanishingMap.ofTestFunction ψ)).re -
              (Λ (C1VanishingMap.ofTestFunction ψ)).im * (x₁ + 2 * h) : ℝ) : ℂ))) +
            3 * (d₀' * ((((x₁ + h) ^ 2 - (Λ (C1VanishingMap.ofTestFunction ψ)).re -
              (Λ (C1VanishingMap.ofTestFunction ψ)).im * (x₁ + h) : ℝ) : ℂ))) -
            d₀' * (((x₁ ^ 2 - (Λ (C1VanishingMap.ofTestFunction ψ)).re -
              (Λ (C1VanishingMap.ofTestFunction ψ)).im * x₁ : ℝ) : ℂ)) := by
          rw [heval _ ⟨by dsimp [x₁, h]; linarith, by dsimp [x₁, h]; linarith⟩,
              heval _ ⟨by dsimp [x₁, h]; linarith, by dsimp [x₁, h]; linarith⟩,
              heval _ ⟨by dsimp [x₁, h]; linarith, by dsimp [x₁, h]; linarith⟩,
              heval _ ⟨by dsimp [x₁, h]; linarith, by dsimp [x₁, h]; linarith⟩]
      _ = 0 := by push_cast; ring
  exact (mul_eq_zero.mp hdiff3).resolve_right (Complex.ofReal_ne_zero.mpr (by positivity))

private def IsLocallyAffineAt (H : ℝ → ℂ) (x : ℝ) : Prop :=
  ∃ p q : ℝ, x ∈ Ioo p q ∧ ∃ c₁ c₀ : ℂ, ∀ t ∈ Ioo p q, H t = c₁ * t + c₀

private lemma exists_two_bad_points
    {Λ : C1VanishingMap →L[ℝ] ℂ} {ν μ : ComplexMeasure ℝ}
    (hΛ : C1VanishingMap.complexDualPairing ν μ = Λ)
    (hvar : ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
      Λ (C1VanishingMap.ofTestFunction (derivMulEta Λ φ ψ)) = 0) :
    let H : ℝ → ℂ := fun t ↦ Complex.I * μ (Iic t) - (∫ s in (0 : ℝ)..t, ν (Iic s))
    ∃ u v : ℝ, u ≤ v ∧ ∀ x : ℝ, x ≠ u → x ≠ v → IsLocallyAffineAt H x := by
  intro H
  have hno3 : ¬ ∃ x₁ x₂ x₃ : ℝ, x₁ < x₂ ∧ x₂ < x₃ ∧
      ¬ IsLocallyAffineAt H x₁ ∧ ¬ IsLocallyAffineAt H x₂ ∧ ¬ IsLocallyAffineAt H x₃ := by
    rintro ⟨x₁, x₂, x₃, h12, h23, hb1, hb2, hb3⟩
    set R : ℝ := max |x₁| (max |x₂| |x₃|) + 1
    have hR_pos : 0 < R := by positivity
    let b : ContDiffBump (0 : ℝ) := ⟨R, 2 * R, hR_pos, by linarith⟩
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) :=
      ⟨fun t ↦ t ^ 2 * b t, (contDiff_id.pow 2).mul b.contDiff,
        b.hasCompactSupport.mul_left, by simp⟩
    let ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ) :=
      ⟨fun t ↦ t ^ 3 * b t, (contDiff_id.pow 3).mul b.contDiff,
        b.hasCompactSupport.mul_left, by simp⟩
    have hb1_eq : ∀ t ∈ Ioo (-R) R, b t = 1 := fun t ht ↦
      b.one_of_mem_closedBall (by
        rw [Real.closedBall_eq_Icc, zero_sub, zero_add]; exact Ioo_subset_Icc_self ht)
    have hψ : ∀ t ∈ Ioo (-R) R, ψ t = t ^ 2 := fun t ht ↦ by simp [ψ, hb1_eq t ht]
    have hψ₀ : ∀ t ∈ Ioo (-R) R, ψ₀ t = t ^ 3 := fun t ht ↦ by simp [ψ₀, hb1_eq t ht]
    set A := (Λ (C1VanishingMap.ofTestFunction ψ)).re
    set B := (Λ (C1VanishingMap.ofTestFunction ψ)).im
    have hex_good : ∃ x₀ : ℝ, (x₀ = x₁ ∨ x₀ = x₂ ∨ x₀ = x₃) ∧ x₀ ^ 2 - A - B * x₀ ≠ 0 := by
      by_cases h1 : x₁ ^ 2 - A - B * x₁ ≠ 0
      · exact ⟨x₁, Or.inl rfl, h1⟩
      · by_cases h2 : x₂ ^ 2 - A - B * x₂ ≠ 0
        · exact ⟨x₂, Or.inr (Or.inl rfl), h2⟩
        · refine ⟨x₃, Or.inr (Or.inr rfl), fun h3 ↦ ?_⟩
          push Not at h1 h2
          have h12_eq : (x₂ - x₁) * (x₂ + x₁ - B) = 0 := by linear_combination h2 - h1
          have h23_eq : (x₃ - x₂) * (x₃ + x₂ - B) = 0 := by linear_combination h3 - h2
          have hs1 : x₂ + x₁ - B = 0 :=
            (mul_eq_zero.mp h12_eq).resolve_left (sub_ne_zero.mpr h12.ne')
          have hs2 : x₃ + x₂ - B = 0 :=
            (mul_eq_zero.mp h23_eq).resolve_left (sub_ne_zero.mpr h23.ne')
          linarith
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hex_good
    have hx₀_Ioo : x₀ ∈ Ioo (-R) R := by
      have hbd (y : ℝ) (hy : |y| ≤ max |x₁| (max |x₂| |x₃|)) : y ∈ Ioo (-R) R := by
        rw [mem_Ioo]; constructor <;> linarith [neg_le_abs y, le_abs_self y]
      rcases hx₀_mem with h | h | h
      · rw [h]; exact hbd x₁ (le_max_left _ _)
      · rw [h]; exact hbd x₂ ((le_max_left _ _).trans (le_max_right _ _))
      · rw [h]; exact hbd x₃ ((le_max_right _ _).trans (le_max_right _ _))
    have hη_x₀ : etaTest Λ ψ x₀ ≠ 0 := by rwa [etaTest_apply, hψ x₀ hx₀_Ioo]
    have hη_cont : Continuous (etaTest Λ ψ) :=
      ((ψ.contDiff.sub contDiff_const).sub (contDiff_const.mul contDiff_id)).continuous
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((isOpen_Ioo.eventually_mem hx₀_Ioo).and (hη_cont.continuousAt.eventually_ne hη_x₀))
    have hsub : Ioo (x₀ - δ / 2) (x₀ + δ / 2) ⊆ Ioo (-R) R := fun t ht ↦
      (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])).1
    have hη : ∀ t ∈ Ioo (x₀ - δ / 2) (x₀ + δ / 2), etaTest Λ ψ t ≠ 0 := fun t ht ↦
      (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])).2
    obtain ⟨d₁, d₂, haff⟩ := exists_local_affine_on_Ioo_of_quad hΛ hvar ψ ψ₀ hψ hψ₀
      (by linarith : x₀ - δ / 2 < x₀ + δ / 2) hsub hη
    have hloc : IsLocallyAffineAt H x₀ :=
      ⟨x₀ - δ / 2, x₀ + δ / 2, ⟨by linarith, by linarith⟩, d₁, -d₂, fun t ht ↦ by
        have h1 := haff t ht; dsimp only [H]; rw [h1]; ring⟩
    rcases hx₀_mem with rfl | rfl | rfl <;> contradiction
  classical
  by_cases h2 : ∃ x₁ x₂ : ℝ, x₁ < x₂ ∧ ¬ IsLocallyAffineAt H x₁ ∧ ¬ IsLocallyAffineAt H x₂
  · obtain ⟨u, v, huv, hu, hv⟩ := h2
    refine ⟨u, v, huv.le, fun x hxu hxv ↦ ?_⟩
    by_contra hx_bad
    rcases lt_trichotomy x u with hlt | rfl | hgt
    · exact hno3 ⟨x, u, v, hlt, huv, hx_bad, hu, hv⟩
    · exact hxu rfl
    · rcases lt_trichotomy x v with hlt2 | rfl | hgt2
      · exact hno3 ⟨u, x, v, hgt, hlt2, hu, hx_bad, hv⟩
      · exact hxv rfl
      · exact hno3 ⟨u, v, x, huv, hgt2, hu, hv, hx_bad⟩
  · push Not at h2
    by_cases h1 : ∃ u : ℝ, ¬ IsLocallyAffineAt H u
    · obtain ⟨u, hu⟩ := h1
      refine ⟨u, u, le_rfl, fun x hxu _ ↦ ?_⟩
      by_contra hx_bad
      rcases lt_or_gt_of_ne hxu with hlt | hgt
      · exact hu (h2 x u hlt hx_bad)
      · exact hx_bad (h2 u x hgt hu)
    · push Not at h1
      exact ⟨0, 0, le_rfl, fun x _ _ ↦ h1 x⟩

private lemma exists_affine_on_isPreconnected_open {H : ℝ → ℂ} {U : Set ℝ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hloc : ∀ x ∈ U, IsLocallyAffineAt H x) :
    ∃ c₁ c₀ : ℂ, ∀ t ∈ U, H t = c₁ * t + c₀ := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, 0, fun _ h ↦ False.elim h⟩
  have hchoose : ∀ x : U, ∃ p q : ℝ, (x : ℝ) ∈ Ioo p q ∧ Ioo p q ⊆ U ∧
      ∃ c₁ c₀ : ℂ, ∀ t ∈ Ioo p q, H t = c₁ * t + c₀ := fun x ↦ by
    obtain ⟨p₀, q₀, hx_mem, c₁, c₀, haff⟩ := hloc x.1 x.2
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo x.1 x.2
    refine ⟨max p₀ (x.1 - δ / 2), min q₀ (x.1 + δ / 2),
      ⟨max_lt hx_mem.1 (by linarith), lt_min hx_mem.2 (by linarith)⟩, fun t ht ↦ hball ?_,
      c₁, c₀, fun t ht ↦ haff t ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, le_max_right p₀ (x.1 - δ / 2),
      min_le_right q₀ (x.1 + δ / 2)]
  choose p q hpq hpqU c₁ c₀ hc using hchoose
  let coeff : U → ℂ × ℂ := fun x ↦ (c₁ x, c₀ x)
  have hlc : IsLocallyConstant coeff := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(isOpen_Ioo.preimage continuous_subtype_val).mem_nhds (hpq x)] with y hy
    set a := max (p x) (p y); set b := min (q x) (q y)
    have hy_ab : (y : ℝ) ∈ Ioo a b := ⟨max_lt hy.1 (hpq y).1, lt_min hy.2 (hpq y).2⟩
    set t₁ := (y : ℝ); set t₂ := (y + b) / 2
    have ht₂_ab : t₂ ∈ Ioo a b :=
      ⟨hy_ab.1.trans (by dsimp only [t₁, t₂]; linarith [hy_ab.2]),
        by dsimp only [t₁, t₂]; linarith [hy_ab.2]⟩
    have h1x := hc x t₁ ⟨(le_max_left _ _).trans_lt hy_ab.1, hy_ab.2.trans_le (min_le_left _ _)⟩
    have h1y := hc y t₁ ⟨(le_max_right _ _).trans_lt hy_ab.1, hy_ab.2.trans_le (min_le_right _ _)⟩
    have h2x := hc x t₂ ⟨(le_max_left _ _).trans_lt ht₂_ab.1, ht₂_ab.2.trans_le (min_le_left _ _)⟩
    have h2y := hc y t₂ ⟨(le_max_right _ _).trans_lt ht₂_ab.1, ht₂_ab.2.trans_le (min_le_right _ _)⟩
    have heq1 : c₁ y * (t₁ : ℂ) + c₀ y = c₁ x * (t₁ : ℂ) + c₀ x := h1y.symm.trans h1x
    have heq2 : c₁ y * (t₂ : ℂ) + c₀ y = c₁ x * (t₂ : ℂ) + c₀ x := h2y.symm.trans h2x
    have hdiff : (c₁ y - c₁ x) * ((t₂ - t₁ : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination heq2 - heq1
    have hne : ((t₂ - t₁ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by dsimp [t₁, t₂]; linarith [hy_ab.2])
    have hc1 : c₁ y = c₁ x := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)
    exact Prod.ext hc1 (by linear_combination heq1 - hc1 * (t₁ : ℂ))
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hUc
  let x_ref : U := ⟨x₀, hx₀⟩
  refine ⟨c₁ x_ref, c₀ x_ref, fun t ht ↦ ?_⟩
  have hconst := hlc.apply_eq_of_preconnectedSpace ⟨t, ht⟩ x_ref
  have hc1_eq : c₁ ⟨t, ht⟩ = c₁ x_ref := congrArg Prod.fst hconst
  have hc0_eq : c₀ ⟨t, ht⟩ = c₀ x_ref := congrArg Prod.snd hconst
  rw [← hc1_eq, ← hc0_eq]
  exact hc ⟨t, ht⟩ t (hpq ⟨t, ht⟩)

private lemma intervalIntegral_dd_phi_mul_I_mu_eq (ν μ : ComplexMeasure ℝ)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) {p q : ℝ} (hpq : p ≤ q) {a b : ℂ}
    (hH : ∀ t ∈ Ioo p q, Complex.I * μ (Iic t) - (∫ s in (0 : ℝ)..t, ν (Iic s)) = a * t + b) :
    ∫ t in p..q, ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (Complex.I * μ (Iic t)) =
      ((deriv (φ : ℝ → ℝ) q : ℝ) : ℂ) * ((∫ s in (0 : ℝ)..q, ν (Iic s)) + a * q + b) -
        ((deriv (φ : ℝ → ℝ) p : ℝ) : ℂ) * ((∫ s in (0 : ℝ)..p, ν (Iic s)) + a * p + b) -
        (∫ t in p..q, ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * ν (Iic t)) -
        a * ((φ q : ℂ) - (φ p : ℂ)) := by
  rcases eq_or_lt_of_le hpq with rfl | _
  · simp
  let Fν : ℝ → ℂ := fun t ↦ ν (Iic t)
  let Gν : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, ν (Iic s)
  have hdd_c : ContDiff ℝ ∞ (deriv (φ : ℝ → ℝ)) := (contDiff_infty_iff_deriv.mp φ.contDiff).2
  have hd_c1 : ContDiff ℝ 1 (deriv (φ : ℝ → ℝ)) := hdd_c.of_le (by simp)
  have hdd_cont : Continuous (deriv (deriv (φ : ℝ → ℝ))) := hd_c1.continuous_deriv le_rfl
  have h_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc p q →
      ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (Complex.I * μ (Iic t)) =
        ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (Gν t + a * t + b) := by
    rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hpq,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 : Complex.I * μ (Iic t) = Gν t + a * t + b := by
      have := hH t ht; linear_combination this
    rw [h1]
  rw [intervalIntegral.integral_congr_ae h_ae]
  have hGν_int : IntervalIntegrable (fun t ↦ ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * Gν t)
      volume p q :=
    ((Complex.continuous_ofReal.comp hdd_cont).mul
      (intervalIntegral.continuous_primitive (intervalIntegrable_complexMeasure_Iic ν)
        0)).intervalIntegrable p q
  have haff_int : IntervalIntegrable (fun t ↦ ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (a * t + b))
      volume p q :=
    ((Complex.continuous_ofReal.comp hdd_cont).mul
      ((continuous_const.mul Complex.continuous_ofReal).add continuous_const)).intervalIntegrable
      p q
  rw [show (fun t ↦ ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (Gν t + a * t + b)) =
      fun t ↦ ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * Gν t +
        ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (a * t + b) by ext t; ring,
    intervalIntegral.integral_add hGν_int haff_int]
  have h_g := integral_mul_complexMeasure_Iic_eq_boundary_sub_integral_primitive ν hpq hd_c1
  have h_g_eq : ∫ t in p..q, ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * Gν t =
      ((deriv (φ : ℝ → ℝ) q : ℝ) : ℂ) * Gν q - ((deriv (φ : ℝ → ℝ) p : ℝ) : ℂ) * Gν p -
        ∫ t in p..q, ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * Fν t := by
    dsimp only [Gν, Fν]
    have h_g' : ∫ t in p..q, ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * ν (Iic t) =
        ((deriv (φ : ℝ → ℝ) q : ℝ) : ℂ) * (∫ s in (0 : ℝ)..q, ν (Iic s)) -
          ((deriv (φ : ℝ → ℝ) p : ℝ) : ℂ) * (∫ s in (0 : ℝ)..p, ν (Iic s)) -
          ∫ u in p..q, ((deriv (deriv (φ : ℝ → ℝ)) u : ℝ) : ℂ) *
            (∫ s in (0 : ℝ)..u, ν (Iic s)) := h_g
    exact eq_sub_of_add_eq (add_eq_of_eq_sub' h_g')
  have h_aff_eq : ∫ t in p..q, ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (a * t + b) =
      ((deriv (φ : ℝ → ℝ) q : ℝ) : ℂ) * (a * q + b) -
        ((deriv (φ : ℝ → ℝ) p : ℝ) : ℂ) * (a * p + b) - a * ((φ q : ℂ) - (φ p : ℂ)) := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      ((continuous_const.mul Complex.continuous_ofReal).add continuous_const).continuousOn
      (Complex.continuous_ofReal.comp hdd_c.continuous).continuousOn
      (fun x _ ↦ show HasDerivAt (fun t : ℝ ↦ a * (t : ℂ) + b) a x by
        simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
          (hasDerivAt_id x)).const_mul a).add_const b)
      (fun x _ ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        ((hd_c1.differentiable one_ne_zero x).hasDerivAt))
      intervalIntegrable_const ((Complex.continuous_ofReal.comp hdd_cont).intervalIntegrable p q)
    have hibp' : ∫ x in p..q, (a * (x : ℂ) + b) * ((deriv (deriv (φ : ℝ → ℝ)) x : ℝ) : ℂ) =
        (a * (q : ℂ) + b) * ((deriv (φ : ℝ → ℝ) q : ℝ) : ℂ) -
          (a * (p : ℂ) + b) * ((deriv (φ : ℝ → ℝ) p : ℝ) : ℂ) -
          ∫ x in p..q, a * ((deriv (φ : ℝ → ℝ) x : ℝ) : ℂ) := hibp
    have hftc : ∫ t in p..q, a * ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) =
        a * ((φ q : ℂ) - (φ p : ℂ)) := by
      have hcomm : ∫ t in p..q, ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) =
          ((∫ t in p..q, deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq]
        exact Complex.ofRealCLM.integral_comp_comm
          (hdd_c.continuous.integrableOn_Ioc (μ := volume) (a := p) (b := q))
      rw [intervalIntegral.integral_const_mul, hcomm,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ (φ.contDiff.differentiable (by simp) x).hasDerivAt)
          (hdd_c.continuous.intervalIntegrable p q)]
      push_cast; ring
    have hibp'' : ∫ t in p..q, ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (a * (t : ℂ) + b) =
        (a * (q : ℂ) + b) * ((deriv (φ : ℝ → ℝ) q : ℝ) : ℂ) -
          (a * (p : ℂ) + b) * ((deriv (φ : ℝ → ℝ) p : ℝ) : ℂ) -
          ∫ t in p..q, a * ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) := by
      simpa only [mul_comm ((deriv (deriv (φ : ℝ → ℝ)) _ : ℝ) : ℂ)] using hibp'
    rw [hibp'', hftc]; ring
  rw [h_g_eq, h_aff_eq]; dsimp only [Gν, Fν]; ring

/-- **Step 3 (`\label{Enewfunc}`)**: under the weak differentiability assumption `(hE_I)` and `(hR)`
at `z₀ = i`, `Λ` is supported at most at two points `u, v ∈ ℝ` together with first derivatives,
and `E(id + φ)(z) - z` admits the two-point representation `\eqref{Enewfunc}` for all `z ∈ ℍ`
and `φ ∈ ℬ_∞(ε₀)`. -/
theorem exists_two_point_weights_of_linear_weak_at_I
    {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} {ε₀ : ℝ}
    {Λ : C1VanishingMap →L[ℝ] ℂ} {R : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ}
    (hE : IsAdmissibleExtension E) (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hE_I : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
      ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
        (E ⟨fun x ↦ x + φ x, hf⟩ UpperHalfPlane.I : ℂ) =
          Complex.I + Λ (C1VanishingMap.ofTestFunction φ) + R φ)
    (hR : ∀ c > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
      C1VanishingMap.derivNorm φ < ε → ‖R φ‖ ≤ c * (C1VanishingMap.derivNorm φ) ^ 2) :
    ∃ (u v : ℝ) (z₁ z₂ z₃ z₄ : ℂ),
      (∀ f : C1VanishingMap,
        Λ f = z₁ * (f u : ℂ) + z₂ * (f v : ℂ) +
          Complex.I * z₃ * ((deriv f u : ℝ) : ℂ) + Complex.I * z₄ * ((deriv f v : ℝ) : ℂ)) ∧
      (∀ (z : ℍ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
        ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
          (E ⟨fun x ↦ x + φ x, hf⟩ z : ℂ) - (z : ℂ) =
            z₁ * (φ (z.re + u * z.im) : ℂ) + z₂ * (φ (z.re + v * z.im) : ℂ) +
              Complex.I * (z.im : ℂ) * z₃ * ((deriv φ (z.re + u * z.im) : ℝ) : ℂ) +
              Complex.I * (z.im : ℂ) * z₄ * ((deriv φ (z.re + v * z.im) : ℝ) : ℂ) +
              (z.im : ℂ) * R (C1VanishingMap.rescaleAffine z.re z.im φ)) := by
  obtain ⟨ν, μ, -, -, hΛ, -⟩ := C1VanishingMap.exists_regular_complexDualPairing_eq Λ
  have hvar := var_identity_functional hE hε₀ hE_I hR
  obtain ⟨u, v, huv, hbad⟩ := exists_two_bad_points hΛ hvar
  obtain ⟨a₁, b₁, ha₁⟩ := exists_affine_on_isPreconnected_open isOpen_Iio isPreconnected_Iio
    fun x hx ↦ hbad x (ne_of_lt hx) (ne_of_lt (lt_of_lt_of_le hx huv))
  obtain ⟨a₂, b₂, ha₂⟩ := exists_affine_on_isPreconnected_open isOpen_Ioo isPreconnected_Ioo
    fun x hx ↦ hbad x hx.1.ne' hx.2.ne
  obtain ⟨a₃, b₃, ha₃⟩ := exists_affine_on_isPreconnected_open isOpen_Ioi isPreconnected_Ioi
    fun x hx ↦ hbad x (ne_of_gt (lt_of_le_of_lt huv hx)) (ne_of_gt hx)
  set z₁ : ℂ := a₁ - a₂; set z₂ : ℂ := a₂ - a₃
  set z₃ : ℂ := -Complex.I * ((a₂ - a₁) * u + (b₂ - b₁))
  set z₄ : ℂ := -Complex.I * ((a₃ - a₂) * v + (b₃ - b₂))
  have h_test : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      Λ (C1VanishingMap.ofTestFunction φ) =
        z₁ * (φ u : ℂ) + z₂ * (φ v : ℂ) +
          Complex.I * z₃ * ((deriv φ u : ℝ) : ℂ) + Complex.I * z₄ * ((deriv φ v : ℝ) : ℂ) := by
    intro φ
    obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
    set M := max (max |u| |v|) (max R₀ 0) + 2
    have hMu : -M < u := by
      linarith [neg_le_abs u, le_max_left |u| |v|, le_max_left (max |u| |v|) (max R₀ 0)]
    have hMv : v < M := by
      linarith [le_abs_self v, le_max_right |u| |v|, le_max_left (max |u| |v|) (max R₀ 0)]
    have hsupp : ∀ t, t ∉ Ioo (-M) M →
        φ t = 0 ∧ deriv (φ : ℝ → ℝ) t = 0 ∧ deriv (deriv (φ : ℝ → ℝ)) t = 0 := fun t ht ↦ by
      have ht_not : t ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
        have h1 : |t| ≤ R₀ := by simpa [Real.norm_eq_abs] using hR₀ hm
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
        rcases ht with h | h
        · linarith [(abs_le.mp h1).1, le_max_left R₀ 0, le_max_right (max |u| |v|) (max R₀ 0)]
        · linarith [(abs_le.mp h1).2, le_max_left R₀ 0, le_max_right (max |u| |v|) (max R₀ 0)]
      exact ⟨image_eq_zero_of_notMem_tsupport ht_not,
        image_eq_zero_of_notMem_tsupport fun hm ↦ ht_not (tsupport_deriv_subset hm),
        image_eq_zero_of_notMem_tsupport fun hm ↦
          ht_not (tsupport_deriv_subset (tsupport_deriv_subset hm))⟩
    let dφ : 𝓓((⊤ : Opens ℝ), ℝ) :=
      ⟨deriv φ, (contDiff_infty_iff_deriv.mp φ.contDiff).2, φ.hasCompactSupport.deriv, by simp⟩
    rw [← hΛ, C1VanishingMap.complexDualPairing_ofTestFunction]
    change (∫ᵛ t, (φ t : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) +
        Complex.I * ∫ᵛ t, ((dφ t : ℝ) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = _
    rw [integral_mul_complexMeasure_eq_neg_integral_Iic ν (φ.contDiff.of_le (by simp))
          φ.hasCompactSupport,
        integral_mul_complexMeasure_eq_neg_integral_Iic μ (dφ.contDiff.of_le (by simp))
          dφ.hasCompactSupport]
    have hnu_eq : ∫ t, ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * ν (Iic t) =
        ∫ t in (-M)..M, ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * ν (Iic t) := by
      rw [intervalIntegral.integral_of_le (by linarith [hMu, huv, hMv]),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          simp [(hsupp t fun h ↦ ht (Ioo_subset_Ioc_self h)).2.1]]
    have hmu_eq : Complex.I * (-∫ t, ((deriv (dφ : ℝ → ℝ) t : ℝ) : ℂ) * μ (Iic t)) =
        -∫ t in (-M)..M, ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (Complex.I * μ (Iic t)) := by
      have h1 : ∫ t, ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (Complex.I * μ (Iic t)) =
          ∫ t in (-M)..M, ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (Complex.I * μ (Iic t)) := by
        rw [intervalIntegral.integral_of_le (by linarith [hMu, huv, hMv]),
          setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
            simp [(hsupp t fun h ↦ ht (Ioo_subset_Ioc_self h)).2.2]]
      rw [← h1, mul_neg, ← integral_const_mul]
      congr 1; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only [dφ]; simp only [TestFunction.coe_mk]; ring
    have hii_mu : ∀ p q, IntervalIntegrable
        (fun t ↦ ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (Complex.I * μ (Iic t))) volume p q :=
      fun p q ↦ by
        have hc : Continuous (fun t ↦ ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp ((dφ.contDiff.of_le (by simp)).continuous_deriv le_rfl)
        exact (((intervalIntegrable_complexMeasure_Iic μ p q).const_mul
          Complex.I).continuousOn_mul hc.continuousOn)
    have hii_nu : ∀ p q, IntervalIntegrable
        (fun t ↦ ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * ν (Iic t)) volume p q :=
      fun p q ↦ by
        have hc : Continuous (fun t ↦ ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp dφ.continuous
        exact (intervalIntegrable_complexMeasure_Iic ν p q).continuousOn_mul hc.continuousOn
    have hsplit_mu :
        ∫ t in (-M)..M, ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (Complex.I * μ (Iic t)) =
          (∫ t in (-M)..u, ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (Complex.I * μ (Iic t))) +
          (∫ t in u..v, ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (Complex.I * μ (Iic t))) +
          (∫ t in v..M, ((deriv (deriv (φ : ℝ → ℝ)) t : ℝ) : ℂ) * (Complex.I * μ (Iic t))) := by
      have s1 := (intervalIntegral.integral_add_adjacent_intervals
        ((hii_mu (-M) u).trans (hii_mu u v)) (hii_mu v M)).symm
      have s2 := (intervalIntegral.integral_add_adjacent_intervals
        (hii_mu (-M) u) (hii_mu u v)).symm
      rw [s1, s2]
    have hsplit_nu :
        ∫ t in (-M)..M, ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * ν (Iic t) =
          (∫ t in (-M)..u, ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * ν (Iic t)) +
          (∫ t in u..v, ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * ν (Iic t)) +
          (∫ t in v..M, ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) * ν (Iic t)) := by
      have s1 := (intervalIntegral.integral_add_adjacent_intervals
        ((hii_nu (-M) u).trans (hii_nu u v)) (hii_nu v M)).symm
      have s2 := (intervalIntegral.integral_add_adjacent_intervals
        (hii_nu (-M) u) (hii_nu u v)).symm
      rw [s1, s2]
    have hp1 := intervalIntegral_dd_phi_mul_I_mu_eq ν μ φ hMu.le fun t ht ↦ ha₁ t ht.2
    have hp2 := intervalIntegral_dd_phi_mul_I_mu_eq ν μ φ huv ha₂
    have hp3 := intervalIntegral_dd_phi_mul_I_mu_eq ν μ φ hMv.le fun t ht ↦ ha₃ t ht.1
    rw [hnu_eq, hmu_eq, hsplit_nu, hsplit_mu, hp1, hp2, hp3,
      (hsupp M (by simp)).1, (hsupp (-M) (by simp)).1,
      (hsupp M (by simp)).2.1, (hsupp (-M) (by simp)).2.1]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, zero_sub]
    have hI2 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    dsimp only [z₁, z₂, z₃, z₄]
    linear_combination -((a₂ - a₁) * u + (b₂ - b₁)) * ((deriv (φ : ℝ → ℝ) u : ℝ) : ℂ) * hI2 -
      ((a₃ - a₂) * v + (b₃ - b₂)) * ((deriv (φ : ℝ → ℝ) v : ℝ) : ℂ) * hI2
  let δ_nu : ComplexMeasure ℝ := VectorMeasure.dirac u z₁ + VectorMeasure.dirac v z₂
  let δ_mu : ComplexMeasure ℝ := VectorMeasure.dirac u z₃ + VectorMeasure.dirac v z₄
  have hΛ_eq : Λ = C1VanishingMap.complexDualPairing δ_nu δ_mu := by
    refine C1VanishingMap.continuousLinearMap_ext fun φ ↦ ?_
    rw [h_test φ, C1VanishingMap.complexDualPairing_add, _root_.add_apply,
      C1VanishingMap.complexDualPairing_dirac, C1VanishingMap.complexDualPairing_dirac]
    simp only [C1VanishingMap.ofTestFunction_apply, C1VanishingMap.coe_ofTestFunction]
    ring
  have hΛ_apply : ∀ f : C1VanishingMap,
      Λ f = z₁ * (f u : ℂ) + z₂ * (f v : ℂ) +
        Complex.I * z₃ * ((deriv f u : ℝ) : ℂ) +
        Complex.I * z₄ * ((deriv f v : ℝ) : ℂ) := fun f ↦ by
    rw [hΛ_eq, C1VanishingMap.complexDualPairing_add, _root_.add_apply,
      C1VanishingMap.complexDualPairing_dirac, C1VanishingMap.complexDualPairing_dirac]
    ring
  refine ⟨u, v, z₁, z₂, z₃, z₄, hΛ_apply, fun z φ hφ hf ↦ ?_⟩
  have hgen := eq_genid_of_linear_weak_at_I hE hε₀ hE_I z φ hφ hf
  rw [hΛ_apply (C1VanishingMap.ofTestFunction (C1VanishingMap.rescaleAffine z.re z.im φ))] at hgen
  have hy_ne : z.im ≠ 0 := z.im_pos.ne'
  have h_res (w : ℝ) : (z.im : ℂ) * ((C1VanishingMap.ofTestFunction
      (C1VanishingMap.rescaleAffine z.re z.im φ) w : ℝ) : ℂ) = (φ (z.re + w * z.im) : ℂ) := by
    rw [C1VanishingMap.ofTestFunction_apply, C1VanishingMap.rescaleAffine_apply]
    push_cast
    rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hy_ne,
      Complex.ofReal_one, one_mul, mul_comm z.im w]
  have hd_res (w : ℝ) : (deriv (⇑(C1VanishingMap.ofTestFunction
      (C1VanishingMap.rescaleAffine z.re z.im φ))) w : ℝ) = deriv φ (z.re + w * z.im) := by
    rw [C1VanishingMap.coe_ofTestFunction, C1VanishingMap.deriv_rescaleAffine hy_ne,
      mul_comm w z.im]
  rw [hgen, hd_res u, hd_res v, ← h_res u, ← h_res v]
  ring

end Step3

end Papers.arxiv_2409_19805
