module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2409_19060.AnalyticGaussian

import PaperLib.InformationTheory.DifferentialPrivacy.TruncatedLaplace
import TauCeti.Probability.Distributions.Gaussian.Affine

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal InnerProductSpace

public section

/-!
# Multivariate, Vector, and Matrix Analytic Gaussian Mechanisms

Formalizes multivariate (`EuclideanSpace ℝ ι`), coordinate-vector (`Fin m → ℝ`), and matrix
(`Matrix (Fin d) (Fin d) ℝ`) Analytic Gaussian Mechanisms from Section 2 (`main.tex:195–202`) of
Bhattacharjee and Tandon (2024), *CURATE: Scaling-up Differentially Private Causal Graph Discovery*
(`arXiv:2409.19060v1`), via Balle–Wang (2018) Theorem 8 rotational-invariance reduction to the 1D
Analytic Gaussian criterion.
-/

section AnalyticGaussianVec

/-- Isotropic multivariate Gaussian measure `𝒩(μ, σ² I)` on `EuclideanSpace ℝ ι`. -/
noncomputable def gaussianVecMeasure {ι : Type*} [Fintype ι]
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ μ + σ • z)

lemma gaussianVecMeasure_def {ι : Type*} [Fintype ι]
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    gaussianVecMeasure μ σ = (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ μ + σ • z) := by
  rfl

instance isProbabilityMeasure_gaussianVecMeasure {ι : Type*} [Fintype ι]
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    IsProbabilityMeasure (gaussianVecMeasure μ σ) := by
  have _ : AEMeasurable (fun z : EuclideanSpace ℝ ι ↦ μ + σ • z)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (measurable_const.add (measurable_id.const_smul σ)).aemeasurable
  rw [gaussianVecMeasure_def]
  infer_instance

/-- Orthogonal projection of an isotropic multivariate Gaussian `𝒩(μ, σ² I)` onto any unit
direction `u` (`‖u‖ = 1`) has 1D normal distribution `𝒩(⟪u, μ⟫, σ²)`. -/
theorem gaussianVecMeasure_map_innerSL {ι : Type*} [Fintype ι]
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) :
    (gaussianVecMeasure μ σ).map (innerSL ℝ u) =
      gaussianReal ⟪u, μ⟫_ℝ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hι_ne : Nonempty ι := by
    by_contra h0
    have : IsEmpty ι := not_nonempty_iff.mp h0
    exact hu_ne (by ext i; exact False.elim (this.false i))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card (Fin (k + 1)) := by
    rw [finrank_euclideanSpace, hk, Fintype.card_fin]
  let v₀ : Fin (k + 1) → EuclideanSpace ℝ ι := fun j ↦ if j = 0 then u else 0
  have horth : Orthonormal ℝ (({(0 : Fin (k + 1))} : Set (Fin (k + 1))).domRestrict v₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [v₀, inner_self_eq_norm_sq_to_K, hu]
  obtain ⟨b, hb0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
  have hb_zero : b 0 = u := hb0 0 (Set.mem_singleton 0)
  have heval : ∀ x : Fin (k + 1) → ℝ,
      (innerSL ℝ u) (μ + σ • (∑ j : Fin (k + 1), x j • b j)) = ⟪u, μ⟫_ℝ + σ * x 0 := by
    intro x
    rw [map_add, map_smul, map_sum, innerSL_apply_apply, smul_eq_mul]
    congr 1
    congr 1
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp [hb_zero, hu]
    · intro j _ hj
      rw [map_smul, innerSL_apply_apply, ← hb_zero, smul_eq_mul,
        orthonormal_iff_ite.mp b.orthonormal 0 j,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj), mul_zero]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  have hadd_smul_meas : Measurable (fun z : EuclideanSpace ℝ ι ↦ μ + σ • z) :=
    measurable_const.add (measurable_id.const_smul σ)
  have hsum_meas : Measurable (fun x : Fin (k + 1) → ℝ ↦ ∑ j : Fin (k + 1), x j • b j) :=
    Finset.measurable_sum Finset.univ fun (j : Fin (k + 1)) _ ↦
      (measurable_pi_apply j).smul_const (b j)
  have haff_meas : Measurable (fun t : ℝ ↦ ⟪u, μ⟫_ℝ + σ * t) :=
    measurable_const.add (measurable_const.mul measurable_id)
  rw [gaussianVecMeasure_def, stdGaussian_eq_map_pi_orthonormalBasis b,
    Measure.map_map (innerSL ℝ u).measurable hadd_smul_meas,
    Measure.map_map ((innerSL ℝ u).measurable.comp hadd_smul_meas) hsum_meas]
  refine (Measure.map_congr (Filter.Eventually.of_forall heval)).trans ?_
  change (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 1).map
      ((fun t : ℝ ↦ ⟪u, μ⟫_ℝ + σ * t) ∘ (fun x : Fin (k + 1) → ℝ ↦ x 0)) = _
  rw [← Measure.map_map haff_meas (measurable_pi_apply (0 : Fin (k + 1)))]
  have h0 : (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 1).map
      (fun x : Fin (k + 1) → ℝ ↦ x 0) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) 0).map_eq
  rw [h0, TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 ⟪u, μ⟫_ℝ σ]
  simp

/-- **Multivariate Analytic Gaussian Mechanism Theorem (Balle–Wang 2018, Theorem 8)**:
rotational invariance of `stdGaussian` reduces `(ε, δ)`-indistinguishability of
`𝒩(μ₁, σ² I)` and `𝒩(μ₂, σ² I)` on `EuclideanSpace ℝ ι` to the 1D directional projection along
`μ₁ - μ₂`, so `‖μ₁ - μ₂‖ ≤ Δ₂` and `SatisfiesAnalyticGaussian Δ₂ ε δ σ` imply
`IsApproxIndistinguishable ε δ (gaussianVecMeasure μ₁ σ) (gaussianVecMeasure μ₂ σ)`. -/
theorem isApproxIndistinguishable_gaussianVecMeasure {ι : Type*} [Fintype ι]
    {μ₁ μ₂ : EuclideanSpace ℝ ι} {Δ₂ ε δ σ : ℝ}
    (hμ : ‖μ₁ - μ₂‖ ≤ Δ₂) (hε : 0 ≤ ε)
    (hsat : SatisfiesAnalyticGaussian Δ₂ ε δ σ) :
    IsApproxIndistinguishable ε δ (gaussianVecMeasure μ₁ σ) (gaussianVecMeasure μ₂ σ) := by
  obtain ⟨hσ, hΔ, hlhs⟩ := (satisfiesAnalyticGaussian_iff Δ₂ ε δ σ).mp hsat
  by_cases hne : μ₁ = μ₂
  · subst hne
    have hδ : 0 ≤ δ := (analyticGaussianLHS_pos hΔ hσ).le.trans hlhs
    exact isApproxIndistinguishable_refl (gaussianVecMeasure μ₁ σ) hε hδ
  · have hv_ne : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hne
    have hv_pos : 0 < ‖μ₁ - μ₂‖ := norm_pos_iff.mpr hv_ne
    have hι_ne : Nonempty ι := by
      by_contra h0
      have : IsEmpty ι := not_nonempty_iff.mp h0
      exact hne (by ext i; exact False.elim (this.false i))
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card (Fin (k + 1)) := by
      rw [finrank_euclideanSpace, hk, Fintype.card_fin]
    let u : EuclideanSpace ℝ ι := ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ hv_pos.ne']
    let v₀ : Fin (k + 1) → EuclideanSpace ℝ ι := fun j ↦ if j = 0 then u else 0
    have horth : Orthonormal ℝ (({(0 : Fin (k + 1))} : Set (Fin (k + 1))).domRestrict v₀) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.mem_singleton_iff] at hi hj
      subst hi hj
      simp [v₀, inner_self_eq_norm_sq_to_K, hu_norm]
    obtain ⟨b, hb0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
    have hb_zero : b 0 = u := hb0 0 (Set.mem_singleton 0)
    let equiv : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ ℝ) 0
    let ν : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
    let g : ℝ × (Fin k → ℝ) → EuclideanSpace ℝ ι :=
      fun p ↦ μ₂ + (σ * p.1) • u + σ • (∑ i : Fin k, p.2 i • b (Fin.succ i))
    have hg_meas : Measurable g := by
      have h1 : Measurable (fun p : ℝ × (Fin k → ℝ) ↦ μ₂ + (σ * p.1) • u) :=
        measurable_const.add ((measurable_const.mul measurable_fst).smul_const u)
      have h2 : Measurable (fun p : ℝ × (Fin k → ℝ) ↦
          σ • (∑ i : Fin k, p.2 i • b (Fin.succ i))) :=
        (Finset.measurable_sum Finset.univ fun (i : Fin k) _ ↦
          ((measurable_pi_apply i).comp measurable_snd).smul_const
            (b (Fin.succ i))).const_smul σ
      exact h1.add h2
    have hcomp : ∀ x : Fin (k + 1) → ℝ,
        g (equiv x) = μ₂ + σ • (∑ j : Fin (k + 1), x j • b j) := by
      intro x
      dsimp only [g, equiv]
      rw [Fin.sum_univ_succ, hb_zero, smul_add, add_assoc]
      simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, smul_smul]
      ac_rfl
    have hpush₂ : gaussianVecMeasure μ₂ σ = ((gaussianReal 0 1).prod ν).map g := by
      have hadd_smul_meas : Measurable (fun z : EuclideanSpace ℝ ι ↦ μ₂ + σ • z) :=
        measurable_const.add (measurable_id.const_smul σ)
      have hsum_meas : Measurable (fun x : Fin (k + 1) → ℝ ↦ ∑ j : Fin (k + 1), x j • b j) :=
        Finset.measurable_sum Finset.univ fun (j : Fin (k + 1)) _ ↦
          (measurable_pi_apply j).smul_const (b j)
      have hpi : ((Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 1).map equiv) =
          (gaussianReal 0 1).prod ν := by
        simpa [equiv, ν] using
          (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) 0).map_eq
      rw [gaussianVecMeasure_def, stdGaussian_eq_map_pi_orthonormalBasis b,
        Measure.map_map hadd_smul_meas hsum_meas, ← hpi,
        Measure.map_map hg_meas equiv.measurable]
      exact Measure.map_congr (Filter.Eventually.of_forall fun x ↦ (hcomp x).symm)
    have hshift : (gaussianReal 0 1).map (fun t : ℝ ↦ ‖μ₁ - μ₂‖ / σ + t) =
        gaussianReal (‖μ₁ - μ₂‖ / σ) 1 := by
      have hm := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 (‖μ₁ - μ₂‖ / σ) 1
      simpa using hm
    have hpush₁ : gaussianVecMeasure μ₁ σ =
        ((gaussianReal (‖μ₁ - μ₂‖ / σ) 1).prod ν).map g := by
      have hprod : ((gaussianReal 0 1).prod ν).map
          (fun p : ℝ × (Fin k → ℝ) ↦ (‖μ₁ - μ₂‖ / σ + p.1, p.2)) =
          (gaussianReal (‖μ₁ - μ₂‖ / σ) 1).prod ν := by
        have hid_map : ν.map id = ν := Measure.map_id
        rw [← hshift]
        conv_rhs => rw [← hid_map]
        exact (Measure.map_prod_map (gaussianReal 0 1) ν
          (f := fun t : ℝ ↦ ‖μ₁ - μ₂‖ / σ + t) (g := id)
          (measurable_const.add measurable_id) measurable_id).symm
      have hpair_meas : Measurable (fun p : ℝ × (Fin k → ℝ) ↦ (‖μ₁ - μ₂‖ / σ + p.1, p.2)) :=
        (measurable_const.add measurable_fst).prodMk measurable_snd
      rw [← hprod, Measure.map_map hg_meas hpair_meas]
      have hg_shift : (g ∘ fun p : ℝ × (Fin k → ℝ) ↦ (‖μ₁ - μ₂‖ / σ + p.1, p.2)) =
          (fun z : EuclideanSpace ℝ ι ↦ (μ₁ - μ₂) + z) ∘ g := by
        ext p
        dsimp only [Function.comp_apply, g]
        have hvec : (σ * (‖μ₁ - μ₂‖ / σ + p.1)) • u = (μ₁ - μ₂) + (σ * p.1) • u := by
          have hcoef : σ * (‖μ₁ - μ₂‖ / σ + p.1) = ‖μ₁ - μ₂‖ + σ * p.1 := by
            field_simp [hσ.ne']
          rw [hcoef, add_smul]
          congr 1
          dsimp only [u]
          rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
        rw [hvec]
        abel_nf
      have hmap2 := Measure.map_map (μ := (gaussianReal 0 1).prod ν)
        (Measurable.const_add measurable_id (μ₁ - μ₂)) hg_meas
      rw [hg_shift]
      refine Eq.trans ?_ hmap2
      rw [← hpush₂, gaussianVecMeasure_def]
      have hmap3 := Measure.map_map (μ := stdGaussian (EuclideanSpace ℝ ι))
        (Measurable.const_add measurable_id (μ₁ - μ₂))
        (Measurable.const_add (measurable_id.const_smul σ) μ₂)
      refine (Measure.map_congr (Filter.Eventually.of_forall fun z ↦ ?_)).trans hmap3.symm
      dsimp only [Function.comp_apply, id_eq, Pi.smul_apply]
      abel_nf
    rw [hpush₁, hpush₂]
    refine IsApproxIndistinguishable.map ?_ hg_meas
    refine IsApproxIndistinguishable.prod_left ?_
    have h1d := isApproxIndistinguishable_gaussianReal_of_satisfiesAnalyticGaussian
      (μ₁ := ‖μ₁ - μ₂‖) (μ₂ := 0) (by simpa using hμ) hε hsat
    have hscale : ∀ m : ℝ, (gaussianReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map
        (fun x : ℝ ↦ σ⁻¹ * x) = gaussianReal (m / σ) 1 := by
      intro m
      have hm := TauCeti.Probability.gaussianReal_map_const_add_const_mul m
        (NNReal.mk (σ ^ 2) (sq_nonneg σ)) 0 σ⁻¹
      have h0add : (fun x : ℝ ↦ 0 + σ⁻¹ * x) = (fun x : ℝ ↦ σ⁻¹ * x) :=
        funext fun x ↦ zero_add _
      rw [h0add] at hm
      rw [hm]
      congr 1
      · ring
      · ext
        simp only [NNReal.coe_mul, NNReal.coe_one, NNReal.coe_mk, inv_pow]
        exact inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne')
    have h0' := h1d.map (measurable_id.const_mul σ⁻¹)
    dsimp only [id_eq] at h0'
    rw [hscale, hscale, zero_div] at h0'
    exact h0'

/-- Full necessity and sufficiency of Balle–Wang's Equation `\eqref{sigma}` for isotropic
multivariate Gaussian distributions `𝒩(μ₁, σ² I)` and `𝒩(μ₂, σ² I)` on `EuclideanSpace ℝ ι`. -/
theorem isApproxIndistinguishable_gaussianVecMeasure_iff {ι : Type*} [Fintype ι]
    {μ₁ μ₂ : EuclideanSpace ℝ ι} {ε δ σ : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    IsApproxIndistinguishable ε δ (gaussianVecMeasure μ₁ σ) (gaussianVecMeasure μ₂ σ) ↔
      (μ₁ = μ₂ ∧ 0 ≤ δ) ∨ (μ₁ ≠ μ₂ ∧ analyticGaussianLHS ‖μ₁ - μ₂‖ ε σ ≤ δ) := by
  by_cases hne : μ₁ = μ₂
  · subst hne
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    refine ⟨fun hind ↦ ?_, fun hδ ↦ isApproxIndistinguishable_refl _ hε hδ⟩
    rw [isApproxIndistinguishable_iff] at hind
    have h0 := (hind.2.2 ∅ MeasurableSet.empty).1
    simp only [measureReal_empty, mul_zero, zero_add] at h0
    exact h0
  · simp only [hne, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    have hv_ne : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hne
    have hv_pos : 0 < ‖μ₁ - μ₂‖ := norm_pos_iff.mpr hv_ne
    constructor
    · intro hind
      let u : EuclideanSpace ℝ ι := ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
          inv_mul_cancel₀ hv_pos.ne']
      have hproj := hind.map (innerSL ℝ u).measurable
      rw [gaussianVecMeasure_map_innerSL μ₁ σ hu,
        gaussianVecMeasure_map_innerSL μ₂ σ hu] at hproj
      have hdiff : ⟪u, μ₁⟫_ℝ - ⟪u, μ₂⟫_ℝ = ‖μ₁ - μ₂‖ := by
        rw [← inner_sub_right]
        dsimp only [u]
        rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ hv_pos.ne', one_mul]
      have hne_proj : ⟪u, μ₁⟫_ℝ ≠ ⟪u, μ₂⟫_ℝ := by
        intro heq
        rw [heq, sub_self] at hdiff
        linarith
      have hlhs := (isApproxIndistinguishable_gaussianReal_iff hσ hne_proj hε).mp hproj
      rwa [hdiff, abs_of_pos hv_pos] at hlhs
    · intro hlhs
      exact isApproxIndistinguishable_gaussianVecMeasure le_rfl hε
        ((satisfiesAnalyticGaussian_iff _ _ _ _).mpr ⟨hσ, hv_pos, hlhs⟩)

/-- `(ε, δ)`-Differential Privacy of the multivariate Analytic Gaussian mechanism on
`EuclideanSpace ℝ ι`. -/
theorem isDifferentiallyPrivate_analyticGaussianVec {Z ι : Type*} [Fintype ι] {n : ℕ}
    {q : (Fin n → Z) → EuclideanSpace ℝ ι} {Δ₂ ε δ σ : ℝ}
    (hq : ∀ D D' : Fin n → Z, AdjacentDatasets D D' → ‖q D - q D'‖ ≤ Δ₂)
    (hε : 0 ≤ ε) (hsat : SatisfiesAnalyticGaussian Δ₂ ε δ σ) :
    IsApproxDPMechanism (fun D ↦ gaussianVecMeasure (q D) σ) ε δ := by
  rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff]
  intro D D' hadj
  exact isApproxIndistinguishable_gaussianVecMeasure (hq D D' hadj) hε hsat

/-- Exact `(ε, δ)`-Differential Privacy equivalence for the multivariate Analytic Gaussian
mechanism on `EuclideanSpace ℝ ι` when sensitivity `Δ₂ > 0` is attained on `(D₀, D₀')`. -/
theorem isDifferentiallyPrivate_analyticGaussianVec_iff {Z ι : Type*} [Fintype ι] {n : ℕ}
    {q : (Fin n → Z) → EuclideanSpace ℝ ι} {Δ₂ ε δ σ : ℝ}
    (hΔ : 0 < Δ₂) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hq : ∀ D D' : Fin n → Z, AdjacentDatasets D D' → ‖q D - q D'‖ ≤ Δ₂)
    {D₀ D₀' : Fin n → Z} (hadj₀ : AdjacentDatasets D₀ D₀') (htight : ‖q D₀ - q D₀'‖ = Δ₂) :
    IsApproxDPMechanism (fun D ↦ gaussianVecMeasure (q D) σ) ε δ ↔
      SatisfiesAnalyticGaussian Δ₂ ε δ σ := by
  constructor
  · intro hdp
    rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff] at hdp
    have hind := hdp D₀ D₀' hadj₀
    have hne : q D₀ ≠ q D₀' := by
      intro heq
      rw [heq, sub_self, norm_zero] at htight
      linarith
    rcases (isApproxIndistinguishable_gaussianVecMeasure_iff hσ hε).mp hind with
      ⟨heq, _⟩ | ⟨_, hlhs⟩
    · exact absurd heq hne
    · rw [htight] at hlhs
      exact (satisfiesAnalyticGaussian_iff Δ₂ ε δ σ).mpr ⟨hσ, hΔ, hlhs⟩
  · intro hsat
    exact isDifferentiallyPrivate_analyticGaussianVec hq hε hsat

private lemma measurable_ofLp_matrix (d : ℕ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d × Fin d) ↦
      Matrix.of fun i j ↦ x (i, j)) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((continuous_apply (i, j)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin d × Fin d ↦ ℝ))).measurable

private lemma measurable_toLp_matrix (d : ℕ) :
    Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦
      (WithLp.toLp 2 fun p : Fin d × Fin d ↦ M p.1 p.2)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d × Fin d ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun p : Fin d × Fin d ↦
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))

/-- Isotropic matrix Gaussian measure `𝒩(M, σ² I_{d × d})` on `Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def gaussianMatrixMeasure {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) : Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (gaussianVecMeasure (WithLp.toLp 2 fun p : Fin d × Fin d ↦ M p.1 p.2) σ).map
    (fun x ↦ Matrix.of fun i j ↦ x (i, j))

lemma gaussianMatrixMeasure_def {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    gaussianMatrixMeasure M σ =
      (gaussianVecMeasure (WithLp.toLp 2 fun p : Fin d × Fin d ↦ M p.1 p.2) σ).map
        (fun x ↦ Matrix.of fun i j ↦ x (i, j)) := by rfl

instance isProbabilityMeasure_gaussianMatrixMeasure {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianMatrixMeasure M σ) := by
  have _ : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d × Fin d) ↦
      Matrix.of fun i j ↦ x (i, j))
      (gaussianVecMeasure (WithLp.toLp 2 fun p : Fin d × Fin d ↦ M p.1 p.2) σ) :=
    (measurable_ofLp_matrix d).aemeasurable
  rw [gaussianMatrixMeasure_def]
  infer_instance

private lemma norm_toLp_matrix_sub {d : ℕ} (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ) :
    ‖(WithLp.toLp 2 fun p : Fin d × Fin d ↦ M₁ p.1 p.2) -
      (WithLp.toLp 2 fun p : Fin d × Fin d ↦ M₂ p.1 p.2)‖ =
      Matrix.matrixFrobNorm (M₁ - M₂) := by
  rw [EuclideanSpace.norm_eq, Matrix.matrixFrobNorm_def, Fintype.sum_prod_type]
  congr 1

/-- Matrix Analytic Gaussian Mechanism indistinguishability under Frobenius norm bound
`‖M₁ - M₂‖_F ≤ Δ₂`. -/
theorem isApproxIndistinguishable_gaussianMatrixMeasure {d : ℕ}
    {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ} {Δ₂ ε δ σ : ℝ}
    (hM : Matrix.matrixFrobNorm (M₁ - M₂) ≤ Δ₂) (hε : 0 ≤ ε)
    (hsat : SatisfiesAnalyticGaussian Δ₂ ε δ σ) :
    IsApproxIndistinguishable ε δ (gaussianMatrixMeasure M₁ σ) (gaussianMatrixMeasure M₂ σ) := by
  rw [gaussianMatrixMeasure_def, gaussianMatrixMeasure_def]
  refine IsApproxIndistinguishable.map ?_ (measurable_ofLp_matrix d)
  refine isApproxIndistinguishable_gaussianVecMeasure ?_ hε hsat
  rwa [norm_toLp_matrix_sub]

/-- Full necessity and sufficiency of Balle–Wang's Equation `\eqref{sigma}` for isotropic matrix
Gaussian distributions `𝒩(M₁, σ² I_{d × d})` and `𝒩(M₂, σ² I_{d × d})`. -/
theorem isApproxIndistinguishable_gaussianMatrixMeasure_iff {d : ℕ}
    {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ} {ε δ σ : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    IsApproxIndistinguishable ε δ (gaussianMatrixMeasure M₁ σ) (gaussianMatrixMeasure M₂ σ) ↔
      (M₁ = M₂ ∧ 0 ≤ δ) ∨
        (M₁ ≠ M₂ ∧ analyticGaussianLHS (Matrix.matrixFrobNorm (M₁ - M₂)) ε σ ≤ δ) := by
  have heq_vec : IsApproxIndistinguishable ε δ
      (gaussianMatrixMeasure M₁ σ) (gaussianMatrixMeasure M₂ σ) ↔
      IsApproxIndistinguishable ε δ
        (gaussianVecMeasure (WithLp.toLp 2 fun p : Fin d × Fin d ↦ M₁ p.1 p.2) σ)
        (gaussianVecMeasure (WithLp.toLp 2 fun p : Fin d × Fin d ↦ M₂ p.1 p.2) σ) := by
    constructor
    · intro hind
      have hm := hind.map (measurable_toLp_matrix d)
      rw [gaussianMatrixMeasure_def, gaussianMatrixMeasure_def,
        Measure.map_map (measurable_toLp_matrix d) (measurable_ofLp_matrix d),
        Measure.map_map (measurable_toLp_matrix d) (measurable_ofLp_matrix d)] at hm
      have hid : ((fun M : Matrix (Fin d) (Fin d) ℝ ↦
            WithLp.toLp 2 fun p : Fin d × Fin d ↦ M p.1 p.2) ∘
          (fun x : EuclideanSpace ℝ (Fin d × Fin d) ↦
            Matrix.of fun i j ↦ x (i, j))) = id := by
        ext x p
        rfl
      rwa [hid, Measure.map_id, Measure.map_id] at hm
    · intro hind
      rw [gaussianMatrixMeasure_def, gaussianMatrixMeasure_def]
      exact hind.map (measurable_ofLp_matrix d)
  have hmean_eq : ((WithLp.toLp 2 fun p : Fin d × Fin d ↦ M₁ p.1 p.2) =
      (WithLp.toLp 2 fun p : Fin d × Fin d ↦ M₂ p.1 p.2)) ↔ M₁ = M₂ := by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
    ext i j
    exact congrFun (congrArg WithLp.ofLp h) (i, j)
  rw [heq_vec, isApproxIndistinguishable_gaussianVecMeasure_iff hσ hε]
  simp only [ne_eq, hmean_eq, norm_toLp_matrix_sub]

/-- `(ε, δ)`-Differential Privacy of the matrix Analytic Gaussian mechanism on
`Matrix (Fin d) (Fin d) ℝ`. -/
theorem isDifferentiallyPrivate_gaussianMatrix {Z : Type*} {n d : ℕ}
    {q : (Fin n → Z) → Matrix (Fin d) (Fin d) ℝ} {Δ₂ ε δ σ : ℝ}
    (hq : ∀ D D' : Fin n → Z, AdjacentDatasets D D' →
      Matrix.matrixFrobNorm (q D - q D') ≤ Δ₂)
    (hε : 0 ≤ ε) (hsat : SatisfiesAnalyticGaussian Δ₂ ε δ σ) :
    IsApproxDPMechanism (fun D ↦ gaussianMatrixMeasure (q D) σ) ε δ := by
  rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff]
  intro D D' hadj
  exact isApproxIndistinguishable_gaussianMatrixMeasure (hq D D' hadj) hε hsat

/-- Exact `(ε, δ)`-Differential Privacy equivalence for the matrix Analytic Gaussian mechanism
when Frobenius sensitivity `Δ₂ > 0` is attained on `(D₀, D₀')`. -/
theorem isDifferentiallyPrivate_gaussianMatrix_iff {Z : Type*} {n d : ℕ}
    {q : (Fin n → Z) → Matrix (Fin d) (Fin d) ℝ} {Δ₂ ε δ σ : ℝ}
    (hΔ : 0 < Δ₂) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hq : ∀ D D' : Fin n → Z, AdjacentDatasets D D' →
      Matrix.matrixFrobNorm (q D - q D') ≤ Δ₂)
    {D₀ D₀' : Fin n → Z} (hadj₀ : AdjacentDatasets D₀ D₀')
    (htight : Matrix.matrixFrobNorm (q D₀ - q D₀') = Δ₂) :
    IsApproxDPMechanism (fun D ↦ gaussianMatrixMeasure (q D) σ) ε δ ↔
      SatisfiesAnalyticGaussian Δ₂ ε δ σ := by
  constructor
  · intro hdp
    rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff] at hdp
    have hind := hdp D₀ D₀' hadj₀
    have hne : q D₀ ≠ q D₀' := by
      intro heq
      rw [heq, sub_self, Matrix.matrixFrobNorm_zero] at htight
      linarith
    rcases (isApproxIndistinguishable_gaussianMatrixMeasure_iff hσ hε).mp hind with
      ⟨heq, _⟩ | ⟨_, hlhs⟩
    · exact absurd heq hne
    · rw [htight] at hlhs
      exact (satisfiesAnalyticGaussian_iff Δ₂ ε δ σ).mpr ⟨hσ, hΔ, hlhs⟩
  · intro hsat
    exact isDifferentiallyPrivate_gaussianMatrix hq hε hsat

/-- Isotropic coordinate-vector Gaussian measure `𝒩(μ, σ² I)` on `Fin m → ℝ`. -/
noncomputable def gaussianPiMeasure {m : ℕ} (μ : Fin m → ℝ) (σ : ℝ) :
    Measure (Fin m → ℝ) :=
  (gaussianVecMeasure (WithLp.toLp 2 μ) σ).map WithLp.ofLp

lemma gaussianPiMeasure_def {m : ℕ} (μ : Fin m → ℝ) (σ : ℝ) :
    gaussianPiMeasure μ σ = (gaussianVecMeasure (WithLp.toLp 2 μ) σ).map WithLp.ofLp := by
  rfl

instance isProbabilityMeasure_gaussianPiMeasure {m : ℕ} (μ : Fin m → ℝ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianPiMeasure μ σ) := by
  have _ : AEMeasurable (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → Fin m → ℝ)
      (gaussianVecMeasure (WithLp.toLp 2 μ) σ) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).measurable.aemeasurable
  rw [gaussianPiMeasure_def]
  infer_instance

private lemma norm_toLp_pi_sub {m : ℕ} (μ₁ μ₂ : Fin m → ℝ) :
    ‖WithLp.toLp 2 μ₁ - WithLp.toLp 2 μ₂‖ =
      Real.sqrt (∑ j : Fin m, (μ₁ j - μ₂ j) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Coordinate-vector Analytic Gaussian Mechanism indistinguishability under `ℓ₂` bound
`√(∑ j, (μ₁ j - μ₂ j)²) ≤ Δ₂`. -/
theorem isApproxIndistinguishable_gaussianPiMeasure {m : ℕ}
    {μ₁ μ₂ : Fin m → ℝ} {Δ₂ ε δ σ : ℝ}
    (hμ : Real.sqrt (∑ j : Fin m, (μ₁ j - μ₂ j) ^ 2) ≤ Δ₂) (hε : 0 ≤ ε)
    (hsat : SatisfiesAnalyticGaussian Δ₂ ε δ σ) :
    IsApproxIndistinguishable ε δ (gaussianPiMeasure μ₁ σ) (gaussianPiMeasure μ₂ σ) := by
  rw [gaussianPiMeasure_def, gaussianPiMeasure_def]
  refine IsApproxIndistinguishable.map ?_
    (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).measurable
  refine isApproxIndistinguishable_gaussianVecMeasure ?_ hε hsat
  rwa [norm_toLp_pi_sub]

/-- Full necessity and sufficiency of Balle–Wang's Equation `\eqref{sigma}` for isotropic
coordinate-vector Gaussian distributions `𝒩(μ₁, σ² I)` and `𝒩(μ₂, σ² I)` on `Fin m → ℝ`. -/
theorem isApproxIndistinguishable_gaussianPiMeasure_iff {m : ℕ}
    {μ₁ μ₂ : Fin m → ℝ} {ε δ σ : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    IsApproxIndistinguishable ε δ (gaussianPiMeasure μ₁ σ) (gaussianPiMeasure μ₂ σ) ↔
      (μ₁ = μ₂ ∧ 0 ≤ δ) ∨
        (μ₁ ≠ μ₂ ∧ analyticGaussianLHS (Real.sqrt (∑ j : Fin m, (μ₁ j - μ₂ j) ^ 2)) ε σ ≤ δ) := by
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable
  have hofLp_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → Fin m → ℝ) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).measurable
  have heq_vec : IsApproxIndistinguishable ε δ
      (gaussianPiMeasure μ₁ σ) (gaussianPiMeasure μ₂ σ) ↔
      IsApproxIndistinguishable ε δ
        (gaussianVecMeasure (WithLp.toLp 2 μ₁) σ)
        (gaussianVecMeasure (WithLp.toLp 2 μ₂) σ) := by
    constructor
    · intro hind
      have hm := hind.map htoLp_meas
      rw [gaussianPiMeasure_def, gaussianPiMeasure_def,
        Measure.map_map htoLp_meas hofLp_meas,
        Measure.map_map htoLp_meas hofLp_meas] at hm
      have hid : ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
          (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → Fin m → ℝ)) = id := by
        ext x j
        rfl
      rwa [hid, Measure.map_id, Measure.map_id] at hm
    · intro hind
      rw [gaussianPiMeasure_def, gaussianPiMeasure_def]
      exact hind.map hofLp_meas
  have hmean_eq : (WithLp.toLp 2 μ₁ : EuclideanSpace ℝ (Fin m)) = WithLp.toLp 2 μ₂ ↔ μ₁ = μ₂ :=
    ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by subst h; rfl⟩
  rw [heq_vec, isApproxIndistinguishable_gaussianVecMeasure_iff hσ hε]
  simp only [ne_eq, hmean_eq, norm_toLp_pi_sub]

/-- `(ε, δ)`-Differential Privacy of the vector Analytic Gaussian mechanism on
`(Fin n → Z) → (Fin m → ℝ)`. -/
theorem isDifferentiallyPrivate_analyticGaussianPi {Z : Type*} {n m : ℕ}
    {q : (Fin n → Z) → (Fin m → ℝ)} {Δ₂ ε δ σ : ℝ}
    (hq : HasL2Sensitivity q Δ₂) (hε : 0 ≤ ε)
    (hsat : SatisfiesAnalyticGaussian Δ₂ ε δ σ) :
    IsApproxDPMechanism (fun D ↦ gaussianPiMeasure (q D) σ) ε δ := by
  rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff]
  intro D D' hadj
  exact isApproxIndistinguishable_gaussianPiMeasure
    ((hasL2Sensitivity_iff q Δ₂).mp hq D D' hadj) hε hsat

/-- Exact `(ε, δ)`-Differential Privacy equivalence for the coordinate-vector Analytic Gaussian
mechanism on `(Fin n → Z) → (Fin m → ℝ)` when `ℓ₂`-sensitivity `Δ₂ > 0` is attained on
`(D₀, D₀')`. -/
theorem isDifferentiallyPrivate_analyticGaussianPi_iff {Z : Type*} {n m : ℕ}
    {q : (Fin n → Z) → (Fin m → ℝ)} {Δ₂ ε δ σ : ℝ}
    (hΔ : 0 < Δ₂) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hq : HasL2Sensitivity q Δ₂)
    {D₀ D₀' : Fin n → Z} (hadj₀ : AdjacentDatasets D₀ D₀')
    (htight : Real.sqrt (∑ j : Fin m, (q D₀ j - q D₀' j) ^ 2) = Δ₂) :
    IsApproxDPMechanism (fun D ↦ gaussianPiMeasure (q D) σ) ε δ ↔
      SatisfiesAnalyticGaussian Δ₂ ε δ σ := by
  constructor
  · intro hdp
    rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff] at hdp
    have hind := hdp D₀ D₀' hadj₀
    have hne : q D₀ ≠ q D₀' := by
      intro heq
      rw [heq] at htight
      simp at htight
      linarith
    rcases (isApproxIndistinguishable_gaussianPiMeasure_iff hσ hε).mp hind with
      ⟨heq, _⟩ | ⟨_, hlhs⟩
    · exact absurd heq hne
    · rw [htight] at hlhs
      exact (satisfiesAnalyticGaussian_iff Δ₂ ε δ σ).mpr ⟨hσ, hΔ, hlhs⟩
  · intro hsat
    exact isDifferentiallyPrivate_analyticGaussianPi hq hε hsat

end AnalyticGaussianVec

end

end Papers.arxiv_2409_19060
