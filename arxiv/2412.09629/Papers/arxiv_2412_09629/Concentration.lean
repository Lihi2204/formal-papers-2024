module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanghui Chen, Zheng Wang, Hongxin Lin,
   Pengguang Du, Yongming Huang, "Online Adaptive Real-Time Beamforming Design for Dynamic
   Environments in Cell-Free Systems", arXiv:2412.09629 (v1), https://arxiv.org/abs/2412.09629.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09629.Symmetrization
import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Finite-Sample McDiarmid Concentration for G-MMD

Formalizes Lemma 2 (Appendix A; Theorem 29 of Gretton et al. 2012) of Chen et al.,
*Online Adaptive Real-Time Beamforming Design for Dynamic Environments in Cell-Free Systems*
(`arXiv:2412.09629v1`).

Building on the Hilbert-space Rademacher symmetrization bound in
`Papers.arxiv_2412_09629.Symmetrization` and coordinatewise bounded differences from
`PaperLib.Probability.Concentration.BoundedDifferences`, this module establishes McDiarmid's
exponential concentration inequality on `(Fin T × Fin D) ⊕ Fin D` for the empirical G-MMD
distance between the `κ`-weighted source mixture `\hat{\overline{T_{in}}}` and target sample
`\hat{T_{in}}`.

## Main declarations

* `Papers.arxiv_2412_09629.empiricalMixtureGmmdDist`: empirical G-MMD distance between the
  `κ`-weighted empirical source mixture and the empirical target sample.
* `Papers.arxiv_2412_09629.expectedSqrtKernelTrace`: channel-averaged expected square-root
  kernel trace `C⁻¹ ∑_c 𝔼[√(∑_{d=1}^D k_c(π_c(x_d), π_c(x_d)))]`.
* `Papers.arxiv_2412_09629.jointSampleMeasure`: joint product probability measure over
  `T` source samples of size `D` and one target sample of size `D`.
* `Papers.arxiv_2412_09629.unflattenSource`, `Papers.arxiv_2412_09629.unflattenTarget`:
  coordinate projections separating source and target samples from the joint product space.
* `Papers.arxiv_2412_09629.gmmdDist_concentration_bound`: finite-sample G-MMD concentration
  inequality (Lemma 2, general kernel diagonal bound `K`).
* `Papers.arxiv_2412_09629.gmmdDist_concentration_bound_half`: normalized specialization `K = 1/2`
  matching Appendix A, Lemma 2 with exact constant `2 * √(log (2 / δ) / (2 * D))`.

## Source correspondence

* `Manuscript.tex`: Appendix A, Lemma 2.
-/

public section

namespace Papers.arxiv_2412_09629

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace BigOperators

section Lemma2Concentration

variable {G Xc : Type*}

/-- Empirical G-MMD distance between the `κ`-weighted empirical source mixture
`∑_{t=1}^T κ_t \hat{S}_{tr}^t` and the empirical target sample `\hat{T}_{in}` across `C`
channels. -/
noncomputable def empiricalMixtureGmmdDist {T C D : ℕ}
    {k : Fin C → Xc → Xc → ℝ} (hk : ∀ c, Matrix.PosSemidef (k c))
    (π : Fin C → G → Xc) (κ : Fin T → ℝ)
    (xs : Fin T → Fin D → G) (ys : Fin D → G) : ℝ :=
  (C : ℝ)⁻¹ * ∑ c : Fin C,
    ‖(∑ t : Fin T, κ t • empiricalMeanEmbedding (hk c) (fun d ↦ π c (xs t d))) -
      empiricalMeanEmbedding (hk c) (fun d ↦ π c (ys d))‖

theorem empiricalMixtureGmmdDist_def {T C D : ℕ}
    {k : Fin C → Xc → Xc → ℝ} (hk : ∀ c, Matrix.PosSemidef (k c))
    (π : Fin C → G → Xc) (κ : Fin T → ℝ)
    (xs : Fin T → Fin D → G) (ys : Fin D → G) :
    empiricalMixtureGmmdDist hk π κ xs ys =
      (C : ℝ)⁻¹ * ∑ c : Fin C,
        ‖(∑ t : Fin T, κ t • empiricalMeanEmbedding (hk c) (fun d ↦ π c (xs t d))) -
          empiricalMeanEmbedding (hk c) (fun d ↦ π c (ys d))‖ := by
  rfl

/-- Channel-averaged expected square-root kernel trace
`C⁻¹ ∑_{c=1}^C 𝔼_{x ∼ ν^D}[√(∑_{d=1}^D k_c(π_c(x_d), π_c(x_d)))]` appearing in Appendix A,
Lemma 2. -/
noncomputable def expectedSqrtKernelTrace [MeasurableSpace G] {C : ℕ}
    (k : Fin C → Xc → Xc → ℝ) (π : Fin C → G → Xc)
    (ν : Measure G) (D : ℕ) : ℝ :=
  (C : ℝ)⁻¹ * ∑ c : Fin C,
    ∫ xs : Fin D → G, Real.sqrt (∑ d : Fin D, k c (π c (xs d)) (π c (xs d)))
      ∂(Measure.pi fun _ : Fin D ↦ ν)

theorem expectedSqrtKernelTrace_def [MeasurableSpace G] {C : ℕ}
    (k : Fin C → Xc → Xc → ℝ) (π : Fin C → G → Xc)
    (ν : Measure G) (D : ℕ) :
    expectedSqrtKernelTrace k π ν D =
      (C : ℝ)⁻¹ * ∑ c : Fin C,
        ∫ xs : Fin D → G, Real.sqrt (∑ d : Fin D, k c (π c (xs d)) (π c (xs d)))
          ∂(Measure.pi fun _ : Fin D ↦ ν) := by
  rfl

/-- Joint product probability measure over `T` i.i.d. source samples `x^{(t)} ∈ G^D` and one
i.i.d. target sample `y ∈ G^D`, indexed by `(Fin T × Fin D) ⊕ Fin D`. -/
noncomputable def jointSampleMeasure [MeasurableSpace G] {T : ℕ}
    (S_tr : Fin T → Measure G) (T_in : Measure G) (D : ℕ) :
    Measure (((Fin T × Fin D) ⊕ Fin D) → G) :=
  Measure.pi (Sum.elim (fun p : Fin T × Fin D ↦ S_tr p.1) (fun _ : Fin D ↦ T_in))

theorem jointSampleMeasure_def [MeasurableSpace G] {T : ℕ}
    (S_tr : Fin T → Measure G) (T_in : Measure G) (D : ℕ) :
    jointSampleMeasure S_tr T_in D =
      Measure.pi (Sum.elim (fun p : Fin T × Fin D ↦ S_tr p.1) (fun _ : Fin D ↦ T_in)) := by
  rfl

/-- Extract the `T` source samples `x^{(t)} ∈ G^D` from a joint sample configuration. -/
def unflattenSource {T D : ℕ} (ω : ((Fin T × Fin D) ⊕ Fin D) → G) :
    Fin T → Fin D → G :=
  fun t d ↦ ω (Sum.inl (t, d))

theorem unflattenSource_def {T D : ℕ} (ω : ((Fin T × Fin D) ⊕ Fin D) → G) :
    unflattenSource ω = fun t d ↦ ω (Sum.inl (t, d)) := by
  rfl

/-- Extract the target sample `y ∈ G^D` from a joint sample configuration. -/
def unflattenTarget {T D : ℕ} (ω : ((Fin T × Fin D) ⊕ Fin D) → G) :
    Fin D → G :=
  fun d ↦ ω (Sum.inr d)

theorem unflattenTarget_def {T D : ℕ} (ω : ((Fin T × Fin D) ⊕ Fin D) → G) :
    unflattenTarget ω = fun d ↦ ω (Sum.inr d) := by
  rfl

private noncomputable def jointDiscrepancy {T C D : ℕ}
    {k : Fin C → Xc → Xc → ℝ} (hk : ∀ c, Matrix.PosSemidef (k c))
    (π : Fin C → G → Xc) (κ : Fin T → ℝ)
    (ω : ((Fin T × Fin D) ⊕ Fin D) → G) : ℝ :=
  empiricalMixtureGmmdDist hk π κ (unflattenSource ω) (unflattenTarget ω)

private lemma hasBoundedDifferences_jointDiscrepancy {T C D : ℕ}
    {k : Fin C → Xc → Xc → ℝ} (hk : ∀ c, Matrix.PosSemidef (k c))
    (π : Fin C → G → Xc) {κ : Fin T → ℝ} (hκ0 : ∀ t, 0 ≤ κ t)
    {K : ℝ} (hk_bdd : ∀ c u, k c u u ≤ K) :
    HasBoundedDifferences (jointDiscrepancy (D := D) hk π κ)
      (Sum.elim (fun p : Fin T × Fin D ↦ (2 * Real.sqrt K * κ p.1) / (D : ℝ))
        (fun _ : Fin D ↦ (2 * Real.sqrt K) / (D : ℝ))) := by
  refine hasBoundedDifferences_iff.mpr fun idx ω ω' hω ↦ ?_
  have hfeat_diff : ∀ (c : Fin C) (u u' : Xc),
      ‖(hk c).kolmogorovFeature u - (hk c).kolmogorovFeature u'‖ ≤ 2 * Real.sqrt K := by
    intro c u u'
    have hu : ‖(hk c).kolmogorovFeature u‖ ≤ Real.sqrt K :=
      Real.le_sqrt_of_sq_le (by simpa using hk_bdd c u)
    have hu' : ‖(hk c).kolmogorovFeature u'‖ ≤ Real.sqrt K :=
      Real.le_sqrt_of_sq_le (by simpa using hk_bdd c u')
    linarith [norm_sub_le ((hk c).kolmogorovFeature u) ((hk c).kolmogorovFeature u')]
  have havg_bound : ∀ {r : ℝ} (hr : 0 ≤ r) (a : Fin C → ℝ),
      (∀ c, |a c| ≤ r) → (C : ℝ)⁻¹ * |∑ c : Fin C, a c| ≤ r := fun {r} hr a ha ↦ by
    rcases Nat.eq_zero_or_pos C with rfl | hC
    · simpa using hr
    · calc
        (C : ℝ)⁻¹ * |∑ c : Fin C, a c|
            ≤ (C : ℝ)⁻¹ * ∑ c : Fin C, |a c| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (inv_nonneg.mpr (Nat.cast_nonneg C))
        _ ≤ (C : ℝ)⁻¹ * ∑ _c : Fin C, r :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ha c)
                (inv_nonneg.mpr (Nat.cast_nonneg C))
        _ = r := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hC.ne') _
  rcases idx with ⟨t₀, d₀⟩ | d₀
  · simp only [Sum.elim_inl, jointDiscrepancy, empiricalMixtureGmmdDist_def,
      ← mul_sub, ← Finset.sum_sub_distrib]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg C))]
    refine havg_bound
      (div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg K)) (hκ0 t₀))
        (Nat.cast_nonneg D)) _ fun c ↦ ?_
    have hyt : unflattenTarget ω = unflattenTarget ω' := by
      funext d
      exact hω (Sum.inr d) (by simp)
    rw [hyt]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have hsub_eq :
        ((∑ t : Fin T, κ t • empiricalMeanEmbedding (hk c)
            (fun d ↦ π c (unflattenSource ω t d))) -
          empiricalMeanEmbedding (hk c) (fun d ↦ π c (unflattenTarget ω' d))) -
        ((∑ t : Fin T, κ t • empiricalMeanEmbedding (hk c)
            (fun d ↦ π c (unflattenSource ω' t d))) -
          empiricalMeanEmbedding (hk c) (fun d ↦ π c (unflattenTarget ω' d))) =
          (κ t₀ * (D : ℝ)⁻¹) •
            ((hk c).kolmogorovFeature (π c (ω (Sum.inl (t₀, d₀)))) -
             (hk c).kolmogorovFeature (π c (ω' (Sum.inl (t₀, d₀))))) := by
      rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      have hterm : ∀ t : Fin T,
          κ t • empiricalMeanEmbedding (hk c) (fun d ↦ π c (unflattenSource ω t d)) -
          κ t • empiricalMeanEmbedding (hk c) (fun d ↦ π c (unflattenSource ω' t d)) =
            if t = t₀ then
              (κ t₀ * (D : ℝ)⁻¹) •
                ((hk c).kolmogorovFeature (π c (ω (Sum.inl (t₀, d₀)))) -
                 (hk c).kolmogorovFeature (π c (ω' (Sum.inl (t₀, d₀)))))
            else 0 := fun t ↦ by
        by_cases ht : t = t₀
        · subst ht
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← smul_sub,
            empiricalMeanEmbedding_def, empiricalMeanEmbedding_def,
            ← smul_sub, ← Finset.sum_sub_distrib, smul_smul]
          congr 1
          refine (Finset.sum_eq_single d₀ (fun d _ hd ↦ ?_)
            (fun h ↦ absurd (Finset.mem_univ d₀) h)).trans ?_
          · have hsame : ω (Sum.inl (t, d)) = ω' (Sum.inl (t, d)) :=
              hω (Sum.inl (t, d)) (by simp [hd])
            simp [unflattenSource, hsame]
          · simp [unflattenSource]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
          have hsame : unflattenSource ω t = unflattenSource ω' t := by
            funext d
            exact hω (Sum.inl (t, d)) (by simp [ht])
          simp [hsame]
      simp_rw [hterm]
      simp
    rw [hsub_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hκ0 t₀) (inv_nonneg.mpr (Nat.cast_nonneg D)))]
    calc
      κ t₀ * (D : ℝ)⁻¹ *
          ‖(hk c).kolmogorovFeature (π c (ω (Sum.inl (t₀, d₀)))) -
           (hk c).kolmogorovFeature (π c (ω' (Sum.inl (t₀, d₀))))‖
          ≤ κ t₀ * (D : ℝ)⁻¹ * (2 * Real.sqrt K) :=
            mul_le_mul_of_nonneg_left (hfeat_diff c _ _)
              (mul_nonneg (hκ0 t₀) (inv_nonneg.mpr (Nat.cast_nonneg D)))
      _ = (2 * Real.sqrt K * κ t₀) / (D : ℝ) := by ring
  · simp only [Sum.elim_inr, jointDiscrepancy, empiricalMixtureGmmdDist_def,
      ← mul_sub, ← Finset.sum_sub_distrib]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg C))]
    refine havg_bound
      (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg K)) (Nat.cast_nonneg D)) _ fun c ↦ ?_
    have hxs : unflattenSource ω = unflattenSource ω' := by
      funext t d
      exact hω (Sum.inl (t, d)) (by simp)
    rw [hxs]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have hsub_eq :
        ((∑ t : Fin T, κ t • empiricalMeanEmbedding (hk c)
            (fun d ↦ π c (unflattenSource ω' t d))) -
          empiricalMeanEmbedding (hk c) (fun d ↦ π c (unflattenTarget ω d))) -
        ((∑ t : Fin T, κ t • empiricalMeanEmbedding (hk c)
            (fun d ↦ π c (unflattenSource ω' t d))) -
          empiricalMeanEmbedding (hk c) (fun d ↦ π c (unflattenTarget ω' d))) =
          (D : ℝ)⁻¹ •
            ((hk c).kolmogorovFeature (π c (ω' (Sum.inr d₀))) -
             (hk c).kolmogorovFeature (π c (ω (Sum.inr d₀)))) := by
      rw [sub_sub_sub_cancel_left, empiricalMeanEmbedding_def, empiricalMeanEmbedding_def,
        ← smul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine (Finset.sum_eq_single d₀ (fun d _ hd ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ d₀) h)).trans ?_
      · have hsame : ω (Sum.inr d) = ω' (Sum.inr d) := hω (Sum.inr d) (by simp [hd])
        simp [unflattenTarget, hsame]
      · simp [unflattenTarget]
    rw [hsub_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg D))]
    calc
      (D : ℝ)⁻¹ *
          ‖(hk c).kolmogorovFeature (π c (ω' (Sum.inr d₀))) -
           (hk c).kolmogorovFeature (π c (ω (Sum.inr d₀)))‖
          ≤ (D : ℝ)⁻¹ * (2 * Real.sqrt K) :=
            mul_le_mul_of_nonneg_left (hfeat_diff c _ _)
              (inv_nonneg.mpr (Nat.cast_nonneg D))
      _ = (2 * Real.sqrt K) / (D : ℝ) := by ring

private lemma sum_sq_bddDiff_le {T D : ℕ} (hD : 0 < D)
    {κ : Fin T → ℝ} (hκ0 : ∀ t, 0 ≤ κ t) (hκ1 : ∑ t : Fin T, κ t = 1)
    {K : ℝ} (hK : 0 ≤ K) :
    (∑ idx : (Fin T × Fin D) ⊕ Fin D,
      (Sum.elim (fun p : Fin T × Fin D ↦ (2 * Real.sqrt K * κ p.1) / (D : ℝ))
        (fun _ : Fin D ↦ (2 * Real.sqrt K) / (D : ℝ)) idx) ^ 2) ≤
      8 * K / (D : ℝ) := by
  have hsum_sq : ∑ t : Fin T, κ t ^ 2 ≤ 1 := by
    calc
      ∑ t : Fin T, κ t ^ 2 ≤ (∑ t : Fin T, κ t) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun t _ ↦ hκ0 t
      _ = 1 := by rw [hκ1, one_pow]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hterm : ∀ t : Fin T,
      (D : ℝ) * ((2 * Real.sqrt K * κ t) / (D : ℝ)) ^ 2 =
        (4 * K / (D : ℝ)) * κ t ^ 2 := fun t ↦ by
    rw [div_pow, mul_pow, mul_pow, hsq]
    field_simp [hDne]
    ring
  have htarget : (D : ℝ) * ((2 * Real.sqrt K) / (D : ℝ)) ^ 2 = 4 * K / (D : ℝ) := by
    rw [div_pow, mul_pow, hsq]
    field_simp [hDne]
    ring
  simp_rw [hterm, htarget, ← Finset.mul_sum]
  calc
    (4 * K / (D : ℝ)) * (∑ t : Fin T, κ t ^ 2) + 4 * K / (D : ℝ)
        = (4 * K / (D : ℝ)) * ((∑ t : Fin T, κ t ^ 2) + 1) := by ring
    _ ≤ (4 * K / (D : ℝ)) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (div_nonneg (mul_nonneg zero_le_four hK) (Nat.cast_nonneg D))
    _ = 8 * K / (D : ℝ) := by ring

private lemma measurable_jointDiscrepancy [MeasurableSpace G] [MeasurableSpace Xc] {T C D : ℕ}
    {k : Fin C → Xc → Xc → ℝ} (hk : ∀ c, Matrix.PosSemidef (k c))
    (hk_meas : ∀ c, Measurable (Function.uncurry (k c)))
    (π : Fin C → G → Xc) (hπ : ∀ c, Measurable (π c)) (κ : Fin T → ℝ) :
    Measurable (jointDiscrepancy (D := D) hk π κ) := by
  have heq_outer : (jointDiscrepancy (D := D) hk π κ) = fun ω ↦
      (C : ℝ)⁻¹ * ∑ c : Fin C,
        Real.sqrt
          ((∑ t₁ : Fin T, ∑ t₂ : Fin T,
              κ t₁ * κ t₂ * ((D : ℝ)⁻¹ ^ 2 * ∑ d₁ : Fin D, ∑ d₂ : Fin D,
                k c (π c (unflattenSource ω t₁ d₁)) (π c (unflattenSource ω t₂ d₂)))) -
           2 * (∑ t : Fin T,
              κ t * ((D : ℝ)⁻¹ ^ 2 * ∑ d₁ : Fin D, ∑ d₂ : Fin D,
                k c (π c (unflattenSource ω t d₁)) (π c (unflattenTarget ω d₂)))) +
           (D : ℝ)⁻¹ ^ 2 * (∑ d₁ : Fin D, ∑ d₂ : Fin D,
             k c (π c (unflattenTarget ω d₁)) (π c (unflattenTarget ω d₂)))) := by
    ext ω
    rw [jointDiscrepancy, empiricalMixtureGmmdDist_def]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact norm_mixture_empirical_sub_eq (hk c) κ
      (fun t d ↦ π c (unflattenSource ω t d)) (fun d ↦ π c (unflattenTarget ω d))
  rw [heq_outer]
  refine (Finset.measurable_sum Finset.univ fun c _ ↦ ?_).const_mul _
  have hk_ss : ∀ (t₁ t₂ : Fin T) (d₁ d₂ : Fin D), Measurable
      (fun ω : ((Fin T × Fin D) ⊕ Fin D) → G ↦
        k c (π c (unflattenSource ω t₁ d₁)) (π c (unflattenSource ω t₂ d₂))) := fun t₁ t₂ d₁ d₂ ↦
    (hk_meas c).comp (Measurable.prodMk
      ((hπ c).comp (measurable_pi_apply (Sum.inl (t₁, d₁))))
      ((hπ c).comp (measurable_pi_apply (Sum.inl (t₂, d₂)))))
  have hk_st : ∀ (t : Fin T) (d₁ d₂ : Fin D), Measurable
      (fun ω : ((Fin T × Fin D) ⊕ Fin D) → G ↦
        k c (π c (unflattenSource ω t d₁)) (π c (unflattenTarget ω d₂))) := fun t d₁ d₂ ↦
    (hk_meas c).comp (Measurable.prodMk
      ((hπ c).comp (measurable_pi_apply (Sum.inl (t, d₁))))
      ((hπ c).comp (measurable_pi_apply (Sum.inr d₂))))
  have hk_tt : ∀ (d₁ d₂ : Fin D), Measurable
      (fun ω : ((Fin T × Fin D) ⊕ Fin D) → G ↦
        k c (π c (unflattenTarget ω d₁)) (π c (unflattenTarget ω d₂))) := fun d₁ d₂ ↦
    (hk_meas c).comp (Measurable.prodMk
      ((hπ c).comp (measurable_pi_apply (Sum.inr d₁)))
      ((hπ c).comp (measurable_pi_apply (Sum.inr d₂))))
  refine (((Finset.measurable_sum Finset.univ fun t₁ _ ↦
      Finset.measurable_sum Finset.univ fun t₂ _ ↦
        ((Finset.measurable_sum Finset.univ fun d₁ _ ↦
          Finset.measurable_sum Finset.univ fun d₂ _ ↦
            hk_ss t₁ t₂ d₁ d₂).const_mul _).const_mul _).sub
    ((Finset.measurable_sum Finset.univ fun t _ ↦
      ((Finset.measurable_sum Finset.univ fun d₁ _ ↦
        Finset.measurable_sum Finset.univ fun d₂ _ ↦
          hk_st t d₁ d₂).const_mul _).const_mul _).const_mul _)).add
    ((Finset.measurable_sum Finset.univ fun d₁ _ ↦
      Finset.measurable_sum Finset.univ fun d₂ _ ↦
        hk_tt d₁ d₂).const_mul _)).sqrt

private lemma isProbabilityMeasure_joint [MeasurableSpace G] {T D : ℕ}
    (S_tr : Fin T → Measure G) [∀ t, IsProbabilityMeasure (S_tr t)]
    (T_in : Measure G) [IsProbabilityMeasure T_in] :
    ∀ idx : (Fin T × Fin D) ⊕ Fin D,
      IsProbabilityMeasure (Sum.elim (fun p : Fin T × Fin D ↦ S_tr p.1) (fun _ : Fin D ↦ T_in) idx)
  | Sum.inl p => inferInstanceAs (IsProbabilityMeasure (S_tr p.1))
  | Sum.inr _ => inferInstanceAs (IsProbabilityMeasure T_in)

private lemma isProbabilityMeasure_jointSampleMeasure [MeasurableSpace G] {T : ℕ}
    (S_tr : Fin T → Measure G) [∀ t, IsProbabilityMeasure (S_tr t)]
    (T_in : Measure G) [IsProbabilityMeasure T_in] (D : ℕ) :
    IsProbabilityMeasure (jointSampleMeasure S_tr T_in D) := by
  have := isProbabilityMeasure_joint (D := D) S_tr T_in
  exact Measure.pi.instIsProbabilityMeasure _

private lemma map_jointSampleMeasure_proj [MeasurableSpace G] [MeasurableSpace Xc] {T D : ℕ}
    (S_tr : Fin T → Measure G) [∀ t, IsProbabilityMeasure (S_tr t)]
    (T_in : Measure G) [IsProbabilityMeasure T_in]
    (πc : G → Xc) (hπc : Measurable πc)
    {ν : Measure G} [IsProbabilityMeasure ν] (emb : Fin D ↪ (Fin T × Fin D) ⊕ Fin D)
    (hmarg : ∀ d : Fin D,
      Sum.elim (fun p : Fin T × Fin D ↦ S_tr p.1) (fun _ : Fin D ↦ T_in) (emb d) = ν) :
    (jointSampleMeasure S_tr T_in D).map (fun ω (d : Fin D) ↦ πc (ω (emb d))) =
      Measure.pi (fun _ : Fin D ↦ ν.map πc) := by
  have := isProbabilityMeasure_joint (D := D) S_tr T_in
  let proj : (((Fin T × Fin D) ⊕ Fin D) → G) → (Fin D → G) := fun ω d ↦ ω (emb d)
  have hproj_mp : MeasurePreserving proj (jointSampleMeasure S_tr T_in D)
      (Measure.pi fun _ : Fin D ↦ ν) := by
    have heq : (fun d : Fin D ↦ Sum.elim (fun p : Fin T × Fin D ↦ S_tr p.1)
        (fun _ : Fin D ↦ T_in) (emb d)) = fun _ : Fin D ↦ ν := funext hmarg
    have hmp0 := TauCeti.measurePreserving_pi_comp_embedding
      (Sum.elim (fun p : Fin T × Fin D ↦ S_tr p.1) (fun _ : Fin D ↦ T_in)) emb
    rw [heq] at hmp0
    exact hmp0
  have hpi_map :
      (Measure.pi (fun _ : Fin D ↦ ν)).map (fun (xs : Fin D → G) (d : Fin D) ↦ πc (xs d)) =
        Measure.pi (fun _ : Fin D ↦ ν.map πc) :=
    Measure.pi_map_pi (f := fun _ : Fin D ↦ πc) fun _ ↦ hπc.aemeasurable
  have heval_meas : Measurable (fun (xs : Fin D → G) (d : Fin D) ↦ πc (xs d)) :=
    Measurable.of_eval fun d ↦ hπc.comp (measurable_pi_apply d)
  have hmap_assoc :
      (jointSampleMeasure S_tr T_in D).map ((fun (xs : Fin D → G) (d : Fin D) ↦ πc (xs d)) ∘ proj) =
        ((jointSampleMeasure S_tr T_in D).map proj).map
          (fun (xs : Fin D → G) (d : Fin D) ↦ πc (xs d)) :=
    (Measure.map_map heval_meas hproj_mp.measurable).symm
  have hcomp : (fun ω (d : Fin D) ↦ πc (ω (emb d))) =
      (fun (xs : Fin D → G) (d : Fin D) ↦ πc (xs d)) ∘ proj := rfl
  rw [hcomp, hmap_assoc, hproj_mp.map_eq, hpi_map]

private lemma integral_jointDiscrepancy_bound [MeasurableSpace G] [MeasurableSpace Xc]
    {T C D : ℕ} (hD : 0 < D)
    {k : Fin C → Xc → Xc → ℝ} (hk : ∀ c, Matrix.PosSemidef (k c))
    (hk_meas : ∀ c, Measurable (Function.uncurry (k c)))
    (π : Fin C → G → Xc) (hπ : ∀ c, Measurable (π c))
    {κ : Fin T → ℝ} (hκ0 : ∀ t, 0 ≤ κ t)
    {S_tr : Fin T → Measure G} [∀ t, IsProbabilityMeasure (S_tr t)]
    {T_in : Measure G} [IsProbabilityMeasure T_in]
    (hS_int : ∀ c t, Integrable (hk c).kolmogorovFeature ((S_tr t).map (π c)))
    (hT_int : ∀ c, Integrable (hk c).kolmogorovFeature (T_in.map (π c)))
    {K : ℝ} (hk_bdd : ∀ c u, k c u u ≤ K) :
    gmmdDist hk π (mixtureMeasure κ S_tr) T_in ≤
      (∫ ω, jointDiscrepancy hk π κ ω ∂jointSampleMeasure S_tr T_in D) +
      (2 / (D : ℝ)) *
        ((∑ t : Fin T, κ t * expectedSqrtKernelTrace k π (S_tr t) D) +
          expectedSqrtKernelTrace k π T_in D) := by
  have hJointProb := isProbabilityMeasure_joint (D := D) S_tr T_in
  let Ω := jointSampleMeasure S_tr T_in D
  have hΩ_prob : IsProbabilityMeasure Ω := isProbabilityMeasure_jointSampleMeasure S_tr T_in D
  have hmix_int : ∀ c : Fin C,
      Integrable (hk c).kolmogorovFeature ((mixtureMeasure κ S_tr).map (π c)) := fun c ↦ by
    rw [map_mixtureMeasure κ S_tr (hπ c)]
    exact integrable_mixtureMeasure (hk c) κ (hS_int c)
  let errS (c : Fin C) (t : Fin T) (ω : ((Fin T × Fin D) ⊕ Fin D) → G) : ℝ :=
    ‖(hk c).kernelMeanEmbedding ((S_tr t).map (π c)) -
      empiricalMeanEmbedding (hk c) (fun d ↦ π c (unflattenSource ω t d))‖
  let errT (c : Fin C) (ω : ((Fin T × Fin D) ⊕ Fin D) → G) : ℝ :=
    ‖(hk c).kernelMeanEmbedding (T_in.map (π c)) -
      empiricalMeanEmbedding (hk c) (fun d ↦ π c (unflattenTarget ω d))‖
  have hpt : ∀ ω : ((Fin T × Fin D) ⊕ Fin D) → G,
      gmmdDist hk π (mixtureMeasure κ S_tr) T_in ≤
        jointDiscrepancy hk π κ ω +
        (C : ℝ)⁻¹ * ∑ c : Fin C, ((∑ t : Fin T, κ t * errS c t ω) + errT c ω) := fun ω ↦ by
    rw [gmmdDist_def, jointDiscrepancy, empiricalMixtureGmmdDist_def, ← mul_add,
      ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg C))
    rw [mmdDist_eq_norm_kernelMeanEmbedding_sub (hk c) (hmix_int c) (hT_int c),
      map_mixtureMeasure κ S_tr (hπ c),
      kernelMeanEmbedding_mixtureMeasure (hk c) hκ0 (hS_int c)]
    let mMix := ∑ t : Fin T, κ t • (hk c).kernelMeanEmbedding ((S_tr t).map (π c))
    let mT := (hk c).kernelMeanEmbedding (T_in.map (π c))
    let eMix := ∑ t : Fin T,
      κ t • empiricalMeanEmbedding (hk c) (fun d ↦ π c (unflattenSource ω t d))
    let eT := empiricalMeanEmbedding (hk c) (fun d ↦ π c (unflattenTarget ω d))
    have htri : ‖mMix - mT‖ ≤ ‖mMix - eMix‖ + ‖eMix - eT‖ + ‖mT - eT‖ := by
      have h1 : mMix - mT = (mMix - eMix) + (eMix - eT) + (eT - mT) := by abel
      rw [h1]
      calc
        ‖(mMix - eMix) + (eMix - eT) + (eT - mT)‖
            ≤ ‖(mMix - eMix) + (eMix - eT)‖ + ‖eT - mT‖ := norm_add_le _ _
        _ ≤ ‖mMix - eMix‖ + ‖eMix - eT‖ + ‖mT - eT‖ := by
              rw [norm_sub_rev eT mT]
              linarith [norm_add_le (mMix - eMix) (eMix - eT)]
    have hmix_err : ‖mMix - eMix‖ ≤ ∑ t : Fin T, κ t * errS c t ω := by
      dsimp only [mMix, eMix, errS]
      rw [← Finset.sum_sub_distrib]
      calc
        ‖∑ t : Fin T,
            (κ t • (hk c).kernelMeanEmbedding ((S_tr t).map (π c)) -
             κ t • empiricalMeanEmbedding (hk c) (fun d ↦ π c (unflattenSource ω t d)))‖
            ≤ ∑ t : Fin T,
                ‖κ t • (hk c).kernelMeanEmbedding ((S_tr t).map (π c)) -
                 κ t • empiricalMeanEmbedding (hk c) (fun d ↦ π c (unflattenSource ω t d))‖ :=
              norm_sum_le _ _
        _ = ∑ t : Fin T, κ t * errS c t ω := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hκ0 t)]
    linarith
  have hbd_joint : HasBoundedDifferences (jointDiscrepancy (D := D) hk π κ)
      (Sum.elim (fun p : Fin T × Fin D ↦ (2 * Real.sqrt K * κ p.1) / (D : ℝ))
        (fun _ : Fin D ↦ (2 * Real.sqrt K) / (D : ℝ))) :=
    hasBoundedDifferences_jointDiscrepancy hk π hκ0 hk_bdd
  have hmeas_joint : Measurable (jointDiscrepancy (D := D) hk π κ) :=
    measurable_jointDiscrepancy hk hk_meas π hπ κ
  have hint_joint : Integrable (jointDiscrepancy hk π κ) Ω :=
    hbd_joint.integrable _ hmeas_joint
  have herrS_meas : ∀ c t, Measurable (errS c t) := fun c t ↦
    (measurable_empiricalErr (hk c) (hk_meas c) (hS_int c t)).comp
      (Measurable.of_eval fun d ↦ (hπ c).comp (measurable_pi_apply (Sum.inl (t, d))))
  have herrT_meas : ∀ c, Measurable (errT c) := fun c ↦
    (measurable_empiricalErr (hk c) (hk_meas c) (hT_int c)).comp
      (Measurable.of_eval fun d ↦ (hπ c).comp (measurable_pi_apply (Sum.inr d)))
  have herrS_int : ∀ c t, Integrable (errS c t) Ω := fun c t ↦
    integrable_empiricalErr hD (hk c) (hS_int c t) (hk_bdd c) (herrS_meas c t)
  have herrT_int : ∀ c, Integrable (errT c) Ω := fun c ↦
    integrable_empiricalErr hD (hk c) (hT_int c) (hk_bdd c) (herrT_meas c)
  let rem (ω : ((Fin T × Fin D) ⊕ Fin D) → G) : ℝ :=
    (C : ℝ)⁻¹ * ∑ c : Fin C, ((∑ t : Fin T, κ t * errS c t ω) + errT c ω)
  have hrem_int : Integrable rem Ω :=
    (integrable_finsetSum Finset.univ fun c _ ↦
      ((integrable_finsetSum Finset.univ fun t _ ↦
        (herrS_int c t).const_mul (κ t)).add (herrT_int c))).const_mul _
  have hint_errS : ∀ c t,
      ∫ ω, errS c t ω ∂Ω ≤
        (2 / (D : ℝ)) * ∫ xs : Fin D → G,
          Real.sqrt (∑ d : Fin D, k c (π c (xs d)) (π c (xs d)))
            ∂(Measure.pi fun _ : Fin D ↦ S_tr t) := fun c t ↦ by
    let emb : Fin D ↪ (Fin T × Fin D) ⊕ Fin D :=
      ⟨fun d ↦ Sum.inl (t, d), fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2⟩
    exact integral_empiricalErr_le hD (hk c) (hk_meas c) (π c) (hπ c) (hS_int c t) (hk_bdd c)
      (map_jointSampleMeasure_proj S_tr T_in (π c) (hπ c) emb fun _ ↦ rfl)
      (Measurable.of_eval fun d ↦ (hπ c).comp (measurable_pi_apply (Sum.inl (t, d))))
  have hint_errT : ∀ c,
      ∫ ω, errT c ω ∂Ω ≤
        (2 / (D : ℝ)) * ∫ ys : Fin D → G,
          Real.sqrt (∑ d : Fin D, k c (π c (ys d)) (π c (ys d)))
            ∂(Measure.pi fun _ : Fin D ↦ T_in) := fun c ↦ by
    let emb : Fin D ↪ (Fin T × Fin D) ⊕ Fin D :=
      ⟨fun d ↦ Sum.inr d, fun _ _ h ↦ Sum.inr.inj h⟩
    exact integral_empiricalErr_le hD (hk c) (hk_meas c) (π c) (hπ c) (hT_int c) (hk_bdd c)
      (map_jointSampleMeasure_proj S_tr T_in (π c) (hπ c) emb fun _ ↦ rfl)
      (Measurable.of_eval fun d ↦ (hπ c).comp (measurable_pi_apply (Sum.inr d)))
  have hrem_le : ∫ ω, rem ω ∂Ω ≤
      (2 / (D : ℝ)) *
        ((∑ t : Fin T, κ t * expectedSqrtKernelTrace k π (S_tr t) D) +
          expectedSqrtKernelTrace k π T_in D) := by
    dsimp only [rem]
    have hint_c : ∀ c : Fin C,
        Integrable (fun ω ↦ (∑ t : Fin T, κ t * errS c t ω) + errT c ω) Ω := fun c ↦
      (integrable_finsetSum Finset.univ fun t _ ↦
        (herrS_int c t).const_mul (κ t)).add (herrT_int c)
    have hsum_int_eq :
        ∫ ω, (∑ c : Fin C, ((∑ t : Fin T, κ t * errS c t ω) + errT c ω)) ∂Ω =
          ∑ c : Fin C, ∫ ω, ((∑ t : Fin T, κ t * errS c t ω) + errT c ω) ∂Ω :=
      integral_finsetSum Finset.univ fun c _ ↦ hint_c c
    rw [integral_const_mul, hsum_int_eq]
    have hsum_eq :
        (∑ c : Fin C, ∫ ω, ((∑ t : Fin T, κ t * errS c t ω) + errT c ω) ∂Ω) =
        ∑ c : Fin C, ((∑ t : Fin T, κ t * ∫ ω, errS c t ω ∂Ω) + ∫ ω, errT c ω ∂Ω) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_add (integrable_finsetSum Finset.univ fun t _ ↦
          (herrS_int c t).const_mul (κ t)) (herrT_int c),
        integral_finsetSum Finset.univ (fun t _ ↦ (herrS_int c t).const_mul (κ t))]
      simp_rw [integral_const_mul]
    rw [hsum_eq]
    calc
      (C : ℝ)⁻¹ * ∑ c : Fin C, ((∑ t : Fin T, κ t * ∫ ω, errS c t ω ∂Ω) + ∫ ω, errT c ω ∂Ω)
          ≤ (C : ℝ)⁻¹ * ∑ c : Fin C,
              ((∑ t : Fin T, κ t * ((2 / (D : ℝ)) *
                ∫ xs : Fin D → G, Real.sqrt (∑ d : Fin D, k c (π c (xs d)) (π c (xs d)))
                  ∂(Measure.pi fun _ : Fin D ↦ S_tr t))) +
              ((2 / (D : ℝ)) *
                ∫ ys : Fin D → G, Real.sqrt (∑ d : Fin D, k c (π c (ys d)) (π c (ys d)))
                  ∂(Measure.pi fun _ : Fin D ↦ T_in))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg C))
            exact add_le_add
              (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hint_errS c t) (hκ0 t))
              (hint_errT c)
      _ = (2 / (D : ℝ)) *
            ((∑ t : Fin T, κ t * expectedSqrtKernelTrace k π (S_tr t) D) +
              expectedSqrtKernelTrace k π T_in D) := by
            simp_rw [expectedSqrtKernelTrace_def, Finset.sum_add_distrib]
            rw [Finset.sum_comm]
            simp_rw [mul_add, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
              ring
            · refine Finset.sum_congr rfl fun c _ ↦ ?_
              ring
  have hconst_int : gmmdDist hk π (mixtureMeasure κ S_tr) T_in =
      ∫ _ω, gmmdDist hk π (mixtureMeasure κ S_tr) T_in ∂Ω := by
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  calc
    gmmdDist hk π (mixtureMeasure κ S_tr) T_in
        = ∫ _ω, gmmdDist hk π (mixtureMeasure κ S_tr) T_in ∂Ω := hconst_int
    _ ≤ ∫ ω, (jointDiscrepancy hk π κ ω + rem ω) ∂Ω :=
          integral_mono (integrable_const _) (hint_joint.add hrem_int) hpt
    _ = (∫ ω, jointDiscrepancy hk π κ ω ∂Ω) + ∫ ω, rem ω ∂Ω :=
          integral_add hint_joint hrem_int
    _ ≤ (∫ ω, jointDiscrepancy hk π κ ω ∂Ω) +
          (2 / (D : ℝ)) *
            ((∑ t : Fin T, κ t * expectedSqrtKernelTrace k π (S_tr t) D) +
              expectedSqrtKernelTrace k π T_in D) :=
          add_le_add le_rfl hrem_le

/-- **Lemma 2** (Appendix A; Theorem 29 of Gretton et al. 2012): finite-sample
concentration inequality for the G-MMD distance between the `κ`-weighted source mixture
`\overline{T_{in}} = ∑_{t=1}^T κ_t S_{tr}^t` and the target distribution `T_{in}`.

For any `δ ∈ (0, 1)` and measurable positive-semidefinite kernels satisfying `k_c(u, u) ≤ K`
(`0 < K`), with probability at least `1 - δ` under `jointSampleMeasure S_tr T_in D`,
`d_{G-MMD}(\overline{T_{in}}, T_{in}) ≤ d_{G-MMD}(\hat{\overline{T_{in}}}, \hat{T_{in}})` plus
`2 √(2K) √(log(2/δ)/(2D)) + (2/D) (∑_t κ_t 𝔼[√tr(k_{\hat{S}_{tr}^t})] + 𝔼[√tr(...)])`. -/
theorem gmmdDist_concentration_bound [MeasurableSpace G] [MeasurableSpace Xc]
    {T C D : ℕ} (hD : 0 < D)
    {k : Fin C → Xc → Xc → ℝ} (hk : ∀ c, Matrix.PosSemidef (k c))
    (hk_meas : ∀ c, Measurable (Function.uncurry (k c)))
    (π : Fin C → G → Xc) (hπ : ∀ c, Measurable (π c))
    {κ : Fin T → ℝ} (hκ0 : ∀ t, 0 ≤ κ t) (hκ1 : ∑ t : Fin T, κ t = 1)
    (S_tr : Fin T → Measure G) [∀ t, IsProbabilityMeasure (S_tr t)]
    (T_in : Measure G) [IsProbabilityMeasure T_in]
    (hS_int : ∀ c t, Integrable (hk c).kolmogorovFeature ((S_tr t).map (π c)))
    (hT_int : ∀ c, Integrable (hk c).kolmogorovFeature (T_in.map (π c)))
    {K : ℝ} (hK : 0 < K) (hk_bdd : ∀ c u, k c u u ≤ K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (jointSampleMeasure S_tr T_in D).real
      {ω | gmmdDist hk π (mixtureMeasure κ S_tr) T_in ≤
        empiricalMixtureGmmdDist hk π κ (unflattenSource ω) (unflattenTarget ω) +
          2 * Real.sqrt (2 * K) * Real.sqrt (Real.log (2 / δ) / (2 * (D : ℝ))) +
          (2 / (D : ℝ)) *
            ((∑ t : Fin T, κ t * expectedSqrtKernelTrace k π (S_tr t) D) +
              expectedSqrtKernelTrace k π T_in D)} := by
  have hJointProb := isProbabilityMeasure_joint (D := D) S_tr T_in
  let Ω := jointSampleMeasure S_tr T_in D
  have hΩ_prob : IsProbabilityMeasure Ω := isProbabilityMeasure_jointSampleMeasure S_tr T_in D
  let ε : ℝ := 2 * Real.sqrt (2 * K) * Real.sqrt (Real.log (2 / δ) / (2 * (D : ℝ)))
  have hlog_nonneg : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hε_nonneg : 0 ≤ ε :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  let c_bd := Sum.elim (fun p : Fin T × Fin D ↦ (2 * Real.sqrt K * κ p.1) / (D : ℝ))
    (fun _ : Fin D ↦ (2 * Real.sqrt K) / (D : ℝ))
  have hbd : HasBoundedDifferences (jointDiscrepancy (D := D) hk π κ) c_bd :=
    hasBoundedDifferences_jointDiscrepancy hk π hκ0 hk_bdd
  have hmeas : Measurable (jointDiscrepancy (D := D) hk π κ) :=
    measurable_jointDiscrepancy hk hk_meas π hπ κ
  have htail := hbd.neg.measureReal_sub_integral_ge_le
    (Sum.elim (fun p : Fin T × Fin D ↦ S_tr p.1) (fun _ : Fin D ↦ T_in))
    hmeas.neg hε_nonneg
  have hset_eq :
      {ω : ((Fin T × Fin D) ⊕ Fin D) → G |
          ε ≤ (-jointDiscrepancy hk π κ ω) - ∫ y, -jointDiscrepancy hk π κ y ∂Ω} =
        {ω : ((Fin T × Fin D) ⊕ Fin D) → G |
          ε ≤ (∫ y, jointDiscrepancy hk π κ y ∂Ω) - jointDiscrepancy hk π κ ω} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, integral_neg]
    constructor <;> intro h <;> linarith
  change Ω.real {ω | ε ≤ (-jointDiscrepancy hk π κ ω) - ∫ y, -jointDiscrepancy hk π κ y ∂Ω} ≤ _
    at htail
  rw [hset_eq] at htail
  have hsum_sq := sum_sq_bddDiff_le hD hκ0 hκ1 hK.le
  have hsum_sq_pos : 0 < ∑ idx, c_bd idx ^ 2 := by
    have hpos : 0 < c_bd (Sum.inr ⟨0, hD⟩) ^ 2 := by
      dsimp only [c_bd, Sum.elim_inr]
      positivity
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨Sum.inr ⟨0, hD⟩, Finset.mem_univ _, hpos⟩
  have hexp_le : Real.exp (-2 * ε ^ 2 / ∑ idx, c_bd idx ^ 2) ≤ δ := by
    have hdiv : -2 * ε ^ 2 / ∑ idx, c_bd idx ^ 2 ≤ Real.log (δ / 2) := by
      have h1 : -2 * ε ^ 2 / ∑ idx, c_bd idx ^ 2 ≤ -2 * ε ^ 2 / (8 * K / (D : ℝ)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have hneg_sq : -2 * ε ^ 2 ≤ 0 := by nlinarith [sq_nonneg ε]
        exact mul_le_mul_of_nonpos_left (inv_anti₀ hsum_sq_pos hsum_sq) hneg_sq
      have h2 : -2 * ε ^ 2 / (8 * K / (D : ℝ)) = Real.log (δ / 2) := by
        have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
        have hKne : K ≠ 0 := hK.ne'
        have hε_sq : ε ^ 2 = 8 * K * (Real.log (2 / δ) / (2 * (D : ℝ))) := by
          dsimp only [ε]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (div_nonneg hlog_nonneg (by positivity))]
          ring
        rw [hε_sq]
        have hcalc : -2 * (8 * K * (Real.log (2 / δ) / (2 * (D : ℝ)))) / (8 * K / (D : ℝ)) =
            -Real.log (2 / δ) := by
          field_simp [hDne, hKne]
        rw [hcalc, ← Real.log_inv, inv_div]
      linarith
    calc
      Real.exp (-2 * ε ^ 2 / ∑ idx, c_bd idx ^ 2) ≤ Real.exp (Real.log (δ / 2)) :=
        Real.exp_le_exp.mpr hdiv
      _ = δ / 2 := Real.exp_log (half_pos hδ0)
      _ ≤ δ := by linarith
  have hbad_le :
      Ω.real {ω | ε ≤ (∫ y, jointDiscrepancy hk π κ y ∂Ω) - jointDiscrepancy hk π κ ω} ≤ δ :=
    htail.trans hexp_le
  have hexp_bound := integral_jointDiscrepancy_bound hD hk hk_meas π hπ hκ0 hS_int hT_int hk_bdd
  let good : Set (((Fin T × Fin D) ⊕ Fin D) → G) :=
    {ω | gmmdDist hk π (mixtureMeasure κ S_tr) T_in ≤
      empiricalMixtureGmmdDist hk π κ (unflattenSource ω) (unflattenTarget ω) + ε +
        (2 / (D : ℝ)) *
          ((∑ t : Fin T, κ t * expectedSqrtKernelTrace k π (S_tr t) D) +
            expectedSqrtKernelTrace k π T_in D)}
  let bad : Set (((Fin T × Fin D) ⊕ Fin D) → G) :=
    {ω | ε ≤ (∫ y, jointDiscrepancy hk π κ y ∂Ω) - jointDiscrepancy hk π κ ω}
  have hbad_meas : MeasurableSet bad :=
    measurableSet_le measurable_const (measurable_const.sub hmeas)
  have hsub : badᶜ ⊆ good := by
    intro ω hω
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    rw [Set.mem_ofPred_eq]
    dsimp only [jointDiscrepancy] at hω hexp_bound
    linarith
  have hcompl : Ω.real badᶜ = 1 - Ω.real bad := by
    rw [probReal_compl_eq_one_sub hbad_meas]
  have hgood_ge : 1 - δ ≤ Ω.real good := by
    calc
      1 - δ ≤ 1 - Ω.real bad := by linarith
      _ = Ω.real badᶜ := hcompl.symm
      _ ≤ Ω.real good := measureReal_mono hsub
  exact hgood_ge

/-- Specialization of **Lemma 2** (Appendix A) to normalized kernels `k_c(u, u) ≤ 1 / 2`,
yielding the exact constant `2 * √(log (2 / δ) / (2 * D))`. -/
theorem gmmdDist_concentration_bound_half [MeasurableSpace G] [MeasurableSpace Xc]
    {T C D : ℕ} (hD : 0 < D)
    {k : Fin C → Xc → Xc → ℝ} (hk : ∀ c, Matrix.PosSemidef (k c))
    (hk_meas : ∀ c, Measurable (Function.uncurry (k c)))
    (π : Fin C → G → Xc) (hπ : ∀ c, Measurable (π c))
    {κ : Fin T → ℝ} (hκ0 : ∀ t, 0 ≤ κ t) (hκ1 : ∑ t : Fin T, κ t = 1)
    (S_tr : Fin T → Measure G) [∀ t, IsProbabilityMeasure (S_tr t)]
    (T_in : Measure G) [IsProbabilityMeasure T_in]
    (hS_int : ∀ c t, Integrable (hk c).kolmogorovFeature ((S_tr t).map (π c)))
    (hT_int : ∀ c, Integrable (hk c).kolmogorovFeature (T_in.map (π c)))
    (hk_bdd : ∀ c u, k c u u ≤ 1 / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (jointSampleMeasure S_tr T_in D).real
      {ω | gmmdDist hk π (mixtureMeasure κ S_tr) T_in ≤
        empiricalMixtureGmmdDist hk π κ (unflattenSource ω) (unflattenTarget ω) +
          2 * Real.sqrt (Real.log (2 / δ) / (2 * (D : ℝ))) +
          (2 / (D : ℝ)) *
            ((∑ t : Fin T, κ t * expectedSqrtKernelTrace k π (S_tr t) D) +
              expectedSqrtKernelTrace k π T_in D)} := by
  have h := gmmdDist_concentration_bound hD hk hk_meas π hπ hκ0 hκ1 S_tr T_in hS_int hT_int
    (K := 1 / 2) (by norm_num) hk_bdd hδ0 hδ1
  have hconst : (2 : ℝ) * Real.sqrt (2 * (1 / 2 : ℝ)) = 2 := by norm_num
  simpa only [hconst] using h

end Lemma2Concentration

end Papers.arxiv_2412_09629
