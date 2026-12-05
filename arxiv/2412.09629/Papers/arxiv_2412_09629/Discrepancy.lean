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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Maximum Mean Discrepancy (MMD), Group-MMD (G-MMD), and Risk Transfer

Formalizes Definitions 1 and 2 (Section III-E) and Lemma 1 (Appendix A, Lemma 5.3 of Redko et
al. 2019) of Chen et al., *Online Adaptive Real-Time Beamforming Design for Dynamic Environments
in Cell-Free Systems* (`arXiv:2412.09629v1`), stated directly on canonical positive-semidefinite
kernels (`Matrix.PosSemidef`) and Kolmogorov spaces (`Matrix.PosSemidef.KolmogorovSpace`).

## Main declarations

* `Papers.arxiv_2412_09629.mmdDist`, `Papers.arxiv_2412_09629.empiricalMmdDist`: population
  and empirical Maximum Mean Discrepancy (Definition 1).
* `Papers.arxiv_2412_09629.mmdDist_eq_norm_kernelMeanEmbedding_sub`: exact duality equating the
  unit-ball RKHS supremum with the Kolmogorov-space norm of kernel mean embeddings.
* `Papers.arxiv_2412_09629.gmmdDist`, `Papers.arxiv_2412_09629.empiricalGmmdDist`:
  channel-averaged G-MMD distance across `C` feature channels (Definition 2).
* `Papers.arxiv_2412_09629.risk_transfer_le_gmmd`: domain adaptation risk transfer bound
  (Appendix A, Lemma 1).

## Source correspondence

* `Manuscript.tex`: Section III-E (Definition 1, Definition 2) and
  Appendix A (Lemma 1, Eqs. (581)–(599)).

## Formalization Notes

None for the definitions and lemmas formalized in this module.
-/

public section

namespace Papers.arxiv_2412_09629

open MeasureTheory Set
open scoped InnerProductSpace BigOperators

section MMD

variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}

/-- Population Maximum Mean Discrepancy `d_{MMD}(μ, ν)` as the supremum of expectation differences
`∫ f dμ - ∫ f dν` over the unit ball `{f ∈ H_k : ‖f‖ ≤ 1}` of the canonical Kolmogorov RKHS
(Definition 1). -/
noncomputable def mmdDist (hk : Matrix.PosSemidef k) (μ ν : Measure X) : ℝ :=
  sSup {r : ℝ | ∃ f : hk.KolmogorovSpace, ‖f‖ ≤ 1 ∧
    r = (∫ x, ⟪f, hk.kolmogorovFeature x⟫_ℝ ∂μ) - (∫ y, ⟪f, hk.kolmogorovFeature y⟫_ℝ ∂ν)}

theorem mmdDist_def (hk : Matrix.PosSemidef k) (μ ν : Measure X) :
    mmdDist hk μ ν = sSup {r : ℝ | ∃ f : hk.KolmogorovSpace, ‖f‖ ≤ 1 ∧
      r = (∫ x, ⟪f, hk.kolmogorovFeature x⟫_ℝ ∂μ) - (∫ y, ⟪f, hk.kolmogorovFeature y⟫_ℝ ∂ν)} := by
  rfl

/-- Empirical Maximum Mean Discrepancy `d_{MMD}(\hat{S}, \hat{T})` on `D`-point samples
`xs, ys : Fin D → X` (Definition 1):
`sup_{‖f‖_{H_k} ≤ 1} [D⁻¹ ∑_{d=1}^D f(x_d) - D⁻¹ ∑_{d=1}^D f(y_d)]`. -/
noncomputable def empiricalMmdDist {D : ℕ} (hk : Matrix.PosSemidef k) (xs ys : Fin D → X) : ℝ :=
  sSup {r : ℝ | ∃ f : hk.KolmogorovSpace, ‖f‖ ≤ 1 ∧
    r = ((D : ℝ)⁻¹ * ∑ d : Fin D, ⟪f, hk.kolmogorovFeature (xs d)⟫_ℝ) -
        ((D : ℝ)⁻¹ * ∑ d : Fin D, ⟪f, hk.kolmogorovFeature (ys d)⟫_ℝ)}

omit [MeasurableSpace X] in
theorem empiricalMmdDist_def {D : ℕ} (hk : Matrix.PosSemidef k) (xs ys : Fin D → X) :
    empiricalMmdDist hk xs ys = sSup {r : ℝ | ∃ f : hk.KolmogorovSpace, ‖f‖ ≤ 1 ∧
      r = ((D : ℝ)⁻¹ * ∑ d : Fin D, ⟪f, hk.kolmogorovFeature (xs d)⟫_ℝ) -
          ((D : ℝ)⁻¹ * ∑ d : Fin D, ⟪f, hk.kolmogorovFeature (ys d)⟫_ℝ)} := by
  rfl

/-- Hilbert-space duality helper: `sup_{‖f‖ ≤ 1} ⟪f, u⟫_ℝ = ‖u‖`. -/
theorem sSup_inner_unitBall_eq_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) :
    sSup {r : ℝ | ∃ f : E, ‖f‖ ≤ 1 ∧ r = ⟪f, u⟫_ℝ} = ‖u‖ := by
  let S : Set ℝ := {r : ℝ | ∃ f : E, ‖f‖ ≤ 1 ∧ r = ⟪f, u⟫_ℝ}
  have hne : S.Nonempty := ⟨0, 0, by simp, by simp⟩
  have hbdd : BddAbove S := by
    refine ⟨‖u‖, ?_⟩
    rintro r ⟨f, hf, rfl⟩
    calc
      ⟪f, u⟫_ℝ ≤ ‖f‖ * ‖u‖ := real_inner_le_norm f u
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg u)
      _ = ‖u‖ := one_mul ‖u‖
  refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ?_)
  · rintro r ⟨f, hf, rfl⟩
    calc
      ⟪f, u⟫_ℝ ≤ ‖f‖ * ‖u‖ := real_inner_le_norm f u
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg u)
      _ = ‖u‖ := one_mul ‖u‖
  · by_cases hu : u = 0
    · subst hu
      exact ⟨0, by simp, by simp⟩
    · refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu), one_mul]

private theorem integral_inner_kolmogorovFeature (hk : Matrix.PosSemidef k) {μ : Measure X}
    (hμ : Integrable hk.kolmogorovFeature μ) (f : hk.KolmogorovSpace) :
    ∫ x, ⟪f, hk.kolmogorovFeature x⟫_ℝ ∂μ = ⟪f, hk.kernelMeanEmbedding μ⟫_ℝ := by
  rw [hk.kernelMeanEmbedding_def μ]
  exact integral_inner hμ f

/-- Fundamental RKHS identity: for integrable feature maps, the unit-ball RKHS supremum in
Definition 1 equals the Kolmogorov-space distance between kernel mean embeddings. -/
theorem mmdDist_eq_norm_kernelMeanEmbedding_sub (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    mmdDist hk μ ν = ‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖ := by
  rw [mmdDist_def]
  have hset :
      {r : ℝ | ∃ f : hk.KolmogorovSpace, ‖f‖ ≤ 1 ∧
        r = (∫ x, ⟪f, hk.kolmogorovFeature x⟫_ℝ ∂μ) - (∫ y, ⟪f, hk.kolmogorovFeature y⟫_ℝ ∂ν)} =
      {r : ℝ | ∃ f : hk.KolmogorovSpace, ‖f‖ ≤ 1 ∧
        r = ⟪f, hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν⟫_ℝ} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
    rw [integral_inner_kolmogorovFeature hk hμ f, integral_inner_kolmogorovFeature hk hν f,
      inner_sub_right]
  rw [hset, sSup_inner_unitBall_eq_norm]

/-- Empirical mean embedding `(D : ℝ)⁻¹ • ∑_{d=1}^D Φ(x_d)` of a finite sample `xs : Fin D → X`. -/
noncomputable def empiricalMeanEmbedding {D : ℕ} (hk : Matrix.PosSemidef k) (xs : Fin D → X) :
    hk.KolmogorovSpace :=
  (D : ℝ)⁻¹ • ∑ d : Fin D, hk.kolmogorovFeature (xs d)

omit [MeasurableSpace X] in
theorem empiricalMeanEmbedding_def {D : ℕ} (hk : Matrix.PosSemidef k) (xs : Fin D → X) :
    empiricalMeanEmbedding hk xs = (D : ℝ)⁻¹ • ∑ d : Fin D, hk.kolmogorovFeature (xs d) := by
  rfl

omit [MeasurableSpace X] in
/-- Fundamental empirical RKHS identity: the empirical MMD supremum in Definition 1 equals the
Kolmogorov-space distance between empirical mean embeddings. -/
theorem empiricalMmdDist_eq_norm_sub {D : ℕ} (hk : Matrix.PosSemidef k) (xs ys : Fin D → X) :
    empiricalMmdDist hk xs ys =
      ‖empiricalMeanEmbedding hk xs - empiricalMeanEmbedding hk ys‖ := by
  rw [empiricalMmdDist_def]
  have hset :
      {r : ℝ | ∃ f : hk.KolmogorovSpace, ‖f‖ ≤ 1 ∧
        r = ((D : ℝ)⁻¹ * ∑ d : Fin D, ⟪f, hk.kolmogorovFeature (xs d)⟫_ℝ) -
            ((D : ℝ)⁻¹ * ∑ d : Fin D, ⟪f, hk.kolmogorovFeature (ys d)⟫_ℝ)} =
      {r : ℝ | ∃ f : hk.KolmogorovSpace, ‖f‖ ≤ 1 ∧
        r = ⟪f, empiricalMeanEmbedding hk xs - empiricalMeanEmbedding hk ys⟫_ℝ} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
    rw [empiricalMeanEmbedding_def, empiricalMeanEmbedding_def, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_sum, inner_sum]
  rw [hset, sSup_inner_unitBall_eq_norm]

theorem mmdDist_nonneg (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    0 ≤ mmdDist hk μ ν := by
  rw [mmdDist_eq_norm_kernelMeanEmbedding_sub hk hμ hν]
  exact norm_nonneg _

theorem mmdDist_symm (hk : Matrix.PosSemidef k) {μ ν : Measure X}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    mmdDist hk μ ν = mmdDist hk ν μ := by
  rw [mmdDist_eq_norm_kernelMeanEmbedding_sub hk hμ hν,
    mmdDist_eq_norm_kernelMeanEmbedding_sub hk hν hμ, norm_sub_rev]

theorem mmdDist_triangle (hk : Matrix.PosSemidef k) {μ ν ρ : Measure X}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν)
    (hρ : Integrable hk.kolmogorovFeature ρ) :
    mmdDist hk μ ρ ≤ mmdDist hk μ ν + mmdDist hk ν ρ := by
  rw [mmdDist_eq_norm_kernelMeanEmbedding_sub hk hμ hρ,
    mmdDist_eq_norm_kernelMeanEmbedding_sub hk hμ hν,
    mmdDist_eq_norm_kernelMeanEmbedding_sub hk hν hρ]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Mixture measure `∑_{t=1}^T κ_t S_{tr}^t` representing `\overline{T_{in}}` in Proposition 3. -/
noncomputable def mixtureMeasure {T : ℕ} (κ : Fin T → ℝ) (μ : Fin T → Measure X) : Measure X :=
  ∑ t : Fin T, ENNReal.ofReal (κ t) • μ t

theorem mixtureMeasure_def {T : ℕ} (κ : Fin T → ℝ) (μ : Fin T → Measure X) :
    mixtureMeasure κ μ = ∑ t : Fin T, ENNReal.ofReal (κ t) • μ t := by
  rfl

private theorem integrable_finset_mixtureMeasure (hk : Matrix.PosSemidef k) {T : ℕ} (κ : Fin T → ℝ)
    {μ : Fin T → Measure X} (hμ : ∀ t, Integrable hk.kolmogorovFeature (μ t))
    (s : Finset (Fin T)) :
    Integrable hk.kolmogorovFeature (∑ t ∈ s, ENNReal.ofReal (κ t) • μ t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hμ a).smul_measure ENNReal.ofReal_ne_top).add_measure ih

/-- Integrability of the feature map under a finite nonnegative mixture measure. -/
theorem integrable_mixtureMeasure (hk : Matrix.PosSemidef k) {T : ℕ} (κ : Fin T → ℝ)
    {μ : Fin T → Measure X} (hμ : ∀ t, Integrable hk.kolmogorovFeature (μ t)) :
    Integrable hk.kolmogorovFeature (mixtureMeasure κ μ) := by
  rw [mixtureMeasure_def]
  exact integrable_finset_mixtureMeasure hk κ hμ Finset.univ

/-- Linearity of the kernel mean embedding on convex mixtures:
`m_k(∑_t κ_t μ_t) = ∑_t κ_t m_k(μ_t)` for `0 ≤ κ_t`. -/
theorem kernelMeanEmbedding_mixtureMeasure (hk : Matrix.PosSemidef k) {T : ℕ} {κ : Fin T → ℝ}
    (hκ : ∀ t, 0 ≤ κ t) {μ : Fin T → Measure X}
    (hμ : ∀ t, Integrable hk.kolmogorovFeature (μ t)) :
    hk.kernelMeanEmbedding (mixtureMeasure κ μ) =
      ∑ t : Fin T, κ t • hk.kernelMeanEmbedding (μ t) := by
  rw [mixtureMeasure_def]
  have hsum : ∀ s : Finset (Fin T),
      hk.kernelMeanEmbedding (∑ t ∈ s, ENNReal.ofReal (κ t) • μ t) =
        ∑ t ∈ s, κ t • hk.kernelMeanEmbedding (μ t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_int : Integrable hk.kolmogorovFeature (ENNReal.ofReal (κ a) • μ a) :=
        (hμ a).smul_measure ENNReal.ofReal_ne_top
      have hs_int : Integrable hk.kolmogorovFeature (∑ t ∈ s, ENNReal.ofReal (κ t) • μ t) :=
        integrable_finset_mixtureMeasure hk κ hμ s
      rw [hk.kernelMeanEmbedding_add_measure ha_int hs_int,
        hk.kernelMeanEmbedding_smul_measure, ENNReal.toReal_ofReal (hκ a), ih]
  exact hsum Finset.univ

/-- Convexity of MMD in the second argument: the MMD from any source domain `μ_t` to the convex
mixture `μBar = ∑_{t'} κ_{t'} μ_{t'}` is bounded by the maximum pairwise source MMD (Eq. (597)). -/
theorem mmdDist_le_sup_pairwise (hk : Matrix.PosSemidef k) {T : ℕ} (hT : Nonempty (Fin T))
    {κ : Fin T → ℝ} (hκ0 : ∀ t, 0 ≤ κ t) (hκ1 : ∑ t : Fin T, κ t = 1)
    {μ : Fin T → Measure X} (hμ : ∀ t, Integrable hk.kolmogorovFeature (μ t)) (t : Fin T) :
    mmdDist hk (μ t) (mixtureMeasure κ μ) ≤
      (Finset.univ : Finset (Fin T × Fin T)).sup' (Finset.univ_nonempty_iff.mpr inferInstance)
        (fun p ↦ mmdDist hk (μ p.1) (μ p.2)) := by
  have hμBar := integrable_mixtureMeasure hk κ hμ
  rw [mmdDist_eq_norm_kernelMeanEmbedding_sub hk (hμ t) hμBar,
    kernelMeanEmbedding_mixtureMeasure hk hκ0 hμ]
  have hdecomp :
      hk.kernelMeanEmbedding (μ t) - ∑ t' : Fin T, κ t' • hk.kernelMeanEmbedding (μ t') =
        ∑ t' : Fin T, κ t' • (hk.kernelMeanEmbedding (μ t) - hk.kernelMeanEmbedding (μ t')) := by
    calc
      hk.kernelMeanEmbedding (μ t) - ∑ t' : Fin T, κ t' • hk.kernelMeanEmbedding (μ t')
          = (∑ t' : Fin T, κ t') • hk.kernelMeanEmbedding (μ t) -
              ∑ t' : Fin T, κ t' • hk.kernelMeanEmbedding (μ t') := by rw [hκ1, one_smul]
      _ = ∑ t' : Fin T, κ t' • hk.kernelMeanEmbedding (μ t) -
              ∑ t' : Fin T, κ t' • hk.kernelMeanEmbedding (μ t') := by rw [Finset.sum_smul]
      _ = ∑ t' : Fin T, (κ t' • hk.kernelMeanEmbedding (μ t) -
              κ t' • hk.kernelMeanEmbedding (μ t')) := by rw [← Finset.sum_sub_distrib]
      _ = ∑ t' : Fin T, κ t' • (hk.kernelMeanEmbedding (μ t) -
              hk.kernelMeanEmbedding (μ t')) := by
            refine Finset.sum_congr rfl fun t' _ ↦ (smul_sub _ _ _).symm
  rw [hdecomp]
  let M : ℝ := (Finset.univ : Finset (Fin T × Fin T)).sup'
    (Finset.univ_nonempty_iff.mpr inferInstance) (fun p ↦ mmdDist hk (μ p.1) (μ p.2))
  calc
    ‖∑ t' : Fin T, κ t' • (hk.kernelMeanEmbedding (μ t) - hk.kernelMeanEmbedding (μ t'))‖
        ≤ ∑ t' : Fin T, ‖κ t' • (hk.kernelMeanEmbedding (μ t) - hk.kernelMeanEmbedding (μ t'))‖ :=
          norm_sum_le _ _
    _ = ∑ t' : Fin T, κ t' * mmdDist hk (μ t) (μ t') := by
          refine Finset.sum_congr rfl fun t' _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hκ0 t'),
            mmdDist_eq_norm_kernelMeanEmbedding_sub hk (hμ t) (hμ t')]
    _ ≤ ∑ t' : Fin T, κ t' * M := by
          refine Finset.sum_le_sum fun t' _ ↦ mul_le_mul_of_nonneg_left ?_ (hκ0 t')
          exact Finset.le_sup' (fun p : Fin T × Fin T ↦ mmdDist hk (μ p.1) (μ p.2))
            (Finset.mem_univ (t, t'))
    _ = (∑ t' : Fin T, κ t') * M := by rw [← Finset.sum_mul]
    _ = M := by rw [hκ1, one_mul]

end MMD

section GMMD

variable {G Xc : Type*} [MeasurableSpace G] [MeasurableSpace Xc]

/-- Population Group-MMD (`d_{G-MMD}(μ, ν)` in Definition 2): the average of channel-wise MMD
distances across `C` feature channels `c : Fin C` under channel projections `π : Fin C → G → Xc`. -/
noncomputable def gmmdDist {C : ℕ} {k : Fin C → Xc → Xc → ℝ}
    (hk : ∀ c, Matrix.PosSemidef (k c)) (π : Fin C → G → Xc) (μ ν : Measure G) : ℝ :=
  (C : ℝ)⁻¹ * ∑ c : Fin C, mmdDist (hk c) (μ.map (π c)) (ν.map (π c))

theorem gmmdDist_def {C : ℕ} {k : Fin C → Xc → Xc → ℝ}
    (hk : ∀ c, Matrix.PosSemidef (k c)) (π : Fin C → G → Xc) (μ ν : Measure G) :
    gmmdDist hk π μ ν = (C : ℝ)⁻¹ * ∑ c : Fin C, mmdDist (hk c) (μ.map (π c)) (ν.map (π c)) := by
  rfl

/-- Empirical Group-MMD (`d_{G-MMD}(\hat{S}, \hat{T})` in Definition 2) on `D`-point samples
`xs, ys : Fin D → G`. -/
noncomputable def empiricalGmmdDist {C D : ℕ} {k : Fin C → Xc → Xc → ℝ}
    (hk : ∀ c, Matrix.PosSemidef (k c)) (π : Fin C → G → Xc) (xs ys : Fin D → G) : ℝ :=
  (C : ℝ)⁻¹ * ∑ c : Fin C, empiricalMmdDist (hk c) (fun d ↦ π c (xs d)) (fun d ↦ π c (ys d))

omit [MeasurableSpace G] [MeasurableSpace Xc] in
theorem empiricalGmmdDist_def {C D : ℕ} {k : Fin C → Xc → Xc → ℝ}
    (hk : ∀ c, Matrix.PosSemidef (k c)) (π : Fin C → G → Xc) (xs ys : Fin D → G) :
    empiricalGmmdDist hk π xs ys =
      (C : ℝ)⁻¹ * ∑ c : Fin C,
        empiricalMmdDist (hk c) (fun d ↦ π c (xs d)) (fun d ↦ π c (ys d)) := by
  rfl

theorem gmmdDist_nonneg {C : ℕ} {k : Fin C → Xc → Xc → ℝ}
    (hk : ∀ c, Matrix.PosSemidef (k c)) (π : Fin C → G → Xc) {μ ν : Measure G}
    (hμ : ∀ c, Integrable (hk c).kolmogorovFeature (μ.map (π c)))
    (hν : ∀ c, Integrable (hk c).kolmogorovFeature (ν.map (π c))) :
    0 ≤ gmmdDist hk π μ ν := by
  rw [gmmdDist_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg C))
    (Finset.sum_nonneg fun c _ ↦ mmdDist_nonneg (hk c) (hμ c) (hν c))

theorem gmmdDist_symm {C : ℕ} {k : Fin C → Xc → Xc → ℝ}
    (hk : ∀ c, Matrix.PosSemidef (k c)) (π : Fin C → G → Xc) {μ ν : Measure G}
    (hμ : ∀ c, Integrable (hk c).kolmogorovFeature (μ.map (π c)))
    (hν : ∀ c, Integrable (hk c).kolmogorovFeature (ν.map (π c))) :
    gmmdDist hk π μ ν = gmmdDist hk π ν μ := by
  rw [gmmdDist_def, gmmdDist_def]
  congr 1
  exact Finset.sum_congr rfl fun c _ ↦ mmdDist_symm (hk c) (hμ c) (hν c)

theorem gmmdDist_triangle {C : ℕ} {k : Fin C → Xc → Xc → ℝ}
    (hk : ∀ c, Matrix.PosSemidef (k c)) (π : Fin C → G → Xc) {μ ν ρ : Measure G}
    (hμ : ∀ c, Integrable (hk c).kolmogorovFeature (μ.map (π c)))
    (hν : ∀ c, Integrable (hk c).kolmogorovFeature (ν.map (π c)))
    (hρ : ∀ c, Integrable (hk c).kolmogorovFeature (ρ.map (π c))) :
    gmmdDist hk π μ ρ ≤ gmmdDist hk π μ ν + gmmdDist hk π ν ρ := by
  rw [gmmdDist_def, gmmdDist_def, gmmdDist_def, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun c _ ↦ mmdDist_triangle (hk c) (hμ c) (hν c) (hρ c))
    (inv_nonneg.mpr (Nat.cast_nonneg C))

/-- Pushforward of a finite mixture measure commutes with measurable maps. -/
theorem map_mixtureMeasure {T : ℕ} (κ : Fin T → ℝ) (μ : Fin T → Measure G)
    {f : G → Xc} (hf : Measurable f) :
    (mixtureMeasure κ μ).map f = mixtureMeasure κ (fun t ↦ (μ t).map f) := by
  rw [mixtureMeasure_def, mixtureMeasure_def]
  refine Measure.ext fun s hs ↦ ?_
  simp [Measure.map_apply hf hs]

/-- Multi-source G-MMD convexity bound (Eq. (597)): for any `t : Fin T`, the G-MMD between source
`S_{tr}^t` and the convex mixture `\overline{T_{in}} = ∑_{t'} κ_{t'} S_{tr}^{t'}` is bounded by
the supremum pairwise G-MMD across source pairs. -/
theorem gmmdDist_le_sup_pairwise {C T : ℕ} (hT : Nonempty (Fin T))
    {k : Fin C → Xc → Xc → ℝ} (hk : ∀ c, Matrix.PosSemidef (k c))
    {π : Fin C → G → Xc} (hπ : ∀ c, Measurable (π c))
    {κ : Fin T → ℝ} (hκ0 : ∀ t, 0 ≤ κ t) (hκ1 : ∑ t : Fin T, κ t = 1)
    {μ : Fin T → Measure G}
    (hμ : ∀ c t, Integrable (hk c).kolmogorovFeature ((μ t).map (π c))) (t : Fin T) :
    gmmdDist hk π (μ t) (mixtureMeasure κ μ) ≤
      (Finset.univ : Finset (Fin T × Fin T)).sup' (Finset.univ_nonempty_iff.mpr inferInstance)
        (fun p ↦ gmmdDist hk π (μ p.1) (μ p.2)) := by
  let M : ℝ := (Finset.univ : Finset (Fin T × Fin T)).sup'
    (Finset.univ_nonempty_iff.mpr inferInstance) (fun p ↦ gmmdDist hk π (μ p.1) (μ p.2))
  have hle_M : ∀ p : Fin T × Fin T, gmmdDist hk π (μ p.1) (μ p.2) ≤ M := fun p ↦
    Finset.le_sup' (fun q : Fin T × Fin T ↦ gmmdDist hk π (μ q.1) (μ q.2)) (Finset.mem_univ p)
  have hchannel : ∀ c : Fin C,
      mmdDist (hk c) ((μ t).map (π c)) ((mixtureMeasure κ μ).map (π c)) ≤
        ∑ t' : Fin T, κ t' * mmdDist (hk c) ((μ t).map (π c)) ((μ t').map (π c)) := by
    intro c
    have hμBar := integrable_mixtureMeasure (hk c) κ (hμ c)
    rw [map_mixtureMeasure κ μ (hπ c),
      mmdDist_eq_norm_kernelMeanEmbedding_sub (hk c) (hμ c t) hμBar,
      kernelMeanEmbedding_mixtureMeasure (hk c) hκ0 (hμ c)]
    have hdecomp :
        (hk c).kernelMeanEmbedding ((μ t).map (π c)) -
            ∑ t' : Fin T, κ t' • (hk c).kernelMeanEmbedding ((μ t').map (π c)) =
          ∑ t' : Fin T, κ t' • ((hk c).kernelMeanEmbedding ((μ t).map (π c)) -
            (hk c).kernelMeanEmbedding ((μ t').map (π c))) := by
      calc
        (hk c).kernelMeanEmbedding ((μ t).map (π c)) -
            ∑ t' : Fin T, κ t' • (hk c).kernelMeanEmbedding ((μ t').map (π c))
            = (∑ t' : Fin T, κ t') • (hk c).kernelMeanEmbedding ((μ t).map (π c)) -
                ∑ t' : Fin T, κ t' • (hk c).kernelMeanEmbedding ((μ t').map (π c)) := by
              rw [hκ1, one_smul]
        _ = ∑ t' : Fin T, κ t' • (hk c).kernelMeanEmbedding ((μ t).map (π c)) -
                ∑ t' : Fin T, κ t' • (hk c).kernelMeanEmbedding ((μ t').map (π c)) := by
              rw [Finset.sum_smul]
        _ = ∑ t' : Fin T, (κ t' • (hk c).kernelMeanEmbedding ((μ t).map (π c)) -
                κ t' • (hk c).kernelMeanEmbedding ((μ t').map (π c))) := by
              rw [← Finset.sum_sub_distrib]
        _ = ∑ t' : Fin T, κ t' • ((hk c).kernelMeanEmbedding ((μ t).map (π c)) -
                (hk c).kernelMeanEmbedding ((μ t').map (π c))) := by
              refine Finset.sum_congr rfl fun t' _ ↦ (smul_sub _ _ _).symm
    rw [hdecomp]
    calc
      ‖∑ t' : Fin T, κ t' • ((hk c).kernelMeanEmbedding ((μ t).map (π c)) -
          (hk c).kernelMeanEmbedding ((μ t').map (π c)))‖
          ≤ ∑ t' : Fin T, ‖κ t' • ((hk c).kernelMeanEmbedding ((μ t).map (π c)) -
              (hk c).kernelMeanEmbedding ((μ t').map (π c)))‖ := norm_sum_le _ _
      _ = ∑ t' : Fin T, κ t' * mmdDist (hk c) ((μ t).map (π c)) ((μ t').map (π c)) := by
            refine Finset.sum_congr rfl fun t' _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hκ0 t'),
              mmdDist_eq_norm_kernelMeanEmbedding_sub (hk c) (hμ c t) (hμ c t')]
  rw [gmmdDist_def]
  calc
    (C : ℝ)⁻¹ * ∑ c : Fin C, mmdDist (hk c) ((μ t).map (π c)) ((mixtureMeasure κ μ).map (π c))
        ≤ (C : ℝ)⁻¹ * ∑ c : Fin C,
            ∑ t' : Fin T, κ t' * mmdDist (hk c) ((μ t).map (π c)) ((μ t').map (π c)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hchannel c)
            (inv_nonneg.mpr (Nat.cast_nonneg C))
    _ = ∑ t' : Fin T, κ t' * gmmdDist hk π (μ t) (μ t') := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t' _ ↦ ?_
          rw [gmmdDist_def, ← Finset.mul_sum, ← mul_assoc, mul_comm (C : ℝ)⁻¹ (κ t'), mul_assoc]
    _ ≤ ∑ t' : Fin T, κ t' * M :=
          Finset.sum_le_sum fun t' _ ↦ mul_le_mul_of_nonneg_left (hle_M (t, t')) (hκ0 t')
    _ = (∑ t' : Fin T, κ t') * M := by rw [← Finset.sum_mul]
    _ = M := by rw [hκ1, one_mul]

/-- Expected pairwise disagreement risk `R_μ[g₁, g₂] = E_{x ∼ μ}[ℓ(g₁(x), g₂(x))]` (Appendix A). -/
noncomputable def pairRisk {Y : Type*} (μ : Measure G) (ℓ : Y → Y → ℝ) (g₁ g₂ : G → Y) : ℝ :=
  ∫ x, ℓ (g₁ x) (g₂ x) ∂μ

theorem pairRisk_def {Y : Type*} (μ : Measure G) (ℓ : Y → Y → ℝ) (g₁ g₂ : G → Y) :
    pairRisk μ ℓ g₁ g₂ = ∫ x, ℓ (g₁ x) (g₂ x) ∂μ := by
  rfl

private theorem integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (ν : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (ν : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ x, ∑ i ∈ s, f i x ∂ν = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real ν s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Lemma 1** (Domain adaptation risk transfer bound, Appendix A, Lemma 5.3 of Redko et al.
2019): when the disagreement loss `ℓ(g*(x), g(x))` decomposes across the `C` feature channels
into unit-ball RKHS functions `h_c ∈ H_{k_c}` (`‖h_c‖ ≤ 1`), the target-domain disagreement risk
is bounded by the source-domain disagreement risk plus `d_{G-MMD}(S_{tr}^t, T_{in})`. -/
theorem risk_transfer_le_gmmd {C : ℕ} {Y : Type*}
    {k : Fin C → Xc → Xc → ℝ} (hk : ∀ c, Matrix.PosSemidef (k c))
    {π : Fin C → G → Xc} (hπ : ∀ c, Measurable (π c))
    {μ ν : Measure G}
    (hμ : ∀ c, Integrable (hk c).kolmogorovFeature (μ.map (π c)))
    (hν : ∀ c, Integrable (hk c).kolmogorovFeature (ν.map (π c)))
    {ℓ : Y → Y → ℝ} {gStar g : G → Y}
    (hloss : ∃ h : ∀ c : Fin C, (hk c).KolmogorovSpace,
      (∀ c, ‖h c‖ ≤ 1) ∧
      ∀ x : G, ℓ (gStar x) (g x) =
        (C : ℝ)⁻¹ * ∑ c : Fin C, ⟪h c, (hk c).kolmogorovFeature (π c x)⟫_ℝ) :
    pairRisk ν ℓ gStar g ≤ pairRisk μ ℓ gStar g + gmmdDist hk π μ ν := by
  obtain ⟨h, hh_norm, hh_eq⟩ := hloss
  have hint_map_μ : ∀ c : Fin C,
      Integrable (fun u ↦ ⟪h c, (hk c).kolmogorovFeature u⟫_ℝ) (μ.map (π c)) := fun c ↦ by
    simpa [innerSL_apply_apply] using (innerSL ℝ (h c)).integrable_comp (hμ c)
  have hint_map_ν : ∀ c : Fin C,
      Integrable (fun u ↦ ⟪h c, (hk c).kolmogorovFeature u⟫_ℝ) (ν.map (π c)) := fun c ↦ by
    simpa [innerSL_apply_apply] using (innerSL ℝ (h c)).integrable_comp (hν c)
  have hint_μ : ∀ c : Fin C,
      Integrable (fun x ↦ ⟪h c, (hk c).kolmogorovFeature (π c x)⟫_ℝ) μ :=
    fun c ↦ (integrable_map_measure (hint_map_μ c).aestronglyMeasurable
      (hπ c).aemeasurable).mp (hint_map_μ c)
  have hint_ν : ∀ c : Fin C,
      Integrable (fun x ↦ ⟪h c, (hk c).kolmogorovFeature (π c x)⟫_ℝ) ν :=
    fun c ↦ (integrable_map_measure (hint_map_ν c).aestronglyMeasurable
      (hπ c).aemeasurable).mp (hint_map_ν c)
  have hrisk_μ : pairRisk μ ℓ gStar g =
      (C : ℝ)⁻¹ * ∑ c : Fin C, ∫ u, ⟪h c, (hk c).kolmogorovFeature u⟫_ℝ ∂(μ.map (π c)) := by
    rw [pairRisk_def]
    simp_rw [hh_eq]
    rw [integral_const_mul, integral_finset_sum_real μ Finset.univ _ (fun c _ ↦ hint_μ c)]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact (integral_map (hπ c).aemeasurable (hint_map_μ c).aestronglyMeasurable).symm
  have hrisk_ν : pairRisk ν ℓ gStar g =
      (C : ℝ)⁻¹ * ∑ c : Fin C, ∫ u, ⟪h c, (hk c).kolmogorovFeature u⟫_ℝ ∂(ν.map (π c)) := by
    rw [pairRisk_def]
    simp_rw [hh_eq]
    rw [integral_const_mul, integral_finset_sum_real ν Finset.univ _ (fun c _ ↦ hint_ν c)]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact (integral_map (hπ c).aemeasurable (hint_map_ν c).aestronglyMeasurable).symm
  have hdiff : pairRisk ν ℓ gStar g - pairRisk μ ℓ gStar g ≤ gmmdDist hk π μ ν := by
    rw [hrisk_ν, hrisk_μ, gmmdDist_def, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg C))
    have hneg : ‖-h c‖ ≤ 1 := by simpa using hh_norm c
    rw [mmdDist_eq_norm_kernelMeanEmbedding_sub (hk c) (hμ c) (hν c),
      integral_inner_kolmogorovFeature (hk c) (hμ c) (h c),
      integral_inner_kolmogorovFeature (hk c) (hν c) (h c)]
    calc
      ⟪h c, (hk c).kernelMeanEmbedding (ν.map (π c))⟫_ℝ -
          ⟪h c, (hk c).kernelMeanEmbedding (μ.map (π c))⟫_ℝ
          = ⟪-h c, (hk c).kernelMeanEmbedding (μ.map (π c)) -
              (hk c).kernelMeanEmbedding (ν.map (π c))⟫_ℝ := by
            rw [inner_sub_right, inner_neg_left, inner_neg_left]
            ring
      _ ≤ ‖-h c‖ * ‖(hk c).kernelMeanEmbedding (μ.map (π c)) -
            (hk c).kernelMeanEmbedding (ν.map (π c))‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖(hk c).kernelMeanEmbedding (μ.map (π c)) -
            (hk c).kernelMeanEmbedding (ν.map (π c))‖ :=
            mul_le_mul_of_nonneg_right hneg (norm_nonneg _)
      _ = ‖(hk c).kernelMeanEmbedding (μ.map (π c)) -
            (hk c).kernelMeanEmbedding (ν.map (π c))‖ := one_mul _
  linarith

end GMMD

end Papers.arxiv_2412_09629
