module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Michael M. H. Pang,
   "Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and
   annuli", arXiv:2408.01884, https://arxiv.org/abs/2408.01884, DOI:
   https://doi.org/10.1112/blms.70063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01884.SphericalLaplacian

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Weighted Annulus Parseval Identity and `L²(ℝ^n)` Laplacian Series

This module formalizes the power-weighted Parseval identity on multi-dimensional annuli and the
`L²(ℝ^n)` orthogonal spherical-harmonic series expansion of `-Δf` (Lemma 4.2 `(ii)`, eq.
`\lb{4.10}`) from Section 4 of Fritz Gesztesy and Michael M. H. Pang, *Optimal Power-Weighted
Birman--Hardy--Rellich-type Inequalities on Finite Intervals and Annuli* (`arXiv:2408.01884`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.01884».hasSum_setIntegral_annulus_rpow_mul_norm_sq`,
  `Papers.«arxiv-2408.01884».summable_setIntegral_Ioo_rpow_mul_norm_sphericalMode_sq`,
  `Papers.«arxiv-2408.01884».setIntegral_annulus_rpow_mul_norm_sq_eq_tsum`,
  `Papers.«arxiv-2408.01884».summable_setIntegral_Ioo_rpow_mul_sphericalMode_sq`,
  `Papers.«arxiv-2408.01884».setIntegral_annulus_rpow_mul_sq_eq_tsum`:
  power-weighted Parseval identities on `annulusSet n r₁ r₂` over `[RCLike 𝕜]` and `ℝ`.
* `Papers.«arxiv-2408.01884».memLp_neg_laplacian_of_compactSupport`,
  `Papers.«arxiv-2408.01884».hasSum_neg_laplacian_sphericalHarmonicMode`,
  `Papers.«arxiv-2408.01884».hasSum_neg_laplacian_sphericalHarmonicMode_real`:
  `L²(ℝ^n)` orthogonal spherical harmonic series expansion of `-Δf` (Lemma `\lb{l4.2}` `(ii)`).

## Source correspondence

Formalizes lines 986--994 of `main.tex` (`arXiv:2408.01884`):
* Lemma 4.2 `(ii)` (`\lb{l4.2}`, eq. `\lb{4.10}`) and weighted annulus Parseval:
  `hasSum_setIntegral_annulus_rpow_mul_norm_sq`, `setIntegral_annulus_rpow_mul_norm_sq_eq_tsum`,
  `setIntegral_annulus_rpow_mul_sq_eq_tsum`, `hasSum_neg_laplacian_sphericalHarmonicMode`,
  `hasSum_neg_laplacian_sphericalHarmonicMode_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01884

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Laplacian RealInnerProductSpace Topology

/-! ### Weighted Parseval identity on multi-dimensional annuli -/

private lemma norm_smul_sphere_pos {n : ℕ} {r : ℝ} (hr : 0 < r)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ = r := by
  rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.le]

private lemma hasSum_sphere_parseval_real {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      g (r • (θ : EuclideanSpace ℝ (Fin n)))) :
    HasSum (fun p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
        (sphericalMode g p.1 p.2 r) ^ 2)
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (g (r • (θ : EuclideanSpace ℝ (Fin n)))) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  let μs := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let u : Lp ℝ 2 μs := ContinuousMap.toLp 2 μs ℝ ⟨_, hg⟩
  let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin n)
  have hinner : ∀ p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j),
      ⟪u, b p⟫_ℝ * ⟪b p, u⟫_ℝ = (sphericalMode g p.1 p.2 r) ^ 2 := fun p ↦ by
    have hip : ⟪b p, u⟫_ℝ = sphericalMode g p.1 p.2 r := by
      rw [(toLp_sphericalHarmonicBasisFun n p.1 p.2).symm, inner_toSphere_toLp_eq_integral,
        sphericalMode_of_pos_real g p.1 p.2 hr]; rfl
    rw [real_inner_comm (b p) u, hip, sq]
  have hnorm : ⟪u, u⟫_ℝ = ∫ θ, (g (r • (θ : EuclideanSpace ℝ (Fin n)))) ^ 2 ∂μs := by
    rw [inner_toSphere_toLp_eq_integral]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)
  simpa only [hinner, hnorm] using b.hasSum_inner_mul_inner u u

private lemma continuousOn_Icc_integral_toSphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] {n : ℕ} {r₁ r₂ : ℝ}
    {F : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → E}
    (hF : Continuous fun p : Set.Icc r₁ r₂ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      F (p.1 : ℝ) p.2) :
    ContinuousOn (fun r : ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, F r θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) (Set.Icc r₁ r₂) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (f := fun x : Set.Icc r₁ r₂ ↦ F (x : ℝ)) hF isCompact_univ
  simp only [Measure.restrict_univ] at hcont
  exact hcont.congr fun x ↦ by simp only [Set.domRestrict_apply]

/-- Weighted Parseval `HasSum` identity on `annulusSet n r₁ r₂` (`0 < r₁ < r₂`) for functions
`g : ℝ^n → 𝕜` (`[RCLike 𝕜]`) continuous on the closed shell `closedBall 0 r₂ \ ball 0 r₁`. -/
theorem hasSum_setIntegral_annulus_rpow_mul_norm_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (β : ℝ) {g : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hg : ContinuousOn g (Metric.closedBall 0 r₂ \ Metric.ball 0 r₁)) :
    HasSum (fun p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
        ∫ r in Set.Ioo r₁ r₂, r ^ (β + (n : ℝ) - 1) * ‖sphericalMode g p.1 p.2 r‖ ^ 2)
      (∫ x in annulusSet n r₁ r₂, ‖x‖ ^ β * ‖g x‖ ^ 2) := by
  have hn1 : 1 ≤ n := NeZero.pos n
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ \ Metric.ball 0 r₁
  have hsub_S : annulusSet n r₁ r₂ ⊆ S := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := mem_annulusSet.mp hx
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact h2.le,
      by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact h1.le⟩
  have hsmul_mem : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      r • (θ : EuclideanSpace ℝ (Fin n)) ∈ S := fun r hr θ ↦ by
    have hnorm := norm_smul_sphere_pos (hr₁.trans_le hr.1) θ
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hr.2,
      by rw [Metric.mem_ball, dist_zero_right, hnorm, not_lt]; exact hr.1⟩
  have hg_prod : Continuous fun q : Set.Icc r₁ r₂ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      g ((q.1 : ℝ) • (q.2 : EuclideanSpace ℝ (Fin n))) :=
    hg.comp_continuous ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)) fun q ↦ hsmul_mem q.1.1 q.1.2 q.2
  let F : (Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j)) → ℝ → ℝ :=
    fun p r ↦ r ^ (β + (n : ℝ) - 1) * ‖sphericalMode g p.1 p.2 r‖ ^ 2
  let f_rad : ℝ → ℝ := fun r ↦ r ^ (β + (n : ℝ) - 1) *
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖g (r • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ 2
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hF_meas : ∀ p, AEStronglyMeasurable (F p) (volume.restrict (Set.Ioo r₁ r₂)) := fun p ↦
    ((continuousOn_id.rpow_const fun _ (hr : _ ∈ Set.Ioo r₁ r₂) ↦ Or.inl (hr₁.trans hr.1).ne').mul
      ((((continuousOn_Icc_integral_toSphere
        (((sphericalHarmonicBasisFun n p.1 p.2).continuous.comp continuous_snd).smul
          hg_prod)).congr fun _ hr ↦ sphericalMode_of_pos g p.1 p.2 (hr₁.trans_le hr.1)).mono
        Set.Ioo_subset_Icc_self).norm.pow 2)).aestronglyMeasurable measurableSet_Ioo
  have hpt_sum : ∀ r ∈ Set.Ioo r₁ r₂, HasSum (fun p ↦ F p r) (f_rad r) := fun r hr ↦ by
    have hgr_cont : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        g (r • (θ : EuclideanSpace ℝ (Fin n))) :=
      hg.comp_continuous (continuous_ray_sphere r) fun θ ↦ hsmul_mem r ⟨hr.1.le, hr.2.le⟩ θ
    have hcomb := ((hasSum_sphere_parseval_real (g := fun x ↦ RCLike.re (g x)) (hr₁.trans hr.1)
      ((RCLike.reCLM (K := 𝕜)).continuous.comp hgr_cont)).add
      (hasSum_sphere_parseval_real (g := fun x ↦ RCLike.im (g x)) (hr₁.trans hr.1)
        ((RCLike.imCLM (K := 𝕜)).continuous.comp hgr_cont))).mul_left (r ^ (β + (n : ℝ) - 1))
    rw [show (fun p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
        r ^ (β + (n : ℝ) - 1) * ((sphericalMode (fun x ↦ RCLike.re (g x)) p.1 p.2 r) ^ 2 +
          (sphericalMode (fun x ↦ RCLike.im (g x)) p.1 p.2 r) ^ 2)) = fun p ↦ F p r from
      funext fun p ↦ by rw [← norm_sphericalMode_sq_eq_re_add_im hgr_cont]] at hcomb
    have hrhs_eq : r ^ (β + (n : ℝ) - 1) *
        ((∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, RCLike.re (g (r • ↑θ)) ^ 2
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) +
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, RCLike.im (g (r • ↑θ)) ^ 2
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) = f_rad r := by
      dsimp only [f_rad]; congr 1
      have hre : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          RCLike.re (g (r • ↑θ)) ^ 2)
          (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
        integrable_toSphere_of_continuous
          (((RCLike.reCLM (K := 𝕜)).continuous.comp hgr_cont).pow 2)
      have him : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          RCLike.im (g (r • ↑θ)) ^ 2)
          (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
        integrable_toSphere_of_continuous
          (((RCLike.imCLM (K := 𝕜)).continuous.comp hgr_cont).pow 2)
      rw [← integral_add hre him]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [RCLike.norm_sq_eq_def, sq, sq])
    rwa [hrhs_eq] at hcomb
  have hf_rad_int : IntegrableOn f_rad (Set.Ioo r₁ r₂) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hr₁₂.le).mp
      (((continuousOn_id.rpow_const fun _ (hr : _ ∈ Set.Icc r₁ r₂) ↦
        Or.inl (hr₁.trans_le hr.1).ne').mul
        (continuousOn_Icc_integral_toSphere (hg_prod.norm.pow 2))).intervalIntegrable_of_Icc
        hr₁₂.le)).mono_set Set.Ioo_subset_Icc_self
  have hdom : HasSum (fun p ↦ ∫ r in Set.Ioo r₁ r₂, F p r) (∫ r in Set.Ioo r₁ r₂, f_rad r) := by
    refine hasSum_integral_of_dominated_convergence F hF_meas ?_ ?_
      (hf_rad_int.congr_fun (fun r hr ↦ (hpt_sum r hr).tsum_eq.symm) measurableSet_Ioo) ?_
    · intro p; filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hr₁.trans hr.1).le _) (sq_nonneg _))]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr; exact (hpt_sum r hr).summable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr; exact hpt_sum r hr
  have hann_int : IntegrableOn (fun x ↦ ‖x‖ ^ β * ‖g x‖ ^ 2) (annulusSet n r₁ r₂) volume :=
    (((continuousOn_id.norm.rpow_const fun x (hx : x ∈ S) ↦ Or.inl (hr₁.trans_le (by
      have hnb := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at hnb)).ne').mul
      (hg.norm.pow 2)).integrableOn_compact
      ((isCompact_closedBall 0 r₂).diff Metric.isOpen_ball)).mono_set hsub_S
  have hann_eq : ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ β * ‖g x‖ ^ 2 =
      ∫ r in Set.Ioo r₁ r₂, f_rad r := by
    rw [setIntegral_annulusSet_eq_integral_Ioo_integral_toSphere hn1 hr₁.le hann_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hrpos : 0 < r := hr₁.trans hr.1
    dsimp only [f_rad]; simp_rw [norm_smul_sphere_pos hrpos]
    rw [MeasureTheory.integral_const_mul, smul_eq_mul, ← mul_assoc]; congr 1
    rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hrpos, Nat.cast_pred hn1]; congr 1; ring
  rwa [← hann_eq] at hdom

/-- Summability of the power-weighted radial mode integrals over `(r₁, r₂)`. -/
theorem summable_setIntegral_Ioo_rpow_mul_norm_sphericalMode_sq {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} [NeZero n] {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (β : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hg : ContinuousOn g (Metric.closedBall 0 r₂ \ Metric.ball 0 r₁)) :
    Summable (fun p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
      ∫ r in Set.Ioo r₁ r₂, r ^ (β + (n : ℝ) - 1) * ‖sphericalMode g p.1 p.2 r‖ ^ 2) :=
  (hasSum_setIntegral_annulus_rpow_mul_norm_sq hr₁ hr₁₂ β hg).summable

/-- Power-weighted Parseval identity on `annulusSet n r₁ r₂` (`[RCLike 𝕜]`). -/
theorem setIntegral_annulus_rpow_mul_norm_sq_eq_tsum {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (β : ℝ) {g : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hg : ContinuousOn g (Metric.closedBall 0 r₂ \ Metric.ball 0 r₁)) :
    ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ β * ‖g x‖ ^ 2 =
      ∑' p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j),
        ∫ r in Set.Ioo r₁ r₂, r ^ (β + (n : ℝ) - 1) * ‖sphericalMode g p.1 p.2 r‖ ^ 2 :=
  (hasSum_setIntegral_annulus_rpow_mul_norm_sq hr₁ hr₁₂ β hg).tsum_eq.symm

/-- Summability of the power-weighted real radial mode integrals over `(r₁, r₂)`. -/
theorem summable_setIntegral_Ioo_rpow_mul_sphericalMode_sq {n : ℕ} [NeZero n] {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (β : ℝ) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContinuousOn g (Metric.closedBall 0 r₂ \ Metric.ball 0 r₁)) :
    Summable (fun p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
      ∫ r in Set.Ioo r₁ r₂, r ^ (β + (n : ℝ) - 1) * (sphericalMode g p.1 p.2 r) ^ 2) := by
  simpa [Real.norm_eq_abs, sq_abs] using
    summable_setIntegral_Ioo_rpow_mul_norm_sphericalMode_sq hr₁ hr₁₂ β hg

/-- Power-weighted Parseval identity on `annulusSet n r₁ r₂` for real-valued functions. -/
theorem setIntegral_annulus_rpow_mul_sq_eq_tsum {n : ℕ} [NeZero n] {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (β : ℝ) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContinuousOn g (Metric.closedBall 0 r₂ \ Metric.ball 0 r₁)) :
    ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ β * (g x) ^ 2 =
      ∑' p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j),
        ∫ r in Set.Ioo r₁ r₂, r ^ (β + (n : ℝ) - 1) * (sphericalMode g p.1 p.2 r) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using
    setIntegral_annulus_rpow_mul_norm_sq_eq_tsum hr₁ hr₁₂ β hg

/-! ### `L²(ℝ^n)` orthogonal series expansion of `-Δf` -/

/-- For any compactly supported `C²` function `f : ℝ^n → 𝕜`, `-Δf` belongs to `L²(ℝ^n)`. -/
theorem memLp_neg_laplacian_of_compactSupport {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) :
    MemLp (-Δ f) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  hf.continuous_laplacian.neg.memLp_of_hasCompactSupport hsupp.laplacian.neg

private lemma radialBesselOpScalar_sphericalMode_eq_fun {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f) (h0 : 0 ∉ tsupport f) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    radialBesselOpScalar n (sphereLaplacePosEig n j) (sphericalMode f j ℓ) =
      sphericalMode (-Δ f) j ℓ := by
  ext r; by_cases hr : 0 < r
  · exact (sphericalMode_neg_laplacian_eq_radialBesselOpScalar hf j ℓ hr).symm
  · have hr_not : r ∉ tsupport (sphericalMode f j ℓ) :=
      fun h ↦ hr (tsupport_sphericalMode_subset_Ioi h0 j ℓ h)
    have hev : sphericalMode f j ℓ =ᶠ[𝓝 r] 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hr_not] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    have hev_p : (fun s : ℝ ↦ (s ^ ((n : ℝ) - 1)) • deriv (sphericalMode f j ℓ) s) =ᶠ[𝓝 r] 0 := by
      filter_upwards [hev.eventually_nhds] with s hs
      simp [show deriv (sphericalMode f j ℓ) s = 0 by simpa using Filter.EventuallyEq.deriv_eq hs]
    rw [radialBesselOpScalar_def, show deriv (fun s : ℝ ↦
        (s ^ ((n : ℝ) - 1)) • deriv (sphericalMode f j ℓ) s) r = 0 by simpa using hev_p.deriv_eq,
      image_eq_zero_of_notMem_tsupport hr_not,
      sphericalMode_of_nonpos (-Δ f) j ℓ (le_of_not_gt hr)]; simp

private lemma continuous_and_hasCompactSupport_modeFun {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j)) {R : ℝ → 𝕜}
    (hR : Continuous R) (hts : tsupport R ⊆ Set.Ioo r₁ r₂) :
    Continuous (sphericalHarmonicModeFun j ℓ R) ∧
      (∀ x ∉ annulusSet n r₁ r₂, sphericalHarmonicModeFun j ℓ R x = 0) ∧
      HasCompactSupport (sphericalHarmonicModeFun j ℓ R) := by
  obtain ⟨p, hp_mem, hp_eval⟩ :=
    MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (sphericalHarmonicBasisFun_mem n j ℓ)
  obtain ⟨hp_hom, _⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp_mem
  let P : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ MvPolynomial.eval y p
  let M := sphericalHarmonicModeFun j ℓ R
  have hout : ∀ x ∉ annulusSet n r₁ r₂, M x = 0 := fun x hx ↦ by
    dsimp only [M]; rw [sphericalHarmonicModeFun_def]; split_ifs with hx0
    · rfl
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (mem_annulusSet.mpr (hts h))]
  have hM_cont : Continuous M := by
    rw [continuous_iff_continuousAt]; intro x; by_cases hx0 : x = 0
    · subst hx0
      refine (continuousAt_const :
          ContinuousAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : 𝕜)) 0).congr ?_
      filter_upwards [Metric.ball_mem_nhds 0 hr₁] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact (hout y fun h ↦ lt_irrefl r₁ ((mem_annulusSet.mp h).1.trans hy)).symm
    · have hev : M =ᶠ[𝓝 x] fun y ↦ ((‖y‖ ^ j)⁻¹ * P y) • R ‖y‖ := by
        filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
        have hP_y : P y = ‖y‖ ^ j * sphericalHarmonicBasisFun n j ℓ
            ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hy)⟩ := by
          rw [← hp_eval]; exact hp_hom.eval_eq_norm_pow_mul_sphereEval hy
        dsimp only [M]; rw [sphericalHarmonicModeFun_def]; split_ifs with hy0
        · exact absurd hy0 hy
        · rw [hP_y, inv_mul_cancel_left₀ (pow_ne_zero j (norm_ne_zero_iff.mpr hy))]
      exact ((((continuous_norm.pow j).continuousAt.inv₀
        (pow_ne_zero j (norm_ne_zero_iff.mpr hx0))).mul
        (contDiff_eval_euclidean p).continuous.continuousAt).smul
        (hR.continuousAt.comp continuous_norm.continuousAt)).congr hev.symm
  refine ⟨hM_cont, hout, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂) fun x hx ↦ ?_⟩
  have hann : x ∈ annulusSet n r₁ r₂ := Classical.byContradiction fun hn ↦ hx (hout x hn)
  rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusSet.mp hann).2.le

/-- Each ambient radial-Bessel spherical harmonic mode of `f` belongs to `L²(ℝ^n)`
(`[RCLike 𝕜]`). -/
theorem memLp_sphericalHarmonicModeFun_radialBesselOpScalar {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} [NeZero n] {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) {f : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hf : ContDiff ℝ 2 f) (hts : tsupport f ⊆ annulusSet n r₁ r₂) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    MemLp (sphericalHarmonicModeFun j ℓ
      (radialBesselOpScalar n (sphereLaplacePosEig n j) (sphericalMode f j ℓ))) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hts_Δ : tsupport (-Δ f) ⊆ annulusSet n r₁ r₂ := by
    rw [tsupport_neg]; exact (TauCeti.tsupport_laplacian_subset f).trans hts
  have hR_eq := radialBesselOpScalar_sphericalMode_eq_fun hf
    (zero_notMem_tsupport_of_annulus hr₁.le hts) j ℓ
  have hR_cont : Continuous (sphericalMode (-Δ f) j ℓ) := contDiff_zero.mp
    (contDiff_sphericalMode (contDiff_zero.mpr hf.continuous_laplacian.neg)
      (zero_notMem_tsupport_of_annulus hr₁.le hts_Δ) j ℓ)
  obtain ⟨hM_cont, _, hM_supp⟩ := continuous_and_hasCompactSupport_modeFun hr₁ j ℓ
    (hR_eq.symm ▸ hR_cont) (hR_eq.symm ▸ tsupport_sphericalMode_subset_Ioo hts_Δ j ℓ)
  exact hM_cont.memLp_of_hasCompactSupport hM_supp

/-- Each ambient radial-Bessel mode of real-valued `f` belongs to `L²(ℝ^n)`. -/
theorem memLp_sphericalHarmonicModeFun_radialBesselOp {n : ℕ} [NeZero n] {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hts : tsupport f ⊆ annulusSet n r₁ r₂) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    MemLp (sphericalHarmonicModeFun j ℓ
      (radialBesselOp n (sphereLaplacePosEig n j) (sphericalMode f j ℓ))) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  simpa only [show radialBesselOp n (sphereLaplacePosEig n j) (sphericalMode f j ℓ) =
      radialBesselOpScalar n (sphereLaplacePosEig n j) (sphericalMode f j ℓ) from
    funext fun r ↦ (radialBesselOpScalar_real _ _ _ r).symm] using
    memLp_sphericalHarmonicModeFun_radialBesselOpScalar hr₁ hf hts j ℓ

private lemma integral_ofReal_eq {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) : (∫ x, (g x : 𝕜) ∂μ) = ((∫ x, g x ∂μ : ℝ) : 𝕜) :=
  (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm hg

private lemma hasSum_of_orthogonal_inner_eq_norm_sq {ι 𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {u : ι → E} {w : E}
    (hortho : ∀ p q, p ≠ q → inner 𝕜 (u p) (u q) = 0)
    (hinner : ∀ p, inner 𝕜 (u p) w = (‖u p‖ ^ 2 : 𝕜))
    (hsum : HasSum (fun p ↦ ‖u p‖ ^ 2) (‖w‖ ^ 2)) : HasSum u w := by
  classical
  have hsum_ortho : ∀ s : Finset ι,
      inner 𝕜 (∑ p ∈ s, u p) (∑ p ∈ s, u p) = ∑ p ∈ s, (‖u p‖ ^ 2 : 𝕜) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, inner_add_left, inner_add_right,
        inner_add_right, ih, inner_self_eq_norm_sq_to_K, sum_inner, inner_sum,
        Finset.sum_eq_zero fun p hp ↦ hortho a p fun h ↦ ha (h ▸ hp),
        Finset.sum_eq_zero fun p hp ↦ hortho p a fun h ↦ ha (h ▸ hp)]
      ring
  have hnorm_sub : ∀ s : Finset ι, ‖(∑ p ∈ s, u p) - w‖ ^ 2 = ‖w‖ ^ 2 - ∑ p ∈ s, ‖u p‖ ^ 2 := by
    intro s; apply RCLike.ofReal_injective (K := 𝕜)
    have hsw : inner 𝕜 (∑ p ∈ s, u p) w = ∑ p ∈ s, (‖u p‖ ^ 2 : 𝕜) := by
      rw [sum_inner]; exact Finset.sum_congr rfl fun p _ ↦ hinner p
    have hws : inner 𝕜 w (∑ p ∈ s, u p) = ∑ p ∈ s, (‖u p‖ ^ 2 : 𝕜) := by
      rw [← inner_conj_symm, hsw, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [map_pow, RCLike.conj_ofReal]
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, inner_sub_left, inner_sub_right,
      inner_sub_right, hsum_ortho s, hsw, hws, inner_self_eq_norm_sq_to_K]
    simp only [map_sub, map_sum, RCLike.ofReal_pow]; ring
  have hsub_tend := (tendsto_const_nhds (x := ‖w‖ ^ 2)).sub hsum
  rw [sub_self] at hsub_tend
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_zero, Function.comp_def, ← hnorm_sub, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsub_tend

/-- Orthogonal spherical harmonic series expansion of `-Δf` in `L²(ℝ^n; 𝕜)` (`[RCLike 𝕜]`) for
compactly supported `C²` functions on `annulusSet n r₁ r₂` (`0 < r₁ < r₂`). -/
theorem hasSum_neg_laplacian_sphericalHarmonicMode {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} [NeZero n] {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f)
    (hts : tsupport f ⊆ annulusSet n r₁ r₂) :
    HasSum
      (fun p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
        (memLp_sphericalHarmonicModeFun_radialBesselOpScalar hr₁ hf hts p.1 p.2).toLp
          (sphericalHarmonicModeFun p.1 p.2
            (radialBesselOpScalar n (sphereLaplacePosEig n p.1) (sphericalMode f p.1 p.2))))
      ((memLp_neg_laplacian_of_compactSupport hf hsupp).toLp (-Δ f)) := by
  have hn1 : 1 ≤ n := NeZero.pos n
  let R := fun p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
    radialBesselOpScalar n (sphereLaplacePosEig n p.1) (sphericalMode f p.1 p.2)
  let M := fun p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
    sphericalHarmonicModeFun p.1 p.2 (R p)
  let u := fun p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
    (memLp_sphericalHarmonicModeFun_radialBesselOpScalar hr₁ hf hts p.1 p.2).toLp (M p)
  let w := (memLp_neg_laplacian_of_compactSupport hf hsupp).toLp (-Δ f)
  have hts_Δ : tsupport (-Δ f) ⊆ annulusSet n r₁ r₂ := by
    rw [tsupport_neg]; exact (TauCeti.tsupport_laplacian_subset f).trans hts
  have h0_Δ : 0 ∉ tsupport (-Δ f) := zero_notMem_tsupport_of_annulus hr₁.le hts_Δ
  have hR_eq : ∀ p, R p = sphericalMode (-Δ f) p.1 p.2 := fun p ↦
    radialBesselOpScalar_sphericalMode_eq_fun hf (zero_notMem_tsupport_of_annulus hr₁.le hts)
      p.1 p.2
  have hR_c : ∀ p, Continuous (R p) := fun p ↦ (hR_eq p).symm ▸ contDiff_zero.mp
    (contDiff_sphericalMode (contDiff_zero.mpr hf.continuous_laplacian.neg) h0_Δ p.1 p.2)
  have hM_props : ∀ p, Continuous (M p) ∧ (∀ x ∉ annulusSet n r₁ r₂, M p x = 0) ∧
      HasCompactSupport (M p) := fun p ↦ continuous_and_hasCompactSupport_modeFun hr₁ p.1 p.2
    (hR_c p) ((hR_eq p).symm ▸ tsupport_sphericalMode_subset_Ioo hts_Δ p.1 p.2)
  have hcont_r : ∀ p, ContinuousOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) * ‖R p r‖ ^ 2)
      (Set.Icc r₁ r₂) := fun p ↦
    (continuousOn_id.rpow_const fun _ (hr : _ ∈ Set.Icc r₁ r₂) ↦
      Or.inl (hr₁.trans_le hr.1).ne').mul ((hR_c p).continuousOn.norm.pow 2)
  have hinner_mode : ∀ p, ∀ {g : EuclideanSpace ℝ (Fin n) → 𝕜}, Continuous g →
      (hg_lp : MemLp g 2 volume) →
      inner 𝕜 (u p) (hg_lp.toLp g) = ∫ r in Set.Ioo r₁ r₂,
        ((r ^ ((n : ℝ) - 1) : ℝ) : 𝕜) * (starRingEnd 𝕜 (R p r) * sphericalMode g p.1 p.2 r) := by
    intro p g hg_c hg_lp; rw [L2.inner_def]
    obtain ⟨hMc, hMout, hMs⟩ := hM_props p
    have hae : (fun x ↦ inner 𝕜 ((u p : EuclideanSpace ℝ (Fin n) → 𝕜) x)
        ((hg_lp.toLp g : EuclideanSpace ℝ (Fin n) → 𝕜) x)) =ᵐ[volume]
        fun x ↦ inner 𝕜 (M p x) (g x) := by
      filter_upwards [(memLp_sphericalHarmonicModeFun_radialBesselOpScalar hr₁ hf hts p.1
        p.2).coeFn_toLp, hg_lp.coeFn_toLp] with x hp hg'; rw [hp, hg']
    have hint : Integrable (fun x ↦ inner 𝕜 (M p x) (g x)) volume :=
      (continuous_inner.comp (hMc.prodMk hg_c)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hMs fun x hx ↦ Classical.byContradiction
          fun hn ↦ hx (by simp [image_eq_zero_of_notMem_tsupport hn]))
    have hrestrict : ∫ x, inner 𝕜 (M p x) (g x) =
        ∫ x in annulusSet n r₁ r₂, inner 𝕜 (M p x) (g x) := by
      rw [← MeasureTheory.integral_indicator (isOpen_annulusSet n r₁ r₂).measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ annulusSet n r₁ r₂ <;> simp [hx, hMout x]
    rw [integral_congr_ae hae, hrestrict,
      setIntegral_annulusSet_eq_integral_Ioo_integral_toSphere hn1 hr₁.le hint.integrableOn]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hrpos : 0 < r := hr₁.trans hr.1
    simp_rw [show ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        inner 𝕜 (M p (r • ↑θ)) (g (r • ↑θ)) = starRingEnd 𝕜 (R p r) *
          ((sphericalHarmonicBasisFun n p.1 p.2 θ : ℝ) • g (r • ↑θ)) from fun θ ↦ by
      simp only [M, sphericalHarmonicModeFun_smul_sphere _ _ _ hrpos, RCLike.inner_apply,
        RCLike.real_smul_eq_coe_mul, map_mul, RCLike.conj_ofReal]; ring]
    rw [MeasureTheory.integral_const_mul, ← sphericalMode_of_pos g p.1 p.2 hrpos,
      RCLike.real_smul_eq_coe_mul, ← Real.rpow_natCast, Nat.cast_pred hn1]
  have hmode_M : ∀ p q {r : ℝ}, 0 < r →
      sphericalMode (M q) p.1 p.2 r = if p = q then R p r else 0 := by
    intro p q r hrpos; rw [sphericalMode_of_pos (M q) p.1 p.2 hrpos]
    simp_rw [show ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (sphericalHarmonicBasisFun n p.1 p.2 θ : ℝ) • M q (r • ↑θ) = R q r *
          (((sphericalHarmonicBasisFun n p.1 p.2 θ *
            sphericalHarmonicBasisFun n q.1 q.2 θ : ℝ) : 𝕜)) from fun θ ↦ by
      simp only [M, sphericalHarmonicModeFun_smul_sphere _ _ _ hrpos,
        RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]; ring]
    have hint_prod : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        sphericalHarmonicBasisFun n p.1 p.2 θ * sphericalHarmonicBasisFun n q.1 q.2 θ)
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      integrable_toSphere_of_continuous ((sphericalHarmonicBasisFun n p.1 p.2).continuous.mul
        (sphericalHarmonicBasisFun n q.1 q.2).continuous)
    rw [MeasureTheory.integral_const_mul, integral_ofReal_eq hint_prod,
      integral_sphericalHarmonicBasisFun_mul]
    rcases p with ⟨jp, ℓp⟩; rcases q with ⟨jq, ℓq⟩
    by_cases hpq : (⟨jp, ℓp⟩ : Σ j, Fin (sphericalHarmonicMultiplicity n j)) = ⟨jq, ℓq⟩
    · cases hpq; simp
    · simp [hpq]
  have hortho_norm : ∀ p q, inner 𝕜 (u p) (u q) =
      if p = q then (((∫ r in Set.Ioo r₁ r₂, r ^ ((n : ℝ) - 1) * ‖R p r‖ ^ 2 : ℝ) : 𝕜))
      else 0 := by
    intro p q
    rw [hinner_mode p (hM_props q).1
      (memLp_sphericalHarmonicModeFun_radialBesselOpScalar hr₁ hf hts q.1 q.2)]
    split_ifs with hpq
    · subst hpq
      have hcongr : ∀ r ∈ Set.Ioo r₁ r₂,
          ((r ^ ((n : ℝ) - 1) : ℝ) : 𝕜) * (starRingEnd 𝕜 (R p r) * sphericalMode (M p) p.1 p.2 r) =
            ((r ^ ((n : ℝ) - 1) * ‖R p r‖ ^ 2 : ℝ) : 𝕜) := fun r hr ↦ by
        rw [hmode_M p p (hr₁.trans hr.1)]
        simp only [↓reduceIte, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
      exact integral_ofReal_eq ((hcont_r p).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    · have hcongr : ∀ r ∈ Set.Ioo r₁ r₂,
          ((r ^ ((n : ℝ) - 1) : ℝ) : 𝕜) * (starRingEnd 𝕜 (R p r) * sphericalMode (M q) p.1 p.2 r) =
            0 := fun r hr ↦ by
        rw [hmode_M p q (hr₁.trans hr.1)]
        simp only [hpq, ↓reduceIte, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_zero]
  have hnorm_u_sq : ∀ p,
      ‖u p‖ ^ 2 = ∫ r in Set.Ioo r₁ r₂, r ^ ((n : ℝ) - 1) * ‖R p r‖ ^ 2 := fun p ↦
    RCLike.ofReal_injective (K := 𝕜)
      (by simpa only [inner_self_eq_norm_sq_to_K, ↓reduceIte, RCLike.ofReal_pow] using
        hortho_norm p p)
  refine hasSum_of_orthogonal_inner_eq_norm_sq
    (fun p q hpq ↦ by simpa [hpq] using hortho_norm p q) (fun p ↦ ?_) ?_
  · rw [hinner_mode p hf.continuous_laplacian.neg (memLp_neg_laplacian_of_compactSupport hf hsupp),
      ← RCLike.ofReal_pow, hnorm_u_sq p,
      ← integral_ofReal_eq ((hcont_r p).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    rw [← hR_eq p, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
  · have hnorm_w : ‖w‖ ^ 2 = ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (0 : ℝ) * ‖(-Δ f) x‖ ^ 2 := by
      have hw1 := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) w
      have hae : (fun x ↦ inner 𝕜 ((w : EuclideanSpace ℝ (Fin n) → 𝕜) x)
          ((w : EuclideanSpace ℝ (Fin n) → 𝕜) x)) =ᵐ[volume]
          fun x ↦ (((‖(-Δ f) x‖ ^ 2 : ℝ) : 𝕜)) := by
        filter_upwards [(memLp_neg_laplacian_of_compactSupport hf hsupp).coeFn_toLp] with x hw
        rw [hw, RCLike.inner_apply, mul_comm, RCLike.conj_mul, RCLike.ofReal_pow]
      have hint_lap : Integrable (fun x ↦ ‖(-Δ f) x‖ ^ 2) volume :=
        (hf.continuous_laplacian.neg.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hsupp.laplacian.neg fun x hx ↦
            Classical.byContradiction fun hn ↦ hx (by
              have hz : (-Δ f) x = 0 := image_eq_zero_of_notMem_tsupport hn
              change ‖(-Δ f) x‖ ^ 2 = 0; rw [hz, norm_zero, sq, mul_zero]))
      rw [L2.inner_def, integral_congr_ae hae, integral_ofReal_eq hint_lap] at hw1
      have hval : ‖w‖ ^ 2 = ∫ x, ‖(-Δ f) x‖ ^ 2 :=
        RCLike.ofReal_injective (K := 𝕜) (by simpa only [RCLike.ofReal_pow] using hw1.symm)
      rw [hval, ← MeasureTheory.integral_indicator (isOpen_annulusSet n r₁ r₂).measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ annulusSet n r₁ r₂
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts_Δ h)]
    change HasSum (fun p ↦ ‖u p‖ ^ 2) (‖w‖ ^ 2)
    simpa only [hnorm_u_sq, zero_add, hR_eq, ← hnorm_w] using
      hasSum_setIntegral_annulus_rpow_mul_norm_sq hr₁ hr₁₂ 0
        hf.continuous_laplacian.neg.continuousOn

/-- Orthogonal spherical harmonic series expansion of `-Δf` in `L²(ℝ^n)` for real-valued compactly
supported `C²` functions on `annulusSet n r₁ r₂` (`0 < r₁ < r₂`). -/
theorem hasSum_neg_laplacian_sphericalHarmonicMode_real {n : ℕ} [NeZero n]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f)
    (hts : tsupport f ⊆ annulusSet n r₁ r₂) :
    HasSum
      (fun p : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
        (memLp_sphericalHarmonicModeFun_radialBesselOp hr₁ hf hts p.1 p.2).toLp
          (sphericalHarmonicModeFun p.1 p.2
            (radialBesselOp n (sphereLaplacePosEig n p.1) (sphericalMode f p.1 p.2))))
      ((memLp_neg_laplacian_of_compactSupport hf hsupp).toLp (-Δ f)) := by
  refine (hasSum_neg_laplacian_sphericalHarmonicMode hr₁ hr₁₂ hf hsupp hts).congr_fun fun p ↦ ?_
  have hr : radialBesselOp n (sphereLaplacePosEig n p.1) (sphericalMode f p.1 p.2) =
      radialBesselOpScalar n (sphereLaplacePosEig n p.1) (sphericalMode f p.1 p.2) :=
    funext fun r ↦ (radialBesselOpScalar_real _ _ _ r).symm
  congr 1; rw [hr]

end Papers.arxiv_2408_01884
